module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Javanmard and Mohammad Mehrabi, "Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff", arXiv:2110.11950 (v2), https://arxiv.org/abs/2110.11950.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_11950.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Dimension-Independent Boundary Risk Lower Bound (`arXiv:2110.11950`)

This module formalizes Lemma `lemma: Phi-decreasing` and Proposition `propo: example` from
Adel Javanmard and Mohammad Mehrabi, *"Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff"* (`arXiv:2110.11950v2`), under standard Lean axioms:

1. **Monotonicity of the Gaussian CDF increment expectation** (`lemma: Phi-decreasing`):
   For `ε ≥ 0`, `phiDiffExpectation ε σ := ∫ z, (Φ(ε + σ z) - Φ(σ z)) ∂N(0,1)` has nonpositive
   derivative for `σ ≥ 0`, is antitone on `[0, ∞)` and `(0, ∞)`, satisfies
   `phiDiffExpectation ε 1 ≤ phiDiffExpectation ε (1 / √k)` for every `k > 0`, and is strictly
   positive whenever `ε > 0`.
2. **Boundary risk lower bound for the first-coordinate classifier** (`propo: example`):
   Under the latent Gaussian mixture model with `φ = id`, `π = 1 / 2`, `μ ~ N(0, (1 / k) I_k)`,
   and feature matrix `W` whose rows are sampled from the `k`-dimensional unit sphere (for both
   general unit-row matrix laws `νW` and the i.i.d. uniform sphere row law
   `uniformSphereMatrixMeasure d k`), the `ℓ_p` (`p ≥ 1`) boundary risk of
   `h(x) = binarySign (e₁ᵀ x)` equals `phiDiffExpectation ε (1 / √k)`, hence is lower bounded by
   the positive dimension-independent constant `c_ε := phiDiffExpectation ε 1`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2110_11950

/-! ### Gaussian CDF increment expectation (`\label{lemma: Phi-decreasing}`) -/

section PhiDecreasing

/-- Expected standard-normal CDF increment `E_{z ~ N(0,1)}[Φ(ε + σ z) - Φ(σ z)]`. -/
noncomputable def phiDiffExpectation (ε σ : ℝ) : ℝ :=
  ∫ z : ℝ, (cdf (gaussianReal 0 1) (ε + σ * z) - cdf (gaussianReal 0 1) (σ * z))
    ∂gaussianReal 0 1

/-- Definitional unfolding of `phiDiffExpectation`. -/
theorem phiDiffExpectation_def (ε σ : ℝ) :
    phiDiffExpectation ε σ =
      ∫ z : ℝ, (cdf (gaussianReal 0 1) (ε + σ * z) - cdf (gaussianReal 0 1) (σ * z))
        ∂gaussianReal 0 1 := by
  rw [phiDiffExpectation]

private lemma continuous_cdf_stdGaussian : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt

/-- Integrability of `z ↦ Φ(ε + σ z) - Φ(σ z)` under the standard normal law. -/
theorem integrable_cdf_sub_cdf (ε σ : ℝ) :
    Integrable (fun z : ℝ ↦
      cdf (gaussianReal 0 1) (ε + σ * z) - cdf (gaussianReal 0 1) (σ * z))
      (gaussianReal 0 1) := by
  have hm : Measurable (fun z : ℝ ↦
      cdf (gaussianReal 0 1) (ε + σ * z) - cdf (gaussianReal 0 1) (σ * z)) :=
    ((continuous_cdf_stdGaussian.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_cdf_stdGaussian.comp (continuous_const.mul continuous_id))).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := cdf_nonneg (gaussianReal 0 1) (ε + σ * z)
  have h2 := cdf_le_one (gaussianReal 0 1) (ε + σ * z)
  have h3 := cdf_nonneg (gaussianReal 0 1) (σ * z)
  have h4 := cdf_le_one (gaussianReal 0 1) (σ * z)
  exact ⟨by linarith, by linarith⟩

private lemma gaussianPDFReal_std_le (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg u) zero_le_two)
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _

/-- Derivative of `σ ↦ phiDiffExpectation ε σ` by differentiation under the integral sign. -/
theorem hasDerivAt_phiDiffExpectation (ε σ : ℝ) :
    HasDerivAt (phiDiffExpectation ε)
      (∫ z : ℝ, z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (σ * z))
        ∂gaussianReal 0 1) σ := by
  let F : ℝ → ℝ → ℝ := fun s z ↦
    cdf (gaussianReal 0 1) (ε + s * z) - cdf (gaussianReal 0 1) (s * z)
  let F' : ℝ → ℝ → ℝ := fun s z ↦
    z * (gaussianPDFReal 0 1 (ε + s * z) - gaussianPDFReal 0 1 (s * z))
  let bound : ℝ → ℝ := fun z ↦ |z| * (2 * (Real.sqrt (2 * Real.pi))⁻¹)
  have hF_meas : ∀ᶠ s in 𝓝 σ, AEStronglyMeasurable (F s) (gaussianReal 0 1) :=
    Filter.Eventually.of_forall fun s ↦
      ((continuous_cdf_stdGaussian.comp
        (continuous_const.add (continuous_const.mul continuous_id))).sub
        (continuous_cdf_stdGaussian.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' σ) (gaussianReal 0 1) := by
    have hpdf1 : Measurable (fun z : ℝ ↦ gaussianPDFReal 0 1 (ε + σ * z)) :=
      (measurable_gaussianPDFReal 0 1).comp
        (measurable_const.add (measurable_const.mul measurable_id))
    have hpdf2 : Measurable (fun z : ℝ ↦ gaussianPDFReal 0 1 (σ * z)) :=
      (measurable_gaussianPDFReal 0 1).comp (measurable_const.mul measurable_id)
    exact (measurable_id.mul (hpdf1.sub hpdf2)).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(gaussianReal 0 1), ∀ s ∈ (Set.univ : Set ℝ), ‖F' s z‖ ≤ bound z := by
    refine ae_of_all _ fun z s _ ↦ ?_
    simp only [F', bound, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z)
    have ha0 := gaussianPDFReal_nonneg 0 1 (ε + s * z)
    have ha1 := gaussianPDFReal_std_le (ε + s * z)
    have hb0 := gaussianPDFReal_nonneg 0 1 (s * z)
    have hb1 := gaussianPDFReal_std_le (s * z)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have h_int_id : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    simpa [Real.norm_eq_abs] using hid.norm
  have bound_int : Integrable bound (gaussianReal 0 1) :=
    h_int_id.mul_const (2 * (Real.sqrt (2 * Real.pi))⁻¹)
  have h_diff : ∀ᵐ z ∂(gaussianReal 0 1),
      ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' s z) s := by
    refine ae_of_all _ fun z s _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ ε + x * z) z s := by
      simpa using ((hasDerivAt_id s).mul_const z).const_add ε
    have h2 : HasDerivAt (fun x : ℝ ↦ x * z) z s := by
      simpa using (hasDerivAt_id s).mul_const z
    have hd1 :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (ε + s * z)).comp s h1
    have hd2 :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (s * z)).comp s h2
    convert hd1.sub hd2 using 1
    · ext x
      simp [F, mul_comm]
    · simp [F', mul_sub, mul_comm]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas
    (integrable_cdf_sub_cdf ε σ) hF'_meas h_bound bound_int h_diff).2
  convert hres using 1
  ext s
  rw [phiDiffExpectation_def]

private lemma integrable_mul_gaussianPDFReal_add_mul (ε σ : ℝ) :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (ε + σ * z)) (gaussianReal 0 1) := by
  have hm : Measurable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (ε + σ * z)) :=
    measurable_id.mul ((measurable_gaussianPDFReal 0 1).comp
      (measurable_const.add (measurable_const.mul measurable_id)))
  have h_int_id : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    simpa [Real.norm_eq_abs] using hid.norm
  refine (h_int_id.mul_const (Real.sqrt (2 * Real.pi))⁻¹).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (ε + σ * z))]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_std_le _) (abs_nonneg z)

/-- The odd Gaussian-weighted moment `∫ z, z * φ(σ z) ∂N(0, 1)` vanishes identically. -/
theorem integral_mul_gaussianPDFReal_mul_eq_zero (σ : ℝ) :
    ∫ z : ℝ, z * gaussianPDFReal 0 1 (σ * z) ∂gaussianReal 0 1 = 0 := by
  have hint : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (σ * z)) (gaussianReal 0 1) := by
    simpa using integrable_mul_gaussianPDFReal_add_mul 0 σ
  have hneg_law : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmap : ∫ z : ℝ, z * gaussianPDFReal 0 1 (σ * z) ∂gaussianReal 0 1 =
      ∫ z : ℝ, (-z) * gaussianPDFReal 0 1 (σ * (-z)) ∂gaussianReal 0 1 := by
    have hint_map : AEStronglyMeasurable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (σ * z))
        ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x)) := by
      rw [hneg_law]
      exact hint.aestronglyMeasurable
    have heq := integral_map measurable_neg.aemeasurable hint_map
    rw [hneg_law] at heq
    exact heq
  have hneg : ∫ z : ℝ, (-z) * gaussianPDFReal 0 1 (σ * (-z)) ∂gaussianReal 0 1 =
      -(∫ z : ℝ, z * gaussianPDFReal 0 1 (σ * z) ∂gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦ (-z) * gaussianPDFReal 0 1 (σ * (-z))) =
        fun z : ℝ ↦ -(z * gaussianPDFReal 0 1 (σ * z)) := by
      ext z
      rw [mul_neg, TauCeti.Probability.gaussianPDFReal_zero_neg, neg_mul]
    rw [heq, integral_neg]
  linarith

/-- Simplified derivative of `σ ↦ phiDiffExpectation ε σ`:
`g'(σ) = ∫ z, z * φ(ε + σ z) ∂N(0, 1)`. -/
theorem hasDerivAt_phiDiffExpectation' (ε σ : ℝ) :
    HasDerivAt (phiDiffExpectation ε)
      (∫ z : ℝ, z * gaussianPDFReal 0 1 (ε + σ * z) ∂gaussianReal 0 1) σ := by
  have h1 := integrable_mul_gaussianPDFReal_add_mul ε σ
  have h2 : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (σ * z)) (gaussianReal 0 1) := by
    simpa using integrable_mul_gaussianPDFReal_add_mul 0 σ
  have heq : (∫ z : ℝ, z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (σ * z))
        ∂gaussianReal 0 1) =
      ∫ z : ℝ, z * gaussianPDFReal 0 1 (ε + σ * z) ∂gaussianReal 0 1 := by
    have hfun : (fun z : ℝ ↦
        z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (σ * z))) =
        fun z : ℝ ↦ z * gaussianPDFReal 0 1 (ε + σ * z) - z * gaussianPDFReal 0 1 (σ * z) := by
      ext z; ring
    rw [hfun, integral_sub h1 h2, integral_mul_gaussianPDFReal_mul_eq_zero σ, sub_zero]
  exact heq ▸ hasDerivAt_phiDiffExpectation ε σ

/-- Nonpositivity of the derivative of `phiDiffExpectation ε` for `ε ≥ 0` and `σ ≥ 0`. -/
theorem deriv_phiDiffExpectation_nonpos {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    deriv (phiDiffExpectation ε) σ ≤ 0 := by
  rw [(hasDerivAt_phiDiffExpectation' ε σ).deriv]
  have hint : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (ε + σ * z))
      (gaussianReal 0 1) := integrable_mul_gaussianPDFReal_add_mul ε σ
  have hneg_law : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hint_map : AEStronglyMeasurable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 (ε + σ * z))
      ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x)) := by
    rw [hneg_law]
    exact hint.aestronglyMeasurable
  have hmap : ∫ z : ℝ, z * gaussianPDFReal 0 1 (ε + σ * z) ∂gaussianReal 0 1 =
      ∫ z : ℝ, (-z) * gaussianPDFReal 0 1 (ε + σ * (-z)) ∂gaussianReal 0 1 := by
    have heq := integral_map measurable_neg.aemeasurable hint_map
    rw [hneg_law] at heq
    exact heq
  have hint_neg : Integrable (fun z : ℝ ↦ (-z) * gaussianPDFReal 0 1 (ε + σ * (-z)))
      (gaussianReal 0 1) :=
    (integrable_map_measure hint_map measurable_neg.aemeasurable).mp
      (by rw [hneg_law]; exact hint)
  have htwo : 2 * ∫ z : ℝ, z * gaussianPDFReal 0 1 (ε + σ * z) ∂gaussianReal 0 1 =
      ∫ z : ℝ, z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (ε - σ * z))
        ∂gaussianReal 0 1 := by
    rw [two_mul]
    nth_rewrite 2 [hmap]
    rw [← integral_add hint hint_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring_nf
  have hnonpos : ∀ z : ℝ,
      z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (ε - σ * z)) ≤ 0 := by
    intro z
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_sub]
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rcases le_total 0 z with hz | hz
    · refine mul_nonpos_of_nonneg_of_nonpos hz (mul_nonpos_of_nonneg_of_nonpos hc ?_)
      rw [sub_nonpos, Real.exp_le_exp]
      have hprod : 0 ≤ 4 * ε * σ * z := mul_nonneg (mul_nonneg (by positivity) hσ) hz
      linarith [show (ε + σ * z) ^ 2 - (ε - σ * z) ^ 2 = 4 * ε * σ * z by ring]
    · refine mul_nonpos_of_nonpos_of_nonneg hz (mul_nonneg hc ?_)
      rw [sub_nonneg, Real.exp_le_exp]
      have hprod : 4 * ε * σ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) hσ) hz
      linarith [show (ε + σ * z) ^ 2 - (ε - σ * z) ^ 2 = 4 * ε * σ * z by ring]
  have hle0 : ∫ z : ℝ, z * (gaussianPDFReal 0 1 (ε + σ * z) - gaussianPDFReal 0 1 (ε - σ * z))
      ∂gaussianReal 0 1 ≤ 0 :=
    integral_nonpos hnonpos
  linarith

/-- Lemma (`\label{lemma: Phi-decreasing}` in `supplement2.tex`): for every `ε ≥ 0`,
`σ ↦ phiDiffExpectation ε σ` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_phiDiffExpectation {ε : ℝ} (hε : 0 ≤ ε) :
    AntitoneOn (phiDiffExpectation ε) (Set.Ici 0) := by
  have hdiff : Differentiable ℝ (phiDiffExpectation ε) :=
    fun σ ↦ (hasDerivAt_phiDiffExpectation' ε σ).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun σ hσ ↦ ?_
  rw [interior_Ici] at hσ
  exact deriv_phiDiffExpectation_nonpos hε hσ.le

/-- Lemma (`\label{lemma: Phi-decreasing}` in `supplement2.tex`): for every `ε ≥ 0`,
`σ ↦ phiDiffExpectation ε σ` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_Ioi_phiDiffExpectation {ε : ℝ} (hε : 0 ≤ ε) :
    AntitoneOn (phiDiffExpectation ε) (Set.Ioi 0) :=
  (antitoneOn_phiDiffExpectation hε).mono Set.Ioi_subset_Ici_self

/-- For `ε ≥ 0`, `phiDiffExpectation ε σ ≥ 0` for every `σ : ℝ`. -/
theorem phiDiffExpectation_nonneg {ε : ℝ} (hε : 0 ≤ ε) (σ : ℝ) :
    0 ≤ phiDiffExpectation ε σ := by
  rw [phiDiffExpectation_def]
  refine integral_nonneg fun z ↦ sub_nonneg.mpr ?_
  exact (monotone_cdf (gaussianReal 0 1)) (by linarith)

/-- At `ε = 0`, `phiDiffExpectation 0 σ = 0`. -/
@[simp]
theorem phiDiffExpectation_zero (σ : ℝ) : phiDiffExpectation 0 σ = 0 := by
  simp [phiDiffExpectation_def]

/-- For `ε > 0`, `phiDiffExpectation ε σ` is strictly positive for every `σ : ℝ`
(in particular for `c_ε := phiDiffExpectation ε 1`). -/
theorem phiDiffExpectation_pos {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    0 < phiDiffExpectation ε σ := by
  rw [phiDiffExpectation_def]
  let f : ℝ → ℝ := fun z ↦
    cdf (gaussianReal 0 1) (ε + σ * z) - cdf (gaussianReal 0 1) (σ * z)
  have hf_cont : Continuous f :=
    (continuous_cdf_stdGaussian.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub
      (continuous_cdf_stdGaussian.comp (continuous_const.mul continuous_id))
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    hf_cont.continuousOn
  have hm_pos : 0 < f z₀ := by
    have hlt : σ * z₀ < ε + σ * z₀ := by linarith
    exact sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt)
  have hmeas_pos : 0 < (gaussianReal (0 : ℝ) 1).real (Set.Icc 0 1) := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((0 : ℝ) : EReal)) (r := ((1 : ℝ) : EReal)) (by norm_num) ?_
    intro x hx
    exact Set.Ioo_subset_Icc_self
      ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
  have hint_f : Integrable f (gaussianReal 0 1) := integrable_cdf_sub_cdf ε σ
  have hnonneg : ∀ z, 0 ≤ f z := fun z ↦ sub_nonneg.mpr <|
    (monotone_cdf (gaussianReal 0 1)) (by linarith)
  have h1 : f z₀ * (gaussianReal (0 : ℝ) 1).real (Set.Icc 0 1) =
      ∫ _ in Set.Icc (0 : ℝ) 1, f z₀ ∂gaussianReal 0 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f z₀) (Set.Icc (0 : ℝ) 1) (gaussianReal 0 1) :=
    integrableOn_const (hs := measure_ne_top (gaussianReal 0 1) (Set.Icc (0 : ℝ) 1))
  have h2 : ∫ _ in Set.Icc (0 : ℝ) 1, f z₀ ∂gaussianReal 0 1 ≤
      ∫ z in Set.Icc (0 : ℝ) 1, f z ∂gaussianReal 0 1 :=
    setIntegral_mono_on hconst_int hint_f.integrableOn measurableSet_Icc fun z hz ↦ hz₀ hz
  have h3 : ∫ z in Set.Icc (0 : ℝ) 1, f z ∂gaussianReal 0 1 ≤
      ∫ z, f z ∂gaussianReal 0 1 :=
    setIntegral_le_integral hint_f (ae_of_all _ hnonneg)
  have hmul : 0 < f z₀ * (gaussianReal (0 : ℝ) 1).real (Set.Icc 0 1) :=
    mul_pos hm_pos hmeas_pos
  linarith

/-- Key comparison used in Proposition `propo: example`: for `ε ≥ 0` and `k > 0`,
`phiDiffExpectation ε 1 ≤ phiDiffExpectation ε (1 / √k)`. -/
theorem phiDiffExpectation_one_le_div_sqrt {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k) :
    phiDiffExpectation ε 1 ≤ phiDiffExpectation ε (1 / Real.sqrt k) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt1 : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk1
  have hle1 : 1 / Real.sqrt k ≤ 1 := div_le_one_of_le₀ hsqrt1 (Real.sqrt_nonneg _)
  have h0 : 0 ≤ 1 / Real.sqrt k := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  exact antitoneOn_phiDiffExpectation hε h0 zero_le_one hle1

end PhiDecreasing

/-! ### Classifier, spherical row laws, and marginalized GMM law -/

section Setup

/-- First-coordinate linear sign classifier `h(x) = binarySign (x 0) = sign(e₁ᵀ x)`. -/
noncomputable def firstCoordClassifier {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  binarySign (x 0)

/-- Definitional unfolding of `firstCoordClassifier`. -/
theorem firstCoordClassifier_def {d : ℕ} [NeZero d] :
    (firstCoordClassifier : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ binarySign (x 0) := by
  ext x
  rw [firstCoordClassifier]

@[simp]
theorem firstCoordClassifier_apply {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    firstCoordClassifier x = binarySign (x 0) := by
  rw [firstCoordClassifier]

/-- `firstCoordClassifier x` equals `binarySign ⟪e₁, x⟫` for `e₁ = EuclideanSpace.single 0 1`. -/
theorem firstCoordClassifier_eq_inner {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    firstCoordClassifier x = binarySign ⟪EuclideanSpace.single (0 : Fin d) 1, x⟫ := by
  have hinner : ⟪EuclideanSpace.single (0 : Fin d) 1, x⟫ = x 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin d)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin d)) hmem
  rw [firstCoordClassifier_apply, hinner]

@[fun_prop]
theorem measurable_firstCoordClassifier {d : ℕ} [NeZero d] :
    Measurable (firstCoordClassifier (d := d)) := by
  rw [firstCoordClassifier_def]
  exact measurable_binarySign.comp (PiLp.continuous_apply 2 _ (0 : Fin d)).measurable

/-- Mean distribution `N(0, (1 / k) I_k)` on `EuclideanSpace ℝ (Fin k)` (i.i.d. `N(0, 1 / k)`
entries). -/
noncomputable def isotropicMeanMeasure (k : ℕ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
    (((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)))

/-- Definitional unfolding of `isotropicMeanMeasure`. -/
theorem isotropicMeanMeasure_def (k : ℕ) :
    isotropicMeanMeasure k = multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
      (((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  rw [isotropicMeanMeasure]

instance isProbabilityMeasure_isotropicMeanMeasure (k : ℕ) :
    IsProbabilityMeasure (isotropicMeanMeasure k) := by
  rw [isotropicMeanMeasure_def]
  infer_instance

private lemma posSemidef_one_div_smul_one (k : ℕ) :
    (((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (dotProduct_self_star_nonneg x)

/-- `isotropicMeanMeasure k` equals the law of a `k`-tuple of i.i.d. `N(0, 1 / k)` coordinates
embedded into `EuclideanSpace ℝ (Fin k)`. -/
theorem isotropicMeanMeasure_eq_map_pi (k : ℕ) :
    isotropicMeanMeasure k =
      (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 ((1 / (k : ℝ)).toNNReal))).map
        (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin k))
  ext t
  rw [isotropicMeanMeasure_def, charFun_multivariateGaussian (posSemidef_one_div_smul_one k)]
  have hpi : charFun
      ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 ((1 / (k : ℝ)).toNNReal))).map
        (WithLp.toLp 2)) t =
      Complex.exp (-((1 / (k : ℝ) : ℂ) * (∑ i : Fin k, (t i : ℂ) ^ 2)) / 2) := by
    rw [charFun_apply, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      (by fun_prop)]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hprod := integral_fintype_prod_eq_prod
      (μ := fun _ : Fin k ↦ gaussianReal 0 ((1 / (k : ℝ)).toNNReal))
      (f := fun i (x : ℝ) ↦ Complex.exp ((t i * x : ℝ) * Complex.I))
    rw [hprod]
    simp_rw [Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (k : ℝ)),
      ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← neg_div]
  rw [hpi]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hnorm : (t.ofLp ⬝ᵥ t.ofLp : ℝ) = ∑ i : Fin k, (t i) ^ 2 := by
    simp only [dotProduct, sq]
  rw [hnorm]
  push_cast
  ring

/-- Map assembling `d` unit-sphere rows into a `d × k` real matrix. -/
def rowsToMatrix {d k : ℕ} (R : Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Matrix (Fin d) (Fin k) ℝ :=
  fun i j ↦ (R i : EuclideanSpace ℝ (Fin k)) j

/-- Definitional unfolding of `rowsToMatrix`. -/
theorem rowsToMatrix_def {d k : ℕ} :
    (rowsToMatrix : (Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) →
        Matrix (Fin d) (Fin k) ℝ) =
      fun R i j ↦ (R i : EuclideanSpace ℝ (Fin k)) j := by
  ext R i j
  rw [rowsToMatrix]

@[simp]
theorem rowsToMatrix_apply {d k : ℕ}
    (R : Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (i : Fin d) (j : Fin k) :
    rowsToMatrix R i j = (R i : EuclideanSpace ℝ (Fin k)) j := by
  rw [rowsToMatrix]

@[fun_prop]
theorem measurable_rowsToMatrix (d k : ℕ) :
    Measurable (rowsToMatrix (d := d) (k := k)) := by
  rw [rowsToMatrix_def]
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have h1 : Measurable (fun R : Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦ R i) :=
    measurable_pi_apply i
  exact ((PiLp.continuous_apply 2 _ j).measurable.comp continuous_subtype_val.measurable).comp h1

/-- Distribution of a `d × k` matrix whose rows are sampled i.i.d. from the uniform measure on the
unit sphere in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def uniformSphereMatrixMeasure (d k : ℕ) : Measure (Matrix (Fin d) (Fin k) ℝ) :=
  (Measure.pi (fun _ : Fin d ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))).map rowsToMatrix

/-- Definitional unfolding of `uniformSphereMatrixMeasure`. -/
theorem uniformSphereMatrixMeasure_def (d k : ℕ) :
    uniformSphereMatrixMeasure d k =
      (Measure.pi (fun _ : Fin d ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))).map
        rowsToMatrix := by
  rw [uniformSphereMatrixMeasure]

instance isProbabilityMeasure_uniformSphereMatrixMeasure (d k : ℕ) [NeZero k] :
    IsProbabilityMeasure (uniformSphereMatrixMeasure d k) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    ⟨⟨EuclideanSpace.single (0 : Fin k) 1, 0, fun h ↦ by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u 0) h
      simp at h0⟩⟩
  refine ⟨?_⟩
  rw [uniformSphereMatrixMeasure_def,
    Measure.map_apply (measurable_rowsToMatrix d k) MeasurableSet.univ, preimage_univ,
    measure_univ]

/-- Every row of a matrix sampled from `uniformSphereMatrixMeasure` has unit Euclidean norm almost
surely. -/
theorem ae_norm_row_uniformSphereMatrixMeasure (d k : ℕ) :
    ∀ᵐ W ∂uniformSphereMatrixMeasure d k, ∀ i : Fin d, ‖WithLp.toLp 2 (W i)‖ = 1 := by
  let S : Set (Matrix (Fin d) (Fin k) ℝ) :=
    {W | ¬ ∀ i : Fin d, ‖WithLp.toLp 2 (W i)‖ = 1}
  have hS_meas : MeasurableSet S := by
    have hrow : ∀ i : Fin d, Measurable (fun W : Matrix (Fin d) (Fin k) ℝ ↦
        ‖WithLp.toLp 2 (W i)‖) := fun i ↦
      continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply))
    have hall : {W : Matrix (Fin d) (Fin k) ℝ | ∀ i : Fin d, ‖WithLp.toLp 2 (W i)‖ = 1} =
        ⋂ i : Fin d, {W : Matrix (Fin d) (Fin k) ℝ | ‖WithLp.toLp 2 (W i)‖ = 1} := by
      ext W
      simp
    have hmeas_all : MeasurableSet {W : Matrix (Fin d) (Fin k) ℝ |
        ∀ i : Fin d, ‖WithLp.toLp 2 (W i)‖ = 1} := by
      rw [hall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hrow i) measurable_const
    exact hmeas_all.compl
  rw [ae_iff, uniformSphereMatrixMeasure_def,
    Measure.map_apply (measurable_rowsToMatrix d k) hS_meas]
  have hempty : (rowsToMatrix (d := d) (k := k)) ⁻¹' S = ∅ := by
    ext R
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
    push Not
    intro i
    have hrow : WithLp.toLp 2 (rowsToMatrix R i) = (R i : EuclideanSpace ℝ (Fin k)) := by
      ext j
      simp
    rw [hrow]
    exact mem_sphere_zero_iff_norm.mp (R i).2
  rw [hempty, measure_empty]

private lemma measurable_toEuclideanLin_prod (d k : ℕ) :
    Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      q.1.toEuclideanLin q.2) := by
  have heq : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      q.1.toEuclideanLin q.2) =
      fun q ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin k, q.1 i j * q.2 j) := by
    ext ⟨W, z⟩ i
    simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hmW : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      q.1 i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst
  have hmz : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦ q.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).measurable.comp measurable_snd
  exact hmW.mul hmz

private lemma multivariateGaussian_one_eq {k : ℕ} (m : EuclideanSpace ℝ (Fin k)) :
    multivariateGaussian m (1 : Matrix (Fin k) (Fin k) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun z ↦ m + z) := by
  simp [multivariateGaussian]

/-- Joint measurability of `q ↦ gmmJointMeasure π q.1 id q.2`. -/
theorem measurable_gmmJointMeasure_id (π : unitInterval) (d k : ℕ) :
    Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      gmmJointMeasure π q.1 id q.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let g1 : (Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin d) × ℝ :=
    fun r ↦ (r.1.1.toEuclideanLin (r.1.2 + r.2), (1 : ℝ))
  let g2 : (Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin d) × ℝ :=
    fun r ↦ (r.1.1.toEuclideanLin (-r.1.2 + r.2), (-1 : ℝ))
  have hg1 : Measurable g1 := by
    have hvec : Measurable (fun r :
        (Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) ↦
        r.1.2 + r.2) :=
      (measurable_snd.comp measurable_fst).add measurable_snd
    exact ((measurable_toEuclideanLin_prod d k).comp
      ((measurable_fst.comp measurable_fst).prodMk hvec)).prodMk measurable_const
  have hg2 : Measurable g2 := by
    have hvec : Measurable (fun r :
        (Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) ↦
        -r.1.2 + r.2) :=
      (measurable_snd.comp measurable_fst).neg.add measurable_snd
    exact ((measurable_toEuclideanLin_prod d k).comp
      ((measurable_fst.comp measurable_fst).prodMk hvec)).prodMk measurable_const
  have hterm1 : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (multivariateGaussian q.2 (1 : Matrix (Fin k) (Fin k) ℝ))
        {z | (q.1.toEuclideanLin z, (1 : ℝ)) ∈ s}) := by
    have heq : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
        (multivariateGaussian q.2 (1 : Matrix (Fin k) (Fin k) ℝ))
          {z | (q.1.toEuclideanLin z, (1 : ℝ)) ∈ s}) =
        fun q ↦ ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g1 (q, z))
          ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
      ext q
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
          (q.1.toEuclideanLin z, (1 : ℝ))) :=
        (LinearMap.continuous_of_finiteDimensional q.1.toEuclideanLin).measurable.prodMk
          measurable_const
      have hset : MeasurableSet
          {z : EuclideanSpace ℝ (Fin k) | (q.1.toEuclideanLin z, (1 : ℝ)) ∈ s} :=
        hm hs
      have hpre : (fun z ↦ q.2 + z) ⁻¹' {z | (q.1.toEuclideanLin z, (1 : ℝ)) ∈ s} =
          (fun z ↦ g1 (q, z)) ⁻¹' s := rfl
      have hpre_meas : MeasurableSet ((fun z ↦ g1 (q, z)) ⁻¹' s) :=
        (hg1.comp measurable_prodMk_left) hs
      rw [multivariateGaussian_one_eq, Measure.map_apply (measurable_const_add q.2) hset, hpre,
        ← lintegral_indicator_one hpre_meas]
      rfl
    rw [heq]
    exact (measurable_const.indicator (hg1 hs)).lintegral_prod_right'
  have hterm2 : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (multivariateGaussian (-q.2) (1 : Matrix (Fin k) (Fin k) ℝ))
        {z | (q.1.toEuclideanLin z, (-1 : ℝ)) ∈ s}) := by
    have heq : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
        (multivariateGaussian (-q.2) (1 : Matrix (Fin k) (Fin k) ℝ))
          {z | (q.1.toEuclideanLin z, (-1 : ℝ)) ∈ s}) =
        fun q ↦ ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g2 (q, z))
          ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
      ext q
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
          (q.1.toEuclideanLin z, (-1 : ℝ))) :=
        (LinearMap.continuous_of_finiteDimensional q.1.toEuclideanLin).measurable.prodMk
          measurable_const
      have hset : MeasurableSet
          {z : EuclideanSpace ℝ (Fin k) | (q.1.toEuclideanLin z, (-1 : ℝ)) ∈ s} :=
        hm hs
      have hpre : (fun z ↦ -q.2 + z) ⁻¹' {z | (q.1.toEuclideanLin z, (-1 : ℝ)) ∈ s} =
          (fun z ↦ g2 (q, z)) ⁻¹' s := rfl
      have hpre_meas : MeasurableSet ((fun z ↦ g2 (q, z)) ⁻¹' s) :=
        (hg2.comp measurable_prodMk_left) hs
      rw [multivariateGaussian_one_eq, Measure.map_apply (measurable_const_add (-q.2)) hset, hpre,
        ← lintegral_indicator_one hpre_meas]
      rfl
    rw [heq]
    exact (measurable_const.indicator (hg2 hs)).lintegral_prod_right'
  have hsum : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      gmmJointMeasure π q.1 id q.2 s) =
      fun q ↦ ENNReal.ofReal (π : ℝ) *
          (multivariateGaussian q.2 (1 : Matrix (Fin k) (Fin k) ℝ))
            {z | (q.1.toEuclideanLin z, (1 : ℝ)) ∈ s} +
        ENNReal.ofReal (1 - (π : ℝ)) *
          (multivariateGaussian (-q.2) (1 : Matrix (Fin k) (Fin k) ℝ))
            {z | (q.1.toEuclideanLin z, (-1 : ℝ)) ∈ s} := by
    ext q
    rw [gmmJointMeasure_eq π q.1 measurable_id q.2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
        (coordMap id (q.1.toEuclideanLin z), (1 : ℝ))) :=
      ((measurable_coordMap measurable_id d).comp
        (LinearMap.continuous_of_finiteDimensional q.1.toEuclideanLin).measurable).prodMk
        measurable_const
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
        (coordMap id (q.1.toEuclideanLin z), (-1 : ℝ))) :=
      ((measurable_coordMap measurable_id d).comp
        (LinearMap.continuous_of_finiteDimensional q.1.toEuclideanLin).measurable).prodMk
        measurable_const
    rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
    simp only [coordMap_id, id_eq]
    rfl
  rw [hsum]
  exact (measurable_const.mul hterm1).add (measurable_const.mul hterm2)

/-- Marginalized joint distribution of `(x, y)` obtained by averaging `gmmJointMeasure π W id μ`
over `(W, μ) ~ νW × νμ`. -/
noncomputable def gmmMarginalMeasure {d k : ℕ} (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) (νμ : Measure (EuclideanSpace ℝ (Fin k))) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (νW.prod νμ).bind (fun q ↦ gmmJointMeasure π q.1 id q.2)

/-- Definitional unfolding of `gmmMarginalMeasure`. -/
theorem gmmMarginalMeasure_def {d k : ℕ} (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) (νμ : Measure (EuclideanSpace ℝ (Fin k))) :
    gmmMarginalMeasure π νW νμ = (νW.prod νμ).bind (fun q ↦ gmmJointMeasure π q.1 id q.2) := by
  rw [gmmMarginalMeasure]

instance isProbabilityMeasure_gmmMarginalMeasure {d k : ℕ} (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) (νμ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure νW] [IsProbabilityMeasure νμ] :
    IsProbabilityMeasure (gmmMarginalMeasure π νW νμ) := by
  refine ⟨?_⟩
  rw [gmmMarginalMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_gmmJointMeasure_id π d k).aemeasurable]
  have huniv : ∀ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
      gmmJointMeasure π q.1 id q.2 Set.univ = 1 := by
    intro q
    have : IsProbabilityMeasure (gmmJointMeasure π q.1 id q.2) :=
      isProbabilityMeasure_gmmJointMeasure π q.1 measurable_id q.2
    exact measure_univ
  simp [huniv]

/-- Almost every label under `gmmMarginalMeasure` lies in `{1, -1}`. -/
theorem ae_snd_gmmMarginalMeasure {d k : ℕ} (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) (νμ : Measure (EuclideanSpace ℝ (Fin k))) :
    ∀ᵐ r ∂gmmMarginalMeasure π νW νμ, r.2 = 1 ∨ r.2 = -1 := by
  have hs : MeasurableSet {r : EuclideanSpace ℝ (Fin d) × ℝ | ¬ (r.2 = 1 ∨ r.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  rw [ae_iff, gmmMarginalMeasure_def,
    Measure.bind_apply hs (measurable_gmmJointMeasure_id π d k).aemeasurable]
  have hzero : ∀ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
      gmmJointMeasure π q.1 id q.2 {r | ¬ (r.2 = 1 ∨ r.2 = -1)} = 0 := fun q ↦
    ae_iff.mp (ae_snd_gmmJointMeasure π q.1 measurable_id q.2)
  simp_rw [not_or] at hzero
  simp [hzero]

end Setup

/-! ### Proposition `propo: example` (`sample_paper_aj8.tex`, `supplement2.tex`) -/

section PropositionExample

private lemma sInf_mul_ball_le_zero_iff {E : Type*} {B : Set E} {x : E}
    (hx : x ∈ B) {h : E → ℝ} (hh : ∀ u, h u = 1 ∨ h u = -1) :
    sInf ((fun x' ↦ h x * h x') '' B) ≤ 0 ↔ ∃ x' ∈ B, h x * h x' ≤ 0 := by
  have hne : ((fun x' ↦ h x * h x') '' B).Nonempty := ⟨h x * h x, x, hx, rfl⟩
  have hbdd : BddBelow ((fun x' ↦ h x * h x') '' B) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x', _, rfl⟩
    dsimp only
    rcases hh x with hx1 | hx1 <;> rcases hh x' with hx'1 | hx'1 <;>
      rw [hx1, hx'1] <;> norm_num
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    have hge1 : ∀ r ∈ (fun x' ↦ h x * h x') '' B, (1 : ℝ) ≤ r := by
      rintro _ ⟨x', hx', rfl⟩
      have hpos := hnot x' hx'
      dsimp only
      rcases hh x with hx1 | hx1 <;> rcases hh x' with hx'1 | hx'1 <;>
        rw [hx1, hx'1] at hpos ⊢ <;> linarith
    have := le_csInf hne hge1
    linarith
  · rintro ⟨x', hx', hx'le⟩
    exact (csInf_le hbdd ⟨x', hx', rfl⟩).trans hx'le

private def boundaryEvent {d : ℕ} [NeZero d] (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {q | (q.2 = 1 ∧ q.1 0 ∈ Set.Ioc 0 ε) ∨ (q.2 = -1 ∧ q.1 0 ∈ Set.Ioc (-ε) 0)}

private lemma measurableSet_boundaryEvent {d : ℕ} [NeZero d] (ε : ℝ) :
    MeasurableSet (boundaryEvent (d := d) ε) := by
  have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ | q.2 = 1} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ | q.2 = -1} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have h0 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ q.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (0 : Fin d)).measurable.comp measurable_fst
  exact (h1.inter (measurableSet_Ioc.preimage h0)).union
    (h2.inter (measurableSet_Ioc.preimage h0))

private lemma lpBoundaryRisk_firstCoordClassifier_eq_measureReal {d : ℕ} [NeZero d]
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsFiniteMeasure P]
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    lpBoundaryRisk P p ε firstCoordClassifier = P.real (boundaryEvent (d := d) ε) := by
  have hm : Measurable (firstCoordClassifier (d := d)) := measurable_firstCoordClassifier
  have hh : ∀ x, firstCoordClassifier (d := d) x = 1 ∨ firstCoordClassifier (d := d) x = -1 :=
    fun _ ↦ binarySign_mem _
  rw [lpBoundaryRisk_eq P p hε hm hh hy]
  refine measureReal_congr ?_
  filter_upwards [hy] with q hq
  simp only [Set.mem_ofPred_eq, boundaryEvent]
  rw [sInf_mul_ball_le_zero_iff (self_mem_lpClosedBall q.1 p hε) hh]
  rcases hq with hq1 | hqneg1
  · constructor
    · rintro ⟨hnonneg, x', hx', hx'le⟩
      left
      refine ⟨hq1, ?_⟩
      have hx_pos : 0 < q.1 0 := by
        rcases hh q.1 with h1 | h1
        · exact binarySign_eq_one_iff.mp h1
        · exfalso; rw [h1, hq1] at hnonneg; linarith
      have hx'_le : q.1 0 - x' 0 ≤ ε := by
        have h1 : q.1 0 - x' 0 ≤ |x' 0 - q.1 0| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        exact h1.trans ((abs_apply_le_lpNorm hp (x' - q.1) 0).trans hx')
      have hx'_nonpos : x' 0 ≤ 0 := by
        rcases hh x' with h1 | h1
        · exfalso
          rw [firstCoordClassifier_apply, binarySign_pos hx_pos, h1] at hx'le
          linarith
        · exact binarySign_eq_neg_one_iff.mp h1
      exact ⟨hx_pos, by linarith⟩
    · rintro (⟨_, hx_pos, hx_le⟩ | ⟨hq', _⟩)
      · let x' : EuclideanSpace ℝ (Fin d) := q.1 - (q.1 0) • EuclideanSpace.single (0 : Fin d) 1
        refine ⟨?_, x', ?_, ?_⟩
        · simp [hq1, binarySign_pos hx_pos]
        · rw [mem_lpClosedBall_iff]
          have hsub : x' - q.1 = EuclideanSpace.single (0 : Fin d) (-(q.1 0)) := by
            ext i
            by_cases hi : i = 0 <;> simp [x', hi]
          rw [hsub, lpNorm_single hp 0 (-(q.1 0)), abs_neg, abs_of_pos hx_pos]
          exact hx_le
        · have hx'_0 : x' 0 ≤ 0 := by simp [x']
          simp [binarySign_pos hx_pos, binarySign_nonpos hx'_0]
      · exfalso; linarith
  · constructor
    · rintro ⟨hnonneg, x', hx', hx'le⟩
      right
      refine ⟨hqneg1, ?_⟩
      have hx_nonpos : q.1 0 ≤ 0 := by
        rcases hh q.1 with h1 | h1
        · exfalso; rw [h1, hqneg1] at hnonneg; linarith
        · exact binarySign_eq_neg_one_iff.mp h1
      have hx'_gt : 0 < x' 0 := by
        rcases hh x' with h1 | h1
        · exact binarySign_eq_one_iff.mp h1
        · exfalso
          rw [firstCoordClassifier_apply, binarySign_nonpos hx_nonpos, h1] at hx'le
          linarith
      have hx'_le : x' 0 - q.1 0 ≤ ε :=
        (le_abs_self _).trans ((abs_apply_le_lpNorm hp (x' - q.1) 0).trans hx')
      exact ⟨by linarith, hx_nonpos⟩
    · rintro (⟨hq', _⟩ | ⟨_, hx_gt, hx_nonpos⟩)
      · exfalso; linarith
      · let x' : EuclideanSpace ℝ (Fin d) := q.1 + ε • EuclideanSpace.single (0 : Fin d) 1
        refine ⟨?_, x', ?_, ?_⟩
        · simp [hqneg1, binarySign_nonpos hx_nonpos]
        · rw [mem_lpClosedBall_iff]
          have hsub : x' - q.1 = EuclideanSpace.single (0 : Fin d) ε := by
            ext i
            by_cases hi : i = 0 <;> simp [x', hi]
          rw [hsub, lpNorm_single hp 0 ε, abs_of_nonneg hε]
        · have hx'_0 : 0 < x' 0 := by
            simp only [x', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hs0 : (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) 0 = 1 := by simp
            rw [hs0, mul_one]
            linarith
          simp [binarySign_nonpos hx_nonpos, binarySign_pos hx'_0]

/-- Exact fixed-`(W, μ)` boundary risk formula for `firstCoordClassifier` under the Gaussian
mixture model with `φ = id` and unit-norm first row `ω = W 0` (`supplement2.tex`, proof of
`\label{propo: example}`). -/
theorem lpBoundaryRisk_firstCoordClassifier_eq {d k : ℕ} [NeZero d] (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hω : ‖WithLp.toLp 2 (W 0)‖ = 1)
    (μ : EuclideanSpace ℝ (Fin k)) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier =
      cdf (gaussianReal 0 1) (ε - ⟪WithLp.toLp 2 (W 0), μ⟫) -
        cdf (gaussianReal 0 1) (-⟪WithLp.toLp 2 (W 0), μ⟫) := by
  set P := gmmJointMeasure π W id μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_gmmJointMeasure π W measurable_id μ
  rw [lpBoundaryRisk_firstCoordClassifier_eq_measureReal P hp hε
    (ae_snd_gmmJointMeasure π W measurable_id μ)]
  rw [measureReal_gmmJointMeasure π W measurable_id μ (measurableSet_boundaryEvent (d := d) ε)]
  let ω : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (W 0)
  have hinner_row : ∀ z : EuclideanSpace ℝ (Fin k), (W *ᵥ z.ofLp) 0 = ⟪ω, z⟫ := by
    intro z
    simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ω]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  have hS1 : {z : EuclideanSpace ℝ (Fin k) |
      (coordMap id (W.toEuclideanLin z), (1 : ℝ)) ∈ boundaryEvent (d := d) ε} =
      (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪ω, z⟫) ⁻¹' Set.Ioc 0 ε := by
    ext z
    simp only [boundaryEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc, coordMap_id,
      id_eq, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hinner_row z]
    norm_num
  have hS2 : {z : EuclideanSpace ℝ (Fin k) |
      (coordMap id (W.toEuclideanLin z), (-1 : ℝ)) ∈ boundaryEvent (d := d) ε} =
      (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪ω, z⟫) ⁻¹' Set.Ioc (-ε) 0 := by
    ext z
    simp only [boundaryEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc, coordMap_id,
      id_eq, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hinner_row z]
    norm_num
  have hm_inn : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪ω, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hvar : (⟪ω, (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin ω⟫).toNNReal = 1 := by
    rw [Matrix.toLpLin_one 2, LinearMap.id_apply, real_inner_self_eq_norm_sq, hω]
    norm_num
  have hterm1 : (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).real
      {z | (coordMap id (W.toEuclideanLin z), (1 : ℝ)) ∈ boundaryEvent (d := d) ε} =
      cdf (gaussianReal 0 1) (ε - ⟪ω, μ⟫) - cdf (gaussianReal 0 1) (-⟪ω, μ⟫) := by
    rw [hS1, ← map_measureReal_apply hm_inn measurableSet_Ioc,
      TauCeti.Probability.map_inner_multivariateGaussian μ ω Matrix.PosSemidef.one, hvar]
    simpa [sub_zero, Real.sqrt_one, div_one, zero_sub] using
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one ⟪ω, μ⟫ one_ne_zero hε
        Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  have hterm2 : (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).real
      {z | (coordMap id (W.toEuclideanLin z), (-1 : ℝ)) ∈ boundaryEvent (d := d) ε} =
      cdf (gaussianReal 0 1) (ε - ⟪ω, μ⟫) - cdf (gaussianReal 0 1) (-⟪ω, μ⟫) := by
    rw [hS2, ← map_measureReal_apply hm_inn measurableSet_Ioc,
      TauCeti.Probability.map_inner_multivariateGaussian (-μ) ω Matrix.PosSemidef.one, hvar]
    simp only [inner_neg_right]
    have hm1 := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one ⟪ω, -μ⟫ one_ne_zero
      (by linarith : -ε ≤ 0) Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub, inner_neg_right, neg_neg] at hm1
    rw [hm1, show -ε - -⟪ω, μ⟫ = -(ε - ⟪ω, μ⟫) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg ⟪ω, μ⟫,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg (ε - ⟪ω, μ⟫)]
    ring
  rw [hterm1, hterm2]
  ring

/-- Inner expectation over `μ ~ N(0, (1 / k) I_k)` for any fixed matrix `W` with unit-norm first
row (`supplement2.tex`, proof of `\label{propo: example}`). -/
theorem integral_lpBoundaryRisk_firstCoordClassifier_mean {d k : ℕ} [NeZero d] (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hω : ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∫ μ : EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier
        ∂isotropicMeanMeasure k =
      phiDiffExpectation ε (1 / Real.sqrt k) := by
  have heq : (fun μ : EuclideanSpace ℝ (Fin k) ↦
      lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier) =
      fun μ ↦ cdf (gaussianReal 0 1) (ε + ⟪-WithLp.toLp 2 (W 0), μ⟫) -
        cdf (gaussianReal 0 1) ⟪-WithLp.toLp 2 (W 0), μ⟫ := by
    ext μ
    rw [lpBoundaryRisk_firstCoordClassifier_eq π W hω μ hp hε, inner_neg_left, ← sub_eq_add_neg]
  rw [heq]
  let q : EuclideanSpace ℝ (Fin k) := -WithLp.toLp 2 (W 0)
  have hq_norm : ‖q‖ = 1 := by simpa [q] using hω
  let f : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) (ε + t) - cdf (gaussianReal 0 1) t
  have hf_cont : Continuous f :=
    (continuous_cdf_stdGaussian.comp (continuous_const.add continuous_id)).sub
      continuous_cdf_stdGaussian
  have hmap1 : (isotropicMeanMeasure k).map (fun μ : EuclideanSpace ℝ (Fin k) ↦ ⟪q, μ⟫) =
      gaussianReal 0 ((1 / (k : ℝ)).toNNReal) := by
    rw [isotropicMeanMeasure_def,
      TauCeti.Probability.map_inner_multivariateGaussian 0 q (posSemidef_one_div_smul_one k)]
    have hvar : ⟪q, (((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))).toEuclideanLin q⟫ =
        1 / (k : ℝ) := by
      have hlin : (((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))).toEuclideanLin q =
          (1 / (k : ℝ)) • q := by
        ext i
        simp [Matrix.toEuclideanLin]
      rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one]
    rw [hvar, inner_zero_right]
  have hmap2 : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ (1 / Real.sqrt k) * z) =
      gaussianReal 0 ((1 / (k : ℝ)).toNNReal) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mk, mul_one,
        Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / (k : ℝ))]
      rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hint1 : ∫ μ : EuclideanSpace ℝ (Fin k), f ⟪q, μ⟫ ∂isotropicMeanMeasure k =
      ∫ t : ℝ, f t ∂((isotropicMeanMeasure k).map (fun μ ↦ ⟪q, μ⟫)) :=
    (integral_map (continuous_const.inner continuous_id).measurable.aemeasurable
      hf_cont.aestronglyMeasurable).symm
  have hint2 : ∫ t : ℝ, f t ∂((gaussianReal (0 : ℝ) 1).map (fun z ↦ (1 / Real.sqrt k) * z)) =
      ∫ z : ℝ, f ((1 / Real.sqrt k) * z) ∂gaussianReal 0 1 :=
    integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
      hf_cont.aestronglyMeasurable
  calc ∫ μ : EuclideanSpace ℝ (Fin k), f ⟪q, μ⟫ ∂isotropicMeanMeasure k
      = ∫ t : ℝ, f t ∂((isotropicMeanMeasure k).map (fun μ ↦ ⟪q, μ⟫)) := hint1
    _ = ∫ t : ℝ, f t ∂gaussianReal 0 ((1 / (k : ℝ)).toNNReal) := by rw [hmap1]
    _ = ∫ t : ℝ, f t ∂((gaussianReal (0 : ℝ) 1).map (fun z ↦ (1 / Real.sqrt k) * z)) := by
        rw [hmap2]
    _ = ∫ z : ℝ, f ((1 / Real.sqrt k) * z) ∂gaussianReal 0 1 := hint2
    _ = phiDiffExpectation ε (1 / Real.sqrt k) := by rw [phiDiffExpectation_def]

private lemma integrable_boundaryEvent_prod {d k : ℕ} [NeZero d] (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) (νμ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure νW] [IsProbabilityMeasure νμ] (ε : ℝ) :
    Integrable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε)) (νW.prod νμ) := by
  have hm : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε)) := by
    have hm_coe := (Measure.measurable_coe (measurableSet_boundaryEvent (d := d) ε)).comp
      (measurable_gmmJointMeasure_id π d k)
    exact hm_coe.ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
  have : IsProbabilityMeasure (gmmJointMeasure π q.1 id q.2) :=
    isProbabilityMeasure_gmmJointMeasure π q.1 measurable_id q.2
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Product-space and iterated expectation version of Proposition `propo: example` for any
unit-first-row matrix probability law `νW`. -/
theorem integral_lpBoundaryRisk_firstCoordClassifier_eq {d k : ℕ} [NeZero d] (π : unitInterval)
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW]
    (hνW : ∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∫ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure π q.1 id q.2) p ε firstCoordClassifier
        ∂(νW.prod (isotropicMeanMeasure k)) =
      phiDiffExpectation ε (1 / Real.sqrt k) := by
  have hint_ev : Integrable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε))
      (νW.prod (isotropicMeanMeasure k)) :=
    integrable_boundaryEvent_prod π νW (isotropicMeanMeasure k) ε
  have hae : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      lpBoundaryRisk (gmmJointMeasure π q.1 id q.2) p ε firstCoordClassifier) =ᵐ[
      νW.prod (isotropicMeanMeasure k)]
      fun q ↦ (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε) :=
    Filter.Eventually.of_forall fun q ↦ by
      have : IsProbabilityMeasure (gmmJointMeasure π q.1 id q.2) :=
        isProbabilityMeasure_gmmJointMeasure π q.1 measurable_id q.2
      exact lpBoundaryRisk_firstCoordClassifier_eq_measureReal _ hp hε
        (ae_snd_gmmJointMeasure π q.1 measurable_id q.2)
  rw [integral_congr_ae hae, integral_prod _ hint_ev]
  have hae_outer : (fun W : Matrix (Fin d) (Fin k) ℝ ↦
      ∫ μ : EuclideanSpace ℝ (Fin k),
        (gmmJointMeasure π W id μ).real (boundaryEvent (d := d) ε)
        ∂isotropicMeanMeasure k) =ᵐ[νW]
      fun _ ↦ phiDiffExpectation ε (1 / Real.sqrt k) := by
    filter_upwards [hνW] with W hW
    have hinner : (fun μ : EuclideanSpace ℝ (Fin k) ↦
        (gmmJointMeasure π W id μ).real (boundaryEvent (d := d) ε)) =
        fun μ ↦ lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier := by
      ext μ
      have : IsProbabilityMeasure (gmmJointMeasure π W id μ) :=
        isProbabilityMeasure_gmmJointMeasure π W measurable_id μ
      exact (lpBoundaryRisk_firstCoordClassifier_eq_measureReal _ hp hε
        (ae_snd_gmmJointMeasure π W measurable_id μ)).symm
    rw [hinner]
    exact integral_lpBoundaryRisk_firstCoordClassifier_mean π W hW hp hε
  rw [integral_congr_ae hae_outer, integral_const, smul_eq_mul, measureReal_def, measure_univ]
  simp

/-- Iterated expectation version of Proposition `propo: example`:
`E_W[E_μ[BR_p(h) | W, μ]] = phiDiffExpectation ε (1 / √k)` for any unit-first-row law `νW`. -/
theorem integral_integral_lpBoundaryRisk_firstCoordClassifier_eq {d k : ℕ} [NeZero d]
    (π : unitInterval) (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW]
    (hνW : ∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∫ W : Matrix (Fin d) (Fin k) ℝ,
      ∫ μ : EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier
        ∂isotropicMeanMeasure k ∂νW =
      phiDiffExpectation ε (1 / Real.sqrt k) := by
  have hae : (fun W : Matrix (Fin d) (Fin k) ℝ ↦
      ∫ μ : EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure π W id μ) p ε firstCoordClassifier
        ∂isotropicMeanMeasure k) =ᵐ[νW]
      fun _ ↦ phiDiffExpectation ε (1 / Real.sqrt k) := by
    filter_upwards [hνW] with W hW
    exact integral_lpBoundaryRisk_firstCoordClassifier_mean π W hW hp hε
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def, measure_univ]
  simp

/-- Marginalized joint-law boundary risk equality for any unit-first-row matrix law `νW`. -/
theorem lpBoundaryRisk_gmmMarginalMeasure_firstCoordClassifier_eq {d k : ℕ} [NeZero d]
    (π : unitInterval) (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW]
    (hνW : ∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmMarginalMeasure π νW (isotropicMeanMeasure k)) p ε firstCoordClassifier =
      phiDiffExpectation ε (1 / Real.sqrt k) := by
  have hm_ev : Measurable (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      gmmJointMeasure π q.1 id q.2 (boundaryEvent (d := d) ε)) :=
    (Measure.measurable_coe (measurableSet_boundaryEvent (d := d) ε)).comp
      (measurable_gmmJointMeasure_id π d k)
  have hlt : ∀ᵐ q ∂(νW.prod (isotropicMeanMeasure k)),
      gmmJointMeasure π q.1 id q.2 (boundaryEvent (d := d) ε) < ⊤ :=
    Filter.Eventually.of_forall fun q ↦ by
      have : IsProbabilityMeasure (gmmJointMeasure π q.1 id q.2) :=
        isProbabilityMeasure_gmmJointMeasure π q.1 measurable_id q.2
      exact measure_lt_top _ _
  have hbind :
      (gmmMarginalMeasure π νW (isotropicMeanMeasure k)).real (boundaryEvent (d := d) ε) =
      ∫ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
        (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε)
        ∂(νW.prod (isotropicMeanMeasure k)) := by
    rw [measureReal_def, gmmMarginalMeasure_def,
      Measure.bind_apply (measurableSet_boundaryEvent (d := d) ε)
        (measurable_gmmJointMeasure_id π d k).aemeasurable,
      ← integral_toReal hm_ev.aemeasurable hlt]
    rfl
  rw [lpBoundaryRisk_firstCoordClassifier_eq_measureReal _ hp hε
    (ae_snd_gmmMarginalMeasure π νW (isotropicMeanMeasure k)), hbind]
  have hae : (fun q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) ↦
      (gmmJointMeasure π q.1 id q.2).real (boundaryEvent (d := d) ε)) =ᵐ[
      νW.prod (isotropicMeanMeasure k)]
      fun q ↦ lpBoundaryRisk (gmmJointMeasure π q.1 id q.2) p ε firstCoordClassifier :=
    Filter.Eventually.of_forall fun q ↦ by
      have : IsProbabilityMeasure (gmmJointMeasure π q.1 id q.2) :=
        isProbabilityMeasure_gmmJointMeasure π q.1 measurable_id q.2
      exact (lpBoundaryRisk_firstCoordClassifier_eq_measureReal _ hp hε
        (ae_snd_gmmJointMeasure π q.1 measurable_id q.2)).symm
  rw [integral_congr_ae hae]
  exact integral_lpBoundaryRisk_firstCoordClassifier_eq π νW hνW hp hε

/-- Proposition (`\label{propo: example}` in `sample_paper_aj8.tex`), general unit-row matrix law:
with `π = 1 / 2`, `μ ~ N(0, (1 / k) I_k)`, `φ = id`, and any probability law `νW` whose first row
lies on the unit sphere almost surely, the `ℓ_p` boundary risk (`p ≥ 1`) of
`h(x) = binarySign (e₁ᵀ x)` is lower bounded by `phiDiffExpectation ε 1` (independent of `k, d`).
-/
theorem lpBoundaryRisk_gmmMarginalMeasure_firstCoordClassifier_ge {d k : ℕ} [NeZero d] [NeZero k]
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW]
    (hνW : ∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    phiDiffExpectation ε 1 ≤
      lpBoundaryRisk (gmmMarginalMeasure ⟨1 / 2, by norm_num, by norm_num⟩ νW
        (isotropicMeanMeasure k)) p ε firstCoordClassifier := by
  rw [lpBoundaryRisk_gmmMarginalMeasure_firstCoordClassifier_eq _ νW hνW hp hε]
  exact phiDiffExpectation_one_le_div_sqrt hε (NeZero.pos k)

/-- Expected conditional boundary risk version of Proposition `propo: example` for any
unit-first-row matrix law `νW`. -/
theorem integral_lpBoundaryRisk_firstCoordClassifier_ge {d k : ℕ} [NeZero d] [NeZero k]
    (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW]
    (hνW : ∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    phiDiffExpectation ε 1 ≤
      ∫ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure ⟨1 / 2, by norm_num, by norm_num⟩ q.1 id q.2) p ε
          firstCoordClassifier
        ∂(νW.prod (isotropicMeanMeasure k)) := by
  rw [integral_lpBoundaryRisk_firstCoordClassifier_eq _ νW hνW hp hε]
  exact phiDiffExpectation_one_le_div_sqrt hε (NeZero.pos k)

/-- Proposition (`\label{propo: example}` in `sample_paper_aj8.tex`), i.i.d. uniform sphere rows:
exact identity `BR_p(h) = phiDiffExpectation ε (1 / √k)`. -/
theorem lpBoundaryRisk_uniformSphere_firstCoordClassifier_eq {d k : ℕ} [NeZero d] [NeZero k]
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmMarginalMeasure ⟨1 / 2, by norm_num, by norm_num⟩
      (uniformSphereMatrixMeasure d k) (isotropicMeanMeasure k)) p ε firstCoordClassifier =
      phiDiffExpectation ε (1 / Real.sqrt k) := by
  refine lpBoundaryRisk_gmmMarginalMeasure_firstCoordClassifier_eq _
    (uniformSphereMatrixMeasure d k) ?_ hp hε
  filter_upwards [ae_norm_row_uniformSphereMatrixMeasure d k] with W hW
  exact hW 0

/-- Proposition (`\label{propo: example}` in `sample_paper_aj8.tex`), i.i.d. uniform sphere rows:
`phiDiffExpectation ε 1 ≤ BR_p(h)`. -/
theorem lpBoundaryRisk_uniformSphere_firstCoordClassifier_ge {d k : ℕ} [NeZero d] [NeZero k]
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    phiDiffExpectation ε 1 ≤
      lpBoundaryRisk (gmmMarginalMeasure ⟨1 / 2, by norm_num, by norm_num⟩
        (uniformSphereMatrixMeasure d k) (isotropicMeanMeasure k)) p ε firstCoordClassifier := by
  rw [lpBoundaryRisk_uniformSphere_firstCoordClassifier_eq hp hε]
  exact phiDiffExpectation_one_le_div_sqrt hε (NeZero.pos k)

/-- Expected conditional boundary risk version of Proposition `propo: example` for i.i.d. uniform
sphere rows. -/
theorem integral_lpBoundaryRisk_uniformSphere_firstCoordClassifier_ge {d k : ℕ}
    [NeZero d] [NeZero k] {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    phiDiffExpectation ε 1 ≤
      ∫ q : Matrix (Fin d) (Fin k) ℝ × EuclideanSpace ℝ (Fin k),
        lpBoundaryRisk (gmmJointMeasure ⟨1 / 2, by norm_num, by norm_num⟩ q.1 id q.2) p ε
          firstCoordClassifier
        ∂((uniformSphereMatrixMeasure d k).prod (isotropicMeanMeasure k)) := by
  refine integral_lpBoundaryRisk_firstCoordClassifier_ge (uniformSphereMatrixMeasure d k)
    ?_ hp hε
  filter_upwards [ae_norm_row_uniformSphereMatrixMeasure d k] with W hW
  exact hW 0

/-- Existential summary of Proposition `propo: example` (`sample_paper_aj8.tex`): for every
`ε > 0`, there exists a constant `c > 0` depending only on `ε` (independent of `k, d`) such that
for all `d ≥ 1`, `k ≥ 1`, `p ≥ 1`, and any unit-row matrix law `νW` (in particular
`uniformSphereMatrixMeasure d k`), the `ℓ_p` boundary risk of `h(x) = binarySign (e₁ᵀ x)` is at
least `c`. -/
theorem exists_pos_lower_bound_firstCoordClassifier {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {p : ℝ}, 1 ≤ p → ∀ (d k : ℕ) [NeZero d] [NeZero k]
        (νW : Measure (Matrix (Fin d) (Fin k) ℝ)) [IsProbabilityMeasure νW],
        (∀ᵐ W ∂νW, ‖WithLp.toLp 2 (W 0)‖ = 1) →
        c ≤ lpBoundaryRisk (gmmMarginalMeasure ⟨1 / 2, by norm_num, by norm_num⟩ νW
          (isotropicMeanMeasure k)) p ε firstCoordClassifier) ∧
      (∀ {p : ℝ}, 1 ≤ p → ∀ (d k : ℕ) [NeZero d] [NeZero k],
        c ≤ lpBoundaryRisk (gmmMarginalMeasure ⟨1 / 2, by norm_num, by norm_num⟩
          (uniformSphereMatrixMeasure d k) (isotropicMeanMeasure k)) p ε
          firstCoordClassifier) :=
  ⟨phiDiffExpectation ε 1, phiDiffExpectation_pos hε 1,
    fun hp _ _ _ _ νW _ hνW ↦
      lpBoundaryRisk_gmmMarginalMeasure_firstCoordClassifier_ge νW hνW hp hε.le,
    fun hp _ _ _ _ ↦ lpBoundaryRisk_uniformSphere_firstCoordClassifier_ge hp hε.le⟩

end PropositionExample

end Papers.arxiv_2110_11950
