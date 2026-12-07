module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Marchioni, Andriy Enttsel, Mauro
   Mangia, Riccardo Rovatti, Gianluca Setti, "Anomaly Detection based on Compressed Data: an
   Information Theoretic Characterization", arXiv:2110.02579 (v3),
   https://arxiv.org/abs/2110.02579. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance
import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

/-!
# Rate-Distortion Framework and Optimal Gaussian Encoder

This module formalizes Section II (``) and Appendix Lemma 1
(``) of Marchioni, Enttsel, Mangia, Rovatti, and Setti (`arXiv:2110.02579v3`),
under standard Lean axioms:

1. **Mean-squared distortion and rate-distortion functions**: the quadratic distortion functional
   $D = \mathbb{E}[\|x - \hat{x}\|^2]$, its extended-nonnegative lift guarding Bochner integral
   totalization, mutual information in bits, the Markov-kernel rate-distortion function $R(\delta)$,
   and its coupling relaxation.
2. **Gaussian reverse water-filling quantities**: energy-cancellation fractions $\tau_j$, surviving
   fractions $s_j = 1 - \tau_j$, diagonal scaling matrices $T_\theta$ and $S_\theta$, and the
   parametric reverse water-filling rate and distortion formulas.
3. **Optimal Gaussian test-channel encoder**: covariance matrix $\Sigma S_\theta T_\theta$,
   the Markov encoder kernel $\beta \mapsto \mathcal{N}(S_\theta \beta, \Sigma S_\theta T_\theta)$,
   the output marginal law $\hat{x} \sim \mathcal{N}(0, \Sigma S_\theta)$, the Gaussian conditional
   density representation in the strictly positive-variance regime, and exact test-channel
   distortion and mutual information.
4. **Gaussian reverse water-filling converse and exact rate-distortion theorem**: Donsker–Varadhan
   converse bound across arbitrary distortion-constrained couplings, exact evaluation of the
   Gaussian rate-distortion function, and a concrete two-dimensional anisotropic benchmark witness.

## Main declarations

* `Papers.arxiv_2110_02579.meanSqDistortion`,
  `Papers.arxiv_2110_02579.ennMeanSqDistortion`,
  `Papers.arxiv_2110_02579.ennMeanSqDistortion_le_ofReal_iff`,
  `Papers.arxiv_2110_02579.mutualInfoBits`,
  `Papers.arxiv_2110_02579.rateDistortionFun`,
  `Papers.arxiv_2110_02579.couplingRateDistortionFun`,
  `Papers.arxiv_2110_02579.couplingRateDistortionFun_le_rateDistortionFun`.
* `Papers.arxiv_2110_02579.rwfTau`,
  `Papers.arxiv_2110_02579.rwfSurvive`,
  `Papers.arxiv_2110_02579.rwfTauMat`,
  `Papers.arxiv_2110_02579.rwfSurviveMat`,
  `Papers.arxiv_2110_02579.rwfRate`,
  `Papers.arxiv_2110_02579.rwfDistortion`.
* `Papers.arxiv_2110_02579.rdcChannelCov`,
  `Papers.arxiv_2110_02579.rdcEncoderKernel`,
  `Papers.arxiv_2110_02579.rdc_marginal_dist`,
  `Papers.arxiv_2110_02579.rdc_encoder_kernel_eq_withDensity`,
  `Papers.arxiv_2110_02579.rdc_channel_distortion`,
  `Papers.arxiv_2110_02579.rdc_channel_mutualInfoBits`.
* `Papers.arxiv_2110_02579.gaussian_rd_converse`,
  `Papers.arxiv_2110_02579.gaussian_rateDistortionFun_eq`.

## Source correspondence

* `` (`\eqref{eq:distortiondef}`, `\eqref{eq:rate-distortion}`):
  `meanSqDistortion`, `ennMeanSqDistortion`, `ennMeanSqDistortion_le_ofReal_iff`,
  `mutualInfoBits`, `rateDistortionFun`, `couplingRateDistortionFun`.
* `` (`\eqref{eq:GRD-rate}`, `\eqref{eq:GRD-delta}`):
  `rwfTau`, `rwfSurvive`, `rwfTauMat`, `rwfSurviveMat`, `rwfRate`, `rwfDistortion`,
  `gaussian_rd_converse`, `gaussian_rateDistortionFun_eq`.
* `` (`\eqref{eq:Gfokxh}`, `\eqref{eq:Gfenc}`):
  `rdcChannelCov`, `rdcEncoderKernel`, `rdc_marginal_dist`,
  `rdc_encoder_kernel_apply`, `rdc_encoder_kernel_eq_withDensity`,
  `rdc_channel_distortion`, `rdc_channel_mutualInfoBits`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2110_02579

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Pair (n : ℕ) := Vec n × Vec n

/-! ### 1. Mean-Squared Distortion and Rate-Distortion Functions -/

section RateDistortionDefs

/-- Expected squared Euclidean distortion $\mathbb{E}_\rho[\|x - \hat{x}\|^2]$. -/
noncomputable def meanSqDistortion {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ p, ‖p.1 - p.2‖ ^ 2 ∂ρ

/-- Definitional unfolding of `meanSqDistortion`. -/
theorem meanSqDistortion_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    meanSqDistortion ρ = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂ρ := rfl

/-- Expected squared Euclidean distortion is always nonnegative. -/
theorem meanSqDistortion_nonneg {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    0 ≤ meanSqDistortion ρ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-nonnegative expected squared Euclidean distortion
$\int^- \|x - \hat{x}\|^2 \, d\rho(x, \hat{x})$. -/
noncomputable def ennMeanSqDistortion {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂ρ

/-- Definitional unfolding of `ennMeanSqDistortion`. -/
theorem ennMeanSqDistortion_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ennMeanSqDistortion ρ = ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂ρ := rfl

/-- When the squared error is integrable, `ennMeanSqDistortion` equals `ENNReal.ofReal` of
`meanSqDistortion`. -/
theorem ennMeanSqDistortion_eq_ofReal {n : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1 - p.2‖ ^ 2) ρ) :
    ennMeanSqDistortion ρ = ENNReal.ofReal (meanSqDistortion ρ) := by
  rw [ennMeanSqDistortion_def, meanSqDistortion_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Upper bounds on `ennMeanSqDistortion` by `ENNReal.ofReal δ` (`0 ≤ δ`) are equivalent to
integrability of the squared error together with `meanSqDistortion ρ ≤ δ`. -/
theorem ennMeanSqDistortion_le_ofReal_iff {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) {δ : ℝ} (hδ : 0 ≤ δ) :
    ennMeanSqDistortion ρ ≤ ENNReal.ofReal δ ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ 2) ρ ∧ meanSqDistortion ρ ≤ δ := by
  refine ⟨fun h ↦ ?_, fun ⟨hint, hle⟩ ↦ ?_⟩
  · have hlt : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂ρ ≠ ⊤ :=
      ((ennMeanSqDistortion_def ρ ▸ h).trans_lt ENNReal.ofReal_lt_top).ne
    have hint : Integrable (fun p : Pair n ↦ ‖p.1 - p.2‖ ^ 2) ρ :=
      (lintegral_ofReal_ne_top_iff_integrable
        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun _ ↦ sq_nonneg _)).mp hlt
    exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hδ).mp (ennMeanSqDistortion_eq_ofReal hint ▸ h)⟩
  · rw [ennMeanSqDistortion_eq_ofReal hint]
    exact ENNReal.ofReal_le_ofReal hle

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
private lemma ofReal_log_two_pos : 0 < ENNReal.ofReal (Real.log 2) :=
  ENNReal.ofReal_pos.mpr log_two_pos
private lemma ofReal_log_two_ne_top : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Mutual information in bits, $I_{\mathrm{bits}}(\rho) = I(\rho) / \ln 2$. -/
noncomputable def mutualInfoBits {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  InformationTheory.mutualInfo ρ / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `mutualInfoBits`. -/
theorem mutualInfoBits_def {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    mutualInfoBits ρ = InformationTheory.mutualInfo ρ / ENNReal.ofReal (Real.log 2) := rfl

/-- `mutualInfoBits ρ` is finite iff `InformationTheory.mutualInfo ρ` is finite. -/
theorem mutualInfoBits_ne_top_iff {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    mutualInfoBits ρ ≠ ⊤ ↔ InformationTheory.mutualInfo ρ ≠ ⊤ := by
  refine ⟨fun h htop ↦ h ?_, fun h ↦ ENNReal.div_ne_top h ofReal_log_two_pos.ne'⟩
  rw [mutualInfoBits_def, htop, ENNReal.top_div_of_ne_top ofReal_log_two_ne_top]

/-- Real-valued mutual information in bits equals
`(InformationTheory.mutualInfo ρ).toReal / Real.log 2`. -/
theorem toReal_mutualInfoBits {n : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (mutualInfoBits ρ).toReal = (InformationTheory.mutualInfo ρ).toReal / Real.log 2 := by
  rw [mutualInfoBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal log_two_pos.le]

/-- When `InformationTheory.mutualInfo ρ` is finite, `mutualInfoBits ρ` equals
`ENNReal.ofReal ((InformationTheory.mutualInfo ρ).toReal / Real.log 2)`. -/
theorem mutualInfoBits_eq_ofReal {n : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hfin : InformationTheory.mutualInfo ρ ≠ ⊤) :
    mutualInfoBits ρ = ENNReal.ofReal ((InformationTheory.mutualInfo ρ).toReal / Real.log 2) := by
  rw [← ENNReal.ofReal_toReal ((mutualInfoBits_ne_top_iff ρ).mpr hfin), toReal_mutualInfoBits]

/-- Information rate-distortion function $R(\delta) = \inf_{K} I_{\mathrm{bits}}(\mu \otimes_m K)$
over distortion-feasible Markov kernels $K$. -/
noncomputable def rateDistortionFun {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (K : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (_ : ProbabilityTheory.IsMarkovKernel K)
    (_ : ennMeanSqDistortion (μ ⊗ₘ K) ≤ ENNReal.ofReal δ),
    mutualInfoBits (μ ⊗ₘ K)

/-- Definitional unfolding of `rateDistortionFun`. -/
theorem rateDistortionFun_def {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    rateDistortionFun μ δ =
      ⨅ (K : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (_ : ProbabilityTheory.IsMarkovKernel K)
        (_ : ennMeanSqDistortion (μ ⊗ₘ K) ≤ ENNReal.ofReal δ),
        mutualInfoBits (μ ⊗ₘ K) := rfl

/-- Any distortion-feasible Markov kernel upper-bounds `rateDistortionFun`. -/
theorem rateDistortionFun_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (K : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [ProbabilityTheory.IsMarkovKernel K] {δ : ℝ}
    (hdist : ennMeanSqDistortion (μ ⊗ₘ K) ≤ ENNReal.ofReal δ) :
    rateDistortionFun μ δ ≤ mutualInfoBits (μ ⊗ₘ K) :=
  iInf_le_of_le K (iInf_le_of_le inferInstance (iInf_le _ hdist))

/-- Coupling rate-distortion function $\inf_{\rho} I_{\mathrm{bits}}(\rho)$ over distortion-feasible
couplings $\rho$ with first marginal $\mu$. -/
noncomputable def couplingRateDistortionFun {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (_ : IsProbabilityMeasure ρ) (_ : ρ.fst = μ)
    (_ : ennMeanSqDistortion ρ ≤ ENNReal.ofReal δ),
    mutualInfoBits ρ

/-- Definitional unfolding of `couplingRateDistortionFun`. -/
theorem couplingRateDistortionFun_def {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    couplingRateDistortionFun μ δ =
      ⨅ (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (_ : IsProbabilityMeasure ρ) (_ : ρ.fst = μ)
        (_ : ennMeanSqDistortion ρ ≤ ENNReal.ofReal δ),
        mutualInfoBits ρ := rfl

/-- Any uniform lower bound across distortion-feasible couplings lower-bounds
`couplingRateDistortionFun`. -/
theorem le_couplingRateDistortionFun {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (δ : ℝ) {c : ℝ≥0∞}
    (h : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure ρ → ρ.fst = μ → ennMeanSqDistortion ρ ≤ ENNReal.ofReal δ →
      c ≤ mutualInfoBits ρ) :
    c ≤ couplingRateDistortionFun μ δ :=
  le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hfst ↦ le_iInf fun hdist ↦ h ρ hρ hfst hdist

/-- The coupling rate-distortion function never exceeds `rateDistortionFun`. -/
theorem couplingRateDistortionFun_le_rateDistortionFun {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (δ : ℝ) :
    couplingRateDistortionFun μ δ ≤ rateDistortionFun μ δ :=
  le_iInf fun K ↦ le_iInf fun _ ↦ le_iInf fun hdist ↦
    iInf_le_of_le (μ ⊗ₘ K)
      (iInf_le_of_le inferInstance (iInf_le_of_le (Measure.fst_compProd μ K) (iInf_le _ hdist)))

end RateDistortionDefs

/-! ### 2. Gaussian Reverse Water-Filling Quantities -/

section ReverseWaterFilling

/-- Reverse water-filling energy-cancellation fraction $\tau_j = \min\{1, \theta / \lambda_j\}$
(set to $1$ when $\lambda_j \le \theta$). -/
noncomputable def rwfTau {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (j : Fin n) : ℝ :=
  if lam j ≤ θ then 1 else θ / lam j

/-- Definitional unfolding of `rwfTau`. -/
theorem rwfTau_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfTau lam θ = fun j ↦ if lam j ≤ θ then 1 else θ / lam j := rfl

/-- Entrywise evaluation of `rwfTau`. -/
@[simp, grind =]
theorem rwfTau_apply {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (j : Fin n) :
    rwfTau lam θ j = if lam j ≤ θ then 1 else θ / lam j := rfl

/-- Reverse water-filling surviving energy fraction $s_j = 1 - \tau_j$. -/
noncomputable def rwfSurvive {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (j : Fin n) : ℝ :=
  1 - rwfTau lam θ j

/-- Definitional unfolding of `rwfSurvive`. -/
theorem rwfSurvive_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfSurvive lam θ = fun j ↦ 1 - rwfTau lam θ j := rfl

/-- Entrywise evaluation of `rwfSurvive`. -/
@[simp, grind =]
theorem rwfSurvive_apply {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (j : Fin n) :
    rwfSurvive lam θ j = 1 - rwfTau lam θ j := rfl

/-- Diagonal matrix $T_\theta = \mathrm{diag}(\tau_0, \dots, \tau_{n-1})$. -/
noncomputable def rwfTauMat {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (rwfTau lam θ)

/-- Definitional unfolding of `rwfTauMat`. -/
theorem rwfTauMat_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfTauMat lam θ = Matrix.diagonal (rwfTau lam θ) := rfl

/-- Entrywise evaluation of `rwfTauMat`. -/
@[simp, grind =]
theorem rwfTauMat_apply {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (i j : Fin n) :
    rwfTauMat lam θ i j = if i = j then rwfTau lam θ i else 0 :=
  Matrix.diagonal_apply (rwfTau lam θ) i j

/-- Diagonal matrix $S_\theta = I_n - T_\theta = \mathrm{diag}(s_0, \dots, s_{n-1})$. -/
noncomputable def rwfSurviveMat {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (rwfSurvive lam θ)

/-- Definitional unfolding of `rwfSurviveMat`. -/
theorem rwfSurviveMat_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfSurviveMat lam θ = Matrix.diagonal (rwfSurvive lam θ) := rfl

/-- Entrywise evaluation of `rwfSurviveMat`. -/
@[simp, grind =]
theorem rwfSurviveMat_apply {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) (i j : Fin n) :
    rwfSurviveMat lam θ i j = if i = j then rwfSurvive lam θ i else 0 :=
  Matrix.diagonal_apply (rwfSurvive lam θ) i j

/-- Reverse water-filling rate in bits, $-\frac{1}{2} \sum_{j=0}^{n-1} \log_2 \tau_j$. -/
noncomputable def rwfRate {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) : ℝ :=
  -(1 / 2) * ∑ j : Fin n, Real.logb 2 (rwfTau lam θ j)

/-- Definitional unfolding of `rwfRate`. -/
theorem rwfRate_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfRate lam θ = -(1 / 2) * ∑ j : Fin n, Real.logb 2 (rwfTau lam θ j) := rfl

/-- Reverse water-filling distortion $\sum_{j=0}^{n-1} \min\{\theta, \lambda_j\}$. -/
noncomputable def rwfDistortion {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ j : Fin n, min θ (lam j)

/-- Definitional unfolding of `rwfDistortion`. -/
theorem rwfDistortion_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rwfDistortion lam θ = ∑ j : Fin n, min θ (lam j) := rfl

/-- Each cancellation fraction `rwfTau lam θ j` is nonnegative when `0 ≤ θ` and `∀ j, 0 ≤ lam j`. -/
theorem rwfTau_nonneg {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) : 0 ≤ rwfTau lam θ j := by
  rw [rwfTau_apply]; split_ifs with h
  · exact zero_le_one
  · exact div_nonneg hθ (hlam j)

/-- Each cancellation fraction `rwfTau lam θ j` is strictly positive when `0 < θ` and
`∀ j, 0 < lam j`. -/
theorem rwfTau_pos {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j) (j : Fin n) : 0 < rwfTau lam θ j := by
  rw [rwfTau_apply]; split_ifs with h
  · exact zero_lt_one
  · exact div_pos hθ (hlam j)

/-- Each cancellation fraction `rwfTau lam θ j` is at most `1` when `∀ j, 0 ≤ lam j`. -/
theorem rwfTau_le_one {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) : rwfTau lam θ j ≤ 1 := by
  rw [rwfTau_apply]; split_ifs with h
  · exact le_rfl
  · exact div_le_one_of_le₀ (not_le.mp h).le (hlam j)

/-- Each surviving fraction `rwfSurvive lam θ j` is nonnegative when `∀ j, 0 ≤ lam j`. -/
theorem rwfSurvive_nonneg {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) : 0 ≤ rwfSurvive lam θ j :=
  sub_nonneg.mpr (rwfTau_le_one hlam j)

/-- Each surviving fraction `rwfSurvive lam θ j` is at most `1` when `0 ≤ θ` and
`∀ j, 0 ≤ lam j`. -/
theorem rwfSurvive_le_one {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) : rwfSurvive lam θ j ≤ 1 :=
  sub_le_self 1 (rwfTau_nonneg hθ hlam j)

/-- Product identity $\lambda_j \tau_j = \min\{\theta, \lambda_j\}$ when `0 ≤ θ` and
`∀ j, 0 ≤ lam j`. -/
theorem mul_rwfTau_eq_min {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) :
    lam j * rwfTau lam θ j = min θ (lam j) := by
  rcases (hlam j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, min_eq_right (h0 ▸ hθ)]
  · rw [rwfTau_apply]; split_ifs with h
    · rw [mul_one, min_eq_right h]
    · rw [mul_div_cancel₀ _ hpos.ne', min_eq_left (not_le.mp h).le]

/-- Product identity $\lambda_j s_j = \max\{0, \lambda_j - \theta\}$ when `0 ≤ θ` and
`∀ j, 0 ≤ lam j`. -/
theorem mul_rwfSurvive_eq_max {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) :
    lam j * rwfSurvive lam θ j = max 0 (lam j - θ) := by
  rw [rwfSurvive_apply, mul_sub, mul_one, mul_rwfTau_eq_min hθ hlam j]
  rcases le_total (lam j) θ with h | h
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]

/-- Distortion sum identity $\sum_j \min\{\theta, \lambda_j\} = \sum_j \lambda_j \tau_j$. -/
theorem rwfDistortion_eq_sum_mul_tau {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) :
    rwfDistortion lam θ = ∑ j : Fin n, lam j * rwfTau lam θ j := by
  rw [rwfDistortion_def]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_rwfTau_eq_min hθ hlam j).symm

/-- Reverse water-filling distortion is nonnegative when `0 ≤ θ` and `∀ j, 0 ≤ lam j`. -/
theorem rwfDistortion_nonneg {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) : 0 ≤ rwfDistortion lam θ := by
  rw [rwfDistortion_def]; exact Finset.sum_nonneg fun j _ ↦ le_min hθ (hlam j)

/-- Logarithmic ratio form of the reverse water-filling rate,
$-\frac{1}{2} \sum_j \log_2 \tau_j =
\frac{1}{2} \sum_j \log_2(\lambda_j / \min\{\theta, \lambda_j\})$,
for `0 < θ` and `∀ j, 0 < lam j`. -/
theorem rwfRate_eq_sum_logb_min {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j) :
    rwfRate lam θ = (1 / 2) * ∑ j : Fin n, Real.logb 2 (lam j / min θ (lam j)) := by
  rw [rwfRate_def]
  have hsum : ∑ j : Fin n, Real.logb 2 (lam j / min θ (lam j)) =
      -∑ j : Fin n, Real.logb 2 (rwfTau lam θ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.logb_div (hlam j).ne' (lt_min hθ (hlam j)).ne',
      ← mul_rwfTau_eq_min hθ.le (fun i ↦ (hlam i).le) j,
      Real.logb_mul (hlam j).ne' (rwfTau_pos hθ hlam j).ne']
    ring
  rw [hsum]; ring

/-- Reverse water-filling rate is nonnegative when `0 < θ` and `∀ j, 0 < lam j`. -/
theorem rwfRate_nonneg {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j) : 0 ≤ rwfRate lam θ := by
  rw [rwfRate_def]
  have hle : ∑ j : Fin n, Real.logb 2 (rwfTau lam θ j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      Real.logb_nonpos one_lt_two (rwfTau_pos hθ hlam j).le (rwfTau_le_one (fun i ↦ (hlam i).le) j)
  linarith

end ReverseWaterFilling

/-! ### 3. Optimal Gaussian Test-Channel Encoder -/

section TestChannel

private lemma toEuclideanLin_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal]

private lemma dotProduct_mulVec_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    x ⬝ᵥ (Matrix.diagonal d) *ᵥ x = ∑ i : ι, d i * (x.ofLp i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x.ofLp i * (d i * x.ofLp i) = d i * (x.ofLp i) ^ 2; ring

private lemma memLp_two_coord_multivariateGaussian {n : ℕ}
    (m : Vec n) (S : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    MemLp (fun x : Vec n ↦ x.ofLp j) 2 (ProbabilityTheory.multivariateGaussian m S) :=
  (IsGaussian.memLp_two_id).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)

private lemma integrable_coord_sq_multivariateGaussian {n : ℕ}
    (m : Vec n) (S : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Integrable (fun x : Vec n ↦ (x.ofLp j) ^ 2) (ProbabilityTheory.multivariateGaussian m S) :=
  (memLp_two_coord_multivariateGaussian m S j).integrable_sq

private lemma integral_coord_sq_multivariateGaussian_diagonal {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (j : Fin n) :
    ∫ x : Vec n, (x.ofLp j) ^ 2 ∂
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) = lam j := by
  have hvar := variance_eval_multivariateGaussian (μ := 0) (Matrix.PosSemidef.diagonal hlam) j
  rw [Matrix.diagonal_apply_eq,
    variance_eq_sub (memLp_two_coord_multivariateGaussian 0 (Matrix.diagonal lam) j),
    TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
  simpa using hvar

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

private lemma smul_diagonal {ι : Type*} [DecidableEq ι] (c : ℝ) (d : ι → ℝ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Conditional covariance matrix $\Sigma S_\theta T_\theta$ of the optimal Gaussian test-channel
encoder. -/
noncomputable def rdcChannelCov {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal lam * rwfSurviveMat lam θ * rwfTauMat lam θ

/-- Definitional unfolding of `rdcChannelCov`. -/
theorem rdcChannelCov_def {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rdcChannelCov lam θ = Matrix.diagonal lam * rwfSurviveMat lam θ * rwfTauMat lam θ := rfl

/-- Diagonal entry expansion of `rdcChannelCov`. -/
theorem rdcChannelCov_eq_diagonal {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    rdcChannelCov lam θ =
      Matrix.diagonal (fun j ↦ lam j * rwfSurvive lam θ j * rwfTau lam θ j) := by
  rw [rdcChannelCov_def, rwfSurviveMat_def, rwfTauMat_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

/-- Simplified form $\Sigma S_\theta T_\theta = \theta S_\theta$ for `0 ≤ θ` and
`∀ j, 0 ≤ lam j`. -/
theorem rdcChannelCov_eq_smul_survive {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) :
    rdcChannelCov lam θ = θ • rwfSurviveMat lam θ := by
  rw [rdcChannelCov_eq_diagonal, rwfSurviveMat_def]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rcases (hlam i).eq_or_lt with h0 | hpos
    · rw [rwfTau_apply]; split_ifs with h
      · simp [rwfSurvive_apply, h]
      · exact absurd (h0 ▸ hθ) h
    · rw [rwfTau_apply]; split_ifs with h
      · simp [rwfSurvive_apply, h]
      · field_simp [hpos.ne']
  · simp [hij]

/-- The test-channel conditional covariance matrix is positive semidefinite when `0 ≤ θ` and
`∀ j, 0 ≤ lam j`. -/
theorem rdcChannelCov_posSemidef {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) : (rdcChannelCov lam θ).PosSemidef := by
  rw [rdcChannelCov_eq_smul_survive hθ hlam, rwfSurviveMat_def, smul_diagonal]
  exact Matrix.PosSemidef.diagonal fun j ↦ mul_nonneg hθ (rwfSurvive_nonneg hlam j)

/-- The test-channel conditional covariance matrix is positive definite in the low-distortion
regime `0 < θ` and `∀ j, θ < lam j`. -/
theorem rdcChannelCov_posDef {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, θ < lam j) : (rdcChannelCov lam θ).PosDef := by
  rw [rdcChannelCov_eq_smul_survive hθ.le (fun j ↦ (hθ.trans (hlam j)).le),
    rwfSurviveMat_def, smul_diagonal]
  refine Matrix.PosDef.diagonal fun j ↦ mul_pos hθ ?_
  rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with h
  · exact absurd (hlam j) (not_lt.mpr h)
  · rw [sub_pos, div_lt_one (hθ.trans (hlam j))]; exact hlam j

/-- Optimal Gaussian reverse water-filling test-channel Markov kernel sending
$\beta \in \mathbb{R}^n$ to $\mathcal{N}(S_\theta \beta, \Sigma S_\theta T_\theta)$. -/
noncomputable def rdcEncoderKernel {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun β := ProbabilityTheory.multivariateGaussian
    ((rwfSurviveMat lam θ).toEuclideanLin β) (rdcChannelCov lam θ)
  measurable' := ProbabilityTheory.measurable_multivariateGaussian.comp
    ((rwfSurviveMat lam θ).toEuclideanLin.toContinuousLinearMap.measurable.prodMk
      measurable_const)

/-- `rdcEncoderKernel lam θ` is a Markov kernel. -/
instance isMarkovKernel_rdcEncoderKernel {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (rdcEncoderKernel lam θ) where
  isProbabilityMeasure _ := by
    change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _); infer_instance

/-- Pointwise evaluation of `rdcEncoderKernel`. -/
@[simp, grind =]
theorem rdc_encoder_kernel_apply {n : ℕ} (lam : Fin n → ℝ) (θ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    rdcEncoderKernel lam θ β =
      ProbabilityTheory.multivariateGaussian
        ((rwfSurviveMat lam θ).toEuclideanLin β) (rdcChannelCov lam θ) := rfl

/-- Marginal distribution of the reconstructed signal under the optimal Gaussian test channel:
if $x \sim \mathcal{N}(0, \Sigma)$ and
$\hat{x} \mid x \sim \mathcal{N}(S_\theta x, \Sigma S_\theta T_\theta)$,
then $\hat{x} \sim \mathcal{N}(0, \Sigma S_\theta)$. -/
theorem rdc_marginal_dist {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) :
    (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) ⊗ₘ
      rdcEncoderKernel lam θ).snd =
      ProbabilityTheory.multivariateGaussian 0
        (Matrix.diagonal lam * rwfSurviveMat lam θ) := by
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)
  set κ := rdcEncoderKernel lam θ
  set S := rwfSurviveMat lam θ
  set covOut := Matrix.diagonal lam * S
  have hcovOut_eq : covOut = Matrix.diagonal (fun j ↦ lam j * rwfSurvive lam θ j) := by
    rw [show covOut = Matrix.diagonal lam * rwfSurviveMat lam θ from rfl,
      rwfSurviveMat_def, Matrix.diagonal_mul_diagonal]
  have hcovOut_psd : covOut.PosSemidef := by
    rw [hcovOut_eq]
    exact Matrix.PosSemidef.diagonal fun j ↦ mul_nonneg (hlam j) (rwfSurvive_nonneg hlam j)
  apply Measure.ext_of_charFun; ext t
  have hint_exp : Integrable (fun p : Pair n ↦ Complex.exp (⟪p.2, t⟫ * Complex.I)) (μ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hchar_snd : charFun ((μ ⊗ₘ κ).snd) t = ∫ x, charFun (κ x) t ∂μ := by
    rw [Measure.snd, charFun_apply, integral_map measurable_snd.aemeasurable (by fun_prop),
      Measure.integral_compProd hint_exp]; rfl
  have hinner_symm : ∀ x : Vec n, ⟪t, S.toEuclideanLin x⟫ = ⟪x, S.toEuclideanLin t⟫ := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, S, rwfSurviveMat_def,
      toEuclideanLin_diagonal_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hchar_kx : ∀ x : Vec n, charFun (κ x) t =
      Complex.exp (⟪x, S.toEuclideanLin t⟫ * Complex.I) *
        Complex.exp (-((t ⬝ᵥ (rdcChannelCov lam θ) *ᵥ t : ℝ) : ℂ) / 2) := fun x ↦ by
    rw [rdc_encoder_kernel_apply, charFun_multivariateGaussian (rdcChannelCov_posSemidef hθ hlam),
      hinner_symm, sub_eq_add_neg, Complex.exp_add, neg_div]
  rw [hchar_snd]; simp_rw [hchar_kx]; rw [integral_mul_const]
  change charFun μ (S.toEuclideanLin t) * _ = _
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.diagonal hlam),
    charFun_multivariateGaussian hcovOut_psd]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hquad : (S.toEuclideanLin t) ⬝ᵥ (Matrix.diagonal lam) *ᵥ (S.toEuclideanLin t) +
      t ⬝ᵥ (rdcChannelCov lam θ) *ᵥ t = t ⬝ᵥ covOut *ᵥ t := by
    rw [hcovOut_eq, rdcChannelCov_eq_diagonal, dotProduct_mulVec_diagonal,
      dotProduct_mulVec_diagonal, dotProduct_mulVec_diagonal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [S, rwfSurviveMat_def, toEuclideanLin_diagonal_apply, rwfSurvive_apply]; ring
  have hquadC : (((S.toEuclideanLin t) ⬝ᵥ (Matrix.diagonal lam) *ᵥ (S.toEuclideanLin t) : ℝ) : ℂ) +
      ((t ⬝ᵥ (rdcChannelCov lam θ) *ᵥ t : ℝ) : ℂ) = ((t ⬝ᵥ covOut *ᵥ t : ℝ) : ℂ) := by
    exact_mod_cast hquad
  linear_combination -hquadC / 2

/-- Density presentation of the optimal Gaussian test-channel encoder in the strictly
positive-variance regime `0 < θ` and `∀ j, θ < lam j`. -/
theorem rdc_encoder_kernel_eq_withDensity {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, θ < lam j) (β : EuclideanSpace ℝ (Fin n)) :
    rdcEncoderKernel lam θ β =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF
          ((rwfSurviveMat lam θ).toEuclideanLin β) (rdcChannelCov lam θ)) := by
  rw [rdc_encoder_kernel_apply,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (rdcChannelCov_posDef hθ hlam)]

/-- Expected squared distortion of the optimal Gaussian test channel equals
`rwfDistortion lam θ`. -/
theorem rdc_channel_distortion {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hlam : ∀ j, 0 ≤ lam j) :
    ennMeanSqDistortion
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) ⊗ₘ
          rdcEncoderKernel lam θ) =
      ENNReal.ofReal (rwfDistortion lam θ) ∧
      meanSqDistortion
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) ⊗ₘ
          rdcEncoderKernel lam θ) =
      rwfDistortion lam θ := by
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)
  set κ := rdcEncoderKernel lam θ
  have hinner_eq : ∀ x : Vec n, ∫ y, ‖x - y‖ ^ 2 ∂(κ x) =
      ∑ j : Fin n, ((rwfTau lam θ j) ^ 2 * (x.ofLp j) ^ 2 +
        lam j * rwfSurvive lam θ j * rwfTau lam θ j) := fun x ↦ by
    have hrev : (fun y : Vec n ↦ ‖x - y‖ ^ 2) = fun y ↦ ‖y - x‖ ^ 2 :=
      funext fun y ↦ by rw [norm_sub_rev]
    dsimp only [κ]
    rw [hrev, rdc_encoder_kernel_apply,
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        _ IsGaussian.memLp_two_id x,
      integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ (rdcChannelCov_posSemidef hθ hlam),
      EuclideanSpace.real_norm_sq_eq, rdcChannelCov_eq_diagonal, Matrix.trace_diagonal,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, rwfSurviveMat_def, toEuclideanLin_diagonal_apply, rwfSurvive_apply]
    ring
  have hinner_int : ∀ x : Vec n, Integrable (fun y : Vec n ↦ ‖x - y‖ ^ 2) (κ x) := fun x ↦ by
    dsimp only [κ]; rw [rdc_encoder_kernel_apply]
    have hsub : MemLp (fun y : Vec n ↦ x - y) 2
        (ProbabilityTheory.multivariateGaussian
          ((rwfSurviveMat lam θ).toEuclideanLin x) (rdcChannelCov lam θ)) :=
      (memLp_const x).sub IsGaussian.memLp_two_id
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hterm_int : ∀ j : Fin n, Integrable (fun x : Vec n ↦
      (rwfTau lam θ j) ^ 2 * (x.ofLp j) ^ 2 + lam j * rwfSurvive lam θ j * rwfTau lam θ j) μ :=
    fun j ↦ ((integrable_coord_sq_multivariateGaussian 0 (Matrix.diagonal lam) j).const_mul _).add
      (integrable_const _)
  have houter_int : Integrable (fun x : Vec n ↦ ∫ y, ‖x - y‖ ^ 2 ∂(κ x)) μ := by
    simp_rw [hinner_eq]; exact integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
  have houter_val : ∫ x, (∫ y, ‖x - y‖ ^ 2 ∂(κ x)) ∂μ = rwfDistortion lam θ := by
    simp_rw [hinner_eq]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j, rwfDistortion_eq_sum_mul_tau hθ hlam]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add
        ((integrable_coord_sq_multivariateGaussian 0 (Matrix.diagonal lam) j).const_mul _)
        (integrable_const _),
      integral_const_mul, integral_coord_sq_multivariateGaussian_diagonal hlam j,
      integral_const, probReal_univ, smul_eq_mul, one_mul, rwfSurvive_apply]
    ring
  have henn : ennMeanSqDistortion (μ ⊗ₘ κ) = ENNReal.ofReal (rwfDistortion lam θ) := by
    rw [ennMeanSqDistortion_def,
      Measure.lintegral_compProd (f := fun p : Pair n ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (by fun_prop))]
    simp_rw [fun x ↦ (ofReal_integral_eq_lintegral_ofReal (hinner_int x)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm]
    rw [← ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _), houter_val]
  refine ⟨henn, ?_⟩
  have hjoint_int : Integrable (fun p : Pair n ↦ ‖p.1 - p.2‖ ^ 2) (μ ⊗ₘ κ) :=
    ((ennMeanSqDistortion_le_ofReal_iff (μ ⊗ₘ κ) (rwfDistortion_nonneg hθ hlam)).mp henn.le).1
  rw [meanSqDistortion_def, Measure.integral_compProd hjoint_int, houter_val]

end TestChannel

/-! ### 4. Gaussian Reverse Water-Filling Converse and Exact Rate-Distortion Theorem -/

section ConverseAndMain

private lemma multivariateGaussian_diagonal_eq_map_pi {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) :
    ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) =
      (Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal 0 (lam j).toNNReal).map
        (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun; ext t
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.diagonal hlam), charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub,
    dotProduct_mulVec_diagonal, Complex.ofReal_sum]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.coe_toNNReal _ (hlam j)]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]

private lemma integrable_and_integral_exp_tilt_1d {lam_j mu_j y_j : ℝ}
    (hlam : 0 < lam_j) (hmu : 0 < mu_j) :
    Integrable (fun t : ℝ ↦
        Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j)))
      (ProbabilityTheory.gaussianReal 0 lam_j.toNNReal) ∧
      ∫ t : ℝ, Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j))
        ∂(ProbabilityTheory.gaussianReal 0 lam_j.toNNReal) = Real.sqrt (mu_j / lam_j) := by
  set v_lam : ℝ≥0 := lam_j.toNNReal
  set v_mu : ℝ≥0 := mu_j.toNNReal
  have hv_lam_ne : v_lam ≠ 0 := fun h0 ↦ by
    have : (v_lam : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith [Real.coe_toNNReal lam_j hlam.le]
  have hv_mu_ne : v_mu ≠ 0 := fun h0 ↦ by
    have : (v_mu : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith [Real.coe_toNNReal mu_j hmu.le]
  have hpt : ∀ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 v_lam t *
        Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j)) =
      Real.sqrt (mu_j / lam_j) * ProbabilityTheory.gaussianPDFReal y_j v_mu t := fun t ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal lam_j hlam.le, Real.coe_toNNReal mu_j hmu.le, sub_zero]
    have hexp : Real.exp (-t ^ 2 / (2 * lam_j)) *
        Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j)) =
        Real.exp (-(t - y_j) ^ 2 / (2 * mu_j)) := by rw [← Real.exp_add]; congr 1; ring
    have hconst : (Real.sqrt (2 * Real.pi * lam_j))⁻¹ =
        Real.sqrt (mu_j / lam_j) * (Real.sqrt (2 * Real.pi * mu_j))⁻¹ := by
      rw [Real.sqrt_div hmu.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, mul_inv]
      have hsq_lam : Real.sqrt lam_j ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have hsq_mu : Real.sqrt mu_j ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
      have hsq_pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_lam, hsq_mu, hsq_pi]
    rw [mul_assoc, hexp, hconst, mul_assoc]
  have hint_vol : Integrable (fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v_lam t *
      Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j))) volume := by
    simp_rw [hpt]; exact (ProbabilityTheory.integrable_gaussianPDFReal y_j v_mu).const_mul _
  have hint : Integrable (fun t : ℝ ↦ Real.exp (t ^ 2 / (2 * lam_j) - (t - y_j) ^ 2 / (2 * mu_j)))
      (ProbabilityTheory.gaussianReal 0 v_lam) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_lam_ne]
    simpa [smul_eq_mul] using hint_vol
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_lam_ne]
  simp_rw [smul_eq_mul, hpt]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one y_j hv_mu_ne, mul_one]

private lemma integrable_and_integral_fst_coord_sq {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {ρ : Measure (Pair n)}
    (hfst : ρ.fst = ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)) (j : Fin n) :
    Integrable (fun p : Pair n ↦ (p.1.ofLp j) ^ 2) ρ ∧
      ∫ p : Pair n, (p.1.ofLp j) ^ 2 ∂ρ = lam j := by
  have h1 := integrable_coord_sq_multivariateGaussian 0 (Matrix.diagonal lam) j
  have h2 := integral_coord_sq_multivariateGaussian_diagonal hlam j
  rw [← hfst, Measure.fst] at h1 h2
  refine ⟨(integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp h1, ?_⟩
  rwa [integral_map measurable_fst.aemeasurable (by fun_prop)] at h2

/-- Converse bound for Gaussian reverse water-filling: for `0 < θ` and `∀ j, 0 < lam j`, any
joint probability measure `ρ` with first marginal `multivariateGaussian 0 (Matrix.diagonal lam)`
and `ennMeanSqDistortion ρ ≤ ENNReal.ofReal (rwfDistortion lam θ)` satisfies
`ENNReal.ofReal (rwfRate lam θ) ≤ mutualInfoBits ρ`. -/
theorem gaussian_rd_converse {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j)
    (ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam))
    (hdist : ennMeanSqDistortion ρ ≤ ENNReal.ofReal (rwfDistortion lam θ)) :
    ENNReal.ofReal (rwfRate lam θ) ≤ mutualInfoBits ρ := by
  have hlam0 : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  obtain ⟨hint_sq, hmean_sq⟩ :=
    (ennMeanSqDistortion_le_ofReal_iff ρ (rwfDistortion_nonneg hθ.le hlam0)).mp hdist
  let D : Fin n → ℝ := fun j ↦ ∫ p, (p.1.ofLp j - p.2.ofLp j) ^ 2 ∂ρ
  let μ_val : Fin n → ℝ := fun j ↦ min θ (lam j)
  have hμ_pos : ∀ j : Fin n, 0 < μ_val j := fun j ↦ lt_min hθ (hlam j)
  have hint_coord_ρ : ∀ j : Fin n,
      Integrable (fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2) ρ := fun j ↦ by
    refine hint_sq.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ (p.1.ofLp i - p.2.ofLp i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hD_sum : ∑ j : Fin n, D j ≤ ∑ j : Fin n, μ_val j := by
    have hsum : ∑ j : Fin n, D j = meanSqDistortion ρ := by
      rw [meanSqDistortion_def]; dsimp only [D]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_coord_ρ j]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rwa [hsum]
  let g : Vec n → Vec n :=
    fun y ↦ WithLp.toLp 2 (fun j : Fin n ↦ if lam j < D j then 0 else y.ofLp j)
  have hg_meas : Measurable g := by
    refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    simp only; split_ifs
    · exact measurable_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
  let ρ' := ρ.map (Prod.map id g)
  have hfst' : ρ'.fst = ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap hg_meas),
      show Prod.fst ∘ Prod.map (id : Vec n → _) g = Prod.fst from rfl, ← Measure.fst, hfst]
  have hint_coord_ρ' : ∀ j : Fin n,
      Integrable (fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2) ρ' := fun j ↦ by
    rw [integrable_map_measure (by fun_prop) (measurable_id.prodMap hg_meas).aemeasurable]
    by_cases h : lam j < D j
    · have hcomp : ((fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2) ∘ Prod.map id g) =
          fun p : Pair n ↦ (p.1.ofLp j) ^ 2 := by ext p; simp [g, h]
      rw [hcomp]; exact (integrable_and_integral_fst_coord_sq hlam0 hfst j).1
    · have hcomp : ((fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2) ∘ Prod.map id g) =
          fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2 := by ext p; simp [g, h]
      rw [hcomp]; exact hint_coord_ρ j
  let D' : Fin n → ℝ := fun j ↦ ∫ p, (p.1.ofLp j - p.2.ofLp j) ^ 2 ∂ρ'
  have hD'_eq : ∀ j : Fin n, D' j = min (D j) (lam j) := fun j ↦ by
    dsimp only [D']
    rw [integral_map (measurable_id.prodMap hg_meas).aemeasurable (by fun_prop)]
    by_cases h : lam j < D j
    · have hfun : (fun p : Pair n ↦
          ((Prod.map id g p).1.ofLp j - (Prod.map id g p).2.ofLp j) ^ 2) =
          fun p : Pair n ↦ (p.1.ofLp j) ^ 2 := by ext p; simp [g, h]
      rw [hfun, (integrable_and_integral_fst_coord_sq hlam0 hfst j).2, min_eq_right h.le]
    · have hfun : (fun p : Pair n ↦
          ((Prod.map id g p).1.ofLp j - (Prod.map id g p).2.ofLp j) ^ 2) =
          fun p : Pair n ↦ (p.1.ofLp j - p.2.ofLp j) ^ 2 := by ext p; simp [g, h]
      rw [hfun, min_eq_left (not_lt.mp h)]
  have hsum_gap : 0 ≤ ∑ j : Fin n, (1 - D' j / μ_val j) := by
    have hterm : ∀ j : Fin n, (μ_val j - D j) / θ ≤ 1 - D' j / μ_val j := fun j ↦ by
      have hD'_le_D : D' j ≤ D j := by rw [hD'_eq j]; exact min_le_left _ _
      have hD'_le_lam : D' j ≤ lam j := by rw [hD'_eq j]; exact min_le_right _ _
      rw [show 1 - D' j / μ_val j = (μ_val j - D' j) / μ_val j by field_simp [(hμ_pos j).ne']]
      dsimp only [μ_val]; rcases le_total (lam j) θ with hle | hle
      · rw [min_eq_right hle]
        calc (lam j - D j) / θ ≤ (lam j - D' j) / θ :=
              div_le_div_of_nonneg_right (by linarith) hθ.le
          _ ≤ (lam j - D' j) / lam j :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hD'_le_lam) (hlam j) hle
      · rw [min_eq_left hle]; exact div_le_div_of_nonneg_right (by linarith) hθ.le
    calc (0 : ℝ) ≤ (∑ j : Fin n, μ_val j - ∑ j : Fin n, D j) / θ :=
          div_nonneg (sub_nonneg.mpr hD_sum) hθ.le
      _ = ∑ j : Fin n, (μ_val j - D j) / θ := by rw [← Finset.sum_sub_distrib, Finset.sum_div]
      _ ≤ ∑ j : Fin n, (1 - D' j / μ_val j) := Finset.sum_le_sum fun j _ ↦ hterm j
  let f : Pair n → ℝ := fun p ↦
    ∑ j : Fin n, ((p.1.ofLp j) ^ 2 / (2 * lam j) - (p.1.ofLp j - p.2.ofLp j) ^ 2 / (2 * μ_val j))
  have hf_term_int : ∀ j : Fin n, Integrable (fun p : Pair n ↦
      (p.1.ofLp j) ^ 2 / (2 * lam j) - (p.1.ofLp j - p.2.ofLp j) ^ 2 / (2 * μ_val j)) ρ' :=
    fun j ↦ ((integrable_and_integral_fst_coord_sq hlam0 hfst' j).1.div_const _).sub
      ((hint_coord_ρ' j).div_const _)
  have hf_int : Integrable f ρ' := integrable_finsetSum Finset.univ fun j _ ↦ hf_term_int j
  have hf_integral : ∫ p, f p ∂ρ' = (1 / 2) * ∑ j : Fin n, (1 - D' j / μ_val j) := by
    dsimp only [f]; rw [integral_finsetSum Finset.univ fun j _ ↦ hf_term_int j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub ((integrable_and_integral_fst_coord_sq hlam0 hfst' j).1.div_const _)
        ((hint_coord_ρ' j).div_const _),
      integral_div, integral_div, (integrable_and_integral_fst_coord_sq hlam0 hfst' j).2]
    change lam j / (2 * lam j) - D' j / (2 * μ_val j) = 1 / 2 * (1 - D' j / μ_val j)
    field_simp [(hlam j).ne', (hμ_pos j).ne']
  have hinner_exp : ∀ y : Vec n, Integrable (fun x : Vec n ↦ Real.exp (f (x, y))) ρ'.fst ∧
      ∫ x : Vec n, Real.exp (f (x, y)) ∂ρ'.fst = ∏ j : Fin n, Real.sqrt (rwfTau lam θ j) :=
    fun y ↦ by
      rw [hfst', multivariateGaussian_diagonal_eq_map_pi hlam0]
      have hexp_prod : ∀ u : Fin n → ℝ, Real.exp (f (WithLp.toLp 2 u, y)) =
          ∏ j : Fin n, Real.exp (u j ^ 2 / (2 * lam j) -
            (u j - y.ofLp j) ^ 2 / (2 * μ_val j)) := fun u ↦ by dsimp only [f]; rw [Real.exp_sum]
      have h1d := fun j : Fin n ↦
        integrable_and_integral_exp_tilt_1d (hlam j) (hμ_pos j) (y_j := y.ofLp j)
      have htolp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) :=
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
      have hmap_int : Integrable (fun x : Vec n ↦ Real.exp (f (x, y)))
          ((Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal 0 (lam j).toNNReal).map
            (WithLp.toLp 2)) := by
        rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
          htolp.aemeasurable]
        simpa only [Function.comp_def, hexp_prod] using
          Integrable.fintype_prod fun j ↦ (h1d j).1
      refine ⟨hmap_int, ?_⟩
      rw [integral_map htolp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      simp_rw [hexp_prod]
      rw [integral_fintype_prod_eq_prod
        (fun j t ↦ Real.exp (t ^ 2 / (2 * lam j) - (t - y.ofLp j) ^ 2 / (2 * μ_val j)))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [(h1d j).2]; congr 1; dsimp only [μ_val]
      rw [← mul_rwfTau_eq_min hθ.le hlam0 j, mul_div_cancel_left₀ _ (hlam j).ne']
  have hef_prod_int : Integrable (fun p ↦ Real.exp (f p)) (ρ'.fst.prod ρ'.snd) := by
    rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨ae_of_all _ fun y ↦ (hinner_exp y).1, ?_⟩
    have hconst_fn : (fun y : Vec n ↦ ∫ x, ‖Real.exp (f (x, y))‖ ∂ρ'.fst) =
        fun _ ↦ ∏ j : Fin n, Real.sqrt (rwfTau lam θ j) := funext fun y ↦ by
      simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact (hinner_exp y).2
    rw [hconst_fn]; exact integrable_const _
  have hlog_prod : Real.log (∫ p, Real.exp (f p) ∂(ρ'.fst.prod ρ'.snd)) =
      (1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j) := by
    have hef_prod : ∫ p, Real.exp (f p) ∂(ρ'.fst.prod ρ'.snd) =
        ∏ j : Fin n, Real.sqrt (rwfTau lam θ j) := by
      rw [integral_prod_symm _ hef_prod_int]
      simp_rw [(hinner_exp _).2]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hef_prod, Real.log_prod fun j _ ↦ (Real.sqrt_pos.mpr (rwfTau_pos hθ hlam j)).ne',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_sqrt (rwfTau_nonneg hθ.le hlam0 j)]; ring
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ') (ν := ρ'.fst.prod ρ'.snd) hf_int hef_prod_int
  rw [← InformationTheory.mutualInfo_def] at hdv
  have hbound : -(1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j) ≤
      ∫ p, f p ∂ρ' - Real.log (∫ p, Real.exp (f p) ∂(ρ'.fst.prod ρ'.snd)) := by
    rw [hf_integral, hlog_prod]; linarith
  have hmi_nats : ENNReal.ofReal (-(1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j)) ≤
      InformationTheory.mutualInfo ρ := (ENNReal.ofReal_le_ofReal hbound).trans
    (hdv.trans (InformationTheory.mutualInfo_map_prodMap_le ρ measurable_id hg_meas))
  rw [mutualInfoBits_def, rwfRate_def,
    show -(1 / 2) * ∑ j : Fin n, Real.logb 2 (rwfTau lam θ j) =
      (-(1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j)) / Real.log 2 by
      simp only [Real.logb, ← Finset.sum_div]; ring,
    ENNReal.ofReal_div_of_pos log_two_pos]
  exact ENNReal.div_le_div_right hmi_nats _

private lemma lintegral_klDiv_rdc_sub {n m : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam0 : ∀ j, 0 ≤ lam j) (idx : Fin m → Fin n)
    (hgt : ∀ k : Fin m, θ < lam (idx k))
    (κJ : ProbabilityTheory.Kernel (Vec n) (Vec m))
    (hκJ_apply : ∀ β : Vec n, κJ β = ProbabilityTheory.multivariateGaussian
      ((rwfSurviveMat (fun k ↦ lam (idx k)) θ).toEuclideanLin
        (WithLp.toLp 2 (fun k ↦ β.ofLp (idx k))))
      (rdcChannelCov (fun k ↦ lam (idx k)) θ)) :
    ∫⁻ β, InformationTheory.klDiv (κJ β)
        (ProbabilityTheory.multivariateGaussian 0
          (Matrix.diagonal (fun k ↦ lam (idx k)) * rwfSurviveMat (fun k ↦ lam (idx k)) θ))
        ∂(ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)) =
      ENNReal.ofReal (-(1 / 2) * ∑ k : Fin m, Real.log (rwfTau (fun k ↦ lam (idx k)) θ k)) := by
  let lamJ : Fin m → ℝ := fun k ↦ lam (idx k)
  let rest : Vec n → Vec m := fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ x.ofLp (idx k))
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)
  have hlamJ_pos : ∀ k : Fin m, 0 < lamJ k := fun k ↦ hθ.trans (hgt k)
  have hlamJ0 : ∀ k : Fin m, 0 ≤ lamJ k := fun k ↦ (hlamJ_pos k).le
  have hCJ_pd : (rdcChannelCov lamJ θ).PosDef := rdcChannelCov_posDef hθ hgt
  set covY : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal lamJ * rwfSurviveMat lamJ θ
  have hcovY_eq : covY = Matrix.diagonal (fun k ↦ lamJ k * rwfSurvive lamJ θ k) := by
    rw [show covY = Matrix.diagonal lamJ * rwfSurviveMat lamJ θ from rfl,
      rwfSurviveMat_def, Matrix.diagonal_mul_diagonal]
  have hcovY_pos : ∀ k : Fin m, 0 < lamJ k * rwfSurvive lamJ θ k := fun k ↦ by
    refine mul_pos (hlamJ_pos k) ?_
    rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with hle
    · exact absurd (hgt k) (not_lt.mpr hle)
    · rw [sub_pos, div_lt_one (hlamJ_pos k)]; exact hgt k
  have hcovY_pd : covY.PosDef := by rw [hcovY_eq]; exact Matrix.PosDef.diagonal hcovY_pos
  have hcovY_inv : covY⁻¹ = Matrix.diagonal (fun k ↦ (lamJ k * rwfSurvive lamJ θ k)⁻¹) := by
    rw [hcovY_eq]; exact inv_diagonal_of_ne_zero fun k ↦ (hcovY_pos k).ne'
  have hlog_det : Real.log (covY.det / (rdcChannelCov lamJ θ).det) =
      -∑ k : Fin m, Real.log (rwfTau lamJ θ k) := by
    have hdet : covY.det / (rdcChannelCov lamJ θ).det = ∏ k : Fin m, (rwfTau lamJ θ k)⁻¹ := by
      rw [hcovY_eq, rdcChannelCov_eq_diagonal, Matrix.det_diagonal, Matrix.det_diagonal,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsk : rwfSurvive lamJ θ k ≠ 0 := right_ne_zero_of_mul (hcovY_pos k).ne'
      field_simp [hsk, (hlamJ_pos k).ne', (rwfTau_pos hθ hlamJ_pos k).ne']
    rw [hdet, Real.log_prod fun k _ ↦ inv_ne_zero (rwfTau_pos hθ hlamJ_pos k).ne',
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Real.log_inv _
  have htrace_prod : (covY⁻¹ * rdcChannelCov lamJ θ).trace = ∑ k : Fin m, rwfTau lamJ θ k := by
    rw [hcovY_inv, rdcChannelCov_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : rwfSurvive lamJ θ k ≠ 0 := right_ne_zero_of_mul (hcovY_pos k).ne'
    field_simp [hsk, (hlamJ_pos k).ne']
  have hquad_eval : ∀ β : Vec n, ⟪0 - (rwfSurviveMat lamJ θ).toEuclideanLin (rest β),
      covY⁻¹.toEuclideanLin (0 - (rwfSurviveMat lamJ θ).toEuclideanLin (rest β))⟫ =
      ∑ k : Fin m, (rwfSurvive lamJ θ k / lamJ k) * (β.ofLp (idx k)) ^ 2 := fun β ↦ by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hcovY_inv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rwfSurviveMat_def,
      toEuclideanLin_diagonal_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : rwfSurvive lamJ θ k ≠ 0 := right_ne_zero_of_mul (hcovY_pos k).ne'
    dsimp only [rest, WithLp.ofLp_toLp]; field_simp [hsk, (hlamJ_pos k).ne']
  set g : Vec n → ℝ := fun β ↦
    2⁻¹ * (Real.log (covY.det / (rdcChannelCov lamJ θ).det) - (Fintype.card (Fin m) : ℝ) +
      (covY⁻¹ * rdcChannelCov lamJ θ).trace +
      ⟪0 - (rwfSurviveMat lamJ θ).toEuclideanLin (rest β),
        covY⁻¹.toEuclideanLin (0 - (rwfSurviveMat lamJ θ).toEuclideanLin (rest β))⟫)
  have hg_nonneg : ∀ β : Vec n, 0 ≤ g β := fun β ↦ by
    dsimp only [g]; rw [hlog_det, htrace_prod, hquad_eval, Fintype.card_fin]
    have hcard : (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    have hlog_le := Real.log_le_sub_one_of_pos (rwfTau_pos hθ hlamJ_pos k)
    have hsq_nonneg : 0 ≤ rwfSurvive lamJ θ k / lamJ k * (β.ofLp (idx k)) ^ 2 :=
      mul_nonneg (div_nonneg (rwfSurvive_nonneg hlamJ0 k) (hlamJ0 k)) (sq_nonneg _)
    linarith
  have hg_term_int : ∀ k : Fin m,
      Integrable (fun β : Vec n ↦ (rwfSurvive lamJ θ k / lamJ k) * (β.ofLp (idx k)) ^ 2) μ :=
    fun k ↦ (integrable_coord_sq_multivariateGaussian 0 (Matrix.diagonal lam) (idx k)).const_mul _
  have hg_int : Integrable g μ := by
    have hg_eq : g = fun β ↦
        2⁻¹ * (Real.log (covY.det / (rdcChannelCov lamJ θ).det) - (Fintype.card (Fin m) : ℝ) +
          (covY⁻¹ * rdcChannelCov lamJ θ).trace) +
        2⁻¹ * ∑ k : Fin m, (rwfSurvive lamJ θ k / lamJ k) * (β.ofLp (idx k)) ^ 2 := by
      ext β; dsimp only [g]; rw [hquad_eval]; ring
    rw [hg_eq]
    exact (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun k _ ↦ hg_term_int k).const_mul _)
  have hg_integral : ∫ β, g β ∂μ = -(1 / 2) * ∑ k : Fin m, Real.log (rwfTau lamJ θ k) := by
    have hg_eq : g = fun β ↦ 2⁻¹ * (-∑ k : Fin m, Real.log (rwfTau lamJ θ k) - (m : ℝ) +
        ∑ k : Fin m, rwfTau lamJ θ k) +
        2⁻¹ * ∑ k : Fin m, (rwfSurvive lamJ θ k / lamJ k) * (β.ofLp (idx k)) ^ 2 := by
      ext β; dsimp only [g]; rw [hlog_det, htrace_prod, hquad_eval, Fintype.card_fin]; ring
    rw [hg_eq, integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun k _ ↦ hg_term_int k).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ ↦ hg_term_int k]
    have hquad_int : ∑ k : Fin m,
        ∫ β, (rwfSurvive lamJ θ k / lamJ k) * (β.ofLp (idx k)) ^ 2 ∂μ =
        ∑ k : Fin m, rwfSurvive lamJ θ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_coord_sq_multivariateGaussian_diagonal hlam0 (idx k)]
      exact div_mul_cancel₀ _ (hlamJ_pos k).ne'
    have hcancel : -(m : ℝ) + ∑ k : Fin m, rwfTau lamJ θ k +
        ∑ k : Fin m, rwfSurvive lamJ θ k = 0 := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      simp_rw [fun k : Fin m ↦ show rwfTau lamJ θ k + rwfSurvive lamJ θ k = 1 by
        rw [rwfSurvive_apply]; ring]; simp
    rw [hquad_int]; linarith
  have hkl : ∀ β : Vec n, InformationTheory.klDiv (κJ β)
      (ProbabilityTheory.multivariateGaussian 0 covY) = ENNReal.ofReal (g β) := fun β ↦ by
    rw [hκJ_apply β]
    exact InformationTheory.klDiv_multivariateGaussian _ 0 hCJ_pd hcovY_pd
  simp_rw [hkl]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg), hg_integral]

/-- Mutual information in bits of the optimal Gaussian test channel equals `rwfRate lam θ`
whenever `0 < θ` and `∀ j, 0 < lam j`. -/
theorem rdc_channel_mutualInfoBits {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j) :
    mutualInfoBits
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam) ⊗ₘ
          rdcEncoderKernel lam θ) =
      ENNReal.ofReal (rwfRate lam θ) := by
  classical
  have hlam0 : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)
  set κ := rdcEncoderKernel lam θ
  have hlow : ENNReal.ofReal (rwfRate lam θ) ≤ mutualInfoBits (μ ⊗ₘ κ) :=
    gaussian_rd_converse hθ hlam (μ ⊗ₘ κ) (Measure.fst_compProd μ κ)
      (rdc_channel_distortion hθ.le hlam0).1.le
  let J := {j : Fin n // θ < lam j}
  let m := Fintype.card J
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let idx : Fin m → Fin n := fun k ↦ (e k).1
  let lamJ : Fin m → ℝ := fun k ↦ lam (idx k)
  have hlamJ_gt : ∀ k : Fin m, θ < lamJ k := fun k ↦ (e k).2
  have hsum_gt : ∀ f : Fin n → ℝ, (∀ j, ¬ θ < lam j → f j = 0) →
      ∑ k : Fin m, f (idx k) = ∑ j : Fin n, f j := fun f hf ↦ by
    have hzero : (∑ x : {j : Fin n // ¬ θ < lam j}, f x.1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hf x.1 x.2
    rw [Fintype.sum_equiv e (fun k ↦ f (idx k)) (fun x : J ↦ f x.1) (fun _ ↦ rfl),
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n ↦ θ < lam j) f, hzero, add_zero]
  let rest : Vec n → Vec m := fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ x.ofLp (idx k))
  let emb : Vec m → Vec n :=
    fun y ↦ WithLp.toLp 2 (fun j : Fin n ↦ if h : θ < lam j then y.ofLp (e.symm ⟨j, h⟩) else 0)
  have hrest_meas : Measurable rest :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx k)).measurable)
  have hemb_meas : Measurable emb := by
    refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    simp only; split_ifs
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) _).measurable
    · exact measurable_const
  let κJ : ProbabilityTheory.Kernel (Vec n) (Vec m) :=
    { toFun := fun β ↦ ProbabilityTheory.multivariateGaussian
        ((rwfSurviveMat lamJ θ).toEuclideanLin (rest β)) (rdcChannelCov lamJ θ)
      measurable' := ProbabilityTheory.measurable_multivariateGaussian.comp
        (((rwfSurviveMat lamJ θ).toEuclideanLin.toContinuousLinearMap.measurable.comp
          hrest_meas).prodMk measurable_const) }
  have hκJ_apply : ∀ β : Vec n, κJ β = ProbabilityTheory.multivariateGaussian
      ((rwfSurviveMat lamJ θ).toEuclideanLin (rest β)) (rdcChannelCov lamJ θ) := fun _ ↦ rfl
  have hκJ_markov : ProbabilityTheory.IsMarkovKernel κJ :=
    ⟨fun β ↦ by rw [hκJ_apply]; infer_instance⟩
  have hCJ_pd : (rdcChannelCov lamJ θ).PosDef := rdcChannelCov_posDef hθ hlamJ_gt
  have hκJ_map : ∀ β : Vec n, (κJ β).map emb = κ β := fun β ↦ by
    apply Measure.ext_of_charFun; ext t
    have hinner_emb : ∀ y : Vec m, ⟪emb y, t⟫ = ⟪y, rest t⟫ := fun y ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, emb, rest]
      refine (hsum_gt
        (fun j ↦ t.ofLp j * (if h : θ < lam j then y.ofLp (e.symm ⟨j, h⟩) else 0))
        fun j hj ↦ by simp [hj]).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk : θ < lam (idx k) := (e k).2
      have hsub : (⟨idx k, hk⟩ : J) = e k := Subtype.ext rfl
      simp [hk, hsub]
    rw [charFun_apply, integral_map hemb_meas.aemeasurable (by fun_prop)]
    simp_rw [hinner_emb]
    change charFun (κJ β) (rest t) = charFun (κ β) t
    rw [hκJ_apply, charFun_multivariateGaussian hCJ_pd.posSemidef, rdc_encoder_kernel_apply,
      charFun_multivariateGaussian (rdcChannelCov_posSemidef hθ.le hlam0)]
    refine congrArg Complex.exp (congrArg₂ (· - ·)
      (congrArg (· * Complex.I) (Complex.ofReal_inj.mpr ?_))
      (congrArg (· / 2) (Complex.ofReal_inj.mpr ?_)))
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rwfSurviveMat_def,
        toEuclideanLin_diagonal_apply, rest]
      refine hsum_gt (fun j ↦ rwfSurvive lam θ j * β.ofLp j * t.ofLp j) fun j hj ↦ ?_
      rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with hle
      · simp
      · exact absurd (lt_of_not_ge hle) hj
    · rw [rdcChannelCov_eq_diagonal, rdcChannelCov_eq_diagonal,
        dotProduct_mulVec_diagonal, dotProduct_mulVec_diagonal]
      refine hsum_gt (fun j ↦ lam j * rwfSurvive lam θ j * rwfTau lam θ j * (t.ofLp j) ^ 2)
        fun j hj ↦ ?_
      rw [rwfSurvive_apply, rwfTau_apply]; split_ifs with hle
      · simp
      · exact absurd (lt_of_not_ge hle) hj
  have hcomp_emb : (μ ⊗ₘ κJ).map (Prod.map id emb) = μ ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap hemb_meas) hs,
      Measure.compProd_apply (hs.preimage (measurable_id.prodMap hemb_meas)),
      Measure.compProd_apply hs]
    refine lintegral_congr fun β ↦ ?_
    rw [← hκJ_map β, Measure.map_apply hemb_meas (hs.preimage (by fun_prop))]; rfl
  have hsum_full : ∑ k : Fin m, Real.log (rwfTau lamJ θ k) =
      ∑ j : Fin n, Real.log (rwfTau lam θ j) :=
    hsum_gt (fun j ↦ Real.log (rwfTau lam θ j)) fun j hj ↦ by
      rw [rwfTau_apply]; split_ifs with hle
      · exact Real.log_one
      · exact absurd (lt_of_not_ge hle) hj
  have hup : InformationTheory.mutualInfo (μ ⊗ₘ κ) ≤
      ENNReal.ofReal (-(1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j)) := by
    rw [← hcomp_emb]
    refine (InformationTheory.mutualInfo_map_prodMap_le _ measurable_id hemb_meas).trans ?_
    rw [← InformationTheory.channelMutualInfo_def]
    refine (InformationTheory.channelMutualInfo_le_lintegral_klDiv μ κJ
      (ProbabilityTheory.multivariateGaussian 0
        (Matrix.diagonal lamJ * rwfSurviveMat lamJ θ))).trans ?_
    rw [lintegral_klDiv_rdc_sub hθ hlam0 idx hlamJ_gt κJ hκJ_apply, hsum_full]
  have hup_bits : mutualInfoBits (μ ⊗ₘ κ) ≤ ENNReal.ofReal (rwfRate lam θ) := by
    rw [mutualInfoBits_def, rwfRate_def,
      show -(1 / 2) * ∑ j : Fin n, Real.logb 2 (rwfTau lam θ j) =
        (-(1 / 2) * ∑ j : Fin n, Real.log (rwfTau lam θ j)) / Real.log 2 by
        simp only [Real.logb, ← Finset.sum_div]; ring,
      ENNReal.ofReal_div_of_pos log_two_pos]
    exact ENNReal.div_le_div_right hup _
  exact le_antisymm hup_bits hlow

/-- Exact reverse water-filling evaluation of the Gaussian rate-distortion function and its
coupling relaxation: for `0 < θ` and `∀ j, 0 < lam j`,
`rateDistortionFun (multivariateGaussian 0 (Matrix.diagonal lam)) (rwfDistortion lam θ) =
  ENNReal.ofReal (rwfRate lam θ)`. -/
theorem gaussian_rateDistortionFun_eq {n : ℕ} {lam : Fin n → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hlam : ∀ j, 0 < lam j) :
    rateDistortionFun (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam))
        (rwfDistortion lam θ) =
      ENNReal.ofReal (rwfRate lam θ) ∧
    couplingRateDistortionFun (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam))
        (rwfDistortion lam θ) =
      ENNReal.ofReal (rwfRate lam θ) := by
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lam)
  set δ := rwfDistortion lam θ
  have h_le_coup := couplingRateDistortionFun_le_rateDistortionFun μ δ
  have h_rd_le : rateDistortionFun μ δ ≤ ENNReal.ofReal (rwfRate lam θ) :=
    (rateDistortionFun_le μ (rdcEncoderKernel lam θ)
      (rdc_channel_distortion hθ.le (fun j ↦ (hlam j).le)).1.le).trans_eq
      (rdc_channel_mutualInfoBits hθ hlam)
  have h_le_rd : ENNReal.ofReal (rwfRate lam θ) ≤ couplingRateDistortionFun μ δ :=
    le_couplingRateDistortionFun μ δ fun ρ _ hfst hdist ↦
      gaussian_rd_converse hθ hlam ρ hfst hdist
  exact ⟨le_antisymm h_rd_le (h_le_rd.trans h_le_coup),
    le_antisymm (h_le_coup.trans h_rd_le) h_le_rd⟩

/-! ### Non-Vacuity Benchmark Witness -/

/-- Reverse water-filling distortion for the two-dimensional anisotropic Gaussian source with
variances `![2, 1 / 2]` at water-level `θ = 1` equals `3 / 2`. -/
theorem benchmark_rwfDistortion : rwfDistortion ![2, 1 / 2] 1 = 3 / 2 := by
  rw [rwfDistortion_def, Fin.sum_univ_two]; norm_num

/-- Reverse water-filling rate for the two-dimensional anisotropic Gaussian source with
variances `![2, 1 / 2]` at water-level `θ = 1` equals `1 / 2` bit. -/
theorem benchmark_rwfRate : rwfRate ![2, 1 / 2] 1 = 1 / 2 := by
  have h0 : rwfTau ![2, 1 / 2] 1 0 = 1 / 2 := by simp [rwfTau_apply]
  have h1 : rwfTau ![2, 1 / 2] 1 1 = 1 := by simp [rwfTau_apply]; norm_num
  rw [rwfRate_def, Fin.sum_univ_two, h0, h1, Real.logb_one, add_zero,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  ring

/-- Non-vacuity benchmark: the rate-distortion function of the two-dimensional Gaussian source
$\mathcal{N}(0, \mathrm{diag}(2, 1/2))$ at distortion $\delta = 3/2$ equals $1/2$ bit, attained
by `rdcEncoderKernel ![2, 1 / 2] 1`. -/
theorem benchmark_rateDistortionFun :
    rateDistortionFun
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![2, 1 / 2])) (3 / 2) =
      ENNReal.ofReal (1 / 2) := by
  have hlam : ∀ j : Fin 2, 0 < (![2, 1 / 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have h := (gaussian_rateDistortionFun_eq (zero_lt_one (α := ℝ)) hlam).1
  rwa [benchmark_rwfDistortion, benchmark_rwfRate] at h

end ConverseAndMain

end Papers.arxiv_2110_02579
