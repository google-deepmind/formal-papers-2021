module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.Estimator
public import PaperLib.Probability.StochasticApproximation.StepSize
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import PaperLib.Probability.StochasticApproximation.LyapunovLimit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# FLO Gradient Analysis and Repaired Generalized Stochastic Approximation (`thm:gsa`)

Formalizes Section 2.4, Algorithm 1 (``), Eq. (``),
Appendix D, and Appendix E (`` and repaired Proposition ``)
of Guo et al., "Tight Mutual Information Estimation With Contrastive Fenchel-Legendre
Optimization" (`arXiv:2107.01131v3`), under standard Lean axioms only.

## Main declarations

* `FLO` / `UBA` gradient analysis (Sec. 2.4 & App. D): `auxNormalizerApprox`, `floSampleLoss`,
  `floAlgorithmStep`, `contrastInvNormalizer`, `ubaFromContrast`,
  `hasFDerivAt_contrastNormalizer_of_invNormalizer`,
  `hasFDerivAt_contrastNormalizer_of_log_invNormalizer`,
  `hasFDerivAt_contrastNormalizer_integral`, `ubaFromContrast_eq_uba`,
  `ubaFromContrast_eq_floLowerBound_optimalFLOAux`, `ubaFromContrast_le_toReal_mutualInfo`,
  `floLowerBound_eq_one_sub_integral_floSampleLoss`,
  `hasFDerivAt_floLowerBound_eq_weighted_log_invNormalizer`, `hasFDerivAt_ubaFromContrast`,
  `floGrad_eq_ubaGrad_at_optimalFLOAux`, `norm_floGrad_sub_ubaGrad_le`,
  `floGrad_eq_smul_ubaGrad_of_const_ratio`,
  `hasFDerivAt_floLowerBound_eq_neg_integral_floSampleLoss`.
* Generalized SGD & repaired Appendix E Proposition `thm:gsa`: `generalizedSGDStep`,
  `generalizedSGDIter`, `isRobbinsMonroStepSize_mul_of_mem_Icc`,
  `isKushnerClarkNoise_mul_of_mem_Icc`, `generalizedSGD_ae_tendsto_of_lyapunov`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`: Section 2.4 (lines 867–1000),
Algorithm 1 (``), Eq. (``), Appendix D (lines 1765–1810),
and Appendix E (lines 1812–1844: Generalized SGD, Assumption ``, and repaired
Proposition ``).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_01131

/-! ### Section 1: FLO / UBA Gradient Analysis (Sec. 2.4 & Appendix D) -/

section GradientAnalysis

section AuxApprox

variable {α β : Type*}

/-- Auxiliary normalizer approximation $\hat{\mathcal{E}}_u(x, y) = \exp(-u(x, y))$. -/
noncomputable def auxNormalizerApprox (u : α → β → ℝ) (x : α) (y : β) : ℝ :=
  Real.exp (-u x y)

/-- Definitional unfolding of `auxNormalizerApprox`. -/
theorem auxNormalizerApprox_def (u : α → β → ℝ) (x : α) (y : β) :
    auxNormalizerApprox u x y = Real.exp (-u x y) := (rfl)

/-- Pointwise evaluation of `auxNormalizerApprox`. -/
@[simp, grind =]
theorem auxNormalizerApprox_apply (u : α → β → ℝ) (x : α) (y : β) :
    auxNormalizerApprox u x y = Real.exp (-u x y) := (rfl)

/-- Single-pair sample loss $\mathcal{F}(x, y, y'; g, u) = u(x, y) +
\exp(-u(x, y) + g(x, y') - g(x, y))$ from Algorithm 1. -/
noncomputable def floSampleLoss (g u : α → β → ℝ) (x : α) (y y' : β) : ℝ :=
  u x y + Real.exp (-u x y + contrastScore g x y y')

/-- Definitional unfolding of `floSampleLoss`. -/
theorem floSampleLoss_def (g u : α → β → ℝ) (x : α) (y y' : β) :
    floSampleLoss g u x y y' = u x y + Real.exp (-u x y + contrastScore g x y y') := (rfl)

/-- Pointwise evaluation of `floSampleLoss`. -/
@[simp, grind =]
theorem floSampleLoss_apply (g u : α → β → ℝ) (x : α) (y y' : β) :
    floSampleLoss g u x y y' = u x y + Real.exp (-u x y + (g x y' - g x y)) := (rfl)

/-- One gradient descent update step $\Psi_{t+1} = \Psi_t - \eta_t \nabla_\Psi \mathcal{F}$. -/
def floAlgorithmStep {E : Type*} [AddGroup E] [SMul ℝ E] (η : ℝ) (ψ gradF : E) : E :=
  ψ - η • gradF

/-- Definitional unfolding of `floAlgorithmStep`. -/
theorem floAlgorithmStep_def {E : Type*} [AddGroup E] [SMul ℝ E] (η : ℝ) (ψ gradF : E) :
    floAlgorithmStep η ψ gradF = ψ - η • gradF := (rfl)

/-- Pointwise evaluation of `floAlgorithmStep`. -/
@[simp, grind =]
theorem floAlgorithmStep_apply {E : Type*} [AddGroup E] [SMul ℝ E] (η : ℝ) (ψ gradF : E) :
    floAlgorithmStep η ψ gradF = ψ - η • gradF := (rfl)

end AuxApprox

section InvNormalizer

variable {α β : Type*} [MeasurableSpace β]

/-- Inverse contrast normalizer
$\mathcal{E}_g(x, y) = \left(\int \exp(g(x, y') - g(x, y)) \, \mathrm{d}\nu(y')\right)^{-1}$. -/
noncomputable def contrastInvNormalizer (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) : ℝ :=
  (contrastNormalizer ν g x y)⁻¹

/-- Definitional unfolding of `contrastInvNormalizer`. -/
theorem contrastInvNormalizer_def (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    contrastInvNormalizer ν g x y = (contrastNormalizer ν g x y)⁻¹ := (rfl)

/-- Pointwise evaluation of `contrastInvNormalizer`. -/
@[simp, grind =]
theorem contrastInvNormalizer_apply (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    contrastInvNormalizer ν g x y = (∫ y', Real.exp (g x y' - g x y) ∂ν)⁻¹ := (rfl)

/-- Reciprocal identity $(\mathcal{E}_g(x, y))^{-1} = \mathrm{contrastNormalizer}\,\nu\,g\,x\,y$. -/
theorem inv_contrastInvNormalizer (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β) :
    (contrastInvNormalizer ν g x y)⁻¹ = contrastNormalizer ν g x y :=
  inv_inv _

/-- Positivity of `contrastInvNormalizer` under a probability measure $\nu$. -/
theorem contrastInvNormalizer_pos (ν : Measure β) [IsProbabilityMeasure ν]
    (g : α → β → ℝ) (x : α) (y : β) (hInt : Integrable (fun y' ↦ Real.exp (g x y')) ν) :
    0 < contrastInvNormalizer ν g x y := by
  rw [contrastInvNormalizer_def, inv_pos, contrastNormalizer_apply]
  have heq : (fun y' ↦ Real.exp (g x y' - g x y)) = fun y' ↦ Real.exp (g x y') / Real.exp (g x y) :=
    funext fun y' ↦ Real.exp_sub _ _
  rw [heq, integral_div]
  exact div_pos (integral_exp_pos hInt) (Real.exp_pos _)

/-- At the inner-optimal auxiliary critic, `auxNormalizerApprox` recovers
`contrastInvNormalizer`. -/
theorem auxNormalizerApprox_optimalFLOAux_eq (ν : Measure β) (g : α → β → ℝ) (x : α) (y : β)
    (hpos : 0 < contrastNormalizer ν g x y) :
    auxNormalizerApprox (optimalFLOAux ν g) x y = contrastInvNormalizer ν g x y := by
  rw [auxNormalizerApprox_def, optimalFLOAux_def, Real.exp_neg, Real.exp_log hpos,
    contrastInvNormalizer_def]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise reciprocal and logarithmic Fréchet derivative identity:
$\nabla_\theta (1 / \mathcal{E}_\theta) = -(\mathcal{E}_\theta)^{-2} \nabla_\theta
\mathcal{E}_\theta = -(\mathcal{E}_\theta)^{-1} \nabla_\theta \log \mathcal{E}_\theta$. -/
theorem hasFDerivAt_contrastNormalizer_of_invNormalizer
    (ν : Measure β) (g : E → α → β → ℝ) (x : α) (y : β) {θ₀ : E} {dE : E →L[ℝ] ℝ}
    (hE : HasFDerivAt (fun θ ↦ contrastInvNormalizer ν (g θ) x y) dE θ₀)
    (hE_pos : 0 < contrastInvNormalizer ν (g θ₀) x y) :
    HasFDerivAt (fun θ ↦ Real.log (contrastInvNormalizer ν (g θ) x y))
      ((contrastInvNormalizer ν (g θ₀) x y)⁻¹ • dE) θ₀ ∧
    HasFDerivAt (fun θ ↦ contrastNormalizer ν (g θ) x y)
      (-(contrastInvNormalizer ν (g θ₀) x y)⁻¹ •
        ((contrastInvNormalizer ν (g θ₀) x y)⁻¹ • dE)) θ₀ := by
  refine ⟨hE.log hE_pos.ne', ?_⟩
  have hinv := (hasDerivAt_inv hE_pos.ne').comp_hasFDerivAt θ₀ hE
  have hsmul : (-(contrastInvNormalizer ν (g θ₀) x y ^ 2)⁻¹ : ℝ) • dE =
      -(contrastInvNormalizer ν (g θ₀) x y)⁻¹ •
        ((contrastInvNormalizer ν (g θ₀) x y)⁻¹ • dE) := by
    rw [smul_smul]; congr 1; field_simp [hE_pos.ne']
  rw [hsmul] at hinv
  exact hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ ↦ (inv_contrastInvNormalizer ν (g θ) x y).symm)

/-- Pointwise derivative of `contrastNormalizer` from the derivative `dLogE` of
$\theta \mapsto \log \mathcal{E}_\theta(x, y)$. -/
theorem hasFDerivAt_contrastNormalizer_of_log_invNormalizer
    (ν : Measure β) (g : E → α → β → ℝ) (x : α) (y : β) {θ₀ : E} {dLogE : E →L[ℝ] ℝ}
    (hLogE : HasFDerivAt (fun θ ↦ Real.log (contrastInvNormalizer ν (g θ) x y)) dLogE θ₀)
    (hE_pos : 0 < contrastInvNormalizer ν (g θ₀) x y)
    (hE_ev : ∀ᶠ θ in 𝓝 θ₀, 0 < contrastInvNormalizer ν (g θ) x y) :
    HasFDerivAt (fun θ ↦ contrastNormalizer ν (g θ) x y)
      (-(contrastInvNormalizer ν (g θ₀) x y)⁻¹ • dLogE) θ₀ := by
  have hexp : HasFDerivAt
      (fun θ ↦ Real.exp (-Real.log (contrastInvNormalizer ν (g θ) x y)))
      (-(contrastInvNormalizer ν (g θ₀) x y)⁻¹ • dLogE) θ₀ := by
    convert hLogE.neg.exp using 1
    dsimp only [Pi.neg_apply]
    rw [Real.exp_neg, Real.exp_log hE_pos, smul_neg, neg_smul]
  refine hexp.congr_of_eventuallyEq (hE_ev.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [Real.exp_neg, Real.exp_log hθ, inv_contrastInvNormalizer]

/-- Differentiation under the integral sign for `contrastNormalizer`. -/
theorem hasFDerivAt_contrastNormalizer_integral
    (ν : Measure β) (g : E → α → β → ℝ) (dg : E → α → β → (E →L[ℝ] ℝ))
    (x : α) (y : β) {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) {bound : β → ℝ}
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable
      (fun y' ↦ Real.exp (contrastScore (g θ) x y y')) ν)
    (hF_int : Integrable (fun y' ↦ Real.exp (contrastScore (g θ₀) x y y')) ν)
    (hF'_meas : AEStronglyMeasurable
      (fun y' ↦ Real.exp (contrastScore (g θ₀) x y y') • (dg θ₀ x y' - dg θ₀ x y)) ν)
    (h_bound : ∀ᵐ y' ∂ν, ∀ θ ∈ s,
      ‖Real.exp (contrastScore (g θ) x y y') • (dg θ x y' - dg θ x y)‖ ≤ bound y')
    (hbound_int : Integrable bound ν)
    (h_diff : ∀ᵐ y' ∂ν, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ g θ' x y') (dg θ x y') θ ∧
      HasFDerivAt (fun θ' ↦ g θ' x y) (dg θ x y) θ) :
    HasFDerivAt (fun θ ↦ contrastNormalizer ν (g θ) x y)
      (∫ y', Real.exp (contrastScore (g θ₀) x y y') • (dg θ₀ x y' - dg θ₀ x y) ∂ν) θ₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas h_bound hbound_int
    (h_diff.mono fun _ hy' θ hθ ↦ ((hy' θ hθ).1.sub (hy' θ hθ).2).exp)

end InvNormalizer

section UBAAndFLOGrad

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Unnormalized Barber–Agakov (`UBA`) objective written in contrastive normalizer form
$I_{\mathrm{UBA}}(g) = \int \log \mathcal{E}_g(x, y) \, \mathrm{d}\rho(x, y)$. -/
noncomputable def ubaFromContrast (ρ : Measure (α × β)) (g : α → β → ℝ) : ℝ :=
  ∫ z : α × β, Real.log (contrastInvNormalizer ρ.snd g z.1 z.2) ∂ρ

/-- Definitional unfolding of `ubaFromContrast`. -/
theorem ubaFromContrast_def (ρ : Measure (α × β)) (g : α → β → ℝ) :
    ubaFromContrast ρ g =
      ∫ z : α × β, Real.log (contrastInvNormalizer ρ.snd g z.1 z.2) ∂ρ := (rfl)

/-- Pointwise evaluation of `ubaFromContrast`. -/
@[simp, grind =]
theorem ubaFromContrast_apply (ρ : Measure (α × β)) (g : α → β → ℝ) :
    ubaFromContrast ρ g =
      ∫ z : α × β, Real.log (∫ y', Real.exp (g z.1 y' - g z.1 z.2) ∂ρ.snd)⁻¹ ∂ρ := (rfl)

/-- Equivalence of `ubaFromContrast` with the standard `UBA` functional. -/
theorem ubaFromContrast_eq_uba (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : α → β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    ubaFromContrast ρ g =
      ∫ z : α × β, g z.1 z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := by
  have hlog_fst : Integrable (fun z : α × β ↦ Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have hpt : (fun z : α × β ↦ Real.log (contrastInvNormalizer ρ.snd g z.1 z.2)) =
      fun z : α × β ↦ g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd) := funext fun z ↦ by
    have hZ := integral_exp_pos (hExpInt z.1)
    rw [contrastInvNormalizer_def, Real.log_inv,
      ← log_div_partition_eq_neg_log_contrastNormalizer ρ.snd g z.1 z.2,
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  rw [ubaFromContrast_def, hpt, integral_sub hgInt hlog_fst,
    ← integral_map measurable_fst.aemeasurable hLogInt.aestronglyMeasurable]; rfl

/-- `ubaFromContrast` coincides with `floLowerBound` evaluated at `optimalFLOAux`. -/
theorem ubaFromContrast_eq_floLowerBound_optimalFLOAux (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (g : α → β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) :
    ubaFromContrast ρ g = floLowerBound ρ g (optimalFLOAux ρ.snd g) := by
  rw [ubaFromContrast_eq_uba ρ g hgInt hExpInt hLogInt,
    floLowerBound_optimalFLOAux_eq_uba ρ g hgInt hExpInt hLogInt]

/-- Real-valued upper bound $I_{\mathrm{UBA}}(g) \le (I(\rho)).\mathrm{toReal}$ when
$I(\rho) < \infty$. -/
theorem ubaFromContrast_le_toReal_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst)
    (hfin : mutualInfo ρ ≠ ⊤) :
    ubaFromContrast ρ g ≤ (mutualInfo ρ).toReal := by
  have hlog_fst : Integrable (fun z : α × β ↦ Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) ρ :=
    (integrable_map_measure hLogInt.aestronglyMeasurable measurable_fst.aemeasurable).1 hLogInt
  have hOptInt : Integrable (fun z : α × β ↦
      optimalFLOAux ρ.snd g z.1 z.2 +
        Real.exp (-optimalFLOAux ρ.snd g z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ := by
    have heq : (fun z : α × β ↦ optimalFLOAux ρ.snd g z.1 z.2 +
        Real.exp (-optimalFLOAux ρ.snd g z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) =
        fun z : α × β ↦ (Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd) - g z.1 z.2) + 1 := by
      ext z
      have hZ := integral_exp_pos (hExpInt z.1)
      have hN : 0 < contrastNormalizer ρ.snd g z.1 z.2 :=
        inv_pos.mp (contrastInvNormalizer_pos ρ.snd g z.1 z.2 (hExpInt z.1))
      rw [optimalFLOAux_def, Real.exp_neg, Real.exp_log hN, inv_mul_cancel₀ hN.ne',
        show Real.log (contrastNormalizer ρ.snd g z.1 z.2) =
          -Real.log (Real.exp (g z.1 z.2) / ∫ y', Real.exp (g z.1 y') ∂ρ.snd) from by
            rw [log_div_partition_eq_neg_log_contrastNormalizer ρ.snd g z.1 z.2, neg_neg],
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring
    rw [heq]; exact (hlog_fst.sub hgInt).add (integrable_const 1)
  rw [ubaFromContrast_eq_floLowerBound_optimalFLOAux ρ g hgInt hExpInt hLogInt]
  exact floLowerBound_le_toReal_mutualInfo ρ g (optimalFLOAux ρ.snd g) hg hOptInt hgInt
    hExpInt hLogInt hfin

/-- Relation between `floLowerBound` and the expected Algorithm 1 sample loss `floSampleLoss`. -/
theorem floLowerBound_eq_one_sub_integral_floSampleLoss
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g u : α → β → ℝ)
    (hInt : Integrable (fun p : (α × β) × β ↦ floSampleLoss g u p.1.1 p.1.2 p.2)
      (ρ.prod ρ.snd)) :
    floLowerBound ρ g u =
      1 - ∫ z : α × β, ∫ y' : β, floSampleLoss g u z.1 z.2 y' ∂ρ.snd ∂ρ := by
  have h1 := floLowerBound_eq_double_integral ρ g u hInt
  simp_rw [← floSampleLoss_def] at h1
  rw [h1, integral_neg, integral_prod _ hInt, sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact `FLO` gradient identity (`eq:grad_approx`):
$\nabla_\theta I_{\mathrm{FLO}}(u, g_\theta) =
\int \frac{\hat{\mathcal{E}}_u(x, y)}{\mathcal{E}_\theta(x, y)} \nabla_\theta \log
\mathcal{E}_\theta(x, y) \, \mathrm{d}\rho(x, y)$. -/
theorem hasFDerivAt_floLowerBound_eq_weighted_log_invNormalizer
    (ρ : Measure (α × β)) (g : E → α → β → ℝ) (u : α → β → ℝ)
    (dLogE : E → α × β → (E →L[ℝ] ℝ)) {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    {bound : α × β → ℝ}
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable
      (fun z : α × β ↦ -(u z.1 z.2 + Real.exp (-u z.1 z.2) *
        contrastNormalizer ρ.snd (g θ) z.1 z.2)) ρ)
    (hF_int : Integrable (fun z : α × β ↦ -(u z.1 z.2 + Real.exp (-u z.1 z.2) *
      contrastNormalizer ρ.snd (g θ₀) z.1 z.2)) ρ)
    (hF'_meas : AEStronglyMeasurable (fun z : α × β ↦
      (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd (g θ₀) z.1 z.2) •
        dLogE θ₀ z) ρ)
    (h_bound : ∀ᵐ z ∂ρ, ∀ θ ∈ s,
      ‖(auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd (g θ) z.1 z.2) •
        dLogE θ z‖ ≤ bound z)
    (hbound_int : Integrable bound ρ)
    (hE_pos : ∀ᵐ z ∂ρ, ∀ θ ∈ s, 0 < contrastInvNormalizer ρ.snd (g θ) z.1 z.2)
    (hLogE_diff : ∀ᵐ z ∂ρ, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ Real.log (contrastInvNormalizer ρ.snd (g θ') z.1 z.2))
        (dLogE θ z) θ) :
    HasFDerivAt (fun θ ↦ floLowerBound ρ (g θ) u)
      (∫ z : α × β,
        (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd (g θ₀) z.1 z.2) •
          dLogE θ₀ z ∂ρ) θ₀ := by
  obtain ⟨t, ht_sub, ht_open, hθ₀_t⟩ := mem_nhds_iff.mp hs
  have hdiff : ∀ᵐ z ∂ρ, ∀ θ ∈ t,
      HasFDerivAt (fun θ' ↦ -(u z.1 z.2 + Real.exp (-u z.1 z.2) *
        contrastNormalizer ρ.snd (g θ') z.1 z.2))
        ((auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd (g θ) z.1 z.2) •
          dLogE θ z) θ := by
    filter_upwards [hE_pos, hLogE_diff] with z hz_pos hz_diff θ hθ
    have hE_ev : ∀ᶠ θ' in 𝓝 θ, 0 < contrastInvNormalizer ρ.snd (g θ') z.1 z.2 :=
      Filter.eventually_of_mem (ht_open.mem_nhds hθ) fun θ' hθ' ↦ hz_pos θ' (ht_sub hθ')
    have hN := hasFDerivAt_contrastNormalizer_of_log_invNormalizer ρ.snd g z.1 z.2
      (hz_diff θ (ht_sub hθ)) (hz_pos θ (ht_sub hθ)) hE_ev
    have h1 := ((hasFDerivAt_const (u z.1 z.2) θ).add (hN.const_mul (Real.exp (-u z.1 z.2)))).neg
    have hcoef : -(0 + Real.exp (-u z.1 z.2) •
        (-(contrastInvNormalizer ρ.snd (g θ) z.1 z.2)⁻¹ • dLogE θ z)) =
        (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd (g θ) z.1 z.2) •
          dLogE θ z := by
      rw [zero_add, neg_smul, smul_neg, neg_neg, smul_smul, auxNormalizerApprox_def, div_eq_mul_inv]
    rwa [hcoef] at h1
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le (ht_open.mem_nhds hθ₀_t)
    hF_meas hF_int hF'_meas (h_bound.mono fun _ hz θ hθ ↦ hz θ (ht_sub hθ)) hbound_int hdiff
  have hadd := (hasFDerivAt_const (1 : ℝ) θ₀).add hint
  rw [zero_add] at hadd; exact hadd

/-- Differentiation under the integral sign for `ubaFromContrast`. -/
theorem hasFDerivAt_ubaFromContrast
    (ρ : Measure (α × β)) (g : E → α → β → ℝ)
    (dLogE : E → α × β → (E →L[ℝ] ℝ)) {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    {bound : α × β → ℝ}
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable
      (fun z : α × β ↦ Real.log (contrastInvNormalizer ρ.snd (g θ) z.1 z.2)) ρ)
    (hF_int : Integrable
      (fun z : α × β ↦ Real.log (contrastInvNormalizer ρ.snd (g θ₀) z.1 z.2)) ρ)
    (hF'_meas : AEStronglyMeasurable (fun z : α × β ↦ dLogE θ₀ z) ρ)
    (h_bound : ∀ᵐ z ∂ρ, ∀ θ ∈ s, ‖dLogE θ z‖ ≤ bound z)
    (hbound_int : Integrable bound ρ)
    (hLogE_diff : ∀ᵐ z ∂ρ, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ Real.log (contrastInvNormalizer ρ.snd (g θ') z.1 z.2))
        (dLogE θ z) θ) :
    HasFDerivAt (fun θ ↦ ubaFromContrast ρ (g θ)) (∫ z : α × β, dLogE θ₀ z ∂ρ) θ₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int hLogE_diff

/-- At `u = optimalFLOAux ρ.snd g`, the weighted `FLO` gradient equals the `UBA` gradient. -/
theorem floGrad_eq_ubaGrad_at_optimalFLOAux
    (ρ : Measure (α × β)) (g : α → β → ℝ) (dLogE : α × β → (E →L[ℝ] ℝ))
    (hN_pos : ∀ᵐ z ∂ρ, 0 < contrastNormalizer ρ.snd g z.1 z.2) :
    ∫ z : α × β,
      (auxNormalizerApprox (optimalFLOAux ρ.snd g) z.1 z.2 /
        contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z ∂ρ =
      ∫ z : α × β, dLogE z ∂ρ := by
  refine integral_congr_ae (hN_pos.mono fun z hz ↦ ?_)
  dsimp only
  have hE_pos : 0 < contrastInvNormalizer ρ.snd g z.1 z.2 := inv_pos.mpr hz
  rw [auxNormalizerApprox_optimalFLOAux_eq ρ.snd g z.1 z.2 hz, div_self hE_pos.ne', one_smul]

/-- Quantitative `FLO`–`UBA` gradient approximation bound. -/
theorem norm_floGrad_sub_ubaGrad_le
    (ρ : Measure (α × β)) (g u : α → β → ℝ) (dLogE : α × β → (E →L[ℝ] ℝ)) {δ : ℝ}
    (hratio : ∀ᵐ z ∂ρ,
      |auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2 - 1| ≤ δ)
    (hW_int : Integrable (fun z : α × β ↦
      (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z) ρ)
    (hD_int : Integrable dLogE ρ) :
    ‖∫ z : α × β,
        (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z ∂ρ -
      ∫ z : α × β, dLogE z ∂ρ‖ ≤ δ * ∫ z : α × β, ‖dLogE z‖ ∂ρ := by
  rw [← integral_sub hW_int hD_int]
  have hpt : ∀ᵐ z ∂ρ,
      ‖(auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z -
        dLogE z‖ ≤ δ * ‖dLogE z‖ := by
    filter_upwards [hratio] with z hz
    rw [show (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z -
        dLogE z =
      (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2 - 1) • dLogE z from by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  calc ‖∫ z : α × β,
          ((auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z -
            dLogE z) ∂ρ‖
      ≤ ∫ z : α × β,
          ‖(auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z -
            dLogE z‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : α × β, δ * ‖dLogE z‖ ∂ρ :=
        integral_mono_ae (hW_int.sub hD_int).norm (hD_int.norm.const_mul δ) hpt
    _ = δ * ∫ z : α × β, ‖dLogE z‖ ∂ρ := integral_const_mul _ _

/-- Exact scalar rescaling under a spatially uniform ratio $\hat{\mathcal{E}}_u / \mathcal{E}_g =
\xi$: $\nabla_\theta I_{\mathrm{FLO}} = \xi \cdot \nabla_\theta I_{\mathrm{UBA}}$. -/
theorem floGrad_eq_smul_ubaGrad_of_const_ratio
    (ρ : Measure (α × β)) (g u : α → β → ℝ) (dLogE : α × β → (E →L[ℝ] ℝ)) (ξ : ℝ)
    (hratio : ∀ᵐ z ∂ρ,
      auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2 = ξ) :
    ∫ z : α × β,
      (auxNormalizerApprox u z.1 z.2 / contrastInvNormalizer ρ.snd g z.1 z.2) • dLogE z ∂ρ =
      ξ • ∫ z : α × β, dLogE z ∂ρ :=
  (integral_congr_ae (hratio.mono fun _ hz ↦ by rw [hz])).trans (integral_smul _ _)

/-- Unbiasedness of the Algorithm 1 single-pair stochastic gradient of `floSampleLoss` for
$-\nabla_\theta I_{\mathrm{FLO}}$ under dominated differentiation on $\rho \otimes \rho_2$. -/
theorem hasFDerivAt_floLowerBound_eq_neg_integral_floSampleLoss
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : E → α → β → ℝ) (u : α → β → ℝ)
    (dSample : E → (α × β) × β → (E →L[ℝ] ℝ)) {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    {bound : (α × β) × β → ℝ}
    (hF_int_ev : ∀ᶠ θ in 𝓝 θ₀,
      Integrable (fun p : (α × β) × β ↦ floSampleLoss (g θ) u p.1.1 p.1.2 p.2) (ρ.prod ρ.snd))
    (hF'_meas : AEStronglyMeasurable (fun p : (α × β) × β ↦ dSample θ₀ p) (ρ.prod ρ.snd))
    (h_bound : ∀ᵐ p ∂(ρ.prod ρ.snd), ∀ θ ∈ s, ‖dSample θ p‖ ≤ bound p)
    (hbound_int : Integrable bound (ρ.prod ρ.snd))
    (h_diff : ∀ᵐ p ∂(ρ.prod ρ.snd), ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ floSampleLoss (g θ') u p.1.1 p.1.2 p.2) (dSample θ p) θ) :
    HasFDerivAt (fun θ ↦ floLowerBound ρ (g θ) u)
      (-(∫ p : (α × β) × β, dSample θ₀ p ∂(ρ.prod ρ.snd))) θ₀ := by
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (hF_int_ev.mono fun _ hθ ↦ hθ.aestronglyMeasurable) hF_int_ev.self_of_nhds hF'_meas
    h_bound hbound_int h_diff
  have hsub := (hasFDerivAt_const (1 : ℝ) θ₀).sub hmain
  rw [zero_sub] at hsub
  refine hsub.congr_of_eventuallyEq (hF_int_ev.mono fun θ hθ ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [floLowerBound_eq_double_integral ρ (g θ) u hθ, integral_neg]
  simp_rw [← floSampleLoss_def]; ring

end UBAAndFLOGrad

end GradientAnalysis

/-! ### Section 2: Generalized SGD & Appendix E (`thm:gsa`, repaired) -/

section GeneralizedSGD

section Definitions

variable {E Ω : Type*}

/-- One step of Generalized SGD with randomized learning rate $\tilde{\eta}_t = \eta_t \xi_t$. -/
def generalizedSGDStep [Add E] [SMul ℝ E] (η ξ : ℝ) (θ g : E) : E :=
  θ + (η * ξ) • g

/-- Definitional unfolding of `generalizedSGDStep`. -/
theorem generalizedSGDStep_def [Add E] [SMul ℝ E] (η ξ : ℝ) (θ g : E) :
    generalizedSGDStep η ξ θ g = θ + (η * ξ) • g := (rfl)

/-- Pointwise evaluation of `generalizedSGDStep`. -/
@[simp, grind =]
theorem generalizedSGDStep_apply [Add E] [SMul ℝ E] (η ξ : ℝ) (θ g : E) :
    generalizedSGDStep η ξ θ g = θ + (η * ξ) • g := (rfl)

/-- Recursive Generalized SGD iterate sequence (Appendix E, Problem 2.1). -/
def generalizedSGDIter [Add E] [SMul ℝ E] (h : E → Ω → E)
    (η ξ : ℕ → ℝ) (ω : ℕ → Ω) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
    let θt := generalizedSGDIter h η ξ ω θ₀ t
    generalizedSGDStep (η t) (ξ t) θt (h θt (ω t))

/-- Evaluation of `generalizedSGDIter` at `0`. -/
@[simp, grind =]
theorem generalizedSGDIter_zero [Add E] [SMul ℝ E] (h : E → Ω → E)
    (η ξ : ℕ → ℝ) (ω : ℕ → Ω) (θ₀ : E) :
    generalizedSGDIter h η ξ ω θ₀ 0 = θ₀ := (rfl)

/-- Evaluation of `generalizedSGDIter` at `t + 1`. -/
@[simp, grind =]
theorem generalizedSGDIter_succ [Add E] [SMul ℝ E] (h : E → Ω → E)
    (η ξ : ℕ → ℝ) (ω : ℕ → Ω) (θ₀ : E) (t : ℕ) :
    generalizedSGDIter h η ξ ω θ₀ (t + 1) =
      generalizedSGDIter h η ξ ω θ₀ t +
        (η t * ξ t) • h (generalizedSGDIter h η ξ ω θ₀ t) (ω t) := (rfl)

end Definitions

/-- Bounded positive perturbations preserve `IsRobbinsMonroStepSize`. -/
theorem isRobbinsMonroStepSize_mul_of_mem_Icc {η ξ : ℕ → ℝ} {a b : ℝ}
    (hη : IsRobbinsMonroStepSize η) (ha : 0 < a) (hξ : ∀ t, ξ t ∈ Set.Icc a b) :
    IsRobbinsMonroStepSize (fun t ↦ η t * ξ t) := by
  rw [isRobbinsMonroStepSize_iff]
  refine ⟨fun t ↦ mul_nonneg (hη.nonneg t) (lt_of_lt_of_le ha (hξ t).1).le, fun hsum ↦ ?_, ?_⟩
  · apply hη.not_summable
    refine Summable.of_nonneg_of_le hη.nonneg (fun t ↦ ?_) (hsum.mul_left a⁻¹)
    have hle : a * η t ≤ η t * ξ t := by
      rw [mul_comm a (η t)]; exact mul_le_mul_of_nonneg_left (hξ t).1 (hη.nonneg t)
    calc η t = a⁻¹ * (a * η t) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * (η t * ξ t) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha.le)
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (hη.summable_sq.mul_left (b ^ 2))
    have hsq : (ξ t) ^ 2 ≤ b ^ 2 := by nlinarith [(hξ t).1, (hξ t).2, ha]
    calc (η t * ξ t) ^ 2 = (ξ t) ^ 2 * (η t) ^ 2 := by ring
      _ ≤ b ^ 2 * (η t) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Pathwise transfer of `IsKushnerClarkNoise` from schedule `η` with scaled noise `ξ • M` to
perturbed schedule `η * ξ` with noise `M` whenever `ξ k ∈ [a, b]` (`0 < a`). -/
theorem isKushnerClarkNoise_mul_of_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η ξ : ℕ → ℝ} {M : ℕ → E} {a b : ℝ}
    (hη_nn : ∀ t, 0 ≤ η t) (ha : 0 < a) (hξ : ∀ t, ξ t ∈ Set.Icc a b)
    (hKC : IsKushnerClarkNoise η (fun k ↦ ξ k • M k)) :
    IsKushnerClarkNoise (fun k ↦ η k * ξ k) M := by
  rw [isKushnerClarkNoise_iff] at hKC ⊢
  intro T hT ε hε
  obtain ⟨N, hN⟩ := hKC (T / a) (div_pos hT ha) ε hε
  refine ⟨N, fun n hn m hnm hclock ↦ ?_⟩
  have hclock_η : stepClock η m ≤ stepClock η n + T / a := by
    have hsub : a * (stepClock η m - stepClock η n) ≤
        stepClock (fun k ↦ η k * ξ k) m - stepClock (fun k ↦ η k * ξ k) n := by
      rw [stepClock_sub_of_le hnm, stepClock_sub_of_le hnm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm a (η k)]; exact mul_le_mul_of_nonneg_left (hξ k).1 (hη_nn k)
    have hdiv : stepClock η m - stepClock η n ≤ T / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  rw [Finset.sum_congr rfl fun k _ ↦ mul_smul (η k) (ξ k) (M k)]
  exact hN n hn m hnm hclock_η

section RepairedGSA

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma memLp_smul_of_mem_Icc_gsa
    {w : Ω → ℝ} {d : Ω → E} {a b : ℝ}
    (ha : 0 < a) (hw_meas : StronglyMeasurable w) (hw : ∀ ω, w ω ∈ Set.Icc a b)
    (hd_L2 : MemLp d 2 μ) :
    MemLp (fun ω ↦ w ω • d ω) 2 μ := by
  refine (hd_L2.norm.const_mul b).mono'
    ((hw_meas.smul hd_L2.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (hd_L2.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ congrArg (w ω • ·) hω.symm)) ?_
  filter_upwards with ω
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hw ω).1)]
  exact mul_le_mul_of_nonneg_right (hw ω).2 (norm_nonneg _)

/-- **Repaired Proposition `thm:gsa` (Appendix E, Generalized Stochastic Approximation)**:
under Lipschitz mean field `h`, a continuous ODE semigroup `S` for `h` with strict Lyapunov
function `V` on a compact convex forward-invariant `K` with unique stationary point `θ*`,
bounded iterates `θ t ω ∈ K` a.s., an `L²` martingale-difference noise `M` with
`μ[‖M t‖² | ℱ t] ≤ A + B ‖θ t‖²` a.s., deterministic Robbins–Monro `η > 0`, and adapted
perturbations `ξ t ω ∈ [a, b]` (`0 < a`), the iterates converge almost surely to `θ*`. -/
theorem generalizedSGD_ae_tendsto_of_lyapunov
    {h : E → E} {L : ℝ} (hL : 0 ≤ L) (hh_lip : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {S : ℝ → E → E} (hS : Dynamics.Semigroup.IsContinuousSemigroup S)
    (hS_cont : ∀ y : E, ContinuousOn (fun u ↦ S u y) (Set.Ici 0))
    (hS_deriv : ∀ y : E, ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ S u y) (h (S s y)) (Set.Ici s) s)
    {η : ℕ → ℝ} (hη : IsRobbinsMonroStepSize η) (hη_pos : ∀ t, 0 < η t)
    {ξ : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hξ_adp : StronglyAdapted ℱ ξ)
    (hξ_bdd : ∀ t ω, ξ t ω ∈ Set.Icc a b)
    {θ M : ℕ → Ω → E}
    (hrec : ∀ t ω, θ (t + 1) ω = θ t ω + (η t * ξ t ω) • (h (θ t ω) + M t ω))
    (hM : IsMartingaleDifference M ℱ μ) (hM_L2 : ∀ t, MemLp (M t) 2 μ)
    {A B : ℝ} (hB : 0 ≤ B)
    (hM_var : ∀ t, μ[fun ω' ↦ ‖M t ω'‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun ω ↦ A + B * ‖θ t ω‖ ^ 2)
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_inv : IsForwardInvariant S K)
    (hθK : ∀ᵐ ω ∂μ, ∀ t, θ t ω ∈ K)
    {V : E → ℝ} (hV : Dynamics.Semigroup.IsStrictLyapunovFunction S K V)
    {θStar : E} (h_unique : {z ∈ K | Dynamics.Semigroup.IsStationaryPoint S z} = {θStar}) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ θ t ω) atTop (𝓝 θStar) := by
  let d' : ℕ → Ω → E := fun t ω ↦ ξ t ω • M t ω
  have hd' : IsMartingaleDifference d' ℱ μ :=
    hM.smul_adapted_of_bdd hξ_adp fun t ↦ ⟨b, fun ω ↦ by
      rw [abs_of_pos (lt_of_lt_of_le ha (hξ_bdd t ω).1)]; exact (hξ_bdd t ω).2⟩
  have hd'_L2 : ∀ t, MemLp (d' t) 2 μ := fun t ↦
    memLp_smul_of_mem_Icc_gsa ha ((hξ_adp t).mono (ℱ.le t)) (hξ_bdd t) (hM_L2 t)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hnorm_K : ∀ z ∈ K, ‖z‖ ≤ max R 0 := fun z hz ↦ by
    have hz' : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
    rw [dist_zero_right] at hz'; exact hz'.trans (le_max_left R 0)
  have hcond_all : ∀ᵐ ω ∂μ, ∀ t,
      0 ≤ μ[fun ω' ↦ ‖d' t ω'‖ ^ 2 | ℱ t] ω ∧
      μ[fun ω' ↦ ‖d' t ω'‖ ^ 2 | ℱ t] ω ≤ b ^ 2 * (A + B * ‖θ t ω‖ ^ 2) := by
    rw [ae_all_iff]; intro t
    have hpt : (fun ω' ↦ ‖d' t ω'‖ ^ 2) ≤ᵐ[μ] fun ω' ↦ b ^ 2 * ‖M t ω'‖ ^ 2 :=
      ae_of_all _ fun ω' ↦ by
        dsimp only [d']
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hξ_bdd t ω').1)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [(hξ_bdd t ω').1, (hξ_bdd t ω').2, ha])
          (sq_nonneg _)
    have h1 := condExp_mono (m := ℱ t) (hd'_L2 t).norm.integrable_sq
      ((hM_L2 t).norm.integrable_sq.const_mul (b ^ 2)) hpt
    have h2 := condExp_smul (μ := μ) (b ^ 2) (fun ω' ↦ ‖M t ω'‖ ^ 2) (ℱ t)
    have hnn := condExp_nonneg (m := ℱ t) (ae_of_all μ fun ω' ↦ sq_nonneg ‖d' t ω'‖)
    filter_upwards [hnn, h1, h2, hM_var t] with ω h0 h1ω h2ω h3ω
    change μ[fun ω' ↦ b ^ 2 * ‖M t ω'‖ ^ 2 | ℱ t] ω =
      b ^ 2 * μ[fun ω'' ↦ ‖M t ω''‖ ^ 2 | ℱ t] ω at h2ω
    exact ⟨h0, (h1ω.trans_eq h2ω).trans (mul_le_mul_of_nonneg_left h3ω (sq_nonneg b))⟩
  filter_upwards [ae_isKushnerClarkNoise_on_event hd' hd'_L2 η, hcond_all, hθK]
    with ω hkc hcond hθω
  have hsum : Summable (fun t ↦ η t ^ 2 * μ[fun ω' ↦ ‖d' t ω'‖ ^ 2 | ℱ t] ω) := by
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (sq_nonneg _) (hcond t).1) (fun t ↦ ?_)
      (hη.summable_sq.mul_right (b ^ 2 * (max A 0 + B * (max R 0) ^ 2)))
    refine mul_le_mul_of_nonneg_left
      ((hcond t).2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b))) (sq_nonneg _)
    have hθ_sq : ‖θ t ω‖ ^ 2 ≤ (max R 0) ^ 2 := by
      have hle := hnorm_K (θ t ω) (hθω t); nlinarith [norm_nonneg (θ t ω)]
    linarith [le_max_left A 0, mul_le_mul_of_nonneg_left hθ_sq hB]
  have ha_rm := isRobbinsMonroStepSize_mul_of_mem_Icc hη ha (fun t ↦ hξ_bdd t ω)
  have ha_pos : ∀ t, 0 < η t * ξ t ω :=
    fun t ↦ mul_pos (hη_pos t) (lt_of_lt_of_le ha (hξ_bdd t ω).1)
  have hkc_s := isKushnerClarkNoise_mul_of_mem_Icc (fun t ↦ (hη_pos t).le) ha
    (fun t ↦ hξ_bdd t ω) (hkc hsum)
  exact (tendsto_of_ode_gronwall_lyapunov_convex hL hh_lip hS hS_cont hS_deriv ha_pos
    ha_rm.not_summable ha_rm.tendsto_zero (x := fun t ↦ θ t ω) (ζ := fun t ↦ M t ω)
    (b := fun _ ↦ (0 : E)) (fun t ↦ by simpa using hrec t ω) hkc_s tendsto_const_nhds
    hK hK_conv hK_inv hθω hV h_unique).2

end RepairedGSA

end GeneralizedSGD

end Papers.arxiv_2107_01131
