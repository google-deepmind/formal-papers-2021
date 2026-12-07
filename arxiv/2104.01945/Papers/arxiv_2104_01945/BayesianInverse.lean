module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terrence Alsup, Luca Venturi, Benjamin
   Peherstorfer, "Multilevel Stein variational gradient descent with applications to Bayesian
   inverse problems", arXiv:2104.01945, https://arxiv.org/abs/2104.01945. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01945.CostComplexity
public import PaperLib.Statistics.Bayesian.CovariantInverse

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Density

/-!
# Multilevel SVGD for Bayesian Inverse Problems

This module formalizes the Gaussian-misfit Bayesian inverse problem posterior formulation, the
forward-model $L^2(\pi_0)$ error convergence and SVGD density envelope assumptions, the posterior
Kullback–Leibler stability and geometric convergence rate lemmas, and the continuous MLSVGD cost
complexity theorem for Bayesian inverse problems from Section 4 and Appendix B of Alsup, Venturi,
and Peherstorfer (`arXiv:2104.01945v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.01945».bayesNormalizing`,
  `Papers.«arxiv-2104.01945».bayesPosteriorDensity`,
  `Papers.«arxiv-2104.01945».bayesPosterior`,
  `Papers.«arxiv-2104.01945».bayesPosteriorProb`: Bayesian inverse problem normalizing constant,
  posterior density, posterior measure, and posterior probability measure with positivity, unit
  upper bound, and evaluation API.
* `Papers.«arxiv-2104.01945».IsModelErrorConvergent`,
  `Papers.«arxiv-2104.01945».IsSVGDEnvelopeBounded`,
  `Papers.«arxiv-2104.01945».isSVGDEnvelopeBounded_of_rnDeriv_le`: forward-model $L^2(\pi_0)$
  error convergence and SVGD density envelope boundedness with Radon–Nikodym density bridge.
* `Papers.«arxiv-2104.01945».exists_bayesPosterior_uniform_bounds`,
  `Papers.«arxiv-2104.01945».klDiv_bayesPosterior_le_linear`,
  `Papers.«arxiv-2104.01945».klDiv_bayesPosterior_le_linear_eventually`,
  `Papers.«arxiv-2104.01945».bayesInverse_bias_and_mlbias_convergent`,
  `Papers.«arxiv-2104.01945».exists_prior_init_klDiv_bound`,
  `Papers.«arxiv-2104.01945».bayesPriorInitKLBound`: uniform Lemma 1 bounds, linear $L^2(\pi_0)$
  Kullback–Leibler stability between Bayesian posteriors, geometric fidelity and consecutive-level
  bias decay, and uniform prior-initialization relative entropy bounds.
* `Papers.«arxiv-2104.01945».klRemainder_bayesPosterior_le`,
  `Papers.«arxiv-2104.01945».bayesInverse_mlsvgd_cost_complexity`,
  `Papers.«arxiv-2104.01945».bayesInverse_mlsvgd_cost_complexity_anchored`,
  `Papers.«arxiv-2104.01945».bayesInverse_mlsvgd_cost_complexity_prior_init`,
  `Papers.«arxiv-2104.01945».bayesInverse_mlsvgd_cost_complexity_of_b1_le_one`,
  `Papers.«arxiv-2104.01945».bayesInverse_mlsvgd_cost_complexity_anchored_of_b1_le_one`:
  three-measure posterior remainder bound and continuous MLSVGD cost complexity theorems for
  Bayesian inverse problems.

## Source correspondence

* `arXiv:2104.01945v1`, Section 4: Bayesian posterior (Eq. (33)), normalizing constant
  (Eq. (34)), model error assumption (Assumption 5), SVGD density envelope assumption
  (Assumption 6), and Bayesian inverse problem MLSVGD cost complexity (Theorem 1).
* `arXiv:2104.01945v1`, Appendix B: posterior KL stability (Lemma 1) and geometric bias
  convergence (Lemma 2).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2104_01945

/-! ### Bayesian inverse problem posteriors -/

section BayesianPosterior

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι]

/-- Normalizing constant $Z = \int_\Theta \exp(-\frac{1}{2}\|y - G(\theta)\|_{\Gamma^{-1}}^2)\,
\mathrm{d}\pi_0(\theta)$ of the Gaussian-misfit Bayesian inverse problem posterior. -/
@[expose] noncomputable def bayesNormalizing (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) : ℝ :=
  ProbabilityTheory.covPosteriorPartition π₀ Γ y G

/-- Definitional formula for `bayesNormalizing`. -/
theorem bayesNormalizing_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    bayesNormalizing π₀ Γ y G = ProbabilityTheory.covPosteriorPartition π₀ Γ y G := rfl

/-- Evaluation of `bayesNormalizing` as an exponential integral over the prior `π₀`. -/
@[simp, grind =]
theorem bayesNormalizing_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    bayesNormalizing π₀ Γ y G = ∫ θ, Real.exp (-covMisfitPotential Γ y G θ) ∂π₀ :=
  ProbabilityTheory.covPosteriorPartition_apply π₀ Γ y G

/-- Normalized posterior density with respect to the prior `π₀`. -/
@[expose] noncomputable def bayesPosteriorDensity (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  ProbabilityTheory.covPosteriorDensity π₀ Γ y G θ

/-- Definitional formula for `bayesPosteriorDensity`. -/
theorem bayesPosteriorDensity_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    bayesPosteriorDensity π₀ Γ y G = ProbabilityTheory.covPosteriorDensity π₀ Γ y G := rfl

/-- Pointwise evaluation of `bayesPosteriorDensity`. -/
@[simp, grind =]
theorem bayesPosteriorDensity_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    bayesPosteriorDensity π₀ Γ y G θ =
      (bayesNormalizing π₀ Γ y G)⁻¹ * covMisfitLikelihood Γ y G θ :=
  ProbabilityTheory.covPosteriorDensity_apply π₀ Γ y G θ

/-- Bayesian posterior measure on `Θ` with prior `π₀`, covariance `Γ`, observation `y`,
and forward map `G`. -/
@[expose] noncomputable def bayesPosterior (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) : Measure Θ :=
  ProbabilityTheory.covPosterior π₀ Γ y G

/-- Definitional formula for `bayesPosterior`. -/
theorem bayesPosterior_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    bayesPosterior π₀ Γ y G = ProbabilityTheory.covPosterior π₀ Γ y G := rfl

/-- Evaluation of `bayesPosterior` on a measurable set. -/
@[simp, grind =]
theorem bayesPosterior_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) {s : Set Θ} (hs : MeasurableSet s) :
    bayesPosterior π₀ Γ y G s =
      ∫⁻ θ in s, ENNReal.ofReal (bayesPosteriorDensity π₀ Γ y G θ) ∂π₀ :=
  ProbabilityTheory.covPosterior_apply π₀ Γ y G hs

/-- Strict positivity of `bayesNormalizing` for `Γ.PosDef` and measurable `G`. -/
theorem bayesNormalizing_pos {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    0 < bayesNormalizing π₀ Γ y G :=
  ProbabilityTheory.covPosteriorPartition_pos hΓ y hG

/-- Upper bound `bayesNormalizing π₀ Γ y G ≤ 1` for a probability prior `π₀`. -/
theorem bayesNormalizing_le_one {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    bayesNormalizing π₀ Γ y G ≤ 1 :=
  ProbabilityTheory.covPosteriorPartition_le_one hΓ y hG

/-- `bayesPosterior π₀ Γ y G` is a probability measure for `Γ.PosDef` and measurable `G`. -/
theorem isProbabilityMeasure_bayesPosterior {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    IsProbabilityMeasure (bayesPosterior π₀ Γ y G) :=
  ProbabilityTheory.isProbabilityMeasure_covPosterior hΓ y hG

/-- Bayesian posterior packaged as a `ProbabilityMeasure Θ`. -/
@[expose] noncomputable def bayesPosteriorProb (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) : ProbabilityMeasure Θ :=
  ⟨bayesPosterior π₀ Γ y G, isProbabilityMeasure_bayesPosterior hΓ y hG⟩

/-- Coercion of `bayesPosteriorProb` to `Measure Θ` equals `bayesPosterior`. -/
@[simp, grind =]
theorem coe_bayesPosteriorProb (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    (bayesPosteriorProb π₀ hΓ y hG : Measure Θ) = bayesPosterior π₀ Γ y G := rfl

end BayesianPosterior

/-! ### Forward-model error convergence and SVGD density envelope assumptions -/

section InverseAssumptions

/-- Convergence in $L^2(\pi_0)$ of approximate forward models `G_seq l` to `G` at rate `ψ l → 0`
for all `1 ≤ l`. -/
@[expose] def IsModelErrorConvergent {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (π₀ : Measure Θ) (G : Θ → EuclideanSpace ℝ (Fin m))
    (G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)) (ψ : ℕ → ℝ) : Prop :=
  (∀ l : ℕ, 1 ≤ l → 0 < ψ l) ∧ Filter.Tendsto ψ Filter.atTop (𝓝 0) ∧
    ∀ l : ℕ, 1 ≤ l →
      MemLp (fun θ ↦ G θ - G_seq l θ) 2 π₀ ∧ l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) ≤ ψ l

/-- Uniform envelope bound `(mlsvgdMeasure flow μ₀ T l : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀`
along the multilevel SVGD trajectory for all `1 ≤ l`, with `0 < b₃`. -/
@[expose] def IsSVGDEnvelopeBounded {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (μ₀ : ProbabilityMeasure Θ) (T : ℕ → ℝ) (π₀ : Measure Θ) (b₃ : ℝ) : Prop :=
  0 < b₃ ∧ ∀ l : ℕ, 1 ≤ l → (mlsvgdMeasure flow μ₀ T l : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀

/-- Density bridge: if `π₀` has density `p₀` with respect to a `σ`-finite measure `ξ` and each
level `1 ≤ l` of `mlsvgdMeasure flow μ₀ T l` is absolutely continuous with respect to `ξ` with
Radon–Nikodym derivative bounded `ξ`-a.e. by `ENNReal.ofReal (b₃ * p₀ θ)`, then
`IsSVGDEnvelopeBounded flow μ₀ T π₀ b₃` holds. -/
theorem isSVGDEnvelopeBounded_of_rnDeriv_le {Θ : Type*} [MeasurableSpace Θ]
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    {μ₀ : ProbabilityMeasure Θ} {T : ℕ → ℝ} {π₀ ξ : Measure Θ} [SigmaFinite ξ]
    {p₀ : Θ → ℝ} {b₃ : ℝ} (hb₃ : 0 < b₃)
    (hπ₀ : π₀ = ξ.withDensity (fun θ ↦ ENNReal.ofReal (p₀ θ)))
    (hac : ∀ l : ℕ, 1 ≤ l → (mlsvgdMeasure flow μ₀ T l : Measure Θ) ≪ ξ)
    (hrn : ∀ l : ℕ, 1 ≤ l →
      (mlsvgdMeasure flow μ₀ T l : Measure Θ).rnDeriv ξ ≤ᵐ[ξ]
        fun θ ↦ ENNReal.ofReal (b₃ * p₀ θ)) :
    IsSVGDEnvelopeBounded flow μ₀ T π₀ b₃ := by
  refine ⟨hb₃, fun l hl ↦ Measure.le_iff.mpr fun s hs ↦ ?_⟩
  have hle : ∀ᵐ θ ∂ξ, θ ∈ s →
      (mlsvgdMeasure flow μ₀ T l : Measure Θ).rnDeriv ξ θ ≤
        ENNReal.ofReal b₃ * ENNReal.ofReal (p₀ θ) := by
    filter_upwards [hrn l hl] with θ hθ _
    exact hθ.trans_eq (ENNReal.ofReal_mul hb₃.le)
  calc (mlsvgdMeasure flow μ₀ T l : Measure Θ) s
      = ∫⁻ θ in s, (mlsvgdMeasure flow μ₀ T l : Measure Θ).rnDeriv ξ θ ∂ξ :=
        (Measure.setLIntegral_rnDeriv (hac l hl) s).symm
    _ ≤ ∫⁻ θ in s, ENNReal.ofReal b₃ * ENNReal.ofReal (p₀ θ) ∂ξ :=
        setLIntegral_mono_ae' hs hle
    _ = ENNReal.ofReal b₃ * ∫⁻ θ in s, ENNReal.ofReal (p₀ θ) ∂ξ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal b₃ * π₀ s := by rw [hπ₀, withDensity_apply _ hs]
    _ = (ENNReal.ofReal b₃ • π₀) s := by rw [smul_apply, smul_eq_mul]

end InverseAssumptions

/-! ### Posterior KL stability and geometric convergence rates -/

section AppendixBLemmas

private lemma l2Norm_sub_le {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} {u v : Θ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 π₀) (hv : MemLp v 2 π₀) :
    l2Norm π₀ (fun θ ↦ u θ - v θ) ≤ l2Norm π₀ u + l2Norm π₀ v := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def, ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le one_le_two)

private lemma klDiv_bayesPosterior_le_of_l2 {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    {b₁ b₂ : ℝ} (hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂)
    (hb₁ : l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) ≤ b₁)
    (hb₂₁ : (bayesNormalizing π₀ Γ y G₁)⁻¹ ≤ b₂)
    (hb₂₂ : (bayesNormalizing π₀ Γ y G₂)⁻¹ ≤ b₂) :
    klDiv (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ)) := by
  rw [bayesPosterior_def, bayesPosterior_def, l2Norm_def]
  exact klDiv_covPosterior_le_of_bounds hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
    hb₁_nn hb₂_nn ((l2Norm_def _ _).symm.trans_le hb₁) hb₂₁ hb₂₂

private lemma l2Norm_inv_lin_sub_sub_le {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {u v : Θ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 π₀) (hv : MemLp v 2 π₀) :
    l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - u θ - v θ)) ≤
      ‖(Γ⁻¹.toEuclideanLin.toContinuousLinearMap :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ *
        (‖2 • y‖ + l2Norm π₀ u + l2Norm π₀ v) := by
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have h2y_mem : MemLp (fun _ : Θ ↦ 2 • y) 2 π₀ := memLp_const (2 • y)
  have h2y_sub_uv : MemLp (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ := (h2y_mem.sub hu).sub hv
  have h1 : eLpNorm (fun θ ↦ T (2 • y - u θ - v θ)) 2 π₀ ≤
      ‖T‖₊ • eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (T.continuous.comp_aestronglyMeasurable h2y_sub_uv.aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ T.le_opNNNorm (2 • y - u θ - v θ)) 2
  have h2 : eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ ≤
      eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀ + eLpNorm u 2 π₀ + eLpNorm v 2 π₀ :=
    (eLpNorm_sub_le one_le_two).trans
      (add_le_add_left (eLpNorm_sub_le one_le_two) (eLpNorm v 2 π₀))
  have h3 : (eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀).toReal ≤ ‖2 • y‖ := by
    rw [eLpNorm_const (2 • y) (by norm_num) (IsProbabilityMeasure.ne_zero π₀)]; simp
  rw [l2Norm_def, l2Norm_def, l2Norm_def]
  calc (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - u θ - v θ)) 2 π₀).toReal
      ≤ (‖T‖₊ • eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h2y_sub_uv.eLpNorm_ne_top) h1
    _ = ‖T‖ * (eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀).toReal := by simp [ENNReal.smul_def]
    _ ≤ ‖T‖ * (eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀ + eLpNorm u 2 π₀ + eLpNorm v 2 π₀).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨h2y_mem.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩,
            hv.eLpNorm_ne_top⟩) h2) (norm_nonneg T)
    _ = ‖T‖ * ((eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀).toReal +
          (eLpNorm u 2 π₀).toReal + (eLpNorm v 2 π₀).toReal) := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h2y_mem.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩)
          hv.eLpNorm_ne_top, ENNReal.toReal_add h2y_mem.eLpNorm_ne_top hu.eLpNorm_ne_top]
    _ ≤ ‖T‖ * (‖2 • y‖ + (eLpNorm u 2 π₀).toReal + (eLpNorm v 2 π₀).toReal) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg T)

/-- Existence of uniform Lemma 1 constants `b₁ > 0` and `b₂ > 0` bounding the $L^2(\pi_0)$
covariance-weighted residual norms and inverse normalizing constants across all levels `l : ℕ`
along an $L^2(\pi_0)$-convergent forward-model hierarchy `G_seq l → G`. -/
theorem exists_bayesPosterior_uniform_bounds {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {ψ : ℕ → ℝ} (hconv : IsModelErrorConvergent π₀ G G_seq ψ) :
    ∃ b₁ > 0, ∃ b₂ > 0,
      (∀ l₁ l₂ : ℕ,
        l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁) ∧
      (∀ l : ℕ,
        l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁) ∧
      (∀ l : ℕ, (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂) ∧
      (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂ ∧
      (∃ Mψ ≥ 0, ∀ l : ℕ, l2Norm π₀ (G_seq l) ≤ l2Norm π₀ G + Mψ) := by
  let ψ' : ℕ → ℝ := fun l ↦ if l = 0 then l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) else ψ l
  have hψ'_bound : ∀ l : ℕ, l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) ≤ ψ' l := fun l ↦ by
    rcases eq_or_ne l 0 with rfl | hl
    · simp [ψ']
    · simp only [ψ', hl, ↓reduceIte]; exact (hconv.2.2 l (Nat.one_le_iff_ne_zero.mpr hl)).2
  have hψ'_tendsto : Tendsto ψ' atTop (𝓝 0) := by
    refine hconv.2.1.congr' ?_
    filter_upwards [eventually_atTop.mpr ⟨1, fun l hl ↦ hl⟩] with l hl
    have hl0 : l ≠ 0 := by omega
    simp [ψ', hl0]
  obtain ⟨Rψ, hRψ⟩ := (Metric.isBounded_range_of_tendsto ψ' hψ'_tendsto).subset_closedBall (0 : ℝ)
  let Mψ : ℝ := max Rψ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ'_le : ∀ l, ψ' l ≤ Mψ := fun l ↦ by
    have hmem : ψ' l ∈ Metric.closedBall (0 : ℝ) Rψ := hRψ (Set.mem_range_self l)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact (le_abs_self (ψ' l)).trans (hmem.trans (le_max_left _ _))
  have hG_seq_norm_le : ∀ l, l2Norm π₀ (G_seq l) ≤ l2Norm π₀ G + Mψ := fun l ↦ by
    have heq : G_seq l = fun θ ↦ G θ - (G θ - G_seq l θ) := by ext θ; simp
    have htr : l2Norm π₀ (G_seq l) ≤ l2Norm π₀ G + l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) := by
      conv_lhs => rw [heq]
      exact l2Norm_sub_le hG_L2 (hG_L2.sub (hG_seq_L2 l))
    linarith [hψ'_bound l, hψ'_le l]
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have hG_norm_nn : 0 ≤ l2Norm π₀ G := l2Norm_nonneg π₀ G
  let b₁ : ℝ := ‖T‖ * (‖2 • y‖ + 2 * (l2Norm π₀ G + Mψ)) + 1
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₁_pair : ∀ {u v : Θ → EuclideanSpace ℝ (Fin m)}, MemLp u 2 π₀ → MemLp v 2 π₀ →
      l2Norm π₀ u ≤ l2Norm π₀ G + Mψ → l2Norm π₀ v ≤ l2Norm π₀ G + Mψ →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - u θ - v θ)) ≤ b₁ := by
    intro u v hu hv h1 h2
    have h := l2Norm_inv_lin_sub_sub_le Γ y hu hv
    have hT_nn : 0 ≤ ‖T‖ := norm_nonneg T
    dsimp [b₁]
    nlinarith
  have hb₁_G_seq : ∀ l,
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G θ - G_seq l θ)) ≤ b₁ := fun l ↦
    hb₁_pair hG_L2 (hG_seq_L2 l) (by linarith) (hG_seq_norm_le l)
  have hZ_lim : Tendsto (fun l ↦ bayesNormalizing π₀ Γ y (G_seq l)) atTop
      (𝓝 (bayesNormalizing π₀ Γ y G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (by simpa using (hψ'_tendsto.const_mul (2⁻¹ * b₁)))
    rw [Real.norm_eq_abs, abs_sub_comm, bayesNormalizing_def, bayesNormalizing_def]
    calc |covPosteriorPartition π₀ Γ y G - covPosteriorPartition π₀ Γ y (G_seq l)|
        ≤ 2⁻¹ * l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) *
            l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G θ - G_seq l θ)) := by
          rw [l2Norm_def, l2Norm_def]
          exact abs_covPosteriorPartition_sub_le hΓ y hG_meas (hG_seq_meas l) hG_L2 (hG_seq_L2 l)
      _ ≤ 2⁻¹ * l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) * b₁ :=
          mul_le_mul_of_nonneg_left (hb₁_G_seq l) (mul_nonneg (by positivity) (l2Norm_nonneg _ _))
      _ ≤ 2⁻¹ * ψ' l * b₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ'_bound l) (by positivity))
            hb₁_pos.le
      _ = 2⁻¹ * b₁ * ψ' l := by ring
  let Z := bayesNormalizing π₀ Γ y G
  have hZ_pos : 0 < Z := bayesNormalizing_pos hΓ y hG_meas
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hZ_lim (Z / 2) (half_pos hZ_pos)
  let S : Finset ℕ := Finset.range (L + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  let z₀ : ℝ := min (Z / 2) (S.inf' hS_ne (fun l ↦ bayesNormalizing π₀ Γ y (G_seq l)))
  have hz₀_pos : 0 < z₀ := lt_min (half_pos hZ_pos)
    ((Finset.lt_inf'_iff hS_ne).mpr fun l _ ↦ bayesNormalizing_pos hΓ y (hG_seq_meas l))
  have hz₀_le_Z : z₀ ≤ Z := (min_le_left _ _).trans (by linarith)
  have hz₀_le_seq : ∀ l, z₀ ≤ bayesNormalizing π₀ Γ y (G_seq l) := fun l ↦ by
    rcases le_total L l with hLl | hlL
    · have hdist : |bayesNormalizing π₀ Γ y (G_seq l) - Z| < Z / 2 :=
        Real.dist_eq (bayesNormalizing π₀ Γ y (G_seq l)) Z ▸ hL l hLl
      exact (min_le_left _ _).trans
        (by linarith [neg_abs_le (bayesNormalizing π₀ Γ y (G_seq l) - Z)])
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hlL)))
  let b₂ : ℝ := z₀⁻¹
  exact ⟨b₁, hb₁_pos, b₂, inv_pos.mpr hz₀_pos,
    fun l₁ l₂ ↦ hb₁_pair (hG_seq_L2 l₁) (hG_seq_L2 l₂) (hG_seq_norm_le l₁) (hG_seq_norm_le l₂),
    fun l ↦ hb₁_pair (hG_seq_L2 l) hG_L2 (hG_seq_norm_le l) (by linarith),
    fun l ↦ inv_anti₀ hz₀_pos (hz₀_le_seq l), inv_anti₀ hz₀_pos hz₀_le_Z,
    ⟨Mψ, hMψ_nn, hG_seq_norm_le⟩⟩

private lemma l2Norm_sub_seq_le {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} {G : Θ → EuclideanSpace ℝ (Fin m)}
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_L2 : MemLp G 2 π₀) (hG_seq_L2 : ∀ k, MemLp (G_seq k) 2 π₀)
    {b₀ s α : ℝ} (hs : 1 < s) (l : ℕ) (hl : 1 ≤ l)
    (h1 : l2Norm π₀ (fun θ ↦ G θ - G_seq (l - 1) θ) ≤ b₀ * s ^ (-α * ((l - 1 : ℕ) : ℝ)))
    (h2 : l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) ≤ b₀ * s ^ (-α * (l : ℝ))) :
    l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ) ≤
      b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ)) := by
  have heq : (fun θ ↦ G_seq (l - 1) θ - G_seq l θ) =
      fun θ ↦ (G θ - G_seq l θ) - (G θ - G_seq (l - 1) θ) := by ext θ; simp
  have hnorm_tri : l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ) ≤
      l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) + l2Norm π₀ (fun θ ↦ G θ - G_seq (l - 1) θ) := by
    rw [heq]; exact l2Norm_sub_le (hG_L2.sub (hG_seq_L2 l)) (hG_L2.sub (hG_seq_L2 (l - 1)))
  have hrpow : s ^ (-α * ((l - 1 : ℕ) : ℝ)) = s ^ α * s ^ (-α * (l : ℝ)) := by
    rw [Nat.cast_sub hl, Nat.cast_one, ← Real.rpow_add (by linarith)]; congr 1; ring
  calc l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ)
      ≤ b₀ * s ^ (-α * (l : ℝ)) + b₀ * s ^ (-α * ((l - 1 : ℕ) : ℝ)) := by linarith
    _ = b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ)) := by rw [hrpow]; ring

/-- Linear $L^2(\pi_0)$ Kullback–Leibler stability between Gaussian-misfit Bayesian posteriors
along an $L^2(\pi_0)$-convergent forward-model hierarchy `G_seq l → G`. -/
theorem klDiv_bayesPosterior_le_linear {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {ψ : ℕ → ℝ} (hconv : IsModelErrorConvergent π₀ G G_seq ψ) :
    ∃ b₁ > 0, ∃ b₂ > 0,
      (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
        klDiv (bayesPosterior π₀ Γ y (G_seq l₁)) (bayesPosterior π₀ Γ y (G_seq l₂)) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ *
            l2Norm π₀ (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ))) ∧
      (∀ l : ℕ, 1 ≤ l →
        klDiv (bayesPosterior π₀ Γ y (G_seq l)) (bayesPosterior π₀ Γ y G) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ *
            l2Norm π₀ (fun θ ↦ G_seq l θ - G θ))) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁_seq, hb₁_G, hb₂_seq, hb₂_G, _⟩ :=
    exists_bayesPosterior_uniform_bounds hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hconv
  exact ⟨b₁, hb₁, b₂, hb₂,
    fun l₁ l₂ _ _ ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l₁) (hG_seq_meas l₂)
      (hG_seq_L2 l₁) (hG_seq_L2 l₂) hb₁.le hb₂.le (hb₁_seq l₁ l₂) (hb₂_seq l₁) (hb₂_seq l₂),
    fun l _ ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l) hG_meas
      (hG_seq_L2 l) hG_L2 hb₁.le hb₂.le (hb₁_G l) (hb₂_seq l) hb₂_G⟩

/-- Asymptotic tail formulation of linear $L^2(\pi_0)$ Kullback–Leibler stability between
Bayesian posteriors for sufficiently large levels `N₀ ≤ l₁, l₂`. -/
theorem klDiv_bayesPosterior_le_linear_eventually {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {ψ : ℕ → ℝ} (hconv : IsModelErrorConvergent π₀ G G_seq ψ) :
    ∃ C > 0, ∃ N₀ : ℕ,
      (∀ l₁ l₂ : ℕ, N₀ ≤ l₁ → N₀ ≤ l₂ →
        klDiv (bayesPosterior π₀ Γ y (G_seq l₁)) (bayesPosterior π₀ Γ y (G_seq l₂)) ≤
          ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ))) ∧
      (∀ l : ℕ, N₀ ≤ l →
        klDiv (bayesPosterior π₀ Γ y (G_seq l)) (bayesPosterior π₀ Γ y G) ≤
          ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l θ - G θ))) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hseq, htar⟩ :=
    klDiv_bayesPosterior_le_linear hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hconv
  exact ⟨(3 / 2 : ℝ) * b₁ * b₂, by positivity, 1, hseq, htar⟩

/-- Geometric fidelity and consecutive-level Kullback–Leibler bias decay given a linear
$L^2(\pi_0)$ posterior stability constant `C > 0` and geometric forward error rate
`b₀ * s ^ (-α * l)`. -/
theorem bayesInverse_bias_and_mlbias_convergent_of_linear {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {μ₀ : ProbabilityMeasure Θ} {s α b₀ k₀ C : ℝ}
    (hs : 1 < s) (hα : 0 < α) (hb₀ : 0 < b₀) (hk₀_pos : 0 < k₀) (hC : 0 < C)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hk₀ : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀)
    (hkl_seq : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
      klDiv (bayesPosterior π₀ Γ y (G_seq l₁)) (bayesPosterior π₀ Γ y (G_seq l₂)) ≤
        ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ)))
    (hkl_tar : ∀ l : ℕ, 1 ≤ l →
      klDiv (bayesPosterior π₀ Γ y (G_seq l)) (bayesPosterior π₀ Γ y G) ≤
        ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l θ - G θ))) :
    let π_seq : ℕ → ProbabilityMeasure Θ := fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)
    let π_tar : ProbabilityMeasure Θ := bayesPosteriorProb π₀ hΓ y hG_meas
    IsBiasConvergent μ₀ π_seq π_tar s α k₀ (C * b₀) ∧
      IsMLBiasConvergentFromOne π_seq s α (C * b₀ * (1 + s ^ α)) := by
  have hCb₀_pos : 0 < C * b₀ := mul_pos hC hb₀
  have hs_alpha_pos : 0 < 1 + s ^ α := by linarith [Real.rpow_pos_of_pos (by linarith : 0 < s) α]
  refine ⟨⟨hs, hα, hk₀_pos, hCb₀_pos, fun l hl ↦ ⟨hk₀ l hl, ?_⟩⟩,
    ⟨hs, hα, mul_pos hCb₀_pos hs_alpha_pos, fun l hl ↦ ?_⟩⟩
  · have hnorm_symm : l2Norm π₀ (fun θ ↦ G_seq l θ - G θ) =
        l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) := by
      have hneg : (fun θ ↦ G_seq l θ - G θ) = -(fun θ ↦ G θ - G_seq l θ) := by ext θ; simp
      rw [l2Norm_def, l2Norm_def, hneg, eLpNorm_neg]
    refine (hkl_tar l hl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hnorm_symm]
    calc C * l2Norm π₀ (fun θ ↦ G θ - G_seq l θ)
        ≤ C * (b₀ * s ^ (-α * (l : ℝ))) := mul_le_mul_of_nonneg_left (hconv.2.2 l hl).2 hC.le
      _ = C * b₀ * s ^ (-α * (l : ℝ)) := by ring
  · refine (hkl_seq (l - 1) l (by omega) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiff := l2Norm_sub_seq_le hG_L2 hG_seq_L2 hs l (by omega)
      (hconv.2.2 (l - 1) (by omega)).2 (hconv.2.2 l (by omega)).2
    calc C * l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ)
        ≤ C * (b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ))) := mul_le_mul_of_nonneg_left hdiff hC.le
      _ = C * b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ)) := by ring

/-- When the forward-model $L^2(\pi_0)$ approximation error decays geometrically as
`b₀ * s ^ (-α * l)`, the induced Bayesian posterior hierarchy satisfies geometric target bias
convergence and consecutive-level KL convergence from level `1`. -/
theorem bayesInverse_bias_and_mlbias_convergent {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {μ₀ : ProbabilityMeasure Θ} {s α b₀ k₀ : ℝ}
    (hs : 1 < s) (hα : 0 < α) (hb₀ : 0 < b₀) (hk₀_pos : 0 < k₀)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hk₀ : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀) :
    ∃ C > 0,
      let π_seq : ℕ → ProbabilityMeasure Θ := fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)
      let π_tar : ProbabilityMeasure Θ := bayesPosteriorProb π₀ hΓ y hG_meas
      IsBiasConvergent μ₀ π_seq π_tar s α k₀ (C * b₀) ∧
        IsMLBiasConvergentFromOne π_seq s α (C * b₀ * (1 + s ^ α)) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hkl_seq, hkl_tar⟩ :=
    klDiv_bayesPosterior_le_linear hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hconv
  exact ⟨(3 / 2 : ℝ) * b₁ * b₂, by positivity,
    bayesInverse_bias_and_mlbias_convergent_of_linear hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2
      hs hα hb₀ hk₀_pos (by positivity) hconv hk₀ hkl_seq hkl_tar⟩

/-- Full consecutive-level KL convergence `IsMLBiasConvergent` from level `0` when the level-`0`
forward map `G_seq 0` also satisfies `l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) ≤ b₀`. -/
theorem bayesInverse_bias_and_mlbias_convergent_of_zero {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {μ₀ : ProbabilityMeasure Θ} {s α b₀ k₀ : ℝ}
    (hs : 1 < s) (hα : 0 < α) (hb₀ : 0 < b₀) (hk₀_pos : 0 < k₀)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hzero : l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) ≤ b₀)
    (hk₀ : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀) :
    ∃ C > 0,
      let π_seq : ℕ → ProbabilityMeasure Θ := fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)
      let π_tar : ProbabilityMeasure Θ := bayesPosteriorProb π₀ hΓ y hG_meas
      IsBiasConvergent μ₀ π_seq π_tar s α k₀ (C * b₀) ∧
        IsMLBiasConvergent π_seq s α (C * b₀ * (1 + s ^ α)) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁_seq, hb₁_G, hb₂_seq, hb₂_G, _⟩ :=
    exists_bayesPosterior_uniform_bounds hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hconv
  let C : ℝ := (3 / 2 : ℝ) * b₁ * b₂
  have hC : 0 < C := by positivity
  have hkl_seq_all : ∀ l₁ l₂ : ℕ,
      klDiv (bayesPosterior π₀ Γ y (G_seq l₁)) (bayesPosterior π₀ Γ y (G_seq l₂)) ≤
        ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ)) := fun l₁ l₂ ↦
    klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l₁) (hG_seq_meas l₂)
      (hG_seq_L2 l₁) (hG_seq_L2 l₂) hb₁.le hb₂.le (hb₁_seq l₁ l₂) (hb₂_seq l₁) (hb₂_seq l₂)
  obtain ⟨hbias, _⟩ := bayesInverse_bias_and_mlbias_convergent_of_linear hΓ y
    hG_meas hG_L2 hG_seq_meas hG_seq_L2 hs hα hb₀ hk₀_pos hC hconv hk₀
    (fun l₁ l₂ _ _ ↦ hkl_seq_all l₁ l₂)
    (fun l _ ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l) hG_meas
      (hG_seq_L2 l) hG_L2 hb₁.le hb₂.le (hb₁_G l) (hb₂_seq l) hb₂_G)
  have hk₂_pos : 0 < C * b₀ * (1 + s ^ α) :=
    mul_pos (mul_pos hC hb₀) (by linarith [Real.rpow_pos_of_pos (by linarith : 0 < s) α])
  refine ⟨C, hC, hbias, ⟨hs, hα, hk₂_pos, fun l hl ↦ ?_⟩⟩
  refine (hkl_seq_all (l - 1) l).trans (ENNReal.ofReal_le_ofReal ?_)
  have herr_prev : l2Norm π₀ (fun θ ↦ G θ - G_seq (l - 1) θ) ≤
      b₀ * s ^ (-α * ((l - 1 : ℕ) : ℝ)) := by
    rcases eq_or_lt_of_le hl with rfl | hl_gt
    · simpa using hzero
    · exact (hconv.2.2 (l - 1) (by omega)).2
  have hdiff := l2Norm_sub_seq_le hG_L2 hG_seq_L2 hs l hl herr_prev (hconv.2.2 l hl).2
  calc C * l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ)
      ≤ C * (b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ))) := mul_le_mul_of_nonneg_left hdiff hC.le
    _ = C * b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ)) := by ring

/-- Uniform prior-initialization KL bound: when initializing at the prior `π₀`,
`klDiv π₀ (bayesPosterior π₀ Γ y (G_seq l))` is uniformly bounded above by a positive finite
constant `k₀` across all approximation levels `l`. -/
theorem exists_prior_init_klDiv_bound {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {ψ : ℕ → ℝ} (hconv : IsModelErrorConvergent π₀ G G_seq ψ) :
    ∃ k₀ > 0, ∀ l : ℕ,
      klDiv π₀ (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀ := by
  obtain ⟨_, _, b₂, hb₂_pos, _, _, hb₂_seq, hb₂_G, Mψ, hMψ_nn, hG_seq_norm_le⟩ :=
    exists_bayesPosterior_uniform_bounds hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hconv
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  let B : ℝ := ‖y‖ + l2Norm π₀ G + Mψ
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (norm_nonneg y) (l2Norm_nonneg _ _)) hMψ_nn
  have hb₂_ge_one : 1 ≤ b₂ := (one_le_inv₀ (bayesNormalizing_pos hΓ y hG_meas)).mpr
    (bayesNormalizing_le_one hΓ y hG_meas) |>.trans hb₂_G
  have hlog_b₂_nn : 0 ≤ Real.log b₂ := Real.log_nonneg hb₂_ge_one
  let k₀ : ℝ := 2⁻¹ * ‖T‖ * B ^ 2 + Real.log b₂ + 1
  refine ⟨k₀, by positivity, fun l ↦ ?_⟩
  have hprior_le := ProbabilityTheory.klDiv_covPosterior_prior_le (π₀ := π₀) hΓ y
    (hG_seq_meas l) (hG_seq_L2 l)
  rw [← bayesPosterior_def, ← bayesNormalizing_def] at hprior_le
  refine hprior_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog_le : -Real.log (bayesNormalizing π₀ Γ y (G_seq l)) ≤ Real.log b₂ := by
    have h1 := Real.log_le_log (inv_pos.mpr hb₂_pos)
      (inv_le_of_inv_le₀ (bayesNormalizing_pos hΓ y (hG_seq_meas l)) (hb₂_seq l))
    rw [Real.log_inv] at h1
    linarith
  have hsub_mem : MemLp (fun θ ↦ y - G_seq l θ) 2 π₀ := (memLp_const y).sub (hG_seq_L2 l)
  have hsq_int : Integrable (fun θ ↦ ‖y - G_seq l θ‖ ^ 2) π₀ :=
    (memLp_two_iff_integrable_sq hsub_mem.norm.aestronglyMeasurable).mp hsub_mem.norm
  have hΦ_pt : ∀ θ,
      covMisfitPotential Γ y (G_seq l) θ ≤ 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 := fun θ ↦ by
    rw [covMisfitPotential_apply]
    calc 2⁻¹ * ⟪y - G_seq l θ, Γ⁻¹.toEuclideanLin (y - G_seq l θ)⟫_ℝ
        ≤ 2⁻¹ * (‖y - G_seq l θ‖ * ‖T (y - G_seq l θ)‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
      _ ≤ 2⁻¹ * (‖y - G_seq l θ‖ * (‖T‖ * ‖y - G_seq l θ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)) (by positivity)
      _ = 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 := by ring
  have hΦ_int : Integrable (covMisfitPotential Γ y (G_seq l)) π₀ :=
    (hsq_int.const_mul (2⁻¹ * ‖T‖)).mono'
      (measurable_covMisfitPotential Γ y (hG_seq_meas l)).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (covMisfitPotential_nonneg hΓ y (G_seq l) θ)]; exact hΦ_pt θ)
  have hnorm_sub_le : l2Norm π₀ (fun θ ↦ y - G_seq l θ) ≤ B := by
    have hconst_le : l2Norm π₀ (fun _ : Θ ↦ y) ≤ ‖y‖ := by
      rw [l2Norm_def, eLpNorm_const y (by norm_num) (IsProbabilityMeasure.ne_zero π₀)]; simp
    linarith [l2Norm_sub_le (memLp_const y) (hG_seq_L2 l), hG_seq_norm_le l]
  have hΦ_le : ∫ θ, covMisfitPotential Γ y (G_seq l) θ ∂π₀ ≤ 2⁻¹ * ‖T‖ * B ^ 2 := by
    calc ∫ θ, covMisfitPotential Γ y (G_seq l) θ ∂π₀
        ≤ ∫ θ, 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 ∂π₀ :=
          integral_mono hΦ_int (hsq_int.const_mul (2⁻¹ * ‖T‖)) hΦ_pt
      _ = 2⁻¹ * ‖T‖ * (l2Norm π₀ (fun θ ↦ y - G_seq l θ)) ^ 2 := by
          rw [integral_const_mul, sq_l2Norm_eq_integral hsub_mem]
      _ ≤ 2⁻¹ * ‖T‖ * B ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (l2Norm_nonneg _ _) hnorm_sub_le 2) (by positivity)
  dsimp [k₀]
  linarith

end AppendixBLemmas

/-! ### Three-measure remainder and Bayesian inverse problem MLSVGD cost complexity -/

section Section4Theorem1

private lemma ac_of_le_smul {Θ : Type*} [MeasurableSpace Θ] {η π₀ : Measure Θ}
    {b : ℝ} (hη : η ≤ ENNReal.ofReal b • π₀) :
    η ≪ π₀ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hπ₀s ↦ ?_
  have hle := hη s
  rw [smul_apply, smul_eq_mul, hπ₀s, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma integrable_of_le_smul {Θ : Type*} [MeasurableSpace Θ] {η π₀ : Measure Θ}
    {b : ℝ} (hη : η ≤ ENNReal.ofReal b • π₀) {f : Θ → ℝ} (hf : Integrable f π₀) :
    Integrable f η := by
  refine ⟨hf.aestronglyMeasurable.mono_ac (ac_of_le_smul hη), ?_⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ θ, ‖f θ‖ₑ ∂η
      ≤ ∫⁻ θ, ‖f θ‖ₑ ∂(ENNReal.ofReal b • π₀) := lintegral_mono' hη le_rfl
    _ = ENNReal.ofReal b * ∫⁻ θ, ‖f θ‖ₑ ∂π₀ := by rw [lintegral_smul_measure, smul_eq_mul]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.hasFiniteIntegral

private lemma integral_le_mul_of_le_smul {Θ : Type*} [MeasurableSpace Θ] {η π₀ : Measure Θ}
    {b : ℝ} (hb : 0 ≤ b) (hη : η ≤ ENNReal.ofReal b • π₀)
    {f : Θ → ℝ} (hf_nn : ∀ θ, 0 ≤ f θ) (hf_int : Integrable f π₀) :
    ∫ θ, f θ ∂η ≤ b * ∫ θ, f θ ∂π₀ := by
  have hf_int_η : Integrable f η := integrable_of_le_smul hη hf_int
  have hfin_π₀ : ∫⁻ θ, ENNReal.ofReal (f θ) ∂π₀ ≠ ⊤ := by
    have heq : (fun θ ↦ ENNReal.ofReal (f θ)) = fun θ ↦ ‖f θ‖ₑ := by
      ext θ; exact (Real.eNorm_of_nonneg (hf_nn θ)).symm
    rw [heq]
    exact hf_int.hasFiniteIntegral.ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_int_η.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.aestronglyMeasurable]
  calc (∫⁻ θ, ENNReal.ofReal (f θ) ∂η).toReal
      ≤ (∫⁻ θ, ENNReal.ofReal (f θ) ∂(ENNReal.ofReal b • π₀)).toReal := by
        refine ENNReal.toReal_mono ?_ (lintegral_mono' hη le_rfl)
        rw [lintegral_smul_measure, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_π₀
    _ = (ENNReal.ofReal b * ∫⁻ θ, ENNReal.ofReal (f θ) ∂π₀).toReal := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = b * (∫⁻ θ, ENNReal.ofReal (f θ) ∂π₀).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]

private lemma bayesPosterior_le_smul {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    {b₂ : ℝ} (hb₂ : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂) :
    bayesPosterior π₀ Γ y G ≤ ENNReal.ofReal b₂ • π₀ := by
  have hZ_pos : 0 < bayesNormalizing π₀ Γ y G := bayesNormalizing_pos hΓ y hG_meas
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [bayesPosterior_apply _ _ _ _ hs, smul_apply, smul_eq_mul]
  have hmono : ∫⁻ θ in s, ENNReal.ofReal (bayesPosteriorDensity π₀ Γ y G θ) ∂π₀ ≤
      ∫⁻ _ in s, ENNReal.ofReal b₂ ∂π₀ := by
    refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun θ _ ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [bayesPosteriorDensity_apply]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hZ_pos.le)
      (covMisfitLikelihood_le_one hΓ y G θ)).trans hb₂
  refine hmono.trans_eq ?_
  rw [setLIntegral_const, mul_comm]

private lemma bayesPosterior_eq_withDensity_exp {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (π₀ : Measure Θ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (G : Θ → EuclideanSpace ℝ (Fin m))
    (hZ_pos : 0 < bayesNormalizing π₀ Γ y G) :
    bayesPosterior π₀ Γ y G =
      π₀.withDensity (fun θ ↦ ENNReal.ofReal
        (Real.exp (-covMisfitPotential Γ y G θ - Real.log (bayesNormalizing π₀ Γ y G)))) := by
  ext s hs
  rw [bayesPosterior_apply _ _ _ _ hs, withDensity_apply _ hs]
  congr 1
  ext θ
  rw [bayesPosteriorDensity_apply, covMisfitLikelihood_apply, Real.exp_sub,
    Real.exp_log hZ_pos, div_eq_inv_mul]

private lemma llr_bayesPosterior_ae_eq {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂) :
    llr (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂) =ᵐ[π₀]
      fun θ ↦ Real.log (bayesNormalizing π₀ Γ y G₂ / bayesNormalizing π₀ Γ y G₁) +
        (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) := by
  let μ₁ := bayesPosterior π₀ Γ y G₁
  let μ₂ := bayesPosterior π₀ Γ y G₂
  let Z₁ := bayesNormalizing π₀ Γ y G₁
  let Z₂ := bayesNormalizing π₀ Γ y G₂
  have hprob₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bayesPosterior hΓ y hG₁_meas
  have hprob₂ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_bayesPosterior hΓ y hG₂_meas
  have hZ₁_pos : 0 < Z₁ := bayesNormalizing_pos hΓ y hG₁_meas
  have hZ₂_pos : 0 < Z₂ := bayesNormalizing_pos hΓ y hG₂_meas
  let f₁ : Θ → ℝ := fun θ ↦ -covMisfitPotential Γ y G₁ θ - Real.log Z₁
  let f₂ : Θ → ℝ := fun θ ↦ -covMisfitPotential Γ y G₂ θ - Real.log Z₂
  have hf₁_meas : Measurable f₁ := (measurable_covMisfitPotential Γ y hG₁_meas).neg.sub_const _
  have hf₂_meas : Measurable f₂ := (measurable_covMisfitPotential Γ y hG₂_meas).neg.sub_const _
  have hμ₁_eq : μ₁ = π₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f₁ θ))) :=
    bayesPosterior_eq_withDensity_exp π₀ Γ y G₁ hZ₁_pos
  have hμ₂_eq : μ₂ = π₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f₂ θ))) :=
    bayesPosterior_eq_withDensity_exp π₀ Γ y G₂ hZ₂_pos
  have hμ₁π₀ : μ₁ ≪ π₀ := hμ₁_eq ▸ withDensity_absolutelyContinuous _ _
  have hπ₀μ₁ : π₀ ≪ μ₁ := hμ₁_eq ▸ withDensity_absolutelyContinuous'
    hf₁_meas.exp.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hπ₀μ₂ : π₀ ≪ μ₂ := hμ₂_eq ▸ withDensity_absolutelyContinuous'
    hf₂_meas.exp.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hμ₁μ₂ : μ₁ ≪ μ₂ := hμ₁π₀.trans hπ₀μ₂
  have hllr₁ : llr μ₁ π₀ =ᵐ[π₀] f₁ :=
    hμ₁_eq ▸ TauCeti.llr_withDensity_exp hf₁_meas.aemeasurable
  have hllr₂ : llr μ₂ π₀ =ᵐ[π₀] f₂ :=
    hμ₂_eq ▸ TauCeti.llr_withDensity_exp hf₂_meas.aemeasurable
  have hllr_inv : llr π₀ μ₂ =ᵐ[π₀] -llr μ₂ π₀ := by
    filter_upwards [neg_llr hπ₀μ₂] with θ h
    exact neg_eq_iff_eq_neg.mp h
  have hchain : llr μ₁ π₀ + llr π₀ μ₂ =ᵐ[π₀] llr μ₁ μ₂ :=
    hπ₀μ₁.ae_eq (TauCeti.llr_add_llr hμ₁π₀ hμ₁μ₂)
  filter_upwards [hchain.symm, hllr₁, hllr_inv, hllr₂] with θ hc h1 hi h2
  rw [hc, Pi.add_apply, h1, hi, Pi.neg_apply, h2]
  dsimp [f₁, f₂]
  rw [Real.log_div hZ₂_pos.ne' hZ₁_pos.ne']
  ring

private lemma integrable_and_integral_abs_covMisfitPotential_sub_le' {Θ : Type*}
    [MeasurableSpace Θ] {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀) :
    Integrable (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ ∧
      ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ ≤
        2⁻¹ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) *
          l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) := by
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  let f : Θ → ℝ := fun θ ↦ ‖G₁ θ - G₂ θ‖
  let g : Θ → ℝ := fun θ ↦ ‖T (2 • y - G₁ θ - G₂ θ)‖
  have hsub_mem : MemLp (fun θ ↦ G₁ θ - G₂ θ) 2 π₀ := hG₁_L2.sub hG₂_L2
  have hT_mem : MemLp (fun θ ↦ T (2 • y - G₁ θ - G₂ θ)) 2 π₀ :=
    T.comp_memLp' (((memLp_const (2 • y)).sub hG₁_L2).sub hG₂_L2)
  have hf_mem : MemLp f 2 π₀ := hsub_mem.norm
  have hg_mem : MemLp g 2 π₀ := hT_mem.norm
  have hfg_int : Integrable (fun θ ↦ 2⁻¹ * (f θ * g θ)) π₀ :=
    (hf_mem.integrable_mul hg_mem).const_mul 2⁻¹
  have hΦ_meas : AEStronglyMeasurable
      (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ :=
    ((measurable_covMisfitPotential Γ y hG₁_meas).sub
      (measurable_covMisfitPotential Γ y hG₂_meas)).norm.aestronglyMeasurable
  have hΦ_int : Integrable
      (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ := by
    refine hfg_int.mono' hΦ_meas (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), ← mul_assoc]
    exact abs_covMisfitPotential_sub_le hΓ y G₁ G₂ θ
  refine ⟨hΦ_int, ?_⟩
  have hf_sq : ∫ θ, f θ ^ 2 ∂π₀ = (l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ)) ^ 2 :=
    (sq_l2Norm_eq_integral hsub_mem).symm
  have hg_sq : ∫ θ, g θ ^ 2 ∂π₀ =
      (l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ))) ^ 2 := by
    change ∫ θ, ‖T (2 • y - G₁ θ - G₂ θ)‖ ^ 2 ∂π₀ =
      (l2Norm π₀ (fun θ ↦ T (2 • y - G₁ θ - G₂ θ))) ^ 2
    exact (sq_l2Norm_eq_integral hT_mem).symm
  have hcs : ∫ θ, f θ * g θ ∂π₀ ≤
      l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) *
        l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) := by
    have h := Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      hf_sq, hg_sq, Real.sqrt_sq (l2Norm_nonneg _ _), Real.sqrt_sq (l2Norm_nonneg _ _)] at h
    exact (le_abs_self _).trans h
  calc ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀
      ≤ ∫ θ, 2⁻¹ * (f θ * g θ) ∂π₀ := integral_mono hΦ_int hfg_int fun θ ↦ by
          rw [← mul_assoc]; exact abs_covMisfitPotential_sub_le hΓ y G₁ G₂ θ
    _ = 2⁻¹ * ∫ θ, f θ * g θ ∂π₀ := integral_const_mul _ _
    _ ≤ 2⁻¹ * (l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) *
          l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 2⁻¹ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) *
          l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) := by ring

private lemma integral_abs_covMisfitPotential_sub_le_of_le_smul {Θ : Type*}
    [MeasurableSpace Θ] {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    {η : Measure Θ} {b₁ b : ℝ} (hb : 0 ≤ b)
    (hb₁ : l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) ≤ b₁)
    (hη : η ≤ ENNReal.ofReal b • π₀) :
    ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂η ≤
      (b₁ * b / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by
  obtain ⟨hΦ_int, hΦ_le⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le'
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  have hΦ_le_b₁ : ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ ≤
      2⁻¹ * b₁ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by
    calc ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀
        ≤ 2⁻¹ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) *
            l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) := hΦ_le
      _ ≤ 2⁻¹ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) * b₁ :=
          mul_le_mul_of_nonneg_left hb₁ (mul_nonneg (by positivity) (l2Norm_nonneg _ _))
      _ = 2⁻¹ * b₁ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by ring
  calc ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂η
      ≤ b * ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ :=
        integral_le_mul_of_le_smul hb hη (fun _ ↦ abs_nonneg _) hΦ_int
    _ ≤ b * (2⁻¹ * b₁ * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ)) :=
        mul_le_mul_of_nonneg_left hΦ_le_b₁ hb
    _ = (b₁ * b / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by ring

/-- Integrability of the log-likelihood ratio `llr (bayesPosterior π₀ Γ y G₁)
(bayesPosterior π₀ Γ y G₂)` with respect to any measure `ν ≤ ENNReal.ofReal b₃ • π₀`. -/
theorem integrable_llr_bayesPosterior_of_le_smul {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    (ν : Measure Θ) [IsFiniteMeasure ν] {b₃ : ℝ}
    (hν : ν ≤ ENNReal.ofReal b₃ • π₀) :
    Integrable (llr (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂)) ν := by
  obtain ⟨hΦ_int, _⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le'
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  have hΦ_ν : Integrable (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) ν :=
    integrable_of_le_smul hν hΦ_int
  have hllr_ae : llr (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂) =ᵐ[ν]
      fun θ ↦ Real.log (bayesNormalizing π₀ Γ y G₂ / bayesNormalizing π₀ Γ y G₁) +
        (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) :=
    (ac_of_le_smul hν).ae_eq (llr_bayesPosterior_ae_eq π₀ hΓ y hG₁_meas hG₂_meas)
  let c_log : ℝ := Real.log (bayesNormalizing π₀ Γ y G₂ / bayesNormalizing π₀ Γ y G₁)
  have hdiff_ν : Integrable
      (fun θ ↦ covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ν :=
    hΦ_ν.mono' ((measurable_covMisfitPotential Γ y hG₂_meas).sub
      (measurable_covMisfitPotential Γ y hG₁_meas)).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs, abs_sub_comm])
  have h_rhs_int : Integrable (fun θ ↦
      c_log + (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)) ν :=
    (integrable_const c_log).add hdiff_ν
  exact h_rhs_int.congr hllr_ae.symm

/-- Pure $L^2(\pi_0)$ upper bound on the three-measure Kullback–Leibler remainder
`klRemainder (ν : Measure Θ) (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂)`
when `(ν : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀`. -/
theorem klRemainder_bayesPosterior_le_l2Norm {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G₁ G₂ : Θ → EuclideanSpace ℝ (Fin m)}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    (ν : ProbabilityMeasure Θ) {b₁ b₂ b₃ : ℝ}
    (_hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂) (hb₃_nn : 0 ≤ b₃)
    (hb₁ : l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) ≤ b₁)
    (hb₂ : (bayesNormalizing π₀ Γ y G₁)⁻¹ ≤ b₂)
    (hν : (ν : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀) :
    klRemainder (ν : Measure Θ) (bayesPosterior π₀ Γ y G₁) (bayesPosterior π₀ Γ y G₂) ≤
      (b₁ * b₃ / 2 + b₁ * b₂ / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by
  let μ₁ := bayesPosterior π₀ Γ y G₁
  let μ₂ := bayesPosterior π₀ Γ y G₂
  let c_log : ℝ := Real.log (bayesNormalizing π₀ Γ y G₂ / bayesNormalizing π₀ Γ y G₁)
  have hprob₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bayesPosterior hΓ y hG₁_meas
  have hμ₁_le : μ₁ ≤ ENNReal.ofReal b₂ • π₀ := bayesPosterior_le_smul hΓ y hG₁_meas hb₂
  obtain ⟨hΦ_int, _⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le'
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  have hllr_ae_π₀ := llr_bayesPosterior_ae_eq π₀ hΓ y hG₁_meas hG₂_meas
  have hdiff_int_π₀ : Integrable
      (fun θ ↦ covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) π₀ :=
    hΦ_int.mono' ((measurable_covMisfitPotential Γ y hG₂_meas).sub
      (measurable_covMisfitPotential Γ y hG₁_meas)).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs, abs_sub_comm])
  have hint_ν : ∫ θ, llr μ₁ μ₂ θ ∂(ν : Measure Θ) =
      c_log +
        ∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂(ν : Measure Θ) := by
    rw [integral_congr_ae ((ac_of_le_smul hν).ae_eq hllr_ae_π₀),
      integral_add (integrable_const c_log) (integrable_of_le_smul hν hdiff_int_π₀),
      integral_const]
    simp
  have hint_μ₁ : ∫ θ, llr μ₁ μ₂ θ ∂μ₁ =
      c_log + ∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂μ₁ := by
    rw [integral_congr_ae ((ac_of_le_smul hμ₁_le).ae_eq hllr_ae_π₀),
      integral_add (integrable_const c_log) (integrable_of_le_smul hμ₁_le hdiff_int_π₀),
      integral_const]
    simp
  have hterm1 : ∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)
      ∂(ν : Measure Θ) ≤ (b₁ * b₃ / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by
    refine (integral_mono (integrable_of_le_smul hν hdiff_int_π₀) (integrable_of_le_smul hν hΦ_int)
      fun θ ↦ by rw [abs_sub_comm]; exact le_abs_self _).trans ?_
    exact integral_abs_covMisfitPotential_sub_le_of_le_smul hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
      hb₃_nn hb₁ hν
  have hterm2 : -∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂μ₁ ≤
      (b₁ * b₂ / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ) := by
    have hneg : -∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂μ₁ =
        ∫ θ, (covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ) ∂μ₁ := by
      rw [← integral_neg]; congr 1; ext θ; ring
    rw [hneg]
    have hdiff_int_μ₁ : Integrable
        (fun θ ↦ covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ) μ₁ :=
      (integrable_of_le_smul hμ₁_le hdiff_int_π₀).neg.congr (ae_of_all _ fun θ ↦ neg_sub _ _)
    refine (integral_mono hdiff_int_μ₁ (integrable_of_le_smul hμ₁_le hΦ_int)
      fun θ ↦ le_abs_self _).trans ?_
    exact integral_abs_covMisfitPotential_sub_le_of_le_smul hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
      hb₂_nn hb₁ hμ₁_le
  rw [klRemainder_def]
  change ∫ θ, llr μ₁ μ₂ θ ∂(ν : Measure Θ) - ∫ θ, llr μ₁ μ₂ θ ∂μ₁ ≤
    (b₁ * b₃ / 2 + b₁ * b₂ / 2) * l2Norm π₀ (fun θ ↦ G₁ θ - G₂ θ)
  rw [hint_ν, hint_μ₁]
  linarith

/-- Geometric decay bound on the Bayesian inverse problem three-measure Kullback–Leibler
remainder `klRemainder (ν : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l))
(bayesPosterior π₀ Γ y (G_seq (l + 1)))` for `1 ≤ l` when
`(ν : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀`. -/
theorem klRemainder_bayesPosterior_le {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ k, Measurable (G_seq k)) (hG_seq_L2 : ∀ k, MemLp (G_seq k) 2 π₀)
    (ν : ProbabilityMeasure Θ) {b₀ b₁ b₂ b₃ s α : ℝ}
    (hs : 1 < s) (hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂) (hb₃_nn : 0 ≤ b₃)
    (l : ℕ) (hl : 1 ≤ l)
    (hb₁ : l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G_seq (l + 1) θ)) ≤ b₁)
    (hb₂ : (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hν : (ν : Measure Θ) ≤ ENNReal.ofReal b₃ • π₀)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun k ↦ b₀ * s ^ (-α * (k : ℝ)))) :
    klRemainder (ν : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l))
        (bayesPosterior π₀ Γ y (G_seq (l + 1))) ≤
      (b₁ * b₃ / 2 + b₁ * b₂ / 2) * b₀ * (1 + s ^ α) * s ^ (-α * ((l + 1 : ℕ) : ℝ)) := by
  have hbase := klRemainder_bayesPosterior_le_l2Norm hΓ y (hG_seq_meas l) (hG_seq_meas (l + 1))
    (hG_seq_L2 l) (hG_seq_L2 (l + 1)) ν hb₁_nn hb₂_nn hb₃_nn hb₁ hb₂ hν
  have hdiff := l2Norm_sub_seq_le hG_L2 hG_seq_L2 hs (l + 1) (by omega)
    (by simpa using (hconv.2.2 l hl).2) (hconv.2.2 (l + 1) (by omega)).2
  have hpref_nn : 0 ≤ b₁ * b₃ / 2 + b₁ * b₂ / 2 := by positivity
  calc klRemainder (ν : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l))
        (bayesPosterior π₀ Γ y (G_seq (l + 1)))
      ≤ (b₁ * b₃ / 2 + b₁ * b₂ / 2) * l2Norm π₀ (fun θ ↦ G_seq l θ - G_seq (l + 1) θ) := hbase
    _ ≤ (b₁ * b₃ / 2 + b₁ * b₂ / 2) * (b₀ * (1 + s ^ α) * s ^ (-α * ((l + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by simpa using hdiff) hpref_nn
    _ = (b₁ * b₃ / 2 + b₁ * b₂ / 2) * b₀ * (1 + s ^ α) * s ^ (-α * ((l + 1 : ℕ) : ℝ)) := by
        ring

private lemma log_bayes_le_of_b1_le_one {s α b₁ b₂ b₃ : ℝ}
    (hs : 1 < s) (_hα : 0 < α) (hb₁_pos : 0 < b₁) (hb₁_le : b₁ ≤ 1)
    (hb₂_pos : 0 < b₂) (hb₃_pos : 0 < b₃) :
    Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))) ≤
      Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₁ * b₂))) := by
  have hs_alpha_pos : 0 < s ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hdiv_le : b₃ / (3 * b₂) ≤ b₃ / (3 * b₁ * b₂) :=
    div_le_div_of_nonneg_left hb₃_pos.le (by positivity) (by nlinarith)
  have harg_pos : 0 < s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂)) := by positivity
  exact Real.log_le_log harg_pos (by gcongr)

/-- Continuous multilevel SVGD cost complexity bound for Bayesian inverse problems with general
initial distribution `μ₀` satisfying a uniform initial relative-entropy bound `k₀`, given the
Lemma 1 uniform constants `b₁, b₂` (proven to exist in `exists_bayesPosterior_uniform_bounds`)
and the SVGD density envelope bound `h_env` along the chosen MLSVGD trajectory. -/
theorem bayesInverse_mlsvgd_cost_complexity {Θ : Type*} [MeasurableSpace Θ]
    {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {c : ℕ → ℝ} {c₀ s γ α b₀ k₀ lam b₁ b₂ b₃ : ℝ}
    {μ₀ : ProbabilityMeasure Θ} {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α) (hb₀ : 0 < b₀) (hk₀_pos : 0 < k₀)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hk₀ : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀)
    (hb₁_seq : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁)
    (hb₁_G : ∀ l : ℕ, 1 ≤ l →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁)
    (hb₂_seq : ∀ l : ℕ, 1 ≤ l → (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂)
    (hsvgd : IsSVGDContracting flow (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) lam)
    (h_env : IsSVGDEnvelopeBounded flow μ₀
      (fun j ↦ if j = 1 then
        max (lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
          (lam⁻¹ * Real.log (2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀)))
        else lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
      π₀ b₃) :
    ∀ ε : ℝ, 0 < ε → ε < √(3 * b₁ * b₂ * b₀) →
      ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
        dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) (bayesPosterior π₀ Γ y G) ≤ ε ∧
        mlsvgdCost c T L ≤
          (c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀))) +
            (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
              Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))) *
              (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) := by
  intro ε hε_pos hε_lt
  have hs : 1 < s := hc.2.1
  let C : ℝ := (3 / 2 : ℝ) * b₁ * b₂
  have hC : 0 < C := by positivity
  obtain ⟨hbias, hmlbias⟩ := bayesInverse_bias_and_mlbias_convergent_of_linear hΓ y
    hG_meas hG_L2 hG_seq_meas hG_seq_L2 hs hα hb₀ hk₀_pos hC hconv hk₀
    (fun l₁ l₂ h1 h2 ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l₁) (hG_seq_meas l₂)
      (hG_seq_L2 l₁) (hG_seq_L2 l₂) hb₁_pos.le hb₂_pos.le (hb₁_seq l₁ l₂ h1 h2)
      (hb₂_seq l₁ h1) (hb₂_seq l₂ h2))
    (fun l hl ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l) hG_meas
      (hG_seq_L2 l) hG_L2 hb₁_pos.le hb₂_pos.le (hb₁_G l hl) (hb₂_seq l hl) hb₂_G)
  let k₁ : ℝ := C * b₀
  let k₂ : ℝ := C * b₀ * (1 + s ^ α)
  let k₃ : ℝ := (b₁ * b₃ / 2 + b₁ * b₂ / 2) * b₀ * (1 + s ^ α)
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  have hk₃_nn : 0 ≤ k₃ := by have := h_env.1; positivity
  have hk23 : 0 ≤ k₂ + k₃ := add_nonneg hk₂_pos.le hk₃_nn
  have h2k1_eq : 2 * k₁ = 3 * b₁ * b₂ * b₀ := by dsimp [k₁, C]; ring
  have hk_ratio : (k₂ + k₃) / k₁ = (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂)) := by
    dsimp [k₁, k₂, k₃, C]; field_simp; ring
  have hk₀_ratio : k₀ * s ^ α / k₁ = 2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀) := by
    dsimp [k₁, C]; field_simp
  have hε_lt' : ε < √(2 * k₁) := h2k1_eq ▸ hε_lt
  rw [← hk_ratio, ← hk₀_ratio] at h_env
  have hint : ∀ l : ℕ, 2 ≤ l →
      Integrable
        (llr (bayesPosteriorProb π₀ hΓ y (hG_seq_meas (l - 1)) : Measure Θ)
          (bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)))
        (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then
            max (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (lam⁻¹ * Real.log (k₀ * s ^ α / k₁))
            else lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1)) := fun l hl ↦
    integrable_llr_bayesPosterior_of_le_smul hΓ y (hG_seq_meas (l - 1)) (hG_seq_meas l)
      (hG_seq_L2 (l - 1)) (hG_seq_L2 l) _ (h_env.2 (l - 1) (by omega))
  have hR : ∀ l : ℕ, 2 ≤ l →
      klRemainder (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then
            max (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (lam⁻¹ * Real.log (k₀ * s ^ α / k₁))
            else lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1) : Measure Θ)
        (bayesPosteriorProb π₀ hΓ y (hG_seq_meas (l - 1)))
        (bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) ≤
        k₃ * s ^ (-α * (l : ℝ)) := by
    intro l hl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    simp only [Nat.add_sub_cancel, coe_bayesPosteriorProb]
    exact klRemainder_bayesPosterior_le hΓ y hG_L2 hG_seq_meas hG_seq_L2
      (mlsvgdMeasure flow μ₀ _ n) hs hb₁_pos.le hb₂_pos.le h_env.1.le n (by omega)
      (hb₁_seq n (n + 1) (by omega) (by omega)) (hb₂_seq n (by omega))
      (h_env.2 n (by omega)) hconv
  obtain ⟨L, T, hL, hT_nn, hd, hcost⟩ :=
    mlsvgd_cost_complexity_convergent_remainder_general_init (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
      hc hbias hsvgd hmlbias hk23 hε_pos hε_lt' hint hR
  rw [coe_bayesPosteriorProb] at hd
  rw [h2k1_eq, hk_ratio, hk₀_ratio] at hcost
  exact ⟨L, T, hL, hT_nn, hd, hcost⟩

/-- Continuous multilevel SVGD cost complexity bound for Bayesian inverse problems when the
level-`0` posterior matches the initial distribution `μ₀`, given the Lemma 1 uniform constants
`b₁, b₂` (proven to exist in `exists_bayesPosterior_uniform_bounds`) and the SVGD density envelope
bound `h_env` along the constant MLSVGD trajectory. -/
theorem bayesInverse_mlsvgd_cost_complexity_anchored {Θ : Type*}
    [MeasurableSpace Θ] {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {c : ℕ → ℝ} {c₀ s γ α b₀ lam b₁ b₂ b₃ : ℝ}
    {μ₀ : ProbabilityMeasure Θ} {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α) (hb₀ : 0 < b₀)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hzero : l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) ≤ b₀)
    (h0 : bayesPosteriorProb π₀ hΓ y (hG_seq_meas 0) = μ₀)
    (hb₁_seq : ∀ l₁ l₂ : ℕ,
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁)
    (hb₁_G : ∀ l : ℕ, 1 ≤ l →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁)
    (hb₂_seq : ∀ l : ℕ, (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂)
    (hsvgd : IsSVGDContracting flow (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) lam)
    (h_env : IsSVGDEnvelopeBounded flow μ₀
      (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
      π₀ b₃) :
    ∀ ε : ℝ, 0 < ε → ε < √(3 * b₁ * b₂ * b₀) →
      ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
        dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) (bayesPosterior π₀ Γ y G) ≤ ε ∧
        mlsvgdCost c T L ≤
          (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
            Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))) *
            (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) := by
  intro ε hε_pos hε_lt
  have hs : 1 < s := hc.2.1
  have hs_pos : 0 < s := by linarith
  let C : ℝ := (3 / 2 : ℝ) * b₁ * b₂
  have hC : 0 < C := by positivity
  let k₁ : ℝ := C * b₀
  let k₂ : ℝ := C * b₀ * (1 + s ^ α)
  let k₃ : ℝ := (b₁ * b₃ / 2 + b₁ * b₂ / 2) * b₀ * (1 + s ^ α)
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  have hk₃_nn : 0 ≤ k₃ := by have := h_env.1; positivity
  have hk23 : 0 ≤ k₂ + k₃ := add_nonneg hk₂_pos.le hk₃_nn
  have hkl_seq_all : ∀ l₁ l₂ : ℕ,
      klDiv (bayesPosterior π₀ Γ y (G_seq l₁)) (bayesPosterior π₀ Γ y (G_seq l₂)) ≤
        ENNReal.ofReal (C * l2Norm π₀ (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ)) := fun l₁ l₂ ↦
    klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l₁) (hG_seq_meas l₂)
      (hG_seq_L2 l₁) (hG_seq_L2 l₂) hb₁_pos.le hb₂_pos.le (hb₁_seq l₁ l₂) (hb₂_seq l₁) (hb₂_seq l₂)
  have hk₀_bound : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₂ := by
    intro l hl
    rw [← h0, coe_bayesPosteriorProb]
    refine (hkl_seq_all 0 l).trans (ENNReal.ofReal_le_ofReal ?_)
    have heq : (fun θ ↦ G_seq 0 θ - G_seq l θ) =
        fun θ ↦ (G θ - G_seq l θ) - (G θ - G_seq 0 θ) := by ext θ; simp
    have hnorm_tri : l2Norm π₀ (fun θ ↦ G_seq 0 θ - G_seq l θ) ≤
        l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) + l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) := by
      rw [heq]; exact l2Norm_sub_le (hG_L2.sub (hG_seq_L2 l)) (hG_L2.sub (hG_seq_L2 0))
    have hrpow_le : s ^ (-α * (l : ℝ)) ≤ s ^ α := Real.rpow_le_rpow_of_exponent_le hs.le
      (by nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l])
    calc C * l2Norm π₀ (fun θ ↦ G_seq 0 θ - G_seq l θ)
        ≤ C * (b₀ * s ^ (-α * (l : ℝ)) + b₀) :=
          mul_le_mul_of_nonneg_left (by linarith [(hconv.2.2 l hl).2, hzero]) hC.le
      _ ≤ C * (b₀ * s ^ α + b₀) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hrpow_le hb₀.le]) hC.le
      _ = k₂ := by dsimp [k₂]; ring
  obtain ⟨hbias, _⟩ := bayesInverse_bias_and_mlbias_convergent_of_linear hΓ y
    hG_meas hG_L2 hG_seq_meas hG_seq_L2 hs hα hb₀ hk₂_pos hC hconv hk₀_bound
    (fun l₁ l₂ _ _ ↦ hkl_seq_all l₁ l₂)
    (fun l hl ↦ klDiv_bayesPosterior_le_of_l2 hΓ y (hG_seq_meas l) hG_meas
      (hG_seq_L2 l) hG_L2 hb₁_pos.le hb₂_pos.le (hb₁_G l hl) (hb₂_seq l) hb₂_G)
  have hmlbias : IsMLBiasConvergent
      (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) s α k₂ := by
    refine ⟨hs, hα, hk₂_pos, fun l hl ↦ ?_⟩
    rw [coe_bayesPosteriorProb, coe_bayesPosteriorProb]
    refine (hkl_seq_all (l - 1) l).trans (ENNReal.ofReal_le_ofReal ?_)
    have herr_prev : l2Norm π₀ (fun θ ↦ G θ - G_seq (l - 1) θ) ≤
        b₀ * s ^ (-α * ((l - 1 : ℕ) : ℝ)) := by
      rcases eq_or_lt_of_le hl with rfl | hl_gt
      · simpa using hzero
      · exact (hconv.2.2 (l - 1) (by omega)).2
    have hdiff := l2Norm_sub_seq_le hG_L2 hG_seq_L2 hs l hl herr_prev (hconv.2.2 l hl).2
    calc C * l2Norm π₀ (fun θ ↦ G_seq (l - 1) θ - G_seq l θ)
        ≤ C * (b₀ * (1 + s ^ α) * s ^ (-α * (l : ℝ))) := mul_le_mul_of_nonneg_left hdiff hC.le
      _ = k₂ * s ^ (-α * (l : ℝ)) := by dsimp [k₂]; ring
  have h2k1_eq : 2 * k₁ = 3 * b₁ * b₂ * b₀ := by dsimp [k₁, C]; ring
  have hk_ratio : (k₂ + k₃) / k₁ = (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂)) := by
    dsimp [k₁, k₂, k₃, C]; field_simp; ring
  have hε_lt' : ε < √(2 * k₁) := h2k1_eq ▸ hε_lt
  rw [← hk_ratio] at h_env
  have hint : ∀ l : ℕ, 1 ≤ l →
      Integrable
        (llr (bayesPosteriorProb π₀ hΓ y (hG_seq_meas (l - 1)) : Measure Θ)
          (bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)))
        (mlsvgdMeasure flow μ₀ (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1)) := by
    intro l hl
    rcases eq_or_lt_of_le hl with rfl | hl_gt
    · rw [Nat.sub_self, mlsvgdMeasure_zero, ← h0, coe_bayesPosteriorProb, coe_bayesPosteriorProb]
      have hfin : klDiv (bayesPosterior π₀ Γ y (G_seq 0)) (bayesPosterior π₀ Γ y (G_seq 1)) ≠ ⊤ :=
        ((hkl_seq_all 0 1).trans_lt ENNReal.ofReal_lt_top).ne
      exact (klDiv_ne_top_iff.mp hfin).2
    · exact integrable_llr_bayesPosterior_of_le_smul hΓ y (hG_seq_meas (l - 1)) (hG_seq_meas l)
        (hG_seq_L2 (l - 1)) (hG_seq_L2 l) _ (h_env.2 (l - 1) (by omega))
  have hR : ∀ l : ℕ, 1 ≤ l →
      klRemainder (mlsvgdMeasure flow μ₀
          (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1) : Measure Θ)
        (bayesPosteriorProb π₀ hΓ y (hG_seq_meas (l - 1)))
        (bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) ≤
        k₃ * s ^ (-α * (l : ℝ)) := by
    intro l hl
    rcases eq_or_lt_of_le hl with rfl | hl_gt
    · rw [Nat.sub_self, mlsvgdMeasure_zero, ← h0, coe_bayesPosteriorProb, coe_bayesPosteriorProb,
        klRemainder_def, sub_self]
      exact mul_nonneg hk₃_nn (Real.rpow_nonneg hs_pos.le _)
    · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simp only [Nat.add_sub_cancel, coe_bayesPosteriorProb]
      exact klRemainder_bayesPosterior_le hΓ y hG_L2 hG_seq_meas hG_seq_L2
        (mlsvgdMeasure flow μ₀ _ n) hs hb₁_pos.le hb₂_pos.le h_env.1.le n (by omega)
        (hb₁_seq n (n + 1)) (hb₂_seq n) (h_env.2 n (by omega)) hconv
  obtain ⟨L, T, hL, hT_nn, hd, hcost⟩ :=
    mlsvgd_cost_complexity_convergent_remainder (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
      hc hbias hsvgd hmlbias h0 hk23 hε_pos hε_lt' hint hR
  rw [coe_bayesPosteriorProb] at hd
  rw [h2k1_eq, hk_ratio] at hcost
  exact ⟨L, T, hL, hT_nn, hd, hcost⟩

/-- Explicit uniform initial relative-entropy bound `k₀` when initializing MLSVGD at the prior
`π₀`, determined by the prior `π₀`, precision `Γ⁻¹`, data `y`, true forward map `G`, error scale
`b₀`, and inverse normalizing constant bound `b₂`. -/
noncomputable def bayesPriorInitKLBound {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (π₀ : Measure Θ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (G : Θ → EuclideanSpace ℝ (Fin m)) (b₀ b₂ : ℝ) : ℝ :=
  2⁻¹ * ‖(Γ⁻¹.toEuclideanLin.toContinuousLinearMap :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ *
    (‖y‖ + l2Norm π₀ G + b₀) ^ 2 + Real.log b₂ + 1

/-- Definitional formula for `bayesPriorInitKLBound`. -/
theorem bayesPriorInitKLBound_def {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (π₀ : Measure Θ) (Γ : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (G : Θ → EuclideanSpace ℝ (Fin m)) (b₀ b₂ : ℝ) :
    bayesPriorInitKLBound π₀ Γ y G b₀ b₂ =
      2⁻¹ * ‖(Γ⁻¹.toEuclideanLin.toContinuousLinearMap :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ *
        (‖y‖ + l2Norm π₀ G + b₀) ^ 2 + Real.log b₂ + 1 := by rfl

private lemma bayesPriorInitKLBound_pos {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    {b₀ b₂ : ℝ} (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂) :
    0 < bayesPriorInitKLBound π₀ Γ y G b₀ b₂ := by
  have hb₂_ge_one : 1 ≤ b₂ := (one_le_inv₀ (bayesNormalizing_pos hΓ y hG_meas)).mpr
    (bayesNormalizing_le_one hΓ y hG_meas) |>.trans hb₂_G
  have hlog_nn : 0 ≤ Real.log b₂ := Real.log_nonneg hb₂_ge_one
  dsimp [bayesPriorInitKLBound]
  positivity

private lemma klDiv_prior_bayesPosterior_le_bayesPriorInitKLBound {Θ : Type*}
    [MeasurableSpace Θ] {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {s α b₀ b₂ : ℝ} (hs : 1 < s) (hα : 0 < α) (hb₀ : 0 < b₀) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hb₂_seq : ∀ l : ℕ, 1 ≤ l → (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂) :
    ∀ l : ℕ, 1 ≤ l →
      klDiv π₀ (bayesPosterior π₀ Γ y (G_seq l)) ≤
        ENNReal.ofReal (bayesPriorInitKLBound π₀ Γ y G b₀ b₂) := by
  intro l hl
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  let B : ℝ := ‖y‖ + l2Norm π₀ G + b₀
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (norm_nonneg y) (l2Norm_nonneg _ _)) hb₀.le
  have hprior_le := ProbabilityTheory.klDiv_covPosterior_prior_le (π₀ := π₀) hΓ y
    (hG_seq_meas l) (hG_seq_L2 l)
  rw [← bayesPosterior_def, ← bayesNormalizing_def] at hprior_le
  refine hprior_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog_le : -Real.log (bayesNormalizing π₀ Γ y (G_seq l)) ≤ Real.log b₂ := by
    have h1 := Real.log_le_log (inv_pos.mpr hb₂_pos)
      (inv_le_of_inv_le₀ (bayesNormalizing_pos hΓ y (hG_seq_meas l)) (hb₂_seq l hl))
    rw [Real.log_inv] at h1
    linarith
  have hsub_mem : MemLp (fun θ ↦ y - G_seq l θ) 2 π₀ := (memLp_const y).sub (hG_seq_L2 l)
  have hsq_int : Integrable (fun θ ↦ ‖y - G_seq l θ‖ ^ 2) π₀ :=
    (memLp_two_iff_integrable_sq hsub_mem.norm.aestronglyMeasurable).mp hsub_mem.norm
  have hΦ_pt : ∀ θ,
      covMisfitPotential Γ y (G_seq l) θ ≤ 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 := fun θ ↦ by
    rw [covMisfitPotential_apply]
    calc 2⁻¹ * ⟪y - G_seq l θ, Γ⁻¹.toEuclideanLin (y - G_seq l θ)⟫_ℝ
        ≤ 2⁻¹ * (‖y - G_seq l θ‖ * ‖T (y - G_seq l θ)‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
      _ ≤ 2⁻¹ * (‖y - G_seq l θ‖ * (‖T‖ * ‖y - G_seq l θ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)) (by positivity)
      _ = 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 := by ring
  have hΦ_int : Integrable (covMisfitPotential Γ y (G_seq l)) π₀ :=
    (hsq_int.const_mul (2⁻¹ * ‖T‖)).mono'
      (measurable_covMisfitPotential Γ y (hG_seq_meas l)).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (covMisfitPotential_nonneg hΓ y (G_seq l) θ)]; exact hΦ_pt θ)
  have hG_seq_norm_le : l2Norm π₀ (G_seq l) ≤ l2Norm π₀ G + b₀ := by
    have heq : G_seq l = fun θ ↦ G θ - (G θ - G_seq l θ) := by ext θ; simp
    have htr : l2Norm π₀ (G_seq l) ≤ l2Norm π₀ G + l2Norm π₀ (fun θ ↦ G θ - G_seq l θ) := by
      conv_lhs => rw [heq]
      exact l2Norm_sub_le hG_L2 (hG_L2.sub (hG_seq_L2 l))
    have hrpow_le : s ^ (-α * (l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le
      (by nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l])
    have herr_le : b₀ * s ^ (-α * (l : ℝ)) ≤ b₀ := by
      simpa using mul_le_mul_of_nonneg_left hrpow_le hb₀.le
    linarith [(hconv.2.2 l hl).2]
  have hnorm_sub_le : l2Norm π₀ (fun θ ↦ y - G_seq l θ) ≤ B := by
    have hconst_le : l2Norm π₀ (fun _ : Θ ↦ y) ≤ ‖y‖ := by
      rw [l2Norm_def, eLpNorm_const y (by norm_num) (IsProbabilityMeasure.ne_zero π₀)]; simp
    linarith [l2Norm_sub_le (memLp_const y) (hG_seq_L2 l), hG_seq_norm_le]
  have hΦ_le : ∫ θ, covMisfitPotential Γ y (G_seq l) θ ∂π₀ ≤ 2⁻¹ * ‖T‖ * B ^ 2 := by
    calc ∫ θ, covMisfitPotential Γ y (G_seq l) θ ∂π₀
        ≤ ∫ θ, 2⁻¹ * ‖T‖ * ‖y - G_seq l θ‖ ^ 2 ∂π₀ :=
          integral_mono hΦ_int (hsq_int.const_mul (2⁻¹ * ‖T‖)) hΦ_pt
      _ = 2⁻¹ * ‖T‖ * (l2Norm π₀ (fun θ ↦ y - G_seq l θ)) ^ 2 := by
          rw [integral_const_mul, sq_l2Norm_eq_integral hsub_mem]
      _ ≤ 2⁻¹ * ‖T‖ * B ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (l2Norm_nonneg _ _) hnorm_sub_le 2) (by positivity)
  dsimp [bayesPriorInitKLBound]
  linarith

/-- Continuous multilevel SVGD cost complexity bound for Bayesian inverse problems initialized at
the prior `π₀`, deriving the explicit uniform initial KL bound
`k₀ = bayesPriorInitKLBound π₀ Γ y G b₀ b₂` automatically and requiring `h_env` only along the
chosen MLSVGD trajectory. -/
theorem bayesInverse_mlsvgd_cost_complexity_prior_init {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {c : ℕ → ℝ} {c₀ s γ α b₀ lam b₁ b₂ b₃ : ℝ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α) (hb₀ : 0 < b₀)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hb₁_seq : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁)
    (hb₁_G : ∀ l : ℕ, 1 ≤ l →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁)
    (hb₂_seq : ∀ l : ℕ, 1 ≤ l → (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂)
    (hsvgd : IsSVGDContracting flow (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) lam)
    (h_env : IsSVGDEnvelopeBounded flow ⟨π₀, inferInstance⟩
      (fun j ↦ if j = 1 then
        max (lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
          (lam⁻¹ * Real.log (2 * bayesPriorInitKLBound π₀ Γ y G b₀ b₂ * s ^ α /
            (3 * b₁ * b₂ * b₀)))
        else lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
      π₀ b₃) :
    let k₀ := bayesPriorInitKLBound π₀ Γ y G b₀ b₂
    0 < k₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < √(3 * b₁ * b₂ * b₀) →
        ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
          dHell (mlsvgdMeasure flow ⟨π₀, inferInstance⟩ T L : Measure Θ)
            (bayesPosterior π₀ Γ y G) ≤ ε ∧
          mlsvgdCost c T L ≤
            (c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀))) +
              (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
                Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))) *
                (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) := by
  have hk₀_pos : 0 < bayesPriorInitKLBound π₀ Γ y G b₀ b₂ :=
    bayesPriorInitKLBound_pos hΓ y hG_meas hb₂_G
  have hk₀ := klDiv_prior_bayesPosterior_le_bayesPriorInitKLBound hΓ y hG_L2
    hG_seq_meas hG_seq_L2 hc.2.1 hα hb₀ hb₂_pos hconv hb₂_seq
  exact ⟨hk₀_pos, bayesInverse_mlsvgd_cost_complexity (μ₀ := ⟨π₀, inferInstance⟩)
    hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2 hc hα hb₀ hk₀_pos hb₁_pos hb₂_pos
    hconv hk₀ hb₁_seq hb₁_G hb₂_seq hb₂_G hsvgd h_env⟩

/-- When `b₁ ≤ 1`, the general-initialization Bayesian inverse problem MLSVGD cost complexity
bound satisfies the literal logarithmic expression with `b₃ / (3 * b₁ * b₂)`. -/
theorem bayesInverse_mlsvgd_cost_complexity_of_b1_le_one {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {c : ℕ → ℝ} {c₀ s γ α b₀ k₀ lam b₁ b₂ b₃ : ℝ}
    {μ₀ : ProbabilityMeasure Θ} {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α) (hb₀ : 0 < b₀) (hk₀_pos : 0 < k₀)
    (hb₁_pos : 0 < b₁) (hb₁_le : b₁ ≤ 1) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hk₀ : ∀ l : ℕ, 1 ≤ l →
      klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀)
    (hb₁_seq : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁)
    (hb₁_G : ∀ l : ℕ, 1 ≤ l →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁)
    (hb₂_seq : ∀ l : ℕ, 1 ≤ l → (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂)
    (hsvgd : IsSVGDContracting flow (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) lam)
    (h_env : IsSVGDEnvelopeBounded flow μ₀
      (fun j ↦ if j = 1 then
        max (lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
          (lam⁻¹ * Real.log (2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀)))
        else lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
      π₀ b₃) :
    ∀ ε : ℝ, 0 < ε → ε < √(3 * b₁ * b₂ * b₀) →
      ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
        dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) (bayesPosterior π₀ Γ y G) ≤ ε ∧
        mlsvgdCost c T L ≤
          (c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ * s ^ α / (3 * b₁ * b₂ * b₀))) +
            (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
              Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₁ * b₂))) *
              (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) := by
  intro ε hε_pos hε_lt
  obtain ⟨L, T, hL, hT_nn, hd, hcost⟩ :=
    bayesInverse_mlsvgd_cost_complexity hΓ y hG_meas hG_L2 hG_seq_meas hG_seq_L2
      hc hα hb₀ hk₀_pos hb₁_pos hb₂_pos hconv hk₀ hb₁_seq hb₁_G hb₂_seq hb₂_G hsvgd h_env
      ε hε_pos hε_lt
  have hlog_le := log_bayes_le_of_b1_le_one hc.2.1 hα hb₁_pos hb₁_le hb₂_pos h_env.1
  have hpref1_nn : 0 ≤ c₀ * s ^ (2 * γ) / (lam * γ * Real.log s) :=
    div_nonneg (mul_nonneg hc.1.le (Real.rpow_nonneg (by linarith [hc.2.1]) _))
      (mul_nonneg (mul_nonneg hsvgd.1.le hc.2.2.1.le) (Real.log_pos hc.2.1).le)
  have hpref2_nn : 0 ≤ (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) :=
    Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hε_pos.le) _
  refine ⟨L, T, hL, hT_nn, hd, hcost.trans ?_⟩
  gcongr

/-- When `b₁ ≤ 1`, the anchored Bayesian inverse problem MLSVGD cost complexity bound satisfies
the literal logarithmic expression with `b₃ / (3 * b₁ * b₂)`. -/
theorem bayesInverse_mlsvgd_cost_complexity_anchored_of_b1_le_one {Θ : Type*}
    [MeasurableSpace Θ] {m : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {G : Θ → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ (Fin m)}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {c : ℕ → ℝ} {c₀ s γ α b₀ lam b₁ b₂ b₃ : ℝ}
    {μ₀ : ProbabilityMeasure Θ} {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α) (hb₀ : 0 < b₀)
    (hb₁_pos : 0 < b₁) (hb₁_le : b₁ ≤ 1) (hb₂_pos : 0 < b₂)
    (hconv : IsModelErrorConvergent π₀ G G_seq (fun l ↦ b₀ * s ^ (-α * (l : ℝ))))
    (hzero : l2Norm π₀ (fun θ ↦ G θ - G_seq 0 θ) ≤ b₀)
    (h0 : bayesPosteriorProb π₀ hΓ y (hG_seq_meas 0) = μ₀)
    (hb₁_seq : ∀ l₁ l₂ : ℕ,
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) ≤ b₁)
    (hb₁_G : ∀ l : ℕ, 1 ≤ l →
      l2Norm π₀ (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) ≤ b₁)
    (hb₂_seq : ∀ l : ℕ, (bayesNormalizing π₀ Γ y (G_seq l))⁻¹ ≤ b₂)
    (hb₂_G : (bayesNormalizing π₀ Γ y G)⁻¹ ≤ b₂)
    (hsvgd : IsSVGDContracting flow (fun l ↦ bayesPosteriorProb π₀ hΓ y (hG_seq_meas l)) lam)
    (h_env : IsSVGDEnvelopeBounded flow μ₀
      (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₂))))
      π₀ b₃) :
    ∀ ε : ℝ, 0 < ε → ε < √(3 * b₁ * b₂ * b₀) →
      ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
        dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) (bayesPosterior π₀ Γ y G) ≤ ε ∧
        mlsvgdCost c T L ≤
          (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
            Real.log (s ^ α + (1 + s ^ α) * (4 / 3 + b₃ / (3 * b₁ * b₂))) *
            (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) := by
  intro ε hε_pos hε_lt
  obtain ⟨L, T, hL, hT_nn, hd, hcost⟩ :=
    bayesInverse_mlsvgd_cost_complexity_anchored hΓ y hG_meas hG_L2 hG_seq_meas
      hG_seq_L2 hc hα hb₀ hb₁_pos hb₂_pos hconv hzero h0 hb₁_seq hb₁_G hb₂_seq hb₂_G hsvgd h_env
      ε hε_pos hε_lt
  have hlog_le := log_bayes_le_of_b1_le_one hc.2.1 hα hb₁_pos hb₁_le hb₂_pos h_env.1
  have hpref1_nn : 0 ≤ c₀ * s ^ (2 * γ) / (lam * γ * Real.log s) :=
    div_nonneg (mul_nonneg hc.1.le (Real.rpow_nonneg (by linarith [hc.2.1]) _))
      (mul_nonneg (mul_nonneg hsvgd.1.le hc.2.2.1.le) (Real.log_pos hc.2.1).le)
  have hpref2_nn : 0 ≤ (√(3 * b₁ * b₂ * b₀) / ε) ^ (2 * γ / α) :=
    Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hε_pos.le) _
  refine ⟨L, T, hL, hT_nn, hd, hcost.trans ?_⟩
  gcongr

end Section4Theorem1

end Papers.arxiv_2104_01945

end
