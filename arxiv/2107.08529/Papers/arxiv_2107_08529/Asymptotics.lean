module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Tsao, "Regression model selection via log-likelihood ratio and constrained minimum criterion",
arXiv:2107.08529 (v2), https://arxiv.org/abs/2107.08529. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_08529.Criteria

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Asymptotic Consistency and True-Model Selection Lower Bound for the CMC

Formalization of Section 2 (Theorem 2.1) of Min Tsao, *Regression model selection via
log-likelihood ratio and constrained minimum criterion* (`arXiv:2107.08529v2`,
`main.tex`), establishing the large-sample properties of the
Constrained Minimum Criterion (CMC):

1. **Euclidean $\ell_2$ parameter norm (`paramEuclidNorm`)**: canonical Hilbert-space $\ell_2$
   norm `‖WithLp.toLp 2 β‖` on `Fin (p + 1) → ℝ` with triangle-inequality and coordinate-bound
   APIs.
2. **Standing asymptotic assumptions (Eqs. (5), (6), (8))**:
   * `FullMLEConsistent`: $\hat{\beta} \xrightarrow{p} \beta^t$.
   * `LogLikRatioTendstoChiSquared`: $\lambda(\beta^t) \xrightarrow{d} \chi^2_{p+1}$.
   * `ConfidenceRegionShrinks`: $\max_{\beta \in \mathcal{C}_\alpha} \|\beta - \hat{\beta}\|_2 =
     o_p(1)$, together with the bounded-supremum bridge `confidenceRegionShrinks_of_bddAbove_sSup`.
3. **Proof chain of Theorem 2.1**:
   * **Part (i)** (`cmcSolutionBySize_tendstoInProbability`,
     `cmcSolutionByL0_tendstoInProbability`): convergence in probability
     $\hat{\beta}_\alpha \xrightarrow{p} \beta^t$ (Eq. (10)) via the triangle inequality
     (Eq. (12)).
   * **Active-support preservation event $A$** (`activeSupportPreservedEvent`,
     `tendsto_measureReal_compl_activeSupportPreservedEvent`): uniform $\ell_2$ convergence on
     $\mathcal{C}_\alpha$ implies $P(A) \to 1$, forcing every plausible model
     $M \in \mathcal{C}_\alpha$ to contain `trueModel βTrue`
     (`trueModel_subset_of_mem_plausibleModels`).
   * **Part (ii)** (`cmc_consistency_and_asymptotic_trueModel_prob_bySize`,
     `cmc_consistency_and_asymptotic_trueModel_prob_byL0`): asymptotic lower bound
     $\liminf P(\hat{M}_\alpha = M^t) \ge 1 - \alpha$ (Eq. (11)) via
     $\{\beta^t \in \mathcal{C}_\alpha\} \subseteq \{M^t \in \mathcal{C}_\alpha\}$
     (Eq. (15)) and chi-squared quantile calibration.
4. **Joint non-vacuity witness** (`asymptotics_gaussian_two_predictor_witness`): explicit
   two-predictor (`p = 2`, one active and one inactive variable) Gaussian sequence instantiating
   all hypotheses of Theorem 2.1 simultaneously.

## Main declarations

* `Papers.arxiv_2107_08529.paramEuclidNorm`,
  `Papers.arxiv_2107_08529.abs_apply_le_paramEuclidNorm`
* `Papers.arxiv_2107_08529.FullMLEConsistent`,
  `Papers.arxiv_2107_08529.LogLikRatioTendstoChiSquared`,
  `Papers.arxiv_2107_08529.ConfidenceRegionShrinks`,
  `Papers.arxiv_2107_08529.confidenceRegionShrinks_of_bddAbove_sSup`
* `Papers.arxiv_2107_08529.activeSupportPreservedEvent`,
  `Papers.arxiv_2107_08529.tendsto_measureReal_compl_activeSupportPreservedEvent`,
  `Papers.arxiv_2107_08529.trueModel_subset_of_mem_plausibleModels`,
  `Papers.arxiv_2107_08529.cmcSelectBySize_eq_trueModel_of_mem`,
  `Papers.arxiv_2107_08529.cmcSelectByL0_eq_trueModel_of_mem`
* `Papers.arxiv_2107_08529.cmcSolutionBySize_tendstoInProbability`,
  `Papers.arxiv_2107_08529.cmcSolutionByL0_tendstoInProbability`,
  `Papers.arxiv_2107_08529.cmc_consistency_and_asymptotic_trueModel_prob_bySize`,
  `Papers.arxiv_2107_08529.cmc_consistency_and_asymptotic_trueModel_prob_byL0`
* `Papers.arxiv_2107_08529.asymptotics_gaussian_two_predictor_witness`,
  `Papers.arxiv_2107_08529.asymptotics_gaussian_two_predictor_byL0_witness`

## Source correspondence

From `main.tex` (`arXiv:2107.08529v2`, Section 2):

* Assumptions (Eqs. (5), (6), (8)):
  `FullMLEConsistent`, `LogLikRatioTendstoChiSquared`, `ConfidenceRegionShrinks`.
* Proof steps (Eqs. (12)–(13), event $A$, Eqs. (14)–(15)):
  `cmcSolutionBySize_tendstoInProbability`, `activeSupportPreservedEvent`,
  `tendsto_measureReal_compl_activeSupportPreservedEvent`,
  `trueModel_subset_of_mem_plausibleModels`, `cmcSelectBySize_eq_trueModel_of_mem`,
  `cmcSelectByL0_eq_trueModel_of_mem`, `trueModel_mem_plausibleModels_of_betaTrue_mem`,
  `tendsto_measureReal_betaTrue_mem_cmcConfidenceRegion`.
* Theorem 2.1 (Eqs. (10)–(11)):
  `cmc_consistency_and_asymptotic_trueModel_prob_bySize`,
  `cmc_consistency_and_asymptotic_trueModel_prob_byL0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_08529

/-! ### Euclidean $\ell_2$ Parameter Norm -/

section ParamEuclidNorm

/-- Euclidean $\ell_2$ norm $\|\beta\|_2 = \left(\sum_{k=0}^p \beta_k^2\right)^{1/2}$ on the
parameter space `Fin (p + 1) → ℝ`, realized via `EuclideanSpace ℝ (Fin (p + 1))`. -/
@[expose] noncomputable def paramEuclidNorm {p : ℕ} (β : Fin (p + 1) → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 β : EuclideanSpace ℝ (Fin (p + 1)))‖

lemma paramEuclidNorm_def {p : ℕ} (β : Fin (p + 1) → ℝ) :
    paramEuclidNorm β = ‖(WithLp.toLp 2 β : EuclideanSpace ℝ (Fin (p + 1)))‖ := rfl

lemma paramEuclidNorm_nonneg {p : ℕ} (β : Fin (p + 1) → ℝ) :
    0 ≤ paramEuclidNorm β :=
  norm_nonneg _

@[simp]
lemma paramEuclidNorm_zero {p : ℕ} :
    paramEuclidNorm (0 : Fin (p + 1) → ℝ) = 0 := by
  simp [paramEuclidNorm_def]

lemma paramEuclidNorm_sub_comm {p : ℕ} (β₁ β₂ : Fin (p + 1) → ℝ) :
    paramEuclidNorm (β₁ - β₂) = paramEuclidNorm (β₂ - β₁) := by
  rw [paramEuclidNorm_def, paramEuclidNorm_def, ← norm_neg]
  congr 1
  ext k
  simp

lemma paramEuclidNorm_add_le {p : ℕ} (β₁ β₂ : Fin (p + 1) → ℝ) :
    paramEuclidNorm (β₁ + β₂) ≤ paramEuclidNorm β₁ + paramEuclidNorm β₂ :=
  norm_add_le (WithLp.toLp 2 β₁) (WithLp.toLp 2 β₂)

lemma paramEuclidNorm_sub_le_sub_add_sub {p : ℕ} (β₁ β₂ β₃ : Fin (p + 1) → ℝ) :
    paramEuclidNorm (β₁ - β₃) ≤ paramEuclidNorm (β₁ - β₂) + paramEuclidNorm (β₂ - β₃) := by
  have hsplit : β₁ - β₃ = (β₁ - β₂) + (β₂ - β₃) := (sub_add_sub_cancel β₁ β₂ β₃).symm
  rw [hsplit]
  exact paramEuclidNorm_add_le (β₁ - β₂) (β₂ - β₃)

/-- Each coordinate $|\beta_k|$ is bounded above by the Euclidean $\ell_2$ norm $\|\beta\|_2$. -/
lemma abs_apply_le_paramEuclidNorm {p : ℕ} (β : Fin (p + 1) → ℝ) (k : Fin (p + 1)) :
    |β k| ≤ paramEuclidNorm β := by
  simpa [paramEuclidNorm_def, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 β : EuclideanSpace ℝ (Fin (p + 1))) k)

lemma paramEuclidNorm_sq_eq_sum_sq {p : ℕ} (β : Fin (p + 1) → ℝ) :
    paramEuclidNorm β ^ 2 = ∑ k : Fin (p + 1), β k ^ 2 := by
  rw [paramEuclidNorm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma paramEuclidNorm_eq_sqrt_sum_sq {p : ℕ} (β : Fin (p + 1) → ℝ) :
    paramEuclidNorm β = √(∑ k : Fin (p + 1), β k ^ 2) := by
  rw [← paramEuclidNorm_sq_eq_sum_sq, Real.sqrt_sq (paramEuclidNorm_nonneg β)]

end ParamEuclidNorm

/-! ### Standing Asymptotic Assumptions (Eqs. (5), (6), (8)) -/

section Assumptions

/-- Assumption (Eq. (5)): consistency of the full-model maximum likelihood estimator
$\hat{\beta} \xrightarrow{p} \beta^t$ along `l` in Euclidean $\ell_2$ norm. -/
@[expose] def FullMLEConsistent {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ}
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) (βTrue : Fin (p + 1) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0)

lemma fullMLEConsistent_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ}
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) (βTrue : Fin (p + 1) → ℝ) :
    FullMLEConsistent P l fullMLE βTrue =
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (P i).real {ω | ε ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0) :=
  rfl

@[grind =]
lemma fullMLEConsistent_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ}
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) (βTrue : Fin (p + 1) → ℝ) :
    FullMLEConsistent P l fullMLE βTrue ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (P i).real {ω | ε ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0) :=
  Iff.rfl

section LogLikRatioAssumption

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']

/-- Assumption (Eq. (6)): the null log-likelihood ratio statistic
$\lambda(\beta^t) = -2\{l(\beta^t) - l(\hat{\beta})\}$ converges in distribution along `l` to a
random variable `W` with law $\chi^2_{p+1}$. -/
@[expose] def LogLikRatioTendstoChiSquared (l : Filter ι) {p : ℕ}
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ)
    (βTrue : Fin (p + 1) → ℝ) (W : Ω' → ℝ) : Prop :=
  TendstoInDistribution
    (fun i ω ↦ regLogLikelihoodRatio (logLik i ω) (fullMLE i ω) βTrue) l W P P' ∧
    HasLaw W (chiSquaredMeasure (p + 1 : ℕ)) P'

lemma logLikRatioTendstoChiSquared_def (l : Filter ι) {p : ℕ}
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ)
    (βTrue : Fin (p + 1) → ℝ) (W : Ω' → ℝ) :
    LogLikRatioTendstoChiSquared P P' l logLik fullMLE βTrue W =
      (TendstoInDistribution
        (fun i ω ↦ regLogLikelihoodRatio (logLik i ω) (fullMLE i ω) βTrue) l W P P' ∧
        HasLaw W (chiSquaredMeasure (p + 1 : ℕ)) P') := rfl

@[grind =]
lemma logLikRatioTendstoChiSquared_iff (l : Filter ι) {p : ℕ}
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ)
    (βTrue : Fin (p + 1) → ℝ) (W : Ω' → ℝ) :
    LogLikRatioTendstoChiSquared P P' l logLik fullMLE βTrue W ↔
      TendstoInDistribution
        (fun i ω ↦ regLogLikelihoodRatio (logLik i ω) (fullMLE i ω) βTrue) l W P P' ∧
        HasLaw W (chiSquaredMeasure (p + 1 : ℕ)) P' := Iff.rfl

end LogLikRatioAssumption

/-- Assumption (Eq. (8)): the level-`α` confidence region $\mathcal{C}_\alpha$ shrinks to
$\hat{\beta}$ in probability, i.e. $\sup_{\beta \in \mathcal{C}_\alpha} \|\beta - \hat{\beta}\|_2
= o_p(1)$ along `l`. -/
@[expose] def ConfidenceRegionShrinks {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ} (α : ℝ)
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ (P i).real {ω |
      ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        ε ≤ paramEuclidNorm (β - fullMLE i ω)}) l (𝓝 0)

lemma confidenceRegionShrinks_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ} (α : ℝ)
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) :
    ConfidenceRegionShrinks P l α logLik fullMLE =
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (P i).real {ω |
          ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
            ε ≤ paramEuclidNorm (β - fullMLE i ω)}) l (𝓝 0) := rfl

@[grind =]
lemma confidenceRegionShrinks_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (l : Filter ι) {p : ℕ} (α : ℝ)
    (logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ)
    (fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ) :
    ConfidenceRegionShrinks P l α logLik fullMLE ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (P i).real {ω |
          ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
            ε ≤ paramEuclidNorm (β - fullMLE i ω)}) l (𝓝 0) := Iff.rfl

/-- Bridge from bounded-supremum radius convergence
$\sup_{\beta \in \mathcal{C}_\alpha} \|\beta - \hat{\beta}\|_2 = o_p(1)$ to
`ConfidenceRegionShrinks`. -/
lemma confidenceRegionShrinks_of_bddAbove_sSup {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [hP : ∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {p : ℕ} {α : ℝ}
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    (hbdd : ∀ i ω, BddAbove
      ((fun β ↦ paramEuclidNorm (β - fullMLE i ω)) ''
        cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω)))
    (hsSup : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω |
        ε ≤ sSup ((fun β ↦ paramEuclidNorm (β - fullMLE i ω)) ''
          cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω))}) l (𝓝 0)) :
    ConfidenceRegionShrinks P l α logLik fullMLE := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsSup ε hε)
    (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
  let _ := hP i
  refine measureReal_mono fun ω hω ↦ ?_
  rcases hω with ⟨β, hβ, hle⟩
  exact hle.trans (le_csSup (hbdd i ω) ⟨β, hβ, rfl⟩)

end Assumptions

/-! ### Step-by-Step Proof Chain for CMC Consistency and Selection Lower Bound -/

section TheoremOneProofChain

/-- **Step 1 (consistency of `cmcSolutionBySize`)**: under full-MLE consistency, confidence-region
shrinkage, `0 < α < 1`, and full-model plausibility, `cmcSolutionBySize` converges in probability to
`βTrue`. -/
theorem cmcSolutionBySize_tendstoInProbability {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [hP : ∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {p : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {subMLE : (i : ι) → Ω i → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ}
    (hfull : ∀ i ω, logLik i ω (fullMLE i ω) ≤
      logLik i ω (augmentSubmodelVec Finset.univ (subMLE i ω Finset.univ)))
    (hA1 : FullMLEConsistent P l fullMLE βTrue)
    (hA3 : ConfidenceRegionShrinks P l α logLik fullMLE) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω |
        ε ≤ paramEuclidNorm
          (cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)}) l (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto (fun i ↦
      (P i).real {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        ε / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} +
      (P i).real {ω | ε / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0) := by
    simpa only [add_zero] using (hA3 (ε / 2) hε2).add (hA1 (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
  let _ := hP i
  have hsub : {ω | ε ≤ paramEuclidNorm
      (cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)} ⊆
      {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        ε / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} ∪
      {ω | ε / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
    have hne : (plausibleModels α (logLik i ω) (fullMLE i ω) (subMLE i ω)).Nonempty :=
      ⟨Finset.univ, univ_mem_plausibleModels hα₀ hα₁ _ _ _ (hfull i ω)⟩
    have hmem : cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) ∈
        cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω) :=
      cmcSolutionBySize_mem_cmcConfidenceRegion hne
    have h1 := hnot.1 _ hmem
    have h2 := hnot.2
    have htri := paramEuclidNorm_sub_le_sub_add_sub
      (cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω)) (fullMLE i ω) βTrue
    exact not_le_of_gt (by linarith : paramEuclidNorm
      (cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue) < ε) hω
  exact (measureReal_mono (μ := P i) hsub).trans (measureReal_union_le _ _)

/-- **Step 1 (consistency of `cmcSolutionByL0`)**: under full-MLE consistency, confidence-region
shrinkage, `0 < α < 1`, and full-model plausibility, `cmcSolutionByL0` converges in probability to
`βTrue`. -/
theorem cmcSolutionByL0_tendstoInProbability {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [hP : ∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {p : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {subMLE : (i : ι) → Ω i → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ}
    (hfull : ∀ i ω, logLik i ω (fullMLE i ω) ≤
      logLik i ω (augmentSubmodelVec Finset.univ (subMLE i ω Finset.univ)))
    (hA1 : FullMLEConsistent P l fullMLE βTrue)
    (hA3 : ConfidenceRegionShrinks P l α logLik fullMLE) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω |
        ε ≤ paramEuclidNorm
          (cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)}) l (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto (fun i ↦
      (P i).real {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        ε / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} +
      (P i).real {ω | ε / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0) := by
    simpa only [add_zero] using (hA3 (ε / 2) hε2).add (hA1 (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
  let _ := hP i
  have hsub : {ω | ε ≤ paramEuclidNorm
      (cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)} ⊆
      {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        ε / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} ∪
      {ω | ε / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
    have hne : (plausibleModels α (logLik i ω) (fullMLE i ω) (subMLE i ω)).Nonempty :=
      ⟨Finset.univ, univ_mem_plausibleModels hα₀ hα₁ _ _ _ (hfull i ω)⟩
    have hmem : cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) ∈
        cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω) :=
      cmcSolutionByL0_mem_cmcConfidenceRegion hne
    have h1 := hnot.1 _ hmem
    have h2 := hnot.2
    have htri := paramEuclidNorm_sub_le_sub_add_sub
      (cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω)) (fullMLE i ω) βTrue
    exact not_le_of_gt (by linarith : paramEuclidNorm
      (cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue) < ε) hω
  exact (measureReal_mono (μ := P i) hsub).trans (measureReal_union_le _ _)

/-- **Step 2 (active-support preservation event $A$)**: the event that every
$\beta \in \mathcal{C}_\alpha$ preserves the nonzero coordinates of $\beta^t$
(`βTrue k ≠ 0 → β k ≠ 0`). -/
def activeSupportPreservedEvent {Ω : Type*} (p : ℕ) (α : ℝ)
    (logLik : Ω → (Fin (p + 1) → ℝ) → ℝ) (fullMLE : Ω → Fin (p + 1) → ℝ)
    (βTrue : Fin (p + 1) → ℝ) : Set Ω :=
  {ω | ∀ β ∈ cmcConfidenceRegion p α (logLik ω) (fullMLE ω),
    ∀ k : Fin (p + 1), βTrue k ≠ 0 → β k ≠ 0}

lemma mem_activeSupportPreservedEvent_iff {Ω : Type*} {p : ℕ} {α : ℝ}
    {logLik : Ω → (Fin (p + 1) → ℝ) → ℝ} {fullMLE : Ω → Fin (p + 1) → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {ω : Ω} :
    ω ∈ activeSupportPreservedEvent p α logLik fullMLE βTrue ↔
      ∀ β ∈ cmcConfidenceRegion p α (logLik ω) (fullMLE ω),
        ∀ k : Fin (p + 1), βTrue k ≠ 0 → β k ≠ 0 :=
  Iff.rfl

private noncomputable def minActiveCoordAbs {p : ℕ} (βTrue : Fin (p + 1) → ℝ) : ℝ :=
  let S := Finset.univ.filter fun k : Fin (p + 1) ↦ βTrue k ≠ 0
  if hS : S.Nonempty then (S.image fun k ↦ |βTrue k|).min' (hS.image _) else 1

private lemma minActiveCoordAbs_pos {p : ℕ} (βTrue : Fin (p + 1) → ℝ) :
    0 < minActiveCoordAbs βTrue := by
  dsimp only [minActiveCoordAbs]
  split_ifs with hS
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact abs_pos.mpr (Finset.mem_filter.mp hk).2
  · exact zero_lt_one

private lemma minActiveCoordAbs_le {p : ℕ} (βTrue : Fin (p + 1) → ℝ) {k : Fin (p + 1)}
    (hk : βTrue k ≠ 0) :
    minActiveCoordAbs βTrue ≤ |βTrue k| := by
  dsimp only [minActiveCoordAbs]
  have hS : (Finset.univ.filter fun j : Fin (p + 1) ↦ βTrue j ≠ 0).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  rw [dite_eq_left hS]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩)

/-- **Step 2 (`P(Aᶜ) → 0`, i.e. `P(A) → 1`)**: under full-MLE consistency and confidence-region
shrinkage, the complement of `activeSupportPreservedEvent` has probability converging to `0` along
`l`. -/
theorem tendsto_measureReal_compl_activeSupportPreservedEvent {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [hP : ∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {p : ℕ} {α : ℝ}
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {βTrue : Fin (p + 1) → ℝ}
    (hA1 : FullMLEConsistent P l fullMLE βTrue)
    (hA3 : ConfidenceRegionShrinks P l α logLik fullMLE) :
    Tendsto (fun i ↦
      (P i).real (activeSupportPreservedEvent p α (logLik i) (fullMLE i) βTrue)ᶜ) l (𝓝 0) := by
  set δ : ℝ := minActiveCoordAbs βTrue
  have hδ : 0 < δ := minActiveCoordAbs_pos βTrue
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsum : Tendsto (fun i ↦
      (P i).real {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        δ / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} +
      (P i).real {ω | δ / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)}) l (𝓝 0) := by
    simpa only [add_zero] using (hA3 (δ / 2) hδ2).add (hA1 (δ / 2) hδ2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
  let _ := hP i
  have hsub : (activeSupportPreservedEvent p α (logLik i) (fullMLE i) βTrue)ᶜ ⊆
      {ω | ∃ β ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω),
        δ / 2 ≤ paramEuclidNorm (β - fullMLE i ω)} ∪
      {ω | δ / 2 ≤ paramEuclidNorm (fullMLE i ω - βTrue)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_compl_iff, mem_activeSupportPreservedEvent_iff, not_forall, mem_union,
      mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hω hnot
    rcases hω with ⟨β, hβ_mem, k, hk_ne, hk_not_ne⟩
    have hk0 : β k = 0 := not_not.mp hk_not_ne
    have h1 := hnot.1 β hβ_mem
    have h2 := hnot.2
    have htri := paramEuclidNorm_sub_le_sub_add_sub β (fullMLE i ω) βTrue
    have hcoord := abs_apply_le_paramEuclidNorm (β - βTrue) k
    simp only [Pi.sub_apply, hk0, zero_sub, abs_neg] at hcoord
    have hmin := minActiveCoordAbs_le βTrue hk_ne
    linarith
  exact (measureReal_mono (μ := P i) hsub).trans (measureReal_union_le _ _)

/-- **Step 3 (Deterministic active-model inclusion on event $A$)**: when
`activeSupportPreservedEvent` holds, every plausible model $M \in \mathcal{C}_\alpha$ contains
`trueModel βTrue`. -/
lemma trueModel_subset_of_mem_plausibleModels {Ω : Type*} {p : ℕ} {α : ℝ}
    {logLik : Ω → (Fin (p + 1) → ℝ) → ℝ} {fullMLE : Ω → Fin (p + 1) → ℝ}
    {subMLE : Ω → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {ω : Ω}
    (hA : ω ∈ activeSupportPreservedEvent p α logLik fullMLE βTrue)
    {M : Finset (Fin p)} (hM : M ∈ plausibleModels α (logLik ω) (fullMLE ω) (subMLE ω)) :
    trueModel βTrue ⊆ M := by
  intro i hi
  rw [mem_plausibleModels_iff] at hM
  have hnz : augmentSubmodelVec M (subMLE ω M) i.succ ≠ 0 :=
    hA _ hM i.succ ((mem_trueModel βTrue i).mp hi)
  by_contra hiM
  exact hnz (augmentSubmodelVec_succ_of_notMem (subMLE ω M) hiM)

/-- **Step 3 (Exact recovery of `trueModel βTrue` by `cmcSelectBySize`)**: on the event
`{trueModel βTrue ∈ plausibleModels} ∩ A`, `cmcSelectBySize` equals `trueModel βTrue`. -/
lemma cmcSelectBySize_eq_trueModel_of_mem {Ω : Type*} {p : ℕ} {α : ℝ}
    {logLik : Ω → (Fin (p + 1) → ℝ) → ℝ} {fullMLE : Ω → Fin (p + 1) → ℝ}
    {subMLE : Ω → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {ω : Ω}
    (hTrueMem : trueModel βTrue ∈ plausibleModels α (logLik ω) (fullMLE ω) (subMLE ω))
    (hA : ω ∈ activeSupportPreservedEvent p α logLik fullMLE βTrue) :
    cmcSelectBySize α (logLik ω) (fullMLE ω) (subMLE ω) = trueModel βTrue := by
  refine cmcSelectBySize_eq_of_strictMin hTrueMem fun M' hM' hne ↦ ?_
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨trueModel_subset_of_mem_plausibleModels hA hM', hne.symm⟩)

/-- **Step 3 (Exact recovery of `trueModel βTrue` by `cmcSelectByL0`)**: on
`{trueModel βTrue ∈ plausibleModels} ∩ A`, whenever plausible submodel MLEs have nonzero
coordinates, `cmcSelectByL0` equals `trueModel βTrue`. -/
lemma cmcSelectByL0_eq_trueModel_of_mem {Ω : Type*} {p : ℕ} {α : ℝ}
    {logLik : Ω → (Fin (p + 1) → ℝ) → ℝ} {fullMLE : Ω → Fin (p + 1) → ℝ}
    {subMLE : Ω → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {ω : Ω}
    (hTrueMem : trueModel βTrue ∈ plausibleModels α (logLik ω) (fullMLE ω) (subMLE ω))
    (hA : ω ∈ activeSupportPreservedEvent p α logLik fullMLE βTrue)
    (hnz : ∀ M ∈ plausibleModels α (logLik ω) (fullMLE ω) (subMLE ω),
      ∀ k : SubmodelIndex M, subMLE ω M k ≠ 0) :
    cmcSelectByL0 α (logLik ω) (fullMLE ω) (subMLE ω) = trueModel βTrue := by
  rw [cmcSelectByL0_eq_cmcSelectBySize _ _ _ _ hnz]
  exact cmcSelectBySize_eq_trueModel_of_mem hTrueMem hA

/-- **Step 4 (plausibility of $M^t$ from $\beta^t \in \mathcal{C}_\alpha$)**:
because $\beta^t$ is supported on `trueModel βTrue` and $\hat{\beta}_{M^t}$ maximizes the
log-likelihood over `trueModel βTrue`, $\beta^t \in \mathcal{C}_\alpha$ implies
`trueModel βTrue ∈ plausibleModels`. -/
lemma trueModel_mem_plausibleModels_of_betaTrue_mem {p : ℕ} {α : ℝ}
    {logLik : (Fin (p + 1) → ℝ) → ℝ} {fullMLE : Fin (p + 1) → ℝ}
    {subMLE : (M : Finset (Fin p)) → SubmodelIndex M → ℝ} {βTrue : Fin (p + 1) → ℝ}
    (hSubMLE : logLik βTrue ≤
      logLik (augmentSubmodelVec (trueModel βTrue) (subMLE (trueModel βTrue))))
    (hβ : βTrue ∈ cmcConfidenceRegion p α logLik fullMLE) :
    trueModel βTrue ∈ plausibleModels α logLik fullMLE subMLE := by
  rw [mem_plausibleModels_iff]
  exact mem_cmcConfidenceRegion_of_logLik_le hβ hSubMLE

/-- **Step 4 (asymptotic coverage of $\beta^t$)**: under asymptotic $\chi^2_{p+1}$ null
distribution of $\lambda(\beta^t)$ and `0 < α < 1`, the confidence region $\mathcal{C}_\alpha$
covers $\beta^t$ with asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_betaTrue_mem_cmcConfidenceRegion {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} {p : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {W : Ω' → ℝ}
    (hA2 : LogLikRatioTendstoChiSquared P P' l logLik fullMLE βTrue W) :
    Tendsto (fun i ↦ (P i).real {ω | βTrue ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω)})
      l (𝓝 (1 - α)) :=
  tendsto_measureReal_le_chiSquaredQuantile (Nat.cast_pos.mpr (Nat.succ_pos p)) hα₀ hα₁
    hA2.1 hA2.2

end TheoremOneProofChain

/-! ### Main Asymptotic Consistency and Selection Lower Bound Theorems -/

section MainTheorem

/-- **Size-minimizing CMC consistency and asymptotic true-model selection bound**: suppose
full-MLE consistency, asymptotic $\chi^2_{p+1}$ null distribution of $\lambda(\beta^t)$, and
confidence-region shrinkage hold along a nontrivial filter `l` for a fixed significance level
$\alpha \in (0, 1)$, and let $\hat{\beta}_\alpha$ and $\hat{M}_\alpha$ be the size-minimizing
CMC solution and selection. Then:
- **(i)**: $\hat{\beta}_\alpha \xrightarrow{p} \beta^t$;
- **(ii)**: $\liminf P(\hat{M}_\alpha = M^t) \ge 1 - \alpha$ (stated both in
  $\varepsilon$-asymptotic form and via `Filter.liminf`). -/
theorem cmc_consistency_and_asymptotic_trueModel_prob_bySize {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [hP : ∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.NeBot] {p : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {subMLE : (i : ι) → Ω i → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {W : Ω' → ℝ}
    (hfull : ∀ i ω, logLik i ω (fullMLE i ω) ≤
      logLik i ω (augmentSubmodelVec Finset.univ (subMLE i ω Finset.univ)))
    (hTrueSubMLE : ∀ i ω, logLik i ω βTrue ≤
      logLik i ω (augmentSubmodelVec (trueModel βTrue) (subMLE i ω (trueModel βTrue))))
    (hA1 : FullMLEConsistent P l fullMLE βTrue)
    (hA2 : LogLikRatioTendstoChiSquared P P' l logLik fullMLE βTrue W)
    (hA3 : ConfidenceRegionShrinks P l α logLik fullMLE) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω |
        ε ≤ paramEuclidNorm
          (cmcSolutionBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      1 - α - ε ≤ (P i).real {ω |
        cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue}) ∧
    1 - α ≤ Filter.liminf (fun i ↦ (P i).real {ω |
      cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue}) l := by
  have hPart1 := cmcSolutionBySize_tendstoInProbability hα₀ hα₁ hfull hA1 hA3
  have hCov := tendsto_measureReal_betaTrue_mem_cmcConfidenceRegion hα₀ hα₁ hA2
  have hCompl := tendsto_measureReal_compl_activeSupportPreservedEvent hA1 hA3
  have hDiff : Tendsto (fun i ↦
      (P i).real {ω | βTrue ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω)} -
      (P i).real (activeSupportPreservedEvent p α (logLik i) (fullMLE i) βTrue)ᶜ) l
      (𝓝 (1 - α)) := by
    simpa only [sub_zero] using hCov.sub hCompl
  have hBound : ∀ i,
      (P i).real {ω | βTrue ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω)} -
      (P i).real (activeSupportPreservedEvent p α (logLik i) (fullMLE i) βTrue)ᶜ ≤
      (P i).real {ω |
        cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue} := by
    intro i
    let _ := hP i
    let E₁ := {ω | βTrue ∈ cmcConfidenceRegion p α (logLik i ω) (fullMLE i ω)}
    let E₂ := (activeSupportPreservedEvent p α (logLik i) (fullMLE i) βTrue)ᶜ
    let E₃ := {ω | cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue}
    have hsub : E₁ ⊆ E₃ ∪ E₂ := by
      intro ω hω1
      by_cases hω2 : ω ∈ E₂
      · exact Or.inr hω2
      · rw [mem_compl_iff, not_not] at hω2
        exact Or.inl (cmcSelectBySize_eq_trueModel_of_mem
          (trueModel_mem_plausibleModels_of_betaTrue_mem (hTrueSubMLE i ω) hω1) hω2)
    have hm1 : (P i).real E₁ ≤ (P i).real (E₃ ∪ E₂) := measureReal_mono (μ := P i) hsub
    have hm2 : (P i).real (E₃ ∪ E₂) ≤ (P i).real E₃ + (P i).real E₂ :=
      measureReal_union_le E₃ E₂
    linarith
  have hEv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      1 - α - ε ≤ (P i).real {ω |
        cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue} := by
    intro ε hε
    filter_upwards [hDiff.eventually (lt_mem_nhds (sub_lt_self (1 - α) hε))] with i hi
    exact hi.le.trans (hBound i)
  refine ⟨hPart1, hEv, le_of_forall_lt fun b hb ↦ ?_⟩
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have hε : 0 < (1 - α) - b' := sub_pos.mpr hb'
  have hev_b' : ∀ᶠ i in l, b' ≤ (P i).real {ω |
      cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue} := by
    filter_upwards [hEv ((1 - α) - b') hε] with i hi
    linarith
  exact hbb'.trans_le (Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le l (x := (1 : ℝ))
      (f := fun i ↦ (P i).real {ω |
        cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue})
      fun i ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (by simp))
    hev_b')

/-- **Theorem 2.1 ($L_0$-norm CMC consistency and asymptotic true-model selection bound)**: under
full-MLE consistency, asymptotic $\chi^2_{p+1}$ null distribution of $\lambda(\beta^t)$, and
confidence-region shrinkage along a nontrivial filter `l` together with almost-sure non-vanishing
of plausible submodel MLE coordinates, both `cmcSolutionByL0` and `cmcSelectByL0` satisfy
consistency and the asymptotic true-model lower bound. -/
theorem cmc_consistency_and_asymptotic_trueModel_prob_byL0 {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.NeBot] {p : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {logLik : (i : ι) → Ω i → (Fin (p + 1) → ℝ) → ℝ}
    {fullMLE : (i : ι) → Ω i → Fin (p + 1) → ℝ}
    {subMLE : (i : ι) → Ω i → (M : Finset (Fin p)) → SubmodelIndex M → ℝ}
    {βTrue : Fin (p + 1) → ℝ} {W : Ω' → ℝ}
    (hfull : ∀ i ω, logLik i ω (fullMLE i ω) ≤
      logLik i ω (augmentSubmodelVec Finset.univ (subMLE i ω Finset.univ)))
    (hTrueSubMLE : ∀ i ω, logLik i ω βTrue ≤
      logLik i ω (augmentSubmodelVec (trueModel βTrue) (subMLE i ω (trueModel βTrue))))
    (hnz : ∀ i, ∀ᵐ ω ∂(P i),
      ∀ M ∈ plausibleModels α (logLik i ω) (fullMLE i ω) (subMLE i ω),
        ∀ k : SubmodelIndex M, subMLE i ω M k ≠ 0)
    (hA1 : FullMLEConsistent P l fullMLE βTrue)
    (hA2 : LogLikRatioTendstoChiSquared P P' l logLik fullMLE βTrue W)
    (hA3 : ConfidenceRegionShrinks P l α logLik fullMLE) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω |
        ε ≤ paramEuclidNorm
          (cmcSolutionByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) - βTrue)}) l (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      1 - α - ε ≤ (P i).real {ω |
        cmcSelectByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue}) ∧
    1 - α ≤ Filter.liminf (fun i ↦ (P i).real {ω |
      cmcSelectByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue}) l := by
  have hMain := cmc_consistency_and_asymptotic_trueModel_prob_bySize hα₀ hα₁
    hfull hTrueSubMLE hA1 hA2 hA3
  have hcongr (i : ι) :
      (P i).real {ω | cmcSelectByL0 α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue} =
        (P i).real {ω |
          cmcSelectBySize α (logLik i ω) (fullMLE i ω) (subMLE i ω) = trueModel βTrue} := by
    refine measureReal_congr ?_
    filter_upwards [hnz i] with ω hω
    simp [cmcSelectByL0_eq_cmcSelectBySize _ _ _ _ hω]
  refine ⟨cmcSolutionByL0_tendstoInProbability hα₀ hα₁ hfull hA1 hA3, ?_, ?_⟩
  · intro ε hε
    simpa only [hcongr] using hMain.2.1 ε hε
  · simpa only [hcongr] using hMain.2.2

end MainTheorem

/-! ### Joint Non-Vacuity Witness for the Asymptotic CMC Theorem -/

section NonVacuityWitness

private lemma tendsto_prob_pi_gaussian_sum_sq_ge {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).real
        {ω : Fin d → ℝ | ε ≤ √(∑ k : Fin d, ω k ^ 2) / √((n : ℝ) + 1)}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (d : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  have hlaw : HasLaw (fun ω : Fin d → ℝ ↦ ∑ k : Fin d, ω k ^ 2)
      (chiSquaredMeasure (d : ℝ)) μ := by
    have hindep : iIndepFun (fun (k : Fin d) (ω : Fin d → ℝ) ↦ ω k) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa using iIndepFun.hasLaw_sum_sq_gaussian hindep fun k ↦
      ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hlim' : Tendsto (fun n : ℕ ↦
      (chiSquaredMeasure (d : ℝ)).real (Ioi (ε ^ 2 * ((n : ℝ) + 1) - 1))) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ ε ^ 2 * ((n : ℝ) + 1) - 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-1)
        (Tendsto.const_mul_atTop (sq_pos_of_pos hε)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcdf : Tendsto (fun x : ℝ ↦ 1 - cdf (chiSquaredMeasure (d : ℝ)) x) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_cdf_atTop (chiSquaredMeasure (d : ℝ)))
    refine (hcdf.comp htop).congr fun n ↦ ?_
    rw [Function.comp_apply, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      cdf_eq_real]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsub : {ω : Fin d → ℝ | ε ≤ √(∑ k : Fin d, ω k ^ 2) / √((n : ℝ) + 1)} ⊆
      (fun ω : Fin d → ℝ ↦ ∑ k : Fin d, ω k ^ 2) ⁻¹' Ioi (ε ^ 2 * ((n : ℝ) + 1) - 1) := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi] at hω ⊢
    have hmul : ε * √((n : ℝ) + 1) ≤ √(∑ k : Fin d, ω k ^ 2) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mp hω
    have hsq : (ε * √((n : ℝ) + 1)) ^ 2 ≤ √(∑ k : Fin d, ω k ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt hpos.le,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (ω k))] at hsq
    linarith
  calc
    μ.real {ω : Fin d → ℝ | ε ≤ √(∑ k : Fin d, ω k ^ 2) / √((n : ℝ) + 1)}
        ≤ μ.real ((fun ω : Fin d → ℝ ↦ ∑ k : Fin d, ω k ^ 2) ⁻¹'
            Ioi (ε ^ 2 * ((n : ℝ) + 1) - 1)) :=
          measureReal_mono hsub
    _ = (μ.map (fun ω : Fin d → ℝ ↦ ∑ k : Fin d, ω k ^ 2)).real
          (Ioi (ε ^ 2 * ((n : ℝ) + 1) - 1)) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
    _ = (chiSquaredMeasure (d : ℝ)).real (Ioi (ε ^ 2 * ((n : ℝ) + 1) - 1)) := by
          rw [hlaw.map_eq]

/-- **Joint intended-domain non-vacuity witness for the asymptotic CMC theorem**: on the product
Gaussian space $\Omega_n = \mathbb{R}^{2 + 1}$ (`p = 2` predictors, true parameter
$\beta^t = (1, 2, 0)^T$ with one active predictor $\{0\}$ and one inactive predictor $\{1\}$), all
hypotheses of `cmc_consistency_and_asymptotic_trueModel_prob_bySize` are jointly satisfied for every
$\alpha \in (0, 1)$, yielding $\hat{\beta}_\alpha \xrightarrow{p} \beta^t$ and
$\liminf_{n \to \infty} P(\hat{M}_\alpha = \{0\}) \ge 1 - \alpha$. -/
theorem asymptotics_gaussian_two_predictor_witness {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let Ω : ℕ → Type := fun _ ↦ Fin 3 → ℝ
    let P : (n : ℕ) → Measure (Ω n) :=
      fun _ ↦ Measure.pi fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1
    let βTrue : Fin 3 → ℝ := ![1, 2, 0]
    let fullMLE : (n : ℕ) → Ω n → Fin 3 → ℝ :=
      fun n ω k ↦ βTrue k + ω k / √((n : ℝ) + 1)
    let logLik : (n : ℕ) → Ω n → (Fin 3 → ℝ) → ℝ :=
      fun n ω β ↦ -(1 / 2) * ∑ k : Fin 3, ((n : ℝ) + 1) * (β k - fullMLE n ω k) ^ 2
    let subMLE : (n : ℕ) → Ω n → (M : Finset (Fin 2)) → SubmodelIndex M → ℝ :=
      fun n ω M ↦ restrictSubmodelVec M (fullMLE n ω)
    let _ : IsProbabilityMeasure (chiSquaredMeasure (2 + 1 : ℕ)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg 3)
    Nontrivial ℝ ∧
      trueModel βTrue = ({0} : Finset (Fin 2)) ∧
      (∀ n ω, logLik n ω (fullMLE n ω) ≤
        logLik n ω (augmentSubmodelVec Finset.univ (subMLE n ω Finset.univ))) ∧
      (∀ n ω, logLik n ω βTrue ≤
        logLik n ω (augmentSubmodelVec (trueModel βTrue) (subMLE n ω (trueModel βTrue)))) ∧
      FullMLEConsistent P atTop fullMLE βTrue ∧
      LogLikRatioTendstoChiSquared P (chiSquaredMeasure (2 + 1 : ℕ)) atTop
        logLik fullMLE βTrue id ∧
      ConfidenceRegionShrinks P atTop α logLik fullMLE ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω |
          ε ≤ paramEuclidNorm
            (cmcSolutionBySize α (logLik n ω) (fullMLE n ω) (subMLE n ω) - βTrue)})
          atTop (𝓝 0)) ∧
      1 - α ≤ Filter.liminf (fun n ↦ (P n).real {ω |
        cmcSelectBySize α (logLik n ω) (fullMLE n ω) (subMLE n ω) = trueModel βTrue}) atTop := by
  intro Ω P βTrue fullMLE logLik subMLE _
  have htrue : trueModel βTrue = ({0} : Finset (Fin 2)) := by
    ext i; rw [mem_trueModel]; fin_cases i <;> simp [βTrue]
  have hfull (n : ℕ) (ω : Ω n) :
      logLik n ω (fullMLE n ω) ≤
        logLik n ω (augmentSubmodelVec Finset.univ (subMLE n ω Finset.univ)) := by
    rw [show augmentSubmodelVec Finset.univ (subMLE n ω Finset.univ) = fullMLE n ω from
      augmentSubmodelVec_restrictSubmodelVec_of_trueModel_subset (Finset.subset_univ _)]
  have hTrueSub (n : ℕ) (ω : Ω n) :
      logLik n ω βTrue ≤
        logLik n ω (augmentSubmodelVec (trueModel βTrue) (subMLE n ω (trueModel βTrue))) := by
    dsimp [logLik]
    refine mul_le_mul_of_nonpos_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk : k = 0 ∨ ∃ i ∈ trueModel βTrue, k = i.succ
    · have hzero : augmentSubmodelVec (trueModel βTrue)
          (subMLE n ω (trueModel βTrue)) k = fullMLE n ω k := by
        simpa [subMLE] using augmentSubmodelVec_coe (trueModel βTrue)
          (subMLE n ω (trueModel βTrue)) ⟨k, hk⟩
      rw [hzero, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · push Not at hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact absurd rfl hk.1
      · have him : i ∉ trueModel βTrue := fun h ↦ hk.2 i h rfl
        have hβ0 : βTrue i.succ = 0 := (notMem_trueModel_iff βTrue i).mp him
        rw [augmentSubmodelVec_succ_of_notMem _ him, hβ0]
  have hnorm_diff (n : ℕ) (ω : Ω n) :
      paramEuclidNorm (fullMLE n ω - βTrue) = √(∑ k : Fin 3, ω k ^ 2) / √((n : ℝ) + 1) := by
    rw [paramEuclidNorm_eq_sqrt_sum_sq]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum : ∑ k : Fin 3, (fullMLE n ω - βTrue) k ^ 2 =
        (∑ k : Fin 3, ω k ^ 2) / ((n : ℝ) + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [fullMLE, div_pow, Real.sq_sqrt hpos.le]
    rw [hsum, Real.sqrt_div (Finset.sum_nonneg fun k _ ↦ sq_nonneg (ω k))]
  have hllr_eq (n : ℕ) (ω : Ω n) (β : Fin 3 → ℝ) :
      regLogLikelihoodRatio (logLik n ω) (fullMLE n ω) β =
        ((n : ℝ) + 1) * paramEuclidNorm (β - fullMLE n ω) ^ 2 := by
    rw [regLogLikelihoodRatio_def, paramEuclidNorm_sq_eq_sum_sq]
    dsimp [logLik]
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hllr_true (n : ℕ) (ω : Ω n) :
      regLogLikelihoodRatio (logLik n ω) (fullMLE n ω) βTrue = ∑ k : Fin 3, ω k ^ 2 := by
    rw [hllr_eq, paramEuclidNorm_sub_comm, hnorm_diff]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (ω k)),
      Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  have hA1 : FullMLEConsistent P atTop fullMLE βTrue := by
    intro ε hε
    simpa only [hnorm_diff] using tendsto_prob_pi_gaussian_sum_sq_ge (d := 3) hε
  have hlaw : HasLaw (fun ω : Fin 3 → ℝ ↦ ∑ k : Fin 3, ω k ^ 2)
      (chiSquaredMeasure (2 + 1 : ℕ)) (P 0) := by
    have hindep : iIndepFun (fun (k : Fin 3) (ω : Fin 3 → ℝ) ↦ ω k) (P 0) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa using iIndepFun.hasLaw_sum_sq_gaussian hindep fun k ↦
      ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hA2 : LogLikRatioTendstoChiSquared P (chiSquaredMeasure (2 + 1 : ℕ)) atTop
      logLik fullMLE βTrue id := by
    have heq (n : ℕ) :
        (fun ω : Ω n ↦ regLogLikelihoodRatio (logLik n ω) (fullMLE n ω) βTrue) =
          fun ω : Fin 3 → ℝ ↦ ∑ k : Fin 3, ω k ^ 2 := funext fun ω ↦ hllr_true n ω
    refine ⟨⟨fun n ↦ ?_, aemeasurable_id, ?_⟩, ⟨aemeasurable_id, Measure.map_id⟩⟩
    · rw [heq n]; exact hlaw.aemeasurable
    · let x₀ : ProbabilityMeasure ℝ :=
        ⟨Measure.map id (chiSquaredMeasure (2 + 1 : ℕ)), inferInstance⟩
      have hconst : (fun n : ℕ ↦
          (⟨(P n).map (fun ω : Ω n ↦ regLogLikelihoodRatio (logLik n ω) (fullMLE n ω) βTrue),
            inferInstance⟩ : ProbabilityMeasure ℝ)) = fun _ ↦ x₀ := by
        funext n
        apply Subtype.ext
        change (P n).map (fun ω : Ω n ↦ regLogLikelihoodRatio (logLik n ω) (fullMLE n ω) βTrue) =
          Measure.map id (chiSquaredMeasure (2 + 1 : ℕ))
        rw [heq n, show P n = P 0 from rfl, hlaw.map_eq, Measure.map_id]
      rw [hconst]
      exact tendsto_const_nhds (x := x₀)
  have hA3 : ConfidenceRegionShrinks P atTop α logLik fullMLE := by
    intro ε hε
    let q : ℝ := (chiSquaredMeasure (2 + 1 : ℕ)).quantile (1 - α)
    have hq_pos : 0 < q := chiSquaredMeasure_quantile_pos (by norm_num)
      (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    have hev : ∀ᶠ n : ℕ in atTop, q < ε ^ 2 * ((n : ℝ) + 1) := by
      have htop : Tendsto (fun n : ℕ ↦ ε ^ 2 * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop (sq_pos_of_pos hε)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact htop.eventually (eventually_gt_atTop (q : ℝ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Ω n | ∃ β ∈ cmcConfidenceRegion 2 α (logLik n ω) (fullMLE n ω),
        ε ≤ paramEuclidNorm (β - fullMLE n ω)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω ⟨β, hβ_mem, hβ_ge⟩ ↦ ?_
      rw [mem_cmcConfidenceRegion_iff, hllr_eq] at hβ_mem
      have hsq : ε ^ 2 ≤ paramEuclidNorm (β - fullMLE n ω) ^ 2 :=
        pow_le_pow_left₀ hε.le hβ_ge 2
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul : ε ^ 2 * ((n : ℝ) + 1) ≤
          ((n : ℝ) + 1) * paramEuclidNorm (β - fullMLE n ω) ^ 2 := by nlinarith
      exact not_lt_of_ge (hmul.trans hβ_mem) hn
    rw [hempty, measureReal_empty]
  have hMain := cmc_consistency_and_asymptotic_trueModel_prob_bySize hα₀ hα₁
    hfull hTrueSub hA1 hA2 hA3
  exact ⟨inferInstance, htrue, hfull, hTrueSub, hA1, hA2, hA3, hMain.1, hMain.2.2⟩

/-- **Joint intended-domain non-vacuity witness for the $L_0$-norm asymptotic CMC theorem**: on the
same two-predictor Gaussian sequence as `asymptotics_gaussian_two_predictor_witness`, every
submodel MLE coordinate is almost surely nonzero (`hnz`), instantiating all hypotheses of
`cmc_consistency_and_asymptotic_trueModel_prob_byL0`. -/
theorem asymptotics_gaussian_two_predictor_byL0_witness {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let Ω : ℕ → Type := fun _ ↦ Fin 3 → ℝ
    let P : (n : ℕ) → Measure (Ω n) :=
      fun _ ↦ Measure.pi fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1
    let βTrue : Fin 3 → ℝ := ![1, 2, 0]
    let fullMLE : (n : ℕ) → Ω n → Fin 3 → ℝ :=
      fun n ω k ↦ βTrue k + ω k / √((n : ℝ) + 1)
    let logLik : (n : ℕ) → Ω n → (Fin 3 → ℝ) → ℝ :=
      fun n ω β ↦ -(1 / 2) * ∑ k : Fin 3, ((n : ℝ) + 1) * (β k - fullMLE n ω k) ^ 2
    let subMLE : (n : ℕ) → Ω n → (M : Finset (Fin 2)) → SubmodelIndex M → ℝ :=
      fun n ω M ↦ restrictSubmodelVec M (fullMLE n ω)
    let _ : IsProbabilityMeasure (chiSquaredMeasure (2 + 1 : ℕ)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg 3)
    Nontrivial ℝ ∧
      trueModel βTrue = ({0} : Finset (Fin 2)) ∧
      (∀ n, ∀ᵐ ω ∂(P n),
        ∀ M ∈ plausibleModels α (logLik n ω) (fullMLE n ω) (subMLE n ω),
          ∀ k : SubmodelIndex M, subMLE n ω M k ≠ 0) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω |
          ε ≤ paramEuclidNorm
            (cmcSolutionByL0 α (logLik n ω) (fullMLE n ω) (subMLE n ω) - βTrue)})
          atTop (𝓝 0)) ∧
      1 - α ≤ Filter.liminf (fun n ↦ (P n).real {ω |
        cmcSelectByL0 α (logLik n ω) (fullMLE n ω) (subMLE n ω) = trueModel βTrue}) atTop := by
  intro Ω P βTrue fullMLE logLik subMLE _
  obtain ⟨_, htrue, hfull, hTrueSub, hA1, hA2, hA3, _, _⟩ :=
    asymptotics_gaussian_two_predictor_witness hα₀ hα₁
  have hnz : ∀ n, ∀ᵐ ω ∂(P n),
      ∀ M ∈ plausibleModels α (logLik n ω) (fullMLE n ω) (subMLE n ω),
        ∀ k : SubmodelIndex M, subMLE n ω M k ≠ 0 := by
    intro n
    have hcoord : ∀ k : Fin 3, ∀ᵐ ω ∂(P n), fullMLE n ω k ≠ 0 := by
      intro k
      let c : ℝ := -βTrue k * √((n : ℝ) + 1)
      have hpos : (0 : ℝ) < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have heq_set : {ω : Fin 3 → ℝ | fullMLE n ω k = 0} = (fun ω : Fin 3 → ℝ ↦ ω k) ⁻¹' {c} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, fullMLE, c]
        constructor
        · intro h
          have h' : ω k / √((n : ℝ) + 1) = -βTrue k := eq_neg_of_add_eq_zero_right h
          exact (div_eq_iff hpos.ne').mp h'
        · intro h
          rw [h, neg_mul, neg_div, mul_div_cancel_right₀ _ hpos.ne', add_neg_cancel]
      have hmeas : (P n) {ω : Fin 3 → ℝ | fullMLE n ω k = 0} = 0 := by
        rw [heq_set, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton c),
          (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1) k).map_eq,
          gaussianReal_apply_eq_integral 0 one_ne_zero {c}]
        simp
      exact ae_iff.mpr (by simpa [Classical.not_not] using hmeas)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω M _ k
    exact hω k.1
  have hMain := cmc_consistency_and_asymptotic_trueModel_prob_byL0 hα₀ hα₁
    hfull hTrueSub hnz hA1 hA2 hA3
  exact ⟨inferInstance, htrue, hnz, hMain.1, hMain.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2107_08529
