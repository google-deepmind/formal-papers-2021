module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import PaperLib.Statistics.InferentialModel.Extension

/-!
# Generalized Inferential Models for Statistical Functionals: Core Definitions

This module formalizes the parametric inferential model validity definitions, model-free i.i.d.
M- and Z-estimation setups, discrepancy rankings, and oracle generalized inferential model (IM)
operators of Sections 2, 3.1, and 3.2 of `arXiv:2112.10232v2` under standard Lean axioms:

1. **Parametric IM background and validity**: `IsParametricValidIM`, conjugate lower-probability
   equivalence, supremum calibration bounds, and pullback preservation under parameter-to-feature
   mappings $\omega \mapsto \theta(\omega)$.
2. **Model-free i.i.d. sampling, M-estimation, and Z-estimation**: product sample laws `sampleLaw`,
   population and empirical risks (`populationRisk`, `empiricalRisk`) and their minimizers
   (`IsPopulationRiskMinimizer`, `IsEmpiricalRiskMinimizer`), population and empirical estimating
   equations (`populationPsi`, `empiricalPsi`, `IsPopulationZTarget`, `IsEmpiricalZEstimator`), and
   the negative log-density loss `negLogDensityLoss`.
3. **Discrepancy rankings and oracle generalized IM**: log-relative-likelihood, M-estimation excess
   risk `mDiscrepancy`, Z-estimation Wald quadratic form `zDiscrepancy` with empirical outer-product
   covariance `empiricalOuterCov`, pivot sampling law `pivotLaw` and distribution function
   `pivotCdf`, oracle possibility contour `oracleContour`, oracle upper/lower probabilities
   `oracleUpperProb` and `oracleLowerProb`, extension-principle marginal IM operators, and
   plausibility regions `contourPlausibilityRegion`.

## Main declarations

- `Papers.arxiv_2112_10232.IsParametricValidIM`,
  `Papers.arxiv_2112_10232.isParametricValidIM_iff_conjugateCapacity`,
  `Papers.arxiv_2112_10232.IsParametricValidIM.comp_preimage`
- `Papers.arxiv_2112_10232.sampleLaw`, `Papers.arxiv_2112_10232.populationRisk`,
  `Papers.arxiv_2112_10232.empiricalRisk`, `Papers.arxiv_2112_10232.populationPsi`,
  `Papers.arxiv_2112_10232.empiricalPsi`
- `Papers.arxiv_2112_10232.mDiscrepancy`, `Papers.arxiv_2112_10232.empiricalOuterCov`,
  `Papers.arxiv_2112_10232.zDiscrepancy`
- `Papers.arxiv_2112_10232.pivotLaw`, `Papers.arxiv_2112_10232.pivotCdf`,
  `Papers.arxiv_2112_10232.oracleContour`, `Papers.arxiv_2112_10232.oracleUpperProb`,
  `Papers.arxiv_2112_10232.oracleLowerProb`, `Papers.arxiv_2112_10232.contourPlausibilityRegion`

## Source correspondence

- `Revision1.tex` `\label{S:IM}` & `\label{eq:valid.p}` (L178–212) — `IsParametricValidIM`,
  `isParametricValidIM_iff_conjugateCapacity`, `IsParametricValidIM.sSup_measureReal_le`,
  `IsParametricValidIM.comp_preimage`
- `Revision1.tex` `\label{ss:nonparval}` (L227–250) — `sampleLaw`, `populationRisk`,
  `IsPopulationRiskMinimizer`, `empiricalRisk`, `IsEmpiricalRiskMinimizer`, `populationPsi`,
  `IsPopulationZTarget`, `empiricalPsi`, `IsEmpiricalZEstimator`, `negLogDensityLoss`
- `Revision1.tex` `\label{SS:gim.naive}`, `\label{eq:assoc}`, `\label{eq:gim.upi.naive}`,
  `\label{eq:gim.conf.naive}` (L254–330) — `logRelLikelihoodDiscrepancy`, `mDiscrepancy`,
  `empiricalOuterCov`, `zDiscrepancy`, `pivotLaw`, `pivotCdf`, `oracleContour`, `oracleUpperProb`,
  `oracleLowerProb`, `marginalOracleContour`, `marginalOracleUpperProb`, `marginalOracleLowerProb`,
  `contourPlausibilityRegion`
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### Section 2: Parametric inferential models and frequentist validity -/

/-- A data-dependent upper probability assignment $\overline{\Pi}_z : \mathcal{P}(\Omega) \to
\mathbb{R}$ is valid relative to a parametric sampling family $(P_\omega)_{\omega \in \Omega}$ if
for every level $\alpha \in [0, 1]$, every assertion $B \subseteq \Omega$, and every parameter
$\omega \in B$, the sampling outer probability $(P_\omega)^{\mathrm{r}}\{z \mid
\overline{\Pi}_z(B) \le \alpha\}$ does not exceed $\alpha$. -/
def IsParametricValidIM {Sample Ω : Type*} [MeasurableSpace Sample]
    (P_ω : Ω → Measure Sample) (uPi : Sample → Set Ω → ℝ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (B : Set Ω), ∀ ω ∈ B,
    (P_ω ω).real {z : Sample | uPi z B ≤ α} ≤ α

lemma isParametricValidIM_def {Sample Ω : Type*} [MeasurableSpace Sample]
    (P_ω : Ω → Measure Sample) (uPi : Sample → Set Ω → ℝ) :
    IsParametricValidIM P_ω uPi =
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (B : Set Ω), ∀ ω ∈ B,
        (P_ω ω).real {z : Sample | uPi z B ≤ α} ≤ α) := by rfl

@[simp, grind =] lemma isParametricValidIM_iff {Sample Ω : Type*} [MeasurableSpace Sample]
    {P_ω : Ω → Measure Sample} {uPi : Sample → Set Ω → ℝ} :
    IsParametricValidIM P_ω uPi ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (B : Set Ω), ∀ ω ∈ B,
        (P_ω ω).real {z : Sample | uPi z B ≤ α} ≤ α := by rfl

/-- Pointwise tail bound for a valid parametric inferential model at any true parameter
$\omega \in B$. -/
theorem IsParametricValidIM.measureReal_le {Sample Ω : Type*} [MeasurableSpace Sample]
    {P_ω : Ω → Measure Sample} {uPi : Sample → Set Ω → ℝ}
    (hval : IsParametricValidIM P_ω uPi) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} {ω : Ω} (hω : ω ∈ B) :
    (P_ω ω).real {z : Sample | uPi z B ≤ α} ≤ α :=
  isParametricValidIM_iff.mp hval α hα B ω hω

/-- Supremum form $\sup_{\omega \in B} P_\omega\{\overline{\Pi}_Z(B) \le \alpha\} \le \alpha$ on any
nonempty assertion $B \subseteq \Omega$. -/
theorem IsParametricValidIM.sSup_measureReal_le {Sample Ω : Type*} [MeasurableSpace Sample]
    {P_ω : Ω → Measure Sample} {uPi : Sample → Set Ω → ℝ}
    (hval : IsParametricValidIM P_ω uPi) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hne : B.Nonempty) :
    sSup ((fun ω : Ω ↦ (P_ω ω).real {z : Sample | uPi z B ≤ α}) '' B) ≤ α := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨ω, hω, rfl⟩
  exact hval.measureReal_le hα hω

/-- Equivalence between upper-probability validity on true assertions $\omega \in B$ and conjugate
lower-probability validity $P_\omega\{\underline{\Pi}_Z(B) > 1 - \alpha\} \le \alpha$ on false
assertions $\omega \notin B$ across all levels $\alpha \in [0, 1]$. -/
theorem isParametricValidIM_iff_conjugateCapacity {Sample Ω : Type*} [MeasurableSpace Sample]
    (P_ω : Ω → Measure Sample) [∀ ω, IsProbabilityMeasure (P_ω ω)]
    (uPi : Sample → Set Ω → ℝ) :
    IsParametricValidIM P_ω uPi ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (B : Set Ω), ∀ ω ∉ B,
        (P_ω ω).real {z : Sample | 1 - α < conjugateCapacity (uPi z) B} ≤ α := by
  rw [isParametricValidIM_iff]
  constructor
  · intro hval α hα B ω hω
    have hsub : {z : Sample | 1 - α < conjugateCapacity (uPi z) B} ⊆
        {z : Sample | uPi z Bᶜ ≤ α} := fun z hz ↦ by
      simp only [mem_ofPred_eq, conjugateCapacity_apply] at hz ⊢
      linarith
    exact (measureReal_mono hsub).trans (hval α hα Bᶜ ω hω)
  · intro hlow α hα B ω hω
    rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set β : ℝ := min 1 (α + ε)
      have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [hα.1]),
        min_le_left 1 (α + ε)⟩
      have hα_lt_β : α < β := lt_min hα_lt (lt_add_of_pos_right α hε)
      have hsub : {z : Sample | uPi z B ≤ α} ⊆
          {z : Sample | 1 - β < conjugateCapacity (uPi z) Bᶜ} := fun z hz ↦ by
        simp only [mem_ofPred_eq, conjugateCapacity_apply, compl_compl] at hz ⊢
        linarith
      have hω_compl : ω ∉ Bᶜ := not_notMem.mpr hω
      exact ((measureReal_mono hsub).trans (hlow β hβ_mem Bᶜ ω hω_compl)).trans
        (min_le_right 1 (α + ε))

/-- Validity of a parametric inferential model transfers immediately to marginal inferences
$A \mapsto \overline{\Pi}_z(\{\omega \mid \theta(\omega) \in A\})$ for any feature mapping
$\theta : \Omega \to \Theta$. -/
theorem IsParametricValidIM.comp_preimage {Sample Ω Θ : Type*} [MeasurableSpace Sample]
    {P_ω : Ω → Measure Sample} {uPi : Sample → Set Ω → ℝ}
    (hval : IsParametricValidIM P_ω uPi) (θ : Ω → Θ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Set Θ), ∀ ω : Ω, θ ω ∈ A →
      (P_ω ω).real {z : Sample | uPi z (θ ⁻¹' A) ≤ α} ≤ α :=
  fun α hα A ω hω ↦ isParametricValidIM_iff.mp hval α hα (θ ⁻¹' A) ω hω

/-! ### Section 3.1: Model-free i.i.d. sampling, M-estimation, and Z-estimation -/

/-- Joint product distribution $P^n$ of $n$ independent and identically distributed observations
$Z_1, \dots, Z_n \sim P$ on `Fin n → Z`. -/
noncomputable def sampleLaw {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n ↦ P

lemma sampleLaw_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (n : ℕ) :
    sampleLaw P n = Measure.pi fun _ : Fin n ↦ P := by rfl

/-- When $P$ is a probability measure, `sampleLaw P n` is a probability measure for every $n$. -/
instance instIsProbabilityMeasureSampleLaw {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sampleLaw P n) := by
  rw [sampleLaw_def]
  infer_instance

/-- Population expected risk $R_P(\vartheta) = \int \ell_\vartheta(z)\, P(dz)$ associated with a
loss function $\ell : \Theta \to Z \to \mathbb{R}$ and distribution $P$. -/
noncomputable def populationRisk {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : Θ → Z → ℝ) (ϑ : Θ) : ℝ :=
  ∫ z, ℓ ϑ z ∂P

lemma populationRisk_def {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : Θ → Z → ℝ) :
    populationRisk P ℓ = fun ϑ ↦ ∫ z, ℓ ϑ z ∂P := by rfl

@[simp, grind =] lemma populationRisk_apply {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : Θ → Z → ℝ) (ϑ : Θ) :
    populationRisk P ℓ ϑ = ∫ z, ℓ ϑ z ∂P := by rfl

/-- A parameter value $\theta \in \Theta$ is a population risk minimizer (M-functional target) for
loss $\ell$ under $P$ if $\ell_\vartheta$ is $P$-integrable for every $\vartheta \in \Theta$ and
$R_P(\theta) \le R_P(\vartheta)$ for all $\vartheta \in \Theta$. -/
def IsPopulationRiskMinimizer {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : Θ → Z → ℝ) (θ : Θ) : Prop :=
  (∀ ϑ : Θ, Integrable (ℓ ϑ) P) ∧ ∀ ϑ : Θ, populationRisk P ℓ θ ≤ populationRisk P ℓ ϑ

lemma isPopulationRiskMinimizer_def {Z Θ : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : Θ → Z → ℝ) (θ : Θ) :
    IsPopulationRiskMinimizer P ℓ θ =
      ((∀ ϑ : Θ, Integrable (ℓ ϑ) P) ∧
        ∀ ϑ : Θ, populationRisk P ℓ θ ≤ populationRisk P ℓ ϑ) := by rfl

@[simp, grind =] lemma isPopulationRiskMinimizer_iff {Z Θ : Type*} [MeasurableSpace Z]
    {P : Measure Z} {ℓ : Θ → Z → ℝ} {θ : Θ} :
    IsPopulationRiskMinimizer P ℓ θ ↔
      (∀ ϑ : Θ, Integrable (ℓ ϑ) P) ∧
        ∀ ϑ : Θ, populationRisk P ℓ θ ≤ populationRisk P ℓ ϑ := by rfl

/-- Empirical risk $R_{z^n}(\vartheta) = \frac{1}{n} \sum_{i=1}^n \ell_\vartheta(z_i)$ on an
observed sample $z : \mathrm{Fin}\, n \to Z$. -/
noncomputable def empiricalRisk {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (ϑ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (z i)

lemma empiricalRisk_def {Z Θ : Type*} {n : ℕ} (ℓ : Θ → Z → ℝ) (z : Fin n → Z) :
    empiricalRisk ℓ z = fun ϑ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (z i) := by rfl

@[simp, grind =] lemma empiricalRisk_apply {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (ϑ : Θ) :
    empiricalRisk ℓ z ϑ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ ϑ (z i) := by rfl

/-- An estimator value $\hat\theta \in \Theta$ minimizes the empirical risk $R_{z^n}$ on sample
$z : \mathrm{Fin}\, n \to Z$. -/
def IsEmpiricalRiskMinimizer {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (θ_hat : Θ) : Prop :=
  ∀ ϑ : Θ, empiricalRisk ℓ z θ_hat ≤ empiricalRisk ℓ z ϑ

lemma isEmpiricalRiskMinimizer_def {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (z : Fin n → Z) (θ_hat : Θ) :
    IsEmpiricalRiskMinimizer ℓ z θ_hat =
      ∀ ϑ : Θ, empiricalRisk ℓ z θ_hat ≤ empiricalRisk ℓ z ϑ := by rfl

@[simp, grind =] lemma isEmpiricalRiskMinimizer_iff {Z Θ : Type*} {n : ℕ}
    {ℓ : Θ → Z → ℝ} {z : Fin n → Z} {θ_hat : Θ} :
    IsEmpiricalRiskMinimizer ℓ z θ_hat ↔
      ∀ ϑ : Θ, empiricalRisk ℓ z θ_hat ≤ empiricalRisk ℓ z ϑ := by rfl

/-- Population estimating-equation expectation $\Psi_P(\vartheta) = \int \psi_\vartheta(z)\, P(dz)$
for a vector-valued estimating function $\psi : \Theta \to Z \to E$. -/
noncomputable def populationPsi {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Z) (ψ : Θ → Z → E) (ϑ : Θ) : E :=
  ∫ z, ψ ϑ z ∂P

lemma populationPsi_def {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Z) (ψ : Θ → Z → E) :
    populationPsi P ψ = fun ϑ ↦ ∫ z, ψ ϑ z ∂P := by rfl

@[simp, grind =] lemma populationPsi_apply {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Z) (ψ : Θ → Z → E) (ϑ : Θ) :
    populationPsi P ψ ϑ = ∫ z, ψ ϑ z ∂P := by rfl

/-- A parameter value $\theta \in \Theta$ is a population Z-estimation root for $\psi$ under $P$ if
$\psi_\theta$ is $P$-integrable and $\Psi_P(\theta) = 0$. -/
def IsPopulationZTarget {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Z) (ψ : Θ → Z → E) (θ : Θ) : Prop :=
  Integrable (ψ θ) P ∧ populationPsi P ψ θ = 0

lemma isPopulationZTarget_def {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Z) (ψ : Θ → Z → E) (θ : Θ) :
    IsPopulationZTarget P ψ θ = (Integrable (ψ θ) P ∧ populationPsi P ψ θ = 0) := by rfl

@[simp, grind =] lemma isPopulationZTarget_iff {Z Θ E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Z} {ψ : Θ → Z → E} {θ : Θ} :
    IsPopulationZTarget P ψ θ ↔ Integrable (ψ θ) P ∧ populationPsi P ψ θ = 0 := by rfl

/-- Empirical estimating map $\Psi_{z^n}(\vartheta) = \frac{1}{n} \sum_{i=1}^n \psi_\vartheta(z_i)$
on a sample $z : \mathrm{Fin}\, n \to Z$. -/
noncomputable def empiricalPsi {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (ϑ : Θ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, ψ ϑ (z i)

lemma empiricalPsi_def {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) :
    empiricalPsi ψ z = fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ ϑ (z i) := by rfl

@[simp, grind =] lemma empiricalPsi_apply {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (ϑ : Θ) :
    empiricalPsi ψ z ϑ = (n : ℝ)⁻¹ • ∑ i : Fin n, ψ ϑ (z i) := by rfl

/-- An estimator value $\hat\theta \in \Theta$ solves the empirical estimating equation
$\Psi_{z^n}(\hat\theta) = 0$. -/
def IsEmpiricalZEstimator {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (θ_hat : Θ) : Prop :=
  empiricalPsi ψ z θ_hat = 0

lemma isEmpiricalZEstimator_def {Z Θ E : Type*} {n : ℕ} [AddCommMonoid E] [Module ℝ E]
    (ψ : Θ → Z → E) (z : Fin n → Z) (θ_hat : Θ) :
    IsEmpiricalZEstimator ψ z θ_hat = (empiricalPsi ψ z θ_hat = 0) := by rfl

@[simp, grind =] lemma isEmpiricalZEstimator_iff {Z Θ E : Type*} {n : ℕ}
    [AddCommMonoid E] [Module ℝ E] {ψ : Θ → Z → E} {z : Fin n → Z} {θ_hat : Θ} :
    IsEmpiricalZEstimator ψ z θ_hat ↔ empiricalPsi ψ z θ_hat = 0 := by rfl

/-- Negative log-density loss $\ell_\vartheta(z) = -\log p_\vartheta(z)$ connecting maximum
likelihood estimation to M-estimation. -/
noncomputable def negLogDensityLoss {Z Θ : Type*} (p : Θ → Z → ℝ) (ϑ : Θ) (z : Z) : ℝ :=
  -Real.log (p ϑ z)

lemma negLogDensityLoss_def {Z Θ : Type*} (p : Θ → Z → ℝ) :
    negLogDensityLoss p = fun ϑ z ↦ -Real.log (p ϑ z) := by rfl

@[simp, grind =] lemma negLogDensityLoss_apply {Z Θ : Type*} (p : Θ → Z → ℝ) (ϑ : Θ) (z : Z) :
    negLogDensityLoss p ϑ z = -Real.log (p ϑ z) := by rfl

/-! ### Section 3.2: Discrepancy rankings and oracle generalized inferential model -/

/-- Log-relative-likelihood discrepancy $T_{z^n}(\vartheta) = -\log(p_\vartheta^n(z^n) /
p_{\hat\theta(z^n)}^n(z^n))$ for a parametric joint density $p^n$. -/
noncomputable def logRelLikelihoodDiscrepancy {Sample Θ : Type*}
    (pJoint : Θ → Sample → ℝ) (θ_hat : Sample → Θ) (z : Sample) (ϑ : Θ) : ℝ :=
  -Real.log (pJoint ϑ z / pJoint (θ_hat z) z)

lemma logRelLikelihoodDiscrepancy_def {Sample Θ : Type*}
    (pJoint : Θ → Sample → ℝ) (θ_hat : Sample → Θ) :
    logRelLikelihoodDiscrepancy pJoint θ_hat =
      fun z ϑ ↦ -Real.log (pJoint ϑ z / pJoint (θ_hat z) z) := by rfl

@[simp, grind =] lemma logRelLikelihoodDiscrepancy_apply {Sample Θ : Type*}
    (pJoint : Θ → Sample → ℝ) (θ_hat : Sample → Θ) (z : Sample) (ϑ : Θ) :
    logRelLikelihoodDiscrepancy pJoint θ_hat z ϑ =
      -Real.log (pJoint ϑ z / pJoint (θ_hat z) z) := by rfl

/-- Empirical excess-risk discrepancy $T_{z^n}(\vartheta) = R_{z^n}(\vartheta) -
R_{z^n}(\hat\theta_{z^n})$ for M-estimation. -/
noncomputable def mDiscrepancy {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (z : Fin n → Z) (ϑ : Θ) : ℝ :=
  empiricalRisk ℓ z ϑ - empiricalRisk ℓ z (θ_hat z)

lemma mDiscrepancy_def {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) :
    mDiscrepancy ℓ θ_hat = fun z ϑ ↦ empiricalRisk ℓ z ϑ - empiricalRisk ℓ z (θ_hat z) := by rfl

@[simp, grind =] lemma mDiscrepancy_apply {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (z : Fin n → Z) (ϑ : Θ) :
    mDiscrepancy ℓ θ_hat z ϑ = empiricalRisk ℓ z ϑ - empiricalRisk ℓ z (θ_hat z) := by rfl

/-- Evaluating `mDiscrepancy` at the empirical estimator $\hat\theta_{z^n}$ yields $0$. -/
lemma mDiscrepancy_self {Z Θ : Type*} {n : ℕ}
    (ℓ : Θ → Z → ℝ) (θ_hat : (Fin n → Z) → Θ) (z : Fin n → Z) :
    mDiscrepancy ℓ θ_hat z (θ_hat z) = 0 := by
  rw [mDiscrepancy_apply, sub_self]

/-- When $\hat\theta_{z^n}$ minimizes empirical risk, the M-estimation discrepancy is nonnegative
for every candidate $\vartheta \in \Theta$. -/
theorem mDiscrepancy_nonneg_of_isEmpiricalRiskMinimizer {Z Θ : Type*} {n : ℕ}
    {ℓ : Θ → Z → ℝ} {θ_hat : (Fin n → Z) → Θ} {z : Fin n → Z}
    (hmin : IsEmpiricalRiskMinimizer ℓ z (θ_hat z)) (ϑ : Θ) :
    0 ≤ mDiscrepancy ℓ θ_hat z ϑ := by
  rw [mDiscrepancy_apply]
  exact sub_nonneg.mpr (isEmpiricalRiskMinimizer_iff.mp hmin ϑ)

/-- Empirical outer-product covariance matrix $S_{z^n}(\vartheta) = \frac{1}{n} \sum_{i=1}^n
\psi_\vartheta(z_i)\psi_\vartheta(z_i)^\top$ for Z-estimation in $\mathbb{R}^q$. -/
noncomputable def empiricalOuterCov {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ϑ : Θ) : Matrix (Fin q) (Fin q) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i))

lemma empiricalOuterCov_def {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) :
    empiricalOuterCov ψ z =
      fun ϑ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i)) := by rfl

@[simp, grind =] lemma empiricalOuterCov_apply {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ϑ : Θ) :
    empiricalOuterCov ψ z ϑ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (ψ ϑ (z i)) (ψ ϑ (z i)) := by rfl

/-- Wald-type quadratic discrepancy $T_{z^n}(\vartheta) = n\, \Psi_{z^n}(\vartheta)^\top
S_{z^n}(\vartheta)^{-1} \Psi_{z^n}(\vartheta)$ for Z-estimation in $\mathbb{R}^q$. -/
noncomputable def zDiscrepancy {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ϑ : Θ) : ℝ :=
  (n : ℝ) * dotProduct (empiricalPsi ψ z ϑ) ((empiricalOuterCov ψ z ϑ)⁻¹ *ᵥ empiricalPsi ψ z ϑ)

lemma zDiscrepancy_def {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) :
    zDiscrepancy ψ z = fun ϑ ↦
      (n : ℝ) * dotProduct (empiricalPsi ψ z ϑ)
        ((empiricalOuterCov ψ z ϑ)⁻¹ *ᵥ empiricalPsi ψ z ϑ) := by rfl

@[simp, grind =] lemma zDiscrepancy_apply {Z Θ : Type*} {n q : ℕ}
    (ψ : Θ → Z → Fin q → ℝ) (z : Fin n → Z) (ϑ : Θ) :
    zDiscrepancy ψ z ϑ =
      (n : ℝ) * dotProduct (empiricalPsi ψ z ϑ)
        ((empiricalOuterCov ψ z ϑ)⁻¹ *ᵥ empiricalPsi ψ z ϑ) := by rfl

/-- At any exact root $\Psi_{z^n}(\hat\theta) = 0$ of the empirical estimating equation, the
Z-estimation discrepancy vanishes. -/
theorem zDiscrepancy_eq_zero_of_isEmpiricalZEstimator {Z Θ : Type*} {n q : ℕ}
    {ψ : Θ → Z → Fin q → ℝ} {z : Fin n → Z} {θ_hat : Θ}
    (hroot : IsEmpiricalZEstimator ψ z θ_hat) :
    zDiscrepancy ψ z θ_hat = 0 := by
  rw [zDiscrepancy_apply, isEmpiricalZEstimator_iff.mp hroot, Matrix.mulVec_zero, zero_dotProduct,
    mul_zero]

/-- Exact sampling distribution of the discrepancy $T_{Z^n}(\theta)$ under $Z^n \sim P^n$. -/
noncomputable def pivotLaw {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) : Measure ℝ :=
  (sampleLaw P n).map fun z ↦ T z θ

lemma pivotLaw_def {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) :
    pivotLaw P T θ = (sampleLaw P n).map fun z ↦ T z θ := by rfl

/-- When $P$ is a probability measure and $z \mapsto T_z(\theta)$ is $P^n$-a.e. measurable,
`pivotLaw P T θ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_pivotLaw {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] {T : (Fin n → Z) → Θ → ℝ} {θ : Θ}
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) :
    IsProbabilityMeasure (pivotLaw P T θ) := by
  rw [pivotLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance

/-- Exact cumulative distribution function $G_{P,n}(t) = P^n\{T_{Z^n}(\theta) \le t\}$ of the
discrepancy summary $T_{Z^n}(\theta)$ under $Z^n \sim P^n$. -/
noncomputable def pivotCdf {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (pivotLaw P T θ)

lemma pivotCdf_def {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) :
    pivotCdf P T θ = ProbabilityTheory.cdf (pivotLaw P T θ) := by rfl

/-- Oracle generalized IM possibility contour
$\pi_{z^n}(\vartheta) = 1 - G_{P,n}(T_{z^n}(\vartheta))$ pushing the maximally specific uniform
contour $\pi(u) = 1 - u$ through the quantile association. -/
noncomputable def oracleContour {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) : ℝ :=
  1 - pivotCdf P T θ (T z ϑ)

lemma oracleContour_def {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) :
    oracleContour P T θ = fun z ϑ ↦ 1 - pivotCdf P T θ (T z ϑ) := by rfl

@[simp, grind =] lemma oracleContour_apply {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    oracleContour P T θ z ϑ = 1 - pivotCdf P T θ (T z ϑ) := by rfl

/-- Every value of `oracleContour` lies in $[0, 1]$. -/
theorem oracleContour_mem_Icc {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    oracleContour P T θ z ϑ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [oracleContour_apply, pivotCdf_def]
  exact ⟨sub_nonneg.mpr (cdf_le_one (pivotLaw P T θ) (T z ϑ)),
    sub_le_self 1 (cdf_nonneg (pivotLaw P T θ) (T z ϑ))⟩

theorem oracleContour_nonneg {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    0 ≤ oracleContour P T θ z ϑ :=
  (oracleContour_mem_Icc P T θ z ϑ).1

theorem oracleContour_le_one {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    oracleContour P T θ z ϑ ≤ 1 :=
  (oracleContour_mem_Icc P T θ z ϑ).2

theorem bddAbove_range_oracleContour {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) :
    BddAbove (Set.range (oracleContour P T θ z)) :=
  ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact oracleContour_le_one P T θ z ϑ⟩

/-- `oracleContour` agrees identically with composing `ProbabilityTheory.unitLinearContour` and
`pivotCdf`. -/
theorem oracleContour_eq_unitLinearContour {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    oracleContour P T θ z ϑ = unitLinearContour (pivotCdf P T θ (T z ϑ)) := by
  rw [oracleContour_apply, pivotCdf_def,
    unitLinearContour_of_mem_Icc ⟨cdf_nonneg (pivotLaw P T θ) (T z ϑ),
      cdf_le_one (pivotLaw P T θ) (T z ϑ)⟩]

/-- Oracle generalized IM upper probability (possibility measure) $\overline{\Pi}_{z^n}(A) =
\sup_{\vartheta \in A} \pi_{z^n}(\vartheta)$. -/
noncomputable def oracleUpperProb {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (A : Set Θ) : ℝ :=
  possibilityMeasure (oracleContour P T θ z) A

lemma oracleUpperProb_def {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) :
    oracleUpperProb P T θ z = possibilityMeasure (oracleContour P T θ z) := by rfl

@[simp, grind =] lemma oracleUpperProb_apply {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (A : Set Θ) :
    oracleUpperProb P T θ z A = possibilityMeasure (oracleContour P T θ z) A := by rfl

/-- Oracle generalized IM lower probability (conjugate necessity capacity)
$\underline{\Pi}_{z^n}(A) = 1 - \overline{\Pi}_{z^n}(A^c)$. -/
noncomputable def oracleLowerProb {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (A : Set Θ) : ℝ :=
  conjugateCapacity (possibilityMeasure (oracleContour P T θ z)) A

lemma oracleLowerProb_def {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) :
    oracleLowerProb P T θ z =
      conjugateCapacity (possibilityMeasure (oracleContour P T θ z)) := by rfl

@[simp, grind =] lemma oracleLowerProb_apply {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z) (A : Set Θ) :
    oracleLowerProb P T θ z A =
      conjugateCapacity (possibilityMeasure (oracleContour P T θ z)) A := by rfl

/-- Extension-principle marginal contour $\pi_{z^n}^\phi(\varphi) =
\sup\{\pi_{z^n}(\vartheta) : \phi(\vartheta) = \varphi\}$ for a feature map
$\phi : \Theta \to \Phi$. -/
noncomputable def marginalOracleContour {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (ψ : Φ) : ℝ :=
  marginalContour (oracleContour P T θ z) φ ψ

lemma marginalOracleContour_def {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ) (z : Fin n → Z) :
    marginalOracleContour P T θ φ z = marginalContour (oracleContour P T θ z) φ := by rfl

@[simp, grind =] lemma marginalOracleContour_apply {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (ψ : Φ) :
    marginalOracleContour P T θ φ z ψ = marginalContour (oracleContour P T θ z) φ ψ := by rfl

/-- Marginal oracle generalized IM upper probability $\overline{\Pi}_{z^n}^\phi(C)$ for assertions
$C \subseteq \Phi$. -/
noncomputable def marginalOracleUpperProb {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (C : Set Φ) : ℝ :=
  possibilityMeasure (marginalOracleContour P T θ φ z) C

lemma marginalOracleUpperProb_def {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ) (z : Fin n → Z) :
    marginalOracleUpperProb P T θ φ z =
      possibilityMeasure (marginalOracleContour P T θ φ z) := by rfl

@[simp, grind =] lemma marginalOracleUpperProb_apply {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (C : Set Φ) :
    marginalOracleUpperProb P T θ φ z C =
      possibilityMeasure (marginalOracleContour P T θ φ z) C := by rfl

/-- Marginal oracle generalized IM lower probability $\underline{\Pi}_{z^n}^\phi(C)$ for assertions
$C \subseteq \Phi$. -/
noncomputable def marginalOracleLowerProb {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (C : Set Φ) : ℝ :=
  conjugateCapacity (possibilityMeasure (marginalOracleContour P T θ φ z)) C

lemma marginalOracleLowerProb_def {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ) (z : Fin n → Z) :
    marginalOracleLowerProb P T θ φ z =
      conjugateCapacity (possibilityMeasure (marginalOracleContour P T θ φ z)) := by rfl

@[simp, grind =] lemma marginalOracleLowerProb_apply {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ)
    (z : Fin n → Z) (C : Set Φ) :
    marginalOracleLowerProb P T θ φ z C =
      conjugateCapacity (possibilityMeasure (marginalOracleContour P T θ φ z)) C := by rfl

/-- Level-$\alpha$ strict superlevel plausibility region $\mathcal{P}_\alpha(z) = \{\vartheta \in
\Theta \mid \pi_z(\vartheta) > \alpha\}$ induced by a data-dependent contour $\pi$. -/
def contourPlausibilityRegion {Sample Θ : Type*}
    (π : Sample → Θ → ℝ) (α : ℝ) (z : Sample) : Set Θ :=
  {ϑ : Θ | α < π z ϑ}

lemma contourPlausibilityRegion_def {Sample Θ : Type*}
    (π : Sample → Θ → ℝ) (α : ℝ) (z : Sample) :
    contourPlausibilityRegion π α z = {ϑ : Θ | α < π z ϑ} := by rfl

@[simp, grind =] lemma mem_contourPlausibilityRegion_iff {Sample Θ : Type*}
    {π : Sample → Θ → ℝ} {α : ℝ} {z : Sample} {ϑ : Θ} :
    ϑ ∈ contourPlausibilityRegion π α z ↔ α < π z ϑ := by rfl

lemma notMem_contourPlausibilityRegion_iff {Sample Θ : Type*}
    {π : Sample → Θ → ℝ} {α : ℝ} {z : Sample} {ϑ : Θ} :
    ϑ ∉ contourPlausibilityRegion π α z ↔ π z ϑ ≤ α := by
  rw [mem_contourPlausibilityRegion_iff, not_lt]

end Papers.arxiv_2112_10232
