module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Problem Setting, Causal Identification, PEHE, and Standard IPS Estimator

This module formalizes the foundational potential-outcome setting, treatment policy
characterizations, causal uplift identification, finite-sample PEHE, score-sorting permutations,
and standard inverse-propensity-scored uplift estimator from Christophe Renaudin and Matthieu
Martin, *About evaluation metrics for contextual uplift modeling* (`arXiv:2107.00537v3`), under
standard Lean axioms.

## Main declarations

- **Full-information vs. observable features**: `fullInfoArmExpectation`,
  `observableArmExpectation`, `condExp_fullInfoArmExpectation_ae_eq`,
  `condExp_fullInfoCATE_ae_eq`, `setIntegral_fullInfoArmExpectation_indicator`,
  `setIntegral_observableArmExpectation_indicator`.
- **Treatment assignment policies and RCT**: `IsRCTPolicy`, `IsStrictRCTPolicy`,
  `isRCTPolicy_bool_iff`, `not_isStrictRCTPolicy_iff`, `exists_disjoint_open_of_not_isRCTPolicy`,
  `exists_disjoint_open_condProb_ne_of_not_isRCTPolicy`.
- **Full-feedback and logged-bandit datasets**: `FullFeedbackSample`, `LoggedBanditSample`,
  `FullFeedbackSample.toLoggedBandit`.
- **Conditional uplift, overlap, and 3-term CATE decomposition**: `HasStrictOverlap`,
  `HasStrictOverlap.of_isRCTPolicy`, `condUplift`, `fiberArmMean`, `fiberUplift`, `fiberCATE`,
  `fiberCATE_eq_uplift_add_bias`, `condAvgTreatmentEffect_ae_eq_condUplift_add_bias`,
  `fiberCATE_eq_marginal_decomp_of_rct`, `exists_cate_marginal_decomp_counterexample`,
  `condAvgTreatmentEffect_ae_eq_condUplift`, `fiberCATE_eq_fiberUplift_of_isUnconfounded`.
- **PEHE, score-sorting permutations, and standard IPS uplift estimator**:
  `pehe`, `pehe_nonneg`, `pehe_eq_zero_iff`, `IsDecreasingScorePerm`,
  `exists_isDecreasingScorePerm`, `upliftCurveStandardIPS`,
  `condExp_standardIPSTerm_ae_eq`, `integral_standardIPSTerm_eq_target`.

## Source correspondence

Source: `main.tex` (`arXiv:2107.00537v3`, lines 179–540, 592–596,
and 797–805).

- `\label{sec:setting}` (Sections 3.1–3.2, `\label{eq:true_conv}`): potential outcomes,
  full-information vs. observable features, binary outcome specialization, and conditional tower
  law (`fullInfoArmExpectation`, `observableArmExpectation`,
  `condExp_fullInfoArmExpectation_ae_eq`).
- Section 3.3 & Section 5.1 (`\label{sec:counter}`): Markov-kernel treatment policies, RCT policy
  characterization, strict RCT, and pointwise/open-neighborhood non-RCT characterizations
  (`IsRCTPolicy`, `IsStrictRCTPolicy`, `isRCTPolicy_bool_iff`, `not_isStrictRCTPolicy_iff`,
  `exists_disjoint_open_of_not_isRCTPolicy`,
  `exists_disjoint_open_condProb_ne_of_not_isRCTPolicy`).
- Section 3.4: full-feedback and logged-bandit datasets (`FullFeedbackSample`,
  `LoggedBanditSample`, `FullFeedbackSample.toLoggedBandit`).
- Sections 3.5–3.6 (`\label{eq:ite}`, `\label{eq:upl}`, `\label{sec:ITE=uplift}`,
  `\label{ass:unconfoundedness}`, `\label{ass:overlap}`): CATE, uplift, strict overlap, 3-term
  CATE decomposition, and unconfounded identification (`HasStrictOverlap`, `condUplift`,
  `fiberUplift`, `fiberCATE`, `fiberCATE_eq_uplift_add_bias`,
  `condAvgTreatmentEffect_ae_eq_condUplift_add_bias`, `condAvgTreatmentEffect_ae_eq_condUplift`,
  `fiberCATE_eq_fiberUplift_of_isUnconfounded`).
- Sections 4.1–4.2 (`\label{sec:metrics}`, `\label{sec:defvariants}`, `\label{eq:perm}`): PEHE,
  decreasing-score permutations, and the standard IPS uplift estimator (`pehe`,
  `IsDecreasingScorePerm`, `exists_isDecreasingScorePerm`, `upliftCurveStandardIPS`,
  `condExp_standardIPSTerm_ae_eq`, `integral_standardIPSTerm_eq_target`). The separated and joint
  Qini/Uplift curve variants, local IPS curve, and perfect-RCT proportionality from Section 4.2
  are formalized in `Papers.arxiv_2107_00537.Metrics`.

## Formalization notes

One minor statement discrepancy in Section 3.6 of `arXiv:2107.00537v3` is documented here with an
explicit counterexample alongside the repaired theorem (see `README.md#formalization-notes`,
Item 1):
- In Section 3.6 (displayed decomposition on lines 421–427), the weights multiplying the two
  counterfactual bias terms are written as marginal probabilities $P(t=1)$ and $P(t=0)$ rather
  than conditional propensities $P(t=1 \mid x)$ and $P(t=0 \mid x)$. They coincide under RCT
  (`fiberCATE_eq_marginal_decomp_of_rct`), while `exists_cate_marginal_decomp_counterexample`
  exhibits a non-RCT probability model with strict overlap where the marginal-weight formula
  strictly disagrees with $\mathbb{E}[Y_1 - Y_0 \mid X = x]$.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2107_00537

@[expose] public section

/-! ### 1. Potential Outcomes and Full-Information vs. Observable Features -/

section FeaturesAndPotentialOutcomes

/-- Full-information conditional expected arm outcome
$\overline{p}_b(\omega) := \mathbb{E}_\mu[Y_b \mid \sigma(\overline{X})](\omega)$ for arm
$b \in \{\mathrm{false}, \mathrm{true}\}$. -/
noncomputable def fullInfoArmExpectation {Ω XBar : Type*} [MeasurableSpace Ω]
    [MeasurableSpace XBar] (Y : Bool → Ω → ℝ) (Xbar : Ω → XBar) (μ : Measure Ω) (b : Bool) :
    Ω → ℝ :=
  μ[Y b | MeasurableSpace.comap Xbar inferInstance]

/-- Definitional equality for `fullInfoArmExpectation`. -/
theorem fullInfoArmExpectation_def {Ω XBar : Type*} [MeasurableSpace Ω] [MeasurableSpace XBar]
    (Y : Bool → Ω → ℝ) (Xbar : Ω → XBar) (μ : Measure Ω) (b : Bool) :
    fullInfoArmExpectation Y Xbar μ b = μ[Y b | MeasurableSpace.comap Xbar inferInstance] := rfl

/-- Observable-feature conditional expected arm outcome
$p_b(\omega) := \mathbb{E}_\mu[Y_b \mid \sigma(g_{\mathrm{obs}} \circ \overline{X})](\omega)$
obtained after applying the anonymization mapping $g_{\mathrm{obs}} : \overline{\mathcal{X}} \to
\mathcal{X}$. -/
noncomputable def observableArmExpectation {Ω XBar X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (Y : Bool → Ω → ℝ) (Xbar : Ω → XBar) (gObs : XBar → X) (μ : Measure Ω)
    (b : Bool) : Ω → ℝ :=
  μ[Y b | MeasurableSpace.comap (gObs ∘ Xbar) inferInstance]

/-- Definitional equality for `observableArmExpectation`. -/
theorem observableArmExpectation_def {Ω XBar X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Y : Bool → Ω → ℝ) (Xbar : Ω → XBar) (gObs : XBar → X) (μ : Measure Ω) (b : Bool) :
    observableArmExpectation Y Xbar gObs μ b =
      μ[Y b | MeasurableSpace.comap (gObs ∘ Xbar) inferInstance] := rfl

/-- The observable feature $\sigma$-algebra $\sigma(g_{\mathrm{obs}} \circ \overline{X})$ is a
sub-$\sigma$-algebra of the full-information $\sigma$-algebra $\sigma(\overline{X})$ whenever
$g_{\mathrm{obs}}$ is measurable. -/
theorem comap_anonymized_le {Ω XBar X : Type*} [MeasurableSpace XBar] [MeasurableSpace X]
    {Xbar : Ω → XBar} {gObs : XBar → X} (hg : Measurable gObs) :
    MeasurableSpace.comap (gObs ∘ Xbar) inferInstance ≤
      MeasurableSpace.comap Xbar inferInstance := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- **Tower property from full-information to observable features**: conditioning the
full-information arm expectation $\overline{p}_b$ on $\sigma(g_{\mathrm{obs}} \circ \overline{X})$
recovers the observable arm expectation $p_b$ almost everywhere. -/
theorem condExp_fullInfoArmExpectation_ae_eq {Ω XBar X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace XBar] [MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Y : Bool → Ω → ℝ) {Xbar : Ω → XBar} {gObs : XBar → X} (hXbar : Measurable Xbar)
    (hg : Measurable gObs) (b : Bool) :
    μ[fullInfoArmExpectation Y Xbar μ b | MeasurableSpace.comap (gObs ∘ Xbar) inferInstance]
      =ᵐ[μ] observableArmExpectation Y Xbar gObs μ b :=
  condExp_condExp_of_le (comap_anonymized_le hg) hXbar.comap_le

/-- **Tower property for CATE**: conditioning the full-information CATE on the anonymized
observable features $\sigma(g_{\mathrm{obs}} \circ \overline{X})$ recovers the observable CATE
almost everywhere. -/
theorem condExp_fullInfoCATE_ae_eq {Ω XBar X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace XBar] [MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Y : Bool → Ω → ℝ) {Xbar : Ω → XBar} {gObs : XBar → X} (hXbar : Measurable Xbar)
    (hg : Measurable gObs) :
    μ[condAvgTreatmentEffect Y (MeasurableSpace.comap Xbar inferInstance) μ |
        MeasurableSpace.comap (gObs ∘ Xbar) inferInstance] =ᵐ[μ]
      condAvgTreatmentEffect Y (MeasurableSpace.comap (gObs ∘ Xbar) inferInstance) μ :=
  condExp_condExp_of_le (comap_anonymized_le hg) hXbar.comap_le

/-- **Binary outcome specialization (full-information)**: when $Y_b = \mathbf{1}_{E_b}$ is the
$\{0, 1\}$-valued indicator of an event $E_b$, integrating `fullInfoArmExpectation` over any
measurable $\sigma(\overline{X})$-event $S$ equals the joint probability $\mu.\mathrm{real}(S \cap
E_b)$. -/
theorem setIntegral_fullInfoArmExpectation_indicator {Ω XBar : Type*} [MeasurableSpace Ω]
    [MeasurableSpace XBar] {μ : Measure Ω} [IsFiniteMeasure μ] {E : Bool → Set Ω}
    {Xbar : Ω → XBar} (hXbar : Measurable Xbar) (b : Bool) (hEb : MeasurableSet (E b)) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.comap Xbar inferInstance] S) :
    ∫ ω in S,
        fullInfoArmExpectation (fun a ↦ (E a).indicator (fun _ ↦ (1 : ℝ))) Xbar μ b ω ∂μ =
      μ.real (S ∩ E b) := by
  have hint : Integrable ((E b).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hEb
  rw [fullInfoArmExpectation_def, setIntegral_condExp hXbar.comap_le hint hS,
    setIntegral_indicator hEb, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

/-- **Binary outcome specialization (observable features)**: when $Y_b = \mathbf{1}_{E_b}$ is
binary, integrating `observableArmExpectation` over any measurable observable-feature event $S$
recovers the joint probability $\mu.\mathrm{real}(S \cap E_b)$. -/
theorem setIntegral_observableArmExpectation_indicator {Ω XBar X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace XBar] [MeasurableSpace X] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : Bool → Set Ω} {Xbar : Ω → XBar} {gObs : XBar → X} (hXbar : Measurable Xbar)
    (hg : Measurable gObs) (b : Bool) (hEb : MeasurableSet (E b)) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.comap (gObs ∘ Xbar) inferInstance] S) :
    ∫ ω in S,
        observableArmExpectation (fun a ↦ (E a).indicator (fun _ ↦ (1 : ℝ))) Xbar gObs μ b ω ∂μ =
      μ.real (S ∩ E b) := by
  have hint : Integrable ((E b).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hEb
  have hm : Measurable (gObs ∘ Xbar) := hg.comp hXbar
  rw [observableArmExpectation_def, setIntegral_condExp hm.comap_le hint hS,
    setIntegral_indicator hEb, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

/-- Pointwise $\{0, 1\}$ characterization for binary indicator potential outcomes. -/
theorem indicator_potentialOutcome_mem_pair {Ω : Type*} (E : Bool → Set Ω) (b : Bool) (ω : Ω) :
    (E b).indicator (fun _ ↦ (1 : ℝ)) ω = 0 ∨ (E b).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
  by_cases h : ω ∈ E b
  · right; simp [h]
  · left; simp [h]

end FeaturesAndPotentialOutcomes

/-! ### 2. Treatment Assignment Policies, RCT, and Non-RCT Characterizations -/

section TreatmentPolicies

variable {X Act : Type*} [MeasurableSpace X] [MeasurableSpace Act]

/-- **Randomized Control Trial (RCT) treatment policy**: a treatment kernel
$\pi : \mathcal{X} \to \mathcal{P}(\mathcal{T})$ is RCT if there exists a single probability
distribution $\pi_0$ over the action space $\mathcal{T}$ independent of the context $x$ such that
$\pi(x) = \pi_0$ for all $x \in \mathcal{X}$. -/
def IsRCTPolicy (π : Kernel X Act) : Prop :=
  ∃ π₀ : Measure Act, IsProbabilityMeasure π₀ ∧ ∀ x, π x = π₀

/-- Definitional equality for `IsRCTPolicy`. -/
theorem isRCTPolicy_def (π : Kernel X Act) :
    IsRCTPolicy π = (∃ π₀ : Measure Act, IsProbabilityMeasure π₀ ∧ ∀ x, π x = π₀) := rfl

/-- Unfolding equivalence for `IsRCTPolicy`. -/
@[simp, grind =] theorem isRCTPolicy_iff {π : Kernel X Act} :
    IsRCTPolicy π ↔ ∃ π₀ : Measure Act, IsProbabilityMeasure π₀ ∧ ∀ x, π x = π₀ := Iff.rfl

/-- Every RCT policy is a Markov kernel. -/
theorem IsRCTPolicy.isMarkovKernel {π : Kernel X Act} (h : IsRCTPolicy π) : IsMarkovKernel π := by
  rcases h with ⟨π₀, hprob, hEq⟩
  exact ⟨fun x ↦ hEq x ▸ hprob⟩

/-- A constant kernel `Kernel.const X π₀` built from a probability measure `π₀` is an RCT policy. -/
theorem isRCTPolicy_const (π₀ : Measure Act) [h : IsProbabilityMeasure π₀] :
    IsRCTPolicy (Kernel.const X π₀) :=
  ⟨π₀, h, fun _ ↦ rfl⟩

private lemma measure_bool_eq_of_real_true {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ.real {true} = ν.real {true}) : μ = ν := by
  have ht : μ {true} = ν {true} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {true}),
      ← ENNReal.ofReal_toReal (measure_ne_top ν {true})]
    exact congrArg ENNReal.ofReal h
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by
    ext b; cases b <;> simp
  have hf : μ {false} = ν {false} := by
    rw [← hcompl, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), ht]
  ext s _
  by_cases ht' : true ∈ s <;> by_cases hf' : false ∈ s
  · have hs : s = Set.univ := by ext b; cases b <;> simp [ht', hf']
    rw [hs, measure_univ, measure_univ]
  · have hs : s = {true} := by ext b; cases b <;> simp [ht', hf']
    rw [hs, ht]
  · have hs : s = {false} := by ext b; cases b <;> simp [ht', hf']
    rw [hs, hf]
  · have hs : s = ∅ := by ext b; cases b <;> simp [ht', hf']
    rw [hs, measure_empty, measure_empty]

private noncomputable def bernoulliMeasure (α : ℝ) : Measure Bool :=
  ENNReal.ofReal α • Measure.dirac true + ENNReal.ofReal (1 - α) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliMeasure {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliMeasure α) := by
  constructor
  simp only [bernoulliMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma bernoulliMeasure_real_true {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliMeasure α).real {true} = α := by
  have h1 : bernoulliMeasure α {true} = ENNReal.ofReal α := by
    simp [bernoulliMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal hα.1]

/-- **Binary-action characterization of RCT policies**: a binary Markov treatment policy
$\pi : \mathcal{X} \to \mathcal{P}(\mathrm{Bool})$ is RCT if and only if there exists a constant
$\alpha \in [0, 1]$ such that $(\pi(x)).\mathrm{real}\,\{\mathrm{true}\} = \alpha$ for all
$x \in \mathcal{X}$. -/
theorem isRCTPolicy_bool_iff {π : Kernel X Bool} [IsMarkovKernel π] :
    IsRCTPolicy π ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, (π x).real {true} = α := by
  constructor
  · rintro ⟨π₀, hprob, hEq⟩
    refine ⟨π₀.real {true}, ⟨measureReal_nonneg, ?_⟩, fun x ↦ by rw [hEq x]⟩
    have hle : π₀.real {true} ≤ π₀.real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top π₀ _)
    rwa [probReal_univ] at hle
  · rintro ⟨α, hα, hEq⟩
    have hprob : IsProbabilityMeasure (bernoulliMeasure α) :=
      isProbabilityMeasure_bernoulliMeasure hα
    refine ⟨bernoulliMeasure α, hprob, fun x ↦ ?_⟩
    have hx : IsProbabilityMeasure (π x) := IsMarkovKernel.isProbabilityMeasure x
    exact measure_bool_eq_of_real_true ((hEq x).trans (bernoulliMeasure_real_true hα).symm)

/-- **Strict RCT policy** (with interior treatment rate $\alpha \in (0, 1)$): a binary treatment
policy $\pi : \mathcal{X} \to \mathcal{P}(\mathrm{Bool})$ assigning constant non-degenerate
treatment probability $\alpha \in (0, 1)$ across all contexts $x \in \mathcal{X}$. -/
def IsStrictRCTPolicy (π : Kernel X Bool) : Prop :=
  IsMarkovKernel π ∧ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x, (π x).real {true} = α

/-- Definitional equality for `IsStrictRCTPolicy`. -/
theorem isStrictRCTPolicy_def (π : Kernel X Bool) :
    IsStrictRCTPolicy π =
      (IsMarkovKernel π ∧ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x, (π x).real {true} = α) := rfl

/-- Unfolding equivalence for `IsStrictRCTPolicy`. -/
@[simp, grind =] theorem isStrictRCTPolicy_iff {π : Kernel X Bool} :
    IsStrictRCTPolicy π ↔
      IsMarkovKernel π ∧ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ x, (π x).real {true} = α := Iff.rfl

/-- Every strict RCT policy is an RCT policy. -/
theorem IsStrictRCTPolicy.isRCTPolicy {π : Kernel X Bool} (h : IsStrictRCTPolicy π) :
    IsRCTPolicy π := by
  rcases h with ⟨hM, α, hα, hEq⟩
  exact @isRCTPolicy_bool_iff X _ π hM |>.mpr ⟨α, Set.Ioo_subset_Icc_self hα, hEq⟩

/-- **Pointwise negation of RCT**: on a nonempty feature space $\mathcal{X}$ with strict overlap
$(\pi(x)).\mathrm{real}\,\{\mathrm{true}\} \in (0, 1)$ for all $x$, a binary Markov kernel fails to
be strict RCT (or equivalently fails to be RCT) if and only if two contexts receive distinct
treatment probabilities. -/
theorem not_isStrictRCTPolicy_iff [Nonempty X] {π : Kernel X Bool} [IsMarkovKernel π]
    (hoverlap : ∀ x, (π x).real {true} ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsStrictRCTPolicy π ↔ ∃ x₁ x₂ : X, (π x₁).real {true} ≠ (π x₂).real {true} := by
  constructor
  · intro hnot
    by_contra hconst
    push Not at hconst
    inhabit X
    exact hnot ⟨inferInstance, (π default).real {true}, hoverlap default,
      fun x ↦ hconst x default⟩
  · rintro ⟨x₁, x₂, hne⟩ ⟨_, α, _, hEq⟩
    exact hne ((hEq x₁).trans (hEq x₂).symm)

/-- Pointwise negation of `IsRCTPolicy` on a nonempty feature space $\mathcal{X}$. -/
theorem not_isRCTPolicy_bool_iff [Nonempty X] {π : Kernel X Bool} [IsMarkovKernel π] :
    ¬ IsRCTPolicy π ↔ ∃ x₁ x₂ : X, (π x₁).real {true} ≠ (π x₂).real {true} := by
  rw [isRCTPolicy_bool_iff]
  constructor
  · intro hnot
    by_contra hconst
    push Not at hconst
    inhabit X
    have hmem : (π default).real {true} ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨measureReal_nonneg, ?_⟩
      have hle : (π default).real {true} ≤ (π default).real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      rwa [probReal_univ] at hle
    exact hnot ⟨(π default).real {true}, hmem, fun x ↦ hconst x default⟩
  · rintro ⟨x₁, x₂, hne⟩ ⟨α, _, hEq⟩
    exact hne ((hEq x₁).trans (hEq x₂).symm)

/-- **Topological neighborhood characterization of non-RCT policies (separated open sets)**: if
$\mathcal{X}$ is nonempty and $x \mapsto (\pi(x)).\mathrm{real}\,\{\mathrm{true}\}$ is continuous,
then $\pi$ is non-RCT if and only if there exist disjoint nonempty open sets
$U_1, U_2 \subseteq \mathcal{X}$ and a threshold $c \in \mathbb{R}$ strictly separating the
propensity scores on $U_1$ and $U_2$. -/
theorem exists_disjoint_open_of_not_isRCTPolicy [TopologicalSpace X] [Nonempty X]
    {π : Kernel X Bool} [IsMarkovKernel π] (hcont : Continuous fun x ↦ (π x).real {true}) :
    ¬ IsRCTPolicy π ↔
      ∃ (U₁ U₂ : Set X) (c : ℝ), IsOpen U₁ ∧ IsOpen U₂ ∧ U₁.Nonempty ∧ U₂.Nonempty ∧
        Disjoint U₁ U₂ ∧ (∀ x ∈ U₁, (π x).real {true} < c) ∧
        (∀ x ∈ U₂, c < (π x).real {true}) := by
  rw [not_isRCTPolicy_bool_iff]
  constructor
  · rintro ⟨x₁, x₂, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
      refine ⟨{x | (π x).real {true} < c}, {x | c < (π x).real {true}}, c,
        isOpen_lt hcont continuous_const, isOpen_lt continuous_const hcont,
        ⟨x₁, hc₁⟩, ⟨x₂, hc₂⟩,
        Set.disjoint_left.mpr (fun x (hx₁ : (π x).real {true} < c) hx₂ ↦ lt_asymm hx₁ hx₂),
        fun _ hx ↦ hx, fun _ hx ↦ hx⟩
    · obtain ⟨c, hc₂, hc₁⟩ := exists_between hgt
      refine ⟨{x | (π x).real {true} < c}, {x | c < (π x).real {true}}, c,
        isOpen_lt hcont continuous_const, isOpen_lt continuous_const hcont,
        ⟨x₂, hc₂⟩, ⟨x₁, hc₁⟩,
        Set.disjoint_left.mpr (fun x (hx₁ : (π x).real {true} < c) hx₂ ↦ lt_asymm hx₁ hx₂),
        fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  · rintro ⟨U₁, U₂, c, _, _, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, _, hU₁, hU₂⟩
    exact ⟨x₁, x₂, ((hU₁ x₁ hx₁).trans (hU₂ x₂ hx₂)).ne⟩

/-- **Neighborhood conditional-probability characterization of non-RCT**: on a probability space
$(\Omega, \mu)$ where $X : \Omega \to \mathcal{X}$ has open-positive law $\mu_X$ and the conditional
treatment probability given $X$ is represented by a continuous propensity kernel
$x \mapsto (\pi(x)).\mathrm{real}\,\{\mathrm{true}\}$, non-RCT implies the existence of disjoint
nonempty open neighborhoods $U_1, U_2 \subseteq \mathcal{X}$ on which the event-conditioned
treatment probabilities $\mathbb{P}(T = 1 \mid X \in U_1)$ and $\mathbb{P}(T = 1 \mid X \in U_2)$
strictly differ. -/
theorem exists_disjoint_open_condProb_ne_of_not_isRCTPolicy {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [OpensMeasurableSpace X] [Nonempty X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Xobs : Ω → X} {T : Ω → Bool}
    {π : Kernel X Bool} [IsMarkovKernel π] (hX : Measurable Xobs)
    (hopen : Measure.IsOpenPosMeasure (μ.map Xobs))
    (hcond : ∀ U : Set X, MeasurableSet U →
      μ.real (Xobs ⁻¹' U ∩ {ω | T ω = true}) = ∫ x in U, (π x).real {true} ∂(μ.map Xobs))
    (hcont : Continuous fun x ↦ (π x).real {true}) (hnot : ¬ IsRCTPolicy π) :
    ∃ U₁ U₂ : Set X, IsOpen U₁ ∧ IsOpen U₂ ∧ U₁.Nonempty ∧ U₂.Nonempty ∧ Disjoint U₁ U₂ ∧
      (μ[|Xobs ⁻¹' U₁]).real {ω | T ω = true} ≠ (μ[|Xobs ⁻¹' U₂]).real {ω | T ω = true} := by
  obtain ⟨U₁, U₂, c, ho₁, ho₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hdisj, hlt, hgt⟩ :=
    (exists_disjoint_open_of_not_isRCTPolicy hcont).mp hnot
  obtain ⟨c₁, hx₁c₁, hc₁c⟩ := exists_between (hlt x₁ hx₁)
  obtain ⟨c₂, hcc₂, hc₂x₂⟩ := exists_between (hgt x₂ hx₂)
  let V₁ : Set X := U₁ ∩ {x | (π x).real {true} < c₁}
  let V₂ : Set X := U₂ ∩ {x | c₂ < (π x).real {true}}
  have hoV₁ : IsOpen V₁ := ho₁.inter (isOpen_lt hcont continuous_const)
  have hoV₂ : IsOpen V₂ := ho₂.inter (isOpen_lt continuous_const hcont)
  have hneV₁ : V₁.Nonempty := ⟨x₁, hx₁, hx₁c₁⟩
  have hneV₂ : V₂.Nonempty := ⟨x₂, hx₂, hc₂x₂⟩
  have hdisjV : Disjoint V₁ V₂ :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  refine ⟨V₁, V₂, hoV₁, hoV₂, hneV₁, hneV₂, hdisjV, ?_⟩
  let ν := μ.map Xobs
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf_int : Integrable (fun x ↦ (π x).real {true}) ν := by
    refine Integrable.of_mem_Icc 0 1 hcont.measurable.aemeasurable
      (Eventually.of_forall fun x ↦ ⟨measureReal_nonneg, ?_⟩)
    have hle : (π x).real {true} ≤ (π x).real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
    rwa [probReal_univ] at hle
  have hcond_eq (V : Set X) (hoV : IsOpen V) :
      (μ[|Xobs ⁻¹' V]).real {ω | T ω = true} =
        (∫ x in V, (π x).real {true} ∂ν) / ν.real V := by
    have hmV : MeasurableSet V := hoV.measurableSet
    have hmPre : MeasurableSet (Xobs ⁻¹' V) := hX hmV
    have hνV : ν.real V = μ.real (Xobs ⁻¹' V) := by
      simp [ν, measureReal_def, Measure.map_apply hX hmV]
    rw [measureReal_def, cond_apply hmPre, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hcond V hmV, ← hνV, inv_mul_eq_div]
  have hpos₁ : 0 < ν.real V₁ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hoV₁.measure_ne_zero ν hneV₁) (measure_ne_top ν V₁)
  have hpos₂ : 0 < ν.real V₂ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hoV₂.measure_ne_zero ν hneV₂) (measure_ne_top ν V₂)
  have hub₁ : (μ[|Xobs ⁻¹' V₁]).real {ω | T ω = true} ≤ c₁ := by
    rw [hcond_eq V₁ hoV₁, div_le_iff₀ hpos₁, mul_comm]
    have hle_int := setIntegral_mono_on hf_int.integrableOn integrableOn_const
      hoV₁.measurableSet (fun x hx ↦ hx.2.le)
    rwa [setIntegral_const, smul_eq_mul] at hle_int
  have hlb₂ : c₂ ≤ (μ[|Xobs ⁻¹' V₂]).real {ω | T ω = true} := by
    rw [hcond_eq V₂ hoV₂, le_div_iff₀ hpos₂, mul_comm]
    have hge_int := setIntegral_mono_on integrableOn_const hf_int.integrableOn
      hoV₂.measurableSet (fun x hx ↦ hx.2.le)
    rwa [setIntegral_const, smul_eq_mul] at hge_int
  exact (hub₁.trans_lt ((hc₁c.trans hcc₂).trans_le hlb₂)).ne

end TreatmentPolicies

/-! ### 3. Full-Feedback and Logged-Bandit Datasets -/

section Datasets

/-- **Full-feedback sample** $D_N^{\mathrm{full}} = \{(x_i, (Y_i(0), Y_i(1)))\}_{i=1}^N$ of size $N$
recording observable features $x_i \in \mathcal{X}$ and both potential outcomes
$Y_i : \mathrm{Bool} \to \mathbb{R}$ for every unit $i \in \mathrm{Fin}\,N$. -/
@[ext]
structure FullFeedbackSample (X : Type*) (N : ℕ) where
  /-- Observable feature vector for each sampled unit. -/
  x : Fin N → X
  /-- Full potential outcome pair $b \mapsto Y_i(b)$ for each sampled unit. -/
  Y : Bool → Fin N → ℝ

/-- **Logged-bandit (observational) sample** $D_N = \{(x_i, t_i, y_i, q_i)\}_{i=1}^N$ of size $N$
recording context $x_i$, assigned binary treatment $t_i$, realized outcome $y_i$, and logged
propensity probability $q_i = \pi(t_i \mid x_i)$. -/
@[ext]
structure LoggedBanditSample (X : Type*) (N : ℕ) where
  /-- Observable feature vector for each sampled unit. -/
  x : Fin N → X
  /-- Assigned binary treatment indicator for each sampled unit. -/
  t : Fin N → Bool
  /-- Realized outcome observed under the assigned treatment. -/
  y : Fin N → ℝ
  /-- Logged probability $q_i = \pi(t_i \mid x_i)$ of the assigned treatment. -/
  q : Fin N → ℝ

/-- Canonical projection from a `FullFeedbackSample` to a `LoggedBanditSample` induced by a
realized treatment vector `t : Fin N → Bool` and logging policy `π : Kernel X Bool`, revealing only
the realized outcome $y_i = Y_i(t_i)$ and the logged propensity $q_i = (\pi(x_i)).\mathrm{real}
\{t_i\}$. -/
noncomputable def FullFeedbackSample.toLoggedBandit {X : Type*} [MeasurableSpace X] {N : ℕ}
    (D : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) : LoggedBanditSample X N :=
  { x := D.x
    t := t
    y := realizedOutcome t D.Y
    q := fun i ↦ (π (D.x i)).real {t i} }

/-- Feature-vector projection for `FullFeedbackSample.toLoggedBandit`. -/
@[simp, grind =] theorem FullFeedbackSample.toLoggedBandit_x {X : Type*} [MeasurableSpace X]
    {N : ℕ} (D : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) :
    (D.toLoggedBandit t π).x = D.x := rfl

/-- Assigned-treatment projection for `FullFeedbackSample.toLoggedBandit`. -/
@[simp, grind =] theorem FullFeedbackSample.toLoggedBandit_t {X : Type*} [MeasurableSpace X]
    {N : ℕ} (D : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) :
    (D.toLoggedBandit t π).t = t := rfl

/-- Realized-outcome evaluation for `FullFeedbackSample.toLoggedBandit`. -/
@[simp, grind =] theorem FullFeedbackSample.toLoggedBandit_y {X : Type*} [MeasurableSpace X]
    {N : ℕ} (D : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) (i : Fin N) :
    (D.toLoggedBandit t π).y i = D.Y (t i) i := rfl

/-- Logged-propensity evaluation for `FullFeedbackSample.toLoggedBandit`. -/
@[simp, grind =] theorem FullFeedbackSample.toLoggedBandit_q {X : Type*} [MeasurableSpace X]
    {N : ℕ} (D : FullFeedbackSample X N) (t : Fin N → Bool) (π : Kernel X Bool) (i : Fin N) :
    (D.toLoggedBandit t π).q i = (π (D.x i)).real {t i} := rfl

end Datasets

/-! ### 4. Conditional Uplift, Overlap, 3-Term CATE Decomposition, and Identification -/

section UpliftAndDecomposition

/-- **Strict overlap (positivity) on a conditioning $\sigma$-algebra** (`HasStrictOverlap`): every
unit has conditional treatment propensity strictly between $0$ and $1$ almost everywhere. -/
def HasStrictOverlap {Ω : Type*} (T : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, 0 < propensityScore T m μ ω ∧ propensityScore T m μ ω < 1

/-- Definitional equality for `HasStrictOverlap`. -/
theorem hasStrictOverlap_def {Ω : Type*} (T : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    HasStrictOverlap T m μ =
      (∀ᵐ ω ∂μ, 0 < propensityScore T m μ ω ∧ propensityScore T m μ ω < 1) := rfl

/-- Unfolding equivalence for `HasStrictOverlap`. -/
@[simp, grind =] theorem hasStrictOverlap_iff {Ω : Type*} {T : Ω → Bool}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} :
    HasStrictOverlap T m μ ↔
      ∀ᵐ ω ∂μ, 0 < propensityScore T m μ ω ∧ propensityScore T m μ ω < 1 := Iff.rfl

/-- If an RCT policy $\pi : \mathcal{X} \to \mathcal{P}(\mathrm{Bool})$ has constant treatment rate
$\alpha \in [\varepsilon, 1 - \varepsilon]$ with $\varepsilon > 0$, then every context satisfies
strict overlap $0 < (\pi(x)).\mathrm{real}\,\{\mathrm{true}\} < 1$, and any propensity score a.e.
represented by $x \mapsto (\pi(X(\omega))).\mathrm{real}\,\{\mathrm{true}\}$ satisfies
`HasStrictOverlap`. -/
theorem HasStrictOverlap.of_isRCTPolicy {Ω X : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {μ : Measure Ω} {T : Ω → Bool} {Xobs : Ω → X}
    {π : Kernel X Bool} {α ε : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Icc ε (1 - ε))
    (hπ : ∀ x, (π x).real {true} = α)
    (he : propensityScore T m μ =ᵐ[μ] fun ω ↦ (π (Xobs ω)).real {true}) :
    HasStrictOverlap T m μ := by
  rw [hasStrictOverlap_iff]
  filter_upwards [he] with ω hω
  rw [hω, hπ (Xobs ω)]
  exact ⟨hε.trans_le hα.1, hα.2.trans_lt (sub_lt_self 1 hε)⟩

/-- **Conditional uplift** on a conditioning sub-$\sigma$-algebra $m \le m_\Omega$:
$$u(\omega) := \frac{\mathbb{E}[\mathbf{1}_{\{T=1\}} Y^{\mathrm{obs}} \mid m](\omega)}{e(\omega)} -
  \frac{\mathbb{E}[\mathbf{1}_{\{T=0\}} Y^{\mathrm{obs}} \mid m](\omega)}{1 - e(\omega)},$$
where $Y^{\mathrm{obs}} = Y_T$ and $e = \mathbb{E}[\mathbf{1}_{\{T=1\}} \mid m]$. -/
noncomputable def condUplift {Ω : Type*} (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ω : Ω) : ℝ :=
  μ[fun ω' ↦ {z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω' * realizedOutcome T Y ω' | m] ω /
      propensityScore T m μ ω -
    μ[fun ω' ↦ {z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω' * realizedOutcome T Y ω' | m] ω /
      (1 - propensityScore T m μ ω)

/-- Definitional equality for `condUplift`. -/
theorem condUplift_def {Ω : Type*} (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    condUplift T Y m μ = fun ω ↦
      μ[fun ω' ↦ {z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω' * realizedOutcome T Y ω' | m] ω /
          propensityScore T m μ ω -
        μ[fun ω' ↦ {z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω' *
            realizedOutcome T Y ω' | m] ω /
          (1 - propensityScore T m μ ω) := rfl

/-- Pointwise evaluation of `condUplift`. -/
@[simp, grind =] theorem condUplift_apply {Ω : Type*} (T : Ω → Bool) (Y : Bool → Ω → ℝ)
    (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ω : Ω) :
    condUplift T Y m μ ω =
      μ[fun ω' ↦ {z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω' * realizedOutcome T Y ω' | m] ω /
          propensityScore T m μ ω -
        μ[fun ω' ↦ {z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω' *
            realizedOutcome T Y ω' | m] ω /
          (1 - propensityScore T m μ ω) := rfl

/-- Fiber-level conditional arm expectation $\mathbb{E}_\mu[Z \mid T = b, X = x]$ defined as the
set average $\fint_{\{X = x \wedge T = b\}} Z\,d\mu$. -/
noncomputable def fiberArmMean {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (T : Ω → Bool) (Z : Ω → ℝ) (b : Bool) (x : X) : ℝ :=
  ⨍ ω in {ω | Xobs ω = x ∧ T ω = b}, Z ω ∂μ

/-- Definitional equality for `fiberArmMean`. -/
theorem fiberArmMean_def {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (T : Ω → Bool) (Z : Ω → ℝ) (b : Bool) (x : X) :
    fiberArmMean μ Xobs T Z b x = ⨍ ω in {ω | Xobs ω = x ∧ T ω = b}, Z ω ∂μ := rfl

/-- Fiber-level conditional uplift
$u(x) := \mathbb{E}[Y^{\mathrm{obs}} \mid T = 1, X = x] -
\mathbb{E}[Y^{\mathrm{obs}} \mid T = 0, X = x]$. -/
noncomputable def fiberUplift {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (T : Ω → Bool) (Y : Bool → Ω → ℝ) (x : X) : ℝ :=
  fiberArmMean μ Xobs T (realizedOutcome T Y) true x -
    fiberArmMean μ Xobs T (realizedOutcome T Y) false x

/-- Definitional equality for `fiberUplift`. -/
theorem fiberUplift_def {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (T : Ω → Bool) (Y : Bool → Ω → ℝ) (x : X) :
    fiberUplift μ Xobs T Y x =
      fiberArmMean μ Xobs T (realizedOutcome T Y) true x -
        fiberArmMean μ Xobs T (realizedOutcome T Y) false x := rfl

/-- Fiber-level CATE $\tau(x) := \mathbb{E}_\mu[Y_1 - Y_0 \mid X = x]$ defined as the set average
$\fint_{\{X = x\}} (Y_1 - Y_0)\,d\mu$. -/
noncomputable def fiberCATE {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (Y : Bool → Ω → ℝ) (x : X) : ℝ :=
  ⨍ ω in {ω | Xobs ω = x}, (Y true ω - Y false ω) ∂μ

/-- Definitional equality for `fiberCATE`. -/
theorem fiberCATE_def {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xobs : Ω → X)
    (Y : Bool → Ω → ℝ) (x : X) :
    fiberCATE μ Xobs Y x = ⨍ ω in {ω | Xobs ω = x}, (Y true ω - Y false ω) ∂μ := rfl

/-- On each treatment arm $T = b$, the realized outcome agrees with the corresponding potential
outcome $Y_b$, so `fiberUplift` equals $\mathbb{E}[Y_1 \mid T = 1, X = x] - \mathbb{E}[Y_0 \mid T =
0, X = x]$. -/
theorem fiberUplift_eq_arm_sub {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Xobs : Ω → X}
    {T : Ω → Bool} (Y : Bool → Ω → ℝ) {x : X}
    (hm₁ : MeasurableSet {ω | Xobs ω = x ∧ T ω = true})
    (hm₀ : MeasurableSet {ω | Xobs ω = x ∧ T ω = false}) :
    fiberUplift μ Xobs T Y x =
      fiberArmMean μ Xobs T (Y true) true x - fiberArmMean μ Xobs T (Y false) false x := by
  rw [fiberUplift_def, fiberArmMean_def, fiberArmMean_def, fiberArmMean_def, fiberArmMean_def]
  congr 1
  · exact setAverage_congr_fun hm₁
      (Eventually.of_forall fun ω hω ↦ realizedOutcome_of_eq_true Y hω.2)
  · exact setAverage_congr_fun hm₀
      (Eventually.of_forall fun ω hω ↦ realizedOutcome_of_eq_false Y hω.2)

/-- **Exact 3-term fiber CATE decomposition**: for any context $x$ whose fiber $\{X = x\}$ has
positive measure under a finite measure $\mu$, the fiber CATE $\tau(x) = \mathbb{E}[Y_1 - Y_0 \mid
X = x]$ decomposes into observed uplift plus two conditional-propensity weighted counterfactual bias
terms:
$$\tau(x) = u(x) + \mathbb{P}(T = 1 \mid X = x)
  \bigl(\mathbb{E}[Y_0 \mid T = 0, X = x] - \mathbb{E}[Y_0 \mid T = 1, X = x]\bigr)
  + \mathbb{P}(T = 0 \mid X = x)
  \bigl(\mathbb{E}[Y_1 \mid T = 0, X = x] - \mathbb{E}[Y_1 \mid T = 1, X = x]\bigr).$$ -/
theorem fiberCATE_eq_uplift_add_bias {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure Ω} [IsFiniteMeasure μ] {Xobs : Ω → X}
    {T : Ω → Bool} {Y : Bool → Ω → ℝ} {x : X} (hX : Measurable Xobs) (hT : Measurable T)
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ)
    (hx : μ {ω | Xobs ω = x} ≠ 0) :
    fiberCATE μ Xobs Y x =
      fiberUplift μ Xobs T Y x +
        (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} *
          (fiberArmMean μ Xobs T (Y false) false x - fiberArmMean μ Xobs T (Y false) true x) +
        (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = false} *
          (fiberArmMean μ Xobs T (Y true) false x - fiberArmMean μ Xobs T (Y true) true x) := by
  let Fx : Set Ω := {ω | Xobs ω = x}
  let F₁ : Set Ω := {ω | Xobs ω = x ∧ T ω = true}
  let F₀ : Set Ω := {ω | Xobs ω = x ∧ T ω = false}
  have hmFx : MeasurableSet Fx := hX (measurableSet_singleton x)
  have hmF₁ : MeasurableSet F₁ := hmFx.inter (hT (measurableSet_singleton true))
  have hmF₀ : MeasurableSet F₀ := hmFx.inter (hT (measurableSet_singleton false))
  have hdisj : Disjoint F₁ F₀ :=
    Set.disjoint_left.mpr fun _ h₁ h₀ ↦ Bool.noConfusion (h₁.2.symm.trans h₀.2)
  have hunion : F₁ ∪ F₀ = Fx := by
    ext ω; simp only [F₁, F₀, Fx, Set.mem_union, Set.mem_ofPred_eq]; cases T ω <;> simp
  have hx_real : μ.real Fx ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hx (measure_ne_top μ Fx)).ne'
  have hcond_prob (b : Bool) :
      (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = b} = μ.real {ω | Xobs ω = x ∧ T ω = b} / μ.real Fx := by
    have hpre : Xobs ⁻¹' {x} = Fx := rfl
    have hinter : Fx ∩ {ω | T ω = b} = {ω | Xobs ω = x ∧ T ω = b} := rfl
    rw [hpre, measureReal_def, cond_apply hmFx, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hprob_sum : (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} +
      (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = false} = 1 := by
    rw [hcond_prob true, hcond_prob false, ← add_div]
    change (μ.real F₁ + μ.real F₀) / μ.real Fx = 1
    rw [← measureReal_union hdisj hmF₀, hunion, div_self hx_real]
  have harm_split (Z : Ω → ℝ) (hZ : Integrable Z μ) :
      ⨍ ω in Fx, Z ω ∂μ =
        (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} * fiberArmMean μ Xobs T Z true x +
          (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = false} * fiberArmMean μ Xobs T Z false x := by
    rw [hcond_prob true, hcond_prob false, fiberArmMean_def, fiberArmMean_def, setAverage_eq,
      smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    change (μ.real Fx)⁻¹ * ∫ ω in Fx, Z ω ∂μ =
      (μ.real F₁ * ⨍ ω in F₁, Z ω ∂μ + μ.real F₀ * ⨍ ω in F₀, Z ω ∂μ) / μ.real Fx
    rw [← smul_eq_mul (a := μ.real F₁), ← smul_eq_mul (a := μ.real F₀),
      measure_smul_setAverage _ (measure_ne_top μ F₁),
      measure_smul_setAverage _ (measure_ne_top μ F₀),
      ← setIntegral_union hdisj hmF₀ hZ.integrableOn hZ.integrableOn, hunion, div_eq_inv_mul]
  rw [fiberCATE_def, setAverage_fun_sub hY₁.integrableOn hY₀.integrableOn,
    harm_split (Y true) hY₁, harm_split (Y false) hY₀, fiberUplift_eq_arm_sub Y hmF₁ hmF₀]
  have hp₀ : (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = false} =
      1 - (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} := by linarith [hprob_sum]
  rw [hp₀]; ring

/-- **$\sigma$-algebra 3-term CATE decomposition**: under strict overlap on a sub-$\sigma$-algebra
$m \le m_\Omega$, the conditional average treatment effect $\mathbb{E}[Y_1 - Y_0 \mid m]$ equals
`condUplift` plus the two propensity-weighted conditional selection-bias terms almost everywhere. -/
theorem condAvgTreatmentEffect_ae_eq_condUplift_add_bias {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {T : Ω → Bool} {Y : Bool → Ω → ℝ} (hT : Measurable T)
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ)
    (hoverlap : HasStrictOverlap T m μ) :
    condAvgTreatmentEffect Y m μ =ᵐ[μ] fun ω ↦
      condUplift T Y m μ ω +
        propensityScore T m μ ω *
          (μ[fun z ↦ {w | T w = false}.indicator (fun _ ↦ (1 : ℝ)) z * Y false z | m] ω /
              (1 - propensityScore T m μ ω) -
            μ[fun z ↦ {w | T w = true}.indicator (fun _ ↦ (1 : ℝ)) z * Y false z | m] ω /
              propensityScore T m μ ω) +
        (1 - propensityScore T m μ ω) *
          (μ[fun z ↦ {w | T w = false}.indicator (fun _ ↦ (1 : ℝ)) z * Y true z | m] ω /
              (1 - propensityScore T m μ ω) -
            μ[fun z ↦ {w | T w = true}.indicator (fun _ ↦ (1 : ℝ)) z * Y true z | m] ω /
              propensityScore T m μ ω) := by
  let ind₁ : Ω → ℝ := {w | T w = true}.indicator (fun _ ↦ (1 : ℝ))
  let ind₀ : Ω → ℝ := {w | T w = false}.indicator (fun _ ↦ (1 : ℝ))
  have hprod_int (b : Bool) (Z : Ω → ℝ) (hZ : Integrable Z μ) :
      Integrable (fun z ↦ {w | T w = b}.indicator (fun _ ↦ (1 : ℝ)) z * Z z) μ := by
    refine hZ.bdd_mul (c := 1)
      ((measurable_const.indicator (hT (measurableSet_singleton b))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) z
  have hsplit (Z : Ω → ℝ) (hZ : Integrable Z μ) :
      μ[Z | m] =ᵐ[μ] μ[fun z ↦ ind₁ z * Z z | m] + μ[fun z ↦ ind₀ z * Z z | m] := by
    have hsum : Z = (fun z ↦ ind₁ z * Z z) + (fun z ↦ ind₀ z * Z z) := by
      ext z; simp only [Pi.add_apply, ind₁, ind₀]; cases h : T z <;> simp [h]
    conv_lhs => rw [hsum]
    exact condExp_add (hprod_int true Z hZ) (hprod_int false Z hZ) m
  have hreal₁ : (fun z ↦ ind₁ z * realizedOutcome T Y z) = fun z ↦ ind₁ z * Y true z := by
    ext z; simp only [ind₁]; by_cases h : T z = true <;> simp [h]
  have hreal₀ : (fun z ↦ ind₀ z * realizedOutcome T Y z) = fun z ↦ ind₀ z * Y false z := by
    ext z; simp only [ind₀]; by_cases h : T z = false <;> simp [h]
  filter_upwards [condAvgTreatmentEffect_ae_eq_sub m hY₀ hY₁, hsplit (Y true) hY₁,
    hsplit (Y false) hY₀, hoverlap] with ω hcate hs₁ hs₀ hov
  have he_ne : propensityScore T m μ ω ≠ 0 := hov.1.ne'
  have h1e_ne : 1 - propensityScore T m μ ω ≠ 0 := (sub_pos.mpr hov.2).ne'
  simp only [Pi.sub_apply, Pi.add_apply] at hcate hs₁ hs₀
  rw [hcate, hs₁, hs₀, condUplift_apply]
  change (μ[fun z ↦ ind₁ z * Y true z | m] ω + μ[fun z ↦ ind₀ z * Y true z | m] ω) -
      (μ[fun z ↦ ind₁ z * Y false z | m] ω + μ[fun z ↦ ind₀ z * Y false z | m] ω) = _
  rw [hreal₁, hreal₀]
  field_simp [he_ne, h1e_ne]
  ring

/-- **Marginal-weight CATE decomposition under RCT**: when the conditional treatment probability on
fiber $\{X = x\}$ equals the marginal treatment probability $\mathbb{P}(T = 1)$ (in particular under
any RCT policy), the displayed marginal-probability 3-term formula holds identically. -/
theorem fiberCATE_eq_marginal_decomp_of_rct {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure Ω} [IsProbabilityMeasure μ] {Xobs : Ω → X}
    {T : Ω → Bool} {Y : Bool → Ω → ℝ} {x : X} (hX : Measurable Xobs) (hT : Measurable T)
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ)
    (hx : μ {ω | Xobs ω = x} ≠ 0)
    (hrct : (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} = μ.real {ω | T ω = true}) :
    fiberCATE μ Xobs Y x =
      fiberUplift μ Xobs T Y x +
        μ.real {ω | T ω = true} *
          (fiberArmMean μ Xobs T (Y false) false x - fiberArmMean μ Xobs T (Y false) true x) +
        μ.real {ω | T ω = false} *
          (fiberArmMean μ Xobs T (Y true) false x - fiberArmMean μ Xobs T (Y true) true x) := by
  have hmT₁ : MeasurableSet {ω | T ω = true} := hT (measurableSet_singleton true)
  have hcompl : {ω | T ω = true}ᶜ = {ω | T ω = false} := by ext ω; cases h : T ω <;> simp [h]
  have hprob_cond : IsProbabilityMeasure (μ[|Xobs ⁻¹' {x}]) := cond_isProbabilityMeasure hx
  have hcond₀ : (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = false} = μ.real {ω | T ω = false} := by
    have hc₁ := measureReal_union (μ := μ[|Xobs ⁻¹' {x}]) disjoint_compl_right hmT₁.compl
    rw [Set.union_compl_self, probReal_univ, hcompl] at hc₁
    have hm₁ := measureReal_union (μ := μ) disjoint_compl_right hmT₁.compl
    rw [Set.union_compl_self, probReal_univ, hcompl] at hm₁
    linarith
  rw [fiberCATE_eq_uplift_add_bias hX hT hY₀ hY₁ hx, hrct, hcond₀]

private noncomputable def counterexampleMeasure : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 / 8) • Measure.dirac (false, true) +
    ENNReal.ofReal (3 / 8) • Measure.dirac (false, false) +
    ENNReal.ofReal (3 / 8) • Measure.dirac (true, true) +
    ENNReal.ofReal (1 / 8) • Measure.dirac (true, false)

private instance instIsProbCounterexampleMeasure : IsProbabilityMeasure counterexampleMeasure := by
  constructor
  simp only [counterexampleMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma counterexampleMeasure_singleton (p : Bool × Bool) :
    counterexampleMeasure.real {p} = if p.1 == p.2 then 3 / 8 else 1 / 8 := by
  have hm : MeasurableSet ({p} : Set (Bool × Bool)) := measurableSet_singleton p
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [counterexampleMeasure, measureReal_def, Measure.dirac_apply' _ hm] <;> norm_num

private lemma integral_counterexampleMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂counterexampleMeasure =
      (1 / 8 : ℝ) * f (false, true) + (3 / 8 : ℝ) * f (false, false) +
        (3 / 8 : ℝ) * f (true, true) + (1 / 8 : ℝ) * f (true, false) := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, counterexampleMeasure_singleton, smul_eq_mul]
  norm_num; ring

private lemma setIntegral_counterexampleMeasure (s : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ p in s, f p ∂counterexampleMeasure =
      (1 / 8 : ℝ) * s.indicator f (false, true) + (3 / 8 : ℝ) * s.indicator f (false, false) +
        (3 / 8 : ℝ) * s.indicator f (true, true) + (1 / 8 : ℝ) * s.indicator f (true, false) := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_counterexampleMeasure]

private lemma counterexampleMeasure_real_eq (s : Set (Bool × Bool)) :
    counterexampleMeasure.real s =
      (1 / 8 : ℝ) * s.indicator (1 : Bool × Bool → ℝ) (false, true) +
        (3 / 8 : ℝ) * s.indicator (1 : Bool × Bool → ℝ) (false, false) +
        (3 / 8 : ℝ) * s.indicator (1 : Bool × Bool → ℝ) (true, true) +
        (1 / 8 : ℝ) * s.indicator (1 : Bool × Bool → ℝ) (true, false) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_counterexampleMeasure]

/-- **Counterexample to marginal-weight 3-term CATE formula under non-RCT confounding**: there
exists a probability space $(\Omega, \mu)$ with measurable binary feature $X$, binary treatment $T$,
and bounded potential outcomes $Y_0, Y_1$ satisfying strict overlap $0 < \mathbb{P}(T = 1 \mid X =
x) < 1$ on every fiber $x \in \mathrm{Bool}$, for which replacing $\mathbb{P}(T = t \mid X = x)$ by
the marginal probability $\mathbb{P}(T = t)$ in the 3-term decomposition disagrees with
$\tau(\mathrm{false}) = \mathbb{E}[Y_1 - Y_0 \mid X = \mathrm{false}]$. -/
theorem exists_cate_marginal_decomp_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Xobs : Ω → Bool) (T : Ω → Bool) (Y : Bool → Ω → ℝ),
      Measurable Xobs ∧ Measurable T ∧ Integrable (Y false) μ ∧ Integrable (Y true) μ ∧
      (∀ x : Bool, μ {ω | Xobs ω = x} ≠ 0 ∧
        0 < (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} ∧
        (μ[|Xobs ⁻¹' {x}]).real {ω | T ω = true} < 1) ∧
      fiberCATE μ Xobs Y false ≠
        fiberUplift μ Xobs T Y false +
          μ.real {ω | T ω = true} *
            (fiberArmMean μ Xobs T (Y false) false false -
              fiberArmMean μ Xobs T (Y false) true false) +
          μ.real {ω | T ω = false} *
            (fiberArmMean μ Xobs T (Y true) false false -
              fiberArmMean μ Xobs T (Y true) true false) := by
  let Y : Bool → Bool × Bool → ℝ := fun b p ↦ if b then (if p.2 then 1 else 0) else 0
  refine ⟨Bool × Bool, inferInstance, counterexampleMeasure, inferInstance, Prod.fst, Prod.snd, Y,
    measurable_fst, measurable_snd, Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
  · intro x
    have hfx_pos : 0 < counterexampleMeasure.real {p : Bool × Bool | p.1 = x} := by
      rw [counterexampleMeasure_real_eq]
      cases x <;> simp <;> norm_num
    have hfx_ne : counterexampleMeasure {p : Bool × Bool | p.1 = x} ≠ 0 := fun h0 ↦ by
      simp [measureReal_def, h0] at hfx_pos
    have hcond : (counterexampleMeasure[|(Prod.fst : Bool × Bool → Bool) ⁻¹' {x}]).real
        {p | p.2 = true} = if x then 3 / 4 else 1 / 4 := by
      have hmPre : MeasurableSet ((Prod.fst : Bool × Bool → Bool) ⁻¹' {x}) :=
        measurable_fst (measurableSet_singleton x)
      rw [measureReal_def, cond_apply hmPre, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def]
      change (counterexampleMeasure.real {p : Bool × Bool | p.1 = x})⁻¹ *
        counterexampleMeasure.real ({p : Bool × Bool | p.1 = x} ∩ {p | p.2 = true}) = _
      rw [counterexampleMeasure_real_eq, counterexampleMeasure_real_eq]
      cases x <;> simp <;> norm_num
    refine ⟨hfx_ne, ?_, ?_⟩ <;> rw [hcond] <;> cases x <;> norm_num
  · rw [fiberCATE_def, fiberUplift_def, fiberArmMean_def, fiberArmMean_def, fiberArmMean_def,
      fiberArmMean_def, fiberArmMean_def, fiberArmMean_def, setAverage_eq, setAverage_eq,
      setAverage_eq, setAverage_eq, setAverage_eq, setAverage_eq, setAverage_eq]
    simp [setIntegral_counterexampleMeasure, counterexampleMeasure_real_eq, Y]
    norm_num

/-- **Unconfounded identification of CATE via conditional uplift ($\sigma$-algebra form)**: under
conditional unconfoundedness (`IsUnconfounded`: $(Y_0, Y_1) \perp T \mid m$) and strict overlap
(`HasStrictOverlap`: $0 < e(\omega) < 1$ a.e.), both selection-bias terms vanish and the CATE
coincides almost everywhere with the observable conditional uplift `condUplift`. -/
theorem condAvgTreatmentEffect_ae_eq_condUplift {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {T : Ω → Bool} {Y : Bool → Ω → ℝ} (hT : Measurable T) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hY₀_int : Integrable (Y false) μ)
    (hY₁_int : Integrable (Y true) μ) (hUnc : IsUnconfounded T (Y false) (Y true) m hm μ)
    (hoverlap : HasStrictOverlap T m μ) :
    condAvgTreatmentEffect Y m μ =ᵐ[μ] condUplift T Y m μ := by
  have hfact₁ := condExp_indicator_true_mul_realizedOutcome_ae_eq hm hT hY₀_meas hY₁_meas hY₁_int
    hUnc
  have hfact₀ := condExp_indicator_false_mul_realizedOutcome_ae_eq hm hT hY₀_meas hY₁_meas hY₀_int
    hUnc
  filter_upwards [condAvgTreatmentEffect_ae_eq_sub m hY₀_int hY₁_int, hfact₁, hfact₀, hoverlap]
    with ω hcate hf₁ hf₀ hov
  have he_ne : propensityScore T m μ ω ≠ 0 := hov.1.ne'
  have h1e_ne : 1 - propensityScore T m μ ω ≠ 0 := (sub_pos.mpr hov.2).ne'
  simp only [Pi.sub_apply] at hcate
  rw [hcate, condUplift_apply, hf₁, hf₀, mul_div_cancel_left₀ _ he_ne,
    mul_div_cancel_left₀ _ h1e_ne]

/-- **Fiber-level unconfounded identification**: on a positive-measure fiber $\{X = x\}$ of a
measurable covariate $X$ in a standard Borel probability space, conditional unconfoundedness given
$\sigma(X)$ and positive conditional arm probabilities $\mathbb{P}(T = 1 \mid X = x) > 0$,
$\mathbb{P}(T = 0 \mid X = x) > 0$ imply $\tau(x) = u(x)$ (`fiberCATE μ Xobs Y x = fiberUplift μ
Xobs T Y x`). -/
theorem fiberCATE_eq_fiberUplift_of_isUnconfounded {Ω X : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xobs : Ω → X} {T : Ω → Bool} {Y : Bool → Ω → ℝ} {x : X}
    (hX : Measurable Xobs) (hT : Measurable T) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hY₀_int : Integrable (Y false) μ)
    (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsUnconfounded T (Y false) (Y true) (MeasurableSpace.comap Xobs inferInstance)
      hX.comap_le μ)
    (hF₁ : μ {ω | Xobs ω = x ∧ T ω = true} ≠ 0)
    (hF₀ : μ {ω | Xobs ω = x ∧ T ω = false} ≠ 0) :
    fiberCATE μ Xobs Y x = fiberUplift μ Xobs T Y x := by
  let Fx : Set Ω := {ω | Xobs ω = x}
  have hmFx_mX : MeasurableSet[MeasurableSpace.comap Xobs inferInstance] Fx :=
    ⟨{x}, measurableSet_singleton x, rfl⟩
  have hmFx : MeasurableSet Fx := hX (measurableSet_singleton x)
  have hsub : {ω | Xobs ω = x ∧ T ω = true} ⊆ Fx := fun _ h ↦ h.1
  have hx_ne : μ Fx ≠ 0 := (measure_pos_of_superset hsub hF₁).ne'
  have hconst_mX (g : Ω → ℝ)
      (hg : Measurable[MeasurableSpace.comap Xobs inferInstance] g) (ω₁ ω₂ : Ω)
      (h₁ : ω₁ ∈ Fx) (h₂ : ω₂ ∈ Fx) : g ω₁ = g ω₂ := by
    by_contra hne
    rcases hg (measurableSet_singleton (g ω₁)) with ⟨U, _, hU⟩
    have hω₁ : Xobs ω₁ ∈ U := by change ω₁ ∈ Xobs ⁻¹' U; rw [hU]; exact rfl
    have hω₂ : ω₂ ∈ Xobs ⁻¹' U := by
      change Xobs ω₂ ∈ U; rw [h₂.trans h₁.symm]; exact hω₁
    rw [hU] at hω₂
    exact hne (Set.mem_singleton_iff.mp hω₂).symm
  obtain ⟨ω₀, hω₀⟩ : Fx.Nonempty := nonempty_of_measure_ne_zero hx_ne
  let e₀ : ℝ := propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω₀
  let μ₁ : ℝ := (μ[Y true | MeasurableSpace.comap Xobs inferInstance]) ω₀
  let μ₀ : ℝ := (μ[Y false | MeasurableSpace.comap Xobs inferInstance]) ω₀
  have he_on : ∀ ω ∈ Fx,
      propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω = e₀ := fun ω hω ↦
    hconst_mX _ (measurable_propensityScore T _ μ) ω ω₀ hω hω₀
  have hμ₁_on : ∀ ω ∈ Fx,
      (μ[Y true | MeasurableSpace.comap Xobs inferInstance]) ω = μ₁ := fun ω hω ↦
    hconst_mX _ stronglyMeasurable_condExp.measurable ω ω₀ hω hω₀
  have hμ₀_on : ∀ ω ∈ Fx,
      (μ[Y false | MeasurableSpace.comap Xobs inferInstance]) ω = μ₀ := fun ω hω ↦
    hconst_mX _ stronglyMeasurable_condExp.measurable ω ω₀ hω hω₀
  have he_val : μ.real Fx * e₀ = μ.real {ω | Xobs ω = x ∧ T ω = true} := by
    have hmT₁ : MeasurableSet {ω | T ω = true} := hT (measurableSet_singleton true)
    have hint : Integrable ({ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator hmT₁
    have he_int : ∫ ω in Fx,
        propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω ∂μ =
          μ.real {ω | Xobs ω = x ∧ T ω = true} := by
      rw [propensityScore_def, setIntegral_condExp hX.comap_le hint hmFx_mX,
        setIntegral_indicator hmT₁, setIntegral_const, smul_eq_mul, mul_one]
      congr 1
    rw [← he_int, setIntegral_congr_fun hmFx he_on, setIntegral_const, smul_eq_mul]
  have h1e_val : μ.real Fx * (1 - e₀) = μ.real {ω | Xobs ω = x ∧ T ω = false} := by
    have hmT₀ : MeasurableSet {ω | T ω = false} := hT (measurableSet_singleton false)
    have hint : Integrable ({ω | T ω = false}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator hmT₀
    have h1e_ae := (condExp_indicator_false_ae_eq_one_sub_propensityScore (μ := μ)
      hX.comap_le hT).symm
    have h1e_int : ∫ ω in Fx,
        (1 - propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω) ∂μ =
          μ.real {ω | Xobs ω = x ∧ T ω = false} := by
      rw [setIntegral_congr_ae hmFx (h1e_ae.mono fun _ h _ ↦ h),
        setIntegral_condExp hX.comap_le hint hmFx_mX,
        setIntegral_indicator hmT₀, setIntegral_const, smul_eq_mul, mul_one]
      congr 1
    rw [← h1e_int, setIntegral_congr_fun hmFx (fun ω hω ↦ by rw [he_on ω hω]),
      setIntegral_const, smul_eq_mul]
  have hF₁_real : μ.real {ω | Xobs ω = x ∧ T ω = true} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hF₁ (measure_ne_top μ _)).ne'
  have hF₀_real : μ.real {ω | Xobs ω = x ∧ T ω = false} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hF₀ (measure_ne_top μ _)).ne'
  have hFx_real : μ.real Fx ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hx_ne (measure_ne_top μ _)).ne'
  have harm (b : Bool) (w mval : ℝ)
      (hw : μ.real Fx * w = μ.real {ω | Xobs ω = x ∧ T ω = b})
      (hF_real : μ.real {ω | Xobs ω = x ∧ T ω = b} ≠ 0)
      (hfact : μ[fun ω ↦ {z | T z = b}.indicator (fun _ ↦ (1 : ℝ)) ω *
        realizedOutcome T Y ω | MeasurableSpace.comap Xobs inferInstance] =ᵐ[μ]
        fun ω ↦ (if b then propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω
          else 1 - propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω) *
          (μ[Y b | MeasurableSpace.comap Xobs inferInstance]) ω)
      (hm_on : ∀ ω ∈ Fx, (μ[Y b | MeasurableSpace.comap Xobs inferInstance]) ω = mval)
      (hw_on : ∀ ω ∈ Fx,
        (if b then propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω
          else 1 - propensityScore T (MeasurableSpace.comap Xobs inferInstance) μ ω) = w) :
      fiberArmMean μ Xobs T (realizedOutcome T Y) b x = mval := by
    have hmTb : MeasurableSet {ω | T ω = b} := hT (measurableSet_singleton b)
    have hint_num : Integrable
        (fun ω ↦ {z | T z = b}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω) μ := by
      refine (hY₀_int.realizedOutcome hT hY₁_int).bdd_mul (c := 1)
        ((measurable_const.indicator hmTb).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
    have hint_lhs :
        ∫ ω in {ω | Xobs ω = x ∧ T ω = b}, realizedOutcome T Y ω ∂μ =
          μ.real Fx * (w * mval) := by
      have heq_set : Fx ∩ {ω | T ω = b} = {ω | Xobs ω = x ∧ T ω = b} := rfl
      have hind_mul :
          Set.indicator {ω | T ω = b} (realizedOutcome T Y) =
            fun ω ↦ {z | T z = b}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω := by
        ext ω; by_cases h : T ω = b <;> simp [h]
      rw [← heq_set, ← setIntegral_indicator hmTb, hind_mul,
        ← setIntegral_condExp hX.comap_le hint_num hmFx_mX,
        setIntegral_congr_ae hmFx (hfact.mono fun ω hω _ ↦ hω),
        setIntegral_congr_fun hmFx (fun ω hω ↦ by rw [hw_on ω hω, hm_on ω hω]),
        setIntegral_const, smul_eq_mul]
    rw [fiberArmMean_def, setAverage_eq, smul_eq_mul, hint_lhs, ← mul_assoc (μ.real Fx), hw,
      inv_mul_cancel_left₀ hF_real]
  have hfact₁ := condExp_indicator_true_mul_realizedOutcome_ae_eq hX.comap_le hT hY₀_meas
    hY₁_meas hY₁_int hUnc
  have hfact₀ := condExp_indicator_false_mul_realizedOutcome_ae_eq hX.comap_le hT hY₀_meas
    hY₁_meas hY₀_int hUnc
  have harm₁ := harm true e₀ μ₁ he_val hF₁_real (by simpa using hfact₁) hμ₁_on
    (fun ω hω ↦ by simp [he_on ω hω])
  have harm₀ := harm false (1 - e₀) μ₀ h1e_val hF₀_real (by simpa using hfact₀) hμ₀_on
    (fun ω hω ↦ by simp [he_on ω hω])
  have hcate : fiberCATE μ Xobs Y x = μ₁ - μ₀ := by
    have hY1_int_Fx : ∫ ω in Fx, Y true ω ∂μ = μ.real Fx * μ₁ := by
      rw [← setIntegral_condExp hX.comap_le hY₁_int hmFx_mX,
        setIntegral_congr_fun hmFx hμ₁_on, setIntegral_const, smul_eq_mul]
    have hY0_int_Fx : ∫ ω in Fx, Y false ω ∂μ = μ.real Fx * μ₀ := by
      rw [← setIntegral_condExp hX.comap_le hY₀_int hmFx_mX,
        setIntegral_congr_fun hmFx hμ₀_on, setIntegral_const, smul_eq_mul]
    rw [fiberCATE_def, setAverage_fun_sub hY₁_int.integrableOn hY₀_int.integrableOn,
      setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hY1_int_Fx, hY0_int_Fx,
      inv_mul_cancel_left₀ hFx_real, inv_mul_cancel_left₀ hFx_real]
  rw [hcate, fiberUplift_def, harm₁, harm₀]

end UpliftAndDecomposition

/-! ### 5. PEHE, Score-Sorting Permutations, and Standard IPS Uplift Estimator -/

section MetricsAndStandardIPS

/-- **Precision in Estimation of Heterogeneous Effects (PEHE)**: empirical mean squared error
$\frac{1}{N} \sum_{i=1}^N (\widehat{\tau}(x_i) - \tau(x_i))^2$ between an estimated CATE model
$\widehat{\tau}$ and the ground-truth CATE $\tau$ across features $x : \mathrm{Fin}\,N \to
\mathcal{X}$. -/
noncomputable def pehe {X : Type*} (N : ℕ) (x : Fin N → X) (τHat τ : X → ℝ) : ℝ :=
  (∑ i : Fin N, (τHat (x i) - τ (x i)) ^ 2) / (N : ℝ)

/-- Definitional equality for `pehe`. -/
theorem pehe_def {X : Type*} (N : ℕ) (x : Fin N → X) (τHat τ : X → ℝ) :
    pehe N x τHat τ = (∑ i : Fin N, (τHat (x i) - τ (x i)) ^ 2) / (N : ℝ) := rfl

/-- `pehe` is always nonnegative. -/
theorem pehe_nonneg {X : Type*} (N : ℕ) (x : Fin N → X) (τHat τ : X → ℝ) :
    0 ≤ pehe N x τHat τ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- For a nonempty sample ($0 < N$), `pehe N x τHat τ = 0` if and only if $\widehat{\tau}(x_i) =
\tau(x_i)$ at every sampled point $i \in \mathrm{Fin}\,N$. -/
theorem pehe_eq_zero_iff {X : Type*} {N : ℕ} (hN : 0 < N) (x : Fin N → X) (τHat τ : X → ℝ) :
    pehe N x τHat τ = 0 ↔ ∀ i : Fin N, τHat (x i) = τ (x i) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [pehe_def, div_eq_zero_iff, or_iff_left hN_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- **Decreasing-score permutation**: a permutation $\phi \in \mathfrak{S}_N$ sorting the sample
features $x : \mathrm{Fin}\,N \to \mathcal{X}$ in non-increasing order of predicted uplift score
$\widehat{u}(x_{\phi(i)})$. -/
def IsDecreasingScorePerm {X : Type*} {N : ℕ} (uHat : X → ℝ) (x : Fin N → X)
    (ϕ : Equiv.Perm (Fin N)) : Prop :=
  ∀ ⦃i j : Fin N⦄, i < j → uHat (x (ϕ i)) ≥ uHat (x (ϕ j))

/-- Definitional equality for `IsDecreasingScorePerm`. -/
theorem isDecreasingScorePerm_def {X : Type*} {N : ℕ} (uHat : X → ℝ) (x : Fin N → X)
    (ϕ : Equiv.Perm (Fin N)) :
    IsDecreasingScorePerm uHat x ϕ =
      (∀ ⦃i j : Fin N⦄, i < j → uHat (x (ϕ i)) ≥ uHat (x (ϕ j))) := rfl

/-- Unfolding equivalence for `IsDecreasingScorePerm`. -/
@[simp, grind =] theorem isDecreasingScorePerm_iff {X : Type*} {N : ℕ} {uHat : X → ℝ}
    {x : Fin N → X} {ϕ : Equiv.Perm (Fin N)} :
    IsDecreasingScorePerm uHat x ϕ ↔
      ∀ ⦃i j : Fin N⦄, i < j → uHat (x (ϕ i)) ≥ uHat (x (ϕ j)) := Iff.rfl

/-- Equivalent `Antitone` characterization of `IsDecreasingScorePerm`. -/
theorem isDecreasingScorePerm_iff_antitone {X : Type*} {N : ℕ} {uHat : X → ℝ}
    {x : Fin N → X} {ϕ : Equiv.Perm (Fin N)} :
    IsDecreasingScorePerm uHat x ϕ ↔ Antitone fun i : Fin N ↦ uHat (x (ϕ i)) := by
  rw [isDecreasingScorePerm_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h hij.le⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact h hlt

/-- **Existence of a decreasing-score permutation**: every uplift model $\widehat{u} : \mathcal{X}
\to \mathbb{R}$ and feature tuple $x : \mathrm{Fin}\,N \to \mathcal{X}$ admits a sorting permutation
$\phi \in \mathfrak{S}_N$ satisfying `IsDecreasingScorePerm uHat x ϕ`. -/
theorem exists_isDecreasingScorePerm {X : Type*} {N : ℕ} (uHat : X → ℝ) (x : Fin N → X) :
    ∃ ϕ : Equiv.Perm (Fin N), IsDecreasingScorePerm uHat x ϕ := by
  let s : Fin N → ℝ := fun i ↦ -uHat (x i)
  refine ⟨Tuple.sort s, fun i j hij ↦ ?_⟩
  have hmono : s (Tuple.sort s i) ≤ s (Tuple.sort s j) := Tuple.monotone_sort s hij.le
  simp only [s, neg_le_neg_iff] at hmono
  exact hmono

/-- **Standard IPS joint Uplift curve** targeting a balanced $50\%$ RCT policy from logged
propensities $q_i = \pi_0(t_i \mid x_i)$:
$$\widehat{V}_{\mathrm{IPS}}(k) = \frac{1}{N} \sum_{i < k}
  \frac{1 / 2}{q_{\phi(i)}}
  \bigl(\mathbf{1}_{\{t_{\phi(i)}=1 \wedge y_{\phi(i)}=1\}} -
        \mathbf{1}_{\{t_{\phi(i)}=0 \wedge y_{\phi(i)}=1\}}\bigr).$$ -/
noncomputable def upliftCurveStandardIPS {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    (1 / (2 * D.q (ϕ i))) *
      ((if D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0) -
        (if ¬ D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0))) / (N : ℝ)

/-- Definitional equality for `upliftCurveStandardIPS`. -/
theorem upliftCurveStandardIPS_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    upliftCurveStandardIPS D ϕ k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        (1 / (2 * D.q (ϕ i))) *
          ((if D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0) -
            (if ¬ D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0))) / (N : ℝ) := rfl

/-- **Unbiasedness of the $1 / (2 q_i)$ standard IPS summand**: for a unit with binary potential
outcomes $Y_b = \mathbf{1}_{E_b}$ and logging propensity $q(\omega) = e(\omega)$ when $T(\omega) =
\mathrm{true}$ and $q(\omega) = 1 - e(\omega)$ when $T(\omega) = \mathrm{false}$ under
unconfoundedness and strict overlap ($\delta \le e \le 1 - \delta$, $\delta > 0$), the conditional
expectation of the $1 / (2 q)$ IPS contrast equals $\frac{1}{2} \mathbb{E}[Y_1 - Y_0 \mid m]$
almost everywhere (matching the $50\%$ gold-standard RCT signed-outcome expectation), and its
marginal expectation equals $\frac{1}{2} \tau_{\mathrm{ATE}}$. -/
theorem condExp_standardIPSTerm_ae_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {T : Ω → Bool} {E : Bool → Set Ω} {δ : ℝ} (hT : Measurable T)
    (hE₀ : MeasurableSet (E false)) (hE₁ : MeasurableSet (E true))
    (hUnc : IsUnconfounded T ((E false).indicator (fun _ ↦ (1 : ℝ)))
      ((E true).indicator (fun _ ↦ (1 : ℝ))) m hm μ)
    (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore T m μ ω ∧ propensityScore T m μ ω ≤ 1 - δ) :
    let Y : Bool → Ω → ℝ := fun b ↦ (E b).indicator (fun _ ↦ (1 : ℝ))
    let q : Ω → ℝ := fun ω ↦
      if T ω then propensityScore T m μ ω else 1 - propensityScore T m μ ω
    let ipsTerm : Ω → ℝ := fun ω ↦
      (1 / (2 * q ω)) *
        (({z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω) -
          ({z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω))
    μ[ipsTerm | m] =ᵐ[μ] (1 / 2 : ℝ) • condAvgTreatmentEffect Y m μ := by
  intro Y q ipsTerm
  have hY₀_meas : Measurable (Y false) := measurable_const.indicator hE₀
  have hY₁_meas : Measurable (Y true) := measurable_const.indicator hE₁
  have hY₀_int : Integrable (Y false) μ := (integrable_const 1).indicator hE₀
  have hY₁_int : Integrable (Y true) μ := (integrable_const 1).indicator hE₁
  have hips_eq : ipsTerm =
      (1 / 2 : ℝ) •
        horvitzThompsonContrast T (realizedOutcome T Y) (propensityScore T m μ) := by
    ext ω
    simp only [ipsTerm, q, Pi.smul_apply, smul_eq_mul, horvitzThompsonContrast_apply]
    cases h : T ω <;> simp [h] <;> ring
  have hht_int := integrable_horvitzThompsonContrast hm hT hY₀_int hY₁_int hδ_pos hoverlap
  rw [hips_eq]
  exact (condExp_smul (1 / 2 : ℝ) _ m).trans
    ((condExp_horvitzThompsonContrast_ae_eq hm hT hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc
      hδ_pos hoverlap).mono fun ω hω ↦ by simp [hω])

/-- Marginal unbiasedness of the $1 / (2 q_i)$ standard IPS contrast against $\frac{1}{2}
\tau_{\mathrm{ATE}}$. -/
theorem integral_standardIPSTerm_eq_target {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {T : Ω → Bool} {E : Bool → Set Ω} {δ : ℝ} (hT : Measurable T)
    (hE₀ : MeasurableSet (E false)) (hE₁ : MeasurableSet (E true))
    (hUnc : IsUnconfounded T ((E false).indicator (fun _ ↦ (1 : ℝ)))
      ((E true).indicator (fun _ ↦ (1 : ℝ))) m hm μ)
    (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore T m μ ω ∧ propensityScore T m μ ω ≤ 1 - δ) :
    let Y : Bool → Ω → ℝ := fun b ↦ (E b).indicator (fun _ ↦ (1 : ℝ))
    let q : Ω → ℝ := fun ω ↦
      if T ω then propensityScore T m μ ω else 1 - propensityScore T m μ ω
    ∫ ω, (1 / (2 * q ω)) *
        (({z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω) -
          ({z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω)) ∂μ =
      (1 / 2 : ℝ) * avgTreatmentEffect Y μ := by
  intro Y q
  have hY₀_meas : Measurable (Y false) := measurable_const.indicator hE₀
  have hY₁_meas : Measurable (Y true) := measurable_const.indicator hE₁
  have hY₀_int : Integrable (Y false) μ := (integrable_const 1).indicator hE₀
  have hY₁_int : Integrable (Y true) μ := (integrable_const 1).indicator hE₁
  have hrew : (fun ω ↦ (1 / (2 * q ω)) *
      (({z | T z = true}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω) -
        ({z | T z = false}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome T Y ω))) =
      fun ω ↦ (1 / 2 : ℝ) *
        horvitzThompsonContrast T (realizedOutcome T Y) (propensityScore T m μ) ω := by
    ext ω
    simp only [q, horvitzThompsonContrast_apply]
    cases h : T ω <;> simp [h] <;> ring
  rw [hrew, integral_const_mul,
    integral_horvitzThompsonContrast hm hT hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hδ_pos hoverlap]

end MetricsAndStandardIPS

end

end Papers.arxiv_2107_00537
