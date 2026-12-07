module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08478.GraphLaw
public import Papers.arxiv_2105_08478.ParamSpace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Priors, Predictives, Posterior Mass, Measure, and Markov Kernel

Formalizes prior probability mass functions and prior measures $\Pi_n$ on `ParamSpace n`, prior
predictive $P_n^\Pi$ and local prior predictive $P_n^{\Pi \mid B}$ laws on `SimpleGraph (Fin n)`,
posterior probability mass $\Pi_n(S \mid G)$, posterior measure $\Pi_n(\cdot \mid G)$, and the
Markov posterior kernel `posteriorKernel` under standard Lean axioms.

## Main declarations

- **Priors and prior measures**: `IsPrior`, `IsPosPrior`, and `priorMeasure` (with singleton, set,
  and `Finset` evaluations and discrete Bochner integration).
- **Predictive distributions**: `priorPredictive` and `localPriorPredictive` (probability-measure
  instances, real set evaluations, singleton conditioning, and discrete Bochner expectations).
- **Posterior mass, measure, and kernel**: `posteriorMass` (including two-vertex `n = 2` formulas
  `posteriorMass_two_singleton_eq`, `posteriorMass_two_bot_eq`, and `posteriorMass_two_add`),
  `posteriorMeasure`, `posteriorKernel`, `isMarkovKernel_posteriorKernel`, and posterior-expectation
  complement and stratum lower-bound lemmas.

## Source correspondence

* `withmorepriors.tex`, Section 2 (Assumption 2.3, `withmorepriors.tex:551-582`)
  and Appendix A.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2105_08478

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

/-! ### Prior Probability Mass Functions and Prior Measure -/

/-- Probability mass function on `ParamSpace n`: nonnegative and summing to `1`. -/
def IsPrior {n : ℕ} (π : ParamSpace n → ℝ) : Prop :=
  (∀ θ, 0 ≤ π θ) ∧ ∑ θ : ParamSpace n, π θ = 1

/-- Unfolding characterization of `IsPrior`. -/
theorem isPrior_def {n : ℕ} (π : ParamSpace n → ℝ) :
    IsPrior π ↔ (∀ θ, 0 ≤ π θ) ∧ ∑ θ : ParamSpace n, π θ = 1 := Iff.rfl

/-- Implicit-argument characterization of `IsPrior`. -/
theorem isPrior_iff {n : ℕ} {π : ParamSpace n → ℝ} :
    IsPrior π ↔ (∀ θ, 0 ≤ π θ) ∧ ∑ θ : ParamSpace n, π θ = 1 := Iff.rfl

/-- Every prior mass function takes nonnegative values. -/
theorem IsPrior.nonneg {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π) (θ : ParamSpace n) :
    0 ≤ π θ := hπ.1 θ

/-- Total mass of a prior mass function over `ParamSpace n` equals `1`. -/
theorem IsPrior.sum_eq_one {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π) :
    ∑ θ : ParamSpace n, π θ = 1 := hπ.2

/-- Every individual prior weight is at most `1`. -/
theorem IsPrior.le_one {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π) (θ : ParamSpace n) :
    π θ ≤ 1 :=
  (Finset.single_le_sum (fun η _ ↦ hπ.nonneg η) (Finset.mem_univ θ)).trans_eq hπ.sum_eq_one

/-- Prior mass of any finite subset `B ⊆ ParamSpace n` is at most `1`. -/
theorem IsPrior.sum_le_one {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (B : Finset (ParamSpace n)) : ∑ θ ∈ B, π θ ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun θ ↦ hπ.nonneg θ).trans_eq hπ.sum_eq_one

/-- Strictly positive prior probability mass function: `0 < π θ` for every `θ` and
`∑ θ, π θ = 1`. -/
def IsPosPrior {n : ℕ} (π : ParamSpace n → ℝ) : Prop :=
  (∀ θ, 0 < π θ) ∧ ∑ θ : ParamSpace n, π θ = 1

/-- Unfolding characterization of `IsPosPrior`. -/
theorem isPosPrior_def {n : ℕ} (π : ParamSpace n → ℝ) :
    IsPosPrior π ↔ (∀ θ, 0 < π θ) ∧ ∑ θ : ParamSpace n, π θ = 1 := Iff.rfl

/-- Implicit-argument characterization of `IsPosPrior`. -/
theorem isPosPrior_iff {n : ℕ} {π : ParamSpace n → ℝ} :
    IsPosPrior π ↔ (∀ θ, 0 < π θ) ∧ ∑ θ : ParamSpace n, π θ = 1 := Iff.rfl

/-- Every parameter has strictly positive mass under `IsPosPrior`. -/
theorem IsPosPrior.pos {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPosPrior π) (θ : ParamSpace n) :
    0 < π θ := hπ.1 θ

/-- Every parameter has nonzero mass under `IsPosPrior`. -/
theorem IsPosPrior.ne_zero {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPosPrior π)
    (θ : ParamSpace n) : π θ ≠ 0 := (hπ.pos θ).ne'

/-- Total mass of a strictly positive prior over `ParamSpace n` equals `1`. -/
theorem IsPosPrior.sum_eq_one {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPosPrior π) :
    ∑ θ : ParamSpace n, π θ = 1 := hπ.2

/-- Every strictly positive prior is a valid prior probability mass function. -/
theorem IsPosPrior.isPrior {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPosPrior π) : IsPrior π :=
  ⟨fun θ ↦ (hπ.pos θ).le, hπ.sum_eq_one⟩

/-- Any nonempty subset `B` has strictly positive prior mass under `IsPosPrior`. -/
theorem IsPosPrior.sum_pos_of_nonempty {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPosPrior π)
    {B : Finset (ParamSpace n)} (hB : B.Nonempty) : 0 < ∑ θ ∈ B, π θ :=
  Finset.sum_pos (fun θ _ ↦ hπ.pos θ) hB

/-- Prior probability measure $\Pi_n$ on `ParamSpace n` induced by a mass function `π`. -/
noncomputable def priorMeasure {n : ℕ} (π : ParamSpace n → ℝ) : Measure (ParamSpace n) :=
  Measure.sum (fun θ : ParamSpace n ↦ ENNReal.ofReal (π θ) • Measure.dirac θ)

/-- Unfolding equation for `priorMeasure`. -/
theorem priorMeasure_def {n : ℕ} (π : ParamSpace n → ℝ) :
    priorMeasure π =
      Measure.sum (fun θ : ParamSpace n ↦ ENNReal.ofReal (π θ) • Measure.dirac θ) := by rfl

/-- When `π` satisfies `IsPrior`, `priorMeasure π` is a probability measure on `ParamSpace n`. -/
theorem isProbabilityMeasure_priorMeasure {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π) :
    IsProbabilityMeasure (priorMeasure π) := by
  rw [priorMeasure_def]
  exact HasSum.isProbabilityMeasure_sum_dirac hπ.nonneg
    (by simpa [hπ.sum_eq_one] using hasSum_fintype π)

/-- Singleton evaluation of `priorMeasure` in `ℝ≥0∞`. -/
theorem priorMeasure_singleton {n : ℕ} (π : ParamSpace n → ℝ) (θ : ParamSpace n) :
    priorMeasure π {θ} = ENNReal.ofReal (π θ) := by
  rw [priorMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real-valued singleton evaluation of `priorMeasure` under `IsPrior`. -/
theorem priorMeasure_real_singleton {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (θ : ParamSpace n) : (priorMeasure π).real {θ} = π θ := by
  rw [Measure.real, priorMeasure_singleton, ENNReal.toReal_ofReal (hπ.nonneg θ)]

/-- Real-valued evaluation of `priorMeasure` on an arbitrary subset `S ⊆ ParamSpace n`. -/
theorem priorMeasure_real_apply {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (S : Set (ParamSpace n)) :
    (priorMeasure π).real S = ∑ θ : ParamSpace n, S.indicator π θ := by
  classical
  have := isProbabilityMeasure_priorMeasure hπ
  have hS : (S.toFinite.toFinset : Set (ParamSpace n)) = S := Set.Finite.coe_toFinset S.toFinite
  have hsum : (priorMeasure π).real S = ∑ θ ∈ S.toFinite.toFinset, (priorMeasure π).real {θ} := by
    conv_lhs => rw [← hS]
    exact (sum_measureReal_singleton S.toFinite.toFinset).symm
  rw [hsum]; simp_rw [priorMeasure_real_singleton hπ]
  have hfilt : S.toFinite.toFinset = Finset.univ.filter (· ∈ S) := by ext θ; simp
  rw [hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun θ _ ↦ by by_cases hθ : θ ∈ S <;> simp [hθ]

/-- Real-valued evaluation of `priorMeasure` on a `Finset` of parameters. -/
theorem priorMeasure_real_apply_finset {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) :
    (priorMeasure π).real (S : Set (ParamSpace n)) = ∑ θ ∈ S, π θ := by
  have := isProbabilityMeasure_priorMeasure hπ
  rw [← sum_measureReal_singleton S]
  exact Finset.sum_congr rfl fun θ _ ↦ priorMeasure_real_singleton hπ θ

/-- Discrete Bochner expectation formula with respect to `priorMeasure π`. -/
theorem integral_priorMeasure {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (f : ParamSpace n → ℝ) : ∫ θ, f θ ∂(priorMeasure π) = ∑ θ : ParamSpace n, π θ * f θ := by
  have := isProbabilityMeasure_priorMeasure hπ
  rw [integral_fintype (integrable_of_finite (priorMeasure π) f)]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [smul_eq_mul, priorMeasure_real_singleton hπ θ]

/-! ### Prior Predictive and Local Prior Predictive Laws -/

/-- Prior predictive distribution $P_n^\Pi(A) = \sum_{\theta \in \Theta_n} \pi(\theta) P_\theta(A)$
on `SimpleGraph (Fin n)`. -/
noncomputable def priorPredictive {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  Measure.sum (fun θ : ParamSpace n ↦ ENNReal.ofReal (π θ) • graphMeasure p q θ.1)

/-- Unfolding equation for `priorPredictive`. -/
theorem priorPredictive_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) :
    priorPredictive p q π =
      Measure.sum (fun θ : ParamSpace n ↦ ENNReal.ofReal (π θ) • graphMeasure p q θ.1) := by rfl

/-- When `p, q ∈ [0, 1]` and `π` is a prior, `priorPredictive p q π` is a probability measure. -/
theorem isProbabilityMeasure_priorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π) :
    IsProbabilityMeasure (priorPredictive p q π) := by
  refine ⟨?_⟩
  rw [priorPredictive_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ θ : ParamSpace n,
      (ENNReal.ofReal (π θ) • graphMeasure p q θ.1) Set.univ = ENNReal.ofReal (π θ) := fun θ ↦ by
    have hprob := isProbabilityMeasure_graphMeasure hp hq θ.1; simp [hprob.measure_univ]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ hπ.nonneg θ), hπ.sum_eq_one, ENNReal.ofReal_one]

/-- Real-valued event probability under `priorPredictive p q π`. -/
theorem priorPredictive_real_apply {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (A : Set (SimpleGraph (Fin n))) :
    (priorPredictive p q π).real A = ∑ θ : ParamSpace n, π θ * (graphMeasure p q θ.1).real A := by
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  rw [Measure.real, priorPredictive_def, Measure.sum_apply _ hA, tsum_fintype]
  have hfin : ∀ θ ∈ (Finset.univ : Finset (ParamSpace n)),
      (ENNReal.ofReal (π θ) • graphMeasure p q θ.1) A ≠ ⊤ := fun θ _ ↦ by
    have := isProbabilityMeasure_graphMeasure hp hq θ.1
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun θ _ ↦ by simp [Measure.real, ENNReal.toReal_ofReal (hπ.nonneg θ)]

/-- Real-valued singleton graph probability under `priorPredictive p q π`. -/
theorem priorPredictive_real_singleton {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) :
    (priorPredictive p q π).real {G} = ∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G := by
  rw [priorPredictive_real_apply hp hq hπ {G}]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [graphMeasure_real_singleton hp hq θ.1 G]

/-- Discrete Bochner expectation formula under `priorPredictive p q π`. -/
theorem integral_priorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(priorPredictive p q π) =
      ∑ θ : ParamSpace n, π θ * ∫ G, f G ∂(graphMeasure p q θ.1) := by
  have := isProbabilityMeasure_priorPredictive hp hq hπ
  rw [integral_fintype (integrable_of_finite (priorPredictive p q π) f)]
  simp_rw [smul_eq_mul, priorPredictive_real_singleton hp hq hπ, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [← Finset.mul_sum, integral_graphMeasure hp hq θ.1 f]

/-- Local prior predictive distribution
$P_n^{\Pi \mid B}(A) = \frac{1}{\Pi_n(B)} \sum_{\theta \in B} \pi(\theta) P_\theta(A)$
conditioned on `B : Finset (ParamSpace n)`. -/
noncomputable def localPriorPredictive {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (B : Finset (ParamSpace n)) : Measure (SimpleGraph (Fin n)) :=
  ENNReal.ofReal (1 / ∑ θ ∈ B, π θ) •
    Measure.sum (fun θ : B ↦ ENNReal.ofReal (π θ.1) • graphMeasure p q θ.1.1)

/-- Unfolding equation for `localPriorPredictive`. -/
theorem localPriorPredictive_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (B : Finset (ParamSpace n)) :
    localPriorPredictive p q π B =
      ENNReal.ofReal (1 / ∑ θ ∈ B, π θ) •
        Measure.sum (fun θ : B ↦ ENNReal.ofReal (π θ.1) • graphMeasure p q θ.1.1) := by rfl

/-- When `p, q ∈ [0, 1]`, `π` is a prior, and `0 < ∑ θ ∈ B, π θ`, `localPriorPredictive p q π B`
is a probability measure. -/
theorem isProbabilityMeasure_localPriorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {B : Finset (ParamSpace n)} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hπ : IsPrior π) (hB : 0 < ∑ θ ∈ B, π θ) :
    IsProbabilityMeasure (localPriorPredictive p q π B) := by
  refine ⟨?_⟩
  rw [localPriorPredictive_def, smul_apply, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype, smul_eq_mul]
  have hterm : ∀ θ : B,
      (ENNReal.ofReal (π θ.1) • graphMeasure p q θ.1.1) Set.univ = ENNReal.ofReal (π θ.1) :=
    fun θ ↦ by
      have hprob := isProbabilityMeasure_graphMeasure hp hq θ.1.1
      simp [hprob.measure_univ]
  simp_rw [hterm, Finset.univ_eq_attach, Finset.sum_attach B (fun θ ↦ ENNReal.ofReal (π θ))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ hπ.nonneg θ),
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hB.ne', ENNReal.ofReal_one]

/-- Real-valued event probability under `localPriorPredictive p q π B`. -/
theorem localPriorPredictive_real_apply {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {B : Finset (ParamSpace n)} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hπ : IsPrior π) (A : Set (SimpleGraph (Fin n))) :
    (localPriorPredictive p q π B).real A =
      (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ * (graphMeasure p q θ.1).real A := by
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  have hsum_nonneg : 0 ≤ ∑ θ ∈ B, π θ := Finset.sum_nonneg fun θ _ ↦ hπ.nonneg θ
  rw [Measure.real, localPriorPredictive_def, smul_apply, Measure.sum_apply _ hA,
    tsum_fintype, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hfin : ∀ θ ∈ (Finset.univ : Finset B),
      (ENNReal.ofReal (π θ.1) • graphMeasure p q θ.1.1) A ≠ ⊤ := fun θ _ ↦ by
    have := isProbabilityMeasure_graphMeasure hp hq θ.1.1
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  congr 1
  simp_rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ.nonneg _),
    ← measureReal_def]
  rw [Finset.univ_eq_attach, Finset.sum_attach B (fun θ ↦ π θ * (graphMeasure p q θ.1).real A)]

/-- Discrete Bochner expectation formula under `localPriorPredictive p q π B`. -/
theorem integral_localPriorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {B : Finset (ParamSpace n)} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hπ : IsPrior π) (hB : 0 < ∑ θ ∈ B, π θ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(localPriorPredictive p q π B) =
      (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ * ∫ G, f G ∂(graphMeasure p q θ.1) := by
  have := isProbabilityMeasure_localPriorPredictive hp hq hπ hB
  rw [integral_fintype (integrable_of_finite (localPriorPredictive p q π B) f)]
  have hterm : ∀ G : SimpleGraph (Fin n),
      (localPriorPredictive p q π B).real {G} • f G =
        ∑ θ ∈ B, (1 / ∑ η ∈ B, π η) * (π θ * (graphLikelihood p q θ.1 G * f G)) := fun G ↦ by
    rw [smul_eq_mul, localPriorPredictive_real_apply hp hq hπ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [graphMeasure_real_singleton hp hq]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, integral_graphMeasure hp hq θ.1 f]

/-- Conditioning `localPriorPredictive` on a singleton `{θ₀}` with `0 < π θ₀` recovers
`graphMeasure p q θ₀.1`. -/
theorem localPriorPredictive_singleton {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    {θ₀ : ParamSpace n} (hθ₀ : 0 < π θ₀) :
    localPriorPredictive p q π {θ₀} = graphMeasure p q θ₀.1 := by
  ext A hA
  rw [localPriorPredictive_def, Finset.sum_singleton, smul_apply, Measure.sum_apply _ hA,
    tsum_fintype, Finset.univ_eq_attach,
    Finset.sum_attach ({θ₀} : Finset (ParamSpace n))
      (fun θ ↦ (ENNReal.ofReal (π θ) • graphMeasure p q θ.1) A),
    Finset.sum_singleton, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hθ₀.ne', ENNReal.ofReal_one, one_mul]

/-! ### Posterior Mass, Posterior Measure, and Posterior Markov Kernel -/

/-- Posterior probability $\Pi_n(S \mid G) = \frac{\sum_{\theta \in S} \pi(\theta) p_\theta(G)}
{\sum_{\theta \in \Theta_n} \pi(\theta) p_\theta(G)}$. -/
noncomputable def posteriorMass {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (S : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) : ℝ :=
  (∑ θ ∈ S, π θ * graphLikelihood p q θ.1 G) /
    (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G)

/-- Unfolding equation for `posteriorMass`. -/
theorem posteriorMass_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (S : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π S G =
      (∑ θ ∈ S, π θ * graphLikelihood p q θ.1 G) /
        (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G) := by rfl

/-- For any prior `π` and `p, q ∈ (0, 1)`, the normalizing denominator of `posteriorMass` is
strictly positive at every graph `G`. -/
theorem posteriorDenominator_pos {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) :
    0 < ∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G := by
  have hex : ∃ θ₀ : ParamSpace n, 0 < π θ₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ θ : ParamSpace n, π θ = 0 :=
      Finset.sum_eq_zero fun θ _ ↦ le_antisymm (hnone θ) (hπ.nonneg θ)
    linarith [hπ.sum_eq_one]
  obtain ⟨θ₀, hθ₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hθ₀ (graphLikelihood_pos hp hq θ₀.1 G))
    (Finset.single_le_sum (fun θ _ ↦ mul_nonneg (hπ.nonneg θ)
      (graphLikelihood_nonneg (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ.1 G))
      (Finset.mem_univ θ₀))

theorem posteriorMass_nonneg {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    0 ≤ posteriorMass p q π S G :=
  div_nonneg
    (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))
    (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))

theorem posteriorMass_le_one {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π S G ≤ 1 :=
  div_le_one_of_le₀
    (Finset.sum_le_univ_sum_of_nonneg fun θ ↦
      mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))
    (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))

theorem posteriorMass_univ {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) : posteriorMass p q π Finset.univ G = 1 := by
  rw [posteriorMass_def, div_self (posteriorDenominator_pos hp hq hπ G).ne']

@[simp] theorem posteriorMass_empty {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) : posteriorMass p q π ∅ G = 0 := by simp [posteriorMass_def]

theorem posteriorMass_mono {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    {S T : Finset (ParamSpace n)} (hST : S ⊆ T) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π S G ≤ posteriorMass p q π T G :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg hST
      fun θ _ _ ↦ mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))
    (Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ.nonneg θ) (graphLikelihood_nonneg hp hq θ.1 G))

theorem posteriorMass_sdiff {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    {S T : Finset (ParamSpace n)} (hST : S ⊆ T) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π (T \ S) G = posteriorMass p q π T G - posteriorMass p q π S G := by
  rw [posteriorMass_def, posteriorMass_def, posteriorMass_def, ← sub_div]
  congr 1; exact eq_sub_of_add_eq (Finset.sum_sdiff hST)

theorem posteriorMass_add_compl {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π S G + posteriorMass p q π Sᶜ G = 1 := by
  rw [posteriorMass_def, posteriorMass_def, ← add_div,
    Finset.sum_add_sum_compl, div_self (posteriorDenominator_pos hp hq hπ G).ne']

theorem posteriorMass_biUnion {n : ℕ} {ι : Type*} (p q : ℝ) (π : ParamSpace n → ℝ)
    {I : Finset ι} {f : ι → Finset (ParamSpace n)}
    (hf : Set.PairwiseDisjoint (↑I) f) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π (I.biUnion f) G = ∑ i ∈ I, posteriorMass p q π (f i) G := by
  simp only [posteriorMass_def, Finset.sum_biUnion hf, Finset.sum_div]

theorem posteriorMass_add_of_disjoint {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    {S T : Finset (ParamSpace n)} (hST : Disjoint S T) (G : SimpleGraph (Fin n)) :
    posteriorMass p q π (S ∪ T) G = posteriorMass p q π S G + posteriorMass p q π T G := by
  simp only [posteriorMass_def, Finset.sum_union hST, add_div]

theorem posteriorMass_pos_of_nonempty {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    {S : Finset (ParamSpace n)} (hS : S.Nonempty) (G : SimpleGraph (Fin n)) :
    0 < posteriorMass p q π S G :=
  div_pos
    (Finset.sum_pos (fun θ _ ↦ mul_pos (hπ.pos θ) (graphLikelihood_pos hp hq θ.1 G)) hS)
    (posteriorDenominator_pos hp hq hπ.isPrior G)

/-- Explicit singleton `posteriorMass` formula on two-vertex graphs `SimpleGraph (Fin 2)`. -/
theorem posteriorMass_two_singleton_eq {p q : ℝ} {π : ParamSpace 2 → ℝ}
    (η : ParamSpace 2) (G : SimpleGraph (Fin 2)) [Decidable (G.Adj 0 1)] :
    posteriorMass p q π {η} G =
      (π η * (if G.Adj 0 1 then edgeProb p q η.1 0 1 else 1 - edgeProb p q η.1 0 1)) /
        (π (zeroParam 2) * (if G.Adj 0 1 then p else 1 - p) +
          π paramTwoOne * (if G.Adj 0 1 then q else 1 - q)) := by
  rw [posteriorMass_def, Finset.sum_singleton, univ_paramSpaceTwo,
    Finset.sum_pair zeroParamTwo_ne_paramTwoOne, graphLikelihood_two_eq,
    graphLikelihood_two_eq, graphLikelihood_two_eq]
  have hp0 : edgeProb p q (zeroParam 2).1 0 1 = p := by rw [edgeProb_def]; simp
  have hq1 : edgeProb p q paramTwoOne.1 0 1 = q := by
    rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp
  rw [hp0, hq1]

/-- Explicit singleton `posteriorMass` at the empty graph `⊥ : SimpleGraph (Fin 2)`. -/
theorem posteriorMass_two_bot_eq {p q : ℝ} {π : ParamSpace 2 → ℝ} (η : ParamSpace 2) :
    posteriorMass p q π {η} (⊥ : SimpleGraph (Fin 2)) =
      (π η * (1 - edgeProb p q η.1 0 1)) /
        (π (zeroParam 2) * (1 - p) + π paramTwoOne * (1 - q)) := by
  rw [posteriorMass_two_singleton_eq]; simp

/-- On `Fin 2`, singleton posterior masses at `zeroParam 2` and `paramTwoOne` sum to `1`. -/
theorem posteriorMass_two_add {p q : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin 2)) :
    posteriorMass p q π {zeroParam 2} G + posteriorMass p q π {paramTwoOne} G = 1 := by
  have hu := posteriorMass_univ hp hq hπ G
  have huniv_eq : (Finset.univ : Finset (ParamSpace 2)) = {zeroParam 2} ∪ {paramTwoOne} := by
    rw [univ_paramSpaceTwo]; ext θ; simp
  rwa [huniv_eq, posteriorMass_add_of_disjoint p q π
    (Finset.disjoint_singleton.mpr zeroParamTwo_ne_paramTwoOne)] at hu

/-- Posterior probability measure $\Pi_n(\cdot \mid G)$ on `ParamSpace n`. -/
noncomputable def posteriorMeasure {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) : Measure (ParamSpace n) :=
  Measure.sum
    (fun θ : ParamSpace n ↦ ENNReal.ofReal (posteriorMass p q π {θ} G) • Measure.dirac θ)

/-- Unfolding equation for `posteriorMeasure`. -/
theorem posteriorMeasure_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) :
    posteriorMeasure p q π G =
      Measure.sum (fun θ : ParamSpace n ↦
        ENNReal.ofReal (posteriorMass p q π {θ} G) • Measure.dirac θ) := by rfl

/-- When `p, q ∈ (0, 1)` and `π` is a prior, `posteriorMeasure p q π G` is a probability
measure on `ParamSpace n`. -/
theorem isProbabilityMeasure_posteriorMeasure {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) : IsProbabilityMeasure (posteriorMeasure p q π G) := by
  rw [posteriorMeasure_def]
  refine HasSum.isProbabilityMeasure_sum_dirac
    (fun θ ↦ posteriorMass_nonneg (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq)
      hπ {θ} G) ?_
  have hsum : ∑ θ : ParamSpace n, posteriorMass p q π {θ} G = 1 := by
    simp_rw [posteriorMass_def, Finset.sum_singleton, ← Finset.sum_div]
    exact div_self (posteriorDenominator_pos hp hq hπ G).ne'
  simpa [hsum] using hasSum_fintype (fun θ ↦ posteriorMass p q π {θ} G)

/-- Real-valued singleton evaluation of `posteriorMeasure`. -/
theorem posteriorMeasure_real_singleton {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) (θ : ParamSpace n) :
    (posteriorMeasure p q π G).real {θ} = posteriorMass p q π {θ} G := by
  rw [Measure.real, posteriorMeasure_def, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (posteriorMass_nonneg hp hq hπ {θ} G)]

/-- Real-valued evaluation of `posteriorMeasure` on a `Finset` of parameters. -/
theorem posteriorMeasure_real_apply_finset {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (G : SimpleGraph (Fin n)) (S : Finset (ParamSpace n)) :
    (posteriorMeasure p q π G).real (S : Set (ParamSpace n)) = posteriorMass p q π S G := by
  have hfin : IsFiniteMeasure (posteriorMeasure p q π G) := by
    refine ⟨?_⟩
    rw [posteriorMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun θ _ ↦ by simp [ENNReal.ofReal_lt_top]
  rw [← sum_measureReal_singleton S]
  simp_rw [posteriorMeasure_real_singleton hp hq hπ G, posteriorMass_def, Finset.sum_singleton,
    ← Finset.sum_div]

/-- Posterior kernel $G \mapsto \Pi_n(\cdot \mid G)$ from `SimpleGraph (Fin n)` to
`ParamSpace n`. -/
noncomputable def posteriorKernel {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) :
    ProbabilityTheory.Kernel (SimpleGraph (Fin n)) (ParamSpace n) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun G ↦ posteriorMeasure p q π G

/-- Unfolding equation for `posteriorKernel`. -/
theorem posteriorKernel_def {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ) :
    posteriorKernel p q π =
      ProbabilityTheory.Kernel.ofFunOfCountable fun G ↦ posteriorMeasure p q π G := by rfl

@[simp] theorem posteriorKernel_apply {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) :
    posteriorKernel p q π G = posteriorMeasure p q π G := by rfl

/-- When `p, q ∈ (0, 1)` and `π` is a prior, `posteriorKernel p q π` is a Markov kernel. -/
theorem isMarkovKernel_posteriorKernel {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) :
    ProbabilityTheory.IsMarkovKernel (posteriorKernel p q π) :=
  ⟨fun G ↦ by rw [posteriorKernel_apply]; exact isProbabilityMeasure_posteriorMeasure hp hq hπ G⟩

private lemma integral_posteriorMass_nonneg_of_measure {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (μ : Measure (SimpleGraph (Fin n))) :
    0 ≤ ∫ G, posteriorMass p q π S G ∂μ :=
  integral_nonneg fun G ↦ posteriorMass_nonneg hp hq hπ S G

private lemma integral_posteriorMass_le_one_of_measure {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ] :
    ∫ G, posteriorMass p q π S G ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (Filter.Eventually.of_forall fun G ↦ posteriorMass_nonneg hp hq hπ S G)
    (integrable_const 1) (Filter.Eventually.of_forall fun G ↦
      posteriorMass_le_one hp hq hπ S G)).trans_eq (by simp)

private lemma integral_posteriorMass_add_compl_of_measure {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ] :
    (∫ G, posteriorMass p q π S G ∂μ) + (∫ G, posteriorMass p q π Sᶜ G ∂μ) = 1 := by
  rw [← integral_add (integrable_of_finite μ _) (integrable_of_finite μ _)]
  simp_rw [posteriorMass_add_compl hp hq hπ S]; simp

private lemma integral_posteriorMass_biUnion_of_measure {n : ℕ} {ι : Type*} {p q : ℝ}
    {π : ParamSpace n → ℝ} {I : Finset ι} {f : ι → Finset (ParamSpace n)}
    (hf : Set.PairwiseDisjoint (↑I) f) (μ : Measure (SimpleGraph (Fin n))) [IsFiniteMeasure μ] :
    ∫ G, posteriorMass p q π (I.biUnion f) G ∂μ =
      ∑ i ∈ I, ∫ G, posteriorMass p q π (f i) G ∂μ := by
  simp_rw [posteriorMass_biUnion p q π hf]
  exact integral_finsetSum I fun i _ ↦ integrable_of_finite μ _

theorem integral_posteriorMass_nonneg {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (θ : Fin n → Bool) :
    0 ≤ ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ) :=
  integral_posteriorMass_nonneg_of_measure hp hq hπ S (graphMeasure p q θ)

theorem integral_posteriorMass_le_one {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (θ : Fin n → Bool) :
    ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ) ≤ 1 := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  exact integral_posteriorMass_le_one_of_measure hp hq hπ S (graphMeasure p q θ)

theorem integral_posteriorMass_add_compl {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (S : Finset (ParamSpace n)) (θ : Fin n → Bool) :
    (∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ)) +
      (∫ G, posteriorMass p q π Sᶜ G ∂(graphMeasure p q θ)) = 1 := by
  have :=
    isProbabilityMeasure_graphMeasure (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) θ
  exact integral_posteriorMass_add_compl_of_measure hp hq hπ S (graphMeasure p q θ)

theorem integral_posteriorMass_biUnion {n : ℕ} {ι : Type*} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    {I : Finset ι} {f : ι → Finset (ParamSpace n)}
    (hf : Set.PairwiseDisjoint (↑I) f) (θ : Fin n → Bool) :
    ∫ G, posteriorMass p q π (I.biUnion f) G ∂(graphMeasure p q θ) =
      ∑ i ∈ I, ∫ G, posteriorMass p q π (f i) G ∂(graphMeasure p q θ) := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  exact integral_posteriorMass_biUnion_of_measure hf (graphMeasure p q θ)

theorem integral_posteriorMass_mono {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    {S T : Finset (ParamSpace n)} (hST : S ⊆ T) (θ : Fin n → Bool) :
    ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ) ≤
      ∫ G, posteriorMass p q π T G ∂(graphMeasure p q θ) := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  exact integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _)
    (fun G ↦ posteriorMass_mono hp hq hπ hST G)

theorem integral_posteriorMass_add_of_disjoint {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    {S T : Finset (ParamSpace n)} (hST : Disjoint S T) (θ : Fin n → Bool) :
    ∫ G, posteriorMass p q π (S ∪ T) G ∂(graphMeasure p q θ) =
      (∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ)) +
        (∫ G, posteriorMass p q π T G ∂(graphMeasure p q θ)) := by
  have := isProbabilityMeasure_graphMeasure hp hq θ
  simp_rw [posteriorMass_add_of_disjoint p q π hST]
  exact integral_add (integrable_of_finite _ _) (integrable_of_finite _ _)

/-- Upper-bounding expected posterior mass on `Finset.univ.erase θ` by `a` yields expected
singleton posterior mass at least `1 - a` at `{θ}`. -/
theorem integral_posteriorMass_singleton_ge_of_erase_le {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) (θ : ParamSpace n) {a : ℝ}
    (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    1 - a ≤ ∫ G, posteriorMass p q π {θ} G ∂(graphMeasure p q θ.1) := by
  have hsum := integral_posteriorMass_add_compl hp hq hπ {θ} θ.1
  have hcompl : ({θ} : Finset (ParamSpace n))ᶜ = Finset.univ.erase θ := by
    ext η
    simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
      and_true, ne_comm]
  rw [hcompl] at hsum
  linarith

/-- Upper-bounding expected posterior mass outside `hammingBall n k₀ θ` by `a` yields expected
ball posterior mass at least `1 - a`. -/
theorem integral_posteriorMass_hammingBall_ge_of_sdiff_le {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) (θ : ParamSpace n) (k₀ : ℕ) {a : ℝ}
    (ha : ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
      ∂(graphMeasure p q θ.1) ≤ a) :
    1 - a ≤ ∫ G, posteriorMass p q π (hammingBall n k₀ θ) G ∂(graphMeasure p q θ.1) := by
  have hsum := integral_posteriorMass_add_compl hp hq hπ (hammingBall n k₀ θ) θ.1
  have hcompl : (hammingBall n k₀ θ)ᶜ = Finset.univ \ hammingBall n k₀ θ := by
    ext η; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [hcompl] at hsum
  linarith

/-- When `θ ∈ paramStratum n m₀`, upper-bounding expected posterior mass on `Finset.univ.erase θ`
by `a` yields expected stratum posterior mass at least `1 - a` on `paramStratum n m₀`. -/
theorem integral_posteriorMass_paramStratum_ge_of_erase_le {n m₀ : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {a : ℝ}
    (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    1 - a ≤ ∫ G, posteriorMass p q π (paramStratum n m₀) G ∂(graphMeasure p q θ.1) := by
  have hsub : ({θ} : Finset (ParamSpace n)) ⊆ paramStratum n m₀ :=
    Finset.singleton_subset_iff.mpr hθ
  have hmono := integral_posteriorMass_mono (Set.Ioo_subset_Icc_self hp)
    (Set.Ioo_subset_Icc_self hq) hπ hsub θ.1
  exact (integral_posteriorMass_singleton_ge_of_erase_le hp hq hπ θ ha).trans hmono

end Papers.arxiv_2105_08478
end
