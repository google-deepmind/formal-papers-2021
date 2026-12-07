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

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_08478.BayesianModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayes Disintegration, Canonical Bayesian Bridges, Recovery Criteria, and Kleijn's Lemma

Formalizes Bayes disintegration on `SimpleGraph (Fin n)` under arbitrary probability priors,
canonical bridges to `PaperLib.Statistics.Bayesian.CredibleConfidence` (`priorPredictive`,
`localPriorPredictive`, and `IsBayesPosterior`), frequentist consistency criteria
(`RecoversExactly`, `RecoversWithErrorRate`, and `RecoversAlmostExactly`), and Kleijn's posterior
testing lemma under standard Lean axioms.

## Main declarations

- **Bayes disintegration and canonical Bayesian bridges**:
  `integral_mul_posteriorMass_priorPredictive`, `posterior_disintegration`,
  `priorPredictive_eq_horizonPriorPredictive`,
  `localPriorPredictive_eq_horizonLocalPriorPredictive`, `ac_priorPredictive_of_pos`, and
  `isBayesPosterior_posteriorKernel`.
- **Frequentist recovery criteria**: `RecoversExactly`, `RecoversWithErrorRate`,
  `RecoversAlmostExactly`, `RecoversExactly.recoversWithErrorRate_zero`, and
  `RecoversExactly.recoversAlmostExactly`.
- **Kleijn's posterior testing lemma**: `kleijn_posterior_test_bound`,
  `kleijn_posterior_test_bound_localPriorPredictive`, `kleijn_posterior_test_bound_singleton`, and
  `kleijn_posterior_test_bound_singleton_of_isPosPrior`.

## Source correspondence

* `withmorepriors.tex`, Section 2 and Appendix A.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2105_08478

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

private lemma setIntegral_priorMeasure_finset {n : ℕ} {π : ParamSpace n → ℝ} (hπ : IsPrior π)
    (B : Finset (ParamSpace n)) (f : ParamSpace n → ℝ) :
    ∫ θ in (B : Set (ParamSpace n)), f θ ∂(priorMeasure π) = ∑ θ ∈ B, π θ * f θ := by
  rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
    integral_priorMeasure hπ, ← Finset.sum_subset (Finset.subset_univ B)]
  · refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hθ)]
  · intro θ _ hθ
    rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hθ), mul_zero]

/-! ### Bayes Disintegration and Canonical `CredibleConfidence` Bridges -/

/-- Functional Bayes disintegration identity under any probability prior `π`:
$\int f(G)\,\Pi_n(V \mid G)\,dP_n^\Pi(G) = \sum_{\theta \in V} \pi(\theta) \int f(G)\,dP_\theta(G)$.
-/
theorem integral_mul_posteriorMass_priorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (V : Finset (ParamSpace n)) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G * posteriorMass p q π V G ∂(priorPredictive p q π) =
      ∑ θ ∈ V, π θ * ∫ G, f G ∂(graphMeasure p q θ.1) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have := isProbabilityMeasure_priorPredictive hpIcc hqIcc hπ
  rw [integral_fintype (integrable_of_finite (priorPredictive p q π) _)]
  have hterm : ∀ G : SimpleGraph (Fin n),
      (priorPredictive p q π).real {G} • (f G * posteriorMass p q π V G) =
        ∑ θ ∈ V, π θ * (graphLikelihood p q θ.1 G * f G) := fun G ↦ by
    rw [smul_eq_mul, priorPredictive_real_singleton hpIcc hqIcc hπ G, posteriorMass_def]
    have hden : (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G) ≠ 0 :=
      (posteriorDenominator_pos hp hq hπ G).ne'
    calc
      (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G) *
          (f G * ((∑ θ ∈ V, π θ * graphLikelihood p q θ.1 G) /
            (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G)))
          = f G * ((∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G) *
              ((∑ θ ∈ V, π θ * graphLikelihood p q θ.1 G) /
                (∑ θ : ParamSpace n, π θ * graphLikelihood p q θ.1 G))) := by ring
      _ = f G * ∑ θ ∈ V, π θ * graphLikelihood p q θ.1 G := by rw [mul_div_cancel₀ _ hden]
      _ = ∑ θ ∈ V, π θ * (graphLikelihood p q θ.1 G * f G) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_sum, integral_graphMeasure hpIcc hqIcc θ.1 f]

/-- Rectangle Bayes disintegration identity under any probability prior `π`:
$\int_A \Pi_n(V \mid G)\,dP_n^\Pi(G) = \sum_{\theta \in V} \pi(\theta)\,P_\theta(A)$. -/
theorem posterior_disintegration {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (A : Set (SimpleGraph (Fin n))) (V : Finset (ParamSpace n)) :
    ∫ G in A, posteriorMass p q π V G ∂(priorPredictive p q π) =
      ∑ θ ∈ V, π θ * (graphMeasure p q θ.1).real A := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have := isProbabilityMeasure_priorPredictive hpIcc hqIcc hπ
  rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet A)]
  have hind : (fun G ↦ A.indicator (fun G ↦ posteriorMass p q π V G) G) =
      fun G ↦ A.indicator (fun _ ↦ (1 : ℝ)) G * posteriorMass p q π V G := by
    ext G; by_cases hG : G ∈ A <;> simp [hG]
  rw [hind, integral_mul_posteriorMass_priorPredictive hp hq hπ V]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet A)]
  simp [measureReal_def]

/-- Bridge identifying `priorPredictive` with `ProbabilityTheory.priorPredictive` of
`priorMeasure π` and `graphKernel p q`. -/
theorem priorPredictive_eq_horizonPriorPredictive {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π) :
    priorPredictive p q π =
      ProbabilityTheory.priorPredictive (priorMeasure π) (graphKernel p q) := by
  have := isProbabilityMeasure_priorPredictive hp hq hπ
  have := isProbabilityMeasure_priorMeasure hπ
  have := isMarkovKernel_graphKernel (n := n) hp hq
  ext A hA
  rw [← ofReal_measureReal (μ := priorPredictive p q π) (s := A),
    ← ofReal_measureReal
      (μ := ProbabilityTheory.priorPredictive (priorMeasure π) (graphKernel p q)) (s := A),
    priorPredictive_real_apply hp hq hπ A,
    ProbabilityTheory.priorPredictive_real_apply (priorMeasure π) (graphKernel p q) hA,
    integral_priorMeasure hπ]
  simp only [graphKernel_apply]

/-- Bridge identifying `localPriorPredictive` with `ProbabilityTheory.localPriorPredictive` of
`priorMeasure π` and `graphKernel p q` conditioned on `(B : Set (ParamSpace n))`. -/
theorem localPriorPredictive_eq_horizonLocalPriorPredictive {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} {B : Finset (ParamSpace n)}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    (hB : 0 < ∑ θ ∈ B, π θ) :
    localPriorPredictive p q π B =
      ProbabilityTheory.localPriorPredictive (priorMeasure π) (graphKernel p q)
        (B : Set (ParamSpace n)) := by
  have := isProbabilityMeasure_localPriorPredictive hp hq hπ hB
  have := isProbabilityMeasure_priorMeasure hπ
  have := isMarkovKernel_graphKernel (n := n) hp hq
  have hB_real : (priorMeasure π).real (B : Set (ParamSpace n)) = ∑ θ ∈ B, π θ :=
    priorMeasure_real_apply_finset hπ B
  have hB_ne_zero : priorMeasure π (B : Set (ParamSpace n)) ≠ 0 := by
    intro hz
    have : (priorMeasure π).real (B : Set (ParamSpace n)) = 0 := by simp [Measure.real, hz]
    linarith
  have := ProbabilityTheory.isProbabilityMeasure_localPriorPredictive (graphKernel p q)
    hB_ne_zero (measure_ne_top (priorMeasure π) _)
  ext A hA
  rw [← ofReal_measureReal (μ := localPriorPredictive p q π B) (s := A),
    ← ofReal_measureReal
      (μ := ProbabilityTheory.localPriorPredictive (priorMeasure π) (graphKernel p q)
        (B : Set (ParamSpace n))) (s := A),
    localPriorPredictive_real_apply hp hq hπ A,
    ProbabilityTheory.localPriorPredictive_real_apply (priorMeasure π) (graphKernel p q)
      (DiscreteMeasurableSpace.forall_measurableSet _) hA (measure_ne_top _ _),
    hB_real, one_div, setIntegral_priorMeasure_finset hπ B]
  simp only [graphKernel_apply]

/-- At any parameter `θ₀` with `0 < π θ₀`, `graphMeasure p q θ₀.1` is absolutely continuous with
respect to `priorPredictive p q π`. -/
theorem ac_priorPredictive_of_pos {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hπ : IsPrior π)
    {θ₀ : ParamSpace n} (hθ₀ : 0 < π θ₀) :
    graphMeasure p q θ₀.1 ≪ priorPredictive p q π := by
  rw [priorPredictive_eq_horizonPriorPredictive hp hq hπ, ← graphKernel_apply p q θ₀]
  refine ProbabilityTheory.ac_priorPredictive_of_singleton_ne_zero (graphKernel p q) ?_
  rw [priorMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr hθ₀).ne'

/-- Bridge certifying that `posteriorKernel p q π` satisfies
`ProbabilityTheory.IsBayesPosterior` for `priorMeasure π` and `graphKernel p q` whenever
`p, q ∈ (0, 1)` and `π` satisfies `IsPrior`. -/
theorem isBayesPosterior_posteriorKernel {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) :
    ProbabilityTheory.IsBayesPosterior (priorMeasure π) (graphKernel p q)
      (posteriorKernel p q π) := by
  classical
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have := isProbabilityMeasure_priorMeasure hπ
  have := isProbabilityMeasure_priorPredictive hpIcc hqIcc hπ
  have := isMarkovKernel_graphKernel (n := n) hpIcc hqIcc
  have := isMarkovKernel_posteriorKernel hp hq hπ
  rw [ProbabilityTheory.isBayesPosterior_iff]
  intro A _ V _
  rw [← priorPredictive_eq_horizonPriorPredictive hpIcc hqIcc hπ]
  let VF : Finset (ParamSpace n) := V.toFinite.toFinset
  have hVF : (VF : Set (ParamSpace n)) = V := Set.Finite.coe_toFinset V.toFinite
  have hL : ∫⁻ G in A, posteriorKernel p q π G V ∂(priorPredictive p q π) =
      ENNReal.ofReal (∫ G in A, posteriorMass p q π VF G ∂(priorPredictive p q π)) := by
    have hpt : ∀ G, posteriorKernel p q π G V =
        ENNReal.ofReal (posteriorMass p q π VF G) := fun G ↦ by
      have := isProbabilityMeasure_posteriorMeasure hp hq hπ G
      rw [posteriorKernel_apply, ← hVF, ← posteriorMeasure_real_apply_finset hpIcc hqIcc hπ G VF,
        ofReal_measureReal]
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_of_finite ((priorPredictive p q π).restrict A) _)
      (Filter.Eventually.of_forall fun G ↦ posteriorMass_nonneg hpIcc hqIcc hπ VF G)).symm
  have hR : ∫⁻ θ in V, graphKernel p q θ A ∂(priorMeasure π) =
      ENNReal.ofReal (∑ θ ∈ VF, π θ * (graphMeasure p q θ.1).real A) := by
    have hpt : ∀ θ : ParamSpace n, graphKernel p q θ A =
        ENNReal.ofReal ((graphMeasure p q θ.1).real A) := fun θ ↦ by
      have := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
      rw [graphKernel_apply, ofReal_measureReal]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_finite ((priorMeasure π).restrict V) _)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
      ← hVF, setIntegral_priorMeasure_finset hπ VF]
  rw [hL, hR, posterior_disintegration hp hq hπ A VF]

/-! ### Frequentist Consistency and Recovery Criteria -/

/-- Exact recovery: an estimator sequence $\hat{\theta}_n$ recovers $\theta_n$ exactly if
$P_{\theta_n}(\hat{\theta}_n(X^n) = \theta_n) \to 1$ as $n \to \infty$. -/
def RecoversExactly (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) : Prop :=
  Tendsto (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real {G | θhat n G = θ n})
    atTop (𝓝 1)

/-- Unfolding characterization of `RecoversExactly`. -/
theorem RecoversExactly_def (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) :
    RecoversExactly p q θ θhat ↔
      Tendsto (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real {G | θhat n G = θ n})
        atTop (𝓝 1) := Iff.rfl

/-- Recovery with error rate $\ell_n$:
$P_{\theta_n}(m_n(\hat{\theta}_n(X^n), \theta_n) \le \ell_n) \to 1$ as $n \to \infty$. -/
def RecoversWithErrorRate (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) (ℓ : ℕ → ℝ) : Prop :=
  Tendsto
    (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
      {G | (symmHammingDist (θhat n G).1 (θ n).1 : ℝ) ≤ ℓ n})
    atTop (𝓝 1)

/-- Unfolding characterization of `RecoversWithErrorRate`. -/
theorem RecoversWithErrorRate_def (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) (ℓ : ℕ → ℝ) :
    RecoversWithErrorRate p q θ θhat ℓ ↔
      Tendsto
        (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
          {G | (symmHammingDist (θhat n G).1 (θ n).1 : ℝ) ≤ ℓ n})
        atTop (𝓝 1) := Iff.rfl

/-- Almost-exact recovery: there exists an error rate sequence $\ell_n = o(n)$ along which
$\hat{\theta}_n$ recovers $\theta_n$. -/
def RecoversAlmostExactly (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) : Prop :=
  ∃ ℓ : ℕ → ℝ, (ℓ =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧ RecoversWithErrorRate p q θ θhat ℓ

/-- Unfolding characterization of `RecoversAlmostExactly`. -/
theorem RecoversAlmostExactly_def (p q : ℕ → ℝ) (θ : ∀ n : ℕ, ParamSpace n)
    (θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n) :
    RecoversAlmostExactly p q θ θhat ↔
      ∃ ℓ : ℕ → ℝ, (ℓ =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧ RecoversWithErrorRate p q θ θhat ℓ :=
  Iff.rfl

/-- Exact recovery implies recovery with error rate `0`. -/
theorem RecoversExactly.recoversWithErrorRate_zero {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc 0 1) (hq : ∀ n, q n ∈ Set.Icc 0 1)
    {θ : ∀ n : ℕ, ParamSpace n} {θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n}
    (h : RecoversExactly p q θ θhat) : RecoversWithErrorRate p q θ θhat 0 := by
  rw [RecoversWithErrorRate_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    have := isProbabilityMeasure_graphMeasure (hp n) (hq n) (θ n).1
    refine measureReal_mono (fun G hG ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hG ⊢; simp [hG]
  · intro n
    have := isProbabilityMeasure_graphMeasure (hp n) (hq n) (θ n).1
    exact measureReal_le_one

/-- Exact recovery implies almost-exact recovery. -/
theorem RecoversExactly.recoversAlmostExactly {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc 0 1) (hq : ∀ n, q n ∈ Set.Icc 0 1)
    {θ : ∀ n : ℕ, ParamSpace n} {θhat : ∀ n : ℕ, SimpleGraph (Fin n) → ParamSpace n}
    (h : RecoversExactly p q θ θhat) : RecoversAlmostExactly p q θ θhat := by
  refine ⟨0, ?_, h.recoversWithErrorRate_zero hp hq⟩
  rw [Asymptotics.isLittleO_iff]
  intro c _
  refine Filter.Eventually.of_forall fun n ↦ ?_
  simp only [Pi.zero_apply, norm_zero, RCLike.norm_natCast]; positivity

/-! ### Kleijn's Posterior Testing Lemma -/

/-- Kleijn's posterior testing bound in discrete-sum form: for any prior `π`, subsets `B, V` with
`0 < ∑ θ ∈ B, π θ`, and `[0, 1]`-valued test `φ`,
$$\frac{1}{\Pi_n(B)} \sum_{\theta \in B} \pi(\theta) P_\theta \Pi_n(V \mid X^n)
  \le \frac{1}{\Pi_n(B)} \sum_{\theta \in B} \pi(\theta) P_\theta \varphi(X^n)
    + \frac{1}{\Pi_n(B)} \sum_{\theta \in V} \pi(\theta) P_\theta (1 - \varphi(X^n)).$$ -/
theorem kleijn_posterior_test_bound {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (B V : Finset (ParamSpace n)) (hB : 0 < ∑ θ ∈ B, π θ)
    (φ : SimpleGraph (Fin n) → ℝ) (hφ : ∀ G, 0 ≤ φ G ∧ φ G ≤ 1) :
    (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ *
        (∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ.1)) ≤
      (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ * (∫ G, φ G ∂(graphMeasure p q θ.1)) +
        (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ V, π θ * (∫ G, (1 - φ G) ∂(graphMeasure p q θ.1)) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have h1 : ∑ θ ∈ B, π θ * ∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ.1) =
      (∑ θ ∈ B, π θ * ∫ G, φ G * posteriorMass p q π V G ∂(graphMeasure p q θ.1)) +
        ∑ θ ∈ B, π θ * ∫ G, (1 - φ G) * posteriorMass p q π V G ∂(graphMeasure p q θ.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← mul_add]; congr 1
    have := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
    rw [← integral_add (integrable_of_finite _ _) (integrable_of_finite _ _)]
    congr 1; ext G; ring
  have h2 : ∑ θ ∈ B, π θ * ∫ G, φ G * posteriorMass p q π V G ∂(graphMeasure p q θ.1) ≤
      ∑ θ ∈ B, π θ * ∫ G, φ G ∂(graphMeasure p q θ.1) := by
    refine Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg θ)
    have := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
    refine integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) fun G ↦ ?_
    exact (mul_le_mul_of_nonneg_left (posteriorMass_le_one hpIcc hqIcc hπ V G)
      (hφ G).1).trans_eq (mul_one _)
  have h3 : ∑ θ ∈ B, π θ * ∫ G, (1 - φ G) * posteriorMass p q π V G ∂(graphMeasure p q θ.1) ≤
      ∑ θ ∈ V, π θ * ∫ G, (1 - φ G) ∂(graphMeasure p q θ.1) := by
    have hsub :
        ∑ θ ∈ B, π θ * ∫ G, (1 - φ G) * posteriorMass p q π V G ∂(graphMeasure p q θ.1) ≤
          ∑ θ : ParamSpace n,
            π θ * ∫ G, (1 - φ G) * posteriorMass p q π V G ∂(graphMeasure p q θ.1) :=
      Finset.sum_le_univ_sum_of_nonneg fun θ ↦ mul_nonneg (hπ.nonneg θ)
        (integral_nonneg fun G ↦ mul_nonneg (sub_nonneg.mpr (hφ G).2)
          (posteriorMass_nonneg hpIcc hqIcc hπ V G))
    refine hsub.trans_eq ?_
    rw [← integral_priorPredictive hpIcc hqIcc hπ,
      integral_mul_posteriorMass_priorPredictive hp hq hπ V]
  have hsum_le : ∑ θ ∈ B, π θ * ∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ.1) ≤
      (∑ θ ∈ B, π θ * ∫ G, φ G ∂(graphMeasure p q θ.1)) +
        ∑ θ ∈ V, π θ * ∫ G, (1 - φ G) ∂(graphMeasure p q θ.1) := by linarith
  calc
    (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ * ∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ.1)
        ≤ (1 / ∑ θ ∈ B, π θ) * ((∑ θ ∈ B, π θ * ∫ G, φ G ∂(graphMeasure p q θ.1)) +
            ∑ θ ∈ V, π θ * ∫ G, (1 - φ G) ∂(graphMeasure p q θ.1)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hB).le
    _ = (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ B, π θ * ∫ G, φ G ∂(graphMeasure p q θ.1) +
          (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ V, π θ * ∫ G, (1 - φ G) ∂(graphMeasure p q θ.1) := by ring

/-- Kleijn's posterior testing bound expressed directly in terms of `localPriorPredictive`:
$$\int \Pi_n(V \mid G)\,dP_n^{\Pi \mid B}(G) \le \int \varphi(G)\,dP_n^{\Pi \mid B}(G)
  + \frac{1}{\Pi_n(B)} \sum_{\theta \in V} \pi(\theta) \int (1 - \varphi(G))\,dP_\theta(G).$$ -/
theorem kleijn_posterior_test_bound_localPriorPredictive {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) (B V : Finset (ParamSpace n)) (hB : 0 < ∑ θ ∈ B, π θ)
    (φ : SimpleGraph (Fin n) → ℝ) (hφ : ∀ G, 0 ≤ φ G ∧ φ G ≤ 1) :
    ∫ G, posteriorMass p q π V G ∂(localPriorPredictive p q π B) ≤
      (∫ G, φ G ∂(localPriorPredictive p q π B)) +
        (1 / ∑ θ ∈ B, π θ) * ∑ θ ∈ V, π θ * ∫ G, (1 - φ G) ∂(graphMeasure p q θ.1) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  rw [integral_localPriorPredictive hpIcc hqIcc hπ hB,
    integral_localPriorPredictive hpIcc hqIcc hπ hB]
  exact kleijn_posterior_test_bound hp hq hπ B V hB φ hφ

/-- Specialization of Kleijn's posterior testing bound to a singleton `{θ₀}` with
`0 < π θ₀` under any probability prior `π`. -/
theorem kleijn_posterior_test_bound_singleton {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    {θ₀ : ParamSpace n} (hθ₀ : 0 < π θ₀) (V : Finset (ParamSpace n))
    (φ : SimpleGraph (Fin n) → ℝ) (hφ : ∀ G, 0 ≤ φ G ∧ φ G ≤ 1) :
    ∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ₀.1) ≤
      ∫ G, φ G ∂(graphMeasure p q θ₀.1) +
        (1 / π θ₀) * ∑ η ∈ V, π η * ∫ G, (1 - φ G) ∂(graphMeasure p q η.1) := by
  have hB : 0 < ∑ θ ∈ ({θ₀} : Finset (ParamSpace n)), π θ := by simpa using hθ₀
  have h := kleijn_posterior_test_bound_localPriorPredictive hp hq hπ {θ₀} V hB φ hφ
  rwa [localPriorPredictive_singleton hθ₀, Finset.sum_singleton] at h

/-- Convenience specialization of `kleijn_posterior_test_bound_singleton` when `π` satisfies
`IsPosPrior`. -/
theorem kleijn_posterior_test_bound_singleton_of_isPosPrior {n : ℕ} {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ₀ : ParamSpace n) (V : Finset (ParamSpace n))
    (φ : SimpleGraph (Fin n) → ℝ) (hφ : ∀ G, 0 ≤ φ G ∧ φ G ≤ 1) :
    ∫ G, posteriorMass p q π V G ∂(graphMeasure p q θ₀.1) ≤
      ∫ G, φ G ∂(graphMeasure p q θ₀.1) +
        (1 / π θ₀) * ∑ η ∈ V, π η * ∫ G, (1 - φ G) ∂(graphMeasure p q η.1) :=
  kleijn_posterior_test_bound_singleton hp hq hπ.isPrior (hπ.pos θ₀) V φ hφ

end Papers.arxiv_2105_08478
end
