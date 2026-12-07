module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Astudillo, Daniel R. Jiang, Maximilian
   Balandat, Eytan Bakshy, Peter I. Frazier, "Multi-Step Budgeted Bayesian Optimization with
   Unknown Evaluation Costs", arXiv:2111.06537 (v1), https://arxiv.org/abs/2111.06537. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06537.GaussianMax
public import Papers.arxiv_2111_06537.Truncation

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Unbounded Approximation Ratios of Myopic EI and EI-PUC Policies (Theorem 1)

This module formalizes Theorem 1
from Section 3.2 and Supplement Section 1 of Raul Astudillo, Daniel R. Jiang, Maximilian Balandat,
Eytan Bakshy, and Peter I. Frazier, *Multi-Step Budgeted Bayesian Optimization with Unknown
Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_06537.armStdDev`, `armCost`, `counterexamplePrior`, and
  `counterexampleBOInstance`: concrete multi-armed Gaussian budgeted Bayesian optimization
  instances on $\mathbb{X} = \{0, 1, \dots, K + 1\}$.
- `Papers.arxiv_2111_06537.posteriorArmEI`, `posteriorArmEIPUC`, `IsEIPolicy`,
  `IsFeasibleEIPUCPolicy`, `IsEIPUCPolicy`, `BaselineMethod`, and `IsBaselinePolicy`: exact
  noiseless independent-Gaussian posterior EI and EI-PUC acquisition functions and greedy policy
  predicates.
- `Papers.arxiv_2111_06537.greedyEIPolicy` and `canonicalFeasibleEIPUCPolicy`: canonical
  least-index argmax greedy EI and budget-feasible EI-PUC policies proved to satisfy `IsEIPolicy`
  and `IsFeasibleEIPUCPolicy` on every observation dataset.
- `Papers.arxiv_2111_06537.counterexampleBOInstance_policyValue_of_isEIPolicy`,
  `counterexampleBOInstance_policyValue_canonicalFeasibleEIPUCPolicy`, and
  `counterexampleBOInstance_policyValue_le_of_step0_lowCost`: exact policy value evaluations for
  every greedy EI policy and for the canonical budget-feasible EI-PUC policy, plus universal
  vanishing upper bounds holding for every tie-breaking budget-feasible or unconstrained EI-PUC
  policy.
- `Papers.arxiv_2111_06537.unbounded_approximation_ratio_eiPuc`,
  `unbounded_approximation_ratio_ei`, and
  `thm_counterexample_unbounded_approximation_ratio`: Theorem 1 establishing that for every
  $\rho > 0$ and each baseline method $m \in \{\mathrm{EI}, \mathrm{EI\text{-}PUC}\}$, there
  exists a concrete budgeted BO instance on which a canonical greedy $m$-policy achieves
  $0 < V^\pi(\mathcal{D}_0)$ while $V^*(\mathcal{D}_0) > \rho\, V^{\pi'}(\mathcal{D}_0)$ for
  every greedy $m$-policy $\pi'$.

## Source correspondence

- Section 3.2 and Supplement Section 1 (Equation (4)).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_06537

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-- Helper instance allowing typeclass synthesis to resolve
`IsProbabilityMeasure (gaussianReal μ v)` when `v` is elaborated via `⟨_, _⟩ : {r : ℝ // 0 ≤ r}`. -/
private instance instIsProbabilityMeasureGaussianRealSubtypeCE (μ : ℝ) (v : {r : ℝ // 0 ≤ r}) :
    IsProbabilityMeasure (gaussianReal μ v) :=
  instIsProbabilityMeasureGaussianReal μ v

/-! ### Section 1: Concrete `BOInstance` Constructions -/

/-- Prior standard deviation $\sigma_f(x)$ of arm $x \in \mathbb{X} = \{0, 1, \dots, K + 1\}$. -/
noncomputable def armStdDev (ε δ σLow : ℝ) (x : CounterexampleArm ε δ) : ℝ :=
  if x = 0 then 0 else if x = Fin.last (lowCostArmCount ε δ + 1) then 1 else σLow

/-- Unfolding definition of `armStdDev`. -/
theorem armStdDev_def (ε δ σLow : ℝ) (x : CounterexampleArm ε δ) :
    armStdDev ε δ σLow x =
      if x = 0 then 0 else if x = Fin.last (lowCostArmCount ε δ + 1) then 1 else σLow := by rfl

/-- At the baseline arm $x = 0$, `armStdDev` is `0`. -/
@[simp, grind =]
theorem armStdDev_zero (ε δ σLow : ℝ) : armStdDev ε δ σLow 0 = 0 := by rw [armStdDev_def]; simp

/-- At the high-cost arm $x = K + 1$, `armStdDev` is `1`. -/
@[simp, grind =]
theorem armStdDev_highCostArm (ε δ σLow : ℝ) :
    armStdDev ε δ σLow (Fin.last (lowCostArmCount ε δ + 1)) = 1 := by
  have hne : (Fin.last (lowCostArmCount ε δ + 1) : CounterexampleArm ε δ) ≠ 0 := by simp
  rw [armStdDev_def]; simp [hne]

/-- At any low-cost arm $x \in \{1, \dots, K\}$, `armStdDev` is $\sigma_{\mathrm{low}}$. -/
@[simp, grind =]
theorem armStdDev_lowCostArm (ε δ σLow : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    armStdDev ε δ σLow (lowCostArm ε δ i) = σLow := by
  have hne0 : lowCostArm ε δ i ≠ 0 := by
    simpa [baselineArm_def] using lowCostArm_ne_baselineArm ε δ i
  have hneLast : lowCostArm ε δ i ≠ Fin.last (lowCostArmCount ε δ + 1) := by
    simpa [highCostArm_def] using lowCostArm_ne_highCostArm ε δ i
  rw [armStdDev_def]; simp [hne0, hneLast]

/-- Every arm has nonnegative prior standard deviation when $\sigma_{\mathrm{low}} \ge 0$. -/
theorem armStdDev_nonneg {ε δ σLow : ℝ} (hσ : 0 ≤ σLow) (x : CounterexampleArm ε δ) :
    0 ≤ armStdDev ε δ σLow x := by
  rw [armStdDev_def]; split_ifs <;> linarith

/-- Known deterministic evaluation cost $c(x)$ of arm $x \in \mathbb{X}$: equals $1 + \delta$ at
the high-cost arm $K + 1$, and $\varepsilon$ at all other arms. -/
noncomputable def armCost (ε δ : ℝ) (x : CounterexampleArm ε δ) : ℝ :=
  if x = Fin.last (lowCostArmCount ε δ + 1) then 1 + δ else ε

/-- Unfolding definition of `armCost`. -/
theorem armCost_def (ε δ : ℝ) (x : CounterexampleArm ε δ) :
    armCost ε δ x = if x = Fin.last (lowCostArmCount ε δ + 1) then 1 + δ else ε := by rfl

/-- At the high-cost arm $x = K + 1$, `armCost` is $1 + \delta$. -/
@[simp, grind =]
theorem armCost_highCostArm (ε δ : ℝ) :
    armCost ε δ (Fin.last (lowCostArmCount ε δ + 1)) = 1 + δ := by rw [armCost_def]; simp

/-- At any arm $x \ne K + 1$, `armCost` is $\varepsilon$. -/
theorem armCost_of_ne_highCostArm {ε δ : ℝ} {x : CounterexampleArm ε δ}
    (hx : x ≠ Fin.last (lowCostArmCount ε δ + 1)) : armCost ε δ x = ε := by
  rw [armCost_def]; simp [hx]

/-- At any low-cost arm $x \in \{1, \dots, K\}$, `armCost` is $\varepsilon$. -/
@[simp, grind =]
theorem armCost_lowCostArm (ε δ : ℝ) (i : Fin (lowCostArmCount ε δ)) :
    armCost ε δ (lowCostArm ε δ i) = ε :=
  armCost_of_ne_highCostArm (by simpa [highCostArm_def] using lowCostArm_ne_highCostArm ε δ i)

/-- Every arm has strictly positive evaluation cost when $\varepsilon > 0$ and $\delta > 0$. -/
theorem armCost_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (x : CounterexampleArm ε δ) :
    0 < armCost ε δ x := by unfold armCost; split_ifs <;> linarith

/-- Initial observation $(0, 0, \varepsilon)$ recording that baseline arm $x = 0$ has already been
measured with objective value $f(0) = 0$. -/
noncomputable def counterexampleInitObs (ε δ : ℝ) (hε : 0 < ε) :
    Observation (CounterexampleArm ε δ) := ⟨0, 0, ε, hε⟩

/-- Initial observation dataset $\mathcal{D}_0 = [(0, 0, \varepsilon)]$. -/
noncomputable def counterexampleInitData (ε δ : ℝ) (hε : 0 < ε) :
    List (Observation (CounterexampleArm ε δ)) := [counterexampleInitObs ε δ hε]

/-- Independent Gaussian prior $\bigotimes_{x \in \mathbb{X}} \mathcal{N}(0, \sigma_f(x)^2)$ on
objective functions $\omega : \mathbb{X} \to \mathbb{R}$. -/
noncomputable def counterexamplePrior (ε δ σLow : ℝ) : Measure (CounterexampleArm ε δ → ℝ) :=
  Measure.pi fun x : CounterexampleArm ε δ ↦
    gaussianReal 0 ⟨(armStdDev ε δ σLow x) ^ 2, sq_nonneg _⟩

/-- The prior `counterexamplePrior ε δ σLow` is a probability measure. -/
instance instIsProbabilityMeasureCounterexamplePrior (ε δ σLow : ℝ) :
    IsProbabilityMeasure (counterexamplePrior ε δ σLow) := by
  unfold counterexamplePrior; infer_instance

/-- Concrete budgeted Bayesian optimization problem instance from Supplement Section 1 with
parameters $\varepsilon > 0$, $\delta > 0$, and low-cost arm standard deviation
$\sigma_{\mathrm{low}}$. -/
noncomputable def counterexampleBOInstance (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    BOInstance (CounterexampleArm ε δ) (CounterexampleArm ε δ → ℝ) where
  prior := counterexamplePrior ε δ σLow
  obj := fun ω x ↦ ω x
  cost := fun _ x ↦ armCost ε δ x
  cost_pos := fun _ x ↦ armCost_pos hε hδ x
  budget := ε + (1 + δ)
  initData := counterexampleInitData ε δ hε

/-- The initial dataset utility $u(\mathcal{D}_0)$ of `counterexampleBOInstance` is `0`. -/
@[simp, grind =]
theorem counterexampleBOInstance_initData_utility (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    datasetUtility (counterexampleBOInstance ε δ σLow hε hδ).initData = 0 := by
  change datasetUtility [counterexampleInitObs ε δ hε] = 0; rw [datasetUtility_singleton]; rfl

/-- The initial cumulative cost $s(\mathcal{D}_0)$ of `counterexampleBOInstance` is
$\varepsilon$. -/
@[simp, grind =]
theorem counterexampleBOInstance_initData_cost (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    datasetCost (counterexampleBOInstance ε δ σLow hε hδ).initData = ε := by
  change datasetCost [counterexampleInitObs ε δ hε] = ε; rw [datasetCost_singleton]; rfl

/-- The initial dataset $\mathcal{D}_0$ of `counterexampleBOInstance` is budget-feasible
($s(\mathcal{D}_0) \le B$). -/
theorem counterexampleBOInstance_initData_cost_le_budget (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    datasetCost (counterexampleBOInstance ε δ σLow hε hδ).initData ≤
      (counterexampleBOInstance ε δ σLow hε hδ).budget := by
  rw [counterexampleBOInstance_initData_cost]; dsimp [counterexampleBOInstance]; linarith

/-- The remaining evaluation budget $B - s(\mathcal{D}_0)$ available after $\mathcal{D}_0$ is
$1 + \delta$. -/
@[simp, grind =]
theorem counterexampleBOInstance_remainingBudget_initData (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    remainingBudget (counterexampleBOInstance ε δ σLow hε hδ).budget
      (counterexampleBOInstance ε δ σLow hε hδ).initData = 1 + δ := by
  rw [remainingBudget_def, counterexampleBOInstance_initData_cost]
  dsimp [counterexampleBOInstance]; ring

/-! ### Section 2: Exact Noiseless Posterior EI, EI-PUC, and Greedy Policies -/

/-- Exact noiseless posterior Expected Improvement $\mathrm{EI}^f(x \mid \mathcal{D})$ for an
independent zero-mean Gaussian prior with standard deviations `σ : X → ℝ`: equals `0` on already
measured arms (by `maxExpectedImprovement_observed_eq_zero`) and
`maxExpectedImprovement (datasetUtility D) 0 (σ x)` on unobserved arms. -/
noncomputable def posteriorArmEI {X : Type*} (σ : X → ℝ)
    (D : List (Observation X)) (x : X) : ℝ :=
  let := Classical.dec (∃ o ∈ D, o.point = x)
  if ∃ o ∈ D, o.point = x then 0 else maxExpectedImprovement (datasetUtility D) 0 (σ x)

/-- Exact noiseless posterior Expected Improvement per Unit of Cost
$\mathrm{EI\text{-}PUC}(x \mid \mathcal{D}) = \mathrm{EI}^f(x \mid \mathcal{D}) / c(x)$ for an
independent zero-mean Gaussian prior with standard deviations `σ` and known positive costs `c`. -/
noncomputable def posteriorArmEIPUC {X : Type*} (σ c : X → ℝ)
    (D : List (Observation X)) (x : X) : ℝ :=
  let := Classical.dec (∃ o ∈ D, o.point = x)
  if ∃ o ∈ D, o.point = x then 0
  else eiPucExpectation (datasetUtility D) 0 (σ x) (Real.log (c x)) 0

/-- For $\sigma(x) \ge 0$ and $c(x) > 0$, `posteriorArmEIPUC σ c D x` equals
`posteriorArmEI σ D x / c x`. -/
theorem posteriorArmEIPUC_eq_div {X : Type*} {σ c : X → ℝ} (D : List (Observation X)) {x : X}
    (hσ : 0 ≤ σ x) (hc : 0 < c x) :
    posteriorArmEIPUC σ c D x = posteriorArmEI σ D x / c x := by
  unfold posteriorArmEIPUC posteriorArmEI
  split_ifs
  · simp
  · exact eiPucExpectation_knownCost (datasetUtility D) 0 hσ hc

/-- Nonnegativity of `posteriorArmEI`. -/
theorem posteriorArmEI_nonneg {X : Type*} (σ : X → ℝ) (D : List (Observation X)) (x : X) :
    0 ≤ posteriorArmEI σ D x := by
  unfold posteriorArmEI; split_ifs
  · exact le_rfl
  · exact maxExpectedImprovement_nonneg _ _ _

/-- Nonnegativity of `posteriorArmEIPUC` when $\sigma(x) \ge 0$ and $c(x) > 0$. -/
theorem posteriorArmEIPUC_nonneg {X : Type*} {σ c : X → ℝ} (D : List (Observation X)) {x : X}
    (hσ : 0 ≤ σ x) (hc : 0 < c x) :
    0 ≤ posteriorArmEIPUC σ c D x := by
  rw [posteriorArmEIPUC_eq_div D hσ hc]
  exact div_nonneg (posteriorArmEI_nonneg σ D x) hc.le

/-- Initial Expected Improvement score $\mathrm{EI}^f(x \mid \mathcal{D}_0)$ of arm
$x \in \mathbb{X}$ on `counterexampleBOInstance ε δ σLow`. -/
noncomputable def initialArmEI (ε δ σLow : ℝ) (x : CounterexampleArm ε δ) : ℝ :=
  maxExpectedImprovement 0 0 (armStdDev ε δ σLow x)

/-- Initial Expected Improvement per Unit of Cost score
$\mathrm{EI\text{-}PUC}(x \mid \mathcal{D}_0)$ of arm $x \in \mathbb{X}$ on
`counterexampleBOInstance ε δ σLow`. -/
noncomputable def initialArmEIPUC (ε δ σLow : ℝ) (x : CounterexampleArm ε δ) : ℝ :=
  eiPucExpectation 0 0 (armStdDev ε δ σLow x) (Real.log (armCost ε δ x)) 0

/-- At $\mathcal{D}_0$, the already-measured baseline arm $x = 0$ has EI score $0$. -/
@[simp, grind =]
theorem initialArmEI_zero (ε δ σLow : ℝ) : initialArmEI ε δ σLow 0 = 0 := by simp [initialArmEI]

/-- At $\mathcal{D}_0$, the high-cost arm $x = K + 1$ has EI score
$\mathbb{E}[Z^+] = (2\pi)^{-1/2}$. -/
@[simp, grind =]
theorem initialArmEI_highCostArm (ε δ σLow : ℝ) :
    initialArmEI ε δ σLow (Fin.last (lowCostArmCount ε δ + 1)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [initialArmEI, armStdDev_highCostArm, maxExpectedImprovement_zero_zero zero_lt_one, one_mul]

/-- At $\mathcal{D}_0$, every low-cost arm $x \in \{1, \dots, K\}$ with $\sigma_{\mathrm{low}} > 0$
has EI score $\sigma_{\mathrm{low}} (2\pi)^{-1/2}$. -/
theorem initialArmEI_lowCostArm (ε δ : ℝ) {σLow : ℝ} (hσ : 0 < σLow)
    (i : Fin (lowCostArmCount ε δ)) :
    initialArmEI ε δ σLow (lowCostArm ε δ i) = σLow * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [initialArmEI, armStdDev_lowCostArm, maxExpectedImprovement_zero_zero hσ]

/-- At the initial dataset $\mathcal{D}_0$, `posteriorArmEI` agrees with `initialArmEI`. -/
theorem posteriorArmEI_counterexampleInitData (ε δ σLow : ℝ) (hε : 0 < ε)
    (x : CounterexampleArm ε δ) :
    posteriorArmEI (armStdDev ε δ σLow) (counterexampleInitData ε δ hε) x =
      initialArmEI ε δ σLow x := by
  unfold posteriorArmEI
  have hu : datasetUtility (counterexampleInitData ε δ hε) = 0 := by
    change datasetUtility [counterexampleInitObs ε δ hε] = 0; rw [datasetUtility_singleton]; rfl
  rw [hu]
  by_cases hx0 : x = 0
  · subst hx0
    have hex : ∃ o ∈ counterexampleInitData ε δ hε, o.point = 0 :=
      ⟨counterexampleInitObs ε δ hε, List.mem_singleton_self _, rfl⟩
    simp [hex]
  · have hnex : ¬ ∃ o ∈ counterexampleInitData ε δ hε, o.point = x := by
      rintro ⟨o, ho, hpt⟩
      simp only [counterexampleInitData, List.mem_singleton] at ho
      subst ho; exact hx0 hpt.symm
    simp [hnex, initialArmEI]

/-- At the initial dataset $\mathcal{D}_0$, `posteriorArmEIPUC` agrees with `initialArmEIPUC`. -/
theorem posteriorArmEIPUC_counterexampleInitData (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (x : CounterexampleArm ε δ) :
    posteriorArmEIPUC (armStdDev ε δ σLow) (armCost ε δ) (counterexampleInitData ε δ hε) x =
      initialArmEIPUC ε δ σLow x := by
  unfold posteriorArmEIPUC
  have hu : datasetUtility (counterexampleInitData ε δ hε) = 0 := by
    change datasetUtility [counterexampleInitObs ε δ hε] = 0; rw [datasetUtility_singleton]; rfl
  rw [hu]
  by_cases hx0 : x = 0
  · subst hx0
    have hex : ∃ o ∈ counterexampleInitData ε δ hε, o.point = 0 :=
      ⟨counterexampleInitObs ε δ hε, List.mem_singleton_self _, rfl⟩
    simp only [hex, ↓reduceIte, initialArmEIPUC, armStdDev_zero]
    rw [eiPucExpectation_knownCost 0 0 le_rfl (armCost_pos hε hδ 0),
      maxExpectedImprovement_zero, sub_self, max_self, zero_div]
  · have hnex : ¬ ∃ o ∈ counterexampleInitData ε δ hε, o.point = x := by
      rintro ⟨o, ho, hpt⟩
      simp only [counterexampleInitData, List.mem_singleton] at ho
      subst ho; exact hx0 hpt.symm
    simp [hnex, initialArmEIPUC]

/-- In the EI instance ($\sigma_{\mathrm{low}} = 1 - \varepsilon$ with $0 < \varepsilon < 1$),
the high-cost arm $K + 1$ has strictly larger initial EI score than every other arm
$x \ne K + 1$. -/
theorem initialArmEI_lt_highCostArm_of_ne {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {x : CounterexampleArm ε δ} (hx : x ≠ Fin.last (lowCostArmCount ε δ + 1)) :
    initialArmEI ε δ (1 - ε) x <
      initialArmEI ε δ (1 - ε) (Fin.last (lowCostArmCount ε δ + 1)) := by
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [initialArmEI_highCostArm]
  by_cases hx0 : x = 0
  · subst hx0; rw [initialArmEI_zero]; exact hpos
  · have hσ : armStdDev ε δ (1 - ε) x = 1 - ε := by rw [armStdDev_def]; simp [hx0, hx]
    rw [initialArmEI, hσ, maxExpectedImprovement_zero_zero (by linarith)]; nlinarith

/-- In the EI-PUC instance ($\sigma_{\mathrm{low}} = \varepsilon > 0$, $\delta > 0$), every
low-cost arm $x \in \{1, \dots, K\}$ has initial EI-PUC score $(2\pi)^{-1/2}$, strictly exceeding
the high-cost arm's score $(2\pi)^{-1/2} / (1 + \delta)$. -/
theorem initialArmEIPUC_highCostArm_lt_lowCostArm {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (i : Fin (lowCostArmCount ε δ)) :
    initialArmEIPUC ε δ ε (Fin.last (lowCostArmCount ε δ + 1)) <
      initialArmEIPUC ε δ ε (lowCostArm ε δ i) := by
  rw [initialArmEIPUC, initialArmEIPUC, armStdDev_highCostArm, armCost_highCostArm,
    armStdDev_lowCostArm, armCost_lowCostArm]
  exact eiPucExpectation_highVarianceArm_lt_lowVarianceArm hε hδ

/-- A policy $\pi$ is a greedy Expected Improvement (EI) policy for independent zero-mean Gaussian
standard deviations `σ` if at every step $n$ and observation dataset $\mathcal{D}$,
$\pi_n(\mathcal{D})$ maximizes `posteriorArmEI σ D` over all arms. -/
def IsEIPolicy {X : Type*} (σ : X → ℝ) (π : Policy X) : Prop :=
  ∀ (n : ℕ) (D : List (Observation X)) (x : X),
    posteriorArmEI σ D x ≤ posteriorArmEI σ D (π n D)

/-- A policy $\pi$ is a budget-feasible greedy EI-PUC policy for `(σ, c, B)` if at every step $n$
and dataset $\mathcal{D}$ admitting at least one budget-feasible arm ($s(\mathcal{D}) + c(x) \le
B$), $\pi_n(\mathcal{D})$ is budget-feasible and maximizes `posteriorArmEIPUC σ c D` among all
budget-feasible arms (matching Supplement Section 1, line 22). -/
def IsFeasibleEIPUCPolicy {X : Type*} (σ c : X → ℝ) (B : ℝ) (π : Policy X) : Prop :=
  ∀ (n : ℕ) (D : List (Observation X)),
    (∃ x : X, datasetCost D + c x ≤ B) →
    datasetCost D + c (π n D) ≤ B ∧
    ∀ x : X, datasetCost D + c x ≤ B →
      posteriorArmEIPUC σ c D x ≤ posteriorArmEIPUC σ c D (π n D)

/-- A policy $\pi$ is an unconstrained greedy EI-PUC policy for `(σ, c)` if at every step $n$ and
dataset $\mathcal{D}$, $\pi_n(\mathcal{D})$ maximizes `posteriorArmEIPUC σ c D` over all arms. -/
def IsEIPUCPolicy {X : Type*} (σ c : X → ℝ) (π : Policy X) : Prop :=
  ∀ (n : ℕ) (D : List (Observation X)) (x : X),
    posteriorArmEIPUC σ c D x ≤ posteriorArmEIPUC σ c D (π n D)

/-- Enumeration of the two standard greedy baseline methods analyzed in Section 3.2:
cost-agnostic Expected Improvement (`ei`) and Expected Improvement per Unit of Cost (`eiPuc`). -/
inductive BaselineMethod
  /-- Cost-agnostic Expected Improvement (EI). -/
  | ei
  /-- Expected Improvement per Unit of Cost (EI-PUC). -/
  | eiPuc
  deriving DecidableEq, Repr

/-- Policy satisfaction predicate associating each `BaselineMethod` with its exact greedy
acquisition rule (`IsEIPolicy` for `.ei` and `IsFeasibleEIPUCPolicy` for `.eiPuc`). -/
def IsBaselinePolicy (m : BaselineMethod) {X : Type*}
    (σ c : X → ℝ) (B : ℝ) (π : Policy X) : Prop :=
  match m with
  | .ei => IsEIPolicy σ π
  | .eiPuc => IsFeasibleEIPUCPolicy σ c B π

/-- `IsBaselinePolicy .ei` reduces to `IsEIPolicy`. -/
@[simp, grind =]
theorem isBaselinePolicy_ei {X : Type*} (σ c : X → ℝ) (B : ℝ) (π : Policy X) :
    IsBaselinePolicy .ei σ c B π ↔ IsEIPolicy σ π := Iff.rfl

/-- `IsBaselinePolicy .eiPuc` reduces to `IsFeasibleEIPUCPolicy`. -/
@[simp, grind =]
theorem isBaselinePolicy_eiPuc {X : Type*} (σ c : X → ℝ) (B : ℝ) (π : Policy X) :
    IsBaselinePolicy .eiPuc σ c B π ↔ IsFeasibleEIPUCPolicy σ c B π := Iff.rfl

/-! ### Section 3: Canonical Least-Index Argmax Policies -/

/-- Least-index maximizer of `score : Fin M → ℝ` over `{x : Fin M | P x}`, defaulting to `0`
when no element satisfies `P`. -/
noncomputable def leastArgmaxFin {M : ℕ} [NeZero M] (score : Fin M → ℝ) (P : Fin M → Prop) :
    Fin M :=
  let : DecidablePred P := Classical.decPred P
  let S : Finset (Fin M) := Finset.univ.filter P
  if hS : S.Nonempty then
    let mVal : ℝ := S.sup' hS score
    let T : Finset (Fin M) := S.filter (fun x ↦ score x = mVal)
    have hT : T.Nonempty := by
      obtain ⟨x, hxS, hxEq⟩ := Finset.exists_mem_eq_sup' hS score
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxEq.symm⟩⟩
    T.min' hT
  else
    0

/-- Whenever `∃ x, P x`, `leastArgmaxFin score P` satisfies `P` and maximizes `score` over `P`. -/
private lemma leastArgmaxFin_spec {M : ℕ} [NeZero M] (score : Fin M → ℝ) (P : Fin M → Prop)
    (hP : ∃ x : Fin M, P x) :
    P (leastArgmaxFin score P) ∧ ∀ x : Fin M, P x → score x ≤ score (leastArgmaxFin score P) := by
  let : DecidablePred P := Classical.decPred P
  unfold leastArgmaxFin
  dsimp only
  set S : Finset (Fin M) := Finset.univ.filter P
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  split_ifs with hS'
  · set mVal : ℝ := S.sup' hS' score
    set T : Finset (Fin M) := S.filter (fun x ↦ score x = mVal)
    have hT : T.Nonempty := by
      obtain ⟨x, hxS, hxEq⟩ := Finset.exists_mem_eq_sup' hS' score
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxEq.symm⟩⟩
    have hmem : T.min' hT ∈ T := Finset.min'_mem T hT
    have hmemS : T.min' hT ∈ S := (Finset.mem_filter.mp hmem).1
    have heq : score (T.min' hT) = mVal := (Finset.mem_filter.mp hmem).2
    refine ⟨(Finset.mem_filter.mp hmemS).2, fun x hx ↦ ?_⟩
    rw [heq]
    exact Finset.le_sup' score (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  · exact (hS' hS).elim

/-- Uniqueness characterization of `leastArgmaxFin`: if `x₀` satisfies `P`, maximizes `score`
over `P`, and strictly beats every feasible `x < x₀`, then `leastArgmaxFin score P = x₀`. -/
private lemma leastArgmaxFin_eq_of {M : ℕ} [NeZero M] (score : Fin M → ℝ) (P : Fin M → Prop)
    {x₀ : Fin M} (hx₀ : P x₀) (hmax : ∀ x, P x → score x ≤ score x₀)
    (hlt : ∀ x, P x → x < x₀ → score x < score x₀) :
    leastArgmaxFin score P = x₀ := by
  let : DecidablePred P := Classical.decPred P
  unfold leastArgmaxFin
  dsimp only
  set S : Finset (Fin M) := Finset.univ.filter P
  have hS : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  split_ifs with hS'
  · set mVal : ℝ := S.sup' hS' score
    have hmVal : mVal = score x₀ := le_antisymm
      (Finset.sup'_le hS' score fun x hx ↦ hmax x (Finset.mem_filter.mp hx).2)
      (Finset.le_sup' score (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩))
    set T : Finset (Fin M) := S.filter (fun x ↦ score x = mVal)
    have hT : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩, hmVal.symm⟩⟩
    apply le_antisymm
    · exact Finset.min'_le T x₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩, hmVal.symm⟩)
    · refine Finset.le_min' T hT x₀ fun y hy ↦ ?_
      have hyP : P y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hyEq : score y = score x₀ := (Finset.mem_filter.mp hy).2.trans hmVal
      by_contra hnot
      push Not at hnot
      exact (ne_of_lt (hlt y hyP hnot)) hyEq
  · exact (hS' hS).elim

/-- Canonical greedy Expected Improvement policy on `Fin M` selecting the least-index maximizer
of `posteriorArmEI σ D` at every step. -/
noncomputable def greedyEIPolicy {M : ℕ} [NeZero M] (σ : Fin M → ℝ) : Policy (Fin M) :=
  fun _ D ↦ leastArgmaxFin (posteriorArmEI σ D) (fun _ ↦ True)

/-- `greedyEIPolicy σ` satisfies `IsEIPolicy σ` on every step and dataset. -/
theorem isEIPolicy_greedyEIPolicy {M : ℕ} [NeZero M] (σ : Fin M → ℝ) :
    IsEIPolicy σ (greedyEIPolicy σ) := fun _ D x ↦
  (leastArgmaxFin_spec (posteriorArmEI σ D) (fun _ ↦ True) ⟨0, trivial⟩).2 x trivial

/-- Canonical budget-feasible greedy EI-PUC policy on `Fin M` selecting the least-index
budget-feasible maximizer of `posteriorArmEIPUC σ c D` at every step. -/
noncomputable def canonicalFeasibleEIPUCPolicy {M : ℕ} [NeZero M]
    (σ c : Fin M → ℝ) (B : ℝ) : Policy (Fin M) :=
  fun _ D ↦ leastArgmaxFin (posteriorArmEIPUC σ c D) (fun x ↦ datasetCost D + c x ≤ B)

/-- `canonicalFeasibleEIPUCPolicy σ c B` satisfies `IsFeasibleEIPUCPolicy σ c B` on every step
and dataset. -/
theorem isFeasibleEIPUCPolicy_canonicalFeasibleEIPUCPolicy {M : ℕ} [NeZero M]
    (σ c : Fin M → ℝ) (B : ℝ) :
    IsFeasibleEIPUCPolicy σ c B (canonicalFeasibleEIPUCPolicy σ c B) := fun _ D hfeas ↦
  leastArgmaxFin_spec (posteriorArmEIPUC σ c D) (fun x ↦ datasetCost D + c x ≤ B) hfeas

/-! ### Section 4: Benchmark Policies and Exact Value Evaluations -/

/-- Policy that always queries the high-variance, high-cost arm $x = K + 1$. -/
noncomputable def measureHighArmPolicy (ε δ : ℝ) : Policy (CounterexampleArm ε δ) :=
  fun _ _ ↦ Fin.last (lowCostArmCount ε δ + 1)

/-- Policy that sequentially measures the distinct low-variance, low-cost arms
$x = 1, 2, \dots, K$ at steps $n = 0, 1, \dots, K - 1$ (and defaults to arm $0$ thereafter). -/
noncomputable def measureLowArmsPolicy (ε δ : ℝ) : Policy (CounterexampleArm ε δ) :=
  fun n _ ↦ if h : n < lowCostArmCount ε δ then ⟨n + 1, by omega⟩ else 0

/-- At every step $n$, `measureLowArmsPolicy ε δ` selects an arm distinct from the high-cost arm
$K + 1$. -/
theorem measureLowArmsPolicy_ne_highCostArm (ε δ : ℝ) (n : ℕ)
    (D : List (Observation (CounterexampleArm ε δ))) :
    measureLowArmsPolicy ε δ n D ≠ Fin.last (lowCostArmCount ε δ + 1) := by
  unfold measureLowArmsPolicy; split_ifs with h
  · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · simp

/-- Every policy value on `counterexampleBOInstance ε δ σLow hε hδ` is bounded above by the first
absolute moment $\int \sum_{x \in \mathbb{X}} |\omega(x)|\,\mathrm{d}p(\omega)$. -/
private lemma counterexampleBOInstance_policyValue_le_integral_sum_abs
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (π : Policy (CounterexampleArm ε δ)) :
    (counterexampleBOInstance ε δ σLow hε hδ).policyValue π ≤
      ∫ ω : CounterexampleArm ε δ → ℝ, (∑ x : CounterexampleArm ε δ, |ω x|)
        ∂(counterexamplePrior ε δ σLow) := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hint_bound : Integrable
      (fun ω : CounterexampleArm ε δ → ℝ ↦ ∑ x : CounterexampleArm ε δ, |ω x|)
      (counterexamplePrior ε δ σLow) := by
    refine integrable_finsetSum Finset.univ fun x _ ↦ ?_
    have hmp := measurePreserving_eval
      (fun y : CounterexampleArm ε δ ↦
        gaussianReal 0 ⟨(armStdDev ε δ σLow y) ^ 2, sq_nonneg _⟩) x
    have habs := TauCeti.Probability.integrable_abs_gaussianReal 0
      ⟨(armStdDev ε δ σLow x) ^ 2, sq_nonneg _⟩
    exact (hmp.integrable_comp habs.aestronglyMeasurable).mpr habs
  have hbound_nonneg : 0 ≤ ∫ ω : CounterexampleArm ε δ → ℝ,
      (∑ x : CounterexampleArm ε δ, |ω x|) ∂(counterexamplePrior ε δ σLow) :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (ω x)
  have hinit_ne : P.initData ≠ [] := List.cons_ne_nil _ _
  have htraj_le : ∀ (ω : CounterexampleArm ε δ → ℝ) (k : ℕ),
      datasetUtility (P.trajectory π ω k) ≤ ∑ x : CounterexampleArm ε δ, |ω x| := by
    intro ω k; induction k with
    | zero =>
        rw [BOInstance.trajectory_zero, counterexampleBOInstance_initData_utility]
        exact Finset.sum_nonneg fun x _ ↦ abs_nonneg (ω x)
    | succ k ih =>
        have hne : P.trajectory π ω k ≠ [] := P.trajectory_ne_nil hinit_ne π ω k
        rw [BOInstance.trajectory_succ, datasetUtility_append_singleton_of_ne_nil hne]
        refine max_le ih ?_; rw [BOInstance.obsAt_objective]
        change ω (π k (P.trajectory π ω k)) ≤ ∑ x : CounterexampleArm ε δ, |ω x|
        exact (le_abs_self _).trans
          (Finset.single_le_sum (f := fun x : CounterexampleArm ε δ ↦ |ω x|)
            (fun x _ ↦ abs_nonneg (ω x)) (Finset.mem_univ _))
  rw [BOInstance.policyValue_def]; split_ifs with hB
  · refine integral_mono_of_nonneg
      (ae_of_all _ fun ω ↦ sub_nonneg.mpr (P.initData_utility_le_trajectory hinit_ne π ω _))
      hint_bound (ae_of_all _ fun ω ↦ ?_)
    simp only [counterexampleBOInstance_initData_utility, sub_zero]
    exact htraj_le ω (P.trajStoppingTime π ω)
  · exact hbound_nonneg

/-- The range of policy values on `counterexampleBOInstance ε δ σLow hε hδ` is bounded above. -/
theorem counterexampleBOInstance_bddAbove_range_policyValue
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    BddAbove (Set.range (counterexampleBOInstance ε δ σLow hε hδ).policyValue) := by
  refine ⟨∫ ω : CounterexampleArm ε δ → ℝ, (∑ x : CounterexampleArm ε δ, |ω x|)
    ∂(counterexamplePrior ε δ σLow), ?_⟩
  rintro _ ⟨π, rfl⟩
  exact counterexampleBOInstance_policyValue_le_integral_sum_abs ε δ σLow hε hδ π

/-- Cumulative cost along the trajectory of `measureHighArmPolicy` at step $k$:
$s(\mathcal{D}_k) = \varepsilon + k (1 + \delta)$. -/
theorem counterexampleBOInstance_datasetCost_measureHighArmPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ) (k : ℕ) :
    datasetCost
      ((counterexampleBOInstance ε δ σLow hε hδ).trajectory (measureHighArmPolicy ε δ) ω k) =
      ε + (k : ℝ) * (1 + δ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [BOInstance.trajectory_succ, datasetCost_append, ih, datasetCost_singleton,
        BOInstance.obsAt_cost]
      change ε + (k : ℝ) * (1 + δ) +
        armCost ε δ (Fin.last (lowCostArmCount ε δ + 1)) = ε + ((k + 1 : ℕ) : ℝ) * (1 + δ)
      rw [armCost_highCostArm]; push_cast; ring

/-- Under `measureHighArmPolicy`, the budget stopping time $N_B$ is identically $1$ for every
realization $\omega$. -/
theorem counterexampleBOInstance_trajStoppingTime_measureHighArmPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ) :
    (counterexampleBOInstance ε δ σLow hε hδ).trajStoppingTime
      (measureHighArmPolicy ε δ) ω = 1 := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hmin : ∀ ω' x, min ε (1 + δ) ≤ P.cost ω' x := by
    intro _ x; dsimp [P, counterexampleBOInstance, armCost]; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hcmin : 0 < min ε (1 + δ) := lt_min hε (by linarith)
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ σLow hε hδ
  have hiff := P.le_trajStoppingTime_iff_datasetCost_le hcmin hmin hB (measureHighArmPolicy ε δ) ω
  have hge1 : 1 ≤ P.trajStoppingTime (measureHighArmPolicy ε δ) ω := by
    rw [hiff 1, counterexampleBOInstance_datasetCost_measureHighArmPolicy]
    dsimp [P, counterexampleBOInstance]; push_cast; linarith
  have hnot2 : ¬ (2 ≤ P.trajStoppingTime (measureHighArmPolicy ε δ) ω) := by
    rw [hiff 2, counterexampleBOInstance_datasetCost_measureHighArmPolicy]
    dsimp [P, counterexampleBOInstance]; norm_num; linarith
  exact le_antisymm (Nat.le_of_lt_succ (not_le.mp hnot2)) hge1

/-- Under `measureHighArmPolicy`, the expected utility gain is
$V^{\pi_{\mathrm{high}}}(\mathcal{D}_0) = \mathbb{E}[Z^+] = (2\pi)^{-1/2}$. -/
theorem counterexampleBOInstance_policyValue_measureHighArmPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (counterexampleBOInstance ε δ σLow hε hδ).policyValue (measureHighArmPolicy ε δ) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ σLow hε hδ
  rw [BOInstance.policyValue_def, ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
  have hcongr :
      (fun ω : CounterexampleArm ε δ → ℝ ↦
        datasetUtility (P.trajectory (measureHighArmPolicy ε δ) ω
          (P.trajStoppingTime (measureHighArmPolicy ε δ) ω)) - datasetUtility P.initData) =
      fun ω : CounterexampleArm ε δ → ℝ ↦ max (ω (Fin.last (lowCostArmCount ε δ + 1)) - 0) 0 := by
    ext ω
    rw [counterexampleBOInstance_trajStoppingTime_measureHighArmPolicy,
      counterexampleBOInstance_initData_utility, sub_zero,
      BOInstance.trajectory_succ, BOInstance.trajectory_zero]
    have hne : P.initData ≠ [] := by simp [P, counterexampleBOInstance, counterexampleInitData]
    rw [datasetUtility_append_singleton_of_ne_nil hne,
      counterexampleBOInstance_initData_utility, BOInstance.obsAt_objective]
    change max 0 (ω (Fin.last (lowCostArmCount ε δ + 1))) =
      max (ω (Fin.last (lowCostArmCount ε δ + 1)) - 0) 0
    rw [sub_zero, max_comm]
  rw [hcongr]
  have hmp : MeasurePreserving (Function.eval (Fin.last (lowCostArmCount ε δ + 1)))
      (counterexamplePrior ε δ σLow)
      (gaussianReal 0 ⟨(armStdDev ε δ σLow (Fin.last (lowCostArmCount ε δ + 1))) ^ 2,
        sq_nonneg _⟩) :=
    measurePreserving_eval
      (fun x : CounterexampleArm ε δ ↦
        gaussianReal 0 ⟨(armStdDev ε δ σLow x) ^ 2, sq_nonneg _⟩)
      (Fin.last (lowCostArmCount ε δ + 1))
  change (∫ ω : CounterexampleArm ε δ → ℝ,
      max (ω (Fin.last (lowCostArmCount ε δ + 1)) - 0) 0
      ∂(counterexamplePrior ε δ σLow)) = (Real.sqrt (2 * Real.pi))⁻¹
  have hmap : (∫ ω : CounterexampleArm ε δ → ℝ,
      max (ω (Fin.last (lowCostArmCount ε δ + 1)) - 0) 0 ∂(counterexamplePrior ε δ σLow)) =
      ∫ y : ℝ, max (y - 0) 0
        ∂(gaussianReal 0 ⟨(armStdDev ε δ σLow (Fin.last (lowCostArmCount ε δ + 1))) ^ 2,
          sq_nonneg _⟩) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [hmap, armStdDev_highCostArm, integral_max_sub_gaussianReal 0 0 zero_le_one,
    maxExpectedImprovement_zero_zero zero_lt_one, one_mul]

/-- **Universal Exact Value of Every Greedy EI Policy** (Supplement Section 1, Part 2): on
`counterexampleBOInstance ε δ (1 - ε) hε hδ` ($0 < \varepsilon < 1$, $\delta > 0$), **every**
greedy EI policy $\pi$ (`IsEIPolicy`) evaluates the high-cost arm $K + 1$ at step `0`, exhausts
the budget at $N_B = 1$, and achieves $V^\pi(\mathcal{D}_0) = (2\pi)^{-1/2}$. -/
theorem counterexampleBOInstance_policyValue_of_isEIPolicy
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    {π : Policy (CounterexampleArm ε δ)}
    (hπ : IsEIPolicy (armStdDev ε δ (1 - ε)) π) :
    (counterexampleBOInstance ε δ (1 - ε) hε hδ).policyValue π =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  let P := counterexampleBOInstance ε δ (1 - ε) hε hδ
  have hstep0 : π 0 P.initData = Fin.last (lowCostArmCount ε δ + 1) := by
    by_contra hne
    have hlt := initialArmEI_lt_highCostArm_of_ne (δ := δ) hε hε1 hne
    have hmax := hπ 0 P.initData (Fin.last (lowCostArmCount ε δ + 1))
    change posteriorArmEI (armStdDev ε δ (1 - ε)) (counterexampleInitData ε δ hε)
        (Fin.last (lowCostArmCount ε δ + 1)) ≤
      posteriorArmEI (armStdDev ε δ (1 - ε)) (counterexampleInitData ε δ hε) (π 0 P.initData)
      at hmax
    rw [posteriorArmEI_counterexampleInitData, posteriorArmEI_counterexampleInitData] at hmax
    linarith
  have hmin : ∀ ω' x, min ε (1 + δ) ≤ P.cost ω' x := by
    intro _ x; dsimp [P, counterexampleBOInstance, armCost]; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hcmin : 0 < min ε (1 + δ) := lt_min hε (by linarith)
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ (1 - ε) hε hδ
  have hstop : ∀ ω, P.trajStoppingTime π ω = 1 := fun ω ↦ by
    have hiff := P.le_trajStoppingTime_iff_datasetCost_le hcmin hmin hB π ω
    have hcost1 : datasetCost (P.trajectory π ω 1) = ε + (1 + δ) := by
      rw [BOInstance.trajectory_succ, BOInstance.trajectory_zero, hstep0, datasetCost_append,
        counterexampleBOInstance_initData_cost, datasetCost_singleton, BOInstance.obsAt_cost]
      change ε + armCost ε δ (Fin.last (lowCostArmCount ε δ + 1)) = ε + (1 + δ)
      rw [armCost_highCostArm]
    have hge1 : 1 ≤ P.trajStoppingTime π ω := by
      rw [hiff 1, hcost1]; dsimp [P, counterexampleBOInstance]; linarith
    have hnot2 : ¬ (2 ≤ P.trajStoppingTime π ω) := by
      rw [hiff 2, BOInstance.trajectory_succ, datasetCost_append, hcost1, datasetCost_singleton,
        BOInstance.obsAt_cost]
      have hpos := P.cost_pos ω (π 1 (P.trajectory π ω 1))
      dsimp [P, counterexampleBOInstance] at hpos ⊢; linarith
    exact le_antisymm (Nat.le_of_lt_succ (not_le.mp hnot2)) hge1
  have hEq : P.policyValue π = P.policyValue (measureHighArmPolicy ε δ) := by
    rw [BOInstance.policyValue_def, BOInstance.policyValue_def,
      ite_eq_left_iff.mpr (fun h ↦ (h hB).elim), ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hstop ω, counterexampleBOInstance_trajStoppingTime_measureHighArmPolicy,
      BOInstance.trajectory_succ, BOInstance.trajectory_zero, hstep0,
      BOInstance.trajectory_succ, BOInstance.trajectory_zero]
    rfl
  rw [hEq, counterexampleBOInstance_policyValue_measureHighArmPolicy]

/-- The optimal value $V^*(\mathcal{D}_0)$ of `counterexampleBOInstance` is at least
$\mathbb{E}[Z^+] = (2\pi)^{-1/2}$. -/
theorem inv_sqrt_two_pi_le_counterexampleBOInstance_optimalValue
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (Real.sqrt (2 * Real.pi))⁻¹ ≤ (counterexampleBOInstance ε δ σLow hε hδ).optimalValue := by
  rw [← counterexampleBOInstance_policyValue_measureHighArmPolicy ε δ σLow hε hδ]
  exact (counterexampleBOInstance ε δ σLow hε hδ).le_optimalValue
    ((counterexampleBOInstance_bddAbove_range_policyValue ε δ σLow hε hδ).mono
      (by rintro _ ⟨π, rfl⟩; exact ⟨π.1, rfl⟩))
    (isMeasurablePolicy_const _)

/-- Cumulative cost along the trajectory of `measureLowArmsPolicy` at step $k$:
$s(\mathcal{D}_k) = \varepsilon + k \varepsilon$. -/
theorem counterexampleBOInstance_datasetCost_measureLowArmsPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ) (k : ℕ) :
    datasetCost
      ((counterexampleBOInstance ε δ σLow hε hδ).trajectory (measureLowArmsPolicy ε δ) ω k) =
      ε + (k : ℝ) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [BOInstance.trajectory_succ, datasetCost_append, ih, datasetCost_singleton,
        BOInstance.obsAt_cost]
      have hne := measureLowArmsPolicy_ne_highCostArm ε δ k
        ((counterexampleBOInstance ε δ σLow hε hδ).trajectory (measureLowArmsPolicy ε δ) ω k)
      change ε + (k : ℝ) * ε +
        armCost ε δ (measureLowArmsPolicy ε δ k _) = ε + ((k + 1 : ℕ) : ℝ) * ε
      rw [armCost_of_ne_highCostArm hne]; push_cast; ring

/-- Under `measureLowArmsPolicy`, the budget stopping time $N_B$ is identically
$N = \lfloor (1 + \delta) / \varepsilon \rfloor$ for every realization $\omega$. -/
theorem counterexampleBOInstance_trajStoppingTime_measureLowArmsPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ) :
    (counterexampleBOInstance ε δ σLow hε hδ).trajStoppingTime
      (measureLowArmsPolicy ε δ) ω = budgetedLowCostSteps ε δ := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hmin : ∀ ω' x, min ε (1 + δ) ≤ P.cost ω' x := by
    intro _ x; dsimp [P, counterexampleBOInstance, armCost]; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hcmin : 0 < min ε (1 + δ) := lt_min hε (by linarith)
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ σLow hε hδ
  have hiff := P.le_trajStoppingTime_iff_datasetCost_le hcmin hmin hB (measureLowArmsPolicy ε δ) ω
  have hgeN : budgetedLowCostSteps ε δ ≤ P.trajStoppingTime (measureLowArmsPolicy ε δ) ω := by
    rw [hiff (budgetedLowCostSteps ε δ),
      counterexampleBOInstance_datasetCost_measureLowArmsPolicy]
    dsimp [P, counterexampleBOInstance]; linarith [cast_budgetedLowCostSteps_mul_le hε hδ]
  have hnotSucc :
      ¬ (budgetedLowCostSteps ε δ + 1 ≤ P.trajStoppingTime (measureLowArmsPolicy ε δ) ω) := by
    rw [hiff (budgetedLowCostSteps ε δ + 1),
      counterexampleBOInstance_datasetCost_measureLowArmsPolicy]
    dsimp [P, counterexampleBOInstance]
    linarith [lt_cast_budgetedLowCostSteps_add_one_mul (δ := δ) hε]
  exact le_antisymm (Nat.le_of_lt_succ (not_le.mp hnotSucc)) hgeN

/-- Embedding of the $N = \lfloor (1 + \delta)/\varepsilon \rfloor$ budget-feasible low-cost steps
into $\mathbb{X} = \mathrm{Fin}(K + 2)$ via $i \mapsto i + 1$. -/
noncomputable def lowArmEmbedding (ε δ : ℝ) :
    Fin (budgetedLowCostSteps ε δ) ↪ CounterexampleArm ε δ where
  toFun i := ⟨i.1 + 1, by have := budgetedLowCostSteps_le_lowCostArmCount ε δ; omega⟩
  inj' := by intro i j hij; ext; have hval := congrArg Fin.val hij; dsimp at hval; omega

/-- Embedding of all $K = \lceil (1 + \delta)/\varepsilon \rceil$ low-cost arms into
$\mathbb{X} = \mathrm{Fin}(K + 2)$ via $i \mapsto i + 1$. -/
noncomputable def allLowArmEmbedding (ε δ : ℝ) :
    Fin (lowCostArmCount ε δ) ↪ CounterexampleArm ε δ where
  toFun := lowCostArm ε δ
  inj' := by
    intro i j hij; ext
    have hval := congrArg Fin.val hij
    rw [lowCostArm_val, lowCostArm_val] at hval; omega

/-- At every embedded low-cost index `lowArmEmbedding ε δ i`, `armStdDev` equals
$\sigma_{\mathrm{low}}$. -/
@[simp, grind =]
theorem armStdDev_lowArmEmbedding (ε δ σLow : ℝ) (i : Fin (budgetedLowCostSteps ε δ)) :
    armStdDev ε δ σLow (lowArmEmbedding ε δ i) = σLow := by
  have hle := budgetedLowCostSteps_le_lowCostArmCount ε δ
  have hEq : lowArmEmbedding ε δ i = lowCostArm ε δ ⟨i.1, by omega⟩ := by
    rw [lowCostArm_def]; rfl
  rw [hEq, armStdDev_lowCostArm]

/-- Characterization of observations in the trajectory of `measureLowArmsPolicy` at any step
$k \le K$. -/
private lemma mem_trajectory_measureLowArmsPolicy_iff
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ)
    {k : ℕ} (hk : k ≤ lowCostArmCount ε δ) (o : Observation (CounterexampleArm ε δ)) :
    o ∈ (counterexampleBOInstance ε δ σLow hε hδ).trajectory (measureLowArmsPolicy ε δ) ω k ↔
      o = counterexampleInitObs ε δ hε ∨
        ∃ (m : ℕ) (hm : m < k),
          o = (counterexampleBOInstance ε δ σLow hε hδ).obsAt ω ⟨m + 1, by omega⟩ := by
  induction k with
  | zero => simp [counterexampleBOInstance, counterexampleInitData]
  | succ k ih =>
      rw [BOInstance.trajectory_succ, List.mem_append, List.mem_singleton, ih (by omega)]
      have hpol : measureLowArmsPolicy ε δ k
          ((counterexampleBOInstance ε δ σLow hε hδ).trajectory
            (measureLowArmsPolicy ε δ) ω k) = ⟨k + 1, by omega⟩ := by
        have hlt : k < lowCostArmCount ε δ := by omega
        simp [measureLowArmsPolicy, hlt]
      rw [hpol]
      constructor
      · rintro ((rfl | ⟨m, hm, rfl⟩) | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨m, by omega, rfl⟩
        · exact Or.inr ⟨k, by omega, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact Or.inl (Or.inr ⟨m, hlt, rfl⟩)
          · exact Or.inr rfl

/-- At the stopping time $N = \lfloor (1 + \delta)/\varepsilon \rfloor$, the terminal utility
$u(\mathcal{D}_N)$ along `measureLowArmsPolicy` equals
$\max\{0, \omega(1), \dots, \omega(N)\}$. -/
theorem counterexampleBOInstance_datasetUtility_measureLowArmsPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (ω : CounterexampleArm ε δ → ℝ) :
    datasetUtility
      ((counterexampleBOInstance ε δ σLow hε hδ).trajectory (measureLowArmsPolicy ε δ) ω
        (budgetedLowCostSteps ε δ)) =
      maxZeroCoord (budgetedLowCostSteps ε δ) (fun i ↦ ω (lowArmEmbedding ε δ i)) := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hne : P.trajectory (measureLowArmsPolicy ε δ) ω (budgetedLowCostSteps ε δ) ≠ [] :=
    P.trajectory_ne_nil (by simp [P, counterexampleBOInstance, counterexampleInitData]) _ _ _
  have hleK := budgetedLowCostSteps_le_lowCostArmCount ε δ
  have hiff : ∀ c : ℝ,
      datasetUtility (P.trajectory (measureLowArmsPolicy ε δ) ω (budgetedLowCostSteps ε δ)) ≤ c ↔
        maxZeroCoord (budgetedLowCostSteps ε δ) (fun i ↦ ω (lowArmEmbedding ε δ i)) ≤ c := by
    intro c; rw [datasetUtility_le_iff hne, maxZeroCoord_le_iff]
    constructor
    · intro hall; refine ⟨?_, fun i ↦ ?_⟩
      · have h0 := hall (counterexampleInitObs ε δ hε)
          ((mem_trajectory_measureLowArmsPolicy_iff ε δ σLow hε hδ ω hleK _).mpr (Or.inl rfl))
        simpa [counterexampleInitObs] using h0
      · have hi := hall (P.obsAt ω (lowArmEmbedding ε δ i))
          ((mem_trajectory_measureLowArmsPolicy_iff ε δ σLow hε hδ ω hleK _).mpr
            (Or.inr ⟨i.1, i.2, rfl⟩))
        rw [BOInstance.obsAt_objective] at hi; exact hi
    · rintro ⟨h0, hcoord⟩ o ho
      rcases (mem_trajectory_measureLowArmsPolicy_iff ε δ σLow hε hδ ω hleK o).mp ho with
        rfl | ⟨m, hm, rfl⟩
      · simpa [counterexampleInitObs] using h0
      · rw [BOInstance.obsAt_objective]; exact hcoord ⟨m, hm⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Pushforward of `counterexamplePrior ε δ σLow` under restriction to the first
$N = \lfloor (1 + \delta)/\varepsilon \rfloor$ low-cost arms is
`iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow`. -/
private lemma measurePreserving_lowArmEmbedding_counterexamplePrior (ε δ σLow : ℝ) :
    MeasurePreserving (fun (ω : CounterexampleArm ε δ → ℝ) ↦ fun i ↦ ω (lowArmEmbedding ε δ i))
      (counterexamplePrior ε δ σLow) (iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun x : CounterexampleArm ε δ ↦
      gaussianReal 0 ⟨(armStdDev ε δ σLow x) ^ 2, sq_nonneg _⟩) (lowArmEmbedding ε δ)
  have heq : (Measure.pi fun i : Fin (budgetedLowCostSteps ε δ) ↦
      gaussianReal 0 ⟨(armStdDev ε δ σLow (lowArmEmbedding ε δ i)) ^ 2, sq_nonneg _⟩) =
      iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow := by
    rw [iidGaussianMeasure_def]; congr with i; simp
  rwa [heq] at hmp

/-- Pushforward of `counterexamplePrior ε δ σLow` under restriction to all
$K = \lceil (1 + \delta)/\varepsilon \rceil$ low-cost arms is
`iidGaussianMeasure (lowCostArmCount ε δ) σLow`. -/
private lemma measurePreserving_allLowArmEmbedding_counterexamplePrior (ε δ σLow : ℝ) :
    MeasurePreserving (fun (ω : CounterexampleArm ε δ → ℝ) ↦ fun i ↦ ω (lowCostArm ε δ i))
      (counterexamplePrior ε δ σLow) (iidGaussianMeasure (lowCostArmCount ε δ) σLow) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun x : CounterexampleArm ε δ ↦
      gaussianReal 0 ⟨(armStdDev ε δ σLow x) ^ 2, sq_nonneg _⟩) (allLowArmEmbedding ε δ)
  have heq : (Measure.pi fun i : Fin (lowCostArmCount ε δ) ↦
      gaussianReal 0 ⟨(armStdDev ε δ σLow (allLowArmEmbedding ε δ i)) ^ 2, sq_nonneg _⟩) =
      iidGaussianMeasure (lowCostArmCount ε δ) σLow := by
    rw [iidGaussianMeasure_def]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    change gaussianReal 0 ⟨(armStdDev ε δ σLow (lowCostArm ε δ i)) ^ 2, sq_nonneg _⟩ = _
    simp only [armStdDev_lowCostArm]
  rwa [heq] at hmp

/-- Under `measureLowArmsPolicy`, the policy value equals the expected positive-part maximum
$\mathbb{E}[M]$ of $N = \lfloor (1 + \delta)/\varepsilon \rfloor$ i.i.d.
$\mathcal{N}(0, \sigma_{\mathrm{low}}^2)$ random variables. -/
theorem counterexampleBOInstance_policyValue_measureLowArmsPolicy
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (counterexampleBOInstance ε δ σLow hε hδ).policyValue (measureLowArmsPolicy ε δ) =
      ∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow) := by
  let P := counterexampleBOInstance ε δ σLow hε hδ
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ σLow hε hδ
  rw [BOInstance.policyValue_def, ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
  have hcongr :
      (fun ω : CounterexampleArm ε δ → ℝ ↦
        datasetUtility (P.trajectory (measureLowArmsPolicy ε δ) ω
          (P.trajStoppingTime (measureLowArmsPolicy ε δ) ω)) - datasetUtility P.initData) =
      fun ω : CounterexampleArm ε δ → ℝ ↦
        maxZeroCoord (budgetedLowCostSteps ε δ) (fun i ↦ ω (lowArmEmbedding ε δ i)) := by
    ext ω
    rw [counterexampleBOInstance_trajStoppingTime_measureLowArmsPolicy,
      counterexampleBOInstance_initData_utility, sub_zero,
      counterexampleBOInstance_datasetUtility_measureLowArmsPolicy]
  rw [hcongr]
  have hmp := measurePreserving_lowArmEmbedding_counterexamplePrior ε δ σLow
  change (∫ ω : CounterexampleArm ε δ → ℝ,
      maxZeroCoord (budgetedLowCostSteps ε δ) (fun i ↦ ω (lowArmEmbedding ε δ i))
      ∂(counterexamplePrior ε δ σLow)) =
    ∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
      ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow)
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable
      (continuous_maxZeroCoord (budgetedLowCostSteps ε δ)).aestronglyMeasurable]

/-- Along every realization $\omega$ (when $0 < \varepsilon \le 1 + \delta$), the canonical
budget-feasible EI-PUC policy `canonicalFeasibleEIPUCPolicy` matches `measureLowArmsPolicy` at
every step $k \le N = \lfloor (1 + \delta)/\varepsilon \rfloor$, and therefore has exact policy
value $V^{\pi_{\mathrm{EI\text{-}PUC}}}(\mathcal{D}_0) =
\mathbb{E}[\max\{0, y_1, \dots, y_N\}]$. -/
theorem counterexampleBOInstance_policyValue_canonicalFeasibleEIPUCPolicy
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε ≤ 1 + δ) :
    (counterexampleBOInstance ε δ ε hε hδ).policyValue
      (canonicalFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ)
        (counterexampleBOInstance ε δ ε hε hδ).budget) =
      ∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) ε) := by
  let P := counterexampleBOInstance ε δ ε hε hδ
  let πc := canonicalFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget
  have hleK := budgetedLowCostSteps_le_lowCostArmCount ε δ
  have htraj : ∀ (ω : CounterexampleArm ε δ → ℝ) (k : ℕ),
      k ≤ budgetedLowCostSteps ε δ →
      P.trajectory πc ω k = P.trajectory (measureLowArmsPolicy ε δ) ω k := by
    intro ω k
    induction k with
    | zero => intro _; rw [BOInstance.trajectory_zero, BOInstance.trajectory_zero]
    | succ k ih =>
      intro hkSucc
      have hkN : k < budgetedLowCostSteps ε δ := by omega
      have hkK : k < lowCostArmCount ε δ := lt_of_lt_of_le hkN hleK
      rw [BOInstance.trajectory_succ, BOInstance.trajectory_succ, ih (by omega)]
      set Dk := P.trajectory (measureLowArmsPolicy ε δ) ω k
      have hcostDk : datasetCost Dk = ε + (k : ℝ) * ε :=
        counterexampleBOInstance_datasetCost_measureLowArmsPolicy ε δ ε hε hδ ω k
      have hlow_arm : measureLowArmsPolicy ε δ k Dk = ⟨k + 1, by omega⟩ := by
        simp [measureLowArmsPolicy, hkK]
      rw [hlow_arm]
      set x₀ : CounterexampleArm ε δ := ⟨k + 1, by omega⟩
      suffices hstep : πc k Dk = x₀ by rw [hstep]
      have hx₀_low : x₀ = lowCostArm ε δ ⟨k, hkK⟩ := by rw [lowCostArm_def]
      have hobs_iff : ∀ x : CounterexampleArm ε δ,
          (∃ o ∈ Dk, o.point = x) ↔ x.1 ≤ k := fun x ↦ by
        constructor
        · rintro ⟨o, ho, rfl⟩
          rcases (mem_trajectory_measureLowArmsPolicy_iff ε δ ε hε hδ ω hkK.le o).mp ho with
            rfl | ⟨m, hm, rfl⟩
          · dsimp [counterexampleInitObs]; omega
          · rw [BOInstance.obsAt_point]; dsimp; omega
        · intro hxle
          by_cases hx0 : x.1 = 0
          · refine ⟨counterexampleInitObs ε δ hε,
              (mem_trajectory_measureLowArmsPolicy_iff ε δ ε hε hδ ω hkK.le _).mpr (Or.inl rfl),
              Fin.ext ?_⟩
            dsimp [counterexampleInitObs]; omega
          · refine ⟨P.obsAt ω ⟨(x.1 - 1) + 1, by omega⟩,
              (mem_trajectory_measureLowArmsPolicy_iff ε δ ε hε hδ ω hkK.le _).mpr
                (Or.inr ⟨x.1 - 1, by omega, rfl⟩), Fin.ext ?_⟩
            rw [BOInstance.obsAt_point]; dsimp; omega
      have hx₀_feas : datasetCost Dk + armCost ε δ x₀ ≤ P.budget := by
        rw [hcostDk, hx₀_low, armCost_lowCostArm]
        have hle_mul : ((k + 1 : ℕ) : ℝ) * ε ≤ 1 + δ := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (budgetedLowCostSteps ε δ : ℝ) := by exact_mod_cast hkSucc
          exact (mul_le_mul_of_nonneg_right hk1 hε.le).trans
            (cast_budgetedLowCostSteps_mul_le hε hδ)
        dsimp [P, counterexampleBOInstance]; push_cast at hle_mul ⊢; linarith
      have hx₀_score : posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) Dk x₀ =
          maxExpectedImprovement (datasetUtility Dk) 0 ε / ε := by
        rw [posteriorArmEIPUC_eq_div Dk (armStdDev_nonneg hε.le x₀) (armCost_pos hε hδ x₀)]
        unfold posteriorArmEI
        have hnot : ¬ ∃ o ∈ Dk, o.point = x₀ := by rw [hobs_iff]; dsimp [x₀]; omega
        simp only [hnot, ↓reduceIte]
        rw [hx₀_low, armStdDev_lowCostArm, armCost_lowCostArm]
      have hx₀_pos : 0 < posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) Dk x₀ := by
        rw [hx₀_score]
        exact div_pos (maxExpectedImprovement_pos _ 0 hε) hε
      refine leastArgmaxFin_eq_of _ _ hx₀_feas ?_ ?_
      · intro x hxFeas
        by_cases hxObs : ∃ o ∈ Dk, o.point = x
        · unfold posteriorArmEIPUC; simp only [hxObs, ↓reduceIte]; exact hx₀_pos.le
        · by_cases hxLast : x = Fin.last (lowCostArmCount ε δ + 1)
          · subst hxLast
            cases k with
            | zero =>
              have hDk0 : Dk = counterexampleInitData ε δ hε := by
                dsimp [Dk]; rw [BOInstance.trajectory_zero]; rfl
              rw [hDk0, posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ,
                posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ, hx₀_low]
              exact (initialArmEIPUC_highCostArm_lt_lowCostArm hε hδ ⟨0, hkK⟩).le
            | succ k' =>
              exfalso
              rw [hcostDk, armCost_highCostArm] at hxFeas
              dsimp [P, counterexampleBOInstance] at hxFeas
              have hk'pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) * ε := by positivity
              linarith
          · have hx0 : x ≠ 0 := by
              intro h0; subst h0; exact hxObs ((hobs_iff 0).mpr (by dsimp; omega))
            obtain ⟨i, rfl⟩ := eq_lowCostArm_of_ne hx0 hxLast
            rw [posteriorArmEIPUC_eq_div Dk (armStdDev_nonneg hε.le _) (armCost_pos hε hδ _),
              hx₀_score]
            unfold posteriorArmEI
            simp only [hxObs, ↓reduceIte, armStdDev_lowCostArm, armCost_lowCostArm]
            exact le_rfl
      · intro x _ hxlt
        have hxObs : ∃ o ∈ Dk, o.point = x := by
          rw [hobs_iff]; exact Nat.le_of_lt_succ hxlt
        unfold posteriorArmEIPUC; simp only [hxObs, ↓reduceIte]; exact hx₀_pos
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ ε hε hδ
  have hstop : ∀ ω, P.trajStoppingTime πc ω = budgetedLowCostSteps ε δ := fun ω ↦ by
    have hmin : ∀ ω' x, min ε (1 + δ) ≤ P.cost ω' x := by
      intro _ x; dsimp [P, counterexampleBOInstance, armCost]; split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    have hcmin : 0 < min ε (1 + δ) := lt_min hε (by linarith)
    have hiff := P.le_trajStoppingTime_iff_datasetCost_le hcmin hmin hB πc ω
    have hgeN : budgetedLowCostSteps ε δ ≤ P.trajStoppingTime πc ω := by
      rw [hiff, htraj ω (budgetedLowCostSteps ε δ) le_rfl,
        counterexampleBOInstance_datasetCost_measureLowArmsPolicy]
      dsimp [P, counterexampleBOInstance]; linarith [cast_budgetedLowCostSteps_mul_le hε hδ]
    have hnotSucc : ¬ (budgetedLowCostSteps ε δ + 1 ≤ P.trajStoppingTime πc ω) := by
      rw [hiff, BOInstance.trajectory_succ, datasetCost_append,
        htraj ω (budgetedLowCostSteps ε δ) le_rfl,
        counterexampleBOInstance_datasetCost_measureLowArmsPolicy, datasetCost_singleton,
        BOInstance.obsAt_cost]
      have hcost_ge : ε ≤ P.cost ω
          (πc (budgetedLowCostSteps ε δ)
            (P.trajectory (measureLowArmsPolicy ε δ) ω (budgetedLowCostSteps ε δ))) := by
        have := hmin ω (πc (budgetedLowCostSteps ε δ)
          (P.trajectory (measureLowArmsPolicy ε δ) ω (budgetedLowCostSteps ε δ)))
        rwa [min_eq_left hεδ] at this
      have hbudget : P.budget = ε + (1 + δ) := rfl
      rw [hbudget]
      have hlt := lt_cast_budgetedLowCostSteps_add_one_mul (δ := δ) hε
      push_cast at hlt; linarith
    exact le_antisymm (Nat.le_of_lt_succ (not_le.mp hnotSucc)) hgeN
  have hEq : P.policyValue πc = P.policyValue (measureLowArmsPolicy ε δ) := by
    rw [BOInstance.policyValue_def, BOInstance.policyValue_def,
      ite_eq_left_iff.mpr (fun h ↦ (h hB).elim), ite_eq_left_iff.mpr (fun h ↦ (h hB).elim)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hstop ω, counterexampleBOInstance_trajStoppingTime_measureLowArmsPolicy,
      htraj ω (budgetedLowCostSteps ε δ) le_rfl]
  rw [hEq, counterexampleBOInstance_policyValue_measureLowArmsPolicy]

/-- **Universal Upper Bound for Any EI-PUC Policy** (both budget-feasible and unconstrained, with
arbitrary tie-breaking): whenever a policy $\pi$ selects a low-cost arm at step `0` on
`counterexampleBOInstance ε δ ε hε hδ`, the high-cost arm $K + 1$ can never fit within the
remaining budget at any subsequent step $k \ge 1$, so $V^\pi(\mathcal{D}_0)$ is bounded above by
the expected positive-part maximum of all $K = \lceil (1 + \delta)/\varepsilon \rceil$ low-cost
arms. -/
theorem counterexampleBOInstance_policyValue_le_of_step0_lowCost
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {π : Policy (CounterexampleArm ε δ)}
    (hstep0_ne_high : π 0 (counterexampleBOInstance ε δ ε hε hδ).initData ≠
      Fin.last (lowCostArmCount ε δ + 1)) :
    (counterexampleBOInstance ε δ ε hε hδ).policyValue π ≤
      ∫ y, maxZeroCoord (lowCostArmCount ε δ) y ∂(iidGaussianMeasure (lowCostArmCount ε δ) ε) := by
  let P := counterexampleBOInstance ε δ ε hε hδ
  have hmp := measurePreserving_allLowArmEmbedding_counterexamplePrior ε δ ε
  have hint_all : Integrable
      (fun ω : CounterexampleArm ε δ → ℝ ↦
        maxZeroCoord (lowCostArmCount ε δ) (fun i ↦ ω (lowCostArm ε δ i))) P.prior :=
    (hmp.integrable_comp (continuous_maxZeroCoord (lowCostArmCount ε δ)).aestronglyMeasurable).mpr
      (integrable_maxZeroCoord (lowCostArmCount ε δ) ε)
  have hint_eq : (∫ ω : CounterexampleArm ε δ → ℝ,
      maxZeroCoord (lowCostArmCount ε δ) (fun i ↦ ω (lowCostArm ε δ i)) ∂P.prior) =
      ∫ y, maxZeroCoord (lowCostArmCount ε δ) y
        ∂(iidGaussianMeasure (lowCostArmCount ε δ) ε) := by
    change (∫ ω : CounterexampleArm ε δ → ℝ,
      maxZeroCoord (lowCostArmCount ε δ) (fun i ↦ ω (lowCostArm ε δ i))
      ∂(counterexamplePrior ε δ ε)) = _
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable
        (continuous_maxZeroCoord (lowCostArmCount ε δ)).aestronglyMeasurable]
  have hae_zero : ∀ᵐ ω ∂P.prior, ω 0 = 0 := by
    have hmp0 : MeasurePreserving (Function.eval (0 : CounterexampleArm ε δ))
        (counterexamplePrior ε δ ε) (Measure.dirac (0 : ℝ)) := by
      have h := measurePreserving_eval
        (fun x : CounterexampleArm ε δ ↦
          gaussianReal 0 ⟨(armStdDev ε δ ε x) ^ 2, sq_nonneg _⟩) (0 : CounterexampleArm ε δ)
      have hgauss : gaussianReal 0 ⟨(armStdDev ε δ ε 0) ^ 2, sq_nonneg _⟩ = Measure.dirac 0 := by
        have hzero : (⟨(armStdDev ε δ ε 0) ^ 2, sq_nonneg _⟩ : ℝ≥0) = (0 : ℝ≥0) :=
          Subtype.ext (by simp)
        exact (congrArg (gaussianReal 0) hzero).trans (gaussianReal_zero_var 0)
      rwa [hgauss] at h
    have hdirac : ∀ᵐ y : ℝ ∂(Measure.dirac (0 : ℝ)), y = 0 := by
      rw [ae_iff]; simp
    exact hmp0.quasiMeasurePreserving.ae hdirac
  have hmin : ∀ ω' x, min ε (1 + δ) ≤ P.cost ω' x := by
    intro _ x; dsimp [P, counterexampleBOInstance, armCost]; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hcmin : 0 < min ε (1 + δ) := lt_min hε (by linarith)
  have hB := counterexampleBOInstance_initData_cost_le_budget ε δ ε hε hδ
  have hno_high : ∀ (ω : CounterexampleArm ε δ → ℝ) (k : ℕ),
      k ≤ P.trajStoppingTime π ω →
      ∀ o ∈ P.trajectory π ω k, o.point ≠ Fin.last (lowCostArmCount ε δ + 1) := by
    intro ω k
    induction k with
    | zero =>
      intro _ o ho
      simp only [BOInstance.trajectory_zero, P, counterexampleBOInstance,
        counterexampleInitData, List.mem_singleton] at ho
      subst ho
      change (0 : CounterexampleArm ε δ) ≠ Fin.last (lowCostArmCount ε δ + 1)
      simp
    | succ k ih =>
      intro hkSucc o ho
      rw [BOInstance.trajectory_succ, List.mem_append, List.mem_singleton] at ho
      rcases ho with hprev | rfl
      · exact ih (Nat.le_of_succ_le hkSucc) o hprev
      · rw [BOInstance.obsAt_point]
        cases k with
        | zero => simpa [BOInstance.trajectory_zero] using hstep0_ne_high
        | succ k' =>
          intro hEq
          have hcost_le : datasetCost (P.trajectory π ω (k' + 2)) ≤ P.budget :=
            (P.le_trajStoppingTime_iff_datasetCost_le hcmin hmin hB π ω (k' + 2)).mp hkSucc
          have hcost1 : datasetCost (P.trajectory π ω 1) = 2 * ε := by
            rw [BOInstance.trajectory_succ, BOInstance.trajectory_zero, datasetCost_append,
              counterexampleBOInstance_initData_cost, datasetCost_singleton, BOInstance.obsAt_cost]
            change ε + armCost ε δ (π 0 P.initData) = 2 * ε
            rw [armCost_of_ne_highCostArm hstep0_ne_high]; ring
          have hcost_prev : 2 * ε ≤ datasetCost (P.trajectory π ω (k' + 1)) := by
            rw [← hcost1]
            exact P.datasetCost_trajectory_mono π ω (by omega)
          rw [BOInstance.trajectory_succ, datasetCost_append, datasetCost_singleton,
            BOInstance.obsAt_cost, hEq] at hcost_le
          have hcost_high : P.cost ω (Fin.last (lowCostArmCount ε δ + 1)) = 1 + δ :=
            armCost_highCostArm ε δ
          have hbudget : P.budget = ε + (1 + δ) := rfl
          rw [hcost_high, hbudget] at hcost_le
          linarith
  have hutil_le : ∀ ω, ω 0 = 0 →
      datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) - datasetUtility P.initData ≤
        maxZeroCoord (lowCostArmCount ε δ) (fun i ↦ ω (lowCostArm ε δ i)) := by
    intro ω hω0
    rw [counterexampleBOInstance_initData_utility, sub_zero]
    have hne : P.trajectory π ω (P.trajStoppingTime π ω) ≠ [] :=
      P.trajectory_ne_nil (List.cons_ne_nil _ _) _ _ _
    rw [datasetUtility_le_iff hne]
    intro o ho
    have hpt_ne := hno_high ω (P.trajStoppingTime π ω) le_rfl o ho
    have hobj_eq : o.objective = 0 ∨ o.objective = ω o.point := by
      have hmem : ∀ (k : ℕ) (o' : Observation (CounterexampleArm ε δ)),
          o' ∈ P.trajectory π ω k → o'.objective = 0 ∨ o'.objective = ω o'.point := by
        intro k; induction k with
        | zero =>
          intro o' ho'
          simp only [BOInstance.trajectory_zero, P, counterexampleBOInstance,
            counterexampleInitData, List.mem_singleton] at ho'
          subst ho'; exact Or.inl rfl
        | succ k ihk =>
          intro o' ho'
          rw [BOInstance.trajectory_succ, List.mem_append, List.mem_singleton] at ho'
          rcases ho' with h1 | rfl
          · exact ihk o' h1
          · exact Or.inr (by rw [BOInstance.obsAt_objective, BOInstance.obsAt_point]; rfl)
      exact hmem (P.trajStoppingTime π ω) o ho
    rcases hobj_eq with h0 | hω
    · rw [h0]; exact zero_le_maxZeroCoord _ _
    · rw [hω]
      by_cases hx0 : o.point = 0
      · rw [hx0, hω0]; exact zero_le_maxZeroCoord _ _
      · obtain ⟨i, hi⟩ := eq_lowCostArm_of_ne hx0 hpt_ne
        rw [hi]; exact eval_le_maxZeroCoord (fun j ↦ ω (lowCostArm ε δ j)) i
  have hinit_ne : P.initData ≠ [] := List.cons_ne_nil _ _
  rw [BOInstance.policyValue_def, ite_eq_left_iff.mpr (fun h ↦ (h hB).elim), ← hint_eq]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun ω ↦ sub_nonneg.mpr (P.initData_utility_le_trajectory hinit_ne π ω _))
    hint_all (hae_zero.mono hutil_le)

/-- Every budget-feasible or unconstrained EI-PUC policy on `counterexampleBOInstance ε δ ε hε hδ`
(with $0 < \varepsilon \le 1 + \delta$) selects a low-cost arm at step `0`, and therefore avoids
the high-cost arm at step `0`. -/
theorem step0_ne_highCostArm_of_isFeasibleEIPUCPolicy
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε ≤ 1 + δ)
    {π : Policy (CounterexampleArm ε δ)}
    (hπ : IsFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ)
      (counterexampleBOInstance ε δ ε hε hδ).budget π) :
    π 0 (counterexampleBOInstance ε δ ε hε hδ).initData ≠
      Fin.last (lowCostArmCount ε δ + 1) := by
  let P := counterexampleBOInstance ε δ ε hε hδ
  have h1K : 1 ≤ lowCostArmCount ε δ := one_le_lowCostArmCount hε hεδ
  let i₀ : Fin (lowCostArmCount ε δ) := ⟨0, by omega⟩
  have hfeas : datasetCost P.initData + armCost ε δ (lowCostArm ε δ i₀) ≤ P.budget := by
    rw [counterexampleBOInstance_initData_cost, armCost_lowCostArm]
    dsimp [P, counterexampleBOInstance]; linarith
  intro hEq
  have hmax := (hπ 0 P.initData ⟨lowCostArm ε δ i₀, hfeas⟩).2 (lowCostArm ε δ i₀) hfeas
  rw [hEq] at hmax
  change posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) (counterexampleInitData ε δ hε)
      (lowCostArm ε δ i₀) ≤
    posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) (counterexampleInitData ε δ hε)
      (Fin.last (lowCostArmCount ε δ + 1)) at hmax
  rw [posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ,
    posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ] at hmax
  linarith [initialArmEIPUC_highCostArm_lt_lowCostArm hε hδ i₀]

/-- Every unconstrained greedy EI-PUC policy on `counterexampleBOInstance ε δ ε hε hδ` (with
$0 < \varepsilon \le 1 + \delta$) also avoids the high-cost arm at step `0`. -/
theorem step0_ne_highCostArm_of_isEIPUCPolicy
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε ≤ 1 + δ)
    {π : Policy (CounterexampleArm ε δ)}
    (hπ : IsEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) π) :
    π 0 (counterexampleBOInstance ε δ ε hε hδ).initData ≠
      Fin.last (lowCostArmCount ε δ + 1) := by
  let P := counterexampleBOInstance ε δ ε hε hδ
  have h1K : 1 ≤ lowCostArmCount ε δ := one_le_lowCostArmCount hε hεδ
  let i₀ : Fin (lowCostArmCount ε δ) := ⟨0, by omega⟩
  intro hEq
  have hmax := hπ 0 P.initData (lowCostArm ε δ i₀)
  rw [hEq] at hmax
  change posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) (counterexampleInitData ε δ hε)
      (lowCostArm ε δ i₀) ≤
    posteriorArmEIPUC (armStdDev ε δ ε) (armCost ε δ) (counterexampleInitData ε δ hε)
      (Fin.last (lowCostArmCount ε δ + 1)) at hmax
  rw [posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ,
    posteriorArmEIPUC_counterexampleInitData ε δ ε hε hδ] at hmax
  linarith [initialArmEIPUC_highCostArm_lt_lowCostArm hε hδ i₀]

/-- The optimal value $V^*(\mathcal{D}_0)$ of `counterexampleBOInstance` is at least the expected
positive-part maximum $\mathbb{E}[M]$ achieved by `measureLowArmsPolicy`. -/
theorem integral_maxZeroCoord_le_counterexampleBOInstance_optimalValue
    (ε δ σLow : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ y, maxZeroCoord (budgetedLowCostSteps ε δ) y
        ∂(iidGaussianMeasure (budgetedLowCostSteps ε δ) σLow)) ≤
      (counterexampleBOInstance ε δ σLow hε hδ).optimalValue := by
  rw [← counterexampleBOInstance_policyValue_measureLowArmsPolicy ε δ σLow hε hδ]
  exact (counterexampleBOInstance ε δ σLow hε hδ).le_optimalValue
    ((counterexampleBOInstance_bddAbove_range_policyValue ε δ σLow hε hδ).mono
      (by rintro _ ⟨π, rfl⟩; exact ⟨π.1, rfl⟩))
    (isMeasurablePolicy_timeDependent _)

/-! ### Section 5: Unbounded Approximation Ratio Theorems (Theorem 1) -/

/-- **Unbounded approximation ratio for EI-PUC** (Supplement Section 1, Part 1): for every
$\rho > 0$ and $\delta > 0$, there exists $\varepsilon > 0$ such that on the EI-PUC problem
instance `P = counterexampleBOInstance ε δ ε hε hδ`:
1. The canonical budget-feasible greedy EI-PUC policy $\pi_{\mathrm{EI\text{-}PUC}}$ satisfies
   `IsFeasibleEIPUCPolicy` and achieves $0 < V^{\pi_{\mathrm{EI\text{-}PUC}}}(\mathcal{D}_0)$
   while $V^*(\mathcal{D}_0) > \rho\, V^{\pi_{\mathrm{EI\text{-}PUC}}}(\mathcal{D}_0)$;
2. **Every** budget-feasible greedy EI-PUC policy $\pi$ and **every** unconstrained greedy EI-PUC
   policy $\pi$ satisfies $V^*(\mathcal{D}_0) > \rho\, V^\pi(\mathcal{D}_0)$. -/
theorem unbounded_approximation_ratio_eiPuc {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let P := counterexampleBOInstance ε δ ε hε hδ
      let πc := canonicalFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget
      IsFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget πc ∧
      0 < P.policyValue πc ∧
      ρ * P.policyValue πc < P.optimalValue ∧
      (∀ π : Policy (CounterexampleArm ε δ),
        IsFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget π →
        ρ * P.policyValue π < P.optimalValue) ∧
      (∀ π : Policy (CounterexampleArm ε δ),
        IsEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) π →
        ρ * P.policyValue π < P.optimalValue) := by
  have htarget_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ / ρ :=
    div_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hρ
  have hlt_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      (∫ y, maxZeroCoord (lowCostArmCount ε δ) y
        ∂(iidGaussianMeasure (lowCostArmCount ε δ) ε)) < (Real.sqrt (2 * Real.pi))⁻¹ / ρ :=
    (tendsto_integral_maxZeroCoord_lowCostArmCount_atZero δ hδ).eventually
      (gt_mem_nhds htarget_pos)
  have hIoo_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ε ∈ Ioo 0 (1 + δ) := Ioo_mem_nhdsGT (by linarith)
  have hnhds : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, hint_lt, hε_pos, hε_lt⟩ := (hlt_ev.and hIoo_ev).exists
  refine ⟨ε, hε_pos, ?_⟩
  dsimp only
  let P := counterexampleBOInstance ε δ ε hε_pos hδ
  let πc := canonicalFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget
  have hfeas_c : IsFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget πc :=
    isFeasibleEIPUCPolicy_canonicalFeasibleEIPUCPolicy _ _ _
  have huniv_feas : ∀ π : Policy (CounterexampleArm ε δ),
      IsFeasibleEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) P.budget π →
      ρ * P.policyValue π < P.optimalValue := by
    intro π hπ
    have hle := counterexampleBOInstance_policyValue_le_of_step0_lowCost hε_pos hδ
      (step0_ne_highCostArm_of_isFeasibleEIPUCPolicy hε_pos hδ hε_lt.le hπ)
    have hmul : ρ * P.policyValue π < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (mul_le_mul_of_nonneg_left hle hρ.le).trans_lt ((lt_div_iff₀' hρ).mp hint_lt)
    exact hmul.trans_le (inv_sqrt_two_pi_le_counterexampleBOInstance_optimalValue ε δ ε hε_pos hδ)
  have huniv_unc : ∀ π : Policy (CounterexampleArm ε δ),
      IsEIPUCPolicy (armStdDev ε δ ε) (armCost ε δ) π →
      ρ * P.policyValue π < P.optimalValue := by
    intro π hπ
    have hle := counterexampleBOInstance_policyValue_le_of_step0_lowCost hε_pos hδ
      (step0_ne_highCostArm_of_isEIPUCPolicy hε_pos hδ hε_lt.le hπ)
    have hmul : ρ * P.policyValue π < (Real.sqrt (2 * Real.pi))⁻¹ :=
      (mul_le_mul_of_nonneg_left hle hρ.le).trans_lt ((lt_div_iff₀' hρ).mp hint_lt)
    exact hmul.trans_le (inv_sqrt_two_pi_le_counterexampleBOInstance_optimalValue ε δ ε hε_pos hδ)
  refine ⟨hfeas_c, ?_, huniv_feas πc hfeas_c, huniv_feas, huniv_unc⟩
  rw [counterexampleBOInstance_policyValue_canonicalFeasibleEIPUCPolicy hε_pos hδ hε_lt.le]
  have h1le : 1 ≤ budgetedLowCostSteps ε δ := one_le_budgetedLowCostSteps hε_pos hε_lt.le
  have : NeZero (budgetedLowCostSteps ε δ) := ⟨by omega⟩
  have hpos : 0 < ε * (Real.sqrt (2 * Real.pi))⁻¹ :=
    mul_pos hε_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  exact hpos.trans_le (mul_inv_sqrt_two_pi_le_integral_maxZeroCoord _ hε_pos.le)

/-- **Unbounded approximation ratio for EI** (Supplement Section 1, Part 2): for every $\rho > 0$
and $\delta > 0$, there exists $\varepsilon \in (0, 1)$ such that on the EI problem instance
`P = counterexampleBOInstance ε δ (1 - ε) hε hδ`, `greedyEIPolicy` satisfies `IsEIPolicy` and
**every** greedy EI policy $\pi$ (`IsEIPolicy`) satisfies $0 < V^\pi(\mathcal{D}_0) =
(2\pi)^{-1/2}$ while $V^*(\mathcal{D}_0) > \rho\, V^\pi(\mathcal{D}_0)$. -/
theorem unbounded_approximation_ratio_ei {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      ε < 1 ∧
      IsEIPolicy (armStdDev ε δ (1 - ε)) (greedyEIPolicy (armStdDev ε δ (1 - ε))) ∧
      ∀ π : Policy (CounterexampleArm ε δ),
        IsEIPolicy (armStdDev ε δ (1 - ε)) π →
        0 < (counterexampleBOInstance ε δ (1 - ε) hε hδ).policyValue π ∧
        ρ * (counterexampleBOInstance ε δ (1 - ε) hε hδ).policyValue π <
          (counterexampleBOInstance ε δ (1 - ε) hε hδ).optimalValue := by
  set vHigh : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hvHigh_pos : 0 < vHigh := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsud_pos : 0 < ProbabilityTheory.sudakovMaxConst := ProbabilityTheory.sudakovMaxConst_pos
  set M : ℝ := 2 * (ρ * vHigh) / ProbabilityTheory.sudakovMaxConst + 1
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := min (1 / 2) ((1 + δ) / (Real.exp (M ^ 2) + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_one : ε < 1 := by linarith
  have hε_le_div : ε ≤ (1 + δ) / (Real.exp (M ^ 2) + 1) := min_le_right _ _
  have h1le_exp : 1 ≤ Real.exp (M ^ 2) := Real.one_le_exp (sq_nonneg M)
  have h2ε : 2 * ε ≤ 1 + δ := by
    have h1 : ε * (Real.exp (M ^ 2) + 1) ≤ 1 + δ := (le_div_iff₀ (by positivity)).mp hε_le_div
    nlinarith
  refine ⟨ε, hε_pos, hε_lt_one, isEIPolicy_greedyEIPolicy _, fun π hπ ↦ ?_⟩
  rw [counterexampleBOInstance_policyValue_of_isEIPolicy hε_pos hε_lt_one hδ hπ]
  refine ⟨hvHigh_pos, ?_⟩
  have hexp_le : Real.exp (M ^ 2) ≤ (1 + δ) / ε - 1 := by
    have h1 : ε * (Real.exp (M ^ 2) + 1) ≤ 1 + δ := (le_div_iff₀ (by positivity)).mp hε_le_div
    have h2 : Real.exp (M ^ 2) + 1 ≤ (1 + δ) / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    linarith
  have hM_le_sqrt : M ≤ Real.sqrt (Real.log ((1 + δ) / ε - 1)) := by
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_le_sqrt
      (by rw [← Real.log_exp (M ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hexp_le)
  have hstrict : ρ * vHigh <
      (1 - ε) * ProbabilityTheory.sudakovMaxConst *
        Real.sqrt (Real.log ((1 + δ) / ε - 1)) := by
    have h1 : 2 * (ρ * vHigh) / ProbabilityTheory.sudakovMaxConst < M := by dsimp [M]; linarith
    have h2 : 2 * (ρ * vHigh) < ProbabilityTheory.sudakovMaxConst * M := by
      rwa [div_lt_iff₀ hsud_pos, mul_comm M] at h1
    have h3 : (1 / 2) * ProbabilityTheory.sudakovMaxConst * M ≤
        (1 - ε) * ProbabilityTheory.sudakovMaxConst *
          Real.sqrt (Real.log ((1 + δ) / ε - 1)) := by
      calc
        (1 / 2) * ProbabilityTheory.sudakovMaxConst * M ≤
            (1 - ε) * ProbabilityTheory.sudakovMaxConst * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hsud_pos.le) hM_pos.le
        _ ≤ (1 - ε) * ProbabilityTheory.sudakovMaxConst *
            Real.sqrt (Real.log ((1 + δ) / ε - 1)) :=
          mul_le_mul_of_nonneg_left hM_le_sqrt (by positivity)
    linarith
  exact hstrict.trans_le
    ((integral_maxZeroCoord_budgetedLowCostSteps_ge hε_pos hε_lt_one h2ε).trans
      (integral_maxZeroCoord_le_counterexampleBOInstance_optimalValue ε δ (1 - ε) hε_pos hδ))

/-- **Theorem 1**: for any arbitrarily large $\rho > 0$ and each baseline method
$m \in \{\mathrm{EI}, \mathrm{EI\text{-}PUC}\}$, there exists a finite domain size $M$, independent
zero-mean Gaussian
prior parameters $(\sigma, c)$ with $\sigma(x) \ge 0$ and $c(x) > 0$, a budget-feasible Bayesian
optimization problem instance `P` built from $(\sigma, c)$ with nonempty consistent initial
dataset $\mathcal{D}_0$, and a canonical greedy $m$-policy $\pi$
(`IsBaselinePolicy m σ c P.budget π`) such that:
1. $0 < V^\pi(\mathcal{D}_0)$ and $V^*(\mathcal{D}_0) > \rho\, V^\pi(\mathcal{D}_0)$;
2. For **every** greedy $m$-policy $\pi'$ (`IsBaselinePolicy m σ c P.budget π'`),
   $V^*(\mathcal{D}_0) > \rho\, V^{\pi'}(\mathcal{D}_0)$. -/
theorem thm_counterexample_unbounded_approximation_ratio {ρ : ℝ} (hρ : 0 < ρ)
    (m : BaselineMethod) :
    ∃ (M : ℕ) (σ c : Fin M → ℝ) (P : BOInstance (Fin M) (Fin M → ℝ)) (π : Policy (Fin M)),
      (∀ x : Fin M, 0 ≤ σ x) ∧
      (∀ x : Fin M, 0 < c x) ∧
      P.prior = Measure.pi (fun x : Fin M ↦ gaussianReal 0 ⟨(σ x) ^ 2, sq_nonneg _⟩) ∧
      P.obj = (fun ω x ↦ ω x) ∧
      P.cost = (fun _ x ↦ c x) ∧
      P.initData ≠ [] ∧
      (∀ o ∈ P.initData, o.cost = c o.point ∧ σ o.point = 0 ∧ o.objective = 0) ∧
      datasetCost P.initData ≤ P.budget ∧
      IsBaselinePolicy m σ c P.budget π ∧
      0 < P.policyValue π ∧
      ρ * P.policyValue π < P.optimalValue ∧
      (∀ π' : Policy (Fin M), IsBaselinePolicy m σ c P.budget π' →
        ρ * P.policyValue π' < P.optimalValue) := by
  cases m with
  | ei =>
      obtain ⟨ε, hε, hε1, hgreedy, hall⟩ :=
        unbounded_approximation_ratio_ei (δ := 1) hρ zero_lt_one
      have hspec := hall (greedyEIPolicy (armStdDev ε 1 (1 - ε))) hgreedy
      refine ⟨lowCostArmCount ε 1 + 2, armStdDev ε 1 (1 - ε), armCost ε 1,
        counterexampleBOInstance ε 1 (1 - ε) hε zero_lt_one,
        greedyEIPolicy (armStdDev ε 1 (1 - ε)),
        armStdDev_nonneg (by linarith),
        armCost_pos hε zero_lt_one,
        rfl, rfl, rfl,
        List.cons_ne_nil _ _,
        ?_,
        counterexampleBOInstance_initData_cost_le_budget ε 1 (1 - ε) hε zero_lt_one,
        (isBaselinePolicy_ei _ _ _ _).mpr hgreedy, hspec.1, hspec.2,
        fun π' hπ' ↦ (hall π' ((isBaselinePolicy_ei _ _ _ _).mp hπ')).2⟩
      intro o ho
      simp only [counterexampleBOInstance, counterexampleInitData, List.mem_singleton] at ho
      subst ho
      refine ⟨?_, armStdDev_zero ε 1 (1 - ε), rfl⟩
      change ε = armCost ε 1 0
      exact (armCost_of_ne_highCostArm (by simp)).symm
  | eiPuc =>
      obtain ⟨ε, hε, hfeas, hpos, hlt, hall, _⟩ :=
        unbounded_approximation_ratio_eiPuc (δ := 1) hρ zero_lt_one
      refine ⟨lowCostArmCount ε 1 + 2, armStdDev ε 1 ε, armCost ε 1,
        counterexampleBOInstance ε 1 ε hε zero_lt_one,
        canonicalFeasibleEIPUCPolicy (armStdDev ε 1 ε) (armCost ε 1)
          (counterexampleBOInstance ε 1 ε hε zero_lt_one).budget,
        armStdDev_nonneg hε.le,
        armCost_pos hε zero_lt_one,
        rfl, rfl, rfl,
        List.cons_ne_nil _ _,
        ?_,
        counterexampleBOInstance_initData_cost_le_budget ε 1 ε hε zero_lt_one,
        (isBaselinePolicy_eiPuc _ _ _ _).mpr hfeas, hpos, hlt,
        fun π' hπ' ↦ hall π' ((isBaselinePolicy_eiPuc _ _ _ _).mp hπ')⟩
      intro o ho
      simp only [counterexampleBOInstance, counterexampleInitData, List.mem_singleton] at ho
      subst ho
      refine ⟨?_, armStdDev_zero ε 1 ε, rfl⟩
      change ε = armCost ε 1 0
      exact (armCost_of_ne_highCostArm (by simp)).symm

end Papers.arxiv_2111_06537
