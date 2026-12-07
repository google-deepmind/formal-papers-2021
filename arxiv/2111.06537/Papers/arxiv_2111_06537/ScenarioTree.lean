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

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Papers.arxiv_2111_06537.Acquisition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Multi-Step Bellman Recursion, Budgeted One-Shot Scenario Trees, and Benchmarks

This module formalizes the multi-step Bellman dynamic programming recursion $Q_n(x \mid
\mathcal{D})$, Monte Carlo scenario-tree approximation $\widehat{Q}_N(x \mid \mathcal{D})$,
one-shot multi-step tree maximization equivalence on arbitrary nonempty (including continuous
compact) action domains `X`, fantasy budget scheduling via rollout of a base sampling policy, and
benchmark cost and objective test problems from Sections 4.1–4.3, Section 5.1, and Supplement
Section 4 of Astudillo, Jiang, Balandat, Bakshy, and Frazier, *Multi-Step Budgeted Bayesian
Optimization with Unknown Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_06537.bellmanQ`: exact $n$-step Bellman recursion on arbitrary nonempty
  action domain `X`, with upper-bound, nonnegativity, one-step domination, and budget-exhaustion
  vanishing lemmas.
* `Papers.arxiv_2111_06537.mcScenarioTreeQ`, `ScenarioSubtreePlan`, `oneShotScenarioTreeObj`,
  `sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ`,
  `jointSup_oneShotScenarioTreeObj_eq_sup_mcScenarioTreeQ`,
  `isMax_mcScenarioTreeQ_of_isMax_oneShotScenarioTreeObj`, `mcPathQ`,
  `mcScenarioTreeQ_replicate_one_eq_mcPathQ`: one-shot scenario-tree maximization equivalence and
  path-tree specialization without any finiteness restriction on `X`.
* `Papers.arxiv_2111_06537.remainingBudgetOfCosts` and `scheduledFantasyBudget`: base-policy
  rollout fantasy budget scheduling heuristic $\min(\sum_{i=1}^N \hat{z}_i, B_n)$.
* `Papers.arxiv_2111_06537.benchmarkCost`, `benchmarkCost_pi_not_cheapest_counterexample`,
  `benchmarkCost_self_le_of_cos_mul_eq_neg_one`, `benchmarkCostShifted`,
  `benchmarkCostShifted_self_pi_le`, `dropwaveObjective`, `alpine1Objective`, `ackleyObjective`,
  `shekel5Objective`, `robotPushDistance`, `robotPushCost`.

## Source correspondence

* Section 4.1: `bellmanQ`, `bellmanQ_nonneg`,
  `le_bellmanQ_of_nonneg`, `bellmanQ_eq_zero_of_budget_exhausted`.
* Section 4.2, Section 4.3, and Section 5:
  `mcScenarioTreeQ`, `ScenarioSubtreePlan`, `oneShotScenarioTreeObj`,
  `sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ`,
  `jointSup_oneShotScenarioTreeObj_eq_sup_mcScenarioTreeQ`,
  `isMax_mcScenarioTreeQ_of_isMax_oneShotScenarioTreeObj`, `mcPathQ`,
  `mcScenarioTreeQ_replicate_one_eq_mcPathQ`, `remainingBudgetOfCosts`, `scheduledFantasyBudget`.
* Section 5.1 and Supplement Section 4:
  `benchmarkCost`, `benchmarkCost_pi_not_cheapest_counterexample`,
  `benchmarkCost_self_le_of_cos_mul_eq_neg_one`, `benchmarkCostShifted`,
  `benchmarkCostShifted_self_pi_le`, `dropwaveObjective`, `alpine1Objective`, `ackleyObjective`,
  `shekel5Objective`, `robotPushDistance`, `robotPushCost`.

## Formalization Notes

See `README.md#formalization-notes` for the Section 5.1 benchmark cost parenthesis
discrepancy (`benchmarkCost_pi_not_cheapest_counterexample` and repaired statements
`benchmarkCost_self_le_of_cos_mul_eq_neg_one`, `benchmarkCostShifted_self_pi_le`).
-/

public section

namespace Papers.arxiv_2111_06537

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ## Section 1: Multi-Step Bellman Recursion and Budgeted One-Shot Scenario Trees -/

section MultiStepScenarioTrees

universe u

/-- Exact $n$-step look-ahead Bellman state-action value function $Q_{n+1}(x \mid s)$ for a state
space `S`, arbitrary nonempty action domain `X` (e.g. compact $\mathbb{X} \subset \mathbb{R}^d$),
fantasy outcome space `Ω` equipped with conditional measure `kernel : S → X → Measure Ω`,
posterior state update `update : S → X → Ω → S`, and one-step marginal value `q1 : S → X → ℝ`:
- At $n = 0$ (1-step look-ahead): `bellmanQ kernel update q1 0 s x = q1 s x`.
- At $n + 1$: `bellmanQ kernel update q1 (n + 1) s x = q1 s x + ∫ ω, ⨆ x', Q_n(x' | s')`. -/
noncomputable def bellmanQ {S X Ω : Type*} [MeasurableSpace Ω]
    (kernel : S → X → Measure Ω) (update : S → X → Ω → S) (q1 : S → X → ℝ) :
    ℕ → S → X → ℝ
  | 0, s, x => q1 s x
  | n + 1, s, x =>
      q1 s x + ∫ ω : Ω, (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x') ∂(kernel s x)

/-- At horizon index $0$ (one-step look-ahead), `bellmanQ` coincides with `q1`. -/
@[simp, grind =]
theorem bellmanQ_zero {S X Ω : Type*} [MeasurableSpace Ω]
    (kernel : S → X → Measure Ω) (update : S → X → Ω → S) (q1 : S → X → ℝ) (s : S) (x : X) :
    bellmanQ kernel update q1 0 s x = q1 s x := by rfl

/-- Bellman recursion step for `bellmanQ` at look-ahead index $n + 1$. -/
theorem bellmanQ_succ {S X Ω : Type*} [MeasurableSpace Ω]
    (kernel : S → X → Measure Ω) (update : S → X → Ω → S) (q1 : S → X → ℝ)
    (n : ℕ) (s : S) (x : X) :
    bellmanQ kernel update q1 (n + 1) s x =
      q1 s x + ∫ ω : Ω, (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x')
        ∂(kernel s x) := by rfl

/-- Uniform upper bound `bellmanQ kernel update q1 n s x ≤ (n + 1) * M` whenever `0 ≤ M`,
`q1 s x ≤ M` everywhere, and every transition kernel is a probability measure. -/
theorem bellmanQ_le_mul {S X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (kernel : S → X → Measure Ω) [∀ s x, IsProbabilityMeasure (kernel s x)]
    (update : S → X → Ω → S) (q1 : S → X → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq1_le : ∀ s x, q1 s x ≤ M) :
    ∀ n s x, bellmanQ kernel update q1 n s x ≤ ((n : ℝ) + 1) * M
  | 0, s, x => by simpa [bellmanQ_zero] using hq1_le s x
  | n + 1, s, x => by
      rw [bellmanQ_succ]
      have hsup_le : ∀ ω : Ω,
          (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x') ≤ ((n : ℝ) + 1) * M :=
        fun ω ↦ ciSup_le fun x' ↦ bellmanQ_le_mul kernel update q1 hM hq1_le n (update s x ω) x'
      have hint_le : (∫ ω : Ω, (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x')
          ∂(kernel s x)) ≤ ((n : ℝ) + 1) * M := by
        rcases eq_or_ne
            (∫ ω : Ω, (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x') ∂(kernel s x)) 0
          with hzero | hne
        · rw [hzero]; positivity
        · calc
            (∫ ω : Ω, (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x') ∂(kernel s x))
              ≤ ∫ _ : Ω, (((n : ℝ) + 1) * M) ∂(kernel s x) :=
                integral_mono (Integrable.of_integral_ne_zero hne) (integrable_const _) hsup_le
            _ = ((n : ℝ) + 1) * M := by simp
      have h1 := hq1_le s x
      push_cast; linarith

/-- Boundedness above of `x' ↦ bellmanQ kernel update q1 n s x'` whenever `q1` is bounded above
and every transition kernel is a probability measure. -/
theorem bddAbove_range_bellmanQ {S X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (kernel : S → X → Measure Ω) [∀ s x, IsProbabilityMeasure (kernel s x)]
    (update : S → X → Ω → S) (q1 : S → X → ℝ) {M : ℝ} (hq1_le : ∀ s x, q1 s x ≤ M)
    (n : ℕ) (s : S) : BddAbove (Set.range fun x' : X ↦ bellmanQ kernel update q1 n s x') := by
  refine ⟨((n : ℝ) + 1) * max M 0, ?_⟩
  rintro _ ⟨x', rfl⟩
  exact bellmanQ_le_mul kernel update q1 (le_max_right M 0)
    (fun s' x'' ↦ (hq1_le s' x'').trans (le_max_left M 0)) n s x'

/-- Nonnegativity of `bellmanQ` at every look-ahead depth $n$ whenever `q1` is nonnegative and
bounded above and every transition kernel is a probability measure. -/
theorem bellmanQ_nonneg {S X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (kernel : S → X → Measure Ω) [∀ s x, IsProbabilityMeasure (kernel s x)]
    (update : S → X → Ω → S) (q1 : S → X → ℝ)
    (hq1 : ∀ s x, 0 ≤ q1 s x) {M : ℝ} (hq1_le : ∀ s x, q1 s x ≤ M) :
    ∀ n s x, 0 ≤ bellmanQ kernel update q1 n s x
  | 0, s, x => hq1 s x
  | n + 1, s, x => by
      rw [bellmanQ_succ]
      refine add_nonneg (hq1 s x) (integral_nonneg fun ω ↦ ?_)
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact (bellmanQ_nonneg kernel update q1 hq1 hq1_le n (update s x ω) x₀).trans
        (le_ciSup (bddAbove_range_bellmanQ kernel update q1 hq1_le n (update s x ω)) x₀)

/-- The multi-step Bellman value `bellmanQ` dominates the myopic one-step value `q1` whenever
`q1` is nonnegative and bounded above and every transition kernel is a probability measure. -/
theorem le_bellmanQ_of_nonneg {S X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (kernel : S → X → Measure Ω) [∀ s x, IsProbabilityMeasure (kernel s x)]
    (update : S → X → Ω → S) (q1 : S → X → ℝ)
    (hq1 : ∀ s x, 0 ≤ q1 s x) {M : ℝ} (hq1_le : ∀ s x, q1 s x ≤ M) (n : ℕ) (s : S) (x : X) :
    q1 s x ≤ bellmanQ kernel update q1 n s x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
      rw [bellmanQ_succ]
      refine le_add_of_nonneg_right (integral_nonneg fun ω ↦ ?_)
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact (bellmanQ_nonneg kernel update q1 hq1 hq1_le n (update s x ω) x₀).trans
        (le_ciSup (bddAbove_range_bellmanQ kernel update q1 hq1_le n (update s x ω)) x₀)

/-- **Budget-Exhaustion Truncation of Bellman Recursion** (Section 4.1): if a state predicate
`exhausted : S → Prop` is preserved by `update` (e.g., $s(\mathcal{D}) \ge B$) and `q1 s x = 0`
whenever `exhausted s`, then `bellmanQ kernel update q1 n s x = 0` for every look-ahead depth $n$
whenever `exhausted s`. -/
theorem bellmanQ_eq_zero_of_budget_exhausted {S X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (kernel : S → X → Measure Ω) (update : S → X → Ω → S) (q1 : S → X → ℝ)
    (exhausted : S → Prop)
    (hpres : ∀ s x ω, exhausted s → exhausted (update s x ω))
    (hzero : ∀ s x, exhausted s → q1 s x = 0) :
    ∀ n s x, exhausted s → bellmanQ kernel update q1 n s x = 0
  | 0, s, x, hs => hzero s x hs
  | n + 1, s, x, hs => by
      rw [bellmanQ_succ, hzero s x hs, zero_add]
      have hinner : ∀ ω : Ω,
          (⨆ x' : X, bellmanQ kernel update q1 n (update s x ω) x') = 0 := fun ω ↦ by
        simp [bellmanQ_eq_zero_of_budget_exhausted kernel update q1 exhausted hpres hzero
          n (update s x ω) _ (hpres s x ω hs)]
      simp [hinner]

/-- Instantiation of `bellmanQ_eq_zero_of_budget_exhausted` on observation datasets
`List (Observation X)` with one-step marginal value `oneStepMarginalValue` (from
`Acquisition.lean`): whenever $B \le s(\mathcal{D})$ and every fantasy transition appends a
positive-cost observation, the $n$-step Bellman value vanishes identically for every $n$. -/
theorem bellmanQ_eq_zero_of_datasetCost_ge_budget {X Ω : Type*} [MeasurableSpace Ω] [Nonempty X]
    (B : ℝ) (kernel : List (Observation X) → X → Measure Ω)
    (obsNext : List (Observation X) → X → Ω → Observation X)
    (μf σf μc σc : List (Observation X) → X → ℝ) (n : ℕ) (D : List (Observation X)) (x : X)
    (hB : B ≤ datasetCost D) :
    bellmanQ kernel (fun D' x' ω ↦ D' ++ [obsNext D' x' ω])
      (fun D' x' ↦ oneStepMarginalValue (datasetUtility D') (datasetCost D') B
        (μf D' x') (σf D' x') (μc D' x') (σc D' x')) n D x = 0 :=
  bellmanQ_eq_zero_of_budget_exhausted kernel _ _ (fun D' ↦ B ≤ datasetCost D')
    (fun D' x' ω hD' ↦ by
      rw [datasetCost_append, datasetCost_singleton]
      linarith [(obsNext D' x' ω).cost_pos])
    (fun D' x' hD' ↦ by
      rw [oneStepMarginalValue_def]
      have h0 : ∀ p : ℝ × ℝ,
          max (p.1 - datasetUtility D') 0 *
            (Iic B).indicator (fun _ ↦ (1 : ℝ)) (datasetCost D' + Real.exp p.2) = 0 := fun p ↦ by
        rw [indicator_of_notMem (by rw [mem_Iic, not_le]; linarith [Real.exp_pos p.2]), mul_zero]
      simp [h0])
    n D x hB

/-- Nested Monte Carlo scenario-tree acquisition function $\widehat{Q}_N(x \mid \mathcal{D})$
with branching schedule `ms : List ℕ` ($m_1, \dots, m_{N-1}$ fantasy samples per look-ahead step),
one-step marginal value `q1 : S → X → ℝ`, and fantasy state transition `step : S → X → ℕ → S` on
an arbitrary nonempty action domain `X`:
$$\widehat{Q}_N(x \mid s) = q_1(s, x) + \frac{1}{m_1}\sum_{j_1=0}^{m_1-1}
  \sup_{x_2^{j_1} \in X} \widehat{Q}_{N-1}(x_2^{j_1} \mid \mathrm{step}(s, x, j_1)).$$ -/
noncomputable def mcScenarioTreeQ {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) : List ℕ → S → X → ℝ
  | [], s, x => q1 s x
  | m :: ms, s, x =>
      q1 s x + (m : ℝ)⁻¹ * ∑ j : Fin m,
        ⨆ x' : X, mcScenarioTreeQ q1 step ms (step s x j) x'

/-- Base case of `mcScenarioTreeQ` for an empty branching schedule (1-step look-ahead). -/
@[simp, grind =]
theorem mcScenarioTreeQ_nil {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (s : S) (x : X) :
    mcScenarioTreeQ q1 step [] s x = q1 s x := by rfl

/-- Recursive unfolding of `mcScenarioTreeQ` for branching schedule `m :: ms`. -/
theorem mcScenarioTreeQ_cons {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (m : ℕ) (ms : List ℕ) (s : S) (x : X) :
    mcScenarioTreeQ q1 step (m :: ms) s x =
      q1 s x + (m : ℝ)⁻¹ * ∑ j : Fin m,
        ⨆ x' : X, mcScenarioTreeQ q1 step ms (step s x j) x' := by rfl

/-- Type of scenario-subtree decision variables $(x_2^{j_1}, \dots, x_N^{j_1 \dots j_{N-1}})$
associated with a branching schedule `ms : List ℕ` in the one-shot multi-step scenario tree
formulation. -/
@[expose, reducible] def ScenarioSubtreePlan (X : Type u) : List ℕ → Type u
  | [] => PUnit.{u + 1}
  | m :: ms => Fin m → X × ScenarioSubtreePlan X ms

/-- Nonemptiness instance on `ScenarioSubtreePlan X ms` when `X` is nonempty. -/
instance instNonemptyScenarioSubtreePlan (X : Type u) [Nonempty X] :
    (ms : List ℕ) → Nonempty (ScenarioSubtreePlan X ms)
  | [] => inferInstanceAs (Nonempty PUnit.{u + 1})
  | m :: ms =>
      let _ : Nonempty (ScenarioSubtreePlan X ms) := instNonemptyScenarioSubtreePlan X ms
      inferInstanceAs (Nonempty (Fin m → X × ScenarioSubtreePlan X ms))

/-- One-shot multi-step scenario-tree objective evaluated at root action `x : X` and scenario
subtree decision plan `plan : ScenarioSubtreePlan X ms`:
$$J_{\mathrm{tree}}(s, x, \mathbf{x}_{2:N}) = q_1(s, x) +
  \frac{1}{m_1}\sum_{j_1=0}^{m_1-1}
  J_{\mathrm{tree}}(\mathrm{step}(s, x, j_1), x_2^{j_1}, \mathbf{x}_{3:N}^{j_1}).$$ -/
noncomputable def oneShotScenarioTreeObj {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) :
    (ms : List ℕ) → S → X → ScenarioSubtreePlan X ms → ℝ
  | [], s, x, _ => q1 s x
  | m :: ms, s, x, plan =>
      q1 s x + (m : ℝ)⁻¹ * ∑ j : Fin m,
        oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2

/-- Base case of `oneShotScenarioTreeObj` for an empty branching schedule. -/
@[simp, grind =]
theorem oneShotScenarioTreeObj_nil {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (s : S) (x : X) (plan : ScenarioSubtreePlan X []) :
    oneShotScenarioTreeObj q1 step [] s x plan = q1 s x := by rfl

/-- Recursive step of `oneShotScenarioTreeObj` for branching schedule `m :: ms`. -/
theorem oneShotScenarioTreeObj_cons {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (m : ℕ) (ms : List ℕ)
    (s : S) (x : X) (plan : ScenarioSubtreePlan X (m :: ms)) :
    oneShotScenarioTreeObj q1 step (m :: ms) s x plan =
      q1 s x + (m : ℝ)⁻¹ * ∑ j : Fin m,
        oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2 := by rfl

/-- Uniform upper bound on `oneShotScenarioTreeObj` whenever `0 ≤ M` and `q1 s x ≤ M` everywhere. -/
private lemma oneShotScenarioTreeObj_le_mul {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) {M : ℝ} (hM : 0 ≤ M) (hq1 : ∀ s x, q1 s x ≤ M) :
    (ms : List ℕ) → (s : S) → (x : X) → (plan : ScenarioSubtreePlan X ms) →
      oneShotScenarioTreeObj q1 step ms s x plan ≤ ((ms.length : ℝ) + 1) * M
  | [], s, x, _ => by simpa [oneShotScenarioTreeObj_nil] using hq1 s x
  | m :: ms, s, x, plan => by
      rw [oneShotScenarioTreeObj_cons, List.length_cons]
      have hsum : (∑ j : Fin m,
          oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2) ≤
          (m : ℝ) * (((ms.length : ℝ) + 1) * M) := by
        calc
          (∑ j : Fin m,
              oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2)
            ≤ ∑ _j : Fin m, (((ms.length : ℝ) + 1) * M) :=
              Finset.sum_le_sum fun j _ ↦
                oneShotScenarioTreeObj_le_mul q1 step hM hq1 ms (step s x j) (plan j).1 (plan j).2
          _ = (m : ℝ) * (((ms.length : ℝ) + 1) * M) := by simp
      have havg : (m : ℝ)⁻¹ * ∑ j : Fin m,
          oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2 ≤
          ((ms.length : ℝ) + 1) * M := by
        by_cases hm : m = 0
        · subst hm
          simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
          positivity
        · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          calc
            (m : ℝ)⁻¹ * ∑ j : Fin m,
                oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2
              ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (((ms.length : ℝ) + 1) * M)) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmpos.le)
            _ = ((ms.length : ℝ) + 1) * M := by field_simp [hmpos.ne']
      have h1 := hq1 s x
      push_cast; linarith

/-- Supremum of an affine combination $c + w \cdot H(z)$ with $w \ge 0$ over an arbitrary
nonempty type commutes with the affine operation. -/
private lemma ciSup_add_const_mul {γ : Type*} [Nonempty γ]
    (c : ℝ) {w : ℝ} (hw : 0 ≤ w) {H : γ → ℝ} (hH : BddAbove (Set.range H)) :
    (⨆ z : γ, (c + w * H z)) = c + w * ⨆ z : γ, H z := by
  have hbdd : BddAbove (Set.range fun z : γ ↦ c + w * H z) := by
    obtain ⟨B, hB⟩ := hH
    refine ⟨c + w * B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hB ⟨z, rfl⟩) hw) c
  apply le_antisymm
  · exact ciSup_le fun z ↦ add_le_add_right (mul_le_mul_of_nonneg_left (le_ciSup hH z) hw) c
  · rcases eq_or_lt_of_le hw with rfl | hwpos
    · simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup
        (show (⨆ z' : γ, H z') - ε / w < ⨆ z' : γ, H z' by linarith [div_pos hε hwpos])
      have hmul : w * ((⨆ z' : γ, H z') - ε / w) < w * H z := mul_lt_mul_of_pos_left hz hwpos
      have hle : c + w * H z ≤ ⨆ z' : γ, (c + w * H z') := le_ciSup hbdd z
      have hcancel : w * (ε / w) = ε := mul_div_cancel₀ ε hwpos.ne'
      linarith

/-- Supremum of a separable sum $\sum_{j \in \mathrm{Fin}\,m} F(j, p(j))$ over all branch choices
$p : \mathrm{Fin}\,m \to \alpha$ on an arbitrary nonempty type $\alpha$ equals the sum of the
branchwise suprema $\sum_{j \in \mathrm{Fin}\,m} \sup_{a \in \alpha} F(j, a)$. -/
private lemma ciSup_sum_eq_sum_ciSup {α : Type*} [Nonempty α]
    (m : ℕ) (F : Fin m → α → ℝ) (hF : ∀ j : Fin m, BddAbove (Set.range (F j))) :
    (⨆ p : Fin m → α, ∑ j : Fin m, F j (p j)) = ∑ j : Fin m, ⨆ a : α, F j a := by
  have hbdd : BddAbove (Set.range fun p : Fin m → α ↦ ∑ j : Fin m, F j (p j)) := by
    choose B hB using hF
    exact ⟨∑ j : Fin m, B j, by
      rintro _ ⟨p, rfl⟩
      exact Finset.sum_le_sum fun j _ ↦ hB j ⟨p j, rfl⟩⟩
  apply le_antisymm
  · exact ciSup_le fun p ↦ Finset.sum_le_sum fun j _ ↦ le_ciSup (hF j) (p j)
  · by_cases hm : m = 0
    · subst hm; simp
    · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hex : ∀ j : Fin m, ∃ a : α, (⨆ a' : α, F j a') - ε / (m : ℝ) < F j a := fun j ↦
        exists_lt_of_lt_ciSup
          (show (⨆ a' : α, F j a') - ε / (m : ℝ) < ⨆ a' : α, F j a' by linarith [div_pos hε hmpos])
      choose p hp using hex
      have hsum_lt : (∑ j : Fin m, ((⨆ a' : α, F j a') - ε / (m : ℝ))) ≤
          ∑ j : Fin m, F j (p j) :=
        Finset.sum_le_sum fun j _ ↦ (hp j).le
      have hsum_eq : (∑ j : Fin m, ((⨆ a' : α, F j a') - ε / (m : ℝ))) =
          (∑ j : Fin m, ⨆ a' : α, F j a') - ε := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ ε hmpos.ne']
      have hle : (∑ j : Fin m, F j (p j)) ≤ ⨆ q : Fin m → α, ∑ j : Fin m, F j (q j) :=
        le_ciSup hbdd p
      linarith

/-- **One-Shot Scenario Subtree Equivalence** (Section 4.2, arbitrary nonempty domain `X`): for
every root decision $x \in X$ and state $s \in S$, maximizing the one-shot scenario-tree objective
over all subtree decision variables $\mathbf{x}_{2:N} \in \mathrm{ScenarioSubtreePlan}(X,
\mathrm{ms})$ yields the nested Monte Carlo acquisition function $\widehat{Q}_N(x \mid s)$. -/
theorem sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ {S X : Type*} [Nonempty X]
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) {M : ℝ} (hq1 : ∀ s x, q1 s x ≤ M) :
    (ms : List ℕ) → (s : S) → (x : X) →
      (⨆ plan : ScenarioSubtreePlan X ms, oneShotScenarioTreeObj q1 step ms s x plan) =
        mcScenarioTreeQ q1 step ms s x
  | [], s, x => by
      simp [oneShotScenarioTreeObj_nil, mcScenarioTreeQ_nil]
  | m :: ms, s, x => by
      set M' : ℝ := max M 0
      have hM' : 0 ≤ M' := le_max_right M 0
      have hq1' : ∀ s' x', q1 s' x' ≤ M' := fun s' x' ↦ (hq1 s' x').trans (le_max_left M 0)
      have hw : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
      have hbdd_branch : ∀ j : Fin m, BddAbove (Set.range fun p : X × ScenarioSubtreePlan X ms ↦
          oneShotScenarioTreeObj q1 step ms (step s x j) p.1 p.2) := fun j ↦
        ⟨((ms.length : ℝ) + 1) * M', by
          rintro _ ⟨p, rfl⟩
          exact oneShotScenarioTreeObj_le_mul q1 step hM' hq1' ms (step s x j) p.1 p.2⟩
      have hbdd_sum : BddAbove (Set.range fun plan : Fin m → X × ScenarioSubtreePlan X ms ↦
          ∑ j : Fin m, oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2) := by
        refine ⟨(m : ℝ) * (((ms.length : ℝ) + 1) * M'), ?_⟩
        rintro _ ⟨plan, rfl⟩
        calc
          (∑ j : Fin m,
              oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2)
            ≤ ∑ _j : Fin m, (((ms.length : ℝ) + 1) * M') :=
              Finset.sum_le_sum fun j _ ↦
                oneShotScenarioTreeObj_le_mul q1 step hM' hq1' ms (step s x j)
                  (plan j).1 (plan j).2
          _ = (m : ℝ) * (((ms.length : ℝ) + 1) * M') := by simp
      change (⨆ plan : Fin m → X × ScenarioSubtreePlan X ms,
        q1 s x + (m : ℝ)⁻¹ * ∑ j : Fin m,
          oneShotScenarioTreeObj q1 step ms (step s x j) (plan j).1 (plan j).2) =
        mcScenarioTreeQ q1 step (m :: ms) s x
      rw [ciSup_add_const_mul (q1 s x) hw hbdd_sum,
        ciSup_sum_eq_sum_ciSup m
          (fun j (p : X × ScenarioSubtreePlan X ms) ↦
            oneShotScenarioTreeObj q1 step ms (step s x j) p.1 p.2) hbdd_branch,
        mcScenarioTreeQ_cons]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ciSup_prod (hbdd_branch j)]
      refine iSup_congr fun x' ↦ ?_
      exact sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ q1 step hq1 ms (step s x j) x'

/-- **One-Shot Multi-Step Tree Maximization Theorem** (Section 4.2, arbitrary nonempty domain `X`):
the supremum of the nested Monte Carlo acquisition function $\sup_{x \in X} \widehat{Q}_N(x \mid
s)$ equals the single joint supremum of the one-shot scenario-tree objective over all root and
subtree decision variables $(x, \mathbf{x}_{2:N}) \in X \times \mathrm{ScenarioSubtreePlan}(X,
\mathrm{ms})$. -/
theorem jointSup_oneShotScenarioTreeObj_eq_sup_mcScenarioTreeQ
    {S X : Type*} [Nonempty X]
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) {M : ℝ} (hq1 : ∀ s x, q1 s x ≤ M)
    (ms : List ℕ) (s : S) :
    (⨆ p : X × ScenarioSubtreePlan X ms, oneShotScenarioTreeObj q1 step ms s p.1 p.2) =
      ⨆ x : X, mcScenarioTreeQ q1 step ms s x := by
  have hbdd : BddAbove (Set.range fun p : X × ScenarioSubtreePlan X ms ↦
      oneShotScenarioTreeObj q1 step ms s p.1 p.2) :=
    ⟨((ms.length : ℝ) + 1) * max M 0, by
      rintro _ ⟨p, rfl⟩
      exact oneShotScenarioTreeObj_le_mul q1 step (le_max_right M 0)
        (fun s' x' ↦ (hq1 s' x').trans (le_max_left M 0)) ms s p.1 p.2⟩
  rw [ciSup_prod hbdd]
  refine iSup_congr fun x ↦ ?_
  exact sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ q1 step hq1 ms s x

/-- If $(x^\star, \mathbf{x}_{2:N}^\star)$ is a joint maximizer of the one-shot scenario-tree
objective `oneShotScenarioTreeObj` over an arbitrary nonempty domain `X`, then its root component
$x^\star$ maximizes the nested Monte Carlo multi-step acquisition function `mcScenarioTreeQ`. -/
theorem isMax_mcScenarioTreeQ_of_isMax_oneShotScenarioTreeObj
    {S X : Type*} [Nonempty X]
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) {M : ℝ} (hq1 : ∀ s x, q1 s x ≤ M)
    (ms : List ℕ) (s : S) (xStar : X) (planStar : ScenarioSubtreePlan X ms)
    (hMax : ∀ (x : X) (plan : ScenarioSubtreePlan X ms),
      oneShotScenarioTreeObj q1 step ms s x plan ≤
        oneShotScenarioTreeObj q1 step ms s xStar planStar) :
    ∀ x : X, mcScenarioTreeQ q1 step ms s x ≤ mcScenarioTreeQ q1 step ms s xStar := by
  intro x
  rw [← sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ q1 step hq1 ms s x,
    ← sup_oneShotScenarioTreeObj_eq_mcScenarioTreeQ q1 step hq1 ms s xStar]
  have hbddStar : BddAbove (Set.range fun p : ScenarioSubtreePlan X ms ↦
      oneShotScenarioTreeObj q1 step ms s xStar p) :=
    ⟨((ms.length : ℝ) + 1) * max M 0, by
      rintro _ ⟨p, rfl⟩
      exact oneShotScenarioTreeObj_le_mul q1 step (le_max_right M 0)
        (fun s' x' ↦ (hq1 s' x').trans (le_max_left M 0)) ms s xStar p⟩
  refine ciSup_le fun plan ↦ ?_
  exact (hMax x plan).trans (le_ciSup hbddStar planStar)

/-- Multi-step path acquisition function $N\text{-B-MS-EI}_{\mathrm{p}}$ (`mcPathQ`), defined by a
degenerate scenario tree with a single fantasy sample ($m_1 = \dots = m_{N-1} = 1$) per look-ahead
step on an arbitrary nonempty domain `X`. -/
noncomputable def mcPathQ {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) : ℕ → S → X → ℝ
  | 0, s, x => q1 s x
  | k + 1, s, x =>
      q1 s x + ⨆ x' : X, mcPathQ q1 step k (step s x 0) x'

/-- At $k = 0$ (1-step look-ahead), `mcPathQ` reduces to `q1`. -/
@[simp, grind =]
theorem mcPathQ_zero {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (s : S) (x : X) :
    mcPathQ q1 step 0 s x = q1 s x := by rfl

/-- Recursive step of `mcPathQ` at look-ahead depth $k + 1$. -/
theorem mcPathQ_succ {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (k : ℕ) (s : S) (x : X) :
    mcPathQ q1 step (k + 1) s x =
      q1 s x + ⨆ x' : X, mcPathQ q1 step k (step s x 0) x' := by rfl

/-- When all $k$ branching counts are equal to $1$ (`List.replicate k 1`), the scenario-tree
acquisition function `mcScenarioTreeQ` coincides with the multi-step path acquisition function
`mcPathQ`. -/
theorem mcScenarioTreeQ_replicate_one_eq_mcPathQ {S X : Type*}
    (q1 : S → X → ℝ) (step : S → X → ℕ → S) (k : ℕ) (s : S) (x : X) :
    mcScenarioTreeQ q1 step (List.replicate k 1) s x = mcPathQ q1 step k s x := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, mcScenarioTreeQ_cons, Nat.cast_one, inv_one, one_mul,
        Fin.sum_univ_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, mcPathQ_succ]
      congr 1
      exact iSup_congr fun x' ↦ ih (step s x 0) x'

end MultiStepScenarioTrees

/-! ## Section 2: Fantasy Budget Scheduling via Rollout of Base Sampling Policy -/

section FantasyBudgetScheduling

/-- Remaining evaluation budget $B_n = B - \sum_{i=1}^n z_i$ after observing costs `obsCosts`. -/
def remainingBudgetOfCosts (B : ℝ) (obsCosts : List ℝ) : ℝ :=
  B - obsCosts.sum

/-- Unfolding lemma for `remainingBudgetOfCosts`. -/
lemma remainingBudgetOfCosts_def (B : ℝ) (obsCosts : List ℝ) :
    remainingBudgetOfCosts B obsCosts = B - obsCosts.sum := by rfl

/-- Before any evaluations (`obsCosts = []`), the remaining budget equals the initial budget $B$. -/
@[simp, grind =]
theorem remainingBudgetOfCosts_nil (B : ℝ) :
    remainingBudgetOfCosts B [] = B := by
  simp [remainingBudgetOfCosts_def]

/-- Remaining budget after prepending an evaluation of cost $z$. -/
@[simp, grind =]
theorem remainingBudgetOfCosts_cons (B z : ℝ) (obsCosts : List ℝ) :
    remainingBudgetOfCosts B (z :: obsCosts) = remainingBudgetOfCosts B obsCosts - z := by
  simp [remainingBudgetOfCosts_def]
  ring

/-- Scheduled fantasy budget $\tilde{B} = \min(\sum_{i=1}^N \hat{z}_i, B_n)$, defined as the
minimum between the cumulative cost of $N$ fantasy evaluations under the base sampling policy and
the true remaining budget `remBudget`. -/
def scheduledFantasyBudget (remBudget : ℝ) (fantasyCosts : List ℝ) : ℝ :=
  min fantasyCosts.sum remBudget

/-- Unfolding lemma for `scheduledFantasyBudget`. -/
lemma scheduledFantasyBudget_def (remBudget : ℝ) (fantasyCosts : List ℝ) :
    scheduledFantasyBudget remBudget fantasyCosts = min fantasyCosts.sum remBudget := by rfl

/-- The scheduled fantasy budget never exceeds the true remaining budget $B_n$. -/
theorem scheduledFantasyBudget_le_remBudget (remBudget : ℝ) (fantasyCosts : List ℝ) :
    scheduledFantasyBudget remBudget fantasyCosts ≤ remBudget :=
  min_le_right _ _

/-- The scheduled fantasy budget never exceeds the cumulative rollout cost of the base policy. -/
theorem scheduledFantasyBudget_le_sum (remBudget : ℝ) (fantasyCosts : List ℝ) :
    scheduledFantasyBudget remBudget fantasyCosts ≤ fantasyCosts.sum :=
  min_le_left _ _

/-- When the cumulative rollout cost is at most the true remaining budget, the scheduled fantasy
budget equals the cumulative rollout cost. -/
theorem scheduledFantasyBudget_eq_sum_of_le {remBudget : ℝ} {fantasyCosts : List ℝ}
    (h : fantasyCosts.sum ≤ remBudget) :
    scheduledFantasyBudget remBudget fantasyCosts = fantasyCosts.sum :=
  min_eq_left h

/-- When the true remaining budget is at most the cumulative rollout cost, the scheduled fantasy
budget equals the true remaining budget. -/
theorem scheduledFantasyBudget_eq_remBudget_of_le {remBudget : ℝ} {fantasyCosts : List ℝ}
    (h : remBudget ≤ fantasyCosts.sum) :
    scheduledFantasyBudget remBudget fantasyCosts = remBudget :=
  min_eq_right h

/-- Nonnegativity of `scheduledFantasyBudget` when the remaining budget and all fantasy evaluation
costs are nonnegative. -/
theorem scheduledFantasyBudget_nonneg {remBudget : ℝ} {fantasyCosts : List ℝ}
    (hB : 0 ≤ remBudget) (hc : ∀ z ∈ fantasyCosts, 0 ≤ z) :
    0 ≤ scheduledFantasyBudget remBudget fantasyCosts :=
  le_min (List.sum_nonneg hc) hB

/-- Sum of a nonempty list of strictly positive real numbers is strictly positive. -/
private lemma list_sum_pos_of_ne_nil {l : List ℝ} (hne : l ≠ []) (hpos : ∀ z ∈ l, 0 < z) :
    0 < l.sum := by
  cases l with
  | nil => contradiction
  | cons a tl =>
      rw [List.sum_cons]
      have ha : 0 < a := hpos a List.mem_cons_self
      have htl : 0 ≤ tl.sum := List.sum_nonneg fun z hz ↦ (hpos z (List.mem_cons_of_mem a hz)).le
      linarith

/-- Strict positivity of `scheduledFantasyBudget` whenever the remaining budget is positive and the
fantasy rollout list is nonempty with strictly positive evaluation costs. -/
theorem scheduledFantasyBudget_pos {remBudget : ℝ} {fantasyCosts : List ℝ}
    (hB : 0 < remBudget) (hne : fantasyCosts ≠ []) (hc : ∀ z ∈ fantasyCosts, 0 < z) :
    0 < scheduledFantasyBudget remBudget fantasyCosts :=
  lt_min (list_sum_pos_of_ne_nil hne hc) hB

end FantasyBudgetScheduling

/-! ## Section 3: Parameterized Benchmark Cost Family and Synthetic/Robot Test Problems -/

section BenchmarkFunctions

/-- Parameterized benchmark cost function family as written in Section 5.1:
$c(x) = \exp\left(\frac{\alpha}{d}\sum_{i=1}^d \cos(\beta(x_i - x_i^* + \gamma))\right)$,
where $x^*$ is the objective maximizer. -/
noncomputable def benchmarkCost {d : ℕ} (α β γ : ℝ) (xStar x : Fin d → ℝ) : ℝ :=
  Real.exp ((α / d) * ∑ i : Fin d, Real.cos (β * (x i - xStar i + γ)))

/-- Unfolding lemma for `benchmarkCost`. -/
lemma benchmarkCost_def {d : ℕ} (α β γ : ℝ) (xStar x : Fin d → ℝ) :
    benchmarkCost α β γ xStar x =
      Real.exp ((α / d) * ∑ i : Fin d, Real.cos (β * (x i - xStar i + γ))) := by rfl

/-- Strict positivity of the benchmark cost function $c(x) > 0$ for all parameters and inputs. -/
theorem benchmarkCost_pos {d : ℕ} (α β γ : ℝ) (xStar x : Fin d → ℝ) :
    0 < benchmarkCost α β γ xStar x :=
  Real.exp_pos _

/-- Absolute value bound $|\frac{\alpha}{d}\sum_{i=1}^d \cos(\theta_i)| \le |\alpha|$ for
$d > 0$. -/
private lemma abs_div_mul_sum_cos_le {d : ℕ} (hd : 0 < d) (α : ℝ) (θ : Fin d → ℝ) :
    |(α / d) * ∑ i : Fin d, Real.cos (θ i)| ≤ |α| := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [abs_mul, abs_div, Nat.abs_cast]
  have hsum : |∑ i : Fin d, Real.cos (θ i)| ≤ d := by
    calc
      |∑ i : Fin d, Real.cos (θ i)| ≤ ∑ i : Fin d, |Real.cos (θ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Real.abs_cos_le_one (θ i)
      _ = d := by simp
  calc
    |α| / d * |∑ i : Fin d, Real.cos (θ i)| ≤ |α| / d * d :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg α) hd_pos.le)
    _ = |α| := div_mul_cancel₀ _ hd_pos.ne'

/-- Uniform positive lower bound $\exp(-|\alpha|) \le c(x)$ on `benchmarkCost` for $d > 0$. -/
theorem exp_neg_abs_le_benchmarkCost {d : ℕ} (hd : 0 < d) (α β γ : ℝ) (xStar x : Fin d → ℝ) :
    Real.exp (-|α|) ≤ benchmarkCost α β γ xStar x := by
  rw [benchmarkCost_def, Real.exp_le_exp]
  exact neg_le_of_abs_le (abs_div_mul_sum_cos_le hd α fun i ↦ β * (x i - xStar i + γ))

/-- Uniform upper bound $c(x) \le \exp(|\alpha|)$ on `benchmarkCost` for $d > 0$. -/
theorem benchmarkCost_le_exp_abs {d : ℕ} (hd : 0 < d) (α β γ : ℝ) (xStar x : Fin d → ℝ) :
    benchmarkCost α β γ xStar x ≤ Real.exp |α| := by
  rw [benchmarkCost_def, Real.exp_le_exp]
  exact le_of_abs_le (abs_div_mul_sum_cos_le hd α fun i ↦ β * (x i - xStar i + γ))

/-- When $\gamma = 0$ and $d > 0$, the benchmark cost at the objective maximizer $x^*$ equals
$\exp(\alpha)$. -/
theorem benchmarkCost_self_zero_gamma {d : ℕ} (hd : 0 < d) (α β : ℝ) (xStar : Fin d → ℝ) :
    benchmarkCost α β 0 xStar xStar = Real.exp α := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [benchmarkCost_def]
  congr 1
  simp [div_mul_cancel₀ α hd_ne]

/-- When $\gamma = 0$, $\alpha \ge 0$, and $d > 0$, the objective maximizer $x^*$ is the most
expensive point in the domain: $c(x) \le c(x^*) = \exp(\alpha)$ for all $x$. -/
theorem benchmarkCost_le_self_zero_gamma {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (xStar x : Fin d → ℝ) :
    benchmarkCost α β 0 xStar x ≤ benchmarkCost α β 0 xStar xStar := by
  calc
    benchmarkCost α β 0 xStar x ≤ Real.exp |α| :=
      benchmarkCost_le_exp_abs hd α β 0 xStar x
    _ = Real.exp α := by rw [abs_of_nonneg hα]
    _ = benchmarkCost α β 0 xStar xStar :=
      (benchmarkCost_self_zero_gamma hd α β xStar).symm

/-- Counterexample to the literal Section 5.1 prose claim that $\gamma = \pi$ makes $x^*$ the
cheapest point for $c(x) = \exp(\frac{\alpha}{d}\sum_{i=1}^d \cos(\beta(x_i - x_i^* + \gamma)))$:
for $\alpha = 1 \in [0.75, 1.5]$, $\beta = 2 \in [2\pi/5.12, 6\pi/5.12]$, and $\gamma = \pi$,
$c(x^*) = e > e^{-1} = c(x^* + \frac{\pi}{2}\mathbf{1})$. -/
theorem benchmarkCost_pi_not_cheapest_counterexample :
    (0.75 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1.5 ∧
    2 * Real.pi / 5.12 ≤ 2 ∧ (2 : ℝ) ≤ 6 * Real.pi / 5.12 ∧
    benchmarkCost (d := 1) 1 2 Real.pi 0 (fun _ ↦ Real.pi / 2) <
      benchmarkCost (d := 1) 1 2 Real.pi 0 0 := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hlo : 2 * Real.pi / 5.12 ≤ 2 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hhi : (2 : ℝ) ≤ 6 * Real.pi / 5.12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  refine ⟨by norm_num, by norm_num, hlo, hhi, ?_⟩
  rw [benchmarkCost_def, benchmarkCost_def]
  have h1 : Real.cos (2 * (Real.pi / 2 - 0 + Real.pi)) = -1 := by
    have heq : 2 * (Real.pi / 2 - 0 + Real.pi) = Real.pi + 2 * Real.pi := by ring
    rw [heq, Real.cos_add_two_pi, Real.cos_pi]
  have h2 : Real.cos (2 * (0 - 0 + Real.pi)) = 1 := by
    have heq : 2 * (0 - 0 + Real.pi) = 2 * Real.pi := by ring
    rw [heq, Real.cos_two_pi]
  simp only [Nat.cast_one, div_one, Fin.sum_univ_one, Pi.zero_apply, one_mul, h1, h2]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- Sharp repair for the literal formula `benchmarkCost`: $x^*$ is the cheapest point whenever
$\cos(\beta \gamma) = -1$ (for instance $\beta = 1$ and $\gamma = \pi$), $\alpha \ge 0$, and
$d > 0$. -/
theorem benchmarkCost_self_le_of_cos_mul_eq_neg_one {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α)
    {β γ : ℝ} (hcos : Real.cos (β * γ) = -1) (xStar x : Fin d → ℝ) :
    benchmarkCost α β γ xStar xStar ≤ benchmarkCost α β γ xStar x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hself : benchmarkCost α β γ xStar xStar = Real.exp (-α) := by
    rw [benchmarkCost_def]
    congr 1
    simp [hcos, div_eq_mul_inv, hd_ne]
  calc
    benchmarkCost α β γ xStar xStar = Real.exp (-α) := hself
    _ = Real.exp (-|α|) := by rw [abs_of_nonneg hα]
    _ ≤ benchmarkCost α β γ xStar x := exp_neg_abs_le_benchmarkCost hd α β γ xStar x

/-- Phase-shifted benchmark cost function
$c_{\mathrm{shifted}}(x) = \exp(\frac{\alpha}{d}\sum_{i=1}^d \cos(\beta(x_i - x_i^*) + \gamma))$,
where $\gamma \in [0, 2\pi]$ acts as a pure phase shift independent of $\beta$. -/
noncomputable def benchmarkCostShifted {d : ℕ} (α β γ : ℝ) (xStar x : Fin d → ℝ) : ℝ :=
  Real.exp ((α / d) * ∑ i : Fin d, Real.cos (β * (x i - xStar i) + γ))

/-- For the phase-shifted benchmark cost `benchmarkCostShifted`, setting $\gamma = \pi$ makes
$x^*$ the cheapest point ($c_{\mathrm{shifted}}(x^*) = \exp(-\alpha) \le c_{\mathrm{shifted}}(x)$)
for every frequency $\beta \in \mathbb{R}$ when $\alpha \ge 0$ and $d > 0$. -/
theorem benchmarkCostShifted_self_pi_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (xStar x : Fin d → ℝ) :
    benchmarkCostShifted α β Real.pi xStar xStar ≤ benchmarkCostShifted α β Real.pi xStar x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hself : benchmarkCostShifted α β Real.pi xStar xStar = Real.exp (-α) := by
    rw [benchmarkCostShifted]
    congr 1
    simp [div_eq_mul_inv, hd_ne]
  calc
    benchmarkCostShifted α β Real.pi xStar xStar = Real.exp (-α) := hself
    _ = Real.exp (-|α|) := by rw [abs_of_nonneg hα]
    _ ≤ benchmarkCostShifted α β Real.pi xStar x := by
        rw [benchmarkCostShifted, Real.exp_le_exp]
        exact neg_le_of_abs_le (abs_div_mul_sum_cos_le hd α fun i ↦ β * (x i - xStar i) + Real.pi)

/-- Dropwave synthetic benchmark objective function
$f(x) = (1 + 12\sqrt{x_1^2 + x_2^2}) / (0.5(x_1^2 + x_2^2) + 2)$ on $\mathbb{R}^2$. -/
noncomputable def dropwaveObjective (x : Fin 2 → ℝ) : ℝ :=
  (1 + 12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) / ((1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + 2)

/-- Unfolding lemma for `dropwaveObjective`. -/
lemma dropwaveObjective_def (x : Fin 2 → ℝ) :
    dropwaveObjective x =
      (1 + 12 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) / ((1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + 2) := by rfl

/-- Evaluation of `dropwaveObjective` at the origin $x = 0$. -/
@[simp, grind =]
theorem dropwaveObjective_zero :
    dropwaveObjective 0 = 1 / 2 := by
  simp [dropwaveObjective_def]

/-- Strict positivity of `dropwaveObjective` everywhere on $\mathbb{R}^2$. -/
theorem dropwaveObjective_pos (x : Fin 2 → ℝ) :
    0 < dropwaveObjective x := by
  rw [dropwaveObjective_def]
  positivity

/-- Alpine1 synthetic benchmark objective function
$f(x) = \sum_{i=1}^d |x_i \sin(x_i) + 0.1 x_i|$ on $\mathbb{R}^d$. -/
noncomputable def alpine1Objective {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i * Real.sin (x i) + (1 / 10 : ℝ) * x i|

/-- Unfolding lemma for `alpine1Objective`. -/
lemma alpine1Objective_def {d : ℕ} (x : Fin d → ℝ) :
    alpine1Objective x = ∑ i : Fin d, |x i * Real.sin (x i) + (1 / 10 : ℝ) * x i| := by rfl

/-- Evaluation of `alpine1Objective` at the origin $x = 0$. -/
@[simp, grind =]
theorem alpine1Objective_zero (d : ℕ) :
    alpine1Objective (0 : Fin d → ℝ) = 0 := by
  simp [alpine1Objective_def]

/-- Nonnegativity of `alpine1Objective` everywhere on $\mathbb{R}^d$. -/
theorem alpine1Objective_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ alpine1Objective x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Ackley synthetic benchmark objective function (in maximization sign convention)
$f(x) = 20 \exp(-\frac{1}{5}\sqrt{\frac{1}{d}\sum_{i=1}^d x_i^2}) +
\exp(\frac{1}{d}\sum_{i=1}^d \cos(2\pi x_i)) - 20 - \exp(1)$ on $\mathbb{R}^d$. -/
noncomputable def ackleyObjective {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) +
    Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * x i)) - 20 - Real.exp 1

/-- Unfolding lemma for `ackleyObjective`. -/
lemma ackleyObjective_def {d : ℕ} (x : Fin d → ℝ) :
    ackleyObjective x =
      20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) +
        Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * x i)) - 20 -
          Real.exp 1 := by rfl

/-- Evaluation of `ackleyObjective` at the origin $x = 0$ for $d > 0$: equals $0$. -/
theorem ackleyObjective_zero {d : ℕ} (hd : 0 < d) :
    ackleyObjective (0 : Fin d → ℝ) = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ackleyObjective_def]
  simp [hd_ne]

/-- Global upper bound `ackleyObjective x ≤ 0` for $d > 0$, showing that $x^* = 0$ is the global
maximizer of `ackleyObjective`. -/
theorem ackleyObjective_nonpos {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    ackleyObjective x ≤ 0 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [ackleyObjective_def]
  have h1 : Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsqrt : 0 ≤ Real.sqrt ((d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2) := Real.sqrt_nonneg _
    linarith
  have h2 : Real.exp ((d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * x i)) ≤ Real.exp 1 := by
    rw [Real.exp_le_exp]
    have hsum : (∑ i : Fin d, Real.cos (2 * Real.pi * x i)) ≤ d := by
      calc
        (∑ i : Fin d, Real.cos (2 * Real.pi * x i)) ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
        _ = d := by simp
    calc
      (d : ℝ)⁻¹ * ∑ i : Fin d, Real.cos (2 * Real.pi * x i) ≤ (d : ℝ)⁻¹ * d :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      _ = 1 := inv_mul_cancel₀ hd_pos.ne'
  linarith

/-- Shekel5 offset parameter vector $b = (1, 2, 2, 4, 4) / 10$. -/
noncomputable def shekel5Weight (j : Fin 5) : ℝ :=
  match j.1 with
  | 0 => 1 / 10
  | 1 => 2 / 10
  | 2 => 2 / 10
  | 3 => 4 / 10
  | _ => 4 / 10

/-- Strict positivity of each Shekel5 weight parameter $b_j > 0$. -/
theorem shekel5Weight_pos (j : Fin 5) :
    0 < shekel5Weight j := by
  fin_cases j <;> norm_num [shekel5Weight]

/-- Shekel5 center matrix $C \in \mathbb{R}^{4 \times 5}$. -/
def shekel5Center (i : Fin 4) (j : Fin 5) : ℝ :=
  match j.1 with
  | 0 => 4
  | 1 => 1
  | 2 => 8
  | 3 => 6
  | _ => if i.1 % 2 = 0 then 3 else 7

/-- Shekel5 synthetic benchmark objective function
$f(x) = \sum_{j=1}^5 (\sum_{i=1}^4 (x_i - C_{ij})^2 + b_j)^{-1}$ on $\mathbb{R}^4$. -/
noncomputable def shekel5Objective (x : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 5, ((∑ i : Fin 4, (x i - shekel5Center i j) ^ 2) + shekel5Weight j)⁻¹

/-- Unfolding lemma for `shekel5Objective`. -/
lemma shekel5Objective_def (x : Fin 4 → ℝ) :
    shekel5Objective x =
      ∑ j : Fin 5, ((∑ i : Fin 4, (x i - shekel5Center i j) ^ 2) + shekel5Weight j)⁻¹ := by rfl

/-- Strict positivity of `shekel5Objective` everywhere on $\mathbb{R}^4$. -/
theorem shekel5Objective_pos (x : Fin 4 → ℝ) :
    0 < shekel5Objective x := by
  rw [shekel5Objective_def]
  refine Finset.sum_pos (fun j _ ↦ inv_pos.mpr ?_) Finset.univ_nonempty
  have hsq : 0 ≤ ∑ i : Fin 4, (x i - shekel5Center i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith [shekel5Weight_pos j]

/-- Global upper bound $\sum_{j=1}^5 b_j^{-1}$ on `shekel5Objective`. -/
theorem shekel5Objective_le_sum_inv_weight (x : Fin 4 → ℝ) :
    shekel5Objective x ≤ ∑ j : Fin 5, (shekel5Weight j)⁻¹ := by
  rw [shekel5Objective_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : 0 ≤ ∑ i : Fin 4, (x i - shekel5Center i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact inv_anti₀ (shekel5Weight_pos j) (le_add_of_nonneg_left hsq)

/-- Energy-aware robot pushing distance objective
$f(z, t) = \|w_{\mathrm{target}} - w_{\mathrm{push}}(z, t)\|_2$ in $\mathbb{R}^2$. -/
noncomputable def robotPushDistance (wTarget wPush : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((wTarget 0 - wPush 0) ^ 2 + (wTarget 1 - wPush 1) ^ 2)

/-- Unfolding lemma for `robotPushDistance`. -/
lemma robotPushDistance_def (wTarget wPush : Fin 2 → ℝ) :
    robotPushDistance wTarget wPush =
      Real.sqrt ((wTarget 0 - wPush 0) ^ 2 + (wTarget 1 - wPush 1) ^ 2) := by rfl

/-- Nonnegativity of `robotPushDistance`. -/
theorem robotPushDistance_nonneg (wTarget wPush : Fin 2 → ℝ) :
    0 ≤ robotPushDistance wTarget wPush :=
  Real.sqrt_nonneg _

/-- The robot pushing distance vanishes when the pushed object reaches the target location. -/
@[simp, grind =]
theorem robotPushDistance_self (w : Fin 2 → ℝ) :
    robotPushDistance w w = 0 := by
  simp [robotPushDistance_def]

/-- Energy-aware robot pushing evaluation cost
$c(z, t) = \|w_{\mathrm{push}}(z, t)\|_2 + \varepsilon$ in $\mathbb{R}^2$. -/
noncomputable def robotPushCost (ε : ℝ) (wPush : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (wPush 0 ^ 2 + wPush 1 ^ 2) + ε

/-- Unfolding lemma for `robotPushCost`. -/
lemma robotPushCost_def (ε : ℝ) (wPush : Fin 2 → ℝ) :
    robotPushCost ε wPush = Real.sqrt (wPush 0 ^ 2 + wPush 1 ^ 2) + ε := by rfl

/-- The robot pushing evaluation cost is bounded below by the baseline energy constant
$\varepsilon$. -/
theorem le_robotPushCost (ε : ℝ) (wPush : Fin 2 → ℝ) :
    ε ≤ robotPushCost ε wPush := by
  rw [robotPushCost_def]
  linarith [Real.sqrt_nonneg (wPush 0 ^ 2 + wPush 1 ^ 2)]

/-- Strict positivity of `robotPushCost` whenever $\varepsilon > 0$. -/
theorem robotPushCost_pos {ε : ℝ} (hε : 0 < ε) (wPush : Fin 2 → ℝ) :
    0 < robotPushCost ε wPush :=
  hε.trans_le (le_robotPushCost ε wPush)

end BenchmarkFunctions

end Papers.arxiv_2111_06537
