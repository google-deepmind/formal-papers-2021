module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_07493.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_07493.Existence
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Optimal Control Reformulation

Reformulation of relaxed continuous-time finite-state mean field games as finite-dimensional
mixed-constraint optimal control problems on `[t₀, T]`: objective functionals `J`, `J_k`, and `J'`,
integral-of-Hamiltonian-gap identity, nonnegativity of `J` and `J_k`, five-way equivalence between
relaxed MFG equilibria and optimal/zero-value control processes, three-way equivalence for the
reduced control problem when `m₀` has strictly positive coordinates, and a concrete regular
two-state counterexample witnessing the running-payoff sign discrepancy in the printed formula for
`J`.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame.controlObjective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.coordControlObjective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.reducedControlObjective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.coordControlObjective_eq_controlObjective`: full,
  coordinate, and
  reduced optimal-control objective functionals.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsAdmissibleControlProcess`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsOptimalControlSolution`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsReducedOptimalControlSolution`,
  `Papers.arxiv_2103_07493.mem_probSimplex_and_forall_ne_zero_iff`: admissible and optimal control
  processes and
  equivalence between nonzero coordinates on `Σ^d` and membership in `Convex.probSimplexInt`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.sum_mul_sub_eq_integral_hamiltonian_gap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlObjective_eq_integral_hamiltonian_gap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.coordControlObjective_nonneg`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlObjective_eq_sum_coordControlObjective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlObjective_nonneg`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.reducedControlObjective_nonneg`:
  Hamiltonian-gap integral
  representation, superposition formula, and nonnegativity of the control objectives.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlObjective_eq_zero_of_isMFGSolutionWith`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_coord_zero_objective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_exists_zero_objective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_forall_zero_objective`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_exists_optimalControl`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_forall_optimalControl`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.optimal_control_tfae`: five-way equivalence
  between relaxed
  MFG equilibria and optimal or zero-value control processes.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.reduced_optimal_control_tfae`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.reduced_optimal_control_tfae_probSimplexInt`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_reducedOptimalControl`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolutionWith_iff_reduced_zero_objective`:
  three-way
  equivalence for the reduced control problem under strictly positive initial coordinates.
* `Papers.arxiv_2103_07493.MeanFieldGame.printedControlObjective`,
  `Papers.arxiv_2103_07493.signDiscrepancyMFG`,
  `Papers.arxiv_2103_07493.isRegular_signDiscrepancyMFG`,
  `Papers.arxiv_2103_07493.exists_mfg_printedControlObjective_eq_neg_two`: regular two-state
  witness showing that
  the `+ ∫` formula printed in `` takes value `-2 < 0` at equilibrium.

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 189–303):
* ``, ``, ``,
  ``, `` (lines 190–208):
  `MeanFieldGame.controlObjective`, `MeanFieldGame.IsAdmissibleControlProcess`,
  `MeanFieldGame.IsOptimalControlSolution`.
* ``, ``, ``, ``,
  `` (lines 210–237): `MeanFieldGame.coordControlObjective`,
  `MeanFieldGame.coordControlObjective_eq_controlObjective`,
  `MeanFieldGame.IsRegular.controlObjective_eq_integral_hamiltonian_gap`,
  `MeanFieldGame.IsRegular.coordControlObjective_nonneg`,
  `MeanFieldGame.IsRegular.controlObjective_eq_sum_coordControlObjective`,
  `MeanFieldGame.IsRegular.controlObjective_nonneg`.
* `` with items ``–
  `` (lines 241–287):
  `MeanFieldGame.IsRegular.optimal_control_tfae` and companion `iff` characterizations.
* Unnumbered corollary of `` on `J'` (lines 289–302):
  `MeanFieldGame.reducedControlObjective`, `MeanFieldGame.IsReducedOptimalControlSolution`,
  `MeanFieldGame.IsRegular.reduced_optimal_control_tfae`,
  `MeanFieldGame.IsRegular.reduced_optimal_control_tfae_probSimplexInt`.

## Formalization Notes

* In `` (line 193 of `arXiv:2103.07493v2`), the running-payoff integral in
  `J` is printed with a plus sign (`+ \int_{t_0}^T \mu(t) g(t, m(t), \nu(t))\,dt`), whereas the
  coordinate objective `` (line 225), the superposition identity
  `` (line 235), the reduced objective `J'` (line 293), and the viability
  identity in Section `` (lines 357–358) all use a minus sign
  (`- \int_{t_0}^T \mu(t) g(t, m(t), \nu(t))\,dt`). With `+ \int`, both ``
  (`J ≥ 0`) and `` (`J = 0` at equilibrium) fail on the regular
  two-state game `signDiscrepancyMFG`, where `printedControlObjective = -2 < 0` at equilibrium
  (`exists_mfg_printedControlObjective_eq_neg_two`). `MeanFieldGame.controlObjective` uses `- \int`.
* In `` (line 251), `(\phi^*(\cdot), m^*(\cdot), \mu^*(\cdot),
  \nu(\cdot))` is written with `\nu(\cdot)` in place of `\nu^*(\cdot)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Control objectives and admissible/optimal control processes -/

section ObjectiveDefs

variable {d : ℕ} {U : Type*}

/-- Optimal-control objective functional
`J(φ, m, μ, ν) = μ(t₀) φ(t₀) - μ(T) σ(m(T)) - ∫_{t₀}^T μ(t) g(t, m(t), ν(t)) dt`
for a costate-distribution-adjoint-control process `(φ, m, μ, ν)` on `[t₀, G.horizon]`. -/
def MeanFieldGame.controlObjective [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : ℝ :=
  ∑ i : Fin d, μ t₀ i * φ t₀ i -
    ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) -
    ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i

/-- Definitional expansion of `MeanFieldGame.controlObjective`. -/
theorem MeanFieldGame.controlObjective_def [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.controlObjective t₀ φ m μ ν =
      ∑ i : Fin d, μ t₀ i * φ t₀ i -
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) -
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

@[simp, grind =]
theorem MeanFieldGame.controlObjective_apply [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.controlObjective t₀ φ m μ ν =
      ∑ i : Fin d, μ t₀ i * φ t₀ i -
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) -
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

/-- Coordinate optimal-control objective functional
`J_k(φ, m, μ^k, ν) = φ_k(t₀) - μ^k(T) σ(m(T)) - ∫_{t₀}^T μ^k(t) g(t, m(t), ν(t)) dt`
for a representative player starting in state `k` at time `t₀`. -/
def MeanFieldGame.coordControlObjective [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (k : Fin d) (φ m μk : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) : ℝ :=
  φ t₀ k -
    ∑ i : Fin d, μk G.horizon i * G.terminalPayoff i (m G.horizon) -
    ∫ t in t₀..G.horizon, ∑ i : Fin d, μk t i * G.relaxedRunningPayoff t (m t) (ν t) i

/-- Definitional expansion of `MeanFieldGame.coordControlObjective`. -/
theorem MeanFieldGame.coordControlObjective_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (k : Fin d) (φ m μk : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.coordControlObjective t₀ k φ m μk ν =
      φ t₀ k -
        ∑ i : Fin d, μk G.horizon i * G.terminalPayoff i (m G.horizon) -
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μk t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

@[simp, grind =]
theorem MeanFieldGame.coordControlObjective_apply [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (k : Fin d) (φ m μk : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.coordControlObjective t₀ k φ m μk ν =
      φ t₀ k -
        ∑ i : Fin d, μk G.horizon i * G.terminalPayoff i (m G.horizon) -
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μk t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

/-- When `μk t₀ = e_k`, the coordinate objective `G.coordControlObjective t₀ k φ m μk ν` coincides
with `G.controlObjective t₀ φ m μk ν`. -/
theorem MeanFieldGame.coordControlObjective_eq_controlObjective [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (k : Fin d) (φ m μk : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (hinit : μk t₀ = EuclideanSpace.single k 1) :
    G.coordControlObjective t₀ k φ m μk ν = G.controlObjective t₀ φ m μk ν := by
  rw [MeanFieldGame.coordControlObjective_def, MeanFieldGame.controlObjective_def, hinit]
  congr 2
  have hsingle (i : Fin d) :
      (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i * φ t₀ i =
        if i = k then φ t₀ k else 0 := by
    rw [PiLp.single_apply]
    split_ifs with hik <;> simp [hik]
  simp_rw [hsingle]
  simp

/-- Reduced optimal-control objective functional
`J'(φ, m, ν) = m(t₀) φ(t₀) - m(T) σ(m(T)) - ∫_{t₀}^T m(t) g(t, m(t), ν(t)) dt`
obtained by setting the auxiliary flow equal to the population distribution flow `m`. -/
def MeanFieldGame.reducedControlObjective [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : ℝ :=
  G.controlObjective t₀ φ m m ν

/-- Definitional expansion of `MeanFieldGame.reducedControlObjective` in terms of
`MeanFieldGame.controlObjective`. -/
theorem MeanFieldGame.reducedControlObjective_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.reducedControlObjective t₀ φ m ν = G.controlObjective t₀ φ m m ν := rfl

@[simp, grind =]
theorem MeanFieldGame.reducedControlObjective_apply [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.reducedControlObjective t₀ φ m ν =
      ∑ i : Fin d, m t₀ i * φ t₀ i -
        ∑ i : Fin d, m G.horizon i * G.terminalPayoff i (m G.horizon) -
        ∫ t in t₀..G.horizon, ∑ i : Fin d, m t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

/-- Admissibility of a control process `(φ, m, μ, ν)` on `[t₀, G.horizon]` with initial
distributions `m(t₀) = m₀`, `μ(t₀) = μ₀` and terminal costate condition `φ(T) = σ(m(T))`. -/
def MeanFieldGame.IsAdmissibleControlProcess [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ μ₀ : EuclideanSpace ℝ (Fin d))
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  IsRelaxedStrategyOn t₀ G.horizon ν ∧
  G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
  G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μ ∧
  G.SolvesBellmanOn t₀ G.horizon m φ ∧
  m t₀ = m₀ ∧
  μ t₀ = μ₀ ∧
  φ G.horizon = G.terminalVec (m G.horizon)

/-- Definitional expansion of `MeanFieldGame.IsAdmissibleControlProcess`. -/
theorem MeanFieldGame.isAdmissibleControlProcess_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ μ₀ : EuclideanSpace ℝ (Fin d))
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν =
      (IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      m t₀ = m₀ ∧
      μ t₀ = μ₀ ∧
      φ G.horizon = G.terminalVec (m G.horizon)) := rfl

@[simp, grind =]
theorem MeanFieldGame.isAdmissibleControlProcess_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ μ₀ : EuclideanSpace ℝ (Fin d)}
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν ↔
      IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      m t₀ = m₀ ∧
      μ t₀ = μ₀ ∧
      φ G.horizon = G.terminalVec (m G.horizon) := Iff.rfl

/-- Optimality of `(φ, m, μ, ν)` for the mixed-constraint optimal control problem from
`(t₀, m₀, μ₀)`: `(φ, m, μ, ν)` is admissible and minimizes `G.controlObjective t₀` among all
admissible processes `(φ', m', μ', ν')` with the same initial data `(t₀, m₀, μ₀)`. -/
def MeanFieldGame.IsOptimalControlSolution [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ μ₀ : EuclideanSpace ℝ (Fin d))
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν ∧
  ∀ (φ' m' μ' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
    G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ' m' μ' ν' →
      G.controlObjective t₀ φ m μ ν ≤ G.controlObjective t₀ φ' m' μ' ν'

/-- Definitional expansion of `MeanFieldGame.IsOptimalControlSolution`. -/
theorem MeanFieldGame.isOptimalControlSolution_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ μ₀ : EuclideanSpace ℝ (Fin d))
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.IsOptimalControlSolution t₀ m₀ μ₀ φ m μ ν =
      (G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν ∧
      ∀ (φ' m' μ' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
        G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ' m' μ' ν' →
          G.controlObjective t₀ φ m μ ν ≤ G.controlObjective t₀ φ' m' μ' ν') := rfl

@[simp, grind =]
theorem MeanFieldGame.isOptimalControlSolution_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ μ₀ : EuclideanSpace ℝ (Fin d)}
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsOptimalControlSolution t₀ m₀ μ₀ φ m μ ν ↔
      G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν ∧
      ∀ (φ' m' μ' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
        G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ' m' μ' ν' →
          G.controlObjective t₀ φ m μ ν ≤ G.controlObjective t₀ φ' m' μ' ν' := Iff.rfl

/-- Optimality of `(φ, m, ν)` for the reduced optimal control problem minimizing
`G.reducedControlObjective t₀` over all relaxed control triples `(φ', m', ν')` satisfying the
nonlinear Kolmogorov equation from `m₀` and the backward Bellman equation with terminal condition
`φ'(T) = σ(m'(T))`. -/
def MeanFieldGame.IsReducedOptimalControlSolution [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  IsRelaxedStrategyOn t₀ G.horizon ν ∧
  G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
  G.SolvesBellmanOn t₀ G.horizon m φ ∧
  m t₀ = m₀ ∧
  φ G.horizon = G.terminalVec (m G.horizon) ∧
  ∀ (φ' m' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
    IsRelaxedStrategyOn t₀ G.horizon ν' →
    G.SolvesKolmogorovOn t₀ G.horizon ν' m' →
    G.SolvesBellmanOn t₀ G.horizon m' φ' →
    m' t₀ = m₀ →
    φ' G.horizon = G.terminalVec (m' G.horizon) →
      G.reducedControlObjective t₀ φ m ν ≤ G.reducedControlObjective t₀ φ' m' ν'

/-- Definitional expansion of `MeanFieldGame.IsReducedOptimalControlSolution`. -/
theorem MeanFieldGame.isReducedOptimalControlSolution_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.IsReducedOptimalControlSolution t₀ m₀ φ m ν =
      (IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      m t₀ = m₀ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      ∀ (φ' m' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
        IsRelaxedStrategyOn t₀ G.horizon ν' →
        G.SolvesKolmogorovOn t₀ G.horizon ν' m' →
        G.SolvesBellmanOn t₀ G.horizon m' φ' →
        m' t₀ = m₀ →
        φ' G.horizon = G.terminalVec (m' G.horizon) →
          G.reducedControlObjective t₀ φ m ν ≤ G.reducedControlObjective t₀ φ' m' ν') := rfl

@[simp, grind =]
theorem MeanFieldGame.isReducedOptimalControlSolution_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {φ m : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsReducedOptimalControlSolution t₀ m₀ φ m ν ↔
      IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      m t₀ = m₀ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      ∀ (φ' m' : ℝ → EuclideanSpace ℝ (Fin d)) (ν' : ℝ → Fin d → ProbabilityMeasure U),
        IsRelaxedStrategyOn t₀ G.horizon ν' →
        G.SolvesKolmogorovOn t₀ G.horizon ν' m' →
        G.SolvesBellmanOn t₀ G.horizon m' φ' →
        m' t₀ = m₀ →
        φ' G.horizon = G.terminalVec (m' G.horizon) →
          G.reducedControlObjective t₀ φ m ν ≤ G.reducedControlObjective t₀ φ' m' ν' := Iff.rfl

/-- A point of the probability simplex `Convex.probSimplex (Fin d)` has all coordinates nonzero if
and only if it belongs to the relative interior `Convex.probSimplexInt (Fin d)`. -/
theorem mem_probSimplex_and_forall_ne_zero_iff {μ₀ : EuclideanSpace ℝ (Fin d)} :
    (μ₀ ∈ Convex.probSimplex (Fin d) ∧ ∀ i : Fin d, μ₀ i ≠ 0) ↔
      μ₀ ∈ Convex.probSimplexInt (Fin d) := by
  rw [Convex.mem_probSimplexInt_iff]
  refine ⟨fun ⟨hsimp, hnz⟩ ↦ ⟨hsimp, fun i ↦ ?_⟩, fun ⟨hsimp, hpos⟩ ↦ ⟨hsimp, fun i ↦ (hpos i).ne'⟩⟩
  exact lt_of_le_of_ne ((Convex.mem_probSimplex_iff.mp hsimp).1 i) (hnz i).symm

private lemma neZero_of_mem_probSimplex {m₀ : EuclideanSpace ℝ (Fin d)}
    (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  have hsum := (Convex.mem_probSimplex_iff.mp hm₀).2
  simp at hsum

end ObjectiveDefs

/-! ### 2. Hamiltonian-gap identity, superposition, and nonnegativity of `J` -/

section HamiltonianGapAndNonnegativity

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private lemma integrable_of_continuous_prob {f : U → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure U) : Integrable f (μ : Measure U) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_integral_pair :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦
      ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]
  intro ⟨f₀, μ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hball : Metric.ball f₀ (ε / 2) ∈ 𝓝 f₀ := Metric.ball_mem_nhds f₀ hε2
  have hμ : {μ : ProbabilityMeasure U | |∫ u, f₀ u ∂(μ : Measure U) -
      ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2} ∈ 𝓝 μ₀ := by
    have hct := (ProbabilityMeasure.continuous_integral_continuousMap f₀).continuousAt (x := μ₀)
    exact (Metric.tendsto_nhds.mp hct) (ε / 2) hε2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hball hμ] with p hp
  rcases p with ⟨f, μ⟩
  have hf : dist f f₀ < ε / 2 := hp.1
  have hμ' : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := hp.2
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with hU | hU
    · have : (μ : Measure U) = 0 := Measure.eq_zero_of_isEmpty (μ : Measure U)
      simp [this, hε2]
    · have hi1 := integrable_of_continuous_prob f.continuous μ
      have hi2 := integrable_of_continuous_prob f₀.continuous μ
      rw [← integral_sub hi1 hi2]
      have hnorm : ‖∫ u, (f u - f₀ u) ∂(μ : Measure U)‖ ≤
          ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) := norm_integral_le_integral_norm _
      have hmono : ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) ≤
          ∫ _u, dist f f₀ ∂(μ : Measure U) :=
        integral_mono (hi1.sub hi2).norm (integrable_const _) fun u ↦ by
          simpa only [Real.norm_eq_abs, Real.dist_eq] using
            ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) u
      rw [Real.norm_eq_abs] at hnorm
      have hconst : ∫ _u, dist f f₀ ∂(μ : Measure U) = dist f f₀ := by
        simp only [integral_const, probReal_univ, one_smul]
      exact (hnorm.trans (hmono.trans_eq hconst)).trans_lt hf
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ u, f u ∂(μ : Measure U)) (∫ u, f₀ u ∂(μ : Measure U))
    (∫ u, f₀ u ∂(μ₀ : Measure U)), hdiff, hμ']

private lemma measurable_relaxed_integral_of_continuous {T : ℝ}
    {F : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U → ℝ} (hF : Continuous F)
    {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (i : Fin d) :
    Measurable fun t : Icc s r ↦
      ∫ u, F (⟨t.1, hs.trans t.2.1, t.2.2.trans hr⟩, ⟨m t.1, hm_simp t.1 t.2⟩, u)
        ∂(ν t.1 i : Measure U) := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hν_meas := isRelaxedStrategyOn_iff_measurable.mp hν i
  let Fcur : C(Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)), C(U, ℝ)) :=
    (⟨fun q : (Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d))) × U ↦ F (q.1.1, q.1.2, q.2),
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩ :
      C((Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d))) × U, ℝ)).curry
  have hsub_cont : Continuous fun t : Icc s r ↦
      Fcur (⟨t.1, hs.trans t.2.1, t.2.2.trans hr⟩, ⟨m t.1, hm_simp t.1 t.2⟩) :=
    Fcur.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _))
  exact continuous_integral_pair.measurable.comp (hsub_cont.measurable.prodMk hν_meas)

private lemma abs_relaxed_integral_le {T C : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → U → ℝ}
    (hF_cont : Continuous fun p : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U ↦
      F p.1.1 p.2.1 p.2.2)
    (hF_bdd : ∀ t ∈ Icc 0 T, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U, |F t m u| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (μ : ProbabilityMeasure U) :
    |∫ u, F t m u ∂(μ : Measure U)| ≤ C := by
  have hmap : Continuous fun u : U ↦
      ((⟨t, ht⟩ : Icc (0 : ℝ) T), (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hi := integrable_of_continuous_prob (hF_cont.comp hmap) μ
  have h1 : ‖∫ u, F t m u ∂(μ : Measure U)‖ ≤ ∫ u, ‖F t m u‖ ∂(μ : Measure U) :=
    norm_integral_le_integral_norm _
  rw [Real.norm_eq_abs] at h1
  have h2 : ∫ u, ‖F t m u‖ ∂(μ : Measure U) ≤ ∫ _u, C ∂(μ : Measure U) :=
    integral_mono hi.norm (integrable_const C) fun u ↦ by
      simpa only [Real.norm_eq_abs] using hF_bdd t ht m hm u
  simpa only [integral_const, probReal_univ, one_smul] using h1.trans h2

private lemma integrableOn_real_of_measurable_subtype_bounded {s r B : ℝ} (hsr : s ≤ r)
    {f : ℝ → ℝ} (hmeas : Measurable fun t : Icc s r ↦ f t.1)
    (hbdd : ∀ t ∈ Icc s r, |f t| ≤ B) :
    IntegrableOn f (Icc s r) := by
  have hext_meas : Measurable fun τ : ℝ ↦
      if τ ∈ Icc s r then f (Set.projIcc s r hsr τ).1 else 0 :=
    Measurable.ite measurableSet_Icc (hmeas.comp continuous_projIcc.measurable) measurable_const
  have hae : AEStronglyMeasurable f (volume.restrict (Icc s r)) := by
    refine hext_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [ite_eq_left, hτ, Set.projIcc_of_mem hsr hτ]
  refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simpa only [Real.norm_eq_abs] using hbdd τ hτ

private lemma integrableOn_relaxed_pairing {T C : ℝ}
    {F : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → U → ℝ}
    (hF_cont : ∀ i : Fin d,
      Continuous fun p : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U ↦
        F i p.1.1 p.2.1 p.2.2)
    (hF_bdd : ∀ t ∈ Icc 0 T, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U, ∀ i : Fin d,
      |F i t m u| ≤ C)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U))
      (Icc s r) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
  have hμi_meas (i : Fin d) : Measurable fun t : Icc s r ↦ μ t.1 i :=
    (continuousOn_iff_continuous_domRestrict.mp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp_continuousOn hμ_cont)).measurable
  refine integrableOn_real_of_measurable_subtype_bounded (B := (d : ℝ) * (max M 0 * C)) hsr
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (hμi_meas i).mul
        (measurable_relaxed_integral_of_continuous (hF_cont i) hs hr hm_cont hm_simp hν i))
    fun τ hτ ↦ ?_
  have hτT : τ ∈ Icc 0 T := ⟨hs.trans hτ.1, hτ.2.trans hr⟩
  calc |∑ i : Fin d, μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U)|
    _ ≤ ∑ i : Fin d, |μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, max M 0 * C := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        have hμi : |μ τ i| ≤ max M 0 := by
          have h0 : |μ τ i| ≤ ‖μ τ‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (μ τ) i
          exact h0.trans ((hM τ hτ).trans (le_max_left M 0))
        exact mul_le_mul hμi
          (abs_relaxed_integral_le (hF_cont i)
            (fun t ht m' hm' u ↦ hF_bdd t ht m' hm' u i) hτT (hm_simp τ hτ) (ν τ i))
          (abs_nonneg _) (le_max_right M 0)
    _ = (d : ℝ) * (max M 0 * C) := by simp

private lemma integrableOn_linearKolmogorov_coord {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (j : Fin d) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j)
      (Icc s r) := by
  obtain ⟨C, -, hC⟩ := hG.exists_rateMatrix_bound
  exact integrableOn_relaxed_pairing (fun i ↦ hG.continuous_rateMatrix i j)
    (fun t ht m' hm' u i ↦ hC t ht m' hm' u i j) hs hsr hr hm_cont hm_simp hμ_cont hν

private lemma integrableOn_runningPayoff_pairing {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRunningPayoff τ (m τ) (ν τ) i)
      (Icc s r) := by
  obtain ⟨C, -, hC⟩ := hG.exists_runningPayoff_bound
  exact integrableOn_relaxed_pairing hG.continuous_runningPayoff hC hs hsr hr hm_cont hm_simp
    hμ_cont hν

private lemma integrableOn_hamiltonian_gap_pairing {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ_cont : ContinuousOn μ (Icc s r)) (hφ_cont : ContinuousOn φ (Icc s r)) :
    IntegrableOn
      (fun t ↦ ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
            G.relaxedRunningPayoff t (m t) (ν t) i)))
      (Icc s r) := by
  have hH_cont := hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ_cont
  have hH_int : IntegrableOn (fun t ↦ ∑ i : Fin d, μ t i * G.hamiltonianCoord t (m t) (φ t) i)
      (Icc s r) := by
    have hc : ContinuousOn (fun t ↦ ∑ i : Fin d, μ t i * (G.hamiltonian t (m t) (φ t)) i)
        (Icc s r) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hμ_cont).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hH_cont)
    exact hc.integrableOn_Icc
  have hQ_int : IntegrableOn
      (fun t ↦ ∑ j : Fin d,
        (∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) * φ t j)
      (Icc s r) := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
    have h1 := integrableOn_linearKolmogorov_coord hG hs hsr hr hm_cont hm_simp hμ_cont hν j
    have hφj_ae : AEStronglyMeasurable (fun t ↦ φ t j) (volume.restrict (Icc s r)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
        hφ_cont).aestronglyMeasurable measurableSet_Icc
    refine (h1.norm.mul_const (max Mφ 0)).mono' (h1.aestronglyMeasurable.mul hφj_ae) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    have hφj : ‖φ t j‖ ≤ max Mφ 0 :=
      (PiLp.norm_apply_le (φ t) j).trans ((hMφ t ht).trans (le_max_left Mφ 0))
    exact mul_le_mul_of_nonneg_left hφj (norm_nonneg _)
  have hg_int := integrableOn_runningPayoff_pairing hG hs hsr hr hm_cont hm_simp hμ_cont hν
  refine ((hH_int.sub hQ_int).sub hg_int).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  simp only [Pi.sub_apply]
  have hswap : ∑ j : Fin d, (∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) * φ t j =
      ∑ i : Fin d, μ t i * ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Subinterval Hamiltonian-gap identity: along any linear Kolmogorov solution `μ` and backward
Bellman solution `φ` on `[s, r] ⊆ [0, G.horizon]`, the difference
`μ(s) φ(s) - μ(r) φ(r) - ∫_s^r μ(t) g(t, m(t), ν(t)) dt` equals the integral of the `μ`-weighted
Hamiltonian optimality gap on `[s, r]`. -/
theorem MeanFieldGame.IsRegular.sum_mul_sub_eq_integral_hamiltonian_gap
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ)
    (hφ : G.SolvesBellmanOn s r m φ) :
    (∑ i : Fin d, μ s i * φ s i) - (∑ i : Fin d, μ r i * φ r i) -
        (∫ t in s..r, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i) =
      ∫ t in s..r, ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
            G.relaxedRunningPayoff t (m t) (ν t) i)) := by
  have hμ_pair (j : Fin d) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hsr
      (integrableOn_linearKolmogorov_coord hG hs hsr hr hm_cont hm_simp hμ.1 hν j)).mpr
      fun t ht ↦ hμ.2.2 t ht j
  have hφ_pair :=
    hG.bellman_absolutelyContinuousOnInterval_and_ae_hasDerivAt hs hsr hr hm_cont hm_simp hφ
  have hprod_ac (j : Fin d) : AbsolutelyContinuousOnInterval (fun t ↦ μ t j * φ t j) s r :=
    (hμ_pair j).1.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.comp_absolutelyContinuousOnInterval
        hφ_pair.1)
  have hsum_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∑ j : Fin d, μ t j * φ t j) s r := by
    have hfin : ∀ S : Finset (Fin d),
        AbsolutelyContinuousOnInterval (fun t ↦ ∑ j ∈ S, μ t j * φ t j) s r := fun S ↦
      Finset.cons_induction
        (by simpa using
          (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
        (fun j S' hj ih ↦ ((hprod_ac j).add ih).congr fun t _ ↦ by
          change μ t j * φ t j + ∑ x ∈ S', μ t x * φ t x = _
          rw [Finset.sum_cons hj]) S
    exact hfin Finset.univ
  have hftc : (∑ j : Fin d, μ r j * φ r j) - (∑ j : Fin d, μ s j * φ s j) =
      ∫ t in s..r, ∑ i : Fin d, μ t i *
        ((∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j) -
          G.hamiltonianCoord t (m t) (φ t) i) := by
    rw [← hsum_ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    have hμ_all : ∀ᵐ t ∂volume.restrict (Icc s r), ∀ j : Fin d,
        HasDerivAt (fun τ ↦ μ τ j)
          (∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) t :=
      ae_all_iff.mpr fun j ↦ (hμ_pair j).2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hμ_all,
      (ae_restrict_iff' measurableSet_Icc).mp hφ_pair.2] with t hμt hφt ht
    have htI : t ∈ Icc s r := Ioc_subset_Icc_self (uIoc_of_le hsr ▸ ht)
    have hd_sum : HasDerivAt (fun τ ↦ ∑ j : Fin d, μ τ j * φ τ j)
        (∑ j : Fin d,
          ((∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) * φ t j +
            μ t j * (-G.hamiltonianCoord t (m t) (φ t) j))) t :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hφj : HasDerivAt (fun τ ↦ φ τ j) (-G.hamiltonianCoord t (m t) (φ t) j) t := by
          have hk := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hφt htI)
          exact hk.congr_deriv rfl
        exact (hμt htI j).mul hφj
    rw [hd_sum.deriv, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin d,
        (∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) * φ t j =
        ∑ i : Fin d, μ t i * ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hneg : (∑ i : Fin d, μ s i * φ s i) - (∑ i : Fin d, μ r i * φ r i) =
      ∫ t in s..r, ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j) := by
    calc (∑ i : Fin d, μ s i * φ s i) - (∑ i : Fin d, μ r i * φ r i)
      _ = -((∑ i : Fin d, μ r i * φ r i) - (∑ i : Fin d, μ s i * φ s i)) := by ring
      _ = -∫ t in s..r, ∑ i : Fin d, μ t i *
            ((∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j) -
              G.hamiltonianCoord t (m t) (φ t) i) := by rw [hftc]
      _ = ∫ t in s..r, ∑ i : Fin d, μ t i *
            (G.hamiltonianCoord t (m t) (φ t) i -
              ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun t _ ↦ by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hg_ii : IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i) volume s r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
      (integrableOn_runningPayoff_pairing hG hs hsr hr hm_cont hm_simp hμ.1 hν)
  have hgap_ii : IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
            G.relaxedRunningPayoff t (m t) (ν t) i))) volume s r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
      (integrableOn_hamiltonian_gap_pairing hG hs hsr hr hm_cont hm_simp hν hμ.1 hφ.1)
  have hfirst_ii : IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j)) volume s r :=
    (hgap_ii.add hg_ii).congr fun t _ ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg, ← intervalIntegral.integral_sub hfirst_ii hg_ii]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integral-of-Hamiltonian-gap representation of `MeanFieldGame.controlObjective` along any
linear Kolmogorov solution `μ` and backward Bellman solution `φ` satisfying
`φ(T) = σ(m(T))`. -/
theorem MeanFieldGame.IsRegular.controlObjective_eq_integral_hamiltonian_gap
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ G.horizon ν)
    (hμ : G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μ)
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon)) :
    G.controlObjective t₀ φ m μ ν =
      ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i *
        (G.hamiltonianCoord t (m t) (φ t) i -
          (∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
            G.relaxedRunningPayoff t (m t) (ν t) i)) := by
  rw [MeanFieldGame.controlObjective_def]
  have hterm : ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) =
      ∑ i : Fin d, μ G.horizon i * φ G.horizon i := by
    rw [hφT]
    rfl
  rw [hterm]
  exact hG.sum_mul_sub_eq_integral_hamiltonian_gap ht₀.1 ht₀.2 le_rfl hm_cont hm_simp hν hμ hφ

/-- Nonnegativity of the coordinate control objective `G.coordControlObjective t₀ k φ m μk ν` when
`μk` solves the linear Kolmogorov equation from `e_k` and `φ` solves the Bellman equation with
terminal value `σ(m(T))`. -/
theorem MeanFieldGame.IsRegular.coordControlObjective_nonneg
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    (k : Fin d) {φ m μk : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ G.horizon ν)
    (hμk : G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μk)
    (hμk_init : μk t₀ = EuclideanSpace.single k 1)
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon)) :
    0 ≤ G.coordControlObjective t₀ k φ m μk ν := by
  rw [G.coordControlObjective_eq_controlObjective t₀ k φ m μk ν hμk_init,
    hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hm_cont hm_simp hν hμk hφ hφT]
  refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg ((Convex.mem_probSimplex_iff.mp (hμk.2.1 t ht)).1 i)
    (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
      ⟨ht₀.1.trans ht.1, ht.2⟩ (hm_simp t ht) (φ t) (ν t) i))

/-- Superposition decomposition of `MeanFieldGame.controlObjective` into the `μ₀`-weighted convex
combination of the coordinate objectives `MeanFieldGame.coordControlObjective` along the basis
flows `μBasis k` starting at `e_k`. -/
theorem MeanFieldGame.IsRegular.controlObjective_eq_sum_coordControlObjective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    (φ : ℝ → EuclideanSpace ℝ (Fin d)) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc t₀ G.horizon))
    (hm_simp : ∀ t ∈ Icc t₀ G.horizon, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn t₀ G.horizon ν)
    {μBasis : Fin d → ℝ → EuclideanSpace ℝ (Fin d)}
    (hBasis : ∀ k : Fin d, G.SolvesLinearKolmogorovOn t₀ G.horizon m ν (μBasis k) ∧
      μBasis k t₀ = EuclideanSpace.single k 1)
    (hμ : G.SolvesLinearKolmogorovOn t₀ G.horizon m ν μ)
    {μ₀ : EuclideanSpace ℝ (Fin d)} (hμ₀ : μ₀ ∈ Convex.probSimplex (Fin d))
    (hinit : μ t₀ = μ₀) :
    G.controlObjective t₀ φ m μ ν =
      ∑ k : Fin d, μ₀ k * G.coordControlObjective t₀ k φ m (μBasis k) ν := by
  have hdecomp := hG.solvesLinearKolmogorovOn_eq_sum_basis ht₀.1 ht₀.2 le_rfl hm_cont hm_simp hν
    hBasis hμ hμ₀ hinit
  have hμ_coord (t : ℝ) (ht : t ∈ Icc t₀ G.horizon) (i : Fin d) :
      μ t i = ∑ k : Fin d, μ₀ k * μBasis k t i := by
    rw [hdecomp t ht]
    have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i)
      (fun k ↦ μ₀ k • μBasis k t) Finset.univ
    change (∑ k : Fin d, μ₀ k • μBasis k t) i = _ at hproj
    rw [hproj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, smul_eq_mul]
    rfl
  have h_ii (k : Fin d) : IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, μBasis k t i * G.relaxedRunningPayoff t (m t) (ν t) i)
      volume t₀ G.horizon :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
      (integrableOn_runningPayoff_pairing hG ht₀.1 ht₀.2 le_rfl hm_cont hm_simp (hBasis k).1.1 hν)
  have hint_eq :
      (∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i) =
        ∑ k : Fin d, μ₀ k *
          ∫ t in t₀..G.horizon,
            ∑ i : Fin d, μBasis k t i * G.relaxedRunningPayoff t (m t) (ν t) i := by
    have hcong :
        (∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i) =
          ∫ t in t₀..G.horizon, ∑ k : Fin d, μ₀ k *
            ∑ i : Fin d, μBasis k t i * G.relaxedRunningPayoff t (m t) (ν t) i := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have htI : t ∈ Icc t₀ G.horizon := uIcc_of_le ht₀.2 ▸ ht
      simp_rw [hμ_coord t htI, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hcong, intervalIntegral.integral_finsetSum fun k _ ↦ (h_ii k).const_mul (μ₀ k)]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  have hterm_eq :
      (∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon)) =
        ∑ k : Fin d, μ₀ k *
          ∑ i : Fin d, μBasis k G.horizon i * G.terminalPayoff i (m G.horizon) := by
    simp_rw [hμ_coord G.horizon ⟨ht₀.2, le_rfl⟩, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [MeanFieldGame.controlObjective_def, hinit, hterm_eq, hint_eq]
  simp_rw [MeanFieldGame.coordControlObjective_def, mul_sub, Finset.sum_sub_distrib]

/-- Nonnegativity of `MeanFieldGame.controlObjective` for every admissible control process on
`[t₀, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.controlObjective_nonneg
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ μ₀ : EuclideanSpace ℝ (Fin d)} {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hadm : G.IsAdmissibleControlProcess t₀ m₀ μ₀ φ m μ ν) :
    0 ≤ G.controlObjective t₀ φ m μ ν := by
  rcases hadm with ⟨hν, hm, hμ, hφ, -, -, hφT⟩
  rw [hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hm.1 hm.2.1 hν hμ hφ hφT]
  refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg ((Convex.mem_probSimplex_iff.mp (hμ.2.1 t ht)).1 i)
    (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
      ⟨ht₀.1.trans ht.1, ht.2⟩ (hm.2.1 t ht) (φ t) (ν t) i))

/-- Nonnegativity of `MeanFieldGame.reducedControlObjective` for every admissible reduced control
triple `(φ, m, ν)` on `[t₀, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.reducedControlObjective_nonneg
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsRelaxedStrategyOn t₀ G.horizon ν)
    (hm : G.SolvesKolmogorovOn t₀ G.horizon ν m)
    (hφ : G.SolvesBellmanOn t₀ G.horizon m φ)
    (hm₀ : m t₀ = m₀)
    (hφT : φ G.horizon = G.terminalVec (m G.horizon)) :
    0 ≤ G.reducedControlObjective t₀ φ m ν :=
  hG.controlObjective_nonneg ht₀ ⟨hν, hm, hm, hφ, hm₀, hm₀, hφT⟩

end HamiltonianGapAndNonnegativity

/-! ### 3. Equivalence between MFG equilibria and optimal control solutions -/

section EquivalenceTheorem

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Along any relaxed MFG equilibrium `(φStar, mStar, νStar)` on `[t₀, G.horizon]` and any linear
Kolmogorov trajectory `μStar` driven by `(mStar, νStar)`, the control objective vanishes:
`G.controlObjective t₀ φStar mStar μStar νStar = 0`. -/
theorem MeanFieldGame.IsRegular.controlObjective_eq_zero_of_isMFGSolutionWith
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φStar mStar μStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U}
    (hsol : G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar)
    (hμStar : G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar) :
    G.controlObjective t₀ φStar mStar μStar νStar = 0 := by
  rcases hsol with ⟨hνStar, hmStar, -, hφStar, hφStarT, hopt⟩
  rw [hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hmStar.1 hmStar.2.1 hνStar hμStar
    hφStar hφStarT]
  have hcongr :
      (∫ t in t₀..G.horizon, ∑ i : Fin d, μStar t i *
        (G.hamiltonianCoord t (mStar t) (φStar t) i -
          (∑ j : Fin d, G.relaxedRateMatrix t (mStar t) (νStar t) i j * φStar t j +
            G.relaxedRunningPayoff t (mStar t) (νStar t) i))) =
      ∫ _t in t₀..G.horizon, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hopt] with t ht htuIoc
    have htI : t ∈ Icc t₀ G.horizon := Ioc_subset_Icc_self (uIoc_of_le ht₀.2 ▸ htuIoc)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ht htI i, sub_self, mul_zero]
  rw [hcongr, intervalIntegral.integral_zero]

private lemma isOptimalRelaxedControl_of_admissible_zero_objective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ μ₀Star : EuclideanSpace ℝ (Fin d)} (hμ₀_simp : μ₀Star ∈ Convex.probSimplex (Fin d))
    (hμ₀_nz : ∀ i : Fin d, μ₀Star i ≠ 0)
    {φStar mStar μStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U}
    (hadm : G.IsAdmissibleControlProcess t₀ m₀ μ₀Star φStar mStar μStar νStar)
    (hzero : G.controlObjective t₀ φStar mStar μStar νStar = 0) :
    G.IsOptimalRelaxedControl t₀ mStar φStar νStar := by
  have : NeZero d := neZero_of_mem_probSimplex hμ₀_simp
  rcases hadm with ⟨hνStar, hmStar, hμStar, hφStar, -, hμStar0, hφStarT⟩
  have hμs_int : μStar t₀ ∈ Convex.probSimplexInt (Fin d) := by
    rw [hμStar0]
    exact mem_probSimplex_and_forall_ne_zero_iff.mp ⟨hμ₀_simp, hμ₀_nz⟩
  obtain ⟨c, hc_pos, hc_le⟩ := hG.exists_pos_lower_bound_of_solvesLinearKolmogorovOn
    ht₀.1 ht₀.2 le_rfl hmStar.1 hmStar.2.1 hνStar hμStar hμs_int
  let gap : ℝ → Fin d → ℝ := fun t i ↦
    G.hamiltonianCoord t (mStar t) (φStar t) i -
      (∑ j : Fin d, G.relaxedRateMatrix t (mStar t) (νStar t) i j * φStar t j +
        G.relaxedRunningPayoff t (mStar t) (νStar t) i)
  let F : ℝ → ℝ := fun t ↦ ∑ i : Fin d, μStar t i * gap t i
  have hF_int : IntegrableOn F (Icc t₀ G.horizon) :=
    integrableOn_hamiltonian_gap_pairing hG ht₀.1 ht₀.2 le_rfl hmStar.1 hmStar.2.1 hνStar
      hμStar.1 hφStar.1
  have hint0 : ∫ t in Icc t₀ G.horizon, F t = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₀.2]
    exact (hG.controlObjective_eq_integral_hamiltonian_gap ht₀ hmStar.1 hmStar.2.1 hνStar
      hμStar hφStar hφStarT).symm.trans hzero
  have hF_nn : 0 ≤ᶠ[ae (volume.restrict (Icc t₀ G.horizon))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hc_pos.le.trans (hc_le t ht i))
      (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
        ⟨ht₀.1.trans ht.1, ht.2⟩ (hmStar.2.1 t ht) (φStar t) (νStar t) i))
  have hF_ae0 : F =ᶠ[ae (volume.restrict (Icc t₀ G.horizon))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hF_nn hF_int).mp hint0
  filter_upwards [hF_ae0, ae_restrict_mem measurableSet_Icc] with t ht0 htI i
  have hsum0 : ∑ k : Fin d, μStar t k * gap t k = 0 := ht0
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ μStar t k * gap t k := fun k _ ↦
    mul_nonneg (hc_pos.le.trans (hc_le t htI k))
      (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
        ⟨ht₀.1.trans htI.1, htI.2⟩ (hmStar.2.1 t htI) (φStar t) (νStar t) k))
  have hi0 : μStar t i * gap t i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
  have hμ_ne : μStar t i ≠ 0 := (hc_pos.trans_le (hc_le t htI i)).ne'
  have hgap0 : gap t i = 0 := (mul_eq_zero.mp hi0).resolve_left hμ_ne
  linarith [show G.hamiltonianCoord t (mStar t) (φStar t) i -
    (∑ j : Fin d, G.relaxedRateMatrix t (mStar t) (νStar t) i j * φStar t j +
      G.relaxedRunningPayoff t (mStar t) (νStar t) i) = 0 from hgap0]

private lemma exists_barycenter_solvesLinearKolmogorovOn
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U}
    (hνStar : IsRelaxedStrategyOn t₀ G.horizon νStar)
    (hmStar : G.SolvesKolmogorovOn t₀ G.horizon νStar mStar) :
    ∃ μ₀Star ∈ Convex.probSimplex (Fin d), (∀ i : Fin d, μ₀Star i ≠ 0) ∧
      ∃ μStar, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar ∧
        μStar t₀ = μ₀Star := by
  have : NeZero d := neZero_of_mem_probSimplex (hmStar.2.1 t₀ ⟨le_rfl, ht₀.2⟩)
  let μ₀Star : EuclideanSpace ℝ (Fin d) := Convex.simplexBarycenter (Fin d)
  have hμ₀_simp : μ₀Star ∈ Convex.probSimplex (Fin d) :=
    Convex.simplexBarycenter_mem_probSimplex
  have hμ₀_nz : ∀ i : Fin d, μ₀Star i ≠ 0 :=
    (mem_probSimplex_and_forall_ne_zero_iff.mpr Convex.simplexBarycenter_mem_probSimplexInt).2
  obtain ⟨μStar, hμStar, hμStar0⟩ := hG.exists_solvesLinearKolmogorovOn ht₀.1 ht₀.2 le_rfl
    hmStar.1 hmStar.2.1 hνStar hμ₀_simp
  exact ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hμStar, hμStar0⟩

/-- Coordinate zero-objective characterization of relaxed MFG equilibria: given basis flows
`μBasis k` starting at `e_k`, `(φStar, mStar, νStar)` is a relaxed MFG equilibrium from `(t₀, m₀)`
if and only if the nonlinear Kolmogorov and Bellman boundary-value equations hold and
`G.coordControlObjective t₀ k φStar mStar (μBasis k) νStar = 0` for every state `k`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_coord_zero_objective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U}
    {μBasis : Fin d → ℝ → EuclideanSpace ℝ (Fin d)}
    (hBasis : ∀ k : Fin d, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar (μBasis k) ∧
      μBasis k t₀ = EuclideanSpace.single k 1) :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      IsRelaxedStrategyOn t₀ G.horizon νStar ∧
      G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
      mStar t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
      φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
      ∀ k : Fin d, G.coordControlObjective t₀ k φStar mStar (μBasis k) νStar = 0 := by
  constructor
  · intro hsol
    refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, fun k ↦ ?_⟩
    rw [G.coordControlObjective_eq_controlObjective t₀ k φStar mStar (μBasis k) νStar
      (hBasis k).2]
    exact hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hsol (hBasis k).1
  · rintro ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, hcoord0⟩
    obtain ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hμStar, hμStar0⟩ :=
      exists_barycenter_solvesLinearKolmogorovOn hG ht₀ hνStar hmStar
    have hJ0 : G.controlObjective t₀ φStar mStar μStar νStar = 0 := by
      rw [hG.controlObjective_eq_sum_coordControlObjective ht₀ φStar hmStar.1 hmStar.2.1 hνStar
        hBasis hμStar hμ₀_simp hμStar0]
      simp_rw [hcoord0, mul_zero, Finset.sum_const_zero]
    exact ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT,
      isOptimalRelaxedControl_of_admissible_zero_objective hG ht₀ hμ₀_simp hμ₀_nz
        ⟨hνStar, hmStar, hμStar, hφStar, hmStar0, hμStar0, hφStarT⟩ hJ0⟩

/-- Existential zero-objective characterization of relaxed MFG equilibria: `(φStar, mStar, νStar)`
is a relaxed MFG equilibrium from `(t₀, m₀)` if and only if there exist `μ₀Star ∈ Σ^d` with
strictly nonzero coordinates and `μStar` such that `(φStar, mStar, μStar, νStar)` is an admissible
control process with `G.controlObjective t₀ φStar mStar μStar νStar = 0`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_exists_zero_objective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      ∃ μ₀Star ∈ Convex.probSimplex (Fin d), (∀ i : Fin d, μ₀Star i ≠ 0) ∧
        ∃ μStar, G.IsAdmissibleControlProcess t₀ m₀ μ₀Star φStar mStar μStar νStar ∧
          G.controlObjective t₀ φStar mStar μStar νStar = 0 := by
  constructor
  · intro hsol
    rcases hsol with ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, hopt⟩
    obtain ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hμStar, hμStar0⟩ :=
      exists_barycenter_solvesLinearKolmogorovOn hG ht₀ hνStar hmStar
    refine ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar,
      ⟨hνStar, hmStar, hμStar, hφStar, hmStar0, hμStar0, hφStarT⟩, ?_⟩
    exact hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀
      ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, hopt⟩ hμStar
  · rintro ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hadm, hzero⟩
    exact ⟨hadm.1, hadm.2.1, hadm.2.2.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.2.2,
      isOptimalRelaxedControl_of_admissible_zero_objective hG ht₀ hμ₀_simp hμ₀_nz hadm hzero⟩

/-- Universal zero-objective characterization of relaxed MFG equilibria: `(φStar, mStar, νStar)`
is a relaxed MFG equilibrium from `(t₀, m₀)` if and only if `(mStar, φStar, νStar)` satisfies the
Kolmogorov and Bellman boundary-value equations and
`G.controlObjective t₀ φStar mStar μStar νStar = 0` for every linear Kolmogorov solution `μStar`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_forall_zero_objective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      IsRelaxedStrategyOn t₀ G.horizon νStar ∧
      G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
      mStar t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
      φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
      ∀ μStar, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar →
        G.controlObjective t₀ φStar mStar μStar νStar = 0 := by
  constructor
  · intro hsol
    exact ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1,
      fun μStar hμStar ↦ hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hsol hμStar⟩
  · rintro ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, hforall⟩
    obtain ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hμStar, hμStar0⟩ :=
      exists_barycenter_solvesLinearKolmogorovOn hG ht₀ hνStar hmStar
    exact (hG.isMFGSolutionWith_iff_exists_zero_objective ht₀).mpr
      ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar,
        ⟨hνStar, hmStar, hμStar, hφStar, hmStar0, hμStar0, hφStarT⟩, hforall μStar hμStar⟩

private lemma controlObjective_eq_reducedControlObjective_of_admissible
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hadm : G.IsAdmissibleControlProcess t₀ m₀ m₀ φ m μ ν) :
    G.controlObjective t₀ φ m μ ν = G.reducedControlObjective t₀ φ m ν := by
  rcases hadm with ⟨hν, hm, hμ, -, hm0, hμ0, -⟩
  have heq : EqOn m μ (Icc t₀ G.horizon) :=
    hG.solvesLinearKolmogorovOn_eqOn ht₀.1 ht₀.2 le_rfl hm.1 hm.2.1 hν
      (MeanFieldGame.solvesKolmogorovOn_iff.mp hm) hμ (hm0.trans hμ0.symm)
  rw [MeanFieldGame.controlObjective_def, MeanFieldGame.reducedControlObjective_apply]
  have ht0_eq : μ t₀ = m t₀ := (heq ⟨le_rfl, ht₀.2⟩).symm
  have hT_eq : μ G.horizon = m G.horizon := (heq ⟨ht₀.2, le_rfl⟩).symm
  rw [ht0_eq, hT_eq]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htI : t ∈ Icc t₀ G.horizon := uIcc_of_le ht₀.2 ▸ ht
  rw [(heq htI).symm]

section NonemptyControl

variable [Nonempty U]

/-- Five-way equivalence between relaxed mean field game equilibria from `(t₀, m₀) ∈ [0, T] × Σ^d`,
optimal solutions of the mixed-constraint control problem (for some strictly positive `μ₀Star ∈ Σ^d`
or for every linear Kolmogorov trajectory `μStar`), and admissible control processes attaining zero
objective value (for some strictly positive `μ₀Star ∈ Σ^d` or for every linear Kolmogorov trajectory
`μStar`). -/
theorem MeanFieldGame.IsRegular.optimal_control_tfae
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    List.TFAE
      [G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar,
       ∃ μ₀Star ∈ Convex.probSimplex (Fin d), (∀ i : Fin d, μ₀Star i ≠ 0) ∧
         ∃ μStar, G.IsOptimalControlSolution t₀ m₀ μ₀Star φStar mStar μStar νStar,
       IsRelaxedStrategyOn t₀ G.horizon νStar ∧
         G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
         mStar t₀ = m₀ ∧
         G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
         φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
         ∀ μStar, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar →
           G.IsOptimalControlSolution t₀ m₀ (μStar t₀) φStar mStar μStar νStar,
       ∃ μ₀Star ∈ Convex.probSimplex (Fin d), (∀ i : Fin d, μ₀Star i ≠ 0) ∧
         ∃ μStar, G.IsAdmissibleControlProcess t₀ m₀ μ₀Star φStar mStar μStar νStar ∧
           G.controlObjective t₀ φStar mStar μStar νStar = 0,
       IsRelaxedStrategyOn t₀ G.horizon νStar ∧
         G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
         mStar t₀ = m₀ ∧
         G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
         φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
         ∀ μStar, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar →
           G.controlObjective t₀ φStar mStar μStar νStar = 0] := by
  have : NeZero d := neZero_of_mem_probSimplex hm₀
  tfae_have 1 → 5 := (hG.isMFGSolutionWith_iff_forall_zero_objective ht₀).mp
  tfae_have 5 → 3
  | ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, hzero⟩ =>
    ⟨hνStar, hmStar, hmStar0, hφStar, hφStarT, fun μStar hμStar ↦
      ⟨⟨hνStar, hmStar, hμStar, hφStar, hmStar0, rfl, hφStarT⟩,
        fun φ' m' μ' ν' hadm' ↦ by
          rw [hzero μStar hμStar]
          exact hG.controlObjective_nonneg ht₀ hadm'⟩⟩
  tfae_have 3 → 2
  | ⟨hνStar, hmStar, _, _, _, hopt_all⟩ => by
    obtain ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hμStar, hμStar0⟩ :=
      exists_barycenter_solvesLinearKolmogorovOn hG ht₀ hνStar hmStar
    refine ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, ?_⟩
    simpa only [hμStar0] using hopt_all μStar hμStar
  tfae_have 2 → 4
  | ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hadmStar, hmin⟩ => by
    obtain ⟨φNat, mNat, νNat, hNat⟩ := hG.exists_isMFGSolutionWith ht₀ hm₀
    obtain ⟨μNat, hμNat, hμNat0⟩ := hG.exists_solvesLinearKolmogorovOn ht₀.1 ht₀.2 le_rfl
      hNat.2.1.1 hNat.2.1.2.1 hNat.1 hμ₀_simp
    have hadmNat : G.IsAdmissibleControlProcess t₀ m₀ μ₀Star φNat mNat μNat νNat :=
      ⟨hNat.1, hNat.2.1, hμNat, hNat.2.2.2.1, hNat.2.2.1, hμNat0, hNat.2.2.2.2.1⟩
    have hJNat0 : G.controlObjective t₀ φNat mNat μNat νNat = 0 :=
      hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hNat hμNat
    have hle0 : G.controlObjective t₀ φStar mStar μStar νStar ≤ 0 :=
      (hmin φNat mNat μNat νNat hadmNat).trans_eq hJNat0
    have hge0 : 0 ≤ G.controlObjective t₀ φStar mStar μStar νStar :=
      hG.controlObjective_nonneg ht₀ hadmStar
    exact ⟨μ₀Star, hμ₀_simp, hμ₀_nz, μStar, hadmStar, le_antisymm hle0 hge0⟩
  tfae_have 4 → 1 := (hG.isMFGSolutionWith_iff_exists_zero_objective ht₀).mpr
  tfae_finish

/-- Equivalence between relaxed MFG equilibria and optimal control solutions for some strictly
positive initial distribution `μ₀Star ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_exists_optimalControl
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      ∃ μ₀Star ∈ Convex.probSimplex (Fin d), (∀ i : Fin d, μ₀Star i ≠ 0) ∧
        ∃ μStar, G.IsOptimalControlSolution t₀ m₀ μ₀Star φStar mStar μStar νStar :=
  (hG.optimal_control_tfae ht₀ hm₀).out 1 2

/-- Equivalence between relaxed MFG equilibria and processes `(φStar, mStar, νStar)` whose lift by
every linear Kolmogorov solution `μStar` solves the optimal control problem from
`(t₀, m₀, μStar t₀)`. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_forall_optimalControl
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      IsRelaxedStrategyOn t₀ G.horizon νStar ∧
      G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
      mStar t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
      φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
      ∀ μStar, G.SolvesLinearKolmogorovOn t₀ G.horizon mStar νStar μStar →
        G.IsOptimalControlSolution t₀ m₀ (μStar t₀) φStar mStar μStar νStar :=
  (hG.optimal_control_tfae ht₀ hm₀).out 1 3

/-! ### 4. Reduced optimal control problem when `m₀` has strictly positive coordinates -/

/-- Three-way equivalence for the reduced optimal control problem when `m₀ ∈ Σ^d` has strictly
nonzero coordinates: `(φStar, mStar, νStar)` is a relaxed MFG equilibrium from `(t₀, m₀)` if and
only if it solves the reduced optimal control problem, if and only if it satisfies the Kolmogorov
and Bellman boundary-value equations with `G.reducedControlObjective t₀ φStar mStar νStar = 0`. -/
theorem MeanFieldGame.IsRegular.reduced_optimal_control_tfae
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    (hm₀_nz : ∀ i : Fin d, m₀ i ≠ 0)
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    List.TFAE
      [G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar,
       G.IsReducedOptimalControlSolution t₀ m₀ φStar mStar νStar,
       IsRelaxedStrategyOn t₀ G.horizon νStar ∧
         G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
         G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
         mStar t₀ = m₀ ∧
         φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
         G.reducedControlObjective t₀ φStar mStar νStar = 0] := by
  tfae_have 1 → 3
  | hsol =>
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.1, hsol.2.2.2.2.1,
      hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hsol
        (MeanFieldGame.solvesKolmogorovOn_iff.mp hsol.2.1)⟩
  tfae_have 3 → 2
  | ⟨hνStar, hmStar, hφStar, hmStar0, hφStarT, hred0⟩ =>
    ⟨hνStar, hmStar, hφStar, hmStar0, hφStarT, fun φ' m' ν' hν' hm' hφ' hm'0 hφ'T ↦ by
      rw [hred0]
      exact hG.reducedControlObjective_nonneg ht₀ hν' hm' hφ' hm'0 hφ'T⟩
  tfae_have 2 → 1
  | ⟨hνStar, hmStar, hφStar, hmStar0, hφStarT, hmin_red⟩ => by
    have hadmStar : G.IsAdmissibleControlProcess t₀ m₀ m₀ φStar mStar mStar νStar :=
      ⟨hνStar, hmStar, MeanFieldGame.solvesKolmogorovOn_iff.mp hmStar, hφStar,
        hmStar0, hmStar0, hφStarT⟩
    have hoptStar : G.IsOptimalControlSolution t₀ m₀ m₀ φStar mStar mStar νStar := by
      refine ⟨hadmStar, fun φ' m' μ' ν' hadm' ↦ ?_⟩
      rw [← MeanFieldGame.reducedControlObjective_def,
        controlObjective_eq_reducedControlObjective_of_admissible hG ht₀ hadm']
      exact hmin_red φ' m' ν' hadm'.1 hadm'.2.1 hadm'.2.2.2.1 hadm'.2.2.2.2.1
        hadm'.2.2.2.2.2.2
    exact (hG.isMFGSolutionWith_iff_exists_optimalControl ht₀ hm₀).mpr
      ⟨m₀, hm₀, hm₀_nz, mStar, hoptStar⟩
  tfae_finish

/-- Three-way equivalence for the reduced optimal control problem formulated directly for
`m₀ ∈ Convex.probSimplexInt (Fin d)`. -/
theorem MeanFieldGame.IsRegular.reduced_optimal_control_tfae_probSimplexInt
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplexInt (Fin d))
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    List.TFAE
      [G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar,
       G.IsReducedOptimalControlSolution t₀ m₀ φStar mStar νStar,
       IsRelaxedStrategyOn t₀ G.horizon νStar ∧
         G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
         G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
         mStar t₀ = m₀ ∧
         φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
         G.reducedControlObjective t₀ φStar mStar νStar = 0] := by
  obtain ⟨hm₀_simp, hm₀_nz⟩ := mem_probSimplex_and_forall_ne_zero_iff.mpr hm₀
  exact hG.reduced_optimal_control_tfae ht₀ hm₀_simp hm₀_nz

/-- Equivalence between relaxed MFG equilibria and reduced optimal control solutions when
`m₀ ∈ Σ^d` has nonzero coordinates. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_reducedOptimalControl
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    (hm₀_nz : ∀ i : Fin d, m₀ i ≠ 0)
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      G.IsReducedOptimalControlSolution t₀ m₀ φStar mStar νStar :=
  (hG.reduced_optimal_control_tfae ht₀ hm₀ hm₀_nz).out 1 2

/-- Equivalence between relaxed MFG equilibria and admissible reduced control triples attaining
`G.reducedControlObjective t₀ φStar mStar νStar = 0` when `m₀ ∈ Σ^d` has nonzero coordinates. -/
theorem MeanFieldGame.IsRegular.isMFGSolutionWith_iff_reduced_zero_objective
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    (hm₀_nz : ∀ i : Fin d, m₀ i ≠ 0)
    {φStar mStar : ℝ → EuclideanSpace ℝ (Fin d)}
    {νStar : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φStar mStar νStar ↔
      IsRelaxedStrategyOn t₀ G.horizon νStar ∧
      G.SolvesKolmogorovOn t₀ G.horizon νStar mStar ∧
      G.SolvesBellmanOn t₀ G.horizon mStar φStar ∧
      mStar t₀ = m₀ ∧
      φStar G.horizon = G.terminalVec (mStar G.horizon) ∧
      G.reducedControlObjective t₀ φStar mStar νStar = 0 :=
  (hG.reduced_optimal_control_tfae ht₀ hm₀ hm₀_nz).out 1 3

end NonemptyControl

end EquivalenceTheorem

/-! ### 5. Errata counterexample for the `+ ∫` sign in the printed objective -/

section SignDiscrepancyCounterexample

/-- Control objective functional written with `+ ∫_{t₀}^T μ(t) g(t, m(t), ν(t)) dt` as printed on
line 193 of `arXiv:2103.07493v2` (contrasting with `- ∫` in `MeanFieldGame.controlObjective`). -/
def MeanFieldGame.printedControlObjective {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) : ℝ :=
  ∑ i : Fin d, μ t₀ i * φ t₀ i -
    ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) +
    ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i

/-- Definitional expansion of `MeanFieldGame.printedControlObjective`. -/
theorem MeanFieldGame.printedControlObjective_def {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.printedControlObjective t₀ φ m μ ν =
      ∑ i : Fin d, μ t₀ i * φ t₀ i -
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) +
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

@[simp, grind =]
theorem MeanFieldGame.printedControlObjective_apply {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.printedControlObjective t₀ φ m μ ν =
      ∑ i : Fin d, μ t₀ i * φ t₀ i -
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) +
        ∫ t in t₀..G.horizon, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := rfl

/-- Regular two-state mean field game on `U = Icc (0 : ℝ) 1` with horizon `T = 1`, zero transition
rates `Q ≡ 0`, constant running payoff `g ≡ -1`, and zero terminal payoff `σ ≡ 0`. -/
def signDiscrepancyMFG : MeanFieldGame 2 (Icc (0 : ℝ) 1) where
  horizon := 1
  rateMatrix _ _ _ := 0
  runningPayoff _ _ _ _ := -1
  terminalPayoff _ _ := 0

/-- `signDiscrepancyMFG` satisfies all standing regularity hypotheses (`MeanFieldGame.IsRegular`).
-/
theorem isRegular_signDiscrepancyMFG : signDiscrepancyMFG.IsRegular := by
  refine ⟨by norm_num [signDiscrepancyMFG], fun _ _ _ _ _ ↦ Matrix.isMarkovGenerator_zero,
    fun _ _ ↦ continuous_const, fun _ ↦ continuous_const, fun _ ↦ continuous_const,
    ⟨0, fun _ _ _ _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith,
      fun _ _ _ _ ↦ (LipschitzWith.const (-1)).lipschitzOnWith⟩⟩

/-- On the regular two-state game `signDiscrepancyMFG` at `t₀ = 0` with initial distribution
`m₀ = Convex.simplexBarycenter (Fin 2) ∈ Convex.probSimplexInt (Fin 2)`, there exists an admissible
relaxed MFG equilibrium process `(φ, m, μ, ν)` for which the repaired objective vanishes
(`controlObjective = 0`) whereas `printedControlObjective = -2 < 0` (refuting both nonnegativity and
vanishing at equilibrium for the `+ ∫` formula). -/
theorem exists_mfg_printedControlObjective_eq_neg_two :
    ∃ (φ m μ : ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → Fin 2 → ProbabilityMeasure (Icc (0 : ℝ) 1)),
      signDiscrepancyMFG.IsMFGSolutionWith 0 (Convex.simplexBarycenter (Fin 2)) φ m ν ∧
      signDiscrepancyMFG.IsAdmissibleControlProcess 0 (Convex.simplexBarycenter (Fin 2))
        (Convex.simplexBarycenter (Fin 2)) φ m μ ν ∧
      signDiscrepancyMFG.controlObjective 0 φ m μ ν = 0 ∧
      signDiscrepancyMFG.printedControlObjective 0 φ m μ ν = -2 ∧
      signDiscrepancyMFG.printedControlObjective 0 φ m μ ν < 0 := by
  let u₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let ν : ℝ → Fin 2 → ProbabilityMeasure (Icc (0 : ℝ) 1) :=
    diracRelaxedStrategy (fun _ _ ↦ u₀)
  let m₀ : EuclideanSpace ℝ (Fin 2) := Convex.simplexBarycenter (Fin 2)
  let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ m₀
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ t - 1)
  have hν : IsRelaxedStrategyOn 0 signDiscrepancyMFG.horizon ν :=
    IsPureStrategyOn.isRelaxedStrategyOn_diracRelaxedStrategy (fun _ ↦ measurable_const)
  have hQ0 (t : ℝ) (i j : Fin 2) :
      signDiscrepancyMFG.relaxedRateMatrix t (m t) (ν t) i j = 0 := by
    simp [MeanFieldGame.relaxedRateMatrix_apply, signDiscrepancyMFG]
  have hg_neg1 (t : ℝ) (i : Fin 2) :
      signDiscrepancyMFG.relaxedRunningPayoff t (m t) (ν t) i = -1 := by
    simp [MeanFieldGame.relaxedRunningPayoff_apply, signDiscrepancyMFG]
  have hH_neg1 (t : ℝ) (i : Fin 2) :
      signDiscrepancyMFG.hamiltonianCoord t (m t) (φ t) i = -1 := by
    rw [MeanFieldGame.hamiltonianCoord_def]
    have hpre : signDiscrepancyMFG.hamiltonianPre t (m t) (φ t) i = fun _ ↦ (-1 : ℝ) := by
      ext u
      simp [MeanFieldGame.hamiltonianPre_def, signDiscrepancyMFG]
    have hne : (Set.univ : Set (Icc (0 : ℝ) 1)).Nonempty := ⟨u₀, mem_univ u₀⟩
    rw [hpre, hne.image_const, csSup_singleton]
  have hm_sol : signDiscrepancyMFG.SolvesKolmogorovOn 0 signDiscrepancyMFG.horizon ν m := by
    refine ⟨continuousOn_const, fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex,
      fun t _ j ↦ ?_⟩
    simp_rw [hQ0, mul_zero, Finset.sum_const_zero, intervalIntegral.integral_zero, add_zero]
    rfl
  have hφ_cont : ContinuousOn φ (Icc 0 signDiscrepancyMFG.horizon) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id.sub continuous_const))
      |>.continuousOn
  have hφ_sol : signDiscrepancyMFG.SolvesBellmanOn 0 signDiscrepancyMFG.horizon m φ := by
    refine ⟨hφ_cont, fun t _ ↦ ?_⟩
    ext i
    have hH_vec : (fun τ ↦ signDiscrepancyMFG.hamiltonian τ (m τ) (φ τ)) =
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
      ext τ k
      simp [hH_neg1]
    rw [hH_vec, intervalIntegral.integral_const]
    simp [φ, signDiscrepancyMFG]
  have hφT : φ signDiscrepancyMFG.horizon =
      signDiscrepancyMFG.terminalVec (m signDiscrepancyMFG.horizon) := by
    ext i
    simp [φ, signDiscrepancyMFG]
  have hopt : signDiscrepancyMFG.IsOptimalRelaxedControl 0 m φ ν := by
    rw [MeanFieldGame.isOptimalRelaxedControl_iff]
    refine Eventually.of_forall fun t i ↦ ?_
    simp_rw [hQ0, hg_neg1, hH_neg1, zero_mul, Finset.sum_const_zero, zero_add]
  have hsol : signDiscrepancyMFG.IsMFGSolutionWith 0 m₀ φ m ν :=
    ⟨hν, hm_sol, rfl, hφ_sol, hφT, hopt⟩
  have hadm : signDiscrepancyMFG.IsAdmissibleControlProcess 0 m₀ m₀ φ m m ν :=
    ⟨hν, hm_sol, MeanFieldGame.solvesKolmogorovOn_iff.mp hm_sol, hφ_sol, rfl, rfl, hφT⟩
  have hJ0 : signDiscrepancyMFG.controlObjective 0 φ m m ν = 0 :=
    isRegular_signDiscrepancyMFG.controlObjective_eq_zero_of_isMFGSolutionWith
      ⟨le_rfl, by norm_num [signDiscrepancyMFG]⟩ hsol
      (MeanFieldGame.solvesKolmogorovOn_iff.mp hm_sol)
  have hprinted : signDiscrepancyMFG.printedControlObjective 0 φ m m ν = -2 := by
    rw [MeanFieldGame.printedControlObjective_def]
    simp_rw [hg_neg1]
    simp only [m, m₀, φ, signDiscrepancyMFG, Convex.simplexBarycenter_apply,
      Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  exact ⟨φ, m, m, ν, hsol, hadm, hJ0, hprinted, by linarith⟩

end SignDiscrepancyCounterexample

end Papers.arxiv_2103_07493
