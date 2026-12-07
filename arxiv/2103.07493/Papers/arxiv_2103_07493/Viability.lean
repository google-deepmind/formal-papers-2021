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
import Papers.arxiv_2103_07493.OptimalControl
import Papers.arxiv_2103_07493.WellPosedness
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Viability and Backward Attainability

Viability-theoretic sufficiency criteria for value multifunctions and backward attainability
characterizations of the maximal value multifunction of a regular continuous-time finite-state
mean field game: auxiliary scalar viability ODE, viable sets, integral representation and
monotonicity of the auxiliary state `z`, sufficiency of viability for value multifunctions,
backward attainability domain `𝒜_*` and characterization of `𝒲(t₀, m₀)`, intended-domain
inhabitation on `twoStateBenchmarkMFG`, and compiling counterexamples witnessing two statement
discrepancies in `arXiv:2103.07493v2`.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame.viabilityDrift`,
  `Papers.arxiv_2103_07493.MeanFieldGame.viabilityDrift_eq_sum_hamiltonian_gap`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesViabilityZOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsViableSet`: auxiliary viability drift, integral ODE
  predicate on
  `[s, r]`, and global finite-step viability of subsets of `[0, T] × ℝ^d × Σ^d × Σ^d × ℝ`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viabilityDrift_nonneg`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_solvesViabilityZOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_mono`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesKolmogorovOn_mono`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesBellmanOn_mono`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.solvesViabilityZOn_mono`: pointwise
  nonnegativity,
  existence of `z`, and subinterval restriction for the coupled viability system.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viability_z_sub_eq_of_continuousOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viability_z_sub_eq`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viability_z_sub_eq_on_subinterval`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.monotoneOn_viability_z`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viability_z_eq_zero_on`: endpoint
  payoff-difference
  identity, monotonicity of `z`, and vanishing on `[s, r]` when `z s = 0` and `z r = 0`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isValueMultifunction_of_isViableSet`: viability
  sufficiency
  criterion for `MeanFieldGame.IsValueMultifunction`.
* `Papers.arxiv_2103_07493.MeanFieldGame.backwardAttainableSet`,
  `Papers.arxiv_2103_07493.MeanFieldGame.mem_backwardAttainableSet_horizon`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isViableSet_backwardAttainableSet`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_forall_ne_zero`,
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_mem_probSimplexInt`,
  `Papers.arxiv_2103_07493.
  MeanFieldGame.IsRegular.maxValueMultifunction_eq_backwardAttainableSet`:
  backward
  attainability domain `𝒜_*`, its viability, and characterizations of `maxValueMultifunction` via
  interior simplex vectors and `Convex.simplexBarycenter (Fin d)`.
* `Papers.arxiv_2103_07493.MeanFieldGame.printedViabilityDrift`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesPrintedViabilityZOn`,
  `Papers.arxiv_2103_07493.viabilitySignDiscrepancyMFG`,
  `Papers.arxiv_2103_07493.isRegular_viabilitySignDiscrepancyMFG`,
  `Papers.arxiv_2103_07493.exists_mfg_printedViabilityZ_counterexample`: regular two-state
  counterexample
  witnessing the `- μ H` sign discrepancy in ``.
* `Papers.arxiv_2103_07493.printedThetaHat`, `Papers.arxiv_2103_07493.sum_printedThetaHat`,
  `Papers.arxiv_2103_07493.printedThetaHat_notMem_probSimplex`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesUnconstrainedLinearKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.sum_eq_of_unconstrainedLinearKolmogorov`,
  `Papers.arxiv_2103_07493.backwardAttainableSet_printedThetaHat_eq_empty_twoStateBenchmarkMFG`,
  `Papers.arxiv_2103_07493.maxValueMultifunction_ne_printedThetaHat_slice_twoStateBenchmarkMFG`,
  `Papers.arxiv_2103_07493.not_exists_unconstrained_printedThetaHat_twoStateBenchmarkMFG`,
  `Papers.arxiv_2103_07493.maxValueMultifunction_eq_and_nonempty_twoStateBenchmarkMFG`:
  normalization
  counterexamples for `(1/√d, …, 1/√d)` and non-vacuity witness on `twoStateBenchmarkMFG`.

## Source correspondence

`averboukh_finite_mfg_b.tex`, Section ``
(lines 304–402; `` and `\mathcal{W}` are in `Defs.lean`, and lines
403–455 are in `MasterRelaxed.lean`):
* `` (lines 313–316) and `` (lines 318–324):
  `MeanFieldGame.viabilityDrift`, `MeanFieldGame.SolvesViabilityZOn`, `MeanFieldGame.IsViableSet`.
* `` and `` (lines 335–347):
  `MeanFieldGame.IsRegular.viability_z_sub_eq`,
  `MeanFieldGame.IsRegular.viability_z_sub_eq_on_subinterval`.
* `` (lines 326–332, 351–360):
  `MeanFieldGame.IsRegular.isValueMultifunction_of_isViableSet`. Because ``
  states global finite-step viability for all `s < r` in `[0, T]` (rather than an infinitesimal
  tangent-cone condition), stepping directly from `s = t₀ < T` to `r = T` does not require
  `IsClosed A`; omitting `IsClosed A` both generalizes `` and matches line 391,
  where `` is applied directly to `\mathcal{A}_*` without proving closedness.
* `` (lines 375–388) and zero-constancy step (line 399):
  `MeanFieldGame.IsRegular.monotoneOn_viability_z`,
  `MeanFieldGame.IsRegular.viability_z_eq_zero_on`.
* ``, ``, and `` (lines
  362–373, 390–401): `MeanFieldGame.backwardAttainableSet`,
  `MeanFieldGame.IsRegular.isViableSet_backwardAttainableSet`,
  `MeanFieldGame.IsRegular.maxValueMultifunction_eq_backwardAttainableSet`,
  `MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_forall_ne_zero`,
  `MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_mem_probSimplexInt`.

## Formalization Notes

* In `` (line 315 of `arXiv:2103.07493v2`), the Hamiltonian term in the
  auxiliary ODE for `z` is printed with a minus sign (`- \mu(t) H(t, m(t), \phi(t))`) because line
  344 in the proof of `` writes `\frac{d}{dt}[\mu(t)\phi(t)] =
  \mu(t)\mathcal{Q}(t, m(t), \nu(t))\phi(t) + \mu(t)H(t, m(t), \phi(t))` instead of
  `- \mu(t)H(t, m(t), \phi(t))` along `\phi' = -H`. With `- \mu H`, both ``
  and monotonicity in `` fail on the regular two-state game
  `viabilitySignDiscrepancyMFG` (`exists_mfg_printedViabilityZ_counterexample`).
  `MeanFieldGame.viabilityDrift` uses `+ \mu(t) H(t, m(t), \phi(t))`. Also on line 398, solving
  `` with `z(T) = 0` and `\phi(T) = \sigma(m(T))` gives
  `z(s) = -(\mu(s)\phi(s) - \mu(T)\sigma(m(T)) - \int_s^T \mu(t)g(t, m(t), \nu(t))\,dt)` rather
  than without the leading minus sign (along an equilibrium trajectory both expressions are `0`).
* On line 363 (``) and in `` (line 372 of
  `arXiv:2103.07493v2`), `\hat{\vartheta} = (1/\sqrt{d}, \dots, 1/\sqrt{d})` has Euclidean norm `1`
  rather than coordinate sum `1` (`\sum_{i=1}^d 1/\sqrt{d} = \sqrt{d} \neq 1` for `d \ge 2`),
  whereas `\mathcal{A}_*` (lines 367–368) requires `\mu` to solve `` in
  `\Sigma^d` with terminal boundary condition `\mu(T) \in \Sigma^d` (and even if `\mu(t) \in
  \Sigma^d` is dropped on `[t_0, T)`, row-sum conservation `\sum_j \mathcal{Q}_{i,j} = 0` forces
  `\sum_i \mu_i(T) = \sqrt{d} \neq 1`). On `twoStateBenchmarkMFG`, the slice at `printedThetaHat 2`
  is empty while `maxValueMultifunction` is nonempty
  (`backwardAttainableSet_printedThetaHat_eq_empty_twoStateBenchmarkMFG`,
  `maxValueMultifunction_ne_printedThetaHat_slice_twoStateBenchmarkMFG`,
  `not_exists_unconstrained_printedThetaHat_twoStateBenchmarkMFG`). Replacing `\hat{\vartheta}` by
  `Convex.simplexBarycenter (Fin d)` (`(1/d, \dots, 1/d)`) or any `\vartheta \in \Sigma^d` with
  nonzero coordinates makes `` and `` hold.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Auxiliary viability ODE, viable sets, and backward attainability domain -/

section ViabilityDefs

variable {d : ℕ} {U : Type*}

/-- Instantaneous right-hand side `μ H(t, m, φ) - μ 𝒬(t, m, ν) φ - μ g(t, m, ν)` of the auxiliary
scalar viability ODE for `z`. -/
def MeanFieldGame.viabilityDrift [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (φ m μ : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) : ℝ :=
  ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
    ∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
    ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i

/-- Definitional expansion of `MeanFieldGame.viabilityDrift`. -/
theorem MeanFieldGame.viabilityDrift_def [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (φ m μ : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    G.viabilityDrift t φ m μ ν =
      ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
        ∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
        ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i := rfl

@[simp, grind =]
theorem MeanFieldGame.viabilityDrift_apply [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (φ m μ : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    G.viabilityDrift t φ m μ ν =
      ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
        ∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
        ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i := rfl

/-- Factored representation of `MeanFieldGame.viabilityDrift` as the `μ`-weighted sum of the
coordinate Hamiltonian optimality gaps `H_i(t, m, φ) - (∑_j 𝒬_{i,j}(t, m, ν) φ_j + g_i(t, m, ν))`.
-/
theorem MeanFieldGame.viabilityDrift_eq_sum_hamiltonian_gap [MeasurableSpace U]
    (G : MeanFieldGame d U) (t : ℝ) (φ m μ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.viabilityDrift t φ m μ ν =
      ∑ i : Fin d, μ i * (G.hamiltonianCoord t m φ i -
        (∑ j : Fin d, G.relaxedRateMatrix t m ν i j * φ j + G.relaxedRunningPayoff t m ν i)) := by
  rw [MeanFieldGame.viabilityDrift_def]
  have hQ : ∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j =
      ∑ i : Fin d, μ i * ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * φ j :=
    Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hQ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integral form of the auxiliary scalar viability equation
`z(t) = z(s) + ∫_s^t viabilityDrift(τ, φ(τ), m(τ), μ(τ), ν(τ)) dτ` on `[s, r]`. -/
def MeanFieldGame.SolvesViabilityZOn [MeasurableSpace U] (G : MeanFieldGame d U) (s r : ℝ)
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc s r) ∧
  ∀ t ∈ Icc s r, z t = z s + ∫ τ in s..t, G.viabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ)

/-- Definitional expansion of `MeanFieldGame.SolvesViabilityZOn`. -/
theorem MeanFieldGame.solvesViabilityZOn_def [MeasurableSpace U] (G : MeanFieldGame d U) (s r : ℝ)
    (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) (z : ℝ → ℝ) :
    G.SolvesViabilityZOn s r φ m μ ν z =
      (ContinuousOn z (Icc s r) ∧
      ∀ t ∈ Icc s r, z t = z s + ∫ τ in s..t, G.viabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ)) := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesViabilityZOn_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {s r : ℝ} {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    {z : ℝ → ℝ} :
    G.SolvesViabilityZOn s r φ m μ ν z ↔
      ContinuousOn z (Icc s r) ∧
      ∀ t ∈ Icc s r, z t = z s + ∫ τ in s..t, G.viabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ) := Iff.rfl

/-- Viability of a set `A ⊆ [0, G.horizon] × ℝ^d × Σ^d × Σ^d × ℝ` under the coupled
Kolmogorov–Bellman–viability dynamics: every element of `A` lies in
`[0, G.horizon] × ℝ^d × Σ^d × Σ^d × ℝ`, and for any `s < r` in `[0, G.horizon]` and
`(s, φStar, mStar, μStar, zStar) ∈ A`, there exists a relaxed control-trajectory tuple on `[s, r]`
starting at `(φStar, mStar, μStar, zStar)` whose state at time `r` belongs to `A`. -/
def MeanFieldGame.IsViableSet [TopologicalSpace U] [MeasurableSpace U] (G : MeanFieldGame d U)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  (∀ p ∈ A, p.1 ∈ Icc 0 G.horizon ∧ p.2.2.1 ∈ Convex.probSimplex (Fin d) ∧
    p.2.2.2.1 ∈ Convex.probSimplex (Fin d)) ∧
  ∀ s ∈ Icc 0 G.horizon, ∀ r ∈ Icc 0 G.horizon, s < r →
    ∀ φStar mStar μStar : EuclideanSpace ℝ (Fin d), ∀ zStar : ℝ,
      (s, φStar, mStar, μStar, zStar) ∈ A →
      ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (z : ℝ → ℝ),
        IsRelaxedStrategyOn s r ν ∧ G.SolvesKolmogorovOn s r ν m ∧
        G.SolvesLinearKolmogorovOn s r m ν μ ∧ G.SolvesBellmanOn s r m φ ∧
        G.SolvesViabilityZOn s r φ m μ ν z ∧
        φ s = φStar ∧ m s = mStar ∧ μ s = μStar ∧ z s = zStar ∧ (r, φ r, m r, μ r, z r) ∈ A

/-- Definitional expansion of `MeanFieldGame.IsViableSet`. -/
theorem MeanFieldGame.isViableSet_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ℝ)) :
    G.IsViableSet A =
      ((∀ p ∈ A, p.1 ∈ Icc 0 G.horizon ∧ p.2.2.1 ∈ Convex.probSimplex (Fin d) ∧
        p.2.2.2.1 ∈ Convex.probSimplex (Fin d)) ∧
      ∀ s ∈ Icc 0 G.horizon, ∀ r ∈ Icc 0 G.horizon, s < r →
        ∀ φStar mStar μStar : EuclideanSpace ℝ (Fin d), ∀ zStar : ℝ,
          (s, φStar, mStar, μStar, zStar) ∈ A →
          ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
            (z : ℝ → ℝ),
            IsRelaxedStrategyOn s r ν ∧ G.SolvesKolmogorovOn s r ν m ∧
            G.SolvesLinearKolmogorovOn s r m ν μ ∧ G.SolvesBellmanOn s r m φ ∧
            G.SolvesViabilityZOn s r φ m μ ν z ∧
            φ s = φStar ∧ m s = mStar ∧ μ s = μStar ∧ z s = zStar ∧
            (r, φ r, m r, μ r, z r) ∈ A) := rfl

@[simp, grind =]
theorem MeanFieldGame.isViableSet_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ℝ)} :
    G.IsViableSet A ↔
      (∀ p ∈ A, p.1 ∈ Icc 0 G.horizon ∧ p.2.2.1 ∈ Convex.probSimplex (Fin d) ∧
        p.2.2.2.1 ∈ Convex.probSimplex (Fin d)) ∧
      ∀ s ∈ Icc 0 G.horizon, ∀ r ∈ Icc 0 G.horizon, s < r →
        ∀ φStar mStar μStar : EuclideanSpace ℝ (Fin d), ∀ zStar : ℝ,
          (s, φStar, mStar, μStar, zStar) ∈ A →
          ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
            (z : ℝ → ℝ),
            IsRelaxedStrategyOn s r ν ∧ G.SolvesKolmogorovOn s r ν m ∧
            G.SolvesLinearKolmogorovOn s r m ν μ ∧ G.SolvesBellmanOn s r m φ ∧
            G.SolvesViabilityZOn s r φ m μ ν z ∧
            φ s = φStar ∧ m s = mStar ∧ μ s = μStar ∧ z s = zStar ∧
            (r, φ r, m r, μ r, z r) ∈ A := Iff.rfl

/-- Backward attainability domain `𝒜_*` consisting of all 5-tuples `(s, φ₀, m₀, μ₀, z₀)` with
`s ∈ [0, G.horizon]` from which the coupled Kolmogorov–Bellman–viability system admits a relaxed
trajectory on `[s, G.horizon]` reaching the terminal manifold
`m(T) ∈ Σ^d`, `φ(T) = σ(m(T))`, `μ(T) ∈ Σ^d`, `z(T) = 0`. -/
def MeanFieldGame.backwardAttainableSet [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.1 ∈ Icc 0 G.horizon ∧
    ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (z : ℝ → ℝ),
      IsRelaxedStrategyOn p.1 G.horizon ν ∧ G.SolvesKolmogorovOn p.1 G.horizon ν m ∧
      G.SolvesLinearKolmogorovOn p.1 G.horizon m ν μ ∧ G.SolvesBellmanOn p.1 G.horizon m φ ∧
      G.SolvesViabilityZOn p.1 G.horizon φ m μ ν z ∧
      φ p.1 = p.2.1 ∧ m p.1 = p.2.2.1 ∧ μ p.1 = p.2.2.2.1 ∧ z p.1 = p.2.2.2.2 ∧
      m G.horizon ∈ Convex.probSimplex (Fin d) ∧ φ G.horizon = G.terminalVec (m G.horizon) ∧
      μ G.horizon ∈ Convex.probSimplex (Fin d) ∧ z G.horizon = 0}

/-- Definitional expansion of `MeanFieldGame.backwardAttainableSet`. -/
theorem MeanFieldGame.backwardAttainableSet_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) :
    G.backwardAttainableSet =
      {p | p.1 ∈ Icc 0 G.horizon ∧
        ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
          (z : ℝ → ℝ),
          IsRelaxedStrategyOn p.1 G.horizon ν ∧ G.SolvesKolmogorovOn p.1 G.horizon ν m ∧
          G.SolvesLinearKolmogorovOn p.1 G.horizon m ν μ ∧ G.SolvesBellmanOn p.1 G.horizon m φ ∧
          G.SolvesViabilityZOn p.1 G.horizon φ m μ ν z ∧
          φ p.1 = p.2.1 ∧ m p.1 = p.2.2.1 ∧ μ p.1 = p.2.2.2.1 ∧ z p.1 = p.2.2.2.2 ∧
          m G.horizon ∈ Convex.probSimplex (Fin d) ∧ φ G.horizon = G.terminalVec (m G.horizon) ∧
          μ G.horizon ∈ Convex.probSimplex (Fin d) ∧ z G.horizon = 0} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_backwardAttainableSet_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {s : ℝ} {φ₀ m₀ μ₀ : EuclideanSpace ℝ (Fin d)} {z₀ : ℝ} :
    (s, φ₀, m₀, μ₀, z₀) ∈ G.backwardAttainableSet ↔
      s ∈ Icc 0 G.horizon ∧
      ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d)) (z : ℝ → ℝ),
        IsRelaxedStrategyOn s G.horizon ν ∧ G.SolvesKolmogorovOn s G.horizon ν m ∧
        G.SolvesLinearKolmogorovOn s G.horizon m ν μ ∧ G.SolvesBellmanOn s G.horizon m φ ∧
        G.SolvesViabilityZOn s G.horizon φ m μ ν z ∧
        φ s = φ₀ ∧ m s = m₀ ∧ μ s = μ₀ ∧ z s = z₀ ∧
        m G.horizon ∈ Convex.probSimplex (Fin d) ∧ φ G.horizon = G.terminalVec (m G.horizon) ∧
        μ G.horizon ∈ Convex.probSimplex (Fin d) ∧ z G.horizon = 0 := Iff.rfl

/-- At the terminal horizon `G.horizon`, membership `(G.horizon, φ, m, μ, z) ∈
G.backwardAttainableSet` forces `φ = G.terminalVec m` and `z = 0`. -/
theorem MeanFieldGame.mem_backwardAttainableSet_horizon [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) {φ m μ : EuclideanSpace ℝ (Fin d)} {z : ℝ}
    (hmem : (G.horizon, φ, m, μ, z) ∈ G.backwardAttainableSet) :
    φ = G.terminalVec m ∧ z = 0 := by
  obtain ⟨-, _, φ', m', _, z', -, -, -, -, -, hφ, hm, -, hz, -, hφT, -, hzT⟩ :=
    MeanFieldGame.mem_backwardAttainableSet_iff.mp hmem
  exact ⟨hφ.symm.trans (hφT.trans (congrArg G.terminalVec hm)), hz.symm.trans hzT⟩

private lemma neZero_of_mem_probSimplex {m₀ : EuclideanSpace ℝ (Fin d)}
    (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  have hsum := (Convex.mem_probSimplex_iff.mp hm₀).2
  simp at hsum

end ViabilityDefs

/-! ### 2. Integrability, subinterval restriction, payoff-difference identity, and monotonicity -/

section ViabilityCalculus

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

private lemma integrable_of_continuous_prob {f : U → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure U) : Integrable f (μ : Measure U) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_integral_pair :
    Continuous fun p : C(U, ℝ) × ProbabilityMeasure U ↦ ∫ u, p.1 u ∂(p.2 : Measure U) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, μ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hμ := (Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.continuous_integral_continuousMap f₀).continuousAt (x := μ₀))) (ε / 2) hε2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds f₀ hε2) hμ] with ⟨f, μ⟩ ⟨hf, hμ'⟩
  have hdiff : |∫ u, f u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ : Measure U)| < ε / 2 := by
    rcases isEmpty_or_nonempty U with hU | hU
    · simp [Measure.eq_zero_of_isEmpty (μ : Measure U), hε2]
    · have hi1 := integrable_of_continuous_prob f.continuous μ
      have hi2 := integrable_of_continuous_prob f₀.continuous μ
      rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
      have hmono : ∫ u, ‖f u - f₀ u‖ ∂(μ : Measure U) ≤ ∫ _u, dist f f₀ ∂(μ : Measure U) :=
        integral_mono (hi1.sub hi2).norm (integrable_const _) fun u ↦ by
          simpa only [Real.norm_eq_abs, Real.dist_eq] using
            ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) u
      have hconst : ∫ _u, dist f f₀ ∂(μ : Measure U) = dist f f₀ := by
        simp only [integral_const, probReal_univ, one_smul]
      exact ((norm_integral_le_integral_norm _).trans (hmono.trans_eq hconst)).trans_lt hf
  have hμ'' : |∫ u, f₀ u ∂(μ : Measure U) - ∫ u, f₀ u ∂(μ₀ : Measure U)| < ε / 2 := by
    simpa only [Real.dist_eq, mem_ofPred_eq] using hμ'
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ u, f u ∂(μ : Measure U)) (∫ u, f₀ u ∂(μ : Measure U))
    (∫ u, f₀ u ∂(μ₀ : Measure U)), hdiff, hμ'']

private lemma measurable_relaxed_integral_of_continuous {T : ℝ}
    {F : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U → ℝ} (hF : Continuous F)
    {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν) (i : Fin d) :
    Measurable fun t : Icc s r ↦
      ∫ u, F (⟨t.1, hs.trans t.2.1, t.2.2.trans hr⟩, ⟨m t.1, hm_simp t.1 t.2⟩, u)
        ∂(ν t.1 i : Measure U) := by
  let _ : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let Fcur : C(Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)), C(U, ℝ)) :=
    (⟨fun q : (Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d))) × U ↦ F (q.1.1, q.1.2, q.2),
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩ :
      C((Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d))) × U, ℝ)).curry
  have hsub_cont : Continuous fun t : Icc s r ↦
      Fcur (⟨t.1, hs.trans t.2.1, t.2.2.trans hr⟩, ⟨m t.1, hm_simp t.1 t.2⟩) :=
    Fcur.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hm_cont).subtype_mk _))
  exact continuous_integral_pair.measurable.comp
    (hsub_cont.measurable.prodMk (isRelaxedStrategyOn_iff_measurable.mp hν i))

private lemma abs_relaxed_integral_le {T C : ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d) → U → ℝ}
    (hF_cont : Continuous fun p : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U ↦
      F p.1.1 p.2.1 p.2.2)
    (hF_bdd : ∀ t ∈ Icc 0 T, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U, |F t m u| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (μ : ProbabilityMeasure U) : |∫ u, F t m u ∂(μ : Measure U)| ≤ C := by
  have hmap : Continuous fun u : U ↦
      ((⟨t, ht⟩ : Icc (0 : ℝ) T), (⟨m, hm⟩ : ↥(Convex.probSimplex (Fin d))), u) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hi := integrable_of_continuous_prob (hF_cont.comp hmap) μ
  rw [← Real.norm_eq_abs]
  have hmono : ∫ u, ‖F t m u‖ ∂(μ : Measure U) ≤ ∫ _u, C ∂(μ : Measure U) :=
    integral_mono hi.norm (integrable_const C) fun u ↦ by
      simpa only [Real.norm_eq_abs] using hF_bdd t ht m hm u
  simpa only [integral_const, probReal_univ, one_smul] using
    (norm_integral_le_integral_norm _).trans hmono

private lemma integrableOn_relaxed_pairing {T C : ℝ}
    {F : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → U → ℝ}
    (hF_cont : ∀ i : Fin d, Continuous fun p : Icc (0 : ℝ) T × ↥(Convex.probSimplex (Fin d)) × U ↦
      F i p.1.1 p.2.1 p.2.2)
    (hF_bdd : ∀ t ∈ Icc 0 T, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U, ∀ i : Fin d,
      |F i t m u| ≤ C)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsRelaxedStrategyOn s r ν) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U))
      (Icc s r) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
  have hmeas : Measurable fun t : Icc s r ↦
      ∑ i : Fin d, μ t.1 i * ∫ u, F i t.1 (m t.1) u ∂(ν t.1 i : Measure U) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((continuousOn_iff_continuous_domRestrict.mp
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp_continuousOn hμ_cont)).measurable).mul
        (measurable_relaxed_integral_of_continuous (hF_cont i) hs hr hm_cont hm_simp hν i)
  have hext : Measurable fun τ : ℝ ↦ if τ ∈ Icc s r then
      (fun t : Icc s r ↦ ∑ i : Fin d, μ t.1 i * ∫ u, F i t.1 (m t.1) u ∂(ν t.1 i : Measure U))
        (Set.projIcc s r hsr τ) else 0 :=
    Measurable.ite measurableSet_Icc (hmeas.comp continuous_projIcc.measurable) measurable_const
  have hae : AEStronglyMeasurable
      (fun τ ↦ ∑ i : Fin d, μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U))
      (volume.restrict (Icc s r)) := by
    refine hext.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [ite_eq_left, hτ, Set.projIcc_of_mem hsr hτ]
  refine (integrableOn_const (C := (d : ℝ) * (max M 0 * C))
    (hs := measure_Icc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [Real.norm_eq_abs]
  calc |∑ i : Fin d, μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U)|
    _ ≤ ∑ i : Fin d, |μ τ i * ∫ u, F i τ (m τ) u ∂(ν τ i : Measure U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, max M 0 * C := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        have h0 : |μ τ i| ≤ max M 0 :=
          ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (μ τ) i)).trans
            ((hM τ hτ).trans (le_max_left M 0))
        exact mul_le_mul h0 (abs_relaxed_integral_le (hF_cont i)
          (fun t ht m' hm' u ↦ hF_bdd t ht m' hm' u i) ⟨hs.trans hτ.1, hτ.2.trans hr⟩
          (hm_simp τ hτ) (ν τ i)) (abs_nonneg _) (le_max_right M 0)
    _ = (d : ℝ) * (max M 0 * C) := by simp

private lemma integrableOn_linearKolmogorov_coord {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hμ_cont : ContinuousOn μ (Icc s r)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsRelaxedStrategyOn s r ν) (j : Fin d) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j)
      (Icc s r) := by
  obtain ⟨C, -, hC⟩ := hG.exists_rateMatrix_bound
  exact integrableOn_relaxed_pairing (fun i ↦ hG.continuous_rateMatrix i j)
    (fun t ht m' hm' u i ↦ hC t ht m' hm' u i j) hs hsr hr hm_cont hm_simp hμ_cont hν

private lemma integrableOn_viabilityDrift {G : MeanFieldGame d U} (hG : G.IsRegular)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ_cont : ContinuousOn μ (Icc s r)) (hφ_cont : ContinuousOn φ (Icc s r)) :
    IntegrableOn (fun t ↦ G.viabilityDrift t (φ t) (m t) (μ t) (ν t)) (Icc s r) := by
  have hH_cont := hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ_cont
  have hH_int : IntegrableOn (fun t ↦ ∑ i : Fin d, μ t i * G.hamiltonianCoord t (m t) (φ t) i)
      (Icc s r) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hμ_cont).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hH_cont)).integrableOn_Icc
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hQ_int : IntegrableOn
      (fun t ↦ ∑ j : Fin d, (∑ i : Fin d, μ t i * G.relaxedRateMatrix t (m t) (ν t) i j) * φ t j)
      (Icc s r) :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      have h1 := integrableOn_linearKolmogorov_coord hG hs hsr hr hm_cont hm_simp hμ_cont hν j
      have hφj_ae : AEStronglyMeasurable (fun t ↦ φ t j) (volume.restrict (Icc s r)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
          hφ_cont).aestronglyMeasurable measurableSet_Icc
      refine (h1.norm.mul_const (max Mφ 0)).mono' (h1.aestronglyMeasurable.mul hφj_ae) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le (φ t) j).trans ((hMφ t ht).trans (le_max_left Mφ 0))) (norm_nonneg _)
  obtain ⟨Cg, -, hCg⟩ := hG.exists_runningPayoff_bound
  have hg_int := integrableOn_relaxed_pairing hG.continuous_runningPayoff hCg hs hsr hr
    hm_cont hm_simp hμ_cont hν
  refine ((hH_int.sub hQ_int).sub hg_int).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  simp only [Pi.sub_apply, MeanFieldGame.viabilityDrift_def]
  congr 2
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Pointwise nonnegativity `0 ≤ G.viabilityDrift t φ m μ ν` whenever `t ∈ [0, G.horizon]` and
`m, μ ∈ Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.viabilityDrift_nonneg {G : MeanFieldGame d U} (hG : G.IsRegular)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (φ : EuclideanSpace ℝ (Fin d))
    {m μ : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (hμ : μ ∈ Convex.probSimplex (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    0 ≤ G.viabilityDrift t φ m μ ν := by
  rw [G.viabilityDrift_eq_sum_hamiltonian_gap]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ((Convex.mem_probSimplex_iff.mp hμ).1 i)
    (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord ht hm φ ν i))

/-- Existence of a solution `z` to `G.SolvesViabilityZOn s r φ m μ ν z` on `[s, r] ⊆ [0, G.horizon]`
with prescribed initial value `z s = z₀`. -/
theorem MeanFieldGame.IsRegular.exists_solvesViabilityZOn {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} (hm_cont : ContinuousOn m (Icc s r))
    (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ_cont : ContinuousOn μ (Icc s r)) (hφ_cont : ContinuousOn φ (Icc s r)) (z₀ : ℝ) :
    ∃ z : ℝ → ℝ, G.SolvesViabilityZOn s r φ m μ ν z ∧ z s = z₀ := by
  let z : ℝ → ℝ := fun t ↦ z₀ + ∫ τ in s..t, G.viabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ)
  have hz_s : z s = z₀ := by simp [z]
  have hz_eq : ∀ t ∈ Icc s r,
      z t = z s + ∫ τ in s..t, G.viabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ) := fun t _ ↦ by
    simp only [z, hz_s]
  have hint := integrableOn_viabilityDrift hG hs hsr hr hm_cont hm_simp hν hμ_cont hφ_cont
  have hz_ac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hsr hint).mpr hz_eq).1
  exact ⟨z, ⟨uIcc_of_le hsr ▸ hz_ac.continuousOn, hz_eq⟩, hz_s⟩

/-- Subinterval restriction of `MeanFieldGame.SolvesLinearKolmogorovOn` from `[s, r]` to
`[s', r'] ⊆ [s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesLinearKolmogorovOn_mono {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r s' r' : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    (hss' : s ≤ s') (hs'r' : s' ≤ r') (hr'r : r' ≤ r) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) : G.SolvesLinearKolmogorovOn s' r' m ν μ := by
  have hsr : s ≤ r := hss'.trans (hs'r'.trans hr'r)
  have hsub : Icc s' r' ⊆ Icc s r := Icc_subset_Icc hss' hr'r
  rcases MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ with ⟨hμ_cont, hμ_simp, hμ_eq⟩
  refine MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr
    ⟨hμ_cont.mono hsub, fun t ht ↦ hμ_simp t (hsub ht), fun t ht j ↦ ?_⟩
  have hint := integrableOn_linearKolmogorov_coord hG hs hsr hr hm_cont hm_simp hμ_cont hν j
  have hs'_mem : s' ∈ Icc s r := ⟨hss', hs'r'.trans hr'r⟩
  have ht_mem : t ∈ Icc s r := hsub ht
  have hii1 : IntervalIntegrable
      (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) volume s s' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hss').mpr
      (hint.mono_set (Icc_subset_Icc_right hs'_mem.2))
  have hii2 : IntervalIntegrable
      (fun τ ↦ ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) volume s' t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hint.mono_set (Icc_subset_Icc hss' ht_mem.2))
  linarith [intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
    hμ_eq t ht_mem j, hμ_eq s' hs'_mem j]

/-- Subinterval restriction of `MeanFieldGame.SolvesKolmogorovOn` from `[s, r]` to
`[s', r'] ⊆ [s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesKolmogorovOn_mono {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r s' r' : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    (hss' : s ≤ s') (hs'r' : s' ≤ r') (hr'r : r' ≤ r) {m : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hm : G.SolvesKolmogorovOn s r ν m) : G.SolvesKolmogorovOn s' r' ν m := by
  have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
  exact MeanFieldGame.solvesKolmogorovOn_iff.mpr
    (hG.solvesLinearKolmogorovOn_mono hs hr hss' hs'r' hr'r hm'.1 hm'.2.1 hν hm')

omit [MeasurableSpace U] [BorelSpace U] in
/-- Subinterval restriction of `MeanFieldGame.SolvesBellmanOn` from `[s, r]` to
`[s', r'] ⊆ [s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesBellmanOn_mono {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r s' r' : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    (hss' : s ≤ s') (hs'r' : s' ≤ r') (hr'r : r' ≤ r) {m φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    (hφ : G.SolvesBellmanOn s r m φ) : G.SolvesBellmanOn s' r' m φ := by
  have hsub : Icc s' r' ⊆ Icc s r := Icc_subset_Icc hss' hr'r
  rcases MeanFieldGame.solvesBellmanOn_iff.mp hφ with ⟨hφ_cont, hφ_eq⟩
  have hH_cont := hG.continuousOn_hamiltonian_comp hs hr hm_cont hm_simp hφ_cont
  refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨hφ_cont.mono hsub, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc s r := hsub ht
  have hr'_mem : r' ∈ Icc s r := ⟨hss'.trans hs'r', hr'r⟩
  have hii1 : IntervalIntegrable (fun τ ↦ G.hamiltonian τ (m τ) (φ τ)) volume t r' :=
    (hH_cont.mono (Icc_subset_Icc ht_mem.1 hr'r)).intervalIntegrable_of_Icc ht.2
  have hii2 : IntervalIntegrable (fun τ ↦ G.hamiltonian τ (m τ) (φ τ)) volume r' r :=
    (hH_cont.mono (Icc_subset_Icc_left hr'_mem.1)).intervalIntegrable_of_Icc hr'r
  rw [hφ_eq t ht_mem, hφ_eq r' hr'_mem,
    ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
  abel

/-- Subinterval restriction of `MeanFieldGame.SolvesViabilityZOn` from `[s, r]` to
`[s', r'] ⊆ [s, r]`. -/
theorem MeanFieldGame.IsRegular.solvesViabilityZOn_mono {G : MeanFieldGame d U}
    (hG : G.IsRegular) {s r s' r' : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    (hss' : s ≤ s') (hs'r' : s' ≤ r') (hr'r : r' ≤ r) {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ_cont : ContinuousOn μ (Icc s r)) (hφ_cont : ContinuousOn φ (Icc s r))
    {z : ℝ → ℝ} (hz : G.SolvesViabilityZOn s r φ m μ ν z) :
    G.SolvesViabilityZOn s' r' φ m μ ν z := by
  have hsr : s ≤ r := hss'.trans (hs'r'.trans hr'r)
  have hsub : Icc s' r' ⊆ Icc s r := Icc_subset_Icc hss' hr'r
  rcases MeanFieldGame.solvesViabilityZOn_iff.mp hz with ⟨hz_cont, hz_eq⟩
  have hint := integrableOn_viabilityDrift hG hs hsr hr hm_cont hm_simp hν hμ_cont hφ_cont
  refine MeanFieldGame.solvesViabilityZOn_iff.mpr ⟨hz_cont.mono hsub, fun t ht ↦ ?_⟩
  have hs'_mem : s' ∈ Icc s r := ⟨hss', hs'r'.trans hr'r⟩
  have ht_mem : t ∈ Icc s r := hsub ht
  have hii1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hss').mpr
    (hint.mono_set (Icc_subset_Icc_right hs'_mem.2))
  have hii2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hint.mono_set (Icc_subset_Icc hss' ht_mem.2))
  linarith [intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
    hz_eq t ht_mem, hz_eq s' hs'_mem]

/-- Endpoint payoff-difference representation of `z r - z s` along any continuous simplex-valued
flow `m`, linear Kolmogorov trajectory `μ`, Bellman trajectory `φ`, and viability solution `z`
on `[s, r] ⊆ [0, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.viability_z_sub_eq_of_continuousOn
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc s r)) (hm_simp : ∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hφ : G.SolvesBellmanOn s r m φ)
    {z : ℝ → ℝ} (hz : G.SolvesViabilityZOn s r φ m μ ν z) :
    z r - z s = (∑ i : Fin d, μ s i * φ s i) - (∑ i : Fin d, μ r i * φ r i) -
      ∫ t in s..r, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := by
  have hzr := (MeanFieldGame.solvesViabilityZOn_iff.mp hz).2 r ⟨hsr, le_rfl⟩
  have hdiff : z r - z s = ∫ t in s..r, G.viabilityDrift t (φ t) (m t) (μ t) (ν t) := by linarith
  rw [hdiff, hG.sum_mul_sub_eq_integral_hamiltonian_gap hs hsr hr hm_cont hm_simp hν hμ hφ]
  exact intervalIntegral.integral_congr fun t _ ↦ G.viabilityDrift_eq_sum_hamiltonian_gap _ _ _ _ _

/-- Endpoint payoff-difference identity for solutions `(φ, m, μ, z, ν)` of the coupled
Kolmogorov–Bellman–viability system on `[s, r] ⊆ [0, G.horizon]`:
`z r - z s = μ(s) φ(s) - μ(r) φ(r) - ∫_s^r μ(t) g(t, m(t), ν(t)) dt`. -/
theorem MeanFieldGame.IsRegular.viability_z_sub_eq
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} {z : ℝ → ℝ}
    (hν : IsRelaxedStrategyOn s r ν) (hm : G.SolvesKolmogorovOn s r ν m)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hφ : G.SolvesBellmanOn s r m φ)
    (hz : G.SolvesViabilityZOn s r φ m μ ν z) :
    z r - z s = (∑ i : Fin d, μ s i * φ s i) - (∑ i : Fin d, μ r i * φ r i) -
      ∫ t in s..r, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := by
  have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
  exact hG.viability_z_sub_eq_of_continuousOn hs hsr hr hm'.1 hm'.2.1 hν hμ hφ hz

/-- Subinterval payoff-difference identity `z t₂ - z t₁ = μ(t₁) φ(t₁) - μ(t₂) φ(t₂) -
∫_{t₁}^{t₂} μ(t) g(t, m(t), ν(t)) dt` for any `t₁, t₂ ∈ [s, r]` with `t₁ ≤ t₂`. -/
theorem MeanFieldGame.IsRegular.viability_z_sub_eq_on_subinterval
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r t₁ t₂ : ℝ} (hs : 0 ≤ s)
    (hr : r ≤ G.horizon) (ht₁ : t₁ ∈ Icc s r) (ht₂ : t₂ ∈ Icc s r) (ht₁₂ : t₁ ≤ t₂)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} {z : ℝ → ℝ}
    (hν : IsRelaxedStrategyOn s r ν) (hm : G.SolvesKolmogorovOn s r ν m)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hφ : G.SolvesBellmanOn s r m φ)
    (hz : G.SolvesViabilityZOn s r φ m μ ν z) :
    z t₂ - z t₁ = (∑ i : Fin d, μ t₁ i * φ t₁ i) - (∑ i : Fin d, μ t₂ i * φ t₂ i) -
      ∫ t in t₁..t₂, ∑ i : Fin d, μ t i * G.relaxedRunningPayoff t (m t) (ν t) i := by
  have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
  have hμ' := MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ
  have hφ' := MeanFieldGame.solvesBellmanOn_iff.mp hφ
  exact hG.viability_z_sub_eq (hs.trans ht₁.1) ht₁₂ (ht₂.2.trans hr) (hν.mono ht₁.1 ht₂.2)
    (hG.solvesKolmogorovOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hν hm)
    (hG.solvesLinearKolmogorovOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hm'.1 hm'.2.1 hν hμ)
    (hG.solvesBellmanOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hm'.1 hm'.2.1 hφ)
    (hG.solvesViabilityZOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hm'.1 hm'.2.1 hν hμ'.1 hφ'.1 hz)

/-- Monotonicity of the auxiliary state `z` on `[s, r]` along any solution `(φ, m, μ, z, ν)` of
the coupled Kolmogorov–Bellman–viability system on `[s, r] ⊆ [0, G.horizon]`. -/
theorem MeanFieldGame.IsRegular.monotoneOn_viability_z
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} {z : ℝ → ℝ}
    (hν : IsRelaxedStrategyOn s r ν) (hm : G.SolvesKolmogorovOn s r ν m)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hφ : G.SolvesBellmanOn s r m φ)
    (hz : G.SolvesViabilityZOn s r φ m μ ν z) : MonotoneOn z (Icc s r) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
  have hμ_sub := hG.solvesLinearKolmogorovOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hm'.1 hm'.2.1 hν hμ
  have hφ_sub := hG.solvesBellmanOn_mono hs hr ht₁.1 ht₁₂ ht₂.2 hm'.1 hm'.2.1 hφ
  have hsub_eq := hG.viability_z_sub_eq_on_subinterval hs hr ht₁ ht₂ ht₁₂ hν hm hμ hφ hz
  have hgap := hG.sum_mul_sub_eq_integral_hamiltonian_gap (hs.trans ht₁.1) ht₁₂
    (ht₂.2.trans hr) (hm'.1.mono (Icc_subset_Icc ht₁.1 ht₂.2))
    (fun t ht ↦ hm'.2.1 t (Icc_subset_Icc ht₁.1 ht₂.2 ht)) (hν.mono ht₁.1 ht₂.2) hμ_sub hφ_sub
  have hμ_simp := (MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ_sub).2.1
  have hnn : 0 ≤ z t₂ - z t₁ := by
    rw [hsub_eq, hgap]
    refine intervalIntegral.integral_nonneg ht₁₂ fun t ht ↦ Finset.sum_nonneg fun i _ ↦ ?_
    have htsr : t ∈ Icc s r := Icc_subset_Icc ht₁.1 ht₂.2 ht
    exact mul_nonneg ((Convex.mem_probSimplex_iff.mp (hμ_simp t ht)).1 i)
      (sub_nonneg.mpr (hG.relaxed_hamiltonian_le_hamiltonianCoord
        ⟨hs.trans htsr.1, htsr.2.trans hr⟩ (hm'.2.1 t htsr) (φ t) (ν t) i))
  linarith

/-- If `(φ, m, μ, z, ν)` solves the coupled Kolmogorov–Bellman–viability system on
`[s, r] ⊆ [0, G.horizon]` with `z s = 0` and `z r = 0`, then `z` vanishes identically on `[s, r]`.
-/
theorem MeanFieldGame.IsRegular.viability_z_eq_zero_on
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ G.horizon)
    {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} {z : ℝ → ℝ}
    (hν : IsRelaxedStrategyOn s r ν) (hm : G.SolvesKolmogorovOn s r ν m)
    (hμ : G.SolvesLinearKolmogorovOn s r m ν μ) (hφ : G.SolvesBellmanOn s r m φ)
    (hz : G.SolvesViabilityZOn s r φ m μ ν z) (hzs : z s = 0) (hzr : z r = 0) :
    ∀ t ∈ Icc s r, z t = 0 := by
  have hmono := hG.monotoneOn_viability_z hs hr hν hm hμ hφ hz
  intro t ht
  have hsr : s ≤ r := ht.1.trans ht.2
  exact le_antisymm (hzr ▸ hmono ht ⟨hsr, le_rfl⟩ ht.2) (hzs ▸ hmono ⟨le_rfl, hsr⟩ ht ht.1)

end ViabilityCalculus

/-! ### 3. Viability sufficiency criterion and backward attainability characterization -/

section ViabilityAndAttainabilityTheorems

variable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- The backward attainability domain `G.backwardAttainableSet` is viable with respect to the
coupled Kolmogorov–Bellman–viability system of any regular mean field game `G`. -/
theorem MeanFieldGame.IsRegular.isViableSet_backwardAttainableSet
    {G : MeanFieldGame d U} (hG : G.IsRegular) : G.IsViableSet G.backwardAttainableSet := by
  refine MeanFieldGame.isViableSet_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨s, φ₀, m₀, μ₀, z₀⟩ hmem
    obtain ⟨hs, _, _, m, μ, _, -, hm, hμ, -, -, -, hm_s, hμ_s, -, -, -, -, -⟩ :=
      MeanFieldGame.mem_backwardAttainableSet_iff.mp hmem
    have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
    have hμ' := MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ
    exact ⟨hs, hm_s ▸ hm'.2.1 s ⟨le_rfl, hs.2⟩, hμ_s ▸ hμ'.2.1 s ⟨le_rfl, hs.2⟩⟩
  · intro s hs r hr hsr φStar mStar μStar zStar hmem
    obtain ⟨-, ν, φ, m, μ, z, hν, hm, hμ, hφ, hz, hφs, hms, hμs, hzs, hmT, hφT, hμT, hzT⟩ :=
      MeanFieldGame.mem_backwardAttainableSet_iff.mp hmem
    have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
    have hμ' := MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ
    have hφ' := MeanFieldGame.solvesBellmanOn_iff.mp hφ
    refine ⟨ν, φ, m, μ, z, hν.mono le_rfl hr.2,
      hG.solvesKolmogorovOn_mono hs.1 le_rfl le_rfl hsr.le hr.2 hν hm,
      hG.solvesLinearKolmogorovOn_mono hs.1 le_rfl le_rfl hsr.le hr.2 hm'.1 hm'.2.1 hν hμ,
      hG.solvesBellmanOn_mono hs.1 le_rfl le_rfl hsr.le hr.2 hm'.1 hm'.2.1 hφ,
      hG.solvesViabilityZOn_mono hs.1 le_rfl le_rfl hsr.le hr.2 hm'.1 hm'.2.1 hν hμ'.1 hφ'.1 hz,
      hφs, hms, hμs, hzs, ?_⟩
    exact MeanFieldGame.mem_backwardAttainableSet_iff.mpr ⟨hr, ν, φ, m, μ, z,
      hν.mono hsr.le le_rfl,
      hG.solvesKolmogorovOn_mono hs.1 le_rfl hsr.le hr.2 le_rfl hν hm,
      hG.solvesLinearKolmogorovOn_mono hs.1 le_rfl hsr.le hr.2 le_rfl hm'.1 hm'.2.1 hν hμ,
      hG.solvesBellmanOn_mono hs.1 le_rfl hsr.le hr.2 le_rfl hm'.1 hm'.2.1 hφ,
      hG.solvesViabilityZOn_mono hs.1 le_rfl hsr.le hr.2 le_rfl hm'.1 hm'.2.1 hν hμ'.1 hφ'.1 hz,
      rfl, rfl, rfl, rfl, hmT, hφT, hμT, hzT⟩

section NonemptyControl

variable [Nonempty U]

/-- **Viability sufficiency theorem for value multifunctions.** If `A` is viable for a regular
mean field game `G`, satisfies the terminal constraint `(T, φ, m, μ, z) ∈ A → φ = σ(m) ∧ z = 0`,
and every `φ₀ ∈ V t₀ m₀` (`t₀ ∈ [0, T]`, `m₀ ∈ Σ^d`) lifts to `(t₀, φ₀, m₀, μ₀, 0) ∈ A` for some
`μ₀ ∈ Σ^d` with strictly nonzero coordinates, then `V` is a value multifunction of `G`. -/
theorem MeanFieldGame.IsRegular.isValueMultifunction_of_isViableSet
    {G : MeanFieldGame d U} (hG : G.IsRegular)
    {V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ℝ)}
    (hA_viable : G.IsViableSet A)
    (hA_term : ∀ φ m μ : EuclideanSpace ℝ (Fin d), ∀ z : ℝ,
      (G.horizon, φ, m, μ, z) ∈ A → φ = G.terminalVec m ∧ z = 0)
    (hV_init : ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d),
      ∀ φ₀ ∈ V t₀ m₀, ∃ μ₀ ∈ Convex.probSimplex (Fin d),
        (∀ i : Fin d, μ₀ i ≠ 0) ∧ (t₀, φ₀, m₀, μ₀, 0) ∈ A) :
    G.IsValueMultifunction V := by
  rw [MeanFieldGame.isValueMultifunction_iff]
  intro t₀ ht₀ m₀ hm₀ φ₀ hφ₀
  obtain ⟨μ₀, hμ₀_simp, hμ₀_nz, hmemA⟩ := hV_init t₀ ht₀ m₀ hm₀ φ₀ hφ₀
  rcases ht₀.2.lt_or_eq with ht₀_lt | ht₀_eq
  · obtain ⟨ν, φ, m, μ, z, hν, hm, hμ, hφ, hz, hφ0, hm0, hμ0, hz0, hmemT⟩ :=
      (MeanFieldGame.isViableSet_iff.mp hA_viable).2 t₀ ht₀ G.horizon
        ⟨hG.horizon_nonneg, le_rfl⟩ ht₀_lt φ₀ m₀ μ₀ 0 hmemA
    obtain ⟨hφT, hzT⟩ := hA_term (φ G.horizon) (m G.horizon) (μ G.horizon) (z G.horizon) hmemT
    have hadm := MeanFieldGame.isAdmissibleControlProcess_iff.mpr ⟨hν, hm, hμ, hφ, hm0, hμ0, hφT⟩
    have hsub := hG.viability_z_sub_eq ht₀.1 ht₀_lt.le le_rfl hν hm hμ hφ hz
    have hterm_sum : ∑ i : Fin d, μ G.horizon i * φ G.horizon i =
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) := by rw [hφT]; rfl
    have hJ0 : G.controlObjective t₀ φ m μ ν = 0 := by
      rw [MeanFieldGame.controlObjective_def, ← hterm_sum]; linarith [hz0, hzT, hsub]
    exact ⟨φ, m, MeanFieldGame.isMFGSolution_iff.mpr ⟨ν,
      (hG.isMFGSolutionWith_iff_exists_zero_objective ht₀).mpr
        ⟨μ₀, hμ₀_simp, hμ₀_nz, μ, hadm, hJ0⟩⟩, hφ0, hm0⟩
  · subst ht₀_eq
    have hφ₀_eq : φ₀ = G.terminalVec m₀ := (hA_term φ₀ m₀ μ₀ 0 hmemA).1
    choose uOpt huOpt using fun i : Fin d ↦
      hG.exists_mem_argmax_hamiltonianCoord ⟨hG.horizon_nonneg, le_rfl⟩ hm₀ φ₀ i
    let ν : ℝ → Fin d → ProbabilityMeasure U := diracRelaxedStrategy (fun _ ↦ uOpt)
    let m : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ m₀
    let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ φ₀
    have hν : IsRelaxedStrategyOn G.horizon G.horizon ν :=
      IsPureStrategyOn.isRelaxedStrategyOn_diracRelaxedStrategy (fun _ ↦ measurable_const)
    have hm_sol : G.SolvesKolmogorovOn G.horizon G.horizon ν m := by
      refine MeanFieldGame.solvesKolmogorovOn_iff.mpr
        (MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr
          ⟨continuousOn_const, fun _ _ ↦ hm₀, fun t ht j ↦ ?_⟩)
      rw [le_antisymm ht.2 ht.1]; simp only [m, intervalIntegral.integral_same, add_zero]
    have hφ_sol : G.SolvesBellmanOn G.horizon G.horizon m φ := by
      refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨continuousOn_const, fun t ht ↦ ?_⟩
      rw [le_antisymm ht.2 ht.1]; simp only [φ, intervalIntegral.integral_same, add_zero]
    have hopt : G.IsOptimalRelaxedControl G.horizon m φ ν := by
      rw [MeanFieldGame.isOptimalRelaxedControl_iff]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht i
      have hteq : t = G.horizon := le_antisymm ht.2 ht.1
      subst hteq
      have hq (j : Fin d) : G.relaxedRateMatrix G.horizon m₀ (ν G.horizon) i j =
          G.rateMatrix G.horizon m₀ (uOpt i) i j :=
        integral_dirac _ (uOpt i)
      have hg : G.relaxedRunningPayoff G.horizon m₀ (ν G.horizon) i =
          G.runningPayoff G.horizon i m₀ (uOpt i) :=
        integral_dirac _ (uOpt i)
      simp_rw [m, φ, hq, hg, ← MeanFieldGame.hamiltonianPre_def, huOpt i]
    exact ⟨φ, m, MeanFieldGame.isMFGSolution_iff.mpr ⟨ν,
      MeanFieldGame.isMFGSolutionWith_iff.mpr ⟨hν, hm_sol, rfl, hφ_sol, hφ₀_eq, hopt⟩⟩, rfl, rfl⟩

/-- **Backward attainability characterization of `maxValueMultifunction` (general interior
weight).** For any `ϑ ∈ Convex.probSimplex (Fin d)` with strictly nonzero coordinates,
`t₀ ∈ [0, G.horizon]`, and `m₀ ∈ Convex.probSimplex (Fin d)`, the maximal value multifunction
`G.maxValueMultifunction t₀ m₀` coincides with the backward-attainable slice
`{φ₀ | (t₀, φ₀, m₀, ϑ, 0) ∈ G.backwardAttainableSet}`. -/
theorem MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_forall_ne_zero
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {ϑ : EuclideanSpace ℝ (Fin d)} (hϑ : ϑ ∈ Convex.probSimplex (Fin d))
    (hϑ_nz : ∀ i : Fin d, ϑ i ≠ 0) :
    G.maxValueMultifunction t₀ m₀ = {φ₀ | (t₀, φ₀, m₀, ϑ, 0) ∈ G.backwardAttainableSet} := by
  have : NeZero d := neZero_of_mem_probSimplex hm₀
  refine Subset.antisymm ?_ ?_
  · intro φ₀ hφ₀
    obtain ⟨φ, m, hsol_ex, hφ0, hm0⟩ := MeanFieldGame.mem_maxValueMultifunction_iff.mp hφ₀
    obtain ⟨ν, hsol⟩ := MeanFieldGame.isMFGSolution_iff.mp hsol_ex
    rcases MeanFieldGame.isMFGSolutionWith_iff.mp hsol with ⟨hν, hm, -, hφ, hφT, -⟩
    have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
    have hφ' := MeanFieldGame.solvesBellmanOn_iff.mp hφ
    obtain ⟨μ, hμ, hμ0⟩ := hG.exists_solvesLinearKolmogorovOn ht₀.1 ht₀.2 le_rfl
      hm'.1 hm'.2.1 hν hϑ
    have hμ' := MeanFieldGame.solvesLinearKolmogorovOn_iff.mp hμ
    obtain ⟨z, hz, hz0⟩ := hG.exists_solvesViabilityZOn ht₀.1 ht₀.2 le_rfl
      hm'.1 hm'.2.1 hν hμ'.1 hφ'.1 0
    have hsub := hG.viability_z_sub_eq ht₀.1 ht₀.2 le_rfl hν hm hμ hφ hz
    have hJ0 := hG.controlObjective_eq_zero_of_isMFGSolutionWith ht₀ hsol hμ
    have hterm_sum : ∑ i : Fin d, μ G.horizon i * φ G.horizon i =
        ∑ i : Fin d, μ G.horizon i * G.terminalPayoff i (m G.horizon) := by rw [hφT]; rfl
    have hzT : z G.horizon = 0 := by
      rw [MeanFieldGame.controlObjective_def, ← hterm_sum] at hJ0; linarith [hz0, hsub, hJ0]
    exact MeanFieldGame.mem_backwardAttainableSet_iff.mpr
      ⟨ht₀, ν, φ, m, μ, z, hν, hm, hμ, hφ, hz, hφ0, hm0, hμ0, hz0,
        hm'.2.1 G.horizon ⟨ht₀.2, le_rfl⟩, hφT, hμ'.2.1 G.horizon ⟨ht₀.2, le_rfl⟩, hzT⟩
  · let V' : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun s m ↦ {φ₀ | (s, φ₀, m, ϑ, 0) ∈ G.backwardAttainableSet}
    exact (hG.isValueMultifunction_of_isViableSet (V := V') hG.isViableSet_backwardAttainableSet
      (fun _ _ _ _ hmem ↦ G.mem_backwardAttainableSet_horizon hmem)
      (fun _ _ _ _ _ hmem ↦ ⟨ϑ, hϑ, hϑ_nz, hmem⟩)).subset_maxValueMultifunction ht₀ hm₀

/-- Backward attainability characterization of `maxValueMultifunction` formulated directly for
`ϑ ∈ Convex.probSimplexInt (Fin d)`. -/
theorem MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_mem_probSimplexInt
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d))
    {ϑ : EuclideanSpace ℝ (Fin d)} (hϑ : ϑ ∈ Convex.probSimplexInt (Fin d)) :
    G.maxValueMultifunction t₀ m₀ = {φ₀ | (t₀, φ₀, m₀, ϑ, 0) ∈ G.backwardAttainableSet} := by
  obtain ⟨hϑ_simp, hϑ_nz⟩ := mem_probSimplex_and_forall_ne_zero_iff.mpr hϑ
  exact hG.maxValueMultifunction_eq_of_forall_ne_zero ht₀ hm₀ hϑ_simp hϑ_nz

/-- **Backward attainability characterization of `maxValueMultifunction` at the uniform simplex
barycenter.** For every regular game `G`, `t₀ ∈ [0, G.horizon]`, and `m₀ ∈ Σ^d`,
`G.maxValueMultifunction t₀ m₀` equals `{φ₀ | (t₀, φ₀, m₀, Convex.simplexBarycenter (Fin d), 0) ∈
G.backwardAttainableSet}`. -/
theorem MeanFieldGame.IsRegular.maxValueMultifunction_eq_backwardAttainableSet
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    G.maxValueMultifunction t₀ m₀ =
      {φ₀ | (t₀, φ₀, m₀, Convex.simplexBarycenter (Fin d), 0) ∈ G.backwardAttainableSet} := by
  have : NeZero d := neZero_of_mem_probSimplex hm₀
  exact hG.maxValueMultifunction_eq_of_mem_probSimplexInt ht₀ hm₀
    Convex.simplexBarycenter_mem_probSimplexInt

end NonemptyControl

end ViabilityAndAttainabilityTheorems

/-! ### 4. Errata counterexamples and intended-domain non-vacuity witnesses -/

section ErrataAndWitnesses

/-- Auxiliary viability drift written with `- μ(t) H(t, m(t), φ(t))` as printed on line 315 of
`arXiv:2103.07493v2` (contrasting with `+ μ(t) H(t, m(t), φ(t))` in
`MeanFieldGame.viabilityDrift`). -/
def MeanFieldGame.printedViabilityDrift {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t : ℝ) (φ m μ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
    ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
    ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i

/-- Definitional expansion of `MeanFieldGame.printedViabilityDrift`. -/
theorem MeanFieldGame.printedViabilityDrift_def {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t : ℝ) (φ m μ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.printedViabilityDrift t φ m μ ν =
      -∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
        ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
        ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i := rfl

@[simp, grind =]
theorem MeanFieldGame.printedViabilityDrift_apply {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (t : ℝ) (φ m μ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.printedViabilityDrift t φ m μ ν =
      -∑ i : Fin d, ∑ j : Fin d, μ i * G.relaxedRateMatrix t m ν i j * φ j -
        ∑ i : Fin d, μ i * G.hamiltonianCoord t m φ i -
        ∑ i : Fin d, μ i * G.relaxedRunningPayoff t m ν i := rfl

/-- Integral ODE predicate for `z` using `MeanFieldGame.printedViabilityDrift` (`- μ H`). -/
def MeanFieldGame.SolvesPrintedViabilityZOn {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (s r : ℝ) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc s r) ∧
  ∀ t ∈ Icc s r, z t = z s + ∫ τ in s..t, G.printedViabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ)

/-- Definitional expansion of `MeanFieldGame.SolvesPrintedViabilityZOn`. -/
theorem MeanFieldGame.solvesPrintedViabilityZOn_def {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (s r : ℝ) (φ m μ : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (z : ℝ → ℝ) :
    G.SolvesPrintedViabilityZOn s r φ m μ ν z =
      (ContinuousOn z (Icc s r) ∧
      ∀ t ∈ Icc s r,
        z t = z s + ∫ τ in s..t, G.printedViabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ)) := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesPrintedViabilityZOn_iff {d : ℕ} {U : Type*} [MeasurableSpace U]
    {G : MeanFieldGame d U} {s r : ℝ} {φ m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} {z : ℝ → ℝ} :
    G.SolvesPrintedViabilityZOn s r φ m μ ν z ↔
      ContinuousOn z (Icc s r) ∧
      ∀ t ∈ Icc s r,
        z t = z s + ∫ τ in s..t, G.printedViabilityDrift τ (φ τ) (m τ) (μ τ) (ν τ) := Iff.rfl

/-- Regular two-state mean field game on `U = Icc (0 : ℝ) 1` with horizon `T = 1`, zero transition
rates `Q ≡ 0`, unit running payoff `g ≡ 1`, and zero terminal payoff `σ ≡ 0`. -/
def viabilitySignDiscrepancyMFG : MeanFieldGame 2 (Icc (0 : ℝ) 1) where
  horizon := 1
  rateMatrix _ _ _ := 0
  runningPayoff _ _ _ _ := 1
  terminalPayoff _ _ := 0

/-- `viabilitySignDiscrepancyMFG` satisfies all standing regularity conditions
(`MeanFieldGame.IsRegular`). -/
theorem isRegular_viabilitySignDiscrepancyMFG : viabilitySignDiscrepancyMFG.IsRegular := by
  refine MeanFieldGame.isRegular_iff.mpr
    ⟨by norm_num [viabilitySignDiscrepancyMFG], fun _ _ _ _ _ ↦ Matrix.isMarkovGenerator_zero,
      fun _ _ ↦ continuous_const, fun _ ↦ continuous_const, fun _ ↦ continuous_const,
      ⟨0, fun _ _ _ _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith,
        fun _ _ _ _ ↦ (LipschitzWith.const 1).lipschitzOnWith⟩⟩

/-- On the regular two-state game `viabilitySignDiscrepancyMFG` at `t₀ = 0` with initial
distributions `m₀ = μ₀ = Convex.simplexBarycenter (Fin 2)` and `z(0) = 0`, the unique trajectory
`z(t) = -2 * t` solving `SolvesPrintedViabilityZOn` along the MFG equilibrium satisfies
`z 1 = -2 < z 0 = 0` (refuting monotonicity) and `z 1 - z 0 ≠ μ(0) φ(0) - μ(1) φ(1) -
∫_0^1 μ(t) g(t, m(t), ν(t)) dt` (refuting the endpoint payoff-difference identity). -/
theorem exists_mfg_printedViabilityZ_counterexample :
    ∃ (φ m μ : ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → Fin 2 → ProbabilityMeasure (Icc (0 : ℝ) 1)) (z : ℝ → ℝ),
      viabilitySignDiscrepancyMFG.IsMFGSolutionWith 0 (Convex.simplexBarycenter (Fin 2)) φ m ν ∧
      viabilitySignDiscrepancyMFG.SolvesLinearKolmogorovOn 0 viabilitySignDiscrepancyMFG.horizon
        m ν μ ∧
      μ 0 = Convex.simplexBarycenter (Fin 2) ∧
      viabilitySignDiscrepancyMFG.SolvesPrintedViabilityZOn 0 viabilitySignDiscrepancyMFG.horizon
        φ m μ ν z ∧
      z 0 = 0 ∧ z viabilitySignDiscrepancyMFG.horizon < z 0 ∧
      ¬ MonotoneOn z (Icc 0 viabilitySignDiscrepancyMFG.horizon) ∧
      z viabilitySignDiscrepancyMFG.horizon - z 0 ≠
        (∑ i : Fin 2, μ 0 i * φ 0 i) -
          (∑ i : Fin 2, μ viabilitySignDiscrepancyMFG.horizon i *
            φ viabilitySignDiscrepancyMFG.horizon i) -
          ∫ t in 0..viabilitySignDiscrepancyMFG.horizon, ∑ i : Fin 2,
            μ t i * viabilitySignDiscrepancyMFG.relaxedRunningPayoff t (m t) (ν t) i := by
  let u₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let ν : ℝ → Fin 2 → ProbabilityMeasure (Icc (0 : ℝ) 1) := diracRelaxedStrategy (fun _ _ ↦ u₀)
  let m₀ : EuclideanSpace ℝ (Fin 2) := Convex.simplexBarycenter (Fin 2)
  let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ m₀
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ 1 - t)
  let z : ℝ → ℝ := fun t ↦ -2 * t
  have hν : IsRelaxedStrategyOn 0 viabilitySignDiscrepancyMFG.horizon ν :=
    IsPureStrategyOn.isRelaxedStrategyOn_diracRelaxedStrategy (fun _ ↦ measurable_const)
  have hQ0 (t : ℝ) (i j : Fin 2) :
      viabilitySignDiscrepancyMFG.relaxedRateMatrix t (m t) (ν t) i j = 0 := by
    simp [MeanFieldGame.relaxedRateMatrix_apply, viabilitySignDiscrepancyMFG]
  have hg1 (t : ℝ) (i : Fin 2) :
      viabilitySignDiscrepancyMFG.relaxedRunningPayoff t (m t) (ν t) i = 1 := by
    simp [MeanFieldGame.relaxedRunningPayoff_apply, viabilitySignDiscrepancyMFG]
  have hH1 (t : ℝ) (i : Fin 2) :
      viabilitySignDiscrepancyMFG.hamiltonianCoord t (m t) (φ t) i = 1 := by
    rw [MeanFieldGame.hamiltonianCoord_def]
    have hpre : viabilitySignDiscrepancyMFG.hamiltonianPre t (m t) (φ t) i = fun _ ↦ (1 : ℝ) := by
      ext u; simp [MeanFieldGame.hamiltonianPre_def, viabilitySignDiscrepancyMFG]
    have hne : (Set.univ : Set (Icc (0 : ℝ) 1)).Nonempty := ⟨u₀, mem_univ u₀⟩
    rw [hpre, hne.image_const, csSup_singleton]
  have hm_lin : viabilitySignDiscrepancyMFG.SolvesLinearKolmogorovOn 0
      viabilitySignDiscrepancyMFG.horizon m ν m := by
    refine MeanFieldGame.solvesLinearKolmogorovOn_iff.mpr
      ⟨continuousOn_const, fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex, fun t _ j ↦ ?_⟩
    simp_rw [hQ0, mul_zero, Finset.sum_const_zero, intervalIntegral.integral_zero, add_zero]; rfl
  have hφ_cont : ContinuousOn φ (Icc 0 viabilitySignDiscrepancyMFG.horizon) :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ continuous_const.sub continuous_id)).continuousOn
  have hφ_sol : viabilitySignDiscrepancyMFG.SolvesBellmanOn 0
      viabilitySignDiscrepancyMFG.horizon m φ := by
    refine MeanFieldGame.solvesBellmanOn_iff.mpr ⟨hφ_cont, fun t _ ↦ ?_⟩
    ext i
    have hH_vec : (fun τ ↦ viabilitySignDiscrepancyMFG.hamiltonian τ (m τ) (φ τ)) =
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext τ k; simp [hH1]
    rw [hH_vec, intervalIntegral.integral_const]; simp [φ, viabilitySignDiscrepancyMFG]
  have hφT : φ viabilitySignDiscrepancyMFG.horizon =
      viabilitySignDiscrepancyMFG.terminalVec (m viabilitySignDiscrepancyMFG.horizon) := by
    ext i; simp [φ, viabilitySignDiscrepancyMFG]
  have hopt : viabilitySignDiscrepancyMFG.IsOptimalRelaxedControl 0 m φ ν :=
    MeanFieldGame.isOptimalRelaxedControl_iff.mpr <| Eventually.of_forall fun t i ↦ by
      simp_rw [hQ0, hg1, hH1, zero_mul, Finset.sum_const_zero, zero_add]
  have hsol : viabilitySignDiscrepancyMFG.IsMFGSolutionWith 0 m₀ φ m ν :=
    MeanFieldGame.isMFGSolutionWith_iff.mpr
      ⟨hν, MeanFieldGame.solvesKolmogorovOn_iff.mpr hm_lin, rfl, hφ_sol, hφT, hopt⟩
  have hpdrift (τ : ℝ) :
      viabilitySignDiscrepancyMFG.printedViabilityDrift τ (φ τ) (m τ) (m τ) (ν τ) = -2 := by
    rw [MeanFieldGame.printedViabilityDrift_def]; simp_rw [hQ0, hH1, hg1]
    simp only [m, m₀, Convex.simplexBarycenter_apply, Fintype.card_fin, Fin.sum_univ_two]; norm_num
  have hz_sol : viabilitySignDiscrepancyMFG.SolvesPrintedViabilityZOn 0
      viabilitySignDiscrepancyMFG.horizon φ m m ν z := by
    refine MeanFieldGame.solvesPrintedViabilityZOn_iff.mpr
      ⟨(continuous_const.mul continuous_id).continuousOn, fun t _ ↦ ?_⟩
    simp_rw [hpdrift]; simp [z]; ring
  have hz_lt : z viabilitySignDiscrepancyMFG.horizon < z 0 := by
    norm_num [z, viabilitySignDiscrepancyMFG]
  have hnot_mono : ¬ MonotoneOn z (Icc 0 viabilitySignDiscrepancyMFG.horizon) := fun hmono ↦
    not_le_of_gt hz_lt (hmono ⟨le_rfl, by norm_num [viabilitySignDiscrepancyMFG]⟩
      ⟨by norm_num [viabilitySignDiscrepancyMFG], le_rfl⟩
      (by norm_num [viabilitySignDiscrepancyMFG]))
  have hneq : z viabilitySignDiscrepancyMFG.horizon - z 0 ≠
      (∑ i : Fin 2, m 0 i * φ 0 i) -
        (∑ i : Fin 2, m viabilitySignDiscrepancyMFG.horizon i *
          φ viabilitySignDiscrepancyMFG.horizon i) -
        ∫ t in 0..viabilitySignDiscrepancyMFG.horizon, ∑ i : Fin 2,
          m t i * viabilitySignDiscrepancyMFG.relaxedRunningPayoff t (m t) (ν t) i := by
    simp_rw [hg1]
    simp only [z, m, m₀, φ, viabilitySignDiscrepancyMFG, Convex.simplexBarycenter_apply,
      Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  exact ⟨φ, m, m, ν, z, hsol, hm_lin, rfl, hz_sol, by norm_num [z], hz_lt, hnot_mono, hneq⟩

/-- Unit-Euclidean-norm constant vector `(1 / √d, …, 1 / √d)` printed as `\hat{\vartheta}` on
line 363 of `arXiv:2103.07493v2`. -/
def printedThetaHat (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)

/-- Definitional expansion of `printedThetaHat`. -/
theorem printedThetaHat_def (d : ℕ) :
    printedThetaHat d = WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d) := rfl

@[simp, grind =]
theorem printedThetaHat_apply (d : ℕ) (i : Fin d) : printedThetaHat d i = 1 / Real.sqrt d := rfl

/-- The coordinates of `printedThetaHat d` sum to `Real.sqrt d` rather than `1`. -/
theorem sum_printedThetaHat (d : ℕ) : ∑ i : Fin d, printedThetaHat d i = Real.sqrt d := by
  simp only [printedThetaHat_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]
  exact Real.div_sqrt

/-- For every state-space dimension `d ≥ 2`, `printedThetaHat d` does not belong to the
probability simplex `Convex.probSimplex (Fin d)`. -/
theorem printedThetaHat_notMem_probSimplex {d : ℕ} (hd : 2 ≤ d) :
    printedThetaHat d ∉ Convex.probSimplex (Fin d) := by
  intro hmem
  have hsum := (Convex.mem_probSimplex_iff.mp hmem).2
  rw [sum_printedThetaHat] at hsum
  have hd1 : (1 : ℝ) < (d : ℝ) := lt_of_lt_of_le one_lt_two (by exact_mod_cast hd)
  exact (Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hd1)).ne' hsum

/-- Unconstrained linear forward Kolmogorov integral equation on `ℝ^d` (dropping the simplex
membership constraint `μ t ∈ Convex.probSimplex (Fin d)` on `[s, r)`). -/
def MeanFieldGame.SolvesUnconstrainedLinearKolmogorovOn {d : ℕ} {U : Type*} [MeasurableSpace U]
    (G : MeanFieldGame d U) (s r : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn μ (Icc s r) ∧
  ∀ t ∈ Icc s r, ∀ j : Fin d,
    μ t j = μ s j + ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j

/-- Definitional expansion of `MeanFieldGame.SolvesUnconstrainedLinearKolmogorovOn`. -/
theorem MeanFieldGame.solvesUnconstrainedLinearKolmogorovOn_def {d : ℕ} {U : Type*}
    [MeasurableSpace U] (G : MeanFieldGame d U) (s r : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesUnconstrainedLinearKolmogorovOn s r m ν μ =
      (ContinuousOn μ (Icc s r) ∧ ∀ t ∈ Icc s r, ∀ j : Fin d,
        μ t j = μ s j +
          ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesUnconstrainedLinearKolmogorovOn_iff {d : ℕ} {U : Type*}
    [MeasurableSpace U] {G : MeanFieldGame d U} {s r : ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesUnconstrainedLinearKolmogorovOn s r m ν μ ↔
      ContinuousOn μ (Icc s r) ∧ ∀ t ∈ Icc s r, ∀ j : Fin d,
        μ t j = μ s j +
          ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := Iff.rfl

/-- Coordinate-sum conservation `∑ j, μ t j = ∑ j, μ s j` along any unconstrained `ℝ^d` linear
Kolmogorov solution `μ` driven by a regular game's Kolmogorov generator `𝒬(τ, m τ, ν τ)`. -/
theorem MeanFieldGame.IsRegular.sum_eq_of_unconstrainedLinearKolmogorov {d : ℕ} {U : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ G.horizon) {m μ : ℝ → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsRelaxedStrategyOn s r ν) (hm : G.SolvesKolmogorovOn s r ν m)
    (hμ : G.SolvesUnconstrainedLinearKolmogorovOn s r m ν μ) :
    ∀ t ∈ Icc s r, ∑ j : Fin d, μ t j = ∑ j : Fin d, μ s j := by
  have hm' := MeanFieldGame.solvesKolmogorovOn_iff.mp hm
  rcases MeanFieldGame.solvesUnconstrainedLinearKolmogorovOn_iff.mp hμ with ⟨hμ_cont, hμ_eq⟩
  intro t ht
  have hii (j : Fin d) := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((integrableOn_linearKolmogorov_coord hG hs hsr hr hm'.1 hm'.2.1 hμ_cont hν j).mono_set
      (Icc_subset_Icc_right ht.2))
  calc ∑ j : Fin d, μ t j
    _ = ∑ j : Fin d, (μ s j +
          ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) :=
        Finset.sum_congr rfl fun j _ ↦ hμ_eq t ht j
    _ = (∑ j : Fin d, μ s j) +
          ∫ τ in s..t, ∑ j : Fin d, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j := by
        rw [Finset.sum_add_distrib, intervalIntegral.integral_finsetSum fun j _ ↦ hii j]
    _ = (∑ j : Fin d, μ s j) + ∫ _τ in s..t, (0 : ℝ) := by
        congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        have hτsr : τ ∈ Icc s r := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ)
        have hQ := hG.isMarkovGenerator_relaxedRateMatrix
          ⟨hs.trans hτsr.1, hτsr.2.trans hr⟩ (hm'.2.1 τ hτsr) (ν τ)
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hQ.row_sum, mul_zero, Finset.sum_const_zero]
    _ = ∑ j : Fin d, μ s j := by simp

/-- On `twoStateBenchmarkMFG` at `t₀ = 0` and `m₀ = Convex.simplexBarycenter (Fin 2)`, the
backward-attainable slice at `printedThetaHat 2 = (1/√2, 1/√2)` is empty. -/
theorem backwardAttainableSet_printedThetaHat_eq_empty_twoStateBenchmarkMFG :
    {φ₀ | (0, φ₀, Convex.simplexBarycenter (Fin 2), printedThetaHat 2, 0) ∈
      twoStateBenchmarkMFG.backwardAttainableSet} = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hmem ↦ printedThetaHat_notMem_probSimplex (by decide)
    ((MeanFieldGame.isViableSet_iff.mp
      isRegular_twoStateBenchmarkMFG.isViableSet_backwardAttainableSet).1 _ hmem).2.2

/-- On `twoStateBenchmarkMFG` at `t₀ = 0` and `m₀ = Convex.simplexBarycenter (Fin 2)`, the
maximal value multifunction is nonempty and therefore strictly differs from the empty
`printedThetaHat 2` backward-attainable slice. -/
theorem maxValueMultifunction_ne_printedThetaHat_slice_twoStateBenchmarkMFG :
    (twoStateBenchmarkMFG.maxValueMultifunction 0 (Convex.simplexBarycenter (Fin 2))).Nonempty ∧
    twoStateBenchmarkMFG.maxValueMultifunction 0 (Convex.simplexBarycenter (Fin 2)) ≠
      {φ₀ | (0, φ₀, Convex.simplexBarycenter (Fin 2), printedThetaHat 2, 0) ∈
        twoStateBenchmarkMFG.backwardAttainableSet} := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hne := isRegular_twoStateBenchmarkMFG.maxValueMultifunction_nonempty
    ⟨le_rfl, isRegular_twoStateBenchmarkMFG.horizon_nonneg⟩ Convex.simplexBarycenter_mem_probSimplex
  refine ⟨hne, fun heq ↦ ?_⟩
  rw [heq, backwardAttainableSet_printedThetaHat_eq_empty_twoStateBenchmarkMFG] at hne
  exact Set.not_nonempty_empty hne

/-- Even if `SolvesLinearKolmogorovOn` is relaxed to unconstrained `ℝ^2` linear Kolmogorov
solutions `SolvesUnconstrainedLinearKolmogorovOn` on `[0, T]`, no trajectory on
`twoStateBenchmarkMFG` starting from `μ 0 = printedThetaHat 2` can satisfy the terminal boundary
condition `μ T ∈ Convex.probSimplex (Fin 2)` because row-sum conservation forces
`∑ i, μ T i = √2 ≠ 1`. -/
theorem not_exists_unconstrained_printedThetaHat_twoStateBenchmarkMFG :
    ¬ ∃ (ν : ℝ → Fin 2 → ProbabilityMeasure (Icc (0 : ℝ) 1))
        (m μ : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsRelaxedStrategyOn 0 twoStateBenchmarkMFG.horizon ν ∧
        twoStateBenchmarkMFG.SolvesKolmogorovOn 0 twoStateBenchmarkMFG.horizon ν m ∧
        twoStateBenchmarkMFG.SolvesUnconstrainedLinearKolmogorovOn 0
          twoStateBenchmarkMFG.horizon m ν μ ∧
        μ 0 = printedThetaHat 2 ∧
        μ twoStateBenchmarkMFG.horizon ∈ Convex.probSimplex (Fin 2) := by
  rintro ⟨ν, m, μ, hν, hm, hμ, hμ0, hμT⟩
  have hT_nn := isRegular_twoStateBenchmarkMFG.horizon_nonneg
  have hcons := isRegular_twoStateBenchmarkMFG.sum_eq_of_unconstrainedLinearKolmogorov
    le_rfl hT_nn le_rfl hν hm hμ twoStateBenchmarkMFG.horizon ⟨hT_nn, le_rfl⟩
  rw [hμ0, sum_printedThetaHat, (Convex.mem_probSimplex_iff.mp hμT).2] at hcons
  exact (Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one one_lt_two)).ne hcons

/-- Intended-domain joint non-vacuity witness on the distribution-dependent regular game
`twoStateBenchmarkMFG`: at `t₀ = 0` and `m₀ = Convex.simplexBarycenter (Fin 2)`, the maximal value
multifunction is nonempty and equals the backward-attainable slice at
`ϑ = Convex.simplexBarycenter (Fin 2)`. -/
theorem maxValueMultifunction_eq_and_nonempty_twoStateBenchmarkMFG :
    twoStateBenchmarkMFG.maxValueMultifunction 0 (Convex.simplexBarycenter (Fin 2)) =
      {φ₀ | (0, φ₀, Convex.simplexBarycenter (Fin 2), Convex.simplexBarycenter (Fin 2), 0) ∈
        twoStateBenchmarkMFG.backwardAttainableSet} ∧
    (twoStateBenchmarkMFG.maxValueMultifunction 0 (Convex.simplexBarycenter (Fin 2))).Nonempty ∧
    {φ₀ | (0, φ₀, Convex.simplexBarycenter (Fin 2), Convex.simplexBarycenter (Fin 2), 0) ∈
      twoStateBenchmarkMFG.backwardAttainableSet}.Nonempty := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have ht₀ : (0 : ℝ) ∈ Icc 0 twoStateBenchmarkMFG.horizon :=
    ⟨le_rfl, isRegular_twoStateBenchmarkMFG.horizon_nonneg⟩
  have hm₀ : Convex.simplexBarycenter (Fin 2) ∈ Convex.probSimplex (Fin 2) :=
    Convex.simplexBarycenter_mem_probSimplex
  have heq := isRegular_twoStateBenchmarkMFG.maxValueMultifunction_eq_backwardAttainableSet ht₀ hm₀
  have hne := isRegular_twoStateBenchmarkMFG.maxValueMultifunction_nonempty ht₀ hm₀
  exact ⟨heq, hne, heq ▸ hne⟩

end ErrataAndWitnesses

end Papers.arxiv_2103_07493
