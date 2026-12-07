module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Control theory approach to
continuous-time finite state mean field games", arXiv:2103.07493 (v2),
https://arxiv.org/abs/2103.07493. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.DiracProba

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Continuous-Time Finite-State Mean Field Games: Carriers, Relaxation, and ODEs

Core game carrier, standing regularity conditions, relaxed feedback strategies, Hamiltonians,
forward Kolmogorov equations, backward Bellman equations, and equilibrium solution concepts for
continuous-time finite-state mean field games on `Fin d`.

## Main declarations

* `Papers.arxiv_2103_07493.MeanFieldGame`, `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_rateMatrix_bound`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_runningPayoff_bound`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_terminalPayoff_bound`.
* `Papers.arxiv_2103_07493.MeanFieldGame.hamiltonianPre`,
  `Papers.arxiv_2103_07493.MeanFieldGame.hamiltonianCoord`,
  `Papers.arxiv_2103_07493.MeanFieldGame.hamiltonian`,
  `Papers.arxiv_2103_07493.MeanFieldGame.terminalVec`,
  `Papers.arxiv_2103_07493.MeanFieldGame.policyRateMatrix`,
  `Papers.arxiv_2103_07493.MeanFieldGame.relaxedRateMatrix`,
  `Papers.arxiv_2103_07493.MeanFieldGame.relaxedRunningPayoff`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_isGreatest_hamiltonianPre`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_mem_argmax_hamiltonianCoord`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.continuous_hamiltonian`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_lipschitzWith_hamiltonian`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.exists_lipschitzOnWith_hamiltonian_measure`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMarkovGenerator_policyRateMatrix`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMarkovGenerator_relaxedRateMatrix`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.relaxed_hamiltonian_le_hamiltonianCoord`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hamiltonianCoord_eq_sSup_probabilityMeasure`.
* `Papers.arxiv_2103_07493.IsPureStrategyOn`, `Papers.arxiv_2103_07493.IsRelaxedStrategyOn`,
  `Papers.arxiv_2103_07493.isRelaxedStrategyOn_iff_measurable`,
  `Papers.arxiv_2103_07493.diracRelaxedStrategy`,
  `Papers.arxiv_2103_07493.IsPureStrategyOn.isRelaxedStrategyOn_diracRelaxedStrategy`.
* `Papers.arxiv_2103_07493.MeanFieldGame.SolvesLinearKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesUnrelaxedKolmogorovOn`,
  `Papers.arxiv_2103_07493.MeanFieldGame.SolvesBellmanOn`.
* `Papers.arxiv_2103_07493.MeanFieldGame.IsOptimalRelaxedControl`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsOptimalPureControl`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsMFGSolutionWith`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsMFGSolution`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsUnrelaxedMFGSolutionWith`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsUnrelaxedMFGSolution`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsUnrelaxedMFGSolution.isMFGSolution`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsValueMultifunction`,
  `Papers.arxiv_2103_07493.MeanFieldGame.maxValueMultifunction`,
  `Papers.arxiv_2103_07493.MeanFieldGame.isValueMultifunction_maxValueMultifunction`,
  `Papers.arxiv_2103_07493.MeanFieldGame.IsValueMultifunction.subset_maxValueMultifunction`.
* `Papers.arxiv_2103_07493.twoStateBenchmarkMFG`,
  `Papers.arxiv_2103_07493.isRegular_twoStateBenchmarkMFG`.

## Source correspondence

`averboukh_finite_mfg_b.tex`:
* Section `` (lines 38–80): `MeanFieldGame`, `MeanFieldGame.IsRegular`,
  `MeanFieldGame.policyRateMatrix`, `MeanFieldGame.hamiltonianCoord` (``),
  `MeanFieldGame.hamiltonian`, `IsPureStrategyOn`, `MeanFieldGame.SolvesUnrelaxedKolmogorovOn`
  (``, ``),
  `MeanFieldGame.SolvesBellmanOn` (``),
  `MeanFieldGame.IsOptimalPureControl` (``),
  `MeanFieldGame.IsUnrelaxedMFGSolutionWith`, `MeanFieldGame.IsUnrelaxedMFGSolution`.
* Section `` (lines 114–156): `IsRelaxedStrategyOn`,
  `isRelaxedStrategyOn_iff_measurable`, `MeanFieldGame.relaxedRateMatrix`,
  `MeanFieldGame.relaxedRunningPayoff`, `MeanFieldGame.terminalVec`,
  `MeanFieldGame.IsRegular.hamiltonianCoord_eq_sSup_probabilityMeasure` (line 133),
  `MeanFieldGame.SolvesKolmogorovOn` (``),
  `MeanFieldGame.SolvesLinearKolmogorovOn` (``, ``),
  `MeanFieldGame.IsOptimalRelaxedControl` (``),
  `MeanFieldGame.IsMFGSolutionWith` and `MeanFieldGame.IsMFGSolution`
  (``).
* Section `` (lines 306–311, ``):
  `MeanFieldGame.IsValueMultifunction`, `MeanFieldGame.maxValueMultifunction`.

## Formalization Notes

* In `` (line 74), the terminal boundary condition is printed as
  `\phi_i(T) = \sigma(i, T)`; in objective `` (line 45) and relaxed Bellman
  boundary condition `` (line 147), the second argument of `\sigma` is the
  terminal state distribution `m(T)` (`\phi_i(T) = \sigma(i, m(T))`). Both unrelaxed and relaxed
  MFG solution predicates use `\phi(T) = \sigma(m(T))`.
* In lines 133 and 151 (``), the summation upper limit is written `q` instead of
  the state-space dimension `d`, and `Q(t, m, u)` stands for `Q_{i, j}(t, m, u)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2103_07493

/-! ### 1. Core game carrier and standing regularity -/

/-- Data of a continuous-time finite-state mean field game on `Fin d` with control space `U`,
terminal time horizon `T`, controlled Kolmogorov transition rate matrix `Q(t, m, u)`, running
payoff `g(t, i, m, u)`, and terminal payoff `σ(i, m)`. -/
@[ext]
structure MeanFieldGame (d : ℕ) (U : Type*) where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Controlled transition rate (Kolmogorov) matrix `Q(t, m, u)` on `Fin d`. -/
  rateMatrix : ℝ → EuclideanSpace ℝ (Fin d) → U → Matrix (Fin d) (Fin d) ℝ
  /-- Instantaneous running payoff `g(t, i, m, u)`. -/
  runningPayoff : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → U → ℝ
  /-- Terminal payoff `σ(i, m)`. -/
  terminalPayoff : Fin d → EuclideanSpace ℝ (Fin d) → ℝ

section Regularity

variable {d : ℕ} {U : Type*} [MetricSpace U]

/-- Standing regularity assumptions `(C2)`–`(C3)` together with positive horizon `0 < T` and the
Kolmogorov Markov-generator property for `G.rateMatrix` on `[0, T] × Σ^d × U`. -/
def MeanFieldGame.IsRegular (G : MeanFieldGame d U) : Prop :=
  0 < G.horizon ∧
  (∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
    (G.rateMatrix t m u).IsMarkovGenerator) ∧
  (∀ i j : Fin d,
    Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      G.rateMatrix p.1.1 p.2.1 p.2.2 i j) ∧
  (∀ i : Fin d,
    Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      G.runningPayoff p.1.1 i p.2.1 p.2.2) ∧
  (∀ i : Fin d,
    Continuous fun m : ↥(Convex.probSimplex (Fin d)) ↦ G.terminalPayoff i m.1) ∧
  ∃ K : ℝ≥0,
    (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i j : Fin d,
      LipschitzOnWith K (fun m ↦ G.rateMatrix t m u i j) (Convex.probSimplex (Fin d))) ∧
    (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i : Fin d,
      LipschitzOnWith K (fun m ↦ G.runningPayoff t i m u) (Convex.probSimplex (Fin d)))

/-- Definitional expansion of `MeanFieldGame.IsRegular`. -/
theorem MeanFieldGame.isRegular_def (G : MeanFieldGame d U) :
    G.IsRegular =
      (0 < G.horizon ∧
      (∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
        (G.rateMatrix t m u).IsMarkovGenerator) ∧
      (∀ i j : Fin d,
        Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
          G.rateMatrix p.1.1 p.2.1 p.2.2 i j) ∧
      (∀ i : Fin d,
        Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
          G.runningPayoff p.1.1 i p.2.1 p.2.2) ∧
      (∀ i : Fin d,
        Continuous fun m : ↥(Convex.probSimplex (Fin d)) ↦ G.terminalPayoff i m.1) ∧
      ∃ K : ℝ≥0,
        (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i j : Fin d,
          LipschitzOnWith K (fun m ↦ G.rateMatrix t m u i j) (Convex.probSimplex (Fin d))) ∧
        (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i : Fin d,
          LipschitzOnWith K (fun m ↦ G.runningPayoff t i m u) (Convex.probSimplex (Fin d)))) := rfl

@[simp, grind =]
theorem MeanFieldGame.isRegular_iff {G : MeanFieldGame d U} :
    G.IsRegular ↔
      0 < G.horizon ∧
      (∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
        (G.rateMatrix t m u).IsMarkovGenerator) ∧
      (∀ i j : Fin d,
        Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
          G.rateMatrix p.1.1 p.2.1 p.2.2 i j) ∧
      (∀ i : Fin d,
        Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
          G.runningPayoff p.1.1 i p.2.1 p.2.2) ∧
      (∀ i : Fin d,
        Continuous fun m : ↥(Convex.probSimplex (Fin d)) ↦ G.terminalPayoff i m.1) ∧
      ∃ K : ℝ≥0,
        (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i j : Fin d,
          LipschitzOnWith K (fun m ↦ G.rateMatrix t m u i j) (Convex.probSimplex (Fin d))) ∧
        (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i : Fin d,
          LipschitzOnWith K (fun m ↦ G.runningPayoff t i m u) (Convex.probSimplex (Fin d))) :=
  Iff.rfl

/-- Positive terminal time horizon `0 < G.horizon` of a regular mean field game. -/
theorem MeanFieldGame.IsRegular.horizon_pos {G : MeanFieldGame d U} (hG : G.IsRegular) :
    0 < G.horizon := hG.1

/-- Nonnegative terminal time horizon `0 ≤ G.horizon` of a regular mean field game. -/
theorem MeanFieldGame.IsRegular.horizon_nonneg {G : MeanFieldGame d U} (hG : G.IsRegular) :
    0 ≤ G.horizon := hG.1.le

/-- Markov generator property of `G.rateMatrix t m u` on `[0, T] × Σ^d × U`. -/
theorem MeanFieldGame.IsRegular.isMarkovGenerator_rateMatrix {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (u : U) :
    (G.rateMatrix t m u).IsMarkovGenerator :=
  hG.2.1 t ht m hm u

/-- Joint continuity of `(t, m, u) ↦ G.rateMatrix t m u i j` on `[0, T] × Σ^d × U`. -/
theorem MeanFieldGame.IsRegular.continuous_rateMatrix {G : MeanFieldGame d U} (hG : G.IsRegular)
    (i j : Fin d) :
    Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      G.rateMatrix p.1.1 p.2.1 p.2.2 i j :=
  hG.2.2.1 i j

/-- Joint continuity of `(t, m, u) ↦ G.runningPayoff t i m u` on `[0, T] × Σ^d × U`. -/
theorem MeanFieldGame.IsRegular.continuous_runningPayoff {G : MeanFieldGame d U} (hG : G.IsRegular)
    (i : Fin d) :
    Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      G.runningPayoff p.1.1 i p.2.1 p.2.2 :=
  hG.2.2.2.1 i

/-- Continuity of `m ↦ G.terminalPayoff i m` on `Σ^d`. -/
theorem MeanFieldGame.IsRegular.continuous_terminalPayoff {G : MeanFieldGame d U}
    (hG : G.IsRegular) (i : Fin d) :
    Continuous fun m : ↥(Convex.probSimplex (Fin d)) ↦ G.terminalPayoff i m.1 :=
  hG.2.2.2.2.1 i

/-- Uniform Lipschitz regularity of `G.rateMatrix` and `G.runningPayoff` in `m ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.exists_lipschitz {G : MeanFieldGame d U} (hG : G.IsRegular) :
    ∃ K : ℝ≥0,
      (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i j : Fin d,
        LipschitzOnWith K (fun m ↦ G.rateMatrix t m u i j) (Convex.probSimplex (Fin d))) ∧
      (∀ t ∈ Icc 0 G.horizon, ∀ u : U, ∀ i : Fin d,
        LipschitzOnWith K (fun m ↦ G.runningPayoff t i m u) (Convex.probSimplex (Fin d))) :=
  hG.2.2.2.2.2

/-- Uniform bound on the terminal payoff `|G.terminalPayoff i m|` over `i : Fin d` and
`m ∈ Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.exists_terminalPayoff_bound {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ Convex.probSimplex (Fin d), ∀ i : Fin d,
      |G.terminalPayoff i m| ≤ C := by
  have : CompactSpace ↥(Convex.probSimplex (Fin d)) :=
    isCompact_iff_compactSpace.mp (Convex.isCompact_probSimplex (Fin d))
  have hcont : Continuous fun m : ↥(Convex.probSimplex (Fin d)) ↦
      ∑ i : Fin d, |G.terminalPayoff i m.1| :=
    continuous_finsetSum _ fun i _ ↦ (hG.continuous_terminalPayoff i).abs
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun m hm i ↦ ?_⟩
  have hle : |G.terminalPayoff i m| ≤ ∑ k : Fin d, |G.terminalPayoff k m| :=
    Finset.single_le_sum (f := fun k : Fin d ↦ |G.terminalPayoff k m|)
      (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbd := hC ⟨m, hm⟩ (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)] at hbd
  exact hle.trans (hbd.trans (le_max_left C 0))

variable [CompactSpace U]

/-- Uniform bound on `|G.rateMatrix t m u i j|` over `(t, m, u) ∈ [0, T] × Σ^d × U` and
`i, j : Fin d`. -/
theorem MeanFieldGame.IsRegular.exists_rateMatrix_bound {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.rateMatrix t m u i j| ≤ C := by
  have : CompactSpace ↥(Convex.probSimplex (Fin d)) :=
    isCompact_iff_compactSpace.mp (Convex.isCompact_probSimplex (Fin d))
  have hcont : Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      ∑ i : Fin d, ∑ j : Fin d, |G.rateMatrix p.1.1 p.2.1 p.2.2 i j| :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hG.continuous_rateMatrix i j).abs
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht m hm u i j ↦ ?_⟩
  have h1 : |G.rateMatrix t m u i j| ≤ ∑ l : Fin d, |G.rateMatrix t m u i l| :=
    Finset.single_le_sum (f := fun l : Fin d ↦ |G.rateMatrix t m u i l|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ l : Fin d, |G.rateMatrix t m u i l| ≤
      ∑ k : Fin d, ∑ l : Fin d, |G.rateMatrix t m u k l| :=
    Finset.single_le_sum (f := fun k : Fin d ↦ ∑ l : Fin d, |G.rateMatrix t m u k l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbd := hC (⟨t, ht⟩, ⟨m, hm⟩, u) (mem_univ _)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hbd
  exact (h1.trans h2).trans (hbd.trans (le_max_left C 0))

/-- Uniform bound on `|G.runningPayoff t i m u|` over `(t, m, u) ∈ [0, T] × Σ^d × U` and
`i : Fin d`. -/
theorem MeanFieldGame.IsRegular.exists_runningPayoff_bound {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d), ∀ u : U,
      ∀ i : Fin d, |G.runningPayoff t i m u| ≤ C := by
  have : CompactSpace ↥(Convex.probSimplex (Fin d)) :=
    isCompact_iff_compactSpace.mp (Convex.isCompact_probSimplex (Fin d))
  have hcont : Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U ↦
      ∑ i : Fin d, |G.runningPayoff p.1.1 i p.2.1 p.2.2| :=
    continuous_finsetSum _ fun i _ ↦ (hG.continuous_runningPayoff i).abs
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht m hm u i ↦ ?_⟩
  have hle : |G.runningPayoff t i m u| ≤ ∑ k : Fin d, |G.runningPayoff t k m u| :=
    Finset.single_le_sum (f := fun k : Fin d ↦ |G.runningPayoff t k m u|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hbd := hC (⟨t, ht⟩, ⟨m, hm⟩, u) (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hbd
  exact hle.trans (hbd.trans (le_max_left C 0))

end Regularity

/-! ### 2. Unrelaxed and relaxed operators, Hamiltonian, and regularity -/

section Operators

variable {d : ℕ} {U : Type*}

/-- Pre-Hamiltonian `∑ j, Q_{i, j}(t, m, u) φ_j + g(t, i, m, u)` at state `i` and control `u`. -/
def MeanFieldGame.hamiltonianPre (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (u : U) : ℝ :=
  ∑ j : Fin d, G.rateMatrix t m u i j * φ j + G.runningPayoff t i m u

/-- Definitional expansion of `MeanFieldGame.hamiltonianPre`. -/
theorem MeanFieldGame.hamiltonianPre_def (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (u : U) :
    G.hamiltonianPre t m φ i u =
      ∑ j : Fin d, G.rateMatrix t m u i j * φ j + G.runningPayoff t i m u := rfl

/-- Coordinate Hamiltonian `H_i(t, m, φ) = sup_{u ∈ U} (∑ j, Q_{i, j}(t, m, u) φ_j + g(t, i, m, u))`
at state `i`. -/
def MeanFieldGame.hamiltonianCoord (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  sSup (G.hamiltonianPre t m φ i '' Set.univ)

/-- Definitional expansion of `MeanFieldGame.hamiltonianCoord`. -/
theorem MeanFieldGame.hamiltonianCoord_def (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    G.hamiltonianCoord t m φ i = sSup (G.hamiltonianPre t m φ i '' Set.univ) := rfl

/-- Vector Hamiltonian `H(t, m, φ) = (H_1(t, m, φ), …, H_d(t, m, φ))` in `EuclideanSpace ℝ (Fin d)`.
-/
def MeanFieldGame.hamiltonian (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (G.hamiltonianCoord t m φ)

/-- Definitional expansion of `MeanFieldGame.hamiltonian`. -/
theorem MeanFieldGame.hamiltonian_def (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) :
    G.hamiltonian t m φ = WithLp.toLp 2 (G.hamiltonianCoord t m φ) := rfl

@[simp, grind =]
theorem MeanFieldGame.hamiltonian_apply (G : MeanFieldGame d U) (t : ℝ)
    (m φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    G.hamiltonian t m φ i = G.hamiltonianCoord t m φ i := rfl

/-- Terminal payoff vector `σ(m) = (σ(1, m), …, σ(d, m))` in `EuclideanSpace ℝ (Fin d)`. -/
def MeanFieldGame.terminalVec (G : MeanFieldGame d U)
    (m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ G.terminalPayoff i m)

/-- Definitional expansion of `MeanFieldGame.terminalVec`. -/
theorem MeanFieldGame.terminalVec_def (G : MeanFieldGame d U)
    (m : EuclideanSpace ℝ (Fin d)) :
    G.terminalVec m = WithLp.toLp 2 (fun i ↦ G.terminalPayoff i m) := rfl

@[simp, grind =]
theorem MeanFieldGame.terminalVec_apply (G : MeanFieldGame d U)
    (m : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    G.terminalVec m i = G.terminalPayoff i m := rfl

/-- Unrelaxed policy transition rate matrix `𝒬(t, m, u)_{i, j} = Q_{i, j}(t, m, u_i)` for a state
control tuple `u : Fin d → U`. -/
def MeanFieldGame.policyRateMatrix (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (u : Fin d → U) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ G.rateMatrix t m (u i) i j

/-- Definitional expansion of `MeanFieldGame.policyRateMatrix`. -/
theorem MeanFieldGame.policyRateMatrix_def (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (u : Fin d → U) :
    G.policyRateMatrix t m u = Matrix.of fun i j ↦ G.rateMatrix t m (u i) i j := rfl

@[simp, grind =]
theorem MeanFieldGame.policyRateMatrix_apply (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (u : Fin d → U) (i j : Fin d) :
    G.policyRateMatrix t m u i j = G.rateMatrix t m (u i) i j := rfl

/-- Relaxed transition rate matrix `𝒬(t, m, ν)_{i, j} = ∫_U Q_{i, j}(t, m, u) dν_i(u)` for a
tuple of Borel probability measures `ν : Fin d → ProbabilityMeasure U`. -/
def MeanFieldGame.relaxedRateMatrix [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ u, G.rateMatrix t m u i j ∂(ν i : Measure U)

/-- Definitional expansion of `MeanFieldGame.relaxedRateMatrix`. -/
theorem MeanFieldGame.relaxedRateMatrix_def [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedRateMatrix t m ν =
      Matrix.of fun i j ↦ ∫ u, G.rateMatrix t m u i j ∂(ν i : Measure U) := rfl

@[simp, grind =]
theorem MeanFieldGame.relaxedRateMatrix_apply [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) (i j : Fin d) :
    G.relaxedRateMatrix t m ν i j = ∫ u, G.rateMatrix t m u i j ∂(ν i : Measure U) := rfl

/-- Relaxed running payoff vector `g(t, m, ν)_i = ∫_U g(t, i, m, u) dν_i(u)` in
`EuclideanSpace ℝ (Fin d)`. -/
def MeanFieldGame.relaxedRunningPayoff [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∫ u, G.runningPayoff t i m u ∂(ν i : Measure U))

/-- Definitional expansion of `MeanFieldGame.relaxedRunningPayoff`. -/
theorem MeanFieldGame.relaxedRunningPayoff_def [MeasurableSpace U] (G : MeanFieldGame d U) (t : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedRunningPayoff t m ν =
      WithLp.toLp 2 (fun i ↦ ∫ u, G.runningPayoff t i m u ∂(ν i : Measure U)) := rfl

@[simp, grind =]
theorem MeanFieldGame.relaxedRunningPayoff_apply [MeasurableSpace U] (G : MeanFieldGame d U)
    (t : ℝ) (m : EuclideanSpace ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    G.relaxedRunningPayoff t m ν i = ∫ u, G.runningPayoff t i m u ∂(ν i : Measure U) := rfl

end Operators

section HamiltonianAndGeneratorRegularity

private lemma continuous_sSup_univ_of_continuous {α γ : Type*} [TopologicalSpace α]
    [TopologicalSpace γ] [CompactSpace γ] {F : α × γ → ℝ} (hF : Continuous F) :
    Continuous fun x ↦ sSup ((fun y ↦ F (x, y)) '' Set.univ) := by
  rcases isEmpty_or_nonempty γ with hγ | hγ
  · simp only [Set.eq_empty_of_isEmpty (Set.univ : Set γ), Set.image_empty, Real.sSup_empty]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hbdd : ∀ x : α, BddAbove ((fun y ↦ F (x, y)) '' Set.univ) := fun x ↦
      (isCompact_univ.image (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
    let W₀ : Set (α × γ) := {q | |F q - F (x₀, q.2)| < ε / 2}
    have hW_open : IsOpen W₀ :=
      isOpen_lt (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
    have h_sub : ({x₀} : Set α) ×ˢ (Set.univ : Set γ) ⊆ W₀ := by
      rintro ⟨x, y⟩ ⟨hx, -⟩
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst hx'
      change |F (x, y) - F (x, y)| < ε / 2
      simpa only [sub_self, abs_zero] using hε2
    obtain ⟨V, _, hV_open, _, hx₀V, hU_univ, hVU⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hW_open h_sub
    filter_upwards [hV_open.mem_nhds (hx₀V (mem_singleton x₀))] with x hx
    rw [Real.dist_eq, abs_lt]
    have h1 : sSup ((fun y ↦ F (x, y)) '' Set.univ) ≤
        sSup ((fun y ↦ F (x₀, y)) '' Set.univ) + ε / 2 := by
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨y, -, rfl⟩
      have hy : |F (x, y) - F (x₀, y)| < ε / 2 := hVU ⟨hx, hU_univ (mem_univ y)⟩
      have hle := le_csSup (hbdd x₀) (mem_image_of_mem _ (mem_univ y))
      linarith [(abs_lt.mp hy).2]
    have h2 : sSup ((fun y ↦ F (x₀, y)) '' Set.univ) ≤
        sSup ((fun y ↦ F (x, y)) '' Set.univ) + ε / 2 := by
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨y, -, rfl⟩
      have hy : |F (x, y) - F (x₀, y)| < ε / 2 := hVU ⟨hx, hU_univ (mem_univ y)⟩
      have hle := le_csSup (hbdd x) (mem_image_of_mem _ (mem_univ y))
      linarith [(abs_lt.mp hy).1]
    exact ⟨by linarith, by linarith⟩

variable {d : ℕ} {U : Type*} [MetricSpace U]

/-- Continuity of `m ↦ G.terminalVec m` on `Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.continuousOn_terminalVec {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    ContinuousOn G.terminalVec (Convex.probSimplex (Fin d)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hG.continuous_terminalPayoff i)

/-- Continuity of `u ↦ G.hamiltonianPre t m φ i u` on `U` for `(t, m) ∈ [0, T] × Σ^d`. -/
theorem MeanFieldGame.IsRegular.continuous_hamiltonianPre {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Continuous (G.hamiltonianPre t m φ i) := by
  let hmap : U → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
    fun u ↦ (⟨t, ht⟩, ⟨m, hm⟩, u)
  have hmap_cont : Continuous hmap :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  refine (continuous_finsetSum _ fun j _ ↦
    ((hG.continuous_rateMatrix i j).comp hmap_cont).mul continuous_const).add
      ((hG.continuous_runningPayoff i).comp hmap_cont)

/-- For every state control tuple `u : Fin d → U`, `G.policyRateMatrix t m u` is a Markov generator
whenever `t ∈ [0, T]` and `m ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.isMarkovGenerator_policyRateMatrix {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (u : Fin d → U) :
    (G.policyRateMatrix t m u).IsMarkovGenerator :=
  ⟨Matrix.isMetzler_iff.mpr fun i _ hij ↦
    (hG.isMarkovGenerator_rateMatrix ht hm (u i)).offDiag hij,
    fun i ↦ (hG.isMarkovGenerator_rateMatrix ht hm (u i)).row_sum i⟩

section CompactControl

variable [CompactSpace U]

/-- Pointwise upper bound `G.hamiltonianPre t m φ i u ≤ G.hamiltonianCoord t m φ i` for `(t, m) ∈
[0, T] × Σ^d` and `u : U`. -/
theorem MeanFieldGame.IsRegular.hamiltonianPre_le_hamiltonianCoord {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (u : U) :
    G.hamiltonianPre t m φ i u ≤ G.hamiltonianCoord t m φ i :=
  le_csSup (isCompact_univ.image (hG.continuous_hamiltonianPre ht hm φ i)).bddAbove
    (mem_image_of_mem _ (mem_univ u))

/-- Existence of a maximizer attaining `IsGreatest` of `G.hamiltonianPre t m φ i` over `U`. -/
theorem MeanFieldGame.IsRegular.exists_isGreatest_hamiltonianPre [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ u : U, IsGreatest (G.hamiltonianPre t m φ i '' Set.univ) (G.hamiltonianPre t m φ i u) := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hG.continuous_hamiltonianPre ht hm φ i).continuousOn
  exact ⟨u, mem_image_of_mem _ (mem_univ u), by
    rintro _ ⟨v, hv, rfl⟩; exact hu hv⟩

/-- Existence of an optimal control `u ∈ U` attaining `G.hamiltonianCoord t m φ i`. -/
theorem MeanFieldGame.IsRegular.exists_mem_argmax_hamiltonianCoord [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ u : U, G.hamiltonianPre t m φ i u = G.hamiltonianCoord t m φ i := by
  obtain ⟨u, hu⟩ := hG.exists_isGreatest_hamiltonianPre ht hm φ i
  exact ⟨u, hu.csSup_eq.symm⟩

/-- Joint continuity of `(t, m, φ) ↦ G.hamiltonian t m φ` on
`[0, T] × Convex.probSimplex (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem MeanFieldGame.IsRegular.continuous_hamiltonian {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    Continuous fun p : Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      G.hamiltonian p.1.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine continuous_sSup_univ_of_continuous (F := fun q :
      (Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × EuclideanSpace ℝ (Fin d)) × U ↦
      G.hamiltonianPre q.1.1.1 q.1.2.1.1 q.1.2.2 i q.2) ?_
  have hrm : Continuous fun q :
      (Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × EuclideanSpace ℝ (Fin d)) × U ↦
      (q.1.1, q.1.2.1, q.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)
  refine (continuous_finsetSum _ fun j _ ↦
    ((hG.continuous_rateMatrix i j).comp hrm).mul
      ((EuclideanSpace.proj j).continuous.comp
        ((continuous_snd.comp continuous_snd).comp continuous_fst))).add
    ((hG.continuous_runningPayoff i).comp hrm)

private lemma coord_sSup_sub_le {U : Type*} {f₁ f₂ : U → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd₁ : BddAbove (f₁ '' Set.univ)) (hbdd₂ : BddAbove (f₂ '' Set.univ))
    (hdiff : ∀ u : U, |f₁ u - f₂ u| ≤ C) :
    |sSup (f₁ '' Set.univ) - sSup (f₂ '' Set.univ)| ≤ C := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Set.eq_empty_of_isEmpty (Set.univ : Set U), hC]
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle : sSup (f₁ '' Set.univ) ≤ sSup (f₂ '' Set.univ) + C := by
        refine csSup_le (Set.univ_nonempty.image _) ?_
        rintro _ ⟨u, -, rfl⟩
        linarith [(abs_sub_le_iff.mp (hdiff u)).1, le_csSup hbdd₂ (mem_image_of_mem _ (mem_univ u))]
      linarith
    · have hle : sSup (f₂ '' Set.univ) ≤ sSup (f₁ '' Set.univ) + C := by
        refine csSup_le (Set.univ_nonempty.image _) ?_
        rintro _ ⟨u, -, rfl⟩
        linarith [(abs_sub_le_iff.mp (hdiff u)).2, le_csSup hbdd₁ (mem_image_of_mem _ (mem_univ u))]
      linarith

private lemma euclidean_norm_le_of_coord_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin d, |v i| ≤ B) :
    ‖v‖ ≤ (d : ℝ) * B := by
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Nat.cast_nonneg d) hB) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖v i‖ ^ 2
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (d : ℝ) * B ^ 2 := by simp
    _ ≤ ((d : ℝ) * B) ^ 2 := by
        have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          have h1 : d ≤ d ^ 2 := by simpa only [sq] using Nat.le_mul_self d
          exact_mod_cast h1
        nlinarith [sq_nonneg B]

/-- Uniform global Lipschitz continuity of `φ ↦ G.hamiltonian t m φ` across all
`t ∈ [0, T]` and `m ∈ Convex.probSimplex (Fin d)`. -/
theorem MeanFieldGame.IsRegular.exists_lipschitzWith_hamiltonian {G : MeanFieldGame d U}
    (hG : G.IsRegular) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 G.horizon, ∀ m ∈ Convex.probSimplex (Fin d),
      LipschitzWith L (G.hamiltonian t m) := by
  obtain ⟨C, hC0, hC⟩ := hG.exists_rateMatrix_bound
  let L : ℝ≥0 := ⟨(d : ℝ) * ((d : ℝ) * C), by positivity⟩
  refine ⟨L, fun t ht m hm ↦ LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖G.hamiltonian t m φ₁ - G.hamiltonian t m φ₂‖ ≤
    ((d : ℝ) * ((d : ℝ) * C)) * ‖φ₁ - φ₂‖
  rw [mul_assoc]
  refine euclidean_norm_le_of_coord_le (by positivity) fun i ↦ ?_
  rw [PiLp.sub_apply, MeanFieldGame.hamiltonian_apply, MeanFieldGame.hamiltonian_apply]
  refine coord_sSup_sub_le (by positivity)
    (isCompact_univ.image (hG.continuous_hamiltonianPre ht hm φ₁ i)).bddAbove
    (isCompact_univ.image (hG.continuous_hamiltonianPre ht hm φ₂ i)).bddAbove fun u ↦ ?_
  rw [MeanFieldGame.hamiltonianPre_def, MeanFieldGame.hamiltonianPre_def,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d, (G.rateMatrix t m u i j * φ₁ j - G.rateMatrix t m u i j * φ₂ j)|
    _ ≤ ∑ j : Fin d, |G.rateMatrix t m u i j * (φ₁ j - φ₂ j)| := by
        simpa only [mul_sub] using Finset.abs_sum_le_sum_abs
          (fun j : Fin d ↦ G.rateMatrix t m u i j * (φ₁ j - φ₂ j)) Finset.univ
    _ ≤ ∑ _j : Fin d, C * ‖φ₁ - φ₂‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        have hj : |φ₁ j - φ₂ j| ≤ ‖φ₁ - φ₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (φ₁ - φ₂) j
        exact mul_le_mul (hC t ht m hm u i j) hj (abs_nonneg _) hC0
    _ = (d : ℝ) * C * ‖φ₁ - φ₂‖ := by simp [mul_assoc]

/-- Uniform Lipschitz continuity of `m ↦ G.hamiltonian t m φ` on `Convex.probSimplex (Fin d)`
for all `t ∈ [0, T]` and bounded costates `‖φ‖ ≤ R`. -/
theorem MeanFieldGame.IsRegular.exists_lipschitzOnWith_hamiltonian_measure {G : MeanFieldGame d U}
    (hG : G.IsRegular) (R : ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 G.horizon, ∀ φ : EuclideanSpace ℝ (Fin d), ‖φ‖ ≤ R →
      LipschitzOnWith L (fun m ↦ G.hamiltonian t m φ) (Convex.probSimplex (Fin d)) := by
  obtain ⟨K, hKQ, hKg⟩ := hG.exists_lipschitz
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  let B : ℝ := (d : ℝ) * (K : ℝ) * R' + (K : ℝ)
  let L : ℝ≥0 := ⟨(d : ℝ) * B, by positivity⟩
  refine ⟨L, fun t ht φ hφ ↦ LipschitzOnWith.of_dist_le_mul fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  have hφR' : ‖φ‖ ≤ R' := hφ.trans (le_max_left R 0)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖G.hamiltonian t m₁ φ - G.hamiltonian t m₂ φ‖ ≤ ((d : ℝ) * B) * ‖m₁ - m₂‖
  rw [mul_assoc]
  refine euclidean_norm_le_of_coord_le (by positivity) fun i ↦ ?_
  rw [PiLp.sub_apply, MeanFieldGame.hamiltonian_apply, MeanFieldGame.hamiltonian_apply]
  refine coord_sSup_sub_le (by positivity)
    (isCompact_univ.image (hG.continuous_hamiltonianPre ht hm₁ φ i)).bddAbove
    (isCompact_univ.image (hG.continuous_hamiltonianPre ht hm₂ φ i)).bddAbove fun u ↦ ?_
  have hsplit : G.hamiltonianPre t m₁ φ i u - G.hamiltonianPre t m₂ φ i u =
      (∑ j : Fin d, (G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j) +
        (G.runningPayoff t i m₁ u - G.runningPayoff t i m₂ u) := by
    simp only [MeanFieldGame.hamiltonianPre_def, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : |∑ j : Fin d, (G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j| ≤
      (d : ℝ) * (K : ℝ) * R' * ‖m₁ - m₂‖ := by
    calc |∑ j : Fin d, (G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j|
      _ ≤ ∑ j : Fin d, |(G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ((K : ℝ) * ‖m₁ - m₂‖) * R' := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          have hlip := (hKQ t ht u i j).dist_le_mul m₁ hm₁ m₂ hm₂
          rw [Real.dist_eq, dist_eq_norm] at hlip
          have hj0 : |φ j| ≤ ‖φ‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le φ j
          exact mul_le_mul hlip (hj0.trans hφR') (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * (K : ℝ) * R' * ‖m₁ - m₂‖ := by simp [mul_assoc, mul_comm, mul_left_comm]
  have h2 : |G.runningPayoff t i m₁ u - G.runningPayoff t i m₂ u| ≤ (K : ℝ) * ‖m₁ - m₂‖ := by
    simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using
      (hKg t ht u i).dist_le_mul m₁ hm₁ m₂ hm₂
  calc |(∑ j, (G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j) +
        (G.runningPayoff t i m₁ u - G.runningPayoff t i m₂ u)|
    _ ≤ |∑ j, (G.rateMatrix t m₁ u i j - G.rateMatrix t m₂ u i j) * φ j| +
          |G.runningPayoff t i m₁ u - G.runningPayoff t i m₂ u| := abs_add_le _ _
    _ ≤ (d : ℝ) * (K : ℝ) * R' * ‖m₁ - m₂‖ + (K : ℝ) * ‖m₁ - m₂‖ := add_le_add h1 h2
    _ = B * ‖m₁ - m₂‖ := by ring

section RelaxedOperators

variable [MeasurableSpace U] [BorelSpace U]

private lemma integrable_of_continuous_prob {f : U → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure U) : Integrable f (μ : Measure U) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- For every tuple of Borel probability measures `ν : Fin d → ProbabilityMeasure U`,
`G.relaxedRateMatrix t m ν` is a Markov generator whenever `t ∈ [0, T]` and `m ∈ Σ^d`. -/
theorem MeanFieldGame.IsRegular.isMarkovGenerator_relaxedRateMatrix {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    (G.relaxedRateMatrix t m ν).IsMarkovGenerator := by
  let hmap : U → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
    fun u ↦ (⟨t, ht⟩, ⟨m, hm⟩, u)
  have hmap_cont : Continuous hmap :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hcont_u (i j : Fin d) : Continuous (fun u : U ↦ G.rateMatrix t m u i j) :=
    (hG.continuous_rateMatrix i j).comp hmap_cont
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [MeanFieldGame.relaxedRateMatrix_apply]
    exact integral_nonneg fun u ↦ (hG.isMarkovGenerator_rateMatrix ht hm u).offDiag hij
  · simp only [MeanFieldGame.relaxedRateMatrix_apply]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_of_continuous_prob (hcont_u i j) _]
    simp [(hG.isMarkovGenerator_rateMatrix ht hm _).row_sum i]

/-- Integral representation of the relaxed pre-Hamiltonian at state `i`. -/
theorem MeanFieldGame.IsRegular.relaxed_hamiltonian_eq_integral {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (φ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * φ j + G.relaxedRunningPayoff t m ν i =
      ∫ u, G.hamiltonianPre t m φ i u ∂(ν i : Measure U) := by
  let hmap : U → Icc (0 : ℝ) G.horizon × ↥(Convex.probSimplex (Fin d)) × U :=
    fun u ↦ (⟨t, ht⟩, ⟨m, hm⟩, u)
  have hmap_cont : Continuous hmap :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hcont_Q (j : Fin d) : Continuous (fun u : U ↦ G.rateMatrix t m u i j) :=
    (hG.continuous_rateMatrix i j).comp hmap_cont
  have hcont_g : Continuous (fun u : U ↦ G.runningPayoff t i m u) :=
    (hG.continuous_runningPayoff i).comp hmap_cont
  simp only [MeanFieldGame.relaxedRateMatrix_apply, MeanFieldGame.relaxedRunningPayoff_apply,
    ← integral_mul_const]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
      (integrable_of_continuous_prob (hcont_Q j) (ν i)).mul_const (φ j),
    ← integral_add (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_of_continuous_prob (hcont_Q j) (ν i)).mul_const (φ j))
      (integrable_of_continuous_prob hcont_g (ν i))]
  rfl

/-- Upper bound `∑ j, 𝒬_{i, j}(t, m, ν) φ_j + g_i(t, m, ν) ≤ H_i(t, m, φ)` for any relaxed control
tuple `ν : Fin d → ProbabilityMeasure U`. -/
theorem MeanFieldGame.IsRegular.relaxed_hamiltonian_le_hamiltonianCoord {G : MeanFieldGame d U}
    (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ Convex.probSimplex (Fin d)) (φ : EuclideanSpace ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) (i : Fin d) :
    ∑ j : Fin d, G.relaxedRateMatrix t m ν i j * φ j + G.relaxedRunningPayoff t m ν i ≤
      G.hamiltonianCoord t m φ i := by
  rw [hG.relaxed_hamiltonian_eq_integral ht hm φ ν i]
  have hle := integral_mono (integrable_of_continuous_prob (hG.continuous_hamiltonianPre ht hm φ i)
    (ν i)) (integrable_const (G.hamiltonianCoord t m φ i))
    (fun u ↦ hG.hamiltonianPre_le_hamiltonianCoord ht hm φ i u)
  simpa only [integral_const, probReal_univ, one_smul] using hle

/-- Variational representation of `H_i(t, m, φ)` as the supremum over Borel probability measures
`μ : ProbabilityMeasure U`. -/
theorem MeanFieldGame.IsRegular.hamiltonianCoord_eq_sSup_probabilityMeasure [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    G.hamiltonianCoord t m φ i =
      sSup ((fun μ : ProbabilityMeasure U ↦
        ∑ j : Fin d, (∫ u, G.rateMatrix t m u i j ∂(μ : Measure U)) * φ j +
          ∫ u, G.runningPayoff t i m u ∂(μ : Measure U)) '' Set.univ) := by
  obtain ⟨u₀, hu₀⟩ := hG.exists_mem_argmax_hamiltonianCoord ht hm φ i
  let F : ProbabilityMeasure U → ℝ := fun μ ↦
    ∑ j : Fin d, (∫ u, G.rateMatrix t m u i j ∂(μ : Measure U)) * φ j +
      ∫ u, G.runningPayoff t i m u ∂(μ : Measure U)
  have hF_le : ∀ μ : ProbabilityMeasure U, F μ ≤ G.hamiltonianCoord t m φ i := fun μ ↦
    hG.relaxed_hamiltonian_le_hamiltonianCoord ht hm φ (fun _ ↦ μ) i
  have hF_u₀ : F (MeasureTheory.diracProba u₀) = G.hamiltonianCoord t m φ i := by
    have heq := hG.relaxed_hamiltonian_eq_integral ht hm φ (fun _ ↦ MeasureTheory.diracProba u₀) i
    change F (MeasureTheory.diracProba u₀) = _ at heq
    rw [heq]
    change ∫ u, G.hamiltonianPre t m φ i u ∂Measure.dirac u₀ = G.hamiltonianCoord t m φ i
    rw [integral_dirac' _ u₀ (hG.continuous_hamiltonianPre ht hm φ i).stronglyMeasurable, hu₀]
  refine le_antisymm ?_ ?_
  · rw [← hF_u₀]
    exact le_csSup ⟨G.hamiltonianCoord t m φ i, by rintro _ ⟨μ, -, rfl⟩; exact hF_le μ⟩
      (mem_image_of_mem F (mem_univ (MeasureTheory.diracProba u₀)))
  · refine csSup_le ⟨F (MeasureTheory.diracProba u₀),
      mem_image_of_mem F (mem_univ (MeasureTheory.diracProba u₀))⟩ ?_
    rintro _ ⟨μ, -, rfl⟩
    exact hF_le μ

/-- Existence of a Borel probability measure attaining `H_i(t, m, φ)`. -/
theorem MeanFieldGame.IsRegular.exists_isGreatest_probabilityMeasure_hamiltonianCoord [Nonempty U]
    {G : MeanFieldGame d U} (hG : G.IsRegular) {t : ℝ} (ht : t ∈ Icc 0 G.horizon)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ Convex.probSimplex (Fin d))
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ μ : ProbabilityMeasure U,
      IsGreatest ((fun ν : ProbabilityMeasure U ↦
        ∑ j : Fin d, (∫ u, G.rateMatrix t m u i j ∂(ν : Measure U)) * φ j +
          ∫ u, G.runningPayoff t i m u ∂(ν : Measure U)) '' Set.univ)
        (G.hamiltonianCoord t m φ i) ∧
      ∑ j : Fin d, (∫ u, G.rateMatrix t m u i j ∂(μ : Measure U)) * φ j +
        ∫ u, G.runningPayoff t i m u ∂(μ : Measure U) = G.hamiltonianCoord t m φ i := by
  obtain ⟨u₀, hu₀⟩ := hG.exists_mem_argmax_hamiltonianCoord ht hm φ i
  refine ⟨MeasureTheory.diracProba u₀, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨MeasureTheory.diracProba u₀, mem_univ _, ?_⟩
    have heq := hG.relaxed_hamiltonian_eq_integral ht hm φ (fun _ ↦ MeasureTheory.diracProba u₀) i
    simpa only [MeanFieldGame.relaxedRateMatrix_apply, MeanFieldGame.relaxedRunningPayoff_apply,
      show (MeasureTheory.diracProba u₀ : Measure U) = Measure.dirac u₀ from rfl,
      integral_dirac' _ u₀ (hG.continuous_hamiltonianPre ht hm φ i).stronglyMeasurable,
      hu₀] using heq
  · rintro _ ⟨ν, -, rfl⟩
    exact hG.relaxed_hamiltonian_le_hamiltonianCoord ht hm φ (fun _ ↦ ν) i
  · have heq := hG.relaxed_hamiltonian_eq_integral ht hm φ (fun _ ↦ MeasureTheory.diracProba u₀) i
    simpa only [MeanFieldGame.relaxedRateMatrix_apply, MeanFieldGame.relaxedRunningPayoff_apply,
      show (MeasureTheory.diracProba u₀ : Measure U) = Measure.dirac u₀ from rfl,
      integral_dirac' _ u₀ (hG.continuous_hamiltonianPre ht hm φ i).stronglyMeasurable,
      hu₀] using heq

end RelaxedOperators

end CompactControl

end HamiltonianAndGeneratorRegularity

/-! ### 3. Pure and relaxed feedback strategies -/

section Strategies

/-- A state-feedback control `u : ℝ → Fin d → U` is a **pure feedback strategy** on `[s, r]` if
each coordinate trajectory `t ↦ u t i` is measurable on `Icc s r`. -/
def IsPureStrategyOn {d : ℕ} {U : Type*} [MeasurableSpace U] (s r : ℝ)
    (u : ℝ → Fin d → U) : Prop :=
  ∀ i : Fin d, Measurable fun t : Icc s r ↦ u t.1 i

/-- Definitional expansion of `IsPureStrategyOn`. -/
theorem isPureStrategyOn_def {d : ℕ} {U : Type*} [MeasurableSpace U] (s r : ℝ)
    (u : ℝ → Fin d → U) :
    IsPureStrategyOn s r u = ∀ i : Fin d, Measurable fun t : Icc s r ↦ u t.1 i := rfl

@[simp, grind =]
theorem isPureStrategyOn_iff {d : ℕ} {U : Type*} [MeasurableSpace U] {s r : ℝ}
    {u : ℝ → Fin d → U} :
    IsPureStrategyOn s r u ↔ ∀ i : Fin d, Measurable fun t : Icc s r ↦ u t.1 i := Iff.rfl

/-- A probability-measure-valued control `ν : ℝ → Fin d → ProbabilityMeasure U` is a **relaxed
feedback strategy** on `[s, r]` if `t ↦ ∫_U ζ(u) dν_i(t)(u)` is measurable on `Icc s r` for every
state `i : Fin d` and continuous test function `ζ : C(U, ℝ)`. -/
def IsRelaxedStrategyOn {d : ℕ} {U : Type*} [TopologicalSpace U] [MeasurableSpace U] (s r : ℝ)
    (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable fun t : Icc s r ↦ ∫ u, ζ u ∂(ν t.1 i : Measure U)

/-- Definitional expansion of `IsRelaxedStrategyOn`. -/
theorem isRelaxedStrategyOn_def {d : ℕ} {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    (s r : ℝ) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    IsRelaxedStrategyOn s r ν =
      ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable fun t : Icc s r ↦ ∫ u, ζ u ∂(ν t.1 i : Measure U) :=
  rfl

@[simp, grind =]
theorem isRelaxedStrategyOn_iff {d : ℕ} {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    {s r : ℝ} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    IsRelaxedStrategyOn s r ν ↔
      ∀ i : Fin d, ∀ ζ : C(U, ℝ), Measurable fun t : Icc s r ↦ ∫ u, ζ u ∂(ν t.1 i : Measure U) :=
  Iff.rfl

/-- Restriction of a relaxed feedback strategy to a subinterval `[s', r'] ⊆ [s, r]`. -/
theorem IsRelaxedStrategyOn.mono {d : ℕ} {U : Type*} [TopologicalSpace U] [MeasurableSpace U]
    {s r s' r' : ℝ} {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsRelaxedStrategyOn s r ν)
    (hs : s ≤ s') (hr : r' ≤ r) :
    IsRelaxedStrategyOn s' r' ν := fun i ζ ↦ by
  have hincl : Continuous fun t : Icc s' r' ↦
      (⟨t.1, ⟨hs.trans t.2.1, t.2.2.trans hr⟩⟩ : Icc s r) :=
    continuous_subtype_val.subtype_mk _
  exact (hν i ζ).comp hincl.measurable

/-- Embeds a pure strategy `u : ℝ → Fin d → U` as the Dirac relaxed strategy
`t i ↦ MeasureTheory.diracProba (u t i)`. -/
def diracRelaxedStrategy {d : ℕ} {U : Type*} [MeasurableSpace U] (u : ℝ → Fin d → U) :
    ℝ → Fin d → ProbabilityMeasure U :=
  fun t i ↦ MeasureTheory.diracProba (u t i)

/-- Definitional expansion of `diracRelaxedStrategy`. -/
theorem diracRelaxedStrategy_def {d : ℕ} {U : Type*} [MeasurableSpace U] (u : ℝ → Fin d → U) :
    diracRelaxedStrategy u = fun t i ↦ MeasureTheory.diracProba (u t i) := rfl

@[simp, grind =]
theorem diracRelaxedStrategy_apply {d : ℕ} {U : Type*} [MeasurableSpace U] (u : ℝ → Fin d → U)
    (t : ℝ) (i : Fin d) :
    diracRelaxedStrategy u t i = MeasureTheory.diracProba (u t i) := rfl

/-- Every pure feedback strategy induces a relaxed feedback strategy via `diracRelaxedStrategy`. -/
theorem IsPureStrategyOn.isRelaxedStrategyOn_diracRelaxedStrategy {d : ℕ} {U : Type*}
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {s r : ℝ} {u : ℝ → Fin d → U} (hu : IsPureStrategyOn s r u) :
    IsRelaxedStrategyOn s r (diracRelaxedStrategy u) := fun i ζ ↦ by
  have heq : (fun t : Icc s r ↦ ∫ x, ζ x ∂(diracRelaxedStrategy u t.1 i : Measure U)) =
      fun t : Icc s r ↦ ζ (u t.1 i) := by
    ext t
    change ∫ x, ζ x ∂Measure.dirac (u t.1 i) = ζ (u t.1 i)
    exact integral_dirac' ζ (u t.1 i) ζ.continuous.stronglyMeasurable
  rw [heq]
  exact ζ.continuous.measurable.comp (hu i)

/-- On a compact Borel metric control space `U`, weak measurability against continuous test
functions (`IsRelaxedStrategyOn`) coincides with Giry/Borel measurability of `t ↦ ν t i`. -/
theorem isRelaxedStrategyOn_iff_measurable {d : ℕ} {U : Type*} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] {s r : ℝ} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    IsRelaxedStrategyOn s r ν ↔ ∀ i : Fin d, Measurable fun t : Icc s r ↦ ν t.1 i := by
  have : BorelSpace (ProbabilityMeasure U) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  constructor
  · intro hν i
    let Φ : ProbabilityMeasure U → (U →ᵇ ℝ≥0) → ℝ≥0 := fun μ ↦ μ.toWeakDualBCNN
    have hΦ_ind : Topology.IsInducing Φ :=
      (Topology.IsInducing.mk
        (f := fun φ : WeakDual ℝ≥0 (U →ᵇ ℝ≥0) ↦ (φ : (U →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
        (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := U)) rfl).comp <|
          (ProbabilityMeasure.toFiniteMeasure_isEmbedding U).isInducing
    have hcomp_meas : Measurable (fun t : Icc s r ↦ Φ (ν t.1 i)) := by
      refine measurable_pi_iff.mpr fun f ↦ ?_
      let ζ : C(U, ℝ) := ⟨fun u ↦ (f u : ℝ), NNReal.continuous_coe.comp f.continuous⟩
      have heq : (fun t : Icc s r ↦ Φ (ν t.1 i) f) =
          fun t : Icc s r ↦ Real.toNNReal (∫ u, ζ u ∂(ν t.1 i : Measure U)) := by
        ext t
        have hint : Integrable ζ (ν t.1 i : Measure U) :=
          ζ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ζ)
        have hnn : 0 ≤ᶠ[ae (ν t.1 i : Measure U)] fun u ↦ (ζ u : ℝ) :=
          Eventually.of_forall fun u ↦ NNReal.coe_nonneg (f u)
        rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
        have hof : (fun u : U ↦ ENNReal.ofReal (ζ u)) = fun u : U ↦ ((f u : ℝ≥0) : ENNReal) := by
          ext u
          change ENNReal.ofReal ((f u : ℝ≥0) : ℝ) = ((f u : ℝ≥0) : ENNReal)
          exact ENNReal.ofReal_coe_nnreal
        have hlin : (∫⁻ u, ENNReal.ofReal (ζ u) ∂(ν t.1 i : Measure U)) =
            ∫⁻ u, ((f u : ℝ≥0) : ENNReal) ∂(ν t.1 i : Measure U) := by
          simp_rw [hof]
        have hlt : (∫⁻ u, ((f u : ℝ≥0) : ENNReal) ∂(ν t.1 i : Measure U)) ≠ ⊤ := by
          rw [← hlin]
          exact ((integrable_of_continuous_prob ζ.continuous (ν t.1 i)).lintegral_lt_top).ne
        simp only [Φ, ProbabilityMeasure.toWeakDualBCNN_apply, hlin]
        exact congrArg ((↑) : NNReal → ℝ) (by
          rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal hlt, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt])
      rw [heq]
      exact measurable_real_toNNReal.comp (hν i ζ)
    rw [BorelSpace.measurable_eq (α := ProbabilityMeasure U)]
    refine measurable_generateFrom fun O hO ↦ ?_
    obtain ⟨W, hW, rfl⟩ := hΦ_ind.isOpen_iff.mp hO
    have hcyl : ∀ μ : Φ ⁻¹' W, ∃ V : Set (ProbabilityMeasure U), IsOpen V ∧
        MeasurableSet ((fun t : Icc s r ↦ ν t.1 i) ⁻¹' V) ∧ (μ : ProbabilityMeasure U) ∈ V ∧
        V ⊆ Φ ⁻¹' W := fun μ ↦ by
      obtain ⟨I, w, hw, hsub⟩ := isOpen_pi_iff.mp hW _ μ.2
      refine ⟨Φ ⁻¹' (I : Set (U →ᵇ ℝ≥0)).pi w,
        (isOpen_set_pi I.finite_toSet fun f hf ↦ (hw f hf).1).preimage hΦ_ind.continuous, ?_,
        fun f hf ↦ (hw f hf).2, preimage_mono hsub⟩
      exact hcomp_meas (MeasurableSet.pi I.countable_toSet fun f hf ↦ (hw f hf).1.measurableSet)
    choose V hVo hVm hmem hsub using hcyl
    have hunion : ⋃ μ, V μ = Φ ⁻¹' W :=
      Subset.antisymm (iUnion_subset hsub) fun μ hμ ↦ mem_iUnion.mpr ⟨⟨μ, hμ⟩, hmem _⟩
    obtain ⟨ct, hct_count, hct_eq⟩ := eq_open_union_countable V hVo
    rw [← hunion, ← hct_eq, preimage_iUnion₂]
    exact MeasurableSet.biUnion hct_count fun μ _ ↦ hVm μ
  · intro hmeas i ζ
    exact (ProbabilityMeasure.continuous_integral_continuousMap ζ).measurable.comp (hmeas i)

end Strategies

/-! ### 4. Forward Kolmogorov equations, backward Bellman equations, and MFG solutions -/

section ODEsAndSolutions

variable {d : ℕ} {U : Type*}

section EquationDefs

/-- Linear forward Kolmogorov integral equation for `μ : ℝ → EuclideanSpace ℝ (Fin d)` driven by
a flow `m : ℝ → EuclideanSpace ℝ (Fin d)` and a relaxed feedback strategy `ν` on `[s, r]`. -/
def MeanFieldGame.SolvesLinearKolmogorovOn [MeasurableSpace U] (G : MeanFieldGame d U)
    (s r : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn μ (Icc s r) ∧
  (∀ t ∈ Icc s r, μ t ∈ Convex.probSimplex (Fin d)) ∧
  ∀ t ∈ Icc s r, ∀ j : Fin d,
    μ t j = μ s j + ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j

/-- Definitional expansion of `MeanFieldGame.SolvesLinearKolmogorovOn`. -/
theorem MeanFieldGame.solvesLinearKolmogorovOn_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (s r : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesLinearKolmogorovOn s r m ν μ =
      (ContinuousOn μ (Icc s r) ∧
      (∀ t ∈ Icc s r, μ t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc s r, ∀ j : Fin d,
        μ t j = μ s j +
          ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j) :=
  rfl

@[simp, grind =]
theorem MeanFieldGame.solvesLinearKolmogorovOn_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {s r : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesLinearKolmogorovOn s r m ν μ ↔
      ContinuousOn μ (Icc s r) ∧
      (∀ t ∈ Icc s r, μ t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc s r, ∀ j : Fin d,
        μ t j = μ s j +
          ∫ τ in s..t, ∑ i : Fin d, μ τ i * G.relaxedRateMatrix τ (m τ) (ν τ) i j :=
  Iff.rfl

/-- Nonlinear forward Kolmogorov equation for `m : ℝ → EuclideanSpace ℝ (Fin d)` driven by a
relaxed feedback strategy `ν` on `[s, r]`. -/
def MeanFieldGame.SolvesKolmogorovOn [MeasurableSpace U] (G : MeanFieldGame d U) (s r : ℝ)
    (ν : ℝ → Fin d → ProbabilityMeasure U) (m : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  G.SolvesLinearKolmogorovOn s r m ν m

/-- Definitional expansion of `MeanFieldGame.SolvesKolmogorovOn`. -/
theorem MeanFieldGame.solvesKolmogorovOn_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (s r : ℝ) (ν : ℝ → Fin d → ProbabilityMeasure U) (m : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesKolmogorovOn s r ν m = G.SolvesLinearKolmogorovOn s r m ν m := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesKolmogorovOn_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {s r : ℝ} {ν : ℝ → Fin d → ProbabilityMeasure U} {m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesKolmogorovOn s r ν m ↔ G.SolvesLinearKolmogorovOn s r m ν m := Iff.rfl

/-- Unrelaxed nonlinear forward Kolmogorov equation for `m : ℝ → EuclideanSpace ℝ (Fin d)` driven
by a pure feedback strategy `u : ℝ → Fin d → U` on `[s, r]`. -/
def MeanFieldGame.SolvesUnrelaxedKolmogorovOn (G : MeanFieldGame d U) (s r : ℝ)
    (u : ℝ → Fin d → U) (m : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn m (Icc s r) ∧
  (∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) ∧
  ∀ t ∈ Icc s r, ∀ j : Fin d,
    m t j = m s j + ∫ τ in s..t, ∑ i : Fin d, m τ i * G.policyRateMatrix τ (m τ) (u τ) i j

/-- Definitional expansion of `MeanFieldGame.SolvesUnrelaxedKolmogorovOn`. -/
theorem MeanFieldGame.solvesUnrelaxedKolmogorovOn_def (G : MeanFieldGame d U) (s r : ℝ)
    (u : ℝ → Fin d → U) (m : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesUnrelaxedKolmogorovOn s r u m =
      (ContinuousOn m (Icc s r) ∧
      (∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc s r, ∀ j : Fin d,
        m t j = m s j +
          ∫ τ in s..t, ∑ i : Fin d, m τ i * G.policyRateMatrix τ (m τ) (u τ) i j) :=
  rfl

@[simp, grind =]
theorem MeanFieldGame.solvesUnrelaxedKolmogorovOn_iff {G : MeanFieldGame d U} {s r : ℝ}
    {u : ℝ → Fin d → U} {m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesUnrelaxedKolmogorovOn s r u m ↔
      ContinuousOn m (Icc s r) ∧
      (∀ t ∈ Icc s r, m t ∈ Convex.probSimplex (Fin d)) ∧
      ∀ t ∈ Icc s r, ∀ j : Fin d,
        m t j = m s j +
          ∫ τ in s..t, ∑ i : Fin d, m τ i * G.policyRateMatrix τ (m τ) (u τ) i j :=
  Iff.rfl

/-- Backward Bellman integral equation `φ t = φ r + ∫ τ in t..r, H(τ, m τ, φ τ)` on `[s, r]`. -/
def MeanFieldGame.SolvesBellmanOn (G : MeanFieldGame d U) (s r : ℝ)
    (m φ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn φ (Icc s r) ∧
  ∀ t ∈ Icc s r, φ t = φ r + ∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ)

/-- Definitional expansion of `MeanFieldGame.SolvesBellmanOn`. -/
theorem MeanFieldGame.solvesBellmanOn_def (G : MeanFieldGame d U) (s r : ℝ)
    (m φ : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.SolvesBellmanOn s r m φ =
      (ContinuousOn φ (Icc s r) ∧
      ∀ t ∈ Icc s r, φ t = φ r + ∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ)) := rfl

@[simp, grind =]
theorem MeanFieldGame.solvesBellmanOn_iff {G : MeanFieldGame d U} {s r : ℝ}
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.SolvesBellmanOn s r m φ ↔
      ContinuousOn φ (Icc s r) ∧
      ∀ t ∈ Icc s r, φ t = φ r + ∫ τ in t..r, G.hamiltonian τ (m τ) (φ τ) := Iff.rfl

/-- Optimality of a relaxed feedback strategy `ν` along `(m, φ)` on `[t₀, G.horizon]`: for a.e.
`t ∈ [t₀, G.horizon]` and every state `i`, the relaxed pre-Hamiltonian attains `H_i(t, m t, φ t)`.
-/
def MeanFieldGame.IsOptimalRelaxedControl [MeasurableSpace U] (G : MeanFieldGame d U) (t₀ : ℝ)
    (m φ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
    ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
      G.relaxedRunningPayoff t (m t) (ν t) i = G.hamiltonianCoord t (m t) (φ t) i

/-- Definitional expansion of `MeanFieldGame.IsOptimalRelaxedControl`. -/
theorem MeanFieldGame.isOptimalRelaxedControl_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m φ : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.IsOptimalRelaxedControl t₀ m φ ν =
      (∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
        ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
          G.relaxedRunningPayoff t (m t) (ν t) i = G.hamiltonianCoord t (m t) (φ t) i) := rfl

@[simp, grind =]
theorem MeanFieldGame.isOptimalRelaxedControl_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {t₀ : ℝ} {m φ : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsOptimalRelaxedControl t₀ m φ ν ↔
      ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
        ∑ j : Fin d, G.relaxedRateMatrix t (m t) (ν t) i j * φ t j +
          G.relaxedRunningPayoff t (m t) (ν t) i = G.hamiltonianCoord t (m t) (φ t) i := Iff.rfl

/-- Optimality of a pure feedback strategy `u` along `(m, φ)` on `[t₀, G.horizon]` (inclusion
`u_i(t) ∈ Argmax_{u ∈ U} [∑ j Q_{i, j}(t, m t, u) φ_j(t) + g(t, i, m t, u)]` a.e.). -/
def MeanFieldGame.IsOptimalPureControl (G : MeanFieldGame d U) (t₀ : ℝ)
    (m φ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin d → U) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
    G.hamiltonianPre t (m t) (φ t) i (u t i) = G.hamiltonianCoord t (m t) (φ t) i

/-- Definitional expansion of `MeanFieldGame.IsOptimalPureControl`. -/
theorem MeanFieldGame.isOptimalPureControl_def (G : MeanFieldGame d U) (t₀ : ℝ)
    (m φ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin d → U) :
    G.IsOptimalPureControl t₀ m φ u =
      (∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
        G.hamiltonianPre t (m t) (φ t) i (u t i) = G.hamiltonianCoord t (m t) (φ t) i) := rfl

@[simp, grind =]
theorem MeanFieldGame.isOptimalPureControl_iff {G : MeanFieldGame d U} {t₀ : ℝ}
    {m φ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin d → U} :
    G.IsOptimalPureControl t₀ m φ u ↔
      ∀ᵐ t ∂volume.restrict (Icc t₀ G.horizon), ∀ i : Fin d,
        G.hamiltonianPre t (m t) (φ t) i (u t i) = G.hamiltonianCoord t (m t) (φ t) i := Iff.rfl

/-- Witnessed relaxed solution `(φ, m, ν)` of the finite-state mean field game from `(t₀, m₀)`. -/
def MeanFieldGame.IsMFGSolutionWith [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) : Prop :=
  IsRelaxedStrategyOn t₀ G.horizon ν ∧
  G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
  m t₀ = m₀ ∧
  G.SolvesBellmanOn t₀ G.horizon m φ ∧
  φ G.horizon = G.terminalVec (m G.horizon) ∧
  G.IsOptimalRelaxedControl t₀ m φ ν

/-- Definitional expansion of `MeanFieldGame.IsMFGSolutionWith`. -/
theorem MeanFieldGame.isMFGSolutionWith_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.IsMFGSolutionWith t₀ m₀ φ m ν =
      (IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      m t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      G.IsOptimalRelaxedControl t₀ m φ ν) := rfl

@[simp, grind =]
theorem MeanFieldGame.isMFGSolutionWith_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {φ m : ℝ → EuclideanSpace ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U} :
    G.IsMFGSolutionWith t₀ m₀ φ m ν ↔
      IsRelaxedStrategyOn t₀ G.horizon ν ∧
      G.SolvesKolmogorovOn t₀ G.horizon ν m ∧
      m t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      G.IsOptimalRelaxedControl t₀ m φ ν := Iff.rfl

/-- A pair `(φ, m)` is a **relaxed solution of the finite-state mean field game** from initial
condition `(t₀, m₀)` if there exists a relaxed feedback strategy `ν` witnessing
`G.IsMFGSolutionWith t₀ m₀ φ m ν`. -/
def MeanFieldGame.IsMFGSolution [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ν : ℝ → Fin d → ProbabilityMeasure U, G.IsMFGSolutionWith t₀ m₀ φ m ν

/-- Definitional expansion of `MeanFieldGame.IsMFGSolution`. -/
theorem MeanFieldGame.isMFGSolution_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    (φ m : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.IsMFGSolution t₀ m₀ φ m =
      ∃ ν : ℝ → Fin d → ProbabilityMeasure U, G.IsMFGSolutionWith t₀ m₀ φ m ν := rfl

@[simp, grind =]
theorem MeanFieldGame.isMFGSolution_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {φ m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.IsMFGSolution t₀ m₀ φ m ↔
      ∃ ν : ℝ → Fin d → ProbabilityMeasure U, G.IsMFGSolutionWith t₀ m₀ φ m ν := Iff.rfl

/-- Witnessed unrelaxed solution `(φ, m, u)` of the finite-state mean field game system from
`(t₀, m₀)`. -/
def MeanFieldGame.IsUnrelaxedMFGSolutionWith [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) (φ m : ℝ → EuclideanSpace ℝ (Fin d))
    (u : ℝ → Fin d → U) : Prop :=
  IsPureStrategyOn t₀ G.horizon u ∧
  G.SolvesUnrelaxedKolmogorovOn t₀ G.horizon u m ∧
  m t₀ = m₀ ∧
  G.SolvesBellmanOn t₀ G.horizon m φ ∧
  φ G.horizon = G.terminalVec (m G.horizon) ∧
  G.IsOptimalPureControl t₀ m φ u

/-- Definitional expansion of `MeanFieldGame.IsUnrelaxedMFGSolutionWith`. -/
theorem MeanFieldGame.isUnrelaxedMFGSolutionWith_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) (φ m : ℝ → EuclideanSpace ℝ (Fin d))
    (u : ℝ → Fin d → U) :
    G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u =
      (IsPureStrategyOn t₀ G.horizon u ∧
      G.SolvesUnrelaxedKolmogorovOn t₀ G.horizon u m ∧
      m t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      G.IsOptimalPureControl t₀ m φ u) := rfl

@[simp, grind =]
theorem MeanFieldGame.isUnrelaxedMFGSolutionWith_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin d → U} :
    G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u ↔
      IsPureStrategyOn t₀ G.horizon u ∧
      G.SolvesUnrelaxedKolmogorovOn t₀ G.horizon u m ∧
      m t₀ = m₀ ∧
      G.SolvesBellmanOn t₀ G.horizon m φ ∧
      φ G.horizon = G.terminalVec (m G.horizon) ∧
      G.IsOptimalPureControl t₀ m φ u := Iff.rfl

/-- A pair `(φ, m)` is an **unrelaxed solution of the finite-state mean field game** from `(t₀, m₀)`
if there exists a pure feedback strategy `u` witnessing `G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u`.
-/
def MeanFieldGame.IsUnrelaxedMFGSolution [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) (φ m : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ u : ℝ → Fin d → U, G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u

/-- Definitional expansion of `MeanFieldGame.IsUnrelaxedMFGSolution`. -/
theorem MeanFieldGame.isUnrelaxedMFGSolution_def [MeasurableSpace U] (G : MeanFieldGame d U)
    (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) (φ m : ℝ → EuclideanSpace ℝ (Fin d)) :
    G.IsUnrelaxedMFGSolution t₀ m₀ φ m =
      ∃ u : ℝ → Fin d → U, G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u := rfl

@[simp, grind =]
theorem MeanFieldGame.isUnrelaxedMFGSolution_iff [MeasurableSpace U] {G : MeanFieldGame d U}
    {t₀ : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)} :
    G.IsUnrelaxedMFGSolution t₀ m₀ φ m ↔
      ∃ u : ℝ → Fin d → U, G.IsUnrelaxedMFGSolutionWith t₀ m₀ φ m u := Iff.rfl

/-- Every unrelaxed MFG solution is also a relaxed MFG solution via `diracRelaxedStrategy`. -/
theorem MeanFieldGame.IsUnrelaxedMFGSolution.isMFGSolution [TopologicalSpace U]
    [T1Space U] [MeasurableSpace U] [OpensMeasurableSpace U] {G : MeanFieldGame d U} {t₀ : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin d)} {φ m : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : G.IsUnrelaxedMFGSolution t₀ m₀ φ m) :
    G.IsMFGSolution t₀ m₀ φ m := by
  obtain ⟨u, hu_strat, ⟨hm_cont, hm_simp, hm_eq⟩, hm0, hφ, hφT, hu_opt⟩ := hsol
  refine ⟨diracRelaxedStrategy u, hu_strat.isRelaxedStrategyOn_diracRelaxedStrategy,
    ⟨hm_cont, hm_simp, fun t ht j ↦ ?_⟩, hm0, hφ, hφT, ?_⟩
  · have hcong : ∀ τ ∈ uIcc t₀ t,
        (∑ i : Fin d, m τ i * G.relaxedRateMatrix τ (m τ) (diracRelaxedStrategy u τ) i j) =
          ∑ i : Fin d, m τ i * G.policyRateMatrix τ (m τ) (u τ) i j := fun τ _ ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      change ∫ x, G.rateMatrix τ (m τ) x i j ∂Measure.dirac (u τ i) =
        G.rateMatrix τ (m τ) (u τ i) i j
      exact integral_dirac _ (u τ i)
    rw [hm_eq t ht j, intervalIntegral.integral_congr hcong]
  · filter_upwards [hu_opt] with t ht i
    have hq (j : Fin d) :
        G.relaxedRateMatrix t (m t) (diracRelaxedStrategy u t) i j =
          G.rateMatrix t (m t) (u t i) i j := by
      change ∫ x, G.rateMatrix t (m t) x i j ∂Measure.dirac (u t i) = _
      exact integral_dirac _ (u t i)
    have hg : G.relaxedRunningPayoff t (m t) (diracRelaxedStrategy u t) i =
        G.runningPayoff t i (m t) (u t i) := by
      change ∫ x, G.runningPayoff t i (m t) x ∂Measure.dirac (u t i) = _
      exact integral_dirac _ (u t i)
    simp_rw [hq, hg]
    exact ht i

/-- A set-valued map `V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))` is a
**value multifunction** of `G` if for every `t₀ ∈ [0, T]`, `m₀ ∈ Σ^d`, and `φ₀ ∈ V t₀ m₀`, there
exists a relaxed MFG solution `(φ, m)` from `(t₀, m₀)` satisfying `φ t₀ = φ₀` and `m t₀ = m₀`. -/
def MeanFieldGame.IsValueMultifunction [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d), ∀ φ₀ ∈ V t₀ m₀,
    ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d), G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀

/-- Definitional expansion of `MeanFieldGame.IsValueMultifunction`. -/
theorem MeanFieldGame.isValueMultifunction_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    G.IsValueMultifunction V =
      (∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d), ∀ φ₀ ∈ V t₀ m₀,
        ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
          G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀) := rfl

@[simp, grind =]
theorem MeanFieldGame.isValueMultifunction_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))} :
    G.IsValueMultifunction V ↔
      ∀ t₀ ∈ Icc 0 G.horizon, ∀ m₀ ∈ Convex.probSimplex (Fin d), ∀ φ₀ ∈ V t₀ m₀,
        ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
          G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀ := Iff.rfl

/-- Maximal value multifunction `𝒲(t₀, m₀)` assigning to `(t₀, m₀)` the set of all initial value
vectors `φ₀ = φ(t₀)` attained by relaxed MFG solutions `(φ, m)` with `m(t₀) = m₀`. -/
def MeanFieldGame.maxValueMultifunction [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {φ₀ | ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d), G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀}

/-- Definitional expansion of `MeanFieldGame.maxValueMultifunction`. -/
theorem MeanFieldGame.maxValueMultifunction_def [TopologicalSpace U] [MeasurableSpace U]
    (G : MeanFieldGame d U) (t₀ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d)) :
    G.maxValueMultifunction t₀ m₀ =
      {φ₀ | ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀} := rfl

@[simp, grind =]
theorem MeanFieldGame.mem_maxValueMultifunction_iff [TopologicalSpace U] [MeasurableSpace U]
    {G : MeanFieldGame d U} {t₀ : ℝ} {m₀ φ₀ : EuclideanSpace ℝ (Fin d)} :
    φ₀ ∈ G.maxValueMultifunction t₀ m₀ ↔
      ∃ φ m : ℝ → EuclideanSpace ℝ (Fin d),
        G.IsMFGSolution t₀ m₀ φ m ∧ φ t₀ = φ₀ ∧ m t₀ = m₀ := Iff.rfl

/-- `G.maxValueMultifunction` is itself a value multifunction. -/
theorem MeanFieldGame.isValueMultifunction_maxValueMultifunction [TopologicalSpace U]
    [MeasurableSpace U] (G : MeanFieldGame d U) :
    G.IsValueMultifunction G.maxValueMultifunction :=
  fun _ _ _ _ _ hφ₀ ↦ hφ₀

/-- Every value multifunction is pointwise contained in `G.maxValueMultifunction` on
`[0, T] × Σ^d`. -/
theorem MeanFieldGame.IsValueMultifunction.subset_maxValueMultifunction [TopologicalSpace U]
    [MeasurableSpace U] {G : MeanFieldGame d U}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hV : G.IsValueMultifunction V) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    {m₀ : EuclideanSpace ℝ (Fin d)} (hm₀ : m₀ ∈ Convex.probSimplex (Fin d)) :
    V t₀ m₀ ⊆ G.maxValueMultifunction t₀ m₀ :=
  fun φ₀ hφ₀ ↦ hV t₀ ht₀ m₀ hm₀ φ₀ hφ₀

end EquationDefs

section Benchmark

/-- Non-degenerate regular two-state continuous-time mean field game on `U = Icc (0 : ℝ) 1`
with horizon `T = 1`, distribution-dependent switching rates
`Q_{0, 1}(t, m, u) = u * (1 + m_1)` and `Q_{1, 0}(t, m, u) = (1 - u) * (1 + m_0)`,
running payoff `g(t, i, m, u) = -(u - 1/2)^2 - m_i`, and terminal payoff `σ(i, m) = m_i`. -/
def twoStateBenchmarkMFG : MeanFieldGame 2 (Icc (0 : ℝ) 1) where
  horizon := 1
  rateMatrix _ m u := Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -(u.1 * (1 + m 1)) else u.1 * (1 + m 1)
    else
      if j = 0 then (1 - u.1) * (1 + m 0) else -((1 - u.1) * (1 + m 0))
  runningPayoff _ i m u := -(u.1 - 1 / 2) ^ 2 - m i
  terminalPayoff i m := m i

/-- `twoStateBenchmarkMFG` satisfies all standing regularity conditions `(C1)`–`(C3)` and the
Markov-generator property on `[0, 1] × Σ^2 × [0, 1]`. -/
theorem isRegular_twoStateBenchmarkMFG : twoStateBenchmarkMFG.IsRegular := by
  refine ⟨by norm_num [twoStateBenchmarkMFG], ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ m hm u
    have hm0 : 0 ≤ m 0 := (Convex.mem_probSimplex_iff.mp hm).1 0
    have hm1 : 0 ≤ m 1 := (Convex.mem_probSimplex_iff.mp hm).1 1
    have hu0 : 0 ≤ u.1 := u.2.1
    have hu1 : u.1 ≤ 1 := u.2.2
    refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [twoStateBenchmarkMFG, Matrix.of_apply] at hij ⊢
      · exact absurd rfl hij
      · exact mul_nonneg hu0 (by linarith)
      · exact mul_nonneg (sub_nonneg.mpr hu1) (by linarith)
      · exact absurd rfl hij
    · fin_cases i <;> simp [twoStateBenchmarkMFG, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j
    · simp only [twoStateBenchmarkMFG, Matrix.of_apply]
      exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd) |>.mul
        (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))).neg
    · simp only [twoStateBenchmarkMFG, Matrix.of_apply]
      exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    · simp only [twoStateBenchmarkMFG, Matrix.of_apply]
      exact (continuous_const.sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
        (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    · simp only [twoStateBenchmarkMFG, Matrix.of_apply]
      exact ((continuous_const.sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
        (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))).neg
  · intro i
    simp only [twoStateBenchmarkMFG]
    exact (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd) |>.sub
      continuous_const).pow 2).neg).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  · refine ⟨1, fun t _ u i j ↦ LipschitzOnWith.of_dist_le_mul fun m₁ _ m₂ _ ↦ ?_,
      fun t _ u i ↦ LipschitzOnWith.of_dist_le_mul fun m₁ _ m₂ _ ↦ ?_⟩
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have hcoord (k : Fin 2) : |m₁ k - m₂ k| ≤ ‖m₁ - m₂‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (m₁ - m₂) k
      fin_cases i <;> fin_cases j <;>
        dsimp only [twoStateBenchmarkMFG, Matrix.of_apply] <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      · rw [show -(u.1 * (1 + m₁ 1)) - -(u.1 * (1 + m₂ 1)) = -(u.1 * (m₁ 1 - m₂ 1)) by ring,
          abs_neg, abs_mul, abs_of_nonneg u.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans (hcoord 1)
      · rw [show u.1 * (1 + m₁ 1) - u.1 * (1 + m₂ 1) = u.1 * (m₁ 1 - m₂ 1) by ring,
          abs_mul, abs_of_nonneg u.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans (hcoord 1)
      · rw [show (1 - u.1) * (1 + m₁ 0) - (1 - u.1) * (1 + m₂ 0) = (1 - u.1) * (m₁ 0 - m₂ 0) by
            ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])).trans (hcoord 0)
      · rw [show -((1 - u.1) * (1 + m₁ 0)) - -((1 - u.1) * (1 + m₂ 0)) =
            -((1 - u.1) * (m₁ 0 - m₂ 0)) by ring,
          abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])).trans (hcoord 0)
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simp only [twoStateBenchmarkMFG]
      rw [show (-(u.1 - 1 / 2) ^ 2 - m₁ i) - (-(u.1 - 1 / 2) ^ 2 - m₂ i) = -(m₁ i - m₂ i) by
          ring, abs_neg]
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (m₁ - m₂) i

end Benchmark

end ODEsAndSolutions

end Papers.arxiv_2103_07493
