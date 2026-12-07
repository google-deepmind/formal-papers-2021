module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_00912.ActmJacobian
public import Papers.arxiv_2110_00912.ActmLipschitz
public import Papers.arxiv_2110_00912.RobustObserver
public import Papers.arxiv_2110_00912.SensorPlacement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End ACTM Highway Observability, Sensor Placement, and Robust Observer Synthesis

End-to-end synthesis of observability-based traffic sensor placement, nonlinear least-squares
initial-density estimation, modular trace optimization, and bilinear-matrix-inequality
$\mathcal{L}_{\infty}$ Luenberger state estimation on stretched highway networks `ActmHighway m`
under standard Lean axioms, together with concrete intended-domain highway witnesses on
`benchmarkHighway4` and `benchmarkHighway7`.

## Main declarations

- **ACTM rollout, stacked measurements, observability Jacobian, and Gramian**:
  `actmRollout`, `actmRollout_def`, `actmRollout_zero`, `actmRollout_succ`,
  `actmRollout_congr_control`, `actmRollout_eq_nonlinearStateRollout`,
  `actmStackedMeasurementMap`, `actmStackedMeasurementMap_def`,
  `actmStackedMeasurementMap_apply`, `actmStackedMeasurementMap_eq_sensorOutput`,
  `actmObsJacobian`, `actmObsJacobian_def`, `actmObsJacobian_apply`, `actmObsGramian`,
  `actmObsGramian_def`, `actmObsGramian_eq_transpose_mul_self`, `posSemidef_actmObsGramian`,
  `posDef_actmObsGramian_iff_ker_eq_bot`, `actmObsGramian_reducedSensorMatrix`,
  `trace_actmObsGramian_mono`, `det_actmObsGramian_mono`.
- **Smooth-locus local identifiability, global continuity, least-squares recovery, and trace
  modularity**:
  `contDiffAt_actmStackedMeasurementMap`, `hasFDerivAt_actmStackedMeasurementMap`,
  `exists_nhds_injOn_actmStackedMeasurementMap_of_posDef`, `continuous_actmRollout`,
  `continuous_actmStackedMeasurementMap`,
  `exists_isMinOn_actmInitStateLeastSquares_stateRegion`,
  `unique_isMinOn_actmInitStateLeastSquares_stateRegion`, `actmSensorTraceWeight`,
  `isModularSetFun_trace_actmObsGramian`, `isSubmodular_trace_actmObsGramian`,
  `trace_actmObsGramian_le_greedySensorPrefix`.
- **End-to-end ACTM robust $\mathcal{L}_{\infty}$ Luenberger observer**:
  `actmDisturbedRollout`, `actmDisturbedRollout_def`, `actmDisturbedRollout_zero`,
  `actmDisturbedRollout_succ`, `actmDisturbedRollout_eq_disturbedPlantRollout`,
  `actm_lInfty_observer_of_bmi`, `actm_lInfty_observer_tendsto_zero_of_bmi`.
- **Concrete stretched-highway non-vacuity witnesses**:
  `exists_benchmarkHighway4_subfull_sensor_posDef_and_local_injOn`,
  `exists_benchmarkHighway7_strict_bmi_observer`,
  `exists_benchmarkHighway7_lInfty_observer`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Sections `\ref{sec:nonlinearmodel}`–`\ref{sec:traffic_ssp}` and Appendices
  `\ref{apdx:state_space_parameters}`–`\ref{apdx:calc_jacobian}` (Proposition 1
  `\eqref{eq:state_space_gen}`, stacked output `\eqref{eq:w_function}`, Jacobian
  `\eqref{eq:obs_jacobian_x0}`, Gramian `\eqref{eq:obs_gramian_x0}`, sensor placement `P1`
  `\eqref{eq:ssp_gramian_trace}`, nonlinear least squares `P3`
  `\eqref{eq:nonlinear_least_square}`, and horizon monotonicity `A1`):
  `actmRollout`, `actmRollout_eq_nonlinearStateRollout`, `actmStackedMeasurementMap`,
  `actmObsJacobian`, `actmObsGramian`, `exists_nhds_injOn_actmStackedMeasurementMap_of_posDef`,
  `continuous_actmStackedMeasurementMap`,
  `exists_isMinOn_actmInitStateLeastSquares_stateRegion`, `trace_actmObsGramian_mono`,
  `det_actmObsGramian_mono`.
- Section `\ref{sec:summary}` Footnote 2 (modularity, submodularity, and nested greedy
  cardinality-$r$ optimality of the trace observability metric on ACTM highways):
  `actmSensorTraceWeight`, `isModularSetFun_trace_actmObsGramian`,
  `isSubmodular_trace_actmObsGramian`, `trace_actmObsGramian_le_greedySensorPrefix`.
- Section `\ref{sec:observer_design}` and Appendices
  `\ref{apdx:calc_lipschitz_constant}`–`\ref{apdx:obs_proof}` (Propositions 1, 2, and 3 combined
  into end-to-end ACTM BMI synthesis `P2` `\eqref{eq:l_inf_theorem2}`):
  `actmDisturbedRollout`, `actmDisturbedRollout_eq_disturbedPlantRollout`,
  `actm_lInfty_observer_of_bmi`, `actm_lInfty_observer_tendsto_zero_of_bmi`.
- Section `\ref{sec:cases_tudy}` (`\ref{ssec:obs_sensor_allocation}`,
  `\ref{ssec:traffic_estimation}`): concrete stretched-highway witnesses
  `exists_benchmarkHighway4_subfull_sensor_posDef_and_local_injOn`,
  `exists_benchmarkHighway7_strict_bmi_observer`, and
  `exists_benchmarkHighway7_lInfty_observer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix Filter
open scoped Topology

/-! ### 1. ACTM State Rollout, Stacked Measurements, and Observability Gramian -/

/-- Discrete-time traffic-density rollout $k \mapsto x[k]$ generated directly by the five-category
ACTM state-evolution operator `actmNextState H` from initial state `x₀` under boundary inputs
`u`. -/
noncomputable def actmRollout {m : ℕ} (H : ActmHighway m) (x₀ : ActmState m)
    (u : ℕ → ActmInput m) : ℕ → ActmState m :=
  Dynamics.stateRollout (fun _ ↦ actmNextState H) x₀ u

theorem actmRollout_def {m : ℕ} (H : ActmHighway m) (x₀ : ActmState m) (u : ℕ → ActmInput m) :
    actmRollout H x₀ u = Dynamics.stateRollout (fun _ ↦ actmNextState H) x₀ u := by rfl

@[simp, grind =]
theorem actmRollout_zero {m : ℕ} (H : ActmHighway m) (x₀ : ActmState m) (u : ℕ → ActmInput m) :
    actmRollout H x₀ u 0 = x₀ :=
  Dynamics.stateRollout_zero (fun _ ↦ actmNextState H) x₀ u

@[simp, grind =]
theorem actmRollout_succ {m : ℕ} (H : ActmHighway m) (x₀ : ActmState m) (u : ℕ → ActmInput m)
    (k : ℕ) :
    actmRollout H x₀ u (k + 1) = actmNextState H (actmRollout H x₀ u k) (u k) :=
  Dynamics.stateRollout_succ (fun _ ↦ actmNextState H) x₀ u k

/-- Strict causal dependence of `actmRollout H x₀ u k` on the boundary inputs at steps `t < k`. -/
theorem actmRollout_congr_control {m : ℕ} {H : ActmHighway m} {x₀ : ActmState m}
    {u₁ u₂ : ℕ → ActmInput m} {k : ℕ} (hu : ∀ t < k, u₁ t = u₂ t) :
    actmRollout H x₀ u₁ k = actmRollout H x₀ u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Exact trajectory agreement between the direct five-category ACTM rollout `actmRollout` and the
compact state-space rollout `nonlinearStateRollout` on any well-posed highway `H`. -/
theorem actmRollout_eq_nonlinearStateRollout {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) :
    actmRollout H x₀ u =
      nonlinearStateRollout (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
        (fun _ ↦ actmNonlinMap H) x₀ u := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [actmRollout_succ, nonlinearStateRollout_succ, ih, actmNextState_eq_stateSpace hH,
      nonlinearStateStep_def]

/-- Stacked $N$-step sensor measurement map $g(\gamma, x_0) \in \mathbb{R}^{N p}$ for the compact
ACTM state-space dynamics on `ActmHighway m`. -/
noncomputable def actmStackedMeasurementMap {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) : EuclideanSpace ℝ (Fin N × p) :=
  stackedMeasurementMap (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
    (fun _ ↦ actmNonlinMap H) u N γ x₀

theorem actmStackedMeasurementMap_def {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) :
    actmStackedMeasurementMap H C u N γ =
      stackedMeasurementMap (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
        (fun _ ↦ actmNonlinMap H) u N γ := by rfl

@[simp, grind =]
theorem actmStackedMeasurementMap_apply {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) (ti : Fin N × p) :
    actmStackedMeasurementMap H C u N γ x₀ ti =
      sensorOutput C γ
        (nonlinearStateRollout (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
          (fun _ ↦ actmNonlinMap H) x₀ u ti.1.val) ti.2 :=
  stackedMeasurementMap_apply _ _ _ C _ u N γ x₀ ti

/-- On any well-posed highway `H`, each coordinate `(t, i)` of `actmStackedMeasurementMap` equals
channel `i` of `sensorOutput C γ` evaluated along the direct ACTM rollout `actmRollout H x₀ u`. -/
theorem actmStackedMeasurementMap_eq_sensorOutput {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    {H : ActmHighway m} (hH : H.IsWellPosed) (C : Matrix p (ActmStateIdx m) ℝ)
    (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ) (x₀ : ActmState m) (ti : Fin N × p) :
    actmStackedMeasurementMap H C u N γ x₀ ti =
      sensorOutput C γ (actmRollout H x₀ u ti.1.val) ti.2 := by
  rw [actmStackedMeasurementMap_apply, ← actmRollout_eq_nonlinearStateRollout hH x₀ u]

/-- Analytical $N$-step observability Jacobian $J_w(\gamma, x_0)$ of the ACTM highway dynamics
formed from `actmLinearMatrix H`, `actmNonlinDistMatrix H`, and `actmNonlinJacobian H`. -/
noncomputable def actmObsJacobian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) : Matrix (Fin N × p) (ActmStateIdx m) ℝ :=
  nonlinearObsJacobian (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
    (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N γ x₀

theorem actmObsJacobian_def {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    actmObsJacobian H C u N γ x₀ =
      nonlinearObsJacobian (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
        (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N γ x₀ := by rfl

@[simp, grind =]
theorem actmObsJacobian_apply {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) (ti : Fin N × p) (j : ActmStateIdx m) :
    actmObsJacobian H C u N γ x₀ ti j =
      ((sensorSelectionMatrix γ * C) *
        stateSensitivityMatrix (actmLinearMatrix H) (actmNonlinDistMatrix H)
          (fun _ ↦ actmNonlinJacobian H)
          (nonlinearStateRollout (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
            (fun _ ↦ actmNonlinMap H) x₀ u) u ti.1.val) ti.2 j :=
  nonlinearObsJacobian_apply _ _ _ C _ _ u N γ x₀ ti j

/-- Analytical $N$-step nonlinear observability Gramian
$W_o(\gamma, x_0) = J_w(\gamma, x_0)^\top J_w(\gamma, x_0)$ of the ACTM highway dynamics. -/
noncomputable def actmObsGramian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) : Matrix (ActmStateIdx m) (ActmStateIdx m) ℝ :=
  nonlinearObsGramian (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
    (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N γ x₀

theorem actmObsGramian_def {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    actmObsGramian H C u N γ x₀ =
      nonlinearObsGramian (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
        (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N γ x₀ := by rfl

/-- Gram factorization `actmObsGramian H C u N γ x₀ = Jᵀ * J` in terms of `actmObsJacobian`. -/
theorem actmObsGramian_eq_transpose_mul_self {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    actmObsGramian H C u N γ x₀ =
      (actmObsJacobian H C u N γ x₀)ᵀ * actmObsJacobian H C u N γ x₀ :=
  nonlinearObsGramian_def _ _ _ C _ _ u N γ x₀

@[simp]
theorem transpose_actmObsGramian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    (actmObsGramian H C u N γ x₀)ᵀ = actmObsGramian H C u N γ x₀ :=
  transpose_nonlinearObsGramian _ _ _ C _ _ u N γ x₀

/-- Positive semidefiniteness of `actmObsGramian`. -/
theorem posSemidef_actmObsGramian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    (actmObsGramian H C u N γ x₀).PosSemidef :=
  posSemidef_nonlinearObsGramian _ _ _ C _ _ u N γ x₀

/-- Rank characterization: `actmObsGramian` is positive definite if and only if
`actmObsJacobian` has trivial kernel. -/
theorem posDef_actmObsGramian_iff_ker_eq_bot {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (γ : p → ℝ) (x₀ : ActmState m) :
    (actmObsGramian H C u N γ x₀).PosDef ↔
      LinearMap.ker (actmObsJacobian H C u N γ x₀).mulVecLin = ⊥ :=
  posDef_nonlinearObsGramian_iff_ker_eq_bot _ _ _ C _ _ u N γ x₀

/-- Replacing `(C, γ)` with the active-sensor matrix `(reducedSensorMatrix C γ, 1)` preserves
`actmObsGramian` for every binary configuration `γ`. -/
theorem actmObsGramian_reducedSensorMatrix {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    {γ : p → ℝ} [Fintype {i : p // γ i ≠ 0}] (H : ActmHighway m)
    (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ) (x₀ : ActmState m)
    (hγ : IsBinarySensorConfig γ) :
    actmObsGramian H (reducedSensorMatrix C γ) u N (fun _ ↦ 1) x₀ =
      actmObsGramian H C u N γ x₀ :=
  nonlinearObsGramian_reducedSensorMatrix _ _ _ C _ _ u N x₀ hγ

/-- Monotonicity of `(actmObsGramian H C u N γ x₀).trace` in the observation horizon `N`. -/
theorem trace_actmObsGramian_mono {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (γ : p → ℝ) (x₀ : ActmState m) :
    (actmObsGramian H C u N₁ γ x₀).trace ≤ (actmObsGramian H C u N₂ γ x₀).trace :=
  trace_nonlinearObsGramian_mono _ _ _ C _ _ u hN γ x₀

/-- Monotonicity of `(actmObsGramian H C u N γ x₀).det` in the observation horizon `N`. -/
theorem det_actmObsGramian_mono {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (γ : p → ℝ) (x₀ : ActmState m) :
    (actmObsGramian H C u N₁ γ x₀).det ≤ (actmObsGramian H C u N₂ γ x₀).det :=
  det_nonlinearObsGramian_mono _ _ _ C _ _ u hN γ x₀

/-! ### 2. Local $C^1$ Identifiability, Global Continuity, Least Squares, and Trace Modularity -/

/-- Smoothness of `actmStackedMeasurementMap H C u N γ` at `x₀` whenever all states visited along
the $N$-step rollout `actmRollout H x₀ u` lie in the open smooth locus `IsActmSmoothPoint`. -/
theorem contDiffAt_actmStackedMeasurementMap {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    {H : ActmHighway m} (hH : H.IsWellPosed) (C : Matrix p (ActmStateIdx m) ℝ)
    (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ) {x₀ : ActmState m}
    (hs : ∀ t < N, IsActmSmoothPoint H (actmRollout H x₀ u t) (u t)) :
    ContDiffAt ℝ 1 (actmStackedMeasurementMap H C u N γ) x₀ := by
  rw [actmStackedMeasurementMap_def]
  refine contDiffAt_stackedMeasurementMap _ _ _ C _ u N γ x₀ fun t ht ↦ ?_
  rw [← actmRollout_eq_nonlinearStateRollout hH x₀ u]
  exact contDiffAt_actmNonlinMap hH (hs t ht)

/-- Exact Fréchet derivative `euclidCLMOfMatrix (actmObsJacobian H C u N γ x₀)` of
`actmStackedMeasurementMap` at `x₀` along a smooth $N$-step rollout. -/
theorem hasFDerivAt_actmStackedMeasurementMap {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    {H : ActmHighway m} (hH : H.IsWellPosed) (C : Matrix p (ActmStateIdx m) ℝ)
    (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ) {x₀ : ActmState m}
    (hs : ∀ t < N, IsActmSmoothPoint H (actmRollout H x₀ u t) (u t)) :
    HasFDerivAt (actmStackedMeasurementMap H C u N γ)
      (euclidCLMOfMatrix (actmObsJacobian H C u N γ x₀)) x₀ := by
  rw [actmStackedMeasurementMap_def, actmObsJacobian_def]
  refine hasFDerivAt_stackedMeasurementMap _ _ _ C _ _ u N γ x₀ fun t ht ↦ ?_
  rw [← actmRollout_eq_nonlinearStateRollout hH x₀ u]
  exact hasFDerivAt_actmNonlinMap hH (hs t ht)

/-- End-to-end ACTM local $C^1$ initial-density identifiability: on any well-posed highway `H`, if
the $N$-step rollout from `x₀` under `u` stays in `IsActmSmoothPoint` for `t < N` and
`actmObsGramian H C u N γ x₀` is positive definite, then `actmStackedMeasurementMap H C u N γ` is
$C^1$ at `x₀` with Fréchet derivative `actmObsJacobian` and is locally injective around `x₀`. -/
theorem exists_nhds_injOn_actmStackedMeasurementMap_of_posDef {m : ℕ} {p : Type*}
    [Fintype p] [DecidableEq p] {H : ActmHighway m} (hH : H.IsWellPosed)
    (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ)
    {x₀ : ActmState m} (hs : ∀ t < N, IsActmSmoothPoint H (actmRollout H x₀ u t) (u t))
    (hW : (actmObsGramian H C u N γ x₀).PosDef) :
    ContDiffAt ℝ 1 (actmStackedMeasurementMap H C u N γ) x₀ ∧
      HasFDerivAt (actmStackedMeasurementMap H C u N γ)
        (euclidCLMOfMatrix (actmObsJacobian H C u N γ x₀)) x₀ ∧
      ∃ U ∈ 𝓝 x₀, Set.InjOn (actmStackedMeasurementMap H C u N γ) U := by
  have hdiff := contDiffAt_actmStackedMeasurementMap hH C u N γ hs
  have hfderiv := hasFDerivAt_actmStackedMeasurementMap hH C u N γ hs
  refine ⟨hdiff, hfderiv, ?_⟩
  rw [actmStackedMeasurementMap_def] at hdiff hfderiv ⊢
  rw [actmObsJacobian_def] at hfderiv
  rw [actmObsGramian_def] at hW
  exact exists_nhds_injOn_stackedMeasurementMap_of_posDef _ _ _ C _ _ u N γ x₀ hdiff hfderiv hW

/-- Global continuity of the $k$-step ACTM state rollout `x₀ ↦ actmRollout H x₀ u k` across all
initial states (including across piecewise-linear fundamental-diagram and merge/diverge kinks). -/
theorem continuous_actmRollout {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (u : ℕ → ActmInput m) (k : ℕ) :
    Continuous (fun x₀ : ActmState m ↦ actmRollout H x₀ u k) := by
  induction k with
  | zero =>
    simpa only [actmRollout_zero] using (continuous_id' : Continuous fun x₀ : ActmState m ↦ x₀)
  | succ k ih =>
    have hcomp := (continuous_actmNextState hH).comp (ih.prodMk (continuous_const (y := u k)))
    simpa only [Function.comp_def, actmRollout_succ] using hcomp

/-- Unconditional global continuity of `actmStackedMeasurementMap H C u N γ` on `ActmState m` for
any well-posed highway `H`, valid across all smooth and non-smooth traffic regimes. -/
theorem continuous_actmStackedMeasurementMap {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    {H : ActmHighway m} (hH : H.IsWellPosed) (C : Matrix p (ActmStateIdx m) ℝ)
    (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ) :
    Continuous (actmStackedMeasurementMap H C u N γ) := by
  have hpi : Continuous (fun (x₀ : ActmState m) (ti : Fin N × p) ↦
      actmStackedMeasurementMap H C u N γ x₀ ti) := by
    refine continuous_pi fun ⟨t, i⟩ ↦ ?_
    have heq : (fun x₀ : ActmState m ↦ actmStackedMeasurementMap H C u N γ x₀ (t, i)) =
        fun x₀ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : p ↦ ℝ) i
          (euclidCLMOfMatrix (sensorSelectionMatrix γ * C) (actmRollout H x₀ u t.val)) := by
      funext x₀
      rw [actmStackedMeasurementMap_eq_sensorOutput hH]
      change (sensorOutput C γ (actmRollout H x₀ u t.val)).ofLp i =
        (euclidCLMOfMatrix (sensorSelectionMatrix γ * C) (actmRollout H x₀ u t.val)).ofLp i
      rw [ofLp_sensorOutput, ofLp_euclidCLMOfMatrix_apply]
    rw [heq]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : p ↦ ℝ) i).continuous.comp
      ((euclidCLMOfMatrix (sensorSelectionMatrix γ * C)).continuous.comp
        (continuous_actmRollout hH u t.val))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × p ↦ ℝ)).symm.continuous.comp hpi

/-- Global attainment of the ACTM nonlinear least-squares initial-density estimation objective on
the compact physical operating box `actmStateRegion H = [0, H.rhom]^n` for any well-posed highway
`H`, requiring no smoothness assumptions. -/
theorem exists_isMinOn_actmInitStateLeastSquares_stateRegion {m : ℕ} {p : Type*}
    [Fintype p] [DecidableEq p] {H : ActmHighway m} (hH : H.IsWellPosed)
    (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ) (γ : p → ℝ)
    (yTilde : EuclideanSpace ℝ (Fin N × p)) :
    ∃ xStar ∈ actmStateRegion H,
      IsMinOn (initStateLeastSquaresObj yTilde (actmStackedMeasurementMap H C u N γ))
        (actmStateRegion H) xStar := by
  rw [actmStateRegion_def]
  exact exists_isMinOn_initStateLeastSquaresObj_box yTilde
    (actmStackedMeasurementMap H C u N γ) hH.rhom_pos.le
    (continuous_actmStackedMeasurementMap hH C u N γ).continuousOn

/-- Exact noiseless initial-density recovery on `actmStateRegion H` whenever
`actmStackedMeasurementMap H C u N γ` is injective on `actmStateRegion H`. -/
theorem unique_isMinOn_actmInitStateLeastSquares_stateRegion {m : ℕ} {p : Type*}
    [Fintype p] [DecidableEq p] {H : ActmHighway m} {C : Matrix p (ActmStateIdx m) ℝ}
    {u : ℕ → ActmInput m} {N : ℕ} {γ : p → ℝ} {x₀ : ActmState m}
    (hx₀ : x₀ ∈ actmStateRegion H)
    (hinj : Set.InjOn (actmStackedMeasurementMap H C u N γ) (actmStateRegion H)) :
    (∀ x, (x ∈ actmStateRegion H ∧
        IsMinOn (initStateLeastSquaresObj (actmStackedMeasurementMap H C u N γ x₀)
          (actmStackedMeasurementMap H C u N γ)) (actmStateRegion H) x) ↔ x = x₀) ∧
      relativeInitError x₀ x₀ = 0 := by
  rw [actmStateRegion_def] at hx₀ hinj ⊢
  exact unique_isMinOn_initStateLeastSquaresObj_box hx₀ hinj

/-- Per-sensor Euclidean sensitivity energy weight contributing additively to the trace of
`actmObsGramian`. -/
noncomputable def actmSensorTraceWeight {m : ℕ} {p : Type*}
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) (i : p) : ℝ :=
  sensorChannelTraceWeight (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
    (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N x₀ i

theorem actmSensorTraceWeight_def {m : ℕ} {p : Type*}
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) :
    actmSensorTraceWeight H C u N x₀ =
      sensorChannelTraceWeight (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) C
        (fun _ ↦ actmNonlinMap H) (fun _ ↦ actmNonlinJacobian H) u N x₀ := by rfl

@[simp, grind =]
theorem actmSensorTraceWeight_apply {m : ℕ} {p : Type*}
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) (i : p) :
    actmSensorTraceWeight H C u N x₀ i =
      ∑ k ∈ Finset.range N, ∑ j : ActmStateIdx m,
        ((C * stateSensitivityMatrix (actmLinearMatrix H) (actmNonlinDistMatrix H)
          (fun _ ↦ actmNonlinJacobian H)
          (nonlinearStateRollout (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
            (fun _ ↦ actmNonlinMap H) x₀ u) u k) i j) ^ 2 :=
  sensorChannelTraceWeight_apply _ _ _ C _ _ u N x₀ i

/-- Nonnegativity of every ACTM per-sensor trace weight `actmSensorTraceWeight`. -/
theorem actmSensorTraceWeight_nonneg {m : ℕ} {p : Type*}
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) (i : p) :
    0 ≤ actmSensorTraceWeight H C u N x₀ i :=
  sensorChannelTraceWeight_nonneg _ _ _ C _ _ u N x₀ i

/-- Exact modularity (`IsModularSetFun`) of the ACTM Gramian trace set function
`S ↦ (actmObsGramian H C u N (indicatorSensorConfig S) x₀).trace`. -/
theorem isModularSetFun_trace_actmObsGramian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) :
    IsModularSetFun (fun S : Finset p ↦
      (actmObsGramian H C u N (indicatorSensorConfig S) x₀).trace) :=
  isModularSetFun_trace_nonlinearObsGramian _ _ _ C _ _ u N x₀

/-- Submodularity (`TauCeti.IsSubmodular`) of the ACTM Gramian trace set function
`S ↦ (actmObsGramian H C u N (indicatorSensorConfig S) x₀).trace`. -/
theorem isSubmodular_trace_actmObsGramian {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (x₀ : ActmState m) :
    TauCeti.IsSubmodular (fun S : Finset p ↦
      (actmObsGramian H C u N (indicatorSensorConfig S) x₀).trace) :=
  isSubmodular_trace_nonlinearObsGramian _ _ _ C _ _ u N x₀

/-- Exact nested greedy optimality for ACTM trace sensor placement: sorting candidate sensors
nonincreasingly by `actmSensorTraceWeight` yields prefix sets `greedySensorPrefix perm r` that
globally maximize `(actmObsGramian H C u N (indicatorSensorConfig S) xHat₀).trace` among all
subsets `S` of cardinality `r`. -/
theorem trace_actmObsGramian_le_greedySensorPrefix {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (H : ActmHighway m) (C : Matrix p (ActmStateIdx m) ℝ) (u : ℕ → ActmInput m) (N : ℕ)
    (xHat₀ : ActmState m) {perm : Fin (Fintype.card p) ≃ p}
    (hperm : Antitone (actmSensorTraceWeight H C u N xHat₀ ∘ perm))
    {r : ℕ} (hr : r ≤ Fintype.card p) {S : Finset p} (hS : S.card = r) :
    (actmObsGramian H C u N (indicatorSensorConfig S) xHat₀).trace ≤
      (actmObsGramian H C u N (indicatorSensorConfig (greedySensorPrefix perm r)) xHat₀).trace :=
  trace_nonlinearObsGramian_le_greedySensorPrefix _ _ _ C _ _ u N xHat₀ hperm hr hS

/-! ### 3. End-to-End ACTM Robust $\mathcal{L}_{\infty}$ Luenberger Observer Synthesis -/

/-- Disturbed discrete-time ACTM state trajectory generated directly from `actmNextState H` and
additive process disturbance `Bw *ᵥ (w k).ofLp`. -/
noncomputable def actmDisturbedRollout {m : ℕ} {q : Type*} [Fintype q]
    (H : ActmHighway m) (Bw : Matrix (ActmStateIdx m) q ℝ)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) (w : ℕ → EuclideanSpace ℝ q) :
    ℕ → ActmState m
  | 0 => x₀
  | k + 1 =>
    actmNextState H (actmDisturbedRollout H Bw x₀ u w k) (u k) +
      WithLp.toLp 2 (Bw *ᵥ (w k).ofLp)

theorem actmDisturbedRollout_def {m : ℕ} {q : Type*} [Fintype q]
    (H : ActmHighway m) (Bw : Matrix (ActmStateIdx m) q ℝ)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) (w : ℕ → EuclideanSpace ℝ q) :
    actmDisturbedRollout H Bw x₀ u w =
      Nat.rec x₀ (fun k xk ↦ actmNextState H xk (u k) + WithLp.toLp 2 (Bw *ᵥ (w k).ofLp)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [actmDisturbedRollout, ih]

@[simp, grind =]
theorem actmDisturbedRollout_zero {m : ℕ} {q : Type*} [Fintype q]
    (H : ActmHighway m) (Bw : Matrix (ActmStateIdx m) q ℝ)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) (w : ℕ → EuclideanSpace ℝ q) :
    actmDisturbedRollout H Bw x₀ u w 0 = x₀ := by rfl

@[simp, grind =]
theorem actmDisturbedRollout_succ {m : ℕ} {q : Type*} [Fintype q]
    (H : ActmHighway m) (Bw : Matrix (ActmStateIdx m) q ℝ)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) (w : ℕ → EuclideanSpace ℝ q) (k : ℕ) :
    actmDisturbedRollout H Bw x₀ u w (k + 1) =
      actmNextState H (actmDisturbedRollout H Bw x₀ u w k) (u k) +
        WithLp.toLp 2 (Bw *ᵥ (w k).ofLp) := by rfl

/-- Exact trajectory equivalence between `actmDisturbedRollout` and `disturbedPlantRollout` on any
well-posed highway `H`. -/
theorem actmDisturbedRollout_eq_disturbedPlantRollout {m : ℕ} {q : Type*} [Fintype q]
    {H : ActmHighway m} (hH : H.IsWellPosed) (Bw : Matrix (ActmStateIdx m) q ℝ)
    (x₀ : ActmState m) (u : ℕ → ActmInput m) (w : ℕ → EuclideanSpace ℝ q) :
    actmDisturbedRollout H Bw x₀ u w =
      disturbedPlantRollout (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H) Bw
        (actmNonlinMap H) x₀ u w := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [actmDisturbedRollout_succ, disturbedPlantRollout_succ, ih,
      actmNextState_eq_stateSpace hH, disturbedPlantStep_def]
    ext idx
    simp

/-- End-to-end ACTM robust $\mathcal{L}_{\infty}$ Luenberger state-observer guarantee: on any
well-posed stretched highway `H`, combining the exact compact state-space representation, the
analytical Lipschitz bound `isUniformStateLipschitz_actmNonlinMap hH` with constant
`actmLipschitzConst H`, and bilinear-matrix-inequality feasibility yields the
$\mathcal{L}_{\infty}$ performance bound of level $\sqrt{\mu_0 \mu_1 + \mu_2}$ for the Luenberger
observer with gain $L = P^{-1} Y$. -/
theorem actm_lInfty_observer_of_bmi {m : ℕ} {p q z : Type*}
    [Fintype p] [Fintype q] [Fintype z] [DecidableEq q] [DecidableEq z]
    {H : ActmHighway m} (hH : H.IsWellPosed)
    {Bw : Matrix (ActmStateIdx m) q ℝ} {Ctilde : Matrix p (ActmStateIdx m) ℝ}
    {Dw : Matrix p q ℝ} {Z : Matrix z (ActmStateIdx m) ℝ}
    {P : Matrix (ActmStateIdx m) (ActmStateIdx m) ℝ} {Y : Matrix (ActmStateIdx m) p ℝ}
    {ε α μ₀ μ₁ μ₂ : ℝ} {x₀ xHat₀ : ActmState m} {u : ℕ → ActmInput m}
    {w : ℕ → EuclideanSpace ℝ q}
    (hw : IsBoundedDisturbance w) (hP : P.PosDef)
    (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef
      (observerBmiMatrix1 (actmLinearMatrix H) (actmNonlinDistMatrix H) Bw Ctilde Dw
        (actmLipschitzConst H) P Y ε α μ₀))
    (hbmi2 : IsLoewnerNegSemidef (observerBmiMatrix2 q Z P μ₁ μ₂)) :
    let x := actmDisturbedRollout H Bw x₀ u w
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) (w k)
    let xHat := discreteLuenbergerRollout (actmLinearMatrix H) (actmNonlinDistMatrix H)
      (actmInputMatrix H) Ctilde (P⁻¹ * Y) (actmNonlinMap H) xHat₀ u y
    let e := observerEstError x xHat
    IsDiscreteLInftyPerfBound e (observerPerfOutput Z e) w (Real.sqrt (μ₀ * μ₁ + μ₂)) := by
  dsimp only
  rw [actmDisturbedRollout_eq_disturbedPlantRollout hH]
  exact lInfty_observer_of_bmi_global (isUniformStateLipschitz_actmNonlinMap hH)
    hw hP hε hμ₀ hμ₁ hμ₂ hα hbmi1 hbmi2

/-- Disturbance-free (`w = 0`) exponential decay and asymptotic convergence to zero of the ACTM
Luenberger state-estimation error on any well-posed stretched highway `H` under
`observerBmiMatrix1 ≼ 0`. -/
theorem actm_lInfty_observer_tendsto_zero_of_bmi {m : ℕ} {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq q]
    {H : ActmHighway m} (hH : H.IsWellPosed)
    {Bw : Matrix (ActmStateIdx m) q ℝ} {Ctilde : Matrix p (ActmStateIdx m) ℝ}
    {Dw : Matrix p q ℝ} {P : Matrix (ActmStateIdx m) (ActmStateIdx m) ℝ}
    {Y : Matrix (ActmStateIdx m) p ℝ} {ε α μ₀ : ℝ}
    {x₀ xHat₀ : ActmState m} {u : ℕ → ActmInput m}
    (hP : P.PosDef) (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ₀) (hα : 0 < α)
    (hbmi1 : IsLoewnerNegSemidef
      (observerBmiMatrix1 (actmLinearMatrix H) (actmNonlinDistMatrix H) Bw Ctilde Dw
        (actmLipschitzConst H) P Y ε α μ₀)) :
    let x := actmDisturbedRollout H Bw x₀ u 0
    let y := fun k ↦ disturbedPlantOutput Ctilde Dw (x k) 0
    let xHat := discreteLuenbergerRollout (actmLinearMatrix H) (actmNonlinDistMatrix H)
      (actmInputMatrix H) Ctilde (P⁻¹ * Y) (actmNonlinMap H) xHat₀ u y
    let e := observerEstError x xHat
    (∃ C ≥ 0, ∀ k, ‖e k‖ ≤ C * (Real.sqrt (1 - α)) ^ k) ∧ Tendsto e atTop (nhds 0) := by
  dsimp only
  rw [actmDisturbedRollout_eq_disturbedPlantRollout hH]
  exact lInfty_observer_tendsto_zero_of_bmi_global (isUniformStateLipschitz_actmNonlinMap hH)
    hP hε hμ₀ hα hbmi1

/-! ### 4. Intended-Domain Witness 1: Sub-Full Sensor Observability on `benchmarkHighway4` -/

section BenchmarkHighway4Witness

private lemma sum_fin1 (g : Fin 1 → ℝ) : ∑ i : Fin 1, g i = g 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]

private lemma sum_fin4 (g : ActmMainlineIdx 1 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero, ← add_assoc]
  rfl

private lemma forall_mainlineIdx1 {P : ActmMainlineIdx 1 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := fun i ↦ by
  fin_cases i <;> assumption

private lemma hwy4_idx0 : noRampMainlineIdx (m := 1) 0 = 0 := rfl
private lemma hwy4_idx1 : onRampMainlineIdx (m := 1) 0 = 1 := rfl
private lemma hwy4_idx2 : offRampMainlineIdx (m := 1) 0 = 2 := rfl
private lemma hwy4_idxLast : noRampMainlineIdx (m := 1) (Fin.last 1) = 3 := rfl

private noncomputable def hwy4EqState : ActmState 1 :=
  let c := (benchmarkHighway4 1).rhoc / 10
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl i =>
      if i.val = 0 then c else if i.val = 1 then 2 * c
      else if i.val = 2 then 2 * c else (8 / 5) * c
    | Sum.inr (Sum.inl _) => c
    | Sum.inr (Sum.inr _) => (2 / 5) * c

private noncomputable def hwy4EqInput : ActmInput 1 :=
  let H := benchmarkHighway4 1
  let c := H.rhoc / 10
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl 0 => H.vf * c
    | Sum.inl _ => (1 / 2) * (H.vf * H.rhoc)
    | Sum.inr (Sum.inl _) => H.vf * c
    | Sum.inr (Sum.inr _) => (1 / 2) * (H.vf * H.rhoc)

private noncomputable def hwy4FreeFlowMatrix : Matrix (ActmStateIdx 1) (ActmStateIdx 1) ℝ :=
  let lam : ℝ := 13 / 180
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl 0, Sum.inl 0 => 1 - lam
    | Sum.inl 1, Sum.inl 1 => 1 - lam
    | Sum.inl 1, Sum.inl 0 => lam
    | Sum.inl 1, Sum.inr (Sum.inl 0) => lam
    | Sum.inl 2, Sum.inl 2 => 1 - lam
    | Sum.inl 2, Sum.inl 1 => lam
    | Sum.inl 3, Sum.inl 3 => 1 - lam
    | Sum.inl 3, Sum.inl 2 => (4 / 5) * lam
    | Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 0) => 1 - lam
    | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0) => 1 - lam
    | Sum.inr (Sum.inr 0), Sum.inl 2 => (1 / 5) * lam
    | _, _ => 0

private noncomputable def hwy4FreeFlowOffset : ActmState 1 :=
  let c := (benchmarkHighway4 1).rhoc / 10
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl 0 => (13 / 180) * c
    | Sum.inr (Sum.inl 0) => (13 / 180) * c
    | _ => 0

private lemma hwy4EqState_mem_freeFlowBox (idx : ActmStateIdx 1) :
    hwy4EqState idx ∈ Set.Ioo 0 ((1 / 4) * (benchmarkHighway4 1).rhoc) := by
  rcases idx with i | (q | q)
  · fin_cases i <;> simp [hwy4EqState] <;> norm_num
  · rw [Subsingleton.elim q 0]; simp [hwy4EqState]; norm_num
  · rw [Subsingleton.elim q 0]; simp [hwy4EqState]; norm_num

private lemma hwy4EqState_mem_stateRegion :
    hwy4EqState ∈ actmStateRegion (benchmarkHighway4 1) := by
  intro idx
  have hbox := hwy4EqState_mem_freeFlowBox idx
  refine ⟨hbox.1.le, hbox.2.le.trans ?_⟩
  simp only [benchmarkHighway4_rhoc, benchmarkHighway4_rhom]; norm_num

private lemma hwy4EqInput_mem_inputRegion :
    hwy4EqInput ∈ actmInputRegion (benchmarkHighway4 1) := by
  rintro (i | q | q)
  · fin_cases i <;> simp [hwy4EqInput] <;> norm_num
  · rw [Subsingleton.elim q 0]; simp [hwy4EqInput]; norm_num
  · rw [Subsingleton.elim q 0]; simp [hwy4EqInput]; norm_num

private lemma hwy4FreeFlowMatrix_mulVec (v : ActmStateIdx 1 → ℝ) :
    (hwy4FreeFlowMatrix *ᵥ v) (Sum.inl 0) = (167 / 180) * v (Sum.inl 0) ∧
      (hwy4FreeFlowMatrix *ᵥ v) (Sum.inl 1) = (167 / 180) * v (Sum.inl 1) +
        (13 / 180) * v (Sum.inl 0) + (13 / 180) * v (Sum.inr (Sum.inl 0)) ∧
      (hwy4FreeFlowMatrix *ᵥ v) (Sum.inl 2) =
        (167 / 180) * v (Sum.inl 2) + (13 / 180) * v (Sum.inl 1) ∧
      (hwy4FreeFlowMatrix *ᵥ v) (Sum.inl 3) =
        (167 / 180) * v (Sum.inl 3) + (13 / 225) * v (Sum.inl 2) ∧
      (hwy4FreeFlowMatrix *ᵥ v) (Sum.inr (Sum.inl 0)) =
        (167 / 180) * v (Sum.inr (Sum.inl 0)) ∧
      (hwy4FreeFlowMatrix *ᵥ v) (Sum.inr (Sum.inr 0)) =
        (167 / 180) * v (Sum.inr (Sum.inr 0)) + (13 / 900) * v (Sum.inl 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_fin4, sum_fin1,
      hwy4FreeFlowMatrix, Matrix.of_apply]
    ring

private lemma hwy4_freeFlow_primitives {x' : ActmState 1}
    (hx' : ∀ idx, x' idx ∈ Set.Ioo 0 ((1 / 4) * (benchmarkHighway4 1).rhoc)) :
    let H := benchmarkHighway4 1
    (∀ idx, mainlineDemandNoRamp H.vf H.rhoc (x' idx) = H.vf * x' idx) ∧
      (∀ idx, mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x' idx) = H.vf * H.rhoc) ∧
      onRampMergeFlow H.vf H.wc H.rhoc H.rhom (H.xi 0)
        (x' (Sum.inl (onRampMainlineIdx 0))) (x' (Sum.inr (Sum.inl 0))) =
        H.vf * x' (Sum.inr (Sum.inl 0)) ∧
      mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta 0)
        (x' (Sum.inl (offRampMainlineIdx 0))) (x' (Sum.inr (Sum.inr 0))) =
        (4 / 5) * (H.vf * x' (Sum.inl (offRampMainlineIdx 0))) := by
  dsimp only
  have hd : ∀ idx, mainlineDemandNoRamp (benchmarkHighway4 1).vf (benchmarkHighway4 1).rhoc
      (x' idx) = (benchmarkHighway4 1).vf * x' idx := fun idx ↦ by
    have hb := (hx' idx).2
    rw [mainlineDemandNoRamp_def, min_eq_left]
    simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb ⊢; linarith
  have hs : ∀ idx, mainlineSupplyNoRamp (benchmarkHighway4 1).wc (benchmarkHighway4 1).vf
      (benchmarkHighway4 1).rhom (benchmarkHighway4 1).rhoc (x' idx) =
      (benchmarkHighway4 1).vf * (benchmarkHighway4 1).rhoc := fun idx ↦ by
    have hb := (hx' idx).2
    rw [mainlineSupplyNoRamp_def, min_eq_right]
    simp only [benchmarkHighway4_vf, benchmarkHighway4_wc, benchmarkHighway4_rhoc,
      benchmarkHighway4_rhom] at hb ⊢
    norm_num at hb ⊢; linarith
  refine ⟨hd, hs, ?_, ?_⟩
  · have hbOn := (hx' (Sum.inr (Sum.inl 0))).2
    have hs1 := hs (Sum.inl (onRampMainlineIdx 0))
    rw [mainlineSupplyNoRamp_def] at hs1
    rw [onRampMergeFlow_eq_min_supply (by norm_num) (by norm_num), hs1, min_eq_left]
    simp only [benchmarkHighway4_vf, benchmarkHighway4_wc, benchmarkHighway4_rhoc,
      benchmarkHighway4_xi] at hbOn ⊢; linarith
  · have hb2 := (hx' (Sum.inl (offRampMainlineIdx 0))).2
    have hsOff := hs (Sum.inr (Sum.inr 0))
    rw [mainlineDemandOffRamp_def, offRampSupply_def]
    rw [mainlineSupplyNoRamp_def] at hsOff
    rw [hsOff]
    have hcap : min ((1 - (benchmarkHighway4 1).beta 0) * (benchmarkHighway4 1).vf *
          (benchmarkHighway4 1).rhoc)
        (((1 - (benchmarkHighway4 1).beta 0) / (benchmarkHighway4 1).beta 0) *
          ((benchmarkHighway4 1).vf * (benchmarkHighway4 1).rhoc)) =
        (4 / 5) * ((benchmarkHighway4 1).vf * (benchmarkHighway4 1).rhoc) := by
      simp only [benchmarkHighway4_beta, benchmarkHighway4_vf, benchmarkHighway4_rhoc]; norm_num
    rw [hcap, min_eq_left]
    · simp only [benchmarkHighway4_beta]; ring
    · simp only [benchmarkHighway4_beta, benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb2 ⊢
      linarith

private lemma actmNextState_hwy4_eq_affine {x' : ActmState 1}
    (hx' : ∀ idx, x' idx ∈ Set.Ioo 0 ((1 / 4) * (benchmarkHighway4 1).rhoc)) :
    actmNextState (benchmarkHighway4 1) x' hwy4EqInput =
      euclidCLMOfMatrix hwy4FreeFlowMatrix x' + hwy4FreeFlowOffset := by
  obtain ⟨hd, hs, hmerge, hoffDem⟩ := hwy4_freeFlow_primitives hx'
  obtain ⟨hm0, hm1, hm2, hm3, hmOn, hmOff⟩ := hwy4FreeFlowMatrix_mulVec x'.ofLp
  ext idx
  simp only [WithLp.ofLp_add, Pi.add_apply, ofLp_euclidCLMOfMatrix_apply]
  rcases idx with i | (q | q)
  · revert i; refine forall_mainlineIdx1 ?_ ?_ ?_ ?_
    · change actmNextState (benchmarkHighway4 1) x' hwy4EqInput
          (Sum.inl (noRampMainlineIdx 0)) = _
      have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [actmNextState_noRamp, actmUpstreamDemand_noRamp_zero, ← hc0,
        actmDownstreamSupply_noRamp_castSucc, hc0, actmSegSupply_noRamp, hs,
        actmSegDemand_noRamp, hd, actmSegSupply_onRamp, mainlineSupplyOnRamp_def, hs, hmerge, hm0]
      have hb0 := (hx' (Sum.inl 0)).2; have hbOn := (hx' (Sum.inr (Sum.inl 0))).2
      rw [hwy4_idx0]
      rw [min_eq_left, min_eq_left]
      · simp only [hwy4EqInput, hwy4FreeFlowOffset, WithLp.ofLp_toLp, benchmarkHighway4_vf,
          benchmarkHighway4_rhoc, benchmarkHighway4_timeStep, benchmarkHighway4_segLen]; ring
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb0 hbOn ⊢; linarith
      · simp only [hwy4EqInput, WithLp.ofLp_toLp, benchmarkHighway4_vf, benchmarkHighway4_rhoc]
        norm_num
    · change actmNextState (benchmarkHighway4 1) x' hwy4EqInput
          (Sum.inl (onRampMainlineIdx 0)) = _
      rw [actmNextState_onRamp, actmUpstreamDemand_onRamp, actmDownstreamSupply_onRamp,
        actmSegDemand_noRamp, hd, actmSegSupply_onRamp, mainlineSupplyOnRamp_def, hs, hmerge,
        actmSegDemand_onRamp, hd, actmSegSupply_offRamp, hs, hm1]
      have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [hc0, hwy4_idx0, hwy4_idx1]
      have hb0 := (hx' (Sum.inl 0)).2; have hb1 := (hx' (Sum.inl 1)).2
      have hbOn := (hx' (Sum.inr (Sum.inl 0))).2
      rw [min_eq_left, min_eq_left]
      · simp only [hwy4FreeFlowOffset, WithLp.ofLp_toLp, benchmarkHighway4_vf,
          benchmarkHighway4_timeStep, benchmarkHighway4_segLen]; ring
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb1 ⊢; linarith
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb0 hbOn ⊢; linarith
    · change actmNextState (benchmarkHighway4 1) x' hwy4EqInput
          (Sum.inl (offRampMainlineIdx 0)) = _
      rw [actmNextState_offRamp, actmUpstreamDemand_offRamp, actmDownstreamSupply_offRamp,
        actmSegDemand_onRamp, hd, actmSegSupply_offRamp, hs, actmSegDemand_offRamp, hoffDem,
        actmSegSupply_noRamp, hs, hm2, hwy4_idx1, hwy4_idx2]
      have hb1 := (hx' (Sum.inl 1)).2; have hb2 := (hx' (Sum.inl 2)).2
      rw [min_eq_left, min_eq_left]
      · simp only [hwy4FreeFlowOffset, WithLp.ofLp_toLp, ActmHighway.barBeta_apply,
          benchmarkHighway4_beta, benchmarkHighway4_vf, benchmarkHighway4_timeStep,
          benchmarkHighway4_segLen]; ring
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb2 ⊢; linarith
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb1 ⊢; linarith
    · change actmNextState (benchmarkHighway4 1) x' hwy4EqInput
          (Sum.inl (noRampMainlineIdx (Fin.last 1))) = _
      have hs0 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [actmNextState_noRamp, ← hs0, actmUpstreamDemand_noRamp_succ, hs0,
        actmDownstreamSupply_noRamp_last, actmSegDemand_offRamp, hoffDem, actmSegSupply_noRamp,
        hs, actmSegDemand_noRamp, hd, hm3, hwy4_idx2, hwy4_idxLast]
      have hb2 := (hx' (Sum.inl 2)).2; have hb3 := (hx' (Sum.inl 3)).2
      rw [min_eq_left, min_eq_left]
      · simp only [hwy4FreeFlowOffset, WithLp.ofLp_toLp, benchmarkHighway4_vf,
          benchmarkHighway4_timeStep, benchmarkHighway4_segLen]; ring
      · simp only [hwy4EqInput, WithLp.ofLp_toLp, benchmarkHighway4_vf, benchmarkHighway4_rhoc,
          Fin.isValue] at hb3 ⊢; linarith
      · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb2 ⊢; linarith
  · rw [Subsingleton.elim q 0, actmNextState_onRampCell, onRampInflow_def, hs, hmerge, hmOn,
      min_eq_right]
    · simp only [hwy4EqInput, hwy4FreeFlowOffset, WithLp.ofLp_toLp, benchmarkHighway4_vf,
        benchmarkHighway4_rhoc, benchmarkHighway4_timeStep, benchmarkHighway4_segLen]; ring
    · simp only [hwy4EqInput, WithLp.ofLp_toLp, benchmarkHighway4_vf, benchmarkHighway4_rhoc]
      norm_num
  · rw [Subsingleton.elim q 0, actmNextState_offRampCell, actmDownstreamSupply_offRamp,
      actmSegDemand_offRamp, hoffDem, actmSegSupply_noRamp, hs, offRampOutflow_def, hd, hmOff,
      hwy4_idx2]
    have hb2 := (hx' (Sum.inl 2)).2; have hbOff := (hx' (Sum.inr (Sum.inr 0))).2
    rw [min_eq_left, min_eq_left]
    · simp only [hwy4FreeFlowOffset, WithLp.ofLp_toLp, ActmHighway.barBeta_apply,
        benchmarkHighway4_beta, benchmarkHighway4_vf, benchmarkHighway4_timeStep,
        benchmarkHighway4_segLen]; ring
    · simp only [hwy4EqInput, WithLp.ofLp_toLp, benchmarkHighway4_vf,
        benchmarkHighway4_rhoc] at hbOff ⊢; linarith
    · simp only [benchmarkHighway4_vf, benchmarkHighway4_rhoc] at hb2 ⊢; linarith

private lemma actmNextState_hwy4EqState :
    actmNextState (benchmarkHighway4 1) hwy4EqState hwy4EqInput = hwy4EqState := by
  rw [actmNextState_hwy4_eq_affine hwy4EqState_mem_freeFlowBox]
  obtain ⟨hm0, hm1, hm2, hm3, hmOn, hmOff⟩ := hwy4FreeFlowMatrix_mulVec hwy4EqState.ofLp
  ext idx
  simp only [WithLp.ofLp_add, Pi.add_apply, ofLp_euclidCLMOfMatrix_apply]
  rcases idx with i | (q | q)
  · revert i; refine forall_mainlineIdx1 ?_ ?_ ?_ ?_
    · rw [hm0]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring
    · rw [hm1]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring
    · rw [hm2]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring
    · rw [hm3]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring
  · rw [Subsingleton.elim q 0, hmOn]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring
  · rw [Subsingleton.elim q 0, hmOff]; simp [hwy4EqState, hwy4FreeFlowOffset]; ring

private lemma actmRollout_hwy4EqState (t : ℕ) :
    actmRollout (benchmarkHighway4 1) hwy4EqState (fun _ ↦ hwy4EqInput) t = hwy4EqState := by
  induction t with
  | zero => simp
  | succ t ih => rw [actmRollout_succ, ih, actmNextState_hwy4EqState]

private lemma isActmSmoothPoint_hwy4EqState :
    IsActmSmoothPoint (benchmarkHighway4 1) hwy4EqState hwy4EqInput := by
  obtain ⟨hd, hs, hmerge, hoffDem⟩ := hwy4_freeFlow_primitives hwy4EqState_mem_freeFlowBox
  rw [isActmSmoothPoint_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hwy4EqState] <;> norm_num
  · intro i; fin_cases i <;> simp [hwy4EqState] <;> norm_num
  · intro q; rw [Subsingleton.elim q 0]; simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0]; simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0]
    have hs1 := hs (Sum.inl (onRampMainlineIdx 0))
    rw [mainlineSupplyNoRamp_def] at hs1; rw [hs1]; simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0]
    have hd2 := hd (Sum.inl (offRampMainlineIdx 0))
    rw [mainlineDemandNoRamp_def] at hd2; rw [hd2, hwy4_idx2]; simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0]
    have hd2 := hd (Sum.inl (offRampMainlineIdx 0))
    rw [mainlineDemandNoRamp_def] at hd2
    rw [hd2, hwy4_idx2]; simp [hwy4EqState, ActmHighway.barBeta_apply]; norm_num
  · rw [actmSegSupply_noRamp, hs]; simp [hwy4EqInput]; norm_num
  · rw [actmSegDemand_noRamp, hd, hwy4_idxLast]; simp [hwy4EqState, hwy4EqInput]; norm_num
  · intro q; rw [Subsingleton.elim q 0]
    have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [actmSegDemand_noRamp, hd, hc0, hwy4_idx0, actmSegSupply_onRamp,
      mainlineSupplyOnRamp_def, hs, hmerge]
    simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0, actmSegDemand_onRamp, hd, hwy4_idx1,
      actmSegSupply_offRamp, hs]
    simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0, actmSegDemand_offRamp, hoffDem, hwy4_idx2,
      actmSegSupply_noRamp, hs]
    simp [hwy4EqState]; norm_num
  · intro q; rw [Subsingleton.elim q 0, hs]; simp [hwy4EqInput]; norm_num
  · intro q; rw [Subsingleton.elim q 0, hd]; simp [hwy4EqState, hwy4EqInput]; norm_num

private lemma hwy4_stepJacobian_mulVec (v : ActmStateIdx 1 → ℝ) :
    let H := benchmarkHighway4 1
    ((actmLinearMatrix H +
        actmNonlinDistMatrix H * actmNonlinJacobian H hwy4EqState hwy4EqInput) *ᵥ v) =
      hwy4FreeFlowMatrix *ᵥ v := by
  dsimp only
  let H := benchmarkHighway4 1
  have hH : H.IsWellPosed := isWellPosed_benchmarkHighway4 ⟨by norm_num, le_rfl⟩
  have hU_open : IsOpen {x' : ActmState 1 | ∀ idx, x' idx ∈ Set.Ioo 0 ((1 / 4) * H.rhoc)} := by
    have heq : {x' : ActmState 1 | ∀ idx, x' idx ∈ Set.Ioo 0 ((1 / 4) * H.rhoc)} =
        ⋂ idx : ActmStateIdx 1,
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ActmStateIdx 1 ↦ ℝ) idx) ⁻¹'
            Set.Ioo 0 ((1 / 4) * H.rhoc) := by ext x'; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun idx ↦
      isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ActmStateIdx 1 ↦ ℝ) idx).continuous
  have hev : (fun x' ↦ actmNextState H x' hwy4EqInput) =ᶠ[𝓝 hwy4EqState]
      fun x' ↦ euclidCLMOfMatrix hwy4FreeFlowMatrix x' + hwy4FreeFlowOffset :=
    Filter.eventually_of_mem (hU_open.mem_nhds hwy4EqState_mem_freeFlowBox)
      fun _ hx' ↦ actmNextState_hwy4_eq_affine hx'
  have hfderiv_aff : HasFDerivAt (fun x' ↦ actmNextState H x' hwy4EqInput)
      (euclidCLMOfMatrix hwy4FreeFlowMatrix) hwy4EqState :=
    (((euclidCLMOfMatrix hwy4FreeFlowMatrix).hasFDerivAt).add_const
      hwy4FreeFlowOffset).congr_of_eventuallyEq hev
  have hfderiv_actm := hasFDerivAt_actmNextState hH isActmSmoothPoint_hwy4EqState
  have hclm := congrArg WithLp.ofLp (congrArg (fun L ↦ L (WithLp.toLp 2 v))
    (hfderiv_actm.unique hfderiv_aff))
  simpa only [ofLp_euclidCLMOfMatrix_apply, WithLp.ofLp_toLp] using hclm

/-- Intended-domain ACTM observability witness on the 6-cell stretched highway
`benchmarkHighway4 1` (4 mainline segments, 1 on-ramp, 1 off-ramp): there exist a steady free-flow
state `x₀ ∈ actmStateRegion H`, constant admissible boundary inputs `u₀ ∈ actmInputRegion H`, and
a strictly sub-full 3-sensor subset `S` (`S.card = 3 < 6 = Fintype.card (ActmStateIdx 1)`) such
that the 4-step trajectory stays in `IsActmSmoothPoint`, the 4-step ACTM observability Gramian is
positive definite, and `actmStackedMeasurementMap` is locally injective around `x₀`. -/
theorem exists_benchmarkHighway4_subfull_sensor_posDef_and_local_injOn :
    let H := benchmarkHighway4 1
    ∃ x₀ ∈ actmStateRegion H, ∃ u₀ ∈ actmInputRegion H, ∃ S : Finset (ActmStateIdx 1),
      S.card = 3 ∧ S.card < Fintype.card (ActmStateIdx 1) ∧
      (∀ t < 4, IsActmSmoothPoint H (actmRollout H x₀ (fun _ ↦ u₀) t) u₀) ∧
      (actmObsGramian H 1 (fun _ ↦ u₀) 4 (indicatorSensorConfig S) x₀).PosDef ∧
      ∃ U ∈ 𝓝 x₀,
        Set.InjOn (actmStackedMeasurementMap H 1 (fun _ ↦ u₀) 4 (indicatorSensorConfig S)) U := by
  let H := benchmarkHighway4 1
  have hH : H.IsWellPosed := isWellPosed_benchmarkHighway4 ⟨by norm_num, le_rfl⟩
  let S : Finset (ActmStateIdx 1) :=
    {Sum.inr (Sum.inl 0), Sum.inl (noRampMainlineIdx 1), Sum.inr (Sum.inr 0)}
  have hS_card : S.card = 3 := by decide
  have hS_lt : S.card < Fintype.card (ActmStateIdx 1) := by
    rw [hS_card, card_actmStateIdx]; decide
  have hsmooth : ∀ t < 4,
      IsActmSmoothPoint H (actmRollout H hwy4EqState (fun _ ↦ hwy4EqInput) t) hwy4EqInput := by
    intro t _; rw [actmRollout_hwy4EqState]; exact isActmSmoothPoint_hwy4EqState
  have hroll_eq : nonlinearStateRollout (actmLinearMatrix H) (actmNonlinDistMatrix H)
      (actmInputMatrix H) (fun _ ↦ actmNonlinMap H) hwy4EqState (fun _ ↦ hwy4EqInput) =
      fun _ ↦ hwy4EqState := by
    rw [← actmRollout_eq_nonlinearStateRollout hH]; funext t; exact actmRollout_hwy4EqState t
  have hsens : ∀ (k : ℕ) (v : ActmStateIdx 1 → ℝ),
      stateSensitivityMatrix (actmLinearMatrix H) (actmNonlinDistMatrix H)
        (fun _ ↦ actmNonlinJacobian H) (fun _ ↦ hwy4EqState) (fun _ ↦ hwy4EqInput) k *ᵥ v =
      (hwy4FreeFlowMatrix ^ k) *ᵥ v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [stateSensitivityMatrix_succ, ← Matrix.mulVec_mulVec, ih v,
        hwy4_stepJacobian_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
  have hker : LinearMap.ker
      (actmObsJacobian H 1 (fun _ ↦ hwy4EqInput) 4
        (indicatorSensorConfig S) hwy4EqState).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hobs : ∀ (k : ℕ) (_ : k < 4) {s : ActmStateIdx 1}, s ∈ S →
        ((hwy4FreeFlowMatrix ^ k) *ᵥ v) s = 0 := by
      intro k hk s hs_mem
      let t : Fin 4 := ⟨k, hk⟩
      have h0 : (actmObsJacobian H 1 (fun _ ↦ hwy4EqInput) 4
          (indicatorSensorConfig S) hwy4EqState *ᵥ v) (t, s) = 0 := congrFun hv (t, s)
      have hrow : (actmObsJacobian H 1 (fun _ ↦ hwy4EqInput) 4
          (indicatorSensorConfig S) hwy4EqState *ᵥ v) (t, s) =
          indicatorSensorConfig S s * ((hwy4FreeFlowMatrix ^ k) *ᵥ v) s := by
        change ∑ j, actmObsJacobian H 1 (fun _ ↦ hwy4EqInput) 4
          (indicatorSensorConfig S) hwy4EqState (t, s) j * v j = _
        simp only [actmObsJacobian_apply, hroll_eq, Matrix.mul_one]
        change ((sensorSelectionMatrix (indicatorSensorConfig S) *
          stateSensitivityMatrix (actmLinearMatrix H) (actmNonlinDistMatrix H)
            (fun _ ↦ actmNonlinJacobian H) (fun _ ↦ hwy4EqState)
            (fun _ ↦ hwy4EqInput) k) *ᵥ v) s = _
        rw [← Matrix.mulVec_mulVec, hsens k v, sensorSelectionMatrix_def]
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      simpa only [hrow, indicatorSensorConfig_apply, hs_mem, ↓reduceIte, one_mul] using h0
    have hsOn_mem : (Sum.inr (Sum.inl 0) : ActmStateIdx 1) ∈ S := by decide
    have hs3_mem : (Sum.inl (3 : Fin 4) : ActmStateIdx 1) ∈ S := by decide
    have hsOff_mem : (Sum.inr (Sum.inr 0) : ActmStateIdx 1) ∈ S := by decide
    have hvOn : v (Sum.inr (Sum.inl 0)) = 0 := by simpa using hobs 0 (by decide) hsOn_mem
    have hv3 : v (Sum.inl 3) = 0 := by simpa using hobs 0 (by decide) hs3_mem
    have hvOff : v (Sum.inr (Sum.inr 0)) = 0 := by simpa using hobs 0 (by decide) hsOff_mem
    obtain ⟨_, hw1_1, hw1_2, hw1_3, _, _⟩ := hwy4FreeFlowMatrix_mulVec v
    set w1 := hwy4FreeFlowMatrix *ᵥ v
    obtain ⟨_, _, hw2_2, hw2_3, _, _⟩ := hwy4FreeFlowMatrix_mulVec w1
    set w2 := hwy4FreeFlowMatrix *ᵥ w1
    obtain ⟨_, _, _, hw3_3, _, _⟩ := hwy4FreeFlowMatrix_mulVec w2
    have hw1_s3 : w1 (Sum.inl 3) = 0 := by
      simpa only [w1, pow_one] using hobs 1 (by decide) hs3_mem
    have hw2_s3 : w2 (Sum.inl 3) = 0 := by
      simpa only [w2, w1, pow_succ', pow_zero, Matrix.mul_one, Matrix.mulVec_mulVec] using
        hobs 2 (by decide) hs3_mem
    have hw3_s3 : (hwy4FreeFlowMatrix *ᵥ w2) (Sum.inl 3) = 0 := by
      simpa only [w2, w1, pow_succ', pow_zero, Matrix.mul_one, Matrix.mulVec_mulVec] using
        hobs 3 (by decide) hs3_mem
    have hv2 : v (Sum.inl 2) = 0 := by linarith
    have hv1 : v (Sum.inl 1) = 0 := by linarith
    have hv0 : v (Sum.inl 0) = 0 := by linarith
    ext (i | q | q)
    · revert i; exact forall_mainlineIdx1 hv0 hv1 hv2 hv3
    · rw [Subsingleton.elim q 0]; exact hvOn
    · rw [Subsingleton.elim q 0]; exact hvOff
  have hW : (actmObsGramian H 1 (fun _ ↦ hwy4EqInput) 4
      (indicatorSensorConfig S) hwy4EqState).PosDef :=
    (posDef_actmObsGramian_iff_ker_eq_bot H 1 (fun _ ↦ hwy4EqInput) 4
      (indicatorSensorConfig S) hwy4EqState).mpr hker
  have hinj := (exists_nhds_injOn_actmStackedMeasurementMap_of_posDef hH 1
    (fun _ ↦ hwy4EqInput) 4 (indicatorSensorConfig S) hsmooth hW).2.2
  exact ⟨hwy4EqState, hwy4EqState_mem_stateRegion, hwy4EqInput, hwy4EqInput_mem_inputRegion,
    S, hS_card, hS_lt, hsmooth, hW, hinj⟩

end BenchmarkHighway4Witness

/-! ### 5. Intended-Domain Witness 2: Strict BMI Observer Synthesis on `benchmarkHighway7` -/

section BenchmarkHighway7Witness

private lemma sum_fin7 (g : ActmMainlineIdx 2 → ℝ) :
    ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero, ← add_assoc]
  rfl

private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq

private lemma actmBlockLipschitzConst_benchmarkHighway7_le (idx : ActmStateIdx 2) :
    actmBlockLipschitzConst (benchmarkHighway7 (1 / 200)) idx ≤ 1 / 50 := by
  let H := benchmarkHighway7 (1 / 200)
  have hsqrt := sqrt_two_le_three_halves
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · by_cases hq0 : q.val = 0
      · rw [show q = 0 from Fin.ext hq0, actmBlockLipschitzConst_noRamp_zero H (by decide)]
        simp only [H, benchmarkHighway7_segLen, benchmarkHighway7_wc, benchmarkHighway7_vf,
          benchmarkHighway7_xi]; linarith
      · by_cases hqm : q.val = 2
        · rw [show q = Fin.last 2 from Fin.ext hqm,
            actmBlockLipschitzConst_noRamp_last H (by decide)]
          dsimp only
          simp only [H, ActmHighway.barBeta_apply, benchmarkHighway7_segLen,
            benchmarkHighway7_wc, benchmarkHighway7_vf, benchmarkHighway7_beta]; norm_num
        · have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hlt : q.val < 2 := by omega
          rw [actmBlockLipschitzConst_noRamp_interior H hpos hlt]; dsimp only
          simp only [H, ActmHighway.barBeta_apply, benchmarkHighway7_segLen, benchmarkHighway7_wc,
            benchmarkHighway7_vf, benchmarkHighway7_beta, benchmarkHighway7_xi]; linarith
    · rw [actmBlockLipschitzConst_onRamp]
      simp only [benchmarkHighway7_segLen, benchmarkHighway7_wc, benchmarkHighway7_vf,
        benchmarkHighway7_xi]; linarith
    · rw [actmBlockLipschitzConst_offRamp]
      simp only [ActmHighway.barBeta_apply, benchmarkHighway7_segLen, benchmarkHighway7_wc,
        benchmarkHighway7_vf, benchmarkHighway7_beta]; norm_num
  · rw [actmBlockLipschitzConst_onRampCell]
    simp only [benchmarkHighway7_segLen, benchmarkHighway7_wc, benchmarkHighway7_vf,
      benchmarkHighway7_xi]; norm_num
  · rw [actmBlockLipschitzConst_offRampCell]
    simp only [ActmHighway.barBeta_apply, benchmarkHighway7_segLen, benchmarkHighway7_wc,
      benchmarkHighway7_vf, benchmarkHighway7_beta]; norm_num

private lemma actmLipschitzConst_benchmarkHighway7_sq_le :
    (actmLipschitzConst (benchmarkHighway7 (1 / 200))) ^ 2 ≤ 1 / 200 := by
  let H := benchmarkHighway7 (1 / 200)
  have hH : H.IsWellPosed := isWellPosed_benchmarkHighway7 ⟨by norm_num, by norm_num⟩
  rw [actmLipschitzConst_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    ∑ idx : ActmStateIdx 2, (actmBlockLipschitzConst H idx) ^ 2
      ≤ ∑ _idx : ActmStateIdx 2, (1 / 50 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun idx _ ↦ (sq_le_sq₀ (actmBlockLipschitzConst_nonneg hH idx)
          (by norm_num)).mpr (actmBlockLipschitzConst_benchmarkHighway7_le idx)
    _ = (Fintype.card (ActmStateIdx 2) : ℝ) * (1 / 50 : ℝ) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 1 / 200 := by rw [card_actmStateIdx]; norm_num

private lemma sum_actmNonlinDistRow_benchmarkHighway7_sq_le (idx : ActmStateIdx 2) :
    ∑ r : Fin (actmNonlinBlockLen 2 idx),
      (actmNonlinDistRow (benchmarkHighway7 (1 / 200)) idx r) ^ 2 ≤ 2 := by
  let H := benchmarkHighway7 (1 / 200)
  have hsum : ∀ {j : ActmStateIdx 2} {n : ℕ}, actmNonlinBlockLen 2 j = n →
      (∑ r : Fin (actmNonlinBlockLen 2 j), (actmNonlinDistRow H j r) ^ 2) =
        ∑ k ∈ Finset.range n, (actmNonlinDistRowNat H j k) ^ 2 := fun {j} {_} hn ↦ by
    simp only [actmNonlinDistRow_apply]
    exact sum_fin_actmNonlinBlockLen hn (fun k ↦ (actmNonlinDistRowNat H j k) ^ 2)
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · by_cases hq0 : q.val = 0
      · rw [show q = 0 from Fin.ext hq0, hsum (actmNonlinBlockLen_noRamp_zero 2)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          actmNonlinDistRowNat_noRamp_zero H (by decide), H, benchmarkHighway7_timeStep,
          benchmarkHighway7_vf, benchmarkHighway7_wc, benchmarkHighway7_xi]; norm_num
      · by_cases hqm : q.val = 2
        · rw [show q = Fin.last 2 from Fin.ext hqm, hsum (actmNonlinBlockLen_noRamp_last 2)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinDistRowNat_noRamp_last H (by decide), H, ActmHighway.barBeta_apply,
            benchmarkHighway7_timeStep, benchmarkHighway7_vf, benchmarkHighway7_wc,
            benchmarkHighway7_beta]; norm_num
        · have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hlt : q.val < 2 := by omega
          rw [hsum (actmNonlinBlockLen_noRamp_interior hpos hlt)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinDistRowNat_noRamp_interior H hpos hlt, H, ActmHighway.barBeta_apply,
            benchmarkHighway7_timeStep, benchmarkHighway7_vf, benchmarkHighway7_wc,
            benchmarkHighway7_xi, benchmarkHighway7_beta]; norm_num
    · rw [hsum (actmNonlinBlockLen_onRamp q)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinDistRowNat_onRamp, H, benchmarkHighway7_timeStep, benchmarkHighway7_vf,
        benchmarkHighway7_wc, benchmarkHighway7_xi]; norm_num
    · rw [hsum (actmNonlinBlockLen_offRamp q)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinDistRowNat_offRamp, H, ActmHighway.barBeta_apply, benchmarkHighway7_timeStep,
        benchmarkHighway7_vf, benchmarkHighway7_wc, benchmarkHighway7_beta]; norm_num
  · rw [hsum (actmNonlinBlockLen_onRampCell q)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinDistRowNat_onRampCell, H, benchmarkHighway7_timeStep, benchmarkHighway7_vf,
      benchmarkHighway7_wc, benchmarkHighway7_xi]; norm_num
  · rw [hsum (actmNonlinBlockLen_offRampCell q)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinDistRowNat_offRampCell, H, ActmHighway.barBeta_apply, benchmarkHighway7_timeStep,
      benchmarkHighway7_vf, benchmarkHighway7_wc, benchmarkHighway7_beta]; norm_num

private lemma dotProduct_actmNonlinDistMatrix_benchmarkHighway7_le (df : ActmNonlinIdx 2 → ℝ) :
    let H := benchmarkHighway7 (1 / 200)
    (actmNonlinDistMatrix H *ᵥ df) ⬝ᵥ (actmNonlinDistMatrix H *ᵥ df) ≤ 2 * (df ⬝ᵥ df) := by
  let H := benchmarkHighway7 (1 / 200)
  have hbound := norm_actmNonlinDistMatrix_mulVec_sq_le H (WithLp.toLp 2 df)
    sum_actmNonlinDistRow_benchmarkHighway7_sq_le
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hbound
  simpa only [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hbound

private lemma dotProduct_actmInputMatrix_benchmarkHighway7_le (ww : ActmInputIdx 2 → ℝ) :
    let H := benchmarkHighway7 (1 / 200)
    (actmInputMatrix H *ᵥ ww) ⬝ᵥ (actmInputMatrix H *ᵥ ww) ≤ (1 / 20) * (ww ⬝ᵥ ww) := by
  dsimp only
  let H := benchmarkHighway7 (1 / 200)
  have h0 := actmInputMatrix_mulVec_noRamp_zero H (by decide) ww
  have h1 := actmInputMatrix_mulVec_onRamp H ww 0
  have h2 := actmInputMatrix_mulVec_offRamp H ww 0
  have h3 := actmInputMatrix_mulVec_noRamp_interior H ww
    (q := (1 : Fin 3)) (by decide) (by decide)
  have h4 := actmInputMatrix_mulVec_onRamp H ww 1
  have h5 := actmInputMatrix_mulVec_offRamp H ww 1
  have h6 := actmInputMatrix_mulVec_noRamp_last H (by decide) ww
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 0) = _ at h0
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 1) = 0 at h1
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 2) = 0 at h2
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 3) = 0 at h3
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 4) = 0 at h4
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 5) = 0 at h5
  change (actmInputMatrix H *ᵥ ww) (Sum.inl 6) = _ at h6
  have heq : (actmInputMatrix H *ᵥ ww) ⬝ᵥ (actmInputMatrix H *ᵥ ww) =
      (H.timeStep / (2 * H.segLen)) ^ 2 * (ww ⬝ᵥ ww) := by
    simp only [dotProduct, Fintype.sum_sum_type, sum_fin7, Fin.sum_univ_two, h0, h1, h2, h3, h4,
      h5, h6, actmInputMatrix_mulVec_onRampCell, actmInputMatrix_mulVec_offRampCell]
    ring
  have hww : 0 ≤ ww ⬝ᵥ ww := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ww i)
  have hc : (H.timeStep / (2 * H.segLen)) ^ 2 ≤ 1 / 20 := by
    simp only [H, benchmarkHighway7_timeStep, benchmarkHighway7_segLen]; norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right hc hww

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_add_le_two {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have hdiff : 0 ≤ (a - b) ⬝ᵥ (a - b) := dotProduct_self_nonneg (a - b)
  have hident : 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) - (a + b) ⬝ᵥ (a + b) = (a - b) ⬝ᵥ (a - b) := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      dotProduct_comm b a]
    ring
  linarith

private lemma isLoewnerNegSemidef_observerBmiMatrix1_unit {n g q : Type*}
    [Fintype n] [Fintype g] [Fintype q] [DecidableEq n] [DecidableEq g] [DecidableEq q]
    (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bw : Matrix n q ℝ) {γl ε α μ₀ MG MB : ℝ}
    (hG : ∀ df : g → ℝ, (G *ᵥ df) ⬝ᵥ (G *ᵥ df) ≤ MG * (df ⬝ᵥ df))
    (hBw : ∀ ww : q → ℝ, (Bw *ᵥ ww) ⬝ᵥ (Bw *ᵥ ww) ≤ MB * (ww ⬝ᵥ ww))
    (he : ε * γl ^ 2 ≤ 1 - α) (hdf : 2 * MG ≤ ε) (hww : 2 * MB ≤ α * μ₀) :
    IsLoewnerNegSemidef
      (observerBmiMatrix1 A G Bw (1 : Matrix n n ℝ) (0 : Matrix n q ℝ) γl
        (1 : Matrix n n ℝ) A ε α μ₀) := by
  rw [isLoewnerNegSemidef_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext (((i | i) | i) | i) (((j | j) | j) | j) <;>
      simp [observerBmiMatrix1_def, Matrix.one_apply, eq_comm]
  · intro ξ
    simp only [star_trivial]
    let e : n → ℝ := fun i ↦ ξ (Sum.inl (Sum.inl (Sum.inl i)))
    let df : g → ℝ := fun i ↦ ξ (Sum.inl (Sum.inl (Sum.inr i)))
    let ww : q → ℝ := fun i ↦ ξ (Sum.inl (Sum.inr i))
    let s : n → ℝ := fun i ↦ ξ (Sum.inr i)
    have hξ : ξ = Sum.elim (Sum.elim (Sum.elim e df) ww) s := by ext (((i | i) | i) | i) <;> rfl
    rw [hξ, observerBmiMatrix1_def]; dsimp only
    rw [Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_zero, sub_zero]
    set Ψ : Matrix n ((n ⊕ g) ⊕ q) ℝ := Matrix.fromCols (Matrix.fromCols 0 G) Bw
    have hΨ_mul : Ψ *ᵥ Sum.elim (Sum.elim e df) ww = G *ᵥ df + Bw *ᵥ ww := by simp [Ψ]
    have hΨT : Sum.elim (Sum.elim e df) ww ⬝ᵥ (Ψᵀ *ᵥ s) = s ⬝ᵥ (G *ᵥ df + Bw *ᵥ ww) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΨ_mul, dotProduct_comm]
    simp only [fromBlocks_neg, fromBlocks_mulVec, neg_zero, neg_neg, Matrix.zero_mulVec,
      add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_block,
      Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, hΨ_mul, hΨT]
    set u := G *ᵥ df + Bw *ᵥ ww
    have hsu : s ⬝ᵥ u = s ⬝ᵥ (G *ᵥ df) + s ⬝ᵥ (Bw *ᵥ ww) := dotProduct_add s (G *ᵥ df) (Bw *ᵥ ww)
    have hsq_nonneg : 0 ≤ (s - u) ⬝ᵥ (s - u) := dotProduct_self_nonneg (s - u)
    have hsq_exp : (s - u) ⬝ᵥ (s - u) = s ⬝ᵥ s - 2 * (s ⬝ᵥ u) + u ⬝ᵥ u := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm u s]; ring
    have hu_le : u ⬝ᵥ u ≤ 2 * MG * (df ⬝ᵥ df) + 2 * MB * (ww ⬝ᵥ ww) := by
      have hpar := dotProduct_add_le_two (G *ᵥ df) (Bw *ᵥ ww)
      linarith [hG df, hBw ww]
    have h1 : 0 ≤ (1 - α - ε * γl ^ 2) * (e ⬝ᵥ e) :=
      mul_nonneg (by linarith) (dotProduct_self_nonneg e)
    have h2 : 0 ≤ (ε - 2 * MG) * (df ⬝ᵥ df) :=
      mul_nonneg (by linarith) (dotProduct_self_nonneg df)
    have h3 : 0 ≤ (α * μ₀ - 2 * MB) * (ww ⬝ᵥ ww) :=
      mul_nonneg (by linarith) (dotProduct_self_nonneg ww)
    have hident : -((α - 1) * (e ⬝ᵥ e) + ε * γl ^ 2 * (e ⬝ᵥ e)) + -(-ε * (df ⬝ᵥ df)) +
        -(-(α * μ₀) * (ww ⬝ᵥ ww)) + -(s ⬝ᵥ (G *ᵥ df) + s ⬝ᵥ (Bw *ᵥ ww)) +
        (-(s ⬝ᵥ (G *ᵥ df) + s ⬝ᵥ (Bw *ᵥ ww)) + s ⬝ᵥ s) =
        ((s - u) ⬝ᵥ (s - u)) + (2 * MG * (df ⬝ᵥ df) + 2 * MB * (ww ⬝ᵥ ww) - u ⬝ᵥ u) +
        (1 - α - ε * γl ^ 2) * (e ⬝ᵥ e) + (ε - 2 * MG) * (df ⬝ᵥ df) +
        (α * μ₀ - 2 * MB) * (ww ⬝ᵥ ww) := by
      rw [hsq_exp, hsu]; ring
    linarith

private lemma isLoewnerNegSemidef_observerBmiMatrix2_unit (q : Type*) {n : Type*}
    [Finite n] [Finite q] [DecidableEq n] [DecidableEq q]
    {c μ₁ μ₂ : ℝ} (hc : c ^ 2 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    IsLoewnerNegSemidef
      (observerBmiMatrix2 q (c • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) μ₁ μ₂) := by
  cases nonempty_fintype n; cases nonempty_fintype q
  rw [isLoewnerNegSemidef_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ((i | i) | i) ((j | j) | j) <;>
      simp [observerBmiMatrix2_def, Matrix.one_apply, eq_comm]
  · intro ξ
    simp only [star_trivial]
    let e : n → ℝ := fun i ↦ ξ (Sum.inl (Sum.inl i))
    let ww : q → ℝ := fun i ↦ ξ (Sum.inl (Sum.inr i))
    let v : n → ℝ := fun i ↦ ξ (Sum.inr i)
    have hξ : ξ = Sum.elim (Sum.elim e ww) v := by ext ((i | i) | i) <;> rfl
    rw [hξ, observerBmiMatrix2_def]; dsimp only
    set Z0 : Matrix n (n ⊕ q) ℝ := Matrix.fromCols (c • (1 : Matrix n n ℝ)) 0
    have hZ0 : Z0 *ᵥ Sum.elim e ww = c • e := by simp [Z0, Matrix.smul_mulVec]
    have hZ0T : Sum.elim e ww ⬝ᵥ (Z0ᵀ *ᵥ v) = c * (e ⬝ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hZ0, smul_dotProduct, smul_eq_mul,
        dotProduct_comm]
    simp only [fromBlocks_neg, fromBlocks_mulVec, neg_zero, neg_neg, Matrix.zero_mulVec,
      add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_block,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, hZ0, hZ0T]
    have hve : v ⬝ᵥ e = e ⬝ᵥ v := dotProduct_comm v e
    have hsq_nonneg : 0 ≤ (e - c • v) ⬝ᵥ (e - c • v) := dotProduct_self_nonneg (e - c • v)
    have hsq_exp : (e - c • v) ⬝ᵥ (e - c • v) =
        e ⬝ᵥ e - 2 * c * (e ⬝ᵥ v) + c ^ 2 * (v ⬝ᵥ v) := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hve]
      ring
    have h1 : 0 ≤ (μ₁ - c ^ 2) * (v ⬝ᵥ v) := mul_nonneg (by linarith) (dotProduct_self_nonneg v)
    have h2 : 0 ≤ μ₂ * (ww ⬝ᵥ ww) := mul_nonneg hμ₂ (dotProduct_self_nonneg ww)
    have hident : e ⬝ᵥ e + -(-μ₂ * (ww ⬝ᵥ ww)) + -(c * (e ⬝ᵥ v)) +
        (-(c * (v ⬝ᵥ e)) + -(-μ₁ * (v ⬝ᵥ v))) =
        ((e - c • v) ⬝ᵥ (e - c • v)) + (μ₁ - c ^ 2) * (v ⬝ᵥ v) + μ₂ * (ww ⬝ᵥ ww) := by
      rw [hsq_exp, hve]; ring
    linarith

/-- Intended-domain strict BMI observer feasibility witness on the 11-cell stretched highway
`benchmarkHighway7 (1 / 200)` (`m = 2`, 7 mainline segments, 2 on-ramps, 2 off-ramps) with
boundary disturbance matrix `actmInputMatrix H`, full density readout `Ctilde = 1`, `Dw = 0`,
performance weight `Z = (1 / 100) • 1`, and decay rate `α = 1 / 10`: there exist `P`, `Y`, and
strictly positive scalars `ε, μ₀, μ₁, μ₂ > 0` satisfying `P.PosDef` and both matrix inequalities
`observerBmiMatrix1 ≼ 0` and `observerBmiMatrix2 ≼ 0` with the genuine analytical ACTM Lipschitz
constant `actmLipschitzConst H`. -/
theorem exists_benchmarkHighway7_strict_bmi_observer :
    let H := benchmarkHighway7 (1 / 200)
    ∃ (P Y : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ) (ε μ₀ μ₁ μ₂ : ℝ),
      0 < ε ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ P.PosDef ∧
      IsLoewnerNegSemidef
        (observerBmiMatrix1 (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
          (1 : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ)
          (0 : Matrix (ActmStateIdx 2) (ActmInputIdx 2) ℝ)
          (actmLipschitzConst H) P Y ε (1 / 10) μ₀) ∧
      IsLoewnerNegSemidef
        (observerBmiMatrix2 (ActmInputIdx 2)
          ((1 / 100 : ℝ) • (1 : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ)) P μ₁ μ₂) := by
  let H := benchmarkHighway7 (1 / 200)
  have hγ_sq := actmLipschitzConst_benchmarkHighway7_sq_le
  refine ⟨1, actmLinearMatrix H, 4, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, Matrix.PosDef.one, ?_, ?_⟩
  · exact isLoewnerNegSemidef_observerBmiMatrix1_unit
      (actmLinearMatrix H) (actmNonlinDistMatrix H) (actmInputMatrix H)
      dotProduct_actmNonlinDistMatrix_benchmarkHighway7_le
      dotProduct_actmInputMatrix_benchmarkHighway7_le
      (by linarith) (by norm_num) (by norm_num)
  · exact isLoewnerNegSemidef_observerBmiMatrix2_unit (ActmInputIdx 2)
      (by norm_num) (by norm_num)

/-- End-to-end $\mathcal{L}_{\infty}$ Luenberger observer corollary on the 11-cell stretched
highway `benchmarkHighway7 (1 / 200)`: there exist `P.PosDef`, `Y`, and strictly positive
`ε, μ₀, μ₁, μ₂ > 0` such that for every initial plant state `x₀`, initial estimate `xHat₀`,
boundary input sequence `u`, and bounded disturbance `w`, the synthesized Luenberger observer with
gain `P⁻¹ * Y` satisfies `IsDiscreteLInftyPerfBound` with level `√(μ₀ * μ₁ + μ₂)` and converges
exponentially to `0` when `w = 0`. -/
theorem exists_benchmarkHighway7_lInfty_observer :
    let H := benchmarkHighway7 (1 / 200)
    let Z : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ := (1 / 100 : ℝ) • 1
    ∃ (P Y : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ) (ε μ₀ μ₁ μ₂ : ℝ),
      0 < ε ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ P.PosDef ∧
      (∀ (x₀ xHat₀ : ActmState 2) (u : ℕ → ActmInput 2) (w : ℕ → ActmInput 2),
        IsBoundedDisturbance w →
        let x := actmDisturbedRollout H (actmInputMatrix H) x₀ u w
        let y := fun k ↦ disturbedPlantOutput (1 : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ)
          (0 : Matrix (ActmStateIdx 2) (ActmInputIdx 2) ℝ) (x k) (w k)
        let xHat := discreteLuenbergerRollout (actmLinearMatrix H) (actmNonlinDistMatrix H)
          (actmInputMatrix H) 1 (P⁻¹ * Y) (actmNonlinMap H) xHat₀ u y
        let e := observerEstError x xHat
        IsDiscreteLInftyPerfBound e (observerPerfOutput Z e) w (Real.sqrt (μ₀ * μ₁ + μ₂))) ∧
      (∀ (x₀ xHat₀ : ActmState 2) (u : ℕ → ActmInput 2),
        let x := actmDisturbedRollout H (actmInputMatrix H) x₀ u (0 : ℕ → ActmInput 2)
        let y := fun k ↦ disturbedPlantOutput (1 : Matrix (ActmStateIdx 2) (ActmStateIdx 2) ℝ)
          (0 : Matrix (ActmStateIdx 2) (ActmInputIdx 2) ℝ) (x k) (0 : ActmInput 2)
        let xHat := discreteLuenbergerRollout (actmLinearMatrix H) (actmNonlinDistMatrix H)
          (actmInputMatrix H) 1 (P⁻¹ * Y) (actmNonlinMap H) xHat₀ u y
        let e := observerEstError x xHat
        (∃ C ≥ 0, ∀ k, ‖e k‖ ≤ C * (Real.sqrt (1 - 1 / 10)) ^ k) ∧
          Tendsto e atTop (nhds 0)) := by
  let H := benchmarkHighway7 (1 / 200)
  have hH : H.IsWellPosed := isWellPosed_benchmarkHighway7 ⟨by norm_num, by norm_num⟩
  obtain ⟨P, Y, ε, μ₀, μ₁, μ₂, hε, hμ₀, hμ₁, hμ₂, hP, hbmi1, hbmi2⟩ :=
    exists_benchmarkHighway7_strict_bmi_observer
  refine ⟨P, Y, ε, μ₀, μ₁, μ₂, hε, hμ₀, hμ₁, hμ₂, hP, ?_, ?_⟩
  · intro x₀ xHat₀ u w hw
    exact actm_lInfty_observer_of_bmi hH hw hP hε.le hμ₀.le hμ₁.le hμ₂.le
      (by norm_num) hbmi1 hbmi2
  · intro x₀ xHat₀ u
    exact actm_lInfty_observer_tendsto_zero_of_bmi hH hP hε.le hμ₀.le (by norm_num) hbmi1

end BenchmarkHighway7Witness

end Papers.arxiv_2110_00912
