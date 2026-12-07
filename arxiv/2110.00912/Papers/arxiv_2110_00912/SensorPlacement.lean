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

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_00912.ObservabilityGramian
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Observability-Based Sensor Placement, Convex Relaxations, and Trace Modularity

This module formalizes the combinatorial and convex-relaxed observability-based sensor placement
problems, reduced output matrix construction, nonlinear least-squares initial-state recovery,
sensor-cost tradeoffs, observation-window monotonicity, modular set-function theory, and exact
greedy trace optimality from `arXiv:2110.00912v4` under standard Lean axioms:

1. **Finite binary attainment and reduced sensor matrix**: `finite_isBinarySensorConfig`,
   `exists_isMinOn_binarySensorConfig`, `reducedSensorMatrix`,
   `transpose_reducedSensorMatrix_mul_self`, and `nonlinearObsGramian_reducedSensorMatrix`.
2. **Nonlinear least-squares initial-state recovery**: `initStateLeastSquaresObj`,
   `relativeInitError`, `exists_isMinOn_initStateLeastSquaresObj_box`, and
   `unique_isMinOn_initStateLeastSquaresObj_box`.
3. **Sensor-channel Gramian decomposition, convex $-\log\det$ and linear trace relaxations,
   geometric-mean determinant equivalence, cost tradeoff, and horizon monotonicity**:
   `sensorChannelGramian`, `relaxedObsGramian`, `relaxedObsGramianLinearMap`,
   `nonlinearObsGramian_eq_sum_smul_sensorChannelGramian`,
   `nonlinearObsGramian_eq_relaxedObsGramian`, `convexOn_neg_trace_relaxedObsGramian`,
   `convexOn_neg_log_det_relaxedObsGramian`, `sensorDetObjective`, `sensorTraceObjective`,
   `sensorDetObjective_le_iff_det_rpow_inv_card_le`, `isMinOn_sensorCostEpigraph`,
   `trace_le_and_cost_diff_of_isMinOn_sensorTraceCost`, `posSemidef_sub_nonlinearObsGramian_of_le`,
   `trace_nonlinearObsGramian_mono`, and `det_nonlinearObsGramian_mono`.
4. **Modular set functions, `TauCeti.IsSubmodular` bridge, trace modularity, nested greedy
   optimality, and two-state witness**: `IsModularSetFun`, `IsModularSetFun.isSubmodular`,
   `IsModularSetFun.neg_isSubmodular`, `indicatorSensorConfig`, `greedySensorPrefix`,
   `sum_le_sum_greedySensorPrefix`, `sensorChannelTraceWeight`,
   `isModularSetFun_trace_nonlinearObsGramian`, `isSubmodular_trace_nonlinearObsGramian`,
   `trace_nonlinearObsGramian_le_greedySensorPrefix`, and
   `exists_two_state_single_sensor_posDef_and_local_injOn`.

## Main declarations

- `Papers.arxiv_2110_00912.reducedSensorMatrix`,
  `Papers.arxiv_2110_00912.transpose_reducedSensorMatrix_mul_self`,
  `Papers.arxiv_2110_00912.nonlinearObsGramian_reducedSensorMatrix`.
- `Papers.arxiv_2110_00912.initStateLeastSquaresObj`,
  `Papers.arxiv_2110_00912.relativeInitError`,
  `Papers.arxiv_2110_00912.exists_isMinOn_initStateLeastSquaresObj_box`,
  `Papers.arxiv_2110_00912.unique_isMinOn_initStateLeastSquaresObj_box`.
- `Papers.arxiv_2110_00912.sensorChannelGramian`,
  `Papers.arxiv_2110_00912.relaxedObsGramian`,
  `Papers.arxiv_2110_00912.relaxedObsGramianLinearMap`,
  `Papers.arxiv_2110_00912.nonlinearObsGramian_eq_sum_smul_sensorChannelGramian`,
  `Papers.arxiv_2110_00912.convexOn_neg_trace_relaxedObsGramian`,
  `Papers.arxiv_2110_00912.convexOn_neg_log_det_relaxedObsGramian`.
- `Papers.arxiv_2110_00912.sensorDetObjective`,
  `Papers.arxiv_2110_00912.sensorTraceObjective`,
  `Papers.arxiv_2110_00912.sensorDetObjective_le_iff_det_rpow_inv_card_le`,
  `Papers.arxiv_2110_00912.posSemidef_sub_nonlinearObsGramian_of_le`,
  `Papers.arxiv_2110_00912.trace_nonlinearObsGramian_mono`,
  `Papers.arxiv_2110_00912.det_nonlinearObsGramian_mono`.
- `Papers.arxiv_2110_00912.IsModularSetFun`,
  `Papers.arxiv_2110_00912.IsModularSetFun.isSubmodular`,
  `Papers.arxiv_2110_00912.IsModularSetFun.neg_isSubmodular`,
  `Papers.arxiv_2110_00912.indicatorSensorConfig`,
  `Papers.arxiv_2110_00912.sensorChannelTraceWeight`,
  `Papers.arxiv_2110_00912.isModularSetFun_trace_nonlinearObsGramian`,
  `Papers.arxiv_2110_00912.isSubmodular_trace_nonlinearObsGramian`,
  `Papers.arxiv_2110_00912.greedySensorPrefix`,
  `Papers.arxiv_2110_00912.trace_nonlinearObsGramian_le_greedySensorPrefix`.

## Source correspondence

In `arXiv:2110.00912v4` (``, ``,
``):
- `\eqref{eq:ssp_gramian_trace}` (`P1`), Footnote 1 (linearity of trace and convexity of
  $-\log\det$ on the positive-definite Gramian cone), and reduced output matrix $\tilde{C}$:
  `sensorChannelGramian`, `relaxedObsGramian`, `relaxedObsGramianLinearMap`,
  `nonlinearObsGramian_eq_sum_smul_sensorChannelGramian`,
  `nonlinearObsGramian_eq_relaxedObsGramian`, `convexOn_neg_trace_relaxedObsGramian`,
  `convexOn_neg_log_det_relaxedObsGramian`,
  `neg_log_det_relaxedObsGramian_le_iff_sensorDetObjective_le`, `sensorDetObjective`,
  `sensorTraceObjective`, `exists_optimal_sensorDetObjective`,
  `exists_optimal_sensorTraceObjective`, `reducedSensorMatrix`,
  `transpose_reducedSensorMatrix_mul_self`, `nonlinearObsGramian_reducedSensorMatrix`.
- Section V-A `geomean` reformulation $\det(W_o)^{1/n}$, `\eqref{eq:nonlinear_least_square}`
  (`P3`), relative initial-state error $\zeta$, `\eqref{eq:ssp_trace_cost}` (`P4`), and
  observation-window monotonicity (`A1`):
  `sensorDetObjective_le_iff_det_rpow_inv_card_le`,
  `isMinOn_sensorDetObjective_iff_isMinOn_neg_det_rpow_inv_card`, `initStateLeastSquaresObj`,
  `relativeInitError`, `exists_isMinOn_initStateLeastSquaresObj_box`,
  `unique_isMinOn_initStateLeastSquaresObj_box`, `isMinOn_sensorCostEpigraph`,
  `trace_le_and_cost_diff_of_isMinOn_sensorTraceCost`,
  `cost_and_trace_le_of_isMinOn_sensorTraceCost`, `posSemidef_sub_nonlinearObsGramian_of_le`,
  `trace_nonlinearObsGramian_mono`, `det_nonlinearObsGramian_mono`.
- Section VI Footnote 2 (modularity and submodularity of the trace metric and nested greedy
  cardinality-$r$ optimality): `IsModularSetFun`, `isModularSetFun_iff_union_add_inter`,
  `IsModularSetFun.isSubmodular`, `IsModularSetFun.neg_isSubmodular`,
  `isModularSetFun_iff_isSubmodular_and_neg`, `indicatorSensorConfig`,
  `sensorChannelTraceWeight`, `isModularSetFun_trace_nonlinearObsGramian`,
  `isSubmodular_trace_nonlinearObsGramian`,
  `isSubmodular_sensorTraceObjective_indicatorSensorConfig`, `greedySensorPrefix`,
  `trace_nonlinearObsGramian_le_greedySensorPrefix`.
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix
open scoped Topology

/-! ### Binary attainment and reduced active-sensor output matrix -/

section BinaryAttainmentAndReducedMatrix
variable {n p : Type*}

/-- The set of binary sensor configurations $\{0, 1\}^p$ on a finite candidate set $p$ is finite. -/
theorem finite_isBinarySensorConfig [Finite p] :
    {γ : p → ℝ | IsBinarySensorConfig γ}.Finite := by
  classical
  refine (Set.finite_range (fun (b : p → Bool) (i : p) ↦ if b i then (1 : ℝ) else 0)).subset ?_
  intro γ hγ
  refine ⟨fun i ↦ decide (γ i = 1), funext fun i ↦ ?_⟩
  rcases isBinarySensorConfig_iff.mp hγ i with h | h <;> simp [h]

/-- Every real-valued objective attains a global minimum on any nonempty feasible subset of binary
sensor configurations $\mathcal{G}_\gamma \cap \{0, 1\}^p$. -/
theorem exists_isMinOn_binarySensorConfig [Finite p] (obj : (p → ℝ) → ℝ)
    (Gset : Set (p → ℝ)) (hne : (Gset ∩ {γ | IsBinarySensorConfig γ}).Nonempty) :
    ∃ γStar ∈ Gset ∩ {γ | IsBinarySensorConfig γ},
      IsMinOn obj (Gset ∩ {γ | IsBinarySensorConfig γ}) γStar := by
  have hfin : (Gset ∩ {γ | IsBinarySensorConfig γ}).Finite :=
    finite_isBinarySensorConfig.subset Set.inter_subset_right
  obtain ⟨γStar, hmem, hmin⟩ :=
    hfin.toFinset.exists_min_image obj (hfin.toFinset_nonempty.mpr hne)
  exact ⟨γStar, hfin.mem_toFinset.mp hmem, fun γ hγ ↦ hmin γ (hfin.mem_toFinset.mpr hγ)⟩

/-- Reduced state-to-output matrix $\tilde{C} \in M_{\tilde{p} \times n}(\mathbb{R})$ retaining
precisely the active sensor rows $\{i : p \mid \gamma_i \ne 0\}$ of $C$. -/
def reducedSensorMatrix (C : Matrix p n ℝ) (γ : p → ℝ) :
    Matrix {i : p // γ i ≠ 0} n ℝ := Matrix.of fun i j ↦ C i.1 j

theorem reducedSensorMatrix_def (C : Matrix p n ℝ) (γ : p → ℝ) :
    reducedSensorMatrix C γ = Matrix.of fun i j ↦ C i.1 j := by rfl

@[simp, grind =]
lemma reducedSensorMatrix_apply (C : Matrix p n ℝ) (γ : p → ℝ)
    (i : {i : p // γ i ≠ 0}) (j : n) :
    reducedSensorMatrix C γ i j = C i.1 j := by rfl

/-- For a binary sensor configuration $\gamma \in \{0, 1\}^p$, the Gram product of the reduced
output matrix $\tilde{C}$ equals $(\Gamma C)^\top (\Gamma C)$. -/
theorem transpose_reducedSensorMatrix_mul_self [Fintype p] [DecidableEq p] {γ : p → ℝ}
    [Fintype {i : p // γ i ≠ 0}] (C : Matrix p n ℝ) (hγ : IsBinarySensorConfig γ) :
    (reducedSensorMatrix C γ)ᵀ * reducedSensorMatrix C γ =
      (sensorSelectionMatrix γ * C)ᵀ * (sensorSelectionMatrix γ * C) := by
  classical
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i : p ↦ γ i ≠ 0)
      (fun i : p ↦ (sensorSelectionMatrix γ * C)ᵀ j₁ i * (sensorSelectionMatrix γ * C) i j₂)]
  have hzero : ∑ s : {i : p // ¬ γ i ≠ 0},
      (sensorSelectionMatrix γ * C)ᵀ j₁ s.1 * (sensorSelectionMatrix γ * C) s.1 j₂ = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : γ s.1 = 0 := not_not.mp s.2
    simp [sensorSelectionMatrix_def, Matrix.diagonal_mul, hs]
  rw [hzero, add_zero]
  have hfin : ‹Fintype {i : p // γ i ≠ 0}› = Subtype.fintype (fun i ↦ γ i ≠ 0) :=
    Subsingleton.elim _ _
  rw [hfin]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : γ s.1 = 1 := (isBinarySensorConfig_iff.mp hγ s.1).resolve_left s.2
  simp [sensorSelectionMatrix_def, Matrix.diagonal_mul, hs]

end BinaryAttainmentAndReducedMatrix

/-! ### Nonlinear least-squares initial-state recovery -/

section LeastSquaresRecovery
variable {n p : Type*}

/-- Nonlinear least-squares objective $\|\tilde{y} - g(\tilde{x}_0)\|_2^2$ for initial-state
estimation over an $N$-step observation window. -/
noncomputable def initStateLeastSquaresObj {N : ℕ} [Fintype p]
    (yTilde : EuclideanSpace ℝ (Fin N × p))
    (gMap : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin N × p))
    (xTilde₀ : EuclideanSpace ℝ n) : ℝ := ‖yTilde - gMap xTilde₀‖ ^ 2

theorem initStateLeastSquaresObj_def {N : ℕ} [Fintype p]
    (yTilde : EuclideanSpace ℝ (Fin N × p))
    (gMap : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin N × p)) :
    initStateLeastSquaresObj yTilde gMap = fun xTilde₀ ↦ ‖yTilde - gMap xTilde₀‖ ^ 2 := by rfl

@[simp, grind =]
lemma initStateLeastSquaresObj_apply {N : ℕ} [Fintype p]
    (yTilde : EuclideanSpace ℝ (Fin N × p))
    (gMap : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin N × p))
    (xTilde₀ : EuclideanSpace ℝ n) :
    initStateLeastSquaresObj yTilde gMap xTilde₀ = ‖yTilde - gMap xTilde₀‖ ^ 2 := by rfl

/-- Relative Euclidean initial-state estimation error
$\zeta = \|\tilde{x}_0 - x_0\|_2 / \|x_0\|_2$. -/
noncomputable def relativeInitError [Fintype n] (xTilde₀ x₀ : EuclideanSpace ℝ n) : ℝ :=
  ‖xTilde₀ - x₀‖ / ‖x₀‖

theorem relativeInitError_def [Fintype n] :
    relativeInitError = fun (xTilde₀ x₀ : EuclideanSpace ℝ n) ↦ ‖xTilde₀ - x₀‖ / ‖x₀‖ := by rfl

@[simp, grind =]
lemma relativeInitError_apply [Fintype n] (xTilde₀ x₀ : EuclideanSpace ℝ n) :
    relativeInitError xTilde₀ x₀ = ‖xTilde₀ - x₀‖ / ‖x₀‖ := by rfl

lemma relativeInitError_self [Fintype n] (x₀ : EuclideanSpace ℝ n) :
    relativeInitError x₀ x₀ = 0 := by simp [relativeInitError]

/-- For any nonzero actual initial state $x_0 \ne 0$, the relative initial-state error vanishes iff
$\tilde{x}_0 = x_0$. -/
theorem relativeInitError_eq_zero_iff [Fintype n] {xTilde₀ x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ≠ 0) : relativeInitError xTilde₀ x₀ = 0 ↔ xTilde₀ = x₀ := by
  rw [relativeInitError_apply, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hx₀, Or.inl⟩

/-- Existence of a global minimizer of the nonlinear least-squares initial-state estimation problem
on the compact operating box $[0, \rho_m]^n \subseteq \mathbb{R}^n$ whenever $\rho_m \ge 0$ and the
stacked measurement map is continuous on $[0, \rho_m]^n$. -/
theorem exists_isMinOn_initStateLeastSquaresObj_box {N : ℕ} [Finite n] [Fintype p]
    (yTilde : EuclideanSpace ℝ (Fin N × p))
    (gMap : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin N × p)) {rhom : ℝ} (hrhom : 0 ≤ rhom)
    (hg : ContinuousOn gMap {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom}) :
    ∃ xStar ∈ {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom},
      IsMinOn (initStateLeastSquaresObj yTilde gMap)
        {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom} xStar := by
  have := Fintype.ofFinite n
  let box : Set (EuclideanSpace ℝ n) := {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom}
  have hbox_eq : box = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm ''
      Set.pi Set.univ (fun _ : n ↦ Set.Icc (0 : ℝ) rhom) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨v, hv, hxv⟩ i ↦ hxv ▸ hv i trivial⟩
  have hcomp : IsCompact box := by
    rw [hbox_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.continuous
  have hcont : ContinuousOn (initStateLeastSquaresObj yTilde gMap) box :=
    (continuous_pow 2).comp_continuousOn
      (continuous_norm.comp_continuousOn (continuousOn_const.sub hg))
  exact hcomp.exists_isMinOn ⟨0, fun _ ↦ ⟨le_rfl, hrhom⟩⟩ hcont

/-- Exact noiseless initial-state recovery: when $\tilde{y} = g(x_0)$ for $x_0$ in the operating
box and $g$ is injective on the box, $x_0$ is the unique global minimizer of
`initStateLeastSquaresObj` on the box, achieving zero relative error. -/
theorem unique_isMinOn_initStateLeastSquaresObj_box {N : ℕ} [Fintype n] [Fintype p]
    {gMap : EuclideanSpace ℝ n → EuclideanSpace ℝ (Fin N × p)} {rhom : ℝ}
    {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom})
    (hinj : Set.InjOn gMap {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom}) :
    (∀ x, (x ∈ {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom} ∧
        IsMinOn (initStateLeastSquaresObj (gMap x₀) gMap)
          {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom} x) ↔ x = x₀) ∧
      relativeInitError x₀ x₀ = 0 := by
  let box := {x : EuclideanSpace ℝ n | ∀ i, x i ∈ Set.Icc 0 rhom}
  have hmin₀ : IsMinOn (initStateLeastSquaresObj (gMap x₀) gMap) box x₀ :=
    fun x _ ↦ by simp [initStateLeastSquaresObj]
  refine ⟨fun x ↦ ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩, relativeInitError_self x₀⟩
  · have hle : ‖gMap x₀ - gMap x‖ ^ 2 ≤ 0 := by simpa [initStateLeastSquaresObj] using hmin hx₀
    have hzero : gMap x₀ - gMap x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    exact hinj hx hx₀ (sub_eq_zero.mp hzero).symm
  · rintro rfl; exact ⟨hx₀, hmin₀⟩

end LeastSquaresRecovery

/-! ### Convex Gramian relaxations, geometric-mean equivalence, and horizon monotonicity -/

section GramianOptimizationAndConvexity
variable {n g m p : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype m]

/-- Per-sensor observability Gramian contribution $W_{o, i}(x_0) \in M_n(\mathbb{R})$ accumulated
from row $i$ of $C S_k(x_0)$ across steps $0 \le k < N$. -/
noncomputable def sensorChannelGramian (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
    (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range N,
    (Matrix.of fun (_ : Unit) j ↦
      (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j)ᵀ *
    Matrix.of fun (_ : Unit) j ↦
      (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j

theorem sensorChannelGramian_def (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) :
    sensorChannelGramian A G Bu C f jf u N x₀ i =
      ∑ k ∈ Finset.range N,
        (Matrix.of fun (_ : Unit) j ↦
          (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j)ᵀ *
        Matrix.of fun (_ : Unit) j ↦
          (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j := by
  rfl

@[simp, grind =]
lemma sensorChannelGramian_apply (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) (j₁ j₂ : n) :
    sensorChannelGramian A G Bu C f jf u N x₀ i j₁ j₂ =
      ∑ k ∈ Finset.range N,
        (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j₁ *
          (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j₂ := by
  simp [sensorChannelGramian, Matrix.sum_apply, Matrix.mul_apply]

/-- Every per-sensor Gramian matrix `sensorChannelGramian` is positive semidefinite. -/
theorem posSemidef_sensorChannelGramian (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
    (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) :
    (sensorChannelGramian A G Bu C f jf u N x₀ i).PosSemidef := by
  refine Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.of fun (_ : Unit) j ↦
        (C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j)

variable [Fintype p]
  (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
  (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
  (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)

/-- Continuous-relaxation observability Gramian
$W_{o, \mathrm{rel}}(\gamma, x_0) = \sum_{i \in p} \gamma_i W_{o, i}(x_0)$ linear in $\gamma$. -/
noncomputable def relaxedObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  ∑ i : p, γ i • sensorChannelGramian A G Bu C f jf u N x₀ i

theorem relaxedObsGramian_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    relaxedObsGramian A G Bu C f jf u N γ x₀ =
      ∑ i : p, γ i • sensorChannelGramian A G Bu C f jf u N x₀ i := by rfl

/-- Bundled $\mathbb{R}$-linear map $\gamma \mapsto W_{o, \mathrm{rel}}(\gamma, x_0)$ from sensor
weights `p → ℝ` to `Matrix n n ℝ`. -/
noncomputable def relaxedObsGramianLinearMap (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) : (p → ℝ) →ₗ[ℝ] Matrix n n ℝ where
  toFun γ := relaxedObsGramian A G Bu C f jf u N γ x₀
  map_add' γ₁ γ₂ := by simp [relaxedObsGramian, add_smul, Finset.sum_add_distrib]
  map_smul' c γ := by simp [relaxedObsGramian, mul_smul, Finset.smul_sum]

theorem relaxedObsGramianLinearMap_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    ⇑(relaxedObsGramianLinearMap A G Bu C f jf u N x₀) =
      fun γ ↦ relaxedObsGramian A G Bu C f jf u N γ x₀ := by rfl

@[simp, grind =]
lemma relaxedObsGramianLinearMap_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) (γ : p → ℝ) :
    relaxedObsGramianLinearMap A G Bu C f jf u N x₀ γ =
      relaxedObsGramian A G Bu C f jf u N γ x₀ := by rfl

/-- For nonnegative sensor weights ($\gamma_i \ge 0$), `relaxedObsGramian` is positive
semidefinite. -/
theorem posSemidef_relaxedObsGramian_of_nonneg (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    {γ : p → ℝ} (hγ : ∀ i, 0 ≤ γ i) (x₀ : EuclideanSpace ℝ n) :
    (relaxedObsGramian A G Bu C f jf u N γ x₀).PosSemidef :=
  Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun i _ ↦
      (posSemidef_sensorChannelGramian A G Bu C f jf u N x₀ i).smul (hγ i)

/-- Convexity (by $\mathbb{R}$-linearity) of the relaxed negative-trace sensor-placement objective
$\gamma \mapsto -\mathrm{tr}(W_{o, \mathrm{rel}}(\gamma, \hat{x}_0))$ on `p → ℝ`. -/
theorem convexOn_neg_trace_relaxedObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ
      (fun γ : p → ℝ ↦ -(relaxedObsGramian A G Bu C f jf u N γ xHat₀).trace) :=
  ((-(Matrix.traceLinearMap (n := n) (α := ℝ) (R := ℝ))).comp
    (relaxedObsGramianLinearMap A G Bu C f jf u N xHat₀)).convexOn convex_univ

/-- Convexity of the relaxed negative log-determinant sensor-placement objective
$\gamma \mapsto -\log\det(W_{o, \mathrm{rel}}(\gamma, \hat{x}_0))$ on its positive-definite domain
$\{\gamma \in \mathbb{R}^p \mid W_{o, \mathrm{rel}}(\gamma, \hat{x}_0) \succ 0\}$. -/
theorem convexOn_neg_log_det_relaxedObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) :
    ConvexOn ℝ {γ : p → ℝ | (relaxedObsGramian A G Bu C f jf u N γ xHat₀).PosDef}
      (fun γ ↦ -Real.log (relaxedObsGramian A G Bu C f jf u N γ xHat₀).det) :=
  (Matrix.convexOn_neg_log_det_posDef (ι := n)).comp_linearMap
    (relaxedObsGramianLinearMap A G Bu C f jf u N xHat₀)

variable [DecidableEq p]

/-- Replacing $(C, \gamma)$ by the reduced active-row output matrix $(\tilde{C}, \mathbf{1})$
preserves `nonlinearObsGramian` identically for every binary configuration $\gamma$. -/
theorem nonlinearObsGramian_reducedSensorMatrix {γ : p → ℝ} [Fintype {i : p // γ i ≠ 0}]
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (hγ : IsBinarySensorConfig γ) :
    nonlinearObsGramian A G Bu (reducedSensorMatrix C γ) f jf u N (fun _ ↦ 1) x₀ =
      nonlinearObsGramian A G Bu C f jf u N γ x₀ := by
  rw [nonlinearObsGramian_eq_sum, nonlinearObsGramian_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sensorSelectionMatrix_ones, Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (reducedSensorMatrix C γ)ᵀ,
    transpose_reducedSensorMatrix_mul_self C hγ]
  simp only [Matrix.mul_assoc]

/-- Exact decomposition of `nonlinearObsGramian` as $\sum_{i \in p} \gamma_i^2 W_{o, i}(x_0)$. -/
theorem nonlinearObsGramian_eq_sum_sq_smul_sensorChannelGramian
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u N γ x₀ =
      ∑ i : p, (γ i) ^ 2 • sensorChannelGramian A G Bu C f jf u N x₀ i := by
  ext j₁ j₂
  rw [nonlinearObsGramian_eq_sum, Matrix.sum_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, sensorChannelGramian_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_assoc (sensorSelectionMatrix γ) C, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, sensorSelectionMatrix_def, Matrix.diagonal_mul, Matrix.diagonal_mul]
  ring

/-- For any binary sensor configuration $\gamma \in \{0, 1\}^p$, `nonlinearObsGramian` decomposes
linearly across sensors as $\sum_{i \in p} \gamma_i W_{o, i}(x_0)$. -/
theorem nonlinearObsGramian_eq_sum_smul_sensorChannelGramian
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) {γ : p → ℝ} (hγ : IsBinarySensorConfig γ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u N γ x₀ =
      ∑ i : p, γ i • sensorChannelGramian A G Bu C f jf u N x₀ i := by
  rw [nonlinearObsGramian_eq_sum_sq_smul_sensorChannelGramian]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hγ.sq_eq_self i]

/-- On binary sensor configurations, `nonlinearObsGramian` agrees with `relaxedObsGramian`. -/
theorem nonlinearObsGramian_eq_relaxedObsGramian
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) {γ : p → ℝ} (hγ : IsBinarySensorConfig γ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u N γ x₀ =
      relaxedObsGramian A G Bu C f jf u N γ x₀ :=
  nonlinearObsGramian_eq_sum_smul_sensorChannelGramian A G Bu C f jf u N hγ x₀

/-- Determinant sensor-placement minimization objective $-\det(W_o(\gamma, \hat{x}_0))$. -/
noncomputable def sensorDetObjective (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (γ : p → ℝ) : ℝ :=
  -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).det

theorem sensorDetObjective_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) :
    sensorDetObjective A G Bu C f jf u N xHat₀ =
      fun γ ↦ -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).det := by rfl

@[simp, grind =]
lemma sensorDetObjective_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (γ : p → ℝ) :
    sensorDetObjective A G Bu C f jf u N xHat₀ γ =
      -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).det := by rfl

/-- Trace sensor-placement minimization objective $-\mathrm{tr}(W_o(\gamma, \hat{x}_0))$. -/
noncomputable def sensorTraceObjective (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (γ : p → ℝ) : ℝ :=
  -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).trace

theorem sensorTraceObjective_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) :
    sensorTraceObjective A G Bu C f jf u N xHat₀ =
      fun γ ↦ -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).trace := by rfl

@[simp, grind =]
lemma sensorTraceObjective_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (γ : p → ℝ) :
    sensorTraceObjective A G Bu C f jf u N xHat₀ γ =
      -(nonlinearObsGramian A G Bu C f jf u N γ xHat₀).trace := by rfl

/-- Order equivalence of the convexified $-\log\det$ objective and `sensorDetObjective` across
positive-definite binary sensor configurations. -/
theorem neg_log_det_relaxedObsGramian_le_iff_sensorDetObjective_le
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (xHat₀ : EuclideanSpace ℝ n)
    {γ₁ γ₂ : p → ℝ} (hγ₁ : IsBinarySensorConfig γ₁) (hγ₂ : IsBinarySensorConfig γ₂)
    (hpd₁ : (nonlinearObsGramian A G Bu C f jf u N γ₁ xHat₀).PosDef)
    (hpd₂ : (nonlinearObsGramian A G Bu C f jf u N γ₂ xHat₀).PosDef) :
    -Real.log (relaxedObsGramian A G Bu C f jf u N γ₁ xHat₀).det ≤
        -Real.log (relaxedObsGramian A G Bu C f jf u N γ₂ xHat₀).det ↔
      sensorDetObjective A G Bu C f jf u N xHat₀ γ₁ ≤
        sensorDetObjective A G Bu C f jf u N xHat₀ γ₂ := by
  rw [← nonlinearObsGramian_eq_relaxedObsGramian A G Bu C f jf u N hγ₁ xHat₀,
    ← nonlinearObsGramian_eq_relaxedObsGramian A G Bu C f jf u N hγ₂ xHat₀,
    sensorDetObjective_apply, sensorDetObjective_apply, neg_le_neg_iff, neg_le_neg_iff,
    Real.log_le_log_iff hpd₂.det_pos hpd₁.det_pos]

/-- Order equivalence between `sensorDetObjective` and the geometric-mean determinant root
$\det(W_o(\gamma, \hat{x}_0))^{1/|n|}$ on nonempty state spaces. -/
theorem sensorDetObjective_le_iff_det_rpow_inv_card_le [Nonempty n]
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (xHat₀ : EuclideanSpace ℝ n) (γ₁ γ₂ : p → ℝ) :
    sensorDetObjective A G Bu C f jf u N xHat₀ γ₁ ≤
        sensorDetObjective A G Bu C f jf u N xHat₀ γ₂ ↔
      ((nonlinearObsGramian A G Bu C f jf u N γ₂ xHat₀).det) ^
          ((1 : ℝ) / (Fintype.card n : ℝ)) ≤
        ((nonlinearObsGramian A G Bu C f jf u N γ₁ xHat₀).det) ^
          ((1 : ℝ) / (Fintype.card n : ℝ)) := by
  have hd₁ : 0 ≤ (nonlinearObsGramian A G Bu C f jf u N γ₁ xHat₀).det :=
    (posSemidef_nonlinearObsGramian A G Bu C f jf u N γ₁ xHat₀).det_nonneg
  have hd₂ : 0 ≤ (nonlinearObsGramian A G Bu C f jf u N γ₂ xHat₀).det :=
    (posSemidef_nonlinearObsGramian A G Bu C f jf u N γ₂ xHat₀).det_nonneg
  have hexp : 0 < (1 : ℝ) / (Fintype.card n : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [sensorDetObjective_apply, sensorDetObjective_apply, neg_le_neg_iff,
    ← Real.rpow_le_rpow_iff hd₂ hd₁ hexp]

/-- Global minimizer equivalence between `sensorDetObjective` and $-\det(W_o)^{1/|n|}$ on any
feasible set $S \subseteq \mathbb{R}^p$ when `Nonempty n`. -/
theorem isMinOn_sensorDetObjective_iff_isMinOn_neg_det_rpow_inv_card [Nonempty n]
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (xHat₀ : EuclideanSpace ℝ n)
    (S : Set (p → ℝ)) (γStar : p → ℝ) :
    IsMinOn (sensorDetObjective A G Bu C f jf u N xHat₀) S γStar ↔
      IsMinOn (fun γ ↦ -(((nonlinearObsGramian A G Bu C f jf u N γ xHat₀).det) ^
        ((1 : ℝ) / (Fintype.card n : ℝ)))) S γStar := by
  simp only [isMinOn_iff, neg_le_neg_iff]
  exact forall₂_congr fun γ _ ↦
    sensorDetObjective_le_iff_det_rpow_inv_card_le A G Bu C f jf u N xHat₀ γStar γ

/-- Existence of an optimal binary sensor configuration minimizing `sensorDetObjective` on any
nonempty feasible set $\mathcal{G}_\gamma \cap \{0, 1\}^p$. -/
theorem exists_optimal_sensorDetObjective (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (Gset : Set (p → ℝ))
    (hne : (Gset ∩ {γ | IsBinarySensorConfig γ}).Nonempty) :
    ∃ γStar ∈ Gset ∩ {γ | IsBinarySensorConfig γ},
      IsMinOn (sensorDetObjective A G Bu C f jf u N xHat₀)
        (Gset ∩ {γ | IsBinarySensorConfig γ}) γStar :=
  exists_isMinOn_binarySensorConfig _ Gset hne

/-- Existence of an optimal binary sensor configuration minimizing `sensorTraceObjective` on any
nonempty feasible set $\mathcal{G}_\gamma \cap \{0, 1\}^p$. -/
theorem exists_optimal_sensorTraceObjective (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (Gset : Set (p → ℝ))
    (hne : (Gset ∩ {γ | IsBinarySensorConfig γ}).Nonempty) :
    ∃ γStar ∈ Gset ∩ {γ | IsBinarySensorConfig γ},
      IsMinOn (sensorTraceObjective A G Bu C f jf u N xHat₀)
        (Gset ∩ {γ | IsBinarySensorConfig γ}) γStar :=
  exists_isMinOn_binarySensorConfig _ Gset hne

/-- Epigraph elimination for cost-penalized sensor placement: for $w \ge 0$, $c_i \ge 0$, and
$\gamma \in \{0, 1\}^p$, minimizing $-\mathrm{tr}(W_o(\gamma, \hat{x}_0)) + w t$ over $t \ge 0$
with $c^\top \gamma \le t$ attains its minimum at $t = c^\top \gamma$. -/
theorem isMinOn_sensorCostEpigraph (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) {w : ℝ} (hw : 0 ≤ w) {c γ : p → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hγ : IsBinarySensorConfig γ) :
    (c ⬝ᵥ γ) ∈ {t : ℝ | 0 ≤ t ∧ c ⬝ᵥ γ ≤ t} ∧
      IsMinOn (fun t : ℝ ↦ sensorTraceObjective A G Bu C f jf u N xHat₀ γ + w * t)
        {t : ℝ | 0 ≤ t ∧ c ⬝ᵥ γ ≤ t} (c ⬝ᵥ γ) := by
  refine ⟨⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hγ.nonneg i), le_rfl⟩, ?_⟩
  rintro t ⟨-, hct⟩; exact add_le_add_right (mul_le_mul_of_nonneg_left hct hw) _

/-- Observability-versus-cost tradeoff: if $\gamma_0$ minimizes $-\mathrm{tr}(W_o)$ on $S$ and
$\gamma_w$ minimizes $-\mathrm{tr}(W_o) + w (c^\top \gamma)$ on $S$, then
$\mathrm{tr}(W_o(\gamma_w)) \le \mathrm{tr}(W_o(\gamma_0))$ and the trace loss is bounded by
$w (c^\top \gamma_0 - c^\top \gamma_w)$. -/
theorem trace_le_and_cost_diff_of_isMinOn_sensorTraceCost (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) (w : ℝ) (c : p → ℝ) {S : Set (p → ℝ)} {γ₀ γ_w : p → ℝ}
    (hγ₀_mem : γ₀ ∈ S) (hγ_w_mem : γ_w ∈ S)
    (hγ₀ : IsMinOn (sensorTraceObjective A G Bu C f jf u N xHat₀) S γ₀)
    (hγ_w : IsMinOn
      (fun γ ↦ sensorTraceObjective A G Bu C f jf u N xHat₀ γ + w * (c ⬝ᵥ γ)) S γ_w) :
    (nonlinearObsGramian A G Bu C f jf u N γ_w xHat₀).trace ≤
        (nonlinearObsGramian A G Bu C f jf u N γ₀ xHat₀).trace ∧
      (nonlinearObsGramian A G Bu C f jf u N γ₀ xHat₀).trace -
        (nonlinearObsGramian A G Bu C f jf u N γ_w xHat₀).trace ≤
        w * (c ⬝ᵥ γ₀ - c ⬝ᵥ γ_w) := by
  have h1 : -(nonlinearObsGramian A G Bu C f jf u N γ₀ xHat₀).trace ≤
      -(nonlinearObsGramian A G Bu C f jf u N γ_w xHat₀).trace :=
    isMinOn_iff.mp hγ₀ γ_w hγ_w_mem
  have h2 : -(nonlinearObsGramian A G Bu C f jf u N γ_w xHat₀).trace + w * (c ⬝ᵥ γ_w) ≤
      -(nonlinearObsGramian A G Bu C f jf u N γ₀ xHat₀).trace + w * (c ⬝ᵥ γ₀) :=
    isMinOn_iff.mp hγ_w γ₀ hγ₀_mem
  constructor <;> linarith

/-- Under $w > 0$, the cost-penalized trace optimizer $\gamma_w$ achieves both
$c^\top \gamma_w \le c^\top \gamma_0$ and
$\mathrm{tr}(W_o(\gamma_w)) \le \mathrm{tr}(W_o(\gamma_0))$. -/
theorem cost_and_trace_le_of_isMinOn_sensorTraceCost (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) {w : ℝ} (hw : 0 < w) (c : p → ℝ) {S : Set (p → ℝ)}
    {γ₀ γ_w : p → ℝ} (hγ₀_mem : γ₀ ∈ S) (hγ_w_mem : γ_w ∈ S)
    (hγ₀ : IsMinOn (sensorTraceObjective A G Bu C f jf u N xHat₀) S γ₀)
    (hγ_w : IsMinOn
      (fun γ ↦ sensorTraceObjective A G Bu C f jf u N xHat₀ γ + w * (c ⬝ᵥ γ)) S γ_w) :
    c ⬝ᵥ γ_w ≤ c ⬝ᵥ γ₀ ∧
      (nonlinearObsGramian A G Bu C f jf u N γ_w xHat₀).trace ≤
        (nonlinearObsGramian A G Bu C f jf u N γ₀ xHat₀).trace := by
  obtain ⟨htr, hdiff⟩ := trace_le_and_cost_diff_of_isMinOn_sensorTraceCost A G Bu C f jf u N
    xHat₀ w c hγ₀_mem hγ_w_mem hγ₀ hγ_w
  have hmul : 0 ≤ w * (c ⬝ᵥ γ₀ - c ⬝ᵥ γ_w) := le_trans (sub_nonneg.mpr htr) hdiff
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hw), htr⟩

/-- Loewner horizon monotonicity of `nonlinearObsGramian`: for $N_1 \le N_2$,
$W_o(N_2) - W_o(N_1)$ is positive semidefinite. -/
theorem posSemidef_sub_nonlinearObsGramian_of_le (u : ℕ → EuclideanSpace ℝ m) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N₂ γ x₀ -
      nonlinearObsGramian A G Bu C f jf u N₁ γ x₀).PosSemidef := by
  induction hN with
  | refl => rw [sub_self]; exact Matrix.PosSemidef.zero
  | @step k _ ih =>
    rw [nonlinearObsGramian_succ, add_sub_right_comm]
    refine ih.add ?_
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self
        ((sensorSelectionMatrix γ * C) *
          stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k)

/-- Monotonicity of the trace observability metric in the observation window length:
$N_1 \le N_2 \implies \mathrm{tr}(W_o(N_1)) \le \mathrm{tr}(W_o(N_2))$. -/
theorem trace_nonlinearObsGramian_mono (u : ℕ → EuclideanSpace ℝ m) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N₁ γ x₀).trace ≤
      (nonlinearObsGramian A G Bu C f jf u N₂ γ x₀).trace := by
  have htr := (posSemidef_sub_nonlinearObsGramian_of_le A G Bu C f jf u hN γ x₀).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at htr

/-- Monotonicity of the determinant observability metric in the observation window length:
$N_1 \le N_2 \implies \det(W_o(N_1)) \le \det(W_o(N_2))$. -/
theorem det_nonlinearObsGramian_mono (u : ℕ → EuclideanSpace ℝ m) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N₁ γ x₀).det ≤
      (nonlinearObsGramian A G Bu C f jf u N₂ γ x₀).det := by
  simpa only [add_sub_cancel] using
    (posSemidef_nonlinearObsGramian A G Bu C f jf u N₁ γ x₀).det_le_det_add
      (posSemidef_sub_nonlinearObsGramian_of_le A G Bu C f jf u hN γ x₀)

end GramianOptimizationAndConvexity

/-! ### Modular set functions, submodularity bridge, and greedy prefix optimality -/

section ModularSetFunctions
variable {V p : Type*}

/-- Modularity predicate for set functions $\varphi : \mathrm{Finset}\, V \to \mathbb{R}$: there
exist $w_0 \in \mathbb{R}$ and weights $w : V \to \mathbb{R}$ such that
$\varphi(S) = w_0 + \sum_{s \in S} w(s)$ for all $S$. -/
def IsModularSetFun (φ : Finset V → ℝ) : Prop :=
  ∃ w₀ : ℝ, ∃ w : V → ℝ, ∀ S : Finset V, φ S = w₀ + ∑ s ∈ S, w s

theorem isModularSetFun_def :
    IsModularSetFun = fun φ : Finset V → ℝ ↦
      ∃ w₀ : ℝ, ∃ w : V → ℝ, ∀ S : Finset V, φ S = w₀ + ∑ s ∈ S, w s := by rfl

@[simp, grind =]
lemma isModularSetFun_iff {φ : Finset V → ℝ} :
    IsModularSetFun φ ↔ ∃ w₀ : ℝ, ∃ w : V → ℝ, ∀ S : Finset V, φ S = w₀ + ∑ s ∈ S, w s := Iff.rfl

/-- Valuation characterization of `IsModularSetFun`: $\varphi$ is modular if and only if
$\varphi(A \cup B) + \varphi(A \cap B) = \varphi(A) + \varphi(B)$ for all $A, B$. -/
theorem isModularSetFun_iff_union_add_inter [DecidableEq V] {φ : Finset V → ℝ} :
    IsModularSetFun φ ↔ ∀ A B : Finset V, φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := by
  refine ⟨fun ⟨w₀, w, hφ⟩ A B ↦ ?_, fun hmod ↦ ⟨φ ∅, fun s ↦ φ {s} - φ ∅, fun S ↦ ?_⟩⟩
  · simp only [hφ]; linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)]
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hdisj : ({a} : Finset V) ∩ S = ∅ := Finset.singleton_inter_of_notMem ha
      have hstep := hmod {a} S
      rw [Finset.singleton_union, hdisj] at hstep; rw [Finset.sum_insert ha]; linarith

/-- Negation preserves `IsModularSetFun`. -/
theorem IsModularSetFun.neg {φ : Finset V → ℝ} (hφ : IsModularSetFun φ) :
    IsModularSetFun (fun S ↦ -φ S) := by
  rcases hφ with ⟨w₀, w, h⟩
  exact ⟨-w₀, fun s ↦ -w s, fun S ↦ by dsimp only; rw [h S, neg_add, ← Finset.sum_neg_distrib]⟩

/-- Every modular set function is submodular (`TauCeti.IsSubmodular`). -/
theorem IsModularSetFun.isSubmodular [DecidableEq V] {φ : Finset V → ℝ}
    (hφ : IsModularSetFun φ) : TauCeti.IsSubmodular φ := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  exact (isModularSetFun_iff_union_add_inter.mp hφ A B).le

/-- The negation of every modular set function is submodular (`TauCeti.IsSubmodular`), so a
modular set function is simultaneously submodular and supermodular. -/
theorem IsModularSetFun.neg_isSubmodular [DecidableEq V] {φ : Finset V → ℝ}
    (hφ : IsModularSetFun φ) : TauCeti.IsSubmodular (fun S ↦ -φ S) :=
  hφ.neg.isSubmodular

/-- Lattice equivalence: $\varphi$ satisfies `IsModularSetFun` if and only if both $\varphi$ and
$-\varphi$ satisfy `TauCeti.IsSubmodular`. -/
theorem isModularSetFun_iff_isSubmodular_and_neg [DecidableEq V] {φ : Finset V → ℝ} :
    IsModularSetFun φ ↔
      TauCeti.IsSubmodular φ ∧ TauCeti.IsSubmodular (fun S ↦ -φ S) := by
  refine ⟨fun h ↦ ⟨h.isSubmodular, h.neg_isSubmodular⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [isModularSetFun_iff_union_add_inter]
  intro A B
  have hle := h₁.apply A B
  have hge := h₂.apply A B
  change φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B at hle
  change -φ (A ∪ B) + -φ (A ∩ B) ≤ -φ A + -φ B at hge
  linarith

/-- Binary indicator sensor configuration $\gamma_S : p \to \mathbb{R}$ of a sensor subset $S$. -/
def indicatorSensorConfig [DecidableEq p] (S : Finset p) (i : p) : ℝ := if i ∈ S then 1 else 0

theorem indicatorSensorConfig_def [DecidableEq p] (S : Finset p) :
    indicatorSensorConfig S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp, grind =]
lemma indicatorSensorConfig_apply [DecidableEq p] (S : Finset p) (i : p) :
    indicatorSensorConfig S i = if i ∈ S then 1 else 0 := by rfl

/-- Every subset indicator configuration `indicatorSensorConfig S` is binary. -/
theorem isBinarySensorConfig_indicatorSensorConfig [DecidableEq p] (S : Finset p) :
    IsBinarySensorConfig (indicatorSensorConfig S) := by
  rw [isBinarySensorConfig_iff]; intro i; by_cases hi : i ∈ S <;> simp [indicatorSensorConfig, hi]

/-- Prefix sensor set $S_r \subseteq p$ consisting of the first $r$ sensors under an ordering
`perm : Fin (Fintype.card p) ≃ p`. -/
def greedySensorPrefix [Fintype p] [DecidableEq p]
    (perm : Fin (Fintype.card p) ≃ p) (r : ℕ) : Finset p :=
  Finset.image perm (Finset.filter (fun j : Fin (Fintype.card p) ↦ j.val < r) Finset.univ)

theorem greedySensorPrefix_def [Fintype p] [DecidableEq p]
    (perm : Fin (Fintype.card p) ≃ p) (r : ℕ) :
    greedySensorPrefix perm r =
      Finset.image perm (Finset.filter (fun j : Fin (Fintype.card p) ↦ j.val < r) Finset.univ) := by
  rfl

@[simp]
lemma greedySensorPrefix_zero [Fintype p] [DecidableEq p]
    (perm : Fin (Fintype.card p) ≃ p) : greedySensorPrefix perm 0 = ∅ := by
  simp [greedySensorPrefix]

/-- Prefix nesting property: $r_1 \le r_2 \implies S_{r_1} \subseteq S_{r_2}$. -/
theorem greedySensorPrefix_mono [Fintype p] [DecidableEq p]
    (perm : Fin (Fintype.card p) ≃ p) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    greedySensorPrefix perm r₁ ⊆ greedySensorPrefix perm r₂ := by
  refine Finset.image_subset_image fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hr⟩

/-- For $r \le |p|$, the prefix set `greedySensorPrefix perm r` has cardinality $r$. -/
theorem card_greedySensorPrefix [Fintype p] [DecidableEq p]
    (perm : Fin (Fintype.card p) ≃ p) {r : ℕ} (hr : r ≤ Fintype.card p) :
    (greedySensorPrefix perm r).card = r := by
  rw [greedySensorPrefix_def, Finset.card_image_of_injective _ perm.injective]
  have hbij : (Finset.filter (fun j : Fin (Fintype.card p) ↦ j.val < r) Finset.univ).card =
      (Finset.range r).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦
        have hk' : k < r := Finset.mem_range.mp hk
        ⟨⟨k, lt_of_lt_of_le hk' hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  exact hbij.trans (Finset.card_range r)

/-- Every real weight function $w : p \to \mathbb{R}$ admits a nonincreasing enumeration
`perm : Fin (Fintype.card p) ≃ p` satisfying `Antitone (w ∘ perm)`. -/
theorem exists_antitone_equiv [Fintype p] (w : p → ℝ) :
    ∃ perm : Fin (Fintype.card p) ≃ p, Antitone (w ∘ perm) := by
  let e : Fin (Fintype.card p) ≃ p := (Fintype.equivFin p).symm
  exact ⟨(Tuple.sortDesc (w ∘ e)).trans e, Tuple.antitone_sortDesc (w ∘ e)⟩

/-- Exact greedy optimality for modular weights: if `perm : Fin (Fintype.card p) ≃ p` orders
$w : p \to \mathbb{R}$ nonincreasingly (`Antitone (w ∘ perm)`), then for every $r \le |p|$ the
prefix set `greedySensorPrefix perm r` maximizes $\sum_{s \in S} w(s)$ over all subsets
$S \subseteq p$ of cardinality $r$. -/
theorem sum_le_sum_greedySensorPrefix [Fintype p] [DecidableEq p] {w : p → ℝ}
    {perm : Fin (Fintype.card p) ≃ p} (hw : Antitone (w ∘ perm))
    {r : ℕ} (hr : r ≤ Fintype.card p) {S : Finset p} (hS : S.card = r) :
    ∑ s ∈ S, w s ≤ ∑ s ∈ greedySensorPrefix perm r, w s := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Finset.card_eq_zero.mp hS]
  let P : Finset (Fin (Fintype.card p)) :=
    Finset.filter (fun j : Fin (Fintype.card p) ↦ j.val < r) Finset.univ
  let T : Finset (Fin (Fintype.card p)) := S.image perm.symm
  have hP_card : P.card = r := by
    have h := card_greedySensorPrefix perm hr
    rwa [greedySensorPrefix_def, Finset.card_image_of_injective _ perm.injective] at h
  have hT_card : T.card = r := by rw [Finset.card_image_of_injective _ perm.symm.injective, hS]
  have hsum_T : ∑ s ∈ S, w s = ∑ j ∈ T, (w ∘ perm) j := by
    have hST : T.image perm = S := by ext x; simp [T]
    rw [← hST, Finset.sum_image (fun _ _ _ _ h ↦ perm.injective h)]; rfl
  have hsum_P : ∑ s ∈ greedySensorPrefix perm r, w s = ∑ j ∈ P, (w ∘ perm) j := by
    rw [greedySensorPrefix_def, Finset.sum_image (fun _ _ _ _ h ↦ perm.injective h)]; rfl
  rw [hsum_T, hsum_P]
  let c : ℝ := (w ∘ perm) ⟨r - 1, by omega⟩
  have hcard_sdiff : (T \ P).card = (P \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T P
    have h2 := Finset.card_sdiff_add_card_inter P T
    rw [Finset.inter_comm] at h1; omega
  have hTP_le : ∑ j ∈ T \ P, (w ∘ perm) j ≤ ∑ _ ∈ T \ P, c := by
    refine Finset.sum_le_sum fun j hj ↦ hw ?_
    have hjP : ¬ j.val < r := by simpa [P] using (Finset.mem_sdiff.mp hj).2
    change r - 1 ≤ j.val; omega
  have hPT_ge : ∑ _ ∈ P \ T, c ≤ ∑ j ∈ P \ T, (w ∘ perm) j := by
    refine Finset.sum_le_sum fun j hj ↦ hw ?_
    have hjP : j.val < r := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    change j.val ≤ r - 1; omega
  have hsdiff_le : ∑ j ∈ T \ P, (w ∘ perm) j ≤ ∑ j ∈ P \ T, (w ∘ perm) j :=
    calc
      ∑ j ∈ T \ P, (w ∘ perm) j ≤ ∑ _ ∈ T \ P, c := hTP_le
      _ = (T \ P).card • c := Finset.sum_const c
      _ = (P \ T).card • c := by rw [hcard_sdiff]
      _ = ∑ _ ∈ P \ T, c := (Finset.sum_const c).symm
      _ ≤ ∑ j ∈ P \ T, (w ∘ perm) j := hPT_ge
  have hT_split := (Finset.sum_inter_add_sum_sdiff T P (w ∘ perm)).symm
  have hP_split := (Finset.sum_inter_add_sum_sdiff P T (w ∘ perm)).symm
  rw [Finset.inter_comm] at hT_split; linarith

end ModularSetFunctions

/-! ### Trace modularity, submodularity, and nested greedy sensor placement -/

section TraceModularity
variable {n g m p : Type*} [Fintype n] [DecidableEq n] [Fintype g] [Fintype m]

/-- Per-sensor Euclidean sensitivity energy weight
$w_i(x_0) = \sum_{k=0}^{N-1} \sum_{j \in n} ((C S_k)_{i, j})^2 \ge 0$ contributing additively to
$\mathrm{tr}(W_o(\gamma, x_0))$. -/
noncomputable def sensorChannelTraceWeight (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
    (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ j : n,
    ((C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j) ^ 2

theorem sensorChannelTraceWeight_def (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) :
    sensorChannelTraceWeight A G Bu C f jf u N x₀ = fun i ↦
      ∑ k ∈ Finset.range N, ∑ j : n,
        ((C * stateSensitivityMatrix A G jf
          (nonlinearStateRollout A G Bu f x₀ u) u k) i j) ^ 2 := by
  rfl

@[simp, grind =]
lemma sensorChannelTraceWeight_apply (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) :
    sensorChannelTraceWeight A G Bu C f jf u N x₀ i = ∑ k ∈ Finset.range N, ∑ j : n,
      ((C * stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) i j) ^ 2 := by
  rfl

/-- The trace of `sensorChannelGramian` equals `sensorChannelTraceWeight`. -/
theorem trace_sensorChannelGramian (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) :
    (sensorChannelGramian A G Bu C f jf u N x₀ i).trace =
      sensorChannelTraceWeight A G Bu C f jf u N x₀ i := by
  rw [Matrix.trace, sensorChannelTraceWeight_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]

/-- Every per-sensor trace weight `sensorChannelTraceWeight` is nonnegative. -/
theorem sensorChannelTraceWeight_nonneg (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
    (C : Matrix p n ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (x₀ : EuclideanSpace ℝ n) (i : p) :
    0 ≤ sensorChannelTraceWeight A G Bu C f jf u N x₀ i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable [Fintype p]
  (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
  (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
  (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)

/-- Exact linear expansion of the relaxed Gramian trace across candidate sensors:
$\mathrm{tr}(W_{o, \mathrm{rel}}(\gamma, x_0)) = \sum_{i \in p} \gamma_i \, w_i(x_0)$. -/
theorem trace_relaxedObsGramian_eq_sum_mul_weight (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (relaxedObsGramian A G Bu C f jf u N γ x₀).trace =
      ∑ i : p, γ i * sensorChannelTraceWeight A G Bu C f jf u N x₀ i := by
  rw [relaxedObsGramian_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, trace_sensorChannelGramian]

variable [DecidableEq p]

/-- Exact decomposition of $\mathrm{tr}(W_o(\gamma, x_0))$ across candidate sensor channels:
$\mathrm{tr}(W_o(\gamma, x_0)) = \sum_{i \in p} \gamma_i^2 \, w_i(x_0)$. -/
theorem trace_nonlinearObsGramian_eq_sum_sq_mul_weight (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N γ x₀).trace =
      ∑ i : p, (γ i) ^ 2 * sensorChannelTraceWeight A G Bu C f jf u N x₀ i := by
  rw [nonlinearObsGramian_eq_sum_sq_smul_sensorChannelGramian, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, trace_sensorChannelGramian]

/-- Evaluated on an indicator configuration $\gamma_S$, the Gramian trace equals the sum of
`sensorChannelTraceWeight` over $s \in S$. -/
theorem trace_nonlinearObsGramian_indicatorSensorConfig (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) (S : Finset p) :
    (nonlinearObsGramian A G Bu C f jf u N (indicatorSensorConfig S) x₀).trace =
      ∑ s ∈ S, sensorChannelTraceWeight A G Bu C f jf u N x₀ s := by
  rw [trace_nonlinearObsGramian_eq_sum_sq_mul_weight, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun s hs ↦ by simp [indicatorSensorConfig, hs]
  · intro i _ hi; simp [indicatorSensorConfig, hi]

/-- The trace observability metric $S \mapsto \mathrm{tr}(W_o(\gamma_S, x_0))$ is an exact modular
set function (`IsModularSetFun`) with zero baseline and nonnegative sensor weights. -/
theorem isModularSetFun_trace_nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    IsModularSetFun (fun S : Finset p ↦
      (nonlinearObsGramian A G Bu C f jf u N (indicatorSensorConfig S) x₀).trace) :=
  ⟨0, sensorChannelTraceWeight A G Bu C f jf u N x₀, fun S ↦ by
    dsimp only; rw [zero_add, trace_nonlinearObsGramian_indicatorSensorConfig]⟩

/-- The trace observability set function $S \mapsto \mathrm{tr}(W_o(\gamma_S, x_0))$ satisfies
`TauCeti.IsSubmodular`. -/
theorem isSubmodular_trace_nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    TauCeti.IsSubmodular (fun S : Finset p ↦
      (nonlinearObsGramian A G Bu C f jf u N (indicatorSensorConfig S) x₀).trace) :=
  (isModularSetFun_trace_nonlinearObsGramian A G Bu C f jf u N x₀).isSubmodular

/-- The negative-trace minimization set function
$S \mapsto -\mathrm{tr}(W_o(\gamma_S, \hat{x}_0))$ also satisfies `TauCeti.IsSubmodular`. -/
theorem isSubmodular_sensorTraceObjective_indicatorSensorConfig (u : ℕ → EuclideanSpace ℝ m)
    (N : ℕ) (xHat₀ : EuclideanSpace ℝ n) :
    TauCeti.IsSubmodular (fun S : Finset p ↦
      sensorTraceObjective A G Bu C f jf u N xHat₀ (indicatorSensorConfig S)) :=
  (isModularSetFun_trace_nonlinearObsGramian A G Bu C f jf u N xHat₀).neg_isSubmodular

/-- Nested cardinality-$r$ optimality for trace sensor placement: ordering candidate sensors
nonincreasingly by `sensorChannelTraceWeight` produces nested sensor sets
$S_0 \subseteq S_1 \subseteq \cdots \subseteq S_{|p|}$ such that each $S_r$ globally maximizes
$\mathrm{tr}(W_o(\gamma_S, \hat{x}_0))$ over all $r$-sensor subsets $S \subseteq p$. -/
theorem trace_nonlinearObsGramian_le_greedySensorPrefix (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (xHat₀ : EuclideanSpace ℝ n) {perm : Fin (Fintype.card p) ≃ p}
    (hperm : Antitone (sensorChannelTraceWeight A G Bu C f jf u N xHat₀ ∘ perm))
    {r : ℕ} (hr : r ≤ Fintype.card p) {S : Finset p} (hS : S.card = r) :
    (nonlinearObsGramian A G Bu C f jf u N (indicatorSensorConfig S) xHat₀).trace ≤
      (nonlinearObsGramian A G Bu C f jf u N
        (indicatorSensorConfig (greedySensorPrefix perm r)) xHat₀).trace := by
  rw [trace_nonlinearObsGramian_indicatorSensorConfig,
    trace_nonlinearObsGramian_indicatorSensorConfig]
  exact sum_le_sum_greedySensorPrefix hperm hr hS

end TraceModularity

/-! ### Non-vacuity witness on a coupled two-segment system with single-sensor readout -/

section NonVacuityWitness

/-- Concrete two-state discrete-time witness with a single active binary sensor ($\gamma = (1, 0)$
on `Fin 2`) at horizon $N = 2$: the nonlinear observability Gramian is positive definite and the
stacked measurement map is locally injective around $x_0 = 0$. -/
theorem exists_two_state_single_sensor_posDef_and_local_injOn :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 1) ℝ)
      (Bu : Matrix (Fin 2) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (jf : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 2) ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 1)) (γ : Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsBinarySensorConfig γ ∧ γ 0 = 1 ∧ γ 1 = 0 ∧
      (nonlinearObsGramian A G Bu C f jf u 2 γ x₀).PosDef ∧
      ∃ U ∈ 𝓝 x₀, Set.InjOn (stackedMeasurementMap A G Bu C f u 2 γ) U := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let G : Matrix (Fin 2) (Fin 1) ℝ := 0
  let Bu : Matrix (Fin 2) (Fin 1) ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let jf : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ _ _ ↦ 0
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let γ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hbin : IsBinarySensorConfig γ := by
    rw [isBinarySensorConfig_iff]; intro i; fin_cases i <;> simp [γ]
  have hW_eq : nonlinearObsGramian A G Bu C f jf u 2 γ x₀ = 1 := by
    ext i j
    rw [nonlinearObsGramian_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;> fin_cases j <;>
      simp [A, G, C, γ, Matrix.mul_apply, Fin.sum_univ_two, sensorSelectionMatrix_def]
  have hW : (nonlinearObsGramian A G Bu C f jf u 2 γ x₀).PosDef := by
    rw [hW_eq]; exact Matrix.PosDef.one
  have hlocal := exists_nhds_injOn_stackedMeasurementMap_of_step_contDiffAt A G Bu C f jf u 2 γ x₀
    (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ by simpa [f, jf] using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) _) hW
  exact ⟨A, G, Bu, C, f, jf, u, γ, x₀, hbin, rfl, rfl, hW, hlocal⟩

end NonVacuityWitness

end Papers.arxiv_2110_00912
