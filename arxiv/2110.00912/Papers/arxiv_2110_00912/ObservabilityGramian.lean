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

public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Nonlinear Observability Jacobian, Gramian, and Local Identifiability

This module formalizes the discrete-time nonlinear state rollout, binary sensor selection,
stacked measurement mapping, uniform observability, chain-rule state sensitivity, Kronecker
observability Jacobian, nonlinear observability Gramian, local $C^1$ initial-state
identifiability, and linear time-invariant Kalman observability reduction from
`arXiv:2110.00912v4` under standard Lean axioms:

1. **Nonlinear state-space dynamics and binary sensor selection**: `nonlinearStateStep`,
   `nonlinearStateRollout`, `sensorSelectionMatrix`, `IsBinarySensorConfig`, and `sensorOutput`.
2. **Variation of constants, causal input dependence, stacked measurement map, and uniform
   observability**: `nonlinearStateRollout_congr_control`, `nonlinearStateRollout_eq_pow_add_sum`,
   `stackedMeasurementMap`, `stackedMeasurementMap_congr_control`, `obsWindowError`,
   `IsUniformlyObservableIn`, `eq_of_stackedMeasurementMap_eq`, and
   `IsUniformlyObservableIn.exists_unique_recovery`.
3. **Chain-rule sensitivity, noncommutative product order, Kronecker observability Jacobian,
   nonlinear observability Gramian, and local $C^1$ injectivity**: `euclidCLMOfMatrix`,
   `contDiffAt_stackedMeasurementMap`, `stateSensitivityMatrix`,
   `exists_ascending_sensitivity_product_counterexample`, `stackedSensitivityMatrix`,
   `hasFDerivAt_nonlinearStateRollout`, `nonlinearObsJacobian`,
   `nonlinearObsJacobian_eq_kronecker_mul`, `hasFDerivAt_stackedMeasurementMap`,
   `nonlinearObsGramian`, `posDef_nonlinearObsGramian_iff_ker_eq_bot`, and
   `exists_nhds_injOn_stackedMeasurementMap_of_posDef`.
4. **Linear time-invariant reduction**: `stateSensitivityMatrix_zero_nonlin`,
   `nonlinearObsJacobian_zero_nonlin_ones`, `nonlinearObsGramian_zero_nonlin_ones`,
   `nonlinearObsGramian_zero_nonlin_ones_posDef_card_iff_isObservable`, and
   `exists_posDef_nonlinearObsGramian_zero_nonlin_ones_iff_isObservable`.

## Main declarations

- `Papers.arxiv_2110_00912.nonlinearStateStep`,
  `Papers.arxiv_2110_00912.nonlinearStateRollout`,
  `Papers.arxiv_2110_00912.sensorSelectionMatrix`,
  `Papers.arxiv_2110_00912.IsBinarySensorConfig`,
  `Papers.arxiv_2110_00912.sensorOutput`.
- `Papers.arxiv_2110_00912.nonlinearStateRollout_eq_pow_add_sum`,
  `Papers.arxiv_2110_00912.stackedMeasurementMap`,
  `Papers.arxiv_2110_00912.obsWindowError`,
  `Papers.arxiv_2110_00912.IsUniformlyObservableIn`,
  `Papers.arxiv_2110_00912.eq_of_stackedMeasurementMap_eq`.
- `Papers.arxiv_2110_00912.euclidCLMOfMatrix`,
  `Papers.arxiv_2110_00912.stateSensitivityMatrix`,
  `Papers.arxiv_2110_00912.exists_ascending_sensitivity_product_counterexample`,
  `Papers.arxiv_2110_00912.stackedSensitivityMatrix`,
  `Papers.arxiv_2110_00912.nonlinearObsJacobian`,
  `Papers.arxiv_2110_00912.nonlinearObsJacobian_eq_kronecker_mul`,
  `Papers.arxiv_2110_00912.hasFDerivAt_nonlinearStateRollout`,
  `Papers.arxiv_2110_00912.hasFDerivAt_stackedMeasurementMap`,
  `Papers.arxiv_2110_00912.nonlinearObsGramian`,
  `Papers.arxiv_2110_00912.posDef_nonlinearObsGramian_iff_ker_eq_bot`,
  `Papers.arxiv_2110_00912.exists_nhds_injOn_stackedMeasurementMap_of_posDef`,
  `Papers.arxiv_2110_00912.nonlinearObsGramian_zero_nonlin_ones`.

## Source correspondence

In `arXiv:2110.00912v4` (``):
- `\eqref{eq:state_space_general}` (`\eqref{eq:state_space_general_a}`,
  `\eqref{eq:state_space_general_b}`): `nonlinearStateStep`, `nonlinearStateRollout`,
  `sensorSelectionMatrix`, `IsBinarySensorConfig`, `sensorOutput`.
- `\eqref{eq:obs_wind_error}`, `\eqref{eq:w_function}`, `\eqref{eq:function_x_k}`,
  ``, ``:
  `obsWindowError`, `stackedMeasurementMap`, `nonlinearStateRollout_eq_pow_add_sum`,
  `nonlinearStateRollout_congr_control`, `stackedMeasurementMap_congr_control`,
  `IsUniformlyObservableIn`, `eq_of_stackedMeasurementMap_eq`,
  `IsUniformlyObservableIn.exists_unique_recovery`.
- `\eqref{eq:LTI-DT}`, `\eqref{eq:obs_gramian_x0}`, `\eqref{eq:obs_jacobian_x0}`, chain-rule
  sensitivity (descending time-ordered left product $M_{k-1} \cdots M_0$ of
  $M_j = A + G \frac{\partial f}{\partial x}(x[j], u[j], j)$), local injectivity, and LTI
  observability reduction: `stateSensitivityMatrix`, `stackedSensitivityMatrix`,
  `nonlinearObsJacobian`, `nonlinearObsJacobian_eq_kronecker_mul`,
  `hasFDerivAt_nonlinearStateRollout`, `hasFDerivAt_stackedMeasurementMap`,
  `nonlinearObsGramian`, `isSymm_nonlinearObsGramian`, `posSemidef_nonlinearObsGramian`,
  `nonlinearObsGramian_eq_sum`, `posDef_nonlinearObsGramian_iff_ker_eq_bot`,
  `exists_nhds_injOn_stackedMeasurementMap_of_posDef`, `stateSensitivityMatrix_zero_nonlin`,
  `nonlinearObsJacobian_zero_nonlin_ones`, `nonlinearObsGramian_zero_nonlin_ones`,
  `nonlinearObsGramian_zero_nonlin_ones_posDef_card_iff_isObservable`,
  `exists_posDef_nonlinearObsGramian_zero_nonlin_ones_iff_isObservable`.

## Formalization Notes

In `arXiv:2110.00912v4` Section III (unnumbered display at line 466), the sensitivity derivative
is written as $\frac{\partial x[k]}{\partial x[0]} = \prod_{j=0}^{k-1} A + G
\frac{\partial f}{\partial x}(x, u, j)$ without parentheses around the factor
$M_j = A + G \frac{\partial f}{\partial x}(x[j], u[j], j)$
and without specifying the descending (left-multiplied) product order $M_{k-1} \cdots M_0$
mandated by the multivariable chain rule. Here `stateSensitivityMatrix` defines the exact
left-multiplied recursion $S_0 = I$, $S_{k+1} = M_k S_k$ verified by
`hasFDerivAt_nonlinearStateRollout`, while `exists_ascending_sensitivity_product_counterexample`
exhibits an autonomous $C^1$ system on $\mathbb{R}^2$ at $k = 2$ ($N = 3$) for which
$M_1 M_0 \ne M_0 M_1$ and the ascending product $M_0 M_1$ is not a Fréchet derivative of
$x_0' \mapsto x[2](x_0')$ at $x_0$.
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix
open scoped Topology

/-! ### Nonlinear state-space dynamics and binary sensor selection -/

section NonlinearStateSpace
variable {n g m : Type*} [Fintype n] [Fintype g] [Fintype m]
  (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ)
  (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)

/-- One-step nonlinear state transition $x^+ = A x + G f(k, x, u) + B_{\mathrm{u}} u$. -/
noncomputable def nonlinearStateStep (k : ℕ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + G *ᵥ (f k x u).ofLp + Bu *ᵥ u.ofLp)

theorem nonlinearStateStep_def (k : ℕ) :
    nonlinearStateStep A G Bu f k = fun x u ↦
      WithLp.toLp 2 (A *ᵥ x.ofLp + G *ᵥ (f k x u).ofLp + Bu *ᵥ u.ofLp) := by rfl

@[simp, grind =]
lemma ofLp_nonlinearStateStep (k : ℕ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (nonlinearStateStep A G Bu f k x u).ofLp =
      A *ᵥ x.ofLp + G *ᵥ (f k x u).ofLp + Bu *ᵥ u.ofLp := by rfl

@[simp]
lemma nonlinearStateStep_apply (k : ℕ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (i : n) :
    nonlinearStateStep A G Bu f k x u i =
      (A *ᵥ x.ofLp) i + (G *ᵥ (f k x u).ofLp) i + (Bu *ᵥ u.ofLp) i := by rfl

/-- Discrete-time state trajectory $k \mapsto x[k]$ generated from $x_0$ and input $u$. -/
noncomputable def nonlinearStateRollout (x₀ : EuclideanSpace ℝ n)
    (u : ℕ → EuclideanSpace ℝ m) : ℕ → EuclideanSpace ℝ n :=
  Dynamics.stateRollout (nonlinearStateStep A G Bu f) x₀ u

theorem nonlinearStateRollout_def (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    nonlinearStateRollout A G Bu f x₀ u =
      Dynamics.stateRollout (nonlinearStateStep A G Bu f) x₀ u := by rfl

@[simp, grind =]
lemma nonlinearStateRollout_zero (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    nonlinearStateRollout A G Bu f x₀ u 0 = x₀ := by rfl

@[simp, grind =]
lemma nonlinearStateRollout_succ (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m)
    (k : ℕ) :
    nonlinearStateRollout A G Bu f x₀ u (k + 1) =
      nonlinearStateStep A G Bu f k (nonlinearStateRollout A G Bu f x₀ u k) (u k) := by rfl

/-- Strict input causality of `nonlinearStateRollout`: $x[k]$ depends only on
$u[0], \dots, u[k - 1]$. -/
theorem nonlinearStateRollout_congr_control {A : Matrix n n ℝ} {G : Matrix n g ℝ}
    {Bu : Matrix n m ℝ}
    {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {x₀ : EuclideanSpace ℝ n} {u₁ u₂ : ℕ → EuclideanSpace ℝ m} {k : ℕ}
    (hu : ∀ j < k, u₁ j = u₂ j) :
    nonlinearStateRollout A G Bu f x₀ u₁ k = nonlinearStateRollout A G Bu f x₀ u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Variation-of-constants expansion for `nonlinearStateRollout` at step $k$:
$x[k] = A^k x_0 + \sum_{j=0}^{k-1} A^{k-1-j}(G f(j, x[j], u[j]) + B_{\mathrm{u}} u[j])$. -/
theorem nonlinearStateRollout_eq_pow_add_sum [DecidableEq n]
    (x₀ : EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    (nonlinearStateRollout A G Bu f x₀ u k).ofLp =
      (A ^ k) *ᵥ x₀.ofLp + ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ
        (G *ᵥ (f j (nonlinearStateRollout A G Bu f x₀ u j) (u j)).ofLp + Bu *ᵥ (u j).ofLp) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nonlinearStateRollout_succ, ofLp_nonlinearStateStep, ih, mulVec_add, mulVec_mulVec,
      ← pow_succ', Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec,
      show A *ᵥ ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ
          (G *ᵥ (f j (nonlinearStateRollout A G Bu f x₀ u j) (u j)).ofLp + Bu *ᵥ (u j).ofLp) =
        ∑ j ∈ Finset.range k, A *ᵥ ((A ^ (k - 1 - j)) *ᵥ
          (G *ᵥ (f j (nonlinearStateRollout A G Bu f x₀ u j) (u j)).ofLp + Bu *ᵥ (u j).ofLp))
        from map_sum A.mulVecLin _ _]
    simp only [add_assoc]; congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mulVec_mulVec, ← pow_succ', show k - 1 - j + 1 = k - j by omega]

end NonlinearStateSpace

section SensorSelection
variable {n p : Type*}

/-- Diagonal sensor selection matrix $\Gamma = \mathrm{Diag}(\gamma) \in M_p(\mathbb{R})$. -/
def sensorSelectionMatrix [DecidableEq p] (γ : p → ℝ) : Matrix p p ℝ := Matrix.diagonal γ

theorem sensorSelectionMatrix_def [DecidableEq p] (γ : p → ℝ) :
    sensorSelectionMatrix γ = Matrix.diagonal γ := by rfl

@[simp, grind =]
lemma sensorSelectionMatrix_apply_same [DecidableEq p] (γ : p → ℝ) (i : p) :
    sensorSelectionMatrix γ i i = γ i := Matrix.diagonal_apply_eq γ i

@[simp, grind =]
lemma sensorSelectionMatrix_apply_ne [DecidableEq p] (γ : p → ℝ) {i j : p} (hij : i ≠ j) :
    sensorSelectionMatrix γ i j = 0 := Matrix.diagonal_apply_ne γ hij

@[simp]
lemma sensorSelectionMatrix_ones [DecidableEq p] :
    sensorSelectionMatrix (fun _ : p ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one

@[simp]
lemma transpose_sensorSelectionMatrix [DecidableEq p] (γ : p → ℝ) :
    (sensorSelectionMatrix γ)ᵀ = sensorSelectionMatrix γ := Matrix.diagonal_transpose γ

/-- Binary sensor configuration predicate: $\gamma_i \in \{0, 1\}$ for every $i \in p$. -/
def IsBinarySensorConfig (γ : p → ℝ) : Prop := ∀ i, γ i = 0 ∨ γ i = 1

theorem isBinarySensorConfig_def :
    IsBinarySensorConfig = fun γ : p → ℝ ↦ ∀ i, γ i = 0 ∨ γ i = 1 := by rfl

@[simp, grind =]
lemma isBinarySensorConfig_iff {γ : p → ℝ} :
    IsBinarySensorConfig γ ↔ ∀ i, γ i = 0 ∨ γ i = 1 := Iff.rfl

/-- Every coordinate of a binary sensor configuration is nonnegative. -/
theorem IsBinarySensorConfig.nonneg {γ : p → ℝ} (hγ : IsBinarySensorConfig γ) (i : p) :
    0 ≤ γ i := by rcases hγ i with h | h <;> simp [h]

/-- Every coordinate of a binary sensor configuration is at most $1$. -/
theorem IsBinarySensorConfig.le_one {γ : p → ℝ} (hγ : IsBinarySensorConfig γ) (i : p) :
    γ i ≤ 1 := by rcases hγ i with h | h <;> simp [h]

/-- Every coordinate of a binary sensor configuration satisfies $\gamma_i^2 = \gamma_i$. -/
theorem IsBinarySensorConfig.sq_eq_self {γ : p → ℝ} (hγ : IsBinarySensorConfig γ) (i : p) :
    (γ i) ^ 2 = γ i := by rcases hγ i with h | h <;> simp [h]

/-- Every binary sensor coordinate is multiplicative-idempotent ($\gamma_i \gamma_i = \gamma_i$). -/
theorem IsBinarySensorConfig.mul_self {γ : p → ℝ} (hγ : IsBinarySensorConfig γ) (i : p) :
    γ i * γ i = γ i := by simpa [sq] using hγ.sq_eq_self i

/-- For a binary sensor configuration $\gamma \in \{0, 1\}^p$, $\Gamma^\top \Gamma = \Gamma$. -/
theorem IsBinarySensorConfig.transpose_sensorSelectionMatrix_mul_self [Fintype p]
    [DecidableEq p] {γ : p → ℝ} (hγ : IsBinarySensorConfig γ) :
    (sensorSelectionMatrix γ)ᵀ * sensorSelectionMatrix γ = sensorSelectionMatrix γ := by
  rw [transpose_sensorSelectionMatrix, sensorSelectionMatrix_def, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext hγ.mul_self)

/-- Sensor measurement output $y = \Gamma C x \in \mathbb{R}^p$ in Euclidean $L^2$ coordinates. -/
noncomputable def sensorOutput [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (γ : p → ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 ((sensorSelectionMatrix γ * C) *ᵥ x.ofLp)

theorem sensorOutput_def [Fintype n] [Fintype p] [DecidableEq p] (C : Matrix p n ℝ) (γ : p → ℝ) :
    sensorOutput C γ = fun x ↦ WithLp.toLp 2 ((sensorSelectionMatrix γ * C) *ᵥ x.ofLp) := by rfl

@[simp, grind =]
lemma ofLp_sensorOutput [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (γ : p → ℝ) (x : EuclideanSpace ℝ n) :
    (sensorOutput C γ x).ofLp = (sensorSelectionMatrix γ * C) *ᵥ x.ofLp := by rfl

@[simp]
lemma sensorOutput_apply [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (γ : p → ℝ) (x : EuclideanSpace ℝ n) (i : p) :
    sensorOutput C γ x i = γ i * (C *ᵥ x.ofLp) i := by
  change ((Matrix.diagonal γ * C) *ᵥ x.ofLp) i = γ i * (C *ᵥ x.ofLp) i
  simp [Matrix.mulVec, Matrix.diagonal_mul, dotProduct, Finset.mul_sum, mul_assoc]

end SensorSelection

/-! ### Stacked measurement map, observation error, and uniform observability -/

section StackedMeasurementsAndObservability
variable {n g m p : Type*} [Fintype n] [Fintype g] [Fintype m] [Fintype p] [DecidableEq p]
  (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
  (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)

/-- Stacked $N$-step measurement map $g(\gamma, x_0) \in \mathbb{R}^{N p}$ modeled in
`EuclideanSpace ℝ (Fin N × p)`, whose $(t, i)$ entry is channel $i$ of $y[t] = \Gamma C x[t]$. -/
noncomputable def stackedMeasurementMap (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ (Fin N × p) :=
  WithLp.toLp 2 fun ti ↦ sensorOutput C γ (nonlinearStateRollout A G Bu f x₀ u ti.1.val) ti.2

theorem stackedMeasurementMap_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ) :
    stackedMeasurementMap A G Bu C f u N γ = fun x₀ ↦ WithLp.toLp 2 fun ti ↦
      sensorOutput C γ (nonlinearStateRollout A G Bu f x₀ u ti.1.val) ti.2 := by rfl

@[simp, grind =]
lemma stackedMeasurementMap_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) (ti : Fin N × p) :
    stackedMeasurementMap A G Bu C f u N γ x₀ ti =
      sensorOutput C γ (nonlinearStateRollout A G Bu f x₀ u ti.1.val) ti.2 := by rfl

/-- Causal input dependence of the $N$-step stacked measurement map: $g(\gamma, x_0)$ depends only
on the control inputs $u[0], \dots, u[N - 2]$ (indices $j < N - 1$). -/
theorem stackedMeasurementMap_congr_control {A : Matrix n n ℝ} {G : Matrix n g ℝ}
    {Bu : Matrix n m ℝ} {C : Matrix p n ℝ}
    {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ m} {N : ℕ} {γ : p → ℝ} {x₀ : EuclideanSpace ℝ n}
    (hu : ∀ j < N - 1, u₁ j = u₂ j) :
    stackedMeasurementMap A G Bu C f u₁ N γ x₀ = stackedMeasurementMap A G Bu C f u₂ N γ x₀ := by
  ext ⟨t, i⟩; simp only [stackedMeasurementMap_apply]
  rw [nonlinearStateRollout_congr_control fun j hj ↦ hu j (by omega)]

/-- Observation-window measurement residual $h(\gamma, x_0) = \tilde{y} - g(\gamma, x_0)$. -/
noncomputable def obsWindowError (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (yTilde : EuclideanSpace ℝ (Fin N × p)) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (Fin N × p) :=
  yTilde - stackedMeasurementMap A G Bu C f u N γ x₀

theorem obsWindowError_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (yTilde : EuclideanSpace ℝ (Fin N × p)) (γ : p → ℝ) :
    obsWindowError A G Bu C f u N yTilde γ =
      fun x₀ ↦ yTilde - stackedMeasurementMap A G Bu C f u N γ x₀ := by rfl

@[simp, grind =]
lemma obsWindowError_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (yTilde : EuclideanSpace ℝ (Fin N × p)) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n)
    (ti : Fin N × p) :
    obsWindowError A G Bu C f u N yTilde γ x₀ ti =
      yTilde ti - stackedMeasurementMap A G Bu C f u N γ x₀ ti := by rfl

@[simp]
lemma obsWindowError_self (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    obsWindowError A G Bu C f u N (stackedMeasurementMap A G Bu C f u N γ x₀) γ x₀ = 0 :=
  sub_self _

/-- The observation-window residual vanishes if and only if $\tilde{y} = g(\gamma, x_0)$. -/
theorem obsWindowError_eq_zero_iff {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ}
    {C : Matrix p n ℝ} {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {u : ℕ → EuclideanSpace ℝ m} {N : ℕ}
    {yTilde : EuclideanSpace ℝ (Fin N × p)} {γ : p → ℝ} {x₀ : EuclideanSpace ℝ n} :
    obsWindowError A G Bu C f u N yTilde γ x₀ = 0 ↔
      yTilde = stackedMeasurementMap A G Bu C f u N γ x₀ := sub_eq_zero

/-- Uniform observability on operating region $\mathcal{X}$ with admissible inputs in $\mathcal{U}$:
for every input sequence $u : \mathbb{N} \to \mathcal{U}$, there exists $N > 0$ such that
$x_0 \mapsto g(\gamma, x_0)$ is injective on $\mathcal{X}$. -/
def IsUniformlyObservableIn (Xset : Set (EuclideanSpace ℝ n)) (Uset : Set (EuclideanSpace ℝ m))
    (γ : p → ℝ) : Prop :=
  ∀ u : ℕ → EuclideanSpace ℝ m, (∀ k, u k ∈ Uset) →
    ∃ N > 0, Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) Xset

theorem isUniformlyObservableIn_def (Xset : Set (EuclideanSpace ℝ n))
    (Uset : Set (EuclideanSpace ℝ m)) :
    IsUniformlyObservableIn A G Bu C f Xset Uset = fun γ ↦
      ∀ u : ℕ → EuclideanSpace ℝ m, (∀ k, u k ∈ Uset) →
        ∃ N > 0, Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) Xset := by rfl

@[simp, grind =]
lemma isUniformlyObservableIn_iff {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ}
    {C : Matrix p n ℝ} {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γ : p → ℝ} :
    IsUniformlyObservableIn A G Bu C f Xset Uset γ ↔
      ∀ u : ℕ → EuclideanSpace ℝ m, (∀ k, u k ∈ Uset) →
        ∃ N > 0, Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) Xset := Iff.rfl

/-- Unique initial-state recovery from injectivity of `stackedMeasurementMap`. -/
theorem eq_of_stackedMeasurementMap_eq {A : Matrix n n ℝ} {G : Matrix n g ℝ} {Bu : Matrix n m ℝ}
    {C : Matrix p n ℝ} {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {u : ℕ → EuclideanSpace ℝ m} {N : ℕ} {γ : p → ℝ} {Xset : Set (EuclideanSpace ℝ n)}
    (hinj : Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) Xset)
    {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ∈ Xset) (hx₂ : x₂ ∈ Xset)
    (heq : stackedMeasurementMap A G Bu C f u N γ x₁ =
      stackedMeasurementMap A G Bu C f u N γ x₂) : x₁ = x₂ := hinj hx₁ hx₂ heq

/-- Under `IsUniformlyObservableIn`, for every admissible input sequence there exists an
observation window $N > 0$ on which $h(\gamma, x_0) = 0$ uniquely recovers $x_0 \in \mathcal{X}$. -/
theorem IsUniformlyObservableIn.exists_unique_recovery {A : Matrix n n ℝ} {G : Matrix n g ℝ}
    {Bu : Matrix n m ℝ} {C : Matrix p n ℝ}
    {f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g}
    {Xset : Set (EuclideanSpace ℝ n)} {Uset : Set (EuclideanSpace ℝ m)} {γ : p → ℝ}
    (hobs : IsUniformlyObservableIn A G Bu C f Xset Uset γ)
    {u : ℕ → EuclideanSpace ℝ m} (hu : ∀ k, u k ∈ Uset) :
    ∃ N > 0, ∀ yTilde : EuclideanSpace ℝ (Fin N × p), ∀ x₁ ∈ Xset, ∀ x₂ ∈ Xset,
      obsWindowError A G Bu C f u N yTilde γ x₁ = 0 →
      obsWindowError A G Bu C f u N yTilde γ x₂ = 0 → x₁ = x₂ := by
  obtain ⟨N, hN, hinj⟩ := hobs u hu
  refine ⟨N, hN, fun yTilde x₁ hx₁ x₂ hx₂ h₁ h₂ ↦ hinj hx₁ hx₂ ?_⟩
  rw [← obsWindowError_eq_zero_iff.mp h₁, obsWindowError_eq_zero_iff.mp h₂]

end StackedMeasurementsAndObservability

/-! ### Sensitivity chain rule, observability Jacobian, Gramian, and LTI reduction -/

section EuclidCLM
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Continuous $\mathbb{R}$-linear map `EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α` induced by
matrix-vector multiplication by `M : Matrix α β ℝ`. -/
noncomputable def euclidCLMOfMatrix (M : Matrix α β ℝ) :
    EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (β → ℝ)).toLinearMap))

theorem euclidCLMOfMatrix_def (M : Matrix α β ℝ) :
    euclidCLMOfMatrix M = LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap.comp
        (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (β → ℝ)).toLinearMap)) := by rfl

@[simp, grind =]
lemma ofLp_euclidCLMOfMatrix_apply (M : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (euclidCLMOfMatrix M x).ofLp = M *ᵥ x.ofLp := by rfl

theorem euclidCLMOfMatrix_apply (M : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    euclidCLMOfMatrix M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by rfl

/-- Agreement of `euclidCLMOfMatrix` with `Matrix.toEuclideanLin`. -/
theorem euclidCLMOfMatrix_eq_toEuclideanLin [DecidableEq β] (M : Matrix α β ℝ) :
    euclidCLMOfMatrix M = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by
  ext x i; rfl

@[simp]
lemma euclidCLMOfMatrix_zero : euclidCLMOfMatrix (0 : Matrix α β ℝ) = 0 := by ext x i; simp

@[simp]
lemma euclidCLMOfMatrix_one [DecidableEq α] :
    euclidCLMOfMatrix (1 : Matrix α α ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α) := by
  ext x i; simp

/-- Additivity of `euclidCLMOfMatrix` in the matrix argument. -/
theorem euclidCLMOfMatrix_add (M N : Matrix α β ℝ) :
    euclidCLMOfMatrix (M + N) = euclidCLMOfMatrix M + euclidCLMOfMatrix N := by
  ext x i; simp [Matrix.add_mulVec]

/-- Functoriality of `euclidCLMOfMatrix` with respect to matrix multiplication. -/
theorem euclidCLMOfMatrix_mul (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    euclidCLMOfMatrix (M * N) = (euclidCLMOfMatrix M).comp (euclidCLMOfMatrix N) := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-- Injectivity of `euclidCLMOfMatrix M` iff `LinearMap.ker M.mulVecLin = ⊥`. -/
theorem injective_euclidCLMOfMatrix_iff (M : Matrix α β ℝ) :
    Function.Injective (euclidCLMOfMatrix M) ↔ LinearMap.ker M.mulVecLin = ⊥ := by
  rw [injective_iff_map_eq_zero (euclidCLMOfMatrix M), Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx : euclidCLMOfMatrix M (WithLp.toLp 2 v) = 0 := by ext i; simpa using congrFun hv i
    exact congrArg WithLp.ofLp (h _ hx)
  · have hv : x.ofLp ∈ LinearMap.ker M.mulVecLin := congrArg WithLp.ofLp hx
    ext i; exact congrFun (h _ hv) i

end EuclidCLM

section RolloutRegularity
variable {n g m p : Type*} [Fintype n] [Fintype g] [Fintype m] [Fintype p] [DecidableEq p]

/-- Propagation of $C^1$ regularity along the $N$-step rollout to `stackedMeasurementMap`:
if $x \mapsto f(t, x, u[t])$ is $C^1$ at $x[t]$ for all $t < N$, then `stackedMeasurementMap` is
$C^1$ at $x_0$. -/
theorem contDiffAt_stackedMeasurementMap (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
    (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n)
    (hf : ∀ t < N, ContDiffAt ℝ 1 (fun x ↦ f t x (u t))
      (nonlinearStateRollout A G Bu f x₀ u t)) :
    ContDiffAt ℝ 1 (stackedMeasurementMap A G Bu C f u N γ) x₀ := by
  have hstate : ∀ k ≤ N, ContDiffAt ℝ 1
      (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u k) x₀ := by
    intro k hk
    induction k with
    | zero => exact contDiffAt_id
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      have ihk := ih hkN.le
      have hA := (euclidCLMOfMatrix A).contDiff.contDiffAt.comp x₀ ihk
      have hf_comp : ContDiffAt ℝ 1
          ((fun x ↦ f k x (u k)) ∘ fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u k) x₀ :=
        ContDiffAt.comp x₀ (hf k hkN) ihk
      have hG := (euclidCLMOfMatrix G).contDiff.contDiffAt.comp x₀ hf_comp
      have hc : ContDiffAt ℝ 1
          (fun _ : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (Bu *ᵥ (u k).ofLp)) x₀ := contDiffAt_const
      convert (hA.add hG).add hc using 1
      funext x₀'; ext i; simp
  have hpi : ContDiffAt ℝ 1 (fun x₀' (ti : Fin N × p) ↦
      sensorOutput C γ (nonlinearStateRollout A G Bu f x₀' u ti.1.val) ti.2) x₀ := by
    rw [contDiffAt_pi]; intro ⟨t, i⟩
    have hout := (euclidCLMOfMatrix (sensorSelectionMatrix γ * C)).contDiff.contDiffAt.comp x₀
      (hstate t.val t.isLt.le)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : p ↦ ℝ) i).contDiff.contDiffAt).comp x₀ hout
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × p ↦ ℝ)).symm.contDiff.contDiffAt.comp
    x₀ hpi

end RolloutRegularity

section SensitivityAndGramian
variable {n g m p : Type*} [Fintype n] [DecidableEq n] [Fintype g]

/-- Time-ordered initial-state sensitivity matrix $S_k = \frac{\partial x[k]}{\partial x_0}$ along
a trajectory $(x, u)$, defined recursively by $S_0 = I$ and
$S_{k+1} = (A + G J_f(k, x[k], u[k])) S_k$. -/
def stateSensitivityMatrix (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 => (A + G * jf k (x k) (u k)) * stateSensitivityMatrix A G jf x u k

theorem stateSensitivityMatrix_def (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    stateSensitivityMatrix A G jf x u =
      Nat.rec 1 (fun k Sk ↦ (A + G * jf k (x k) (u k)) * Sk) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [stateSensitivityMatrix, ih]

@[simp, grind =]
lemma stateSensitivityMatrix_zero (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) :
    stateSensitivityMatrix A G jf x u 0 = 1 := by rfl

@[simp, grind =]
lemma stateSensitivityMatrix_succ (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    stateSensitivityMatrix A G jf x u (k + 1) =
      (A + G * jf k (x k) (u k)) * stateSensitivityMatrix A G jf x u k := by rfl

/-- Vertically stacked $N$-step sensitivity matrix in $M_{(N \times n) \times n}(\mathbb{R})$. -/
def stackedSensitivityMatrix (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) :
    Matrix (Fin N × n) n ℝ :=
  Matrix.of fun ti j ↦ stateSensitivityMatrix A G jf x u ti.1.val ti.2 j

theorem stackedSensitivityMatrix_def (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) :
    stackedSensitivityMatrix A G jf x u N =
      Matrix.of fun ti j ↦ stateSensitivityMatrix A G jf x u ti.1.val ti.2 j := by rfl

@[simp, grind =]
lemma stackedSensitivityMatrix_apply (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (ti : Fin N × n) (j : n) :
    stackedSensitivityMatrix A G jf x u N ti j =
      stateSensitivityMatrix A G jf x u ti.1.val ti.2 j := by rfl

/-- Linear time-invariant sensitivity reduction: when $G = 0$, $S_k = A^k$. -/
@[simp]
theorem stateSensitivityMatrix_zero_nonlin (A : Matrix n n ℝ)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (u : ℕ → EuclideanSpace ℝ m) (k : ℕ) :
    stateSensitivityMatrix A (0 : Matrix n g ℝ) jf x u k = A ^ k := by
  induction k with | zero => simp | succ k ih => simp [ih, pow_succ']

variable [Fintype m]

/-- Fréchet derivative chain rule for `nonlinearStateRollout`: if at each step $t < N$ the
nonlinearity $x \mapsto f(t, x, u[t])$ has Fréchet derivative $J_f(t, x[t], u[t])$ at $x[t]$, then
for every $k \le N$ the map $x_0' \mapsto x[k](x_0')$ has Fréchet derivative
`euclidCLMOfMatrix (stateSensitivityMatrix ... k)` at $x_0$. -/
theorem hasFDerivAt_nonlinearStateRollout (A : Matrix n n ℝ) (G : Matrix n g ℝ)
    (Bu : Matrix n m ℝ) (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
    (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)
    (u : ℕ → EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) {N : ℕ}
    (hf : ∀ t < N, HasFDerivAt (fun x ↦ f t x (u t))
      (euclidCLMOfMatrix (jf t (nonlinearStateRollout A G Bu f x₀ u t) (u t)))
      (nonlinearStateRollout A G Bu f x₀ u t))
    {k : ℕ} (hk : k ≤ N) :
    HasFDerivAt (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u k)
      (euclidCLMOfMatrix
        (stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k)) x₀ := by
  induction k with
  | zero => rw [stateSensitivityMatrix_zero, euclidCLMOfMatrix_one]; exact hasFDerivAt_id x₀
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have ihk := ih hkN.le
    have hlinA := (euclidCLMOfMatrix A).hasFDerivAt.comp x₀ ihk
    have hf_comp : HasFDerivAt
        ((fun x ↦ f k x (u k)) ∘ fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u k)
        ((euclidCLMOfMatrix (jf k (nonlinearStateRollout A G Bu f x₀ u k) (u k))).comp
          (euclidCLMOfMatrix
            (stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k))) x₀ :=
      HasFDerivAt.comp x₀ (hf k hkN) ihk
    have hnonlin := (euclidCLMOfMatrix G).hasFDerivAt.comp x₀ hf_comp
    have hsum := (hlinA.add hnonlin).add_const (WithLp.toLp 2 (Bu *ᵥ (u k).ofLp))
    convert hsum using 1
    · funext x₀'; ext i; simp
    · rw [← euclidCLMOfMatrix_mul, ← euclidCLMOfMatrix_mul, ← euclidCLMOfMatrix_mul,
        ← euclidCLMOfMatrix_add, stateSensitivityMatrix_succ, Matrix.add_mul, Matrix.mul_assoc]

/-- Noncommutativity of the discrete-time chain-rule sensitivity product: on `Fin 2`, there exist
matrices $A, G \in M_2(\mathbb{R})$, $B_{\mathrm{u}} = 0$, a smooth autonomous state-dependent
nonlinearity $f$ with exact Fréchet derivative $J_f$, zero control $u = 0$, and an initial state
$x_0 \in \mathbb{R}^2$ such that at step $k = 2$ ($N = 3$) the Fréchet derivative of
$x_0' \mapsto x[2](x_0')$ at $x_0$ is induced by the descending product
$M_1 M_0 = \mathrm{stateSensitivityMatrix}\dots 2$, whereas $M_1 M_0 \ne M_0 M_1$ and the
ascending product $M_0 M_1$ is not a Fréchet derivative of $x_0' \mapsto x[2](x_0')$ at $x_0$. -/
theorem exists_ascending_sensitivity_product_counterexample :
    ∃ (A G : Matrix (Fin 2) (Fin 2) ℝ) (Bu : Matrix (Fin 2) (Fin 1) ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (jf : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 1)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      Bu = 0 ∧ u = 0 ∧
      (∀ t < 3, ContDiffAt ℝ 1 (fun x ↦ f t x (u t))
        (nonlinearStateRollout A G Bu f x₀ u t)) ∧
      (∀ t < 3, HasFDerivAt (fun x ↦ f t x (u t))
        (euclidCLMOfMatrix (jf t (nonlinearStateRollout A G Bu f x₀ u t) (u t)))
        (nonlinearStateRollout A G Bu f x₀ u t)) ∧
      stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u 2 =
        (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
          (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) ∧
      HasFDerivAt (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u 2)
        (euclidCLMOfMatrix
          ((A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
            (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)))) x₀ ∧
      (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
          (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) ≠
        (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) *
          (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) ∧
      ¬ HasFDerivAt (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u 2)
        (euclidCLMOfMatrix
          ((A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) *
            (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)))) x₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Bu : Matrix (Fin 2) (Fin 1) ℝ := 0
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x _ ↦ (p0 x) ^ 2 • e0
  let jf : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ x _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * p0 x else 0
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
  have hf_diff : ∀ t < 3, ContDiffAt ℝ 1 (fun x ↦ f t x (u t))
      (nonlinearStateRollout A G Bu f x₀ u t) := fun _ _ ↦
    ((p0.contDiff.pow 2).smul_const e0).contDiffAt
  have hf_fderiv : ∀ t < 3, HasFDerivAt (fun x ↦ f t x (u t))
      (euclidCLMOfMatrix (jf t (nonlinearStateRollout A G Bu f x₀ u t) (u t)))
      (nonlinearStateRollout A G Bu f x₀ u t) := by
    intro t _; set y := nonlinearStateRollout A G Bu f x₀ u t
    refine (((p0.hasFDerivAt (x := y)).pow 2).smul_const e0).congr_fderiv ?_
    ext v i; fin_cases i <;> simp [p0, jf, e0, Matrix.mulVec, dotProduct]
  have hS2 : stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u 2 =
      (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
        (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) := by
    simp [stateSensitivityMatrix_succ, stateSensitivityMatrix_zero]
  have hfderiv2 : HasFDerivAt (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u 2)
      (euclidCLMOfMatrix
        ((A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
          (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)))) x₀ := by
    rw [← hS2]
    exact hasFDerivAt_nonlinearStateRollout A G Bu f jf u x₀ hf_fderiv (by decide : 2 ≤ 3)
  have hx0 : nonlinearStateRollout A G Bu f x₀ u 0 = x₀ :=
    nonlinearStateRollout_zero A G Bu f x₀ u
  have hp0_x0 : p0 x₀ = 0 := by rfl
  have hp0_x1 : p0 (nonlinearStateRollout A G Bu f x₀ u 1) = 1 := by
    rw [nonlinearStateRollout_succ, hx0]
    change (nonlinearStateStep A G Bu f 0 x₀ (u 0)).ofLp 0 = 1
    rw [ofLp_nonlinearStateStep]
    simp [A, G, Bu, f, p0, e0, u, x₀, Matrix.mulVec, dotProduct]
  have hentry_desc : ((A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
      (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0))) 0 1 = 2 := by
    dsimp only [jf]; rw [hx0, hp0_x0, hp0_x1]; simp [A, G, Matrix.mul_apply]
  have hentry_asc : ((A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) *
      (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1))) 0 1 = 0 := by
    dsimp only [jf]; rw [hx0, hp0_x0, hp0_x1]; simp [A, G, Matrix.mul_apply]
  have hne : (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) *
        (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) ≠
      (A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) *
        (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)) := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    rw [hentry_desc, hentry_asc] at h01; norm_num at h01
  have hnot_fderiv : ¬ HasFDerivAt (fun x₀' ↦ nonlinearStateRollout A G Bu f x₀' u 2)
      (euclidCLMOfMatrix
        ((A + G * jf 0 (nonlinearStateRollout A G Bu f x₀ u 0) (u 0)) *
          (A + G * jf 1 (nonlinearStateRollout A G Bu f x₀ u 1) (u 1)))) x₀ := by
    intro hasc
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (L x₀).ofLp 0) (hfderiv2.unique hasc)
    simp only [ofLp_euclidCLMOfMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hval
    have hx00 : x₀.ofLp 0 = 0 := by rfl
    have hx01 : x₀.ofLp 1 = 1 := by rfl
    rw [hx00, hx01, mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add,
      hentry_desc, hentry_asc] at hval
    norm_num at hval
  exact ⟨A, G, Bu, f, jf, u, x₀, rfl, rfl, hf_diff, hf_fderiv, hS2, hfderiv2, hne, hnot_fderiv⟩

variable [Fintype p] [DecidableEq p]
  (A : Matrix n n ℝ) (G : Matrix n g ℝ) (Bu : Matrix n m ℝ) (C : Matrix p n ℝ)
  (f : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ g)
  (jf : ℕ → EuclideanSpace ℝ n → EuclideanSpace ℝ m → Matrix g n ℝ)

/-- Nonlinear $N$-step observability Jacobian
$J_w(\gamma, x_0) \in M_{(N \times p) \times n}(\mathbb{R})$ whose $t$-th block row is
$(\Gamma C) S_t(x_0)$. -/
noncomputable def nonlinearObsJacobian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : Matrix (Fin N × p) n ℝ :=
  Matrix.of fun ti j ↦ ((sensorSelectionMatrix γ * C) *
    stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u ti.1.val) ti.2 j

theorem nonlinearObsJacobian_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsJacobian A G Bu C f jf u N γ x₀ = Matrix.of fun ti j ↦
      ((sensorSelectionMatrix γ * C) *
        stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u ti.1.val) ti.2 j := by
  rfl

@[simp, grind =]
lemma nonlinearObsJacobian_apply (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) (ti : Fin N × p) (j : n) :
    nonlinearObsJacobian A G Bu C f jf u N γ x₀ ti j =
      ((sensorSelectionMatrix γ * C) *
        stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u ti.1.val) ti.2 j := by
  rfl

/-- Kronecker-product factorization of the $N$-step nonlinear observability Jacobian:
$J_w(\gamma, x_0) = (I_N \otimes (\Gamma C)) \, S_{\mathrm{stack}}(x_0)$. -/
theorem nonlinearObsJacobian_eq_kronecker_mul (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsJacobian A G Bu C f jf u N γ x₀ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin N) (Fin N) ℝ)
        (sensorSelectionMatrix γ * C) *
      stackedSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u N := by
  ext ⟨t, i⟩ j
  rw [nonlinearObsJacobian_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Exact Fréchet derivative of the $N$-step stacked measurement map: under step-wise
differentiability of $x \mapsto f(t, x, u[t])$ along the rollout for $t < N$, the Fréchet
derivative of $x_0' \mapsto g(\gamma, x_0')$ at $x_0$ is `nonlinearObsJacobian`. -/
theorem hasFDerivAt_stackedMeasurementMap (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n)
    (hf : ∀ t < N, HasFDerivAt (fun x ↦ f t x (u t))
      (euclidCLMOfMatrix (jf t (nonlinearStateRollout A G Bu f x₀ u t) (u t)))
      (nonlinearStateRollout A G Bu f x₀ u t)) :
    HasFDerivAt (stackedMeasurementMap A G Bu C f u N γ)
      (euclidCLMOfMatrix (nonlinearObsJacobian A G Bu C f jf u N γ x₀)) x₀ := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro ⟨t, i⟩; rw [hasFDerivWithinAt_univ]
  have hstate := hasFDerivAt_nonlinearStateRollout A G Bu f jf u x₀ hf t.isLt.le
  have hout := (euclidCLMOfMatrix (sensorSelectionMatrix γ * C)).hasFDerivAt.comp x₀ hstate
  have hcoord := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2
    (euclidCLMOfMatrix (sensorSelectionMatrix γ * C)
      (nonlinearStateRollout A G Bu f x₀ u t.val)) i).comp x₀ hout
  have hclm : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N × p ↦ ℝ) (t, i) ∘L
        euclidCLMOfMatrix (nonlinearObsJacobian A G Bu C f jf u N γ x₀) =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : p ↦ ℝ) i ∘L
        (euclidCLMOfMatrix (sensorSelectionMatrix γ * C) ∘L
          euclidCLMOfMatrix
            (stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u t.val)) := by
    ext v; rw [← euclidCLMOfMatrix_mul]; rfl
  rw [hclm]; exact hcoord

/-- Nonlinear $N$-step observability Gramian
$W_o(\gamma, x_0) = J_w(\gamma, x_0)^\top J_w(\gamma, x_0) \in M_n(\mathbb{R})$. -/
noncomputable def nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  (nonlinearObsJacobian A G Bu C f jf u N γ x₀)ᵀ * nonlinearObsJacobian A G Bu C f jf u N γ x₀

theorem nonlinearObsGramian_def (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u N γ x₀ =
      (nonlinearObsJacobian A G Bu C f jf u N γ x₀)ᵀ *
        nonlinearObsJacobian A G Bu C f jf u N γ x₀ := by rfl

@[simp]
lemma transpose_nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N γ x₀)ᵀ =
      nonlinearObsGramian A G Bu C f jf u N γ x₀ := by
  simp [nonlinearObsGramian, Matrix.transpose_mul]

/-- The nonlinear observability Gramian $W_o(\gamma, x_0)$ is symmetric. -/
theorem isSymm_nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : (nonlinearObsGramian A G Bu C f jf u N γ x₀).IsSymm :=
  transpose_nonlinearObsGramian A G Bu C f jf u N γ x₀

/-- The nonlinear observability Gramian $W_o(\gamma, x_0)$ is positive semidefinite. -/
theorem posSemidef_nonlinearObsGramian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : (nonlinearObsGramian A G Bu C f jf u N γ x₀).PosSemidef := by
  simpa only [nonlinearObsGramian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (nonlinearObsJacobian A G Bu C f jf u N γ x₀)

/-- Sum-of-steps representation of `nonlinearObsGramian`:
$W_o(\gamma, x_0) = \sum_{k=0}^{N-1} ((\Gamma C) S_k)^\top ((\Gamma C) S_k)$. -/
theorem nonlinearObsGramian_eq_sum (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u N γ x₀ = ∑ k ∈ Finset.range N,
      ((sensorSelectionMatrix γ * C) *
        stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k)ᵀ *
      ((sensorSelectionMatrix γ * C) *
        stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u k) := by
  ext j₁ j₂
  rw [nonlinearObsGramian_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.transpose_apply, Matrix.transpose_apply, nonlinearObsJacobian_apply,
      nonlinearObsJacobian_apply]

@[simp]
lemma nonlinearObsGramian_zero (u : ℕ → EuclideanSpace ℝ m) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) : nonlinearObsGramian A G Bu C f jf u 0 γ x₀ = 0 := by
  simp [nonlinearObsGramian_eq_sum]

/-- One-step horizon recursion for `nonlinearObsGramian`. -/
theorem nonlinearObsGramian_succ (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A G Bu C f jf u (N + 1) γ x₀ =
      nonlinearObsGramian A G Bu C f jf u N γ x₀ +
        ((sensorSelectionMatrix γ * C) *
          stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u N)ᵀ *
        ((sensorSelectionMatrix γ * C) *
          stateSensitivityMatrix A G jf (nonlinearStateRollout A G Bu f x₀ u) u N) := by
  simp only [nonlinearObsGramian_eq_sum, Finset.sum_range_succ]

/-- The kernel of `nonlinearObsGramian` equals the kernel of `nonlinearObsJacobian`. -/
theorem ker_nonlinearObsGramian_eq_ker_nonlinearObsJacobian (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    LinearMap.ker (nonlinearObsGramian A G Bu C f jf u N γ x₀).mulVecLin =
      LinearMap.ker (nonlinearObsJacobian A G Bu C f jf u N γ x₀).mulVecLin := by
  let J := nonlinearObsJacobian A G Bu C f jf u N γ x₀
  ext v; change (Jᵀ * J) *ᵥ v = 0 ↔ J *ᵥ v = 0
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  have hdot : (J *ᵥ v) ⬝ᵥ (J *ᵥ v) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hv, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hdot

/-- Full-rank characterization: `nonlinearObsGramian` is positive definite if and only if
`nonlinearObsJacobian` has trivial kernel ($\ker J_w(\gamma, x_0) = \{0\}$). -/
theorem posDef_nonlinearObsGramian_iff_ker_eq_bot (u : ℕ → EuclideanSpace ℝ m) (N : ℕ) (γ : p → ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N γ x₀).PosDef ↔
      LinearMap.ker (nonlinearObsJacobian A G Bu C f jf u N γ x₀).mulVecLin = ⊥ := by
  rw [(posSemidef_nonlinearObsGramian A G Bu C f jf u N γ x₀).posDef_iff_mulVec_injective]
  change Function.Injective (nonlinearObsGramian A G Bu C f jf u N γ x₀).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ker_nonlinearObsGramian_eq_ker_nonlinearObsJacobian]

/-- Euclidean operator characterization: `nonlinearObsGramian` is positive definite iff
`euclidCLMOfMatrix (nonlinearObsJacobian ...)` is injective. -/
theorem posDef_nonlinearObsGramian_iff_injective_euclidCLM (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A G Bu C f jf u N γ x₀).PosDef ↔
      Function.Injective (euclidCLMOfMatrix (nonlinearObsJacobian A G Bu C f jf u N γ x₀)) := by
  rw [posDef_nonlinearObsGramian_iff_ker_eq_bot, injective_euclidCLMOfMatrix_iff]

/-- Local injectivity of the stacked measurement map from positive definiteness of the nonlinear
observability Gramian: if $x_0' \mapsto g(\gamma, x_0')$ is $C^1$ at $x_0$ with Fréchet derivative
$J_w(\gamma, x_0)$ and $W_o(\gamma, x_0) \succ 0$, then $g(\gamma, \cdot)$ is injective on a
neighborhood of $x_0$. -/
theorem exists_nhds_injOn_stackedMeasurementMap_of_posDef (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n)
    (hg_diff : ContDiffAt ℝ 1 (stackedMeasurementMap A G Bu C f u N γ) x₀)
    (hg_fderiv : HasFDerivAt (stackedMeasurementMap A G Bu C f u N γ)
      (euclidCLMOfMatrix (nonlinearObsJacobian A G Bu C f jf u N γ x₀)) x₀)
    (hW : (nonlinearObsGramian A G Bu C f jf u N γ x₀).PosDef) :
    ∃ U ∈ 𝓝 x₀, Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) U := by
  let gMap := stackedMeasurementMap A G Bu C f u N γ
  let J := nonlinearObsJacobian A G Bu C f jf u N γ x₀
  let W := nonlinearObsGramian A G Bu C f jf u N γ x₀
  let h : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x ↦ euclidCLMOfMatrix Jᵀ (gMap x)
  have hh_diff : ContDiffAt ℝ 1 h x₀ :=
    (euclidCLMOfMatrix Jᵀ).contDiff.contDiffAt.comp x₀ hg_diff
  have hh_fderiv : HasFDerivAt h (euclidCLMOfMatrix W) x₀ := by
    rw [show W = Jᵀ * J from rfl, euclidCLMOfMatrix_mul]
    exact (euclidCLMOfMatrix Jᵀ).hasFDerivAt.comp x₀ hg_fderiv
  have hh_strict : HasStrictFDerivAt h (euclidCLMOfMatrix W) x₀ :=
    hh_diff.hasStrictFDerivAt hh_fderiv one_ne_zero
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let eW : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
    ContinuousLinearEquiv.equivOfInverse (euclidCLMOfMatrix W) (euclidCLMOfMatrix W⁻¹)
      (fun x ↦ by
        change (euclidCLMOfMatrix W⁻¹).comp (euclidCLMOfMatrix W) x = x
        rw [← euclidCLMOfMatrix_mul, Matrix.nonsing_inv_mul _ hdet, euclidCLMOfMatrix_one]; rfl)
      (fun x ↦ by
        change (euclidCLMOfMatrix W).comp (euclidCLMOfMatrix W⁻¹) x = x
        rw [← euclidCLMOfMatrix_mul, Matrix.mul_nonsing_inv _ hdet, euclidCLMOfMatrix_one]; rfl)
  have hh_strict_equiv : HasStrictFDerivAt h (eW : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)
      x₀ := hh_strict
  refine ⟨{x | hh_strict_equiv.localInverse h eW x₀ (h x) = x},
    hh_strict_equiv.eventually_left_inverse, fun x₁ hx₁ x₂ hx₂ hg₁₂ ↦ ?_⟩
  have hh₁₂ : h x₁ = h x₂ := congrArg (euclidCLMOfMatrix Jᵀ) hg₁₂
  exact hx₁.symm.trans ((congrArg (hh_strict_equiv.localInverse h eW x₀) hh₁₂).trans hx₂)

/-- Step-level $C^1$ local injectivity criterion: if for every $t < N$ the nonlinearity
$x \mapsto f(t, x, u[t])$ is $C^1$ at $x[t]$ with Fréchet derivative $J_f(t, x[t], u[t])$ and
$W_o(\gamma, x_0) \succ 0$, then `stackedMeasurementMap` is locally injective at $x_0$. -/
theorem exists_nhds_injOn_stackedMeasurementMap_of_step_contDiffAt (u : ℕ → EuclideanSpace ℝ m)
    (N : ℕ) (γ : p → ℝ) (x₀ : EuclideanSpace ℝ n)
    (hf_diff : ∀ t < N, ContDiffAt ℝ 1 (fun x ↦ f t x (u t))
      (nonlinearStateRollout A G Bu f x₀ u t))
    (hf_fderiv : ∀ t < N, HasFDerivAt (fun x ↦ f t x (u t))
      (euclidCLMOfMatrix (jf t (nonlinearStateRollout A G Bu f x₀ u t) (u t)))
      (nonlinearStateRollout A G Bu f x₀ u t))
    (hW : (nonlinearObsGramian A G Bu C f jf u N γ x₀).PosDef) :
    ∃ U ∈ 𝓝 x₀, Set.InjOn (stackedMeasurementMap A G Bu C f u N γ) U :=
  exists_nhds_injOn_stackedMeasurementMap_of_posDef A G Bu C f jf u N γ x₀
    (contDiffAt_stackedMeasurementMap A G Bu C f u N γ x₀ hf_diff)
    (hasFDerivAt_stackedMeasurementMap A G Bu C f jf u N γ x₀ hf_fderiv) hW

/-- Linear time-invariant Jacobian reduction: when $G = 0$ and $\gamma \equiv 1$,
`nonlinearObsJacobian` reduces to the $N$-step linear observability matrix $(C A^t)$. -/
theorem nonlinearObsJacobian_zero_nonlin_ones (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsJacobian A (0 : Matrix n g ℝ) Bu C f jf u N (fun _ ↦ 1) x₀ =
      Matrix.of fun ti j ↦ (C * A ^ ti.1.val) ti.2 j := by ext ⟨t, i⟩ j; simp

/-- Exact LTI Gramian reduction: when $G = 0$ and $\gamma \equiv 1$, `nonlinearObsGramian` equals
`Matrix.observabilityGramian A C N`. -/
theorem nonlinearObsGramian_zero_nonlin_ones (u : ℕ → EuclideanSpace ℝ m) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    nonlinearObsGramian A (0 : Matrix n g ℝ) Bu C f jf u N (fun _ ↦ 1) x₀ =
      Matrix.observabilityGramian A C N := by
  rw [nonlinearObsGramian_eq_sum, Matrix.observabilityGramian_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- At horizon $|n|$, positive definiteness of the linear-reduced `nonlinearObsGramian` is
equivalent to Kalman observability `Matrix.IsObservable A C`. -/
theorem nonlinearObsGramian_zero_nonlin_ones_posDef_card_iff_isObservable
    (u : ℕ → EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    (nonlinearObsGramian A (0 : Matrix n g ℝ) Bu C f jf u (Fintype.card n)
      (fun _ ↦ 1) x₀).PosDef ↔ Matrix.IsObservable A C := by
  rw [nonlinearObsGramian_zero_nonlin_ones,
    Matrix.isObservable_iff_posDef_observabilityGramian_card]

/-- Existential-horizon Kalman observability equivalence for the linear-reduced
`nonlinearObsGramian`. -/
theorem exists_posDef_nonlinearObsGramian_zero_nonlin_ones_iff_isObservable
    (u : ℕ → EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    (∃ N : ℕ, (nonlinearObsGramian A (0 : Matrix n g ℝ) Bu C f jf u N
      (fun _ ↦ 1) x₀).PosDef) ↔ Matrix.IsObservable A C := by
  simp_rw [nonlinearObsGramian_zero_nonlin_ones,
    Matrix.isObservable_iff_exists_posDef_observabilityGramian]

end SensitivityAndGramian

end Papers.arxiv_2110_00912
