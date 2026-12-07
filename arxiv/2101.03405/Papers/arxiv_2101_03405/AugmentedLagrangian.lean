module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheyda Zarandi, Hina Tabassum, "Delay
   Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems", arXiv:2101.03405
   (v1), https://arxiv.org/abs/2101.03405. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.ConvexSurrogates
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2101_03405.Convexification
public import Papers.arxiv_2101_03405.Decomposition
public import Papers.arxiv_2101_03405.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Lagrangian Subproblem and Joint Convexity

Formalization of the smooth inequality Augmented Lagrangian formulation (Eq. (15)), dual
multiplier updates (Eqs. (16)–(20)), and joint convexity in power and computation resources
`(\mathbf{P}, \mathbf{F})` for Sheyda Zarandi and Hina Tabassum (*Delay Minimization in Sliced
Multi-Cell Mobile Edge Computing (MEC) Systems*, `arXiv:2101.03405v1`).

## Main declarations

- **Dual multipliers and constraint residuals**: `AugLagMultipliers`,
  `AugLagMultipliers.IsNonneg`, `MECNetwork.c3Residual`, `MECNetwork.c7Residual`,
  `MECNetwork.c1Residual`, `MECNetwork.c6Residual`, `c22Residual`, `MECNetwork.c31Residual`,
  together with `_def` / `@[simp, grind =]` `_apply` lemmas and feasibility nonpositivity results.
- **Repaired Augmented Lagrangian objective, bounds, updates, and convexity**:
  `MECNetwork.augLagFun`, `augLagPenaltyOffset`, `MECNetwork.augLagMultiplierUpdate`,
  `augLagFun_ge`, `augLagFun_le_delaySurrogate_of_feasible`,
  `augLagFun_zero_eq_delaySurrogate_of_feasible`, `augLagMultiplierUpdate_isNonneg`, and
  `convexOn_augLagFun_power_compute`.

## Source correspondence

Formalizes Section IV (Eq. (15) and Eqs. (16)–(20)) of
`minor_revision_paper.tex` (`arXiv:2101.03405v1`).

## Formalization notes

Eq. (15) and Eqs. (18)–(20) in Section IV place finite sums over constraint indices
inside single `[\cdot]^+` projection brackets, reference an undefined index set `\mathcal{J}` in
the `C_1` multiplier penalty, sum `C_1` over all users `u \in \mathcal{U}` rather than cell users
`\hat{\mathcal{U}}_j`, aggregate `C_{2,2}` and `C_{3,1}` into single scalar sums, and omit the
slice bandwidth constraint `C_6`. `MECNetwork.augLagFun` and `MECNetwork.augLagMultiplierUpdate`
separate each constraint residual into its own `Optimization.ineqAugLagTerm` /
`Optimization.ineqAugLagUpdate` term, restrict `C_1` to `net.cellUsers j`, and include the `C_6`
slice bandwidth penalty `c6Mult`.
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Dual multipliers and inequality constraint residuals -/

section ResidualsAndMultipliers

/-- Nonnegative dual multipliers `\Gamma = (\Theta, \Delta, \Phi, \alpha^{\mathrm{bw}}, \xi,
\Xi)` for the six inequality constraint blocks `(C_3, C_7, C_1, C_6, C_{2,2}, C_{3,1})` of the
continuous-relaxed subproblem `P2`. -/
@[ext]
structure AugLagMultipliers (M N K U : ℕ) where
  /-- Multipliers `\theta_u` for total transmit power constraints `C_3`. -/
  c3Mult : Fin U → ℝ
  /-- Multipliers `\delta_k` for slice edge CPU capacity constraints `C_7`. -/
  c7Mult : Fin K → ℝ
  /-- Multipliers `\phi_{n,j}` for per-cell subchannel exclusivity constraints `C_1`. -/
  c1Mult : Fin M → Fin N → ℝ
  /-- Multipliers for slice spectrum quota constraints `C_6`. -/
  c6Mult : Fin K → ℝ
  /-- Multipliers `\xi_{u,n}` for quadratic binary penalties `C_{2,2}`. -/
  c22Mult : Fin U → Fin N → ℝ
  /-- Multipliers `\Xi_{u,n}` for subchannel-power coupling constraints `C_{3,1}`. -/
  c31Mult : Fin U → Fin N → ℝ

instance instZeroAugLagMultipliers (M N K U : ℕ) : Zero (AugLagMultipliers M N K U) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

@[simp]
lemma zero_c3Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c3Mult = 0 := rfl

@[simp]
lemma zero_c7Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c7Mult = 0 := rfl

@[simp]
lemma zero_c1Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c1Mult = 0 := rfl

@[simp]
lemma zero_c6Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c6Mult = 0 := rfl

@[simp]
lemma zero_c22Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c22Mult = 0 := rfl

@[simp]
lemma zero_c31Mult (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).c31Mult = 0 := rfl

variable {M N K U : ℕ}

/-- Entrywise nonnegativity of all dual multipliers in `AugLagMultipliers`. -/
@[expose]
def AugLagMultipliers.IsNonneg (mult : AugLagMultipliers M N K U) : Prop :=
  (∀ u, 0 ≤ mult.c3Mult u) ∧
  (∀ k, 0 ≤ mult.c7Mult k) ∧
  (∀ j n, 0 ≤ mult.c1Mult j n) ∧
  (∀ k, 0 ≤ mult.c6Mult k) ∧
  (∀ u n, 0 ≤ mult.c22Mult u n) ∧
  (∀ u n, 0 ≤ mult.c31Mult u n)

/-- Definitional unfolding of `AugLagMultipliers.IsNonneg`. -/
lemma isNonneg_def (mult : AugLagMultipliers M N K U) :
    mult.IsNonneg =
      ((∀ u, 0 ≤ mult.c3Mult u) ∧
      (∀ k, 0 ≤ mult.c7Mult k) ∧
      (∀ j n, 0 ≤ mult.c1Mult j n) ∧
      (∀ k, 0 ≤ mult.c6Mult k) ∧
      (∀ u n, 0 ≤ mult.c22Mult u n) ∧
      (∀ u n, 0 ≤ mult.c31Mult u n)) := rfl

@[grind =]
lemma isNonneg_iff (mult : AugLagMultipliers M N K U) :
    mult.IsNonneg ↔
      (∀ u, 0 ≤ mult.c3Mult u) ∧
      (∀ k, 0 ≤ mult.c7Mult k) ∧
      (∀ j n, 0 ≤ mult.c1Mult j n) ∧
      (∀ k, 0 ≤ mult.c6Mult k) ∧
      (∀ u n, 0 ≤ mult.c22Mult u n) ∧
      (∀ u n, 0 ≤ mult.c31Mult u n) := by rfl

/-- The zero multiplier vector is nonnegative. -/
lemma isNonneg_zero (M N K U : ℕ) : (0 : AugLagMultipliers M N K U).IsNonneg := by
  rw [isNonneg_iff (0 : AugLagMultipliers M N K U)]
  simp

/-- Constraint residual `\sum_{n \in \mathcal{N}} p_{u,n} - P_{\max,u}` for `C_3`. -/
@[expose]
def MECNetwork.c3Residual (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  (∑ n : Fin N, P u n) - net.maxPower u

/-- Functional unfolding of `MECNetwork.c3Residual`. -/
lemma c3Residual_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.c3Residual P = fun u ↦ (∑ n : Fin N, P u n) - net.maxPower u := rfl

@[simp, grind =]
lemma c3Residual_apply (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    net.c3Residual P u = (∑ n : Fin N, P u n) - net.maxPower u := rfl

/-- Constraint residual `\sum_{u \in \mathcal{U}_k} \sum_{j \in \mathcal{M}} f_{u,j} -
\beta_k^E S^E` for `C_7`. -/
@[expose]
def MECNetwork.c7Residual (net : MECNetwork M N K U)
    (F : Fin U → Fin M → ℝ) (k : Fin K) : ℝ :=
  (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, F u j) - net.sliceCpuQuota k * net.totalEdgeCpu

/-- Functional unfolding of `MECNetwork.c7Residual`. -/
lemma c7Residual_def (net : MECNetwork M N K U) (F : Fin U → Fin M → ℝ) :
    net.c7Residual F = fun k ↦
      (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, F u j) - net.sliceCpuQuota k * net.totalEdgeCpu :=
  rfl

@[simp, grind =]
lemma c7Residual_apply (net : MECNetwork M N K U) (F : Fin U → Fin M → ℝ) (k : Fin K) :
    net.c7Residual F k =
      (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, F u j) - net.sliceCpuQuota k * net.totalEdgeCpu :=
  rfl

/-- Constraint residual `\sum_{u \in \hat{\mathcal{U}}_j} x_{u,n} - 1` for per-cell subchannel
exclusivity `C_1`. -/
@[expose]
def MECNetwork.c1Residual (net : MECNetwork M N K U)
    (X : Fin U → Fin N → ℝ) (j : Fin M) (n : Fin N) : ℝ :=
  (∑ u ∈ net.cellUsers j, X u n) - 1

/-- Functional unfolding of `MECNetwork.c1Residual`. -/
lemma c1Residual_def (net : MECNetwork M N K U) (X : Fin U → Fin N → ℝ) :
    net.c1Residual X = fun j n ↦ (∑ u ∈ net.cellUsers j, X u n) - 1 := rfl

@[simp, grind =]
lemma c1Residual_apply (net : MECNetwork M N K U)
    (X : Fin U → Fin N → ℝ) (j : Fin M) (n : Fin N) :
    net.c1Residual X j n = (∑ u ∈ net.cellUsers j, X u n) - 1 := rfl

/-- Constraint residual `\sum_{u \in \mathcal{U}_k} \sum_{n \in \mathcal{N}} x_{u,n} - \alpha_k
M N` for slice spectrum quota `C_6`. -/
@[expose]
def MECNetwork.c6Residual (net : MECNetwork M N K U)
    (X : Fin U → Fin N → ℝ) (k : Fin K) : ℝ :=
  (∑ u ∈ net.sliceUsers k, ∑ n : Fin N, X u n) - net.sliceBwQuota k * (M : ℝ) * (N : ℝ)

/-- Functional unfolding of `MECNetwork.c6Residual`. -/
lemma c6Residual_def (net : MECNetwork M N K U) (X : Fin U → Fin N → ℝ) :
    net.c6Residual X = fun k ↦
      (∑ u ∈ net.sliceUsers k, ∑ n : Fin N, X u n) - net.sliceBwQuota k * (M : ℝ) * (N : ℝ) :=
  rfl

@[simp, grind =]
lemma c6Residual_apply (net : MECNetwork M N K U) (X : Fin U → Fin N → ℝ) (k : Fin K) :
    net.c6Residual X k =
      (∑ u ∈ net.sliceUsers k, ∑ n : Fin N, X u n) - net.sliceBwQuota k * (M : ℝ) * (N : ℝ) :=
  rfl

/-- Quadratic binary penalty residual `x_{u,n} - x_{u,n}^2` for `C_{2,2}`. -/
@[expose]
def c22Residual (X : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  X u n - (X u n) ^ 2

/-- Functional unfolding of `c22Residual`. -/
lemma c22Residual_def (X : Fin U → Fin N → ℝ) :
    c22Residual X = fun u n ↦ X u n - (X u n) ^ 2 := rfl

@[simp, grind =]
lemma c22Residual_apply (X : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    c22Residual X u n = X u n - (X u n) ^ 2 := rfl

/-- Constraint residual `p_{u,n} - x_{u,n} P_{\max,u}` for subchannel-power coupling `C_{3,1}`.
-/
@[expose]
def MECNetwork.c31Residual (net : MECNetwork M N K U)
    (X P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  P u n - X u n * net.maxPower u

/-- Functional unfolding of `MECNetwork.c31Residual`. -/
lemma c31Residual_def (net : MECNetwork M N K U) (X P : Fin U → Fin N → ℝ) :
    net.c31Residual X P = fun u n ↦ P u n - X u n * net.maxPower u := rfl

@[simp, grind =]
lemma c31Residual_apply (net : MECNetwork M N K U)
    (X P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.c31Residual X P u n = P u n - X u n * net.maxPower u := rfl

lemma c3Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (u : Fin U) :
    net.c3Residual alloc.power u ≤ 0 :=
  sub_nonpos.mpr (hAlloc.2.2.2.1 u).2

lemma c7Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (k : Fin K) :
    net.c7Residual alloc.cpuFreq k ≤ 0 :=
  sub_nonpos.mpr (hAlloc.2.2.2.2.2.2.1 k)

lemma c1Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (j : Fin M) (n : Fin N) :
    net.c1Residual alloc.subchannel j n ≤ 0 :=
  sub_nonpos.mpr (hAlloc.1 j n)

lemma c6Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (k : Fin K) :
    net.c6Residual alloc.subchannel k ≤ 0 :=
  sub_nonpos.mpr (hAlloc.2.2.2.2.2.1 k)

lemma c22Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (u : Fin U) (n : Fin N) :
    c22Residual alloc.subchannel u n ≤ 0 :=
  hAlloc.2.2.1 u n

lemma c31Residual_nonpos_of_feasible {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) (u : Fin U) (n : Fin N) :
    net.c31Residual alloc.subchannel alloc.power u n ≤ 0 :=
  sub_nonpos.mpr (hAlloc.2.2.2.2.1 u n).2

end ResidualsAndMultipliers

/-! ### Repaired Augmented Lagrangian, bounds, dual updates, and convexity in `(P, F)` -/

section AugmentedLagrangianModel

variable {M N K U : ℕ}

/-- Repaired smooth inequality Augmented Lagrangian `L(\mathbf{X}, \mathbf{P}, \mathbf{F},
\mathbf{Z}, \mathbf{\Gamma})` augmenting `MECNetwork.delaySurrogate` with per-constraint
`Optimization.ineqAugLagTerm` penalties for `(C_3, C_7, C_1, C_6, C_{2,2}, C_{3,1})`. -/
@[expose]
noncomputable def MECNetwork.augLagFun (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) : ℝ :=
  net.delaySurrogate y t Z alloc.power alloc.cpuFreq +
    (∑ u : Fin U, Optimization.ineqAugLagTerm ψ (mult.c3Mult u)
      (net.c3Residual alloc.power u)) +
    (∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c7Mult k)
      (net.c7Residual alloc.cpuFreq k)) +
    (∑ j : Fin M, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c1Mult j n)
      (net.c1Residual alloc.subchannel j n)) +
    (∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c6Mult k)
      (net.c6Residual alloc.subchannel k)) +
    (∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c22Mult u n)
      (c22Residual alloc.subchannel u n)) +
    (∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c31Mult u n)
      (net.c31Residual alloc.subchannel alloc.power u n))

/-- Definitional unfolding of `MECNetwork.augLagFun`. -/
lemma augLagFun_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) :
    net.augLagFun y t Z mult ψ alloc =
      net.delaySurrogate y t Z alloc.power alloc.cpuFreq +
        (∑ u : Fin U, Optimization.ineqAugLagTerm ψ (mult.c3Mult u)
          (net.c3Residual alloc.power u)) +
        (∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c7Mult k)
          (net.c7Residual alloc.cpuFreq k)) +
        (∑ j : Fin M, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c1Mult j n)
          (net.c1Residual alloc.subchannel j n)) +
        (∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c6Mult k)
          (net.c6Residual alloc.subchannel k)) +
        (∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c22Mult u n)
          (c22Residual alloc.subchannel u n)) +
        (∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c31Mult u n)
          (net.c31Residual alloc.subchannel alloc.power u n)) := rfl

/-- Total dual quadratic offset `\sum \mu^2 / (2 \psi)` bounding the negative excursion of the
Augmented Lagrangian penalty terms below `net.delaySurrogate`. -/
@[expose]
noncomputable def augLagPenaltyOffset (mult : AugLagMultipliers M N K U) (ψ : ℝ) : ℝ :=
  (∑ u : Fin U, (mult.c3Mult u) ^ 2 / (2 * ψ)) +
    (∑ k : Fin K, (mult.c7Mult k) ^ 2 / (2 * ψ)) +
    (∑ j : Fin M, ∑ n : Fin N, (mult.c1Mult j n) ^ 2 / (2 * ψ)) +
    (∑ k : Fin K, (mult.c6Mult k) ^ 2 / (2 * ψ)) +
    (∑ u : Fin U, ∑ n : Fin N, (mult.c22Mult u n) ^ 2 / (2 * ψ)) +
    (∑ u : Fin U, ∑ n : Fin N, (mult.c31Mult u n) ^ 2 / (2 * ψ))

/-- Definitional unfolding of `augLagPenaltyOffset`. -/
lemma augLagPenaltyOffset_def (mult : AugLagMultipliers M N K U) (ψ : ℝ) :
    augLagPenaltyOffset mult ψ =
      (∑ u : Fin U, (mult.c3Mult u) ^ 2 / (2 * ψ)) +
        (∑ k : Fin K, (mult.c7Mult k) ^ 2 / (2 * ψ)) +
        (∑ j : Fin M, ∑ n : Fin N, (mult.c1Mult j n) ^ 2 / (2 * ψ)) +
        (∑ k : Fin K, (mult.c6Mult k) ^ 2 / (2 * ψ)) +
        (∑ u : Fin U, ∑ n : Fin N, (mult.c22Mult u n) ^ 2 / (2 * ψ)) +
        (∑ u : Fin U, ∑ n : Fin N, (mult.c31Mult u n) ^ 2 / (2 * ψ)) := rfl

/-- Pointwise lower bound on `MECNetwork.augLagFun` relative to `MECNetwork.delaySurrogate` for
any `0 < ψ`. -/
theorem augLagFun_ge (net : MECNetwork M N K U) (y : OffloadingPlan M U) (t : Fin U → ℝ)
    (Z : Fin U → Fin N → ℝ) (mult : AugLagMultipliers M N K U) {ψ : ℝ} (hψ : 0 < ψ)
    (alloc : RadioComputeAlloc M N U) :
    net.delaySurrogate y t Z alloc.power alloc.cpuFreq - augLagPenaltyOffset mult ψ ≤
      net.augLagFun y t Z mult ψ alloc := by
  rw [augLagFun_def net y t Z mult ψ alloc, augLagPenaltyOffset_def]
  have h1 : - ∑ u : Fin U, (mult.c3Mult u) ^ 2 / (2 * ψ) ≤
      ∑ u : Fin U, Optimization.ineqAugLagTerm ψ (mult.c3Mult u)
        (net.c3Residual alloc.power u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun u _ ↦ Optimization.ineqAugLagTerm_ge hψ
  have h2 : - ∑ k : Fin K, (mult.c7Mult k) ^ 2 / (2 * ψ) ≤
      ∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c7Mult k)
        (net.c7Residual alloc.cpuFreq k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦ Optimization.ineqAugLagTerm_ge hψ
  have h3 : - ∑ j : Fin M, ∑ n : Fin N, (mult.c1Mult j n) ^ 2 / (2 * ψ) ≤
      ∑ j : Fin M, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c1Mult j n)
        (net.c1Residual alloc.subchannel j n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ ↦ Optimization.ineqAugLagTerm_ge hψ
  have h4 : - ∑ k : Fin K, (mult.c6Mult k) ^ 2 / (2 * ψ) ≤
      ∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c6Mult k)
        (net.c6Residual alloc.subchannel k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦ Optimization.ineqAugLagTerm_ge hψ
  have h5 : - ∑ u : Fin U, ∑ n : Fin N, (mult.c22Mult u n) ^ 2 / (2 * ψ) ≤
      ∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c22Mult u n)
        (c22Residual alloc.subchannel u n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ ↦ Optimization.ineqAugLagTerm_ge hψ
  have h6 : - ∑ u : Fin U, ∑ n : Fin N, (mult.c31Mult u n) ^ 2 / (2 * ψ) ≤
      ∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c31Mult u n)
        (net.c31Residual alloc.subchannel alloc.power u n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ ↦ Optimization.ineqAugLagTerm_ge hψ
  linarith

/-- On any continuous-relaxed feasible allocation `alloc` with nonnegative multipliers and `0 < ψ`,
all Augmented Lagrangian penalty terms are nonpositive, so `MECNetwork.augLagFun` never exceeds
`MECNetwork.delaySurrogate`. -/
theorem augLagFun_le_delaySurrogate_of_feasible {net : MECNetwork M N K U}
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    {mult : AugLagMultipliers M N K U} (hMult : mult.IsNonneg) {ψ : ℝ} (hψ : 0 < ψ)
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsContinuousRelaxedFeasible alloc) :
    net.augLagFun y t Z mult ψ alloc ≤
      net.delaySurrogate y t Z alloc.power alloc.cpuFreq := by
  rw [augLagFun_def net y t Z mult ψ alloc]
  have h1 : ∑ u : Fin U, Optimization.ineqAugLagTerm ψ (mult.c3Mult u)
      (net.c3Residual alloc.power u) ≤ 0 :=
    Finset.sum_nonpos fun u _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.1 u)
        (c3Residual_nonpos_of_feasible hAlloc u)
  have h2 : ∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c7Mult k)
      (net.c7Residual alloc.cpuFreq k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.2.1 k)
        (c7Residual_nonpos_of_feasible hAlloc k)
  have h3 : ∑ j : Fin M, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c1Mult j n)
      (net.c1Residual alloc.subchannel j n) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun n _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.2.2.1 j n)
        (c1Residual_nonpos_of_feasible hAlloc j n)
  have h4 : ∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c6Mult k)
      (net.c6Residual alloc.subchannel k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.2.2.2.1 k)
        (c6Residual_nonpos_of_feasible hAlloc k)
  have h5 : ∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c22Mult u n)
      (c22Residual alloc.subchannel u n) ≤ 0 :=
    Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun n _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.2.2.2.2.1 u n)
        (c22Residual_nonpos_of_feasible hAlloc u n)
  have h6 : ∑ u : Fin U, ∑ n : Fin N, Optimization.ineqAugLagTerm ψ (mult.c31Mult u n)
      (net.c31Residual alloc.subchannel alloc.power u n) ≤ 0 :=
    Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun n _ ↦
      Optimization.ineqAugLagTerm_nonpos_of_nonpos hψ (hMult.2.2.2.2.2 u n)
        (c31Residual_nonpos_of_feasible hAlloc u n)
  linarith

/-- At zero dual multipliers and `0 < ψ`, `MECNetwork.augLagFun` agrees identically with
`MECNetwork.delaySurrogate` on all continuous-relaxed feasible allocations. -/
theorem augLagFun_zero_eq_delaySurrogate_of_feasible {net : MECNetwork M N K U}
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    {ψ : ℝ} (hψ : 0 < ψ) {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsContinuousRelaxedFeasible alloc) :
    net.augLagFun y t Z 0 ψ alloc = net.delaySurrogate y t Z alloc.power alloc.cpuFreq := by
  have hge := augLagFun_ge net y t Z 0 hψ alloc
  have hle := augLagFun_le_delaySurrogate_of_feasible y t Z (isNonneg_zero M N K U) hψ hAlloc
  have hoff : augLagPenaltyOffset (0 : AugLagMultipliers M N K U) ψ = 0 := by
    simp [augLagPenaltyOffset_def]
  rw [hoff, sub_zero] at hge
  exact le_antisymm hle hge

/-- Projected dual multiplier update `\Gamma^{t+1}` (repaired Eqs. (16)–(20) plus `C_6`). -/
@[expose]
noncomputable def MECNetwork.augLagMultiplierUpdate (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) :
    AugLagMultipliers M N K U where
  c3Mult u := Optimization.ineqAugLagUpdate ψ (mult.c3Mult u) (net.c3Residual alloc.power u)
  c7Mult k := Optimization.ineqAugLagUpdate ψ (mult.c7Mult k) (net.c7Residual alloc.cpuFreq k)
  c1Mult j n :=
    Optimization.ineqAugLagUpdate ψ (mult.c1Mult j n) (net.c1Residual alloc.subchannel j n)
  c6Mult k := Optimization.ineqAugLagUpdate ψ (mult.c6Mult k) (net.c6Residual alloc.subchannel k)
  c22Mult u n :=
    Optimization.ineqAugLagUpdate ψ (mult.c22Mult u n) (c22Residual alloc.subchannel u n)
  c31Mult u n :=
    Optimization.ineqAugLagUpdate ψ (mult.c31Mult u n)
      (net.c31Residual alloc.subchannel alloc.power u n)

@[simp]
lemma augLagMultiplierUpdate_c3Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) (u : Fin U) :
    (net.augLagMultiplierUpdate mult ψ alloc).c3Mult u =
      Optimization.ineqAugLagUpdate ψ (mult.c3Mult u) (net.c3Residual alloc.power u) := rfl

@[simp]
lemma augLagMultiplierUpdate_c7Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) (k : Fin K) :
    (net.augLagMultiplierUpdate mult ψ alloc).c7Mult k =
      Optimization.ineqAugLagUpdate ψ (mult.c7Mult k) (net.c7Residual alloc.cpuFreq k) := rfl

@[simp]
lemma augLagMultiplierUpdate_c1Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U)
    (j : Fin M) (n : Fin N) :
    (net.augLagMultiplierUpdate mult ψ alloc).c1Mult j n =
      Optimization.ineqAugLagUpdate ψ (mult.c1Mult j n) (net.c1Residual alloc.subchannel j n) :=
  rfl

@[simp]
lemma augLagMultiplierUpdate_c6Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) (k : Fin K) :
    (net.augLagMultiplierUpdate mult ψ alloc).c6Mult k =
      Optimization.ineqAugLagUpdate ψ (mult.c6Mult k) (net.c6Residual alloc.subchannel k) := rfl

@[simp]
lemma augLagMultiplierUpdate_c22Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U)
    (u : Fin U) (n : Fin N) :
    (net.augLagMultiplierUpdate mult ψ alloc).c22Mult u n =
      Optimization.ineqAugLagUpdate ψ (mult.c22Mult u n) (c22Residual alloc.subchannel u n) :=
  rfl

@[simp]
lemma augLagMultiplierUpdate_c31Mult (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U)
    (u : Fin U) (n : Fin N) :
    (net.augLagMultiplierUpdate mult ψ alloc).c31Mult u n =
      Optimization.ineqAugLagUpdate ψ (mult.c31Mult u n)
        (net.c31Residual alloc.subchannel alloc.power u n) := rfl

/-- The projected dual update `MECNetwork.augLagMultiplierUpdate` always produces nonnegative
multipliers. -/
theorem augLagMultiplierUpdate_isNonneg (net : MECNetwork M N K U)
    (mult : AugLagMultipliers M N K U) (ψ : ℝ) (alloc : RadioComputeAlloc M N U) :
    (net.augLagMultiplierUpdate mult ψ alloc).IsNonneg := by
  rw [isNonneg_iff (net.augLagMultiplierUpdate mult ψ alloc)]
  simp

private lemma convexOn_finset_sum_pf {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_insert hi]

/-- Joint convexity of `pf ↦ net.augLagFun y t Z mult ψ ⟨X, pf.1, pf.2⟩` in `(P, F)` for fixed
`X`, `y ≥ 0`, `t > 0`, `Z ≥ 0`, `ψ > 0`, and `mult` on the active offloading domain. -/
theorem convexOn_augLagFun_power_compute {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (X : Fin U → Fin N → ℝ) {y : OffloadingPlan M U}
    (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u : Fin U, ∀ n : Fin N, 0 ≤ Z u n)
    (mult : AugLagMultipliers M N K U) {ψ : ℝ} (hψ : 0 < ψ) :
    ConvexOn ℝ
      {pf : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ) |
        (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 ≤ pf.2 u j) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j) ∧
          (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
            (∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
            0 < net.totalRateSurrogate pf.1 Z u)}
      (fun pf ↦ net.augLagFun y t Z mult ψ ⟨X, pf.1, pf.2⟩) := by
  let S : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) :=
    {pf | (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 ≤ pf.2 u j) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j) ∧
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
        (∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
        0 < net.totalRateSurrogate pf.1 Z u)}
  have hSurr := convexOn_delaySurrogate_power_compute hNet hy ht hZ
  have hS : Convex ℝ S := hSurr.1
  have hC3 : ConvexOn ℝ S (fun pf ↦
      ∑ u : Fin U, Optimization.ineqAugLagTerm ψ (mult.c3Mult u) (net.c3Residual pf.1 u)) := by
    refine convexOn_finset_sum_pf hS Finset.univ _ fun u _ ↦ ?_
    have hRes : ConvexOn ℝ S (fun pf ↦ net.c3Residual pf.1 u) := by
      refine ⟨hS, fun pf₁ _ pf₂ _ a b _ _ hab ↦ ?_⟩
      simp only [c3Residual_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hlin : (∑ n : Fin N, (a * pf₁.1 u n + b * pf₂.1 u n)) - net.maxPower u =
          a * ((∑ n : Fin N, pf₁.1 u n) - net.maxPower u) +
            b * ((∑ n : Fin N, pf₂.1 u n) - net.maxPower u) := by
        calc
          (∑ n : Fin N, (a * pf₁.1 u n + b * pf₂.1 u n)) - net.maxPower u
              = (∑ n : Fin N, a * pf₁.1 u n) + (∑ n : Fin N, b * pf₂.1 u n) -
                  (a + b) * net.maxPower u := by
                rw [hab, one_mul, Finset.sum_add_distrib]
          _ = a * ((∑ n : Fin N, pf₁.1 u n) - net.maxPower u) +
                b * ((∑ n : Fin N, pf₂.1 u n) - net.maxPower u) := by
                simp only [← Finset.mul_sum]; ring
      exact le_of_eq hlin
    exact Optimization.convexOn_ineqAugLagTerm_comp hψ hS hRes
  have hC7 : ConvexOn ℝ S (fun pf ↦
      ∑ k : Fin K, Optimization.ineqAugLagTerm ψ (mult.c7Mult k) (net.c7Residual pf.2 k)) := by
    refine convexOn_finset_sum_pf hS Finset.univ _ fun k _ ↦ ?_
    have hRes : ConvexOn ℝ S (fun pf ↦ net.c7Residual pf.2 k) := by
      refine ⟨hS, fun pf₁ _ pf₂ _ a b _ _ hab ↦ ?_⟩
      simp only [c7Residual_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hlin : (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, (a * pf₁.2 u j + b * pf₂.2 u j)) -
            net.sliceCpuQuota k * net.totalEdgeCpu =
          a * ((∑ u ∈ net.sliceUsers k, ∑ j : Fin M, pf₁.2 u j) -
            net.sliceCpuQuota k * net.totalEdgeCpu) +
          b * ((∑ u ∈ net.sliceUsers k, ∑ j : Fin M, pf₂.2 u j) -
            net.sliceCpuQuota k * net.totalEdgeCpu) := by
        calc
          (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, (a * pf₁.2 u j + b * pf₂.2 u j)) -
              net.sliceCpuQuota k * net.totalEdgeCpu
              = (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, a * pf₁.2 u j) +
                  (∑ u ∈ net.sliceUsers k, ∑ j : Fin M, b * pf₂.2 u j) -
                  (a + b) * (net.sliceCpuQuota k * net.totalEdgeCpu) := by
                rw [hab, one_mul]
                simp_rw [Finset.sum_add_distrib]
          _ = _ := by
                simp_rw [← Finset.mul_sum]
                ring
      exact le_of_eq hlin
    exact Optimization.convexOn_ineqAugLagTerm_comp hψ hS hRes
  have hC1 : ConvexOn ℝ S (fun _ ↦ ∑ j : Fin M, ∑ n : Fin N,
      Optimization.ineqAugLagTerm ψ (mult.c1Mult j n) (net.c1Residual X j n)) :=
    convexOn_const _ hS
  have hC6 : ConvexOn ℝ S (fun _ ↦ ∑ k : Fin K,
      Optimization.ineqAugLagTerm ψ (mult.c6Mult k) (net.c6Residual X k)) :=
    convexOn_const _ hS
  have hC22 : ConvexOn ℝ S (fun _ ↦ ∑ u : Fin U, ∑ n : Fin N,
      Optimization.ineqAugLagTerm ψ (mult.c22Mult u n) (c22Residual X u n)) :=
    convexOn_const _ hS
  have hC31 : ConvexOn ℝ S (fun pf ↦ ∑ u : Fin U, ∑ n : Fin N,
      Optimization.ineqAugLagTerm ψ (mult.c31Mult u n) (net.c31Residual X pf.1 u n)) := by
    refine convexOn_finset_sum_pf hS Finset.univ _ fun u _ ↦ ?_
    refine convexOn_finset_sum_pf hS Finset.univ _ fun n _ ↦ ?_
    have hRes : ConvexOn ℝ S (fun pf ↦ net.c31Residual X pf.1 u n) := by
      refine ⟨hS, fun pf₁ _ pf₂ _ a b _ _ hab ↦ ?_⟩
      simp only [c31Residual_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hlin : a * pf₁.1 u n + b * pf₂.1 u n - X u n * net.maxPower u =
          a * (pf₁.1 u n - X u n * net.maxPower u) +
            b * (pf₂.1 u n - X u n * net.maxPower u) := by
        calc
          a * pf₁.1 u n + b * pf₂.1 u n - X u n * net.maxPower u
              = a * pf₁.1 u n + b * pf₂.1 u n - (a + b) * (X u n * net.maxPower u) := by
                rw [hab, one_mul]
          _ = _ := by ring
      exact le_of_eq hlin
    exact Optimization.convexOn_ineqAugLagTerm_comp hψ hS hRes
  refine ((((((hSurr.add hC3).add hC7).add hC1).add hC6).add hC22).add hC31).congr
    fun pf _ ↦ ?_
  simp only [Pi.add_apply, augLagFun_def]

end AugmentedLagrangianModel

end Papers.arxiv_2101_03405
