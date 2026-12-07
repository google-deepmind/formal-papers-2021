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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# MDP State Space, Stopping Time, and Telescoping Decomposition

This module formalizes the state space, observations, utility, cumulative cost, random
budget-depletion stopping time, telescoping reward decomposition, and Bayesian optimization
problem instances from Sections 3.1 and 3.3 of Raul Astudillo, Daniel R. Jiang, Maximilian
Balandat, Eytan Bakshy, and Peter I. Frazier, *Multi-Step Budgeted Bayesian Optimization with
Unknown Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_06537.Observation`: evaluation triple $(x, y, z) \in \mathbb{X} \times
  \mathbb{R} \times \mathbb{R}_{>0}$ with point, objective value, and strictly positive cost.
- `Papers.arxiv_2111_06537.listMax` and `Papers.arxiv_2111_06537.datasetUtility`: list maximum
  and state utility $u(\mathcal{D}) = \max_{(x, y, z) \in \mathcal{D}} y$.
- `Papers.arxiv_2111_06537.datasetCost` and `Papers.arxiv_2111_06537.remainingBudget`:
  cumulative cost $s(\mathcal{D}) = \sum_{(x, y, z) \in \mathcal{D}} z$ and remaining budget
  $B - s(\mathcal{D})$.
- `Papers.arxiv_2111_06537.stepReward`: one-step utility increment
  $r(\mathcal{D}_{n-1}, \mathcal{D}_n) = u(\mathcal{D}_n) - u(\mathcal{D}_{n-1})$ and positive-part
  identity $r(\mathcal{D}, \mathcal{D} \cup \{(x, y, z)\}) = (y - u(\mathcal{D}))^+$.
- `Papers.arxiv_2111_06537.budgetFeasibleSteps` and `Papers.arxiv_2111_06537.stoppingTime`:
  feasible steps $\{k \in \mathbb{N} : s(\mathcal{D}_k) \le B\}$ and random stopping time
  $N_B = \sup\{k \in \mathbb{N} : s(\mathcal{D}_k) \le B\}$.
- `Papers.arxiv_2111_06537.sum_range_stepReward`,
  `Papers.arxiv_2111_06537.sum_range_ite_stepReward`, and
  `Papers.arxiv_2111_06537.tsum_ite_stepReward`: finite, truncated, and infinite-series
  telescoping identities for $u(\mathcal{D}_{N_B}) - u(\mathcal{D}_0)$.
- `Papers.arxiv_2111_06537.Policy`, `Papers.arxiv_2111_06537.IsMeasurablePolicy`,
  `Papers.arxiv_2111_06537.MeasurablePolicy`, and `Papers.arxiv_2111_06537.BOInstance`: policies
  $\pi = \{\pi_k\}$, Borel-measurable policies, Bayesian optimization problem instances
  $(p, f, c, B, \mathcal{D}_0)$, trajectories `BOInstance.trajectory`, and trajectory stopping
  times `BOInstance.trajStoppingTime`.

## Source correspondence

- Section 3 and Section 3.1: `Observation`, `datasetUtility`,
  `datasetCost`, `remainingBudget`, `Policy`, `IsMeasurablePolicy`, `MeasurablePolicy`,
  `BOInstance`, `BOInstance.trajectory`, `BOInstance.trajStoppingTime`.
- Section 3.3: `stepReward`,
  `stepReward_append_singleton_eq_max_sub`, `le_stoppingTime_iff_datasetCost_le`,
  `sum_range_ite_stepReward`, `tsum_ite_stepReward`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_06537

open MeasureTheory Filter
open scoped BigOperators

/-! ### Observations and Real List Maximum -/

/-- An observation $(x, y, z) \in \mathbb{X} \times \mathbb{R} \times \mathbb{R}_{>0}$ recording
an evaluated point $x$, objective value $y = f(x)$, and strictly positive cost $z = c(x) > 0$. -/
@[ext]
structure Observation (X : Type*) where
  /-- The queried domain point $x \in \mathbb{X}$. -/
  point : X
  /-- The observed objective value $y \in \mathbb{R}$. -/
  objective : ℝ
  /-- The observed evaluation cost $z \in \mathbb{R}$. -/
  cost : ℝ
  /-- Every evaluation cost is strictly positive ($z > 0$). -/
  cost_pos : 0 < cost

/-- The evaluation cost of any observation is nonnegative. -/
theorem Observation.cost_nonneg {X : Type*} (o : Observation X) : 0 ≤ o.cost := le_of_lt o.cost_pos
/-- The evaluation cost of any observation is nonzero. -/
theorem Observation.cost_ne_zero {X : Type*} (o : Observation X) : o.cost ≠ 0 := ne_of_gt o.cost_pos

/-- Maximum element of a list of real numbers, defaulting to `0` on the empty list. -/
def listMax : List ℝ → ℝ
  | [] => 0
  | [y] => y
  | y :: z :: ys => max y (listMax (z :: ys))

/-- The maximum of the empty list is `0` by convention. -/
@[simp, grind =] theorem listMax_nil : listMax [] = 0 := by rfl
/-- The maximum of a singleton list is its sole element. -/
@[simp, grind =] theorem listMax_singleton (y : ℝ) : listMax [y] = y := by rfl
/-- The maximum of a list with at least two elements is the maximum of its head and tail. -/
@[simp, grind =] theorem listMax_cons_cons (y z : ℝ) (ys : List ℝ) :
    listMax (y :: z :: ys) = max y (listMax (z :: ys)) := by rfl

/-- Consing an element onto a nonempty list takes the maximum with the previous list maximum. -/
theorem listMax_cons_of_ne_nil {y : ℝ} {ys : List ℝ} (h : ys ≠ []) :
    listMax (y :: ys) = max y (listMax ys) := by
  cases ys with
  | nil => contradiction
  | cons z zs => rfl

/-- Appending a single element to a nonempty list takes the maximum with the new element. -/
theorem listMax_append_singleton_of_ne_nil {ys : List ℝ} (h : ys ≠ []) (y : ℝ) :
    listMax (ys ++ [y]) = max (listMax ys) y := by
  induction ys with
  | nil => contradiction
  | cons z zs ih =>
    cases zs with
    | nil => simp
    | cons w ws =>
      have hne : w :: ws ≠ [] := List.cons_ne_nil w ws
      have hne' : (w :: ws) ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [y]
      change listMax (z :: ((w :: ws) ++ [y])) = max (max z (listMax (w :: ws))) y
      rw [listMax_cons_of_ne_nil hne', ih hne, max_assoc]

/-- Every member of a list of real numbers is bounded above by `listMax`. -/
theorem le_listMax_of_mem {y : ℝ} {ys : List ℝ} (hy : y ∈ ys) : y ≤ listMax ys := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    cases zs with
    | nil => simp only [List.mem_singleton] at hy; exact hy ▸ le_rfl
    | cons w ws =>
      rw [List.mem_cons] at hy; rw [listMax_cons_cons]
      rcases hy with rfl | hy
      · exact le_max_left _ _
      · exact le_trans (ih hy) (le_max_right _ _)

/-- For any nonempty list of real numbers, `listMax` is attained by some element of the list. -/
theorem exists_mem_eq_listMax {ys : List ℝ} (h : ys ≠ []) : ∃ y ∈ ys, listMax ys = y := by
  induction ys with
  | nil => contradiction
  | cons z zs ih =>
    cases zs with
    | nil => exact ⟨z, List.mem_singleton_self z, rfl⟩
    | cons w ws =>
      obtain ⟨y, hy_mem, hy_eq⟩ := ih (List.cons_ne_nil w ws)
      rw [listMax_cons_cons, hy_eq]
      rcases max_choice z y with hmax | hmax
      · exact ⟨z, List.mem_cons_self, hmax⟩
      · exact ⟨y, List.mem_cons_of_mem z hy_mem, hmax⟩

/-- For a nonempty list of real numbers, `listMax ys ≤ c` iff every element of `ys` is `≤ c`. -/
theorem listMax_le_iff {ys : List ℝ} (h : ys ≠ []) (c : ℝ) :
    listMax ys ≤ c ↔ ∀ y ∈ ys, y ≤ c := by
  refine ⟨fun hle y hy ↦ le_trans (le_listMax_of_mem hy) hle, fun hall ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_eq_listMax h
  exact hy_eq ▸ hall y hy_mem

/-- Appending an element to a nonempty list does not decrease `listMax`. -/
theorem listMax_le_append_singleton {ys : List ℝ} (h : ys ≠ []) (y : ℝ) :
    listMax ys ≤ listMax (ys ++ [y]) := by
  rw [listMax_append_singleton_of_ne_nil h]; exact le_max_left _ _

/-! ### Dataset Utility, Cumulative Cost, Remaining Budget, and Step Reward -/

/-- Utility $u(\mathcal{D}) = \max_{(x, y, z) \in \mathcal{D}} y$ of an observation dataset. -/
def datasetUtility {X : Type*} (D : List (Observation X)) : ℝ :=
  listMax (D.map Observation.objective)

/-- Unfolding definition of `datasetUtility`. -/
theorem datasetUtility_def {X : Type*} (D : List (Observation X)) :
    datasetUtility D = listMax (D.map Observation.objective) := by rfl
/-- The utility of the empty observation dataset is `0`. -/
@[simp, grind =] theorem datasetUtility_nil {X : Type*} :
    datasetUtility ([] : List (Observation X)) = 0 := by rfl
/-- The utility of a singleton observation dataset is its objective value. -/
@[simp, grind =] theorem datasetUtility_singleton {X : Type*} (o : Observation X) :
    datasetUtility [o] = o.objective := by rfl

/-- Consing an observation onto a nonempty dataset takes the maximum with its objective value. -/
theorem datasetUtility_cons_of_ne_nil {X : Type*} {o : Observation X}
    {D : List (Observation X)} (hD : D ≠ []) :
    datasetUtility (o :: D) = max o.objective (datasetUtility D) := by
  unfold datasetUtility; simp only [List.map_cons]
  have hmap : D.map Observation.objective ≠ [] := by simp [hD]
  exact listMax_cons_of_ne_nil hmap

/-- Appending an observation to a nonempty dataset takes the maximum with its objective value. -/
theorem datasetUtility_append_singleton_of_ne_nil {X : Type*}
    {D : List (Observation X)} (hD : D ≠ []) (o : Observation X) :
    datasetUtility (D ++ [o]) = max (datasetUtility D) o.objective := by
  unfold datasetUtility; rw [List.map_append, List.map_singleton]
  have hmap : D.map Observation.objective ≠ [] := by simp [hD]
  exact listMax_append_singleton_of_ne_nil hmap o.objective

/-- Every observation in a dataset has objective value at most the dataset utility. -/
theorem le_datasetUtility_of_mem {X : Type*} {o : Observation X}
    {D : List (Observation X)} (ho : o ∈ D) : o.objective ≤ datasetUtility D :=
  le_listMax_of_mem (List.mem_map_of_mem ho)

/-- In any nonempty dataset, the dataset utility is attained by some observation in the dataset. -/
theorem exists_mem_objective_eq_datasetUtility {X : Type*}
    {D : List (Observation X)} (hD : D ≠ []) : ∃ o ∈ D, o.objective = datasetUtility D := by
  have hmap : D.map Observation.objective ≠ [] := by simp [hD]
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_eq_listMax hmap
  obtain ⟨o, ho_mem, rfl⟩ := List.mem_map.mp hy_mem
  exact ⟨o, ho_mem, hy_eq.symm⟩

/-- For a nonempty dataset $\mathcal{D}$, $u(\mathcal{D}) \le c$ iff every observation has
objective value at most $c$. -/
theorem datasetUtility_le_iff {X : Type*} {D : List (Observation X)} (hD : D ≠ []) (c : ℝ) :
    datasetUtility D ≤ c ↔ ∀ o ∈ D, o.objective ≤ c := by
  unfold datasetUtility
  have hmap : D.map Observation.objective ≠ [] := by simp [hD]
  rw [listMax_le_iff hmap]; simp

/-- Appending a new observation to a nonempty dataset never decreases the dataset utility. -/
theorem datasetUtility_le_append_singleton {X : Type*}
    {D : List (Observation X)} (hD : D ≠ []) (o : Observation X) :
    datasetUtility D ≤ datasetUtility (D ++ [o]) := by
  rw [datasetUtility_append_singleton_of_ne_nil hD o]
  exact le_max_left (datasetUtility D) o.objective

/-- Cumulative evaluation cost $s(\mathcal{D}) = \sum_{(x, y, z) \in \mathcal{D}} z$. -/
def datasetCost {X : Type*} (D : List (Observation X)) : ℝ := (D.map Observation.cost).sum

/-- Unfolding definition of `datasetCost`. -/
theorem datasetCost_def {X : Type*} (D : List (Observation X)) :
    datasetCost D = (D.map Observation.cost).sum := by rfl
/-- The cumulative cost of the empty dataset is `0`. -/
@[simp, grind =] theorem datasetCost_nil {X : Type*} :
    datasetCost ([] : List (Observation X)) = 0 := by rfl
/-- The cumulative cost of a singleton dataset is the observation's cost. -/
theorem datasetCost_singleton {X : Type*} (o : Observation X) :
    datasetCost [o] = o.cost := by
  change ([o].map Observation.cost).sum = o.cost
  simp
/-- Consing an observation adds its evaluation cost to the dataset cost. -/
@[simp, grind =] theorem datasetCost_cons {X : Type*} (o : Observation X)
    (D : List (Observation X)) : datasetCost (o :: D) = o.cost + datasetCost D := by
  simp [datasetCost]
/-- The cumulative cost of a concatenated dataset is the sum of the cumulative costs. -/
@[simp, grind =] theorem datasetCost_append {X : Type*} (D₁ D₂ : List (Observation X)) :
    datasetCost (D₁ ++ D₂) = datasetCost D₁ + datasetCost D₂ := by simp [datasetCost]

/-- The cumulative cost of any dataset is nonnegative. -/
theorem datasetCost_nonneg {X : Type*} (D : List (Observation X)) : 0 ≤ datasetCost D := by
  induction D with
  | nil => simp
  | cons o D ih => rw [datasetCost_cons]; exact add_nonneg o.cost_nonneg ih

/-- The cumulative cost of any nonempty dataset is strictly positive. -/
theorem datasetCost_pos_of_ne_nil {X : Type*} {D : List (Observation X)} (hD : D ≠ []) :
    0 < datasetCost D := by
  cases D with
  | nil => contradiction
  | cons o D =>
    rw [datasetCost_cons]; exact add_pos_of_pos_of_nonneg o.cost_pos (datasetCost_nonneg D)

/-- Appending an observation strictly increases the cumulative dataset cost. -/
theorem datasetCost_lt_append_singleton {X : Type*}
    (D : List (Observation X)) (o : Observation X) :
    datasetCost D < datasetCost (D ++ [o]) := by
  rw [datasetCost_append, datasetCost_singleton]; linarith [o.cost_pos]

/-- Appending another dataset does not decrease the cumulative dataset cost. -/
theorem datasetCost_le_append {X : Type*} (D₁ D₂ : List (Observation X)) :
    datasetCost D₁ ≤ datasetCost (D₁ ++ D₂) := by
  rw [datasetCost_append]; linarith [datasetCost_nonneg D₂]

/-- Remaining evaluation budget $B - s(\mathcal{D})$ after observing $\mathcal{D}$ under budget
$B$. -/
def remainingBudget {X : Type*} (B : ℝ) (D : List (Observation X)) : ℝ := B - datasetCost D

/-- Unfolding definition of `remainingBudget`. -/
theorem remainingBudget_def {X : Type*} (B : ℝ) (D : List (Observation X)) :
    remainingBudget B D = B - datasetCost D := by rfl
/-- The remaining budget on the empty dataset is the full budget $B$. -/
@[simp, grind =] theorem remainingBudget_nil {X : Type*} (B : ℝ) :
    remainingBudget B ([] : List (Observation X)) = B := by simp [remainingBudget]
/-- Consing an observation subtracts its cost from the remaining budget. -/
@[simp, grind =] theorem remainingBudget_cons {X : Type*} (B : ℝ) (o : Observation X)
    (D : List (Observation X)) : remainingBudget B (o :: D) = remainingBudget B D - o.cost := by
  simp [remainingBudget]; ring
/-- Appending a dataset subtracts its cumulative cost from the remaining budget. -/
@[simp, grind =] theorem remainingBudget_append {X : Type*} (B : ℝ)
    (D₁ D₂ : List (Observation X)) :
    remainingBudget B (D₁ ++ D₂) = remainingBudget B D₁ - datasetCost D₂ := by
  simp [remainingBudget]; ring
/-- The remaining budget is nonnegative iff the cumulative dataset cost is at most $B$. -/
@[simp, grind =] theorem remainingBudget_nonneg_iff {X : Type*} (B : ℝ)
    (D : List (Observation X)) : 0 ≤ remainingBudget B D ↔ datasetCost D ≤ B := by
  unfold remainingBudget; exact sub_nonneg

/-- Appending an observation strictly decreases the remaining budget. -/
theorem remainingBudget_append_singleton_lt {X : Type*} (B : ℝ)
    (D : List (Observation X)) (o : Observation X) :
    remainingBudget B (D ++ [o]) < remainingBudget B D := by
  rw [remainingBudget_append, datasetCost_singleton]; linarith [o.cost_pos]

/-- The remaining budget after any dataset is at most the initial budget $B$. -/
theorem remainingBudget_le_self {X : Type*} (B : ℝ) (D : List (Observation X)) :
    remainingBudget B D ≤ B := by
  unfold remainingBudget; linarith [datasetCost_nonneg D]

/-- One-step utility increment $r(\mathcal{D}_{n-1}, \mathcal{D}_n) = u(\mathcal{D}_n) -
u(\mathcal{D}_{n-1})$. -/
def stepReward {X : Type*} (Dprev Dcurr : List (Observation X)) : ℝ :=
  datasetUtility Dcurr - datasetUtility Dprev

/-- Unfolding definition of `stepReward`. -/
theorem stepReward_def {X : Type*} (Dprev Dcurr : List (Observation X)) :
    stepReward Dprev Dcurr = datasetUtility Dcurr - datasetUtility Dprev := by rfl
/-- The one-step utility increment from a dataset to itself is zero. -/
@[simp, grind =] theorem stepReward_self {X : Type*} (D : List (Observation X)) :
    stepReward D D = 0 := sub_self _
/-- Additivity of `stepReward` across three successive datasets. -/
theorem stepReward_add_stepReward {X : Type*} (D₁ D₂ D₃ : List (Observation X)) :
    stepReward D₁ D₂ + stepReward D₂ D₃ = stepReward D₁ D₃ := by
  unfold stepReward; ring

/-- For a nonempty dataset $\mathcal{D}$ and observation $o = (x, y, z)$, the one-step reward is
$r(\mathcal{D}, \mathcal{D} \cup \{(x, y, z)\}) = \max(y - u(\mathcal{D}), 0)$. -/
theorem stepReward_append_singleton_eq_max_sub {X : Type*}
    {D : List (Observation X)} (hD : D ≠ []) (o : Observation X) :
    stepReward D (D ++ [o]) = max (o.objective - datasetUtility D) 0 := by
  unfold stepReward
  rw [datasetUtility_append_singleton_of_ne_nil hD o, max_comm (datasetUtility D) o.objective,
    ← max_sub_sub_right, sub_self]

/-- Appending an observation to a nonempty dataset yields a nonnegative one-step reward. -/
theorem stepReward_append_singleton_nonneg {X : Type*}
    {D : List (Observation X)} (hD : D ≠ []) (o : Observation X) :
    0 ≤ stepReward D (D ++ [o]) := by
  rw [stepReward_append_singleton_eq_max_sub hD o]; exact le_max_right _ _

/-! ### Random Stopping Time $N_B$ and Telescoping Decomposition -/

/-- The set of step indices $\{k \in \mathbb{N} : s(\mathcal{D}_k) \le B\}$ at which the cumulative
cost along $\mathcal{D}_k$ satisfies the budget constraint $B$. -/
def budgetFeasibleSteps {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) : Set ℕ :=
  {k : ℕ | datasetCost (D k) ≤ B}

/-- Unfolding definition of `budgetFeasibleSteps`. -/
theorem budgetFeasibleSteps_def {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) :
    budgetFeasibleSteps B D = {k : ℕ | datasetCost (D k) ≤ B} := by rfl
/-- Membership in `budgetFeasibleSteps B D` holds if and only if $s(\mathcal{D}_k) \le B$. -/
@[simp, grind =] theorem mem_budgetFeasibleSteps_iff {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} {k : ℕ} :
    k ∈ budgetFeasibleSteps B D ↔ datasetCost (D k) ≤ B := by rfl

/-- The stopping time $N_B = \sup\{k \in \mathbb{N} : s(\mathcal{D}_k) \le B\}$. -/
noncomputable def stoppingTime {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) : ℕ :=
  sSup (budgetFeasibleSteps B D)

/-- Unfolding definition of `stoppingTime`. -/
theorem stoppingTime_def {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) :
    stoppingTime B D = sSup (budgetFeasibleSteps B D) := by rfl
/-- If $s(\mathcal{D}_0) \le B$, then step `0` is budget-feasible. -/
theorem zero_mem_budgetFeasibleSteps {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (h0 : datasetCost (D 0) ≤ B) :
    0 ∈ budgetFeasibleSteps B D := h0
/-- If $s(\mathcal{D}_0) \le B$, the feasible step set is nonempty. -/
theorem budgetFeasibleSteps_nonempty {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (h0 : datasetCost (D 0) ≤ B) :
    (budgetFeasibleSteps B D).Nonempty := ⟨0, h0⟩

/-- If each step appends an observation of cost $\ge c_{\min}$, then $s(\mathcal{D}_0) + k c_{\min}
\le s(\mathcal{D}_k)$. -/
theorem datasetCost_add_mul_le_of_step_cost_ge {X : Type*}
    {D : ℕ → List (Observation X)} {obs : ℕ → Observation X} {c_min : ℝ}
    (hstep : ∀ k, D (k + 1) = D k ++ [obs k]) (hmin : ∀ k, c_min ≤ (obs k).cost) (k : ℕ) :
    datasetCost (D 0) + (k : ℝ) * c_min ≤ datasetCost (D k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, datasetCost_append, datasetCost_singleton]; push_cast; linarith [hmin k]

/-- Under a positive lower bound $c_{\min} > 0$ on per-step evaluation costs, every
budget-feasible step index $k$ is at most $\lfloor (B - s(\mathcal{D}_0)) / c_{\min} \rfloor$. -/
theorem le_floor_of_mem_budgetFeasibleSteps {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} {obs : ℕ → Observation X} {c_min : ℝ}
    (hc : 0 < c_min) (hstep : ∀ k, D (k + 1) = D k ++ [obs k])
    (hmin : ∀ k, c_min ≤ (obs k).cost) {k : ℕ} (hk : k ∈ budgetFeasibleSteps B D) :
    k ≤ Nat.floor ((B - datasetCost (D 0)) / c_min) := by
  rw [mem_budgetFeasibleSteps_iff] at hk
  have hcost := datasetCost_add_mul_le_of_step_cost_ge hstep hmin k
  have hdiv : (k : ℝ) ≤ (B - datasetCost (D 0)) / c_min := (le_div_iff₀ hc).mpr (by linarith)
  exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg k) hdiv)).mpr hdiv

/-- Under a positive lower bound $c_{\min} > 0$ on step costs, `budgetFeasibleSteps B D` is bounded
above. -/
theorem bddAbove_budgetFeasibleSteps_of_step_cost_ge {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} {obs : ℕ → Observation X} {c_min : ℝ}
    (hc : 0 < c_min) (hstep : ∀ k, D (k + 1) = D k ++ [obs k])
    (hmin : ∀ k, c_min ≤ (obs k).cost) : BddAbove (budgetFeasibleSteps B D) :=
  ⟨Nat.floor ((B - datasetCost (D 0)) / c_min),
    fun _ hk ↦ le_floor_of_mem_budgetFeasibleSteps hc hstep hmin hk⟩

/-- Under a positive lower bound $c_{\min} > 0$ on step costs, $N_B \le \lfloor (B -
s(\mathcal{D}_0)) / c_{\min} \rfloor$. -/
theorem stoppingTime_le_floor_of_step_cost_ge {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} {obs : ℕ → Observation X} {c_min : ℝ}
    (hc : 0 < c_min) (hstep : ∀ k, D (k + 1) = D k ++ [obs k])
    (hmin : ∀ k, c_min ≤ (obs k).cost) :
    stoppingTime B D ≤ Nat.floor ((B - datasetCost (D 0)) / c_min) := by
  unfold stoppingTime
  exact csSup_le' fun _ hk ↦ le_floor_of_mem_budgetFeasibleSteps hc hstep hmin hk

/-- When $s(\mathcal{D}_0) \le B$ and `budgetFeasibleSteps B D` is bounded above, $N_B$ is
budget-feasible. -/
theorem stoppingTime_mem_budgetFeasibleSteps {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (h0 : datasetCost (D 0) ≤ B)
    (hbdd : BddAbove (budgetFeasibleSteps B D)) :
    stoppingTime B D ∈ budgetFeasibleSteps B D :=
  Nat.sSup_mem (budgetFeasibleSteps_nonempty h0) hbdd

/-- When $s(\mathcal{D}_0) \le B$ and `budgetFeasibleSteps B D` is bounded above,
$s(\mathcal{D}_{N_B}) \le B$. -/
theorem datasetCost_stoppingTime_le {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (h0 : datasetCost (D 0) ≤ B)
    (hbdd : BddAbove (budgetFeasibleSteps B D)) :
    datasetCost (D (stoppingTime B D)) ≤ B :=
  stoppingTime_mem_budgetFeasibleSteps h0 hbdd

/-- When `budgetFeasibleSteps B D` is bounded above, $B < s(\mathcal{D}_{N_B + 1})$. -/
theorem lt_datasetCost_stoppingTime_succ {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (hbdd : BddAbove (budgetFeasibleSteps B D)) :
    B < datasetCost (D (stoppingTime B D + 1)) := by
  by_contra hnot; push Not at hnot
  have hle : stoppingTime B D + 1 ≤ stoppingTime B D := le_csSup hbdd hnot
  omega

/-- When $s(\mathcal{D}_0) \le B$, the feasible step set is bounded above, and cumulative costs
are monotone along the trajectory, $k \le N_B \leftrightarrow s(\mathcal{D}_k) \le B$. -/
theorem le_stoppingTime_iff_datasetCost_le {X : Type*} {B : ℝ}
    {D : ℕ → List (Observation X)} (h0 : datasetCost (D 0) ≤ B)
    (hbdd : BddAbove (budgetFeasibleSteps B D))
    (hmono : Monotone (fun k ↦ datasetCost (D k))) (k : ℕ) :
    k ≤ stoppingTime B D ↔ datasetCost (D k) ≤ B :=
  ⟨fun hk ↦ le_trans (hmono hk) (datasetCost_stoppingTime_le h0 hbdd), fun hk ↦ le_csSup hbdd hk⟩

/-- Finite-horizon telescoping sum of one-step utility increments:
$\sum_{n=0}^{K-1} r(\mathcal{D}_n, \mathcal{D}_{n+1}) = u(\mathcal{D}_K) - u(\mathcal{D}_0)$. -/
theorem sum_range_stepReward {X : Type*} (D : ℕ → List (Observation X)) (K : ℕ) :
    ∑ n ∈ Finset.range K, stepReward (D n) (D (n + 1)) =
      datasetUtility (D K) - datasetUtility (D 0) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, stepReward_def]; ring

/-- Truncated indicator sum identity for the $N$-step look-ahead reward sum:
$\sum_{n=0}^{N-1} r(\mathcal{D}_n, \mathcal{D}_{n+1}) \mathbf{1}\{n + 1 \le N_B\} =
u(\mathcal{D}_{\min(N, N_B)}) - u(\mathcal{D}_0)$. -/
theorem sum_range_ite_stepReward {X : Type*} (B : ℝ)
    (D : ℕ → List (Observation X)) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (if n + 1 ≤ stoppingTime B D then stepReward (D n) (D (n + 1)) else 0) =
      datasetUtility (D (min N (stoppingTime B D))) - datasetUtility (D 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left h, stepReward_def]; ring
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), add_zero]

/-- When $N_B \le N$, the $N$-step truncated indicator sum equals $u(\mathcal{D}_{N_B}) -
u(\mathcal{D}_0)$. -/
theorem sum_range_ite_stepReward_of_stoppingTime_le {X : Type*} (B : ℝ)
    (D : ℕ → List (Observation X)) {N : ℕ} (hN : stoppingTime B D ≤ N) :
    ∑ n ∈ Finset.range N,
        (if n + 1 ≤ stoppingTime B D then stepReward (D n) (D (n + 1)) else 0) =
      datasetUtility (D (stoppingTime B D)) - datasetUtility (D 0) := by
  rw [sum_range_ite_stepReward, Nat.min_eq_right hN]

/-- The indicator-stopped reward sequence has finite support and is therefore summable. -/
theorem summable_ite_stepReward {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) :
    Summable (fun n : ℕ ↦
      if n + 1 ≤ stoppingTime B D then stepReward (D n) (D (n + 1)) else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (stoppingTime B D)) (fun n hn ↦ ?_)
  rw [Finset.mem_range, not_lt] at hn
  have hnot : ¬(n + 1 ≤ stoppingTime B D) := by omega
  simp [hnot]

/-- Infinite-series telescoping decomposition of the terminal utility increment:
$\sum_{n=0}^{\infty} r(\mathcal{D}_n, \mathcal{D}_{n+1}) \mathbf{1}\{n + 1 \le N_B\} =
u(\mathcal{D}_{N_B}) - u(\mathcal{D}_0)$. -/
theorem tsum_ite_stepReward {X : Type*} (B : ℝ) (D : ℕ → List (Observation X)) :
    (∑' n : ℕ, if n + 1 ≤ stoppingTime B D then stepReward (D n) (D (n + 1)) else 0) =
      datasetUtility (D (stoppingTime B D)) - datasetUtility (D 0) := by
  rw [tsum_eq_sum (s := Finset.range (stoppingTime B D))]
  · exact sum_range_ite_stepReward_of_stoppingTime_le B D le_rfl
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    have hnot : ¬(n + 1 ≤ stoppingTime B D) := by omega
    simp [hnot]

/-! ### Bayesian Optimization MDP Instance and Trajectories -/

/-- A Bayesian optimization sampling policy $\pi = \{\pi_n\}_{n \in \mathbb{N}}$ mapping the
current observation dataset $\mathcal{D}_n$ to the next point $x_{n+1} \in \mathbb{X}$. -/
abbrev Policy (X : Type*) : Type _ := ℕ → List (Observation X) → X

/-- A budgeted Bayesian optimization problem instance consisting of a prior probability space
$(\Omega, p)$, random objective and evaluation cost functions $f, c : \Omega \to \mathbb{X} \to
\mathbb{R}$ with strictly positive costs, budget $B \in \mathbb{R}$, and initial dataset
$\mathcal{D}_0$. -/
structure BOInstance (X Ω : Type*) [MeasurableSpace Ω] where
  /-- The prior probability measure on $\Omega$. -/
  prior : Measure Ω
  /-- The prior is a probability measure. -/
  isProb : IsProbabilityMeasure prior := by infer_instance
  /-- The random objective function $f : \Omega \to \mathbb{X} \to \mathbb{R}$. -/
  obj : Ω → X → ℝ
  /-- The random evaluation cost function $c : \Omega \to \mathbb{X} \to \mathbb{R}$. -/
  cost : Ω → X → ℝ
  /-- Every evaluation cost realization is strictly positive. -/
  cost_pos : ∀ ω x, 0 < cost ω x
  /-- The total evaluation budget $B \in \mathbb{R}$. -/
  budget : ℝ
  /-- The initial set of observations $\mathcal{D}_0$. -/
  initData : List (Observation X)

attribute [instance] BOInstance.isProb

/-- The observation $(x, f_\omega(x), c_\omega(x))$ at point $x \in \mathbb{X}$ under $\omega$. -/
def BOInstance.obsAt {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (ω : Ω) (x : X) : Observation X :=
  ⟨x, P.obj ω x, P.cost ω x, P.cost_pos ω x⟩

/-- The queried point of `P.obsAt ω x` is `x`. -/
@[simp, grind =] theorem BOInstance.obsAt_point {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (ω : Ω) (x : X) : (P.obsAt ω x).point = x := by rfl
/-- The objective value of `P.obsAt ω x` is `P.obj ω x`. -/
@[simp, grind =] theorem BOInstance.obsAt_objective {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (ω : Ω) (x : X) : (P.obsAt ω x).objective = P.obj ω x := by rfl
/-- The evaluation cost of `P.obsAt ω x` is `P.cost ω x`. -/
@[simp, grind =] theorem BOInstance.obsAt_cost {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (ω : Ω) (x : X) : (P.obsAt ω x).cost = P.cost ω x := by rfl

/-- The trajectory of observation datasets $\mathcal{D}_0, \mathcal{D}_1, \ldots$ generated by
following policy $\pi$ on realization $\omega \in \Omega$. -/
def BOInstance.trajectory {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) : ℕ → List (Observation X)
  | 0 => P.initData
  | n + 1 =>
      let Dn := P.trajectory π ω n
      Dn ++ [P.obsAt ω (π n Dn)]

/-- At step `0`, the trajectory starts at `P.initData`. -/
@[simp, grind =] theorem BOInstance.trajectory_zero {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) : P.trajectory π ω 0 = P.initData := by rfl
/-- At step `n + 1`, the trajectory appends the observation at the point chosen by `π n`. -/
@[simp, grind =] theorem BOInstance.trajectory_succ {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) (n : ℕ) :
    P.trajectory π ω (n + 1) =
      P.trajectory π ω n ++ [P.obsAt ω (π n (P.trajectory π ω n))] := by rfl

/-- The random stopping time $N_B(\pi, \omega) = \sup\{k \in \mathbb{N} : s(\mathcal{D}_k) \le B\}$
along the trajectory of policy $\pi$ on realization $\omega$. -/
noncomputable def BOInstance.trajStoppingTime {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) : ℕ :=
  stoppingTime P.budget (P.trajectory π ω)

/-- Unfolding definition of `BOInstance.trajStoppingTime`. -/
theorem BOInstance.trajStoppingTime_def {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) :
    P.trajStoppingTime π ω = stoppingTime P.budget (P.trajectory π ω) := by rfl

/-- If $\mathcal{D}_0$ is nonempty, every state $\mathcal{D}_n$ along any trajectory is nonempty. -/
theorem BOInstance.trajectory_ne_nil {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (π : Policy X) (ω : Ω) (n : ℕ) :
    P.trajectory π ω n ≠ [] := by
  induction n with
  | zero => exact hinit
  | succ n ih => rw [BOInstance.trajectory_succ]; exact List.append_ne_nil_of_left_ne_nil ih _

/-- If $\mathcal{D}_0$ is nonempty, $u(\mathcal{D}_n)$ is monotone along any trajectory. -/
theorem BOInstance.datasetUtility_trajectory_mono {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (π : Policy X) (ω : Ω) :
    Monotone (fun n ↦ datasetUtility (P.trajectory π ω n)) := by
  refine monotone_nat_of_le_succ (fun n ↦ ?_)
  rw [BOInstance.trajectory_succ]
  exact datasetUtility_le_append_singleton (P.trajectory_ne_nil hinit π ω n) _

/-- If $\mathcal{D}_0$ is nonempty, $u(\mathcal{D}_0) \le u(\mathcal{D}_n)$ for all $n$. -/
theorem BOInstance.initData_utility_le_trajectory {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (π : Policy X) (ω : Ω) (n : ℕ) :
    datasetUtility P.initData ≤ datasetUtility (P.trajectory π ω n) := by
  simpa using P.datasetUtility_trajectory_mono hinit π ω (Nat.zero_le n)

/-- If $\mathcal{D}_0$ is nonempty, every one-step reward along any trajectory is nonnegative. -/
theorem BOInstance.stepReward_trajectory_nonneg {X Ω : Type*} [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hinit : P.initData ≠ []) (π : Policy X) (ω : Ω) (n : ℕ) :
    0 ≤ stepReward (P.trajectory π ω n) (P.trajectory π ω (n + 1)) := by
  rw [BOInstance.trajectory_succ]
  exact stepReward_append_singleton_nonneg (P.trajectory_ne_nil hinit π ω n) _

/-- Cumulative cost $s(\mathcal{D}_n)$ is strictly increasing along any policy trajectory. -/
theorem BOInstance.datasetCost_trajectory_strictMono {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) :
    StrictMono (fun n ↦ datasetCost (P.trajectory π ω n)) := by
  refine strictMono_nat_of_lt_succ (fun n ↦ ?_)
  rw [BOInstance.trajectory_succ]
  exact datasetCost_lt_append_singleton (P.trajectory π ω n) _

/-- Cumulative cost $s(\mathcal{D}_n)$ is monotone nondecreasing along any policy trajectory. -/
theorem BOInstance.datasetCost_trajectory_mono {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) :
    Monotone (fun n ↦ datasetCost (P.trajectory π ω n)) :=
  (P.datasetCost_trajectory_strictMono π ω).monotone

/-! ### Measurable Policies and Trajectory Measurability -/

/-- Canonical measurable space on `Observation X` induced by the coordinate projection
`(o.point, o.objective, o.cost) : X × ℝ × ℝ`. -/
@[instance_reducible]
def observationMeasurableSpace (X : Type*) [MeasurableSpace X] :
    MeasurableSpace (Observation X) :=
  MeasurableSpace.comap (fun o : Observation X ↦ (o.point, o.objective, o.cost)) inferInstance

/-- Canonical measurable space on `List α` induced by the length-indexed sequence representation
`l ↦ ⟨l.length, l.get⟩ : List α → Σ n : ℕ, Fin n → α`. -/
@[instance_reducible]
def listMeasurableSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l : List α ↦ (⟨l.length, l.get⟩ : Σ n : ℕ, Fin n → α))
    inferInstance

/-- A policy $\pi = \{\pi_n\}_{n \in \mathbb{N}}$ is measurable if each step map
$\pi_n : \mathrm{List}(\mathrm{Observation}\,X) \to X$ is measurable with respect to the
canonical measurable space on observation histories. -/
def IsMeasurablePolicy {X : Type*} [MeasurableSpace X] (π : Policy X) : Prop :=
  ∀ n : ℕ, @Measurable (List (Observation X)) X
    (@listMeasurableSpace (Observation X) (observationMeasurableSpace X))
    inferInstance (π n)

/-- Subtype of measurable Bayesian optimization sampling policies. -/
abbrev MeasurablePolicy (X : Type*) [MeasurableSpace X] : Type _ :=
  {π : Policy X // IsMeasurablePolicy π}

/-- Every constant policy is measurable. -/
theorem isMeasurablePolicy_const {X : Type*} [MeasurableSpace X] (x : X) :
    IsMeasurablePolicy (fun _ _ ↦ x) := fun _ ↦ measurable_const

/-- Every time-only policy `fun n _ ↦ f n` is measurable. -/
theorem isMeasurablePolicy_timeDependent {X : Type*} [MeasurableSpace X] (f : ℕ → X) :
    IsMeasurablePolicy (fun n _ ↦ f n) := fun _ ↦ measurable_const

/-- Every policy on a subsingleton domain `X` is measurable. -/
theorem isMeasurablePolicy_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (π : Policy X) : IsMeasurablePolicy π := by
  intro n
  have hconst : π n = fun _ ↦ π n [] := funext fun _ ↦ Subsingleton.elim _ _
  rw [hconst]
  exact measurable_const

instance instNonemptyMeasurablePolicy {X : Type*} [MeasurableSpace X] [Nonempty X] :
    Nonempty (MeasurablePolicy X) :=
  ⟨⟨fun _ _ ↦ Classical.arbitrary X, isMeasurablePolicy_const _⟩⟩

private lemma measurable_sigma_iff {ι : Type*} {β : ι → Type*} {γ : Type*}
    [(i : ι) → MeasurableSpace (β i)] [MeasurableSpace γ] (f : (Σ i, β i) → γ) :
    Measurable f ↔ ∀ i : ι, Measurable (fun v : β i ↦ f ⟨i, v⟩) := by
  constructor
  · intro hf i s hs
    exact MeasurableSpace.measurableSet_iInf.mp (hf hs) i
  · intro hf s hs
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact hf i hs

private lemma measurable_sigma_mk {ι : Type*} {β : ι → Type*}
    [(i : ι) → MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Σ j, β j) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs i

private lemma measurable_observation_mk {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {x : Ω → X} {y z : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (hpos : ∀ ω, 0 < z ω) :
    @Measurable Ω (Observation X) _ (observationMeasurableSpace X)
      (fun ω ↦ ⟨x ω, y ω, z ω, hpos ω⟩) := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  rw [measurable_comap_iff]
  exact hx.prodMk (hy.prodMk hz)

private lemma measurable_observation_objective {X : Type*} [MeasurableSpace X] :
    @Measurable (Observation X) ℝ (observationMeasurableSpace X) _ Observation.objective := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  have hcoord : Measurable (fun o : Observation X ↦ (o.point, o.objective, o.cost)) :=
    measurable_comap_iff.mp measurable_id
  exact measurable_fst.comp (measurable_snd.comp hcoord)

private lemma measurable_observation_cost {X : Type*} [MeasurableSpace X] :
    @Measurable (Observation X) ℝ (observationMeasurableSpace X) _ Observation.cost := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  have hcoord : Measurable (fun o : Observation X ↦ (o.point, o.objective, o.cost)) :=
    measurable_comap_iff.mp measurable_id
  exact measurable_snd.comp (measurable_snd.comp hcoord)

private lemma measurable_listMax_ofFn {α : Type*} [MeasurableSpace α]
    (g : α → ℝ) (hg : Measurable g) :
    ∀ n : ℕ, Measurable (fun v : Fin n → α ↦ listMax (List.ofFn fun i ↦ g (v i)))
  | 0 => by simp
  | 1 => by
      simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, listMax_singleton]
      exact hg.comp (measurable_pi_apply 0)
  | n + 2 => by
      have ih := measurable_listMax_ofFn g hg (n + 1)
      have hsucc : (fun v : Fin (n + 2) → α ↦ listMax (List.ofFn fun i ↦ g (v i))) =
          fun v ↦ max (g (v 0)) (listMax (List.ofFn fun i : Fin (n + 1) ↦ g (v i.succ))) := by
        ext v
        simp only [List.ofFn_succ, listMax_cons_cons]
      rw [hsucc]
      exact (hg.comp (measurable_pi_apply 0)).max
        (ih.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ))

/-- `datasetUtility` is measurable with respect to the canonical measurable space on
observation histories. -/
theorem measurable_datasetUtility {X : Type*} [MeasurableSpace X] :
    @Measurable (List (Observation X)) ℝ
      (@listMeasurableSpace (Observation X) (observationMeasurableSpace X)) _
      datasetUtility := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  let _ : MeasurableSpace (List (Observation X)) := listMeasurableSpace (Observation X)
  let F : (Σ n : ℕ, Fin n → Observation X) → ℝ :=
    fun p ↦ listMax (List.ofFn fun i ↦ (p.2 i).objective)
  have hF : Measurable F := by
    rw [measurable_sigma_iff]
    intro n
    exact measurable_listMax_ofFn Observation.objective measurable_observation_objective n
  have hcomp : (datasetUtility : List (Observation X) → ℝ) =
      F ∘ (fun l : List (Observation X) ↦
        (⟨l.length, l.get⟩ : Σ n : ℕ, Fin n → Observation X)) := by
    ext l
    dsimp [F, datasetUtility]
    congr 1
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  rw [hcomp]
  exact hF.comp (measurable_comap_iff.mp measurable_id)

/-- `datasetCost` is measurable with respect to the canonical measurable space on
observation histories. -/
theorem measurable_datasetCost {X : Type*} [MeasurableSpace X] :
    @Measurable (List (Observation X)) ℝ
      (@listMeasurableSpace (Observation X) (observationMeasurableSpace X)) _
      datasetCost := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  let _ : MeasurableSpace (List (Observation X)) := listMeasurableSpace (Observation X)
  let F : (Σ n : ℕ, Fin n → Observation X) → ℝ :=
    fun p ↦ ∑ i : Fin p.1, (p.2 i).cost
  have hF : Measurable F := by
    rw [measurable_sigma_iff]
    intro n
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_observation_cost.comp (measurable_pi_apply i)
  have hcomp : (datasetCost : List (Observation X) → ℝ) =
      F ∘ (fun l : List (Observation X) ↦
        (⟨l.length, l.get⟩ : Σ n : ℕ, Fin n → Observation X)) := by
    ext l
    dsimp [F, datasetCost]
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hcomp]
  exact hF.comp (measurable_comap_iff.mp measurable_id)

private lemma BOInstance.trajectory_length {X Ω : Type*} [MeasurableSpace Ω]
    (P : BOInstance X Ω) (π : Policy X) (ω : Ω) (n : ℕ) :
    (P.trajectory π ω n).length = P.initData.length + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [BOInstance.trajectory_succ, List.length_append, List.length_singleton, ih]
      omega

private lemma measurable_list_of_const_length {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {D : Ω → List α} {m : ℕ} (hlen : ∀ ω, (D ω).length = m)
    (hget : ∀ i : Fin m, Measurable (fun ω ↦ (D ω).get (i.cast (hlen ω).symm))) :
    @Measurable Ω (List α) _ (listMeasurableSpace α) D := by
  let _ : MeasurableSpace (List α) := listMeasurableSpace α
  rw [measurable_comap_iff]
  change Measurable (fun ω ↦ (⟨(D ω).length, (D ω).get⟩ : Σ k : ℕ, Fin k → α))
  have heq : (fun ω ↦ (⟨(D ω).length, (D ω).get⟩ : Σ k : ℕ, Fin k → α)) =
      fun ω ↦ (⟨m, fun i : Fin m ↦ (D ω).get (i.cast (hlen ω).symm)⟩ : Σ k : ℕ, Fin k → α) := by
    ext ω
    · exact hlen ω
    · refine Function.hfunext (congrArg Fin (hlen ω)) fun i j hij ↦ ?_
      have hi : i = j.cast (hlen ω).symm :=
        Fin.ext (by simpa using (Fin.heq_ext_iff (hlen ω)).mp hij)
      rw [hi]
  rw [heq]
  exact (measurable_sigma_mk m).comp (Measurable.of_eval hget)

/-- Under joint measurability of `P.obj` and `P.cost`, every measurable policy induces a
measurable trajectory state $\omega \mapsto \mathcal{D}_n(\pi, \omega)$ at every step $n$. -/
theorem BOInstance.measurable_trajectory {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : BOInstance X Ω} (hobj : Measurable (Function.uncurry P.obj))
    (hcost : Measurable (Function.uncurry P.cost)) {π : Policy X} (hπ : IsMeasurablePolicy π) :
    ∀ n : ℕ, @Measurable Ω (List (Observation X)) _
      (@listMeasurableSpace (Observation X) (observationMeasurableSpace X))
      (fun ω ↦ P.trajectory π ω n) := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  let _ : MeasurableSpace (List (Observation X)) := listMeasurableSpace (Observation X)
  have haux : ∀ n : ℕ,
      (∀ i : Fin (P.initData.length + n),
        Measurable (fun ω ↦ (P.trajectory π ω n).get
          (i.cast (P.trajectory_length π ω n).symm))) ∧
      Measurable (fun ω ↦ P.trajectory π ω n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i ↦ ?_, measurable_const⟩
      have hconst : (fun ω ↦ (P.trajectory π ω 0).get (i.cast (P.trajectory_length π ω 0).symm)) =
          fun _ ↦ P.initData.get (i.cast rfl) := by
        funext ω; rfl
      rw [hconst]
      exact measurable_const
    | succ n ih =>
      obtain ⟨ihget, ihmeas⟩ := ih
      have hact : Measurable (fun ω ↦ π n (P.trajectory π ω n)) := (hπ n).comp ihmeas
      have hobs : Measurable (fun ω ↦ P.obsAt ω (π n (P.trajectory π ω n))) := by
        refine measurable_observation_mk hact ?_ ?_ (fun ω ↦ P.cost_pos ω _)
        · exact hobj.comp (measurable_id.prodMk hact)
        · exact hcost.comp (measurable_id.prodMk hact)
      have hget_succ : ∀ i : Fin (P.initData.length + (n + 1)),
          Measurable (fun ω ↦ (P.trajectory π ω (n + 1)).get
            (i.cast (P.trajectory_length π ω (n + 1)).symm)) := by
        intro i
        by_cases hi : i.1 < P.initData.length + n
        · have heq : (fun ω ↦ (P.trajectory π ω (n + 1)).get
              (i.cast (P.trajectory_length π ω (n + 1)).symm)) =
              fun ω ↦ (P.trajectory π ω n).get
                ((⟨i.1, hi⟩ : Fin (P.initData.length + n)).cast
                  (P.trajectory_length π ω n).symm) := by
            funext ω
            simp only [BOInstance.trajectory_succ, List.get_eq_getElem, Fin.val_cast]
            have hlt : i.1 < (P.trajectory π ω n).length := by
              rw [P.trajectory_length]; exact hi
            exact List.getElem_append_left hlt
          rw [heq]
          exact ihget ⟨i.1, hi⟩
        · have hi_eq : i.1 = P.initData.length + n := by omega
          have heq : (fun ω ↦ (P.trajectory π ω (n + 1)).get
              (i.cast (P.trajectory_length π ω (n + 1)).symm)) =
              fun ω ↦ P.obsAt ω (π n (P.trajectory π ω n)) := by
            funext ω
            simp only [BOInstance.trajectory_succ, List.get_eq_getElem, Fin.val_cast]
            have hlen_le : (P.trajectory π ω n).length ≤ i.1 := by
              rw [P.trajectory_length]; omega
            rw [List.getElem_append_right hlen_le]
            have hsub : i.1 - (P.trajectory π ω n).length = 0 := by
              rw [P.trajectory_length]; omega
            simp [hsub]
          rw [heq]
          exact hobs
      exact ⟨hget_succ, measurable_list_of_const_length (P.trajectory_length π · (n + 1)) hget_succ⟩
  intro n
  exact (haux n).2

/-- Under joint measurability of `P.obj` and `P.cost` and a per-realization positive cost lower
bound $c_{\min}(\omega) > 0$, every measurable policy induces a measurable stopping time
$\omega \mapsto N_B(\pi, \omega)$. -/
theorem BOInstance.measurable_trajStoppingTime {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {P : BOInstance X Ω} (hobj : Measurable (Function.uncurry P.obj))
    (hcost : Measurable (Function.uncurry P.cost)) {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) {π : Policy X} (hπ : IsMeasurablePolicy π) :
    Measurable (P.trajStoppingTime π) := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  let _ : MeasurableSpace (List (Observation X)) := listMeasurableSpace (Observation X)
  have hcost_meas : ∀ k : ℕ, Measurable (fun ω ↦ datasetCost (P.trajectory π ω k)) :=
    fun k ↦ measurable_datasetCost.comp (P.measurable_trajectory hobj hcost hπ k)
  have hsingleton : ∀ k : ℕ, MeasurableSet (P.trajStoppingTime π ⁻¹' {k}) := by
    intro k
    by_cases hB : datasetCost P.initData ≤ P.budget
    · have hpre : P.trajStoppingTime π ⁻¹' {k} =
          {ω | datasetCost (P.trajectory π ω k) ≤ P.budget} ∩
            {ω | P.budget < datasetCost (P.trajectory π ω (k + 1))} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
        have hbdd : BddAbove (budgetFeasibleSteps P.budget (P.trajectory π ω)) :=
          bddAbove_budgetFeasibleSteps_of_step_cost_ge (hc ω)
            (fun n ↦ P.trajectory_succ π ω n)
            (fun n ↦ by rw [BOInstance.obsAt_cost]; exact hmin ω _)
        have hmono := P.datasetCost_trajectory_mono π ω
        constructor
        · rintro rfl
          have h1 : datasetCost (P.trajectory π ω (P.trajStoppingTime π ω)) ≤ P.budget :=
            datasetCost_stoppingTime_le (by rw [BOInstance.trajectory_zero]; exact hB) hbdd
          have h2 : P.budget < datasetCost (P.trajectory π ω (P.trajStoppingTime π ω + 1)) :=
            lt_datasetCost_stoppingTime_succ hbdd
          exact ⟨h1, h2⟩
        · rintro ⟨hk1, hk2⟩
          have hle1 : k ≤ P.trajStoppingTime π ω := le_csSup hbdd hk1
          have hnot : ¬(k + 1 ≤ P.trajStoppingTime π ω) := by
            intro hge
            have h1 : datasetCost (P.trajectory π ω (P.trajStoppingTime π ω)) ≤ P.budget :=
              datasetCost_stoppingTime_le (by rw [BOInstance.trajectory_zero]; exact hB) hbdd
            linarith [hmono hge]
          omega
      rw [hpre]
      exact (measurableSet_le (hcost_meas k) measurable_const).inter
        (measurableSet_lt measurable_const (hcost_meas (k + 1)))
    · have hstop0 : ∀ ω, P.trajStoppingTime π ω = 0 := by
        intro ω
        rw [BOInstance.trajStoppingTime_def, stoppingTime_def]
        have hempty : budgetFeasibleSteps P.budget (P.trajectory π ω) = ∅ := by
          ext n
          simp only [mem_budgetFeasibleSteps_iff, Set.mem_empty_iff_false, iff_false]
          intro hn
          exact hB (le_trans (by simpa using P.datasetCost_trajectory_mono π ω (Nat.zero_le n)) hn)
        simp [hempty]
      have hpre : P.trajStoppingTime π ⁻¹' {k} = if k = 0 then Set.univ else ∅ := by
        ext ω; simp [hstop0 ω, eq_comm]
      rw [hpre]
      split_ifs <;> simp
  intro s _
  have hpre : P.trajStoppingTime π ⁻¹' s = ⋃ k ∈ s, P.trajStoppingTime π ⁻¹' {k} := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hsingleton k

private lemma measurable_nat_indexed {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {g : ℕ → Ω → α} (hg : ∀ n, Measurable (g n)) {k : Ω → ℕ} (hk : Measurable k) :
    Measurable (fun ω ↦ g (k ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ g (k ω) ω) ⁻¹' s = ⋃ n : ℕ, (k ⁻¹' {n}) ∩ ((g n) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨k ω, rfl, h⟩
    · rintro ⟨n, hn, hgn⟩; rwa [hn]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

/-- Under joint measurability of `P.obj` and `P.cost` and a per-realization positive cost lower
bound $c_{\min}(\omega) > 0$, every measurable policy induces measurable truncated and terminal
utility gains. -/
theorem BOInstance.measurable_utilityGain_of_measurablePolicy {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {P : BOInstance X Ω} (hobj : Measurable (Function.uncurry P.obj))
    (hcost : Measurable (Function.uncurry P.cost)) {c_min : Ω → ℝ} (hc : ∀ ω, 0 < c_min ω)
    (hmin : ∀ ω x, c_min ω ≤ P.cost ω x) {π : Policy X} (hπ : IsMeasurablePolicy π) :
    (∀ N : ℕ, Measurable (fun ω ↦
        datasetUtility (P.trajectory π ω (min N (P.trajStoppingTime π ω))) -
          datasetUtility P.initData)) ∧
      Measurable (fun ω ↦
        datasetUtility (P.trajectory π ω (P.trajStoppingTime π ω)) -
          datasetUtility P.initData) := by
  let _ : MeasurableSpace (Observation X) := observationMeasurableSpace X
  let _ : MeasurableSpace (List (Observation X)) := listMeasurableSpace (Observation X)
  have hutil : ∀ k : ℕ, Measurable (fun ω ↦ datasetUtility (P.trajectory π ω k)) :=
    fun k ↦ measurable_datasetUtility.comp (P.measurable_trajectory hobj hcost hπ k)
  have hstop : Measurable (P.trajStoppingTime π) :=
    P.measurable_trajStoppingTime hobj hcost hc hmin hπ
  refine ⟨fun N ↦ ?_, ?_⟩
  · exact (measurable_nat_indexed hutil (measurable_const.min hstop)).sub measurable_const
  · exact (measurable_nat_indexed hutil hstop).sub measurable_const

end Papers.arxiv_2111_06537
