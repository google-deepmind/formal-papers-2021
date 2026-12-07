module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09622.ActiveModeReduction

import Mathlib.Tactic.Linarith

/-!
# Mixed-Integer Linear Programming Formulation for Target-Value Control

Formalizes the single-step and multi-step temporal MILP target-value optimization models for gas
network regulators: existing-subset combination sets `Θ_a`, single-step feasibility
`IsMILPStepFeasible` and its exact one-hot `CombiTVConstraints` characterization, active-to-open
and active-to-closed MILP reductions, operating-range pressure bounds (`minPin_lb_le_mul`,
`minPin_lb_le`, `le_maxPout_ub`), multi-step horizon feasibility `IsMILPHorizonFeasible`, and
minimization of total target-value changes (`tvChangeCount`, `networkTVChangeCount`,
`actualTVChangeCount`).

## Main declarations

- **Existing combination sets**: `staPushActiveOn`, `staPushOpenOn`, `staPushClosedOn`,
  `staPushAllOn`, and membership/disjointness lemmas.
- **Single-step MILP & operating bounds**: `IsMILPStepFeasible`, `isMILPStepFeasible_iff_combi`,
  `IsMILPStepFeasible.{of_combi, of_checkValveClosed}`, `exists_open_milpStep_of_active`,
  `exists_closed_milpStep_of_active`, `IsMILPStepFeasible.{minPin_lb_le_mul, minPin_lb_le}`,
  `IsMILPStepFeasible.le_maxPout_ub`.
- **Temporal horizon MILP & objective**: `IsMILPHorizonFeasible`, `tvChangeCount`,
  `networkTVChangeCount`, `actualTVChangeCount`, `actualTVChangeCount_le_tvChangeCount`,
  `exists_min_delta_isMILPHorizonFeasible`, `zero_changes_of_const_tv`.

## Source correspondence

Corresponds to Section 5.3 (Equations `(15a)`–`(15e)`, lines 640--719) of `main_arxiv.tex`
(`arXiv:2112.09622v1`).

## Formalization Notes

- Printed equation `(15a)` (line 690) writes `\mathrm{by}` for open mode `\mathrm{op}`, whereas
  Section 5.1 (line 530) excludes bypass mode and lines 650--655 define `Θ_a^{op}`; `v.mOp` in
  `IsMILPStepFeasible` matches `staPushOpenOn`.
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Existing-Target-Value Combination Sets -/

section ExistingCombinations

private def isCompatibleBool (existing : Finset TargetValueType) (c : StaPushCombi) : Bool :=
  decide (c.pushing ∈ existing) &&
    match c.stable with | none => true | some u => decide (u ∈ existing)

@[simp]
private lemma isCompatibleBool_eq_true (existing : Finset TargetValueType) (c : StaPushCombi) :
    isCompatibleBool existing c = true ↔ c.IsCompatible existing := by
  rw [StaPushCombi.isCompatible_iff]
  unfold isCompatibleBool
  cases c.stable <;> simp

/-- Active stable-pushing combinations restricted to `existing` (`Θ_a^{ac}`). -/
def staPushActiveOn (existing : Finset TargetValueType) : Finset StaPushCombi :=
  staPushActive.filter (fun c ↦ decide (c.pushing ∈ existing) &&
    match c.stable with | none => true | some u => decide (u ∈ existing))

/-- Open-mode stable-pushing combinations restricted to `existing` (`Θ_a^{op}`). -/
def staPushOpenOn (existing : Finset TargetValueType) : Finset StaPushCombi :=
  staPushOpen.filter (fun c ↦ decide (c.pushing ∈ existing) &&
    match c.stable with | none => true | some u => decide (u ∈ existing))

/-- Closed-mode stable-pushing combinations restricted to `existing` (`Θ_a^{cl}`). -/
def staPushClosedOn (existing : Finset TargetValueType) : Finset StaPushCombi :=
  staPushClosed.filter (fun c ↦ decide (c.pushing ∈ existing) &&
    match c.stable with | none => true | some u => decide (u ∈ existing))

/-- All stable-pushing combinations restricted to `existing` (`Θ_a`). -/
def staPushAllOn (existing : Finset TargetValueType) : Finset StaPushCombi :=
  staPushActiveOn existing ∪ staPushOpenOn existing ∪ staPushClosedOn existing

/-- Unfolding lemma for `staPushActiveOn`. -/
lemma staPushActiveOn_def (existing : Finset TargetValueType) :
    staPushActiveOn existing = staPushActive.filter (fun c ↦ decide (c.pushing ∈ existing) &&
      match c.stable with | none => true | some u => decide (u ∈ existing)) := by rfl

/-- Unfolding lemma for `staPushOpenOn`. -/
lemma staPushOpenOn_def (existing : Finset TargetValueType) :
    staPushOpenOn existing = staPushOpen.filter (fun c ↦ decide (c.pushing ∈ existing) &&
      match c.stable with | none => true | some u => decide (u ∈ existing)) := by rfl

/-- Unfolding lemma for `staPushClosedOn`. -/
lemma staPushClosedOn_def (existing : Finset TargetValueType) :
    staPushClosedOn existing = staPushClosed.filter (fun c ↦ decide (c.pushing ∈ existing) &&
      match c.stable with | none => true | some u => decide (u ∈ existing)) := by rfl

/-- Unfolding lemma for `staPushAllOn`. -/
lemma staPushAllOn_def (existing : Finset TargetValueType) :
    staPushAllOn existing =
      staPushActiveOn existing ∪ staPushOpenOn existing ∪ staPushClosedOn existing := by rfl

private lemma filter_compat_eq_isCompatible (S : Finset StaPushCombi)
    (existing : Finset TargetValueType) (c : StaPushCombi) :
    c ∈ S.filter (fun d ↦ decide (d.pushing ∈ existing) &&
      match d.stable with | none => true | some u => decide (u ∈ existing)) ↔
      c ∈ S ∧ c.IsCompatible existing := by
  rw [Finset.mem_filter]
  exact and_congr_right fun _ ↦ isCompatibleBool_eq_true existing c

/-- Membership characterization for `staPushActiveOn`. -/
@[simp, grind =] theorem mem_staPushActiveOn_iff (existing : Finset TargetValueType)
    (c : StaPushCombi) :
    c ∈ staPushActiveOn existing ↔ c ∈ staPushActive ∧ c.IsCompatible existing :=
  filter_compat_eq_isCompatible staPushActive existing c

/-- Membership characterization for `staPushOpenOn`. -/
@[simp, grind =] theorem mem_staPushOpenOn_iff (existing : Finset TargetValueType)
    (c : StaPushCombi) :
    c ∈ staPushOpenOn existing ↔ c ∈ staPushOpen ∧ c.IsCompatible existing :=
  filter_compat_eq_isCompatible staPushOpen existing c

/-- Membership characterization for `staPushClosedOn`. -/
@[simp, grind =] theorem mem_staPushClosedOn_iff (existing : Finset TargetValueType)
    (c : StaPushCombi) :
    c ∈ staPushClosedOn existing ↔ c ∈ staPushClosed ∧ c.IsCompatible existing :=
  filter_compat_eq_isCompatible staPushClosed existing c

/-- Membership characterization for `staPushAllOn`. -/
@[simp, grind =] theorem mem_staPushAllOn_iff (existing : Finset TargetValueType)
    (c : StaPushCombi) :
    c ∈ staPushAllOn existing ↔ c ∈ staPushAll ∧ c.IsCompatible existing := by
  simp only [staPushAllOn_def, Finset.mem_union, mem_staPushActiveOn_iff,
    mem_staPushOpenOn_iff, mem_staPushClosedOn_iff, mem_staPushAll_iff]
  tauto

/-- When all six target values exist (`targetValueFinset`), `staPushAllOn` equals `staPushAll`. -/
theorem staPushAllOn_targetValueFinset : staPushAllOn targetValueFinset = staPushAll := by
  ext c
  simp only [mem_staPushAllOn_iff, StaPushCombi.isCompatible_iff, mem_targetValueFinset,
    implies_true, and_self, and_true]

/-- Active and open combinations on `existing` are disjoint. -/
theorem disjoint_staPushActiveOn_staPushOpenOn (existing : Finset TargetValueType) :
    Disjoint (staPushActiveOn existing) (staPushOpenOn existing) :=
  Finset.disjoint_left.mpr fun c hcA hcO ↦
    Finset.disjoint_left.mp disjoint_staPushActive_staPushOpen
      ((mem_staPushActiveOn_iff existing c).mp hcA).1
      ((mem_staPushOpenOn_iff existing c).mp hcO).1

/-- Active and closed combinations on `existing` are disjoint. -/
theorem disjoint_staPushActiveOn_staPushClosedOn (existing : Finset TargetValueType) :
    Disjoint (staPushActiveOn existing) (staPushClosedOn existing) :=
  Finset.disjoint_left.mpr fun c hcA hcC ↦
    Finset.disjoint_left.mp disjoint_staPushActive_staPushClosed
      ((mem_staPushActiveOn_iff existing c).mp hcA).1
      ((mem_staPushClosedOn_iff existing c).mp hcC).1

/-- Open and closed combinations on `existing` are disjoint. -/
theorem disjoint_staPushOpenOn_staPushClosedOn (existing : Finset TargetValueType) :
    Disjoint (staPushOpenOn existing) (staPushClosedOn existing) :=
  Finset.disjoint_left.mpr fun c hcO hcC ↦
    Finset.disjoint_left.mp disjoint_staPushOpen_staPushClosed
      ((mem_staPushOpenOn_iff existing c).mp hcO).1
      ((mem_staPushClosedOn_iff existing c).mp hcC).1

end ExistingCombinations

/-! ### Single-Step MILP Model and Exact Equivalence -/

section SingleStepMILP

/-- Single-step MILP target-value control feasibility for one regulator with existing target values
`existing`, variable box bounds `[lb x, ub x]`, relative tolerance `ε`, basic regulator variables
`v`, real target values `tv`, and binary combination indicators `theta`. -/
def IsMILPStepFeasible (existing : Finset TargetValueType) (lb ub : TargetValueType → ℝ)
    (ε : ℝ) (v : BasicRegulatorPoint) (tv : TargetValueType → ℝ)
    (theta : StaPushCombi → ℝ) : Prop :=
  IsBasicRegulatorFeasible v ∧
    (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
    (∀ y ∈ staPushAllOn existing, Optimization.IsBinary (theta y)) ∧
    (v.mAc = ∑ y ∈ staPushActiveOn existing, theta y ∧
      v.mOp = ∑ y ∈ staPushOpenOn existing, theta y ∧
      v.mCl = ∑ y ∈ staPushClosedOn existing, theta y) ∧
    (∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.stable = some x), theta y) = 1 →
        IsEpsTight ε tv v.state x) ∧
    (∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.pushing = x), theta y) = 1 →
        IsWeaklyViolated tv v.state x) ∧
    (∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter
          (fun y ↦ y.stable ≠ some x ∧ y.pushing.priority < x.priority), theta y) = 1 →
        IsWeaklySatisfied tv v.state x)

/-- Unfolding lemma for `IsMILPStepFeasible`. -/
lemma isMILPStepFeasible_def (existing : Finset TargetValueType) (lb ub : TargetValueType → ℝ)
    (ε : ℝ) (v : BasicRegulatorPoint) (tv : TargetValueType → ℝ) (theta : StaPushCombi → ℝ) :
    IsMILPStepFeasible existing lb ub ε v tv theta = (IsBasicRegulatorFeasible v ∧
      (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
      (∀ y ∈ staPushAllOn existing, Optimization.IsBinary (theta y)) ∧
      (v.mAc = ∑ y ∈ staPushActiveOn existing, theta y ∧
        v.mOp = ∑ y ∈ staPushOpenOn existing, theta y ∧
        v.mCl = ∑ y ∈ staPushClosedOn existing, theta y) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.stable = some x), theta y) = 1 →
          IsEpsTight ε tv v.state x) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.pushing = x), theta y) = 1 →
          IsWeaklyViolated tv v.state x) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter
            (fun y ↦ y.stable ≠ some x ∧ y.pushing.priority < x.priority), theta y) = 1 →
          IsWeaklySatisfied tv v.state x)) := by rfl

/-- Equivalence characterization for `IsMILPStepFeasible`. -/
@[simp, grind =]
lemma isMILPStepFeasible_iff (existing : Finset TargetValueType) (lb ub : TargetValueType → ℝ)
    (ε : ℝ) (v : BasicRegulatorPoint) (tv : TargetValueType → ℝ) (theta : StaPushCombi → ℝ) :
    IsMILPStepFeasible existing lb ub ε v tv theta ↔ IsBasicRegulatorFeasible v ∧
      (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
      (∀ y ∈ staPushAllOn existing, Optimization.IsBinary (theta y)) ∧
      (v.mAc = ∑ y ∈ staPushActiveOn existing, theta y ∧
        v.mOp = ∑ y ∈ staPushOpenOn existing, theta y ∧
        v.mCl = ∑ y ∈ staPushClosedOn existing, theta y) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.stable = some x), theta y) = 1 →
          IsEpsTight ε tv v.state x) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.pushing = x), theta y) = 1 →
          IsWeaklyViolated tv v.state x) ∧
      (∀ x ∈ existing,
        (∑ y ∈ (staPushAllOn existing).filter
            (fun y ↦ y.stable ≠ some x ∧ y.pushing.priority < x.priority), theta y) = 1 →
          IsWeaklySatisfied tv v.state x) := by rfl

private lemma sum_eq_zero_of_binary_zero {S : Finset StaPushCombi} {theta : StaPushCombi → ℝ}
    (hbin : ∀ y ∈ S, Optimization.IsBinary (theta y)) (hsum : ∑ y ∈ S, theta y = 0)
    {y : StaPushCombi} (hy : y ∈ S) : theta y = 0 := by
  have hle := Finset.single_le_sum (fun z hz ↦ (hbin z hz).nonneg) hy
  linarith [(hbin y hy).nonneg]

private lemma exists_unique_one_of_sum_binary_eq_one {S : Finset StaPushCombi}
    {theta : StaPushCombi → ℝ} (hbin : ∀ y ∈ S, Optimization.IsBinary (theta y))
    (hsum : ∑ y ∈ S, theta y = 1) :
    ∃ c ∈ S, theta c = 1 ∧ ∀ y ∈ S, y ≠ c → theta y = 0 := by
  have hex : ∃ c ∈ S, theta c = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ y ∈ S, theta y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ (hbin y hy).eq_zero_of_ne_one (hnone y hy)
    linarith
  obtain ⟨c, hcS, hc1⟩ := hex
  refine ⟨c, hcS, hc1, fun y hy hne ↦ ?_⟩
  have hle : theta c + theta y ≤ ∑ z ∈ S, theta z := by
    have hadd := Finset.add_sum_erase S theta hcS
    have hy' : y ∈ S.erase c := Finset.mem_erase.mpr ⟨hne, hy⟩
    have hle' := Finset.single_le_sum
      (fun z hz ↦ (hbin z (Finset.mem_of_mem_erase hz)).nonneg) hy'
    linarith
  linarith [(hbin y hy).nonneg]

private lemma sum_filter_eq_one_iff_of_indicator {S : Finset StaPushCombi}
    {theta : StaPushCombi → ℝ} {c : StaPushCombi} (hc : c ∈ S)
    (hind : ∀ y ∈ S, theta y = if y = c then 1 else 0) (P : StaPushCombi → Prop) [DecidablePred P] :
    (∑ y ∈ S.filter P, theta y) = 1 ↔ P c := by
  have hsum : ∑ y ∈ S.filter P, theta y = if P c then 1 else 0 := by
    rw [Finset.sum_congr rfl fun y hy ↦ hind y (Finset.mem_of_mem_filter y hy), Finset.sum_filter]
    have hsub :
        (∑ y ∈ S, if P y then (if y = c then (1 : ℝ) else 0) else 0) =
          ∑ y ∈ S, if y = c then (if P y then (1 : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
    rw [hsub, Finset.sum_ite_eq' S c fun y ↦ if P y then (1 : ℝ) else 0,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  rw [hsum]
  split_ifs with hPc <;> simp [hPc]

private lemma sum_staPushAllOn_eq_sums (existing : Finset TargetValueType)
    (theta : StaPushCombi → ℝ) :
    ∑ y ∈ staPushAllOn existing, theta y =
      (∑ y ∈ staPushActiveOn existing, theta y) +
      (∑ y ∈ staPushOpenOn existing, theta y) +
      (∑ y ∈ staPushClosedOn existing, theta y) := by
  rw [staPushAllOn_def]
  have hdisjAC : Disjoint (staPushActiveOn existing ∪ staPushOpenOn existing)
      (staPushClosedOn existing) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_staPushActiveOn_staPushClosedOn existing,
        disjoint_staPushOpenOn_staPushClosedOn existing⟩
  rw [Finset.sum_union hdisjAC, Finset.sum_union (disjoint_staPushActiveOn_staPushOpenOn existing)]

private lemma indicator_of_mode_sum {existing : Finset TargetValueType}
    {theta : StaPushCombi → ℝ} {S₁ S₂ S₃ : Finset StaPushCombi}
    (hpart : ∀ y ∈ staPushAllOn existing, y ∈ S₁ ∨ y ∈ S₂ ∨ y ∈ S₃)
    (hS₁ : S₁ ⊆ staPushAllOn existing) (hS₂ : S₂ ⊆ staPushAllOn existing)
    (hS₃ : S₃ ⊆ staPushAllOn existing)
    (hbin : ∀ y ∈ staPushAllOn existing, Optimization.IsBinary (theta y))
    (hsum₁ : ∑ y ∈ S₁, theta y = 1) (hsum₂ : ∑ y ∈ S₂, theta y = 0)
    (hsum₃ : ∑ y ∈ S₃, theta y = 0) :
    ∃ c ∈ S₁, c ∈ staPushAllOn existing ∧
      ∀ y ∈ staPushAllOn existing, theta y = if y = c then 1 else 0 := by
  obtain ⟨c, hc₁, hc1, hc0⟩ :=
    exists_unique_one_of_sum_binary_eq_one (fun y hy ↦ hbin y (hS₁ hy)) hsum₁
  refine ⟨c, hc₁, hS₁ hc₁, fun y hy ↦ ?_⟩
  split_ifs with hyc
  · exact hyc ▸ hc1
  · rcases hpart y hy with hy₁ | hy₂ | hy₃
    · exact hc0 y hy₁ hyc
    · exact sum_eq_zero_of_binary_zero (fun z hz ↦ hbin z (hS₂ hz)) hsum₂ hy₂
    · exact sum_eq_zero_of_binary_zero (fun z hz ↦ hbin z (hS₃ hz)) hsum₃ hy₃

private lemma combiTVConstraints_of_step_sums {existing : Finset TargetValueType}
    {ε : ℝ} {tv : TargetValueType → ℝ} {s : OperationPoint} {theta : StaPushCombi → ℝ}
    {c : StaPushCombi} (hcAll : c ∈ staPushAllOn existing)
    (hind : ∀ y ∈ staPushAllOn existing, theta y = if y = c then 1 else 0)
    (hSt : ∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.stable = some x), theta y) = 1 →
        IsEpsTight ε tv s x)
    (hVi : ∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter (fun y ↦ y.pushing = x), theta y) = 1 →
        IsWeaklyViolated tv s x)
    (hSa : ∀ x ∈ existing,
      (∑ y ∈ (staPushAllOn existing).filter
          (fun y ↦ y.stable ≠ some x ∧ y.pushing.priority < x.priority), theta y) = 1 →
        IsWeaklySatisfied tv s x) :
    CombiTVConstraints existing c ε tv s := by
  classical
  rw [combiTVConstraints_iff]
  refine ⟨fun u huSt huEx ↦ hSt u huEx
      ((sum_filter_eq_one_iff_of_indicator hcAll hind _).mpr huSt),
    fun hpEx ↦ hVi c.pushing hpEx ((sum_filter_eq_one_iff_of_indicator hcAll hind _).mpr rfl),
    fun x hxEx hne hgt ↦ hSa x hxEx
      ((sum_filter_eq_one_iff_of_indicator hcAll hind _).mpr ⟨hne, hgt⟩)⟩

/-- Exact equivalence between single-step MILP feasibility and discrete mode plus unique
`StaPushCombi` selection semantics (`CombiTVConstraints`). -/
theorem isMILPStepFeasible_iff_combi (existing : Finset TargetValueType)
    (lb ub : TargetValueType → ℝ) (ε : ℝ) (v : BasicRegulatorPoint)
    (tv : TargetValueType → ℝ) (theta : StaPushCombi → ℝ) :
    IsMILPStepFeasible existing lb ub ε v tv theta ↔
      IsBasicRegulatorFeasible v ∧
        (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
        (∀ y ∈ staPushAllOn existing, Optimization.IsBinary (theta y)) ∧
        ((v.mCv = 1 ∧ ∀ y ∈ staPushAllOn existing, theta y = 0) ∨
          (v.mCv = 0 ∧ ∃ c ∈ staPushAllOn existing,
            (∀ y ∈ staPushAllOn existing, theta y = if y = c then 1 else 0) ∧
            ((v.mAc = 1 ∧ c ∈ staPushActive) ∨
              (v.mOp = 1 ∧ c ∈ staPushOpen) ∨
              (v.mCl = 1 ∧ c ∈ staPushClosed)) ∧
            CombiTVConstraints existing c ε tv v.state)) := by
  classical
  have hSubA : staPushActiveOn existing ⊆ staPushAllOn existing := fun y hy ↦
    staPushAllOn_def existing ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hSubO : staPushOpenOn existing ⊆ staPushAllOn existing := fun y hy ↦
    staPushAllOn_def existing ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have hSubC : staPushClosedOn existing ⊆ staPushAllOn existing := fun y hy ↦
    staPushAllOn_def existing ▸ Finset.mem_union_right _ hy
  have hPartAll : ∀ y ∈ staPushAllOn existing,
      y ∈ staPushActiveOn existing ∨ y ∈ staPushOpenOn existing ∨ y ∈ staPushClosedOn existing :=
    fun y hy ↦ by
      rw [staPushAllOn_def] at hy
      rcases Finset.mem_union.mp hy with hyAO | hyC
      · rcases Finset.mem_union.mp hyAO with hyA | hyO
        exacts [Or.inl hyA, Or.inr (Or.inl hyO)]
      · exact Or.inr (Or.inr hyC)
  constructor
  · rintro ⟨hv, hbox, hbin, ⟨hmAc, hmOp, hmCl⟩, hSt, hVi, hSa⟩
    refine ⟨hv, hbox, hbin, ?_⟩
    have hsumTot : ∑ y ∈ staPushAllOn existing, theta y = v.mAc + v.mOp + v.mCl := by
      rw [sum_staPushAllOn_eq_sums, ← hmAc, ← hmOp, ← hmCl]
    rcases hv.eq_one_cases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨c, hcA, hcAll, hind⟩ := indicator_of_mode_sum hPartAll hSubA hSubO hSubC hbin
        (by linarith) (by linarith) (by linarith)
      exact Or.inr ⟨h4, c, hcAll, hind,
        Or.inl ⟨h1, ((mem_staPushActiveOn_iff existing c).mp hcA).1⟩,
        combiTVConstraints_of_step_sums hcAll hind hSt hVi hSa⟩
    · obtain ⟨c, hcO, hcAll, hind⟩ := indicator_of_mode_sum
        (fun y hy ↦ by rcases hPartAll y hy with h | h | h <;> tauto)
        hSubO hSubA hSubC hbin (by linarith) (by linarith) (by linarith)
      exact Or.inr ⟨h4, c, hcAll, hind,
        Or.inr (Or.inl ⟨h2, ((mem_staPushOpenOn_iff existing c).mp hcO).1⟩),
        combiTVConstraints_of_step_sums hcAll hind hSt hVi hSa⟩
    · obtain ⟨c, hcC, hcAll, hind⟩ := indicator_of_mode_sum
        (fun y hy ↦ by rcases hPartAll y hy with h | h | h <;> tauto)
        hSubC hSubA hSubO hbin (by linarith) (by linarith) (by linarith)
      exact Or.inr ⟨h4, c, hcAll, hind,
        Or.inr (Or.inr ⟨h3, ((mem_staPushClosedOn_iff existing c).mp hcC).1⟩),
        combiTVConstraints_of_step_sums hcAll hind hSt hVi hSa⟩
    · exact Or.inl ⟨h4, fun y hy ↦ sum_eq_zero_of_binary_zero hbin (by linarith) hy⟩
  · rintro ⟨hv, hbox, hbin, hcase⟩
    rw [isMILPStepFeasible_iff]
    refine ⟨hv, hbox, hbin, ?_⟩
    rcases hcase with ⟨hmCv, hzero⟩ | ⟨hmCv, c, hcAll, hind, hmode, hcon⟩
    · rcases hv.eq_one_cases with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ |
        ⟨_, _, _, h4⟩ | ⟨h1, h2, h3, _⟩ <;> try linarith
      have hz : ∀ (S : Finset StaPushCombi), S ⊆ staPushAllOn existing →
          ∑ y ∈ S, theta y = 0 := fun S hS ↦ Finset.sum_eq_zero fun y hy ↦ hzero y (hS hy)
      refine ⟨⟨by rw [h1]; exact (hz _ hSubA).symm, by rw [h2]; exact (hz _ hSubO).symm,
          by rw [h3]; exact (hz _ hSubC).symm⟩, ?_, ?_, ?_⟩ <;>
        intro x _ hsum <;> rw [hz _ (Finset.filter_subset _ _)] at hsum <;> linarith
    · have hcComp : c.IsCompatible existing := ((mem_staPushAllOn_iff existing c).mp hcAll).2
      have hmodeSums : v.mAc = ∑ y ∈ staPushActiveOn existing, theta y ∧
          v.mOp = ∑ y ∈ staPushOpenOn existing, theta y ∧
          v.mCl = ∑ y ∈ staPushClosedOn existing, theta y := by
        have hsumOn : ∀ (S : Finset StaPushCombi), S ⊆ staPushAllOn existing →
            ∑ y ∈ S, theta y = if c ∈ S then 1 else 0 := fun S hS ↦ by
          rw [Finset.sum_congr rfl fun y hy ↦ hind y (hS hy)]
          exact Finset.sum_ite_eq' S c (fun _ ↦ (1 : ℝ))
        rw [hsumOn _ hSubA, hsumOn _ hSubO, hsumOn _ hSubC]
        rcases hv.eq_one_cases with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨_, _, _, h4⟩
        · rcases hmode with ⟨_, hcA⟩ | ⟨hOp, _⟩ | ⟨hCl, _⟩ <;> try linarith
          have hcAO : c ∉ staPushOpenOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushActive_staPushOpen hcA
              ((mem_staPushOpenOn_iff existing c).mp h).1
          have hcAC : c ∉ staPushClosedOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushActive_staPushClosed hcA
              ((mem_staPushClosedOn_iff existing c).mp h).1
          simp [h1, h2, h3, (mem_staPushActiveOn_iff existing c).mpr ⟨hcA, hcComp⟩, hcAO, hcAC]
        · rcases hmode with ⟨hAc, _⟩ | ⟨_, hcO⟩ | ⟨hCl, _⟩ <;> try linarith
          have hcOA : c ∉ staPushActiveOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushActive_staPushOpen
              ((mem_staPushActiveOn_iff existing c).mp h).1 hcO
          have hcOC : c ∉ staPushClosedOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushOpen_staPushClosed hcO
              ((mem_staPushClosedOn_iff existing c).mp h).1
          simp [h1, h2, h3, hcOA, (mem_staPushOpenOn_iff existing c).mpr ⟨hcO, hcComp⟩, hcOC]
        · rcases hmode with ⟨hAc, _⟩ | ⟨hOp, _⟩ | ⟨_, hcC⟩ <;> try linarith
          have hcCA : c ∉ staPushActiveOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushActive_staPushClosed
              ((mem_staPushActiveOn_iff existing c).mp h).1 hcC
          have hcCO : c ∉ staPushOpenOn existing := fun h ↦
            Finset.disjoint_left.mp disjoint_staPushOpen_staPushClosed
              ((mem_staPushOpenOn_iff existing c).mp h).1 hcC
          simp [h1, h2, h3, hcCA, hcCO, (mem_staPushClosedOn_iff existing c).mpr ⟨hcC, hcComp⟩]
        · linarith
      rw [combiTVConstraints_iff] at hcon
      refine ⟨hmodeSums, ?_, ?_, ?_⟩
      · intro x hxEx hsum
        exact hcon.1 x ((sum_filter_eq_one_iff_of_indicator hcAll hind _).mp hsum) hxEx
      · intro x hxEx hsum
        have hcEq : c.pushing = x := (sum_filter_eq_one_iff_of_indicator hcAll hind _).mp hsum
        exact hcEq ▸ hcon.2.1 (hcEq.symm ▸ hxEx)
      · intro x hxEx hsum
        obtain ⟨hNe, hPrio⟩ := (sum_filter_eq_one_iff_of_indicator hcAll hind _).mp hsum
        exact hcon.2.2 x hxEx hNe hPrio

/-- Constructive MILP step feasibility from a non-check-valve-closed basic-feasible variable
`v`, matching combination `c`, box-feasible `tv`, and `CombiTVConstraints`. -/
theorem IsMILPStepFeasible.of_combi {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {c : StaPushCombi}
    (hv : IsBasicRegulatorFeasible v) (hmCv : v.mCv = 0)
    (hbox : ∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x))
    (hcComp : c.IsCompatible existing)
    (hmode : (v.mAc = 1 ∧ c ∈ staPushActive) ∨
      (v.mOp = 1 ∧ c ∈ staPushOpen) ∨ (v.mCl = 1 ∧ c ∈ staPushClosed))
    (hcon : CombiTVConstraints existing c ε tv v.state) :
    IsMILPStepFeasible existing lb ub ε v tv (fun y ↦ if y = c then 1 else 0) := by
  classical
  have hcAll : c ∈ staPushAllOn existing := by
    rw [mem_staPushAllOn_iff, mem_staPushAll_iff]
    refine ⟨?_, hcComp⟩
    rcases hmode with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  exact (isMILPStepFeasible_iff_combi existing lb ub ε v tv _).mpr
    ⟨hv, hbox, fun y _ ↦ Optimization.isBinary_ite (y = c),
      Or.inr ⟨hmCv, c, hcAll, fun _ _ ↦ rfl, hmode, hcon⟩⟩

/-- Constructive MILP step feasibility in check-valve-closed mode (`v.mCv = 1`) with `theta ≡ 0`. -/
theorem IsMILPStepFeasible.of_checkValveClosed {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ}
    (hv : IsBasicRegulatorFeasible v) (hmCv : v.mCv = 1)
    (hbox : ∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) :
    IsMILPStepFeasible existing lb ub ε v tv (fun _ ↦ 0) :=
  (isMILPStepFeasible_iff_combi existing lb ub ε v tv _).mpr
    ⟨hv, hbox, fun _ _ ↦ Optimization.isBinary_zero, Or.inl ⟨hmCv, fun _ _ ↦ rfl⟩⟩

private lemma active_combi_of_mAc_eq_one {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub ε v tv theta) (hmAc : v.mAc = 1) :
    IsBasicRegulatorFeasible v ∧ (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
      ∃ c₁ ∈ staPushActive, c₁.IsCompatible existing ∧
        CombiTVConstraints existing c₁ ε tv v.state := by
  obtain ⟨hv, hbox, _, hcase⟩ := (isMILPStepFeasible_iff_combi _ _ _ _ _ _ _).mp hfeas
  rcases hcase with ⟨hmCv, _⟩ | ⟨_, c₁, hc₁All, _, hmode, hcon⟩
  · rcases hv.eq_one_cases with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ |
      ⟨_, _, _, h4⟩ | ⟨h1, _, _, _⟩ <;> linarith
  · have hc₁A : c₁ ∈ staPushActive := by
      rcases hmode with ⟨_, hA⟩ | ⟨hOp, _⟩ | ⟨hCl, _⟩
      · exact hA
      all_goals
        rcases hv.eq_one_cases with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;> linarith
    exact ⟨hv, hbox, c₁, hc₁A, ((mem_staPushAllOn_iff existing c₁).mp hc₁All).2, hcon⟩

/-- Open-mode MILP reduction at `ε = 0`: any active-mode step solution with `p_ℓ = p_r` yields an
open-mode step solution with the same state and target values. -/
theorem exists_open_milpStep_of_active {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub 0 v tv theta)
    (hmAc : v.mAc = 1) (hpEq : v.state.pLeft = v.state.pRight) :
    ∃ (v' : BasicRegulatorPoint) (theta' : StaPushCombi → ℝ),
      v'.mOp = 1 ∧ v'.state = v.state ∧ IsMILPStepFeasible existing lb ub 0 v' tv theta' := by
  obtain ⟨hv, hbox, c₁, hc₁A, hc₁Comp, hcon⟩ := active_combi_of_mAc_eq_one hfeas hmAc
  obtain ⟨c₂, hc₂O, _, _, hc₂Comp, _, hc₂Con, _⟩ :=
    exists_open_closed_combi_of_active hc₁A hc₁Comp hcon
  have hv' : IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode .open v.state) :=
    IsBasicRegulatorFeasible.of_mode (m := .open) hv.isPhysical
      (fun h ↦ by cases h) (fun _ ↦ hpEq) (fun h ↦ by cases h) (fun h ↦ by cases h)
  classical
  refine ⟨BasicRegulatorPoint.ofMode .open v.state, fun y ↦ if y = c₂ then 1 else 0,
    by simp, rfl, IsMILPStepFeasible.of_combi hv' (by simp) hbox hc₂Comp
      (Or.inr (Or.inl ⟨by simp, hc₂O⟩)) hc₂Con⟩

/-- Closed-mode MILP reduction at `ε = 0`: any active-mode step solution with `q = 0` yields a
closed-mode step solution with the same state and target values. -/
theorem exists_closed_milpStep_of_active {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub 0 v tv theta)
    (hmAc : v.mAc = 1) (hqZero : v.state.flow = 0) :
    ∃ (v' : BasicRegulatorPoint) (theta' : StaPushCombi → ℝ),
      v'.mCl = 1 ∧ v'.state = v.state ∧ IsMILPStepFeasible existing lb ub 0 v' tv theta' := by
  obtain ⟨hv, hbox, c₁, hc₁A, hc₁Comp, hcon⟩ := active_combi_of_mAc_eq_one hfeas hmAc
  obtain ⟨_, _, c₃, hc₃C, _, hc₃Comp, _, hc₃Con, _⟩ :=
    exists_open_closed_combi_of_active hc₁A hc₁Comp hcon
  have hv' : IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode .closed v.state) :=
    IsBasicRegulatorFeasible.of_mode (m := .closed) hv.isPhysical
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun _ ↦ hqZero) (fun h ↦ by cases h)
  classical
  refine ⟨BasicRegulatorPoint.ofMode .closed v.state, fun y ↦ if y = c₃ then 1 else 0,
    by simp, rfl, IsMILPStepFeasible.of_combi hv' (by simp) hbox hc₃Comp
      (Or.inr (Or.inr ⟨by simp, hc₃C⟩)) hc₃Con⟩

private lemma pushing_priority_lt_four_of_active_or_open {c : StaPushCombi}
    (h : c ∈ staPushActive ∨ c ∈ staPushOpen) : c.pushing.priority < 4 := by
  rcases h with hA | hO
  · obtain ⟨u, _, hlt, _⟩ := (mem_staPushActive_iff c).mp hA
    exact lt_of_lt_of_le hlt u.priority_le_four
  · have hDir := ((mem_staPushOpen_iff c).mp hO).2
    cases hp : c.pushing <;> simp_all

private lemma active_or_open_combi_of_mAc_or_mOp {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub ε v tv theta) (hAO : v.mAc = 1 ∨ v.mOp = 1) :
    IsBasicRegulatorFeasible v ∧ (∀ x ∈ existing, tv x ∈ Set.Icc (lb x) (ub x)) ∧
      ∃ c : StaPushCombi, (c ∈ staPushActive ∨ c ∈ staPushOpen) ∧
        CombiTVConstraints existing c ε tv v.state := by
  obtain ⟨hv, hbox, _, hcase⟩ := (isMILPStepFeasible_iff_combi _ _ _ _ _ _ _).mp hfeas
  rcases hcase with ⟨hmCv, _⟩ | ⟨_, c, _, _, hmode, hcon⟩
  · rcases hv.eq_one_cases with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ |
      ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;> first | linarith | (rcases hAO with h | h <;> linarith)
  · refine ⟨hv, hbox, c, ?_, hcon⟩
    rcases hmode with ⟨_, hA⟩ | ⟨_, hO⟩ | ⟨hCl, _⟩
    · exact Or.inl hA
    · exact Or.inr hO
    · rcases hv.eq_one_cases with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
        ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
        first | linarith | (rcases hAO with h | h <;> linarith)

/-- General operating-range lower bound on `p_ℓ` in active or open mode under box lower bound
`lb .minPin` and tolerance `0 ≤ ε`: `lb .minPin ≤ (1 + ε) * v.state.pLeft`. -/
theorem IsMILPStepFeasible.minPin_lb_le_mul {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub ε v tv theta)
    (hε : 0 ≤ ε) (hmem : .minPin ∈ existing) (hAO : v.mAc = 1 ∨ v.mOp = 1) :
    lb .minPin ≤ (1 + ε) * v.state.pLeft := by
  obtain ⟨hv, hbox, c, hcAO, hcon⟩ := active_or_open_combi_of_mAc_or_mOp hfeas hAO
  have hlb : lb .minPin ≤ tv .minPin := (hbox .minPin hmem).1
  have hpL : 0 ≤ v.state.pLeft := ((OperationPoint.isPhysical_iff _).mp hv.isPhysical).1
  rw [combiTVConstraints_iff] at hcon
  by_cases hSt : c.stable = some .minPin
  · have hTight := (isEpsTight_iff _ _ _ _).mp (hcon.1 .minPin hSt hmem)
    simp only [OperationPoint.eval_minPin] at hTight
    linarith
  · have hSat := hcon.2.2 .minPin hmem hSt (pushing_priority_lt_four_of_active_or_open hcAO)
    rw [isWeaklySatisfied_iff, TargetValueType.isLowerBound_minPin, OperationPoint.eval_minPin]
      at hSat
    simp only [↓reduceIte] at hSat
    nlinarith

/-- Zero-tolerance operating-range lower bound on `p_ℓ` in active or open mode:
if `.minPin ∈ existing`, `ε = 0`, and `v.mAc = 1 ∨ v.mOp = 1`, then `lb .minPin ≤ v.state.pLeft`. -/
theorem IsMILPStepFeasible.minPin_lb_le {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub 0 v tv theta)
    (hmem : .minPin ∈ existing) (hAO : v.mAc = 1 ∨ v.mOp = 1) :
    lb .minPin ≤ v.state.pLeft := by
  simpa using hfeas.minPin_lb_le_mul le_rfl hmem hAO

/-- Zero-tolerance operating-range upper bound on `p_r` in active or open mode: if
`.maxPout ∈ existing`, `ε = 0`, and `v.mAc = 1 ∨ v.mOp = 1`, then `v.state.pRight ≤ ub .maxPout`. -/
theorem IsMILPStepFeasible.le_maxPout_ub {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {v : BasicRegulatorPoint}
    {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible existing lb ub 0 v tv theta)
    (hmem : .maxPout ∈ existing) (hAO : v.mAc = 1 ∨ v.mOp = 1) :
    v.state.pRight ≤ ub .maxPout := by
  obtain ⟨_, hbox, c, hcAO, hcon⟩ := active_or_open_combi_of_mAc_or_mOp hfeas hAO
  have hub : tv .maxPout ≤ ub .maxPout := (hbox .maxPout hmem).2
  rw [combiTVConstraints_iff] at hcon
  by_cases hSt : c.stable = some .maxPout
  · have hEq := (isEpsTight_zero_iff_eq _ _ _).mp (hcon.1 .maxPout hSt hmem)
    simp only [OperationPoint.eval_maxPout] at hEq
    linarith
  · have hSat := hcon.2.2 .maxPout hmem hSt (pushing_priority_lt_four_of_active_or_open hcAO)
    rw [isWeaklySatisfied_iff, TargetValueType.isLowerBound_maxPout, OperationPoint.eval_maxPout]
      at hSat
    simp only [Bool.false_eq_true, ↓reduceIte] at hSat
    linarith

end SingleStepMILP

/-! ### Multi-Step Temporal Horizon MILP and Optimal Change Count -/

section HorizonMILP

/-- Multi-step temporal MILP target-value control feasibility over time steps `t ∈ {0, ..., k}`,
enforcing single-step feasibility at every `t ≤ k` and the target-value change indicator
constraints `δ_{x,t} ∈ {0, 1}` with `δ_{x,t} = 0 → τ_{x,t} = τ_{x,t-1}` for `1 ≤ t ≤ k`. -/
def IsMILPHorizonFeasible (k : ℕ) (existing : Finset TargetValueType)
    (lb ub : TargetValueType → ℝ) (ε : ℝ) (v : ℕ → BasicRegulatorPoint)
    (tv : ℕ → TargetValueType → ℝ) (theta : ℕ → StaPushCombi → ℝ)
    (delta : ℕ → TargetValueType → ℝ) : Prop :=
  (∀ t ≤ k, IsMILPStepFeasible existing lb ub ε (v t) (tv t) (theta t)) ∧
    (∀ t, 1 ≤ t → t ≤ k → ∀ x ∈ existing,
      Optimization.IsBinary (delta t x) ∧ (delta t x = 0 → tv t x = tv (t - 1) x))

/-- Unfolding lemma for `IsMILPHorizonFeasible`. -/
lemma isMILPHorizonFeasible_def (k : ℕ) (existing : Finset TargetValueType)
    (lb ub : TargetValueType → ℝ) (ε : ℝ) (v : ℕ → BasicRegulatorPoint)
    (tv : ℕ → TargetValueType → ℝ) (theta : ℕ → StaPushCombi → ℝ)
    (delta : ℕ → TargetValueType → ℝ) :
    IsMILPHorizonFeasible k existing lb ub ε v tv theta delta =
      ((∀ t ≤ k, IsMILPStepFeasible existing lb ub ε (v t) (tv t) (theta t)) ∧
        (∀ t, 1 ≤ t → t ≤ k → ∀ x ∈ existing,
          Optimization.IsBinary (delta t x) ∧ (delta t x = 0 → tv t x = tv (t - 1) x))) := by rfl

/-- Equivalence characterization for `IsMILPHorizonFeasible`. -/
@[simp, grind =]
lemma isMILPHorizonFeasible_iff (k : ℕ) (existing : Finset TargetValueType)
    (lb ub : TargetValueType → ℝ) (ε : ℝ) (v : ℕ → BasicRegulatorPoint)
    (tv : ℕ → TargetValueType → ℝ) (theta : ℕ → StaPushCombi → ℝ)
    (delta : ℕ → TargetValueType → ℝ) :
    IsMILPHorizonFeasible k existing lb ub ε v tv theta delta ↔
      (∀ t ≤ k, IsMILPStepFeasible existing lb ub ε (v t) (tv t) (theta t)) ∧
        (∀ t, 1 ≤ t → t ≤ k → ∀ x ∈ existing,
          Optimization.IsBinary (delta t x) ∧ (delta t x = 0 → tv t x = tv (t - 1) x)) := Iff.rfl

/-- MILP objective contribution `∑_{t=1}^k ∑_{x ∈ existing} δ_{x,t}` counting target value
changes for a single regulator over horizon `{0, ..., k}`. -/
def tvChangeCount (k : ℕ) (existing : Finset TargetValueType)
    (delta : ℕ → TargetValueType → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, ∑ x ∈ existing, delta t x

/-- Unfolding lemma for `tvChangeCount`. -/
lemma tvChangeCount_def (k : ℕ) (existing : Finset TargetValueType)
    (delta : ℕ → TargetValueType → ℝ) :
    tvChangeCount k existing delta = ∑ t ∈ Finset.Icc 1 k, ∑ x ∈ existing, delta t x := by rfl

/-- Network-wide MILP objective `∑_{a ∈ R} ∑_{t=1}^k ∑_{x ∈ existing a} δ_{x,a,t}` over all
regulators `R`. -/
def networkTVChangeCount {R : Type*} [Fintype R] (k : ℕ)
    (existing : R → Finset TargetValueType) (delta : R → ℕ → TargetValueType → ℝ) : ℝ :=
  ∑ a : R, tvChangeCount k (existing a) (delta a)

/-- Unfolding lemma for `networkTVChangeCount`. -/
lemma networkTVChangeCount_def {R : Type*} [Fintype R] (k : ℕ)
    (existing : R → Finset TargetValueType) (delta : R → ℕ → TargetValueType → ℝ) :
    networkTVChangeCount k existing delta =
      ∑ a : R, tvChangeCount k (existing a) (delta a) := by rfl

/-- Exact natural-number count of actual discrete target-value transitions `tv t x ≠ tv (t - 1) x`
for `1 ≤ t ≤ k` and `x ∈ existing`. -/
noncomputable def actualTVChangeCount (k : ℕ) (existing : Finset TargetValueType)
    (tv : ℕ → TargetValueType → ℝ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.Icc 1 k, ∑ x ∈ existing, if tv t x = tv (t - 1) x then 0 else 1

/-- Summation formula for `actualTVChangeCount` under any `Decidable` equality instance. -/
lemma actualTVChangeCount_eq_sum (k : ℕ) (existing : Finset TargetValueType)
    (tv : ℕ → TargetValueType → ℝ) [∀ t x, Decidable (tv t x = tv (t - 1) x)] :
    actualTVChangeCount k existing tv =
      ∑ t ∈ Finset.Icc 1 k, ∑ x ∈ existing, if tv t x = tv (t - 1) x then 0 else 1 := by
  rw [actualTVChangeCount]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : tv t x = tv (t - 1) x <;> simp [h]

/-- Lower bound: for any feasible temporal MILP solution, `actualTVChangeCount k existing tv` is
bounded above by the MILP objective `tvChangeCount k existing delta`. -/
theorem actualTVChangeCount_le_tvChangeCount {k : ℕ} {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : ℕ → BasicRegulatorPoint}
    {tv : ℕ → TargetValueType → ℝ} {theta : ℕ → StaPushCombi → ℝ}
    {delta : ℕ → TargetValueType → ℝ}
    (hfeas : IsMILPHorizonFeasible k existing lb ub ε v tv theta delta) :
    (actualTVChangeCount k existing tv : ℝ) ≤ tvChangeCount k existing delta := by
  classical
  rw [actualTVChangeCount, tvChangeCount_def]
  push_cast
  refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun x hx ↦ ?_
  have ht' := Finset.mem_Icc.mp ht
  obtain ⟨hbin, himp⟩ := hfeas.2 t ht'.1 ht'.2 x hx
  split_ifs with heq
  · exact hbin.nonneg
  · rcases hbin with h0 | h1
    · exact absurd (himp h0) heq
    · simp [h1]

/-- Optimality of the exact change indicator: any step-feasible sequence `(v, tv, theta)` admits
binary indicators `delta` achieving `tvChangeCount k existing delta = actualTVChangeCount`. -/
theorem exists_min_delta_isMILPHorizonFeasible {k : ℕ} {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : ℕ → BasicRegulatorPoint}
    {tv : ℕ → TargetValueType → ℝ} {theta : ℕ → StaPushCombi → ℝ}
    (hstep : ∀ t ≤ k, IsMILPStepFeasible existing lb ub ε (v t) (tv t) (theta t)) :
    ∃ delta : ℕ → TargetValueType → ℝ,
      IsMILPHorizonFeasible k existing lb ub ε v tv theta delta ∧
        tvChangeCount k existing delta = (actualTVChangeCount k existing tv : ℝ) := by
  classical
  let delta : ℕ → TargetValueType → ℝ := fun t x ↦ if tv t x = tv (t - 1) x then 0 else 1
  have hbin : ∀ t x, Optimization.IsBinary (delta t x) := fun t x ↦ by
    dsimp [delta]; split_ifs <;> simp [Optimization.isBinary_iff]
  refine ⟨delta, ⟨hstep, fun t _ _ x _ ↦ ⟨hbin t x, fun h0 ↦ ?_⟩⟩, ?_⟩
  · dsimp [delta] at h0
    split_ifs at h0 with heq
    · exact heq
    · norm_num at h0
  · rw [tvChangeCount_def, actualTVChangeCount]
    push_cast
    rfl

/-- A time-invariant target value schedule requires zero target value changes. -/
theorem zero_changes_of_const_tv {k : ℕ} {existing : Finset TargetValueType}
    {lb ub : TargetValueType → ℝ} {ε : ℝ} {v : ℕ → BasicRegulatorPoint}
    {tv₀ : TargetValueType → ℝ} {theta : ℕ → StaPushCombi → ℝ}
    (hstep : ∀ t ≤ k, IsMILPStepFeasible existing lb ub ε (v t) tv₀ (theta t)) :
    IsMILPHorizonFeasible k existing lb ub ε v (fun _ ↦ tv₀) theta (fun _ _ ↦ 0) ∧
      tvChangeCount k existing (fun _ _ ↦ 0) = 0 :=
  ⟨⟨hstep, fun _ _ _ _ _ ↦ ⟨Optimization.isBinary_zero, fun _ ↦ rfl⟩⟩,
    by simp [tvChangeCount_def]⟩

end HorizonMILP

end Papers.arxiv_2112_09622

end
