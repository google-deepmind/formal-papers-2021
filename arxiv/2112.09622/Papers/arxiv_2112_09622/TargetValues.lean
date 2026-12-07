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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Gas Network Regulator Target Values, Priorities, and Pushing Logic

Formalizes the target-value control model for gas network regulators: target value types,
priorities, control directions, regulator modes, operation point map, extended-real and weak MILP
satisfaction/violation predicates, canonical open/closed forcing, infinite minimal-flow equivalence,
target-value controllability, and pushing target value existence and direction uniqueness.

## Main declarations

- **Types, priorities, directions, modes**: `ControlDirection`, `ControlDirection.opposite`,
  `RegulatorMode`, `RegulatorMode.{indicator, isBinary_indicator, indicator_sum_eq_one}`,
  `TargetValueType`, `targetValueFinset`, `card_targetValueType`,
  `TargetValueType.{priority, direction, isLowerBound, isUpperBound}`,
  `TargetValueType.direction_eq_of_priority_eq`, `HasControllableTargetValues`.
- **Operation points & bounds**: `OperationPoint`,
  `OperationPoint.{IsPhysical, IsCheckValveClosed, IsNotCheckValveClosed, eval}`,
  `IsTVSatisfied`, `IsTVViolated`, `IsTVTight`, `IsWeaklySatisfied`, `IsWeaklyViolated`,
  `IsEpsTight`, `isTVViolated_iff_lt`, `IsTVTight.isTVSatisfied`,
  `isWeaklySatisfied_and_isWeaklyViolated_iff_eq`, `isEpsTight_zero_iff_eq`.
- **Forcing, infinite `minQ`, and pushing logic**: `openModeTargetValues`,
  `closedModeTargetValues`, `isTVViolated_top_of_isLowerBound`,
  `OperationPoint.IsPhysical.{openMode_isTVSatisfied, closedMode_isTVSatisfied}`,
  `openMode_minQ_isTVViolated`, `closedMode_minPin_isTVViolated`,
  `maxQ_eq_minQ_priority_pushing`, `IsPushingTargetValue`,
  `exists_isPushingTargetValue_of_minQ_violated`, `exists_isPushingTargetValue_of_minQ_top`,
  `IsPushingTargetValue.{direction_eq, higher_priority_isTVSatisfied}`, and witnesses.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Sections 3.2–3.3 (Table 1, lines 364--435): target values, priorities, directions, forcing,
  check valve, `minQ`, and target value existence (`HasControllableTargetValues`).
- Sections 5.1–5.3 (Equations `(14a)`–`(14e)` and `(15a)`–`(15e)`): mode indicators, pushing
  target values, operation point map `o_t`, weak MILP bounds, and `ε`-tolerance tightness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Control directions, regulator modes, and target value types -/

section TargetValueDefinitions

/-- Direction in which a regulator adjusts its opening degree for a violated target value. -/
inductive ControlDirection where
  /-- Increasing the regulator opening degree (and hence flow). -/
  | opening
  /-- Decreasing the regulator opening degree (and hence flow). -/
  | closing
  deriving DecidableEq, Repr, Inhabited

namespace ControlDirection
/-- Opposite control direction (`opening` ↔ `closing`). -/
@[expose] def opposite : ControlDirection → ControlDirection
  | .opening => .closing | .closing => .opening
/-- Opposite of `opening` is `closing`. -/
@[simp, grind =] lemma opposite_opening : opposite .opening = .closing := by rfl
/-- Opposite of `closing` is `opening`. -/
@[simp, grind =] lemma opposite_closing : opposite .closing = .opening := by rfl
/-- Taking the opposite control direction twice is the identity. -/
@[simp, grind =] theorem opposite_opposite (d : ControlDirection) :
    d.opposite.opposite = d := by cases d <;> rfl
end ControlDirection

/-- Discrete operating modes of a gas network regulator. -/
inductive RegulatorMode where
  /-- Active control mode with interior opening degree in `(0, 1)`. -/
  | active
  /-- Fully open mode (`p_ℓ = p_r`). -/
  | open
  /-- Fully closed mode (`q = 0`). -/
  | closed
  /-- Closed automatically by the built-in check valve (`p_ℓ < p_r`). -/
  | checkValveClosed
  deriving DecidableEq, Repr, Inhabited

namespace RegulatorMode
/-- Binary `{0, 1}` indicator for a regulator mode matching `target`. -/
@[expose] def indicator (m target : RegulatorMode) : ℝ := if m = target then 1 else 0
/-- Unfolding lemma for `RegulatorMode.indicator`. -/
lemma indicator_def (m target : RegulatorMode) :
    m.indicator target = if m = target then 1 else 0 := by rfl
/-- A regulator mode indicator evaluates to `1` on itself. -/
@[simp, grind =] lemma indicator_self (m : RegulatorMode) : m.indicator m = 1 := by
  simp [indicator_def]
/-- A regulator mode indicator evaluates to `0` on any distinct mode. -/
@[simp, grind =] lemma indicator_of_ne {m target : RegulatorMode} (h : m ≠ target) :
    m.indicator target = 0 := by simp [indicator_def, h]
/-- Every regulator mode indicator takes values in `{0, 1}`. -/
theorem isBinary_indicator (m target : RegulatorMode) :
    Optimization.IsBinary (m.indicator target) := by
  by_cases h : m = target
  · subst h; simp only [indicator_self]; exact Optimization.isBinary_one
  · simp only [indicator_of_ne h]; exact Optimization.isBinary_zero
/-- The four mode indicators of any regulator mode sum to `1`. -/
theorem indicator_sum_eq_one (m : RegulatorMode) :
    m.indicator .active + m.indicator .open + m.indicator .closed +
      m.indicator .checkValveClosed = 1 := by cases m <;> simp
end RegulatorMode

/-- The six target value (set-point) types governing a gas network regulator. -/
inductive TargetValueType where
  /-- Minimal left pressure `minPin ≤ p_ℓ` (priority 4, closing). -/
  | minPin
  /-- Maximal right pressure `p_r ≤ maxPout` (priority 4, closing). -/
  | maxPout
  /-- Maximal left pressure `p_ℓ ≤ maxPin` (priority 3, opening). -/
  | maxPin
  /-- Minimal right pressure `minPout ≤ p_r` (priority 3, opening). -/
  | minPout
  /-- Maximal mass flow `q ≤ maxQ` (priority 2, closing). -/
  | maxQ
  /-- Minimal mass flow `minQ ≤ q` (priority 1, opening). -/
  | minQ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical finite enumeration of the six `TargetValueType` constructors. -/
instance instFintypeTargetValueType : Fintype TargetValueType :=
  ⟨⟨[TargetValueType.minPin, .maxPout, .maxPin, .minPout, .maxQ, .minQ], by decide⟩,
    fun x ↦ by cases x <;> simp⟩

/-- The finite set of all six target value types. -/
@[expose] def targetValueFinset : Finset TargetValueType := Finset.univ
/-- Unfolding lemma for `targetValueFinset`. -/
lemma targetValueFinset_def : targetValueFinset = (Finset.univ : Finset TargetValueType) := by rfl
/-- Every `TargetValueType` belongs to `targetValueFinset`. -/
@[simp] lemma mem_targetValueFinset (x : TargetValueType) : x ∈ targetValueFinset :=
  Finset.mem_univ x
/-- There are exactly six target value types. -/
theorem card_targetValueType : Fintype.card TargetValueType = 6 := by decide

namespace TargetValueType
/-- Priority rank of a target value type (`4` highest, `1` lowest). -/
@[expose] def priority : TargetValueType → ℕ
  | .minPin => 4 | .maxPout => 4 | .maxPin => 3
  | .minPout => 3 | .maxQ => 2 | .minQ => 1
/-- Priority of `minPin` is `4`. -/
@[simp, grind =] lemma priority_minPin : priority .minPin = 4 := by rfl
/-- Priority of `maxPout` is `4`. -/
@[simp, grind =] lemma priority_maxPout : priority .maxPout = 4 := by rfl
/-- Priority of `maxPin` is `3`. -/
@[simp, grind =] lemma priority_maxPin : priority .maxPin = 3 := by rfl
/-- Priority of `minPout` is `3`. -/
@[simp, grind =] lemma priority_minPout : priority .minPout = 3 := by rfl
/-- Priority of `maxQ` is `2`. -/
@[simp, grind =] lemma priority_maxQ : priority .maxQ = 2 := by rfl
/-- Priority of `minQ` is `1`. -/
@[simp, grind =] lemma priority_minQ : priority .minQ = 1 := by rfl
/-- Every target value type has priority at most `4`. -/
theorem priority_le_four (x : TargetValueType) : x.priority ≤ 4 := by cases x <;> decide
/-- `minQ` has the lowest priority among all target value types. -/
theorem minQ_priority_le (x : TargetValueType) : priority .minQ ≤ x.priority := by
  cases x <;> decide

/-- Control direction triggered when a target value type is violated. -/
@[expose] def direction : TargetValueType → ControlDirection
  | .minPin => .closing | .maxPout => .closing | .maxPin => .opening
  | .minPout => .opening | .maxQ => .closing | .minQ => .opening
/-- Violating `minPin` triggers `closing`. -/
@[simp, grind =] lemma direction_minPin : direction .minPin = .closing := by rfl
/-- Violating `maxPout` triggers `closing`. -/
@[simp, grind =] lemma direction_maxPout : direction .maxPout = .closing := by rfl
/-- Violating `maxPin` triggers `opening`. -/
@[simp, grind =] lemma direction_maxPin : direction .maxPin = .opening := by rfl
/-- Violating `minPout` triggers `opening`. -/
@[simp, grind =] lemma direction_minPout : direction .minPout = .opening := by rfl
/-- Violating `maxQ` triggers `closing`. -/
@[simp, grind =] lemma direction_maxQ : direction .maxQ = .closing := by rfl
/-- Violating `minQ` triggers `opening`. -/
@[simp, grind =] lemma direction_minQ : direction .minQ = .opening := by rfl

/-- Boolean indicator of whether a target value type imposes a lower bound (`tv ≤ o(x)`). -/
@[expose] def isLowerBound : TargetValueType → Bool
  | .minPin => true | .maxPout => false | .maxPin => false
  | .minPout => true | .maxQ => false | .minQ => true
/-- `minPin` is a lower bound. -/
@[simp, grind =] lemma isLowerBound_minPin : isLowerBound .minPin = true := by rfl
/-- `maxPout` is not a lower bound. -/
@[simp, grind =] lemma isLowerBound_maxPout : isLowerBound .maxPout = false := by rfl
/-- `maxPin` is not a lower bound. -/
@[simp, grind =] lemma isLowerBound_maxPin : isLowerBound .maxPin = false := by rfl
/-- `minPout` is a lower bound. -/
@[simp, grind =] lemma isLowerBound_minPout : isLowerBound .minPout = true := by rfl
/-- `maxQ` is not a lower bound. -/
@[simp, grind =] lemma isLowerBound_maxQ : isLowerBound .maxQ = false := by rfl
/-- `minQ` is a lower bound. -/
@[simp, grind =] lemma isLowerBound_minQ : isLowerBound .minQ = true := by rfl

/-- Boolean indicator of whether a target value type imposes an upper bound (`o(x) ≤ tv`). -/
@[expose] def isUpperBound (x : TargetValueType) : Bool := !x.isLowerBound
/-- Simplification of `isUpperBound` as Boolean negation of `isLowerBound`. -/
@[simp, grind =] lemma isUpperBound_eq_not_isLowerBound (x : TargetValueType) :
    x.isUpperBound = !x.isLowerBound := by rfl
/-- Two target value types sharing the same priority necessarily share the same direction. -/
theorem direction_eq_of_priority_eq {x y : TargetValueType}
    (h : x.priority = y.priority) : x.direction = y.direction := by
  cases x <;> cases y <;> simp_all
end TargetValueType

end TargetValueDefinitions

/-! ### Regulator operation point and check-valve conditions -/

section OperationPoint

/-- Local operation point `(p_ℓ, p_r, q)` of a gas network regulator. -/
@[ext]
structure OperationPoint where
  /-- Left (inlet) pressure `p_ℓ`. -/
  pLeft : ℝ
  /-- Right (outlet) pressure `p_r`. -/
  pRight : ℝ
  /-- Mass flow `q` through the regulator. -/
  flow : ℝ

namespace OperationPoint
/-- Physical nonnegativity of pressures and forward flow: `0 ≤ p_ℓ`, `0 ≤ p_r`, and `0 ≤ q`. -/
def IsPhysical (s : OperationPoint) : Prop := 0 ≤ s.pLeft ∧ 0 ≤ s.pRight ∧ 0 ≤ s.flow
/-- Unfolding lemma for `OperationPoint.IsPhysical`. -/
lemma isPhysical_def (s : OperationPoint) :
    s.IsPhysical = (0 ≤ s.pLeft ∧ 0 ≤ s.pRight ∧ 0 ≤ s.flow) := by rfl
/-- Equivalence characterization of `OperationPoint.IsPhysical`. -/
@[simp, grind =] lemma isPhysical_iff (s : OperationPoint) :
    s.IsPhysical ↔ 0 ≤ s.pLeft ∧ 0 ≤ s.pRight ∧ 0 ≤ s.flow := Iff.rfl

/-- Check-valve activation condition (`p_ℓ < p_r`). -/
def IsCheckValveClosed (s : OperationPoint) : Prop := s.pLeft < s.pRight
/-- Unfolding lemma for `OperationPoint.IsCheckValveClosed`. -/
lemma isCheckValveClosed_def (s : OperationPoint) :
    s.IsCheckValveClosed = (s.pLeft < s.pRight) := by rfl
/-- Equivalence characterization of `OperationPoint.IsCheckValveClosed`. -/
@[simp, grind =] lemma isCheckValveClosed_iff (s : OperationPoint) :
    s.IsCheckValveClosed ↔ s.pLeft < s.pRight := Iff.rfl

/-- Condition that the regulator is not closed by its check valve (`p_r ≤ p_ℓ`). -/
def IsNotCheckValveClosed (s : OperationPoint) : Prop := s.pRight ≤ s.pLeft
/-- Unfolding lemma for `OperationPoint.IsNotCheckValveClosed`. -/
lemma isNotCheckValveClosed_def (s : OperationPoint) :
    s.IsNotCheckValveClosed = (s.pRight ≤ s.pLeft) := by rfl
/-- Equivalence characterization of `OperationPoint.IsNotCheckValveClosed`. -/
@[simp, grind =] lemma isNotCheckValveClosed_iff (s : OperationPoint) :
    s.IsNotCheckValveClosed ↔ s.pRight ≤ s.pLeft := Iff.rfl
/-- A regulator state is not check-valve closed iff `p_r ≤ p_ℓ`. -/
theorem not_isCheckValveClosed_iff (s : OperationPoint) :
    ¬ s.IsCheckValveClosed ↔ s.IsNotCheckValveClosed := by
  rw [isCheckValveClosed_iff s, isNotCheckValveClosed_iff s]
  exact not_lt

/-- Operation point projection `o(x)` selecting `p_ℓ`, `p_r`, or `q` according to `x`. -/
@[expose] def eval (s : OperationPoint) : TargetValueType → ℝ
  | .minPin => s.pLeft | .maxPin => s.pLeft | .minPout => s.pRight
  | .maxPout => s.pRight | .minQ => s.flow | .maxQ => s.flow
/-- Unfolding lemma for `OperationPoint.eval`. -/
lemma eval_def (s : OperationPoint) (x : TargetValueType) : s.eval x = match x with
  | .minPin => s.pLeft | .maxPin => s.pLeft | .minPout => s.pRight
  | .maxPout => s.pRight | .minQ => s.flow | .maxQ => s.flow := by rfl
/-- Operation point quantity for `minPin` is `s.pLeft`. -/
@[simp, grind =] lemma eval_minPin (s : OperationPoint) : s.eval .minPin = s.pLeft := by rfl
/-- Operation point quantity for `maxPin` is `s.pLeft`. -/
@[simp, grind =] lemma eval_maxPin (s : OperationPoint) : s.eval .maxPin = s.pLeft := by rfl
/-- Operation point quantity for `minPout` is `s.pRight`. -/
@[simp, grind =] lemma eval_minPout (s : OperationPoint) : s.eval .minPout = s.pRight := by rfl
/-- Operation point quantity for `maxPout` is `s.pRight`. -/
@[simp, grind =] lemma eval_maxPout (s : OperationPoint) : s.eval .maxPout = s.pRight := by rfl
/-- Operation point quantity for `minQ` is `s.flow`. -/
@[simp, grind =] lemma eval_minQ (s : OperationPoint) : s.eval .minQ = s.flow := by rfl
/-- Operation point quantity for `maxQ` is `s.flow`. -/
@[simp, grind =] lemma eval_maxQ (s : OperationPoint) : s.eval .maxQ = s.flow := by rfl
/-- Every operation point evaluation on a physical state is nonnegative. -/
theorem IsPhysical.eval_nonneg {s : OperationPoint} (hs : s.IsPhysical)
    (x : TargetValueType) : 0 ≤ s.eval x := by
  cases x <;> simp [hs.1, hs.2.1, hs.2.2]
end OperationPoint

end OperationPoint

/-! ### Target value satisfaction, violation, tightness, and weak MILP bounds -/

section ExtendedTVBounds
variable (tv : TargetValueType → WithTop ℝ) (s : OperationPoint) (x : TargetValueType)

/-- Satisfaction of an extended-real target value `tv x : WithTop ℝ` at operation point `s`. -/
def IsTVSatisfied : Prop :=
  if x.isLowerBound then tv x ≤ (s.eval x : WithTop ℝ) else (s.eval x : WithTop ℝ) ≤ tv x
/-- Unfolding lemma for `IsTVSatisfied`. -/
lemma isTVSatisfied_def : IsTVSatisfied tv s x =
    (if x.isLowerBound then tv x ≤ (s.eval x : WithTop ℝ) else (s.eval x : WithTop ℝ) ≤ tv x) := by
  rfl
/-- Equivalence characterization of `IsTVSatisfied`. -/
@[simp, grind =] lemma isTVSatisfied_iff : IsTVSatisfied tv s x ↔ if x.isLowerBound
    then tv x ≤ (s.eval x : WithTop ℝ) else (s.eval x : WithTop ℝ) ≤ tv x := Iff.rfl

/-- Violation of an extended-real target value `tv x : WithTop ℝ` at `s` (`¬ IsTVSatisfied`). -/
def IsTVViolated : Prop := ¬ IsTVSatisfied tv s x
/-- Unfolding lemma for `IsTVViolated`. -/
lemma isTVViolated_def : IsTVViolated tv s x = ¬ IsTVSatisfied tv s x := by rfl
/-- Equivalence characterization of `IsTVViolated`. -/
@[simp, grind =] lemma isTVViolated_iff : IsTVViolated tv s x ↔ ¬ IsTVSatisfied tv s x := Iff.rfl
/-- Strict-inequality characterization of `IsTVViolated` in `WithTop ℝ`. -/
theorem isTVViolated_iff_lt : IsTVViolated tv s x ↔
    if x.isLowerBound then (s.eval x : WithTop ℝ) < tv x else tv x < (s.eval x : WithTop ℝ) := by
  rw [isTVViolated_iff, isTVSatisfied_iff]; cases hx : x.isLowerBound <;> simp [not_le]
/-- Negated violation is equivalent to satisfaction. -/
theorem not_isTVViolated_iff_isTVSatisfied : ¬ IsTVViolated tv s x ↔ IsTVSatisfied tv s x := not_not

/-- Tightness of an extended-real target value `tv x` at `s`: `tv x = (s.eval x : WithTop ℝ)`. -/
def IsTVTight : Prop := tv x = (s.eval x : WithTop ℝ)
/-- Unfolding lemma for `IsTVTight`. -/
lemma isTVTight_def : IsTVTight tv s x = (tv x = (s.eval x : WithTop ℝ)) := by rfl
/-- Equivalence characterization of `IsTVTight`. -/
@[simp, grind =] lemma isTVTight_iff : IsTVTight tv s x ↔ tv x = (s.eval x : WithTop ℝ) := Iff.rfl
end ExtendedTVBounds

/-- A tight target value is always satisfied. -/
theorem IsTVTight.isTVSatisfied {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} (h : IsTVTight tv s x) : IsTVSatisfied tv s x := by
  rw [isTVTight_iff] at h; rw [isTVSatisfied_iff, h]; cases x.isLowerBound <;> simp

section WeakTVBounds
variable (tv : TargetValueType → ℝ) (s : OperationPoint) (x : TargetValueType)

/-- Weak (non-strict) satisfaction of a real-valued MILP target value. -/
def IsWeaklySatisfied : Prop := if x.isLowerBound then tv x ≤ s.eval x else s.eval x ≤ tv x
/-- Unfolding lemma for `IsWeaklySatisfied`. -/
lemma isWeaklySatisfied_def :
    IsWeaklySatisfied tv s x =
      (if x.isLowerBound then tv x ≤ s.eval x else s.eval x ≤ tv x) := by rfl
/-- Equivalence characterization of `IsWeaklySatisfied`. -/
@[simp, grind =] lemma isWeaklySatisfied_iff :
    IsWeaklySatisfied tv s x ↔
      if x.isLowerBound then tv x ≤ s.eval x else s.eval x ≤ tv x := Iff.rfl

/-- Weak (non-strict) violation of a real-valued MILP target value. -/
def IsWeaklyViolated : Prop := if x.isLowerBound then s.eval x ≤ tv x else tv x ≤ s.eval x
/-- Unfolding lemma for `IsWeaklyViolated`. -/
lemma isWeaklyViolated_def :
    IsWeaklyViolated tv s x =
      (if x.isLowerBound then s.eval x ≤ tv x else tv x ≤ s.eval x) := by rfl
/-- Equivalence characterization of `IsWeaklyViolated`. -/
@[simp, grind =] lemma isWeaklyViolated_iff :
    IsWeaklyViolated tv s x ↔
      if x.isLowerBound then s.eval x ≤ tv x else tv x ≤ s.eval x := Iff.rfl

/-- A real-valued target value is weakly satisfied and weakly violated iff `tv x = s.eval x`. -/
theorem isWeaklySatisfied_and_isWeaklyViolated_iff_eq :
    IsWeaklySatisfied tv s x ∧ IsWeaklyViolated tv s x ↔ tv x = s.eval x := by
  rw [isWeaklySatisfied_iff, isWeaklyViolated_iff]; cases hx : x.isLowerBound
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact and_comm.trans le_antisymm_iff.symm
  · simp only [↓reduceIte]; exact le_antisymm_iff.symm
/-- Extended-real satisfaction for real-valued target values coincides with weak satisfaction. -/
theorem isTVSatisfied_coe_iff :
    IsTVSatisfied (fun y ↦ (tv y : WithTop ℝ)) s x ↔ IsWeaklySatisfied tv s x := by
  rw [isTVSatisfied_iff, isWeaklySatisfied_iff]; cases x.isLowerBound <;> simp
end WeakTVBounds

section ToleranceTVBounds
section EpsDef
variable (ε : ℝ) (tv : TargetValueType → ℝ) (s : OperationPoint) (x : TargetValueType)
/-- Relative `ε`-tolerance tightness `-ε * s.eval x ≤ tv x - s.eval x ≤ ε * s.eval x`. -/
def IsEpsTight : Prop := -ε * s.eval x ≤ tv x - s.eval x ∧ tv x - s.eval x ≤ ε * s.eval x
/-- Unfolding lemma for `IsEpsTight`. -/
lemma isEpsTight_def :
    IsEpsTight ε tv s x =
      (-ε * s.eval x ≤ tv x - s.eval x ∧ tv x - s.eval x ≤ ε * s.eval x) := by rfl
/-- Equivalence characterization of `IsEpsTight`. -/
@[simp, grind =] lemma isEpsTight_iff :
    IsEpsTight ε tv s x ↔ -ε * s.eval x ≤ tv x - s.eval x ∧ tv x - s.eval x ≤ ε * s.eval x :=
  Iff.rfl
end EpsDef
/-- Absolute-value characterization of relative `ε`-tolerance tightness. -/
theorem isEpsTight_iff_abs_sub_le (ε : ℝ) (tv : TargetValueType → ℝ) (s : OperationPoint)
    (x : TargetValueType) : IsEpsTight ε tv s x ↔ |tv x - s.eval x| ≤ ε * s.eval x := by
  rw [isEpsTight_iff ε tv s x, abs_le, neg_mul]
/-- Zero-tolerance tightness `IsEpsTight 0 tv s x` is equivalent to `tv x = s.eval x`. -/
theorem isEpsTight_zero_iff_eq (tv : TargetValueType → ℝ) (s : OperationPoint)
    (x : TargetValueType) : IsEpsTight 0 tv s x ↔ tv x = s.eval x := by
  rw [isEpsTight_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ by rw [h]; simp⟩
/-- Strict extended-real violation for real-valued target values implies weak violation. -/
theorem IsTVViolated.isWeaklyViolated_of_coe {tv : TargetValueType → ℝ} {s : OperationPoint}
    {x : TargetValueType} (h : IsTVViolated (fun y ↦ (tv y : WithTop ℝ)) s x) :
    IsWeaklyViolated tv s x := by
  rw [isTVViolated_iff_lt] at h; rw [isWeaklyViolated_iff]
  cases hx : x.isLowerBound <;> simp only [hx, ↓reduceIte, WithTop.coe_lt_coe] at h <;>
    simp [le_of_lt h]
/-- Exact equality `tv x = s.eval x` implies `IsEpsTight ε tv s x` when `0 ≤ ε, 0 ≤ s.eval x`. -/
theorem isEpsTight_of_eq_of_nonneg {ε : ℝ} {tv : TargetValueType → ℝ} {s : OperationPoint}
    {x : TargetValueType} (hε : 0 ≤ ε) (hval : 0 ≤ s.eval x) (heq : tv x = s.eval x) :
    IsEpsTight ε tv s x := by
  rw [isEpsTight_iff, heq, sub_self]; exact ⟨by linarith [mul_nonneg hε hval], mul_nonneg hε hval⟩
end ToleranceTVBounds

/-! ### Canonical open/closed forcing and infinite minimal flow properties -/

section OpenClosedAndInfiniteMinQ

/-- Canonical target value setting forcing open mode (`minPin = minPout = 0`, others `⊤`). -/
def openModeTargetValues : TargetValueType → WithTop ℝ
  | .minPin => 0 | .minPout => 0 | .maxPin => ⊤ | .maxPout => ⊤ | .minQ => ⊤ | .maxQ => ⊤
/-- Value of `openModeTargetValues` on `minPin`. -/
@[simp, grind =] lemma openModeTargetValues_minPin : openModeTargetValues .minPin = 0 := by rfl
/-- Value of `openModeTargetValues` on `minPout`. -/
@[simp, grind =] lemma openModeTargetValues_minPout : openModeTargetValues .minPout = 0 := by rfl
/-- Value of `openModeTargetValues` on `maxPin`. -/
@[simp, grind =] lemma openModeTargetValues_maxPin : openModeTargetValues .maxPin = ⊤ := by rfl
/-- Value of `openModeTargetValues` on `maxPout`. -/
@[simp, grind =] lemma openModeTargetValues_maxPout : openModeTargetValues .maxPout = ⊤ := by rfl
/-- Value of `openModeTargetValues` on `minQ`. -/
@[simp, grind =] lemma openModeTargetValues_minQ : openModeTargetValues .minQ = ⊤ := by rfl
/-- Value of `openModeTargetValues` on `maxQ`. -/
@[simp, grind =] lemma openModeTargetValues_maxQ : openModeTargetValues .maxQ = ⊤ := by rfl

/-- Canonical target value setting forcing closed mode (`minPin = maxPin = ⊤`, others `0`). -/
def closedModeTargetValues : TargetValueType → WithTop ℝ
  | .minPin => ⊤ | .maxPin => ⊤ | .minPout => 0 | .maxPout => 0 | .minQ => 0 | .maxQ => 0
/-- Value of `closedModeTargetValues` on `minPin`. -/
@[simp, grind =] lemma closedModeTargetValues_minPin :
    closedModeTargetValues .minPin = ⊤ := by rfl
/-- Value of `closedModeTargetValues` on `maxPin`. -/
@[simp, grind =] lemma closedModeTargetValues_maxPin :
    closedModeTargetValues .maxPin = ⊤ := by rfl
/-- Value of `closedModeTargetValues` on `minPout`. -/
@[simp, grind =] lemma closedModeTargetValues_minPout :
    closedModeTargetValues .minPout = 0 := by rfl
/-- Value of `closedModeTargetValues` on `maxPout`. -/
@[simp, grind =] lemma closedModeTargetValues_maxPout :
    closedModeTargetValues .maxPout = 0 := by rfl
/-- Value of `closedModeTargetValues` on `minQ`. -/
@[simp, grind =] lemma closedModeTargetValues_minQ : closedModeTargetValues .minQ = 0 := by rfl
/-- Value of `closedModeTargetValues` on `maxQ`. -/
@[simp, grind =] lemma closedModeTargetValues_maxQ : closedModeTargetValues .maxQ = 0 := by rfl

/-- Any lower-bound target value set to `⊤` is violated at every finite operation point `s`. -/
theorem isTVViolated_top_of_isLowerBound {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} (hlb : x.isLowerBound = true) (htop : tv x = ⊤) :
    IsTVViolated tv s x := by
  simp only [isTVViolated_iff_lt, hlb, ↓reduceIte, htop]; exact WithTop.coe_lt_top (s.eval x)
/-- Any upper-bound target value set to `⊤` is satisfied at every operation point `s`. -/
theorem isTVSatisfied_top_of_isUpperBound {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} (hub : x.isUpperBound = true) (htop : tv x = ⊤) :
    IsTVSatisfied tv s x := by
  rw [TargetValueType.isUpperBound_eq_not_isLowerBound, Bool.not_eq_true'] at hub
  simp only [isTVSatisfied_iff, hub, Bool.false_eq_true, ↓reduceIte, htop, le_top]
/-- Any lower-bound target value set to `0` is satisfied at every physical operation point `s`. -/
theorem OperationPoint.IsPhysical.isTVSatisfied_zero_of_isLowerBound
    {s : OperationPoint} (hs : s.IsPhysical) {tv : TargetValueType → WithTop ℝ}
    {x : TargetValueType} (hlb : x.isLowerBound = true) (hzero : tv x = 0) :
    IsTVSatisfied tv s x := by
  simp only [isTVSatisfied_iff, hlb, ↓reduceIte, hzero]
  exact WithTop.coe_nonneg.mpr (hs.eval_nonneg x)
/-- Under `openModeTargetValues`, every target value except `minQ` is satisfied at physical `s`. -/
theorem OperationPoint.IsPhysical.openMode_isTVSatisfied {s : OperationPoint} (hs : s.IsPhysical)
    {x : TargetValueType} (hx : x ≠ .minQ) : IsTVSatisfied openModeTargetValues s x := by
  cases x <;> first | exact absurd rfl hx | exact (isTVSatisfied_iff _ _ _).mpr le_top |
    exact (isTVSatisfied_iff _ _ _).mpr (WithTop.coe_nonneg.mpr hs.1) |
    exact (isTVSatisfied_iff _ _ _).mpr (WithTop.coe_nonneg.mpr hs.2.1)
/-- Under `openModeTargetValues`, `minQ` is violated at every operation point `s`. -/
theorem openMode_minQ_isTVViolated (s : OperationPoint) :
    IsTVViolated openModeTargetValues s .minQ :=
  isTVViolated_top_of_isLowerBound (s := s) TargetValueType.isLowerBound_minQ
    openModeTargetValues_minQ
/-- On any physical state, `openModeTargetValues` satisfies `x` if and only if `x ≠ .minQ`. -/
theorem OperationPoint.IsPhysical.openMode_isTVSatisfied_iff {s : OperationPoint}
    (hs : s.IsPhysical) (x : TargetValueType) :
    IsTVSatisfied openModeTargetValues s x ↔ x ≠ .minQ :=
  ⟨fun hsat hEq ↦ openMode_minQ_isTVViolated s (hEq ▸ hsat), hs.openMode_isTVSatisfied⟩
/-- Under `closedModeTargetValues`, `minPin` is violated at every operation point `s`. -/
theorem closedMode_minPin_isTVViolated (s : OperationPoint) :
    IsTVViolated closedModeTargetValues s .minPin :=
  isTVViolated_top_of_isLowerBound (s := s) TargetValueType.isLowerBound_minPin
    closedModeTargetValues_minPin
/-- Under `closedModeTargetValues`, `minQ`, `maxPin`, and `minPout` hold on physical `s`. -/
theorem OperationPoint.IsPhysical.closedMode_isTVSatisfied {s : OperationPoint} (hs : s.IsPhysical)
    {x : TargetValueType} (hx : x = .minQ ∨ x = .maxPin ∨ x = .minPout) :
    IsTVSatisfied closedModeTargetValues s x := by
  rcases hx with rfl | rfl | rfl <;> first | exact (isTVSatisfied_iff _ _ _).mpr le_top |
    exact (isTVSatisfied_iff _ _ _).mpr (WithTop.coe_nonneg.mpr hs.2.2) |
    exact (isTVSatisfied_iff _ _ _).mpr (WithTop.coe_nonneg.mpr hs.2.1)

end OpenClosedAndInfiniteMinQ

/-! ### Pushing target values and infinite `minQ` equivalence -/

section PushingTargetValues
section PushingDef
variable (existing : Finset TargetValueType) (tv : TargetValueType → WithTop ℝ)
  (s : OperationPoint) (p : TargetValueType)

/-- A target value `p` is *pushing* for `existing`, `tv`, and `s` if `p ∈ existing`, `p` is
violated at `s`, and `p` attains maximum priority among violated target values in `existing`. -/
def IsPushingTargetValue : Prop :=
  p ∈ existing ∧ IsTVViolated tv s p ∧ ∀ x ∈ existing, IsTVViolated tv s x → x.priority ≤ p.priority
/-- Unfolding lemma for `IsPushingTargetValue`. -/
lemma isPushingTargetValue_def : IsPushingTargetValue existing tv s p =
    (p ∈ existing ∧ IsTVViolated tv s p ∧
      ∀ x ∈ existing, IsTVViolated tv s x → x.priority ≤ p.priority) := by rfl
/-- Equivalence characterization of `IsPushingTargetValue`. -/
@[simp, grind =] lemma isPushingTargetValue_iff : IsPushingTargetValue existing tv s p ↔
    p ∈ existing ∧ IsTVViolated tv s p ∧
      ∀ x ∈ existing, IsTVViolated tv s x → x.priority ≤ p.priority := Iff.rfl
end PushingDef

/-- Whenever at least one target value in `existing` is violated at `s`, a pushing target value
exists. -/
theorem exists_isPushingTargetValue_of_violated {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    (h : ∃ x ∈ existing, IsTVViolated tv s x) :
    ∃ p : TargetValueType, IsPushingTargetValue existing tv s p := by
  classical
  let viol := existing.filter (fun x ↦ IsTVViolated tv s x)
  have hne : viol.Nonempty := let ⟨x, hxM, hxV⟩ := h; ⟨x, Finset.mem_filter.mpr ⟨hxM, hxV⟩⟩
  obtain ⟨p, hpMem, hpMax⟩ := Finset.exists_max_image viol TargetValueType.priority hne
  obtain ⟨hpEx, hpViol⟩ := Finset.mem_filter.mp hpMem
  exact ⟨p, hpEx, hpViol, fun x hxEx hxViol ↦ hpMax x (Finset.mem_filter.mpr ⟨hxEx, hxViol⟩)⟩
/-- Whenever `minQ ∈ existing` is violated at `s`, a pushing target value exists. -/
theorem exists_isPushingTargetValue_of_minQ_violated {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    (hMem : .minQ ∈ existing) (hViol : IsTVViolated tv s .minQ) :
    ∃ p : TargetValueType, IsPushingTargetValue existing tv s p :=
  exists_isPushingTargetValue_of_violated ⟨.minQ, hMem, hViol⟩

/-- Whenever `minQ ∈ existing` is fixed to `⊤`, a pushing target value exists at every finite
operation point `s`. -/
theorem exists_isPushingTargetValue_of_minQ_top {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    (hMem : .minQ ∈ existing) (hTop : tv .minQ = ⊤) :
    ∃ p : TargetValueType, IsPushingTargetValue existing tv s p :=
  exists_isPushingTargetValue_of_minQ_violated hMem
    (isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ hTop)

/-- Target-value controllability assumption: `minQ` exists and at least one closing target value
exists so control can adjust in both opening and closing directions. -/
def HasControllableTargetValues (existing : Finset TargetValueType) : Prop :=
  .minQ ∈ existing ∧ ∃ x ∈ existing, x.direction = .closing

/-- Unfolding lemma for `HasControllableTargetValues`. -/
lemma hasControllableTargetValues_def (existing : Finset TargetValueType) :
    HasControllableTargetValues existing =
      (.minQ ∈ existing ∧ ∃ x ∈ existing, x.direction = .closing) := by rfl

@[simp, grind =]
lemma hasControllableTargetValues_iff (existing : Finset TargetValueType) :
    HasControllableTargetValues existing ↔
      .minQ ∈ existing ∧ ∃ x ∈ existing, x.direction = .closing := Iff.rfl

/-- The full six-element target value set satisfies `HasControllableTargetValues`. -/
theorem targetValueFinset_hasControllableTargetValues :
    HasControllableTargetValues targetValueFinset :=
  ⟨mem_targetValueFinset .minQ, .maxQ, mem_targetValueFinset .maxQ, rfl⟩

/-- Any two pushing target values for the same `(existing, tv, s)` have equal priority. -/
theorem IsPushingTargetValue.priority_eq {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint} {p₁ p₂ : TargetValueType}
    (hp₁ : IsPushingTargetValue existing tv s p₁)
    (hp₂ : IsPushingTargetValue existing tv s p₂) : p₁.priority = p₂.priority :=
  le_antisymm (hp₂.2.2 p₁ hp₁.1 hp₁.2.1) (hp₁.2.2 p₂ hp₂.1 hp₂.2.1)
/-- Any two pushing target values for the same `(existing, tv, s)` share the same direction. -/
theorem IsPushingTargetValue.direction_eq {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint} {p₁ p₂ : TargetValueType}
    (hp₁ : IsPushingTargetValue existing tv s p₁)
    (hp₂ : IsPushingTargetValue existing tv s p₂) : p₁.direction = p₂.direction :=
  TargetValueType.direction_eq_of_priority_eq (hp₁.priority_eq hp₂)
/-- Any target value in `existing` of strictly higher priority than pushing `p` is satisfied. -/
theorem IsPushingTargetValue.higher_priority_isTVSatisfied {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {s : OperationPoint} {p x : TargetValueType}
    (hp : IsPushingTargetValue existing tv s p) (hx : x ∈ existing)
    (hgt : p.priority < x.priority) : IsTVSatisfied tv s x := by
  by_contra hnsat
  have hle : x.priority ≤ p.priority := hp.2.2 x hx ((isTVViolated_iff tv s x).mpr hnsat)
  linarith

/-- On any physical state, `.minQ` is the unique pushing target value under
`openModeTargetValues` (with `existing = targetValueFinset`). -/
theorem OperationPoint.IsPhysical.openMode_isPushingTargetValue_iff {s : OperationPoint}
    (hs : s.IsPhysical) (p : TargetValueType) :
    IsPushingTargetValue targetValueFinset openModeTargetValues s p ↔ p = .minQ := by
  refine ⟨fun ⟨_, hpViol, _⟩ ↦ by_contra fun hne ↦ hpViol (hs.openMode_isTVSatisfied hne), ?_⟩
  rintro rfl; refine ⟨mem_targetValueFinset .minQ, openMode_minQ_isTVViolated s, fun x _ hxV ↦ ?_⟩
  by_contra hlt; exact hxV (hs.openMode_isTVSatisfied fun hEq ↦ by subst hEq; simp at hlt)
/-- Under `closedModeTargetValues`, `minPin` is always pushing when `minPin ∈ existing`. -/
theorem closedMode_isPushingTargetValue_minPin {existing : Finset TargetValueType}
    (hMem : .minPin ∈ existing) (s : OperationPoint) :
    IsPushingTargetValue existing closedModeTargetValues s .minPin :=
  ⟨hMem, closedMode_minPin_isTVViolated s, fun x _ _ ↦ x.priority_le_four⟩

/-- Under `closedModeTargetValues` with `minPin ∈ existing`, every pushing target value has
priority `4` and triggers `closing`. -/
theorem closedMode_isPushingTargetValue_direction {existing : Finset TargetValueType}
    (hMem : .minPin ∈ existing) {s : OperationPoint} {p : TargetValueType}
    (hp : IsPushingTargetValue existing closedModeTargetValues s p) :
    p.priority = 4 ∧ p.direction = .closing := by
  have hMin := closedMode_isPushingTargetValue_minPin hMem s
  exact ⟨hp.priority_eq hMin, hp.direction_eq hMin⟩

/-- Infinite minimal flow equivalence: fixing `minQ = ⊤` yields the same pushing target values as
setting `minQ = maxQ` whenever `maxQ ∈ existing` and `s.flow` differs from `tvEq .maxQ`. -/
theorem maxQ_eq_minQ_priority_pushing
    {existing : Finset TargetValueType} {tvInf tvEq : TargetValueType → WithTop ℝ}
    {s : OperationPoint} (hAgree : ∀ x, x ≠ .minQ → tvInf x = tvEq x) (hInf : tvInf .minQ = ⊤)
    (hEq : tvEq .minQ = tvEq .maxQ) (hMaxMem : .maxQ ∈ existing)
    (hNe : (s.flow : WithTop ℝ) ≠ tvEq .maxQ) (p : TargetValueType) :
    IsPushingTargetValue existing tvInf s p ↔ IsPushingTargetValue existing tvEq s p := by
  have hVNe : ∀ x, x ≠ .minQ → (IsTVViolated tvInf s x ↔ IsTVViolated tvEq s x) :=
    fun x hx ↦ by simp only [isTVViolated_iff, isTVSatisfied_iff, hAgree x hx]
  have hMaxLift :
      (∀ x ∈ existing, IsTVViolated tvInf s x → x.priority ≤ TargetValueType.minQ.priority) →
      IsTVViolated tvEq s .minQ := fun hp ↦ by
    have hSat := (not_isTVViolated_iff_isTVSatisfied tvInf s .maxQ).mp fun hm ↦ by
      have hle := hp .maxQ hMaxMem hm; simp at hle
    rw [isTVSatisfied_iff, hAgree .maxQ (by decide)] at hSat
    simp only [TargetValueType.isLowerBound_maxQ, Bool.false_eq_true, ↓reduceIte,
      OperationPoint.eval_maxQ] at hSat
    rw [isTVViolated_iff_lt]; simpa [hEq] using lt_of_le_of_ne hSat hNe
  constructor <;> rintro ⟨hpMem, hpViol, hpMax⟩ <;> refine ⟨hpMem, ?_, fun x hxM hxV ↦ ?_⟩
  · rcases eq_or_ne p .minQ with rfl | hp; exacts [hMaxLift hpMax, (hVNe p hp).mp hpViol]
  · rcases eq_or_ne x .minQ with rfl | hx
    · exact TargetValueType.minQ_priority_le p
    · exact hpMax x hxM ((hVNe x hx).mpr hxV)
  · rcases eq_or_ne p .minQ with rfl | hp
    · exact isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ hInf
    · exact (hVNe p hp).mpr hpViol
  · rcases eq_or_ne x .minQ with rfl | hx
    · exact TargetValueType.minQ_priority_le p
    · exact hpMax x hxM ((hVNe x hx).mp hxV)

/-- At `s.flow = qSet` with `tvInf .minQ = ⊤` and `tvEq .minQ = tvEq .maxQ = qSet`, `maxQ` is
tight in both while `tvInf` leaves `minQ` violated and `tvEq` makes `minQ` tight and weakly
violated. -/
theorem maxQ_eq_minQ_tight_at_eq {tvInf tvEq : TargetValueType → WithTop ℝ}
    {s : OperationPoint} {qSet : ℝ}
    (hAgree : ∀ x, x ≠ .minQ → tvInf x = tvEq x) (hInf : tvInf .minQ = ⊤)
    (hEqQ : tvEq .minQ = (qSet : WithTop ℝ)) (hMaxQ : tvEq .maxQ = (qSet : WithTop ℝ))
    (hFlow : s.flow = qSet) :
    IsTVTight tvInf s .maxQ ∧ IsTVViolated tvInf s .minQ ∧
      IsTVTight tvEq s .maxQ ∧ IsTVTight tvEq s .minQ ∧
      IsWeaklyViolated (fun _ ↦ qSet) s .minQ :=
  ⟨by rw [isTVTight_iff, hAgree .maxQ (by decide), hMaxQ, OperationPoint.eval_maxQ, hFlow],
   isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ hInf,
   by rw [isTVTight_iff, hMaxQ, OperationPoint.eval_maxQ, hFlow],
   by rw [isTVTight_iff, hEqQ, OperationPoint.eval_minQ, hFlow],
   by simp [isWeaklyViolated_iff, hFlow]⟩

end PushingTargetValues

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma coe_viol {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} {a b : ℝ} (htv : tv x = (a : ℝ)) (hs : s.eval x = b)
    (hlt : if x.isLowerBound then b < a else a < b) : IsTVViolated tv s x := by
  rw [isTVViolated_iff_lt, htv, hs]; cases hx : x.isLowerBound <;>
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> exact WithTop.coe_lt_coe.mpr hlt

private lemma coe_sat {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} {a b : ℝ} (htv : tv x = (a : ℝ)) (hs : s.eval x = b)
    (hle : if x.isLowerBound then a ≤ b else b ≤ a) : IsTVSatisfied tv s x := by
  rw [isTVSatisfied_iff, htv, hs]; cases hx : x.isLowerBound <;>
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> exact WithTop.coe_le_coe.mpr hle

/-- Non-vacuity and sharpness witnesses for open/closed mode forcing, multiple same-direction
pushing target values (`minPin` and `maxPout` at priority `4`), intermediate-priority pushing
(`maxPin` at priority `3` above violated `maxQ`/`minQ`), and all-satisfied vacuity. -/
theorem pushing_and_mode_witnesses :
    let s : OperationPoint := ⟨50, 49, 10⟩
    let sEq : OperationPoint := ⟨46, 46, 10⟩
    let tvCon : TargetValueType → WithTop ℝ := fun
      | .minPin => (48 : ℝ) | .maxPout => (44 : ℝ) | .maxPin => (45 : ℝ)
      | .minPout => (40 : ℝ) | .maxQ => (15 : ℝ) | .minQ => ⊤
    let tvMid : TargetValueType → WithTop ℝ := fun
      | .minPin => (40 : ℝ) | .maxPout => (55 : ℝ) | .maxPin => (45 : ℝ)
      | .minPout => (40 : ℝ) | .maxQ => (9 : ℝ) | .minQ => ⊤
    let tvSat : TargetValueType → WithTop ℝ := fun
      | .minPin => (40 : ℝ) | .maxPout => (55 : ℝ) | .maxPin => (100 : ℝ)
      | .minPout => (40 : ℝ) | .maxQ => (15 : ℝ) | .minQ => (5 : ℝ)
    s.IsPhysical ∧ s.IsNotCheckValveClosed ∧
      IsPushingTargetValue targetValueFinset openModeTargetValues s .minQ ∧
      (∀ x, x ≠ .minQ → IsTVSatisfied openModeTargetValues s x) ∧
      IsPushingTargetValue targetValueFinset closedModeTargetValues s .minPin ∧
      IsTVSatisfied closedModeTargetValues s .minQ ∧ IsTVSatisfied closedModeTargetValues s .maxPin
      ∧ IsTVSatisfied closedModeTargetValues s .minPout ∧ sEq.IsPhysical ∧
      sEq.IsNotCheckValveClosed ∧ IsPushingTargetValue targetValueFinset tvCon sEq .minPin ∧
      IsPushingTargetValue targetValueFinset tvCon sEq .maxPout ∧
      IsTVViolated tvCon sEq .maxPin ∧ IsTVViolated tvCon sEq .minQ ∧
      IsPushingTargetValue targetValueFinset tvMid sEq .maxPin ∧
      IsTVSatisfied tvMid sEq .minPin ∧ IsTVSatisfied tvMid sEq .maxPout ∧
      IsTVViolated tvMid sEq .maxQ ∧ (∀ x, IsTVSatisfied tvSat s x) ∧
      ¬ ∃ p : TargetValueType, IsPushingTargetValue targetValueFinset tvSat s p := by
  intro s sEq tvCon tvMid tvSat
  have hP : s.IsPhysical := by simp only [OperationPoint.isPhysical_iff, s]; norm_num
  have hN : s.IsNotCheckValveClosed := by
    simp only [OperationPoint.isNotCheckValveClosed_iff, s]; norm_num
  have hEP : sEq.IsPhysical := by simp only [OperationPoint.isPhysical_iff, sEq]; norm_num
  have hEN : sEq.IsNotCheckValveClosed := by
    simp only [OperationPoint.isNotCheckValveClosed_iff, sEq]; norm_num
  have hM1 := coe_sat (tv := tvMid) (s := sEq) (x := .minPin) rfl rfl (by norm_num [sEq])
  have hM2 := coe_sat (tv := tvMid) (s := sEq) (x := .maxPout) rfl rfl (by norm_num [sEq])
  have hSat : ∀ x, IsTVSatisfied tvSat s x := fun x ↦ by cases x <;> exact coe_sat rfl rfl (by
    norm_num [s])
  refine ⟨hP, hN, (hP.openMode_isPushingTargetValue_iff .minQ).mpr rfl,
    fun _ hx ↦ hP.openMode_isTVSatisfied hx,
    closedMode_isPushingTargetValue_minPin (mem_targetValueFinset .minPin) _,
    hP.closedMode_isTVSatisfied (Or.inl rfl), hP.closedMode_isTVSatisfied (Or.inr (Or.inl rfl)),
    hP.closedMode_isTVSatisfied (Or.inr (Or.inr rfl)), hEP, hEN,
    ⟨mem_targetValueFinset .minPin, coe_viol rfl rfl (by norm_num [sEq]),
      fun x _ _ ↦ x.priority_le_four⟩,
    ⟨mem_targetValueFinset .maxPout, coe_viol rfl rfl (by norm_num [sEq]),
      fun x _ _ ↦ x.priority_le_four⟩,
    coe_viol (tv := tvCon) (s := sEq) (x := .maxPin) rfl rfl (by norm_num [sEq]),
    isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ rfl,
    ⟨mem_targetValueFinset .maxPin,
      coe_viol (tv := tvMid) (s := sEq) (x := .maxPin) rfl rfl (by norm_num [sEq]),
      fun x _ hxV ↦ ?_⟩,
    hM1, hM2, coe_viol (tv := tvMid) (s := sEq) (x := .maxQ) rfl rfl (by norm_num [sEq]),
    hSat, fun ⟨p, _, hpV, _⟩ ↦ hpV (hSat p)⟩
  cases x <;> first | exact absurd hM1 hxV | exact absurd hM2 hxV | simp

/-- Sharpness witnesses for tightness, weak MILP bounds, and `ε`-tolerance on `(50, 49, 10)`. -/
theorem weak_and_eps_tight_witnesses :
    let s : OperationPoint := ⟨50, 49, 10⟩
    let tvTight : TargetValueType → ℝ := fun | .maxQ => 10 | _ => 48
    let tvEps : TargetValueType → ℝ := fun | .maxQ => 101 / 10 | _ => 48
    IsTVTight (fun x ↦ (tvTight x : WithTop ℝ)) s .maxQ ∧
      IsWeaklySatisfied tvTight s .maxQ ∧ IsWeaklyViolated tvTight s .maxQ ∧
      IsEpsTight 0 tvTight s .maxQ ∧ IsEpsTight (1 / 100) tvEps s .maxQ ∧
      ¬ IsEpsTight 0 tvEps s .maxQ := by
  intro s tvTight tvEps
  exact ⟨by simp [isTVTight_iff, tvTight, s], by simp [isWeaklySatisfied_iff, tvTight, s],
    by simp [isWeaklyViolated_iff, tvTight, s],
    by rw [isEpsTight_zero_iff_eq]; simp [tvTight, s],
    by simp only [isEpsTight_iff, OperationPoint.eval_maxQ, tvEps, s]; norm_num,
    by rw [isEpsTight_zero_iff_eq]; simp only [OperationPoint.eval_maxQ, tvEps, s]; norm_num⟩
end Witnesses

end Papers.arxiv_2112_09622

end
