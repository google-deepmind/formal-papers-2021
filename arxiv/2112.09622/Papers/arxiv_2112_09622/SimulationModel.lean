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

public import PaperLib.Analysis.ODE.PiecewiseSmooth
public import Papers.arxiv_2112_09622.TargetValues

import Papers.arxiv_2112_09622.PrototypeODE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dynamic Nested Max-Min Simulation Models for Gas Regulators

Formalizes the nested `max`-`min` dynamic simulation ODEs for gas network regulators (`stageOneRHS`,
`stageTwoRHS`, `fullRegulatorRHS`), coupled pressure-flow and `α → +∞` limit variants, Lipschitz
continuity, check-valve forward flow invariance (`0 ≤ q(t)`), and complete steady-state mode
characterization.

## Main declarations

- **Regulator RHS & ODEs**: `SimTargetValues`, `SimTargetValues.toExtended`, `stageOneRHS`,
  `stageTwoRHS`, `fullRegulatorRHS`, `IsSimRegulatorSolOn`, `IsSimRegulatorCoupledSolOn`,
  `IsLimitRegulatorState`.
- **Invariance, Lipschitz & limit characterization**: `fullRegulatorRHS_eq_simplified`,
  `neg_flow_le_fullRegulatorRHS`, `stageTwoRHS_eq_stageOneRHS`, `fullRegulatorRHS_eq_stageTwoRHS`,
  `abs_fullRegulatorRHS_sub_le`, `flow_nonneg_of_isSimRegulatorSolOn`,
  `isSimRegulatorCoupledSolOn_iff_isSimRegulatorSolOn_of_const`, `isLimitRegulatorState_iff`,
  `IsLimitRegulatorState.{flow_nonneg, flow_eq_zero_of_checkValveClosed, bounds_of_flow_pos}`,
  `IsLimitRegulatorState.isTVSatisfied_toExtended_of_flow_pos`,
  `isLimitRegulatorState_of_highGain_tendsto`, `simRegulator_witness`,
  `limitRegulatorState_mode_witnesses`.

## Source correspondence

Corresponds to Section 4 (Equations `(11)`–`(13)`, `(13.i)`–`(13.ii)`, lines 458--499) of
`main_arxiv.tex` (`arXiv:2112.09622v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Dynamic Regulator Nested Max-Min Models -/

section RegulatorModels

/-- Real-valued target values (set-points) for the dynamic regulator simulation model, where the
flow target values collapse to a single set-point `qSet = minQ = maxQ`. -/
@[ext]
structure SimTargetValues where
  /-- Minimal left (inlet) pressure target value. -/
  minPin : ℝ
  /-- Maximal right (outlet) pressure target value. -/
  maxPout : ℝ
  /-- Maximal left (inlet) pressure target value. -/
  maxPin : ℝ
  /-- Minimal right (outlet) pressure target value. -/
  minPout : ℝ
  /-- Shared minimal and maximal mass flow set-point `q_set`. -/
  qSet : ℝ

namespace SimTargetValues

/-- Embed real-valued simulation target values into `TargetValueType → WithTop ℝ`, mapping both
`minQ` and `maxQ` to `tv.qSet`. -/
def toExtended (tv : SimTargetValues) : TargetValueType → WithTop ℝ
  | .minPin => tv.minPin
  | .maxPout => tv.maxPout
  | .maxPin => tv.maxPin
  | .minPout => tv.minPout
  | .maxQ => tv.qSet
  | .minQ => tv.qSet

/-- Unfolding lemma for `SimTargetValues.toExtended`. -/
lemma toExtended_def (tv : SimTargetValues) (x : TargetValueType) :
    tv.toExtended x = match x with
      | .minPin => (tv.minPin : WithTop ℝ)
      | .maxPout => (tv.maxPout : WithTop ℝ)
      | .maxPin => (tv.maxPin : WithTop ℝ)
      | .minPout => (tv.minPout : WithTop ℝ)
      | .maxQ => (tv.qSet : WithTop ℝ)
      | .minQ => (tv.qSet : WithTop ℝ) := by rfl

/-- Value of `SimTargetValues.toExtended` at `minPin`. -/
@[simp, grind =] lemma toExtended_minPin (tv : SimTargetValues) :
    tv.toExtended .minPin = tv.minPin := by rfl
/-- Value of `SimTargetValues.toExtended` at `maxPout`. -/
@[simp, grind =] lemma toExtended_maxPout (tv : SimTargetValues) :
    tv.toExtended .maxPout = tv.maxPout := by rfl
/-- Value of `SimTargetValues.toExtended` at `maxPin`. -/
@[simp, grind =] lemma toExtended_maxPin (tv : SimTargetValues) :
    tv.toExtended .maxPin = tv.maxPin := by rfl
/-- Value of `SimTargetValues.toExtended` at `minPout`. -/
@[simp, grind =] lemma toExtended_minPout (tv : SimTargetValues) :
    tv.toExtended .minPout = tv.minPout := by rfl
/-- Value of `SimTargetValues.toExtended` at `maxQ`. -/
@[simp, grind =] lemma toExtended_maxQ (tv : SimTargetValues) :
    tv.toExtended .maxQ = tv.qSet := by rfl
/-- Value of `SimTargetValues.toExtended` at `minQ`. -/
@[simp, grind =] lemma toExtended_minQ (tv : SimTargetValues) :
    tv.toExtended .minQ = tv.qSet := by rfl

end SimTargetValues

/-- Stage-I normalized regulator flow-chasing RHS `qSet - q`. -/
def stageOneRHS (qSet q : ℝ) : ℝ := qSet - q
/-- Unfolding lemma for `stageOneRHS`. -/
lemma stageOneRHS_def (qSet q : ℝ) : stageOneRHS qSet q = qSet - q := by rfl

/-- Stage-II normalized regulator RHS combining flow tracking with check-valve and non-compressing
constraints: `max (-q) (min (pL - pR) (qSet - q))`. -/
def stageTwoRHS (pL pR qSet q : ℝ) : ℝ := max (-q) (min (pL - pR) (qSet - q))
/-- Unfolding lemma for `stageTwoRHS`. -/
lemma stageTwoRHS_def (pL pR qSet q : ℝ) :
    stageTwoRHS pL pR qSet q = max (-q) (min (pL - pR) (qSet - q)) := by rfl

/-- Full nested max-min normalized RHS for the dynamic regulator simulation model. -/
def fullRegulatorRHS (tv : SimTargetValues) (s : OperationPoint) : ℝ :=
  max (-s.flow)
    (min (s.pLeft - max tv.minPin s.pRight)
      (min (min tv.maxPout s.pLeft - s.pRight)
        (max (tv.qSet - s.flow) (max (s.pLeft - tv.maxPin) (tv.minPout - s.pRight)))))
/-- Unfolding lemma for `fullRegulatorRHS`. -/
lemma fullRegulatorRHS_def (tv : SimTargetValues) (s : OperationPoint) :
    fullRegulatorRHS tv s = max (-s.flow)
      (min (s.pLeft - max tv.minPin s.pRight)
        (min (min tv.maxPout s.pLeft - s.pRight)
          (max (tv.qSet - s.flow) (max (s.pLeft - tv.maxPin) (tv.minPout - s.pRight))))) := by rfl

/-- Dynamic regulator ODE solution predicate `q' = α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩`
on time set `I`. -/
def IsSimRegulatorSolOn (α : ℝ) (tv : ℝ → SimTargetValues) (I : Set ℝ)
    (pL pR q : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt q (α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩) I t
/-- Unfolding lemma for `IsSimRegulatorSolOn`. -/
lemma isSimRegulatorSolOn_def (α : ℝ) (tv : ℝ → SimTargetValues) (I : Set ℝ) (pL pR q : ℝ → ℝ) :
    IsSimRegulatorSolOn α tv I pL pR q =
      (∀ t ∈ I, HasDerivWithinAt q (α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩) I t) := by rfl
/-- Equivalence characterization of `IsSimRegulatorSolOn`. -/
@[simp, grind =] lemma isSimRegulatorSolOn_iff (α : ℝ) (tv : ℝ → SimTargetValues) (I : Set ℝ)
    (pL pR q : ℝ → ℝ) : IsSimRegulatorSolOn α tv I pL pR q ↔
      ∀ t ∈ I, HasDerivWithinAt q (α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩) I t := Iff.rfl

/-- Coupled pressure-flow variant of the dynamic regulator ODE on `I`:
`dpR + dq - dpL = α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩`. -/
def IsSimRegulatorCoupledSolOn (α : ℝ) (tv : ℝ → SimTargetValues) (I : Set ℝ)
    (pL pR q : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∃ dpL dpR dq : ℝ,
    HasDerivWithinAt pL dpL I t ∧ HasDerivWithinAt pR dpR I t ∧ HasDerivWithinAt q dq I t ∧
    dpR + dq - dpL = α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩
/-- Unfolding lemma for `IsSimRegulatorCoupledSolOn`. -/
lemma isSimRegulatorCoupledSolOn_def (α : ℝ) (tv : ℝ → SimTargetValues) (I : Set ℝ)
    (pL pR q : ℝ → ℝ) :
    IsSimRegulatorCoupledSolOn α tv I pL pR q =
      (∀ t ∈ I, ∃ dpL dpR dq : ℝ,
        HasDerivWithinAt pL dpL I t ∧ HasDerivWithinAt pR dpR I t ∧ HasDerivWithinAt q dq I t ∧
        dpR + dq - dpL = α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩) := by rfl
/-- Equivalence characterization of `IsSimRegulatorCoupledSolOn`. -/
@[simp, grind =] lemma isSimRegulatorCoupledSolOn_iff (α : ℝ) (tv : ℝ → SimTargetValues)
    (I : Set ℝ) (pL pR q : ℝ → ℝ) :
    IsSimRegulatorCoupledSolOn α tv I pL pR q ↔
      ∀ t ∈ I, ∃ dpL dpR dq : ℝ,
        HasDerivWithinAt pL dpL I t ∧ HasDerivWithinAt pR dpR I t ∧ HasDerivWithinAt q dq I t ∧
        dpR + dq - dpL = α * fullRegulatorRHS (tv t) ⟨pL t, pR t, q t⟩ := Iff.rfl

/-- High-gain limit (`α → ∞`) steady-state condition `fullRegulatorRHS tv s = 0`. -/
def IsLimitRegulatorState (tv : SimTargetValues) (s : OperationPoint) : Prop :=
  fullRegulatorRHS tv s = 0
/-- Unfolding lemma for `IsLimitRegulatorState`. -/
lemma isLimitRegulatorState_def (tv : SimTargetValues) (s : OperationPoint) :
    IsLimitRegulatorState tv s = (fullRegulatorRHS tv s = 0) := by rfl
/-- Equivalence characterization of `IsLimitRegulatorState` as `fullRegulatorRHS tv s = 0`. -/
@[simp, grind =] lemma isLimitRegulatorState_iff_eq_zero (tv : SimTargetValues)
    (s : OperationPoint) : IsLimitRegulatorState tv s ↔ fullRegulatorRHS tv s = 0 := Iff.rfl

end RegulatorModels

/-! ### Structural Properties, Check-Valve Invariance, and Limit Characterization -/

section StructuralProperties

/-- Algebraic flattening of `fullRegulatorRHS` separating the non-compressing term `pL - pR`
from the priority-4 closing terms `pL - minPin` and `maxPout - pR`. -/
theorem fullRegulatorRHS_eq_simplified (tv : SimTargetValues) (s : OperationPoint) :
    fullRegulatorRHS tv s =
      max (-s.flow)
        (min (s.pLeft - s.pRight)
          (min (s.pLeft - tv.minPin)
            (min (tv.maxPout - s.pRight)
              (max (tv.qSet - s.flow) (max (s.pLeft - tv.maxPin) (tv.minPout - s.pRight)))))) := by
  rw [fullRegulatorRHS_def]
  congr 1
  have hL : s.pLeft - max tv.minPin s.pRight =
      min (s.pLeft - tv.minPin) (s.pLeft - s.pRight) := by
    rcases le_total tv.minPin s.pRight with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  have hR : min tv.maxPout s.pLeft - s.pRight =
      min (tv.maxPout - s.pRight) (s.pLeft - s.pRight) := by
    rcases le_total tv.maxPout s.pLeft with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]
  rw [hL, hR]
  let a := s.pLeft - s.pRight
  let b := s.pLeft - tv.minPin
  let c := tv.maxPout - s.pRight
  let d := max (tv.qSet - s.flow) (max (s.pLeft - tv.maxPin) (tv.minPout - s.pRight))
  change min (min b a) (min (min c a) d) = min a (min b (min c d))
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine le_min (le_min ?_ ?_) (le_min (le_min ?_ ?_) ?_)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Lower bound `-s.flow ≤ fullRegulatorRHS tv s` encoding check-valve forward flow protection. -/
theorem neg_flow_le_fullRegulatorRHS (tv : SimTargetValues) (s : OperationPoint) :
    -s.flow ≤ fullRegulatorRHS tv s := by
  rw [fullRegulatorRHS_def tv s]
  exact le_max_left _ _

/-- Lower bound `-q ≤ stageTwoRHS pL pR qSet q`. -/
theorem neg_le_stageTwoRHS (pL pR qSet q : ℝ) : -q ≤ stageTwoRHS pL pR qSet q := by
  rw [stageTwoRHS_def]
  exact le_max_left _ _

/-- When `0 ≤ qSet` and `qSet - q ≤ pL - pR`, `stageTwoRHS` reduces to `stageOneRHS`. -/
theorem stageTwoRHS_eq_stageOneRHS {pL pR qSet q : ℝ} (hqSet : 0 ≤ qSet)
    (hdiff : qSet - q ≤ pL - pR) : stageTwoRHS pL pR qSet q = stageOneRHS qSet q := by
  rw [stageTwoRHS_def, stageOneRHS_def, min_eq_right hdiff, max_eq_right (by linarith)]

/-- When priority-4 and priority-3 pressure bounds are slack relative to `pL - pR` and `qSet - q`,
`fullRegulatorRHS` reduces to `stageTwoRHS`. -/
theorem fullRegulatorRHS_eq_stageTwoRHS {tv : SimTargetValues} {s : OperationPoint}
    (hMinPin : tv.minPin ≤ s.pRight) (hMaxPout : s.pLeft ≤ tv.maxPout)
    (hMaxPin : s.pLeft - tv.maxPin ≤ tv.qSet - s.flow)
    (hMinPout : tv.minPout - s.pRight ≤ tv.qSet - s.flow) :
    fullRegulatorRHS tv s = stageTwoRHS s.pLeft s.pRight tv.qSet s.flow := by
  rw [fullRegulatorRHS_def, stageTwoRHS_def, max_eq_right hMinPin, min_eq_right hMaxPout,
    max_eq_left (max_le hMaxPin hMinPout)]
  congr 1
  apply le_antisymm
  · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
  · exact le_min (min_le_left _ _) (le_min (min_le_left _ _) (min_le_right _ _))

/-- On constant pressure profiles `(pL, pR)` over `I`, `IsSimRegulatorCoupledSolOn` is equivalent
to `IsSimRegulatorSolOn` whenever `UniqueDiffWithinAt ℝ I t` holds on `I`. -/
theorem isSimRegulatorCoupledSolOn_iff_isSimRegulatorSolOn_of_const {α pL₀ pR₀ : ℝ}
    {tv : ℝ → SimTargetValues} {I : Set ℝ} {q : ℝ → ℝ}
    (hI : ∀ t ∈ I, UniqueDiffWithinAt ℝ I t) :
    IsSimRegulatorCoupledSolOn α tv I (fun _ ↦ pL₀) (fun _ ↦ pR₀) q ↔
      IsSimRegulatorSolOn α tv I (fun _ ↦ pL₀) (fun _ ↦ pR₀) q := by
  constructor
  · intro h t ht
    obtain ⟨dpL, dpR, dq, hdpL, hdpR, hdq, heq⟩ := h t ht
    have h0L : dpL = 0 := by
      rw [← hdpL.derivWithin (hI t ht), (hasDerivWithinAt_const t I pL₀).derivWithin (hI t ht)]
    have h0R : dpR = 0 := by
      rw [← hdpR.derivWithin (hI t ht), (hasDerivWithinAt_const t I pR₀).derivWithin (hI t ht)]
    rw [h0L, h0R, zero_add, sub_zero] at heq
    rwa [← heq]
  · intro h t ht
    exact ⟨0, 0, α * fullRegulatorRHS (tv t) ⟨pL₀, pR₀, q t⟩,
      hasDerivWithinAt_const t I pL₀, hasDerivWithinAt_const t I pR₀, h t ht, by ring⟩

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
  have hb : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
  rw [abs_le] at ha hb ⊢
  have hlow : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
    max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
  have hup : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
    max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
  exact ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
  have hb : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
  rw [abs_le] at ha hb ⊢
  have hlow : min a₁ b₁ ≤ min a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
    rcases le_total a₂ b₂ with h | h
    · rw [min_eq_left h]; linarith [min_le_left a₁ b₁]
    · rw [min_eq_right h]; linarith [min_le_right a₁ b₁]
  have hup : min a₂ b₂ ≤ min a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
    rcases le_total a₁ b₁ with h | h
    · rw [min_eq_left h]; linarith [min_le_left a₂ b₂]
    · rw [min_eq_right h]; linarith [min_le_right a₂ b₂]
  exact ⟨by linarith, by linarith⟩

/-- Global Lipschitz bound for `fullRegulatorRHS tv` with respect to the sup-norm on
`(pLeft, pRight, flow)` (sharp Lipschitz constant `2`). -/
theorem abs_fullRegulatorRHS_sub_le (tv : SimTargetValues) (s₁ s₂ : OperationPoint) :
    |fullRegulatorRHS tv s₁ - fullRegulatorRHS tv s₂| ≤
      2 * max |s₁.pLeft - s₂.pLeft| (max |s₁.pRight - s₂.pRight| |s₁.flow - s₂.flow|) := by
  let dL := |s₁.pLeft - s₂.pLeft|
  let dR := |s₁.pRight - s₂.pRight|
  let dQ := |s₁.flow - s₂.flow|
  let M := max dL (max dR dQ)
  have hdL : dL ≤ M := le_max_left _ _
  have hdR : dR ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hdQ : dQ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg (s₁.pLeft - s₂.pLeft)).trans hdL
  have h1 : |(-s₁.flow) - (-s₂.flow)| ≤ 2 * M := by
    rw [neg_sub_neg, abs_sub_comm]; linarith [hdQ, hM0]
  have h2 :
      |(s₁.pLeft - max tv.minPin s₁.pRight) - (s₂.pLeft - max tv.minPin s₂.pRight)| ≤ 2 * M := by
    have hmax := abs_max_sub_max_le tv.minPin s₁.pRight tv.minPin s₂.pRight
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (s₁.pRight - s₂.pRight))] at hmax
    have htri : |(s₁.pLeft - max tv.minPin s₁.pRight) - (s₂.pLeft - max tv.minPin s₂.pRight)| ≤
        dL + |max tv.minPin s₁.pRight - max tv.minPin s₂.pRight| := by
      rw [show (s₁.pLeft - max tv.minPin s₁.pRight) - (s₂.pLeft - max tv.minPin s₂.pRight) =
        (s₁.pLeft - s₂.pLeft) - (max tv.minPin s₁.pRight - max tv.minPin s₂.pRight) by ring]
      exact abs_sub _ _
    linarith [htri, hmax, hdL, hdR]
  have h3 :
      |(min tv.maxPout s₁.pLeft - s₁.pRight) - (min tv.maxPout s₂.pLeft - s₂.pRight)| ≤ 2 * M := by
    have hmin := abs_min_sub_min_le tv.maxPout s₁.pLeft tv.maxPout s₂.pLeft
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (s₁.pLeft - s₂.pLeft))] at hmin
    have htri : |(min tv.maxPout s₁.pLeft - s₁.pRight) - (min tv.maxPout s₂.pLeft - s₂.pRight)| ≤
        |min tv.maxPout s₁.pLeft - min tv.maxPout s₂.pLeft| + dR := by
      rw [show (min tv.maxPout s₁.pLeft - s₁.pRight) - (min tv.maxPout s₂.pLeft - s₂.pRight) =
        (min tv.maxPout s₁.pLeft - min tv.maxPout s₂.pLeft) - (s₁.pRight - s₂.pRight) by ring]
      exact abs_sub _ _
    linarith [htri, hmin, hdL, hdR]
  have h4 : |max (tv.qSet - s₁.flow) (max (s₁.pLeft - tv.maxPin) (tv.minPout - s₁.pRight)) -
      max (tv.qSet - s₂.flow) (max (s₂.pLeft - tv.maxPin) (tv.minPout - s₂.pRight))| ≤ 2 * M := by
    have h4a : |(tv.qSet - s₁.flow) - (tv.qSet - s₂.flow)| ≤ 2 * M := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; linarith [hdQ, hM0]
    have h4b : |(s₁.pLeft - tv.maxPin) - (s₂.pLeft - tv.maxPin)| ≤ 2 * M := by
      rw [sub_sub_sub_cancel_right]; linarith [hdL, hM0]
    have h4c : |(tv.minPout - s₁.pRight) - (tv.minPout - s₂.pRight)| ≤ 2 * M := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; linarith [hdR, hM0]
    exact (abs_max_sub_max_le _ _ _ _).trans
      (max_le h4a ((abs_max_sub_max_le _ _ _ _).trans (max_le h4b h4c)))
  rw [fullRegulatorRHS_def, fullRegulatorRHS_def]
  exact (abs_max_sub_max_le _ _ _ _).trans (max_le h1
    ((abs_min_sub_min_le _ _ _ _).trans (max_le h2 ((abs_min_sub_min_le _ _ _ _).trans
      (max_le h3 h4)))))

/-- Check-valve forward flow invariance on `Set.Icc a b`: for `0 ≤ α` and `0 ≤ q a`, any
solution of `IsSimRegulatorSolOn α tv (Set.Icc a b) pL pR q` keeps `0 ≤ q t` on `Icc a b`. -/
theorem flow_nonneg_of_isSimRegulatorSolOn {α : ℝ} {tv : ℝ → SimTargetValues} {a b : ℝ}
    {pL pR q : ℝ → ℝ} (hα : 0 ≤ α) (hqa : 0 ≤ q a)
    (hsol : IsSimRegulatorSolOn α tv (Set.Icc a b) pL pR q) :
    ∀ t ∈ Set.Icc a b, 0 ≤ q t := by
  refine ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
    (g := q) (g' := fun s ↦ α * fullRegulatorRHS (tv s) ⟨pL s, pR s, q s⟩)
    (fun t ht ↦ (hsol t ht).continuousWithinAt) hqa ?_ ?_
  · intro s hs
    have hmem : Set.Icc a b ∈ nhdsWithin s (Set.Ici s) := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hs.2, ?_⟩
      intro r hr
      exact ⟨hs.1.trans hr.2, hr.1.le⟩
    exact (hsol s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem
  · intro s _ hneg
    have hle : 0 ≤ fullRegulatorRHS (tv s) ⟨pL s, pR s, q s⟩ := by
      have h0 : 0 ≤ -q s := by linarith
      exact h0.trans (neg_flow_le_fullRegulatorRHS (tv s) ⟨pL s, pR s, q s⟩)
    exact mul_nonneg hα hle

/-- Full algebraic characterization of `IsLimitRegulatorState tv s` (`fullRegulatorRHS tv s = 0`),
distinguishing closed (`q = 0`) and positive-flow (`0 < q`) regimes. -/
theorem isLimitRegulatorState_iff (tv : SimTargetValues) (s : OperationPoint) :
    IsLimitRegulatorState tv s ↔
      (s.flow = 0 ∧
          (s.pLeft ≤ s.pRight ∨ s.pLeft ≤ tv.minPin ∨ tv.maxPout ≤ s.pRight ∨
            (tv.qSet ≤ 0 ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight))) ∨
        (0 < s.flow ∧
          s.pRight ≤ s.pLeft ∧ tv.minPin ≤ s.pLeft ∧ s.pRight ≤ tv.maxPout ∧
          (((s.pLeft = s.pRight ∨ s.pLeft = tv.minPin ∨ s.pRight = tv.maxPout) ∧
              (s.flow ≤ tv.qSet ∨ tv.maxPin ≤ s.pLeft ∨ s.pRight ≤ tv.minPout)) ∨
            (tv.qSet ≤ s.flow ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight ∧
              (s.flow = tv.qSet ∨ s.pLeft = tv.maxPin ∨ s.pRight = tv.minPout)))) := by
  rw [isLimitRegulatorState_iff_eq_zero, fullRegulatorRHS_eq_simplified]
  set C := max (tv.qSet - s.flow) (max (s.pLeft - tv.maxPin) (tv.minPout - s.pRight))
  set M := min (s.pLeft - s.pRight) (min (s.pLeft - tv.minPin) (min (tv.maxPout - s.pRight) C))
  have hC_le : C ≤ 0 ↔ tv.qSet ≤ s.flow ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight := by
    simp only [C, max_le_iff, sub_nonpos]
  have hC_nonneg : 0 ≤ C ↔ s.flow ≤ tv.qSet ∨ tv.maxPin ≤ s.pLeft ∨ s.pRight ≤ tv.minPout := by
    simp only [C, le_max_iff, sub_nonneg]
  have hC_eq : C = 0 ↔ tv.qSet ≤ s.flow ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight ∧
      (s.flow = tv.qSet ∨ s.pLeft = tv.maxPin ∨ s.pRight = tv.minPout) := by
    rw [le_antisymm_iff, hC_le, hC_nonneg]
    exact ⟨fun ⟨⟨hq, hmx, hmn⟩, hnn⟩ ↦ ⟨hq, hmx, hmn, by
        rcases hnn with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))⟩,
      fun ⟨hq, hmx, hmn, heq⟩ ↦ ⟨⟨hq, hmx, hmn⟩, by
        rcases heq with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))⟩⟩
  have hM_le :
      M ≤ 0 ↔ s.pLeft ≤ s.pRight ∨ s.pLeft ≤ tv.minPin ∨ tv.maxPout ≤ s.pRight ∨ C ≤ 0 := by
    simp only [M, min_le_iff, sub_nonpos]
  have hM_eq : M = 0 ↔ s.pRight ≤ s.pLeft ∧ tv.minPin ≤ s.pLeft ∧ s.pRight ≤ tv.maxPout ∧
      (((s.pLeft = s.pRight ∨ s.pLeft = tv.minPin ∨ s.pRight = tv.maxPout) ∧ 0 ≤ C) ∨ C = 0) := by
    rw [le_antisymm_iff, hM_le]
    simp only [M, le_min_iff, sub_nonneg]
    constructor
    · rintro ⟨hdisj, h1, h2, h3, hC0⟩
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h | h | h | h
      · exact Or.inl ⟨Or.inl (by linarith), hC0⟩
      · exact Or.inl ⟨Or.inr (Or.inl (by linarith)), hC0⟩
      · exact Or.inl ⟨Or.inr (Or.inr (by linarith)), hC0⟩
      · exact Or.inr (le_antisymm h hC0)
    · rintro ⟨h1, h2, h3, ⟨heq, hC0⟩ | hCeq⟩
      · refine ⟨?_, h1, h2, h3, hC0⟩
        rcases heq with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact ⟨Or.inr (Or.inr (Or.inr hCeq.le)), h1, h2, h3, hCeq.ge⟩
  constructor
  · intro hmax
    have hq_nn : 0 ≤ s.flow := by linarith [(le_max_left (-s.flow) M).trans_eq hmax]
    have hM_nonpos : M ≤ 0 := (le_max_right (-s.flow) M).trans_eq hmax
    rcases hq_nn.eq_or_lt with hq0 | hqpos
    · left
      have hq0' : s.flow = 0 := hq0.symm
      rw [hM_le, hC_le, hq0'] at hM_nonpos
      exact ⟨hq0', hM_nonpos⟩
    · right
      have hMeq : M = 0 := by rcases max_choice (-s.flow) M with h | h <;> linarith
      rw [hM_eq, hC_nonneg, hC_eq] at hMeq
      exact ⟨hqpos, hMeq⟩
  · rintro (⟨hq0, hdisj⟩ | ⟨hqpos, h1, h2, h3, hcase⟩)
    · have hM0 : M ≤ 0 := by rw [hM_le, hC_le, hq0]; exact hdisj
      rw [show -s.flow = 0 by linarith]; exact max_eq_left hM0
    · have hMeq : M = 0 := by rw [hM_eq, hC_nonneg, hC_eq]; exact ⟨h1, h2, h3, hcase⟩
      rw [hMeq]; exact max_eq_right (by linarith)

/-- Any limit regulator state has nonnegative flow `0 ≤ s.flow`. -/
theorem IsLimitRegulatorState.flow_nonneg {tv : SimTargetValues} {s : OperationPoint}
    (h : IsLimitRegulatorState tv s) : 0 ≤ s.flow := by
  have hle := neg_flow_le_fullRegulatorRHS tv s
  rw [isLimitRegulatorState_iff_eq_zero] at h
  linarith

/-- When the check valve is closed (`s.pLeft < s.pRight`), a limit regulator state has zero flow. -/
theorem IsLimitRegulatorState.flow_eq_zero_of_checkValveClosed {tv : SimTargetValues}
    {s : OperationPoint} (h : IsLimitRegulatorState tv s) (hcv : s.IsCheckValveClosed) :
    s.flow = 0 := by
  rw [OperationPoint.isCheckValveClosed_iff] at hcv
  rcases (isLimitRegulatorState_iff tv s).mp h with ⟨hq0, _⟩ | ⟨_, hpr, _⟩
  · exact hq0
  · linarith

/-- Any limit regulator state with positive flow satisfies the check-valve and priority-4 bounds
`s.pRight ≤ s.pLeft`, `tv.minPin ≤ s.pLeft`, and `s.pRight ≤ tv.maxPout`. -/
theorem IsLimitRegulatorState.bounds_of_flow_pos {tv : SimTargetValues} {s : OperationPoint}
    (h : IsLimitRegulatorState tv s) (hq : 0 < s.flow) :
    s.pRight ≤ s.pLeft ∧ tv.minPin ≤ s.pLeft ∧ s.pRight ≤ tv.maxPout := by
  rcases (isLimitRegulatorState_iff tv s).mp h with ⟨hq0, _⟩ | ⟨_, h1, h2, h3, _⟩
  · linarith
  · exact ⟨h1, h2, h3⟩

/-- Positive-flow limit regulator states are not check-valve closed and satisfy the priority-4
target values `minPin` and `maxPout` in `SimTargetValues.toExtended`. -/
theorem IsLimitRegulatorState.isTVSatisfied_toExtended_of_flow_pos {tv : SimTargetValues}
    {s : OperationPoint} (h : IsLimitRegulatorState tv s) (hq : 0 < s.flow) :
    s.IsNotCheckValveClosed ∧
      IsTVSatisfied tv.toExtended s .minPin ∧ IsTVSatisfied tv.toExtended s .maxPout := by
  obtain ⟨hcv, hmin, hmax⟩ := h.bounds_of_flow_pos hq
  refine ⟨(OperationPoint.isNotCheckValveClosed_iff s).mpr hcv, ?_, ?_⟩
  · simp [isTVSatisfied_iff, hmin]
  · simp [isTVSatisfied_iff, hmax]

/-- High-gain convergence (`α → +∞`) of solutions of the dynamic regulator ODE with
`derivWithin (q α) I t / α → 0` and `(pL α t, pR α t, q α t) → (pL∞, pR∞, q∞)` yields a
limit regulator state `IsLimitRegulatorState tv ⟨pL∞, pR∞, q∞⟩`. -/
theorem isLimitRegulatorState_of_highGain_tendsto {tv : SimTargetValues} {I : Set ℝ}
    {pL pR q : ℝ → ℝ → ℝ} {t pLLim pRLim qLim : ℝ} (hI : UniqueDiffWithinAt ℝ I t)
    (hsol : ∀ᶠ α in Filter.atTop,
      HasDerivWithinAt (q α) (α * fullRegulatorRHS tv ⟨pL α t, pR α t, q α t⟩) I t)
    (hlim : Filter.Tendsto (fun α ↦ derivWithin (q α) I t / α) Filter.atTop (nhds 0))
    (hpL : Filter.Tendsto (fun α ↦ pL α t) Filter.atTop (nhds pLLim))
    (hpR : Filter.Tendsto (fun α ↦ pR α t) Filter.atTop (nhds pRLim))
    (hq : Filter.Tendsto (fun α ↦ q α t) Filter.atTop (nhds qLim)) :
    IsLimitRegulatorState tv ⟨pLLim, pRLim, qLim⟩ := by
  rw [isLimitRegulatorState_iff_eq_zero]
  have hrhs_tend :
      Filter.Tendsto (fun α ↦ fullRegulatorRHS tv ⟨pL α t, pR α t, q α t⟩)
        Filter.atTop (nhds (fullRegulatorRHS tv ⟨pLLim, pRLim, qLim⟩)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨A₁, hA₁⟩ := Metric.tendsto_atTop.mp hpL (ε / 2) hε2
    obtain ⟨A₂, hA₂⟩ := Metric.tendsto_atTop.mp hpR (ε / 2) hε2
    obtain ⟨A₃, hA₃⟩ := Metric.tendsto_atTop.mp hq (ε / 2) hε2
    refine ⟨max A₁ (max A₂ A₃), fun α hα ↦ ?_⟩
    have hdL : |pL α t - pLLim| < ε / 2 := by
      simpa [Real.dist_eq] using hA₁ α ((le_max_left _ _).trans hα)
    have hdR : |pR α t - pRLim| < ε / 2 := by
      simpa [Real.dist_eq] using hA₂ α (((le_max_left _ _).trans (le_max_right _ _)).trans hα)
    have hdQ : |q α t - qLim| < ε / 2 := by
      simpa [Real.dist_eq] using hA₃ α (((le_max_right _ _).trans (le_max_right _ _)).trans hα)
    have hlip := abs_fullRegulatorRHS_sub_le tv ⟨pL α t, pR α t, q α t⟩ ⟨pLLim, pRLim, qLim⟩
    have hmax : max |pL α t - pLLim| (max |pR α t - pRLim| |q α t - qLim|) < ε / 2 :=
      max_lt hdL (max_lt hdR hdQ)
    rw [Real.dist_eq]
    linarith
  have heq : (fun α ↦ derivWithin (q α) I t / α) =ᶠ[Filter.atTop]
      fun α ↦ fullRegulatorRHS tv ⟨pL α t, pR α t, q α t⟩ := by
    filter_upwards [hsol, Filter.eventually_ne_atTop 0] with α hα_sol hα_ne
    rw [hα_sol.derivWithin hI, mul_div_cancel_left₀ _ hα_ne]
  exact tendsto_nhds_unique hrhs_tend (hlim.congr' heq)

end StructuralProperties

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for the dynamic regulator ODE and its coupled variant on `[0, 5]`:
a non-constant trajectory `(pL, pR, q)` satisfying both `IsSimRegulatorSolOn` and
`IsSimRegulatorCoupledSolOn` with forward flow `0 ≤ q t`. -/
theorem simRegulator_witness :
    let tv₀ : SimTargetValues := ⟨48, 55, 100, 40, 10⟩
    let pL : ℝ → ℝ := fun t ↦ 50 + t / 10
    let pR : ℝ → ℝ := fun t ↦ 49 + t / 10
    let q : ℝ → ℝ := fun t ↦ 10 - Real.exp (-2 * t)
    IsSimRegulatorSolOn 2 (fun _ ↦ tv₀) (Set.Icc 0 5) pL pR q ∧
      IsSimRegulatorCoupledSolOn 2 (fun _ ↦ tv₀) (Set.Icc 0 5) pL pR q ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 5, 0 ≤ q t := by
  intro tv₀ pL pR q
  have hrhs : ∀ t ∈ Set.Icc (0 : ℝ) 5,
      fullRegulatorRHS tv₀ ⟨pL t, pR t, q t⟩ = Real.exp (-2 * t) := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [fullRegulatorRHS_eq_simplified]
    dsimp [tv₀, pL, pR, q]
    have ht0 : 0 ≤ t := ht.1; have ht5 : t ≤ 5 := ht.2
    have he1 : 10 - (10 - Real.exp (-2 * t)) = Real.exp (-2 * t) := by ring
    rw [he1, max_eq_left (max_le (by linarith) (by linarith))]
    rw [min_eq_right (by linarith : Real.exp (-2 * t) ≤ 55 - (49 + t / 10))]
    rw [min_eq_right (by linarith : Real.exp (-2 * t) ≤ 50 + t / 10 - 48)]
    rw [min_eq_right (by linarith : Real.exp (-2 * t) ≤ 50 + t / 10 - (49 + t / 10))]
    exact max_eq_right (by linarith)
  have hsol : IsSimRegulatorSolOn 2 (fun _ ↦ tv₀) (Set.Icc 0 5) pL pR q := fun t ht ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
    rw [hrhs t ht]
    exact (((hasDerivAt_const t (10 : ℝ)).sub hexp).congr_deriv (by ring)).hasDerivWithinAt
  have hcoupl : IsSimRegulatorCoupledSolOn 2 (fun _ ↦ tv₀) (Set.Icc 0 5) pL pR q :=
    fun t ht ↦ ⟨1 / 10, 1 / 10, 2 * fullRegulatorRHS tv₀ ⟨pL t, pR t, q t⟩,
      (((hasDerivAt_id t).div_const 10).const_add 50).hasDerivWithinAt.congr_deriv (by ring),
      (((hasDerivAt_id t).div_const 10).const_add 49).hasDerivWithinAt.congr_deriv (by ring),
      hsol t ht, by ring⟩
  exact ⟨hsol, hcoupl,
    flow_nonneg_of_isSimRegulatorSolOn (by norm_num) (by dsimp [q]; norm_num) hsol⟩

/-- Mode coverage and sharpness witnesses for `IsLimitRegulatorState` and
`abs_fullRegulatorRHS_sub_le`: check-valve closed, closed, open, and active steady states, a
non-steady counterexample where `fullRegulatorRHS ≠ 0`, and sharp Lipschitz constant `2`. -/
theorem limitRegulatorState_mode_witnesses :
    let tvBase : SimTargetValues := ⟨48, 55, 100, 40, 10⟩
    let sCV : OperationPoint := ⟨45, 49, 0⟩
    let sCl : OperationPoint := ⟨46, 44, 0⟩
    let sOp : OperationPoint := ⟨50, 50, 8⟩
    let sAc : OperationPoint := ⟨50, 47, 10⟩
    let sNon : OperationPoint := ⟨50, 49, 9⟩
    let tvLip : SimTargetValues := ⟨40, 55, 100, 40, 10⟩
    let sL₁ : OperationPoint := ⟨50, 49, 5⟩
    let sL₂ : OperationPoint := ⟨49, 50, 5⟩
    sCV.IsCheckValveClosed ∧ IsLimitRegulatorState tvBase sCV ∧
      sCl.IsNotCheckValveClosed ∧ sCl.flow = 0 ∧ IsLimitRegulatorState tvBase sCl ∧
      sOp.pLeft = sOp.pRight ∧ 0 < sOp.flow ∧ IsLimitRegulatorState tvBase sOp ∧
      sAc.pRight < sAc.pLeft ∧ 0 < sAc.flow ∧ IsLimitRegulatorState tvBase sAc ∧
      ¬ IsLimitRegulatorState tvBase sNon ∧ fullRegulatorRHS tvBase sNon = 1 ∧
      |fullRegulatorRHS tvLip sL₁ - fullRegulatorRHS tvLip sL₂| =
        2 * max |sL₁.pLeft - sL₂.pLeft| (max |sL₁.pRight - sL₂.pRight| |sL₁.flow - sL₂.flow|) := by
  intro tvBase sCV sCl sOp sAc sNon tvLip sL₁ sL₂
  have hCV_lim : IsLimitRegulatorState tvBase sCV := by
    rw [isLimitRegulatorState_iff]; exact Or.inl ⟨rfl, Or.inl (by norm_num [sCV])⟩
  have hCl_lim : IsLimitRegulatorState tvBase sCl := by
    rw [isLimitRegulatorState_iff]; exact Or.inl ⟨rfl, Or.inr (Or.inl (by norm_num [sCl, tvBase]))⟩
  have hOp_lim : IsLimitRegulatorState tvBase sOp := by
    rw [isLimitRegulatorState_iff]; right
    refine ⟨by norm_num [sOp], by norm_num [sOp], by norm_num [sOp, tvBase],
      by norm_num [sOp, tvBase],
      Or.inl ⟨Or.inl (by norm_num [sOp]), Or.inl (by norm_num [sOp, tvBase])⟩⟩
  have hAc_lim : IsLimitRegulatorState tvBase sAc := by
    rw [isLimitRegulatorState_iff]; right
    refine ⟨by norm_num [sAc], by norm_num [sAc], by norm_num [sAc, tvBase],
      by norm_num [sAc, tvBase], Or.inr ⟨by norm_num [sAc, tvBase], by norm_num [sAc, tvBase],
        by norm_num [sAc, tvBase], Or.inl (by norm_num [sAc, tvBase])⟩⟩
  have hNon_val : fullRegulatorRHS tvBase sNon = 1 := by
    rw [fullRegulatorRHS_eq_simplified]; norm_num [tvBase, sNon]
  have hLip₁ : fullRegulatorRHS tvLip sL₁ = 1 := by
    rw [fullRegulatorRHS_eq_simplified]; norm_num [tvLip, sL₁]
  have hLip₂ : fullRegulatorRHS tvLip sL₂ = -1 := by
    rw [fullRegulatorRHS_eq_simplified]; norm_num [tvLip, sL₂]
  refine ⟨by simp [OperationPoint.isCheckValveClosed_iff, sCV]; norm_num, hCV_lim,
    by simp [OperationPoint.isNotCheckValveClosed_iff, sCl]; norm_num, rfl, hCl_lim,
    rfl, by norm_num [sOp], hOp_lim, by norm_num [sAc], by norm_num [sAc], hAc_lim,
    fun h ↦ by rw [isLimitRegulatorState_iff_eq_zero, hNon_val] at h; norm_num at h,
    hNon_val, by rw [hLip₁, hLip₂]; norm_num [sL₁, sL₂]⟩

end Witnesses

end Papers.arxiv_2112_09622

end
