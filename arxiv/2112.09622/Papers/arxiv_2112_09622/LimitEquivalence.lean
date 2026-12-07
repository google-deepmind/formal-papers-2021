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

public import Papers.arxiv_2112_09622.MILPModel
public import Papers.arxiv_2112_09622.SimulationModel

import Mathlib.Tactic.Linarith

/-!
# Simulation-Optimization Limit Equivalence and Algebraic State Characterization

Formalizes the exact steady-state equivalence between the high-gain (`α → +∞`) dynamic simulation
limit equation (`IsLimitRegulatorState`) and zero-tolerance (`ε = 0`) MILP feasibility
(`IsMILPStepFeasible`), together with the direct algebraic proof of the regulator state
characterization theorem from `IsLimitRegulatorState` (requiring zero response-curve hypotheses)
and its concrete check-valve (`p_ℓ < p_r`) counterexample.

## Main declarations

- `SimTargetValues.toReal`, `SimTargetValues.toInfMinQ`
- `isLimitRegulatorState_iff_exists_milpStepFeasible`
- `IsLimitRegulatorState.regulatorStateCharacterization`
- `limitRegulatorState_lt_counterexample`

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Section 4 & Section 5.2 (Equation `(13.ii)`, line 492; Assumption 5.1, line 540;
  Theorem 5.3, line 550).

## Formalization Notes

- `limitRegulatorState_lt_counterexample` verifies directly on the algebraic limit equation
  `IsLimitRegulatorState` that under the reversed check-valve
  inequality `p_ℓ < p_r` printed in Theorem 5.3 (line 551), all three conclusions fail
  simultaneously, whereas `IsLimitRegulatorState.regulatorStateCharacterization` holds
  unconditionally under `p_r ≤ p_ℓ` (`s.IsNotCheckValveClosed`).
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Simulation Limit Equivalence and Direct State Characterization -/

section SimLimitBridge

namespace SimTargetValues

/-- Embed `SimTargetValues` into real-valued target values `TargetValueType → ℝ`, setting both
`minQ` and `maxQ` to `tv.qSet`. -/
def toReal (tv : SimTargetValues) : TargetValueType → ℝ
  | .minPin => tv.minPin
  | .maxPout => tv.maxPout
  | .maxPin => tv.maxPin
  | .minPout => tv.minPout
  | .maxQ => tv.qSet
  | .minQ => tv.qSet

/-- Unfolding lemma for `SimTargetValues.toReal`. -/
lemma toReal_def (tv : SimTargetValues) (x : TargetValueType) :
    tv.toReal x = match x with
      | .minPin => tv.minPin
      | .maxPout => tv.maxPout
      | .maxPin => tv.maxPin
      | .minPout => tv.minPout
      | .maxQ => tv.qSet
      | .minQ => tv.qSet := by rfl

@[simp, grind =] lemma toReal_minPin (tv : SimTargetValues) :
    tv.toReal .minPin = tv.minPin := by rfl
@[simp, grind =] lemma toReal_maxPout (tv : SimTargetValues) :
    tv.toReal .maxPout = tv.maxPout := by rfl
@[simp, grind =] lemma toReal_maxPin (tv : SimTargetValues) :
    tv.toReal .maxPin = tv.maxPin := by rfl
@[simp, grind =] lemma toReal_minPout (tv : SimTargetValues) :
    tv.toReal .minPout = tv.minPout := by rfl
@[simp, grind =] lemma toReal_maxQ (tv : SimTargetValues) : tv.toReal .maxQ = tv.qSet := by rfl
@[simp, grind =] lemma toReal_minQ (tv : SimTargetValues) : tv.toReal .minQ = tv.qSet := by rfl

end SimTargetValues

private lemma sim_ws_iff (tv : SimTargetValues) (s : OperationPoint) (x : TargetValueType) :
    IsWeaklySatisfied tv.toReal s x ↔ match x with
      | .minPin => tv.minPin ≤ s.pLeft
      | .maxPout => s.pRight ≤ tv.maxPout
      | .maxPin => s.pLeft ≤ tv.maxPin
      | .minPout => tv.minPout ≤ s.pRight
      | .maxQ => s.flow ≤ tv.qSet
      | .minQ => tv.qSet ≤ s.flow := by
  cases x <;> simp [isWeaklySatisfied_iff]

private lemma sim_wv_iff (tv : SimTargetValues) (s : OperationPoint) (x : TargetValueType) :
    IsWeaklyViolated tv.toReal s x ↔ match x with
      | .minPin => s.pLeft ≤ tv.minPin
      | .maxPout => tv.maxPout ≤ s.pRight
      | .maxPin => tv.maxPin ≤ s.pLeft
      | .minPout => s.pRight ≤ tv.minPout
      | .maxQ => tv.qSet ≤ s.flow
      | .minQ => s.flow ≤ tv.qSet := by
  cases x <;> simp [isWeaklyViolated_iff]

private lemma sim_closed_witness {tv : SimTargetValues} {s : OperationPoint}
    (hs : s.IsPhysical) (hq0 : s.flow = 0)
    (hcase : s.pLeft ≤ s.pRight ∨ s.pLeft ≤ tv.minPin ∨ tv.maxPout ≤ s.pRight ∨
      (tv.qSet ≤ 0 ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight)) :
    ∃ (v : BasicRegulatorPoint) (c : StaPushCombi),
      v.state = s ∧ IsBasicRegulatorFeasible v ∧
      ((v.mCv = 1) ∨ (v.mCv = 0 ∧ v.mCl = 1 ∧ c ∈ staPushClosed ∧
        CombiTVConstraints targetValueFinset c 0 tv.toReal v.state)) := by
  have hvCl := IsBasicRegulatorFeasible.of_mode (m := .closed) hs (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun _ ↦ hq0) (fun h ↦ by cases h)
  rcases hcase with hcv | hminP | hmaxP | ⟨hq, hmaxIn, hminOut⟩
  · exact ⟨BasicRegulatorPoint.ofMode .checkValveClosed s, ⟨none, .maxQ⟩, rfl,
      IsBasicRegulatorFeasible.of_mode hs (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun _ ↦ ⟨hcv, hq0⟩), Or.inl (by simp)⟩
  · refine ⟨BasicRegulatorPoint.ofMode .closed s, ⟨none, .minPin⟩, rfl, hvCl,
      Or.inr ⟨by simp, by simp, by simp [staPushClosed_def], ?_⟩⟩
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ (sim_wv_iff _ _ .minPin).mpr (by simp [hminP]),
      fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
  · refine ⟨BasicRegulatorPoint.ofMode .closed s, ⟨none, .maxPout⟩, rfl, hvCl,
      Or.inr ⟨by simp, by simp, by simp [staPushClosed_def], ?_⟩⟩
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ (sim_wv_iff _ _ .maxPout).mpr (by simp [hmaxP]),
      fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
  · by_cases hminP : s.pLeft ≤ tv.minPin
    · refine ⟨BasicRegulatorPoint.ofMode .closed s, ⟨none, .minPin⟩, rfl, hvCl,
        Or.inr ⟨by simp, by simp, by simp [staPushClosed_def], ?_⟩⟩
      rw [combiTVConstraints_iff]
      exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ (sim_wv_iff _ _ .minPin).mpr (by simp [hminP]),
        fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
    · by_cases hmaxP : tv.maxPout ≤ s.pRight
      · refine ⟨BasicRegulatorPoint.ofMode .closed s, ⟨none, .maxPout⟩, rfl, hvCl,
          Or.inr ⟨by simp, by simp, by simp [staPushClosed_def], ?_⟩⟩
        rw [combiTVConstraints_iff]
        exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ (sim_wv_iff _ _ .maxPout).mpr (by simp [hmaxP]),
          fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
      · push Not at hminP hmaxP
        refine ⟨BasicRegulatorPoint.ofMode .closed s, ⟨none, .maxQ⟩, rfl, hvCl,
          Or.inr ⟨by simp, by simp, by simp [staPushClosed_def], ?_⟩⟩
        rw [combiTVConstraints_iff]
        refine ⟨fun _ h _ ↦ by simp at h,
          fun _ ↦ (sim_wv_iff _ _ .maxQ).mpr
            (by simp only [BasicRegulatorPoint.ofMode_state]; linarith),
          fun x _ _ hxGt ↦ ?_⟩
        cases x <;> first | exact absurd hxGt (by decide) |
          (rw [sim_ws_iff]; simp [hminP.le, hmaxP.le, hmaxIn, hminOut])

private lemma sim_active_or_open_of_pos_flow {tv : SimTargetValues} {s : OperationPoint}
    (hs : s.IsPhysical) (hcv : s.pRight ≤ s.pLeft) (hminP : tv.minPin ≤ s.pLeft)
    (hmaxP : s.pRight ≤ tv.maxPout)
    (hbd : ((s.pLeft = s.pRight ∨ s.pLeft = tv.minPin ∨ s.pRight = tv.maxPout) ∧
        (s.flow ≤ tv.qSet ∨ tv.maxPin ≤ s.pLeft ∨ s.pRight ≤ tv.minPout)) ∨
      (tv.qSet ≤ s.flow ∧ s.pLeft ≤ tv.maxPin ∧ tv.minPout ≤ s.pRight ∧
        (s.flow = tv.qSet ∨ s.pLeft = tv.maxPin ∨ s.pRight = tv.minPout))) :
    ∃ (v : BasicRegulatorPoint) (c : StaPushCombi),
      v.state = s ∧ IsBasicRegulatorFeasible v ∧ v.mCv = 0 ∧
      ((v.mAc = 1 ∧ c ∈ staPushActive) ∨ (v.mOp = 1 ∧ c ∈ staPushOpen)) ∧
      CombiTVConstraints targetValueFinset c 0 tv.toReal v.state := by
  have hvAc := IsBasicRegulatorFeasible.of_mode (m := .active) hs (fun _ ↦ hcv)
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
  rcases hbd with ⟨hL, hR⟩ | ⟨hq, hmaxIn, hminOut, hEq⟩
  · have hP : ∃ p : TargetValueType, p.direction = .opening ∧
        IsWeaklyViolated tv.toReal s p ∧
        ∀ x : TargetValueType, p.priority < x.priority → IsWeaklySatisfied tv.toReal s x := by
      rcases lt_or_ge s.pLeft tv.maxPin with h1 | h1
      · rcases lt_or_ge tv.minPout s.pRight with h2 | h2
        · have hqle : s.flow ≤ tv.qSet := by rcases hR with h | h | h <;> linarith
          refine ⟨.minQ, rfl, (sim_wv_iff _ _ .minQ).mpr hqle, fun x hx ↦ ?_⟩
          cases x <;> first | exact absurd hx (by decide) |
            (rw [sim_ws_iff]; simp [hminP, hmaxP, h1.le, h2.le, hqle])
        · refine ⟨.minPout, rfl, (sim_wv_iff _ _ .minPout).mpr h2, fun x hx ↦ ?_⟩
          cases x <;> first | exact absurd hx (by decide) | (rw [sim_ws_iff]; simp [hminP, hmaxP])
      · refine ⟨.maxPin, rfl, (sim_wv_iff _ _ .maxPin).mpr h1, fun x hx ↦ ?_⟩
        cases x <;> first | exact absurd hx (by decide) | (rw [sim_ws_iff]; simp [hminP, hmaxP])
    obtain ⟨p, hpDir, hpVi, hpSa⟩ := hP
    rcases hL with hOp | hMinP | hMaxP
    · have hvOp := IsBasicRegulatorFeasible.of_mode (m := .open) hs (fun h ↦ by cases h)
        (fun _ ↦ hOp) (fun h ↦ by cases h) (fun h ↦ by cases h)
      refine ⟨BasicRegulatorPoint.ofMode .open s, ⟨none, p⟩, rfl, hvOp, by simp,
        Or.inr ⟨by simp, (mem_staPushOpen_iff _).mpr ⟨rfl, hpDir⟩⟩, ?_⟩
      rw [combiTVConstraints_iff]
      exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ hpVi, fun x _ _ hx ↦ hpSa x hx⟩
    · refine ⟨BasicRegulatorPoint.ofMode .active s, ⟨some .minPin, p⟩, rfl, hvAc, by simp,
        Or.inl ⟨by simp, (mem_staPushActive_iff _).mpr ⟨.minPin, rfl,
          by cases p <;> first | exact absurd hpDir (by decide) | decide,
          by simp [hpDir]⟩⟩, ?_⟩
      rw [combiTVConstraints_iff]
      refine ⟨fun u hu _ ↦ ?_, fun _ ↦ hpVi, fun x _ _ hx ↦ hpSa x hx⟩
      have hEq : u = .minPin := (Option.some.inj hu).symm
      subst hEq; rw [isEpsTight_zero_iff_eq]; simp [hMinP]
    · refine ⟨BasicRegulatorPoint.ofMode .active s, ⟨some .maxPout, p⟩, rfl, hvAc, by simp,
        Or.inl ⟨by simp, (mem_staPushActive_iff _).mpr ⟨.maxPout, rfl,
          by cases p <;> first | exact absurd hpDir (by decide) | decide,
          by simp [hpDir]⟩⟩, ?_⟩
      rw [combiTVConstraints_iff]
      refine ⟨fun u hu _ ↦ ?_, fun _ ↦ hpVi, fun x _ _ hx ↦ hpSa x hx⟩
      have hEq : u = .maxPout := (Option.some.inj hu).symm
      subst hEq; rw [isEpsTight_zero_iff_eq]; simp [hMaxP]
  · rcases hEq with hqEq | hpInEq | hpOutEq
    · refine ⟨BasicRegulatorPoint.ofMode .active s, ⟨some .maxQ, .minQ⟩, rfl, hvAc, by simp,
        Or.inl ⟨by simp, by simp [staPushActive_def]⟩, ?_⟩
      rw [combiTVConstraints_iff]
      refine ⟨fun u hu _ ↦ ?_, fun _ ↦ (sim_wv_iff _ _ .minQ).mpr (by simp [hqEq]),
        fun x _ hne hx ↦ ?_⟩
      · have hEq' : u = .maxQ := (Option.some.inj hu).symm
        subst hEq'; rw [isEpsTight_zero_iff_eq]; simp [hqEq]
      · cases x <;> first | exact absurd rfl hne | exact absurd hx (by decide) |
          (rw [sim_ws_iff]; simp [hminP, hmaxP, hmaxIn, hminOut])
    · refine ⟨BasicRegulatorPoint.ofMode .active s, ⟨some .maxPin, .maxQ⟩, rfl, hvAc, by simp,
        Or.inl ⟨by simp, by simp [staPushActive_def]⟩, ?_⟩
      rw [combiTVConstraints_iff]
      refine ⟨fun u hu _ ↦ ?_, fun _ ↦ (sim_wv_iff _ _ .maxQ).mpr (by simp [hq]),
        fun x _ hne hx ↦ ?_⟩
      · have hEq' : u = .maxPin := (Option.some.inj hu).symm
        subst hEq'; rw [isEpsTight_zero_iff_eq]; simp [hpInEq]
      · cases x <;> first | exact absurd rfl hne | exact absurd hx (by decide) |
          (rw [sim_ws_iff]; simp [hminP, hmaxP, hminOut])
    · refine ⟨BasicRegulatorPoint.ofMode .active s, ⟨some .minPout, .maxQ⟩, rfl, hvAc, by simp,
        Or.inl ⟨by simp, by simp [staPushActive_def]⟩, ?_⟩
      rw [combiTVConstraints_iff]
      refine ⟨fun u hu _ ↦ ?_, fun _ ↦ (sim_wv_iff _ _ .maxQ).mpr (by simp [hq]),
        fun x _ hne hx ↦ ?_⟩
      · have hEq' : u = .minPout := (Option.some.inj hu).symm
        subst hEq'; rw [isEpsTight_zero_iff_eq]; simp [hpOutEq]
      · cases x <;> first | exact absurd rfl hne | exact absurd hx (by decide) |
          (rw [sim_ws_iff]; simp [hminP, hmaxP, hmaxIn])

private lemma limit_of_active_combi {tv : SimTargetValues} {v : BasicRegulatorPoint}
    {c : StaPushCombi} (hcA : c ∈ staPushActive)
    (hcv : v.state.pRight ≤ v.state.pLeft) (hq_nn : 0 ≤ v.state.flow)
    (hcon : CombiTVConstraints targetValueFinset c 0 tv.toReal v.state) :
    IsLimitRegulatorState tv v.state := by
  rw [combiTVConstraints_iff] at hcon
  have hSat : ∀ x, c.stable ≠ some x → c.pushing.priority < x.priority →
      IsWeaklySatisfied tv.toReal v.state x := fun x ↦ hcon.2.2 x (mem_targetValueFinset x)
  have hVio : IsWeaklyViolated tv.toReal v.state c.pushing := hcon.2.1 (mem_targetValueFinset _)
  have hTig : ∀ u, c.stable = some u → tv.toReal u = v.state.eval u := fun u hu ↦
    (isEpsTight_zero_iff_eq _ _ _).mp (hcon.1 u hu (mem_targetValueFinset u))
  rw [staPushActive_def] at hcA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
  rw [isLimitRegulatorState_iff]
  rcases hq_nn.eq_or_lt with hq0 | hqpos
  · left; refine ⟨hq0.symm, ?_⟩
    rcases hcA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hTig .maxQ rfl; have h2 := hSat .maxPin (by simp) (by decide)
      have h3 := hSat .minPout (by simp) (by decide)
      rw [sim_ws_iff] at h2 h3; simp only [SimTargetValues.toReal_maxQ, OperationPoint.eval_maxQ]
        at h1
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, h2, h3⟩))
    · have h1 := hTig .minPin rfl; simp at h1; exact Or.inr (Or.inl h1.ge)
    · have h1 := hTig .minPin rfl; simp at h1; exact Or.inr (Or.inl h1.ge)
    · have h1 := hTig .minPin rfl; simp at h1; exact Or.inr (Or.inl h1.ge)
    · have h1 := hTig .maxPin rfl; have h2 := hSat .minPout (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, h1.ge, h2⟩))
    · have h1 := hTig .maxPout rfl; simp at h1; exact Or.inr (Or.inr (Or.inl h1.le))
    · have h1 := hTig .maxPout rfl; simp at h1; exact Or.inr (Or.inr (Or.inl h1.le))
    · have h1 := hTig .maxPout rfl; simp at h1; exact Or.inr (Or.inr (Or.inl h1.le))
    · have h1 := hTig .minPout rfl; have h2 := hSat .maxPin (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, h2, h1.le⟩))
  · right; refine ⟨hqpos, hcv, ?_⟩
    rcases hcA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hTig .maxQ rfl; have h2 := hSat .minPin (by simp) (by decide)
      have h3 := hSat .maxPout (by simp) (by decide); have h4 := hSat .maxPin (by simp) (by decide)
      have h5 := hSat .minPout (by simp) (by decide)
      rw [sim_ws_iff] at h2 h3 h4 h5; simp at h1
      exact ⟨h2, h3, Or.inr ⟨by linarith, h4, h5, Or.inl h1.symm⟩⟩
    · have h1 := hTig .minPin rfl; have h2 := hSat .maxPout (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h1.le, h2, Or.inl ⟨Or.inr (Or.inl h1.symm), Or.inr (Or.inl hVio)⟩⟩
    · have h1 := hTig .minPin rfl; have h2 := hSat .maxPout (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h1.le, h2, Or.inl ⟨Or.inr (Or.inl h1.symm), Or.inr (Or.inr hVio)⟩⟩
    · have h1 := hTig .minPin rfl; have h2 := hSat .maxPout (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h1.le, h2, Or.inl ⟨Or.inr (Or.inl h1.symm), Or.inl hVio⟩⟩
    · have h1 := hTig .maxPin rfl; have h2 := hSat .minPin (by simp) (by decide)
      have h3 := hSat .maxPout (by simp) (by decide); have h4 := hSat .minPout (by simp) (by decide)
      rw [sim_ws_iff] at h2 h3 h4; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h2, h3, Or.inr ⟨hVio, h1.ge, h4, Or.inr (Or.inl h1.symm)⟩⟩
    · have h1 := hTig .maxPout rfl; have h2 := hSat .minPin (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h2, h1.ge, Or.inl ⟨Or.inr (Or.inr h1.symm), Or.inr (Or.inl hVio)⟩⟩
    · have h1 := hTig .maxPout rfl; have h2 := hSat .minPin (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h2, h1.ge, Or.inl ⟨Or.inr (Or.inr h1.symm), Or.inr (Or.inr hVio)⟩⟩
    · have h1 := hTig .maxPout rfl; have h2 := hSat .minPin (by simp) (by decide)
      rw [sim_ws_iff] at h2; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h2, h1.ge, Or.inl ⟨Or.inr (Or.inr h1.symm), Or.inl hVio⟩⟩
    · have h1 := hTig .minPout rfl; have h2 := hSat .minPin (by simp) (by decide)
      have h3 := hSat .maxPout (by simp) (by decide); have h4 := hSat .maxPin (by simp) (by decide)
      rw [sim_ws_iff] at h2 h3 h4; rw [sim_wv_iff] at hVio; simp at h1
      exact ⟨h2, h3, Or.inr ⟨hVio, h4, h1.le, Or.inr (Or.inr h1.symm)⟩⟩

private lemma limit_of_open_or_closed_combi {tv : SimTargetValues} {v : BasicRegulatorPoint}
    {c : StaPushCombi} (hv : IsBasicRegulatorFeasible v)
    (hmode : (v.mOp = 1 ∧ c ∈ staPushOpen) ∨ (v.mCl = 1 ∧ c ∈ staPushClosed))
    (hcon : CombiTVConstraints targetValueFinset c 0 tv.toReal v.state) :
    IsLimitRegulatorState tv v.state := by
  rw [combiTVConstraints_iff] at hcon
  have hSat : ∀ x, c.stable ≠ some x → c.pushing.priority < x.priority →
      IsWeaklySatisfied tv.toReal v.state x := fun x ↦ hcon.2.2 x (mem_targetValueFinset x)
  have hVio : IsWeaklyViolated tv.toReal v.state c.pushing := hcon.2.1 (mem_targetValueFinset _)
  have hq_nn : 0 ≤ v.state.flow := ((OperationPoint.isPhysical_iff _).mp hv.isPhysical).2.2
  rw [isLimitRegulatorState_iff]
  rcases hmode with ⟨hmOp, hcO⟩ | ⟨hmCl, hcC⟩
  · have hpEq : v.state.pLeft = v.state.pRight := hv.pLeft_eq_pRight_of_open hmOp
    rcases hq_nn.eq_or_lt with hq0 | hqpos
    · exact Or.inl ⟨hq0.symm, Or.inl hpEq.le⟩
    · right
      rw [staPushOpen_def] at hcO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
      rcases hcO with rfl | rfl | rfl
      · have h1 := hSat .minPin (by simp) (by decide)
        have h2 := hSat .maxPout (by simp) (by decide)
        rw [sim_ws_iff] at h1 h2; rw [sim_wv_iff] at hVio
        exact ⟨hqpos, hpEq.ge, h1, h2, Or.inl ⟨Or.inl hpEq, Or.inr (Or.inl hVio)⟩⟩
      · have h1 := hSat .minPin (by simp) (by decide)
        have h2 := hSat .maxPout (by simp) (by decide)
        rw [sim_ws_iff] at h1 h2; rw [sim_wv_iff] at hVio
        exact ⟨hqpos, hpEq.ge, h1, h2, Or.inl ⟨Or.inl hpEq, Or.inr (Or.inr hVio)⟩⟩
      · have h1 := hSat .minPin (by simp) (by decide)
        have h2 := hSat .maxPout (by simp) (by decide)
        rw [sim_ws_iff] at h1 h2; rw [sim_wv_iff] at hVio
        exact ⟨hqpos, hpEq.ge, h1, h2, Or.inl ⟨Or.inl hpEq, Or.inl hVio⟩⟩
  · have hq0 : v.state.flow = 0 := hv.flow_eq_zero_of_closed_or_cv (Or.inl hmCl)
    left; refine ⟨hq0, ?_⟩
    rw [staPushClosed_def] at hcC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcC
    rcases hcC with rfl | rfl | rfl
    · rw [sim_wv_iff] at hVio; exact Or.inr (Or.inl hVio)
    · rw [sim_wv_iff] at hVio; exact Or.inr (Or.inr (Or.inl hVio))
    · have h1 := hSat .maxPin (by simp) (by decide)
      have h2 := hSat .minPout (by simp) (by decide)
      rw [sim_ws_iff] at h1 h2; rw [sim_wv_iff] at hVio
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, h1, h2⟩))

/-- High-gain simulation limit and zero-tolerance MILP equivalence: for any physical operation
point `s` and target values `tv : SimTargetValues` within `[lb, ub]`, `s` is a high-gain limit
steady state iff there exist basic regulator variables `v` (`v.state = s`) and combination
indicators `theta` satisfying `IsMILPStepFeasible targetValueFinset lb ub 0 v tv.toReal theta`. -/
theorem isLimitRegulatorState_iff_exists_milpStepFeasible
    {tv : SimTargetValues} {s : OperationPoint} {lb ub : TargetValueType → ℝ}
    (hs : s.IsPhysical) (hbox : ∀ x ∈ targetValueFinset, tv.toReal x ∈ Set.Icc (lb x) (ub x)) :
    IsLimitRegulatorState tv s ↔
      ∃ (v : BasicRegulatorPoint) (theta : StaPushCombi → ℝ),
        IsMILPStepFeasible targetValueFinset lb ub 0 v tv.toReal theta ∧ v.state = s := by
  classical
  have hComp : ∀ c : StaPushCombi, c.IsCompatible targetValueFinset := fun c ↦
    (StaPushCombi.isCompatible_iff targetValueFinset c).mpr
      ⟨mem_targetValueFinset _, fun _ _ ↦ mem_targetValueFinset _⟩
  constructor
  · intro hLim
    rw [isLimitRegulatorState_iff] at hLim
    rcases hLim with ⟨hq0, hcase⟩ | ⟨_, hcv, hminP, hmaxP, hbd⟩
    · obtain ⟨v, c, hvS, hvF, hres⟩ := sim_closed_witness hs hq0 hcase
      rcases hres with hmCv | ⟨hmCv, hmCl, hcCl, hcon⟩
      · exact ⟨v, fun _ ↦ 0, IsMILPStepFeasible.of_checkValveClosed hvF hmCv hbox, hvS⟩
      · exact ⟨v, fun y ↦ if y = c then 1 else 0,
          IsMILPStepFeasible.of_combi hvF hmCv hbox (hComp c)
            (Or.inr (Or.inr ⟨hmCl, hcCl⟩)) hcon, hvS⟩
    · obtain ⟨v, c, hvS, hvF, hmCv, hmode, hcon⟩ :=
        sim_active_or_open_of_pos_flow hs hcv hminP hmaxP hbd
      have hmode' : (v.mAc = 1 ∧ c ∈ staPushActive) ∨ (v.mOp = 1 ∧ c ∈ staPushOpen) ∨
          (v.mCl = 1 ∧ c ∈ staPushClosed) :=
        hmode.imp id Or.inl
      exact ⟨v, fun y ↦ if y = c then 1 else 0, IsMILPStepFeasible.of_combi hvF hmCv hbox
        (hComp c) hmode' hcon, hvS⟩
  · rintro ⟨v, theta, hfeas, rfl⟩
    obtain ⟨hv, _, _, hcase⟩ := (isMILPStepFeasible_iff_combi _ _ _ _ _ _ _).mp hfeas
    rcases hcase with ⟨hmCv, _⟩ | ⟨_, c, _, _, hmode, hcon⟩
    · rw [isLimitRegulatorState_iff]
      exact Or.inl ⟨hv.flow_eq_zero_of_closed_or_cv (Or.inr hmCv),
        Or.inl (hv.pLeft_le_pRight_of_open_or_cv (Or.inr hmCv))⟩
    · rcases hmode with ⟨hmAc, hcA⟩ | ⟨hmOp, hcO⟩ | ⟨hmCl, hcC⟩
      · exact limit_of_active_combi hcA (hv.pRight_le_pLeft_of_active_or_open (Or.inl hmAc))
          ((OperationPoint.isPhysical_iff _).mp hv.isPhysical).2.2 hcon
      · exact limit_of_open_or_closed_combi hv (Or.inl ⟨hmOp, hcO⟩) hcon
      · exact limit_of_open_or_closed_combi hv (Or.inr ⟨hmCl, hcC⟩) hcon

namespace SimTargetValues

/-- Embed `SimTargetValues` into `TargetValueType → WithTop ℝ` with `minQ = ⊤` and `maxQ = qSet`,
matching the canonical infinite minimal-flow convention (`minQ = ∞`) where `minQ` is always
violated and a pushing target value always exists. -/
def toInfMinQ (tv : SimTargetValues) : TargetValueType → WithTop ℝ
  | .minPin => tv.minPin
  | .maxPout => tv.maxPout
  | .maxPin => tv.maxPin
  | .minPout => tv.minPout
  | .maxQ => tv.qSet
  | .minQ => ⊤

/-- Unfolding lemma for `SimTargetValues.toInfMinQ`. -/
lemma toInfMinQ_def (tv : SimTargetValues) (x : TargetValueType) :
    tv.toInfMinQ x = match x with
      | .minPin => (tv.minPin : WithTop ℝ)
      | .maxPout => (tv.maxPout : WithTop ℝ)
      | .maxPin => (tv.maxPin : WithTop ℝ)
      | .minPout => (tv.minPout : WithTop ℝ)
      | .maxQ => (tv.qSet : WithTop ℝ)
      | .minQ => ⊤ := by rfl

@[simp, grind =] lemma toInfMinQ_minPin (tv : SimTargetValues) :
    tv.toInfMinQ .minPin = tv.minPin := by rfl
@[simp, grind =] lemma toInfMinQ_maxPout (tv : SimTargetValues) :
    tv.toInfMinQ .maxPout = tv.maxPout := by rfl
@[simp, grind =] lemma toInfMinQ_maxPin (tv : SimTargetValues) :
    tv.toInfMinQ .maxPin = tv.maxPin := by rfl
@[simp, grind =] lemma toInfMinQ_minPout (tv : SimTargetValues) :
    tv.toInfMinQ .minPout = tv.minPout := by rfl
@[simp, grind =] lemma toInfMinQ_maxQ (tv : SimTargetValues) :
    tv.toInfMinQ .maxQ = tv.qSet := by rfl
@[simp, grind =] lemma toInfMinQ_minQ (tv : SimTargetValues) :
    tv.toInfMinQ .minQ = ⊤ := by rfl

end SimTargetValues

private lemma infMinQ_sat_iff (tv : SimTargetValues) (s : OperationPoint) (x : TargetValueType) :
    IsTVSatisfied tv.toInfMinQ s x ↔ match x with
      | .minPin => tv.minPin ≤ s.pLeft
      | .maxPout => s.pRight ≤ tv.maxPout
      | .maxPin => s.pLeft ≤ tv.maxPin
      | .minPout => tv.minPout ≤ s.pRight
      | .maxQ => s.flow ≤ tv.qSet
      | .minQ => False := by
  cases x <;> simp [isTVSatisfied_iff]

private lemma infMinQ_tight_of_eq {tv : SimTargetValues} {s : OperationPoint}
    {x : TargetValueType} (hne : x ≠ .minQ) (heq : tv.toReal x = s.eval x) :
    IsTVTight tv.toInfMinQ s x := by
  cases x <;> first | exact absurd rfl hne |
    (rw [isTVTight_iff]; simp only [SimTargetValues.toReal_minPin, SimTargetValues.toReal_maxPout,
      SimTargetValues.toReal_maxPin, SimTargetValues.toReal_minPout, SimTargetValues.toReal_maxQ,
      SimTargetValues.toInfMinQ_minPin, SimTargetValues.toInfMinQ_maxPout,
      SimTargetValues.toInfMinQ_maxPin, SimTargetValues.toInfMinQ_minPout,
      SimTargetValues.toInfMinQ_maxQ, OperationPoint.eval_minPin, OperationPoint.eval_maxPout,
      OperationPoint.eval_maxPin, OperationPoint.eval_minPout, OperationPoint.eval_maxQ] at heq ⊢;
      exact WithTop.coe_inj.mpr heq)

/-- Direct algebraic regulator state characterization from the high-gain simulation limit equation
`IsLimitRegulatorState tv s` (requiring zero response-curve assumptions): if `s` is not closed by
its check valve (`p_r ≤ p_ℓ`) and `pPush` is pushing for `tv.toInfMinQ`, then either a strictly
higher-priority opposing target value is tight at `s`, or `p_ℓ = p_r` with opening `pPush`, or
`q = 0` with closing `pPush`. -/
theorem IsLimitRegulatorState.regulatorStateCharacterization
    {tv : SimTargetValues} {s : OperationPoint} {pPush : TargetValueType}
    (hLim : IsLimitRegulatorState tv s) (hNotCv : s.IsNotCheckValveClosed)
    (hPush : IsPushingTargetValue targetValueFinset tv.toInfMinQ s pPush) :
    (∃ τ ∈ targetValueFinset, pPush.priority < τ.priority ∧ τ.direction ≠ pPush.direction ∧
      IsTVTight tv.toInfMinQ s τ) ∨
    (s.pLeft = s.pRight ∧ pPush.direction = .opening) ∨
    (s.flow = 0 ∧ pPush.direction = .closing) := by
  rw [OperationPoint.isNotCheckValveClosed_iff] at hNotCv
  have hpViol : ¬ IsTVSatisfied tv.toInfMinQ s pPush :=
    (isTVViolated_iff _ _ _).mp ((isPushingTargetValue_iff _ _ _ _).mp hPush).2.1
  have hHi : ∀ x : TargetValueType, pPush.priority < x.priority → IsTVSatisfied tv.toInfMinQ s x :=
    fun x hx ↦ hPush.higher_priority_isTVSatisfied (mem_targetValueFinset x) hx
  rw [isLimitRegulatorState_iff] at hLim
  cases pPush
  · rw [infMinQ_sat_iff] at hpViol
    rcases hLim with ⟨hq0, _⟩ | ⟨_, _, hminP, _⟩
    · exact Or.inr (Or.inr ⟨hq0, rfl⟩)
    · exact absurd hminP hpViol
  · rw [infMinQ_sat_iff] at hpViol
    rcases hLim with ⟨hq0, _⟩ | ⟨_, _, _, hmaxP, _⟩
    · exact Or.inr (Or.inr ⟨hq0, rfl⟩)
    · exact absurd hmaxP hpViol
  · rw [infMinQ_sat_iff] at hpViol
    have h1 : tv.minPin ≤ s.pLeft := (infMinQ_sat_iff tv s .minPin).mp (hHi .minPin (by decide))
    have h2 : s.pRight ≤ tv.maxPout := (infMinQ_sat_iff tv s .maxPout).mp (hHi .maxPout (by decide))
    rcases hLim with ⟨_, hpr | hmn | hmx | ⟨_, hmxIn, _⟩⟩ | ⟨_, _, _, _, ⟨hbd, _⟩ | ⟨_, hmxIn, _⟩⟩
    · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact absurd hmxIn hpViol
    · rcases hbd with hpEq | hmnEq | hmxEq
      · exact Or.inr (Or.inl ⟨hpEq, rfl⟩)
      · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmnEq])⟩
      · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmxEq])⟩
    · exact absurd hmxIn hpViol
  · rw [infMinQ_sat_iff] at hpViol
    have h1 : tv.minPin ≤ s.pLeft := (infMinQ_sat_iff tv s .minPin).mp (hHi .minPin (by decide))
    have h2 : s.pRight ≤ tv.maxPout := (infMinQ_sat_iff tv s .maxPout).mp (hHi .maxPout (by decide))
    rcases hLim with ⟨_, hpr | hmn | hmx | ⟨_, _, hmnOut⟩⟩ |
      ⟨_, _, _, _, ⟨hbd, _⟩ | ⟨_, _, hmnOut, _⟩⟩
    · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact absurd hmnOut hpViol
    · rcases hbd with hpEq | hmnEq | hmxEq
      · exact Or.inr (Or.inl ⟨hpEq, rfl⟩)
      · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmnEq])⟩
      · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmxEq])⟩
    · exact absurd hmnOut hpViol
  · rw [infMinQ_sat_iff] at hpViol
    have hmxIn : s.pLeft ≤ tv.maxPin := (infMinQ_sat_iff tv s .maxPin).mp (hHi .maxPin (by decide))
    have hmnOut : tv.minPout ≤ s.pRight :=
      (infMinQ_sat_iff tv s .minPout).mp (hHi .minPout (by decide))
    rcases hLim with ⟨hq0, _⟩ | ⟨_, _, _, _, ⟨_, hq | h1 | h2⟩ | ⟨_, _, _, hq | h1 | h2⟩⟩
    · exact Or.inr (Or.inr ⟨hq0, rfl⟩)
    · exact absurd hq hpViol
    · exact Or.inl ⟨.maxPin, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact Or.inl ⟨.minPout, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact absurd hq.le hpViol
    · exact Or.inl ⟨.maxPin, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp [h1])⟩
    · exact Or.inl ⟨.minPout, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp [h2])⟩
  · have h1 : tv.minPin ≤ s.pLeft := (infMinQ_sat_iff tv s .minPin).mp (hHi .minPin (by decide))
    have h2 : s.pRight ≤ tv.maxPout := (infMinQ_sat_iff tv s .maxPout).mp (hHi .maxPout (by decide))
    have hq : s.flow ≤ tv.qSet := (infMinQ_sat_iff tv s .maxQ).mp (hHi .maxQ (by decide))
    rcases hLim with ⟨hq0, hpr | hmn | hmx | ⟨hq0', _⟩⟩ | ⟨_, _, _, _, ⟨hbd, _⟩ | ⟨hqge, _⟩⟩
    · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩
    · exact Or.inl ⟨.maxQ, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp [hq0]; linarith)⟩
    · rcases hbd with hpEq | hmnEq | hmxEq
      · exact Or.inr (Or.inl ⟨hpEq, rfl⟩)
      · exact Or.inl ⟨.minPin, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmnEq])⟩
      · exact Or.inl ⟨.maxPout, mem_targetValueFinset _, by decide, by decide,
          infMinQ_tight_of_eq (by decide) (by simp [hmxEq])⟩
    · exact Or.inl ⟨.maxQ, mem_targetValueFinset _, by decide, by decide,
        infMinQ_tight_of_eq (by decide) (by simp; linarith)⟩

/-- Direct limit-equation check-valve counterexample (`p_ℓ < p_r`): at `s = ⟨40, 50, 0⟩` and
`tv = ⟨35, 55, 100, 40, 10⟩`, `s` is a physical steady state of the high-gain limit equation
`IsLimitRegulatorState tv s` with `s.IsCheckValveClosed` (`40 < 50`) and unique pushing target
value `.minQ` for `tv.toInfMinQ`, while all three state-characterization conclusions fail. -/
theorem limitRegulatorState_lt_counterexample :
    let s : OperationPoint := ⟨40, 50, 0⟩
    let tv : SimTargetValues := ⟨35, 55, 100, 40, 10⟩
    s.IsPhysical ∧ s.IsCheckValveClosed ∧ IsLimitRegulatorState tv s ∧
      IsPushingTargetValue targetValueFinset tv.toInfMinQ s .minQ ∧
      ¬ (∃ τ ∈ targetValueFinset, TargetValueType.minQ.priority < τ.priority ∧
        τ.direction ≠ TargetValueType.minQ.direction ∧ IsTVTight tv.toInfMinQ s τ) ∧
      ¬ (s.pLeft = s.pRight ∧ TargetValueType.minQ.direction = .opening) ∧
      ¬ (s.flow = 0 ∧ TargetValueType.minQ.direction = .closing) := by
  intro s tv
  have hLim : IsLimitRegulatorState tv s := by
    rw [isLimitRegulatorState_iff]; exact Or.inl ⟨rfl, Or.inl (by norm_num [s])⟩
  have hPush : IsPushingTargetValue targetValueFinset tv.toInfMinQ s .minQ := by
    rw [isPushingTargetValue_iff]
    refine ⟨mem_targetValueFinset .minQ,
      isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ rfl, fun x _ hxV ↦ ?_⟩
    rcases eq_or_ne x .minQ with rfl | hne
    · exact le_rfl
    · refine absurd ?_ ((isTVViolated_iff _ _ _).mp hxV)
      cases x <;> first | exact absurd rfl hne | (rw [infMinQ_sat_iff]; norm_num [tv, s])
  refine ⟨by rw [OperationPoint.isPhysical_iff]; norm_num [s],
    by rw [OperationPoint.isCheckValveClosed_iff]; norm_num [s],
    hLim, hPush, ?_, by norm_num [s], by simp⟩
  rintro ⟨τ, _, hPrio, _, hTight⟩
  rw [isTVTight_iff] at hTight
  cases τ <;> first | (simp at hPrio; done) |
    (simp only [SimTargetValues.toInfMinQ_minPin, SimTargetValues.toInfMinQ_maxPout,
      SimTargetValues.toInfMinQ_maxPin, SimTargetValues.toInfMinQ_minPout,
      SimTargetValues.toInfMinQ_maxQ, OperationPoint.eval_minPin, OperationPoint.eval_maxPout,
      OperationPoint.eval_maxPin, OperationPoint.eval_minPout, OperationPoint.eval_maxQ,
      tv, s, WithTop.coe_inj] at hTight; norm_num at hTight)

end SimLimitBridge

end Papers.arxiv_2112_09622

end
