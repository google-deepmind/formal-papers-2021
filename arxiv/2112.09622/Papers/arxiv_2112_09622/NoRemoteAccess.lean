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

public import Papers.arxiv_2112_09622.LimitEquivalence

import Mathlib.Tactic.Linarith

/-!
# Regulators Without Remote Access and Multi-Step Horizon Witnesses

Formalizes the target-value embedding and bidirectional MILP characterization for regulators
without remote access (`noRemoteExisting = {minPin, maxPout, minPout}`) controlling a single outlet
pressure set-point `p^set`, together with joint multi-step temporal MILP horizon, tolerance
sharpness, and simulation–optimization equivalence witnesses.

## Main declarations

- `noRemoteExisting`, `noRemoteTargetValues`
- `noRemote_isPushing_characterization`
- `noRemote_milpStepFeasible_modes`
- `noRemote_milpStepFeasible_zero_pLeft_counterexample`
- `noRemote_exists_isMILPStepFeasible`
- `milpHorizon_witness`

## Source correspondence

Corresponds to Section 5.3 (lines 667--728) of `main_arxiv.tex`
(`arXiv:2112.09622v1`, 2021-12-17).

## Formalization Notes

- `noRemote_milpStepFeasible_modes` assumes `0 < v.state.pLeft` rather than `0 ≤ v.state.pLeft`:
  in the weak-inequality MILP at `ε = 0`, `v.state.pLeft = 0 = tv .minPin` makes `.minPin`
  simultaneously weakly violated and `0`-tight, admitting spurious active and closed solutions
  with `p_r < pSet` (`noRemote_milpStepFeasible_zero_pLeft_counterexample`).
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Regulators Without Remote Access -/

section NoRemoteAccess

/-- Target value subset `{minPin, maxPout, minPout}` used to represent regulators without remote
access controlling a single outlet pressure set-point `p^set`. -/
@[expose] def noRemoteExisting : Finset TargetValueType := { .minPin, .maxPout, .minPout }

/-- Unfolding lemma for `noRemoteExisting`. -/
lemma noRemoteExisting_def :
    noRemoteExisting = ({ .minPin, .maxPout, .minPout } : Finset TargetValueType) := by rfl

/-- Extended-real target-value configuration embedding a regulator without remote access
(`minPin = 0`, `maxPout = pSet`, `minPout = ⊤`). -/
def noRemoteTargetValues (pSet : ℝ) : TargetValueType → WithTop ℝ
  | .minPin => (0 : ℝ) | .maxPout => (pSet : ℝ)
  | _ => ⊤

@[simp, grind =] lemma noRemoteTargetValues_minPin (pSet : ℝ) :
    noRemoteTargetValues pSet .minPin = (0 : ℝ) := by rfl
@[simp, grind =] lemma noRemoteTargetValues_maxPout (pSet : ℝ) :
    noRemoteTargetValues pSet .maxPout = (pSet : ℝ) := by rfl
@[simp, grind =] lemma noRemoteTargetValues_minPout (pSet : ℝ) :
    noRemoteTargetValues pSet .minPout = ⊤ := by rfl

/-- Extended-real pushing characterization for a regulator without remote access on
`noRemoteExisting` when `0 ≤ s.pLeft`: closed mode (`pSet < s.pRight`) pushes `.maxPout`, open
mode (`s.pRight < pSet`) uniquely pushes `.minPout`, and set-point equilibrium (`s.pRight = pSet`)
holds `.maxPout` tight while pushing `.minPout`. -/
theorem noRemote_isPushing_characterization {pSet : ℝ} {s : OperationPoint} (hpL : 0 ≤ s.pLeft) :
    (pSet < s.pRight →
      IsPushingTargetValue noRemoteExisting (noRemoteTargetValues pSet) s .maxPout) ∧
    (s.pRight < pSet → ∀ p : TargetValueType,
      IsPushingTargetValue noRemoteExisting (noRemoteTargetValues pSet) s p ↔ p = .minPout) ∧
    (s.pRight = pSet → IsTVTight (noRemoteTargetValues pSet) s .maxPout ∧
      IsPushingTargetValue noRemoteExisting (noRemoteTargetValues pSet) s .minPout) := by
  have hminPinSat : IsTVSatisfied (noRemoteTargetValues pSet) s .minPin := by
    rw [isTVSatisfied_iff]; simp [hpL]
  have hminPoutViol : IsTVViolated (noRemoteTargetValues pSet) s .minPout :=
    isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minPout
      (noRemoteTargetValues_minPout pSet)
  refine ⟨fun hgt ↦ ?_, fun hlt p ↦ ?_, fun heq ↦ ?_⟩
  · rw [isPushingTargetValue_iff]
    refine ⟨by simp [noRemoteExisting_def], ?_, fun x _ _ ↦ x.priority_le_four⟩
    rw [isTVViolated_iff_lt]; simp [hgt]
  · have hmaxPoutSat : IsTVSatisfied (noRemoteTargetValues pSet) s .maxPout := by
      rw [isTVSatisfied_iff]; simp [hlt.le]
    constructor
    · intro hpPush
      rcases (isPushingTargetValue_iff _ _ _ _).mp hpPush with ⟨hpMem, hpViol, _⟩
      rw [noRemoteExisting_def] at hpMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem
      rcases hpMem with rfl | rfl | rfl
      · exact absurd hminPinSat ((isTVViolated_iff _ _ _).mp hpViol)
      · exact absurd hmaxPoutSat ((isTVViolated_iff _ _ _).mp hpViol)
      · rfl
    · rintro rfl
      rw [isPushingTargetValue_iff]
      refine ⟨by simp [noRemoteExisting_def], hminPoutViol, fun x hxMem hxViol ↦ ?_⟩
      rw [noRemoteExisting_def] at hxMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
      rcases hxMem with rfl | rfl | rfl
      · exact absurd hminPinSat ((isTVViolated_iff _ _ _).mp hxViol)
      · exact absurd hmaxPoutSat ((isTVViolated_iff _ _ _).mp hxViol)
      · exact le_rfl
  · have htight : IsTVTight (noRemoteTargetValues pSet) s .maxPout := by
      rw [isTVTight_iff]; simp [heq]
    refine ⟨htight, (isPushingTargetValue_iff _ _ _ _).mpr
      ⟨by simp [noRemoteExisting_def], hminPoutViol, fun x hxMem hxViol ↦ ?_⟩⟩
    rw [noRemoteExisting_def] at hxMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
    rcases hxMem with rfl | rfl | rfl
    · exact absurd hminPinSat ((isTVViolated_iff _ _ _).mp hxViol)
    · exact absurd htight.isTVSatisfied ((isTVViolated_iff _ _ _).mp hxViol)
    · exact le_rfl

/-- MILP mode characterization for regulators without remote access (`noRemoteExisting`):
under `tv .minPin = 0 < v.state.pLeft`, `tv .maxPout = pSet`, and `v.mCv = 0`, zero-tolerance
MILP feasibility enforces `v.mOp = 1 → p_r ≤ pSet`, `v.mAc = 1 → p_r = pSet`, and
`v.mCl = 1 → pSet ≤ p_r`. -/
theorem noRemote_milpStepFeasible_modes {lb ub : TargetValueType → ℝ} {pSet : ℝ}
    {v : BasicRegulatorPoint} {tv : TargetValueType → ℝ} {theta : StaPushCombi → ℝ}
    (hfeas : IsMILPStepFeasible noRemoteExisting lb ub 0 v tv theta)
    (hmCv : v.mCv = 0) (hminPin : tv .minPin = 0) (hmaxPout : tv .maxPout = pSet)
    (hpL : 0 < v.state.pLeft) :
    (v.mOp = 1 ∧ v.state.pRight ≤ pSet) ∨
    (v.mAc = 1 ∧ v.state.pRight = pSet) ∨
    (v.mCl = 1 ∧ pSet ≤ v.state.pRight) := by
  obtain ⟨_, _, _, hcase⟩ := (isMILPStepFeasible_iff_combi _ _ _ _ _ _ _).mp hfeas
  rcases hcase with ⟨h1, _⟩ | ⟨_, c, hcAll, _, hmode, hcon⟩
  · linarith
  · have hcComp : c.IsCompatible noRemoteExisting :=
      ((mem_staPushAllOn_iff noRemoteExisting c).mp hcAll).2
    rw [combiTVConstraints_iff] at hcon
    have hminPin_mem : TargetValueType.minPin ∈ noRemoteExisting := by simp [noRemoteExisting_def]
    have hmaxPout_mem : TargetValueType.maxPout ∈ noRemoteExisting := by simp [noRemoteExisting_def]
    rcases hmode with ⟨hmAc, hcA⟩ | ⟨hmOp, hcO⟩ | ⟨hmCl, hcC⟩
    · rw [staPushActive_def] at hcA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
      rw [StaPushCombi.isCompatible_iff] at hcComp
      rcases hcA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hcComp.1 (by decide)
      · exact absurd hcComp.1 (by decide)
      · have hEq := (isEpsTight_zero_iff_eq _ _ _).mp (hcon.1 .minPin rfl hminPin_mem)
        simp [hminPin] at hEq; linarith
      · exact absurd hcComp.1 (by decide)
      · exact absurd hcComp.1 (by decide)
      · exact absurd hcComp.1 (by decide)
      · have hEq := (isEpsTight_zero_iff_eq _ _ _).mp (hcon.1 .maxPout rfl hmaxPout_mem)
        simp [hmaxPout] at hEq; exact Or.inr (Or.inl ⟨hmAc, hEq.symm⟩)
      · exact absurd hcComp.1 (by decide)
      · exact absurd hcComp.1 (by decide)
    · rw [staPushOpen_def] at hcO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcO
      rw [StaPushCombi.isCompatible_iff] at hcComp
      rcases hcO with rfl | rfl | rfl
      · exact absurd hcComp.1 (by simp [noRemoteExisting_def])
      · have hSat := hcon.2.2 .maxPout hmaxPout_mem (by simp) (by decide)
        rw [isWeaklySatisfied_iff] at hSat
        simp only [TargetValueType.isLowerBound_maxPout, Bool.false_eq_true, ↓reduceIte,
          OperationPoint.eval_maxPout, hmaxPout] at hSat
        exact Or.inl ⟨hmOp, hSat⟩
      · exact absurd hcComp.1 (by simp [noRemoteExisting_def])
    · rw [staPushClosed_def] at hcC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcC
      rw [StaPushCombi.isCompatible_iff] at hcComp
      rcases hcC with rfl | rfl | rfl
      · have hV := hcon.2.1 hminPin_mem
        rw [isWeaklyViolated_iff] at hV
        simp [hminPin] at hV
        linarith
      · have hV := hcon.2.1 hmaxPout_mem
        rw [isWeaklyViolated_iff] at hV
        simp only [TargetValueType.isLowerBound_maxPout, Bool.false_eq_true, ↓reduceIte,
          OperationPoint.eval_maxPout, hmaxPout] at hV
        exact Or.inr (Or.inr ⟨hmCl, hV⟩)
      · exact absurd hcComp.1 (by simp [noRemoteExisting_def])

/-- Converse MILP covering theorem for regulators without remote access (`noRemoteExisting`):
any physical state `s` and mode `m` obeying the classical outlet set-point law at `pSet`
(`open` when `p_ℓ = p_r ≤ pSet`, `active` when `p_r ≤ p_ℓ` and `p_r = pSet`, `closed` when
`q = 0` and `pSet ≤ p_r`, or `checkValveClosed` when `p_ℓ ≤ p_r` and `q = 0`) is zero-tolerance
MILP feasible on `noRemoteExisting` with `tv .minPin = 0`, `tv .maxPout = pSet`, and
`tv .minPout = M` for any box-feasible `M ≥ s.pRight`. -/
theorem noRemote_exists_isMILPStepFeasible {lb ub : TargetValueType → ℝ} {pSet M : ℝ}
    {m : RegulatorMode} {s : OperationPoint} (hs : s.IsPhysical)
    (h0 : (0 : ℝ) ∈ Set.Icc (lb .minPin) (ub .minPin))
    (hpSet : pSet ∈ Set.Icc (lb .maxPout) (ub .maxPout))
    (hM : M ∈ Set.Icc (lb .minPout) (ub .minPout)) (hMpR : s.pRight ≤ M)
    (hCv : m = .checkValveClosed → s.pLeft ≤ s.pRight ∧ s.flow = 0)
    (hOp : m = .open → s.pLeft = s.pRight ∧ s.pRight ≤ pSet)
    (hAc : m = .active → s.pRight ≤ s.pLeft ∧ s.pRight = pSet)
    (hCl : m = .closed → s.flow = 0 ∧ pSet ≤ s.pRight) :
    ∃ (tv : TargetValueType → ℝ) (theta : StaPushCombi → ℝ),
      tv .minPin = 0 ∧ tv .maxPout = pSet ∧ tv .minPout = M ∧
      IsMILPStepFeasible noRemoteExisting lb ub 0 (BasicRegulatorPoint.ofMode m s) tv theta := by
  let tv : TargetValueType → ℝ := fun
    | .minPin => 0 | .maxPout => pSet | .minPout => M | x => lb x
  have hbox : ∀ x ∈ noRemoteExisting, tv x ∈ Set.Icc (lb x) (ub x) := fun x hx ↦ by
    rw [noRemoteExisting_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact hpSet
    · exact hM
  have hv : IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode m s) :=
    IsBasicRegulatorFeasible.of_mode hs (fun h ↦ (hAc h).1) (fun h ↦ (hOp h).1)
      (fun h ↦ (hCl h).1) hCv
  have hpL : 0 ≤ s.pLeft := ((OperationPoint.isPhysical_iff s).mp hs).1
  cases m
  · refine ⟨tv, fun y ↦ if y = ⟨some .maxPout, .minPout⟩ then 1 else 0, rfl, rfl, rfl,
      IsMILPStepFeasible.of_combi hv (by simp) hbox
        ((StaPushCombi.isCompatible_iff noRemoteExisting _).mpr
          ⟨by simp [noRemoteExisting_def], fun u hu ↦ by
            cases Option.some.inj hu.symm; simp [noRemoteExisting_def]⟩)
        (Or.inl ⟨by simp, by simp [staPushActive_def]⟩) ?_⟩
    rw [combiTVConstraints_iff]
    refine ⟨fun u hu _ ↦ ?_, fun _ ↦ by rw [isWeaklyViolated_iff]; simp [tv, hMpR],
      fun x hxMem hxNe hxGt ↦ ?_⟩
    · cases Option.some.inj hu.symm
      rw [isEpsTight_zero_iff_eq]; simp [tv, (hAc rfl).2]
    · rw [noRemoteExisting_def] at hxMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
      rcases hxMem with rfl | rfl | rfl
      · rw [isWeaklySatisfied_iff]; simp [tv, hpL]
      · exact absurd rfl hxNe
      · exact absurd hxGt (by decide)
  · refine ⟨tv, fun y ↦ if y = ⟨none, .minPout⟩ then 1 else 0, rfl, rfl, rfl,
      IsMILPStepFeasible.of_combi hv (by simp) hbox
        ((StaPushCombi.isCompatible_iff noRemoteExisting _).mpr
          ⟨by simp [noRemoteExisting_def], fun _ h ↦ by simp at h⟩)
        (Or.inr (Or.inl ⟨by simp, by simp [staPushOpen_def]⟩)) ?_⟩
    rw [combiTVConstraints_iff]
    refine ⟨fun _ h _ ↦ by simp at h, fun _ ↦ by rw [isWeaklyViolated_iff]; simp [tv, hMpR],
      fun x hxMem _ hxGt ↦ ?_⟩
    rw [noRemoteExisting_def] at hxMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
    rcases hxMem with rfl | rfl | rfl
    · rw [isWeaklySatisfied_iff]; simp [tv, hpL]
    · rw [isWeaklySatisfied_iff]; simp [tv, (hOp rfl).2]
    · exact absurd hxGt (by decide)
  · refine ⟨tv, fun y ↦ if y = ⟨none, .maxPout⟩ then 1 else 0, rfl, rfl, rfl,
      IsMILPStepFeasible.of_combi hv (by simp) hbox
        ((StaPushCombi.isCompatible_iff noRemoteExisting _).mpr
          ⟨by simp [noRemoteExisting_def], fun _ h ↦ by simp at h⟩)
        (Or.inr (Or.inr ⟨by simp, by simp [staPushClosed_def]⟩)) ?_⟩
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp at h,
      fun _ ↦ by rw [isWeaklyViolated_iff]; simp [tv, (hCl rfl).2],
      fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
  · exact ⟨tv, fun _ ↦ 0, rfl, rfl, rfl, IsMILPStepFeasible.of_checkValveClosed hv (by simp) hbox⟩

/-- Sharpness of `0 < v.state.pLeft` in `noRemote_milpStepFeasible_modes`: when `p_ℓ = 0`, setting
`tv .minPin = 0` allows `.minPin` to be both `0`-tight and weakly violated, admitting both an
active-mode and a closed-mode MILP solution with `p_r < pSet`. -/
theorem noRemote_milpStepFeasible_zero_pLeft_counterexample :
    let s : OperationPoint := ⟨0, 0, 0⟩
    let lb : TargetValueType → ℝ := fun _ ↦ 0
    let ub : TargetValueType → ℝ := fun _ ↦ 20
    let tv : TargetValueType → ℝ := fun | .minPin => 0 | .maxPout => 10 | .minPout => 20 | _ => 0
    let vAc := BasicRegulatorPoint.ofMode .active s
    let vCl := BasicRegulatorPoint.ofMode .closed s
    (IsMILPStepFeasible noRemoteExisting lb ub 0 vAc tv
        (fun y ↦ if y = ⟨some .minPin, .minPout⟩ then 1 else 0) ∧
      vAc.mCv = 0 ∧ tv .minPin = 0 ∧ tv .maxPout = 10 ∧ vAc.state.pLeft = 0 ∧
      ¬ ((vAc.mOp = 1 ∧ vAc.state.pRight ≤ 10) ∨ (vAc.mAc = 1 ∧ vAc.state.pRight = 10) ∨
        (vAc.mCl = 1 ∧ 10 ≤ vAc.state.pRight))) ∧
    (IsMILPStepFeasible noRemoteExisting lb ub 0 vCl tv
        (fun y ↦ if y = ⟨none, .minPin⟩ then 1 else 0) ∧
      vCl.mCv = 0 ∧ tv .minPin = 0 ∧ tv .maxPout = 10 ∧ vCl.state.pLeft = 0 ∧
      ¬ ((vCl.mOp = 1 ∧ vCl.state.pRight ≤ 10) ∨ (vCl.mAc = 1 ∧ vCl.state.pRight = 10) ∨
        (vCl.mCl = 1 ∧ 10 ≤ vCl.state.pRight))) := by
  intro s lb ub tv vAc vCl
  have hs : s.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s]
  have hbox : ∀ x ∈ noRemoteExisting, tv x ∈ Set.Icc (lb x) (ub x) := fun x hx ↦ by
    rw [noRemoteExisting_def] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [tv, lb, ub, Set.mem_Icc] <;> norm_num
  have hAcFeas : IsMILPStepFeasible noRemoteExisting lb ub 0 vAc tv
      (fun y ↦ if y = ⟨some .minPin, .minPout⟩ then 1 else 0) := by
    have hv := IsBasicRegulatorFeasible.of_mode (m := .active) hs (fun _ ↦ le_rfl)
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hv (by simp [vAc]) hbox
      ((StaPushCombi.isCompatible_iff noRemoteExisting _).mpr ⟨by simp [noRemoteExisting_def],
        fun u hu ↦ by cases Option.some.inj hu.symm; simp [noRemoteExisting_def]⟩)
      (Or.inl ⟨by simp [vAc], by simp [staPushActive_def]⟩) ?_
    rw [combiTVConstraints_iff]
    refine ⟨fun u hu _ ↦ ?_, fun _ ↦ by rw [isWeaklyViolated_iff]; simp [vAc, tv, s],
      fun x _ hxNe hxGt ↦ ?_⟩
    · cases Option.some.inj hu.symm; rw [isEpsTight_zero_iff_eq]; simp [vAc, tv, s]
    · cases x <;> first | exact absurd rfl hxNe | (simp at hxGt; done) |
        (rw [isWeaklySatisfied_iff]; simp [vAc, tv, s])
  have hClFeas : IsMILPStepFeasible noRemoteExisting lb ub 0 vCl tv
      (fun y ↦ if y = ⟨none, .minPin⟩ then 1 else 0) := by
    have hv := IsBasicRegulatorFeasible.of_mode (m := .closed) hs (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun _ ↦ rfl) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hv (by simp [vCl]) hbox
      ((StaPushCombi.isCompatible_iff noRemoteExisting _).mpr
        ⟨by simp [noRemoteExisting_def], fun _ h ↦ by simp at h⟩)
      (Or.inr (Or.inr ⟨by simp [vCl], by simp [staPushClosed_def]⟩)) ?_
    rw [combiTVConstraints_iff]
    exact ⟨fun _ h _ ↦ by simp at h, fun _ ↦ by rw [isWeaklyViolated_iff]; simp [vCl, tv, s],
      fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
  refine ⟨⟨hAcFeas, by simp [vAc], rfl, rfl, rfl, ?_⟩,
    ⟨hClFeas, by simp [vCl], rfl, rfl, rfl, ?_⟩⟩ <;>
    simp [vAc, vCl, s]

end NoRemoteAccess

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity and sharpness witnesses for temporal MILP target-value optimization:
1. A 4-step horizon MILP trajectory (`t = 0, 1, 2, 3`) covering open, active (`maxQ`/`minQ`),
   closed (`minPin`), and check-valve-closed modes under `lb .minPin = 40` with
   `actualTVChangeCount = 1`.
2. Operating-range sharpness: `40 ≤ p_ℓ` holds at `ε = 0` in active/open mode, while at
   `ε = 1 / 4`, `p_ℓ = 36 < 40` is active-feasible (`40 ≤ (1 + 1 / 4) * 36 = 45`).
3. Two-way high-gain simulation limit and MILP equivalence witness
   (`IsLimitRegulatorState ↔ ∃ v theta, IsMILPStepFeasible`).
4. Three-mode no-remote-access characterization witness at `pSet = 47`. -/
theorem milpHorizon_witness :
    let lb : TargetValueType → ℝ := fun
      | .minPin => 40 | .maxPout => 40 | .maxPin => 50
      | .minPout => 35 | .maxQ => 0 | .minQ => 0
    let ub : TargetValueType → ℝ := fun
      | .minPin => 60 | .maxPout => 70 | .maxPin => 100
      | .minPout => 60 | .maxQ => 20 | .minQ => 20
    let tv₀ : TargetValueType → ℝ := fun
      | .minPin => 40 | .maxPout => 60 | .maxPin => 90
      | .minPout => 36 | .maxQ => 10 | .minQ => 10
    let tv₁ : TargetValueType → ℝ := fun
      | .minPin => 48 | .maxPout => 60 | .maxPin => 90
      | .minPout => 36 | .maxQ => 10 | .minQ => 10
    let tv : ℕ → TargetValueType → ℝ := fun t ↦ if t = 0 then tv₀ else tv₁
    let s₀ : OperationPoint := ⟨50, 50, 8⟩
    let s₁ : OperationPoint := ⟨52, 47, 10⟩
    let s₂ : OperationPoint := ⟨46, 46, 0⟩
    let s₃ : OperationPoint := ⟨45, 48, 0⟩
    let v : ℕ → BasicRegulatorPoint := fun
      | 0 => BasicRegulatorPoint.ofMode .open s₀
      | 1 => BasicRegulatorPoint.ofMode .active s₁
      | 2 => BasicRegulatorPoint.ofMode .closed s₂
      | _ => BasicRegulatorPoint.ofMode .checkValveClosed s₃
    let theta : ℕ → StaPushCombi → ℝ := fun
      | 0 => fun y ↦ if y = ⟨none, .minQ⟩ then 1 else 0
      | 1 => fun y ↦ if y = ⟨some .maxQ, .minQ⟩ then 1 else 0
      | 2 => fun y ↦ if y = ⟨none, .minPin⟩ then 1 else 0
      | _ => fun _ ↦ 0
    let sEps : OperationPoint := ⟨36, 36, 10⟩
    let vEps : BasicRegulatorPoint := BasicRegulatorPoint.ofMode .active sEps
    let simTv : SimTargetValues := ⟨40, 60, 90, 36, 10⟩
    (∃ delta : ℕ → TargetValueType → ℝ,
      IsMILPHorizonFeasible 3 targetValueFinset lb ub 0 v tv theta delta ∧
      tvChangeCount 3 targetValueFinset delta = 1 ∧
      actualTVChangeCount 3 targetValueFinset tv = 1) ∧
    (40 ≤ (v 0).state.pLeft ∧ 40 ≤ (v 1).state.pLeft) ∧
    (IsMILPStepFeasible targetValueFinset lb ub (1 / 4) vEps tv₀
        (fun y ↦ if y = ⟨some .minPin, .minQ⟩ then 1 else 0) ∧
      vEps.mAc = 1 ∧ vEps.state.pLeft < lb .minPin ∧
      lb .minPin ≤ (1 + (1 / 4 : ℝ)) * vEps.state.pLeft) ∧
    (IsLimitRegulatorState simTv s₁ ∧
      ∃ vL thetaL, IsMILPStepFeasible targetValueFinset lb ub 0 vL simTv.toReal thetaL ∧
        vL.state = s₁) ∧
    (IsPushingTargetValue noRemoteExisting (noRemoteTargetValues 47) ⟨50, 48, 0⟩ .maxPout ∧
      IsPushingTargetValue noRemoteExisting (noRemoteTargetValues 47) ⟨50, 46, 10⟩ .minPout ∧
      IsTVTight (noRemoteTargetValues 47) ⟨50, 47, 10⟩ .maxPout) := by
  intro lb ub tv₀ tv₁ tv s₀ s₁ s₂ s₃ v theta sEps vEps simTv
  have hbox0 : ∀ x ∈ targetValueFinset, tv₀ x ∈ Set.Icc (lb x) (ub x) := fun x _ ↦ by
    cases x <;> simp only [tv₀, lb, ub, Set.mem_Icc] <;> norm_num
  have hbox1 : ∀ x ∈ targetValueFinset, tv₁ x ∈ Set.Icc (lb x) (ub x) := fun x _ ↦ by
    cases x <;> simp only [tv₁, lb, ub, Set.mem_Icc] <;> norm_num
  have hs₀P : s₀.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s₀]
  have hs₁P : s₁.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s₁]
  have hs₂P : s₂.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s₂]
  have hs₃P : s₃.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s₃]
  have hsEpsP : sEps.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [sEps]
  have hComp : ∀ c : StaPushCombi, c.IsCompatible targetValueFinset := fun c ↦
    (StaPushCombi.isCompatible_iff targetValueFinset c).mpr
      ⟨mem_targetValueFinset _, fun _ _ ↦ mem_targetValueFinset _⟩
  have hStep0 : IsMILPStepFeasible targetValueFinset lb ub 0 (v 0) (tv 0) (theta 0) := by
    have hv0 := IsBasicRegulatorFeasible.of_mode (m := .open) hs₀P (fun h ↦ by cases h)
      (fun _ ↦ rfl) (fun h ↦ by cases h) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hv0 (by simp [v]) hbox0 (hComp _)
      (Or.inr (Or.inl ⟨by simp [v], by simp [staPushOpen_def]⟩)) ?_
    rw [combiTVConstraints_iff]
    refine ⟨fun _ h _ ↦ by simp at h,
      fun _ ↦ by rw [isWeaklyViolated_iff]; dsimp [v, s₀]; simp [tv, tv₀]; norm_num,
      fun x _ _ hx ↦ by cases x <;> first | exact absurd hx (by decide) |
        (rw [isWeaklySatisfied_iff]; dsimp [v, s₀]; simp [tv, tv₀]; norm_num)⟩
  have hStep1 : IsMILPStepFeasible targetValueFinset lb ub 0 (v 1) (tv 1) (theta 1) := by
    have hv1 := IsBasicRegulatorFeasible.of_mode (m := .active) hs₁P (fun _ ↦ by norm_num [s₁])
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hv1 (by simp [v]) hbox1 (hComp _)
      (Or.inl ⟨by simp [v], by simp [staPushActive_def]⟩) ?_
    rw [combiTVConstraints_iff]
    refine ⟨fun u hu _ ↦ ?_,
      fun _ ↦ by rw [isWeaklyViolated_iff]; dsimp [v, s₁]; simp [tv, tv₁],
      fun x _ hx _ ↦ by cases x <;> first | exact absurd rfl hx |
        (rw [isWeaklySatisfied_iff]; dsimp [v, s₁]; simp [tv, tv₁]; done) |
        (rw [isWeaklySatisfied_iff]; dsimp [v, s₁]; simp [tv, tv₁]; norm_num)⟩
    have hEq : u = .maxQ := (Option.some.inj hu).symm
    subst hEq; rw [isEpsTight_zero_iff_eq]; dsimp [v, s₁]; simp [tv, tv₁]
  have hStep2 : IsMILPStepFeasible targetValueFinset lb ub 0 (v 2) (tv 2) (theta 2) := by
    have hv2 := IsBasicRegulatorFeasible.of_mode (m := .closed) hs₂P (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun _ ↦ rfl) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hv2 (by simp [v]) hbox1 (hComp _)
      (Or.inr (Or.inr ⟨by simp [v], by simp [staPushClosed_def]⟩)) ?_
    rw [combiTVConstraints_iff]
    refine ⟨fun _ h _ ↦ by simp at h,
      fun _ ↦ by rw [isWeaklyViolated_iff]; dsimp [v, s₂]; simp [tv, tv₁]; norm_num,
      fun x _ _ hxGt ↦ absurd hxGt (by cases x <;> decide)⟩
  have hStep3 : IsMILPStepFeasible targetValueFinset lb ub 0 (v 3) (tv 3) (theta 3) := by
    have hv3 := IsBasicRegulatorFeasible.of_mode (m := .checkValveClosed) hs₃P
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
      (fun _ ↦ ⟨by norm_num [s₃], rfl⟩)
    exact IsMILPStepFeasible.of_checkValveClosed hv3 (by simp [v]) hbox1
  have hSteps : ∀ t ≤ 3, IsMILPStepFeasible targetValueFinset lb ub 0 (v t) (tv t) (theta t) := by
    intro t ht
    rcases Nat.le_succ_iff.mp ht with hle | rfl
    · rcases Nat.le_succ_iff.mp hle with hle' | rfl
      · rcases Nat.le_succ_iff.mp hle' with hle'' | rfl
        · rw [Nat.le_zero.mp hle'']; exact hStep0
        · exact hStep1
      · exact hStep2
    · exact hStep3
  obtain ⟨delta, hHoriz, hCountEq⟩ := exists_min_delta_isMILPHorizonFeasible hSteps
  have hAct : actualTVChangeCount 3 targetValueFinset tv = 1 := by
    classical
    rw [actualTVChangeCount_eq_sum]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceSub]
    have h1 : (∑ x ∈ targetValueFinset, if tv 1 x = tv 0 x then 0 else 1) = 1 := by
      rw [targetValueFinset_def]
      have hU : (Finset.univ : Finset TargetValueType) =
          {.minPin, .maxPout, .maxPin, .minPout, .maxQ, .minQ} := by decide
      rw [hU]; simp [tv, tv₀, tv₁]
    have h2 : (∑ x ∈ targetValueFinset, if tv 2 x = tv 1 x then 0 else 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [tv]
    have h3 : (∑ x ∈ targetValueFinset, if tv 3 x = tv 2 x then 0 else 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [tv]
    rw [h1, h2, h3]
    norm_num
  have hEpsFeas : IsMILPStepFeasible targetValueFinset lb ub (1 / 4) vEps tv₀
      (fun y ↦ if y = ⟨some .minPin, .minQ⟩ then 1 else 0) := by
    have hvE := IsBasicRegulatorFeasible.of_mode (m := .active) hsEpsP
      (fun _ ↦ by norm_num [sEps]) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    refine IsMILPStepFeasible.of_combi hvE (by simp [vEps]) hbox0 (hComp _)
      (Or.inl ⟨by simp [vEps], by simp [staPushActive_def]⟩) ?_
    rw [combiTVConstraints_iff]
    refine ⟨fun u hu _ ↦ ?_,
      fun _ ↦ by rw [isWeaklyViolated_iff]; dsimp [vEps, sEps]; simp [tv₀],
      fun x _ hx _ ↦ by cases x <;> first | exact absurd rfl hx |
        (rw [isWeaklySatisfied_iff]; dsimp [vEps, sEps]; simp [tv₀]; done) |
        (rw [isWeaklySatisfied_iff]; dsimp [vEps, sEps]; simp [tv₀]; norm_num)⟩
    have hEq : u = .minPin := (Option.some.inj hu).symm
    subst hEq; rw [isEpsTight_iff]; dsimp [vEps, sEps]; simp [tv₀]; norm_num
  have hSimLim : IsLimitRegulatorState simTv s₁ := by
    rw [isLimitRegulatorState_iff]; right
    refine ⟨by norm_num [s₁], by norm_num [s₁], by norm_num [simTv, s₁], by norm_num [simTv, s₁],
      Or.inr ⟨by norm_num [simTv, s₁], by norm_num [simTv, s₁], by norm_num [simTv, s₁],
        Or.inl (by norm_num [simTv, s₁])⟩⟩
  have hSimBox : ∀ x ∈ targetValueFinset, simTv.toReal x ∈ Set.Icc (lb x) (ub x) := fun x _ ↦ by
    cases x <;> simp [simTv, lb, ub, Set.mem_Icc] <;> norm_num
  refine ⟨⟨delta, hHoriz, by rw [hCountEq, hAct]; norm_num, hAct⟩,
    ⟨hStep0.minPin_lb_le (mem_targetValueFinset .minPin) (Or.inr (by simp [v])),
      hStep1.minPin_lb_le (mem_targetValueFinset .minPin) (Or.inl (by simp [v]))⟩,
    ⟨hEpsFeas, by simp [vEps], by dsimp [vEps, sEps, lb]; norm_num,
      by dsimp [vEps, sEps, lb]; norm_num⟩,
    ⟨hSimLim, (isLimitRegulatorState_iff_exists_milpStepFeasible hs₁P hSimBox).mp hSimLim⟩,
    (noRemote_isPushing_characterization (pSet := 47) (by norm_num)).1 (by norm_num),
    ((noRemote_isPushing_characterization (pSet := 47) (by norm_num)).2.1
      (by norm_num) .minPout).mpr rfl,
    ((noRemote_isPushing_characterization (pSet := 47) (by norm_num)).2.2 rfl).1⟩

end Witnesses

end Papers.arxiv_2112_09622

end
