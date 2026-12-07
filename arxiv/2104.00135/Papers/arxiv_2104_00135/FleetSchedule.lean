module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2104_00135.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Fleet Safe-Separation Schedules, Trajectory Decoupling, and Parametric Timetables

This module formalizes multi-train safe-separation combinatorics, realistic trajectory buffer-shift
invariance, fleet and sub-journey tractive-cost decoupling, and the parametric active-separation
fleet timetable from `arXiv:2104.00135v4` under standard Lean axioms:

1. **General fleet separation schemes, combinatorics, and trajectory decoupling**: feasible strictly
   increasing timetables (`IsFeasibleTrainSchedule`), safe-separation inequalities
   (`IsSafelySeparated`), exact inequality and active-combination counts
   (`card_separation_constraints`, `card_active_constraint_combinations`), active and buffered
   separation (`IsActiveSeparated`, `IsBufferedSeparated`), inductive active and buffered chains,
   `bufferShiftedSchedule` invariance, time-shifted realistic trajectories
   (`RealisticTrajectory.shiftElapsed`) preserving speed profiles and tractive energy cost across a
   cumulative-buffer fleet, signal-constrained fleet trajectory decoupling
   (`IsSignalConstrainedTrajectory`, `isMinOn_fleet_tractiveCost_iff`), signal-subinterval cost
   additivity for a stop-free trajectory
   (`RealisticTrajectory.tractiveCost_eq_sum_signalSubintervals`), and multi-stop piecewise-control
   cost additivity and optimization decoupling across scheduled stops (`tractiveCost_eq_sum_stops`,
   `IsStoppedSubjourneyFamily`, `gluedSubjourneyControl`,
   `tractiveCost_piecewiseStopControl_eq_sum`, `tractiveCost_gluedSubjourneyControl_eq_sum`,
   `isMinOn_subjourney_tractiveCost_iff`, `isMinOn_stoppedSubjourney_tractiveCost_iff`).
2. **Parametric active-separation fleet timetable and dependency structure**: recursive
   construction `fleetSchedule m n T h`, active separation (`isActiveSeparated_fleetSchedule`),
   constant journey duration (`fleetSchedule_journeyDuration`), exact closed-form characterization
   for `2 * (i + 1) ≤ n` (`fleetSchedule_closedForm_of_le_half`), parameter support sets
   `fleetScheduleIndexSet`, parameter disjointness and non-adjacency along each train, injectivity
   of section traversal durations (`eq_of_section_durations_eq_fleetSchedule`), and convexity,
   nonemptiness, and openness of `feasibleParamSet`.

## Main declarations

* `Papers.arxiv_2104_00135.IsFeasibleTrainSchedule`, `IsSafelySeparated`, `IsActiveSeparated`,
  `IsBufferedSeparated`, `cumulativeBuffer`, `bufferShiftedSchedule`
* `Papers.arxiv_2104_00135.RealisticTrajectory.shiftElapsed`, `IsSignalConstrainedTrajectory`,
  `isMinOn_fleet_tractiveCost_iff`, `tractiveCost_eq_sum_stops`,
  `RealisticTrajectory.tractiveCost_eq_sum_signalSubintervals`, `IsStoppedSubjourneyFamily`,
  `gluedSubjourneyControl`, `tractiveCost_piecewiseStopControl_eq_sum`,
  `tractiveCost_gluedSubjourneyControl_eq_sum`, `isMinOn_subjourney_tractiveCost_iff`,
  `isMinOn_stoppedSubjourney_tractiveCost_iff`
* `Papers.arxiv_2104_00135.fleetSchedule`, `fleetScheduleCoord`, `fleetScheduleIndexSet`,
  `feasibleParamSet`, `convex_feasibleParamSet`, `nonempty_feasibleParamSet`,
  `isOpen_feasibleParamSet`

## Source correspondence

* `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`):
  * §1.2, §1.4, §1.6–§1.10, Problems 1–3, §8 Remark 1, and §9 (lines 159–163, 184, 258–334,
    585–605): `IsFeasibleTrainSchedule`, `IsSafelySeparated`, `card_separation_constraints`,
    `card_active_constraint_combinations`, `IsActiveSeparated`, `IsBufferedSeparated`,
    `buffered_chain`, `active_chain`, `bufferShiftedSchedule_isBufferedSeparated_iff`,
    `bufferShiftedSchedule_section_duration`, `RealisticTrajectory.shiftElapsed`,
    `shiftElapsed_cumulativeBuffer_fleet`, `IsSignalConstrainedTrajectory`,
    `isMinOn_fleet_tractiveCost_iff`, `tractiveCost_eq_sum_stops`,
    `RealisticTrajectory.tractiveCost_eq_sum_signalSubintervals`, `IsStoppedSubjourneyFamily`,
    `gluedSubjourneyControl`, `tractiveCost_piecewiseStopControl_eq_sum`,
    `tractiveCost_gluedSubjourneyControl_eq_sum`, `isMinOn_subjourney_tractiveCost_iff`,
    `isMinOn_stoppedSubjourney_tractiveCost_iff`.
  * §5 (Tables 1–2) and §6 Problem 4 (lines 356–420):
    `fleetSchedule`, `isActiveSeparated_fleetSchedule`, `fleetSchedule_journeyDuration`,
    `fleetSchedule_closedForm_of_le_half`, `erratum4_table2_counterexample`,
    `erratum4_table2_row_kPlus2_counterexample`, `fleetScheduleCoord`, `fleetSchedule_eq_coord`,
    `fleetScheduleIndexSet`, `disjoint_fleetScheduleIndexSet`,
    `succ_notMem_fleetScheduleIndexSet_of_castSucc_mem`,
    `castSucc_notMem_fleetScheduleIndexSet_of_succ_mem`, `eq_of_section_durations_eq_fleetSchedule`,
    `feasibleParamSet`, `convex_feasibleParamSet`, `nonempty_feasibleParamSet`,
    `isOpen_feasibleParamSet`.

## Formalization Notes

* Section 5, Table 2 (lines 391–392 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`): when
  `n = 2 k + 1`, column `t_{i, 2k - 2}` in rows `T_{k+1}` (line 391) and `T_{k+2}` (line 392)
  prints `h_{3k-2}` instead of `h_{3k-1}` and `h_{3k}`, respectively. For `k = 2` (`n = 5`,
  zero-based parameter vector `h` where `h 3` is `h_4 = h_{3k-2}`, `h 4` is `h_5 = h_{3k-1}`, and
  `h 5` is `h_6 = h_{3k}`), `fleetSchedule 3 5 T h 2 2 = h 4 ≠ h 3`
  (`erratum4_table2_counterexample`) and `fleetSchedule 4 5 T h 3 2 = h 5 ≠ h 3`
  (`erratum4_table2_row_kPlus2_counterexample`) on every feasible schedule.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2104_00135

/-! ### General Fleet Separation Schemes, Combinatorics, and Buffer Invariance -/

section SeparationCombinatorics

/-- A fleet schedule `sched : Fin m → Fin (n + 1) → ℝ` is feasible if each train's signal passing
times strictly increase along the track. -/
@[expose] def IsFeasibleTrainSchedule {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) : Prop :=
  ∀ i : Fin m, StrictMono (sched i)

/-- Unfolding lemma for `IsFeasibleTrainSchedule`. -/
theorem isFeasibleTrainSchedule_def {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) :
    IsFeasibleTrainSchedule sched ↔ ∀ i : Fin m, StrictMono (sched i) := by exact Iff.rfl

/-- Every section traversal duration `sched i j.succ - sched i j.castSucc` on a feasible fleet
schedule is strictly positive. -/
theorem section_duration_pos {m n : ℕ} {sched : Fin m → Fin (n + 1) → ℝ}
    (hsched : IsFeasibleTrainSchedule sched) (i : Fin m) (j : Fin n) :
    0 < sched i j.succ - sched i j.castSucc :=
  sub_pos.mpr (hsched i Fin.castSucc_lt_succ)

/-- Safe separation for a fleet schedule: for every pair of successive trains `(i, i + 1)` and
every interior signal segment `[x_j, x_{j+2}]`, the leading train exits `x_{j+2}` no later than
the following train enters `x_j`. -/
@[expose] def IsSafelySeparated {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) : Prop :=
  ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
    sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ ≤ sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩

/-- Unfolding lemma for `IsSafelySeparated`. -/
theorem isSafelySeparated_def {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) :
    IsSafelySeparated sched ↔
      ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
        sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ ≤
          sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ := by exact Iff.rfl

/-- Number of pairwise safe-separation inequality constraints across `m` trains and `n + 1`
signals. -/
theorem card_separation_constraints (m n : ℕ) :
    Fintype.card (Fin (m - 1) × Fin (n - 1)) = (m - 1) * (n - 1) := by
  simp

/-- Number of possible active equality-constraint subsets among the `(m - 1) * (n - 1)`
safe-separation constraints. -/
theorem card_active_constraint_combinations (m n : ℕ) :
    Fintype.card (Set (Fin (m - 1) × Fin (n - 1))) = 2 ^ ((m - 1) * (n - 1)) := by
  classical
  simp

/-- Complete active-separation equality constraints: each following train enters `[x_j, x_{j+2}]`
at the exact time the leading train leaves it. -/
@[expose] def IsActiveSeparated {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) : Prop :=
  ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
    sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ = sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩

/-- Unfolding lemma for `IsActiveSeparated`. -/
theorem isActiveSeparated_def {m n : ℕ} (sched : Fin m → Fin (n + 1) → ℝ) :
    IsActiveSeparated sched ↔
      ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
        sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
          sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ := by exact Iff.rfl

/-- Buffered active-separation constraints with inter-train buffer delays `δ : Fin (m - 1) → ℝ`. -/
@[expose] def IsBufferedSeparated {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) : Prop :=
  ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
    sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
      sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ + δ i

/-- Unfolding lemma for `IsBufferedSeparated`. -/
theorem isBufferedSeparated_def {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) :
    IsBufferedSeparated δ sched ↔
      ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
        sched ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ =
          sched ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ + δ i := by exact Iff.rfl

/-- Active separation equals buffered separation with zero buffer delays. -/
theorem isActiveSeparated_iff_isBufferedSeparated_zero {m n : ℕ}
    (sched : Fin m → Fin (n + 1) → ℝ) :
    IsActiveSeparated sched ↔ IsBufferedSeparated (0 : Fin (m - 1) → ℝ) sched := by
  simp [IsActiveSeparated, IsBufferedSeparated]

/-- Active separation implies safe separation. -/
theorem IsActiveSeparated.isSafelySeparated {m n : ℕ} {sched : Fin m → Fin (n + 1) → ℝ}
    (hact : IsActiveSeparated sched) : IsSafelySeparated sched :=
  fun i j ↦ (hact i j).ge

/-- Non-negative buffer separation implies safe separation. -/
theorem IsBufferedSeparated.isSafelySeparated {m n : ℕ} {δ : Fin (m - 1) → ℝ}
    {sched : Fin m → Fin (n + 1) → ℝ} (hbuf : IsBufferedSeparated δ sched)
    (hδ : ∀ i : Fin (m - 1), 0 ≤ δ i) : IsSafelySeparated sched := by
  intro i j
  linarith [hbuf i j, hδ i]

/-- Inductive buffered-separation chain across `r` successive trains: the time of train `i + r`
at signal `j + 1 - 2 * r` equals the time of train `i` at signal `j + 1` plus the sum of buffers
from `i` to `i + r - 1`. -/
theorem buffered_chain {m n : ℕ} {δ : Fin (m - 1) → ℝ} {sched : Fin m → Fin (n + 1) → ℝ}
    (hbuf : IsBufferedSeparated δ sched) (r i j : ℕ) (hir : i + r < m)
    (h2r : 2 * r ≤ j + 1) (hjn : j + 1 ≤ n) :
    sched ⟨i + r, hir⟩ ⟨j + 1 - 2 * r, by omega⟩ =
      sched ⟨i, by omega⟩ ⟨j + 1, by omega⟩ +
        ∑ s ∈ Finset.Ico i (i + r), if hs : s < m - 1 then δ ⟨s, hs⟩ else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hir' : i + r < m := by omega
    have h2r' : 2 * r ≤ j + 1 := by omega
    have hstep := hbuf ⟨i + r, by omega⟩ ⟨j + 1 - 2 * (r + 1), by omega⟩
    have hidx1 : (⟨(i + r) + 1, by omega⟩ : Fin m) = ⟨i + (r + 1), hir⟩ := by
      ext; simp [add_assoc]
    have hidx2 : (⟨j + 1 - 2 * (r + 1) + 2, by omega⟩ : Fin (n + 1)) =
        ⟨j + 1 - 2 * r, by omega⟩ := by
      ext; simp; omega
    have ih' := ih hir' h2r'
    rw [hidx1] at hstep
    rw [hstep, hidx2, ih']
    have hsum :
        ∑ s ∈ Finset.Ico i (i + (r + 1)), (if hs : s < m - 1 then δ ⟨s, hs⟩ else 0) =
          (∑ s ∈ Finset.Ico i (i + r), if hs : s < m - 1 then δ ⟨s, hs⟩ else 0) +
            if hs : i + r < m - 1 then δ ⟨i + r, hs⟩ else 0 := by
      rw [show i + (r + 1) = (i + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hm1 : i + r < m - 1 := by omega
    simp only [hm1, ↓reduceDIte] at hsum
    linarith

/-- Inductive active-separation chain across `r` successive trains. -/
theorem active_chain {m n : ℕ} {sched : Fin m → Fin (n + 1) → ℝ}
    (hact : IsActiveSeparated sched) (r i j : ℕ) (hir : i + r < m)
    (h2r : 2 * r ≤ j + 1) (hjn : j + 1 ≤ n) :
    sched ⟨i + r, hir⟩ ⟨j + 1 - 2 * r, by omega⟩ = sched ⟨i, by omega⟩ ⟨j + 1, by omega⟩ := by
  have h := buffered_chain ((isActiveSeparated_iff_isBufferedSeparated_zero sched).mp hact)
    r i j hir h2r hjn
  simpa using h

/-- Cumulative buffer shift `Δ_i` summed over preceding inter-train gaps `s < i`. -/
def cumulativeBuffer {m : ℕ} (δ : Fin (m - 1) → ℝ) (i : Fin m) : ℝ :=
  ∑ s : Fin (m - 1), if s.val < i.val then δ s else 0

/-- Unfolding lemma for `cumulativeBuffer`. -/
theorem cumulativeBuffer_def {m : ℕ} (δ : Fin (m - 1) → ℝ) (i : Fin m) :
    cumulativeBuffer δ i = ∑ s : Fin (m - 1), if s.val < i.val then δ s else 0 := by rfl

/-- Cumulative buffer shift of the leading train `0` is zero. -/
@[simp, grind =] theorem cumulativeBuffer_zero {m : ℕ} (δ : Fin (m - 1) → ℝ) (hm : 0 < m) :
    cumulativeBuffer δ ⟨0, hm⟩ = 0 := by simp [cumulativeBuffer]

/-- Recurrence relating successive cumulative buffer shifts:
`cumulativeBuffer δ (i + 1) = cumulativeBuffer δ i + δ i`. -/
theorem cumulativeBuffer_succ {m : ℕ} (δ : Fin (m - 1) → ℝ) (i : Fin (m - 1)) :
    cumulativeBuffer δ ⟨i.val + 1, by omega⟩ = cumulativeBuffer δ ⟨i.val, by omega⟩ + δ i := by
  simp only [cumulativeBuffer]
  rw [← Finset.add_sum_erase Finset.univ (fun s : Fin (m - 1) ↦
      if s.val < i.val + 1 then δ s else 0) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun s : Fin (m - 1) ↦
      if s.val < i.val then δ s else 0) (Finset.mem_univ i)]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
  have hother :
      ∑ x ∈ Finset.univ.erase i, (if x.val < i.val + 1 then δ x else 0) =
        ∑ x ∈ Finset.univ.erase i, (if x.val < i.val then δ x else 0) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hne : s.val ≠ i.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hs)
      simp only [show s.val < i.val + 1 ↔ s.val < i.val by omega]
  rw [hother, add_comm]

/-- Fleet schedule obtained by shifting each train `i` uniformly in time by
`cumulativeBuffer δ i`. -/
def bufferShiftedSchedule {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) (i : Fin m) (j : Fin (n + 1)) : ℝ :=
  sched i j + cumulativeBuffer δ i

/-- Unfolding lemma for `bufferShiftedSchedule`. -/
theorem bufferShiftedSchedule_def {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) (i : Fin m) (j : Fin (n + 1)) :
    bufferShiftedSchedule δ sched i j = sched i j + cumulativeBuffer δ i := by rfl

/-- Applying a cumulative buffer shift turns an active-separated schedule into a buffered-separated
schedule (and conversely). -/
theorem bufferShiftedSchedule_isBufferedSeparated_iff {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) :
    IsBufferedSeparated δ (bufferShiftedSchedule δ sched) ↔ IsActiveSeparated sched := by
  simp only [IsBufferedSeparated, IsActiveSeparated, bufferShiftedSchedule]
  refine forall₂_congr fun i j ↦ ?_
  rw [cumulativeBuffer_succ]
  constructor <;> intro h <;> linarith

/-- Adding inter-train buffers preserves every section traversal duration `t_{i,j+1} - t_{i,j}`. -/
@[simp, grind =] theorem bufferShiftedSchedule_section_duration {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) (i : Fin m) (j : Fin n) :
    bufferShiftedSchedule δ sched i j.succ - bufferShiftedSchedule δ sched i j.castSucc =
      sched i j.succ - sched i j.castSucc := by
  simp only [bufferShiftedSchedule]; ring

/-- Adding inter-train buffers preserves feasibility of a fleet schedule. -/
theorem isFeasibleTrainSchedule_bufferShiftedSchedule_iff {m n : ℕ} (δ : Fin (m - 1) → ℝ)
    (sched : Fin m → Fin (n + 1) → ℝ) :
    IsFeasibleTrainSchedule (bufferShiftedSchedule δ sched) ↔ IsFeasibleTrainSchedule sched := by
  simp only [IsFeasibleTrainSchedule, StrictMono, bufferShiftedSchedule]
  exact forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ by simp

/-! ### Realistic Trajectory Time Shifts, Fleet Cost Decoupling, and Sub-Journey Additivity -/

/-- Shifting the elapsed-time state `elapsed` of a `RealisticTrajectory` by a constant delay
`Δ : ℝ` (`x ↦ traj.elapsed x + Δ`) yields a valid `RealisticTrajectory` on the same interval with
identical speed profile and applied control. -/
def RealisticTrajectory.shiftElapsed {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ : ℝ}
    (traj : RealisticTrajectory M g x₀ x₁) (Δ : ℝ) : RealisticTrajectory M g x₀ x₁ where
  lt_endpoints := traj.lt_endpoints
  speed := traj.speed
  elapsed x := traj.elapsed x + Δ
  control := traj.control
  switchingPoints := traj.switchingPoints
  continuousOn_speed := traj.continuousOn_speed
  continuousOn_elapsed := by exact traj.continuousOn_elapsed.add continuousOn_const
  speed_pos := traj.speed_pos
  control_mem_Icc := traj.control_mem_Icc
  hasDerivAt_speed := traj.hasDerivAt_speed
  hasDerivAt_elapsed x hx := by exact (traj.hasDerivAt_elapsed x hx).add_const Δ

/-- Speed profile of `traj.shiftElapsed Δ` equals `traj.speed`. -/
@[simp, grind =] theorem RealisticTrajectory.shiftElapsed_speed {M : TrainPerformance}
    {g : ℝ → ℝ} {x₀ x₁ : ℝ} (traj : RealisticTrajectory M g x₀ x₁) (Δ : ℝ) :
    (traj.shiftElapsed Δ).speed = traj.speed := by rfl

/-- Applied control of `traj.shiftElapsed Δ` equals `traj.control`. -/
@[simp, grind =] theorem RealisticTrajectory.shiftElapsed_control {M : TrainPerformance}
    {g : ℝ → ℝ} {x₀ x₁ : ℝ} (traj : RealisticTrajectory M g x₀ x₁) (Δ : ℝ) :
    (traj.shiftElapsed Δ).control = traj.control := by rfl

/-- Control switching points of `traj.shiftElapsed Δ` equal `traj.switchingPoints`. -/
@[simp, grind =] theorem RealisticTrajectory.shiftElapsed_switchingPoints {M : TrainPerformance}
    {g : ℝ → ℝ} {x₀ x₁ : ℝ} (traj : RealisticTrajectory M g x₀ x₁) (Δ : ℝ) :
    (traj.shiftElapsed Δ).switchingPoints = traj.switchingPoints := by rfl

/-- Elapsed-time profile of `traj.shiftElapsed Δ` at `x` equals `traj.elapsed x + Δ`. -/
@[simp, grind =] theorem RealisticTrajectory.shiftElapsed_elapsed {M : TrainPerformance}
    {g : ℝ → ℝ} {x₀ x₁ : ℝ} (traj : RealisticTrajectory M g x₀ x₁) (Δ x : ℝ) :
    (traj.shiftElapsed Δ).elapsed x = traj.elapsed x + Δ := by rfl

/-- Shifting the elapsed-time profile of a `RealisticTrajectory` by a constant delay `Δ` leaves
`tractiveCost` unchanged over every subinterval `[a, b]`. -/
@[grind =] theorem RealisticTrajectory.tractiveCost_shiftElapsed {M : TrainPerformance}
    {g : ℝ → ℝ} {x₀ x₁ : ℝ} (traj : RealisticTrajectory M g x₀ x₁) (Δ a b : ℝ) :
    tractiveCost (traj.shiftElapsed Δ).control a b = tractiveCost traj.control a b := by rfl

/-- Shifting train `i` in an `m`-train fleet of realistic trajectories by `cumulativeBuffer δ i`
maps active-separated fleet trajectories to `δ`-buffered-separated fleet trajectories (and vice
versa) while leaving every train's speed profile and the total fleet tractive energy cost
unchanged. -/
theorem shiftElapsed_cumulativeBuffer_fleet {m n : ℕ} (P : TrackPartition n)
    {M : Fin m → TrainPerformance} {g : Fin m → ℝ → ℝ} (δ : Fin (m - 1) → ℝ)
    (traj : (i : Fin m) → RealisticTrajectory (M i) (g i) 0 P.trackLength) :
    let shifted : (i : Fin m) → RealisticTrajectory (M i) (g i) 0 P.trackLength :=
      fun i ↦ (traj i).shiftElapsed (cumulativeBuffer δ i)
    (∀ i : Fin m, (shifted i).speed = (traj i).speed) ∧
      (∑ i : Fin m, tractiveCost (shifted i).control 0 P.trackLength =
        ∑ i : Fin m, tractiveCost (traj i).control 0 P.trackLength) ∧
      ((fun i j ↦ (shifted i).elapsed (P.signalPos j)) =
        bufferShiftedSchedule δ (fun i j ↦ (traj i).elapsed (P.signalPos j))) ∧
      (IsBufferedSeparated δ (fun i j ↦ (shifted i).elapsed (P.signalPos j)) ↔
        IsActiveSeparated (fun i j ↦ (traj i).elapsed (P.signalPos j))) := by
  dsimp only
  have hsched :
      (fun (i : Fin m) (j : Fin (n + 1)) ↦
        ((traj i).shiftElapsed (cumulativeBuffer δ i)).elapsed (P.signalPos j)) =
      bufferShiftedSchedule δ (fun i j ↦ (traj i).elapsed (P.signalPos j)) := rfl
  exact ⟨fun _ ↦ rfl, rfl, hsched, hsched ▸ bufferShiftedSchedule_isBufferedSeparated_iff δ _⟩

/-- A realistic trajectory `traj` on `[0, P.trackLength]` satisfies the prescribed signal-time
constraints `(C, h)` if `traj.elapsed (P.signalPos j) = h j` at every constrained signal index
`j ∈ C`. -/
def IsSignalConstrainedTrajectory {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (g : ℝ → ℝ) (C : Set (Fin (n + 1))) (h : Fin (n + 1) → ℝ)
    (traj : RealisticTrajectory M g 0 P.trackLength) : Prop :=
  ∀ j ∈ C, traj.elapsed (P.signalPos j) = h j

/-- Unfolding lemma for `IsSignalConstrainedTrajectory`. -/
theorem isSignalConstrainedTrajectory_def {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (g : ℝ → ℝ) (C : Set (Fin (n + 1))) (h : Fin (n + 1) → ℝ)
    (traj : RealisticTrajectory M g 0 P.trackLength) :
    IsSignalConstrainedTrajectory P M g C h traj ↔
      ∀ j ∈ C, traj.elapsed (P.signalPos j) = h j := by
  exact (Iff.rfl : IsSignalConstrainedTrajectory P M g C h traj ↔ _)

/-- Shifting a trajectory by `Δ` shifts its prescribed signal times by `Δ`. -/
theorem isSignalConstrainedTrajectory_shiftElapsed_iff {n : ℕ} (P : TrackPartition n)
    (M : TrainPerformance) (g : ℝ → ℝ) (C : Set (Fin (n + 1))) (h : Fin (n + 1) → ℝ)
    (traj : RealisticTrajectory M g 0 P.trackLength) (Δ : ℝ) :
    IsSignalConstrainedTrajectory P M g C (fun j ↦ h j + Δ) (traj.shiftElapsed Δ) ↔
      IsSignalConstrainedTrajectory P M g C h traj := by
  simp only [isSignalConstrainedTrajectory_def P M, traj.shiftElapsed_elapsed, add_left_inj]

/-- Fleet decoupling of tractive energy minimization under prescribed signal times: a feasible
signal-constrained fleet tuple `traj₀` minimizes total fleet tractive cost
`∑ i, tractiveCost (traj i).control 0 P.trackLength` over the product set of signal-constrained
fleet trajectories if and only if each train's trajectory `traj₀ i` independently minimizes its own
tractive cost over train `i`'s signal-constrained trajectories with performance model `M i` and
gradient `g i`. -/
theorem isMinOn_fleet_tractiveCost_iff {m n : ℕ} (P : TrackPartition n)
    (M : Fin m → TrainPerformance) (g : Fin m → ℝ → ℝ)
    (C : Fin m → Set (Fin (n + 1))) (h : Fin m → Fin (n + 1) → ℝ)
    {traj₀ : (i : Fin m) → RealisticTrajectory (M i) (g i) 0 P.trackLength}
    (htraj₀ : ∀ i : Fin m, IsSignalConstrainedTrajectory P (M i) (g i) (C i) (h i) (traj₀ i)) :
    IsMinOn
      (fun traj : (i : Fin m) → RealisticTrajectory (M i) (g i) 0 P.trackLength ↦
        ∑ i : Fin m, tractiveCost (traj i).control 0 P.trackLength)
      {traj | ∀ i : Fin m, IsSignalConstrainedTrajectory P (M i) (g i) (C i) (h i) (traj i)}
      traj₀ ↔
    ∀ i : Fin m,
      IsMinOn
        (fun t : RealisticTrajectory (M i) (g i) 0 P.trackLength ↦
          tractiveCost t.control 0 P.trackLength)
        {t | IsSignalConstrainedTrajectory P (M i) (g i) (C i) (h i) t} (traj₀ i) := by
  refine ⟨fun hmin i t ht ↦ ?_, fun hmin traj htraj ↦ Finset.sum_le_sum fun i _ ↦ hmin i (htraj i)⟩
  let traj' := Function.update traj₀ i t
  have htraj' : ∀ k, IsSignalConstrainedTrajectory P (M k) (g k) (C k) (h k) (traj' k) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa [traj'] using ht
    · simpa [traj', hki] using htraj₀ k
  have hle : ∑ k, tractiveCost (traj₀ k).control 0 P.trackLength ≤
      ∑ k, tractiveCost (traj' k).control 0 P.trackLength := hmin htraj'
  rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ tractiveCost (traj₀ k).control 0 P.trackLength) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ tractiveCost (traj' k).control 0 P.trackLength) (Finset.mem_univ i)] at hle
  have hrest : ∑ k ∈ Finset.univ.erase i, tractiveCost (traj' k).control 0 P.trackLength =
      ∑ k ∈ Finset.univ.erase i, tractiveCost (traj₀ k).control 0 P.trackLength :=
    Finset.sum_congr rfl fun k hk ↦ by simp [traj', Finset.ne_of_mem_erase hk]
  have hi_eq : tractiveCost (traj' i).control 0 P.trackLength =
      tractiveCost t.control 0 P.trackLength := by simp [traj']
  rw [hrest, hi_eq] at hle
  exact le_of_add_le_add_right hle

/-- Sub-journey additivity of `tractiveCost` across strictly increasing scheduled stop indices
`0 = stops 0 < stops 1 < ⋯ < stops p = n` for any integrable control `u` on
`[0, P.trackLength]`. -/
theorem tractiveCost_eq_sum_stops {n p : ℕ} (P : TrackPartition n)
    {stops : Fin (p + 1) → Fin (n + 1)} (hstops : StrictMono stops)
    (h0 : stops 0 = 0) (hlast : stops (Fin.last p) = Fin.last n)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u MeasureTheory.volume 0 P.trackLength) :
    tractiveCost u 0 P.trackLength =
      ∑ r : Fin p,
        tractiveCost u (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) := by
  have hmax_int :
      IntervalIntegrable (fun x ↦ max (u x) 0) MeasureTheory.volume 0 P.trackLength := by
    have heq : (fun x ↦ max (u x) 0) = fun x ↦ (1 / 2 : ℝ) * (u x + ‖u x‖) := by
      ext x; rw [Real.norm_eq_abs, half_add_abs_eq_max]
    exact heq ▸ (hu.add hu.norm).const_mul (1 / 2 : ℝ)
  have hmono : Monotone (fun k : Fin (p + 1) ↦ P.signalPos (stops k)) :=
    P.monotone_signalPos.comp hstops.monotone
  have hsub_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ P.trackLength →
      IntervalIntegrable (fun x ↦ max (u x) 0) MeasureTheory.volume a b := fun ha hab hb ↦
    hmax_int.mono_set <| by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le P.trackLength_nonneg]
      exact Set.Icc_subset_Icc ha hb
  have hpref : ∀ q : ℕ, (hq : q ≤ p) →
      tractiveCost u (P.signalPos (stops 0)) (P.signalPos (stops ⟨q, by omega⟩)) =
        ∑ r : Fin q, tractiveCost u (P.signalPos (stops ⟨r.val, by omega⟩))
          (P.signalPos (stops ⟨r.val + 1, by omega⟩)) := by
    intro q
    induction q with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (p + 1)) = 0 from rfl]; simp [tractiveCost_def]
    | succ q ih =>
      intro hq
      have h0_le : 0 ≤ P.signalPos (stops 0) := P.signalPos_nonneg _
      have hq_le : P.signalPos (stops 0) ≤ P.signalPos (stops ⟨q, by omega⟩) :=
        hmono (Fin.zero_le _)
      have hq1_le : P.signalPos (stops ⟨q, by omega⟩) ≤ P.signalPos (stops ⟨q + 1, by omega⟩) :=
        hmono (Fin.mk_le_mk.mpr (Nat.le_succ q))
      have htop : P.signalPos (stops ⟨q + 1, by omega⟩) ≤ P.trackLength :=
        P.signalPos_le_trackLength _
      rw [← tractiveCost_add_adjacent (hsub_int h0_le hq_le (hq1_le.trans htop))
          (hsub_int (h0_le.trans hq_le) hq1_le htop),
        ih (Nat.le_of_succ_le hq), Fin.sum_univ_castSucc]
      rfl
  have hp_eq := hpref p le_rfl
  rw [h0, P.signalPos_zero, show (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p from rfl,
    hlast, ← P.trackLength_def] at hp_eq
  exact hp_eq

/-- Every `RealisticTrajectory` with an a.e. strongly measurable track gradient `g` (in particular
level track `g = 0`) automatically has an interval-integrable control on `[x₀, x₁]`. -/
theorem RealisticTrajectory.intervalIntegrable_control {M : TrainPerformance} {g : ℝ → ℝ}
    {x₀ x₁ : ℝ} (T : RealisticTrajectory M g x₀ x₁)
    (hg : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.uIoc x₀ x₁))) :
    IntervalIntegrable T.control MeasureTheory.volume x₀ x₁ := by
  have hle : x₀ ≤ x₁ := T.lt_endpoints.le
  let rhs : ℝ → ℝ := fun x ↦ deriv T.speed x * T.speed x + M.resistance (T.speed x) - g x
  have hspeed_cont : ContinuousOn T.speed (Set.uIoc x₀ x₁) := by
    rw [Set.uIoc_of_le hle]; exact T.continuousOn_speed.mono Set.Ioc_subset_Icc_self
  have hres_cont : ContinuousOn (fun x ↦ M.resistance (T.speed x)) (Set.uIoc x₀ x₁) := by
    rw [Set.uIoc_of_le hle]
    exact (M.continuousOn_resistance.comp T.continuousOn_speed
      fun x hx ↦ T.speed_nonneg hx).mono Set.Ioc_subset_Icc_self
  have hrhs_meas : MeasureTheory.AEStronglyMeasurable rhs
      (MeasureTheory.volume.restrict (Set.uIoc x₀ x₁)) :=
    (((aestronglyMeasurable_deriv T.speed _).mul
      (hspeed_cont.aestronglyMeasurable measurableSet_uIoc)).add
      (hres_cont.aestronglyMeasurable measurableSet_uIoc)).sub hg
  have hae_sw : ∀ᵐ x ∂MeasureTheory.volume, ∀ p ∈ T.switchingPoints, x ≠ p := by
    have h : ∀ s : Finset ℝ, ∀ᵐ x ∂MeasureTheory.volume, ∀ p ∈ s, x ≠ p := fun s ↦
      Finset.induction_on s (by simp) fun a s _ ih ↦ by
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume a, ih]
          with x hxa hxs p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hxa
        · exact hxs p hp
    exact h T.switchingPoints
  have hae_eq : rhs =ᵐ[MeasureTheory.volume.restrict (Set.uIoc x₀ x₁)] T.control := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le hle]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume x₁, hae_sw]
      with x hxx₁ hx_sw hx_mem
    have hx_oo : x ∈ Set.Ioo x₀ x₁ := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxx₁⟩
    have hx_diff : x ∈ Set.Ioo x₀ x₁ \ (T.switchingPoints : Set ℝ) :=
      ⟨hx_oo, fun hp ↦ hx_sw x (Finset.mem_coe.mp hp) rfl⟩
    simp only [rhs, (T.hasDerivAt_speed x hx_diff).deriv]
    rw [div_mul_cancel₀ _ (T.speed_pos x hx_oo).ne']; ring
  have hctrl_meas := hrhs_meas.congr hae_eq
  let C : ℝ := max (M.brakingBound 0) (M.tractionBound 0)
  have hbound : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.uIoc x₀ x₁), ‖T.control x‖ ≤ C := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hle]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume x₁, hae_sw]
      with x hxx₁ hx_sw hx_mem
    have hx_oo : x ∈ Set.Ioo x₀ x₁ := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxx₁⟩
    have hv0 : 0 ≤ T.speed x := (T.speed_pos x hx_oo).le
    have hmem := T.control_mem_Icc x ⟨hx_oo, fun hp ↦ hx_sw x (Finset.mem_coe.mp hp) rfl⟩
    have hb := M.antitoneOn_brakingBound (le_rfl : (0 : ℝ) ≤ 0) hv0 hv0
    have ht := M.antitoneOn_tractionBound (le_rfl : (0 : ℝ) ≤ 0) hv0 hv0
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hmem.1, le_max_left (M.brakingBound 0) (M.tractionBound 0)],
      by linarith [hmem.2, le_max_right (M.brakingBound 0) (M.tractionBound 0)]⟩
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc x₀ x₁)) := by
    rw [Set.uIoc_of_le hle]; infer_instance
  exact intervalIntegrable_iff.mpr (MeasureTheory.Integrable.of_bound hctrl_meas C hbound)

/-- Signal-subinterval additivity of `tractiveCost` for a single stop-free level-track
`RealisticTrajectory` across arbitrary strictly increasing signal checkpoints
`0 = checkpoints 0 < ⋯ < checkpoints p = n`. -/
theorem RealisticTrajectory.tractiveCost_eq_sum_signalSubintervals {n p : ℕ}
    (P : TrackPartition n) {M : TrainPerformance} (T : RealisticTrajectory M 0 0 P.trackLength)
    {checkpoints : Fin (p + 1) → Fin (n + 1)} (hchk : StrictMono checkpoints)
    (h0 : checkpoints 0 = 0) (hlast : checkpoints (Fin.last p) = Fin.last n) :
    tractiveCost T.control 0 P.trackLength =
      ∑ r : Fin p,
        tractiveCost T.control
          (P.signalPos (checkpoints r.castSucc)) (P.signalPos (checkpoints r.succ)) :=
  tractiveCost_eq_sum_stops P hchk h0 hlast
    (T.intervalIntegrable_control MeasureTheory.aestronglyMeasurable_zero)

/-- A family of realistic sub-journey trajectories across consecutive scheduled stops
`stops : Fin (p + 1) → Fin (n + 1)` starts from rest and comes to rest at the endpoints of every
stop-to-stop segment `[x_{stops r}, x_{stops (r + 1)}]` (with strictly positive speed on each open
segment interior via `(sub r).speed_pos`). -/
def IsStoppedSubjourneyFamily {n p : ℕ} (P : TrackPartition n) {M : TrainPerformance}
    {g : ℝ → ℝ} (stops : Fin (p + 1) → Fin (n + 1))
    (sub : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))) :
    Prop :=
  ∀ r : Fin p,
    (sub r).speed (P.signalPos (stops r.castSucc)) = 0 ∧
      (sub r).speed (P.signalPos (stops r.succ)) = 0

/-- Unfolding lemma for `IsStoppedSubjourneyFamily`. -/
theorem isStoppedSubjourneyFamily_def {n p : ℕ} (P : TrackPartition n) {M : TrainPerformance}
    {g : ℝ → ℝ} (stops : Fin (p + 1) → Fin (n + 1))
    (sub : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))) :
    IsStoppedSubjourneyFamily P stops sub ↔
      ∀ r : Fin p,
        (sub r).speed (P.signalPos (stops r.castSucc)) = 0 ∧
          (sub r).speed (P.signalPos (stops r.succ)) = 0 := by
  exact (Iff.rfl : IsStoppedSubjourneyFamily P stops sub ↔ _)

private lemma notMem_subjourney_Ico_of_ne {n p : ℕ} (P : TrackPartition n)
    {stops : Fin (p + 1) → Fin (n + 1)} (hstops : StrictMono stops) {q r : Fin p} (hqr : q ≠ r)
    {x : ℝ} (hx : x ∈ Set.Ico (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))) :
    x ∉ Set.Ico (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)) := by
  intro hxq
  have hmono : Monotone (fun k : Fin (p + 1) ↦ P.signalPos (stops k)) :=
    P.monotone_signalPos.comp hstops.monotone
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · have hle : q.succ ≤ r.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
    linarith [hmono hle, hx.1, hxq.2]
  · have hle : r.succ ≤ q.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)
    linarith [hmono hle, hxq.1, hx.2]

/-- Global piecewise control `u : ℝ → ℝ` assembled from a family of sub-journey trajectories across
scheduled stops `stops : Fin (p + 1) → Fin (n + 1)`, taking value `(sub r).control x` on each
half-open segment `[x_{stops r}, x_{stops (r + 1)})` and `0` outside the union of segments. -/
noncomputable def gluedSubjourneyControl {n p : ℕ} (P : TrackPartition n) {M : TrainPerformance}
    {g : ℝ → ℝ} (stops : Fin (p + 1) → Fin (n + 1))
    (sub : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
    (x : ℝ) : ℝ :=
  ∑ r : Fin p,
    Set.indicator (Set.Ico (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
      (sub r).control x

/-- Unfolding lemma for `gluedSubjourneyControl`. -/
theorem gluedSubjourneyControl_def {n p : ℕ} (P : TrackPartition n) {M : TrainPerformance}
    {g : ℝ → ℝ} (stops : Fin (p + 1) → Fin (n + 1))
    (sub : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
    (x : ℝ) :
    gluedSubjourneyControl P stops sub x =
      ∑ r : Fin p,
        Set.indicator (Set.Ico (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
          (sub r).control x := by rfl

/-- On each half-open stop-to-stop interval `[x_{stops r}, x_{stops (r + 1)})`,
`gluedSubjourneyControl` agrees pointwise with `(sub r).control`. -/
theorem gluedSubjourneyControl_of_mem_Ico {n p : ℕ} (P : TrackPartition n)
    {M : TrainPerformance} {g : ℝ → ℝ} {stops : Fin (p + 1) → Fin (n + 1)}
    (hstops : StrictMono stops)
    (sub : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
    (r : Fin p) {x : ℝ}
    (hx : x ∈ Set.Ico (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))) :
    gluedSubjourneyControl P stops sub x = (sub r).control x := by
  rw [gluedSubjourneyControl_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    Set.indicator_of_mem hx]
  have hzero : ∑ q ∈ Finset.univ.erase r,
      Set.indicator (Set.Ico (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)))
        (sub q).control x = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      simp [Set.indicator, notMem_subjourney_Ico_of_ne P hstops (Finset.ne_of_mem_erase hq) hx]
  rw [hzero, add_zero]

/-- Multi-stop journey tractive-cost additivity: for any family `sub` of level-track realistic
sub-journey trajectories across strictly increasing scheduled stops
`0 = stops 0 < ⋯ < stops p = n` and any global control `u : ℝ → ℝ` agreeing with
`(sub r).control` on each open stop-to-stop interval `(x_{stops r}, x_{stops (r + 1)})`, `u` is
interval-integrable on `[0, P.trackLength]` and its total `tractiveCost` equals the sum of the
sub-journey tractive costs. -/
theorem tractiveCost_piecewiseStopControl_eq_sum {n p : ℕ} (P : TrackPartition n)
    {M : TrainPerformance} {stops : Fin (p + 1) → Fin (n + 1)} (hstops : StrictMono stops)
    (h0 : stops 0 = 0) (hlast : stops (Fin.last p) = Fin.last n)
    (sub : (r : Fin p) →
      RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
    {u : ℝ → ℝ}
    (hu : ∀ r : Fin p,
      ∀ x ∈ Set.Ioo (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)),
        u x = (sub r).control x) :
    IntervalIntegrable u MeasureTheory.volume 0 P.trackLength ∧
      tractiveCost u 0 P.trackLength =
        ∑ r : Fin p,
          tractiveCost (sub r).control
            (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) := by
  have hu_seg : ∀ r : Fin p,
      IntervalIntegrable u MeasureTheory.volume
        (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) := fun r ↦ by
    have hle := (sub r).lt_endpoints.le
    have hint := (sub r).intervalIntegrable_control MeasureTheory.aestronglyMeasurable_zero
    rw [intervalIntegrable_iff] at hint ⊢
    refine hint.congr ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hle]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume
      (P.signalPos (stops r.succ))] with x hxb hx_mem
    exact (hu r x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩).symm
  have hu_pref : ∀ q : ℕ, (hq : q ≤ p) →
      IntervalIntegrable u MeasureTheory.volume
        (P.signalPos (stops 0)) (P.signalPos (stops ⟨q, by omega⟩)) := by
    intro q
    induction q with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ q ih => intro hq; exact (ih (Nat.le_of_succ_le hq)).trans (hu_seg ⟨q, hq⟩)
  have hu_int := hu_pref p le_rfl
  rw [h0, P.signalPos_zero, show (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p from rfl,
    hlast, ← P.trackLength_def] at hu_int
  refine ⟨hu_int, ?_⟩
  rw [tractiveCost_eq_sum_stops P hstops h0 hlast hu_int]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tractiveCost_eq_integral_max, tractiveCost_eq_integral_max]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (sub r).lt_endpoints.le]
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume
    (P.signalPos (stops r.succ))] with x hxb hx_mem
  rw [hu r x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩]

/-- Concrete multi-stop journey tractive-cost additivity for `gluedSubjourneyControl P stops sub`
across strictly increasing scheduled stops `0 = stops 0 < ⋯ < stops p = n`. -/
theorem tractiveCost_gluedSubjourneyControl_eq_sum {n p : ℕ} (P : TrackPartition n)
    {M : TrainPerformance} {stops : Fin (p + 1) → Fin (n + 1)} (hstops : StrictMono stops)
    (h0 : stops 0 = 0) (hlast : stops (Fin.last p) = Fin.last n)
    (sub : (r : Fin p) →
      RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))) :
    IntervalIntegrable (gluedSubjourneyControl P stops sub)
        MeasureTheory.volume 0 P.trackLength ∧
      tractiveCost (gluedSubjourneyControl P stops sub) 0 P.trackLength =
        ∑ r : Fin p,
          tractiveCost (sub r).control
            (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) :=
  tractiveCost_piecewiseStopControl_eq_sum P hstops h0 hlast sub fun r _ hx ↦
    gluedSubjourneyControl_of_mem_Ico P hstops sub r (Set.Ioo_subset_Ico_self hx)

/-- Independent computation of sub-journeys between scheduled stops: a tuple of sub-journey
trajectories `sub₀` across stop segments `[x_{stops r}, x_{stops (r + 1)}]` minimizes total journey
tractive energy cost `∑ r, tractiveCost (sub r).control x_{stops r} x_{stops (r + 1)}` over an
arbitrary per-segment constraint family `S r` (such as zero endpoint speeds and prescribed signal
times on segment `r`) if and only if each sub-journey `sub₀ r` independently minimizes tractive
cost on segment `r`. -/
theorem isMinOn_subjourney_tractiveCost_iff {n p : ℕ} (P : TrackPartition n)
    (M : TrainPerformance) (g : ℝ → ℝ) (stops : Fin (p + 1) → Fin (n + 1))
    (S : (r : Fin p) →
      Set (RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))))
    {sub₀ : (r : Fin p) →
      RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))}
    (hsub₀ : ∀ r : Fin p, sub₀ r ∈ S r) :
    IsMinOn
      (fun sub : (r : Fin p) →
          RealisticTrajectory M g (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) ↦
        ∑ r : Fin p,
          tractiveCost (sub r).control
            (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
      {sub | ∀ r : Fin p, sub r ∈ S r} sub₀ ↔
    ∀ r : Fin p,
      IsMinOn
        (fun t : RealisticTrajectory M g
            (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) ↦
          tractiveCost t.control (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
        (S r) (sub₀ r) := by
  refine ⟨fun hmin r t ht ↦ ?_, fun hmin sub hsub ↦ Finset.sum_le_sum fun r _ ↦ hmin r (hsub r)⟩
  let sub' := Function.update sub₀ r t
  have hsub' : ∀ q : Fin p, sub' q ∈ S q := fun q ↦ by
    by_cases hqr : q = r
    · subst hqr; simpa [sub'] using ht
    · simpa [sub', hqr] using hsub₀ q
  have hle : ∑ q, tractiveCost (sub₀ q).control
        (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)) ≤
      ∑ q, tractiveCost (sub' q).control
        (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)) := hmin hsub'
  rw [← Finset.add_sum_erase Finset.univ
      (fun q : Fin p ↦ tractiveCost (sub₀ q).control
        (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ))) (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ
      (fun q : Fin p ↦ tractiveCost (sub' q).control
        (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ))) (Finset.mem_univ r)] at hle
  have hrest :
      ∑ q ∈ Finset.univ.erase r, tractiveCost (sub' q).control
          (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)) =
        ∑ q ∈ Finset.univ.erase r, tractiveCost (sub₀ q).control
          (P.signalPos (stops q.castSucc)) (P.signalPos (stops q.succ)) :=
    Finset.sum_congr rfl fun q hq ↦ by simp [sub', Finset.ne_of_mem_erase hq]
  have hr_eq : tractiveCost (sub' r).control
      (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) =
      tractiveCost t.control (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) := by
    simp [sub']
  rw [hrest, hr_eq] at hle
  exact le_of_add_le_add_right hle

/-- Multi-stop journey optimization decoupling: a stopped sub-journey family `sub₀` across
strictly increasing scheduled stops `0 = stops 0 < ⋯ < stops p = n` minimizes the global
tractive cost `tractiveCost (gluedSubjourneyControl P stops sub) 0 P.trackLength` over all stopped
sub-journey families satisfying per-segment constraints `S r` if and only if each sub-journey
`sub₀ r` independently minimizes its segment `tractiveCost` over stopped trajectories in `S r`. -/
theorem isMinOn_stoppedSubjourney_tractiveCost_iff {n p : ℕ} (P : TrackPartition n)
    (M : TrainPerformance) {stops : Fin (p + 1) → Fin (n + 1)} (hstops : StrictMono stops)
    (h0 : stops 0 = 0) (hlast : stops (Fin.last p) = Fin.last n)
    (S : (r : Fin p) →
      Set (RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))))
    {sub₀ : (r : Fin p) →
      RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ))}
    (hstop₀ : IsStoppedSubjourneyFamily P stops sub₀) (hsub₀ : ∀ r : Fin p, sub₀ r ∈ S r) :
    IsMinOn
      (fun sub : (r : Fin p) →
          RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) ↦
        tractiveCost (gluedSubjourneyControl P stops sub) 0 P.trackLength)
      {sub | IsStoppedSubjourneyFamily P stops sub ∧ ∀ r : Fin p, sub r ∈ S r}
      sub₀ ↔
    ∀ r : Fin p,
      IsMinOn
        (fun t : RealisticTrajectory M 0
            (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) ↦
          tractiveCost t.control (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)))
        {t ∈ S r | t.speed (P.signalPos (stops r.castSucc)) = 0 ∧
          t.speed (P.signalPos (stops r.succ)) = 0}
        (sub₀ r) := by
  have hset :
      {sub | IsStoppedSubjourneyFamily P stops sub ∧ ∀ r : Fin p, sub r ∈ S r} =
        {sub | ∀ r : Fin p, sub r ∈ {t ∈ S r | t.speed (P.signalPos (stops r.castSucc)) = 0 ∧
          t.speed (P.signalPos (stops r.succ)) = 0}} := by
    ext sub; simp [IsStoppedSubjourneyFamily, forall_and, and_comm]
  have hcost :
      (fun sub : (r : Fin p) →
          RealisticTrajectory M 0 (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) ↦
        tractiveCost (gluedSubjourneyControl P stops sub) 0 P.trackLength) =
      fun sub ↦ ∑ r : Fin p,
        tractiveCost (sub r).control
          (P.signalPos (stops r.castSucc)) (P.signalPos (stops r.succ)) :=
    funext fun sub ↦ (tractiveCost_gluedSubjourneyControl_eq_sum P hstops h0 hlast sub).2
  rw [hset, hcost]
  exact isMinOn_subjourney_tractiveCost_iff P M 0 stops _ fun r ↦ ⟨hsub₀ r, hstop₀ r⟩

end SeparationCombinatorics

/-! ### Parametric Active-Separation Fleet Schedule -/

section ParametricFleetSchedule

/-- Parametric active-separation fleet timetable `t_{i,j}(T, h)` defined recursively on train index
`i : Fin m` from journey duration `T : ℝ` and parameter vector `h : Fin (n + m - 2) → ℝ`
(`1 ≤ m`, `2 ≤ n`). -/
def fleetSchedule (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) : Fin m → Fin (n + 1) → ℝ
  | ⟨0, _⟩, j =>
      if hj0 : j.val = 0 then 0
      else if hjn : j.val = n then T
      else h ⟨j.val - 1, by omega⟩
  | ⟨i + 1, hi⟩, j =>
      if hj1 : j.val + 1 < n then fleetSchedule m n T h ⟨i, by omega⟩ ⟨j.val + 2, by omega⟩
      else if hjn : j.val + 1 = n then h ⟨n - 1 + i, by omega⟩
      else
        (if hn2 : 1 < n then fleetSchedule m n T h ⟨i, by omega⟩ ⟨2, by omega⟩
         else if hn1 : n = 1 then h ⟨i, by omega⟩
         else 0) + T
termination_by i _ => i.val

/-- Schedule values of the leading train `0` in `fleetSchedule`. -/
theorem fleetSchedule_zero (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) (hm : 0 < m)
    (j : Fin (n + 1)) :
    fleetSchedule m n T h ⟨0, hm⟩ j =
      if hj0 : j.val = 0 then 0
      else if hjn : j.val = n then T
      else h ⟨j.val - 1, by omega⟩ := by
  rw [fleetSchedule]

/-- Schedule values of successor train `i + 1` in `fleetSchedule` when `1 ≤ n`. -/
theorem fleetSchedule_succ (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) {i : ℕ}
    (hi : i + 1 < m) (hn : 1 ≤ n) (j : Fin (n + 1)) :
    fleetSchedule m n T h ⟨i + 1, hi⟩ j =
      if hj1 : j.val + 1 < n then fleetSchedule m n T h ⟨i, by omega⟩ ⟨j.val + 2, by omega⟩
      else if hjn : j.val + 1 = n then h ⟨n - 1 + i, by omega⟩
      else fleetSchedule m n T h ⟨i + 1, hi⟩ 0 + T := by
  have hrhs : fleetSchedule m n T h ⟨i + 1, hi⟩ 0 =
      if hn2 : 1 < n then fleetSchedule m n T h ⟨i, by omega⟩ ⟨2, by omega⟩
      else if hn1 : n = 1 then h ⟨i, by omega⟩
      else 0 := by
    rw [fleetSchedule]
    simp only [Fin.val_zero, zero_add]
    by_cases hn2 : 1 < n
    · simp [hn2]
    · have hn1 : n = 1 := by omega
      subst hn1; simp
  conv_lhs => rw [fleetSchedule]
  by_cases hj1 : j.val + 1 < n
  · simp [hj1]
  · by_cases hjn : j.val + 1 = n
    · simp [hjn]
    · simp only [hj1, hjn, ↓reduceDIte, hrhs]

/-- Initial departure time of train `0` is `0`. -/
@[simp, grind =]
theorem fleetSchedule_zero_zero (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) (hm : 0 < m) :
    fleetSchedule m n T h ⟨0, hm⟩ 0 = 0 := by
  simp [fleetSchedule_zero]

/-- Arrival time of train `0` at signal `n` is `T` when `1 ≤ n`. -/
@[simp, grind =]
theorem fleetSchedule_zero_last (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ)
    (hm : 0 < m) (hn : 1 ≤ n) :
    fleetSchedule m n T h ⟨0, hm⟩ (Fin.last n) = T := by
  simp [fleetSchedule_zero, show n ≠ 0 by omega]

/-- Interior signal times for train `0`. -/
theorem fleetSchedule_zero_interior (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) (hm : 0 < m)
    {j : Fin (n + 1)} (hj0 : 0 < j.val) (hjn : j.val < n) :
    fleetSchedule m n T h ⟨0, hm⟩ j = h ⟨j.val - 1, by omega⟩ := by
  rw [fleetSchedule_zero]
  have h1 : j.val ≠ 0 := by omega
  have h2 : j.val ≠ n := by omega
  simp [h1, h2]

/-- Active-separation identity along successor trains `i + 1` on `0 ≤ j ≤ n - 2`. -/
theorem fleetSchedule_succ_of_lt (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) {i j : ℕ}
    (hi : i + 1 < m) (hj : j + 1 < n) :
    fleetSchedule m n T h ⟨i + 1, hi⟩ ⟨j, by omega⟩ =
      fleetSchedule m n T h ⟨i, by omega⟩ ⟨j + 2, by omega⟩ := by
  rw [fleetSchedule_succ m n T h hi (by omega)]
  simp [hj]

/-- Penultimate signal time `t_{i+1, n-1} = h_{n - 1 + i}` for successor train `i + 1` when
`1 ≤ n`. -/
theorem fleetSchedule_succ_penult (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) {i : ℕ}
    (hi : i + 1 < m) (hn : 1 ≤ n) :
    fleetSchedule m n T h ⟨i + 1, hi⟩ ⟨n - 1, by omega⟩ = h ⟨n - 1 + i, by omega⟩ := by
  rw [fleetSchedule_succ m n T h hi hn]
  have h2 : (n - 1) + 1 = n := by omega
  simp [h2]

/-- Final signal time `t_{i+1, n} = t_{i+1, 0} + T` for successor train `i + 1` when `1 ≤ n`. -/
theorem fleetSchedule_succ_last (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) {i : ℕ}
    (hi : i + 1 < m) (hn : 1 ≤ n) :
    fleetSchedule m n T h ⟨i + 1, hi⟩ (Fin.last n) =
      fleetSchedule m n T h ⟨i + 1, hi⟩ 0 + T := by
  rw [fleetSchedule_succ m n T h hi hn]
  simp

/-- `fleetSchedule` satisfies complete active separation `IsActiveSeparated` for all `m` and `n`. -/
theorem isActiveSeparated_fleetSchedule (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ) :
    IsActiveSeparated (fleetSchedule m n T h) := by
  intro i j
  exact fleetSchedule_succ_of_lt m n T h (by omega) (by omega)

/-- Every train in `fleetSchedule m n T h` has total journey duration `T` when `1 ≤ n`. -/
theorem fleetSchedule_journeyDuration (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ)
    (hn : 1 ≤ n) (i : Fin m) :
    fleetSchedule m n T h i (Fin.last n) - fleetSchedule m n T h i 0 = T := by
  rcases i with ⟨_ | i, hi⟩
  · simp [hn]
  · rw [fleetSchedule_succ_last m n T h hi hn]; ring

/-- Closed-form expression for `fleetSchedule` on trains `i` above the half-track threshold
`2 * (i + 1) ≤ n` (corresponding to one-based train index `1 ≤ i + 1 ≤ n / 2` for `2 ≤ n`). -/
theorem fleetSchedule_closedForm_of_le_half (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ)
    (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i < m) (h2i : 2 * (i + 1) ≤ n) (j : Fin (n + 1)),
      ((hj : j.val ≤ n - 2 * i) →
        fleetSchedule m n T h ⟨i, hi⟩ j =
          if h0 : 2 * i + j.val = 0 then 0
          else if hn' : j.val = n - 2 * i then T
          else h ⟨2 * i + j.val - 1, by omega⟩) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → (hℓi : ℓ ≤ i) → j.val = n - 2 * i + 2 * ℓ - 1 →
        fleetSchedule m n T h ⟨i, hi⟩ j = h ⟨n - 2 + ℓ, by omega⟩) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → (hℓi : ℓ ≤ i) → j.val = n - 2 * i + 2 * ℓ →
        fleetSchedule m n T h ⟨i, hi⟩ j = h ⟨2 * ℓ - 1, by omega⟩ + T) := by
  intro i hi h2i j
  induction i generalizing j with
  | zero =>
    refine ⟨fun hj ↦ ?_, fun ℓ hℓ1 hℓ0 ↦ by omega, fun ℓ hℓ1 hℓ0 ↦ by omega⟩
    rw [fleetSchedule_zero]
    simp only [Nat.mul_zero, Nat.sub_zero, zero_add]
  | succ i ih =>
    rcases j with ⟨j, hj_lt⟩
    have hi' : i < m := by omega
    have h2i' : 2 * (i + 1) ≤ n := by omega
    refine ⟨fun hj ↦ ?_, fun ℓ hℓ1 hℓi hjeq ↦ ?_, fun ℓ hℓ1 hℓi hjeq ↦ ?_⟩
    · dsimp only at hj ⊢
      have hne0 : 2 * (i + 1) + j ≠ 0 := by omega
      have hjlt : j + 1 < n := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne0), fleetSchedule_succ_of_lt m n T h hi hjlt]
      have ih_step := (ih hi' h2i' ⟨j + 2, by omega⟩).1 (by simp; omega)
      dsimp only at ih_step
      have hne0' : 2 * i + (j + 2) ≠ 0 := by omega
      rw [ih_step, dite_eq_right_of_eq_false (eq_false hne0')]
      by_cases heq : j = n - 2 * (i + 1)
      · have heq' : j + 2 = n - 2 * i := by omega
        rw [dite_eq_left_of_eq_true (eq_true heq), dite_eq_left_of_eq_true (eq_true heq')]
      · have heq' : j + 2 ≠ n - 2 * i := by omega
        rw [dite_eq_right_of_eq_false (eq_false heq), dite_eq_right_of_eq_false (eq_false heq')]
        congr 1; ext; simp; omega
    · dsimp only at hjeq
      by_cases hℓ_top : ℓ = i + 1
      · subst hℓ_top
        have hj_pen : (⟨j, hj_lt⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        rw [hj_pen, fleetSchedule_succ_penult m n T h hi (by omega)]
        congr 1; ext; simp; omega
      · have hℓi' : ℓ ≤ i := by omega
        have hjlt : j + 1 < n := by omega
        rw [fleetSchedule_succ_of_lt m n T h hi hjlt]
        exact (ih hi' h2i' ⟨j + 2, by omega⟩).2.1 ℓ hℓ1 hℓi' (by simp; omega)
    · dsimp only at hjeq
      by_cases hℓ_top : ℓ = i + 1
      · subst hℓ_top
        have hj_last : (⟨j, hj_lt⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
        rw [hj_last, fleetSchedule_succ_last m n T h hi (by omega),
          show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl,
          fleetSchedule_succ_of_lt m n T h hi (by omega)]
        have ih_0 := (ih hi' h2i' ⟨2, by omega⟩).1 (by simp; omega)
        dsimp only at ih_0
        have hne2 : 2 * i + 2 ≠ 0 := by omega
        have hne_n : 2 ≠ n - 2 * i := by omega
        rw [ih_0, dite_eq_right_of_eq_false (eq_false hne2),
          dite_eq_right_of_eq_false (eq_false hne_n)]
        congr 2
      · have hℓi' : ℓ ≤ i := by omega
        have hjlt : j + 1 < n := by omega
        rw [fleetSchedule_succ_of_lt m n T h hi hjlt]
        exact (ih hi' h2i' ⟨j + 2, by omega⟩).2.2 ℓ hℓ1 hℓi' (by simp; omega)

/-- Counterexample for the odd-section timetable display: for `n = 2 * k + 1` with `k = 2`
(`n = 5`, `m = 3`, zero-based `h : Fin 6 → ℝ` where `h 3` is one-based `h_4 = h_{3k-2}` and
`h 4` is one-based `h_5 = h_{3k-1}`), the entry of train `2` at signal `2` in
`fleetSchedule 3 5 T h` equals `h 4`, not `h 3`, and on every feasible schedule `h 3 ≠ h 4`. -/
theorem erratum4_table2_counterexample (T : ℝ) (h : Fin 6 → ℝ) :
    fleetSchedule 3 5 T h 2 2 = fleetSchedule 3 5 T h 1 4 ∧
      fleetSchedule 3 5 T h 2 2 = h 4 ∧
      (IsFeasibleTrainSchedule (fleetSchedule 3 5 T h) → h 3 ≠ h 4) := by
  have h22 : fleetSchedule 3 5 T h 2 2 = fleetSchedule 3 5 T h 1 4 :=
    fleetSchedule_succ_of_lt 3 5 T h (i := 1) (j := 2) (by omega) (by omega)
  have h14 : fleetSchedule 3 5 T h 1 4 = h 4 :=
    fleetSchedule_succ_penult 3 5 T h (i := 0) (by omega) (by omega)
  refine ⟨h22, h22.trans h14, fun hfeas heq ↦ ?_⟩
  have h12_eq : fleetSchedule 3 5 T h 1 2 = h 3 := by
    have hs := fleetSchedule_succ_of_lt 3 5 T h (i := 0) (j := 2) (by omega) (by omega)
    have hz := fleetSchedule_zero_interior 3 5 T h (by omega) (j := (4 : Fin 6))
      (by decide) (by decide)
    exact hs.trans hz
  have hlt := hfeas 1 (by decide : (2 : Fin 6) < 4)
  rw [h12_eq, h14, heq] at hlt
  exact lt_irrefl (h 4) hlt

/-- Companion counterexample for row `T_{k+2}` (line 392) of Table 2: for `n = 2 * k + 1` with
`k = 2` (`n = 5`, `m = 4`, zero-based `h : Fin 7 → ℝ` where `h 3` is `h_4 = h_{3k-2}` and `h 5` is
`h_6 = h_{3k}`), the entry of train `3` at signal `2` in `fleetSchedule 4 5 T h` equals `h 5`, not
`h 3`, and on every feasible schedule `h 3 ≠ h 5`. -/
theorem erratum4_table2_row_kPlus2_counterexample (T : ℝ) (h : Fin 7 → ℝ) :
    fleetSchedule 4 5 T h 3 2 = fleetSchedule 4 5 T h 2 4 ∧
      fleetSchedule 4 5 T h 3 2 = h 5 ∧
      (IsFeasibleTrainSchedule (fleetSchedule 4 5 T h) → h 3 ≠ h 5) := by
  have h32 : fleetSchedule 4 5 T h 3 2 = fleetSchedule 4 5 T h 2 4 :=
    fleetSchedule_succ_of_lt 4 5 T h (i := 2) (j := 2) (by omega) (by omega)
  have h24 : fleetSchedule 4 5 T h 2 4 = h 5 :=
    fleetSchedule_succ_penult 4 5 T h (i := 1) (by omega) (by omega)
  refine ⟨h32, h32.trans h24, fun hfeas heq ↦ ?_⟩
  have h12_eq : fleetSchedule 4 5 T h 1 2 = h 3 := by
    have hs := fleetSchedule_succ_of_lt 4 5 T h (i := 0) (j := 2) (by omega) (by omega)
    have hz := fleetSchedule_zero_interior 4 5 T h (by omega) (j := (4 : Fin 6))
      (by decide) (by decide)
    exact hs.trans hz
  have h14_eq : fleetSchedule 4 5 T h 1 4 = h 4 :=
    fleetSchedule_succ_penult 4 5 T h (i := 0) (by omega) (by omega)
  have h22_eq : fleetSchedule 4 5 T h 2 2 = h 4 :=
    (fleetSchedule_succ_of_lt 4 5 T h (i := 1) (j := 2) (by omega) (by omega)).trans h14_eq
  have hlt1 := hfeas 1 (by decide : (2 : Fin 6) < 4)
  have hlt2 := hfeas 2 (by decide : (2 : Fin 6) < 4)
  rw [h12_eq, h14_eq] at hlt1
  rw [h22_eq, h24, ← heq] at hlt2
  exact lt_asymm hlt1 hlt2

/-- Explicit affine decomposition of each entry `fleetSchedule m n T h i j` into a parameter index
(or `none` for constants) and a `T`-multiplicity `q : ℕ`. -/
def fleetScheduleCoord (m n : ℕ) : Fin m → Fin (n + 1) → Option (Fin (n + m - 2)) × ℕ
  | ⟨0, _⟩, j =>
      if hj0 : j.val = 0 then (none, 0)
      else if hjn : j.val = n then (none, 1)
      else (some ⟨j.val - 1, by omega⟩, 0)
  | ⟨i + 1, hi⟩, j =>
      if hj1 : j.val + 1 < n then fleetScheduleCoord m n ⟨i, by omega⟩ ⟨j.val + 2, by omega⟩
      else if hjn : j.val + 1 = n then (some ⟨n - 1 + i, by omega⟩, 0)
      else
        let c :=
          if hn2 : 1 < n then fleetScheduleCoord m n ⟨i, by omega⟩ ⟨2, by omega⟩
          else if hn1 : n = 1 then (some ⟨i, by omega⟩, 0)
          else (none, 0)
        (c.1, c.2 + 1)
termination_by i _ => i.val

/-- Explicit evaluation of `fleetScheduleCoord` on train `0`. -/
theorem fleetScheduleCoord_zero (m n : ℕ) (hm : 0 < m) (j : Fin (n + 1)) :
    fleetScheduleCoord m n ⟨0, hm⟩ j =
      if hj0 : j.val = 0 then (none, 0)
      else if hjn : j.val = n then (none, 1)
      else (some ⟨j.val - 1, by omega⟩, 0) := by
  rw [fleetScheduleCoord]

/-- Explicit evaluation of `fleetScheduleCoord` on successor train `i + 1`. -/
theorem fleetScheduleCoord_succ (m n : ℕ) {i : ℕ} (hi : i + 1 < m) (j : Fin (n + 1)) :
    fleetScheduleCoord m n ⟨i + 1, hi⟩ j =
      if hj1 : j.val + 1 < n then fleetScheduleCoord m n ⟨i, by omega⟩ ⟨j.val + 2, by omega⟩
      else if hjn : j.val + 1 = n then (some ⟨n - 1 + i, by omega⟩, 0)
      else
        let c :=
          if hn2 : 1 < n then fleetScheduleCoord m n ⟨i, by omega⟩ ⟨2, by omega⟩
          else if hn1 : n = 1 then (some ⟨i, by omega⟩, 0)
          else (none, 0)
        (c.1, c.2 + 1) := by
  conv_lhs => rw [fleetScheduleCoord]

/-- Evaluating `fleetScheduleCoord` recovers `fleetSchedule` identically. -/
theorem fleetSchedule_eq_coord (m n : ℕ) (T : ℝ) (h : Fin (n + m - 2) → ℝ)
    (i : Fin m) (j : Fin (n + 1)) :
    fleetSchedule m n T h i j =
      (match (fleetScheduleCoord m n i j).1 with | none => 0 | some k => h k) +
        ((fleetScheduleCoord m n i j).2 : ℝ) * T := by
  rcases i with ⟨i, hi⟩
  revert j
  induction i with
  | zero =>
    intro j
    rw [fleetSchedule, fleetScheduleCoord]
    split_ifs <;> simp
  | succ i ih =>
    intro j
    rw [fleetSchedule, fleetScheduleCoord]
    split_ifs with hj1 hjn hn2 hn1
    · exact ih (by omega) ⟨j.val + 2, by omega⟩
    · simp
    · have ih2 := ih (by omega) ⟨2, by omega⟩
      rw [ih2, Nat.cast_add, Nat.cast_one]
      ring
    · simp
    · simp

/-- Set of signal indices `j : Fin (n + 1)` on train `i` where `fleetSchedule m n T h i j`
depends affinely on parameter `h_k`. -/
def fleetScheduleIndexSet (m n : ℕ) (i : Fin m) (k : Fin (n + m - 2)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ (fleetScheduleCoord m n i j).1 = some k

/-- Membership characterization for `fleetScheduleIndexSet`. -/
@[simp, grind =]
theorem mem_fleetScheduleIndexSet {m n : ℕ} {i : Fin m} {k : Fin (n + m - 2)}
    {j : Fin (n + 1)} :
    j ∈ fleetScheduleIndexSet m n i k ↔ (fleetScheduleCoord m n i j).1 = some k := by
  simp [fleetScheduleIndexSet]

/-- Distinct parameters `k ≠ ℓ` appear at disjoint sets of signal indices on every train `i`. -/
theorem disjoint_fleetScheduleIndexSet {m n : ℕ} (i : Fin m) {k ℓ : Fin (n + m - 2)}
    (hkℓ : k ≠ ℓ) :
    Disjoint (fleetScheduleIndexSet m n i k) (fleetScheduleIndexSet m n i ℓ) := by
  rw [Finset.disjoint_left]
  intro j hjk hjℓ
  simp only [mem_fleetScheduleIndexSet] at hjk hjℓ
  exact hkℓ (Option.some.inj (hjk.symm.trans hjℓ))

private lemma fleetScheduleCoord_lt_bound {m n : ℕ} (hn : 2 ≤ n) :
    ∀ (p : ℕ) (hp : p < m) (q : Fin (n + 1)) (k : Fin (n + m - 2)),
      (fleetScheduleCoord m n ⟨p, hp⟩ q).1 = some k → k.val < n - 1 + p := by
  intro p
  induction p with
  | zero =>
    intro hp q k hk
    rw [fleetScheduleCoord] at hk
    by_cases hq0 : q.val = 0
    · simp [hq0] at hk
    · by_cases hqn : q.val = n
      · simp [hqn] at hk; split_ifs at hk
      · simp only [hq0, hqn, ↓reduceDIte, Option.some.injEq] at hk
        have hq_lt := q.isLt
        have hk_val : k.val = q.val - 1 := congrArg Fin.val hk.symm
        omega
  | succ p ihp =>
    intro hp q k hk
    rw [fleetScheduleCoord] at hk
    have hn2 : 1 < n := by omega
    by_cases hq1 : q.val + 1 < n
    · simp only [hq1, ↓reduceDIte] at hk
      exact lt_trans (ihp (by omega) ⟨q.val + 2, by omega⟩ k hk) (by omega)
    · by_cases hq2 : q.val + 1 = n
      · dsimp only at hk
        rw [dite_eq_right_of_eq_false (eq_false hq1), dite_eq_left_of_eq_true (eq_true hq2)] at hk
        dsimp only at hk
        injection hk with hk'
        have hk_val : k.val = n - 1 + p := congrArg Fin.val hk'.symm
        omega
      · simp only [hq1, hq2, hn2, ↓reduceDIte] at hk
        exact lt_trans (ihp (by omega) ⟨2, by omega⟩ k hk) (by omega)

private lemma fleetScheduleCoord_fst_ne_succ {m n : ℕ} (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i < m) (j : Fin n),
      (fleetScheduleCoord m n ⟨i, hi⟩ j.castSucc).1 ≠ none →
      (fleetScheduleCoord m n ⟨i, hi⟩ j.castSucc).1 ≠
        (fleetScheduleCoord m n ⟨i, hi⟩ j.succ).1 := by
  intro i
  induction i with
  | zero =>
    intro hi ⟨j, hj⟩ hne heq
    rw [fleetScheduleCoord] at hne
    rw [fleetScheduleCoord, fleetScheduleCoord] at heq
    simp only [Fin.val_castSucc, Fin.val_succ] at hne heq
    by_cases hj0 : j = 0
    · simp [hj0] at hne
    · have hjn : j ≠ n := by omega
      have hj1_ne0 : j + 1 ≠ 0 := by omega
      by_cases hj1 : j + 1 = n
      · simp only [hj0, hjn, hj1, ↓reduceDIte] at heq
        split_ifs at heq
      · simp only [hj0, hjn, hj1_ne0, hj1, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at heq
        omega
  | succ i ih =>
    intro hi ⟨j, hj⟩ hne heq
    have hn2 : 1 < n := by omega
    by_cases hj2 : j + 2 < n
    · have h1 : fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩ =
          fleetScheduleCoord m n ⟨i, by omega⟩ ⟨j + 2, by omega⟩ := by
        rw [fleetScheduleCoord]
        simp [show j + 1 < n by omega]
      have h2 : fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩ =
          fleetScheduleCoord m n ⟨i, by omega⟩ ⟨j + 3, by omega⟩ := by
        rw [fleetScheduleCoord]
        simp [show j + 1 + 1 < n by omega]
      change (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 ≠ none at hne
      change (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 =
        (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩).1 at heq
      rw [h1] at hne heq
      rw [h2] at heq
      exact ih (by omega) ⟨j + 2, by omega⟩ hne heq
    · have hcase : j + 1 = n - 1 ∨ j + 1 = n := by omega
      rcases hcase with hpen | hlast
      · have h1 : (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 =
            (fleetScheduleCoord m n ⟨i, by omega⟩ ⟨j + 2, by omega⟩).1 := by
          rw [fleetScheduleCoord]
          simp [show j + 1 < n by omega]
        have h2 : (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩).1 =
            some ⟨n - 1 + i, by omega⟩ := by
          rw [fleetScheduleCoord]
          have hb : j + 1 + 1 = n := by omega
          simp [hb]
        change (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 =
          (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩).1 at heq
        rw [h1, h2] at heq
        have hlt := fleetScheduleCoord_lt_bound hn i (by omega) ⟨j + 2, by omega⟩
          ⟨n - 1 + i, by omega⟩ heq
        simp at hlt
      · have h1 : (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 =
            some ⟨n - 1 + i, by omega⟩ := by
          rw [fleetScheduleCoord]
          simp [hlast]
        have h2 : (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩).1 =
            (fleetScheduleCoord m n ⟨i, by omega⟩ ⟨2, by omega⟩).1 := by
          rw [fleetScheduleCoord]
          have ha : ¬(j + 1 + 1 < n) := by omega
          have hb : ¬(j + 1 + 1 = n) := by omega
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb),
            dite_eq_left_of_eq_true (eq_true hn2)]
        change (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j, by omega⟩).1 =
          (fleetScheduleCoord m n ⟨i + 1, hi⟩ ⟨j + 1, by omega⟩).1 at heq
        rw [h1, h2] at heq
        have hlt := fleetScheduleCoord_lt_bound hn i (by omega) ⟨2, by omega⟩
          ⟨n - 1 + i, by omega⟩ heq.symm
        simp at hlt

/-- Non-adjacency of parameter occurrences along any train: if `j.castSucc ∈ F_{i, k}`, then
`j.succ ∉ F_{i, k}`. -/
theorem succ_notMem_fleetScheduleIndexSet_of_castSucc_mem {m n : ℕ} (hn : 2 ≤ n)
    (i : Fin m) (k : Fin (n + m - 2)) {j : Fin n}
    (hj : j.castSucc ∈ fleetScheduleIndexSet m n i k) :
    j.succ ∉ fleetScheduleIndexSet m n i k := by
  intro hjsucc
  simp only [mem_fleetScheduleIndexSet] at hj hjsucc
  have hne : (fleetScheduleCoord m n i j.castSucc).1 ≠ none := by rw [hj]; simp
  exact fleetScheduleCoord_fst_ne_succ hn i.val i.isLt j hne (hj.trans hjsucc.symm)

/-- Symmetric non-adjacency: if `j.succ ∈ F_{i, k}`, then `j.castSucc ∉ F_{i, k}`. -/
theorem castSucc_notMem_fleetScheduleIndexSet_of_succ_mem {m n : ℕ} (hn : 2 ≤ n)
    (i : Fin m) (k : Fin (n + m - 2)) {j : Fin n}
    (hj : j.succ ∈ fleetScheduleIndexSet m n i k) :
    j.castSucc ∉ fleetScheduleIndexSet m n i k :=
  fun hc ↦ succ_notMem_fleetScheduleIndexSet_of_castSucc_mem hn i k hc hj

/-- Injectivity of the vector of section traversal durations in `fleetSchedule`: if `h₁` and `h₂`
yield identical section durations for all trains `i` and sections `j`, then `h₁ = h₂`. -/
theorem eq_of_section_durations_eq_fleetSchedule {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (T : ℝ)
    {h₁ h₂ : Fin (n + m - 2) → ℝ}
    (hdur : ∀ (i : Fin m) (j : Fin n),
      fleetSchedule m n T h₁ i j.succ - fleetSchedule m n T h₁ i j.castSucc =
        fleetSchedule m n T h₂ i j.succ - fleetSchedule m n T h₂ i j.castSucc) :
    h₁ = h₂ := by
  have htrain : ∀ (i : Fin m) (j : Fin (n + 1)),
      fleetSchedule m n T h₁ i j - fleetSchedule m n T h₁ i 0 =
        fleetSchedule m n T h₂ i j - fleetSchedule m n T h₂ i 0 := by
    intro i ⟨j, hj⟩
    induction j with
    | zero => simp [show (⟨0, hj⟩ : Fin (n + 1)) = 0 from rfl]
    | succ j ih =>
      have hstep := hdur i ⟨j, by omega⟩
      have hih := ih (by omega)
      change fleetSchedule m n T h₁ i ⟨j + 1, hj⟩ -
          fleetSchedule m n T h₁ i ⟨j, by omega⟩ =
          fleetSchedule m n T h₂ i ⟨j + 1, hj⟩ -
          fleetSchedule m n T h₂ i ⟨j, by omega⟩ at hstep
      linarith
  have hzero_eq : ∀ j : Fin (n + 1), fleetSchedule m n T h₁ ⟨0, hm⟩ j =
      fleetSchedule m n T h₂ ⟨0, hm⟩ j := fun j ↦ by
    have h0 := htrain ⟨0, hm⟩ j
    simpa [fleetSchedule_zero_zero m n T _ hm] using h0
  ext k
  by_cases hk : k.val < n - 1
  · have he := hzero_eq ⟨k.val + 1, by omega⟩
    rw [fleetSchedule_zero_interior m n T h₁ hm (by dsimp; omega) (by dsimp; omega),
      fleetSchedule_zero_interior m n T h₂ hm (by dsimp; omega) (by dsimp; omega)] at he
    simpa using he
  · have hi_lt : k.val - (n - 1) + 1 < m := by omega
    have hc_all : ∀ (p : ℕ) (hp : p < m),
        fleetSchedule m n T h₁ ⟨p, hp⟩ 0 = fleetSchedule m n T h₂ ⟨p, hp⟩ 0 ∧
        ∀ j : Fin (n + 1), fleetSchedule m n T h₁ ⟨p, hp⟩ j =
          fleetSchedule m n T h₂ ⟨p, hp⟩ j := by
      intro p
      induction p with
      | zero => exact fun _ ↦ ⟨hzero_eq 0, fun j ↦ hzero_eq j⟩
      | succ p ihp =>
        intro hp
        have h0eq : fleetSchedule m n T h₁ ⟨p + 1, hp⟩ 0 =
            fleetSchedule m n T h₂ ⟨p + 1, hp⟩ 0 := by
          rw [show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl,
            fleetSchedule_succ_of_lt m n T h₁ hp (by omega),
            fleetSchedule_succ_of_lt m n T h₂ hp (by omega)]
          exact (ihp (by omega)).2 ⟨2, by omega⟩
        refine ⟨h0eq, fun j ↦ ?_⟩
        have htr := htrain ⟨p + 1, hp⟩ j
        linarith
    have hpen := (hc_all (k.val - (n - 1) + 1) hi_lt).2 ⟨n - 1, by omega⟩
    rw [fleetSchedule_succ_penult m n T h₁ hi_lt (by omega),
      fleetSchedule_succ_penult m n T h₂ hi_lt (by omega)] at hpen
    convert hpen using 1 <;> (congr 1; ext; simp; omega)

/-- Open feasible parameter set
`{h : Fin (n + m - 2) → ℝ | IsFeasibleTrainSchedule (fleetSchedule m n T h)}`. -/
@[expose] def feasibleParamSet (m n : ℕ) (T : ℝ) : Set (Fin (n + m - 2) → ℝ) :=
  {h | IsFeasibleTrainSchedule (fleetSchedule m n T h)}

/-- Unfolding lemma for `feasibleParamSet`. -/
theorem mem_feasibleParamSet {m n : ℕ} {T : ℝ} {h : Fin (n + m - 2) → ℝ} :
    h ∈ feasibleParamSet m n T ↔ IsFeasibleTrainSchedule (fleetSchedule m n T h) := by exact Iff.rfl

/-- `feasibleParamSet m n T` is a convex subset of `Fin (n + m - 2) → ℝ`. -/
theorem convex_feasibleParamSet (m n : ℕ) (T : ℝ) :
    Convex ℝ (feasibleParamSet m n T) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab i j₁ j₂ hj
  have hlin (j : Fin (n + 1)) :
      fleetSchedule m n T (a • h₁ + b • h₂) i j =
        a * fleetSchedule m n T h₁ i j + b * fleetSchedule m n T h₂ i j := by
    rw [fleetSchedule_eq_coord m n T (a • h₁ + b • h₂),
      fleetSchedule_eq_coord m n T h₁, fleetSchedule_eq_coord m n T h₂]
    cases (fleetScheduleCoord m n i j).1 with
    | none => simp only [zero_add]; rw [← add_mul, hab, one_mul]
    | some k =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (a + b) * (((fleetScheduleCoord m n i j).2 : ℝ) * T) =
          1 * (((fleetScheduleCoord m n i j).2 : ℝ) * T) := by rw [hab]
      linarith
  rw [hlin j₁, hlin j₂]
  have h1 := hh₁ i hj
  have h2 := hh₂ i hj
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using h2
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using h1
    · exact add_lt_add (mul_lt_mul_of_pos_left h1 ha_pos) (mul_lt_mul_of_pos_left h2 hb_pos)

private lemma exists_feasibleParam_prefix (m n : ℕ) (hn : 2 ≤ n) (T : ℝ) (hT : 0 < T) :
    ∀ p : ℕ, p ≤ m →
      ∃ h : Fin (n + m - 2) → ℝ,
        ∀ (i : Fin m), i.val < p → StrictMono (fleetSchedule m n T h i) := by
  intro p hp
  induction p with
  | zero => exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ p ih =>
    obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hp)
    rcases p with _ | p
    · let h₀ : Fin (n + m - 2) → ℝ := fun k ↦
        if k.val < n - 1 then ((k.val + 1 : ℕ) : ℝ) * T / (n : ℝ) else 0
      have hm0 : 0 < m := by omega
      refine ⟨h₀, fun i hi ↦ ?_⟩
      have hi0 : i = ⟨0, hm0⟩ := by ext; exact Nat.lt_one_iff.mp hi
      rw [hi0, Fin.strictMono_iff_lt_succ]
      intro ⟨j, hj⟩
      have hj0 := fleetSchedule_zero m n T h₀ hm0 ⟨j, by omega⟩
      have hj1 := fleetSchedule_zero m n T h₀ hm0 ⟨j + 1, by omega⟩
      change fleetSchedule m n T h₀ ⟨0, hm0⟩ ⟨j, by omega⟩ <
        fleetSchedule m n T h₀ ⟨0, hm0⟩ ⟨j + 1, by omega⟩
      rw [hj0, hj1]
      dsimp only
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rcases j with _ | j
      · have h1_ne0 : (1 : ℕ) ≠ 0 := one_ne_zero
        simp only [↓reduceDIte, h1_ne0]
        split_ifs with h1n
        · exact hT
        · simp only [h₀, show 0 < n - 1 by omega, ↓reduceIte]
          positivity
      · have hj1_ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
        have hj2_ne : j + 1 + 1 ≠ 0 := Nat.succ_ne_zero (j + 1)
        have hj1_lt : j + 1 ≠ n := by omega
        simp only [hj1_ne, hj1_lt, hj2_ne, ↓reduceDIte]
        split_ifs with hj2n
        · simp only [h₀, Nat.add_sub_cancel, show j < n - 1 by omega, ↓reduceIte,
            div_lt_iff₀ hn_pos]
          have hlt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
          nlinarith
        · simp only [h₀, Nat.add_sub_cancel, show j < n - 1 by omega,
            show j + 1 < n - 1 by omega, ↓reduceIte, div_lt_div_iff_of_pos_right hn_pos]
          have hlt : ((j + 1 : ℕ) : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) :=
            Nat.cast_lt.mpr (by omega)
          nlinarith
    · have hp_lt : p + 1 < m := by omega
      let idx : Fin (n + m - 2) := ⟨n - 1 + p, by omega⟩
      have h_prev_sm : StrictMono (fleetSchedule m n T h ⟨p, by omega⟩) :=
        hh ⟨p, by omega⟩ (by simp)
      have h_gap : fleetSchedule m n T h ⟨p, by omega⟩ 0 <
          fleetSchedule m n T h ⟨p, by omega⟩ ⟨2, by omega⟩ :=
        h_prev_sm (show (0 : Fin (n + 1)) < ⟨2, by omega⟩ by simp [Fin.lt_def])
      let midVal : ℝ :=
        (fleetSchedule m n T h ⟨p, by omega⟩ 0 +
          fleetSchedule m n T h ⟨p, by omega⟩ ⟨2, by omega⟩) / 2 + T
      let h' : Fin (n + m - 2) → ℝ := Function.update h idx midVal
      have hcoord_lt : ∀ (q : ℕ) (hq : q < m) (j : Fin (n + 1)),
          q ≤ p → fleetSchedule m n T h' ⟨q, hq⟩ j = fleetSchedule m n T h ⟨q, hq⟩ j := by
        intro q hq j hqp
        rw [fleetSchedule_eq_coord m n T h', fleetSchedule_eq_coord m n T h]
        cases hc : (fleetScheduleCoord m n ⟨q, hq⟩ j).1 with
        | none => rfl
        | some k =>
          have hk_lt := fleetScheduleCoord_lt_bound hn q hq j k hc
          have hne : k ≠ idx := by
            intro heq; rw [heq] at hk_lt; simp only [idx] at hk_lt; omega
          simp [h', hne]
      refine ⟨h', fun i hi ↦ ?_⟩
      by_cases hip : i.val < p + 1
      · have heq : fleetSchedule m n T h' i = fleetSchedule m n T h i := by
          ext j; exact hcoord_lt i.val i.isLt j (by omega)
        rw [heq]; exact hh i hip
      · have hi_eq : i = ⟨p + 1, hp_lt⟩ := by ext; simp; omega
        rw [hi_eq, Fin.strictMono_iff_lt_succ]
        intro ⟨j, hj⟩
        have hcase : j + 2 < n ∨ j + 1 = n - 1 ∨ j + 1 = n := by omega
        rcases hcase with hj2 | hpen | hlast
        · change fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j, by omega⟩ <
              fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j + 1, by omega⟩
          rw [fleetSchedule_succ_of_lt m n T h' hp_lt (by omega),
            fleetSchedule_succ_of_lt m n T h' hp_lt (by omega),
            hcoord_lt p (by omega) ⟨j + 2, by omega⟩ le_rfl,
            hcoord_lt p (by omega) ⟨j + 3, by omega⟩ le_rfl]
          exact h_prev_sm (Fin.mk_lt_mk.mpr (by omega))
        · change fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j, by omega⟩ <
              fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j + 1, by omega⟩
          have hj1_eq : (⟨j + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
            ext; simp; omega
          rw [fleetSchedule_succ_of_lt m n T h' hp_lt (by omega), hj1_eq,
            fleetSchedule_succ_penult m n T h' hp_lt (by omega),
            hcoord_lt p (by omega) ⟨j + 2, by omega⟩ le_rfl]
          have hj2_eq : (⟨j + 2, by omega⟩ : Fin (n + 1)) = Fin.last n := by
            ext; simp; omega
          have h_eval : h' ⟨n - 1 + p, by omega⟩ = midVal := by
            change Function.update h idx midVal idx = midVal
            exact Function.update_self idx midVal h
          rw [hj2_eq, h_eval, show fleetSchedule m n T h ⟨p, by omega⟩ (Fin.last n) =
              fleetSchedule m n T h ⟨p, by omega⟩ 0 + T from by
            linarith [fleetSchedule_journeyDuration m n T h (by omega) ⟨p, by omega⟩]]
          simp only [midVal]
          linarith
        · change fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j, by omega⟩ <
              fleetSchedule m n T h' ⟨p + 1, hp_lt⟩ ⟨j + 1, by omega⟩
          have hj_pen : (⟨j, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
            ext; simp; omega
          have hj1_last : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
            ext; simp; omega
          have h_eval : h' ⟨n - 1 + p, by omega⟩ = midVal := by
            change Function.update h idx midVal idx = midVal
            exact Function.update_self idx midVal h
          rw [hj_pen, fleetSchedule_succ_penult m n T h' hp_lt (by omega),
            hj1_last, fleetSchedule_succ_last m n T h' hp_lt (by omega), h_eval]
          rw [show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl,
            fleetSchedule_succ_of_lt m n T h' hp_lt (by omega),
            hcoord_lt p (by omega) ⟨2, by omega⟩ le_rfl]
          simp only [midVal]
          linarith

/-- For every `m`, `n ≥ 2`, and `T > 0`, `feasibleParamSet m n T` is nonempty. -/
theorem nonempty_feasibleParamSet {m n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    (feasibleParamSet m n T).Nonempty := by
  obtain ⟨h, hh⟩ := exists_feasibleParam_prefix m n hn T hT m le_rfl
  exact ⟨h, fun i ↦ hh i i.isLt⟩

/-- `feasibleParamSet m n T` is open in `Fin (n + m - 2) → ℝ`. -/
theorem isOpen_feasibleParamSet (m n : ℕ) (T : ℝ) :
    IsOpen (feasibleParamSet m n T) := by
  have heq : feasibleParamSet m n T =
      ⋂ (p : Fin m × Fin n),
        {h : Fin (n + m - 2) → ℝ |
          fleetSchedule m n T h p.1 p.2.castSucc < fleetSchedule m n T h p.1 p.2.succ} := by
    ext h
    simp only [feasibleParamSet, Set.mem_ofPred_eq, IsFeasibleTrainSchedule, Set.mem_iInter,
      Prod.forall, Fin.strictMono_iff_lt_succ]
  rw [heq]
  refine isOpen_iInter_of_finite fun ⟨i, j⟩ ↦ ?_
  have hcont (r : Fin (n + 1)) : Continuous (fun h : Fin (n + m - 2) → ℝ ↦
      fleetSchedule m n T h i r) := by
    have hfun : (fun h : Fin (n + m - 2) → ℝ ↦ fleetSchedule m n T h i r) =
        fun h ↦ (match (fleetScheduleCoord m n i r).1 with | none => 0 | some k => h k) +
          ((fleetScheduleCoord m n i r).2 : ℝ) * T := by
      ext h; exact fleetSchedule_eq_coord m n T h i r
    rw [hfun]
    cases (fleetScheduleCoord m n i r).1 with
    | none => fun_prop
    | some k => fun_prop
  exact isOpen_lt (hcont j.castSucc) (hcont j.succ)

end ParametricFleetSchedule

end Papers.arxiv_2104_00135
