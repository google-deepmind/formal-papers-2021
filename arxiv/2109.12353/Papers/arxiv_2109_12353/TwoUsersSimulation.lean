module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Rajarshi Bhattacharjee,
   Abhishek Sinha, "Optimizing Age-of-Information in Adversarial Environments with Channel State
   Information", arXiv:2109.12353 (v2), https://arxiv.org/abs/2109.12353. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12353.TwoUsers
import Mathlib.Tactic

/-!
# Section IV-A: Tightness Construction and Concrete Execution Witness for $N = 2$ Users

This module formalizes Section IV-A (*Simulation Results: $N = 2$ users case*) and provides a
multi-interval non-vacuity witness for **Proposition 1** of arXiv:2109.12353v2:

- **Single-window Section IV-A tightness** (`simTwoUserChannel`, `simTwoUserSchedule`,
  `simTwoUserInitAgeMA`, `simTwoUserInitAgeOPT`, `simTwoUser_intervalCostReal_MA`,
  `simTwoUser_intervalCostReal_OPT`, `simTwoUser_cost_ratio_bounds`): Evaluation of the steady-state
  half-period `intervalCostReal` on `simTwoUserChannel (k + 1)`.
- **Full-horizon periodic Section IV-A tightness** (`simTwoUserPeriodicEnv`,
  `simTwoUserPeriodicMA`, `simTwoUserPeriodicMA_isMACSIT`, `simTwoUserPeriodicAlt`,
  `simTwoUserPeriodicMA_totalAoI`, `simTwoUserPeriodicAlt_totalAoI`,
  `simTwoUserPeriodic_cost_ratio_bounds`): Full horizon $T = R \cdot (2m)$ ($m \ge 2$, $R \ge 1$)
  verification starting from `initAge = 0`, showing `simTwoUserPeriodicMA` is a genuine
  `MA-CSIT` schedule and the total AoI ratio against the alternating schedule approaches $2$ within
  $2 / R + 4 / m$ as $m, R \to \infty$.
- **Concrete two-interval witness** (`twoUser_nonvacuity_witness`): Explicit $M = 2$
  non-overlapping consecutive `TwoUserIntervalExecution` witness with `length = 2` on both
  intervals and positive residue length `exec.l 1 = 2`.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Section IV-A: Half-Period Steady-State Construction for $N = 2$ Users -/

/-- The 2-user adversarial channel state sequence of Section IV-A (p. 5, lines 469–472) on a
period of even length $\Delta = 2 m$ ($m \ge 2$), indexed by relative slot $t \in \{1, \dots, 2m\}$:
- Slot $1$: User $0$ is $\textsf{Good}$, User $1$ is $\textsf{Bad}$.
- Slots $2, \dots, m - 1$: both channels are $\textsf{Bad}$.
- Slot $m = \frac{\Delta}{2}$: both channels are $\textsf{Good}$.
- Slot $m + 1 = \frac{\Delta}{2} + 1$: User $1$ is $\textsf{Good}$, User $0$ is $\textsf{Bad}$.
- Slots $m + 2, \dots, 2m - 1$: both channels are $\textsf{Bad}$.
- Slot $2m = \Delta$: both channels are $\textsf{Good}$. -/
def simTwoUserChannel (m : ℕ) : ChannelEnv 2 :=
  fun t u =>
    if t = 1 then
      if u = 0 then ChannelState.good else ChannelState.bad
    else if t = m then
      ChannelState.good
    else if t = m + 1 then
      if u = 1 then ChannelState.good else ChannelState.bad
    else if t = 2 * m then
      ChannelState.good
    else
      ChannelState.bad

/-- Schedule serving User $0$ at slot $1$ on the first half-period window $\{1, \dots, k\}$ of
`simTwoUserChannel (k + 1)`. -/
def simTwoUserSchedule : Schedule 2 :=
  fun t => if t = 1 then some 0 else none

/-- Steady-state pre-window age vector at the start of the half-period window $\{1, \dots, k\}$
under `MA-CSIT` (`simTwoUserChannel (k + 1)`): User $0$ was served at slot $2m$ (age $1$) while
User $1$ was not served for $k + 1 = m$ slots (age $k + 1$). -/
def simTwoUserInitAgeMA (k : ℕ) : Fin 2 → ℕ :=
  fun u => if u = 0 then 1 else k + 1

/-- Steady-state pre-window age vector at the start of the half-period window $\{1, \dots, k\}$
under `OPT` (`simTwoUserChannel (k + 1)`): `OPT` served User $1$ at the dual-good boundary slot
$2m$ (age $1$) while User $0$ is about to be served at slot $1$ (age $k + 1$). -/
def simTwoUserInitAgeOPT (k : ℕ) : Fin 2 → ℕ :=
  fun u => if u = 0 then k + 1 else 1

/-- Steady-state half-period `MA-CSIT` AoI cost $2 k (k + 1)$ on the window $\{1, \dots, k\}$
of `simTwoUserChannel (k + 1)` (Section IV-A, line 472 & Fig. 5). -/
def simTwoUserHalfPeriodCostMA (k : ℕ) : ℝ :=
  2 * (k : ℝ) * ((k : ℝ) + 1)

/-- Steady-state half-period `OPT` AoI cost $k (k + 2)$ on the window $\{1, \dots, k\}$ of
`simTwoUserChannel (k + 1)`. -/
def simTwoUserHalfPeriodCostOPT (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 2)

/-- On the half-period window $\{1, \dots, k\}$ of `simTwoUserChannel (k + 1)`, User $0$ is
served at slot $1$ and both channels are $\textsf{Bad}$ at slots $2, \dots, k$, so for any initial
age vector `initAge` the trajectory `intervalCostReal` on `simTwoUserChannel (k + 1)` under
`simTwoUserSchedule` equals $k \cdot \mathrm{initAge}(1) + k (k + 1)$. -/
theorem simTwoUser_intervalCostReal_eq (k : ℕ) (initAge : Fin 2 → ℕ) :
    intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge 1 k =
      (k : ℝ) * (initAge 1 : ℝ) + (k : ℝ) * ((k : ℝ) + 1) := by
  have hAge0 : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge t 0 = t := by
    intro t ht1 htk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
    have hServed1 : IsServed (simTwoUserChannel (k + 1)) simTwoUserSchedule 1 0 := by
      rw [isServed_iff]
      simp [simTwoUserSchedule, simTwoUserChannel]
    have hlin : age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge (1 + d) 0 =
        age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge 1 0 + d := by
      apply age_add_of_bad_range simTwoUserSchedule initAge 1 d 0
      intro s hs1 hs2
      have hs0 : s ≠ 0 := by omega
      have h2 : 1 + s ≠ k + 1 := by omega
      have h3 : 1 + s ≠ k + 1 + 1 := by omega
      have h4 : 1 + s ≠ 2 * (k + 1) := by omega
      simp [simTwoUserChannel, hs0, h2, h3, h4]
    rw [hlin, age_eq_one_of_isServed initAge le_rfl hServed1]
  have hAge1 : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge t 1 = initAge 1 + t := by
    intro t ht1 htk
    have hlin : age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge (0 + t) 1 =
        age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge 0 1 + t := by
      apply age_add_of_bad_range simTwoUserSchedule initAge 0 t 1
      intro s hs1 hs2
      simp only [zero_add]
      by_cases hsEq1 : s = 1
      · subst hsEq1
        simp [simTwoUserChannel]
      · have h2 : s ≠ k + 1 := by omega
        have h3 : s ≠ k + 1 + 1 := by omega
        have h4 : s ≠ 2 * (k + 1) := by omega
        simp [simTwoUserChannel, hsEq1, h2, h3, h4]
    simpa [age_zero] using hlin
  rw [intervalCostReal_def, intervalCost_def]
  push_cast
  have hsum :
      ∑ t ∈ Finset.Icc 1 k,
          ∑ u : Fin 2,
            (age (simTwoUserChannel (k + 1)) simTwoUserSchedule initAge (1 + t - 1) u : ℝ) =
        ∑ t ∈ Finset.Icc 1 k, ((initAge 1 : ℝ) + 2 * (t : ℝ)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    simp only [Nat.add_sub_cancel_left, Fin.sum_univ_two]
    rw [hAge0 t ht.1 ht.2, hAge1 t ht.1 ht.2]
    push_cast
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← Finset.mul_sum, sum_Icc_one_real]
  ring

/-- Trajectory evaluation of `intervalCostReal` on `simTwoUserChannel (k + 1)` under `MA-CSIT`
steady-state initial ages `simTwoUserInitAgeMA k`: the actual `intervalCostReal` equals
`simTwoUserHalfPeriodCostMA k` ($= 2 k (k + 1)$). -/
theorem simTwoUser_intervalCostReal_MA (k : ℕ) :
    intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
        (simTwoUserInitAgeMA k) 1 k =
      simTwoUserHalfPeriodCostMA k := by
  rw [simTwoUser_intervalCostReal_eq, simTwoUserHalfPeriodCostMA]
  have h1 : (simTwoUserInitAgeMA k 1 : ℝ) = (k : ℝ) + 1 := by
    simp [simTwoUserInitAgeMA]
  rw [h1]
  ring

/-- Trajectory evaluation of `intervalCostReal` on `simTwoUserChannel (k + 1)` under `OPT`
steady-state initial ages `simTwoUserInitAgeOPT k`: the actual `intervalCostReal` equals
`simTwoUserHalfPeriodCostOPT k` ($= k (k + 2)$). -/
theorem simTwoUser_intervalCostReal_OPT (k : ℕ) :
    intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
        (simTwoUserInitAgeOPT k) 1 k =
      simTwoUserHalfPeriodCostOPT k := by
  rw [simTwoUser_intervalCostReal_eq, simTwoUserHalfPeriodCostOPT]
  have h1 : (simTwoUserInitAgeOPT k 1 : ℝ) = 1 := by
    simp [simTwoUserInitAgeOPT]
  rw [h1]
  ring

/-- For every $k \ge 1$ (where $\Delta = 2(k + 1)$), the trajectory AoI cost ratio on
`simTwoUserChannel (k + 1)` between `MA-CSIT` and `OPT` is bounded above by $2$ and differs from
the competitive ratio bound $2$ by $\frac{2}{k + 2} \le \frac{2}{k}$, converging to $2$ as
$\Delta \to \infty$ (Section IV-A, p. 5, line 472 & Fig. 5). -/
theorem simTwoUser_cost_ratio_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
          (simTwoUserInitAgeOPT k) 1 k ∧
      intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
          (simTwoUserInitAgeMA k) 1 k /
        intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
          (simTwoUserInitAgeOPT k) 1 k ≤ 2 ∧
      2 - intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
            (simTwoUserInitAgeMA k) 1 k /
          intervalCostReal (simTwoUserChannel (k + 1)) simTwoUserSchedule
            (simTwoUserInitAgeOPT k) 1 k ≤ 2 / (k : ℝ) := by
  rw [simTwoUser_intervalCostReal_MA, simTwoUser_intervalCostReal_OPT]
  unfold simTwoUserHalfPeriodCostMA simTwoUserHalfPeriodCostOPT
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  have hoptPos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 2) := by positivity
  refine ⟨hoptPos, ?_, ?_⟩
  · rw [div_le_iff₀ hoptPos]
    nlinarith
  · rw [sub_le_iff_le_add]
    rw [div_add_div _ _ (ne_of_gt hkPos) (ne_of_gt hoptPos)]
    rw [le_div_iff₀ (mul_pos hkPos hoptPos)]
    nlinarith

/-! ## Section IV-A: Full-Horizon Periodic Construction ($m \ge 2$, $R \ge 1$) -/

/-- Full-horizon periodic extension of `simTwoUserChannel m` of period $\Delta = 2 m$
($m \ge 2$): for $t \ge 1$, the channel state at slot $t$ is `simTwoUserChannel m r`, where
$r = (t - 1) \bmod (2m) + 1 \in \{1, \dots, 2m\}$. -/
def simTwoUserPeriodicEnv (m : ℕ) : ChannelEnv 2 :=
  fun t u =>
    if t = 0 then ChannelState.bad
    else simTwoUserChannel m ((t - 1) % (2 * m) + 1) u

/-- `MA-CSIT` scheduling policy on `simTwoUserPeriodicEnv m` starting from `initAge = 0`:
at the unique first-period tie $t = m$ (where both users have age $m - 1$ and both channels are
$\textsf{Good}$), it breaks the tie in favor of User $0$; at every other slot $t \ge 1$ with
relative phase $r = (t - 1) \bmod (2m) + 1$, it serves User $0$ when $r \in \{1, 2m\}$, User $1$
when $r \in \{m, m + 1\}$, and idles otherwise. -/
def simTwoUserPeriodicMA (m : ℕ) : Schedule 2 :=
  fun t =>
    if t = 0 then none
    else if t = m then some 0
    else
      let r := (t - 1) % (2 * m) + 1
      if r = 1 ∨ r = 2 * m then some 0
      else if r = m ∨ r = m + 1 then some 1
      else none

/-- Alternating comparison schedule on `simTwoUserPeriodicEnv m` (serving User $0$ at
$r \in \{1, m\}$ and User $1$ at $r \in \{m + 1, 2m\}$ in every period). -/
def simTwoUserPeriodicAlt (m : ℕ) : Schedule 2 :=
  fun t =>
    if t = 0 then none
    else
      let r := (t - 1) % (2 * m) + 1
      if r = 1 ∨ r = m then some 0
      else if r = m + 1 ∨ r = 2 * m then some 1
      else none

private lemma mod_period_slot {m k r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) :
    (2 * m * k + r - 1) % (2 * m) + 1 = r := by
  have heq : 2 * m * k + r - 1 = (r - 1) + (2 * m) * k := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma simTwoUserPeriodicEnv_slot {m k r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2 * m) (u : Fin 2) :
    simTwoUserPeriodicEnv m (2 * m * k + r) u = simTwoUserChannel m r u := by
  have hne0 : 2 * m * k + r ≠ 0 := by omega
  rw [simTwoUserPeriodicEnv, ite_eq_right_iff.mpr (fun h => absurd h hne0),
    mod_period_slot hr1 hr2]

private lemma simTwoUserChannel_m1 {m : ℕ} (hm : 2 ≤ m) (u : Fin 2) :
    simTwoUserChannel m (m + 1) u = if u = 1 then ChannelState.good else ChannelState.bad := by
  have hm0 : m ≠ 0 := by omega
  simp [simTwoUserChannel, hm0]

private lemma simTwoUserPeriodicEnv_bad_firstHalf {m k r : ℕ} (hm : 2 ≤ m) (hr1 : 2 ≤ r)
    (hr2 : r ≤ m - 1) (u : Fin 2) :
    simTwoUserPeriodicEnv m (2 * m * k + r) u = ChannelState.bad := by
  rw [simTwoUserPeriodicEnv_slot (by omega) (by omega) u]
  have h1 : r ≠ 1 := by omega
  have h2 : r ≠ m := by omega
  have h3 : r ≠ m + 1 := by omega
  have h4 : r ≠ 2 * m := by omega
  simp [simTwoUserChannel, h1, h2, h3, h4]

private lemma simTwoUserPeriodicEnv_bad_secondHalf {m k r : ℕ} (hm : 2 ≤ m) (hr1 : m + 2 ≤ r)
    (hr2 : r ≤ 2 * m - 1) (u : Fin 2) :
    simTwoUserPeriodicEnv m (2 * m * k + r) u = ChannelState.bad := by
  rw [simTwoUserPeriodicEnv_slot (by omega) (by omega) u]
  have h1 : r ≠ 1 := by omega
  have h2 : r ≠ m := by omega
  have h3 : r ≠ m + 1 := by omega
  have h4 : r ≠ 2 * m := by omega
  simp [simTwoUserChannel, h1, h2, h3, h4]

private lemma simTwoUserPeriodicMA_slot {m k r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2 * m) (hnotm : 2 * m * k + r ≠ m) :
    simTwoUserPeriodicMA m (2 * m * k + r) =
      if r = 1 ∨ r = 2 * m then some 0
      else if r = m ∨ r = m + 1 then some 1
      else none := by
  have hne0 : 2 * m * k + r ≠ 0 := by omega
  rw [simTwoUserPeriodicMA, ite_eq_right_iff.mpr (fun h => absurd h hne0),
    ite_eq_right_iff.mpr (fun h => absurd h hnotm), mod_period_slot hr1 hr2]

private lemma simTwoUserPeriodicAlt_slot {m k r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2 * m) :
    simTwoUserPeriodicAlt m (2 * m * k + r) =
      if r = 1 ∨ r = m then some 0
      else if r = m + 1 ∨ r = 2 * m then some 1
      else none := by
  have hne0 : 2 * m * k + r ≠ 0 := by omega
  rw [simTwoUserPeriodicAlt, ite_eq_right_iff.mpr (fun h => absurd h hne0),
    mod_period_slot hr1 hr2]

private lemma simTwoUserPeriodicMA_slots_zero {m : ℕ} (hm : 2 ≤ m) :
    simTwoUserPeriodicMA m (2 * m * 0 + 1) = some 0 ∧
    simTwoUserPeriodicMA m (2 * m * 0 + m) = some 0 ∧
    simTwoUserPeriodicMA m (2 * m * 0 + (m + 1)) = some 1 ∧
    simTwoUserPeriodicMA m (2 * m * 0 + 2 * m) = some 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simTwoUserPeriodicMA_slot le_rfl (by omega) (by omega)]
    simp
  · have hm0 : m ≠ 0 := by omega
    simp [simTwoUserPeriodicMA, hm0]
  · rw [simTwoUserPeriodicMA_slot (by omega) (by omega) (by omega)]
    split_ifs <;> first | rfl | omega
  · rw [simTwoUserPeriodicMA_slot (by omega) le_rfl (by omega)]
    simp

private lemma simTwoUserPeriodicMA_slots_succ {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    simTwoUserPeriodicMA m (2 * m * k + 1) = some 0 ∧
    simTwoUserPeriodicMA m (2 * m * k + m) = some 1 ∧
    simTwoUserPeriodicMA m (2 * m * k + (m + 1)) = some 1 ∧
    simTwoUserPeriodicMA m (2 * m * k + 2 * m) = some 0 := by
  have hnotm : ∀ r : ℕ, 1 ≤ r → 2 * m * k + r ≠ m := fun r hr1 => by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simTwoUserPeriodicMA_slot le_rfl (by omega) (hnotm 1 le_rfl)]
    simp
  · rw [simTwoUserPeriodicMA_slot (by omega) (by omega) (hnotm m (by omega))]
    split_ifs <;> first | rfl | omega
  · rw [simTwoUserPeriodicMA_slot (by omega) (by omega) (hnotm (m + 1) (by omega))]
    split_ifs <;> first | rfl | omega
  · rw [simTwoUserPeriodicMA_slot (by omega) le_rfl (hnotm (2 * m) (by omega))]
    simp

private lemma simTwoUserPeriodicAlt_slots {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    simTwoUserPeriodicAlt m (2 * m * k + 1) = some 0 ∧
    simTwoUserPeriodicAlt m (2 * m * k + m) = some 0 ∧
    simTwoUserPeriodicAlt m (2 * m * k + (m + 1)) = some 1 ∧
    simTwoUserPeriodicAlt m (2 * m * k + 2 * m) = some 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simTwoUserPeriodicAlt_slot le_rfl (by omega)]
    simp
  · rw [simTwoUserPeriodicAlt_slot (by omega) (by omega)]
    simp
  · rw [simTwoUserPeriodicAlt_slot (by omega) (by omega)]
    split_ifs <;> first | rfl | omega
  · rw [simTwoUserPeriodicAlt_slot (by omega) le_rfl]
    split_ifs <;> first | rfl | omega

private lemma periodic_block_ages {m k : ℕ} (hm : 2 ≤ m) (π : Schedule 2) (um u2m : Fin 2)
    (hπ1 : π (2 * m * k + 1) = some 0) (hπm : π (2 * m * k + m) = some um)
    (hπm1 : π (2 * m * k + (m + 1)) = some 1)
    (hπ2m : π (2 * m * k + 2 * m) = some u2m) :
    (∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 0 = r ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 1 =
        age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 + r) ∧
    (age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + m) 0 =
        (if um = 0 then 1 else m) ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + m) 1 =
        (if um = 0 then age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 + m
          else 1)) ∧
    (∀ r : ℕ, m + 1 ≤ r → r ≤ 2 * m - 1 →
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 0 =
        (if um = 0 then 1 else m) + (r - m) ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 1 = r - m) ∧
    (age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * (k + 1)) 0 =
        (if u2m = 0 then 1 else (if um = 0 then 1 else m) + m) ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * (k + 1)) 1 =
        (if u2m = 0 then m else 1)) := by
  let a1 := age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1
  have hS1 : IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + 1) 0 := by
    rw [isServed_iff]
    refine ⟨hπ1, ?_⟩
    rw [simTwoUserPeriodicEnv_slot le_rfl (by omega)]
    simp [simTwoUserChannel]
  have h10 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + 1) 0 = 1 :=
    age_eq_one_of_isServed (fun _ => 0) (by omega) hS1
  have h11 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + 1) 1 = a1 + 1 := by
    have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + 1) 1 := fun h =>
      absurd (isServed_unique hS1 h) (by decide)
    exact age_succ_of_not_isServed (fun _ => 0) hnot
  have hFirst : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 0 = r ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 1 = a1 + r := by
    intro r hr1 hr2
    have hsplit : 2 * m * k + r = (2 * m * k + 1) + (r - 1) := by omega
    have ha0 := age_add_of_bad_range π (fun _ => 0) (2 * m * k + 1) (r - 1) 0
      fun s hs1 hs2 => by
        rw [Nat.add_assoc]
        exact simTwoUserPeriodicEnv_bad_firstHalf hm (by omega) (by omega) 0
    have ha1 := age_add_of_bad_range π (fun _ => 0) (2 * m * k + 1) (r - 1) 1
      fun s hs1 hs2 => by
        rw [Nat.add_assoc]
        exact simTwoUserPeriodicEnv_bad_firstHalf hm (by omega) (by omega) 1
    rw [← hsplit, h10] at ha0
    rw [← hsplit, h11] at ha1
    exact ⟨by omega, by omega⟩
  have hSm : IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + m) um := by
    rw [isServed_iff]
    refine ⟨hπm, ?_⟩
    rw [simTwoUserPeriodicEnv_slot (by omega) (by omega)]
    have hm1 : m ≠ 1 := by omega
    simp [simTwoUserChannel, hm1]
  have hmPred := hFirst (m - 1) (by omega) le_rfl
  have hmSlot : 2 * m * k + m = (2 * m * k + (m - 1)) + 1 := by omega
  have hm0 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + m) 0 =
      if um = 0 then 1 else m := by
    fin_cases um
    · exact age_eq_one_of_isServed (fun _ => 0) (by omega) hSm
    · have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + m) 0 := fun h =>
        absurd (isServed_unique hSm h) (by decide)
      rw [hmSlot, age_succ_of_not_isServed (fun _ => 0) (by rwa [← hmSlot]), hmPred.1]
      simp; omega
  have hm1 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + m) 1 =
      if um = 0 then a1 + m else 1 := by
    fin_cases um
    · have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + m) 1 := fun h =>
        absurd (isServed_unique hSm h) (by decide)
      rw [hmSlot, age_succ_of_not_isServed (fun _ => 0) (by rwa [← hmSlot]), hmPred.2]
      simp; omega
    · exact age_eq_one_of_isServed (fun _ => 0) (by omega) hSm
  have hSm1 : IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + (m + 1)) 1 := by
    rw [isServed_iff]
    refine ⟨hπm1, ?_⟩
    rw [simTwoUserPeriodicEnv_slot (by omega) (by omega), simTwoUserChannel_m1 hm]
    rfl
  have hm10 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + (m + 1)) 0 =
      (if um = 0 then 1 else m) + 1 := by
    have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + (m + 1)) 0 := fun h =>
      absurd (isServed_unique hSm1 h) (by decide)
    have hs : 2 * m * k + (m + 1) = (2 * m * k + m) + 1 := by omega
    rw [hs, age_succ_of_not_isServed (fun _ => 0) (by rwa [← hs]), hm0]
  have hm11 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + (m + 1)) 1 = 1 :=
    age_eq_one_of_isServed (fun _ => 0) (by omega) hSm1
  have hSecond : ∀ r : ℕ, m + 1 ≤ r → r ≤ 2 * m - 1 →
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 0 =
        (if um = 0 then 1 else m) + (r - m) ∧
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) 1 = r - m := by
    intro r hr1 hr2
    have hsplit : 2 * m * k + r = (2 * m * k + (m + 1)) + (r - (m + 1)) := by omega
    have ha0 := age_add_of_bad_range π (fun _ => 0) (2 * m * k + (m + 1)) (r - (m + 1)) 0
      fun s hs1 hs2 => by
        rw [Nat.add_assoc]
        exact simTwoUserPeriodicEnv_bad_secondHalf hm (by omega) (by omega) 0
    have ha1 := age_add_of_bad_range π (fun _ => 0) (2 * m * k + (m + 1)) (r - (m + 1)) 1
      fun s hs1 hs2 => by
        rw [Nat.add_assoc]
        exact simTwoUserPeriodicEnv_bad_secondHalf hm (by omega) (by omega) 1
    rw [← hsplit, hm10] at ha0
    rw [← hsplit, hm11] at ha1
    exact ⟨by omega, by omega⟩
  have hS2m : IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + 2 * m) u2m := by
    rw [isServed_iff]
    refine ⟨hπ2m, ?_⟩
    rw [simTwoUserPeriodicEnv_slot (by omega) le_rfl]
    have ha : 2 * m ≠ 1 := by omega
    have hb : 2 * m ≠ m := by omega
    have hc : 2 * m ≠ m + 1 := by omega
    simp [simTwoUserChannel, ha, hb, hc]
  have h2mPred := hSecond (2 * m - 1) (by omega) le_rfl
  have hmul : 2 * m * (k + 1) = 2 * m * k + 2 * m := by ring
  have h2mSlot : 2 * m * k + 2 * m = (2 * m * k + (2 * m - 1)) + 1 := by omega
  have h2m0 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * (k + 1)) 0 =
      if u2m = 0 then 1 else (if um = 0 then 1 else m) + m := by
    rw [hmul]
    fin_cases u2m
    · exact age_eq_one_of_isServed (fun _ => 0) (by omega) hS2m
    · have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + 2 * m) 0 := fun h =>
        absurd (isServed_unique hS2m h) (by decide)
      rw [h2mSlot, age_succ_of_not_isServed (fun _ => 0) (by rwa [← h2mSlot]), h2mPred.1]
      have hsub : 2 * m - 1 - m = m - 1 := by omega
      simp [hsub]; omega
  have h2m1 : age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * (k + 1)) 1 =
      if u2m = 0 then m else 1 := by
    rw [hmul]
    fin_cases u2m
    · have hnot : ¬ IsServed (simTwoUserPeriodicEnv m) π (2 * m * k + 2 * m) 1 := fun h =>
        absurd (isServed_unique hS2m h) (by decide)
      rw [h2mSlot, age_succ_of_not_isServed (fun _ => 0) (by rwa [← h2mSlot]), h2mPred.2]
      simp; omega
    · exact age_eq_one_of_isServed (fun _ => 0) (by omega) hS2m
  exact ⟨hFirst, ⟨hm0, hm1⟩, hSecond, ⟨h2m0, h2m1⟩⟩

private lemma sum_Icc_four_parts {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 1 (2 * m), f r =
      (∑ r ∈ Finset.Icc 1 (m - 1), f r) + f m +
        (∑ s ∈ Finset.Icc 1 (m - 1), f (m + s)) + f (2 * m) := by
  have hs1 := sum_Icc_split f (a := 1) (b := m) (c := 2 * m) (by omega) (by omega)
  have hs2 := sum_Icc_split f (a := 1) (b := m - 1) (c := m) (by omega) (by omega)
  have hs3 := sum_Icc_split f (a := m + 1) (b := 2 * m - 1) (c := 2 * m) (by omega) (by omega)
  have hm1 : (m - 1) + 1 = m := by omega
  have h2m1 : (2 * m - 1) + 1 = 2 * m := by omega
  rw [hm1, Finset.Icc_self, Finset.sum_singleton] at hs2
  rw [h2m1, Finset.Icc_self, Finset.sum_singleton] at hs3
  have hshift : ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1), f r =
      ∑ s ∈ Finset.Icc 1 (m - 1), f (m + s) := by
    refine Finset.sum_bij (fun r _ => r - m) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ hEq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨m + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hidx : m + (r - m) = r := by omega
      rw [hidx]
  rw [hs1, hs2, hs3, hshift]
  ring

private lemma periodic_block_sum {m k : ℕ} (hm : 2 ≤ m) (π : Schedule 2) (um u2m : Fin 2)
    (hπ1 : π (2 * m * k + 1) = some 0) (hπm : π (2 * m * k + m) = some um)
    (hπm1 : π (2 * m * k + (m + 1)) = some 1)
    (hπ2m : π (2 * m * k + 2 * m) = some u2m) :
    ((∑ t ∈ Finset.Icc (2 * m * k + 1) (2 * m * (k + 1)), ∑ u : Fin 2,
        age (simTwoUserPeriodicEnv m) π (fun _ => 0) t u : ℕ) : ℝ) =
      ((m : ℝ) - 1) * (age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 : ℝ) +
        2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) +
        (m : ℝ) * (if um = 0 then (1 : ℝ) else (m : ℝ)) +
        (if um = 0 then (age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 : ℝ) +
          (m : ℝ) else 1) +
        (if u2m = 0 then (1 : ℝ) else (if um = 0 then (1 : ℝ) else (m : ℝ)) + (m : ℝ)) +
        (if u2m = 0 then (m : ℝ) else 1) := by
  have hb := periodic_block_ages hm π um u2m hπ1 hπm hπm1 hπ2m
  have hshift := sum_Icc_shift_eq_interval
    (fun t => ∑ u : Fin 2, age (simTwoUserPeriodicEnv m) π (fun _ => 0) t u)
    (a := 2 * m * k + 1) (len := 2 * m) (by omega) (by omega)
  have htop : (2 * m * k + 1) + 2 * m - 1 = 2 * m * (k + 1) := by ring_nf; omega
  rw [← htop, hshift]
  have hreidx : ∑ r ∈ Finset.Icc 1 (2 * m), ∑ u : Fin 2,
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + 1 + r - 1) u =
      ∑ r ∈ Finset.Icc 1 (2 * m), ∑ u : Fin 2,
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) u := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hidx : 2 * m * k + 1 + r - 1 = 2 * m * k + r := by omega
    rw [hidx]
  rw [hreidx, sum_Icc_four_parts hm]
  have h1 : ∑ r ∈ Finset.Icc 1 (m - 1), ∑ u : Fin 2,
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + r) u =
      ∑ r ∈ Finset.Icc 1 (m - 1),
        (age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 + 2 * r) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    simp only [Fin.sum_univ_two]
    rw [(hb.1 r hr.1 hr.2).1, (hb.1 r hr.1 hr.2).2]
    ring
  have h2 : ∑ u : Fin 2, age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + m) u =
      (if um = 0 then 1 else m) +
        (if um = 0 then age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k) 1 + m
          else 1) := by
    simp only [Fin.sum_univ_two, hb.2.1.1, hb.2.1.2]
  have h3 : ∑ s ∈ Finset.Icc 1 (m - 1), ∑ u : Fin 2,
      age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + (m + s)) u =
      ∑ s ∈ Finset.Icc 1 (m - 1), ((if um = 0 then 1 else m) + 2 * s) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    simp only [Fin.sum_univ_two]
    have hr := hb.2.2.1 (m + s) (by omega) (by omega)
    rw [hr.1, hr.2]
    have hsub : m + s - m = s := by omega
    rw [hsub]
    ring
  have h4 : ∑ u : Fin 2, age (simTwoUserPeriodicEnv m) π (fun _ => 0) (2 * m * k + 2 * m) u =
      (if u2m = 0 then 1 else (if um = 0 then 1 else m) + m) +
        (if u2m = 0 then m else 1) := by
    have hmul : 2 * m * k + 2 * m = 2 * m * (k + 1) := by ring
    simp only [Fin.sum_univ_two, hmul, hb.2.2.2.1, hb.2.2.2.2]
  rw [h1, h2, h3, h4]
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum,
    sum_Icc_one_real, Nat.cast_sub (by omega : 1 ≤ m)]
  fin_cases um <;> fin_cases u2m <;> simp <;> ring

private lemma simTwoUserPeriodicMA_boundary {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) (2 * m * k) 1 = m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero =>
    have hs := simTwoUserPeriodicMA_slots_zero hm
    have h0 := periodic_block_ages (k := 0) hm (simTwoUserPeriodicMA m) 0 0
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simpa using h0.2.2.2.2
  | succ i _ =>
    have hs := simTwoUserPeriodicMA_slots_succ hm (k := 1 + i) (by omega)
    have hk1 := periodic_block_ages (k := 1 + i) hm (simTwoUserPeriodicMA m) 1 0
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    have hassoc : 1 + (i + 1) = 1 + i + 1 := by omega
    rw [hassoc]
    simpa using hk1.2.2.2.2

private lemma simTwoUserPeriodicAlt_boundary {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m) (fun _ => 0) (2 * m * k) 1 = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero =>
    have hs := simTwoUserPeriodicAlt_slots hm 0
    have h0 := periodic_block_ages (k := 0) hm (simTwoUserPeriodicAlt m) 0 1
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simpa using h0.2.2.2.2
  | succ i _ =>
    have hs := simTwoUserPeriodicAlt_slots hm (1 + i)
    have hk1 := periodic_block_ages (k := 1 + i) hm (simTwoUserPeriodicAlt m) 0 1
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    have hassoc : 1 + (i + 1) = 1 + i + 1 := by omega
    rw [hassoc]
    simpa using hk1.2.2.2.2

/-- Verification that `simTwoUserPeriodicMA m` is a genuine `IsMACSITSchedule` on the full-horizon
periodic channel `simTwoUserPeriodicEnv m` starting from `initAge = 0` for all $m \ge 2$. -/
theorem simTwoUserPeriodicMA_isMACSIT {m : ℕ} (hm : 2 ≤ m) :
    IsMACSITSchedule (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) := by
  rw [isMACSITSchedule_iff]
  intro t ht
  set k := (t - 1) / (2 * m)
  set r := (t - 1) % (2 * m) + 1
  have hmod : (t - 1) % (2 * m) < 2 * m := Nat.mod_lt (t - 1) (by omega)
  have hdiv : 2 * m * k + (t - 1) % (2 * m) = t - 1 := Nat.div_add_mod (t - 1) (2 * m)
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 2 * m := by omega
  have htEq : t = 2 * m * k + r := by omega
  rw [htEq]
  refine ⟨?_, ?_⟩
  · intro ⟨uGood, huGood⟩
    rw [simTwoUserPeriodicEnv_slot hr1 hr2] at huGood
    by_cases hr_1 : r = 1
    · refine ⟨0, ?_, ?_, ?_⟩
      · have hnotm : 2 * m * k + 1 ≠ m := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0]; omega
          · intro h; nlinarith
        rw [hr_1, simTwoUserPeriodicMA_slot le_rfl (by omega) hnotm]
        simp
      · rw [hr_1, simTwoUserPeriodicEnv_slot le_rfl (by omega)]
        simp [simTwoUserChannel]
      · intro v hv
        rw [hr_1, simTwoUserPeriodicEnv_slot le_rfl (by omega)] at hv
        rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
        · exact le_rfl
        · simp [simTwoUserChannel] at hv
    · by_cases hr_m : r = m
      · by_cases hk0 : k = 0
        · refine ⟨0, ?_, ?_, ?_⟩
          · have htm : 2 * m * k + r = m := by rw [hk0, hr_m]; ring
            have hm0 : m ≠ 0 := by omega
            rw [htm]
            simp [simTwoUserPeriodicMA, hm0]
          · rw [hr_m, simTwoUserPeriodicEnv_slot (by omega) (by omega)]
            have hm1 : m ≠ 1 := by omega
            simp [simTwoUserChannel, hm1]
          · intro v _
            have hs := simTwoUserPeriodicMA_slots_zero hm
            have h0 := periodic_block_ages (k := 0) hm (simTwoUserPeriodicMA m) 0 0
              hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
            have hpre := h0.1 (m - 1) (by omega) le_rfl
            have hidx : 2 * m * k + r - 1 = 2 * m * 0 + (m - 1) := by rw [hk0, hr_m]; omega
            rw [hidx]
            rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
            · exact le_rfl
            · rw [hpre.1, hpre.2]
              simp
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hb := simTwoUserPeriodicMA_boundary hm hk1
          have hs := simTwoUserPeriodicMA_slots_succ hm hk1
          have hkAges := periodic_block_ages (k := k) hm (simTwoUserPeriodicMA m) 1 0
            hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
          have hpre := hkAges.1 (m - 1) (by omega) le_rfl
          refine ⟨1, ?_, ?_, ?_⟩
          · rw [hr_m]
            exact hs.2.1
          · rw [hr_m, simTwoUserPeriodicEnv_slot (by omega) (by omega)]
            have hm1 : m ≠ 1 := by omega
            simp [simTwoUserChannel, hm1]
          · intro v _
            have hidx : 2 * m * k + r - 1 = 2 * m * k + (m - 1) := by omega
            rw [hidx]
            rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
            · rw [hpre.1, hpre.2, hb]
              omega
            · exact le_rfl
      · by_cases hr_m1 : r = m + 1
        · refine ⟨1, ?_, ?_, ?_⟩
          · rw [hr_m1, simTwoUserPeriodicMA_slot (by omega) (by omega) (by omega)]
            split_ifs <;> first | rfl | omega
          · rw [hr_m1, simTwoUserPeriodicEnv_slot (by omega) (by omega),
              simTwoUserChannel_m1 hm]
            rfl
          · intro v hv
            rw [hr_m1, simTwoUserPeriodicEnv_slot (by omega) (by omega),
              simTwoUserChannel_m1 hm] at hv
            rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
            · simp at hv
            · exact le_rfl
        · by_cases hr_2m : r = 2 * m
          · refine ⟨0, ?_, ?_, ?_⟩
            · rw [hr_2m, simTwoUserPeriodicMA_slot (by omega) le_rfl (by omega)]
              simp
            · rw [hr_2m, simTwoUserPeriodicEnv_slot (by omega) le_rfl]
              have ha' : 2 * m ≠ 1 := by omega
              have hb' : 2 * m ≠ m := by omega
              have hc' : 2 * m ≠ m + 1 := by omega
              simp [simTwoUserChannel, ha', hb', hc']
            · intro v _
              have hidx : 2 * m * k + r - 1 = 2 * m * k + (2 * m - 1) := by omega
              rw [hidx]
              by_cases hk0 : k = 0
              · have hs := simTwoUserPeriodicMA_slots_zero hm
                have h0 := periodic_block_ages (k := 0) hm (simTwoUserPeriodicMA m) 0 0
                  hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
                have hpre := h0.2.2.1 (2 * m - 1) (by omega) le_rfl
                rw [hk0]
                rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
                · exact le_rfl
                · rw [hpre.1, hpre.2]
                  simp
              · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
                have hs := simTwoUserPeriodicMA_slots_succ hm hk1
                have hkAges := periodic_block_ages (k := k) hm (simTwoUserPeriodicMA m) 1 0
                  hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
                have hpre := hkAges.2.2.1 (2 * m - 1) (by omega) le_rfl
                rcases fin_two_eq_or_eq (by decide : (0 : Fin 2) ≠ 1) v with rfl | rfl
                · exact le_rfl
                · rw [hpre.1, hpre.2]
                  simp
          · exfalso
            simp [simTwoUserChannel, hr_1, hr_m, hr_m1, hr_2m] at huGood
  · intro hAllBad
    have hbad1 : r ≠ 1 := fun h => by
      have hg : simTwoUserPeriodicEnv m (2 * m * k + r) 0 = ChannelState.good := by
        rw [simTwoUserPeriodicEnv_slot hr1 hr2, h]
        simp [simTwoUserChannel]
      have hb := hAllBad 0
      rw [hg] at hb
      contradiction
    have hbadm : r ≠ m := fun h => by
      have hm1 : m ≠ 1 := by omega
      have hg : simTwoUserPeriodicEnv m (2 * m * k + r) 0 = ChannelState.good := by
        rw [simTwoUserPeriodicEnv_slot hr1 hr2, h]
        simp [simTwoUserChannel, hm1]
      have hb := hAllBad 0
      rw [hg] at hb
      contradiction
    have hbadm1 : r ≠ m + 1 := fun h => by
      have hg : simTwoUserPeriodicEnv m (2 * m * k + r) 1 = ChannelState.good := by
        rw [simTwoUserPeriodicEnv_slot hr1 hr2, h, simTwoUserChannel_m1 hm]
        rfl
      have hb := hAllBad 1
      rw [hg] at hb
      contradiction
    have hbad2m : r ≠ 2 * m := fun h => by
      have ha' : 2 * m ≠ 1 := by omega
      have hb' : 2 * m ≠ m := by omega
      have hc' : 2 * m ≠ m + 1 := by omega
      have hg : simTwoUserPeriodicEnv m (2 * m * k + r) 0 = ChannelState.good := by
        rw [simTwoUserPeriodicEnv_slot hr1 hr2, h]
        simp [simTwoUserChannel, ha', hb', hc']
      have hb := hAllBad 0
      rw [hg] at hb
      contradiction
    have hnotm : 2 * m * k + r ≠ m := by
      intro hEq
      have hdiv0 : 2 * m * k < m := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, Nat.mul_zero, zero_add] at hEq
      exact hbadm hEq
    rw [simTwoUserPeriodicMA_slot hr1 hr2 hnotm]
    simp [hbad1, hbadm, hbadm1, hbad2m]

/-- Exact full-horizon total AoI cost of `simTwoUserPeriodicMA m` over $R \ge 1$ periods of length
$2m$ ($m \ge 2$) starting from `initAge = 0`:
$$(2m^2 + m + 1) + (R - 1)(4m^2 - 2m + 2).$$ -/
theorem simTwoUserPeriodicMA_totalAoI {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) :
    totalAoI (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) (R * (2 * m)) =
      (2 * m ^ 2 + m + 1) + (R - 1) * (4 * m ^ 2 - 2 * m + 2) := by
  rw [totalAoI_def]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]
    apply @Nat.cast_injective ℝ _ _ _ _
    have hs := simTwoUserPeriodicMA_slots_zero hm
    have h0 := periodic_block_sum (k := 0) hm (simTwoUserPeriodicMA m) 0 0
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, age_zero, Nat.cast_zero, ↓reduceIte] at h0
    rw [h0]
    push_cast
    ring
  | succ i ih =>
    have hprev := ih (by omega)
    have hsplit := sum_Icc_split
      (fun t => ∑ u : Fin 2,
        age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) t u)
      (a := 1) (b := (1 + i) * (2 * m)) (c := (1 + (i + 1)) * (2 * m)) (by omega) (by nlinarith)
    have hperR :
        ((∑ t ∈ Finset.Icc (2 * m * (1 + i) + 1) (2 * m * ((1 + i) + 1)), ∑ u : Fin 2,
            age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) t u : ℕ) : ℝ) =
          ((4 * m ^ 2 - 2 * m + 2 : ℕ) : ℝ) := by
      have hs := simTwoUserPeriodicMA_slots_succ hm (k := 1 + i) (by omega)
      have hk := periodic_block_sum (k := 1 + i) hm (simTwoUserPeriodicMA m) 1 0
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      have hb := simTwoUserPeriodicMA_boundary (m := m) (k := 1 + i) hm (by omega)
      rw [hb] at hk
      rw [hk]
      push_cast
      rw [Nat.cast_sub (by nlinarith : 2 * m ≤ 4 * m ^ 2)]
      push_cast
      ring
    have hper :
        ∑ t ∈ Finset.Icc ((1 + i) * (2 * m) + 1) ((1 + (i + 1)) * (2 * m)), ∑ u : Fin 2,
            age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m) (fun _ => 0) t u =
          4 * m ^ 2 - 2 * m + 2 := by
      have hcomm1 : (1 + i) * (2 * m) + 1 = 2 * m * (1 + i) + 1 := by ring
      have hcomm2 : (1 + (i + 1)) * (2 * m) = 2 * m * ((1 + i) + 1) := by ring
      rw [hcomm1, hcomm2]
      exact @Nat.cast_injective ℝ _ _ _ _ hperR
    rw [hsplit, hprev, hper]
    have hsub1 : (1 + (i + 1) - 1) = (1 + i - 1) + 1 := by omega
    rw [hsub1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Exact full-horizon total AoI cost of `simTwoUserPeriodicAlt m` over $R \ge 1$ periods of length
$2m$ ($m \ge 2$) starting from `initAge = 0`:
$$(2m^2 + m + 2) + (R - 1)(2m^2 + 2m + 2).$$ -/
theorem simTwoUserPeriodicAlt_totalAoI {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) :
    totalAoI (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m) (fun _ => 0) (R * (2 * m)) =
      (2 * m ^ 2 + m + 2) + (R - 1) * (2 * m ^ 2 + 2 * m + 2) := by
  rw [totalAoI_def]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]
    apply @Nat.cast_injective ℝ _ _ _ _
    have hs := simTwoUserPeriodicAlt_slots hm 0
    have h0 := periodic_block_sum (k := 0) hm (simTwoUserPeriodicAlt m) 0 1
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, age_zero, Nat.cast_zero, ↓reduceIte] at h0
    rw [h0]
    push_cast
    simp
    ring
  | succ i ih =>
    have hprev := ih (by omega)
    have hsplit := sum_Icc_split
      (fun t => ∑ u : Fin 2,
        age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m) (fun _ => 0) t u)
      (a := 1) (b := (1 + i) * (2 * m)) (c := (1 + (i + 1)) * (2 * m)) (by omega) (by nlinarith)
    have hperR :
        ((∑ t ∈ Finset.Icc (2 * m * (1 + i) + 1) (2 * m * ((1 + i) + 1)), ∑ u : Fin 2,
            age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m) (fun _ => 0) t u : ℕ) : ℝ) =
          ((2 * m ^ 2 + 2 * m + 2 : ℕ) : ℝ) := by
      have hs := simTwoUserPeriodicAlt_slots hm (1 + i)
      have hk := periodic_block_sum (k := 1 + i) hm (simTwoUserPeriodicAlt m) 0 1
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      have hb := simTwoUserPeriodicAlt_boundary (m := m) (k := 1 + i) hm (by omega)
      rw [hb] at hk
      rw [hk]
      push_cast
      simp
      ring
    have hper :
        ∑ t ∈ Finset.Icc ((1 + i) * (2 * m) + 1) ((1 + (i + 1)) * (2 * m)), ∑ u : Fin 2,
            age (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m) (fun _ => 0) t u =
          2 * m ^ 2 + 2 * m + 2 := by
      have hcomm1 : (1 + i) * (2 * m) + 1 = 2 * m * (1 + i) + 1 := by ring
      have hcomm2 : (1 + (i + 1)) * (2 * m) = 2 * m * ((1 + i) + 1) := by ring
      rw [hcomm1, hcomm2]
      exact @Nat.cast_injective ℝ _ _ _ _ hperR
    rw [hsplit, hprev, hper]
    have hsub1 : (1 + (i + 1) - 1) = (1 + i - 1) + 1 := by omega
    rw [hsub1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Full-horizon Section IV-A tightness bounds ($m \ge 2$, $R \ge 1$):
for the genuine `MA-CSIT` policy `simTwoUserPeriodicMA m` and alternating schedule
`simTwoUserPeriodicAlt m` on `simTwoUserPeriodicEnv m` starting from `initAge = 0`, the ratio of
total AoI costs over $R$ periods is at most $2$ and satisfies
$2 - \frac{\mathrm{AoI}_{\textsf{MA-CSIT}}}{\mathrm{AoI}_{\textsf{Alt}}} \le
\frac{2}{R} + \frac{4}{m}$, converging to $2$ as $m, R \to \infty$. -/
theorem simTwoUserPeriodic_cost_ratio_bounds {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) :
    0 < totalAoIReal (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m)
          (fun _ => 0) (R * (2 * m)) ∧
      totalAoIReal (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m)
          (fun _ => 0) (R * (2 * m)) /
        totalAoIReal (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m)
          (fun _ => 0) (R * (2 * m)) ≤ 2 ∧
      2 - totalAoIReal (simTwoUserPeriodicEnv m) (simTwoUserPeriodicMA m)
            (fun _ => 0) (R * (2 * m)) /
          totalAoIReal (simTwoUserPeriodicEnv m) (simTwoUserPeriodicAlt m)
            (fun _ => 0) (R * (2 * m)) ≤ 2 / (R : ℝ) + 4 / (m : ℝ) := by
  rw [totalAoIReal_def, totalAoIReal_def,
    simTwoUserPeriodicMA_totalAoI hm hR, simTwoUserPeriodicAlt_totalAoI hm hR]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRPos : (0 : ℝ) < (R : ℝ) := by linarith
  have hcastMA :
      (((2 * m ^ 2 + m + 1) + (R - 1) * (4 * m ^ 2 - 2 * m + 2) : ℕ) : ℝ) =
        (2 * (m : ℝ) ^ 2 + (m : ℝ) + 1) +
          ((R : ℝ) - 1) * (4 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 2) := by
    push_cast
    rw [Nat.cast_sub hR, Nat.cast_sub (by nlinarith : 2 * m ≤ 4 * m ^ 2)]
    push_cast
    ring
  have hcastAlt :
      (((2 * m ^ 2 + m + 2) + (R - 1) * (2 * m ^ 2 + 2 * m + 2) : ℕ) : ℝ) =
        (2 * (m : ℝ) ^ 2 + (m : ℝ) + 2) +
          ((R : ℝ) - 1) * (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) := by
    push_cast
    rw [Nat.cast_sub hR]
    push_cast
    ring
  rw [hcastMA, hcastAlt]
  set m' : ℝ := (m : ℝ)
  set R' : ℝ := (R : ℝ)
  set alt : ℝ := (2 * m' ^ 2 + m' + 2) + (R' - 1) * (2 * m' ^ 2 + 2 * m' + 2)
  set ma : ℝ := (2 * m' ^ 2 + m' + 1) + (R' - 1) * (4 * m' ^ 2 - 2 * m' + 2)
  have haltPos : 0 < alt := by
    have h1 : 0 < 2 * m' ^ 2 + m' + 2 := by nlinarith
    have h2 : 0 ≤ (R' - 1) * (2 * m' ^ 2 + 2 * m' + 2) := by nlinarith
    dsimp [alt]
    linarith
  refine ⟨haltPos, ?_, ?_⟩
  · rw [div_le_iff₀ haltPos]
    have hdiff : 2 * alt - ma = (2 * m' ^ 2 + m' + 3) + (R' - 1) * (6 * m' + 2) := by
      dsimp [alt, ma]
      ring
    have hnn : 0 ≤ (2 * m' ^ 2 + m' + 3) + (R' - 1) * (6 * m' + 2) := by nlinarith
    linarith
  · rw [sub_le_iff_le_add]
    rw [div_add_div _ _ (ne_of_gt hRPos) (ne_of_gt hmPos)]
    have hdenPos : 0 < R' * m' := mul_pos hRPos hmPos
    rw [div_add_div _ _ (ne_of_gt hdenPos) (ne_of_gt haltPos)]
    rw [le_div_iff₀ (mul_pos hdenPos haltPos)]
    have hpoly :
        (2 * m' + 4 * R') * alt - (2 * alt - ma) * (R' * m') =
          (R' - 1) ^ 2 * (2 * m' ^ 2 + 6 * m' + 8) +
            (R' - 1) * (2 * m' ^ 3 + 13 * m' ^ 2 + 11 * m' + 16) +
            (2 * m' ^ 3 + 9 * m' ^ 2 + 5 * m' + 8) := by
      dsimp [alt, ma]
      ring
    have hnonneg :
        0 ≤ (R' - 1) ^ 2 * (2 * m' ^ 2 + 6 * m' + 8) +
          (R' - 1) * (2 * m' ^ 3 + 13 * m' ^ 2 + 11 * m' + 16) +
          (2 * m' ^ 3 + 9 * m' ^ 2 + 5 * m' + 8) := by
      have hp1 : 0 ≤ (R' - 1) ^ 2 * (2 * m' ^ 2 + 6 * m' + 8) := by positivity
      have hmPoly : 0 ≤ 2 * m' ^ 3 + 13 * m' ^ 2 + 11 * m' + 16 := by positivity
      have hp2 : 0 ≤ (R' - 1) * (2 * m' ^ 3 + 13 * m' ^ 2 + 11 * m' + 16) :=
        mul_nonneg (by linarith) hmPoly
      have hp3 : 0 ≤ 2 * m' ^ 3 + 9 * m' ^ 2 + 5 * m' + 8 := by nlinarith
      linarith
    linarith

/-! ## Concrete Multi-Interval Non-Vacuity Witness for $N = 2$ Users -/

/-- Concrete 2-user adversarial channel environment exhibiting two consecutive non-overlapping
intervals of length $2$ with positive residue length $l_1 = 2$:
- Slot $1$: both users $\textsf{Good}$.
- Slot $2$: both users $\textsf{Bad}$.
- Slot $3$ and slots $t \ge 5$: User $1$ is $\textsf{Good}$ and User $0$ is $\textsf{Bad}$.
- Slot $4$: both users $\textsf{Bad}$. -/
def witnessTwoUserEnv : ChannelEnv 2 :=
  fun t u =>
    if t = 1 then ChannelState.good
    else if t = 2 ∨ t = 4 then ChannelState.bad
    else if u = 1 then ChannelState.good else ChannelState.bad

/-- Concrete `MA-CSIT` schedule for `witnessTwoUserEnv` from `initAge = 0`:
serves User $0$ at slot $1$, idles at slots $2$ and $4$, and serves User $1$ at slot $3$ and all
slots $t \ge 5$. -/
def witnessTwoUserScheduleMA : Schedule 2 :=
  fun t =>
    if t = 1 then some 0
    else if t = 0 ∨ t = 2 ∨ t = 4 then none
    else some 1

/-- Joint non-vacuity witness showing that `TwoUserIntervalExecution 2` is inhabited on a genuine
2-user adversarial channel execution with two consecutive non-overlapping intervals of length $2$,
positive residue length `exec.l 1 = 2`, and competitive ratio $\eta \le 2$ against **every**
comparison schedule $\pi_{\mathrm{opt}}$ (in particular `OPT`). -/
theorem twoUser_nonvacuity_witness :
    ∃ (σ : ChannelEnv 2) (πMA : Schedule 2)
      (exec : TwoUserIntervalExecution 2 σ πMA (fun _ => 0)),
      (exec.intv 1).tStart = (exec.intv 0).tStart + (exec.intv 0).length ∧
      (exec.intv 0).length = 2 ∧
      (exec.intv 1).length = 2 ∧
      exec.l 1 = 2 ∧
      ∀ πOpt : Schedule 2,
        HasCompetitiveRatioBound 2
          (∑ i ∈ Finset.range 2,
            intervalCostReal σ πMA (fun _ => 0) (exec.intv i).tStart (exec.intv i).length)
          (∑ i ∈ Finset.range 2,
            intervalCostReal σ πOpt (fun _ => 0) (exec.intv i).tStart (exec.intv i).length) := by
  let σ : ChannelEnv 2 := witnessTwoUserEnv
  let πMA : Schedule 2 := witnessTwoUserScheduleMA
  let initAge : Fin 2 → ℕ := fun _ => 0
  have hMA : IsMACSITSchedule σ πMA initAge := by
    rw [isMACSITSchedule_iff]
    intro t ht
    have ht0 : t ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · intro hex
      by_cases ht1 : t = 1
      · subst ht1
        refine ⟨0, by simp [πMA, witnessTwoUserScheduleMA],
          by simp [σ, witnessTwoUserEnv], ?_⟩
        intro v _
        simp [initAge]
      · by_cases ht24 : t = 2 ∨ t = 4
        · exfalso
          rcases hex with ⟨u, hu⟩
          simp [σ, witnessTwoUserEnv, ht1, ht24] at hu
        · refine ⟨1, by simp [πMA, witnessTwoUserScheduleMA, ht0, ht1, ht24],
            by simp [σ, witnessTwoUserEnv, ht1, ht24], ?_⟩
          intro v hv
          fin_cases v
          · simp [σ, witnessTwoUserEnv, ht1, ht24] at hv
          · exact le_rfl
    · intro hAllBad
      by_cases ht1 : t = 1
      · subst ht1
        have h0 := hAllBad 0
        simp [σ, witnessTwoUserEnv] at h0
      · by_cases ht24 : t = 2 ∨ t = 4
        · simp [πMA, witnessTwoUserScheduleMA, ht1, ht24]
        · have h1 := hAllBad 1
          simp [σ, witnessTwoUserEnv, ht1, ht24] at h1
  have hS10 : IsServed σ πMA 1 0 := by
    rw [isServed_iff]
    exact ⟨by simp [πMA, witnessTwoUserScheduleMA], by simp [σ, witnessTwoUserEnv]⟩
  have hS31 : IsServed σ πMA 3 1 := by
    rw [isServed_iff]
    exact ⟨by simp [πMA, witnessTwoUserScheduleMA], by simp [σ, witnessTwoUserEnv]⟩
  let intv0 : MACSITInterval 2 σ πMA initAge :=
    { tStart := 1
      length := 2
      maxUser := 1
      one_le_tStart := le_rfl
      one_le_length := by decide
      not_served_first := fun h => absurd (isServed_unique hS10 h) (by decide)
      maxUser_bad := fun t ht2 htLen => by
        have htEq : t = 2 := by omega
        subst htEq
        simp [σ, witnessTwoUserEnv] }
  let intv1 : MACSITInterval 2 σ πMA initAge :=
    { tStart := 3
      length := 2
      maxUser := 0
      one_le_tStart := by decide
      one_le_length := by decide
      not_served_first := fun h => absurd (isServed_unique hS31 h) (by decide)
      maxUser_bad := fun t ht2 htLen => by
        have htEq : t = 2 := by omega
        subst htEq
        simp [σ, witnessTwoUserEnv] }
  let exec : TwoUserIntervalExecution 2 σ πMA initAge :=
    { intv := fun i => if i = 0 then intv0 else intv1
      otherUser := fun i => if i = 0 then 0 else 1
      l := fun i => if i = 1 then 2 else 0
      tLast := fun _ => 1
      isMACSIT := hMA
      l_zero := rfl
      first_maxUser_age_one := by
        rw [intervalAgeMA_one]
        change age σ πMA initAge 1 1 = 1
        have hns : ¬ IsServed σ πMA 1 1 := fun h =>
          absurd (isServed_unique hS10 h) (by decide)
        rw [age_succ_of_not_isServed initAge hns, age_zero]
      tLast_pos := fun i hi1 hiM => by omega
      tLast_le_tStart := fun i hi1 hiM => by
        have hiEq : i = 1 := by omega
        subst hiEq
        simp [intv1]
      l_eq_residueLength := fun i hi1 hiM => by
        have hiEq : i = 1 := by omega
        subst hiEq
        simp [intv1]
      served_at_tLast := fun i hi1 hiM => by
        have hiEq : i = 1 := by omega
        subst hiEq
        simpa [intv1] using hS10
      unserved_after_tLast := fun i hi1 hiM s hs1 hs2 => by
        have hiEq : i = 1 := by omega
        subst hiEq
        change s ≤ 3 - 1 at hs2
        have hsCases : s = 1 ∨ s = 2 := by omega
        rcases hsCases with rfl | rfl
        · intro h
          rw [isServed_iff] at h
          simp [πMA, witnessTwoUserScheduleMA] at h
        · intro h
          have heq := isServed_unique hS31 h
          simp [intv1] at heq
      maxUser_ne_otherUser := fun i hi => by
        have hiCases : i = 0 ∨ i = 1 := by omega
        rcases hiCases with rfl | rfl <;> simp [intv0, intv1]
      otherUser_served_first := fun i hi => by
        have hiCases : i = 0 ∨ i = 1 := by omega
        rcases hiCases with rfl | rfl
        · simpa [intv0] using hS10
        · simpa [intv1] using hS31
      l_succ_le_length := fun i hi => by
        have hiCases : i = 0 ∨ i = 1 := by omega
        rcases hiCases with rfl | rfl
        · simp [intv0]
        · simp [intv1]
      otherUser_bad_tail := fun i hi t ht1 ht2 => by
        have hiCases : i = 0 ∨ i = 1 := by omega
        rcases hiCases with rfl | rfl
        · have htEq : t = 2 := by
            change 2 - 2 + 2 ≤ t at ht1
            change t ≤ 2 at ht2
            omega
          subst htEq
          simp [σ, witnessTwoUserEnv, intv0]
        · exfalso
          change 2 - 0 + 2 ≤ t at ht1
          change t ≤ 2 at ht2
          omega }
  refine ⟨σ, πMA, exec, rfl, rfl, rfl, rfl, ?_⟩
  intro πOpt
  exact prop1_twoUser_trajectory_competitive_ratio_le_two (by decide) exec πOpt

end

end Papers.arxiv_2109_12353
