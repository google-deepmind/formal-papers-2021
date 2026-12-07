module

/- Source paper attribution (adapted work):
Title: L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method
Authors: Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban
Source: arXiv:2108.09365 (arXiv:2108.09365v2), https://arxiv.org/abs/2108.09365
Copyright: Copyright (c) 2021 the author(s)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Asynchronous Communication Schedules, Delays, and Epochs (`arXiv:2108.09365`)

Formalization of the asynchronous master/worker communication schedule, communication delays
`d_i^t`, penultimate double delays `D_i^t`, recursive epoch sequence `{E_m}`, and their interval
containment, uniform-delay, and average-delay bounds from Section 2.2 of Bugra Can, Saeed Soori,
Maryam Mehri Dehnavi, and Mert Gürbüzbalaban, *L-DQN: An Asynchronous Limited-Memory Distributed
Quasi-Newton Method* (`arXiv:2108.09365v2`, `LDQN.tex`).

## Main declarations

- **Historical communication times and delays**: `Papers.arxiv_2108_09365.lastComm`,
  `Papers.arxiv_2108_09365.lastComm_def`, `Papers.arxiv_2108_09365.lastComm_zero`,
  `Papers.arxiv_2108_09365.lastComm_le`, `Papers.arxiv_2108_09365.monotone_lastComm`,
  `Papers.arxiv_2108_09365.le_lastComm`, `Papers.arxiv_2108_09365.comm_lastComm_of_pos`,
  `Papers.arxiv_2108_09365.comm_lastComm`, `Papers.arxiv_2108_09365.lastComm_eq_self_iff`,
  `Papers.arxiv_2108_09365.lastComm_idempotent`, `Papers.arxiv_2108_09365.iterLastComm`,
  `Papers.arxiv_2108_09365.iterLastComm_zero`, `Papers.arxiv_2108_09365.iterLastComm_succ`,
  `Papers.arxiv_2108_09365.iterLastComm_antitone`, `Papers.arxiv_2108_09365.iterLastComm_le`,
  `Papers.arxiv_2108_09365.monotone_iterLastComm`, `Papers.arxiv_2108_09365.delay`,
  `Papers.arxiv_2108_09365.delay_def`, `Papers.arxiv_2108_09365.delay_le`,
  `Papers.arxiv_2108_09365.sub_delay_eq_lastComm`, `Papers.arxiv_2108_09365.delay_zero`,
  `Papers.arxiv_2108_09365.delay_eq_zero_iff`, `Papers.arxiv_2108_09365.doubleDelay`,
  `Papers.arxiv_2108_09365.doubleDelay_def`,
  `Papers.arxiv_2108_09365.doubleDelay_of_lastComm_pos`,
  `Papers.arxiv_2108_09365.doubleDelay_eq_delay_add_delay_add_one`,
  `Papers.arxiv_2108_09365.delay_lt_doubleDelay`,
  `Papers.arxiv_2108_09365.sub_doubleDelay_eq_lastComm`,
  `Papers.arxiv_2108_09365.monotone_sub_doubleDelay`.
- **Two-update characterization and epochs**: `Papers.arxiv_2108_09365.HasTwoUpdatesIn`,
  `Papers.arxiv_2108_09365.hasTwoUpdatesIn_def`, `Papers.arxiv_2108_09365.hasTwoUpdatesIn_iff`,
  `Papers.arxiv_2108_09365.hasTwoUpdatesIn_iff_lastComm`,
  `Papers.arxiv_2108_09365.hasTwoUpdatesIn_iff_sub_doubleDelay`,
  `Papers.arxiv_2108_09365.HasInfiniteComm`,
  `Papers.arxiv_2108_09365.hasInfiniteComm_def`, `Papers.arxiv_2108_09365.hasInfiniteComm_iff`,
  `Papers.arxiv_2108_09365.epoch`, `Papers.arxiv_2108_09365.epoch_zero`,
  `Papers.arxiv_2108_09365.epoch_one`,
  `Papers.arxiv_2108_09365.exists_epoch_succ`,
  `Papers.arxiv_2108_09365.epoch_succ_spec_lastComm`,
  `Papers.arxiv_2108_09365.epoch_succ_spec`,
  `Papers.arxiv_2108_09365.hasTwoUpdatesIn_epoch_succ`,
  `Papers.arxiv_2108_09365.le_epoch_succ`,
  `Papers.arxiv_2108_09365.le_epoch_succ_of_sub_doubleDelay`,
  `Papers.arxiv_2108_09365.le_epoch_succ_of_hasTwoUpdatesIn`,
  `Papers.arxiv_2108_09365.strictMono_epoch_of_pos`, `Papers.arxiv_2108_09365.monotone_epoch`.
- **Epoch properties (interval containment and uniform delay bounds)**:
  `Papers.arxiv_2108_09365.sub_doubleDelay_mem_Ico`,
  `Papers.arxiv_2108_09365.sub_doubleDelay_mem_Ico_of_mem`,
  `Papers.arxiv_2108_09365.sub_delay_ge_epoch_add_one`,
  `Papers.arxiv_2108_09365.sub_delay_mem_Icc_epoch_one`,
  `Papers.arxiv_2108_09365.hasInfiniteComm_of_delay_le`,
  `Papers.arxiv_2108_09365.epoch_succ_sub_epoch_le`,
  `Papers.arxiv_2108_09365.epoch_le_mul_sub_one`, `Papers.arxiv_2108_09365.epoch_le_mul`.
- **Average delay bounds**: `Papers.arxiv_2108_09365.avgDelay`,
`Papers.arxiv_2108_09365.avgDelay_def`,
  `Papers.arxiv_2108_09365.avgDelay_zero`,
  `Papers.arxiv_2108_09365.half_sub_one_le_avgDelay_of_injective`,
  `Papers.arxiv_2108_09365.injective_lastComm_of_single_update`,
  `Papers.arxiv_2108_09365.half_sub_one_le_avgDelay_of_single_update`,
  `Papers.arxiv_2108_09365.half_sub_one_le_avgDelay_of_ge_epoch_two`,
  `Papers.arxiv_2108_09365.delay_le_of_avgDelay_le`,
  `Papers.arxiv_2108_09365.hasInfiniteComm_of_avgDelay_le`,
  `Papers.arxiv_2108_09365.epoch_succ_sub_epoch_le_of_avgDelay_le`,
  `Papers.arxiv_2108_09365.epoch_le_of_avgDelay_le`.

## Source correspondence

Anchored to `LDQN.tex` (`arXiv:2108.09365v2`, Section 2.2):

- `LDQN.tex:94, 96`: communication delays `delay` (`d_i^t`), penultimate double delays
  `doubleDelay` (`D_i^t`), and historical communication timestamps `lastComm` (`T_i(t)`) and
  `iterLastComm` (`T_i^j(t)`).
- `LDQN.tex:230–236`: recursive epoch times `epoch` (`E_m`) and the two-update characterization
  `hasTwoUpdatesIn_iff_lastComm` / `hasTwoUpdatesIn_epoch_succ`.
- `LDQN.tex:238`: Bullet 1 epoch containment (`sub_doubleDelay_mem_Ico`,
  `sub_doubleDelay_mem_Ico_of_mem`, `sub_delay_ge_epoch_add_one`).
- `LDQN.tex:239`: Bullet 2 uniform delay bounds (`hasInfiniteComm_of_delay_le`,
  `epoch_succ_sub_epoch_le`, `epoch_le_mul_sub_one`, `epoch_le_mul`).
- `LDQN.tex:240`: Bullet 3 average delay lower and upper bounds (`avgDelay`,
  `half_sub_one_le_avgDelay_of_injective`, `injective_lastComm_of_single_update`,
  `delay_le_of_avgDelay_le`, `hasInfiniteComm_of_avgDelay_le`,
  `epoch_succ_sub_epoch_le_of_avgDelay_le`, `epoch_le_of_avgDelay_le`).

## Formalization Notes

In `arXiv:2108.09365v2` (`LDQN.tex:240`), the average-delay lower bound
`(n - 1) / 2 ≤ avgDelay comm t` holds once at least `n - 1` workers have communicated at positive
steps (`1 ≤ lastComm comm i t`, in particular for all `t ≥ epoch comm 2` when at most one worker
communicates per positive step), whereas at `t = 0` one has `avgDelay comm 0 = 0 < (n - 1) / 2`
for `n ≥ 2`. The line also writes `N` for `n` and `4n(d+1)m` for `4n(\bar{d}+1)m`.
-/

@[expose] public section

namespace Papers.arxiv_2108_09365

section CommunicationAndDelays

/-- Most recent communication time `T_i(t)` at or before step `t` between worker `i` and the
master (`LDQN.tex:94, 96`). -/
noncomputable def lastComm {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) : ℕ := by
  classical exact ((Finset.range (t + 1)).filter (comm i)).sup id

/-- Definitional unfolding of `lastComm`. -/
lemma lastComm_def {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    lastComm comm i t =
      by classical exact ((Finset.range (t + 1)).filter (comm i)).sup id := rfl

private lemma mem_range_filter_of_le {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {s t : ℕ}
    (hst : s ≤ t) (hs : comm i s) :
    s ∈ by classical exact (Finset.range (t + 1)).filter (comm i) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hst), hs⟩

/-- The last communication time at or before `t` never exceeds `t`. -/
lemma lastComm_le {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    lastComm comm i t ≤ t := by
  classical
  rw [lastComm_def]
  refine Finset.sup_le fun s hs ↦ ?_
  have hs' : s < t + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  exact Nat.lt_succ_iff.mp hs'

/-- Any communication time `s ≤ t` is bounded above by `lastComm comm i t`. -/
lemma le_lastComm {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {s t : ℕ}
    (hst : s ≤ t) (hs : comm i s) : s ≤ lastComm comm i t := by
  classical
  rw [lastComm_def]
  exact Finset.le_sup (f := id) (mem_range_filter_of_le hst hs)

/-- `lastComm comm i` is monotone in time `t`. -/
lemma monotone_lastComm {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) :
    Monotone (lastComm comm i) := by
  intro a b hab
  classical
  rw [lastComm_def, lastComm_def]
  refine Finset.sup_mono ?_
  intro s hs
  rcases Finset.mem_filter.mp hs with ⟨hsr, hsc⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hsr).trans_le
    (Nat.add_le_add_right hab 1)), hsc⟩

/-- Whenever `1 ≤ lastComm comm i t`, worker `i` actually communicates at `lastComm comm i t`. -/
lemma comm_lastComm_of_pos {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {t : ℕ}
    (ht : 1 ≤ lastComm comm i t) : comm i (lastComm comm i t) := by
  classical
  set S : Finset ℕ := (Finset.range (t + 1)).filter (comm i)
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : lastComm comm i t = 0 := by rw [lastComm_def]; convert Finset.sup_empty
    omega
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup S hne id
  have hcomm : comm i s := (Finset.mem_filter.mp hs).2
  have heq : lastComm comm i t = s := by
    rw [lastComm_def]
    exact hsup
  rwa [heq]

/-- Under initial synchronization `comm i 0`, worker `i` communicates at `lastComm comm i t`. -/
lemma comm_lastComm {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    (h0 : comm i 0) (t : ℕ) : comm i (lastComm comm i t) := by
  rcases Nat.eq_zero_or_pos (lastComm comm i t) with hzero | hpos
  · rwa [hzero]
  · exact comm_lastComm_of_pos hpos

/-- Under initial synchronization `comm i 0`, `lastComm comm i t = t` iff `comm i t`. -/
lemma lastComm_eq_self_iff {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    (h0 : comm i 0) (t : ℕ) : lastComm comm i t = t ↔ comm i t := by
  refine ⟨fun h ↦ h ▸ comm_lastComm h0 t, fun h ↦ ?_⟩
  exact le_antisymm (lastComm_le comm i t) (le_lastComm le_rfl h)

/-- Under `comm i 0`, the last communication time at `t = 0` is `0`. -/
@[simp]
lemma lastComm_zero {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} (h0 : comm i 0) :
    lastComm comm i 0 = 0 :=
  (lastComm_eq_self_iff h0 0).mpr h0

/-- `lastComm comm i` is idempotent. -/
@[simp, grind =]
lemma lastComm_idempotent {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    lastComm comm i (lastComm comm i t) = lastComm comm i t := by
  rcases Nat.eq_zero_or_pos (lastComm comm i t) with hzero | hpos
  · rw [hzero]
    exact Nat.le_zero.mp (lastComm_le comm i 0)
  · exact le_antisymm (lastComm_le comm i _)
      (le_lastComm le_rfl (comm_lastComm_of_pos hpos))

/-- Iterated historical communication time `T_i^j(t)` with `T_i^0(t) = t` and
`T_i^{j+1}(t) = T_i(T_i^j(t))` (`LDQN.tex:96`). -/
noncomputable def iterLastComm {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => lastComm comm i (iterLastComm comm i j t)

/-- Zero-step iterated historical time satisfies `T_i^0(t) = t`. -/
@[simp, grind =]
lemma iterLastComm_zero {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    iterLastComm comm i 0 t = t := rfl

/-- Successor step for iterated historical time: `T_i^{j+1}(t) = T_i(T_i^j(t))`. -/
@[simp, grind =]
lemma iterLastComm_succ {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (j t : ℕ) :
    iterLastComm comm i (j + 1) t = lastComm comm i (iterLastComm comm i j t) := rfl

/-- `iterLastComm comm i j t` is antitone in the iteration count `j`. -/
lemma iterLastComm_antitone {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    Antitone (fun j ↦ iterLastComm comm i j t) :=
  antitone_nat_of_succ_le fun j ↦ by rw [iterLastComm_succ]; exact lastComm_le _ _ _

/-- `iterLastComm comm i j t` never exceeds `t`. -/
lemma iterLastComm_le {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (j t : ℕ) :
    iterLastComm comm i j t ≤ t :=
  iterLastComm_antitone comm i t (Nat.zero_le j)

/-- `iterLastComm comm i j` is monotone in `t`. -/
lemma monotone_iterLastComm {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (j : ℕ) :
    Monotone (iterLastComm comm i j) := by
  induction j with
  | zero => exact monotone_id
  | succ j ih =>
    intro a b hab
    rw [iterLastComm_succ, iterLastComm_succ]
    exact monotone_lastComm comm i (ih hab)

/-- Communication delay `d_i^t = t - T_i(t)` of worker `i` at time `t` (`LDQN.tex:94`). -/
noncomputable def delay {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) : ℕ :=
  t - lastComm comm i t

/-- Definitional unfolding of `delay`. -/
lemma delay_def {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    delay comm i t = t - lastComm comm i t := rfl

/-- The communication delay `d_i^t` is at most `t`. -/
lemma delay_le {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    delay comm i t ≤ t :=
  Nat.sub_le t (lastComm comm i t)

/-- Subtracting the delay recovers the last communication time: `t - d_i^t = T_i(t)`. -/
@[simp, grind =]
lemma sub_delay_eq_lastComm {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    t - delay comm i t = lastComm comm i t := by
  rw [delay_def]
  exact Nat.sub_sub_self (lastComm_le comm i t)

/-- Under `comm i 0`, the delay at `t = 0` is `0`. -/
@[simp]
lemma delay_zero {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} (h0 : comm i 0) :
    delay comm i 0 = 0 := by
  rw [delay_def, lastComm_zero h0]

/-- Under `comm i 0`, `delay comm i t = 0` iff worker `i` communicates at step `t`. -/
lemma delay_eq_zero_iff {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    (h0 : comm i 0) (t : ℕ) : delay comm i t = 0 ↔ comm i t := by
  rw [delay_def, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ (lastComm_eq_self_iff h0 t).mp (le_antisymm (lastComm_le comm i t) h),
    fun h ↦ le_lastComm le_rfl h⟩

/-- Penultimate double delay `D_i^t` (`LDQN.tex:94`), guarded when `lastComm comm i t = 0`
(so `t - D_i^t` does not collapse to `0` when no positive-step communication has occurred). -/
noncomputable def doubleDelay {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) : ℕ :=
  if lastComm comm i t = 0 then t + 1 else t - lastComm comm i (lastComm comm i t - 1)

/-- Definitional unfolding of `doubleDelay`. -/
lemma doubleDelay_def {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    doubleDelay comm i t =
      if lastComm comm i t = 0 then t + 1
      else t - lastComm comm i (lastComm comm i t - 1) := rfl

/-- When `1 ≤ lastComm comm i t`, `doubleDelay comm i t` equals
`t - lastComm comm i (lastComm comm i t - 1)`. -/
lemma doubleDelay_of_lastComm_pos {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {t : ℕ}
    (ht : 1 ≤ lastComm comm i t) :
    doubleDelay comm i t = t - lastComm comm i (lastComm comm i t - 1) := by
  rw [doubleDelay_def, ite_eq_right (Nat.ne_of_gt ht)]

/-- Recursive formula `D_i^t = d_i^t + d_i^{t - d_i^t - 1} + 1` once `1 ≤ lastComm comm i t`
(`LDQN.tex:94`). -/
lemma doubleDelay_eq_delay_add_delay_add_one {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    {t : ℕ} (ht : 1 ≤ lastComm comm i t) :
    doubleDelay comm i t = delay comm i t + delay comm i (t - delay comm i t - 1) + 1 := by
  rw [doubleDelay_of_lastComm_pos ht, sub_delay_eq_lastComm, delay_def, delay_def]
  have hle1 : lastComm comm i t ≤ t := lastComm_le comm i t
  have hle2 : lastComm comm i (lastComm comm i t - 1) ≤ lastComm comm i t - 1 :=
    lastComm_le comm i _
  omega

/-- Once `1 ≤ lastComm comm i t`, the delay is strictly less than the double delay. -/
lemma delay_lt_doubleDelay {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {t : ℕ}
    (ht : 1 ≤ lastComm comm i t) : delay comm i t < doubleDelay comm i t := by
  rw [doubleDelay_eq_delay_add_delay_add_one ht]
  omega

/-- Once `1 ≤ lastComm comm i t`, `t - D_i^t` is the penultimate communication time
`lastComm comm i (lastComm comm i t - 1)`. -/
lemma sub_doubleDelay_eq_lastComm {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n} {t : ℕ}
    (ht : 1 ≤ lastComm comm i t) :
    t - doubleDelay comm i t = lastComm comm i (lastComm comm i t - 1) := by
  rw [doubleDelay_of_lastComm_pos ht]
  have hle1 : lastComm comm i t ≤ t := lastComm_le comm i t
  have hle2 : lastComm comm i (lastComm comm i t - 1) ≤ lastComm comm i t - 1 :=
    lastComm_le comm i _
  omega

/-- The penultimate communication timestamp `t ↦ t - D_i^t` is monotone in `t`. -/
lemma monotone_sub_doubleDelay {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) :
    Monotone (fun t ↦ t - doubleDelay comm i t) := by
  intro s t hst
  dsimp only
  rcases Nat.eq_zero_or_pos (lastComm comm i s) with hs0 | hspos
  · have hsub0 : s - doubleDelay comm i s = 0 := by
      rw [doubleDelay_def, ite_eq_left hs0]
      omega
    rw [hsub0]
    exact Nat.zero_le _
  · have htpos : 1 ≤ lastComm comm i t :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hspos (monotone_lastComm comm i hst))
    rw [sub_doubleDelay_eq_lastComm hspos, sub_doubleDelay_eq_lastComm htpos]
    exact monotone_lastComm comm i (Nat.sub_le_sub_right (monotone_lastComm comm i hst) 1)

end CommunicationAndDelays

section Epochs

/-- Worker `i` performs at least two updates in the closed interval `[a, b]` (`LDQN.tex:236`). -/
def HasTwoUpdatesIn {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (a b : ℕ) : Prop :=
  ∃ s₁ ∈ Set.Icc a b, ∃ s₂ ∈ Set.Icc a b, s₁ < s₂ ∧ comm i s₁ ∧ comm i s₂

/-- Definitional unfolding of `HasTwoUpdatesIn`. -/
lemma hasTwoUpdatesIn_def {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (a b : ℕ) :
    HasTwoUpdatesIn comm i a b =
      (∃ s₁ ∈ Set.Icc a b, ∃ s₂ ∈ Set.Icc a b, s₁ < s₂ ∧ comm i s₁ ∧ comm i s₂) := rfl

/-- Logical characterization of `HasTwoUpdatesIn`. -/
@[simp, grind =]
lemma hasTwoUpdatesIn_iff {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (a b : ℕ) :
    HasTwoUpdatesIn comm i a b ↔
      ∃ s₁ ∈ Set.Icc a b, ∃ s₂ ∈ Set.Icc a b, s₁ < s₂ ∧ comm i s₁ ∧ comm i s₂ := Iff.rfl

/-- Under `comm i 0`, worker `i` makes at least two updates in `[a, t]` iff `1 ≤ lastComm comm i t`
and `a ≤ lastComm comm i (lastComm comm i t - 1)`. -/
lemma hasTwoUpdatesIn_iff_lastComm {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    (h0 : comm i 0) (a t : ℕ) :
    HasTwoUpdatesIn comm i a t ↔
      1 ≤ lastComm comm i t ∧ a ≤ lastComm comm i (lastComm comm i t - 1) := by
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, hlt, hc₁, hc₂⟩
    have hs₂_le : s₂ ≤ lastComm comm i t := le_lastComm hs₂.2 hc₂
    have hpos : 1 ≤ lastComm comm i t := by omega
    have hs₁_le_pred : s₁ ≤ lastComm comm i t - 1 := by omega
    have hs₁_le : s₁ ≤ lastComm comm i (lastComm comm i t - 1) :=
      le_lastComm hs₁_le_pred hc₁
    exact ⟨hpos, hs₁.1.trans hs₁_le⟩
  · rintro ⟨hpos, ha⟩
    refine ⟨lastComm comm i (lastComm comm i t - 1), ⟨ha, ?_⟩, lastComm comm i t, ⟨?_, ?_⟩, ?_,
      comm_lastComm h0 _, comm_lastComm h0 _⟩
    · exact (lastComm_le comm i _).trans ((Nat.sub_le _ _).trans (lastComm_le comm i t))
    · exact ha.trans ((lastComm_le comm i _).trans (Nat.sub_le _ _))
    · exact lastComm_le comm i t
    · exact Nat.lt_of_le_pred hpos (lastComm_le comm i _)

/-- Under `comm i 0`, worker `i` makes at least two updates in `[a, t]` iff
`1 ≤ lastComm comm i t` and `a ≤ t - doubleDelay comm i t` (`LDQN.tex:234–236`). -/
lemma hasTwoUpdatesIn_iff_sub_doubleDelay {n : ℕ} {comm : Fin n → ℕ → Prop} {i : Fin n}
    (h0 : comm i 0) (a t : ℕ) :
    HasTwoUpdatesIn comm i a t ↔
      1 ≤ lastComm comm i t ∧ a ≤ t - doubleDelay comm i t := by
  rw [hasTwoUpdatesIn_iff_lastComm h0]
  constructor
  · rintro ⟨hpos, ha⟩
    exact ⟨hpos, by rwa [sub_doubleDelay_eq_lastComm hpos]⟩
  · rintro ⟨hpos, ha⟩
    exact ⟨hpos, by rwa [← sub_doubleDelay_eq_lastComm hpos]⟩

/-- Every worker communicates infinitely often with the master. -/
def HasInfiniteComm {n : ℕ} (comm : Fin n → ℕ → Prop) : Prop :=
  ∀ t₀ i, ∃ t > t₀, comm i t

/-- Definitional unfolding of `HasInfiniteComm`. -/
lemma hasInfiniteComm_def {n : ℕ} (comm : Fin n → ℕ → Prop) :
    HasInfiniteComm comm = (∀ t₀ i, ∃ t > t₀, comm i t) := rfl

/-- Logical characterization of `HasInfiniteComm`. -/
@[simp, grind =]
lemma hasInfiniteComm_iff {n : ℕ} (comm : Fin n → ℕ → Prop) :
    HasInfiniteComm comm ↔ ∀ t₀ i, ∃ t > t₀, comm i t := Iff.rfl

/-- Recursive epoch times `E_m` (`LDQN.tex:230–235`), with `E_0 = E_1 = 0` and
`E_{m+1} = min {t | ∀ i, 1 ≤ T_i(t) ∧ E_m ≤ t - D_i^t}` for `m ≥ 1`. -/
noncomputable def epoch {n : ℕ} (comm : Fin n → ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => by
    classical
    exact if h : ∃ t, ∀ i, 1 ≤ lastComm comm i t ∧
        epoch comm (m + 1) ≤ lastComm comm i (lastComm comm i t - 1)
      then Nat.find h
      else 0

/-- Base value `E_0 = 0` for `epoch`. -/
@[simp, grind =]
lemma epoch_zero {n : ℕ} (comm : Fin n → ℕ → Prop) : epoch comm 0 = 0 := rfl

/-- Initial epoch `E_1 = 0` (`LDQN.tex:230`). -/
@[simp, grind =]
lemma epoch_one {n : ℕ} (comm : Fin n → ℕ → Prop) : epoch comm 1 = 0 := rfl

private lemma epoch_add_two_def {n : ℕ} (comm : Fin n → ℕ → Prop) (m : ℕ) :
    epoch comm (m + 2) =
      by
        classical
        exact if h : ∃ t, ∀ i, 1 ≤ lastComm comm i t ∧
            epoch comm (m + 1) ≤ lastComm comm i (lastComm comm i t - 1)
          then Nat.find h
          else 0 := rfl

/-- Under `∀ i, comm i 0` and `HasInfiniteComm comm`, for every `m` there exists a time `t`
at which every worker has achieved at least two updates since `epoch comm m`. -/
lemma exists_epoch_succ {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) (m : ℕ) :
    ∃ t, ∀ i, 1 ≤ lastComm comm i t ∧
      epoch comm m ≤ lastComm comm i (lastComm comm i t - 1) := by
  have hchoose : ∀ i : Fin n, ∃ s₁ s₂, epoch comm m ≤ s₁ ∧ s₁ < s₂ ∧ comm i s₁ ∧ comm i s₂ := by
    intro i
    obtain ⟨s₁, hs₁, hc₁⟩ := hinf (epoch comm m) i
    obtain ⟨s₂, hs₂, hc₂⟩ := hinf s₁ i
    exact ⟨s₁, s₂, hs₁.le, hs₂, hc₁, hc₂⟩
  choose s₁ s₂ hs₁ hlt hc₁ hc₂ using hchoose
  refine ⟨Finset.univ.sup s₂, fun i ↦ (hasTwoUpdatesIn_iff_lastComm (h0 i) _ _).mp ?_⟩
  have hle₂ : s₂ i ≤ Finset.univ.sup s₂ := Finset.le_sup (Finset.mem_univ i)
  exact ⟨s₁ i, ⟨hs₁ i, (hlt i).le.trans hle₂⟩, s₂ i, ⟨(hs₁ i).trans (hlt i).le, hle₂⟩,
    hlt i, hc₁ i, hc₂ i⟩

/-- Every worker satisfies `1 ≤ lastComm` and `epoch comm m ≤ lastComm (lastComm - 1)`
at time `epoch comm (m + 1)` for `m ≥ 1`. -/
lemma epoch_succ_spec_lastComm {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    1 ≤ lastComm comm i (epoch comm (m + 1)) ∧
      epoch comm m ≤ lastComm comm i (lastComm comm i (epoch comm (m + 1)) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  classical
  have h : ∃ t, ∀ j, 1 ≤ lastComm comm j t ∧
      epoch comm (k + 1) ≤ lastComm comm j (lastComm comm j t - 1) :=
    exists_epoch_succ h0 hinf (k + 1)
  have heq : epoch comm (k + 2) = Nat.find h := by
    rw [epoch_add_two_def, dite_eq_left h]
  simpa only [heq] using Nat.find_spec h i

/-- At epoch `epoch comm (m + 1)` (`m ≥ 1`), every worker satisfies `1 ≤ lastComm` and
`epoch comm m ≤ epoch comm (m + 1) - doubleDelay comm i (epoch comm (m + 1))` (`LDQN.tex:234`). -/
lemma epoch_succ_spec {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    1 ≤ lastComm comm i (epoch comm (m + 1)) ∧
      epoch comm m ≤ epoch comm (m + 1) - doubleDelay comm i (epoch comm (m + 1)) := by
  have hspec := epoch_succ_spec_lastComm h0 hinf hm i
  exact ⟨hspec.1, by rw [sub_doubleDelay_eq_lastComm hspec.1]; exact hspec.2⟩

/-- At epoch `epoch comm (m + 1)` (`m ≥ 1`), every worker has made at least two updates in
`[epoch comm m, epoch comm (m + 1)]` (`LDQN.tex:236`). -/
lemma hasTwoUpdatesIn_epoch_succ {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    HasTwoUpdatesIn comm i (epoch comm m) (epoch comm (m + 1)) :=
  (hasTwoUpdatesIn_iff_lastComm (h0 i) _ _).mpr (epoch_succ_spec_lastComm h0 hinf hm i)

/-- Minimality of `epoch comm (m + 1)` (`m ≥ 1`) in terms of `lastComm`. -/
lemma le_epoch_succ {n : ℕ} {comm : Fin n → ℕ → Prop} {m t : ℕ} (hm : 1 ≤ m)
    (ht : ∀ i, 1 ≤ lastComm comm i t ∧
      epoch comm m ≤ lastComm comm i (lastComm comm i t - 1)) :
    epoch comm (m + 1) ≤ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  classical
  have h : ∃ s, ∀ i, 1 ≤ lastComm comm i s ∧
      epoch comm (k + 1) ≤ lastComm comm i (lastComm comm i s - 1) := ⟨t, ht⟩
  have heq : epoch comm (k + 2) = Nat.find h := by
    rw [epoch_add_two_def, dite_eq_left h]
  rw [heq]
  exact Nat.find_min' h ht

/-- Minimality of `epoch comm (m + 1)` (`m ≥ 1`) in terms of `t - doubleDelay`. -/
lemma le_epoch_succ_of_sub_doubleDelay {n : ℕ} {comm : Fin n → ℕ → Prop} {m t : ℕ} (hm : 1 ≤ m)
    (ht : ∀ i, 1 ≤ lastComm comm i t ∧ epoch comm m ≤ t - doubleDelay comm i t) :
    epoch comm (m + 1) ≤ t :=
  le_epoch_succ hm fun i ↦
    ⟨(ht i).1, by rw [← sub_doubleDelay_eq_lastComm (ht i).1]; exact (ht i).2⟩

/-- Minimality of `epoch comm (m + 1)` (`m ≥ 1`) in terms of `HasTwoUpdatesIn`. -/
lemma le_epoch_succ_of_hasTwoUpdatesIn {n : ℕ} {comm : Fin n → ℕ → Prop}
    (h0 : ∀ i, comm i 0) {m t : ℕ} (hm : 1 ≤ m)
    (ht : ∀ i, HasTwoUpdatesIn comm i (epoch comm m) t) :
    epoch comm (m + 1) ≤ t :=
  le_epoch_succ hm fun i ↦ (hasTwoUpdatesIn_iff_lastComm (h0 i) _ _).mp (ht i)

/-- For `n > 0`, epochs are strictly increasing for `m ≥ 1`. -/
lemma strictMono_epoch_of_pos {n : ℕ} {comm : Fin n → ℕ → Prop} (hn : 0 < n)
    (h0 : ∀ i, comm i 0) (hinf : HasInfiniteComm comm) :
    ∀ ⦃m : ℕ⦄, 1 ≤ m → epoch comm m < epoch comm (m + 1) := by
  intro m hm
  let i₀ : Fin n := ⟨0, hn⟩
  have hspec := epoch_succ_spec_lastComm h0 hinf hm i₀
  have h1 : lastComm comm i₀ (lastComm comm i₀ (epoch comm (m + 1)) - 1) ≤
      lastComm comm i₀ (epoch comm (m + 1)) - 1 := lastComm_le comm i₀ _
  have h2 : lastComm comm i₀ (epoch comm (m + 1)) ≤ epoch comm (m + 1) :=
    lastComm_le comm i₀ _
  have hpos : 1 ≤ lastComm comm i₀ (epoch comm (m + 1)) := hspec.1
  have hlt : epoch comm m ≤ lastComm comm i₀ (lastComm comm i₀ (epoch comm (m + 1)) - 1) :=
    hspec.2
  omega

private lemma epoch_eq_zero_of_zero {comm : Fin 0 → ℕ → Prop} (k : ℕ) : epoch comm k = 0 := by
  rcases k with _ | _ | k
  · exact epoch_zero comm
  · exact epoch_one comm
  · exact Nat.le_zero.mp (le_epoch_succ (Nat.succ_pos k) fun i ↦ Fin.elim0 i)

/-- `epoch comm` is monotone on `ℕ`. -/
lemma monotone_epoch {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) : Monotone (epoch comm) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases m with _ | m
  · simp [epoch_zero, epoch_one]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [epoch_eq_zero_of_zero, epoch_eq_zero_of_zero]
    · exact (strictMono_epoch_of_pos hn h0 hinf (Nat.succ_pos m)).le

end Epochs

section EpochProperties

/-- For `m ≥ 1` and `t ≥ E_{m+1}`, every worker has `1 ≤ T_i(t)` and `t - D_i^t ∈ [E_m, t)`
(`LDQN.tex:238`). -/
lemma sub_doubleDelay_mem_Ico {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m t : ℕ} (hm : 1 ≤ m) (ht : epoch comm (m + 1) ≤ t)
    (i : Fin n) :
    1 ≤ lastComm comm i t ∧ t - doubleDelay comm i t ∈ Set.Ico (epoch comm m) t := by
  have hspec := epoch_succ_spec h0 hinf hm i
  have hpos : 1 ≤ lastComm comm i t := hspec.1.trans (monotone_lastComm comm i ht)
  have hlo : epoch comm m ≤ t - doubleDelay comm i t :=
    hspec.2.trans (monotone_sub_doubleDelay comm i ht)
  have hhi : t - doubleDelay comm i t < t := by
    rw [sub_doubleDelay_eq_lastComm hpos]
    have h1 := lastComm_le comm i (lastComm comm i t - 1)
    have h2 := lastComm_le comm i t
    omega
  exact ⟨hpos, hlo, hhi⟩

/-- Bullet 1 of `LDQN.tex:238` specialized to `t ∈ [E_{m+1}, E_{m+2})`. -/
lemma sub_doubleDelay_mem_Ico_of_mem {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m t : ℕ} (hm : 1 ≤ m)
    (ht : t ∈ Set.Ico (epoch comm (m + 1)) (epoch comm (m + 2))) (i : Fin n) :
    1 ≤ lastComm comm i t ∧ t - doubleDelay comm i t ∈ Set.Ico (epoch comm m) t :=
  sub_doubleDelay_mem_Ico h0 hinf hm ht.1 i

/-- For `m ≥ 1` and `t ≥ E_{m+1}`, `t - d_i^t ∈ [E_m + 1, t]`. -/
lemma sub_delay_ge_epoch_add_one {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0)
    (hinf : HasInfiniteComm comm) {m t : ℕ} (hm : 1 ≤ m) (ht : epoch comm (m + 1) ≤ t)
    (i : Fin n) :
    epoch comm m + 1 ≤ t - delay comm i t ∧ t - delay comm i t ≤ t := by
  obtain ⟨hpos, hmem⟩ := sub_doubleDelay_mem_Ico h0 hinf hm ht i
  rw [sub_delay_eq_lastComm]
  have hlo := hmem.1
  rw [sub_doubleDelay_eq_lastComm hpos] at hlo
  have h1 := lastComm_le comm i (lastComm comm i t - 1)
  have h2 := lastComm_le comm i t
  exact ⟨by omega, h2⟩

/-- For any `t ≥ E_1 = 0`, `0 ≤ t - d_i^t ≤ t`. -/
lemma sub_delay_mem_Icc_epoch_one {n : ℕ} (comm : Fin n → ℕ → Prop) (i : Fin n) (t : ℕ) :
    epoch comm 1 ≤ t - delay comm i t ∧ t - delay comm i t ≤ t := by
  rw [epoch_one]
  exact ⟨Nat.zero_le _, Nat.sub_le t (delay comm i t)⟩

/-- Uniformly bounded delays imply that every worker communicates infinitely often. -/
lemma hasInfiniteComm_of_delay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {d : ℕ}
    (hd : ∀ i t, delay comm i t ≤ d) : HasInfiniteComm comm := by
  intro t₀ i
  have hdel := hd i (t₀ + d + 1)
  rw [delay_def] at hdel
  have hle : lastComm comm i (t₀ + d + 1) ≤ t₀ + d + 1 := lastComm_le comm i _
  have hgt : t₀ < lastComm comm i (t₀ + d + 1) := by omega
  have hpos : 1 ≤ lastComm comm i (t₀ + d + 1) := by omega
  exact ⟨lastComm comm i (t₀ + d + 1), hgt, comm_lastComm_of_pos hpos⟩

/-- Bullet 2 of `LDQN.tex:239`: under uniform delay bound `d_i^t ≤ d`,
`E_{m+1} - E_m ≤ 2d + 1` for all `m ≥ 1`. -/
lemma epoch_succ_sub_epoch_le {n : ℕ} {comm : Fin n → ℕ → Prop} {d : ℕ}
    (h0 : ∀ i, comm i 0) (hd : ∀ i t, delay comm i t ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    epoch comm (m + 1) - epoch comm m ≤ 2 * d + 1 := by
  let t : ℕ := epoch comm m + 2 * d + 1
  have htwo : ∀ i, HasTwoUpdatesIn comm i (epoch comm m) t := by
    intro i
    refine (hasTwoUpdatesIn_iff_lastComm (h0 i) _ _).mpr ?_
    have hdt := hd i t
    rw [delay_def] at hdt
    have hle1 : lastComm comm i t ≤ t := lastComm_le comm i t
    have hpos : 1 ≤ lastComm comm i t := by omega
    have hdu := hd i (lastComm comm i t - 1)
    rw [delay_def] at hdu
    have hle2 : lastComm comm i (lastComm comm i t - 1) ≤ lastComm comm i t - 1 :=
      lastComm_le comm i _
    exact ⟨hpos, by omega⟩
  have hle := le_epoch_succ_of_hasTwoUpdatesIn h0 hm htwo
  omega

/-- Sharp linear epoch bound `E_m ≤ (2d + 1)(m - 1)` for `m ≥ 1` under uniform delay bound `d`. -/
lemma epoch_le_mul_sub_one {n : ℕ} {comm : Fin n → ℕ → Prop} {d : ℕ}
    (h0 : ∀ i, comm i 0) (hd : ∀ i t, delay comm i t ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    epoch comm m ≤ (2 * d + 1) * (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp [epoch_one]
  | succ k hk ih =>
    have hdiff := epoch_succ_sub_epoch_le h0 hd hk
    calc
      epoch comm (k + 1) ≤ epoch comm k + (2 * d + 1) := by omega
      _ ≤ (2 * d + 1) * (k - 1) + (2 * d + 1) := Nat.add_le_add_right ih _
      _ = (2 * d + 1) * ((k - 1) + 1) := by ring
      _ = (2 * d + 1) * (k + 1 - 1) := by congr 1; omega

/-- Bullet 2 of `LDQN.tex:239`: under uniform delay bound `d_i^t ≤ d`, `E_m ≤ (2d + 1)m` for
all `m ≥ 1`. -/
lemma epoch_le_mul {n : ℕ} {comm : Fin n → ℕ → Prop} {d : ℕ}
    (h0 : ∀ i, comm i 0) (hd : ∀ i t, delay comm i t ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    epoch comm m ≤ (2 * d + 1) * m :=
  (epoch_le_mul_sub_one h0 hd hm).trans (Nat.mul_le_mul_left _ (Nat.sub_le m 1))

end EpochProperties

section AverageDelays

/-- Average communication delay `\bar{d}^t = (1 / n) ∑_{i=1}^n d_i^t` across `n` workers
(`LDQN.tex:240`). -/
noncomputable def avgDelay {n : ℕ} (comm : Fin n → ℕ → Prop) (t : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (delay comm i t : ℝ)

/-- Definitional unfolding of `avgDelay`. -/
lemma avgDelay_def {n : ℕ} (comm : Fin n → ℕ → Prop) (t : ℕ) :
    avgDelay comm t = (n : ℝ)⁻¹ * ∑ i : Fin n, (delay comm i t : ℝ) := rfl

/-- Under `∀ i, comm i 0`, the initial average delay at `t = 0` is `0`. -/
@[simp]
lemma avgDelay_zero {n : ℕ} {comm : Fin n → ℕ → Prop} (h0 : ∀ i, comm i 0) :
    avgDelay comm 0 = 0 := by
  simp [avgDelay_def, h0]

private lemma orderEmbOfFin_ge_val {S : Finset ℕ} (k : Fin S.card) :
    (k : ℕ) ≤ S.orderEmbOfFin rfl k := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < S.card := Nat.lt_of_succ_lt hm
    have hstep : S.orderEmbOfFin rfl ⟨m, hm'⟩ < S.orderEmbOfFin rfl ⟨m + 1, hm⟩ :=
      (S.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self m)
    have hih := ih hm'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hih hstep)

private lemma card_mul_sub_one_le_two_mul_sum {S : Finset ℕ} :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  have hsum_range : 2 * ∑ k ∈ Finset.range S.card, k = S.card * (S.card - 1) := by
    linarith [Finset.sum_range_id_mul_two S.card]
  have hsum_fin : ∑ k : Fin S.card, (k : ℕ) = ∑ k ∈ Finset.range S.card, k :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) S.card
  have hle_emb : ∑ k : Fin S.card, (k : ℕ) ≤ ∑ k : Fin S.card, S.orderEmbOfFin rfl k :=
    Finset.sum_le_sum fun k _ ↦ orderEmbOfFin_ge_val k
  have heq_emb : ∑ k : Fin S.card, S.orderEmbOfFin rfl k = ∑ x ∈ S, x := by
    calc
      ∑ k : Fin S.card, S.orderEmbOfFin rfl k
          = ∑ k : Fin S.card, (S.orderEmbOfFin rfl).toEmbedding k := rfl
      _ = ∑ x ∈ Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding, x :=
        (Finset.sum_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding (fun x ↦ x)).symm
      _ = ∑ x ∈ S, x := by rw [Finset.map_orderEmbOfFin_univ]
  omega

private lemma card_mul_sub_one_le_two_mul_sum_image {α : Type*}
    (A : Finset α) (f : α → ℕ) (hinj : Set.InjOn f A) :
    A.card * (A.card - 1) ≤ 2 * ∑ x ∈ A, f x := by
  classical
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ y ∈ A.image f, y = ∑ x ∈ A, f x := Finset.sum_image hinj
  have h := card_mul_sub_one_le_two_mul_sum (S := A.image f)
  rwa [hcard, hsum] at h

/-- When `lastComm · t` is injective on `Fin n` (`n > 0`), the average delay satisfies
`(n - 1) / 2 ≤ avgDelay comm t` (`LDQN.tex:240`). -/
lemma half_sub_one_le_avgDelay_of_injective {n : ℕ} {comm : Fin n → ℕ → Prop} {t : ℕ}
    (hn : 0 < n) (hinj : Function.Injective (fun i ↦ lastComm comm i t)) :
    ((n : ℝ) - 1) / 2 ≤ avgDelay comm t := by
  have hinj_del : Set.InjOn (fun i ↦ delay comm i t) (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    dsimp only at hij
    rw [delay_def, delay_def] at hij
    have hi := lastComm_le comm i t
    have hj := lastComm_le comm j t
    refine hinj ?_
    dsimp only
    omega
  have hnat := card_mul_sub_one_le_two_mul_sum_image Finset.univ (fun i ↦ delay comm i t) hinj_del
  rw [Finset.card_univ, Fintype.card_fin] at hnat
  have hreal : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * ∑ i : Fin n, (delay comm i t : ℝ) := by
    have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤ ((2 * ∑ i : Fin n, delay comm i t : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hn]
      simp
    rw [hsub] at hcast
    push_cast at hcast
    exact hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [avgDelay_def]
  calc
    ((n : ℝ) - 1) / 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      field_simp
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (delay comm i t : ℝ) := by
      gcongr
      linarith

/-- If at most one worker communicates per positive step `s ≥ 1` and at least `n - 1` workers
have `1 ≤ lastComm comm i t`, then `fun i ↦ lastComm comm i t` is injective. -/
lemma injective_lastComm_of_single_update {n : ℕ} {comm : Fin n → ℕ → Prop} {t : ℕ}
    (h0 : ∀ i, comm i 0) (huniq : ∀ s ≥ 1, ∀ i j, comm i s → comm j s → i = j)
    (hcard : n - 1 ≤ (Finset.univ.filter fun i ↦ 1 ≤ lastComm comm i t).card) :
    Function.Injective (fun i ↦ lastComm comm i t) := by
  intro i j heq
  dsimp only at heq
  rcases Nat.eq_zero_or_pos (lastComm comm i t) with hzero | hpos
  · by_contra hne
    have hi_not : i ∉ Finset.univ.filter (fun k ↦ 1 ≤ lastComm comm k t) := by
      simp [hzero]
    have hj_not : j ∉ Finset.univ.filter (fun k ↦ 1 ≤ lastComm comm k t) := by
      simp [← heq, hzero]
    have hsub : Finset.univ.filter (fun k ↦ 1 ≤ lastComm comm k t) ⊆
        (Finset.univ \ {i, j} : Finset (Fin n)) := by
      intro k hk
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hki ↦ hi_not (hki ▸ hk), fun hkj ↦ hj_not (hkj ▸ hk)⟩
    have hle := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    have hcard_sdiff : ((Finset.univ \ {i, j} : Finset (Fin n))).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hpair]
    have hn2 : 2 ≤ n := by
      have hsub_pair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      simpa [hpair] using Finset.card_le_card hsub_pair
    omega
  · exact huniq (lastComm comm i t) hpos i j (comm_lastComm (h0 i) t)
      (heq ▸ comm_lastComm (h0 j) t)

/-- If at most one worker communicates per positive step and at least `n - 1` workers have
updated since `t = 0` (`n > 0`), then `(n - 1) / 2 ≤ avgDelay comm t`. -/
lemma half_sub_one_le_avgDelay_of_single_update {n : ℕ} {comm : Fin n → ℕ → Prop} {t : ℕ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ s ≥ 1, ∀ i j, comm i s → comm j s → i = j)
    (hcard : n - 1 ≤ (Finset.univ.filter fun i ↦ 1 ≤ lastComm comm i t).card) :
    ((n : ℝ) - 1) / 2 ≤ avgDelay comm t :=
  half_sub_one_le_avgDelay_of_injective hn
    (injective_lastComm_of_single_update h0 huniq hcard)

/-- For all `t ≥ epoch comm 2` (`n > 0`), if at most one worker communicates per positive step,
then `(n - 1) / 2 ≤ avgDelay comm t` (`LDQN.tex:240`). -/
lemma half_sub_one_le_avgDelay_of_ge_epoch_two {n : ℕ} {comm : Fin n → ℕ → Prop} {t : ℕ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0) (hinf : HasInfiniteComm comm)
    (huniq : ∀ s ≥ 1, ∀ i j, comm i s → comm j s → i = j)
    (ht : epoch comm 2 ≤ t) :
    ((n : ℝ) - 1) / 2 ≤ avgDelay comm t := by
  have hfilt : (Finset.univ.filter fun i ↦ 1 ≤ lastComm comm i t) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (epoch_succ_spec h0 hinf (m := 1) le_rfl i).1.trans (monotone_lastComm comm i ht)
  refine half_sub_one_le_avgDelay_of_single_update hn h0 huniq ?_
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_le n 1

/-- If at most one worker communicates per positive step and `avgDelay comm t ≤ (n - 1) / 2 + dbar`
with `dbar ≥ 0`, then every delay satisfies `d_i^t ≤ n * (dbar + 1) - 1` (`LDQN.tex:240`). -/
lemma delay_le_of_avgDelay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {dbar : ℝ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ t ≥ 1, ∀ i j, comm i t → comm j t → i = j)
    (hdbar : 0 ≤ dbar) (havg : ∀ t, avgDelay comm t ≤ ((n : ℝ) - 1) / 2 + dbar)
    (i : Fin n) (t : ℕ) :
    (delay comm i t : ℝ) ≤ (n : ℝ) * (dbar + 1) - 1 := by
  let A : Finset (Fin n) := Finset.univ.filter fun j ↦ lastComm comm i t < lastComm comm j t
  let B : Finset (Fin n) := Finset.univ.filter fun j ↦ lastComm comm j t ≤ lastComm comm i t
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have h1 := (Finset.mem_filter.mp hjA).2
    have h2 := (Finset.mem_filter.mp hjB).2
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext j
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (lastComm comm i t) (lastComm comm j t)
  have hcard_sum : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hiB : i ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_rfl
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hiB⟩
  have hA_lt : A.card < n := by omega
  have hsum_part : ∑ j : Fin n, delay comm j t =
      (∑ j ∈ A, delay comm j t) + (∑ j ∈ B, delay comm j t) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hinj_A : Set.InjOn (fun j ↦ delay comm j t) A := by
    intro j₁ hj₁ j₂ hj₂ hij
    dsimp only at hij
    have hlt₁ := (Finset.mem_filter.mp hj₁).2
    have hlt₂ := (Finset.mem_filter.mp hj₂).2
    have hpos₁ : 1 ≤ lastComm comm j₁ t := by omega
    rw [delay_def, delay_def] at hij
    have hle₁ := lastComm_le comm j₁ t
    have hle₂ := lastComm_le comm j₂ t
    have hlast_eq : lastComm comm j₁ t = lastComm comm j₂ t := by omega
    exact huniq (lastComm comm j₁ t) hpos₁ j₁ j₂ (comm_lastComm (h0 j₁) t)
      (hlast_eq ▸ comm_lastComm (h0 j₂) t)
  have hA_bound : A.card * (A.card - 1) ≤ 2 * ∑ j ∈ A, delay comm j t :=
    card_mul_sub_one_le_two_mul_sum_image A (fun j ↦ delay comm j t) hinj_A
  have hB_bound : B.card * delay comm i t ≤ ∑ j ∈ B, delay comm j t := by
    calc
      B.card * delay comm i t = ∑ _j ∈ B, delay comm i t := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ B, delay comm j t := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle := (Finset.mem_filter.mp hj).2
        have hle := lastComm_le comm i t
        rw [delay_def, delay_def]
        omega
  have hnat_ineq : 2 * (n - A.card) * delay comm i t + A.card * (A.card - 1) ≤
      2 * ∑ j : Fin n, delay comm j t := by
    have hB_eq : B.card = n - A.card := by omega
    rw [hB_eq] at hB_bound
    calc
      2 * (n - A.card) * delay comm i t + A.card * (A.card - 1)
          = 2 * ((n - A.card) * delay comm i t) + A.card * (A.card - 1) := by ring
      _ ≤ 2 * (∑ j ∈ B, delay comm j t) + 2 * (∑ j ∈ A, delay comm j t) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hB_bound) hA_bound
      _ = 2 * ∑ j : Fin n, delay comm j t := by rw [hsum_part]; ring
  have havg_sum : ∑ j : Fin n, (delay comm j t : ℝ) ≤
      (n : ℝ) * (((n : ℝ) - 1) / 2 + dbar) := by
    have ht := havg t
    rw [avgDelay_def] at ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      ∑ j : Fin n, (delay comm j t : ℝ) =
          (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (delay comm j t : ℝ)) := by
        field_simp
      _ ≤ (n : ℝ) * (((n : ℝ) - 1) / 2 + dbar) := by gcongr
  set a : ℝ := (A.card : ℝ)
  set d₀ : ℝ := (delay comm i t : ℝ)
  have ha_nonneg : 0 ≤ a := Nat.cast_nonneg _
  have hna_ge_one : (1 : ℝ) ≤ (n : ℝ) - a := by
    have h : 1 ≤ n - A.card := by omega
    have hcast : ((1 : ℕ) : ℝ) ≤ ((n - A.card : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_one, Nat.cast_sub hA_lt.le] at hcast
    exact hcast
  have ha_le_n_sub_one : a ≤ (n : ℝ) - 1 := by linarith
  have hA_cast : ((A.card * (A.card - 1) : ℕ) : ℝ) = a * (a - 1) := by
    rcases Nat.eq_zero_or_pos A.card with h0A | hposA
    · simp [a, h0A]
    · rw [Nat.cast_mul, Nat.cast_sub hposA]
      simp [a]
  have hreal_ineq : 2 * ((n : ℝ) - a) * d₀ + a * (a - 1) ≤
      (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * dbar := by
    have hcast : ((2 * (n - A.card) * delay comm i t + A.card * (A.card - 1) : ℕ) : ℝ) ≤
        ((2 * ∑ j : Fin n, delay comm j t : ℕ) : ℝ) := Nat.cast_le.mpr hnat_ineq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hA_lt.le, hA_cast] at hcast
    have hsum_cast : ((2 * ∑ j : Fin n, delay comm j t : ℕ) : ℝ) =
        2 * ∑ j : Fin n, (delay comm j t : ℝ) := by push_cast; ring
    rw [hsum_cast] at hcast
    change 2 * ((n : ℝ) - a) * d₀ + a * (a - 1) ≤ 2 * ∑ j : Fin n, (delay comm j t : ℝ) at hcast
    linarith
  have hfactor : (n : ℝ) * ((n : ℝ) - 1) - a * (a - 1) = ((n : ℝ) - a) * ((n : ℝ) + a - 1) := by
    ring
  have hmul_div : 2 * ((n : ℝ) - a) * d₀ ≤
      ((n : ℝ) - a) * ((n : ℝ) + a - 1) + 2 * (n : ℝ) * dbar := by
    linarith
  have hna_pos : 0 < (n : ℝ) - a := by linarith
  have hd₀_bound : d₀ ≤ ((n : ℝ) + a - 1) / 2 + (n : ℝ) / ((n : ℝ) - a) * dbar := by
    have hdiv : 2 * ((n : ℝ) - a) * d₀ / (2 * ((n : ℝ) - a)) ≤
        (((n : ℝ) - a) * ((n : ℝ) + a - 1) + 2 * (n : ℝ) * dbar) / (2 * ((n : ℝ) - a)) :=
      div_le_div_of_nonneg_right hmul_div (by linarith)
    have hlhs : 2 * ((n : ℝ) - a) * d₀ / (2 * ((n : ℝ) - a)) = d₀ := by field_simp
    have hrhs : (((n : ℝ) - a) * ((n : ℝ) + a - 1) + 2 * (n : ℝ) * dbar) /
        (2 * ((n : ℝ) - a)) = ((n : ℝ) + a - 1) / 2 + (n : ℝ) / ((n : ℝ) - a) * dbar := by
      field_simp
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hterm1 : ((n : ℝ) + a - 1) / 2 ≤ (n : ℝ) - 1 := by linarith
  have hterm2 : (n : ℝ) / ((n : ℝ) - a) * dbar ≤ (n : ℝ) * dbar := by
    have hfrac : (n : ℝ) / ((n : ℝ) - a) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hna_pos]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_right hfrac hdbar
  linarith

private lemma delay_le_floor_of_avgDelay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {dbar : ℝ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ t ≥ 1, ∀ i j, comm i t → comm j t → i = j)
    (hdbar : 0 ≤ dbar) (havg : ∀ t, avgDelay comm t ≤ ((n : ℝ) - 1) / 2 + dbar)
    (i : Fin n) (t : ℕ) :
    delay comm i t ≤ Nat.floor ((n : ℝ) * (dbar + 1) - 1) :=
  Nat.le_floor (delay_le_of_avgDelay_le hn h0 huniq hdbar havg i t)

/-- If at most one worker communicates per positive step and the average delay is bounded by
`(n - 1) / 2 + dbar`, then every worker communicates infinitely often. -/
lemma hasInfiniteComm_of_avgDelay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {dbar : ℝ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ t ≥ 1, ∀ i j, comm i t → comm j t → i = j)
    (hdbar : 0 ≤ dbar) (havg : ∀ t, avgDelay comm t ≤ ((n : ℝ) - 1) / 2 + dbar) :
    HasInfiniteComm comm :=
  hasInfiniteComm_of_delay_le (delay_le_floor_of_avgDelay_le hn h0 huniq hdbar havg)

private lemma floor_bound_le {n : ℕ} {dbar : ℝ} (hn : 0 < n) (hdbar : 0 ≤ dbar) :
    (Nat.floor ((n : ℝ) * (dbar + 1) - 1) : ℝ) ≤ (n : ℝ) * (dbar + 1) - 1 := by
  have hbound_nonneg : 0 ≤ (n : ℝ) * (dbar + 1) - 1 := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  exact Nat.floor_le hbound_nonneg

/-- Under the average-delay bound `avgDelay comm t ≤ (n - 1) / 2 + dbar`, consecutive epochs
satisfy `E_{m+1} - E_m ≤ 2 * n * (dbar + 1)` for all `m ≥ 1` (`LDQN.tex:240`). -/
lemma epoch_succ_sub_epoch_le_of_avgDelay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {dbar : ℝ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ t ≥ 1, ∀ i j, comm i t → comm j t → i = j)
    (hdbar : 0 ≤ dbar) (havg : ∀ t, avgDelay comm t ≤ ((n : ℝ) - 1) / 2 + dbar)
    {m : ℕ} (hm : 1 ≤ m) :
    (epoch comm (m + 1) - epoch comm m : ℝ) ≤ 2 * (n : ℝ) * (dbar + 1) := by
  let d : ℕ := Nat.floor ((n : ℝ) * (dbar + 1) - 1)
  have hd : ∀ i t, delay comm i t ≤ d :=
    delay_le_floor_of_avgDelay_le hn h0 huniq hdbar havg
  have hdiff : epoch comm (m + 1) - epoch comm m ≤ 2 * d + 1 :=
    epoch_succ_sub_epoch_le h0 hd hm
  have hmono : epoch comm m ≤ epoch comm (m + 1) :=
    monotone_epoch h0 (hasInfiniteComm_of_delay_le hd) (Nat.le_succ m)
  have hreal_diff : (epoch comm (m + 1) : ℝ) - (epoch comm m : ℝ) ≤ 2 * (d : ℝ) + 1 := by
    have hcast : ((epoch comm (m + 1) - epoch comm m : ℕ) : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdiff
    rw [Nat.cast_sub hmono] at hcast
    push_cast at hcast
    exact hcast
  have hd_le : (d : ℝ) ≤ (n : ℝ) * (dbar + 1) - 1 := floor_bound_le hn hdbar
  linarith

/-- Bullet 3 of `LDQN.tex:240`: under `avgDelay comm t ≤ (n - 1) / 2 + dbar`,
`E_m ≤ 4 * n * (dbar + 1) * m` for all `m ≥ 1`. -/
lemma epoch_le_of_avgDelay_le {n : ℕ} {comm : Fin n → ℕ → Prop} {dbar : ℝ}
    (hn : 0 < n) (h0 : ∀ i, comm i 0)
    (huniq : ∀ t ≥ 1, ∀ i j, comm i t → comm j t → i = j)
    (hdbar : 0 ≤ dbar) (havg : ∀ t, avgDelay comm t ≤ ((n : ℝ) - 1) / 2 + dbar)
    {m : ℕ} (hm : 1 ≤ m) :
    (epoch comm m : ℝ) ≤ 4 * (n : ℝ) * (dbar + 1) * (m : ℝ) := by
  let d : ℕ := Nat.floor ((n : ℝ) * (dbar + 1) - 1)
  have hd : ∀ i t, delay comm i t ≤ d :=
    delay_le_floor_of_avgDelay_le hn h0 huniq hdbar havg
  have hmul := epoch_le_mul h0 hd hm
  have hcast : (epoch comm m : ℝ) ≤ (2 * (d : ℝ) + 1) * (m : ℝ) := by
    have h : ((epoch comm m : ℕ) : ℝ) ≤ (((2 * d + 1) * m : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    push_cast at h
    exact h
  have hd_le : (d : ℝ) ≤ (n : ℝ) * (dbar + 1) - 1 := floor_bound_le hn hdbar
  have h2d : 2 * (d : ℝ) + 1 ≤ 4 * (n : ℝ) * (dbar + 1) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  calc
    (epoch comm m : ℝ) ≤ (2 * (d : ℝ) + 1) * (m : ℝ) := hcast
    _ ≤ (4 * (n : ℝ) * (dbar + 1)) * (m : ℝ) := by gcongr
    _ = 4 * (n : ℝ) * (dbar + 1) * (m : ℝ) := by ring

end AverageDelays

end Papers.arxiv_2108_09365
