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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# System Model, Age-of-Information Dynamics, and Interval Structure

This module formalizes Section II (*System Model and Problem Formulation*) and the general
$N$-user interval definitions and Lemma 1 of Section III (*Performance Analysis*) from
arXiv:2109.12353v2:

- Downlink adversarial binary erasure channel states (`ChannelState`, `ChannelEnv`).
- Slot-level scheduling policies (`Schedule`), successful packet delivery (`IsServed`),
  last reception slot (`lastPacketTimestamp`), and Age-of-Information (`age`) evolution
  $h_i(t) = t - t_i(t)$.
- Total AoI objective function $\mathrm{AoI}(T) = \sum_{t=1}^T \sum_{i=1}^N h_i(t)$ (Eq. (1))
  and the competitive ratio metric $\eta^\pi$ (Eq. (2)).
- The online greedy policy **Max-Age with CSIT (`MA-CSIT`)** (`IsMACSITSchedule`),
  the offline clairvoyant optimal policy **`OPT`** (`IsOfflineOptimal`), and the baseline
  **Max-Age (`MA`)** policy without CSIT (`IsMaxAgeNoCSITSchedule`).
- Descending age rank (`IsMaxAgeUserAt`), **Definition 1 (Interval)** (`MACSITInterval`),
  interval-indexed age trajectories $h_k^{i,t}$ and $o_k^{i,t}$, interval AoI costs
  $C_{\textsf{MA-CSIT}}(I_i)$ and $C_{\textsf{OPT}}(I_i)$, and **Lemma 1**
  (`lemma1_max_age_diff_const`), showing that for the Max-age user of an interval, the age
  difference $h_u^{i,t} - o_u^{i,t}$ remains constant throughout the interval.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Section II: Adversarial Channel Model and Age-of-Information Evolution -/

/-- Downlink binary erasure channel state for a user at a given time slot
(Section II, p. 1: either $\textsf{Good}$ or $\textsf{Bad}$ as chosen by the adversary). -/
inductive ChannelState : Type
  | bad : ChannelState
  | good : ChannelState
  deriving DecidableEq, Repr, Inhabited

/-- An adversarial channel state sequence $\sigma$ for $N$ users over slotted time
$t \in \mathbb{N}$. -/
abbrev ChannelEnv (N : ℕ) : Type := ℕ → Fin N → ChannelState

/-- A single-transmitter downlink schedule selecting at most one user per time slot
$t \in \mathbb{N}$. -/
abbrev Schedule (N : ℕ) : Type := ℕ → Option (Fin N)

/-- User $u$ successfully receives a fresh packet from the base station at time slot $t$ under
channel state sequence $\sigma$ and schedule $\pi$ iff $\pi$ schedules $u$ at slot $t$ and
user $u$'s channel is in the $\textsf{Good}$ state (Section II, p. 1). -/
def IsServed {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (t : ℕ) (u : Fin N) : Prop :=
  π t = some u ∧ σ t u = ChannelState.good

/-- Scoped decidability instance for `IsServed`. -/
scoped instance instDecidableIsServed {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (t : ℕ) (u : Fin N) : Decidable (IsServed σ π t u) :=
  inferInstanceAs (Decidable (π t = some u ∧ σ t u = ChannelState.good))

theorem isServed_iff {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (t : ℕ) (u : Fin N) :
    IsServed σ π t u ↔ π t = some u ∧ σ t u = ChannelState.good :=
  Iff.rfl

/-- At most one user can be served at any time slot $t$. -/
theorem isServed_unique {N : ℕ} {σ : ChannelEnv N} {π : Schedule N} {t : ℕ} {u₁ u₂ : Fin N}
    (h₁ : IsServed σ π t u₁) (h₂ : IsServed σ π t u₂) : u₁ = u₂ := by
  have hEq : some u₁ = some u₂ := h₁.1.symm.trans h₂.1
  exact Option.some.inj hEq

/-- No scheduling policy can successfully serve user $u$ at slot $t$ when $u$'s channel is
$\textsf{Bad}$. -/
theorem not_isServed_of_bad {N : ℕ} {σ : ChannelEnv N} {π : Schedule N} {t : ℕ} {u : Fin N}
    (hbad : σ t u = ChannelState.bad) : ¬ IsServed σ π t u := by
  intro h
  have hgood := h.2
  rw [hbad] at hgood
  contradiction

/-- Age-of-Information $h_u(t)$ for user $u$ at the end of time slot $t \in \mathbb{N}$ under
channel state sequence $\sigma$, schedule $\pi$, and initial age vector `initAge` at $t = 0$.
At each slot $t + 1 \ge 1$, the age drops to $1$ if user $u$ receives a fresh packet at slot
$t + 1$, and increases linearly by $1$ otherwise (Section II, p. 2, and Fig. 1–2). -/
def age {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ) : ℕ → Fin N → ℕ
  | 0, u => initAge u
  | t + 1, u => if IsServed σ π (t + 1) u then 1 else age σ π initAge t u + 1

@[simp]
theorem age_zero {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ) (u : Fin N) :
    age σ π initAge 0 u = initAge u := by
  rfl

theorem age_succ {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (t : ℕ) (u : Fin N) :
    age σ π initAge (t + 1) u =
      if IsServed σ π (t + 1) u then 1 else age σ π initAge t u + 1 := by
  rfl

@[simp]
theorem age_succ_of_isServed {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) {t : ℕ} {u : Fin N} (h : IsServed σ π (t + 1) u) :
    age σ π initAge (t + 1) u = 1 := by
  simp [age_succ, h]

@[simp]
theorem age_succ_of_not_isServed {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) {t : ℕ} {u : Fin N} (h : ¬ IsServed σ π (t + 1) u) :
    age σ π initAge (t + 1) u = age σ π initAge t u + 1 := by
  simp [age_succ, h]

theorem age_eq_one_of_isServed {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) {t : ℕ} {u : Fin N} (ht : 1 ≤ t) (h : IsServed σ π t u) :
    age σ π initAge t u = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact age_succ_of_isServed initAge h

theorem age_eq_prev_add_one_of_not_isServed {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) {t : ℕ} {u : Fin N} (ht : 1 ≤ t) (h : ¬ IsServed σ π t u) :
    age σ π initAge t u = age σ π initAge (t - 1) u + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa using age_succ_of_not_isServed initAge h

/-- At every time slot $t \ge 1$, the Age-of-Information of every user under any schedule is
at least $1$. -/
theorem one_le_age {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    {t : ℕ} (ht : 1 ≤ t) (u : Fin N) :
    1 ≤ age σ π initAge t u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [age_succ]
  split_ifs <;> omega

/-- If user $u$'s initial age is at least $1$, then $1 \le h_u(t)$ holds for all
$t \in \mathbb{N}$. -/
theorem one_le_age_of_one_le_init {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    {initAge : Fin N → ℕ} (hinit : ∀ u, 1 ≤ initAge u) (t : ℕ) (u : Fin N) :
    1 ≤ age σ π initAge t u := by
  cases t with
  | zero => exact hinit u
  | succ k => exact one_le_age σ π initAge (Nat.succ_pos k) u

/-- Last packet generation timestamp $t_u(t)$ of the freshest packet received by user $u$ up to
slot $t$ (when synchronized with initial timestamp $0$ at $t = 0$, a packet delivered during
slot $s \ge 1$ has generation timestamp $s - 1$ so its age at the end of slot $s$ is
$s - (s - 1) = 1$). -/
def lastPacketTimestamp {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) : ℕ → Fin N → ℕ
  | 0, _ => 0
  | t + 1, u => if IsServed σ π (t + 1) u then t else lastPacketTimestamp σ π t u

/-- Trajectory equivalence between the recursive AoI evolution and the difference formula
$h_i(t) = t - t_i(t)$ (Section II, p. 2) from zero initial age. -/
theorem age_eq_sub_lastPacketTimestamp {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (t : ℕ) (u : Fin N) :
    age σ π (fun _ => 0) t u = t - lastPacketTimestamp σ π t u ∧
      lastPacketTimestamp σ π t u ≤ t := by
  induction t with
  | zero =>
    simp [lastPacketTimestamp]
  | succ k ih =>
    rw [age_succ, lastPacketTimestamp]
    split_ifs with h
    · omega
    · omega

/-- If user $u$ is not served at any slot in $\{t_0 + 1, \dots, t_0 + d\}$, then user $u$'s age
increases linearly by $d$ over those $d$ slots: $h_u(t_0 + d) = h_u(t_0) + d$. -/
theorem age_add_of_unserved {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) (t₀ d : ℕ) (u : Fin N)
    (hunserved : ∀ s, 1 ≤ s → s ≤ d → ¬ IsServed σ π (t₀ + s) u) :
    age σ π initAge (t₀ + d) u = age σ π initAge t₀ u + d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hk : ¬ IsServed σ π (t₀ + (k + 1)) u :=
      hunserved (k + 1) (by omega) (by omega)
    have hprev : age σ π initAge (t₀ + k) u = age σ π initAge t₀ u + k :=
      ih (fun s hs1 hs2 => hunserved s hs1 (by omega))
    calc
      age σ π initAge (t₀ + (k + 1)) u = age σ π initAge ((t₀ + k) + 1) u := by
        rw [Nat.add_assoc]
      _ = age σ π initAge (t₀ + k) u + 1 :=
        age_succ_of_not_isServed initAge (by simpa [Nat.add_assoc] using hk)
      _ = age σ π initAge t₀ u + (k + 1) := by omega

/-- If user $u$'s channel is $\textsf{Bad}$ at all slots in $\{t_0 + 1, \dots, t_0 + d\}$, then
under any scheduling policy $\pi$, user $u$'s age increases linearly by $d$. -/
theorem age_add_of_bad_range {N : ℕ} {σ : ChannelEnv N} (π : Schedule N)
    (initAge : Fin N → ℕ) (t₀ d : ℕ) (u : Fin N)
    (hbad : ∀ s, 1 ≤ s → s ≤ d → σ (t₀ + s) u = ChannelState.bad) :
    age σ π initAge (t₀ + d) u = age σ π initAge t₀ u + d := by
  apply age_add_of_unserved initAge t₀ d u
  intro s hs1 hs2
  exact not_isServed_of_bad (hbad s hs1 hs2)

/-! ## Objective Function, Scheduling Policies, and Competitive Ratio -/

/-- Total Age-of-Information objective function $\mathrm{AoI}(T) = \sum_{t=1}^T \sum_{i=1}^N h_i(t)$
over horizon $T$ (Section II, Eq. (1)). -/
def totalAoI {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 T, ∑ u : Fin N, age σ π initAge t u

theorem totalAoI_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (T : ℕ) :
    totalAoI σ π initAge T =
      ∑ t ∈ Finset.Icc 1 T, ∑ u : Fin N, age σ π initAge t u := by
  rfl

/-- Real-valued total Age-of-Information cost $\mathrm{AoI}(T)$ over horizon $T$. -/
def totalAoIReal {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ) (T : ℕ) : ℝ :=
  (totalAoI σ π initAge T : ℝ)

theorem totalAoIReal_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (T : ℕ) :
    totalAoIReal σ π initAge T = (totalAoI σ π initAge T : ℝ) := by
  rfl

/-- Total AoI cost incurred by a specific user $u$ over an interval of length $I$ starting at
time slot $t_{\mathrm{start}}$ (covering slots $t_{\mathrm{start}} + t - 1$ for $1 \le t \le I$). -/
def intervalUserCost {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (tStart I : ℕ) (u : Fin N) : ℕ :=
  ∑ t ∈ Finset.Icc 1 I, age σ π initAge (tStart + t - 1) u

theorem intervalUserCost_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (tStart I : ℕ) (u : Fin N) :
    intervalUserCost σ π initAge tStart I u =
      ∑ t ∈ Finset.Icc 1 I, age σ π initAge (tStart + t - 1) u := by
  rfl

/-- Total AoI cost $C_\pi(I_i)$ incurred across all $N$ users over an interval of length $I$
starting at time slot $t_{\mathrm{start}}$ (Section III, p. 2). -/
def intervalCost {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (tStart I : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 I, ∑ u : Fin N, age σ π initAge (tStart + t - 1) u

theorem intervalCost_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (tStart I : ℕ) :
    intervalCost σ π initAge tStart I =
      ∑ t ∈ Finset.Icc 1 I, ∑ u : Fin N, age σ π initAge (tStart + t - 1) u := by
  rfl

/-- Real-valued interval AoI cost $C_\pi(I_i)$. -/
def intervalCostReal {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (tStart I : ℕ) : ℝ :=
  (intervalCost σ π initAge tStart I : ℝ)

theorem intervalCostReal_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (tStart I : ℕ) :
    intervalCostReal σ π initAge tStart I =
      (intervalCost σ π initAge tStart I : ℝ) := by
  rfl

theorem intervalCostReal_nonneg {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (tStart I : ℕ) :
    0 ≤ intervalCostReal σ π initAge tStart I := by
  rw [intervalCostReal_def]
  exact Nat.cast_nonneg _

theorem intervalCost_eq_sum_users {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (tStart I : ℕ) :
    intervalCost σ π initAge tStart I =
      ∑ u : Fin N, intervalUserCost σ π initAge tStart I u := by
  unfold intervalCost intervalUserCost
  rw [Finset.sum_comm]

/-- Specification of the greedy online **Max-Age with CSIT (`MA-CSIT`)** scheduling policy
(Section II-B, p. 2): at each time slot $t \ge 1$, if at least one user currently has a
$\textsf{Good}$ channel, the scheduler transmits to a user with a $\textsf{Good}$ channel
having the highest pre-decision age $h_u(t - 1)$ among all users with a $\textsf{Good}$ channel;
if no user has a $\textsf{Good}$ channel, no transmission is scheduled. -/
def IsMACSITSchedule {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ((∃ u : Fin N, σ t u = ChannelState.good) →
      ∃ u : Fin N, π t = some u ∧ σ t u = ChannelState.good ∧
        ∀ v : Fin N, σ t v = ChannelState.good →
          age σ π initAge (t - 1) v ≤ age σ π initAge (t - 1) u) ∧
    ((∀ u : Fin N, σ t u = ChannelState.bad) → π t = none)

theorem isMACSITSchedule_iff {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) :
    IsMACSITSchedule σ π initAge ↔
      ∀ t : ℕ, 1 ≤ t →
        ((∃ u : Fin N, σ t u = ChannelState.good) →
          ∃ u : Fin N, π t = some u ∧ σ t u = ChannelState.good ∧
            ∀ v : Fin N, σ t v = ChannelState.good →
              age σ π initAge (t - 1) v ≤ age σ π initAge (t - 1) u) ∧
        ((∀ u : Fin N, σ t u = ChannelState.bad) → π t = none) :=
  Iff.rfl

/-- Specification of the baseline **Max-Age (`MA`)** policy without CSIT (Section II-B, p. 2):
at each time slot $t \ge 1$, the base station schedules a user having the highest age among all
users, irrespective of current channel states. -/
def IsMaxAgeNoCSITSchedule {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ∃ u : Fin N, π t = some u ∧
      ∀ v : Fin N, age σ π initAge (t - 1) v ≤ age σ π initAge (t - 1) u

theorem isMaxAgeNoCSITSchedule_iff {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) :
    IsMaxAgeNoCSITSchedule σ π initAge ↔
      ∀ t : ℕ, 1 ≤ t →
        ∃ u : Fin N, π t = some u ∧
          ∀ v : Fin N, age σ π initAge (t - 1) v ≤ age σ π initAge (t - 1) u :=
  Iff.rfl

/-- Under any `MA-CSIT` schedule, if $u$ is the unique user with a $\textsf{Good}$ channel at
slot $t \ge 1$, then `MA-CSIT` serves $u$ at slot $t$. -/
theorem isMACSIT_isServed_of_unique_good {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {initAge : Fin N → ℕ} (hMA : IsMACSITSchedule σ π initAge) {t : ℕ} (ht : 1 ≤ t)
    {u : Fin N} (hgood : σ t u = ChannelState.good)
    (hother : ∀ v : Fin N, v ≠ u → σ t v = ChannelState.bad) :
    IsServed σ π t u := by
  obtain ⟨w, hπw, hgoodw, _⟩ := (hMA t ht).1 ⟨u, hgood⟩
  have hwu : w = u := by
    by_contra hne
    have hbad := hother w hne
    rw [hbad] at hgoodw
    contradiction
  subst hwu
  exact ⟨hπw, hgood⟩

/-- Under any `MA-CSIT` schedule, if user $u$ has a $\textsf{Good}$ channel at slot $t \ge 1$ and
has strictly higher pre-decision age than every other user with a $\textsf{Good}$ channel at
slot $t$, then `MA-CSIT` serves user $u$ at slot $t$. -/
theorem isMACSIT_isServed_of_strict_max_good {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {initAge : Fin N → ℕ} (hMA : IsMACSITSchedule σ π initAge) {t : ℕ} (ht : 1 ≤ t)
    {u : Fin N} (hgood : σ t u = ChannelState.good)
    (hmax : ∀ v : Fin N, v ≠ u → σ t v = ChannelState.good →
      age σ π initAge (t - 1) v < age σ π initAge (t - 1) u) :
    IsServed σ π t u := by
  obtain ⟨w, hπw, hgoodw, hlew⟩ := (hMA t ht).1 ⟨u, hgood⟩
  have hwu : w = u := by
    by_contra hne
    have hlt := hmax w hne hgoodw
    have hle := hlew u hgood
    omega
  subst hwu
  exact ⟨hπw, hgood⟩

/-- A schedule $\pi_{\mathrm{opt}}$ is an offline optimal schedule (**`OPT`**) for channel
sequence $\sigma$, initial age `initAge`, and horizon $T$ if its total AoI cost dominates
(is at most) that of every schedule $\pi'$ (Section II-A & II-B, p. 2). -/
def IsOfflineOptimal {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) (T : ℕ)
    (πOpt : Schedule N) : Prop :=
  ∀ π : Schedule N, totalAoI σ πOpt initAge T ≤ totalAoI σ π initAge T

theorem isOfflineOptimal_iff {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) (T : ℕ)
    (πOpt : Schedule N) :
    IsOfflineOptimal σ initAge T πOpt ↔
      ∀ π : Schedule N, totalAoI σ πOpt initAge T ≤ totalAoI σ π initAge T :=
  Iff.rfl

/-- A policy has competitive ratio bounded above by $\eta$ on a problem instance if the offline
optimal cost is positive and the ratio of the policy's cost to the offline optimal cost is at
most $\eta$ (Section II-A, Eq. (2)). -/
def HasCompetitiveRatioBound (η : ℝ) (costMA costOPT : ℝ) : Prop :=
  0 < costOPT ∧ costMA / costOPT ≤ η

theorem hasCompetitiveRatioBound_iff (η costMA costOPT : ℝ) :
    HasCompetitiveRatioBound η costMA costOPT ↔
      0 < costOPT ∧ costMA / costOPT ≤ η :=
  Iff.rfl

theorem hasCompetitiveRatioBound_of_le {η costMA costOPT : ℝ}
    (hpos : 0 < costOPT) (hle : costMA ≤ η * costOPT) :
    HasCompetitiveRatioBound η costMA costOPT :=
  ⟨hpos, (div_le_iff₀ hpos).mpr hle⟩

/-! ## Section III: Max-Age Ordering, Intervals (Definition 1), and Lemma 1 -/

/-- A user $u$ is a **Max-age user** at slot $t$ under policy $\pi$ if $u$ has the highest age
among all $N$ users at slot $t$ (Section III, p. 2: $m = 1$ in the descending sorted list of
ages). -/
def IsMaxAgeUserAt {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (t : ℕ) (u : Fin N) : Prop :=
  ∀ v : Fin N, age σ π initAge t v ≤ age σ π initAge t u

theorem isMaxAgeUserAt_iff {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (initAge : Fin N → ℕ)
    (t : ℕ) (u : Fin N) :
    IsMaxAgeUserAt σ π initAge t u ↔
      ∀ v : Fin N, age σ π initAge t v ≤ age σ π initAge t u :=
  Iff.rfl

/-- **Definition 1 (Interval)** (Section III, p. 2, lines 156–163):
An interval $I_i$ of length $I \ge 1$ starting at slot $t_{\mathrm{start}} \ge 1$ with Max-age
user $u_{\max}$ under the `MA-CSIT` policy $\pi_{\mathrm{MA}}$ is a contiguous block of $I$ time
slots $\{t_{\mathrm{start}}, \dots, t_{\mathrm{start}} + I - 1\}$ throughout which $u_{\max}$ is
the Max-age user and during whose remaining slots $t \in \{2, \dots, I\}$ the channel of
$u_{\max}$ remains $\textsf{Bad}$ (until the next interval begins when $u_{\max}$'s channel
becomes $\textsf{Good}$ and `MA-CSIT` serves $u_{\max}$). -/
structure MACSITInterval (N : ℕ) (σ : ChannelEnv N) (πMA : Schedule N)
    (initAge : Fin N → ℕ) where
  /-- First time slot of the interval ($t_{\mathrm{start}} \ge 1$). -/
  tStart : ℕ
  /-- Length $I_i \ge 1$ of the interval. -/
  length : ℕ
  /-- The Max-age user $u_{\max}$ during this interval. -/
  maxUser : Fin N
  /-- The interval starts at a valid time slot $t_{\mathrm{start}} \ge 1$. -/
  one_le_tStart : 1 ≤ tStart
  /-- The interval has positive length $I_i \ge 1$. -/
  one_le_length : 1 ≤ length
  /-- At the first slot of the interval, `MA-CSIT` does not serve `maxUser` (it serves the
  previous interval's Max-age user, leaving `maxUser` as the new Max-age user). -/
  not_served_first : ¬ IsServed σ πMA tStart maxUser
  /-- Throughout the remaining slots $t \in \{2, \dots, I_i\}$ of the interval, the channel
  corresponding to `maxUser` is $\textsf{Bad}$ (Section III, p. 2, line 162 & line 233). -/
  maxUser_bad : ∀ t : ℕ, 2 ≤ t → t ≤ length →
    σ (tStart + t - 1) maxUser = ChannelState.bad

/-- Interval-indexed age $h_k^{i,t}$ of user $k$ at the $t$-th slot ($1 \le t \le I_i$) of
interval $I_i$ under the `MA-CSIT` policy (Section III, p. 2, line 163). -/
def intervalAgeMA {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N} {initAge : Fin N → ℕ}
    (intv : MACSITInterval N σ πMA initAge) (k : Fin N) (t : ℕ) : ℕ :=
  age σ πMA initAge (intv.tStart + t - 1) k

theorem intervalAgeMA_def {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (k : Fin N) (t : ℕ) :
    intervalAgeMA intv k t = age σ πMA initAge (intv.tStart + t - 1) k := by
  rfl

/-- Interval-indexed age $o_k^{i,t}$ of user $k$ at the $t$-th slot ($1 \le t \le I_i$) of
interval $I_i$ under an offline comparison policy $\pi_{\mathrm{opt}}$ (e.g. `OPT`,
Section III, p. 2, line 163). -/
def intervalAgeOPT {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N} {initAge : Fin N → ℕ}
    (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N) (k : Fin N) (t : ℕ) : ℕ :=
  age σ πOpt initAge (intv.tStart + t - 1) k

theorem intervalAgeOPT_def {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    (k : Fin N) (t : ℕ) :
    intervalAgeOPT intv πOpt k t = age σ πOpt initAge (intv.tStart + t - 1) k := by
  rfl

@[simp]
theorem intervalAgeMA_one {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N} {initAge : Fin N → ℕ}
    (intv : MACSITInterval N σ πMA initAge) (k : Fin N) :
    intervalAgeMA intv k 1 = age σ πMA initAge intv.tStart k := by
  simp [intervalAgeMA]

@[simp]
theorem intervalAgeOPT_one {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N} {initAge : Fin N → ℕ}
    (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N) (k : Fin N) :
    intervalAgeOPT intv πOpt k 1 = age σ πOpt initAge intv.tStart k := by
  simp [intervalAgeOPT]

/-- Within any interval $I_i$, the age of the Max-age user under `MA-CSIT` grows linearly:
$h_{u_{\max}}^{i,t} = h_{u_{\max}}^{i,1} + (t - 1)$ for all $1 \le t \le I_i$. -/
theorem intervalAgeMA_maxUser_eq {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ intv.length) :
    intervalAgeMA intv intv.maxUser t =
      intervalAgeMA intv intv.maxUser 1 + (t - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  simp only [intervalAgeMA, Nat.add_sub_cancel_left]
  have hd : age σ πMA initAge (intv.tStart + d) intv.maxUser =
      age σ πMA initAge intv.tStart intv.maxUser + d := by
    apply age_add_of_bad_range πMA initAge intv.tStart d intv.maxUser
    intro s hs1 hs2
    have hbad := intv.maxUser_bad (1 + s) (by omega) (by omega)
    have hidx : intv.tStart + (1 + s) - 1 = intv.tStart + s := by omega
    rwa [hidx] at hbad
  simpa [Nat.add_comm 1 d, Nat.add_sub_cancel] using hd

/-- Within any interval $I_i$, the age of the Max-age user under any comparison policy
$\pi_{\mathrm{opt}}$ (including `OPT`) also grows linearly:
$o_{u_{\max}}^{i,t} = o_{u_{\max}}^{i,1} + (t - 1)$ for all $1 \le t \le I_i$. -/
theorem intervalAgeOPT_maxUser_eq {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ intv.length) :
    intervalAgeOPT intv πOpt intv.maxUser t =
      intervalAgeOPT intv πOpt intv.maxUser 1 + (t - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  simp only [intervalAgeOPT, Nat.add_sub_cancel_left]
  have hd : age σ πOpt initAge (intv.tStart + d) intv.maxUser =
      age σ πOpt initAge intv.tStart intv.maxUser + d := by
    apply age_add_of_bad_range πOpt initAge intv.tStart d intv.maxUser
    intro s hs1 hs2
    have hbad := intv.maxUser_bad (1 + s) (by omega) (by omega)
    have hidx : intv.tStart + (1 + s) - 1 = intv.tStart + s := by omega
    rwa [hidx] at hbad
  simpa [Nat.add_comm 1 d, Nat.add_sub_cancel] using hd

/-- **Lemma 1** (Section III-A, p. 2, lines 182–195; and Section III-B, p. 3, lines 284–285):
For the Max-age user of the $i$-th interval, the age difference between the `MA-CSIT` policy
and the `OPT` policy remains constant for every time slot $t \in \{1, \dots, I_i\}$ of the
interval:
$$h_{u_{\max}}^{i,t} - o_{u_{\max}}^{i,t} = h_{u_{\max}}^{i,1} - o_{u_{\max}}^{i,1}.$$ -/
theorem lemma1_max_age_diff_const {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ intv.length) :
    (intervalAgeMA intv intv.maxUser t : ℤ) -
        (intervalAgeOPT intv πOpt intv.maxUser t : ℤ) =
      (intervalAgeMA intv intv.maxUser 1 : ℤ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℤ) := by
  rw [intervalAgeMA_maxUser_eq intv ht1 ht2, intervalAgeOPT_maxUser_eq intv πOpt ht1 ht2]
  push_cast
  ring

/-- Real-cast version of **Lemma 1** (Eq. (4), line 193):
$h_{u_{\max}}^{i,t} - o_{u_{\max}}^{i,t} = h_{u_{\max}}^{i,1} - o_{u_{\max}}^{i,1}$
in $\mathbb{R}$. -/
theorem lemma1_max_age_diff_const_real {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ intv.length) :
    (intervalAgeMA intv intv.maxUser t : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser t : ℝ) =
      (intervalAgeMA intv intv.maxUser 1 : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ) := by
  rw [intervalAgeMA_maxUser_eq intv ht1 ht2, intervalAgeOPT_maxUser_eq intv πOpt ht1 ht2]
  push_cast
  ring

/-- Summing **Lemma 1** over all slots $t \in \{1, \dots, I_i\}$ of the $i$-th interval gives
$\sum_{t=1}^{I_i} (h_{u_{\max}}^{i,t} - o_{u_{\max}}^{i,t}) =
(h_{u_{\max}}^{i,1} - o_{u_{\max}}^{i,1}) I_i$. -/
theorem sum_max_age_diff_eq {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N) :
    ∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv intv.maxUser t : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser t : ℝ)) =
      ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) := by
  have hcongr :
      ∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv intv.maxUser t : ℝ) -
            (intervalAgeOPT intv πOpt intv.maxUser t : ℝ)) =
        ∑ _t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
            (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact lemma1_max_age_diff_const_real intv πOpt ht.1 ht.2
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Lower bound on the cost incurred by the Max-age user under `OPT` during an interval $I_i$
(Section III-A, p. 3, line 233 & Section III-B, Eq. (15), line 324):
Because the Max-age user's channel is $\textsf{Bad}$ after the first time slot of the interval
and its age at the first time slot is at least $1$, its age at the $k$-th slot of the interval
is at least $k$, so its total AoI cost over the interval is at least $\sum_{k=1}^{I_i} k$. -/
theorem opt_maxUser_interval_cost_ge {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N) :
    ∑ k ∈ Finset.Icc 1 intv.length, k ≤
      intervalUserCost σ πOpt initAge intv.tStart intv.length intv.maxUser := by
  unfold intervalUserCost
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  have h1 : 1 ≤ intervalAgeOPT intv πOpt intv.maxUser 1 := by
    rw [intervalAgeOPT_one]
    exact one_le_age σ πOpt initAge intv.one_le_tStart intv.maxUser
  have heq := intervalAgeOPT_maxUser_eq intv πOpt hk.1 hk.2
  unfold intervalAgeOPT at heq h1
  omega

/-- Standard triangular number identity $2 \sum_{k=1}^n k = n (n + 1)$. -/
theorem two_mul_sum_Icc_one (n : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 n, k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.mul_add, ih]
    ring

/-- Real-valued triangular number formula $\sum_{k=1}^n k = \frac{n(n+1)}{2}$. -/
theorem sum_Icc_one_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hnat : ((2 * ∑ k ∈ Finset.Icc 1 n, k : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (two_mul_sum_Icc_one n)
  push_cast at hnat
  linarith

/-- Quadratic lower bound $\sum_{k=1}^n k \ge \frac{n^2}{2}$ (Eq. (15), line 324). -/
theorem half_sq_le_sum_Icc_one_real (n : ℕ) :
    (n : ℝ) ^ 2 / 2 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) := by
  rw [sum_Icc_one_real]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end

end Papers.arxiv_2109_12353
