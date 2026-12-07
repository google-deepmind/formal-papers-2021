module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behzad Chitsaz, Ahmad Khonsari, Masoumeh
   Moradian, Aresh Dadlani, Mohammad Sadegh Talebi, "Scaling Power Management in Cloud Data
   Centers: A Multi-Level Continuous-Time MDP Approach", arXiv:2108.01292 (v2),
   https://arxiv.org/abs/2108.01292, DOI: https://doi.org/10.1109/TSC.2024.3354202. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Multi-Level CTMDP Data Center Power Management

Core state, action, transition-rate, reward, and multi-level partition definitions for the basic
and state-aggregated continuous-time Markov decision process (CTMDP) models of multi-server cloud
data centers with exponential server setup delays.

## Main declarations

- `Papers.arxiv_2108_01292.ServerPowerState`, `Papers.arxiv_2108_01292.ServerEvent`,
  `Papers.arxiv_2108_01292.serverNextState`: single-server four-state power automaton (`Off`,
  `Setup`, `Idle`, `Busy`) and event-driven transitions.
- `Papers.arxiv_2108_01292.basicStateSpace`, `Papers.arxiv_2108_01292.basicStateSpaceNeg`,
  `Papers.arxiv_2108_01292.basicStateSpacePos`, `Papers.arxiv_2108_01292.basicFullActionSet`,
  `Papers.arxiv_2108_01292.basicActionSet`, `Papers.arxiv_2108_01292.staggeredActionSet`:
  state and action spaces of the basic CTMDP $M$.
- `Papers.arxiv_2108_01292.basicRate`, `Papers.arxiv_2108_01292.basicOutRate`,
  `Papers.arxiv_2108_01292.basicReward`: transition rate function $q(s' \mid s, a)$, total
  output rate $\Psi(s, a)$, and dwell-scaled penalty reward $r(s, a)$ of $M$.
- `Papers.arxiv_2108_01292.poissonPmf`, `Papers.arxiv_2108_01292.poissonCdf`,
  `Papers.arxiv_2108_01292.poissonQuantile`, `Papers.arxiv_2108_01292.busyLevelSizePaper`,
  `Papers.arxiv_2108_01292.busyLevelSizeCeil`, `Papers.arxiv_2108_01292.betaLower`,
  `Papers.arxiv_2108_01292.betaUpper`, `Papers.arxiv_2108_01292.busyEndpoint`,
  `Papers.arxiv_2108_01292.busyLevelSet`, `Papers.arxiv_2108_01292.IsValidBusyPartition`:
  Poisson distribution wrappers on `ProbabilityTheory.poissonMeasure` / `ProbabilityTheory.cdf` /
  `MeasureTheory.Measure.quantile` and busy-server level partitions.
- `Papers.arxiv_2108_01292.iwLevelSizeReal`, `Papers.arxiv_2108_01292.iwLevelSet`,
  `Papers.arxiv_2108_01292.iwLevelSetShifted`, `Papers.arxiv_2108_01292.mlStateSpace`,
  `Papers.arxiv_2108_01292.mlStateSpaceNeg`, `Papers.arxiv_2108_01292.mlStateSpaceNonneg`,
  `Papers.arxiv_2108_01292.mlStateSpaceFloor`, `Papers.arxiv_2108_01292.mlActionSet`,
  `Papers.arxiv_2108_01292.mlActionSetPaper`: state and action spaces of the multi-level CTMDP
  $M^{\mathrm{ml}}$.

## Source correspondence

Formalizes Sections 2, 3, and 4 (``, ``, ``,
``, ``) of `ArXiv_TSC_submission.tex` (`arXiv:2108.01292v2`):
- Figure 1 (``, `Figs/fig1.tex`): `ServerPowerState`, `ServerEvent`, `serverNextState`.
- Section 3 (`ArXiv_TSC_submission.tex:170-266`, `\eqref{eq11}`, `\eqref{eq1}`, `\eqref{eq4}`):
  `basicStateSpace`, `basicStateSpaceNeg`, `basicStateSpacePos`, `basicFullActionSet`,
  `basicActionSet`, `basicRate`, `basicOutRate`, `basicReward`.
- Section 4.1 (`ArXiv_TSC_submission.tex:376-391`, ``,
  ``): `trafficIntensity`, `staggeredActionSet`.
- Section 4.2 (`ArXiv_TSC_submission.tex:410-471`, `\eqref{eq5}`): `poissonPmf`, `poissonCdf`,
  `poissonQuantile`, `busyLevelSizePaper`, `busyLevelSizeCeil`, `betaLower`, `betaUpper`,
  `busyEndpoint`, `busyLevelSet`, `IsValidBusyPartition`, `iwLevelSizeReal`, `iwLevelSet`,
  `iwLevelSetShifted`, `mlStateSpace`, `mlStateSpaceFloor`, `mlActionSet`, `mlActionSetPaper`.

## Formalization Notes

Records both the verbatim source formulas (`busyLevelSizePaper`, `iwLevelSetShifted`,
`mlActionSetPaper`) and the consistent multi-level variants (`busyLevelSizeCeil`, `iwLevelSet`,
`mlActionSet`) analyzed in `README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2108_01292

/-! ### Single-Server Power State Automaton -/

/-- Operational power mode of an individual server in the data center: powered `off`, spinning up
in `setup`, powered on and `idle`, or actively `busy` serving a job. -/
inductive ServerPowerState : Type
  | off
  | setup
  | idle
  | busy
  deriving DecidableEq, Repr

/-- Finite enumeration of the four server power modes. -/
instance instFintypeServerPowerState : Fintype ServerPowerState where
  elems := {.off, .setup, .idle, .busy}
  complete x := by cases x <;> simp

/-- There are exactly four single-server power modes. -/
@[simp] theorem card_serverPowerState : Fintype.card ServerPowerState = 4 := by rfl

/-- Events triggering a single-server power mode transition: manager power-on, manager power-off,
immediate job assignment to an idle server, setup completion (with or without a head-of-line
waiting job), and service completion (with or without a head-of-line waiting job). -/
inductive ServerEvent : Type
  | powerOn
  | powerOff
  | assignJob
  | setupComplete (hasWaitingJob : Bool)
  | serviceComplete (hasWaitingJob : Bool)
  deriving DecidableEq, Repr

/-- Partial transition function of a single data center server under power-management and queueing
events. Only `setup` and `idle` servers can be powered off, while setup or service completion
enters `busy` when a head-of-line job is waiting and `idle` otherwise. -/
def serverNextState (st : ServerPowerState) (ev : ServerEvent) : Option ServerPowerState :=
  match st, ev with
  | .off, .powerOn => some .setup
  | .setup, .powerOff => some .off
  | .idle, .powerOff => some .off
  | .setup, .setupComplete true => some .busy
  | .setup, .setupComplete false => some .idle
  | .idle, .assignJob => some .busy
  | .busy, .serviceComplete true => some .busy
  | .busy, .serviceComplete false => some .idle
  | _, _ => none

theorem serverNextState_def (st : ServerPowerState) (ev : ServerEvent) :
    serverNextState st ev =
      match st, ev with
      | .off, .powerOn => some .setup
      | .setup, .powerOff => some .off
      | .idle, .powerOff => some .off
      | .setup, .setupComplete true => some .busy
      | .setup, .setupComplete false => some .idle
      | .idle, .assignJob => some .busy
      | .busy, .serviceComplete true => some .busy
      | .busy, .serviceComplete false => some .idle
      | _, _ => none := by rfl

@[simp] theorem serverNextState_off_powerOn :
    serverNextState .off .powerOn = some .setup := by rfl

@[simp] theorem serverNextState_setup_powerOff :
    serverNextState .setup .powerOff = some .off := by rfl

@[simp] theorem serverNextState_idle_powerOff :
    serverNextState .idle .powerOff = some .off := by rfl

@[simp] theorem serverNextState_busy_powerOff :
    serverNextState .busy .powerOff = none := by rfl

@[simp] theorem serverNextState_setup_complete (w : Bool) :
    serverNextState .setup (.setupComplete w) = some (if w then .busy else .idle) := by
  cases w <;> rfl

@[simp] theorem serverNextState_idle_assignJob :
    serverNextState .idle .assignJob = some .busy := by rfl

@[simp] theorem serverNextState_busy_complete (w : Bool) :
    serverNextState .busy (.serviceComplete w) = some (if w then .busy else .idle) := by
  cases w <;> rfl

/-- A `powerOff` command succeeds if and only if the server is currently in `setup` or `idle`,
producing the `off` state. -/
theorem serverNextState_powerOff_eq_some_iff (st st' : ServerPowerState) :
    serverNextState st .powerOff = some st' ↔ (st = .setup ∨ st = .idle) ∧ st' = .off := by
  cases st <;> simp [serverNextState, eq_comm]

/-! ### Basic CTMDP State and Action Spaces -/

/-- Finite state space $\mathcal{S}$ of the basic CTMDP for $C$ servers and queue capacity $Q$:
pairs $s = (b, i) \in \mathbb{Z} \times \mathbb{Z}$ with $0 \le b \le C$, $-Q \le i \le C$, and
$b + \max(i, 0) \le C$, where $b$ counts `Busy` servers and $i$ encodes `Idle` servers ($i \ge 0$)
or the negated count of waiting jobs ($i < 0$). -/
def basicStateSpace (C Q : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) (C : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (C : ℤ)).filter
    fun s ↦ s.1 + max s.2 0 ≤ (C : ℤ)

theorem basicStateSpace_def (C Q : ℕ) :
    basicStateSpace C Q =
      (Finset.Icc (0 : ℤ) (C : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) (C : ℤ)).filter
        fun s ↦ s.1 + max s.2 0 ≤ (C : ℤ) := by rfl

@[simp] theorem mem_basicStateSpace_iff {C Q : ℕ} {s : ℤ × ℤ} :
    s ∈ basicStateSpace C Q ↔
      0 ≤ s.1 ∧ -(Q : ℤ) ≤ s.2 ∧ s.1 + max s.2 0 ≤ (C : ℤ) := by
  simp only [basicStateSpace, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Nonpositive-I/W subset $\mathcal{S}_- = \{(b, i) \in \mathcal{S} \mid i \le 0\}$ of states
with zero `Idle` servers (and $-i$ waiting jobs). -/
def basicStateSpaceNeg (C Q : ℕ) : Finset (ℤ × ℤ) :=
  (basicStateSpace C Q).filter fun s ↦ s.2 ≤ 0

theorem basicStateSpaceNeg_def (C Q : ℕ) :
    basicStateSpaceNeg C Q = (basicStateSpace C Q).filter fun s ↦ s.2 ≤ 0 := by rfl

@[simp] theorem mem_basicStateSpaceNeg_iff {C Q : ℕ} {s : ℤ × ℤ} :
    s ∈ basicStateSpaceNeg C Q ↔ 0 ≤ s.1 ∧ s.1 ≤ (C : ℤ) ∧ -(Q : ℤ) ≤ s.2 ∧ s.2 ≤ 0 := by
  simp only [basicStateSpaceNeg, Finset.mem_filter, mem_basicStateSpace_iff]
  omega

/-- Positive-I/W subset $\mathcal{S}_+ = \{(b, i) \in \mathcal{S} \mid i > 0\}$ of states with at
least one `Idle` server and no waiting jobs. -/
def basicStateSpacePos (C Q : ℕ) : Finset (ℤ × ℤ) :=
  (basicStateSpace C Q).filter fun s ↦ 0 < s.2

theorem basicStateSpacePos_def (C Q : ℕ) :
    basicStateSpacePos C Q = (basicStateSpace C Q).filter fun s ↦ 0 < s.2 := by rfl

@[simp] theorem mem_basicStateSpacePos_iff {C Q : ℕ} {s : ℤ × ℤ} :
    s ∈ basicStateSpacePos C Q ↔ 0 ≤ s.1 ∧ 1 ≤ s.2 ∧ s.1 + s.2 ≤ (C : ℤ) := by
  simp only [basicStateSpacePos, Finset.mem_filter, mem_basicStateSpace_iff]
  omega

/-- Full (pre-bulk-reduction) action set $\{-i^+, \ldots, C - b - i^+\}$ at state $s = (b, i)$,
where $a \ge 0$ places $a$ servers in `Setup` and $a < 0$ switches off $|a|$ `Idle` servers. -/
def basicFullActionSet (C : ℕ) (s : ℤ × ℤ) : Finset ℤ :=
  Finset.Icc (-max s.2 0) ((C : ℤ) - s.1 - max s.2 0)

theorem basicFullActionSet_def (C : ℕ) (s : ℤ × ℤ) :
    basicFullActionSet C s = Finset.Icc (-max s.2 0) ((C : ℤ) - s.1 - max s.2 0) := by rfl

@[simp] theorem mem_basicFullActionSet_iff {C : ℕ} {s : ℤ × ℤ} {a : ℤ} :
    a ∈ basicFullActionSet C s ↔ -max s.2 0 ≤ a ∧ a ≤ (C : ℤ) - s.1 - max s.2 0 := by
  simp [basicFullActionSet]

/-- Bulk-setup reduced action set $\mathcal{A}_s = \{-i^+, \ldots, 0\} \cup \{C - b - i^+\}$ at
state $s = (b, i)$, where any positive setup decision turns on all currently `Off` servers. -/
def basicActionSet (C : ℕ) (s : ℤ × ℤ) : Finset ℤ :=
  insert ((C : ℤ) - s.1 - max s.2 0) (Finset.Icc (-max s.2 0) 0)

theorem basicActionSet_def (C : ℕ) (s : ℤ × ℤ) :
    basicActionSet C s = insert ((C : ℤ) - s.1 - max s.2 0) (Finset.Icc (-max s.2 0) 0) := by rfl

@[simp] theorem mem_basicActionSet_iff {C : ℕ} {s : ℤ × ℤ} {a : ℤ} :
    a ∈ basicActionSet C s ↔
      a = (C : ℤ) - s.1 - max s.2 0 ∨ (-max s.2 0 ≤ a ∧ a ≤ 0) := by
  simp [basicActionSet]

/-- Staggered-lower-bound action set $\{a \in \mathbb{Z} \mid -i \le a \le C - b - i^+\}$ at state
$s = (b, i)$, enforcing $a \ge |i|$ whenever $i < 0$ so at least one `Setup` server is active per
waiting job. -/
def staggeredActionSet (C : ℕ) (s : ℤ × ℤ) : Finset ℤ :=
  Finset.Icc (-s.2) ((C : ℤ) - s.1 - max s.2 0)

theorem staggeredActionSet_def (C : ℕ) (s : ℤ × ℤ) :
    staggeredActionSet C s = Finset.Icc (-s.2) ((C : ℤ) - s.1 - max s.2 0) := by rfl

@[simp] theorem mem_staggeredActionSet_iff {C : ℕ} {s : ℤ × ℤ} {a : ℤ} :
    a ∈ staggeredActionSet C s ↔ -s.2 ≤ a ∧ a ≤ (C : ℤ) - s.1 - max s.2 0 := by
  simp [staggeredActionSet]

/-! ### Basic CTMDP Transition Rate and Reward Functions -/

/-- Transition rate $q(s' \mid s, a)$ of the basic CTMDP $M$ from state $s = (b, i)$ to state
$s' = (b', i')$ under action $a$, with arrival rate $\lambda$, per-server service rate $\mu$,
per-server setup rate $\gamma$, and queue capacity $Q$. -/
def basicRate (Q : ℕ) (lam mu gam : ℝ) (s : ℤ × ℤ) (a : ℤ) (s' : ℤ × ℤ) : ℝ :=
  if a < 0 then
    if 0 < s.2 + a ∧ s' = (s.1 + 1, s.2 + a - 1) then lam
    else if s.2 + a = 0 ∧ s' = (s.1, -1) then lam
    else if 0 < s.1 ∧ s' = (s.1 - 1, s.2 + a + 1) then (s.1 : ℝ) * mu
    else 0
  else
    if 0 < s.2 ∧ s' = (s.1 + 1, s.2 - 1) then lam
    else if -(Q : ℤ) < s.2 ∧ s.2 ≤ 0 ∧ s' = (s.1, s.2 - 1) then lam
    else if s.2 = -(Q : ℤ) ∧ s' = (s.1, s.2) then lam
    else if 0 ≤ s.2 ∧ s' = (s.1 - 1, s.2 + 1) then (s.1 : ℝ) * mu
    else if s.2 < 0 ∧ s' = (s.1, s.2 + 1) then (s.1 : ℝ) * mu
    else if 0 ≤ s.2 ∧ s' = (s.1, s.2 + 1) then (a : ℝ) * gam
    else if s.2 < 0 ∧ s' = (s.1 + 1, s.2 + 1) then (a : ℝ) * gam
    else 0

theorem basicRate_def (Q : ℕ) (lam mu gam : ℝ) (s : ℤ × ℤ) (a : ℤ) (s' : ℤ × ℤ) :
    basicRate Q lam mu gam s a s' =
      if a < 0 then
        if 0 < s.2 + a ∧ s' = (s.1 + 1, s.2 + a - 1) then lam
        else if s.2 + a = 0 ∧ s' = (s.1, -1) then lam
        else if 0 < s.1 ∧ s' = (s.1 - 1, s.2 + a + 1) then (s.1 : ℝ) * mu
        else 0
      else
        if 0 < s.2 ∧ s' = (s.1 + 1, s.2 - 1) then lam
        else if -(Q : ℤ) < s.2 ∧ s.2 ≤ 0 ∧ s' = (s.1, s.2 - 1) then lam
        else if s.2 = -(Q : ℤ) ∧ s' = (s.1, s.2) then lam
        else if 0 ≤ s.2 ∧ s' = (s.1 - 1, s.2 + 1) then (s.1 : ℝ) * mu
        else if s.2 < 0 ∧ s' = (s.1, s.2 + 1) then (s.1 : ℝ) * mu
        else if 0 ≤ s.2 ∧ s' = (s.1, s.2 + 1) then (a : ℝ) * gam
        else if s.2 < 0 ∧ s' = (s.1 + 1, s.2 + 1) then (a : ℝ) * gam
        else 0 := by rfl

/-- Total output transition rate $\Psi(s, a) = a^+ \gamma + b \mu + \lambda$ at state $s = (b, i)$
under action $a$ in the basic CTMDP $M$. -/
def basicOutRate (lam mu gam : ℝ) (s : ℤ × ℤ) (a : ℤ) : ℝ :=
  (max a 0 : ℤ) * gam + (s.1 : ℝ) * mu + lam

theorem basicOutRate_def (lam mu gam : ℝ) (s : ℤ × ℤ) (a : ℤ) :
    basicOutRate lam mu gam s a = (max a 0 : ℤ) * gam + (s.1 : ℝ) * mu + lam := by rfl

@[simp] theorem basicOutRate_apply (lam mu gam : ℝ) (b i a : ℤ) :
    basicOutRate lam mu gam (b, i) a = (max a 0 : ℤ) * gam + (b : ℝ) * mu + lam := by rfl

/-- Dwell-time-scaled reward $r(s, a) = -\Psi(s, a)^{-1}(c_{\mathrm{perf}} |i^-| +
c_{\mathrm{power}} i^+ + c'_{\mathrm{power}} a^+)$ at state $s = (b, i)$ under action $a$ in the
basic CTMDP $M$. -/
def basicReward (lam mu gam cPerf cPower cPowerSetup : ℝ) (s : ℤ × ℤ) (a : ℤ) : ℝ :=
  (-1 / basicOutRate lam mu gam s a) *
    (cPerf * |((min s.2 0 : ℤ) : ℝ)| + cPower * ((max s.2 0 : ℤ) : ℝ) +
      cPowerSetup * ((max a 0 : ℤ) : ℝ))

theorem basicReward_def (lam mu gam cPerf cPower cPowerSetup : ℝ) (s : ℤ × ℤ) (a : ℤ) :
    basicReward lam mu gam cPerf cPower cPowerSetup s a =
      (-1 / basicOutRate lam mu gam s a) *
        (cPerf * |((min s.2 0 : ℤ) : ℝ)| + cPower * ((max s.2 0 : ℤ) : ℝ) +
          cPowerSetup * ((max a 0 : ℤ) : ℝ)) := by rfl

@[simp] theorem basicReward_apply (lam mu gam cPerf cPower cPowerSetup : ℝ) (b i a : ℤ) :
    basicReward lam mu gam cPerf cPower cPowerSetup (b, i) a =
      (-1 / ((max a 0 : ℤ) * gam + (b : ℝ) * mu + lam)) *
        (cPerf * |((min i 0 : ℤ) : ℝ)| + cPower * ((max i 0 : ℤ) : ℝ) +
          cPowerSetup * ((max a 0 : ℤ) : ℝ)) := by rfl

/-! ### Poisson Distribution Wrappers and Multi-Level Partition Definitions -/

/-- Offered load / traffic intensity $\rho = \lambda / \mu$ of the infinite-server queueing
approximation. -/
def trafficIntensity (lam mu : ℝ) : ℝ := lam / mu

theorem trafficIntensity_def (lam mu : ℝ) : trafficIntensity lam mu = lam / mu := by rfl

@[simp] theorem trafficIntensity_apply (lam mu : ℝ) :
    trafficIntensity lam mu = lam / mu := by rfl

/-- Probability mass function $f(n; \rho) = e^{-\rho} \rho^n / n!$ of the canonical
`ProbabilityTheory.poissonMeasure` with rate $\rho \in \mathbb{R}_{\ge 0}$. -/
def poissonPmf (rho : ℝ≥0) (n : ℕ) : ℝ := Po(rho).real {n}

theorem poissonPmf_def (rho : ℝ≥0) (n : ℕ) : poissonPmf rho n = Po(rho).real {n} := by rfl

@[simp] theorem poissonPmf_eq_exp_mul_pow_div_factorial (rho : ℝ≥0) (n : ℕ) :
    poissonPmf rho n = Real.exp (-rho) * (rho : ℝ) ^ n / (Nat.factorial n : ℝ) :=
  poissonMeasure_real_singleton rho n

/-- Cumulative distribution function $F(x; \rho)$ on $\mathbb{R}$ of the pushforward Poisson
measure `Po(ℝ, rho)` via `ProbabilityTheory.cdf`. -/
def poissonCdf (rho : ℝ≥0) (x : ℝ) : ℝ := ProbabilityTheory.cdf Po(ℝ, rho) x

theorem poissonCdf_def (rho : ℝ≥0) (x : ℝ) :
    poissonCdf rho x = ProbabilityTheory.cdf Po(ℝ, rho) x := by rfl

@[simp] theorem poissonCdf_apply (rho : ℝ≥0) (x : ℝ) :
    poissonCdf rho x = ProbabilityTheory.cdf Po(ℝ, rho) x := by rfl

/-- Quantile / generalized inverse CDF $F^{-1}(u; \rho) = \inf \{x \in \mathbb{R} \mid
u \le F(x; \rho)\}$ of the Poisson measure `Po(ℝ, rho)` via `MeasureTheory.Measure.quantile`. -/
def poissonQuantile (rho : ℝ≥0) (u : ℝ) : ℝ := Po(ℝ, rho).quantile u

theorem poissonQuantile_def (rho : ℝ≥0) (u : ℝ) :
    poissonQuantile rho u = Po(ℝ, rho).quantile u := by rfl

@[simp] theorem poissonQuantile_apply (rho : ℝ≥0) (u : ℝ) :
    poissonQuantile rho u = Po(ℝ, rho).quantile u := by rfl

/-- Verbatim busy-level width $-\lceil (F^{-1}(\epsilon/2; \rho) - F^{-1}(1 - \epsilon/2; \rho)) /
L \rceil$ dividing the $(1 - \epsilon)$-confidence interval of `Po(ℝ, rho)` into $L$ levels. -/
def busyLevelSizePaper (rho : ℝ≥0) (eps : ℝ) (L : ℕ) : ℤ :=
  -⌈(poissonQuantile rho (eps / 2) - poissonQuantile rho (1 - eps / 2)) / (L : ℝ)⌉

theorem busyLevelSizePaper_def (rho : ℝ≥0) (eps : ℝ) (L : ℕ) :
    busyLevelSizePaper rho eps L =
      -⌈(poissonQuantile rho (eps / 2) - poissonQuantile rho (1 - eps / 2)) / (L : ℝ)⌉ := by rfl

/-- Positive-ceiling busy-level width $\lceil (F^{-1}(1 - \epsilon/2; \rho) -
F^{-1}(\epsilon/2; \rho)) / L \rceil$, which rounds non-integer positive confidence-interval
quotients upward rather than downward. -/
def busyLevelSizeCeil (rho : ℝ≥0) (eps : ℝ) (L : ℕ) : ℤ :=
  ⌈(poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2)) / (L : ℝ)⌉

theorem busyLevelSizeCeil_def (rho : ℝ≥0) (eps : ℝ) (L : ℕ) :
    busyLevelSizeCeil rho eps L =
      ⌈(poissonQuantile rho (1 - eps / 2) - poissonQuantile rho (eps / 2)) / (L : ℝ)⌉ := by rfl

/-- Symmetrized lower confidence endpoint $\underline{\beta} = \max(\lfloor \rho -
\frac{1}{2} K_{\mathrm{B}} L \rfloor, 0)$. -/
def betaLower (rho : ℝ) (KB : ℤ) (L : ℕ) : ℤ :=
  max ⌊rho - (KB : ℝ) * (L : ℝ) / 2⌋ 0

theorem betaLower_def (rho : ℝ) (KB : ℤ) (L : ℕ) :
    betaLower rho KB L = max ⌊rho - (KB : ℝ) * (L : ℝ) / 2⌋ 0 := by rfl

/-- Symmetrized upper confidence endpoint $\overline{\beta} = \lceil \rho +
\frac{1}{2} K_{\mathrm{B}} L \rceil$. -/
def betaUpper (rho : ℝ) (KB : ℤ) (L : ℕ) : ℤ :=
  ⌈rho + (KB : ℝ) * (L : ℝ) / 2⌉

theorem betaUpper_def (rho : ℝ) (KB : ℤ) (L : ℕ) :
    betaUpper rho KB L = ⌈rho + (KB : ℝ) * (L : ℝ) / 2⌉ := by rfl

/-- Busy-level boundary sequence $U_0 = 0$, $U_B = B K_{\mathrm{B}} + \underline{\beta}$ for
$1 \le B < L$, and $U_B = C + 1$ for $B \ge L$ so that $\{U_B, \ldots, U_{B+1} - 1\}$ covers
$\{0, \ldots, C\}$ across $0 \le B < L$. -/
def busyEndpoint (C L : ℕ) (KB betaLo : ℤ) (B : ℕ) : ℕ :=
  if B = 0 then 0
  else if B < L then ((B : ℤ) * KB + betaLo).toNat
  else C + 1

theorem busyEndpoint_def (C L : ℕ) (KB betaLo : ℤ) (B : ℕ) :
    busyEndpoint C L KB betaLo B =
      if B = 0 then 0
      else if B < L then ((B : ℤ) * KB + betaLo).toNat
      else C + 1 := by rfl

@[simp] theorem busyEndpoint_zero (C L : ℕ) (KB betaLo : ℤ) :
    busyEndpoint C L KB betaLo 0 = 0 := by rfl

theorem busyEndpoint_of_pos_of_lt {C L : ℕ} (KB betaLo : ℤ) {B : ℕ} (h0 : 0 < B) (hL : B < L) :
    busyEndpoint C L KB betaLo B = ((B : ℤ) * KB + betaLo).toNat := by
  simp [busyEndpoint, Nat.ne_of_gt h0, hL]

theorem busyEndpoint_of_ge {C L : ℕ} (KB betaLo : ℤ) {B : ℕ} (h0 : B ≠ 0) (hL : L ≤ B) :
    busyEndpoint C L KB betaLo B = C + 1 := by
  simp [busyEndpoint, h0, Nat.not_lt.mpr hL]

/-- Finite integer interval $\{U_B, \ldots, U_{B+1} - 1\} \subseteq \mathbb{N}$ of busy-server
counts aggregated into busy level $B$. -/
def busyLevelSet (U : ℕ → ℕ) (B : ℕ) : Finset ℕ :=
  Finset.Icc (U B) (U (B + 1) - 1)

theorem busyLevelSet_def (U : ℕ → ℕ) (B : ℕ) :
    busyLevelSet U B = Finset.Icc (U B) (U (B + 1) - 1) := by rfl

@[simp] theorem mem_busyLevelSet_iff {U : ℕ → ℕ} {B x : ℕ} (h : U B < U (B + 1)) :
    x ∈ busyLevelSet U B ↔ U B ≤ x ∧ x < U (B + 1) := by
  simp only [busyLevelSet, Finset.mem_Icc]
  omega

/-- Well-formedness predicate for a $L$-level busy-server partition of $\{0, \ldots, C\}$:
$L \ge 1$, $U_0 = 0$, $U_L = C + 1$, and $U$ is strictly increasing on $\{0, \ldots, L\}$. -/
def IsValidBusyPartition (C L : ℕ) (U : ℕ → ℕ) : Prop :=
  1 ≤ L ∧ U 0 = 0 ∧ U L = C + 1 ∧ StrictMonoOn U (Set.Iic L)

theorem isValidBusyPartition_def (C L : ℕ) (U : ℕ → ℕ) :
    IsValidBusyPartition C L U =
      (1 ≤ L ∧ U 0 = 0 ∧ U L = C + 1 ∧ StrictMonoOn U (Set.Iic L)) := by rfl

@[simp] theorem isValidBusyPartition_iff {C L : ℕ} {U : ℕ → ℕ} :
    IsValidBusyPartition C L U ↔
      1 ≤ L ∧ U 0 = 0 ∧ U L = C + 1 ∧ StrictMonoOn U (Set.Iic L) := by rfl

/-- Real-valued I/W level width $K_{\mathrm{I}} = C / L$. -/
def iwLevelSizeReal (C L : ℕ) : ℝ := (C : ℝ) / (L : ℝ)

theorem iwLevelSizeReal_def (C L : ℕ) : iwLevelSizeReal C L = (C : ℝ) / (L : ℝ) := by rfl

@[simp] theorem iwLevelSizeReal_apply (C L : ℕ) :
    iwLevelSizeReal C L = (C : ℝ) / (L : ℝ) := by rfl

/-- Integer I/W level block $\{I K_{\mathrm{I}}, \ldots, (I + 1) K_{\mathrm{I}} - 1\}$ of
meta-states aggregated into I/W level $I$, preserving $i \ge 0 \iff I \ge 0$ and $i < 0 \iff I < 0$
for $K_{\mathrm{I}} \ge 1$. -/
def iwLevelSet (KI : ℕ) (I : ℤ) : Finset ℤ :=
  Finset.Icc (I * (KI : ℤ)) ((I + 1) * (KI : ℤ) - 1)

theorem iwLevelSet_def (KI : ℕ) (I : ℤ) :
    iwLevelSet KI I = Finset.Icc (I * (KI : ℤ)) ((I + 1) * (KI : ℤ) - 1) := by rfl

@[simp] theorem mem_iwLevelSet_iff {KI : ℕ} {I i : ℤ} :
    i ∈ iwLevelSet KI I ↔ I * (KI : ℤ) ≤ i ∧ i ≤ (I + 1) * (KI : ℤ) - 1 := by
  simp [iwLevelSet]

/-- One-shifted I/W level block $\{I K_{\mathrm{I}} + 1, \ldots, (I + 1) K_{\mathrm{I}}\}$ appearing
in the prose partition description before the meta-state birth-death analysis. -/
def iwLevelSetShifted (KI : ℕ) (I : ℤ) : Finset ℤ :=
  Finset.Icc (I * (KI : ℤ) + 1) ((I + 1) * (KI : ℤ))

theorem iwLevelSetShifted_def (KI : ℕ) (I : ℤ) :
    iwLevelSetShifted KI I = Finset.Icc (I * (KI : ℤ) + 1) ((I + 1) * (KI : ℤ)) := by rfl

@[simp] theorem mem_iwLevelSetShifted_iff {KI : ℕ} {I i : ℤ} :
    i ∈ iwLevelSetShifted KI I ↔ I * (KI : ℤ) + 1 ≤ i ∧ i ≤ (I + 1) * (KI : ℤ) := by
  simp [iwLevelSetShifted]

/-- Multi-level state space $\mathcal{S}^{\mathrm{ml}} = \{0, \ldots, L - 1\} \times
\{-\lceil Q / K_{\mathrm{I}} \rceil, \ldots, L - 1\}$ of the aggregated CTMDP $M^{\mathrm{ml}}$. -/
def mlStateSpace (Q L : ℕ) (KI : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌈(Q : ℝ) / KI⌉) ((L : ℤ) - 1)

theorem mlStateSpace_def (Q L : ℕ) (KI : ℝ) :
    mlStateSpace Q L KI =
      Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌈(Q : ℝ) / KI⌉) ((L : ℤ) - 1) := by rfl

@[simp] theorem mem_mlStateSpace_iff {Q L : ℕ} {KI : ℝ} {S : ℤ × ℤ} :
    S ∈ mlStateSpace Q L KI ↔
      0 ≤ S.1 ∧ S.1 < (L : ℤ) ∧ -⌈(Q : ℝ) / KI⌉ ≤ S.2 ∧ S.2 ≤ (L : ℤ) - 1 := by
  simp only [mlStateSpace, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Waiting-level subset $\{(B, I) \in \mathcal{S}^{\mathrm{ml}} \mid I < 0\}$ of multi-level
states. -/
def mlStateSpaceNeg (Q L : ℕ) (KI : ℝ) : Finset (ℤ × ℤ) :=
  (mlStateSpace Q L KI).filter fun S ↦ S.2 < 0

theorem mlStateSpaceNeg_def (Q L : ℕ) (KI : ℝ) :
    mlStateSpaceNeg Q L KI = (mlStateSpace Q L KI).filter fun S ↦ S.2 < 0 := by rfl

@[simp] theorem mem_mlStateSpaceNeg_iff {Q L : ℕ} {KI : ℝ} {S : ℤ × ℤ} :
    S ∈ mlStateSpaceNeg Q L KI ↔
      0 ≤ S.1 ∧ S.1 < (L : ℤ) ∧ -⌈(Q : ℝ) / KI⌉ ≤ S.2 ∧ S.2 ≤ -1 := by
  simp only [mlStateSpaceNeg, Finset.mem_filter, mem_mlStateSpace_iff]
  omega

/-- Idle-level subset $\{(B, I) \in \mathcal{S}^{\mathrm{ml}} \mid 0 \le I\}$ of multi-level
states. -/
def mlStateSpaceNonneg (Q L : ℕ) (KI : ℝ) : Finset (ℤ × ℤ) :=
  (mlStateSpace Q L KI).filter fun S ↦ 0 ≤ S.2

theorem mlStateSpaceNonneg_def (Q L : ℕ) (KI : ℝ) :
    mlStateSpaceNonneg Q L KI = (mlStateSpace Q L KI).filter fun S ↦ 0 ≤ S.2 := by rfl

@[simp] theorem mem_mlStateSpaceNonneg_iff {Q L : ℕ} {KI : ℝ} {S : ℤ × ℤ} (hQ : 0 ≤ (Q : ℝ) / KI) :
    S ∈ mlStateSpaceNonneg Q L KI ↔
      0 ≤ S.1 ∧ S.1 < (L : ℤ) ∧ 0 ≤ S.2 ∧ S.2 ≤ (L : ℤ) - 1 := by
  have hceil : 0 ≤ ⌈(Q : ℝ) / KI⌉ := Int.ceil_nonneg hQ
  simp only [mlStateSpaceNonneg, Finset.mem_filter, mem_mlStateSpace_iff]
  omega

/-- Floor-indexed multi-level state space $\{0, \ldots, L - 1\} \times
\{-\lfloor Q / K_{\mathrm{I}} \rfloor, \ldots, L - 1\}$ used in the complexity calculation of
$M^{\mathrm{ml}}$. -/
def mlStateSpaceFloor (Q L : ℕ) (KI : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌊(Q : ℝ) / KI⌋) ((L : ℤ) - 1)

theorem mlStateSpaceFloor_def (Q L : ℕ) (KI : ℝ) :
    mlStateSpaceFloor Q L KI =
      Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌊(Q : ℝ) / KI⌋) ((L : ℤ) - 1) := by rfl

@[simp] theorem mem_mlStateSpaceFloor_iff {Q L : ℕ} {KI : ℝ} {S : ℤ × ℤ} :
    S ∈ mlStateSpaceFloor Q L KI ↔
      0 ≤ S.1 ∧ S.1 < (L : ℤ) ∧ -⌊(Q : ℝ) / KI⌋ ≤ S.2 ∧ S.2 ≤ (L : ℤ) - 1 := by
  simp only [mlStateSpaceFloor, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Multi-level action set $\mathcal{A}_S^{\mathrm{ml}} = \{-I^+, \ldots, 0\} \cup
\{(C - U_B - I^+ K_{\mathrm{I}}) / K_{\mathrm{I}}\}$ at multi-level state $S = (B, I)$, matching
the bulk-setup action rule of $M$ and preserving two actions ($0$ and bulk setup) when $I < 0$. -/
def mlActionSet (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) : Finset ℝ :=
  insert (((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI)
    ((Finset.Icc (-max S.2 0) 0).image (Int.cast : ℤ → ℝ))

theorem mlActionSet_def (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) :
    mlActionSet C U KI S =
      insert (((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI)
        ((Finset.Icc (-max S.2 0) 0).image (Int.cast : ℤ → ℝ)) := by rfl

@[simp] theorem mem_mlActionSet_iff {C : ℕ} {U : ℕ → ℕ} {KI : ℝ} {S : ℤ × ℤ} {A : ℝ} :
    A ∈ mlActionSet C U KI S ↔
      A = ((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI ∨
        ∃ k : ℤ, -max S.2 0 ≤ k ∧ k ≤ 0 ∧ (k : ℝ) = A := by
  simp [mlActionSet, and_assoc]

/-- Verbatim multi-level action set $\{-I, \ldots, 0\} \cup
\{(C - U_B - I^+ K_{\mathrm{I}}) / K_{\mathrm{I}}\}$ omitting the positive-part guard on $-I$,
whose integer range $\{-I, \ldots, 0\}$ is empty whenever $I < 0$. -/
def mlActionSetPaper (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) : Finset ℝ :=
  insert (((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI)
    ((Finset.Icc (-S.2) 0).image (Int.cast : ℤ → ℝ))

theorem mlActionSetPaper_def (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) :
    mlActionSetPaper C U KI S =
      insert (((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI)
        ((Finset.Icc (-S.2) 0).image (Int.cast : ℤ → ℝ)) := by rfl

@[simp] theorem mem_mlActionSetPaper_iff {C : ℕ} {U : ℕ → ℕ} {KI : ℝ} {S : ℤ × ℤ} {A : ℝ} :
    A ∈ mlActionSetPaper C U KI S ↔
      A = ((C : ℝ) - (U S.1.toNat : ℝ) - ((max S.2 0 : ℤ) : ℝ) * KI) / KI ∨
        ∃ k : ℤ, -S.2 ≤ k ∧ k ≤ 0 ∧ (k : ℝ) = A := by
  simp [mlActionSetPaper, and_assoc]

end Papers.arxiv_2108_01292
