module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Tucker, Mahnoosh Alizadeh, "An
   Online Scheduling Algorithm for a Community Energy Storage System", arXiv:2110.02396 (v3),
   https://arxiv.org/abs/2110.02396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Core Definitions

Core domain types, valuations, offline integer/relaxed primal programs, Fenchel dual problem,
valuation bounds, online algorithm state, and single-request best-utility selection for
`arXiv:2110.02396v3` ("An Online Scheduling Algorithm for a Community Energy Storage System" by
Nathaniel Tucker and Mahnoosh Alizadeh).

## Main declarations

- **Battery parameters and request schedules**: `BatteryParams`, `BatteryParams.Nonneg`,
  `BatteryParams.Pos`, `BatteryParams.Pos.toNonneg`, `ScheduleOption`,
  `ScheduleOption.dischargeProfile`, `ScheduleOption.IsChargeBalanced`,
  `ScheduleOption.IsStrictPrefixEnergy`, `ScheduleOption.IsCausal`, `StorageRequest`,
  `StorageRequest.optionAt`.
- **Dual variables and valuation bounds**: `DualVars`, `PriceBounds`, `PriceBounds.PosOrder`,
  `PriceBounds.EqualPowerRatio`, `capValuationLowerBound`, `capValuationUpperBound`,
  `powerValuationLowerBound`, `powerValuationUpperBound`.
- **Online algorithm state**: `OnlineCESState`, `dualVarsOfState`, `assignmentOfState`,
  `sum_assignmentOfState_le_one`.
- **Valuations and optimization problems**: `solarValuation`, `arbitrageValuation`,
  `arbitrageValuation_eq_neg_sum`, `totalEnergy`, `totalCharge`, `totalDischarge`,
  `totalDischarge_eq_neg_totalCharge`, `primalWelfare`, `IsRelaxedPrimalFeasible`,
  `IsIntegerPrimalFeasible`, `offlineOpt`, `bddAbove_integerPrimalWelfare`,
  `primalWelfare_le_offlineOpt`, `offlineOpt_nonneg`, `exists_integerPrimalFeasible_eq_offlineOpt`,
  `offlineOpt_le_of_all_le`, `schedulePrice`, `scheduleUtility`, `dualObj`, `IsDualFeasible`.
- **Best-option selection**: `bestUtility`, `bestOptionIdx?`, `bestUtility_nonneg`,
  `scheduleUtility_le_bestUtility`, `bestUtility_pos_iff`, `bestOptionIdx?_eq_none_iff`,
  `bestOptionIdx?_eq_some_spec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Section 2.2: `ScheduleOption`,
  `StorageRequest`, `solarValuation` (Eq. (1)), `arbitrageValuation` (Eq. (2)).
- Section 2.3: `BatteryParams`.
- Section 2.5: `totalEnergy` (Eq. (3)),
  `totalCharge` (Eq. (4)), `primalWelfare` / `IsIntegerPrimalFeasible` / `offlineOpt` (Eqs. (5)),
  `DualVars` / `dualObj` / `IsDualFeasible` / `schedulePrice` / `scheduleUtility` (Eqs. (7)-(10)).
- Section 2.6: `bestUtility` / `bestOptionIdx?`
  (Eq. (11)).
- Section 3.1: `OnlineCESState`, `PriceBounds`,
  `capValuationLowerBound` (Eq. (13)), `capValuationUpperBound` (Eq. (14)),
  `powerValuationLowerBound`, `powerValuationUpperBound`.
- Appendix: `ScheduleOption.dischargeProfile`, `totalDischarge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-! ### Battery parameters and schedule options -/

/-- Capacity and power ratings of a community energy storage (CES) unit: energy capacity,
maximum charging power, and maximum discharging power. -/
@[ext]
structure BatteryParams where
  /-- Maximum stored energy capacity. -/
  eCap : ℝ
  /-- Maximum charging power. -/
  pChargeCap : ℝ
  /-- Maximum discharging power. -/
  pDischargeCap : ℝ

/-- Nonnegativity of battery capacity and power limits. -/
def BatteryParams.Nonneg (b : BatteryParams) : Prop :=
  0 ≤ b.eCap ∧ 0 ≤ b.pChargeCap ∧ 0 ≤ b.pDischargeCap

/-- Strict positivity of battery capacity and power limits. -/
def BatteryParams.Pos (b : BatteryParams) : Prop :=
  0 < b.eCap ∧ 0 < b.pChargeCap ∧ 0 < b.pDischargeCap

theorem BatteryParams.nonneg_def (b : BatteryParams) :
    b.Nonneg ↔ 0 ≤ b.eCap ∧ 0 ≤ b.pChargeCap ∧ 0 ≤ b.pDischargeCap :=
  Iff.rfl

theorem BatteryParams.pos_def (b : BatteryParams) :
    b.Pos ↔ 0 < b.eCap ∧ 0 < b.pChargeCap ∧ 0 < b.pDischargeCap :=
  Iff.rfl

theorem BatteryParams.Pos.toNonneg {b : BatteryParams} (hb : b.Pos) : b.Nonneg :=
  ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩

theorem BatteryParams.eCap_nonneg {b : BatteryParams} (hb : b.Nonneg) : 0 ≤ b.eCap := hb.1

theorem BatteryParams.pChargeCap_nonneg {b : BatteryParams} (hb : b.Nonneg) :
    0 ≤ b.pChargeCap :=
  hb.2.1

theorem BatteryParams.pDischargeCap_nonneg {b : BatteryParams} (hb : b.Nonneg) :
    0 ≤ b.pDischargeCap :=
  hb.2.2

theorem BatteryParams.eCap_pos {b : BatteryParams} (hb : b.Pos) : 0 < b.eCap := hb.1

theorem BatteryParams.pChargeCap_pos {b : BatteryParams} (hb : b.Pos) : 0 < b.pChargeCap :=
  hb.2.1

theorem BatteryParams.pDischargeCap_pos {b : BatteryParams} (hb : b.Pos) :
    0 < b.pDischargeCap :=
  hb.2.2

/-- A candidate temporal charging, discharging, and capacity-reservation option over a discrete
horizon of length `T`. -/
@[ext]
structure ScheduleOption (T : ℕ) where
  /-- Start time index of the candidate schedule. -/
  tStart : ℕ
  /-- End time index of the candidate schedule. -/
  tEnd : ℕ
  /-- Reserved storage energy capacity at each time slot. -/
  capProfile : Fin T → ℝ
  /-- Net charging power at each time slot (negative values denote discharging). -/
  chargeProfile : Fin T → ℝ
  /-- User valuation for executing this schedule option. -/
  valuation : ℝ

/-- Discharging power profile of a schedule option, equal to the negation of `chargeProfile`. -/
def ScheduleOption.dischargeProfile {T : ℕ} (s : ScheduleOption T) (t : Fin T) : ℝ :=
  -s.chargeProfile t

theorem ScheduleOption.dischargeProfile_def {T : ℕ} (s : ScheduleOption T) (t : Fin T) :
    s.dischargeProfile t = -s.chargeProfile t :=
  rfl

@[simp, grind =]
theorem ScheduleOption.dischargeProfile_apply {T : ℕ} (s : ScheduleOption T) (t : Fin T) :
    s.dischargeProfile t = -s.chargeProfile t :=
  rfl

/-- Physical storage conservation: nonnegative reserved energy capacity, nonnegative cumulative
net charge at every prefix, and zero total net charge over the horizon. -/
def ScheduleOption.IsChargeBalanced {T : ℕ} (s : ScheduleOption T) : Prop :=
  (∀ t : Fin T, 0 ≤ s.capProfile t) ∧
    (∀ t : Fin T,
      0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ) ∧
    ∑ t : Fin T, s.chargeProfile t = 0

/-- Strict prefix-sum energy reservation: reserved capacity at time `t` equals cumulative net
charging power up to time `t`. -/
def ScheduleOption.IsStrictPrefixEnergy {T : ℕ} (s : ScheduleOption T) : Prop :=
  ∀ t : Fin T,
    s.capProfile t = ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ

/-- Causal capacity reservation: reserved energy capacity is nonnegative and dominates cumulative
stored energy at every time step, with zero net charge over the horizon. -/
def ScheduleOption.IsCausal {T : ℕ} (s : ScheduleOption T) : Prop :=
  (∀ t : Fin T, 0 ≤ s.capProfile t) ∧
    (∀ t : Fin T,
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ ≤ s.capProfile t) ∧
    (∀ t : Fin T,
      0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ) ∧
    ∑ t : Fin T, s.chargeProfile t = 0

theorem ScheduleOption.isChargeBalanced_def {T : ℕ} (s : ScheduleOption T) :
    s.IsChargeBalanced ↔
      (∀ t : Fin T, 0 ≤ s.capProfile t) ∧
        (∀ t : Fin T,
          0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ) ∧
        ∑ t : Fin T, s.chargeProfile t = 0 :=
  Iff.rfl

theorem ScheduleOption.isStrictPrefixEnergy_def {T : ℕ} (s : ScheduleOption T) :
    s.IsStrictPrefixEnergy ↔
      ∀ t : Fin T,
        s.capProfile t = ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ :=
  Iff.rfl

theorem ScheduleOption.isCausal_def {T : ℕ} (s : ScheduleOption T) :
    s.IsCausal ↔
      (∀ t : Fin T, 0 ≤ s.capProfile t) ∧
        (∀ t : Fin T,
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ ≤
            s.capProfile t) ∧
        (∀ t : Fin T,
          0 ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t), s.chargeProfile τ) ∧
        ∑ t : Fin T, s.chargeProfile t = 0 :=
  Iff.rfl

theorem ScheduleOption.IsCausal.toChargeBalanced {T : ℕ} {s : ScheduleOption T}
    (hs : s.IsCausal) : s.IsChargeBalanced :=
  ⟨hs.1, hs.2.2.1, hs.2.2.2⟩

theorem ScheduleOption.IsStrictPrefixEnergy.isCausal_of_nonneg_sum_zero {T : ℕ}
    {s : ScheduleOption T} (hp : s.IsStrictPrefixEnergy) (hnonneg : ∀ t : Fin T, 0 ≤ s.capProfile t)
    (hsum : ∑ t : Fin T, s.chargeProfile t = 0) : s.IsCausal := by
  refine ⟨hnonneg, ?_, ?_, hsum⟩
  · intro t
    rw [hp t]
  · intro t
    rw [← hp t]
    exact hnonneg t

theorem ScheduleOption.IsStrictPrefixEnergy.isChargeBalanced_of_nonneg_sum_zero {T : ℕ}
    {s : ScheduleOption T} (hp : s.IsStrictPrefixEnergy) (hnonneg : ∀ t : Fin T, 0 ≤ s.capProfile t)
    (hsum : ∑ t : Fin T, s.chargeProfile t = 0) : s.IsChargeBalanced :=
  (hp.isCausal_of_nonneg_sum_zero hnonneg hsum).toChargeBalanced

/-- A user request arriving at time `tStart` with a finite list of candidate schedule options. -/
@[ext]
structure StorageRequest (T : ℕ) where
  /-- Request arrival / start time index. -/
  tStart : ℕ
  /-- Feasible candidate schedule options for this request. -/
  options : List (ScheduleOption T)

/-- Retrieve the `s`-th candidate schedule option of a `StorageRequest`. -/
def StorageRequest.optionAt {T : ℕ} (req : StorageRequest T)
    (s : Fin req.options.length) : ScheduleOption T :=
  req.options[s]

theorem StorageRequest.optionAt_def {T : ℕ} (req : StorageRequest T)
    (s : Fin req.options.length) :
    req.optionAt s = req.options[s] :=
  rfl

theorem StorageRequest.optionAt_mem {T : ℕ} (req : StorageRequest T)
    (s : Fin req.options.length) :
    req.optionAt s ∈ req.options :=
  List.getElem_mem s.2

theorem StorageRequest.mem_options_iff {T : ℕ} (req : StorageRequest T)
    (opt : ScheduleOption T) :
    opt ∈ req.options ↔ ∃ s : Fin req.options.length, req.optionAt s = opt := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.1, s.2, rfl⟩

/-! ### Dual variables, price bounds, and valuation ratios -/

/-- Dual variables of the Fenchel dual problem: per-request user utilities `u` and per-slot marginal
prices `pE`, `pC`, `pD` for energy capacity, charging power, and discharging power. -/
@[ext]
structure DualVars (N T : ℕ) where
  /-- User utility dual variable for each request. -/
  u : Fin N → ℝ
  /-- Marginal price of energy capacity at each time slot. -/
  pE : Fin T → ℝ
  /-- Marginal price of charging power at each time slot. -/
  pC : Fin T → ℝ
  /-- Marginal price of discharging power at each time slot. -/
  pD : Fin T → ℝ

/-- Lower and upper unit-valuation bounds `[lE, uE]`, `[lC, uC]`, and `[lD, uD]` for energy
capacity, charging power, and discharging power. -/
@[ext]
structure PriceBounds where
  /-- Lower unit-valuation bound for energy capacity. -/
  lE : ℝ
  /-- Upper unit-valuation bound for energy capacity. -/
  uE : ℝ
  /-- Lower unit-valuation bound for charging power. -/
  lC : ℝ
  /-- Upper unit-valuation bound for charging power. -/
  uC : ℝ
  /-- Lower unit-valuation bound for discharging power. -/
  lD : ℝ
  /-- Upper unit-valuation bound for discharging power. -/
  uD : ℝ

/-- Strict positivity of lower bounds and non-inverted ordering `l ≤ u` for all three resources. -/
def PriceBounds.PosOrder (p : PriceBounds) : Prop :=
  0 < p.lE ∧ p.lE ≤ p.uE ∧ 0 < p.lC ∧ p.lC ≤ p.uC ∧ 0 < p.lD ∧ p.lD ≤ p.uD

/-- Equal valuation upper-to-lower ratio for charging and discharging power. -/
def PriceBounds.EqualPowerRatio (p : PriceBounds) : Prop :=
  p.uC / p.lC = p.uD / p.lD

theorem PriceBounds.posOrder_def (p : PriceBounds) :
    p.PosOrder ↔ 0 < p.lE ∧ p.lE ≤ p.uE ∧ 0 < p.lC ∧ p.lC ≤ p.uC ∧ 0 < p.lD ∧ p.lD ≤ p.uD :=
  Iff.rfl

theorem PriceBounds.equalPowerRatio_def (p : PriceBounds) :
    p.EqualPowerRatio ↔ p.uC / p.lC = p.uD / p.lD :=
  Iff.rfl

/-- Minimum valuation divided by three times total reserved capacity across all request options
with positive total reserved capacity. -/
noncomputable def capValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T) : ℝ :=
  sInf { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
    0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
      r = ((reqs n).optionAt s).valuation /
        (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) }

/-- Maximum valuation divided by positive per-slot reserved capacity across all requests, options,
and time slots. -/
noncomputable def capValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T) : ℝ :=
  sSup { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
    0 < ((reqs n).optionAt s).capProfile t ∧
      r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t }

/-- Minimum valuation divided by three times total absolute power profile across all request
options with nonzero power usage. -/
noncomputable def powerValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T) : ℝ :=
  sInf { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
    0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
      r = ((reqs n).optionAt s).valuation /
        (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) }

/-- Maximum valuation divided by absolute nonzero power across all requests, options, and time
slots. -/
noncomputable def powerValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T) : ℝ :=
  sSup { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
    ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
      r = ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| }

theorem capValuationLowerBound_def {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    capValuationLowerBound reqs =
      sInf { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
        0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
          r = ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) } :=
  rfl

theorem capValuationUpperBound_def {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    capValuationUpperBound reqs =
      sSup { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
        0 < ((reqs n).optionAt s).capProfile t ∧
          r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t } :=
  rfl

theorem powerValuationLowerBound_def {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    powerValuationLowerBound reqs =
      sInf { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
        0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
          r = ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) } :=
  rfl

theorem powerValuationUpperBound_def {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    powerValuationUpperBound reqs =
      sSup { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
        ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
          r = ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| } :=
  rfl

theorem finite_capValuationLowerSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
        r = ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) }.Finite := by
  refine (Set.finite_range (fun p : Σ n : Fin N, Fin (reqs n).options.length ↦
    ((reqs p.1).optionAt p.2).valuation /
      (3 * ∑ t : Fin T, ((reqs p.1).optionAt p.2).capProfile t))).subset ?_
  rintro r ⟨n, s, _, rfl⟩
  exact ⟨⟨n, s⟩, rfl⟩

theorem bddBelow_capValuationLowerSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    BddBelow { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
        r = ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) } :=
  (finite_capValuationLowerSet reqs).bddBelow

theorem capValuationLowerBound_le {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (n : Fin N) (s : Fin (reqs n).options.length)
    (hpos : 0 < ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) :
    capValuationLowerBound reqs ≤
      ((reqs n).optionAt s).valuation /
        (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) :=
  csInf_le (bddBelow_capValuationLowerSet reqs) ⟨n, s, hpos, rfl⟩

theorem le_capValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T) {m : ℝ}
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < ∑ t : Fin T, ((reqs n).optionAt s).capProfile t)
    (hm : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) →
        m ≤ ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t)) :
    m ≤ capValuationLowerBound reqs := by
  obtain ⟨n₀, s₀, h₀⟩ := hne
  refine le_csInf ⟨_, n₀, s₀, h₀, rfl⟩ ?_
  rintro r ⟨n, s, hpos, rfl⟩
  exact hm n s hpos

theorem exists_eq_capValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) :
    ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
        capValuationLowerBound reqs =
          ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) := by
  obtain ⟨n₀, s₀, h₀⟩ := hne
  have hne' :
      { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
        0 < (∑ t : Fin T, ((reqs n).optionAt s).capProfile t) ∧
          r = ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, ((reqs n).optionAt s).capProfile t) }.Nonempty :=
    ⟨_, n₀, s₀, h₀, rfl⟩
  exact hne'.csInf_mem (finite_capValuationLowerSet reqs)

theorem finite_capValuationUpperSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t ∧
        r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t }.Finite := by
  refine (Set.finite_range (fun p : (Σ n : Fin N, Fin (reqs n).options.length) × Fin T ↦
    ((reqs p.1.1).optionAt p.1.2).valuation /
      ((reqs p.1.1).optionAt p.1.2).capProfile p.2)).subset ?_
  rintro r ⟨n, s, t, _, rfl⟩
  exact ⟨(⟨n, s⟩, t), rfl⟩

theorem bddAbove_capValuationUpperSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    BddAbove { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t ∧
        r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t } :=
  (finite_capValuationUpperSet reqs).bddAbove

theorem le_capValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T)
    (hpos : 0 < ((reqs n).optionAt s).capProfile t) :
    ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t ≤
      capValuationUpperBound reqs :=
  le_csSup (bddAbove_capValuationUpperSet reqs) ⟨n, s, t, hpos, rfl⟩

theorem capValuationUpperBound_le {N T : ℕ} (reqs : Fin N → StorageRequest T) {M : ℝ}
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t)
    (hM : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t →
        ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t ≤ M) :
    capValuationUpperBound reqs ≤ M := by
  obtain ⟨n₀, s₀, t₀, h₀⟩ := hne
  refine csSup_le ⟨_, n₀, s₀, t₀, h₀, rfl⟩ ?_
  rintro r ⟨n, s, t, hpos, rfl⟩
  exact hM n s t hpos

theorem capValuationUpperBound_le_of_nonneg {N T : ℕ} (reqs : Fin N → StorageRequest T)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t →
        ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t ≤ M) :
    capValuationUpperBound reqs ≤ M := by
  classical
  by_cases hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t
  · exact capValuationUpperBound_le reqs hne hM
  · have hempty :
        { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
          0 < ((reqs n).optionAt s).capProfile t ∧
            r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, s, t, hpos, _⟩
      exact hne ⟨n, s, t, hpos⟩
    rw [capValuationUpperBound_def, hempty, Real.sSup_empty]
    exact hM0

theorem exists_eq_capValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t) :
    ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      0 < ((reqs n).optionAt s).capProfile t ∧
        capValuationUpperBound reqs =
          ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t := by
  obtain ⟨n₀, s₀, t₀, h₀⟩ := hne
  have hne' :
      { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
        0 < ((reqs n).optionAt s).capProfile t ∧
          r = ((reqs n).optionAt s).valuation / ((reqs n).optionAt s).capProfile t }.Nonempty :=
    ⟨_, n₀, s₀, t₀, h₀, rfl⟩
  exact hne'.csSup_mem (finite_capValuationUpperSet reqs)

theorem finite_powerValuationLowerSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
        r = ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) }.Finite := by
  refine (Set.finite_range (fun p : Σ n : Fin N, Fin (reqs n).options.length ↦
    ((reqs p.1).optionAt p.2).valuation /
      (3 * ∑ t : Fin T, |((reqs p.1).optionAt p.2).chargeProfile t|))).subset ?_
  rintro r ⟨n, s, _, rfl⟩
  exact ⟨⟨n, s⟩, rfl⟩

theorem bddBelow_powerValuationLowerSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    BddBelow { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
        r = ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) } :=
  (finite_powerValuationLowerSet reqs).bddBelow

theorem powerValuationLowerBound_le {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (n : Fin N) (s : Fin (reqs n).options.length)
    (hpos : 0 < ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) :
    powerValuationLowerBound reqs ≤
      ((reqs n).optionAt s).valuation /
        (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) :=
  csInf_le (bddBelow_powerValuationLowerSet reqs) ⟨n, s, hpos, rfl⟩

theorem le_powerValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T) {m : ℝ}
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|)
    (hm : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) →
        m ≤ ((reqs n).optionAt s).valuation /
          (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|)) :
    m ≤ powerValuationLowerBound reqs := by
  obtain ⟨n₀, s₀, h₀⟩ := hne
  refine le_csInf ⟨_, n₀, s₀, h₀, rfl⟩ ?_
  rintro r ⟨n, s, hpos, rfl⟩
  exact hm n s hpos

theorem exists_eq_powerValuationLowerBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) :
    ∃ (n : Fin N) (s : Fin (reqs n).options.length),
      0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
        powerValuationLowerBound reqs =
          ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) := by
  obtain ⟨n₀, s₀, h₀⟩ := hne
  have hne' :
      { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length),
        0 < (∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) ∧
          r = ((reqs n).optionAt s).valuation /
            (3 * ∑ t : Fin T, |((reqs n).optionAt s).chargeProfile t|) }.Nonempty :=
    ⟨_, n₀, s₀, h₀, rfl⟩
  exact hne'.csInf_mem (finite_powerValuationLowerSet reqs)

theorem finite_powerValuationUpperSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
        r = ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| }.Finite := by
  refine (Set.finite_range (fun p : (Σ n : Fin N, Fin (reqs n).options.length) × Fin T ↦
    ((reqs p.1.1).optionAt p.1.2).valuation /
      |((reqs p.1.1).optionAt p.1.2).chargeProfile p.2|)).subset ?_
  rintro r ⟨n, s, t, _, rfl⟩
  exact ⟨(⟨n, s⟩, t), rfl⟩

theorem bddAbove_powerValuationUpperSet {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    BddAbove { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
        r = ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| } :=
  (finite_powerValuationUpperSet reqs).bddAbove

theorem le_powerValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T)
    (hne : ((reqs n).optionAt s).chargeProfile t ≠ 0) :
    ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| ≤
      powerValuationUpperBound reqs :=
  le_csSup (bddAbove_powerValuationUpperSet reqs) ⟨n, s, t, hne, rfl⟩

theorem powerValuationUpperBound_le {N T : ℕ} (reqs : Fin N → StorageRequest T) {M : ℝ}
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0)
    (hM : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0 →
        ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| ≤ M) :
    powerValuationUpperBound reqs ≤ M := by
  obtain ⟨n₀, s₀, t₀, h₀⟩ := hne
  refine csSup_le ⟨_, n₀, s₀, t₀, h₀, rfl⟩ ?_
  rintro r ⟨n, s, t, hnz, rfl⟩
  exact hM n s t hnz

theorem powerValuationUpperBound_le_of_nonneg {N T : ℕ} (reqs : Fin N → StorageRequest T)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0 →
        ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| ≤ M) :
    powerValuationUpperBound reqs ≤ M := by
  classical
  by_cases hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0
  · exact powerValuationUpperBound_le reqs hne hM
  · have hempty :
        { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
          ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
            r = ((reqs n).optionAt s).valuation /
              |((reqs n).optionAt s).chargeProfile t| } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, s, t, hnz, _⟩
      exact hne ⟨n, s, t, hnz⟩
    rw [powerValuationUpperBound_def, hempty, Real.sSup_empty]
    exact hM0

theorem exists_eq_powerValuationUpperBound {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (hne : ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0) :
    ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
        powerValuationUpperBound reqs =
          ((reqs n).optionAt s).valuation / |((reqs n).optionAt s).chargeProfile t| := by
  obtain ⟨n₀, s₀, t₀, h₀⟩ := hne
  have hne' :
      { r : ℝ | ∃ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
        ((reqs n).optionAt s).chargeProfile t ≠ 0 ∧
          r = ((reqs n).optionAt s).valuation /
            |((reqs n).optionAt s).chargeProfile t| }.Nonempty :=
    ⟨_, n₀, s₀, t₀, h₀, rfl⟩
  exact hne'.csSup_mem (finite_powerValuationUpperSet reqs)

/-! ### Online algorithm state -/

/-- State maintained by the online CES scheduling algorithm across arriving requests: cumulative
reserved energy capacity, cumulative net charging power, user utilities, posted prices, cumulative
accepted welfare, and selected option indices. -/
@[ext]
structure OnlineCESState (N T : ℕ) where
  /-- Total reserved energy capacity at each time slot. -/
  yE : Fin T → ℝ
  /-- Total scheduled net charging power at each time slot. -/
  yC : Fin T → ℝ
  /-- Utility dual variable assigned to each request. -/
  u : Fin N → ℝ
  /-- Current posted price for energy capacity at each time slot. -/
  pE : Fin T → ℝ
  /-- Current posted price for charging power at each time slot. -/
  pC : Fin T → ℝ
  /-- Current posted price for discharging power at each time slot. -/
  pD : Fin T → ℝ
  /-- Cumulative welfare of accepted requests. -/
  welfare : ℝ
  /-- Index of accepted schedule option for each request, or `none` if rejected or unprocessed. -/
  acceptedIdx : Fin N → Option ℕ

/-- Extract the dual variables stored in an `OnlineCESState`. -/
def dualVarsOfState {N T : ℕ} (st : OnlineCESState N T) : DualVars N T :=
  ⟨st.u, st.pE, st.pC, st.pD⟩

theorem dualVarsOfState_def {N T : ℕ} (st : OnlineCESState N T) :
    dualVarsOfState st = ⟨st.u, st.pE, st.pC, st.pD⟩ :=
  rfl

@[simp, grind =]
theorem dualVarsOfState_u {N T : ℕ} (st : OnlineCESState N T) :
    (dualVarsOfState st).u = st.u :=
  rfl

@[simp, grind =]
theorem dualVarsOfState_pE {N T : ℕ} (st : OnlineCESState N T) :
    (dualVarsOfState st).pE = st.pE :=
  rfl

@[simp, grind =]
theorem dualVarsOfState_pC {N T : ℕ} (st : OnlineCESState N T) :
    (dualVarsOfState st).pC = st.pC :=
  rfl

@[simp, grind =]
theorem dualVarsOfState_pD {N T : ℕ} (st : OnlineCESState N T) :
    (dualVarsOfState st).pD = st.pD :=
  rfl

/-- Indicator assignment vector extracted from `st.acceptedIdx`: equal to `1` when option `s`
was accepted for request `n`, and `0` otherwise. -/
def assignmentOfState {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) (n : Fin N) (s : Fin (reqs n).options.length) : ℝ :=
  if st.acceptedIdx n = some s.1 then 1 else 0

theorem assignmentOfState_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) (n : Fin N) (s : Fin (reqs n).options.length) :
    assignmentOfState reqs st n s = if st.acceptedIdx n = some s.1 then 1 else 0 :=
  rfl

@[simp]
theorem assignmentOfState_of_eq_some {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) {n : Fin N} {s : Fin (reqs n).options.length}
    (h : st.acceptedIdx n = some s.1) :
    assignmentOfState reqs st n s = 1 := by
  simp [assignmentOfState_def, h]

@[simp]
theorem assignmentOfState_of_ne {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) {n : Fin N} {s : Fin (reqs n).options.length}
    (h : st.acceptedIdx n ≠ some s.1) :
    assignmentOfState reqs st n s = 0 := by
  simp [assignmentOfState_def, h]

@[simp]
theorem assignmentOfState_of_none {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) {n : Fin N} (s : Fin (reqs n).options.length)
    (h : st.acceptedIdx n = none) :
    assignmentOfState reqs st n s = 0 := by
  simp [h]

theorem assignmentOfState_nonneg {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) (n : Fin N) (s : Fin (reqs n).options.length) :
    0 ≤ assignmentOfState reqs st n s := by
  rw [assignmentOfState_def]
  split_ifs <;> norm_num

theorem assignmentOfState_zero_or_one {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) (n : Fin N) (s : Fin (reqs n).options.length) :
    assignmentOfState reqs st n s = 0 ∨ assignmentOfState reqs st n s = 1 := by
  rw [assignmentOfState_def]
  split_ifs <;> simp

theorem sum_assignmentOfState_le_one {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st : OnlineCESState N T) (n : Fin N) :
    ∑ s : Fin (reqs n).options.length, assignmentOfState reqs st n s ≤ 1 := by
  cases hacc : st.acceptedIdx n with
  | none =>
    simp [hacc]
  | some k =>
    by_cases hk : k < (reqs n).options.length
    · let s₀ : Fin (reqs n).options.length := ⟨k, hk⟩
      have hsingle :
          ∑ s : Fin (reqs n).options.length, assignmentOfState reqs st n s =
            assignmentOfState reqs st n s₀ := by
        refine Finset.sum_eq_single s₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ s₀)).elim)
        intro s _ hne
        refine assignmentOfState_of_ne reqs st ?_
        rw [hacc]
        intro heq
        apply hne
        exact Fin.ext (Option.some.inj heq).symm
      rw [hsingle, assignmentOfState_of_eq_some reqs st hacc]
    · have hzero :
          ∑ s : Fin (reqs n).options.length, assignmentOfState reqs st n s = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        refine assignmentOfState_of_ne reqs st ?_
        rw [hacc]
        intro heq
        exact hk ((Option.some.inj heq) ▸ s.2)
      linarith

/-! ### Valuations, offline primal problem, and Fenchel dual problem -/

/-- On-site solar storage valuation: avoided grid electricity cost over discharging time slots
where `iC t < 0`. -/
noncomputable def solarValuation {T : ℕ} (pGrid iC : Fin T → ℝ) : ℝ :=
  -∑ t : Fin T, if iC t < 0 then pGrid t * iC t else 0

theorem solarValuation_def {T : ℕ} (pGrid iC : Fin T → ℝ) :
    solarValuation pGrid iC = -∑ t : Fin T, if iC t < 0 then pGrid t * iC t else 0 :=
  rfl

theorem solarValuation_nonneg {T : ℕ} (pGrid iC : Fin T → ℝ) (hp : ∀ t, 0 ≤ pGrid t) :
    0 ≤ solarValuation pGrid iC := by
  rw [solarValuation_def, neg_nonneg]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  split_ifs with hlt
  · exact mul_nonpos_of_nonneg_of_nonpos (hp t) hlt.le
  · exact le_rfl

/-- Grid arbitrage valuation: avoided discharging-slot cost minus charging-slot purchase cost. -/
noncomputable def arbitrageValuation {T : ℕ} (pGrid iC : Fin T → ℝ) : ℝ :=
  (-∑ t : Fin T, if iC t < 0 then pGrid t * iC t else 0) -
    ∑ t : Fin T, if 0 < iC t then pGrid t * iC t else 0

theorem arbitrageValuation_def {T : ℕ} (pGrid iC : Fin T → ℝ) :
    arbitrageValuation pGrid iC =
      (-∑ t : Fin T, if iC t < 0 then pGrid t * iC t else 0) -
        ∑ t : Fin T, if 0 < iC t then pGrid t * iC t else 0 :=
  rfl

theorem arbitrageValuation_eq_neg_sum {T : ℕ} (pGrid iC : Fin T → ℝ) :
    arbitrageValuation pGrid iC = -∑ t : Fin T, pGrid t * iC t := by
  rw [arbitrageValuation_def]
  have hsum :
      (∑ t : Fin T, if iC t < 0 then pGrid t * iC t else 0) +
        (∑ t : Fin T, if 0 < iC t then pGrid t * iC t else 0) =
        ∑ t : Fin T, pGrid t * iC t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases lt_trichotomy (iC t) 0 with hlt | heq | hgt
    · have hnot : ¬ (0 < iC t) := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · simp [heq]
    · have hnot : ¬ (iC t < 0) := not_lt.mpr hgt.le
      simp [hgt, hnot]
  linarith

/-- Total scheduled energy capacity at time `t` under assignment `x`. -/
def totalEnergy {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) : ℝ :=
  ∑ n : Fin N, ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).capProfile t * x n s

theorem totalEnergy_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) :
    totalEnergy reqs x t =
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).capProfile t * x n s :=
  rfl

@[simp]
theorem totalEnergy_zero {N T : ℕ} (reqs : Fin N → StorageRequest T) (t : Fin T) :
    totalEnergy reqs (fun _ _ ↦ 0) t = 0 := by
  simp [totalEnergy_def]

/-- Total scheduled net charging power at time `t` under assignment `x`. -/
def totalCharge {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) : ℝ :=
  ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
    ((reqs n).optionAt s).chargeProfile t * x n s

theorem totalCharge_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) :
    totalCharge reqs x t =
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).chargeProfile t * x n s :=
  rfl

@[simp]
theorem totalCharge_zero {N T : ℕ} (reqs : Fin N → StorageRequest T) (t : Fin T) :
    totalCharge reqs (fun _ _ ↦ 0) t = 0 := by
  simp [totalCharge_def]

/-- Total scheduled discharging power at time `t` under assignment `x`. -/
def totalDischarge {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) : ℝ :=
  ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
    ((reqs n).optionAt s).dischargeProfile t * x n s

theorem totalDischarge_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) :
    totalDischarge reqs x t =
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).dischargeProfile t * x n s :=
  rfl

@[simp]
theorem totalDischarge_zero {N T : ℕ} (reqs : Fin N → StorageRequest T) (t : Fin T) :
    totalDischarge reqs (fun _ _ ↦ 0) t = 0 := by
  simp [totalDischarge_def]

theorem totalDischarge_eq_neg_totalCharge {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (t : Fin T) :
    totalDischarge reqs x t = -totalCharge reqs x t := by
  simp only [totalDischarge_def, totalCharge_def, ScheduleOption.dischargeProfile_apply,
    neg_mul, Finset.sum_neg_distrib]

/-- Total social welfare achieved by assignment `x`. -/
def primalWelfare {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s

theorem primalWelfare_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) :
    primalWelfare reqs x =
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s :=
  rfl

@[simp]
theorem primalWelfare_zero {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    primalWelfare reqs (fun _ _ ↦ 0) = 0 := by
  simp [primalWelfare_def]

/-- Feasibility for the LP relaxation of the offline CES scheduling problem. -/
def IsRelaxedPrimalFeasible {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) : Prop :=
  (∀ n s, 0 ≤ x n s) ∧
    (∀ n, ∑ s : Fin (reqs n).options.length, x n s ≤ 1) ∧
    (∀ t, totalEnergy reqs x t ≤ b.eCap) ∧
    (∀ t, totalCharge reqs x t ≤ b.pChargeCap) ∧
    (∀ t, -b.pDischargeCap ≤ totalCharge reqs x t)

theorem isRelaxedPrimalFeasible_def {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) :
    IsRelaxedPrimalFeasible b reqs x ↔
      (∀ n s, 0 ≤ x n s) ∧
        (∀ n, ∑ s : Fin (reqs n).options.length, x n s ≤ 1) ∧
        (∀ t, totalEnergy reqs x t ≤ b.eCap) ∧
        (∀ t, totalCharge reqs x t ≤ b.pChargeCap) ∧
        (∀ t, -b.pDischargeCap ≤ totalCharge reqs x t) :=
  Iff.rfl

theorem isRelaxedPrimalFeasible_zero {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (reqs : Fin N → StorageRequest T) :
    IsRelaxedPrimalFeasible b reqs (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using BatteryParams.eCap_nonneg hb
  · simpa using BatteryParams.pChargeCap_nonneg hb
  · simpa using neg_nonpos.mpr (BatteryParams.pDischargeCap_nonneg hb)

theorem IsRelaxedPrimalFeasible.totalDischarge_le {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ}
    (hx : IsRelaxedPrimalFeasible b reqs x) (t : Fin T) :
    totalDischarge reqs x t ≤ b.pDischargeCap := by
  rw [totalDischarge_eq_neg_totalCharge]
  exact neg_le.mp (hx.2.2.2.2 t)

/-- Feasibility for the offline integer CES scheduling problem. -/
def IsIntegerPrimalFeasible {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) : Prop :=
  (∀ n s, x n s = 0 ∨ x n s = 1) ∧ IsRelaxedPrimalFeasible b reqs x

theorem isIntegerPrimalFeasible_def {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) :
    IsIntegerPrimalFeasible b reqs x ↔
      (∀ n s, x n s = 0 ∨ x n s = 1) ∧ IsRelaxedPrimalFeasible b reqs x :=
  Iff.rfl

theorem isIntegerPrimalFeasible_iff {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) :
    IsIntegerPrimalFeasible b reqs x ↔
      (∀ n s, x n s = 0 ∨ x n s = 1) ∧
        (∀ n, ∑ s : Fin (reqs n).options.length, x n s ≤ 1) ∧
        (∀ t, totalEnergy reqs x t ≤ b.eCap) ∧
        (∀ t, totalCharge reqs x t ≤ b.pChargeCap) ∧
        (∀ t, -b.pDischargeCap ≤ totalCharge reqs x t) := by
  constructor
  · rintro ⟨hint, _, hsum, hE, hC, hD⟩
    exact ⟨hint, hsum, hE, hC, hD⟩
  · rintro ⟨hint, hsum, hE, hC, hD⟩
    refine ⟨hint, fun n s ↦ ?_, hsum, hE, hC, hD⟩
    rcases hint n s with h0 | h1
    · simp [h0]
    · simp [h1]

theorem IsIntegerPrimalFeasible.toRelaxed {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ}
    (hx : IsIntegerPrimalFeasible b reqs x) : IsRelaxedPrimalFeasible b reqs x :=
  hx.2

theorem isIntegerPrimalFeasible_zero {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (reqs : Fin N → StorageRequest T) :
    IsIntegerPrimalFeasible b reqs (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Or.inl rfl, isRelaxedPrimalFeasible_zero hb reqs⟩

/-- Optimal social welfare achievable by any offline integer primal-feasible schedule. -/
noncomputable def offlineOpt {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T) : ℝ :=
  sSup (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x })

theorem offlineOpt_def {N T : ℕ} (b : BatteryParams) (reqs : Fin N → StorageRequest T) :
    offlineOpt b reqs = sSup (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x }) :=
  rfl

theorem finite_integerPrimalWelfare {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T) :
    (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x }).Finite := by
  classical
  let encode :
      (∀ n : Fin N, Fin (reqs n).options.length → Bool) →
        (∀ n : Fin N, Fin (reqs n).options.length → ℝ) :=
    fun f n s ↦ if f n s then 1 else 0
  refine (Set.finite_range (fun f ↦ primalWelfare reqs (encode f))).subset ?_
  rintro w ⟨x, hx, rfl⟩
  refine ⟨fun n s ↦ decide (x n s = 1), ?_⟩
  dsimp only
  congr 1
  funext n s
  rcases hx.1 n s with h0 | h1
  · simp [encode, h0]
  · simp [encode, h1]

theorem bddAbove_integerPrimalWelfare {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T) :
    BddAbove (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x }) :=
  (finite_integerPrimalWelfare b reqs).bddAbove

theorem primalWelfare_le_offlineOpt {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ}
    (hx : IsIntegerPrimalFeasible b reqs x) :
    primalWelfare reqs x ≤ offlineOpt b reqs :=
  le_csSup (bddAbove_integerPrimalWelfare b reqs) ⟨x, hx, rfl⟩

theorem offlineOpt_nonneg {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (reqs : Fin N → StorageRequest T) :
    0 ≤ offlineOpt b reqs := by
  simpa using primalWelfare_le_offlineOpt (isIntegerPrimalFeasible_zero hb reqs)

theorem exists_integerPrimalFeasible_eq_offlineOpt {N T : ℕ} {b : BatteryParams}
    (hb : b.Nonneg) (reqs : Fin N → StorageRequest T) :
    ∃ x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ,
      IsIntegerPrimalFeasible b reqs x ∧ primalWelfare reqs x = offlineOpt b reqs := by
  have hne : (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x }).Nonempty :=
    ⟨primalWelfare reqs (fun _ _ ↦ 0), fun _ _ ↦ 0, isIntegerPrimalFeasible_zero hb reqs, rfl⟩
  exact hne.csSup_mem (finite_integerPrimalWelfare b reqs)

theorem offlineOpt_le_of_all_le {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    {reqs : Fin N → StorageRequest T} {M : ℝ}
    (hM : ∀ x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ,
      IsIntegerPrimalFeasible b reqs x → primalWelfare reqs x ≤ M) :
    offlineOpt b reqs ≤ M := by
  have hne : (primalWelfare reqs '' { x | IsIntegerPrimalFeasible b reqs x }).Nonempty :=
    ⟨primalWelfare reqs (fun _ _ ↦ 0), fun _ _ ↦ 0, isIntegerPrimalFeasible_zero hb reqs, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Total posted payment for executing schedule option `opt` under prices `pE`, `pC`, `pD`. -/
def schedulePrice {T : ℕ} (pE pC pD : Fin T → ℝ) (opt : ScheduleOption T) : ℝ :=
  ∑ t : Fin T, (opt.capProfile t * pE t + opt.chargeProfile t * pC t - opt.chargeProfile t * pD t)

theorem schedulePrice_def {T : ℕ} (pE pC pD : Fin T → ℝ) (opt : ScheduleOption T) :
    schedulePrice pE pC pD opt =
      ∑ t : Fin T,
        (opt.capProfile t * pE t + opt.chargeProfile t * pC t - opt.chargeProfile t * pD t) :=
  rfl

theorem schedulePrice_eq_discharge {T : ℕ} (pE pC pD : Fin T → ℝ) (opt : ScheduleOption T) :
    schedulePrice pE pC pD opt =
      ∑ t : Fin T,
        (opt.capProfile t * pE t + opt.chargeProfile t * pC t +
          opt.dischargeProfile t * pD t) := by
  rw [schedulePrice_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ScheduleOption.dischargeProfile_apply]
  ring

/-- Net utility `v - price` gained by a user from selecting schedule option `opt`. -/
def scheduleUtility {T : ℕ} (pE pC pD : Fin T → ℝ) (opt : ScheduleOption T) : ℝ :=
  opt.valuation - schedulePrice pE pC pD opt

theorem scheduleUtility_def {T : ℕ} (pE pC pD : Fin T → ℝ) (opt : ScheduleOption T) :
    scheduleUtility pE pC pD opt = opt.valuation - schedulePrice pE pC pD opt :=
  rfl

/-- Objective value of the offline Fenchel dual problem for battery `b` and dual variables `d`. -/
def dualObj {N T : ℕ} (b : BatteryParams) (d : DualVars N T) : ℝ :=
  ∑ n : Fin N, d.u n +
    ∑ t : Fin T, (b.eCap * d.pE t + b.pChargeCap * d.pC t + b.pDischargeCap * d.pD t)

theorem dualObj_def {N T : ℕ} (b : BatteryParams) (d : DualVars N T) :
    dualObj b d =
      ∑ n : Fin N, d.u n +
        ∑ t : Fin T, (b.eCap * d.pE t + b.pChargeCap * d.pC t + b.pDischargeCap * d.pD t) :=
  rfl

/-- Feasibility for the offline Fenchel dual problem. -/
def IsDualFeasible {N T : ℕ} (reqs : Fin N → StorageRequest T) (d : DualVars N T) : Prop :=
  (∀ n, 0 ≤ d.u n) ∧
    (∀ t, 0 ≤ d.pE t) ∧
    (∀ t, 0 ≤ d.pC t) ∧
    (∀ t, 0 ≤ d.pD t) ∧
    ∀ n s, scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s) ≤ d.u n

theorem isDualFeasible_def {N T : ℕ} (reqs : Fin N → StorageRequest T) (d : DualVars N T) :
    IsDualFeasible reqs d ↔
      (∀ n, 0 ≤ d.u n) ∧
        (∀ t, 0 ≤ d.pE t) ∧
        (∀ t, 0 ≤ d.pC t) ∧
        (∀ t, 0 ≤ d.pD t) ∧
        ∀ n s, scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s) ≤ d.u n :=
  Iff.rfl

/-! ### Best utility and option selection for a single request -/

/-- Maximum achievable utility `max {0, max_s scheduleUtility pE pC pD s}` for a request under
posted prices `pE`, `pC`, `pD`. -/
noncomputable def bestUtility {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) : ℝ :=
  req.options.foldr (fun opt acc ↦ max (scheduleUtility pE pC pD opt) acc) 0

theorem bestUtility_def {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    bestUtility req pE pC pD =
      req.options.foldr (fun opt acc ↦ max (scheduleUtility pE pC pD opt) acc) 0 :=
  rfl

private lemma foldr_max_nonneg {α : Type*} (f : α → ℝ) (l : List α) :
    0 ≤ l.foldr (fun a acc ↦ max (f a) acc) 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih => exact le_max_of_le_right ih

private lemma le_foldr_max_of_mem {α : Type*} (f : α → ℝ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ l.foldr (fun b acc ↦ max (f b) acc) 0 := by
  induction l with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private lemma foldr_max_le {α : Type*} (f : α → ℝ) {l : List α} {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ a ∈ l, f a ≤ m) :
    l.foldr (fun a acc ↦ max (f a) acc) 0 ≤ m := by
  induction l with
  | nil => exact hm0
  | cons a rest ih =>
    refine max_le (hm a List.mem_cons_self) (ih fun b hb ↦ hm b (List.mem_cons_of_mem a hb))

private lemma foldr_max_pos_iff {α : Type*} (f : α → ℝ) (l : List α) :
    0 < l.foldr (fun a acc ↦ max (f a) acc) 0 ↔ ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, lt_max_iff, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨b, hb, hfb⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, hfb⟩
    · rintro ⟨b, rfl | hb, hfb⟩
      · exact Or.inl hfb
      · exact Or.inr ⟨b, hb, hfb⟩

theorem bestUtility_nonneg {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    0 ≤ bestUtility req pE pC pD :=
  foldr_max_nonneg (scheduleUtility pE pC pD) req.options

theorem scheduleUtility_le_bestUtility {T : ℕ} (req : StorageRequest T)
    (pE pC pD : Fin T → ℝ) (s : Fin req.options.length) :
    scheduleUtility pE pC pD (req.optionAt s) ≤ bestUtility req pE pC pD :=
  le_foldr_max_of_mem (scheduleUtility pE pC pD) (req.optionAt_mem s)

theorem bestUtility_le {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s : Fin req.options.length, scheduleUtility pE pC pD (req.optionAt s) ≤ M) :
    bestUtility req pE pC pD ≤ M := by
  refine foldr_max_le (scheduleUtility pE pC pD) hM0 fun opt hopt ↦ ?_
  obtain ⟨s, rfl⟩ := (req.mem_options_iff opt).mp hopt
  exact hM s

theorem bestUtility_pos_iff {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    0 < bestUtility req pE pC pD ↔
      ∃ s : Fin req.options.length, 0 < scheduleUtility pE pC pD (req.optionAt s) := by
  rw [bestUtility_def, foldr_max_pos_iff]
  constructor
  · rintro ⟨opt, hopt, hpos⟩
    obtain ⟨s, rfl⟩ := (req.mem_options_iff opt).mp hopt
    exact ⟨s, hpos⟩
  · rintro ⟨s, hpos⟩
    exact ⟨req.optionAt s, req.optionAt_mem s, hpos⟩

theorem bestUtility_eq_zero_iff {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    bestUtility req pE pC pD = 0 ↔
      ∀ s : Fin req.options.length, scheduleUtility pE pC pD (req.optionAt s) ≤ 0 := by
  have hnonneg := bestUtility_nonneg req pE pC pD
  constructor
  · intro hzero s
    have hle := scheduleUtility_le_bestUtility req pE pC pD s
    linarith
  · intro hle
    exact le_antisymm (bestUtility_le req pE pC pD le_rfl hle) hnonneg

/-- Select the index of a schedule option maximizing `scheduleUtility` whenever `bestUtility > 0`,
and return `none` otherwise. -/
noncomputable def bestOptionIdx? {T : ℕ} (req : StorageRequest T)
    (pE pC pD : Fin T → ℝ) : Option (Fin req.options.length) :=
  (List.finRange req.options.length).foldr
    (fun s acc ↦
      match acc with
      | none =>
        if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
      | some s' =>
        if scheduleUtility pE pC pD (req.optionAt s') ≤
            scheduleUtility pE pC pD (req.optionAt s)
        then some s
        else some s')
    none

theorem bestOptionIdx?_def {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    bestOptionIdx? req pE pC pD =
      (List.finRange req.options.length).foldr
        (fun s acc ↦
          match acc with
          | none =>
            if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
          | some s' =>
            if scheduleUtility pE pC pD (req.optionAt s') ≤
                scheduleUtility pE pC pD (req.optionAt s)
            then some s
            else some s')
        none :=
  rfl

private lemma foldr_pick_none {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    (l : List (Fin req.options.length))
    (h : l.foldr
      (fun s acc ↦
        match acc with
        | none =>
          if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
        | some s' =>
          if scheduleUtility pE pC pD (req.optionAt s') ≤
              scheduleUtility pE pC pD (req.optionAt s)
          then some s
          else some s')
      none = none) :
    ∀ s ∈ l, scheduleUtility pE pC pD (req.optionAt s) ≤ 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr
        (fun s acc ↦
          match acc with
          | none =>
            if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
          | some s' =>
            if scheduleUtility pE pC pD (req.optionAt s') ≤
                scheduleUtility pE pC pD (req.optionAt s)
            then some s
            else some s')
        none with
    | some s' =>
      rw [hrest] at h
      dsimp only at h
      split_ifs at h
    | none =>
      rw [hrest] at h
      dsimp only at h
      have ha : scheduleUtility pE pC pD (req.optionAt a) ≤ 0 := by
        by_contra hlt
        push Not at hlt
        simp [hlt] at h
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ha
      · exact ih hrest s hmem

private lemma foldr_pick_some {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    (l : List (Fin req.options.length)) {sBest : Fin req.options.length}
    (h : l.foldr
      (fun s acc ↦
        match acc with
        | none =>
          if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
        | some s' =>
          if scheduleUtility pE pC pD (req.optionAt s') ≤
              scheduleUtility pE pC pD (req.optionAt s)
          then some s
          else some s')
      none = some sBest) :
    sBest ∈ l ∧ 0 < scheduleUtility pE pC pD (req.optionAt sBest) ∧
      ∀ s ∈ l,
        scheduleUtility pE pC pD (req.optionAt s) ≤
          scheduleUtility pE pC pD (req.optionAt sBest) := by
  induction l generalizing sBest with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr
        (fun s acc ↦
          match acc with
          | none =>
            if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
          | some s' =>
            if scheduleUtility pE pC pD (req.optionAt s') ≤
                scheduleUtility pE pC pD (req.optionAt s)
            then some s
            else some s')
        none with
    | none =>
      rw [hrest] at h
      dsimp only at h
      split_ifs at h with hpos
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, hpos, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact le_rfl
        · exact (foldr_pick_none req pE pC pD rest hrest s hmem).trans hpos.le
    | some s' =>
      rw [hrest] at h
      dsimp only at h
      obtain ⟨hs'mem, hs'pos, hs'max⟩ := ih hrest
      split_ifs at h with hle
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, lt_of_lt_of_le hs'pos hle, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact le_rfl
        · exact (hs'max s hmem).trans hle
      · obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem a hs'mem, hs'pos, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact (lt_of_not_ge hle).le
        · exact hs'max s hmem

theorem bestOptionIdx?_eq_none_iff {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    bestOptionIdx? req pE pC pD = none ↔ bestUtility req pE pC pD = 0 := by
  rw [bestUtility_eq_zero_iff]
  constructor
  · intro hnone s
    exact foldr_pick_none req pE pC pD (List.finRange req.options.length) hnone s
      (List.mem_finRange s)
  · intro hle
    cases hres : bestOptionIdx? req pE pC pD with
    | none => rfl
    | some sBest =>
      obtain ⟨_, hpos, _⟩ :=
        foldr_pick_some req pE pC pD (List.finRange req.options.length) hres
      exact (not_lt_of_ge (hle sBest) hpos).elim

theorem bestOptionIdx?_eq_some_spec {T : ℕ} (req : StorageRequest T)
    (pE pC pD : Fin T → ℝ) {s : Fin req.options.length}
    (hs : bestOptionIdx? req pE pC pD = some s) :
    0 < bestUtility req pE pC pD ∧
      scheduleUtility pE pC pD (req.optionAt s) = bestUtility req pE pC pD ∧
      ∀ s' : Fin req.options.length,
        scheduleUtility pE pC pD (req.optionAt s') ≤ scheduleUtility pE pC pD (req.optionAt s) := by
  obtain ⟨_, hpos, hmax⟩ :=
    foldr_pick_some req pE pC pD (List.finRange req.options.length) hs
  have hmaxAll : ∀ s' : Fin req.options.length,
      scheduleUtility pE pC pD (req.optionAt s') ≤
        scheduleUtility pE pC pD (req.optionAt s) :=
    fun s' ↦ hmax s' (List.mem_finRange s')
  have heq :
      scheduleUtility pE pC pD (req.optionAt s) = bestUtility req pE pC pD :=
    le_antisymm (scheduleUtility_le_bestUtility req pE pC pD s)
      (bestUtility_le req pE pC pD hpos.le hmaxAll)
  exact ⟨heq ▸ hpos, heq, hmaxAll⟩

theorem bestOptionIdx?_isSome_iff {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ) :
    (bestOptionIdx? req pE pC pD).isSome ↔ 0 < bestUtility req pE pC pD := by
  cases hres : bestOptionIdx? req pE pC pD with
  | none =>
    have hzero := (bestOptionIdx?_eq_none_iff req pE pC pD).mp hres
    simp [hzero]
  | some s =>
    obtain ⟨hpos, _, _⟩ := bestOptionIdx?_eq_some_spec req pE pC pD hres
    simp [hpos]

/-! ### Benchmark sanity checks on paper examples -/

example :
    let opt : ScheduleOption 4 :=
      ⟨0, 3, ![5, 5, 5, 0], ![5, 0, -5, 0], (1 / 2 : ℝ)⟩
    opt.IsCausal ∧ opt.IsChargeBalanced := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  · intro t; fin_cases t <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]
  · intro t; fin_cases t <;> norm_num
  · intro t; fin_cases t <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]

example :
    let b : BatteryParams := ⟨5, 5, 5⟩
    let opt : ScheduleOption 3 := ⟨0, 2, ![1, 1, 0], ![1, 0, -1], 1⟩
    let req : StorageRequest 3 := ⟨0, [opt]⟩
    let reqs : Fin 1 → StorageRequest 3 := fun _ ↦ req
    let pb : PriceBounds := ⟨1 / 6, 1, 1 / 6, 1, 1 / 6, 1⟩
    b.Pos ∧ opt.IsStrictPrefixEnergy ∧ opt.IsCausal ∧
      pb.PosOrder ∧ pb.EqualPowerRatio ∧
      capValuationLowerBound reqs = 1 / 6 ∧
      capValuationUpperBound reqs = 1 := by
  dsimp only
  have hprefix :
      (⟨0, 2, ![1, 1, 0], ![1, 0, -1], 1⟩ : ScheduleOption 3).IsStrictPrefixEnergy := by
    intro t
    fin_cases t <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  have hcausal :
      (⟨0, 2, ![1, 1, 0], ![1, 0, -1], 1⟩ : ScheduleOption 3).IsCausal := by
    refine hprefix.isCausal_of_nonneg_sum_zero ?_ ?_
    · intro t; fin_cases t <;> norm_num
    · simp [Fin.sum_univ_three]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, hprefix, hcausal,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    rfl, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine (capValuationLowerBound_le _ 0 ⟨0, by simp⟩ ?_).trans_eq ?_
      · simp [StorageRequest.optionAt, Fin.sum_univ_three]
      · simp [StorageRequest.optionAt, Fin.sum_univ_three]
        norm_num
    · refine le_capValuationLowerBound _ ⟨0, ⟨0, by simp⟩, ?_⟩ ?_
      · simp [StorageRequest.optionAt, Fin.sum_univ_three]
      · intro n s _
        fin_cases n
        fin_cases s
        simp [StorageRequest.optionAt, Fin.sum_univ_three]
        norm_num
  · refine le_antisymm ?_ ?_
    · refine capValuationUpperBound_le _ ⟨0, ⟨0, by simp⟩, 0, ?_⟩ ?_
      · simp [StorageRequest.optionAt]
      · intro n s t hpos
        fin_cases n
        fin_cases s
        fin_cases t <;> simp [StorageRequest.optionAt] at hpos ⊢
    · refine le_trans ?_ (le_capValuationUpperBound _ 0 ⟨0, by simp⟩ 0 ?_)
      · simp [StorageRequest.optionAt]
      · simp [StorageRequest.optionAt]

end Papers.arxiv_2110_02396
