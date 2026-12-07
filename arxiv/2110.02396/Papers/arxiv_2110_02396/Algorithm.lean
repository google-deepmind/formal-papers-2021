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

public import PaperLib.Optimization.Combinatorial.PostedPricing
public import Papers.arxiv_2110_02396.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Online Algorithm and State Invariants

Exponential posted-price functions, the online primal-dual scheduling algorithm
`CommunityEnergyScheduling` (both the unguarded formulation and a capacity/power-guarded
variant), state consistency invariants, integer primal feasibility of the guarded algorithm,
and dual feasibility and energy overshoot bounds under non-cancelling arrivals for
`arXiv:2110.02396v3` ("An Online Scheduling Algorithm for a Community Energy Storage System" by
Nathaniel Tucker and Mahnoosh Alizadeh).

## Main declarations

- **Exponential posted prices**: `energyPrice`, `chargePrice`, `dischargePrice`, boundary values
  at zero and full capacity/power, positivity, monotonicity/antitonicity, and sign lemmas for
  `chargePrice - dischargePrice`.
- **Online Algorithm 1**: `initCESState`, `acceptOptionState`, `rejectOptionState`, `stepCES`,
  `runCESPrefix`, `runCES`.
- **Capacity/power-guarded Algorithm 1**: `IsStepFeasible`, `bestFeasibleOptionIdx?`,
  `bestFeasibleOptionIdx?_eq_some_spec`, `bestFeasibleOptionIdx?_eq_none_iff`,
  `bestFeasibleOptionIdx?_eq_bestOptionIdx?_of_feasible`, `stepCESGuarded`,
  `runCESGuardedPrefix`, `runCESGuarded`.
- **Consistency, feasibility, and non-cancelling dual invariants**: `IsStateConsistent`,
  `isStateConsistent_init`, `isStateConsistent_stepCES`, `isStateConsistent_runCESPrefix`,
  `isStateConsistent_runCES`, `isStateConsistent_runCESGuardedPrefix`,
  `isStateConsistent_runCESGuarded`, `isIntegerPrimalFeasible_runCESGuardedPrefix`,
  `isIntegerPrimalFeasible_runCESGuarded`, `NonCancelling`, prefix monotonicity of `yE`, `yC`,
  and `schedulePrice`, `isDualFeasible_runCES`, `runCES_eq_runCESGuarded_of_feasible`, and
  `runCES_yE_overshoot_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Section 3.1:
  - Eq. (12): `energyPrice`.
  - Eq. (15): `chargePrice`.
  - Eq. (16): `dischargePrice`.
  - Algorithm 1 (`\label{algorithm}`, `CommunityEnergyScheduling`): `initCESState`, `stepCES`,
    `runCESPrefix`, `runCES`.
  - Guarded hard-constraint variant enforcing Eqs. (5d)-(5f): `IsStepFeasible`,
    `bestFeasibleOptionIdx?`, `stepCESGuarded`, `runCESGuardedPrefix`, `runCESGuarded`.

## Formalization Notes

Algorithm 1 in `arXiv:2110.02396v3` uses unguarded posted-price updates, which do not by
themselves prevent a single accepted schedule from overshooting battery capacity or power bounds,
and under concurrent charging/discharging cancellations posted schedule prices can decrease across
steps so dual feasibility at the final prices can fail. We formalize both the unguarded algorithm
(and prove an explicit `(1 + δE) * b.eCap` capacity overshoot bound together with dual feasibility
under `NonCancelling`) and the capacity/power-guarded variant (`runCESGuarded`), which guarantees
`IsIntegerPrimalFeasible` unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-! ### Exponential pricing functions -/

/-- Posted marginal price for reserved energy capacity `y` at battery parameters `b` and bounds
`pb`. -/
noncomputable def energyPrice (b : BatteryParams) (pb : PriceBounds) (y : ℝ) : ℝ :=
  Optimization.expPostedPrice pb.lE pb.uE b.eCap y

/-- Posted marginal price for net charging power `y` at battery parameters `b` and bounds `pb`. -/
noncomputable def chargePrice (b : BatteryParams) (pb : PriceBounds) (y : ℝ) : ℝ :=
  Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap y

/-- Posted marginal price for discharging power corresponding to net charging power `y`
(evaluated at `-y`) at battery parameters `b` and bounds `pb`. -/
noncomputable def dischargePrice (b : BatteryParams) (pb : PriceBounds) (y : ℝ) : ℝ :=
  Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap (-y)

theorem energyPrice_def (b : BatteryParams) (pb : PriceBounds) (y : ℝ) :
    energyPrice b pb y = Optimization.expPostedPrice pb.lE pb.uE b.eCap y :=
  rfl

theorem chargePrice_def (b : BatteryParams) (pb : PriceBounds) (y : ℝ) :
    chargePrice b pb y = Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap y :=
  rfl

theorem dischargePrice_def (b : BatteryParams) (pb : PriceBounds) (y : ℝ) :
    dischargePrice b pb y = Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap (-y) :=
  rfl

theorem energyPrice_zero {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    energyPrice b pb 0 = pb.lE / 6 :=
  Optimization.expPostedPrice_zero hpb.1 hpb.2.1 hb.1.ne'

theorem energyPrice_eCap {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    energyPrice b pb b.eCap = pb.uE :=
  Optimization.expPostedPrice_cap hpb.1 hpb.2.1 hb.1

theorem chargePrice_zero {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    chargePrice b pb 0 = pb.lC / 6 :=
  Optimization.expPostedPrice_zero hpb.2.2.1 hpb.2.2.2.1 hb.2.1.ne'

theorem chargePrice_pChargeCap {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    chargePrice b pb b.pChargeCap = pb.uC :=
  Optimization.expPostedPrice_cap hpb.2.2.1 hpb.2.2.2.1 hb.2.1

theorem dischargePrice_zero {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    dischargePrice b pb 0 = pb.lD / 6 := by
  rw [dischargePrice_def, neg_zero]
  exact Optimization.expPostedPrice_zero hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2.ne'

theorem dischargePrice_neg_pDischargeCap {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    dischargePrice b pb (-b.pDischargeCap) = pb.uD := by
  rw [dischargePrice_def, neg_neg]
  exact Optimization.expPostedPrice_cap hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2

theorem energyPrice_pos (b : BatteryParams) {pb : PriceBounds} (hpb : pb.PosOrder) (y : ℝ) :
    0 < energyPrice b pb y :=
  Optimization.expPostedPrice_pos hpb.1 hpb.2.1 b.eCap y

theorem chargePrice_pos (b : BatteryParams) {pb : PriceBounds} (hpb : pb.PosOrder) (y : ℝ) :
    0 < chargePrice b pb y :=
  Optimization.expPostedPrice_pos hpb.2.2.1 hpb.2.2.2.1 b.pChargeCap y

theorem dischargePrice_pos (b : BatteryParams) {pb : PriceBounds} (hpb : pb.PosOrder) (y : ℝ) :
    0 < dischargePrice b pb y :=
  Optimization.expPostedPrice_pos hpb.2.2.2.2.1 hpb.2.2.2.2.2 b.pDischargeCap (-y)

theorem energyPrice_mono {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    Monotone (energyPrice b pb) :=
  Optimization.expPostedPrice_mono hpb.1 hpb.2.1 hb.1

theorem chargePrice_mono {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    Monotone (chargePrice b pb) :=
  Optimization.expPostedPrice_mono hpb.2.2.1 hpb.2.2.2.1 hb.2.1

theorem dischargePrice_antitone {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    Antitone (dischargePrice b pb) :=
  Optimization.expPostedPrice_antitone_neg hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2

theorem chargePrice_sub_dischargePrice_mono {b : BatteryParams} {pb : PriceBounds} (hb : b.Pos)
    (hpb : pb.PosOrder) :
    Monotone (fun y ↦ chargePrice b pb y - dischargePrice b pb y) := by
  intro y₁ y₂ hy
  have hc := chargePrice_mono hb hpb hy
  have hd := dischargePrice_antitone hb hpb hy
  linarith

theorem chargePrice_sub_dischargePrice_nonneg_of_nonneg {b : BatteryParams} {pb : PriceBounds}
    (hb : b.Pos) (hpb : pb.PosOrder) (hl : pb.lD ≤ pb.lC) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ chargePrice b pb y - dischargePrice b pb y := by
  have hmono := chargePrice_sub_dischargePrice_mono hb hpb hy
  dsimp only at hmono
  rw [chargePrice_zero hb hpb, dischargePrice_zero hb hpb] at hmono
  linarith

theorem chargePrice_sub_dischargePrice_nonpos_of_nonpos {b : BatteryParams} {pb : PriceBounds}
    (hb : b.Pos) (hpb : pb.PosOrder) (hl : pb.lC ≤ pb.lD) {y : ℝ} (hy : y ≤ 0) :
    chargePrice b pb y - dischargePrice b pb y ≤ 0 := by
  have hmono := chargePrice_sub_dischargePrice_mono hb hpb hy
  dsimp only at hmono
  rw [chargePrice_zero hb hpb, dischargePrice_zero hb hpb] at hmono
  linarith

/-! ### Online Algorithm 1 (`CommunityEnergyScheduling`) -/

/-- Initial state of the online CES scheduling algorithm prior to processing any requests. -/
noncomputable def initCESState {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    OnlineCESState N T where
  yE := 0
  yC := 0
  u := 0
  pE := fun _ ↦ energyPrice b pb 0
  pC := fun _ ↦ chargePrice b pb 0
  pD := fun _ ↦ dischargePrice b pb 0
  welfare := 0
  acceptedIdx := fun _ ↦ none

theorem initCESState_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    (initCESState b pb : OnlineCESState N T) =
      { yE := 0
        yC := 0
        u := 0
        pE := fun _ ↦ energyPrice b pb 0
        pC := fun _ ↦ chargePrice b pb 0
        pD := fun _ ↦ dischargePrice b pb 0
        welfare := 0
        acceptedIdx := fun _ ↦ none } :=
  rfl

@[simp] theorem initCESState_yE {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    (initCESState b pb : OnlineCESState N T).yE = 0 := rfl

@[simp] theorem initCESState_yC {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    (initCESState b pb : OnlineCESState N T).yC = 0 := rfl

@[simp] theorem initCESState_u {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    (initCESState b pb : OnlineCESState N T).u = 0 := rfl

@[simp] theorem initCESState_pE {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) (t : Fin T) :
    (initCESState b pb : OnlineCESState N T).pE t = energyPrice b pb 0 := rfl

@[simp] theorem initCESState_pC {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) (t : Fin T) :
    (initCESState b pb : OnlineCESState N T).pC t = chargePrice b pb 0 := rfl

@[simp] theorem initCESState_pD {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) (t : Fin T) :
    (initCESState b pb : OnlineCESState N T).pD t = dischargePrice b pb 0 := rfl

@[simp] theorem initCESState_welfare {N T : ℕ} (b : BatteryParams) (pb : PriceBounds) :
    (initCESState b pb : OnlineCESState N T).welfare = 0 := rfl

@[simp] theorem initCESState_acceptedIdx {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (n : Fin N) :
    (initCESState b pb : OnlineCESState N T).acceptedIdx n = none := rfl

/-- State transition when request `n` is accepted with candidate schedule `sStar`. -/
noncomputable def acceptOptionState {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) : OnlineCESState N T :=
  let opt := (reqs n).optionAt sStar
  { yE := fun t ↦ st.yE t + opt.capProfile t
    yC := fun t ↦ st.yC t + opt.chargeProfile t
    u := Function.update st.u n (scheduleUtility st.pE st.pC st.pD opt)
    pE := fun t ↦ energyPrice b pb (st.yE t + opt.capProfile t)
    pC := fun t ↦ chargePrice b pb (st.yC t + opt.chargeProfile t)
    pD := fun t ↦ dischargePrice b pb (st.yC t + opt.chargeProfile t)
    welfare := st.welfare + opt.valuation
    acceptedIdx := Function.update st.acceptedIdx n (some sStar.1) }

/-- State transition when request `n` is rejected. -/
def rejectOptionState {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    OnlineCESState N T where
  yE := st.yE
  yC := st.yC
  u := Function.update st.u n 0
  pE := st.pE
  pC := st.pC
  pD := st.pD
  welfare := st.welfare
  acceptedIdx := Function.update st.acceptedIdx n none

@[simp] theorem acceptOptionState_yE {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) (t : Fin T) :
    (acceptOptionState b pb reqs st n sStar).yE t =
      st.yE t + ((reqs n).optionAt sStar).capProfile t := rfl

@[simp] theorem acceptOptionState_yC {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) (t : Fin T) :
    (acceptOptionState b pb reqs st n sStar).yC t =
      st.yC t + ((reqs n).optionAt sStar).chargeProfile t := rfl

@[simp] theorem acceptOptionState_u {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) :
    (acceptOptionState b pb reqs st n sStar).u =
      Function.update st.u n (scheduleUtility st.pE st.pC st.pD ((reqs n).optionAt sStar)) := rfl

@[simp] theorem acceptOptionState_pE {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) (t : Fin T) :
    (acceptOptionState b pb reqs st n sStar).pE t =
      energyPrice b pb (st.yE t + ((reqs n).optionAt sStar).capProfile t) := rfl

@[simp] theorem acceptOptionState_pC {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) (t : Fin T) :
    (acceptOptionState b pb reqs st n sStar).pC t =
      chargePrice b pb (st.yC t + ((reqs n).optionAt sStar).chargeProfile t) := rfl

@[simp] theorem acceptOptionState_pD {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) (t : Fin T) :
    (acceptOptionState b pb reqs st n sStar).pD t =
      dischargePrice b pb (st.yC t + ((reqs n).optionAt sStar).chargeProfile t) := rfl

@[simp] theorem acceptOptionState_welfare {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) :
    (acceptOptionState b pb reqs st n sStar).welfare =
      st.welfare + ((reqs n).optionAt sStar).valuation := rfl

@[simp] theorem acceptOptionState_acceptedIdx {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N)
    (sStar : Fin (reqs n).options.length) :
    (acceptOptionState b pb reqs st n sStar).acceptedIdx =
      Function.update st.acceptedIdx n (some sStar.1) := rfl

@[simp] theorem rejectOptionState_yE {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).yE = st.yE := rfl

@[simp] theorem rejectOptionState_yC {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).yC = st.yC := rfl

@[simp] theorem rejectOptionState_u {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).u = Function.update st.u n 0 := rfl

@[simp] theorem rejectOptionState_pE {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).pE = st.pE := rfl

@[simp] theorem rejectOptionState_pC {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).pC = st.pC := rfl

@[simp] theorem rejectOptionState_pD {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).pD = st.pD := rfl

@[simp] theorem rejectOptionState_welfare {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).welfare = st.welfare := rfl

@[simp] theorem rejectOptionState_acceptedIdx {N T : ℕ} (st : OnlineCESState N T) (n : Fin N) :
    (rejectOptionState st n).acceptedIdx = Function.update st.acceptedIdx n none := rfl

/-- Single online scheduling step of `CommunityEnergyScheduling` for request `n`. -/
noncomputable def stepCES {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N) :
    OnlineCESState N T :=
  match bestOptionIdx? (reqs n) st.pE st.pC st.pD with
  | none => rejectOptionState st n
  | some sStar => acceptOptionState b pb reqs st n sStar

theorem stepCES_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N) :
    stepCES b pb reqs st n =
      match bestOptionIdx? (reqs n) st.pE st.pC st.pD with
      | none => rejectOptionState st n
      | some sStar => acceptOptionState b pb reqs st n sStar :=
  rfl

/-- Online prefix execution of `CommunityEnergyScheduling` after processing the first `k`
requests. -/
noncomputable def runCESPrefix {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) : ℕ → OnlineCESState N T
  | 0 => initCESState b pb
  | k + 1 =>
    if hk : k < N then
      stepCES b pb reqs (runCESPrefix b pb reqs k) ⟨k, hk⟩
    else
      runCESPrefix b pb reqs k

@[simp]
theorem runCESPrefix_zero {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    runCESPrefix b pb reqs 0 = initCESState b pb :=
  rfl

theorem runCESPrefix_succ {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) :
    runCESPrefix b pb reqs (k + 1) =
      if hk : k < N then
        stepCES b pb reqs (runCESPrefix b pb reqs k) ⟨k, hk⟩
      else
        runCESPrefix b pb reqs k :=
  rfl

@[simp]
theorem runCESPrefix_succ_of_lt {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : k < N) :
    runCESPrefix b pb reqs (k + 1) =
      stepCES b pb reqs (runCESPrefix b pb reqs k) ⟨k, hk⟩ := by
  rw [runCESPrefix_succ]
  simp [hk]

@[simp]
theorem runCESPrefix_succ_of_ge {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : N ≤ k) :
    runCESPrefix b pb reqs (k + 1) = runCESPrefix b pb reqs k := by
  rw [runCESPrefix_succ]
  simp [not_lt.mpr hk]

/-- Final state returned by `CommunityEnergyScheduling` after all `N` requests. -/
noncomputable def runCES {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) : OnlineCESState N T :=
  runCESPrefix b pb reqs N

theorem runCES_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    runCES b pb reqs = runCESPrefix b pb reqs N :=
  rfl

/-! ### Capacity/power-guarded Algorithm 1 -/

/-- One-step primal feasibility predicate checking whether adding `opt` to cumulative energy `yE`
and net charging power `yC` respects all battery capacity and power bounds. -/
def IsStepFeasible {T : ℕ} (b : BatteryParams) (yE yC : Fin T → ℝ)
    (opt : ScheduleOption T) : Prop :=
  (∀ t : Fin T, yE t + opt.capProfile t ≤ b.eCap) ∧
    (∀ t : Fin T, yC t + opt.chargeProfile t ≤ b.pChargeCap) ∧
    (∀ t : Fin T, -b.pDischargeCap ≤ yC t + opt.chargeProfile t)

theorem isStepFeasible_def {T : ℕ} (b : BatteryParams) (yE yC : Fin T → ℝ)
    (opt : ScheduleOption T) :
    IsStepFeasible b yE yC opt ↔
      (∀ t : Fin T, yE t + opt.capProfile t ≤ b.eCap) ∧
        (∀ t : Fin T, yC t + opt.chargeProfile t ≤ b.pChargeCap) ∧
        (∀ t : Fin T, -b.pDischargeCap ≤ yC t + opt.chargeProfile t) :=
  Iff.rfl

/-- Select the index of a step-feasible schedule option maximizing `scheduleUtility` whenever
at least one step-feasible option has strictly positive utility, and `none` otherwise. -/
noncomputable def bestFeasibleOptionIdx? {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) : Option (Fin req.options.length) :=
  (List.finRange req.options.length).foldr
    (fun s acc ↦
      @ite _ (IsStepFeasible b yE yC (req.optionAt s)) (Classical.propDecidable _)
        (match acc with
        | none =>
          if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
        | some s' =>
          if scheduleUtility pE pC pD (req.optionAt s') ≤
              scheduleUtility pE pC pD (req.optionAt s)
          then some s
          else some s')
        acc)
    none

theorem bestFeasibleOptionIdx?_def {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) :
    bestFeasibleOptionIdx? b req yE yC pE pC pD =
      (List.finRange req.options.length).foldr
        (fun s acc ↦
          @ite _ (IsStepFeasible b yE yC (req.optionAt s)) (Classical.propDecidable _)
            (match acc with
            | none =>
              if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
            | some s' =>
              if scheduleUtility pE pC pD (req.optionAt s') ≤
                  scheduleUtility pE pC pD (req.optionAt s)
              then some s
              else some s')
            acc)
        none :=
  rfl

private noncomputable def unfStep {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    (s : Fin req.options.length) (acc : Option (Fin req.options.length)) :
    Option (Fin req.options.length) :=
  match acc with
  | none => if 0 < scheduleUtility pE pC pD (req.optionAt s) then some s else none
  | some s' =>
    if scheduleUtility pE pC pD (req.optionAt s') ≤
        scheduleUtility pE pC pD (req.optionAt s)
    then some s
    else some s'

private noncomputable def feasStep {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) (s : Fin req.options.length)
    (acc : Option (Fin req.options.length)) : Option (Fin req.options.length) :=
  @ite _ (IsStepFeasible b yE yC (req.optionAt s)) (Classical.propDecidable _)
    (unfStep req pE pC pD s acc) acc

private lemma foldr_unfiltered_none {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    (l : List (Fin req.options.length))
    (h : l.foldr (unfStep req pE pC pD) none = none) :
    ∀ s ∈ l, scheduleUtility pE pC pD (req.optionAt s) ≤ 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr (unfStep req pE pC pD) none with
    | some s' =>
      rw [hrest, unfStep] at h
      split_ifs at h
    | none =>
      rw [hrest, unfStep] at h
      have ha : scheduleUtility pE pC pD (req.optionAt a) ≤ 0 := by
        by_contra hlt
        push Not at hlt
        simp [hlt] at h
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ha
      · exact ih hrest s hmem

private lemma foldr_unfiltered_some {T : ℕ} (req : StorageRequest T) (pE pC pD : Fin T → ℝ)
    (l : List (Fin req.options.length)) {sBest : Fin req.options.length}
    (h : l.foldr (unfStep req pE pC pD) none = some sBest) :
    sBest ∈ l ∧ 0 < scheduleUtility pE pC pD (req.optionAt sBest) ∧
      ∀ s ∈ l,
        scheduleUtility pE pC pD (req.optionAt s) ≤
          scheduleUtility pE pC pD (req.optionAt sBest) := by
  induction l generalizing sBest with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr (unfStep req pE pC pD) none with
    | none =>
      rw [hrest, unfStep] at h
      split_ifs at h with hpos
      obtain rfl := Option.some.inj h
      refine ⟨List.mem_cons_self, hpos, fun s hs ↦ ?_⟩
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact le_rfl
      · exact (foldr_unfiltered_none req pE pC pD rest hrest s hmem).trans hpos.le
    | some s' =>
      rw [hrest, unfStep] at h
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

private lemma foldr_feasible_none {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) (l : List (Fin req.options.length))
    (h : l.foldr (feasStep b req yE yC pE pC pD) none = none) :
    ∀ s ∈ l, IsStepFeasible b yE yC (req.optionAt s) →
      scheduleUtility pE pC pD (req.optionAt s) ≤ 0 := by
  classical
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr (feasStep b req yE yC pE pC pD) none with
    | some s' =>
      rw [hrest, feasStep] at h
      by_cases hfa : IsStepFeasible b yE yC (req.optionAt a)
      · rw [ite_eq_left hfa, unfStep] at h
        split_ifs at h
      · rw [ite_eq_right hfa] at h
        cases h
    | none =>
      rw [hrest, feasStep] at h
      have ha : IsStepFeasible b yE yC (req.optionAt a) →
          scheduleUtility pE pC pD (req.optionAt a) ≤ 0 := by
        intro hfa
        rw [ite_eq_left hfa, unfStep] at h
        by_contra hlt
        push Not at hlt
        simp [hlt] at h
      intro s hs hfs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ha hfs
      · exact ih hrest s hmem hfs

private lemma foldr_feasible_some {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) (l : List (Fin req.options.length))
    {sBest : Fin req.options.length}
    (h : l.foldr (feasStep b req yE yC pE pC pD) none = some sBest) :
    sBest ∈ l ∧ IsStepFeasible b yE yC (req.optionAt sBest) ∧
      0 < scheduleUtility pE pC pD (req.optionAt sBest) ∧
      ∀ s ∈ l, IsStepFeasible b yE yC (req.optionAt s) →
        scheduleUtility pE pC pD (req.optionAt s) ≤
          scheduleUtility pE pC pD (req.optionAt sBest) := by
  classical
  induction l generalizing sBest with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    cases hrest : rest.foldr (feasStep b req yE yC pE pC pD) none with
    | none =>
      rw [hrest, feasStep] at h
      by_cases hfa : IsStepFeasible b yE yC (req.optionAt a)
      · rw [ite_eq_left hfa, unfStep] at h
        split_ifs at h with hpos
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, hfa, hpos, fun s hs hfs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact le_rfl
        · exact (foldr_feasible_none b req yE yC pE pC pD rest hrest s hmem hfs).trans hpos.le
      · rw [ite_eq_right hfa] at h
        cases h
    | some s' =>
      rw [hrest, feasStep] at h
      obtain ⟨hs'mem, hs'feas, hs'pos, hs'max⟩ := ih hrest
      by_cases hfa : IsStepFeasible b yE yC (req.optionAt a)
      · rw [ite_eq_left hfa, unfStep] at h
        split_ifs at h with hle
        · obtain rfl := Option.some.inj h
          refine ⟨List.mem_cons_self, hfa, lt_of_lt_of_le hs'pos hle, fun s hs hfs ↦ ?_⟩
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact le_rfl
          · exact (hs'max s hmem hfs).trans hle
        · obtain rfl := Option.some.inj h
          refine ⟨List.mem_cons_of_mem a hs'mem, hs'feas, hs'pos, fun s hs hfs ↦ ?_⟩
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact (lt_of_not_ge hle).le
          · exact hs'max s hmem hfs
      · rw [ite_eq_right hfa] at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem a hs'mem, hs'feas, hs'pos, fun s hs hfs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact (hfa hfs).elim
        · exact hs'max s hmem hfs

theorem bestFeasibleOptionIdx?_eq_some_spec {T : ℕ} (b : BatteryParams)
    (req : StorageRequest T) (yE yC pE pC pD : Fin T → ℝ) {s : Fin req.options.length}
    (hs : bestFeasibleOptionIdx? b req yE yC pE pC pD = some s) :
    IsStepFeasible b yE yC (req.optionAt s) ∧
      0 < scheduleUtility pE pC pD (req.optionAt s) ∧
      ∀ s' : Fin req.options.length,
        IsStepFeasible b yE yC (req.optionAt s') →
          scheduleUtility pE pC pD (req.optionAt s') ≤
            scheduleUtility pE pC pD (req.optionAt s) := by
  obtain ⟨_, hfeas, hpos, hmax⟩ :=
    foldr_feasible_some b req yE yC pE pC pD (List.finRange req.options.length) hs
  exact ⟨hfeas, hpos, fun s' hfs' ↦ hmax s' (List.mem_finRange s') hfs'⟩

theorem bestFeasibleOptionIdx?_eq_none_iff {T : ℕ} (b : BatteryParams)
    (req : StorageRequest T) (yE yC pE pC pD : Fin T → ℝ) :
    bestFeasibleOptionIdx? b req yE yC pE pC pD = none ↔
      ∀ s : Fin req.options.length,
        IsStepFeasible b yE yC (req.optionAt s) →
          scheduleUtility pE pC pD (req.optionAt s) ≤ 0 := by
  constructor
  · intro hnone s hfs
    exact foldr_feasible_none b req yE yC pE pC pD (List.finRange req.options.length)
      hnone s (List.mem_finRange s) hfs
  · intro hle
    cases hres : bestFeasibleOptionIdx? b req yE yC pE pC pD with
    | none => rfl
    | some sBest =>
      obtain ⟨hfs, hpos, _⟩ := bestFeasibleOptionIdx?_eq_some_spec b req yE yC pE pC pD hres
      exact (not_lt_of_ge (hle sBest hfs) hpos).elim

private lemma foldr_feasible_eq_unfiltered {T : ℕ} (b : BatteryParams) (req : StorageRequest T)
    (yE yC pE pC pD : Fin T → ℝ) (l : List (Fin req.options.length))
    (hfeas : ∀ s : Fin req.options.length,
      l.foldr (unfStep req pE pC pD) none = some s →
        IsStepFeasible b yE yC (req.optionAt s)) :
    l.foldr (feasStep b req yE yC pE pC pD) none =
      l.foldr (unfStep req pE pC pD) none := by
  classical
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons] at hfeas ⊢
    cases hrest : rest.foldr (unfStep req pE pC pD) none with
    | none =>
      have hrest_eq : rest.foldr (feasStep b req yE yC pE pC pD) none = none :=
        (ih (fun s hs ↦ by rw [hrest] at hs; cases hs)).trans hrest
      rw [hrest_eq, feasStep, unfStep]
      by_cases hpos : 0 < scheduleUtility pE pC pD (req.optionAt a)
      · have hfa : IsStepFeasible b yE yC (req.optionAt a) :=
          hfeas a (by simp [unfStep, hrest, hpos])
        rw [ite_eq_left hfa]
      · by_cases hfa : IsStepFeasible b yE yC (req.optionAt a)
        · rw [ite_eq_left hfa]
        · rw [ite_eq_right hfa]
          simp [hpos]
    | some s' =>
      obtain ⟨_, hs'pos, hs'max⟩ := foldr_unfiltered_some req pE pC pD rest hrest
      by_cases hle :
          scheduleUtility pE pC pD (req.optionAt s') ≤
            scheduleUtility pE pC pD (req.optionAt a)
      · have hfa : IsStepFeasible b yE yC (req.optionAt a) :=
          hfeas a (by simp [unfStep, hrest, hle])
        rw [feasStep, unfStep]
        rw [ite_eq_left hfa, ite_eq_left hle]
        cases hfeas_rest : rest.foldr (feasStep b req yE yC pE pC pD) none with
        | none =>
          rw [unfStep]
          exact ite_eq_left (lt_of_lt_of_le hs'pos hle)
        | some s'' =>
          obtain ⟨hs''mem, _, _, _⟩ :=
            foldr_feasible_some b req yE yC pE pC pD rest hfeas_rest
          have hle'' : scheduleUtility pE pC pD (req.optionAt s'') ≤
              scheduleUtility pE pC pD (req.optionAt a) :=
            (hs'max s'' hs''mem).trans hle
          rw [unfStep]
          exact ite_eq_left hle''
      · have hfs' : IsStepFeasible b yE yC (req.optionAt s') :=
          hfeas s' (by simp [unfStep, hrest, hle])
        have hrest_eq : rest.foldr (feasStep b req yE yC pE pC pD) none = some s' :=
          (ih (fun s hs ↦ by
            rw [hrest] at hs
            obtain rfl := Option.some.inj hs
            exact hfs')).trans hrest
        rw [hrest_eq, feasStep, unfStep]
        rw [ite_eq_right hle]
        by_cases hfa : IsStepFeasible b yE yC (req.optionAt a)
        · rw [ite_eq_left hfa]
        · rw [ite_eq_right hfa]


theorem bestFeasibleOptionIdx?_eq_bestOptionIdx?_of_feasible {T : ℕ} (b : BatteryParams)
    (req : StorageRequest T) (yE yC pE pC pD : Fin T → ℝ)
    (hfeas : ∀ s : Fin req.options.length,
      bestOptionIdx? req pE pC pD = some s → IsStepFeasible b yE yC (req.optionAt s)) :
    bestFeasibleOptionIdx? b req yE yC pE pC pD = bestOptionIdx? req pE pC pD := by
  rw [bestFeasibleOptionIdx?_def, bestOptionIdx?_def]
  exact foldr_feasible_eq_unfiltered b req yE yC pE pC pD (List.finRange req.options.length)
    fun s hs ↦ hfeas s (by rwa [bestOptionIdx?_def])

/-- Single online scheduling step of the capacity/power-guarded variant for request `n`. -/
noncomputable def stepCESGuarded {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N) :
    OnlineCESState N T :=
  match bestFeasibleOptionIdx? b (reqs n) st.yE st.yC st.pE st.pC st.pD with
  | none => rejectOptionState st n
  | some sStar => acceptOptionState b pb reqs st n sStar

theorem stepCESGuarded_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (st : OnlineCESState N T) (n : Fin N) :
    stepCESGuarded b pb reqs st n =
      match bestFeasibleOptionIdx? b (reqs n) st.yE st.yC st.pE st.pC st.pD with
      | none => rejectOptionState st n
      | some sStar => acceptOptionState b pb reqs st n sStar :=
  rfl

/-- Online prefix execution of the guarded CES scheduling algorithm after processing the first
`k` requests. -/
noncomputable def runCESGuardedPrefix {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) : ℕ → OnlineCESState N T
  | 0 => initCESState b pb
  | k + 1 =>
    if hk : k < N then
      stepCESGuarded b pb reqs (runCESGuardedPrefix b pb reqs k) ⟨k, hk⟩
    else
      runCESGuardedPrefix b pb reqs k

@[simp]
theorem runCESGuardedPrefix_zero {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    runCESGuardedPrefix b pb reqs 0 = initCESState b pb :=
  rfl

theorem runCESGuardedPrefix_succ {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) :
    runCESGuardedPrefix b pb reqs (k + 1) =
      if hk : k < N then
        stepCESGuarded b pb reqs (runCESGuardedPrefix b pb reqs k) ⟨k, hk⟩
      else
        runCESGuardedPrefix b pb reqs k :=
  rfl

@[simp]
theorem runCESGuardedPrefix_succ_of_lt {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : k < N) :
    runCESGuardedPrefix b pb reqs (k + 1) =
      stepCESGuarded b pb reqs (runCESGuardedPrefix b pb reqs k) ⟨k, hk⟩ := by
  rw [runCESGuardedPrefix_succ]
  simp [hk]

@[simp]
theorem runCESGuardedPrefix_succ_of_ge {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : N ≤ k) :
    runCESGuardedPrefix b pb reqs (k + 1) = runCESGuardedPrefix b pb reqs k := by
  rw [runCESGuardedPrefix_succ]
  simp [not_lt.mpr hk]

/-- Final state returned by the capacity/power-guarded online CES scheduling algorithm. -/
noncomputable def runCESGuarded {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) : OnlineCESState N T :=
  runCESGuardedPrefix b pb reqs N

theorem runCESGuarded_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    runCESGuarded b pb reqs = runCESGuardedPrefix b pb reqs N :=
  rfl

/-! ### State consistency invariants and guarded primal feasibility -/

/-- State consistency invariant after `k` steps of either the unguarded or guarded online CES
scheduling algorithm. -/
def IsStateConsistent {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) (st : OnlineCESState N T) : Prop :=
  st.yE = totalEnergy reqs (assignmentOfState reqs st) ∧
    st.yC = totalCharge reqs (assignmentOfState reqs st) ∧
    st.welfare = primalWelfare reqs (assignmentOfState reqs st) ∧
    (∀ t : Fin T, st.pE t = energyPrice b pb (st.yE t)) ∧
    (∀ t : Fin T, st.pC t = chargePrice b pb (st.yC t)) ∧
    (∀ t : Fin T, st.pD t = dischargePrice b pb (st.yC t)) ∧
    (∀ n : Fin N, k ≤ n.1 → st.acceptedIdx n = none ∧ st.u n = 0) ∧
    (∀ n : Fin N, ∀ m : ℕ, st.acceptedIdx n = some m →
      ∃ s : Fin (reqs n).options.length, s.1 = m) ∧
    (∀ n : Fin N, 0 ≤ st.u n)

theorem isStateConsistent_def {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) (st : OnlineCESState N T) :
    IsStateConsistent b pb reqs k st ↔
      st.yE = totalEnergy reqs (assignmentOfState reqs st) ∧
        st.yC = totalCharge reqs (assignmentOfState reqs st) ∧
        st.welfare = primalWelfare reqs (assignmentOfState reqs st) ∧
        (∀ t : Fin T, st.pE t = energyPrice b pb (st.yE t)) ∧
        (∀ t : Fin T, st.pC t = chargePrice b pb (st.yC t)) ∧
        (∀ t : Fin T, st.pD t = dischargePrice b pb (st.yC t)) ∧
        (∀ n : Fin N, k ≤ n.1 → st.acceptedIdx n = none ∧ st.u n = 0) ∧
        (∀ n : Fin N, ∀ m : ℕ, st.acceptedIdx n = some m →
          ∃ s : Fin (reqs n).options.length, s.1 = m) ∧
        (∀ n : Fin N, 0 ≤ st.u n) :=
  Iff.rfl

theorem isStateConsistent_init {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    IsStateConsistent b pb reqs 0 (initCESState b pb) := by
  have hass : assignmentOfState reqs (initCESState b pb : OnlineCESState N T) = fun _ _ ↦ 0 := by
    funext n s
    simp [assignmentOfState_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t; simp [hass, totalEnergy_zero]
  · funext t; simp [hass, totalCharge_zero]
  · simp [hass, primalWelfare_zero]
  · intro t; simp
  · intro t; simp
  · intro t; simp
  · intro n _; simp
  · intro n m h; simp at h
  · intro n; simp

private lemma sum_update_acceptedIdx {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (st st' : OnlineCESState N T) (n : Fin N) (sStar : Fin (reqs n).options.length)
    (hnone : st.acceptedIdx n = none)
    (hupd : st'.acceptedIdx = Function.update st.acceptedIdx n (some sStar.1))
    (f : ∀ m : Fin N, Fin (reqs m).options.length → ℝ) :
    ∑ m : Fin N, ∑ s : Fin (reqs m).options.length, f m s * assignmentOfState reqs st' m s =
      (∑ m : Fin N, ∑ s : Fin (reqs m).options.length, f m s * assignmentOfState reqs st m s) +
        f n sStar := by
  have hne : ∀ m ≠ n, ∀ s : Fin (reqs m).options.length,
      f m s * assignmentOfState reqs st' m s = f m s * assignmentOfState reqs st m s := by
    intro m hm s
    simp [assignmentOfState_def, hupd, Function.update_of_ne hm]
  have hzero : ∑ s : Fin (reqs n).options.length, f n s * assignmentOfState reqs st n s = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [assignmentOfState_of_none reqs st s hnone]
  have hone :
      ∑ s : Fin (reqs n).options.length, f n s * assignmentOfState reqs st' n s = f n sStar := by
    rw [Finset.sum_eq_single sStar]
    · have heq : st'.acceptedIdx n = some sStar.1 := by simp [hupd]
      rw [assignmentOfState_of_eq_some reqs st' heq, mul_one]
    · intro s _ hs
      have hne' : st'.acceptedIdx n ≠ some s.1 := by
        simp only [hupd, Function.update_self, ne_eq, Option.some.injEq]
        exact fun hval ↦ hs (Fin.ext hval.symm)
      rw [assignmentOfState_of_ne reqs st' hne', mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ sStar)).elim
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ (fun m ↦ ∑ s, f m s * assignmentOfState reqs st m s)
      (Finset.mem_univ n)]
  have hrest :
      ∑ m ∈ Finset.univ.erase n, ∑ s : Fin (reqs m).options.length,
          f m s * assignmentOfState reqs st' m s =
        ∑ m ∈ Finset.univ.erase n, ∑ s : Fin (reqs m).options.length,
          f m s * assignmentOfState reqs st m s := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact hne m (Finset.mem_erase.mp hm).1 s
  rw [hone, hzero, hrest, zero_add]
  ring

private lemma isStateConsistent_rejectOptionState {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {k : ℕ} {st : OnlineCESState N T} {n : Fin N}
    (hst : IsStateConsistent b pb reqs k st) (hn : n.1 = k) :
    IsStateConsistent b pb reqs (k + 1) (rejectOptionState st n) := by
  obtain ⟨hyE, hyC, hw, hpE, hpC, hpD, hrem, hvalid, hu⟩ := hst
  have hn_none : st.acceptedIdx n = none := (hrem n (by omega)).1
  have hacc : (rejectOptionState st n).acceptedIdx = st.acceptedIdx := by
    funext m
    by_cases hm : m = n
    · subst hm; simp [hn_none]
    · simp [Function.update_of_ne hm]
  have hass : assignmentOfState reqs (rejectOptionState st n) = assignmentOfState reqs st := by
    funext m s
    rw [assignmentOfState_def, assignmentOfState_def, hacc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hass] using hyE
  · simpa [hass] using hyC
  · simpa [hass] using hw
  · simpa using hpE
  · simpa using hpC
  · simpa using hpD
  · intro m hm
    have hne : m ≠ n := by intro heq; subst heq; omega
    simpa [Function.update_of_ne hne] using hrem m (by omega)
  · intro m v hv
    rw [hacc] at hv
    exact hvalid m v hv
  · intro m
    by_cases hm : m = n
    · subst hm; simp
    · simpa [Function.update_of_ne hm] using hu m

private lemma isStateConsistent_acceptOptionState {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {k : ℕ} {st : OnlineCESState N T} {n : Fin N}
    {sStar : Fin (reqs n).options.length}
    (hst : IsStateConsistent b pb reqs k st) (hn : n.1 = k)
    (hu_pos : 0 ≤ scheduleUtility st.pE st.pC st.pD ((reqs n).optionAt sStar)) :
    IsStateConsistent b pb reqs (k + 1) (acceptOptionState b pb reqs st n sStar) := by
  obtain ⟨hyE, hyC, hw, _, _, _, hrem, hvalid, hu⟩ := hst
  have hn_none : st.acceptedIdx n = none := (hrem n (by omega)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t
    rw [acceptOptionState_yE, totalEnergy_def]
    have hs := sum_update_acceptedIdx reqs st (acceptOptionState b pb reqs st n sStar) n sStar
      hn_none rfl (fun m s ↦ ((reqs m).optionAt s).capProfile t)
    have hyEt : st.yE t =
        ∑ m : Fin N, ∑ s : Fin (reqs m).options.length,
          ((reqs m).optionAt s).capProfile t * assignmentOfState reqs st m s := by
      simpa [totalEnergy_def] using congrFun hyE t
    linarith
  · funext t
    rw [acceptOptionState_yC, totalCharge_def]
    have hs := sum_update_acceptedIdx reqs st (acceptOptionState b pb reqs st n sStar) n sStar
      hn_none rfl (fun m s ↦ ((reqs m).optionAt s).chargeProfile t)
    have hyCt : st.yC t =
        ∑ m : Fin N, ∑ s : Fin (reqs m).options.length,
          ((reqs m).optionAt s).chargeProfile t * assignmentOfState reqs st m s := by
      simpa [totalCharge_def] using congrFun hyC t
    linarith
  · rw [acceptOptionState_welfare, primalWelfare_def]
    have hs := sum_update_acceptedIdx reqs st (acceptOptionState b pb reqs st n sStar) n sStar
      hn_none rfl (fun m s ↦ ((reqs m).optionAt s).valuation)
    rw [hw, primalWelfare_def]
    linarith
  · intro t; simp
  · intro t; simp
  · intro t; simp
  · intro m hm
    have hne : m ≠ n := by intro heq; subst heq; omega
    simpa [Function.update_of_ne hne] using hrem m (by omega)
  · intro m v hv
    by_cases hm : m = n
    · subst hm
      simp only [acceptOptionState_acceptedIdx, Function.update_self, Option.some.injEq] at hv
      exact ⟨sStar, hv⟩
    · simp only [acceptOptionState_acceptedIdx, Function.update_of_ne hm] at hv
      exact hvalid m v hv
  · intro m
    by_cases hm : m = n
    · subst hm
      simpa using hu_pos
    · simpa [Function.update_of_ne hm] using hu m

theorem isStateConsistent_stepCES {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {k : ℕ} {st : OnlineCESState N T} {n : Fin N}
    (hst : IsStateConsistent b pb reqs k st) (hn : n.1 = k) :
    IsStateConsistent b pb reqs (k + 1) (stepCES b pb reqs st n) := by
  rw [stepCES_def]
  cases hbest : bestOptionIdx? (reqs n) st.pE st.pC st.pD with
  | none => exact isStateConsistent_rejectOptionState hst hn
  | some sStar =>
    obtain ⟨_, heq, _⟩ := bestOptionIdx?_eq_some_spec (reqs n) st.pE st.pC st.pD hbest
    have hnonneg : 0 ≤ scheduleUtility st.pE st.pC st.pD ((reqs n).optionAt sStar) := by
      rw [heq]
      exact bestUtility_nonneg (reqs n) st.pE st.pC st.pD
    exact isStateConsistent_acceptOptionState hst hn hnonneg

theorem isStateConsistent_stepCESGuarded {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {k : ℕ} {st : OnlineCESState N T} {n : Fin N}
    (hst : IsStateConsistent b pb reqs k st) (hn : n.1 = k) :
    IsStateConsistent b pb reqs (k + 1) (stepCESGuarded b pb reqs st n) := by
  rw [stepCESGuarded_def]
  cases hbest : bestFeasibleOptionIdx? b (reqs n) st.yE st.yC st.pE st.pC st.pD with
  | none => exact isStateConsistent_rejectOptionState hst hn
  | some sStar =>
    obtain ⟨_, hpos, _⟩ :=
      bestFeasibleOptionIdx?_eq_some_spec b (reqs n) st.yE st.yC st.pE st.pC st.pD hbest
    exact isStateConsistent_acceptOptionState hst hn hpos.le

theorem isStateConsistent_runCESPrefix {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) :
    IsStateConsistent b pb reqs k (runCESPrefix b pb reqs k) := by
  induction k with
  | zero => exact isStateConsistent_init b pb reqs
  | succ k ih =>
    by_cases hk : k < N
    · rw [runCESPrefix_succ_of_lt b pb reqs hk]
      exact isStateConsistent_stepCES ih rfl
    · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]
      obtain ⟨hyE, hyC, hw, hpE, hpC, hpD, hrem, hvalid, hu⟩ := ih
      exact ⟨hyE, hyC, hw, hpE, hpC, hpD, fun n hn ↦ hrem n (by omega), hvalid, hu⟩

theorem isStateConsistent_runCES {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    IsStateConsistent b pb reqs N (runCES b pb reqs) :=
  isStateConsistent_runCESPrefix b pb reqs N

theorem isStateConsistent_runCESGuardedPrefix {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (k : ℕ) :
    IsStateConsistent b pb reqs k (runCESGuardedPrefix b pb reqs k) := by
  induction k with
  | zero => exact isStateConsistent_init b pb reqs
  | succ k ih =>
    by_cases hk : k < N
    · rw [runCESGuardedPrefix_succ_of_lt b pb reqs hk]
      exact isStateConsistent_stepCESGuarded ih rfl
    · rw [runCESGuardedPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]
      obtain ⟨hyE, hyC, hw, hpE, hpC, hpD, hrem, hvalid, hu⟩ := ih
      exact ⟨hyE, hyC, hw, hpE, hpC, hpD, fun n hn ↦ hrem n (by omega), hvalid, hu⟩

theorem isStateConsistent_runCESGuarded {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) :
    IsStateConsistent b pb reqs N (runCESGuarded b pb reqs) :=
  isStateConsistent_runCESGuardedPrefix b pb reqs N

theorem runCESGuardedPrefix_bounds {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (pb : PriceBounds) (reqs : Fin N → StorageRequest T) (k : ℕ) :
    (∀ t : Fin T, (runCESGuardedPrefix b pb reqs k).yE t ≤ b.eCap) ∧
      (∀ t : Fin T, (runCESGuardedPrefix b pb reqs k).yC t ≤ b.pChargeCap) ∧
      (∀ t : Fin T, -b.pDischargeCap ≤ (runCESGuardedPrefix b pb reqs k).yC t) := by
  induction k with
  | zero =>
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa using BatteryParams.eCap_nonneg hb
    · simpa using BatteryParams.pChargeCap_nonneg hb
    · simpa using neg_nonpos.mpr (BatteryParams.pDischargeCap_nonneg hb)
  | succ k ih =>
    by_cases hk : k < N
    · rw [runCESGuardedPrefix_succ_of_lt b pb reqs hk, stepCESGuarded_def]
      cases hbest : bestFeasibleOptionIdx? b (reqs ⟨k, hk⟩)
          (runCESGuardedPrefix b pb reqs k).yE (runCESGuardedPrefix b pb reqs k).yC
          (runCESGuardedPrefix b pb reqs k).pE (runCESGuardedPrefix b pb reqs k).pC
          (runCESGuardedPrefix b pb reqs k).pD with
      | none => simpa using ih
      | some sStar =>
        obtain ⟨hfeas, _, _⟩ := bestFeasibleOptionIdx?_eq_some_spec b (reqs ⟨k, hk⟩)
          (runCESGuardedPrefix b pb reqs k).yE (runCESGuardedPrefix b pb reqs k).yC
          (runCESGuardedPrefix b pb reqs k).pE (runCESGuardedPrefix b pb reqs k).pC
          (runCESGuardedPrefix b pb reqs k).pD hbest
        simpa [isStepFeasible_def] using hfeas
    · rw [runCESGuardedPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]
      exact ih

theorem isIntegerPrimalFeasible_runCESGuardedPrefix {N T : ℕ} {b : BatteryParams}
    (hb : b.Nonneg) (pb : PriceBounds) (reqs : Fin N → StorageRequest T) (k : ℕ) :
    IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCESGuardedPrefix b pb reqs k)) := by
  obtain ⟨hyE, hyC, _⟩ := isStateConsistent_runCESGuardedPrefix b pb reqs k
  obtain ⟨hbE, hbC, hbD⟩ := runCESGuardedPrefix_bounds hb pb reqs k
  rw [isIntegerPrimalFeasible_iff]
  refine ⟨fun n s ↦ assignmentOfState_zero_or_one reqs _ n s,
    fun n ↦ sum_assignmentOfState_le_one reqs _ n, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← congrFun hyE t]; exact hbE t
  · rw [← congrFun hyC t]; exact hbC t
  · rw [← congrFun hyC t]; exact hbD t

theorem isIntegerPrimalFeasible_runCESGuarded {N T : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (pb : PriceBounds) (reqs : Fin N → StorageRequest T) :
    IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCESGuarded b pb reqs)) :=
  isIntegerPrimalFeasible_runCESGuardedPrefix hb pb reqs N

/-! ### Non-cancelling requests, dual monotonicity, equivalence, and overshoot bound -/

/-- Non-cancelling request sequence: all candidate options reserve nonnegative energy capacity,
and in each time slot `t` all candidate options across all requests agree in sign on net
charging power (all nonnegative or all nonpositive). -/
def NonCancelling {N T : ℕ} (reqs : Fin N → StorageRequest T) : Prop :=
  (∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
    0 ≤ ((reqs n).optionAt s).capProfile t) ∧
    ∀ t : Fin T,
      (∀ (n : Fin N) (s : Fin (reqs n).options.length),
        0 ≤ ((reqs n).optionAt s).chargeProfile t) ∨
      (∀ (n : Fin N) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).chargeProfile t ≤ 0)

theorem nonCancelling_def {N T : ℕ} (reqs : Fin N → StorageRequest T) :
    NonCancelling reqs ↔
      (∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
        0 ≤ ((reqs n).optionAt s).capProfile t) ∧
        ∀ t : Fin T,
          (∀ (n : Fin N) (s : Fin (reqs n).options.length),
            0 ≤ ((reqs n).optionAt s).chargeProfile t) ∨
          (∀ (n : Fin N) (s : Fin (reqs n).options.length),
            ((reqs n).optionAt s).chargeProfile t ≤ 0) :=
  Iff.rfl

theorem runCESPrefix_yE_mono {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} (hnc : NonCancelling reqs) (t : Fin T) :
    Monotone (fun k ↦ (runCESPrefix b pb reqs k).yE t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def]
    cases bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
        (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hnc.1 ⟨k, hk⟩ sStar t]
  · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESPrefix_yE_nonneg {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} (hnc : NonCancelling reqs) (k : ℕ) (t : Fin T) :
    0 ≤ (runCESPrefix b pb reqs k).yE t := by
  simpa using runCESPrefix_yE_mono b pb hnc t (Nat.zero_le k)

theorem runCESGuardedPrefix_yE_mono {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} (hnc : NonCancelling reqs) (t : Fin T) :
    Monotone (fun k ↦ (runCESGuardedPrefix b pb reqs k).yE t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESGuardedPrefix_succ_of_lt b pb reqs hk, stepCESGuarded_def]
    cases bestFeasibleOptionIdx? b (reqs ⟨k, hk⟩) (runCESGuardedPrefix b pb reqs k).yE
        (runCESGuardedPrefix b pb reqs k).yC (runCESGuardedPrefix b pb reqs k).pE
        (runCESGuardedPrefix b pb reqs k).pC (runCESGuardedPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hnc.1 ⟨k, hk⟩ sStar t]
  · rw [runCESGuardedPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESGuardedPrefix_yE_nonneg {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} (hnc : NonCancelling reqs) (k : ℕ) (t : Fin T) :
    0 ≤ (runCESGuardedPrefix b pb reqs k).yE t := by
  simpa using runCESGuardedPrefix_yE_mono b pb hnc t (Nat.zero_le k)

theorem runCESPrefix_yC_mono_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 ≤ ((reqs n).optionAt s).chargeProfile t) :
    Monotone (fun k ↦ (runCESPrefix b pb reqs k).yC t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def]
    cases bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
        (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hc ⟨k, hk⟩ sStar]
  · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESPrefix_yC_nonneg_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 ≤ ((reqs n).optionAt s).chargeProfile t) (k : ℕ) :
    0 ≤ (runCESPrefix b pb reqs k).yC t := by
  simpa using runCESPrefix_yC_mono_of b pb hc (Nat.zero_le k)

theorem runCESPrefix_yC_anti_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).chargeProfile t ≤ 0) :
    Antitone (fun k ↦ (runCESPrefix b pb reqs k).yC t) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def]
    cases bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
        (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hc ⟨k, hk⟩ sStar]
  · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESPrefix_yC_nonpos_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).chargeProfile t ≤ 0) (k : ℕ) :
    (runCESPrefix b pb reqs k).yC t ≤ 0 := by
  simpa using runCESPrefix_yC_anti_of b pb hc (Nat.zero_le k)

theorem runCESGuardedPrefix_yC_mono_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 ≤ ((reqs n).optionAt s).chargeProfile t) :
    Monotone (fun k ↦ (runCESGuardedPrefix b pb reqs k).yC t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESGuardedPrefix_succ_of_lt b pb reqs hk, stepCESGuarded_def]
    cases bestFeasibleOptionIdx? b (reqs ⟨k, hk⟩) (runCESGuardedPrefix b pb reqs k).yE
        (runCESGuardedPrefix b pb reqs k).yC (runCESGuardedPrefix b pb reqs k).pE
        (runCESGuardedPrefix b pb reqs k).pC (runCESGuardedPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hc ⟨k, hk⟩ sStar]
  · rw [runCESGuardedPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESGuardedPrefix_yC_nonneg_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      0 ≤ ((reqs n).optionAt s).chargeProfile t) (k : ℕ) :
    0 ≤ (runCESGuardedPrefix b pb reqs k).yC t := by
  simpa using runCESGuardedPrefix_yC_mono_of b pb hc (Nat.zero_le k)

theorem runCESGuardedPrefix_yC_anti_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).chargeProfile t ≤ 0) :
    Antitone (fun k ↦ (runCESGuardedPrefix b pb reqs k).yC t) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hk : k < N
  · rw [runCESGuardedPrefix_succ_of_lt b pb reqs hk, stepCESGuarded_def]
    cases bestFeasibleOptionIdx? b (reqs ⟨k, hk⟩) (runCESGuardedPrefix b pb reqs k).yE
        (runCESGuardedPrefix b pb reqs k).yC (runCESGuardedPrefix b pb reqs k).pE
        (runCESGuardedPrefix b pb reqs k).pC (runCESGuardedPrefix b pb reqs k).pD with
    | none => simp
    | some sStar => simp [hc ⟨k, hk⟩ sStar]
  · rw [runCESGuardedPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]

theorem runCESGuardedPrefix_yC_nonpos_of {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    {reqs : Fin N → StorageRequest T} {t : Fin T}
    (hc : ∀ (n : Fin N) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).chargeProfile t ≤ 0) (k : ℕ) :
    (runCESGuardedPrefix b pb reqs k).yC t ≤ 0 := by
  simpa using runCESGuardedPrefix_yC_anti_of b pb hc (Nat.zero_le k)

theorem runCESPrefix_schedulePrice_mono {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} (hb : b.Pos) (hpb : pb.PosOrder)
    (hnc : NonCancelling reqs) (n : Fin N) (s : Fin (reqs n).options.length)
    {k m : ℕ} (hkm : k ≤ m) :
    schedulePrice (runCESPrefix b pb reqs k).pE (runCESPrefix b pb reqs k).pC
        (runCESPrefix b pb reqs k).pD ((reqs n).optionAt s) ≤
      schedulePrice (runCESPrefix b pb reqs m).pE (runCESPrefix b pb reqs m).pC
        (runCESPrefix b pb reqs m).pD ((reqs n).optionAt s) := by
  obtain ⟨_, _, _, hpEk, hpCk, hpDk, _, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
  obtain ⟨_, _, _, hpEm, hpCm, hpDm, _, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs m
  rw [schedulePrice_def, schedulePrice_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hE : ((reqs n).optionAt s).capProfile t * (runCESPrefix b pb reqs k).pE t ≤
      ((reqs n).optionAt s).capProfile t * (runCESPrefix b pb reqs m).pE t := by
    rw [hpEk t, hpEm t]
    exact mul_le_mul_of_nonneg_left
      (energyPrice_mono hb hpb (runCESPrefix_yE_mono b pb hnc t hkm)) (hnc.1 n s t)
  have hCD :
      ((reqs n).optionAt s).chargeProfile t *
          ((runCESPrefix b pb reqs k).pC t - (runCESPrefix b pb reqs k).pD t) ≤
        ((reqs n).optionAt s).chargeProfile t *
          ((runCESPrefix b pb reqs m).pC t - (runCESPrefix b pb reqs m).pD t) := by
    rw [hpCk t, hpDk t, hpCm t, hpDm t]
    rcases hnc.2 t with hpos | hneg
    · exact mul_le_mul_of_nonneg_left
        (chargePrice_sub_dischargePrice_mono hb hpb (runCESPrefix_yC_mono_of b pb hpos hkm))
        (hpos n s)
    · exact mul_le_mul_of_nonpos_left
        (chargePrice_sub_dischargePrice_mono hb hpb (runCESPrefix_yC_anti_of b pb hneg hkm))
        (hneg n s)
  linarith

private lemma runCESPrefix_u_eq_of_ge {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (n : Fin N) {k : ℕ} (hk : n.1 + 1 ≤ k) :
    (runCESPrefix b pb reqs k).u n = (runCESPrefix b pb reqs (n.1 + 1)).u n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    by_cases hmN : m < N
    · rw [runCESPrefix_succ_of_lt b pb reqs hmN, stepCES_def]
      have hne : n ≠ ⟨m, hmN⟩ := by intro heq; rw [heq] at hm; exact Nat.lt_irrefl m hm
      cases bestOptionIdx? (reqs ⟨m, hmN⟩) (runCESPrefix b pb reqs m).pE
          (runCESPrefix b pb reqs m).pC (runCESPrefix b pb reqs m).pD with
      | none => simpa [Function.update_of_ne hne] using ih
      | some sStar => simpa [Function.update_of_ne hne] using ih
    · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hmN)]
      exact ih

theorem runCES_u_eq_bestUtility {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (n : Fin N) :
    (runCES b pb reqs).u n =
      bestUtility (reqs n) (runCESPrefix b pb reqs n.1).pE
        (runCESPrefix b pb reqs n.1).pC (runCESPrefix b pb reqs n.1).pD := by
  rw [runCES_def, runCESPrefix_u_eq_of_ge b pb reqs n n.2,
    runCESPrefix_succ_of_lt b pb reqs n.2, stepCES_def]
  cases hbest : bestOptionIdx? (reqs n) (runCESPrefix b pb reqs n.1).pE
      (runCESPrefix b pb reqs n.1).pC (runCESPrefix b pb reqs n.1).pD with
  | none =>
    simp [((bestOptionIdx?_eq_none_iff (reqs n) _ _ _).mp hbest).symm]
  | some sStar =>
    obtain ⟨_, heq, _⟩ := bestOptionIdx?_eq_some_spec (reqs n) _ _ _ hbest
    simpa using heq

theorem isDualFeasible_runCES {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} (hb : b.Pos) (hpb : pb.PosOrder)
    (hnc : NonCancelling reqs) :
    IsDualFeasible reqs (dualVarsOfState (runCES b pb reqs)) := by
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, hu⟩ := isStateConsistent_runCES b pb reqs
  rw [isDualFeasible_def]
  refine ⟨hu, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun n s ↦ ?_⟩
  · simpa [hpE t] using (energyPrice_pos b hpb _).le
  · simpa [hpC t] using (chargePrice_pos b hpb _).le
  · simpa [hpD t] using (dischargePrice_pos b hpb _).le
  · rw [dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD, dualVarsOfState_u,
      runCES_u_eq_bestUtility b pb reqs n, scheduleUtility_def]
    have hprice := runCESPrefix_schedulePrice_mono hb hpb hnc n s n.2.le
    have hbest := scheduleUtility_le_bestUtility (reqs n) (runCESPrefix b pb reqs n.1).pE
      (runCESPrefix b pb reqs n.1).pC (runCESPrefix b pb reqs n.1).pD s
    rw [scheduleUtility_def] at hbest
    rw [← runCES_def] at hprice
    linarith

theorem runCESPrefix_eq_runCESGuardedPrefix_of_feasible {N T : ℕ} {b : BatteryParams}
    (hb : b.Nonneg) (pb : PriceBounds) {reqs : Fin N → StorageRequest T}
    (hnc : NonCancelling reqs)
    (hfeas : ∀ t : Fin T, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t) :
    ∀ k : ℕ, k ≤ N → runCESPrefix b pb reqs k = runCESGuardedPrefix b pb reqs k := by
  intro k hkN
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := hkN
    have heq := ih hk.le
    rw [runCESPrefix_succ_of_lt b pb reqs hk, runCESGuardedPrefix_succ_of_lt b pb reqs hk,
      stepCES_def, stepCESGuarded_def, ← heq]
    have hstepFeas : ∀ s : Fin (reqs ⟨k, hk⟩).options.length,
        bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
            (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD = some s →
          IsStepFeasible b (runCESPrefix b pb reqs k).yE (runCESPrefix b pb reqs k).yC
            ((reqs ⟨k, hk⟩).optionAt s) := by
      intro s hs
      have hsucc : ((runCESPrefix b pb reqs (k + 1)).yE =
            fun t ↦ (runCESPrefix b pb reqs k).yE t + ((reqs ⟨k, hk⟩).optionAt s).capProfile t) ∧
          ((runCESPrefix b pb reqs (k + 1)).yC =
            fun t ↦ (runCESPrefix b pb reqs k).yC t +
              ((reqs ⟨k, hk⟩).optionAt s).chargeProfile t) := by
        rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def, hs]
        exact ⟨rfl, rfl⟩
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · have hm := runCESPrefix_yE_mono b pb hnc t hkN
        rw [← congrFun hsucc.1 t]
        exact hm.trans (hfeas t).1
      · rcases hnc.2 t with hpos | hneg
        · have hm := runCESPrefix_yC_mono_of b pb hpos hkN
          rw [← congrFun hsucc.2 t]
          exact hm.trans (hfeas t).2.1
        · have hle := runCESPrefix_yC_nonpos_of b pb hneg (k + 1)
          rw [← congrFun hsucc.2 t]
          exact hle.trans (BatteryParams.pChargeCap_nonneg hb)
      · rcases hnc.2 t with hpos | hneg
        · have hge := runCESPrefix_yC_nonneg_of b pb hpos (k + 1)
          rw [← congrFun hsucc.2 t]
          exact (neg_nonpos.mpr (BatteryParams.pDischargeCap_nonneg hb)).trans hge
        · have hm := runCESPrefix_yC_anti_of b pb hneg hkN
          rw [← congrFun hsucc.2 t]
          exact (hfeas t).2.2.trans hm
    rw [bestFeasibleOptionIdx?_eq_bestOptionIdx?_of_feasible b (reqs ⟨k, hk⟩) _ _ _ _ _ hstepFeas]

theorem runCES_eq_runCESGuarded_of_feasible {N T : ℕ} {b : BatteryParams}
    (hb : b.Nonneg) (pb : PriceBounds) {reqs : Fin N → StorageRequest T}
    (hnc : NonCancelling reqs)
    (hfeas : ∀ t : Fin T, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t) :
    runCES b pb reqs = runCESGuarded b pb reqs :=
  runCESPrefix_eq_runCESGuardedPrefix_of_feasible hb pb hnc hfeas N le_rfl

private lemma step_overshoot_capProfile_zero {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD)
    (hnc : NonCancelling reqs) (hUE : capValuationUpperBound reqs ≤ pb.uE)
    (k : ℕ) (n : Fin N) (sStar : Fin (reqs n).options.length)
    (hbest : bestOptionIdx? (reqs n) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD = some sStar)
    {t : Fin T} (hover : b.eCap < (runCESPrefix b pb reqs k).yE t) :
    ((reqs n).optionAt sStar).capProfile t = 0 := by
  by_contra hnz
  have hpos : 0 < ((reqs n).optionAt sStar).capProfile t :=
    lt_of_le_of_ne (hnc.1 n sStar t) (Ne.symm hnz)
  obtain ⟨hbu_pos, heq, _⟩ := bestOptionIdx?_eq_some_spec (reqs n) _ _ _ hbest
  have hutil_pos : 0 < scheduleUtility (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD ((reqs n).optionAt sStar) := by
    rw [heq]; exact hbu_pos
  rw [scheduleUtility_def, schedulePrice_def] at hutil_pos
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
  have htCD : ∀ τ : Fin T, 0 ≤ ((reqs n).optionAt sStar).chargeProfile τ *
      ((runCESPrefix b pb reqs k).pC τ - (runCESPrefix b pb reqs k).pD τ) := by
    intro τ
    rw [hpC τ, hpD τ]
    rcases hnc.2 τ with hposc | hnegc
    · exact mul_nonneg (hposc n sStar)
        (chargePrice_sub_dischargePrice_nonneg_of_nonneg hb hpb hlCD.ge
          (runCESPrefix_yC_nonneg_of b pb hposc k))
    · exact mul_nonneg_of_nonpos_of_nonpos (hnegc n sStar)
        (chargePrice_sub_dischargePrice_nonpos_of_nonpos hb hpb hlCD.le
          (runCESPrefix_yC_nonpos_of b pb hnegc k))
  have hterm_nonneg : ∀ τ : Fin T,
      0 ≤ ((reqs n).optionAt sStar).capProfile τ * (runCESPrefix b pb reqs k).pE τ +
        ((reqs n).optionAt sStar).chargeProfile τ * (runCESPrefix b pb reqs k).pC τ -
        ((reqs n).optionAt sStar).chargeProfile τ * (runCESPrefix b pb reqs k).pD τ := by
    intro τ
    have htE : 0 ≤ ((reqs n).optionAt sStar).capProfile τ * (runCESPrefix b pb reqs k).pE τ := by
      rw [hpE τ]
      exact mul_nonneg (hnc.1 n sStar τ) (energyPrice_pos b hpb _).le
    linarith [htCD τ]
  have hsingle :
      ((reqs n).optionAt sStar).capProfile t * (runCESPrefix b pb reqs k).pE t +
        ((reqs n).optionAt sStar).chargeProfile t * (runCESPrefix b pb reqs k).pC t -
        ((reqs n).optionAt sStar).chargeProfile t * (runCESPrefix b pb reqs k).pD t ≤
      ∑ τ : Fin T,
        (((reqs n).optionAt sStar).capProfile τ * (runCESPrefix b pb reqs k).pE τ +
          ((reqs n).optionAt sStar).chargeProfile τ * (runCESPrefix b pb reqs k).pC τ -
          ((reqs n).optionAt sStar).chargeProfile τ * (runCESPrefix b pb reqs k).pD τ) :=
    Finset.single_le_sum (fun τ _ ↦ hterm_nonneg τ) (Finset.mem_univ t)
  have htCD_t := htCD t
  have hpEt : pb.uE ≤ (runCESPrefix b pb reqs k).pE t := by
    rw [hpE t, ← energyPrice_eCap hb hpb]
    exact energyPrice_mono hb hpb hover.le
  have hval_le : ((reqs n).optionAt sStar).valuation ≤
      ((reqs n).optionAt sStar).capProfile t * pb.uE := by
    have hdiv := (le_capValuationUpperBound reqs n sStar t hpos).trans hUE
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp hdiv
  have hmul : ((reqs n).optionAt sStar).capProfile t * pb.uE ≤
      ((reqs n).optionAt sStar).capProfile t * (runCESPrefix b pb reqs k).pE t :=
    mul_le_mul_of_nonneg_left hpEt hpos.le
  linarith

theorem runCESPrefix_yE_overshoot_le {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD)
    (hnc : NonCancelling reqs) (hUE : capValuationUpperBound reqs ≤ pb.uE) (hδE : 0 ≤ δE)
    (hcap : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap) (k : ℕ) (t : Fin T) :
    (runCESPrefix b pb reqs k).yE t ≤ (1 + δE) * b.eCap := by
  induction k with
  | zero =>
    simp only [runCESPrefix_zero, initCESState_yE, Pi.zero_apply]
    nlinarith [hb.1, hδE]
  | succ k ih =>
    by_cases hk : k < N
    · rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def]
      cases hbest : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
          (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
      | none => simpa using ih
      | some sStar =>
        rw [acceptOptionState_yE]
        by_cases hle : (runCESPrefix b pb reqs k).yE t ≤ b.eCap
        · have hstep := hcap ⟨k, hk⟩ sStar t
          linarith
        · have hzero := step_overshoot_capProfile_zero hb hpb hlCD hnc hUE k ⟨k, hk⟩ sStar
            hbest (lt_of_not_ge hle)
          linarith
    · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hk)]
      exact ih

theorem runCES_yE_overshoot_le {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD)
    (hnc : NonCancelling reqs) (hUE : capValuationUpperBound reqs ≤ pb.uE) (hδE : 0 ≤ δE)
    (hcap : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap) (t : Fin T) :
    (runCES b pb reqs).yE t ≤ (1 + δE) * b.eCap :=
  runCESPrefix_yE_overshoot_le hb hpb hlCD hnc hUE hδE hcap N t

end Papers.arxiv_2110_02396

