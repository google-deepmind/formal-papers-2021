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
public import PaperLib.Optimization.Combinatorial.PrimalDualTelescoping
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2110_02396.Algorithm
public import Papers.arxiv_2110_02396.Defs
public import Papers.arxiv_2110_02396.Problem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Competitive Ratio Analysis

Differential allocation-payment characterizations, discrete exponential step-factor bounds, the
repaired discrete competitive-ratio guarantees (both under general power lower bounds and under
symmetric power lower bounds `pb.lC = pb.lD`), and asymptotic small-step convergence for
`arXiv:2110.02396v3` ("An Online Scheduling Algorithm for a Community Energy Storage System" by
Nathaniel Tucker and Mahnoosh Alizadeh). Representative numerical sequences from Section 4.1 and
the joint hypothesis witness live in `Papers.arxiv_2110_02396.Benchmark`.

## Main declarations

- **Differential allocation-payment and one-step telescoping**:
  `energyPrice_hasDiffAllocPayment_iff`, `coupledPowerPrice_hasCoupledDiffAllocPayment_eq`,
  `coupledPowerPrice_hasCoupledDiffAllocPayment_of_pos_iff`,
  `coupledPowerPrice_hasCoupledDiffAllocPayment_of_neg_iff`, `runCESPrefix_dualObj_step_accepted`,
  `runCESPrefix_dualObj_step_denied`, `cesOneStep_primal_dual_of_allocPayment`,
  `cesCompetitiveRatio_of_step_bounds`.
- **Discrete negative step factors and rate bounds**: `expNegStepFactor`, `expNegStepFactor_eq`,
  `expNegStepFactor_pos`, `expNegStepFactor_lt_log`, `expNegStepFactor_anti`,
  `tendsto_expNegStepFactor_log`, `dischargePrice_discrete_pos_diff_le`,
  `dischargePrice_discrete_neg_diff_le`, `chargePrice_discrete_neg_diff_le`, `rawLogRate`,
  `discreteStepRate`, `discretePowerStepRate`, `discreteNegRate`, `boundaryResidualRatio`,
  `effectiveStepAlpha`, `symmetricStepAlpha`.
- **Repaired competitive ratio and asymptotic limit**: `runCESPrefix_step_bound`,
  `runCESPrefix_step_bound_of_eq_powerLower`, `competitiveRatio_runCES_additive`,
  `competitiveRatio_runCES`, `competitiveRatio_runCESGuarded_of_feasible`,
  `competitiveRatio_runCES_additive_of_eq_powerLower`, `competitiveRatio_runCES_of_eq_powerLower`,
  `competitiveRatio_runCESGuarded_of_eq_powerLower`, `tendsto_discreteStepRate`,
  `tendsto_discretePowerStepRate`, `tendsto_boundaryResidualRatio`,
  `tendsto_two_mul_effectiveStepAlpha`, `tendsto_two_mul_symmetricStepAlpha`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Appendix Definition 1: `energyPrice_hasDiffAllocPayment_iff`.
- Appendix Definition 2:
  `coupledPowerPrice_hasCoupledDiffAllocPayment_eq`,
  `coupledPowerPrice_hasCoupledDiffAllocPayment_of_pos_iff`,
  `coupledPowerPrice_hasCoupledDiffAllocPayment_of_neg_iff`.
- Appendix Lemma 1, Lemma 2, Lemma 3: `runCESPrefix_dualObj_step_accepted`,
  `runCESPrefix_dualObj_step_denied`, `cesOneStep_primal_dual_of_allocPayment`,
  `cesCompetitiveRatio_of_step_bounds`.
- Appendix Lemma 4, Lemma 5, and Theorem 1:
  `expNegStepFactor`, `discreteStepRate`, `discretePowerStepRate`, `discreteNegRate`,
  `boundaryResidualRatio`, `effectiveStepAlpha`, `symmetricStepAlpha`, `runCESPrefix_step_bound`,
  `runCESPrefix_step_bound_of_eq_powerLower`, `competitiveRatio_runCES`,
  `competitiveRatio_runCES_of_eq_powerLower`, `competitiveRatio_runCESGuarded_of_eq_powerLower`,
  and the small-step limit `tendsto_two_mul_symmetricStepAlpha`.

## Formalization Notes

Theorem 1 in `arXiv:2110.02396v3` omits several hypotheses needed for its competitive ratio:
(1) `NonCancelling` arrivals so dual feasibility holds at final posted prices;
(2) discrete step-size bounds `δE`, `δCD` together with symmetric power lower bounds `pb.lC = pb.lD`
(satisfied whenever both equal `powerValuationLowerBound reqs`), under which
`2 * symmetricStepAlpha pb δ δ` converges in the small-step limit `δ → 0+` to
`max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC))` for all `pb.PosOrder`
and `pb.EqualPowerRatio`; and (3) the initial-dual hypothesis
`dualObj b (dualVarsOfState (initCESState b pb)) ≤ (1 / 2) * offlineOpt b reqs`, without which
only the additive bounds hold. Moreover, in `runCES` primal feasibility is not unconditionally
guaranteed by pricing alone and is either assumed explicitly or enforced via `runCESGuarded`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-! ### CES differential allocation-payment and telescoping lemmas -/

/-- The energy capacity exponential posted price satisfies the differential allocation-payment
inequality with parameter `α > 0` at positive increment `dy > 0` if and only if
`Real.log (6 * pb.uE / pb.lE) ≤ α`. -/
theorem energyPrice_hasDiffAllocPayment_iff {b : BatteryParams} {pb : PriceBounds}
    {α y dy : ℝ} (hb : b.Pos) (hpb : pb.PosOrder) (hdy : 0 < dy) (hα : 0 < α) :
    Optimization.HasDiffAllocPayment (energyPrice b pb) (fun _ ↦ 0) (fun _ ↦ b.eCap) α y dy ↔
      Real.log (6 * pb.uE / pb.lE) ≤ α := by
  have heq : energyPrice b pb = Optimization.expPostedPrice pb.lE pb.uE b.eCap :=
    funext fun z ↦ energyPrice_def b pb z
  rw [heq]
  exact Optimization.hasDiffAllocPayment_expPostedPrice_iff
    hpb.1 hpb.2.1 hb.1 hdy hα rfl rfl

/-- Evaluation of `Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap` at `-y` equals
`dischargePrice b pb y`. -/
theorem expPostedPrice_neg_eq_dischargePrice (b : BatteryParams) (pb : PriceBounds) (y : ℝ) :
    Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap (-y) = dischargePrice b pb y :=
  (dischargePrice_def b pb y).symm

/-- Coupled differential allocation-payment equality for charging and discharging exponential
posted prices when charging and discharging valuation ratios agree (`pb.EqualPowerRatio`). -/
theorem coupledPowerPrice_hasCoupledDiffAllocPayment_eq {b : BatteryParams} {pb : PriceBounds}
    (hb : b.Pos) (hpb : pb.PosOrder) (hratio : pb.EqualPowerRatio) (y dy : ℝ) :
    (chargePrice b pb y - 0) * dy + (dischargePrice b pb y - 0) * (-dy) =
      (1 / Real.log (6 * pb.uC / pb.lC)) *
        (b.pChargeCap * deriv (chargePrice b pb) y * dy +
          b.pDischargeCap *
            deriv (Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap) (-y) * (-dy)) := by
  have hceq : chargePrice b pb = Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap :=
    funext fun z ↦ chargePrice_def b pb z
  rw [hceq, ← expPostedPrice_neg_eq_dischargePrice]
  exact Optimization.hasCoupledDiffAllocPayment_expPostedPrice_eq
    (fa' := fun _ ↦ 0) (fb' := fun _ ↦ 0)
    (faStar' := fun _ ↦ b.pChargeCap) (fbStar' := fun _ ↦ b.pDischargeCap)
    hpb.2.2.1 hpb.2.2.2.1 hb.2.1 hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2
    (pb.equalPowerRatio_def.mp hratio) y dy rfl rfl rfl rfl

/-- When the net payment rate `(chargePrice b pb y - dischargePrice b pb y) * dy` is positive,
the coupled differential allocation-payment relation holds at parameter `α > 0` if and only if
`Real.log (6 * pb.uC / pb.lC) ≤ α`. -/
theorem coupledPowerPrice_hasCoupledDiffAllocPayment_of_pos_iff
    {b : BatteryParams} {pb : PriceBounds} {α y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hratio : pb.EqualPowerRatio) (hα : 0 < α)
    (hpos : 0 < (chargePrice b pb y - dischargePrice b pb y) * dy) :
    Optimization.HasCoupledDiffAllocPayment (chargePrice b pb) (fun _ ↦ 0)
        (fun _ ↦ b.pChargeCap) (Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap)
        (fun _ ↦ 0) (fun _ ↦ b.pDischargeCap) α y (-y) dy (-dy) ↔
      Real.log (6 * pb.uC / pb.lC) ≤ α := by
  have hceq : chargePrice b pb = Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap :=
    funext fun z ↦ chargePrice_def b pb z
  rw [hceq]
  have hpos' :
      0 < (Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap y -
        Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap (-y)) * dy := by
    rwa [← hceq, expPostedPrice_neg_eq_dischargePrice]
  exact Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_pos_iff
    hpb.2.2.1 hpb.2.2.2.1 hb.2.1 hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2
    (pb.equalPowerRatio_def.mp hratio) hα rfl rfl rfl rfl hpos'

/-- When the net payment rate `(chargePrice b pb y - dischargePrice b pb y) * dy` is negative,
the coupled differential allocation-payment relation holds at parameter `α > 0` if and only if
`α ≤ Real.log (6 * pb.uC / pb.lC)`. -/
theorem coupledPowerPrice_hasCoupledDiffAllocPayment_of_neg_iff
    {b : BatteryParams} {pb : PriceBounds} {α y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hratio : pb.EqualPowerRatio) (hα : 0 < α)
    (hneg : (chargePrice b pb y - dischargePrice b pb y) * dy < 0) :
    Optimization.HasCoupledDiffAllocPayment (chargePrice b pb) (fun _ ↦ 0)
        (fun _ ↦ b.pChargeCap) (Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap)
        (fun _ ↦ 0) (fun _ ↦ b.pDischargeCap) α y (-y) dy (-dy) ↔
      α ≤ Real.log (6 * pb.uC / pb.lC) := by
  have hceq : chargePrice b pb = Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap :=
    funext fun z ↦ chargePrice_def b pb z
  rw [hceq]
  have hneg' :
      (Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap y -
        Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap (-y)) * dy < 0 := by
    rwa [← hceq, expPostedPrice_neg_eq_dischargePrice]
  exact Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff
    hpb.2.2.1 hpb.2.2.2.1 hb.2.1 hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2
    (pb.equalPowerRatio_def.mp hratio) hα rfl rfl rfl rfl hneg'

/-- Exact primal welfare increment and dual objective increment at an accepted step `k < N` of
`runCESPrefix`, expressed in terms of the exponential posted prices `energyPrice`, `chargePrice`,
and `dischargePrice`. -/
theorem runCESPrefix_dualObj_step_accepted {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : k < N)
    {sStar : Fin (reqs ⟨k, hk⟩).options.length}
    (hbest : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD = some sStar) :
    (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare =
        ((reqs ⟨k, hk⟩).optionAt sStar).valuation ∧
      (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare =
        (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ +
          ∑ t : Fin T,
            (((reqs ⟨k, hk⟩).optionAt sStar).capProfile t *
                energyPrice b pb ((runCESPrefix b pb reqs k).yE t) +
              ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t *
                chargePrice b pb ((runCESPrefix b pb reqs k).yC t) -
              ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t *
                dischargePrice b pb ((runCESPrefix b pb reqs k).yC t)) ∧
      dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState (runCESPrefix b pb reqs k)) -
          (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ =
        ∑ t : Fin T,
          (b.eCap *
              (energyPrice b pb
                  ((runCESPrefix b pb reqs k).yE t +
                    ((reqs ⟨k, hk⟩).optionAt sStar).capProfile t) -
                energyPrice b pb ((runCESPrefix b pb reqs k).yE t)) +
            b.pChargeCap *
              (chargePrice b pb
                  ((runCESPrefix b pb reqs k).yC t +
                    ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t) -
                chargePrice b pb ((runCESPrefix b pb reqs k).yC t)) +
            b.pDischargeCap *
              (dischargePrice b pb
                  ((runCESPrefix b pb reqs k).yC t +
                    ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t) -
                dischargePrice b pb ((runCESPrefix b pb reqs k).yC t))) := by
  obtain ⟨_, _, _, hpE, hpC, hpD, hrem, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
  have hn0 : (runCESPrefix b pb reqs k).u ⟨k, hk⟩ = 0 := (hrem ⟨k, hk⟩ le_rfl).2
  have hsucc : runCESPrefix b pb reqs (k + 1) =
      acceptOptionState b pb reqs (runCESPrefix b pb reqs k) ⟨k, hk⟩ sStar := by
    rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def, hbest]
  have hw : (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare =
      ((reqs ⟨k, hk⟩).optionAt sStar).valuation := by rw [hsucc, acceptOptionState_welfare]; ring
  have hu_step : (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ =
      ((reqs ⟨k, hk⟩).optionAt sStar).valuation -
        ∑ t : Fin T, (((reqs ⟨k, hk⟩).optionAt sStar).capProfile t *
              energyPrice b pb ((runCESPrefix b pb reqs k).yE t) +
            ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t *
              chargePrice b pb ((runCESPrefix b pb reqs k).yC t) -
            ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t *
              dischargePrice b pb ((runCESPrefix b pb reqs k).yC t)) := by
    rw [hsucc, acceptOptionState_u, Function.update_self, scheduleUtility_def, schedulePrice_def]
    simp only [hpE, hpC, hpD]
  have hsum_u : ∑ n : Fin N, (runCESPrefix b pb reqs (k + 1)).u n -
        ∑ n : Fin N, (runCESPrefix b pb reqs k).u n =
      (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := by
    rw [← Finset.add_sum_erase Finset.univ (runCESPrefix b pb reqs (k + 1)).u
        (Finset.mem_univ ⟨k, hk⟩),
      ← Finset.add_sum_erase Finset.univ (runCESPrefix b pb reqs k).u (Finset.mem_univ ⟨k, hk⟩)]
    have hrest : ∑ n ∈ Finset.univ.erase (⟨k, hk⟩ : Fin N), (runCESPrefix b pb reqs (k + 1)).u n =
        ∑ n ∈ Finset.univ.erase (⟨k, hk⟩ : Fin N), (runCESPrefix b pb reqs k).u n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [hsucc, acceptOptionState_u, Function.update_of_ne (Finset.mem_erase.mp hn).1]
    rw [hrest, hn0]; ring
  refine ⟨hw, by rw [hw, hu_step]; ring, ?_⟩
  rw [dualObj_def, dualObj_def]
  simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD]
  have hsum_t :
      ∑ t : Fin T, (b.eCap * (runCESPrefix b pb reqs (k + 1)).pE t +
            b.pChargeCap * (runCESPrefix b pb reqs (k + 1)).pC t +
            b.pDischargeCap * (runCESPrefix b pb reqs (k + 1)).pD t) -
        ∑ t : Fin T, (b.eCap * (runCESPrefix b pb reqs k).pE t +
            b.pChargeCap * (runCESPrefix b pb reqs k).pC t +
            b.pDischargeCap * (runCESPrefix b pb reqs k).pD t) =
      ∑ t : Fin T, (b.eCap * (energyPrice b pb ((runCESPrefix b pb reqs k).yE t +
              ((reqs ⟨k, hk⟩).optionAt sStar).capProfile t) -
            energyPrice b pb ((runCESPrefix b pb reqs k).yE t)) +
          b.pChargeCap * (chargePrice b pb ((runCESPrefix b pb reqs k).yC t +
              ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t) -
            chargePrice b pb ((runCESPrefix b pb reqs k).yC t)) +
          b.pDischargeCap * (dischargePrice b pb ((runCESPrefix b pb reqs k).yC t +
              ((reqs ⟨k, hk⟩).optionAt sStar).chargeProfile t) -
            dischargePrice b pb ((runCESPrefix b pb reqs k).yC t))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hsucc, acceptOptionState_pE, acceptOptionState_pC, acceptOptionState_pD, hpE t, hpC t,
      hpD t]; ring
  linarith

/-- At a denied step `k < N` of `runCESPrefix`, both the primal welfare increment and the dual
objective increment are zero. -/
theorem runCESPrefix_dualObj_step_denied {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : k < N)
    (hnone : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD = none) :
    (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare = 0 ∧
      dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
        dualObj b (dualVarsOfState (runCESPrefix b pb reqs k)) = 0 := by
  obtain ⟨_, _, _, _, _, _, hrem, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
  have hn0 : (runCESPrefix b pb reqs k).u ⟨k, hk⟩ = 0 := (hrem ⟨k, hk⟩ le_rfl).2
  have hsucc : runCESPrefix b pb reqs (k + 1) =
      rejectOptionState (runCESPrefix b pb reqs k) ⟨k, hk⟩ := by
    rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def, hnone]
  refine ⟨by rw [hsucc, rejectOptionState_welfare, sub_self], ?_⟩
  have hu_eq : (rejectOptionState (runCESPrefix b pb reqs k) ⟨k, hk⟩).u =
      (runCESPrefix b pb reqs k).u := by
    funext n; by_cases hn : n = ⟨k, hk⟩
    · subst hn; simp [hn0]
    · simp [Function.update_of_ne hn]
  rw [dualObj_def, dualObj_def, hsucc]
  simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
    hu_eq, rejectOptionState_pE, rejectOptionState_pC, rejectOptionState_pD, sub_self]

/-- One-step primal-dual increment reduction specialized to `runCESPrefix`: if `1 ≤ α` and an
accepted step satisfies the allocation-payment inequality `(1 / α) * (ΔD - u_k) ≤ pStep`, then
`(1 / α) * ΔD ≤ ΔP` (while denied steps satisfy it trivially). -/
theorem cesOneStep_primal_dual_of_allocPayment {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) {k : ℕ} (hk : k < N) {α : ℝ} (hα : 1 ≤ α)
    (hstep : ∀ sStar : Fin (reqs ⟨k, hk⟩).options.length,
      bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
          (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD = some sStar →
        (1 / α) *
            (dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
              dualObj b (dualVarsOfState (runCESPrefix b pb reqs k)) -
              (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩) ≤
          schedulePrice (runCESPrefix b pb reqs k).pE (runCESPrefix b pb reqs k).pC
            (runCESPrefix b pb reqs k).pD ((reqs ⟨k, hk⟩).optionAt sStar)) :
    (1 / α) *
        (dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState (runCESPrefix b pb reqs k))) ≤
      (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare := by
  cases hbest : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
  | none =>
    obtain ⟨hP, hD⟩ := runCESPrefix_dualObj_step_denied b pb reqs hk hbest
    exact Optimization.oneStep_primal_dual_of_denied hP hD
  | some sStar =>
    obtain ⟨_, _, _, _, _, _, _, _, hu_nonneg⟩ := isStateConsistent_runCESPrefix b pb reqs (k + 1)
    have hsucc : runCESPrefix b pb reqs (k + 1) =
        acceptOptionState b pb reqs (runCESPrefix b pb reqs k) ⟨k, hk⟩ sStar := by
      rw [runCESPrefix_succ_of_lt b pb reqs hk, stepCES_def, hbest]
    have hv : ((reqs ⟨k, hk⟩).optionAt sStar).valuation =
        (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ +
          schedulePrice (runCESPrefix b pb reqs k).pE (runCESPrefix b pb reqs k).pC
            (runCESPrefix b pb reqs k).pD ((reqs ⟨k, hk⟩).optionAt sStar) := by
      rw [hsucc, acceptOptionState_u, Function.update_self, scheduleUtility_def]; ring
    have hΔP : (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare =
        ((reqs ⟨k, hk⟩).optionAt sStar).valuation - 0 := by
      rw [hsucc, acceptOptionState_welfare]; ring
    exact Optimization.oneStep_primal_dual_of_allocPayment
      (hu_nonneg ⟨k, hk⟩) hα hv hΔP (by simpa using hstep sStar hbest)

/-- General CES competitive ratio from one-step primal-dual inequalities: yields both the
unconditional additive bound and the `(2 * α)`-competitive bound under `D⁰ ≤ (1 / 2) * OPT`. -/
theorem cesCompetitiveRatio_of_step_bounds {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {α : ℝ} (hb : b.Pos) (hpb : pb.PosOrder)
    (hnc : NonCancelling reqs) (hα : 0 < α)
    (hstep : ∀ k < N,
      (1 / α) *
          (dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
            dualObj b (dualVarsOfState (runCESPrefix b pb reqs k))) ≤
        (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare) :
    offlineOpt b reqs ≤
        α * (runCES b pb reqs).welfare +
          dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ∧
      (dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ≤
          (1 / 2) * offlineOpt b reqs →
        offlineOpt b reqs ≤ 2 * α * (runCES b pb reqs).welfare) := by
  have hP0 : (runCESPrefix b pb reqs 0).welfare = 0 := rfl
  have hOPT : offlineOpt b reqs ≤ dualObj b (dualVarsOfState (runCES b pb reqs)) :=
    offlineOpt_le_dualObj hb.toNonneg (isDualFeasible_runCES hb hpb hnc)
  rw [runCES_def] at hOPT ⊢
  refine ⟨Optimization.primal_add_initDual_div_ge_of_dual_ub
      (P := fun k ↦ (runCESPrefix b pb reqs k).welfare)
      (D := fun k ↦ dualObj b (dualVarsOfState (runCESPrefix b pb reqs k)))
      hP0 hα hstep hOPT, fun hD0 ↦ ?_⟩
  rw [show 2 * α * (runCESPrefix b pb reqs N).welfare =
      (2 * α) * (runCESPrefix b pb reqs N).welfare by ring]
  exact Optimization.competitiveRatio_of_primal_dual_steps
    (P := fun k ↦ (runCESPrefix b pb reqs k).welfare)
    (D := fun k ↦ dualObj b (dualVarsOfState (runCESPrefix b pb reqs k))) hP0 hα hstep hOPT hD0

/-! ### Discrete negative step factors and price difference bounds -/

private lemma six_mul_div_gt_one {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) : 1 < 6 * U / L := by
  have h1 : 1 ≤ U / L := (one_le_div hL).2 hLU
  have h2 : 6 ≤ 6 * (U / L) := by linarith
  simpa [mul_div_assoc] using (by norm_num : (1 : ℝ) < 6).trans_le h2

private lemma one_lt_log_six_mul_div {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    1 < Real.log (6 * U / L) := by
  have h1 : 1 ≤ U / L := (one_le_div hL).2 hLU
  have h6 : 6 ≤ 6 * U / L := by
    calc
      (6 : ℝ) ≤ 6 * (U / L) := by linarith
      _ = 6 * U / L := by ring
  have hexp : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
  have hlog6 : 1 < Real.log 6 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  exact hlog6.trans_le (Real.log_le_log (by norm_num) h6)

/-- Discrete negative exponential step factor `(1 - r ^ (-δ)) / δ`, defined as
`-Optimization.expStepFactor r⁻¹ δ`. -/
noncomputable def expNegStepFactor (r δ : ℝ) : ℝ :=
  -Optimization.expStepFactor r⁻¹ δ

/-- Definitional unfolding of `expNegStepFactor`. -/
theorem expNegStepFactor_def (r δ : ℝ) :
    expNegStepFactor r δ = -Optimization.expStepFactor r⁻¹ δ :=
  rfl

/-- Explicit formula `expNegStepFactor r δ = (1 - r ^ (-δ)) / δ` for `0 ≤ r`. -/
theorem expNegStepFactor_eq {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) :
    expNegStepFactor r δ = (1 - r ^ (-δ)) / δ := by
  rw [expNegStepFactor_def, Optimization.expStepFactor_def, Real.inv_rpow hr,
    ← Real.rpow_neg hr]
  ring

/-- Positivity of `expNegStepFactor r δ` for `1 < r` and `0 < δ`. -/
theorem expNegStepFactor_pos {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) :
    0 < expNegStepFactor r δ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [expNegStepFactor_eq hr0.le]
  have hrpow : r ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (neg_lt_zero.mpr hδ)
  exact div_pos (sub_pos.mpr hrpow) hδ

/-- Strict upper bound `expNegStepFactor r δ < Real.log r` for `1 < r` and `0 < δ`. -/
theorem expNegStepFactor_lt_log {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) :
    expNegStepFactor r δ < Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hne : -δ * Real.log r ≠ 0 :=
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (Real.log_pos hr)).ne
  have hexp : -δ * Real.log r + 1 < Real.exp (-δ * Real.log r) := Real.add_one_lt_exp hne
  rw [mul_comm (-δ) (Real.log r), ← Real.rpow_def_of_pos hr0] at hexp
  rw [expNegStepFactor_eq hr0.le, div_lt_iff₀ hδ]; linarith

/-- Antitonicity of `expNegStepFactor r` on `(0, +∞)` for `0 < r`. -/
theorem expNegStepFactor_anti {r t δ : ℝ} (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ) (htδ : t ≤ δ) :
    expNegStepFactor r δ ≤ expNegStepFactor r t := by
  have hmono := Optimization.expStepFactor_mono (inv_pos.mpr hr) ht hδ htδ
  rw [expNegStepFactor_def, expNegStepFactor_def]; exact neg_le_neg hmono

/-- Small-step limit of `expNegStepFactor r δ` as `δ → 0⁺` equals `Real.log r` for `0 < r`. -/
theorem tendsto_expNegStepFactor_log {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (expNegStepFactor r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log r)) := by
  have ht := (Optimization.tendsto_expStepFactor_log (inv_pos.mpr hr)).neg
  rw [Real.log_inv, neg_neg] at ht
  exact ht.congr fun δ ↦ (expNegStepFactor_def r δ).symm

/-- Discrete energy price increment bound for `0 ≤ dy ≤ δ * b.eCap`. -/
theorem energyPrice_discrete_diff_le {b : BatteryParams} {pb : PriceBounds} {δ y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hδ : 0 < δ) (hdy0 : 0 ≤ dy) (hdy : dy ≤ δ * b.eCap) :
    b.eCap * (energyPrice b pb (y + dy) - energyPrice b pb y) ≤
      Optimization.expStepFactor (6 * pb.uE / pb.lE) δ * energyPrice b pb y * dy := by
  simp only [energyPrice_def]
  exact Optimization.expPostedPrice_discrete_diff_le hpb.1 hpb.2.1 hb.1 hδ hdy0 hdy

/-- Discrete charging price increment bound for `0 ≤ dy ≤ δ * b.pChargeCap`. -/
theorem chargePrice_discrete_pos_diff_le {b : BatteryParams} {pb : PriceBounds} {δ y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hδ : 0 < δ) (hdy0 : 0 ≤ dy) (hdy : dy ≤ δ * b.pChargeCap) :
    b.pChargeCap * (chargePrice b pb (y + dy) - chargePrice b pb y) ≤
      Optimization.expStepFactor (6 * pb.uC / pb.lC) δ * chargePrice b pb y * dy := by
  simp only [chargePrice_def]
  exact Optimization.expPostedPrice_discrete_diff_le hpb.2.2.1 hpb.2.2.2.1 hb.2.1 hδ hdy0 hdy

/-- Discrete discharging price decrement bound under charging increment
`0 ≤ dy ≤ δ * b.pDischargeCap`. -/
theorem dischargePrice_discrete_pos_diff_le {b : BatteryParams} {pb : PriceBounds} {δ y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hδ : 0 < δ) (hdy0 : 0 ≤ dy)
    (hdy : dy ≤ δ * b.pDischargeCap) :
    b.pDischargeCap * (dischargePrice b pb (y + dy) - dischargePrice b pb y) ≤
      -expNegStepFactor (6 * pb.uD / pb.lD) δ * dischargePrice b pb y * dy := by
  rcases hdy0.eq_or_lt with rfl | hdy_pos
  · simp
  have hr0 : 0 < 6 * pb.uD / pb.lD :=
    zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2)
  have hp : 0 < dischargePrice b pb y := dischargePrice_pos b hpb y
  have hanti : expNegStepFactor (6 * pb.uD / pb.lD) δ ≤
      expNegStepFactor (6 * pb.uD / pb.lD) (dy / b.pDischargeCap) :=
    expNegStepFactor_anti hr0 (div_pos hdy_pos hb.2.2) hδ ((div_le_iff₀ hb.2.2).2 hdy)
  have hid : dischargePrice b pb (y + dy) - dischargePrice b pb y =
      dischargePrice b pb y * ((6 * pb.uD / pb.lD) ^ (-(dy / b.pDischargeCap)) - 1) := by
    rw [dischargePrice_def, dischargePrice_def, Optimization.expPostedPrice_def,
      Optimization.expPostedPrice_def, neg_add, add_div, Real.rpow_add hr0,
      show -dy / b.pDischargeCap = -(dy / b.pDischargeCap) by ring]; ring
  have hlhs : b.pDischargeCap * (dischargePrice b pb (y + dy) - dischargePrice b pb y) =
      -expNegStepFactor (6 * pb.uD / pb.lD) (dy / b.pDischargeCap) *
        dischargePrice b pb y * dy := by
    rw [hid, expNegStepFactor_eq hr0.le]; field_simp [hb.2.2.ne', hdy_pos.ne']; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hanti) hp.le) hdy0

/-- Discrete discharging price increment bound under discharging increment
`0 ≤ dy ≤ δ * b.pDischargeCap`. -/
theorem dischargePrice_discrete_neg_diff_le {b : BatteryParams} {pb : PriceBounds} {δ y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hδ : 0 < δ) (hdy0 : 0 ≤ dy)
    (hdy : dy ≤ δ * b.pDischargeCap) :
    b.pDischargeCap * (dischargePrice b pb (y - dy) - dischargePrice b pb y) ≤
      Optimization.expStepFactor (6 * pb.uD / pb.lD) δ * dischargePrice b pb y * dy := by
  simpa only [dischargePrice_def, show -(y - dy) = (-y) + dy by ring] using
    Optimization.expPostedPrice_discrete_diff_le hpb.2.2.2.2.1 hpb.2.2.2.2.2 hb.2.2 hδ hdy0 hdy

/-- Discrete charging price decrement bound under discharging increment
`0 ≤ dy ≤ δ * b.pChargeCap`. -/
theorem chargePrice_discrete_neg_diff_le {b : BatteryParams} {pb : PriceBounds} {δ y dy : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hδ : 0 < δ) (hdy0 : 0 ≤ dy)
    (hdy : dy ≤ δ * b.pChargeCap) :
    b.pChargeCap * (chargePrice b pb (y - dy) - chargePrice b pb y) ≤
      -expNegStepFactor (6 * pb.uC / pb.lC) δ * chargePrice b pb y * dy := by
  rcases hdy0.eq_or_lt with rfl | hdy_pos
  · simp
  have hr0 : 0 < 6 * pb.uC / pb.lC := zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1)
  have hp : 0 < chargePrice b pb y := chargePrice_pos b hpb y
  have hanti : expNegStepFactor (6 * pb.uC / pb.lC) δ ≤
      expNegStepFactor (6 * pb.uC / pb.lC) (dy / b.pChargeCap) :=
    expNegStepFactor_anti hr0 (div_pos hdy_pos hb.2.1) hδ ((div_le_iff₀ hb.2.1).2 hdy)
  have hid : chargePrice b pb (y - dy) - chargePrice b pb y =
      chargePrice b pb y * ((6 * pb.uC / pb.lC) ^ (-(dy / b.pChargeCap)) - 1) := by
    rw [chargePrice_def, chargePrice_def, Optimization.expPostedPrice_def,
      Optimization.expPostedPrice_def, sub_eq_add_neg y dy, add_div, Real.rpow_add hr0,
      show -dy / b.pChargeCap = -(dy / b.pChargeCap) by ring]; ring
  have hlhs : b.pChargeCap * (chargePrice b pb (y - dy) - chargePrice b pb y) =
      -expNegStepFactor (6 * pb.uC / pb.lC) (dy / b.pChargeCap) * chargePrice b pb y * dy := by
    rw [hid, expNegStepFactor_eq hr0.le]; field_simp [hb.2.1.ne', hdy_pos.ne']; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hanti) hp.le) hdy0

/-! ### Rate definitions and repaired competitive ratio -/

/-- Infinitesimal logarithmic rate across energy capacity, charging power, and discharging power. -/
noncomputable def rawLogRate (pb : PriceBounds) : ℝ :=
  max (Real.log (6 * pb.uE / pb.lE))
    (max (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)))

/-- Maximum discrete positive exponential step rate across energy capacity and power resources. -/
noncomputable def discreteStepRate (pb : PriceBounds) (δE δCD : ℝ) : ℝ :=
  max (Optimization.expStepFactor (6 * pb.uE / pb.lE) δE)
    (max (Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD)
      (Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD))

/-- Maximum discrete positive exponential step rate across charging and discharging power. -/
noncomputable def discretePowerStepRate (pb : PriceBounds) (δCD : ℝ) : ℝ :=
  max (Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD)
    (Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD)

/-- Minimum discrete negative exponential step rate across charging and discharging power. -/
noncomputable def discreteNegRate (pb : PriceBounds) (δCD : ℝ) : ℝ :=
  min (expNegStepFactor (6 * pb.uC / pb.lC) δCD)
    (expNegStepFactor (6 * pb.uD / pb.lD) δCD)

/-- Relative mismatch ratio between positive discrete step growth and negative discrete step
decay. -/
noncomputable def boundaryResidualRatio (pb : PriceBounds) (δE δCD : ℝ) : ℝ :=
  1 - discreteNegRate pb δCD / discreteStepRate pb δE δCD

/-- Repaired discrete per-step competitive ratio factor incorporating discrete step-size inflation
and the boundary residual mismatch term (valid for arbitrary `pb.lC` and `pb.lD`). -/
noncomputable def effectiveStepAlpha (pb : PriceBounds) (δE δCD : ℝ) : ℝ :=
  (1 + boundaryResidualRatio pb δE δCD / 18) * discreteStepRate pb δE δCD

/-- Repaired discrete per-step competitive ratio factor under symmetric power lower bounds
(`pb.lC = pb.lD`), isolating the boundary mismatch residual strictly to the power step rate so that
`2 * symmetricStepAlpha pb δ δ` converges to `max (2 * ln (6 uE / lE)) (2 * ln (6 uC / lC))` as
`δ → 0⁺` for every `pb.PosOrder` and `pb.EqualPowerRatio`. -/
noncomputable def symmetricStepAlpha (pb : PriceBounds) (δE δCD : ℝ) : ℝ :=
  discreteStepRate pb δE δCD + (discretePowerStepRate pb δCD - discreteNegRate pb δCD) / 18

theorem rawLogRate_def (pb : PriceBounds) :
    rawLogRate pb = max (Real.log (6 * pb.uE / pb.lE))
      (max (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD))) := rfl

theorem discreteStepRate_def (pb : PriceBounds) (δE δCD : ℝ) :
    discreteStepRate pb δE δCD = max (Optimization.expStepFactor (6 * pb.uE / pb.lE) δE)
      (max (Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD)
        (Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD)) := rfl

theorem discretePowerStepRate_def (pb : PriceBounds) (δCD : ℝ) :
    discretePowerStepRate pb δCD =
      max (Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD)
        (Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD) := rfl

theorem discreteNegRate_def (pb : PriceBounds) (δCD : ℝ) :
    discreteNegRate pb δCD = min (expNegStepFactor (6 * pb.uC / pb.lC) δCD)
      (expNegStepFactor (6 * pb.uD / pb.lD) δCD) := rfl

theorem boundaryResidualRatio_def (pb : PriceBounds) (δE δCD : ℝ) :
    boundaryResidualRatio pb δE δCD = 1 - discreteNegRate pb δCD / discreteStepRate pb δE δCD := rfl

theorem effectiveStepAlpha_def (pb : PriceBounds) (δE δCD : ℝ) :
    effectiveStepAlpha pb δE δCD =
      (1 + boundaryResidualRatio pb δE δCD / 18) * discreteStepRate pb δE δCD := rfl

theorem symmetricStepAlpha_def (pb : PriceBounds) (δE δCD : ℝ) :
    symmetricStepAlpha pb δE δCD =
      discreteStepRate pb δE δCD +
        (discretePowerStepRate pb δCD - discreteNegRate pb δCD) / 18 := rfl

theorem one_lt_rawLogRate {pb : PriceBounds} (hpb : pb.PosOrder) : 1 < rawLogRate pb :=
  lt_of_lt_of_le (one_lt_log_six_mul_div hpb.1 hpb.2.1) (le_max_left _ _)

theorem rawLogRate_lt_discreteStepRate {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) (hδCD : 0 < δCD) :
    rawLogRate pb < discreteStepRate pb δE δCD := by
  rw [rawLogRate_def, discreteStepRate_def]
  exact max_lt_max (Optimization.log_lt_expStepFactor (six_mul_div_gt_one hpb.1 hpb.2.1) hδE)
    (max_lt_max (Optimization.log_lt_expStepFactor (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1) hδCD)
      (Optimization.log_lt_expStepFactor (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2) hδCD))

theorem discretePowerStepRate_le_discreteStepRate (pb : PriceBounds) (δE δCD : ℝ) :
    discretePowerStepRate pb δCD ≤ discreteStepRate pb δE δCD := by
  rw [discretePowerStepRate_def, discreteStepRate_def]
  exact le_max_right _ _

theorem discreteNegRate_pos {pb : PriceBounds} {δCD : ℝ} (hpb : pb.PosOrder) (hδCD : 0 < δCD) :
    0 < discreteNegRate pb δCD := by
  rw [discreteNegRate_def]
  exact lt_min (expNegStepFactor_pos (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1) hδCD)
    (expNegStepFactor_pos (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2) hδCD)

theorem discreteNegRate_lt_discretePowerStepRate {pb : PriceBounds} {δCD : ℝ}
    (hpb : pb.PosOrder) (hδCD : 0 < δCD) :
    discreteNegRate pb δCD < discretePowerStepRate pb δCD := by
  have hneg : expNegStepFactor (6 * pb.uC / pb.lC) δCD < Real.log (6 * pb.uC / pb.lC) :=
    expNegStepFactor_lt_log (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1) hδCD
  have hpos : Real.log (6 * pb.uC / pb.lC) <
      Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD :=
    Optimization.log_lt_expStepFactor (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1) hδCD
  rw [discreteNegRate_def, discretePowerStepRate_def]
  exact ((min_le_left _ _).trans_lt (hneg.trans hpos)).trans_le (le_max_left _ _)

theorem discreteNegRate_lt_discreteStepRate {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδCD : 0 < δCD) :
    discreteNegRate pb δCD < discreteStepRate pb δE δCD :=
  (discreteNegRate_lt_discretePowerStepRate hpb hδCD).trans_le
    (discretePowerStepRate_le_discreteStepRate pb δE δCD)

theorem boundaryResidualRatio_pos {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) (hδCD : 0 < δCD) :
    0 < boundaryResidualRatio pb δE δCD := by
  have hstep : 0 < discreteStepRate pb δE δCD :=
    zero_lt_one.trans ((one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD))
  rw [boundaryResidualRatio_def]
  linarith [(div_lt_one hstep).2 (discreteNegRate_lt_discreteStepRate hpb hδCD)]

theorem boundaryResidualRatio_lt_one {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) (hδCD : 0 < δCD) :
    boundaryResidualRatio pb δE δCD < 1 := by
  have hstep : 0 < discreteStepRate pb δE δCD :=
    zero_lt_one.trans ((one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD))
  rw [boundaryResidualRatio_def]
  linarith [div_pos (discreteNegRate_pos hpb hδCD) hstep]

theorem one_le_effectiveStepAlpha {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) (hδCD : 0 < δCD) :
    1 ≤ effectiveStepAlpha pb δE δCD := by
  have hstep : 1 < discreteStepRate pb δE δCD :=
    (one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD)
  have hres : 0 < boundaryResidualRatio pb δE δCD := boundaryResidualRatio_pos hpb hδE hδCD
  rw [effectiveStepAlpha_def]; nlinarith

theorem one_le_symmetricStepAlpha {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) (hδCD : 0 < δCD) :
    1 ≤ symmetricStepAlpha pb δE δCD := by
  have hstep : 1 < discreteStepRate pb δE δCD :=
    (one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD)
  have hgap : discreteNegRate pb δCD < discretePowerStepRate pb δCD :=
    discreteNegRate_lt_discretePowerStepRate hpb hδCD
  rw [symmetricStepAlpha_def]; linarith

theorem symmetricStepAlpha_le_effectiveStepAlpha {pb : PriceBounds} {δE δCD : ℝ}
    (hpb : pb.PosOrder) (hδE : 0 < δE) :
    symmetricStepAlpha pb δE δCD ≤ effectiveStepAlpha pb δE δCD := by
  have hstepE : 0 < Optimization.expStepFactor (6 * pb.uE / pb.lE) δE :=
    zero_lt_one.trans ((one_lt_log_six_mul_div hpb.1 hpb.2.1).trans
      (Optimization.log_lt_expStepFactor (six_mul_div_gt_one hpb.1 hpb.2.1) hδE))
  have hstep : 0 < discreteStepRate pb δE δCD :=
    hstepE.trans_le (by rw [discreteStepRate_def]; exact le_max_left _ _)
  have hpow := discretePowerStepRate_le_discreteStepRate pb δE δCD
  have heff : effectiveStepAlpha pb δE δCD =
      discreteStepRate pb δE δCD +
        (discreteStepRate pb δE δCD - discreteNegRate pb δCD) / 18 := by
    rw [effectiveStepAlpha_def, boundaryResidualRatio_def]
    field_simp [hstep.ne']
  rw [symmetricStepAlpha_def, heff]
  linarith

/-- One-step primal-dual increment bound for `runCESPrefix` under discrete step-size bounds and
non-cancelling arrivals, with parameter `effectiveStepAlpha pb δE δCD`. -/
theorem runCESPrefix_step_bound {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs)
    (hlD : pb.lD ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    {k : ℕ} (hk : k < N) :
    (1 / effectiveStepAlpha pb δE δCD) *
        (dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState (runCESPrefix b pb reqs k))) ≤
      (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare := by
  have halpha_pos : 0 < effectiveStepAlpha pb δE δCD :=
    zero_lt_one.trans_le (one_le_effectiveStepAlpha hpb hδE hδCD)
  have hSpos : 1 ≤ discreteStepRate pb δE δCD :=
    ((one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD)).le
  have hS_pos : 0 < discreteStepRate pb δE δCD := zero_lt_one.trans_le hSpos
  have hres_pos : 0 < boundaryResidualRatio pb δE δCD := boundaryResidualRatio_pos hpb hδE hδCD
  have hS_sub : discreteStepRate pb δE δCD - discreteNegRate pb δCD =
      boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD := by
    rw [boundaryResidualRatio_def]; field_simp [hS_pos.ne']
  cases hbest : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
  | none =>
    obtain ⟨hP, hD⟩ := runCESPrefix_dualObj_step_denied b pb reqs hk hbest
    exact Optimization.oneStep_primal_dual_of_denied hP hD
  | some sStar =>
    let st := runCESPrefix b pb reqs k
    let opt := (reqs ⟨k, hk⟩).optionAt sStar
    obtain ⟨hw_val, hw_split, hdual_split⟩ :=
      runCESPrefix_dualObj_step_accepted b pb reqs hk hbest
    obtain ⟨_, _, _, hpE, hpC, hpD, _, _, hu_nonneg⟩ :=
      isStateConsistent_runCESPrefix b pb reqs (k + 1)
    have hu_nn : 0 ≤ (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := hu_nonneg ⟨k, hk⟩
    obtain ⟨hbu_pos, hbu_eq, _⟩ :=
      bestOptionIdx?_eq_some_spec (reqs ⟨k, hk⟩) st.pE st.pC st.pD hbest
    have hutil_pos : 0 < scheduleUtility st.pE st.pC st.pD opt := by
      rw [hbu_eq]
      exact hbu_pos
    have hterm : ∀ t : Fin T,
        b.eCap * (energyPrice b pb (st.yE t + opt.capProfile t) - energyPrice b pb (st.yE t)) +
          b.pChargeCap *
            (chargePrice b pb (st.yC t + opt.chargeProfile t) - chargePrice b pb (st.yC t)) +
          b.pDischargeCap *
            (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
        discreteStepRate pb δE δCD *
            (opt.capProfile t * energyPrice b pb (st.yE t) +
              opt.chargeProfile t * chargePrice b pb (st.yC t) -
              opt.chargeProfile t * dischargePrice b pb (st.yC t)) +
          boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
            (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
      intro t
      have hE0 : 0 ≤ opt.capProfile t := hnc.1 ⟨k, hk⟩ sStar t
      have hE_le :=
        energyPrice_discrete_diff_le (y := st.yE t) hb hpb hδE hE0 (hcapE ⟨k, hk⟩ sStar t)
      have hSE : Optimization.expStepFactor (6 * pb.uE / pb.lE) δE ≤
          discreteStepRate pb δE δCD := by rw [discreteStepRate_def]; exact le_max_left _ _
      have hE_rate :
          b.eCap * (energyPrice b pb (st.yE t + opt.capProfile t) - energyPrice b pb (st.yE t)) ≤
            discreteStepRate pb δE δCD * (opt.capProfile t * energyPrice b pb (st.yE t)) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSE (energyPrice_pos b hpb (st.yE t)).le) hE0
        linarith
      have hc_abs := hcharge ⟨k, hk⟩ sStar t
      have hminC := mul_le_mul_of_nonneg_left (min_le_left b.pChargeCap b.pDischargeCap) hδCD.le
      have hminD := mul_le_mul_of_nonneg_left (min_le_right b.pChargeCap b.pDischargeCap) hδCD.le
      have hc_le_C : opt.chargeProfile t ≤ δCD * b.pChargeCap := (abs_le.mp hc_abs).2.trans hminC
      have hc_le_D : opt.chargeProfile t ≤ δCD * b.pDischargeCap := (abs_le.mp hc_abs).2.trans hminD
      have hc_ge_C : -δCD * b.pChargeCap ≤ opt.chargeProfile t := by
        linarith [(abs_le.mp hc_abs).1, hminC]
      have hc_ge_D : -δCD * b.pDischargeCap ≤ opt.chargeProfile t := by
        linarith [(abs_le.mp hc_abs).1, hminD]
      have hcoeff_nn : 0 ≤ boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD :=
        mul_nonneg hres_pos.le hS_pos.le
      rcases hnc.2 t with hpos_c | hneg_c
      · have hc0 : 0 ≤ opt.chargeProfile t := hpos_c ⟨k, hk⟩ sStar
        have hyc0 : 0 ≤ st.yC t := runCESPrefix_yC_nonneg_of b pb hpos_c k
        have hC_le := chargePrice_discrete_pos_diff_le (y := st.yC t) hb hpb hδCD hc0 hc_le_C
        have hD_le := dischargePrice_discrete_pos_diff_le (y := st.yC t) hb hpb hδCD hc0 hc_le_D
        have hSC : Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD ≤
            discreteStepRate pb δE δCD := by
          rw [discreteStepRate_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        have hSD : discreteNegRate pb δCD ≤ expNegStepFactor (6 * pb.uD / pb.lD) δCD := by
          rw [discreteNegRate_def]; exact min_le_right _ _
        have hC_rate : b.pChargeCap * (chargePrice b pb (st.yC t + opt.chargeProfile t) -
              chargePrice b pb (st.yC t)) ≤
            discreteStepRate pb δE δCD * chargePrice b pb (st.yC t) * opt.chargeProfile t :=
          hC_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSC (chargePrice_pos b hpb (st.yC t)).le) hc0)
        have hD_rate : b.pDischargeCap * (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
            -discreteNegRate pb δCD * dischargePrice b pb (st.yC t) * opt.chargeProfile t :=
          hD_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hSD)
            (dischargePrice_pos b hpb (st.yC t)).le) hc0)
        have hpD_bound : dischargePrice b pb (st.yC t) ≤ powerValuationLowerBound reqs / 6 :=
          ((dischargePrice_zero hb hpb ▸ dischargePrice_antitone hb hpb hyc0)).trans
            (div_le_div_of_nonneg_right hlD (by norm_num))
        have hres_mul : (discreteStepRate pb δE δCD - discreteNegRate pb δCD) *
              dischargePrice b pb (st.yC t) * opt.chargeProfile t ≤
            boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
              (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
          rw [hS_sub, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpD_bound hcoeff_nn) hc0
        linarith
      · let dy := -opt.chargeProfile t
        have hdy0 : 0 ≤ dy := neg_nonneg.mpr (hneg_c ⟨k, hk⟩ sStar)
        have hyc0 : st.yC t ≤ 0 := runCESPrefix_yC_nonpos_of b pb hneg_c k
        have hC_le := chargePrice_discrete_neg_diff_le (y := st.yC t) hb hpb hδCD hdy0
          (by dsimp [dy]; linarith)
        have hD_le := dischargePrice_discrete_neg_diff_le (y := st.yC t) hb hpb hδCD hdy0
          (by dsimp [dy]; linarith)
        have hSD_pos : Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD ≤
            discreteStepRate pb δE δCD := by
          rw [discreteStepRate_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hSC_neg : discreteNegRate pb δCD ≤ expNegStepFactor (6 * pb.uC / pb.lC) δCD := by
          rw [discreteNegRate_def]; exact min_le_left _ _
        have hsub : st.yC t + opt.chargeProfile t = st.yC t - dy := by dsimp [dy]; ring
        have hC_rate : b.pChargeCap * (chargePrice b pb (st.yC t + opt.chargeProfile t) -
              chargePrice b pb (st.yC t)) ≤
            -discreteNegRate pb δCD * chargePrice b pb (st.yC t) * dy := by
          rw [hsub]; exact hC_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_neg hSC_neg) (chargePrice_pos b hpb (st.yC t)).le)
            hdy0)
        have hD_rate : b.pDischargeCap * (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
            discreteStepRate pb δE δCD * dischargePrice b pb (st.yC t) * dy := by
          rw [hsub]; exact hD_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSD_pos (dischargePrice_pos b hpb (st.yC t)).le) hdy0)
        have hpC_bound : chargePrice b pb (st.yC t) ≤ powerValuationLowerBound reqs / 6 :=
          ((chargePrice_zero hb hpb ▸ chargePrice_mono hb hpb hyc0)).trans
            (div_le_div_of_nonneg_right hlC (by norm_num))
        have hres_mul : (discreteStepRate pb δE δCD - discreteNegRate pb δCD) *
              chargePrice b pb (st.yC t) * dy ≤
            boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
              (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
          rw [hS_sub, abs_of_nonpos (hneg_c ⟨k, hk⟩ sStar)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpC_bound hcoeff_nn) hdy0
        have hlin : discreteStepRate pb δE δCD * dischargePrice b pb (st.yC t) * dy -
              discreteNegRate pb δCD * chargePrice b pb (st.yC t) * dy =
            discreteStepRate pb δE δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
              opt.chargeProfile t * dischargePrice b pb (st.yC t)) +
            (discreteStepRate pb δE δCD - discreteNegRate pb δCD) *
              chargePrice b pb (st.yC t) * dy := by dsimp [dy]; ring
        linarith
    have hsum_le :
        dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
            dualObj b (dualVarsOfState st) - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ ≤
          discreteStepRate pb δE δCD *
              (opt.valuation - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩) +
            boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
              (powerValuationLowerBound reqs / 6) * ∑ t : Fin T, |opt.chargeProfile t| := by
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) ↦ hterm t
      rw [← hdual_split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hp : ∑ t : Fin T, (opt.capProfile t * energyPrice b pb (st.yE t) +
            opt.chargeProfile t * chargePrice b pb (st.yC t) -
            opt.chargeProfile t * dischargePrice b pb (st.yC t)) =
          opt.valuation - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := by
        linarith [hw_val, hw_split]
      rwa [hp] at hsum
    have hres_val :
        boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
            (powerValuationLowerBound reqs / 6) * ∑ t : Fin T, |opt.chargeProfile t| ≤
          (boundaryResidualRatio pb δE δCD / 18) * discreteStepRate pb δE δCD * opt.valuation := by
      have hcoeff_nn : 0 ≤ boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD :=
        mul_nonneg hres_pos.le hS_pos.le
      rcases (Finset.sum_nonneg fun t _ ↦ abs_nonneg (opt.chargeProfile t)).eq_or_lt with
          hpow0 | hpow_pos
      · have hzero : ∑ t : Fin T, |opt.chargeProfile t| = 0 := hpow0.symm
        have hc_zero : ∀ t : Fin T, opt.chargeProfile t = 0 := fun t ↦ abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun τ _ ↦ abs_nonneg _)).mp hzero t
            (Finset.mem_univ t))
        have hprice_nn : 0 ≤ schedulePrice st.pE st.pC st.pD opt := by
          rw [schedulePrice_def]; refine Finset.sum_nonneg fun t _ ↦ ?_
          simp only [hc_zero t, zero_mul, add_zero, sub_zero]
          obtain ⟨_, _, _, hpEt, _, _, _, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
          rw [hpEt t]; exact mul_nonneg (hnc.1 ⟨k, hk⟩ sStar t) (energyPrice_pos b hpb _).le
        rw [scheduleUtility_def] at hutil_pos; rw [hzero, mul_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg hres_pos.le (by norm_num)) hS_pos.le) (by linarith)
      · have hmul_lb : powerValuationLowerBound reqs * (3 * ∑ t : Fin T, |opt.chargeProfile t|) ≤
            opt.valuation :=
          (le_div_iff₀ (by linarith)).mp (powerValuationLowerBound_le reqs ⟨k, hk⟩ sStar hpow_pos)
        have hcomb := mul_le_mul_of_nonneg_left (show (powerValuationLowerBound reqs / 6) *
            ∑ t : Fin T, |opt.chargeProfile t| ≤ opt.valuation / 18 by linarith) hcoeff_nn
        linarith [show boundaryResidualRatio pb δE δCD * discreteStepRate pb δE δCD *
            (opt.valuation / 18) = (boundaryResidualRatio pb δE δCD / 18) *
              discreteStepRate pb δE δCD * opt.valuation by ring]
    have hu_le : (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ ≤
        discreteStepRate pb δE δCD * (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := by
      nlinarith [hu_nn, hSpos]
    have hD_le : dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState st) ≤ effectiveStepAlpha pb δE δCD * opt.valuation := by
      rw [effectiveStepAlpha_def]
      have hring : discreteStepRate pb δE δCD * (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ +
            (discreteStepRate pb δE δCD * (opt.valuation -
                (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩) +
              (boundaryResidualRatio pb δE δCD / 18) * discreteStepRate pb δE δCD *
                opt.valuation) =
          (1 + boundaryResidualRatio pb δE δCD / 18) * discreteStepRate pb δE δCD *
            opt.valuation := by ring
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hD_le (one_div_pos.mpr halpha_pos).le
    rw [← mul_assoc, one_div_mul_cancel halpha_pos.ne', one_mul] at hdiv
    simpa [st, opt, hw_val] using hdiv

/-- Repaired additive competitive-ratio guarantee for `runCES` under non-cancelling arrivals,
power valuation lower bounds, and discrete capacity/power step-size bounds. -/
theorem competitiveRatio_runCES_additive {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs) (hlD : pb.lD ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap) :
    offlineOpt b reqs ≤ effectiveStepAlpha pb δE δCD * (runCES b pb reqs).welfare +
        dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) :=
  (cesCompetitiveRatio_of_step_bounds hb hpb hnc
    (zero_lt_one.trans_le (one_le_effectiveStepAlpha hpb hδE hδCD)) fun _ hk ↦
      runCESPrefix_step_bound hb hpb hnc hlC hlD hδE hδCD hcapE hcharge hk).1

/-- Repaired discrete competitive-ratio theorem for `runCES`: `2 * effectiveStepAlpha pb δE δCD`-
competitiveness under non-cancelling arrivals, power valuation lower bounds, discrete step-size
bounds, and the initial dual bound `D⁰ ≤ (1 / 2) * OPT`. -/
theorem competitiveRatio_runCES {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs) (hlD : pb.lD ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    (hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ≤
      (1 / 2) * offlineOpt b reqs) :
    offlineOpt b reqs ≤ 2 * effectiveStepAlpha pb δE δCD * (runCES b pb reqs).welfare :=
  (cesCompetitiveRatio_of_step_bounds hb hpb hnc
    (zero_lt_one.trans_le (one_le_effectiveStepAlpha hpb hδE hδCD)) fun _ hk ↦
      runCESPrefix_step_bound hb hpb hnc hlC hlD hδE hδCD hcapE hcharge hk).2 hD0

/-- Combined primal feasibility and repaired `(2 * effectiveStepAlpha pb δE δCD)`-competitiveness
for the guarded online scheduling algorithm `runCESGuarded` whenever the unguarded trajectory
stays within the battery capacity and power bounds. -/
theorem competitiveRatio_runCESGuarded_of_feasible {N T : ℕ} {b : BatteryParams}
    {pb : PriceBounds} {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs) (hlD : pb.lD ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    (hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ≤
      (1 / 2) * offlineOpt b reqs)
    (hfeas : ∀ t : Fin T, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t) :
    IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCESGuarded b pb reqs)) ∧
      offlineOpt b reqs ≤ 2 * effectiveStepAlpha pb δE δCD * (runCESGuarded b pb reqs).welfare := by
  have heq := runCES_eq_runCESGuarded_of_feasible hb.toNonneg pb hnc hfeas
  refine ⟨isIntegerPrimalFeasible_runCESGuarded hb.toNonneg pb reqs, ?_⟩
  rw [← heq]
  exact competitiveRatio_runCES hb hpb hnc hlC hlD hδE hδCD hcapE hcharge hD0

/-- Tighter one-step primal-dual increment bound for `runCESPrefix` under symmetric power lower
bounds `pb.lC = pb.lD` (holding whenever both equal `powerValuationLowerBound reqs`), achieving
parameter `symmetricStepAlpha pb δE δCD` whose small-step limit recovers
`max (2 * ln (6 uE / lE)) (2 * ln (6 uC / lC))` without restricting `uE / lE` relative to
`uC / lC`. -/
theorem runCESPrefix_step_bound_of_eq_powerLower {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    {k : ℕ} (hk : k < N) :
    (1 / symmetricStepAlpha pb δE δCD) *
        (dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState (runCESPrefix b pb reqs k))) ≤
      (runCESPrefix b pb reqs (k + 1)).welfare - (runCESPrefix b pb reqs k).welfare := by
  have hlD : pb.lD ≤ powerValuationLowerBound reqs := hlCD ▸ hlC
  have halpha_pos : 0 < symmetricStepAlpha pb δE δCD :=
    zero_lt_one.trans_le (one_le_symmetricStepAlpha hpb hδE hδCD)
  have hSpos : 1 ≤ discreteStepRate pb δE δCD :=
    ((one_lt_rawLogRate hpb).trans (rawLogRate_lt_discreteStepRate hpb hδE hδCD)).le
  have hpow_le : discretePowerStepRate pb δCD ≤ discreteStepRate pb δE δCD :=
    discretePowerStepRate_le_discreteStepRate pb δE δCD
  have hgap_nn : 0 ≤ discretePowerStepRate pb δCD - discreteNegRate pb δCD :=
    sub_nonneg.mpr (discreteNegRate_lt_discretePowerStepRate hpb hδCD).le
  cases hbest : bestOptionIdx? (reqs ⟨k, hk⟩) (runCESPrefix b pb reqs k).pE
      (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
  | none =>
    obtain ⟨hP, hD⟩ := runCESPrefix_dualObj_step_denied b pb reqs hk hbest
    exact Optimization.oneStep_primal_dual_of_denied hP hD
  | some sStar =>
    let st := runCESPrefix b pb reqs k
    let opt := (reqs ⟨k, hk⟩).optionAt sStar
    obtain ⟨hw_val, hw_split, hdual_split⟩ :=
      runCESPrefix_dualObj_step_accepted b pb reqs hk hbest
    obtain ⟨_, _, _, _, _, _, _, _, hu_nonneg⟩ :=
      isStateConsistent_runCESPrefix b pb reqs (k + 1)
    have hu_nn : 0 ≤ (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := hu_nonneg ⟨k, hk⟩
    obtain ⟨hbu_pos, hbu_eq, _⟩ :=
      bestOptionIdx?_eq_some_spec (reqs ⟨k, hk⟩) st.pE st.pC st.pD hbest
    have hutil_pos : 0 < scheduleUtility st.pE st.pC st.pD opt := hbu_eq ▸ hbu_pos
    have hterm : ∀ t : Fin T,
        b.eCap * (energyPrice b pb (st.yE t + opt.capProfile t) - energyPrice b pb (st.yE t)) +
          b.pChargeCap *
            (chargePrice b pb (st.yC t + opt.chargeProfile t) - chargePrice b pb (st.yC t)) +
          b.pDischargeCap *
            (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
        discreteStepRate pb δE δCD *
            (opt.capProfile t * energyPrice b pb (st.yE t) +
              opt.chargeProfile t * chargePrice b pb (st.yC t) -
              opt.chargeProfile t * dischargePrice b pb (st.yC t)) +
          (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
            (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
      intro t
      have hE0 : 0 ≤ opt.capProfile t := hnc.1 ⟨k, hk⟩ sStar t
      have hE_le :=
        energyPrice_discrete_diff_le (y := st.yE t) hb hpb hδE hE0 (hcapE ⟨k, hk⟩ sStar t)
      have hSE : Optimization.expStepFactor (6 * pb.uE / pb.lE) δE ≤
          discreteStepRate pb δE δCD := by rw [discreteStepRate_def]; exact le_max_left _ _
      have hE_rate :
          b.eCap * (energyPrice b pb (st.yE t + opt.capProfile t) - energyPrice b pb (st.yE t)) ≤
            discreteStepRate pb δE δCD * (opt.capProfile t * energyPrice b pb (st.yE t)) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSE (energyPrice_pos b hpb (st.yE t)).le) hE0
        linarith
      have hc_abs := hcharge ⟨k, hk⟩ sStar t
      have hminC := mul_le_mul_of_nonneg_left (min_le_left b.pChargeCap b.pDischargeCap) hδCD.le
      have hminD := mul_le_mul_of_nonneg_left (min_le_right b.pChargeCap b.pDischargeCap) hδCD.le
      have hc_le_C : opt.chargeProfile t ≤ δCD * b.pChargeCap := (abs_le.mp hc_abs).2.trans hminC
      have hc_le_D : opt.chargeProfile t ≤ δCD * b.pDischargeCap := (abs_le.mp hc_abs).2.trans hminD
      rcases hnc.2 t with hpos_c | hneg_c
      · have hc0 : 0 ≤ opt.chargeProfile t := hpos_c ⟨k, hk⟩ sStar
        have hyc0 : 0 ≤ st.yC t := runCESPrefix_yC_nonneg_of b pb hpos_c k
        have hC_le := chargePrice_discrete_pos_diff_le (y := st.yC t) hb hpb hδCD hc0 hc_le_C
        have hD_le := dischargePrice_discrete_pos_diff_le (y := st.yC t) hb hpb hδCD hc0 hc_le_D
        have hSC : Optimization.expStepFactor (6 * pb.uC / pb.lC) δCD ≤
            discretePowerStepRate pb δCD := by
          rw [discretePowerStepRate_def]; exact le_max_left _ _
        have hSD : discreteNegRate pb δCD ≤ expNegStepFactor (6 * pb.uD / pb.lD) δCD := by
          rw [discreteNegRate_def]; exact min_le_right _ _
        have hC_rate : b.pChargeCap * (chargePrice b pb (st.yC t + opt.chargeProfile t) -
              chargePrice b pb (st.yC t)) ≤
            discretePowerStepRate pb δCD * chargePrice b pb (st.yC t) * opt.chargeProfile t :=
          hC_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSC (chargePrice_pos b hpb (st.yC t)).le) hc0)
        have hD_rate : b.pDischargeCap * (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
            -discreteNegRate pb δCD * dischargePrice b pb (st.yC t) * opt.chargeProfile t :=
          hD_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hSD)
            (dischargePrice_pos b hpb (st.yC t)).le) hc0)
        have hsub_nn : 0 ≤ chargePrice b pb (st.yC t) - dischargePrice b pb (st.yC t) :=
          chargePrice_sub_dischargePrice_nonneg_of_nonneg hb hpb hlCD.symm.le hyc0
        have hnet_nn : 0 ≤ opt.chargeProfile t * chargePrice b pb (st.yC t) -
            opt.chargeProfile t * dischargePrice b pb (st.yC t) := by
          nlinarith
        have hpow_step :
            discretePowerStepRate pb δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
                opt.chargeProfile t * dischargePrice b pb (st.yC t)) ≤
              discreteStepRate pb δE δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
                opt.chargeProfile t * dischargePrice b pb (st.yC t)) :=
          mul_le_mul_of_nonneg_right hpow_le hnet_nn
        have hpD_bound : dischargePrice b pb (st.yC t) ≤ powerValuationLowerBound reqs / 6 :=
          ((dischargePrice_zero hb hpb ▸ dischargePrice_antitone hb hpb hyc0)).trans
            (div_le_div_of_nonneg_right hlD (by norm_num))
        have hres_mul : (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              dischargePrice b pb (st.yC t) * opt.chargeProfile t ≤
            (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
          rw [abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpD_bound hgap_nn) hc0
        linarith
      · let dy := -opt.chargeProfile t
        have hdy0 : 0 ≤ dy := neg_nonneg.mpr (hneg_c ⟨k, hk⟩ sStar)
        have hyc0 : st.yC t ≤ 0 := runCESPrefix_yC_nonpos_of b pb hneg_c k
        have hC_le := chargePrice_discrete_neg_diff_le (y := st.yC t) hb hpb hδCD hdy0
          (by dsimp [dy]; linarith [(abs_le.mp hc_abs).1, hminC])
        have hD_le := dischargePrice_discrete_neg_diff_le (y := st.yC t) hb hpb hδCD hdy0
          (by dsimp [dy]; linarith [(abs_le.mp hc_abs).1, hminD])
        have hSD_pos : Optimization.expStepFactor (6 * pb.uD / pb.lD) δCD ≤
            discretePowerStepRate pb δCD := by
          rw [discretePowerStepRate_def]; exact le_max_right _ _
        have hSC_neg : discreteNegRate pb δCD ≤ expNegStepFactor (6 * pb.uC / pb.lC) δCD := by
          rw [discreteNegRate_def]; exact min_le_left _ _
        have hsub : st.yC t + opt.chargeProfile t = st.yC t - dy := by dsimp [dy]; ring
        have hC_rate : b.pChargeCap * (chargePrice b pb (st.yC t + opt.chargeProfile t) -
              chargePrice b pb (st.yC t)) ≤
            -discreteNegRate pb δCD * chargePrice b pb (st.yC t) * dy := by
          rw [hsub]; exact hC_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_neg hSC_neg) (chargePrice_pos b hpb (st.yC t)).le)
            hdy0)
        have hD_rate : b.pDischargeCap * (dischargePrice b pb (st.yC t + opt.chargeProfile t) -
              dischargePrice b pb (st.yC t)) ≤
            discretePowerStepRate pb δCD * dischargePrice b pb (st.yC t) * dy := by
          rw [hsub]; exact hD_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSD_pos (dischargePrice_pos b hpb (st.yC t)).le) hdy0)
        have hsub_np : chargePrice b pb (st.yC t) - dischargePrice b pb (st.yC t) ≤ 0 :=
          chargePrice_sub_dischargePrice_nonpos_of_nonpos hb hpb hlCD.le hyc0
        have hnet_nn : 0 ≤ opt.chargeProfile t * chargePrice b pb (st.yC t) -
            opt.chargeProfile t * dischargePrice b pb (st.yC t) := by
          nlinarith [hneg_c ⟨k, hk⟩ sStar, hsub_np]
        have hpow_step :
            discretePowerStepRate pb δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
                opt.chargeProfile t * dischargePrice b pb (st.yC t)) ≤
              discreteStepRate pb δE δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
                opt.chargeProfile t * dischargePrice b pb (st.yC t)) :=
          mul_le_mul_of_nonneg_right hpow_le hnet_nn
        have hpC_bound : chargePrice b pb (st.yC t) ≤ powerValuationLowerBound reqs / 6 :=
          ((chargePrice_zero hb hpb ▸ chargePrice_mono hb hpb hyc0)).trans
            (div_le_div_of_nonneg_right hlC (by norm_num))
        have hres_mul : (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              chargePrice b pb (st.yC t) * dy ≤
            (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              (powerValuationLowerBound reqs / 6) * |opt.chargeProfile t| := by
          rw [abs_of_nonpos (hneg_c ⟨k, hk⟩ sStar)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpC_bound hgap_nn) hdy0
        have hlin : discretePowerStepRate pb δCD * dischargePrice b pb (st.yC t) * dy -
              discreteNegRate pb δCD * chargePrice b pb (st.yC t) * dy =
            discretePowerStepRate pb δCD * (opt.chargeProfile t * chargePrice b pb (st.yC t) -
              opt.chargeProfile t * dischargePrice b pb (st.yC t)) +
            (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              chargePrice b pb (st.yC t) * dy := by dsimp [dy]; ring
        linarith
    have hsum_le :
        dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
            dualObj b (dualVarsOfState st) - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ ≤
          discreteStepRate pb δE δCD *
              (opt.valuation - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩) +
            (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
              (powerValuationLowerBound reqs / 6) * ∑ t : Fin T, |opt.chargeProfile t| := by
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) ↦ hterm t
      rw [← hdual_split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hp : ∑ t : Fin T, (opt.capProfile t * energyPrice b pb (st.yE t) +
            opt.chargeProfile t * chargePrice b pb (st.yC t) -
            opt.chargeProfile t * dischargePrice b pb (st.yC t)) =
          opt.valuation - (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := by
        linarith [hw_val, hw_split]
      rwa [hp] at hsum
    have hres_val :
        (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
            (powerValuationLowerBound reqs / 6) * ∑ t : Fin T, |opt.chargeProfile t| ≤
          ((discretePowerStepRate pb δCD - discreteNegRate pb δCD) / 18) * opt.valuation := by
      rcases (Finset.sum_nonneg fun t _ ↦ abs_nonneg (opt.chargeProfile t)).eq_or_lt with
          hpow0 | hpow_pos
      · have hzero : ∑ t : Fin T, |opt.chargeProfile t| = 0 := hpow0.symm
        have hc_zero : ∀ t : Fin T, opt.chargeProfile t = 0 := fun t ↦ abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun τ _ ↦ abs_nonneg _)).mp hzero t
            (Finset.mem_univ t))
        have hprice_nn : 0 ≤ schedulePrice st.pE st.pC st.pD opt := by
          rw [schedulePrice_def]; refine Finset.sum_nonneg fun t _ ↦ ?_
          simp only [hc_zero t, zero_mul, add_zero, sub_zero]
          obtain ⟨_, _, _, hpEt, _, _, _, _, _⟩ := isStateConsistent_runCESPrefix b pb reqs k
          rw [hpEt t]; exact mul_nonneg (hnc.1 ⟨k, hk⟩ sStar t) (energyPrice_pos b hpb _).le
        rw [scheduleUtility_def] at hutil_pos; rw [hzero, mul_zero]
        exact mul_nonneg (div_nonneg hgap_nn (by norm_num)) (by linarith)
      · have hmul_lb : powerValuationLowerBound reqs * (3 * ∑ t : Fin T, |opt.chargeProfile t|) ≤
            opt.valuation :=
          (le_div_iff₀ (by linarith)).mp (powerValuationLowerBound_le reqs ⟨k, hk⟩ sStar hpow_pos)
        have hcomb := mul_le_mul_of_nonneg_left (show (powerValuationLowerBound reqs / 6) *
            ∑ t : Fin T, |opt.chargeProfile t| ≤ opt.valuation / 18 by linarith) hgap_nn
        linarith [show (discretePowerStepRate pb δCD - discreteNegRate pb δCD) *
            (opt.valuation / 18) =
              ((discretePowerStepRate pb δCD - discreteNegRate pb δCD) / 18) *
                opt.valuation by ring]
    have hu_le : (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ ≤
        discreteStepRate pb δE δCD * (runCESPrefix b pb reqs (k + 1)).u ⟨k, hk⟩ := by
      nlinarith [hu_nn, hSpos]
    have hD_le : dualObj b (dualVarsOfState (runCESPrefix b pb reqs (k + 1))) -
          dualObj b (dualVarsOfState st) ≤ symmetricStepAlpha pb δE δCD * opt.valuation := by
      rw [symmetricStepAlpha_def]
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hD_le (one_div_pos.mpr halpha_pos).le
    rw [← mul_assoc, one_div_mul_cancel halpha_pos.ne', one_mul] at hdiv
    simpa [st, opt, hw_val] using hdiv

/-- Repaired additive competitive-ratio guarantee for `runCES` under symmetric power lower bounds
`pb.lC = pb.lD`, non-cancelling arrivals, and discrete step-size bounds. -/
theorem competitiveRatio_runCES_additive_of_eq_powerLower {N T : ℕ} {b : BatteryParams}
    {pb : PriceBounds} {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap) :
    offlineOpt b reqs ≤ symmetricStepAlpha pb δE δCD * (runCES b pb reqs).welfare +
        dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) :=
  (cesCompetitiveRatio_of_step_bounds hb hpb hnc
    (zero_lt_one.trans_le (one_le_symmetricStepAlpha hpb hδE hδCD)) fun _ hk ↦
      runCESPrefix_step_bound_of_eq_powerLower hb hpb hlCD hnc hlC hδE hδCD hcapE hcharge hk).1

/-- Repaired discrete competitive-ratio theorem for `runCES` under symmetric power lower bounds
`pb.lC = pb.lD`: `2 * symmetricStepAlpha pb δE δCD`-competitiveness, whose small-step limit
recovers `max (2 * ln (6 uE / lE)) (2 * ln (6 uC / lC))` without restricting `uE / lE` relative to
`uC / lC`. -/
theorem competitiveRatio_runCES_of_eq_powerLower {N T : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    (hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ≤
      (1 / 2) * offlineOpt b reqs) :
    offlineOpt b reqs ≤ 2 * symmetricStepAlpha pb δE δCD * (runCES b pb reqs).welfare :=
  (cesCompetitiveRatio_of_step_bounds hb hpb hnc
    (zero_lt_one.trans_le (one_le_symmetricStepAlpha hpb hδE hδCD)) fun _ hk ↦
      runCESPrefix_step_bound_of_eq_powerLower hb hpb hlCD hnc hlC hδE hδCD hcapE hcharge hk).2 hD0

/-- Combined integer primal feasibility and repaired `(2 * symmetricStepAlpha pb δE δCD)`-
competitiveness for `runCESGuarded` under symmetric power lower bounds `pb.lC = pb.lD` whenever the
unguarded trajectory stays within the battery capacity and power bounds. -/
theorem competitiveRatio_runCESGuarded_of_eq_powerLower {N T : ℕ} {b : BatteryParams}
    {pb : PriceBounds} {reqs : Fin N → StorageRequest T} {δE δCD : ℝ}
    (hb : b.Pos) (hpb : pb.PosOrder) (hlCD : pb.lC = pb.lD) (hnc : NonCancelling reqs)
    (hlC : pb.lC ≤ powerValuationLowerBound reqs)
    (hδE : 0 < δE) (hδCD : 0 < δCD)
    (hcapE : ∀ n s t, ((reqs n).optionAt s).capProfile t ≤ δE * b.eCap)
    (hcharge : ∀ (n : Fin N) (s : Fin (reqs n).options.length) (t : Fin T),
      |((reqs n).optionAt s).chargeProfile t| ≤ δCD * min b.pChargeCap b.pDischargeCap)
    (hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState N T)) ≤
      (1 / 2) * offlineOpt b reqs)
    (hfeas : ∀ t : Fin T, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t) :
    IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCESGuarded b pb reqs)) ∧
      offlineOpt b reqs ≤ 2 * symmetricStepAlpha pb δE δCD * (runCESGuarded b pb reqs).welfare := by
  have heq := runCES_eq_runCESGuarded_of_feasible hb.toNonneg pb hnc hfeas
  refine ⟨isIntegerPrimalFeasible_runCESGuarded hb.toNonneg pb reqs, ?_⟩
  rw [← heq]
  exact competitiveRatio_runCES_of_eq_powerLower hb hpb hlCD hnc hlC hδE hδCD hcapE hcharge hD0

/-- As step size `δ → 0⁺`, `discreteStepRate pb δ δ` converges to `rawLogRate pb`. -/
theorem tendsto_discreteStepRate {pb : PriceBounds} (hpb : pb.PosOrder) :
    Filter.Tendsto (fun δ : ℝ ↦ discreteStepRate pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rawLogRate pb)) := by
  have hE := Optimization.tendsto_expStepFactor_log
    (zero_lt_one.trans (six_mul_div_gt_one hpb.1 hpb.2.1))
  have hC := Optimization.tendsto_expStepFactor_log
    (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1))
  have hD := Optimization.tendsto_expStepFactor_log
    (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2))
  simpa only [discreteStepRate_def, rawLogRate_def] using hE.max (hC.max hD)

/-- As step size `δ → 0⁺`, `discretePowerStepRate pb δ` converges to
`max (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD))`. -/
theorem tendsto_discretePowerStepRate {pb : PriceBounds} (hpb : pb.PosOrder) :
    Filter.Tendsto (fun δ : ℝ ↦ discretePowerStepRate pb δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (max (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)))) := by
  have hC := Optimization.tendsto_expStepFactor_log
    (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1))
  have hD := Optimization.tendsto_expStepFactor_log
    (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2))
  simpa only [discretePowerStepRate_def] using hC.max hD

/-- Under `pb.PosOrder` and `pb.EqualPowerRatio`, `boundaryResidualRatio pb δ δ` converges as
`δ → 0⁺` to `1 - Real.log (6 * pb.uC / pb.lC) / rawLogRate pb`. -/
theorem tendsto_boundaryResidualRatio {pb : PriceBounds} (hpb : pb.PosOrder)
    (hCD : pb.EqualPowerRatio) :
    Filter.Tendsto (fun δ : ℝ ↦ boundaryResidualRatio pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Real.log (6 * pb.uC / pb.lC) / rawLogRate pb)) := by
  have hneg : Filter.Tendsto (fun δ : ℝ ↦ discreteNegRate pb δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (min (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)))) := by
    simpa only [discreteNegRate_def] using
      (tendsto_expNegStepFactor_log (zero_lt_one.trans
          (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1))).min
        (tendsto_expNegStepFactor_log
          (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2)))
  have hrDC : 6 * pb.uD / pb.lD = 6 * pb.uC / pb.lC := by
    rw [mul_div_assoc, ← pb.equalPowerRatio_def.mp hCD, ← mul_div_assoc]
  have hmin : min (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)) =
      Real.log (6 * pb.uC / pb.lC) := by rw [hrDC, min_self]
  rw [hmin] at hneg
  have hraw_ne : rawLogRate pb ≠ 0 := (zero_lt_one.trans (one_lt_rawLogRate hpb)).ne'
  have hdiv : Filter.Tendsto (fun δ : ℝ ↦ discreteNegRate pb δ / discreteStepRate pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (6 * pb.uC / pb.lC) / rawLogRate pb)) :=
    hneg.div (tendsto_discreteStepRate hpb) hraw_ne
  simpa only [boundaryResidualRatio_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-- Under `pb.PosOrder` and `pb.EqualPowerRatio`, the asymmetric-lower-bound competitive factor
`2 * effectiveStepAlpha pb δ δ` converges as `δ → 0⁺` to
`2 * (rawLogRate pb + (rawLogRate pb - Real.log (6 * pb.uC / pb.lC)) / 18)`. -/
theorem tendsto_two_mul_effectiveStepAlpha {pb : PriceBounds} (hpb : pb.PosOrder)
    (hCD : pb.EqualPowerRatio) :
    Filter.Tendsto (fun δ : ℝ ↦ 2 * effectiveStepAlpha pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (rawLogRate pb + (rawLogRate pb - Real.log (6 * pb.uC / pb.lC)) / 18))) := by
  have hfac : Filter.Tendsto (fun δ : ℝ ↦ 1 + boundaryResidualRatio pb δ δ / 18)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 + (1 - Real.log (6 * pb.uC / pb.lC) / rawLogRate pb) / 18)) :=
    tendsto_const_nhds.add ((tendsto_boundaryResidualRatio hpb hCD).div_const 18)
  have heff : Filter.Tendsto (fun δ : ℝ ↦ 2 * effectiveStepAlpha pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * ((1 + (1 - Real.log (6 * pb.uC / pb.lC) / rawLogRate pb) / 18) *
        rawLogRate pb))) := by
    simpa only [effectiveStepAlpha_def] using
      (hfac.mul (tendsto_discreteStepRate hpb)).const_mul 2
  have hraw_ne : rawLogRate pb ≠ 0 := (zero_lt_one.trans (one_lt_rawLogRate hpb)).ne'
  have hlim :
      2 * ((1 + (1 - Real.log (6 * pb.uC / pb.lC) / rawLogRate pb) / 18) * rawLogRate pb) =
        2 * (rawLogRate pb + (rawLogRate pb - Real.log (6 * pb.uC / pb.lC)) / 18) := by
    field_simp [hraw_ne]
  rwa [hlim] at heff

/-- Asymptotic recovery of the full logarithmic competitive factor: for every `pb.PosOrder` and
`pb.EqualPowerRatio` (without any restriction between `pb.uE / pb.lE` and `pb.uC / pb.lC`),
`2 * symmetricStepAlpha pb δ δ` converges as `δ → 0⁺` to
`max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC))`. -/
theorem tendsto_two_mul_symmetricStepAlpha {pb : PriceBounds} (hpb : pb.PosOrder)
    (hCD : pb.EqualPowerRatio) :
    Filter.Tendsto (fun δ : ℝ ↦ 2 * symmetricStepAlpha pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC)))) := by
  have hneg : Filter.Tendsto (fun δ : ℝ ↦ discreteNegRate pb δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (min (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)))) := by
    simpa only [discreteNegRate_def] using
      (tendsto_expNegStepFactor_log (zero_lt_one.trans
          (six_mul_div_gt_one hpb.2.2.1 hpb.2.2.2.1))).min
        (tendsto_expNegStepFactor_log
          (zero_lt_one.trans (six_mul_div_gt_one hpb.2.2.2.2.1 hpb.2.2.2.2.2)))
  have hpow := tendsto_discretePowerStepRate hpb
  have hrDC : 6 * pb.uD / pb.lD = 6 * pb.uC / pb.lC := by
    rw [mul_div_assoc, ← pb.equalPowerRatio_def.mp hCD, ← mul_div_assoc]
  have hmax : max (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)) =
      Real.log (6 * pb.uC / pb.lC) := by rw [hrDC, max_self]
  have hmin : min (Real.log (6 * pb.uC / pb.lC)) (Real.log (6 * pb.uD / pb.lD)) =
      Real.log (6 * pb.uC / pb.lC) := by rw [hrDC, min_self]
  rw [hmax] at hpow; rw [hmin] at hneg
  have hres : Filter.Tendsto
      (fun δ : ℝ ↦ (discretePowerStepRate pb δ - discreteNegRate pb δ) / 18)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.log (6 * pb.uC / pb.lC) - Real.log (6 * pb.uC / pb.lC)) / 18)) :=
    (hpow.sub hneg).div_const 18
  have hsym : Filter.Tendsto (fun δ : ℝ ↦ 2 * symmetricStepAlpha pb δ δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (rawLogRate pb +
        (Real.log (6 * pb.uC / pb.lC) - Real.log (6 * pb.uC / pb.lC)) / 18))) := by
    simpa only [symmetricStepAlpha_def] using
      ((tendsto_discreteStepRate hpb).add hres).const_mul 2
  have hlim :
      2 * (rawLogRate pb +
          (Real.log (6 * pb.uC / pb.lC) - Real.log (6 * pb.uC / pb.lC)) / 18) =
        max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC)) := by
    rw [sub_self, zero_div, add_zero, rawLogRate_def, hrDC, max_self,
      mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rwa [hlim] at hsym

end Papers.arxiv_2110_02396
