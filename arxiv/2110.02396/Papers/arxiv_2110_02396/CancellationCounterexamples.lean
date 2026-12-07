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
public import Papers.arxiv_2110_02396.Algorithm
public import Papers.arxiv_2110_02396.Defs
public import Papers.arxiv_2110_02396.Problem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Cancellation Counterexamples (Erratum 1)

Formal counterexamples demonstrating Erratum 1 of `arXiv:2110.02396v3` ("An Online Scheduling
Algorithm for a Community Energy Storage System" by Nathaniel Tucker and Mahnoosh Alizadeh):
under general arrivals with concurrent charging/discharging cancellations, accepted cancelling
requests reduce posted prices, so previously rejected high-value requests achieve strictly positive
utility at final posted prices (`¬ IsDualFeasible`), breaking both weak duality (`D^N < OPT` at
`m = 4`) and Theorem 1's competitive ratio (`α * P^N < OPT` at `m = 250`), even while
`runCES = runCESGuarded`, `IsIntegerPrimalFeasible` holds, and `D^0 ≤ (1 / 2) * OPT`.

## Main declarations

- `cexBattery`, `cexBattery_def`, `cexBounds`, `cexBounds_def`, `cexOptA`, `cexOptC`, `cexReqs`.
- `erratum1_dual_counterexample`: `m = 4` counterexample breaking `IsDualFeasible` and `D^N ≥ OPT`.
- `erratum1_competitive_counterexample`: `m = 250` counterexample breaking Theorem 1's competitive
  ratio `OPT ≤ α * P^N`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Section 3.1, Theorem 1, and
  Appendix Lemmas 1–3.

## Formalization Notes

Under general causal arrivals without `NonCancelling`, Algorithm 1 violates dual feasibility at
final posted prices and fails both weak duality (`D^N ≥ OPT`) and the Theorem 1 competitive bound.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

private lemma expPostedPrice_twoPow_le_cex {L U cap y a : ℝ} {e : ℕ} {m n : ℤ}
    (ha : 0 ≤ a) (hl : L / 6 = a * (2 : ℝ) ^ m) (h6 : 6 * U / L = (2 : ℝ) ^ (e : ℕ))
    (hy : (e : ℝ) * (y / cap) ≤ (n : ℝ)) :
    Optimization.expPostedPrice L U cap y ≤ a * (2 : ℝ) ^ (m + n) := by
  rw [Optimization.expPostedPrice_def, hl, h6, ← Real.rpow_natCast (2 : ℝ) e,
    ← Real.rpow_mul (by norm_num)]
  have hpow : (2 : ℝ) ^ ((e : ℝ) * (y / cap)) ≤ (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  rw [Real.rpow_intCast] at hpow
  calc a * (2 : ℝ) ^ m * (2 : ℝ) ^ ((e : ℝ) * (y / cap))
      ≤ a * (2 : ℝ) ^ m * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg ha (by positivity))
    _ = a * (2 : ℝ) ^ (m + n) := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]

/-- Counterexample battery parameters (`eCap = 2`, `pChargeCap = 1`, `pDischargeCap = 1`). -/
def cexBattery : BatteryParams := ⟨2, 1, 1⟩

theorem cexBattery_def : cexBattery = ⟨2, 1, 1⟩ := rfl

/-- Counterexample price bounds matching the exact valuation ratios of `cexReqs m`. -/
noncomputable def cexBounds : PriceBounds :=
  ⟨180 / 2 ^ 120, 30, 90 / 2 ^ 120, 30, 90 / 2 ^ 120, 30⟩

theorem cexBounds_def :
    cexBounds = ⟨180 / 2 ^ 120, 30, 90 / 2 ^ 120, 30, 90 / 2 ^ 120, 30⟩ := rfl

/-- Phase A / Phase B option over `T = 4`: reserves `1 / 10` energy capacity at `t = 1`,
charges `+1 / 10` at `t = 1`, and discharges `-1 / 10` at `t = 2`. -/
noncomputable def cexOptA (v : ℝ) : ScheduleOption 4 :=
  ⟨0, 3, ![0, 1 / 10, 0, 0], ![0, 1 / 10, -1 / 10, 0], v⟩

/-- Phase C cancelling option over `T = 4`: alternates `+1 / 10, -1 / 10, +1 / 10, -1 / 10`,
discharging `-1 / 10` at `t = 1` and charging `+1 / 10` at `t = 2` to cancel `cexOptA`. -/
noncomputable def cexOptC (v : ℝ) : ScheduleOption 4 :=
  ⟨0, 3, ![1 / 10, 0, 1 / 10, 0], ![1 / 10, -1 / 10, 1 / 10, -1 / 10], v⟩

/-- `25`-request counterexample sequence parameterized by `m ≥ 2`: `10` Phase A requests (`0..9`),
`10` high-value Phase B requests (`10..19`, valuation `3`), and `5` cancelling Phase C requests
(`20..24`, valuation `1 / m`). -/
noncomputable def cexReqs (m : ℕ) : Fin 25 → StorageRequest 4 := fun n ↦
  if n.1 = 0 then ⟨0, [cexOptA (54 / 2 ^ 120)]⟩
  else if n.1 < 10 then ⟨0, [cexOptA (1 / (m : ℝ))]⟩
  else if n.1 < 20 then ⟨0, [cexOptA 3]⟩
  else ⟨0, [cexOptC (1 / (m : ℝ))]⟩

private lemma cexOptA_isStrictPrefixEnergy (v : ℝ) : (cexOptA v).IsStrictPrefixEnergy := by
  rw [ScheduleOption.isStrictPrefixEnergy_def]; intro t
  fin_cases t <;> simp [cexOptA, Finset.sum_filter, Fin.sum_univ_four] <;> norm_num

private lemma cexOptA_isCausal (v : ℝ) : (cexOptA v).IsCausal :=
  (cexOptA_isStrictPrefixEnergy v).isCausal_of_nonneg_sum_zero
    (fun t ↦ by fin_cases t <;> norm_num [cexOptA])
    (by simp [cexOptA, Fin.sum_univ_four]; norm_num)

private lemma cexOptC_isStrictPrefixEnergy (v : ℝ) : (cexOptC v).IsStrictPrefixEnergy := by
  rw [ScheduleOption.isStrictPrefixEnergy_def]; intro t
  fin_cases t <;> simp [cexOptC, Finset.sum_filter, Fin.sum_univ_four] <;> norm_num

private lemma cexOptC_isCausal (v : ℝ) : (cexOptC v).IsCausal :=
  (cexOptC_isStrictPrefixEnergy v).isCausal_of_nonneg_sum_zero
    (fun t ↦ by fin_cases t <;> norm_num [cexOptC])
    (by simp [cexOptC, Fin.sum_univ_four]; norm_num)

private lemma cexOptA_schedulePrice (v : ℝ) (pE pC pD : Fin 4 → ℝ) :
    schedulePrice pE pC pD (cexOptA v) =
      (1 / 10) * (pE 1 + (pC 1 - pD 1) - (pC 2 - pD 2)) := by
  rw [schedulePrice_def, Fin.sum_univ_four]; simp [cexOptA]; ring

private lemma cexOptC_schedulePrice (v : ℝ) (pE pC pD : Fin 4 → ℝ) :
    schedulePrice pE pC pD (cexOptC v) =
      (1 / 10) * (pE 0 + pE 2 + (pC 0 - pD 0) - (pC 1 - pD 1) +
        (pC 2 - pD 2) - (pC 3 - pD 3)) := by
  rw [schedulePrice_def, Fin.sum_univ_four]; simp [cexOptC]; ring

private lemma cexReqs_options_len (m : ℕ) (n : Fin 25) : (cexReqs m n).options.length = 1 := by
  dsimp [cexReqs]; split_ifs <;> rfl

private lemma cexReqs_option_eq (m : ℕ) (n : Fin 25) (s : Fin (cexReqs m n).options.length) :
    s = ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (s.2.trans_eq (cexReqs_options_len m n)))

private lemma cexReqs_sum_options (m : ℕ) (n : Fin 25)
    (f : Fin (cexReqs m n).options.length → ℝ) :
    ∑ s, f s = f ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ :=
  Finset.sum_eq_single _ (fun s _ hne ↦ (hne (cexReqs_option_eq m n s)).elim)
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)

private lemma cexReqs_optionAt_eq (m : ℕ) (n : Fin 25) (s : Fin (cexReqs m n).options.length) :
    (cexReqs m n).optionAt s =
      if n.1 = 0 then cexOptA (54 / 2 ^ 120)
      else if n.1 < 10 then cexOptA (1 / (m : ℝ))
      else if n.1 < 20 then cexOptA 3
      else cexOptC (1 / (m : ℝ)) := by
  rw [cexReqs_option_eq m n s, StorageRequest.optionAt_def]
  dsimp [cexReqs]
  by_cases hn0 : n.1 = 0
  · simp [hn0]; rfl
  · by_cases hn10 : n.1 < 10
    · simp [hn0, hn10]; rfl
    · by_cases hn20 : n.1 < 20
      · simp [hn0, hn10, hn20]; rfl
      · simp [hn0, hn10, hn20]; rfl

private lemma cexReqs_opt_props {m : ℕ} (hm2 : 2 ≤ m) (hm250 : m ≤ 250) :
    cexBattery.Pos ∧ cexBounds.PosOrder ∧ cexBounds.EqualPowerRatio ∧
      (∀ (n : Fin 25) (s : Fin (cexReqs m n).options.length),
        ((cexReqs m n).optionAt s).IsStrictPrefixEnergy ∧
        ((cexReqs m n).optionAt s).IsCausal ∧
        (∀ t, ((cexReqs m n).optionAt s).capProfile t ≤ (1 / 20) * cexBattery.eCap) ∧
        (∀ t, |((cexReqs m n).optionAt s).chargeProfile t| ≤
          (1 / 10) * cexBattery.pChargeCap)) ∧
      cexBounds.lE = capValuationLowerBound (cexReqs m) ∧
      cexBounds.uE = capValuationUpperBound (cexReqs m) ∧
      cexBounds.lC = powerValuationLowerBound (cexReqs m) ∧
      cexBounds.uC = powerValuationUpperBound (cexReqs m) ∧
      cexBounds.lD = powerValuationLowerBound (cexReqs m) ∧
      cexBounds.uD = powerValuationUpperBound (cexReqs m) := by
  have hbPos : cexBattery.Pos := (BatteryParams.pos_def cexBattery).mpr
    ⟨by norm_num [cexBattery], by norm_num [cexBattery], by norm_num [cexBattery]⟩
  have hpbPos : cexBounds.PosOrder := (PriceBounds.posOrder_def cexBounds).mpr
    ⟨by norm_num [cexBounds], by norm_num [cexBounds], by norm_num [cexBounds],
     by norm_num [cexBounds], by norm_num [cexBounds], by norm_num [cexBounds]⟩
  have hpbRatio : cexBounds.EqualPowerRatio := by
    rw [PriceBounds.equalPowerRatio_def]; norm_num [cexBounds]
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm_le : (m : ℝ) ≤ 250 := by exact_mod_cast hm250
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2_120 : (2 : ℝ) ^ 20 ≤ 2 ^ 120 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2_20 : (1048576 : ℝ) ≤ 2 ^ 20 := by norm_num
  have hOptProp : ∀ (n : Fin 25) (s : Fin (cexReqs m n).options.length),
      ((cexReqs m n).optionAt s).IsStrictPrefixEnergy ∧ ((cexReqs m n).optionAt s).IsCausal ∧
      (∀ t, ((cexReqs m n).optionAt s).capProfile t ≤ (1 / 20) * cexBattery.eCap) ∧
      (∀ t, |((cexReqs m n).optionAt s).chargeProfile t| ≤
        (1 / 10) * cexBattery.pChargeCap) := by
    intro n s; rw [cexReqs_optionAt_eq]
    split_ifs <;> refine ⟨
      by first | exact cexOptA_isStrictPrefixEnergy _ | exact cexOptC_isStrictPrefixEnergy _,
      by first | exact cexOptA_isCausal _ | exact cexOptC_isCausal _,
      fun t ↦ by fin_cases t <;> norm_num [cexOptA, cexOptC, cexBattery],
      fun t ↦ by fin_cases t <;> norm_num [cexOptA, cexOptC, cexBattery]⟩
  have hcap_sum : ∀ (n : Fin 25) (s : Fin (cexReqs m n).options.length),
      ∑ t : Fin 4, ((cexReqs m n).optionAt s).capProfile t =
        if n.1 < 20 then 1 / 10 else 2 / 10 := by
    intro n s; rw [cexReqs_optionAt_eq]
    by_cases hn0 : n.1 = 0
    · simp [hn0, cexOptA, Fin.sum_univ_four]
    · by_cases hn10 : n.1 < 10
      · simp [hn0, hn10, show n.1 < 20 by omega, cexOptA, Fin.sum_univ_four]
      · by_cases hn20 : n.1 < 20
        · simp [hn0, hn10, hn20, cexOptA, Fin.sum_univ_four]
        · simp [hn0, hn10, hn20, cexOptC, Fin.sum_univ_four]; norm_num
  have hpow_sum : ∀ (n : Fin 25) (s : Fin (cexReqs m n).options.length),
      ∑ t : Fin 4, |((cexReqs m n).optionAt s).chargeProfile t| =
        if n.1 < 20 then 2 / 10 else 4 / 10 := by
    intro n s; rw [cexReqs_optionAt_eq]
    by_cases hn0 : n.1 = 0
    · simp [hn0, cexOptA, Fin.sum_univ_four, abs_of_pos]; norm_num
    · by_cases hn10 : n.1 < 10
      · simp [hn0, hn10, show n.1 < 20 by omega, cexOptA, Fin.sum_univ_four]; norm_num
      · by_cases hn20 : n.1 < 20
        · simp [hn0, hn10, hn20, cexOptA, Fin.sum_univ_four]; norm_num
        · simp [hn0, hn10, hn20, cexOptC, Fin.sum_univ_four]; norm_num
  have hval_eq : ∀ (n : Fin 25) (s : Fin (cexReqs m n).options.length),
      ((cexReqs m n).optionAt s).valuation =
        if n.1 = 0 then 54 / 2 ^ 120
        else if n.1 < 10 then 1 / (m : ℝ)
        else if n.1 < 20 then 3
        else 1 / (m : ℝ) := by
    intro n s; rw [cexReqs_optionAt_eq]; split_ifs <;> rfl
  have hm_div_30 : (m : ℝ)⁻¹ * 10 ≤ 30 := by rw [inv_mul_le_iff₀ hm_pos]; linarith
  have hlE : cexBounds.lE = capValuationLowerBound (cexReqs m) := by
    refine le_antisymm (le_capValuationLowerBound (cexReqs m)
        ⟨0, ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩,
          by rw [hcap_sum]; norm_num⟩ fun n s _ ↦ ?_) ?_
    · rw [hcap_sum, hval_eq]; dsimp [cexBounds]
      by_cases hn0 : n.1 = 0
      · simp [hn0]; norm_num
      · by_cases hn10 : n.1 < 10
        · simp only [hn0, ↓reduceIte, hn10, show n.1 < 20 by omega]
          have h1 : (180 : ℝ) / 2 ^ 120 ≤ 1 / 1000 := by linarith
          have h2 : (1 : ℝ) / 1000 ≤ (1 / (m : ℝ)) / (3 * (1 / 10)) := by
            rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
          exact h1.trans h2
        · by_cases hn20 : n.1 < 20
          · simp only [hn0, ↓reduceIte, hn10, hn20]; norm_num
          · simp only [hn0, ↓reduceIte, hn10, hn20]
            have h1 : (180 : ℝ) / 2 ^ 120 ≤ 1 / 1000 := by linarith
            have h2 : (1 : ℝ) / 1000 ≤ (1 / (m : ℝ)) / (3 * (2 / 10)) := by
              rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
            exact h1.trans h2
    · have hle := capValuationLowerBound_le (cexReqs m) 0
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ (by rw [hcap_sum]; norm_num)
      rw [hcap_sum, hval_eq] at hle; simpa [cexBounds] using le_trans hle (by norm_num)
  have huE : cexBounds.uE = capValuationUpperBound (cexReqs m) := by
    refine le_antisymm ?_ (capValuationUpperBound_le (cexReqs m)
        ⟨⟨10, by omega⟩, ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩, 1,
          by rw [cexReqs_optionAt_eq]; simp [cexOptA]⟩ fun n s t hpos ↦ ?_)
    · have hge := le_capValuationUpperBound (cexReqs m) ⟨10, by omega⟩
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ 1
        (by rw [cexReqs_optionAt_eq]; simp [cexOptA])
      rw [cexReqs_optionAt_eq] at hge; norm_num [cexOptA] at hge
      exact le_trans (by norm_num [cexBounds]) hge
    · rw [cexReqs_optionAt_eq] at hpos ⊢; dsimp [cexBounds]
      by_cases hn0 : n.1 = 0
      · simp only [hn0, ↓reduceIte, cexOptA] at hpos ⊢
        fin_cases t <;> simp at hpos ⊢; linarith
      · by_cases hn10 : n.1 < 10
        · simp only [hn0, ↓reduceIte, hn10, cexOptA] at hpos ⊢
          fin_cases t <;> simp at hpos ⊢; simpa using hm_div_30
        · by_cases hn20 : n.1 < 20
          · simp only [hn0, ↓reduceIte, hn10, hn20, cexOptA] at hpos ⊢
            fin_cases t <;> simp at hpos ⊢; norm_num
          · simp only [hn0, ↓reduceIte, hn10, hn20, cexOptC] at hpos ⊢
            fin_cases t <;> simp at hpos ⊢ <;> simpa using hm_div_30
  have hlC : cexBounds.lC = powerValuationLowerBound (cexReqs m) := by
    refine le_antisymm (le_powerValuationLowerBound (cexReqs m)
        ⟨0, ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩,
          by rw [hpow_sum]; norm_num⟩ fun n s _ ↦ ?_) ?_
    · rw [hpow_sum, hval_eq]; dsimp [cexBounds]
      by_cases hn0 : n.1 = 0
      · simp [hn0]; norm_num
      · by_cases hn10 : n.1 < 10
        · simp only [hn0, ↓reduceIte, hn10, show n.1 < 20 by omega]
          have h1 : (90 : ℝ) / 2 ^ 120 ≤ 1 / 1000 := by linarith
          have h2 : (1 : ℝ) / 1000 ≤ (1 / (m : ℝ)) / (3 * (2 / 10)) := by
            rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
          exact h1.trans h2
        · by_cases hn20 : n.1 < 20
          · simp only [hn0, ↓reduceIte, hn10, hn20]; norm_num
          · simp only [hn0, ↓reduceIte, hn10, hn20]
            have h1 : (90 : ℝ) / 2 ^ 120 ≤ 1 / 1000 := by linarith
            have h2 : (1 : ℝ) / 1000 ≤ (1 / (m : ℝ)) / (3 * (4 / 10)) := by
              rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
            exact h1.trans h2
    · have hle := powerValuationLowerBound_le (cexReqs m) 0
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ (by rw [hpow_sum]; norm_num)
      rw [hpow_sum, hval_eq] at hle; simpa [cexBounds] using le_trans hle (by norm_num)
  have huC : cexBounds.uC = powerValuationUpperBound (cexReqs m) := by
    refine le_antisymm ?_ (powerValuationUpperBound_le (cexReqs m)
        ⟨⟨10, by omega⟩, ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩, 1,
          by rw [cexReqs_optionAt_eq]; simp [cexOptA]⟩ fun n s t hnz ↦ ?_)
    · have hge := le_powerValuationUpperBound (cexReqs m) ⟨10, by omega⟩
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ 1
        (by rw [cexReqs_optionAt_eq]; simp [cexOptA])
      rw [cexReqs_optionAt_eq] at hge; norm_num [cexOptA] at hge
      exact le_trans (by norm_num [cexBounds]) hge
    · rw [cexReqs_optionAt_eq] at hnz ⊢; dsimp [cexBounds]
      by_cases hn0 : n.1 = 0
      · simp only [hn0, ↓reduceIte, cexOptA] at hnz ⊢
        fin_cases t <;> simp at hnz ⊢ <;> linarith
      · by_cases hn10 : n.1 < 10
        · simp only [hn0, ↓reduceIte, hn10, cexOptA] at hnz ⊢
          fin_cases t <;> simp at hnz ⊢ <;> norm_num <;> simpa using hm_div_30
        · by_cases hn20 : n.1 < 20
          · simp only [hn0, ↓reduceIte, hn10, hn20, cexOptA] at hnz ⊢
            fin_cases t <;> simp at hnz ⊢ <;> norm_num
          · simp only [hn0, ↓reduceIte, hn10, hn20, cexOptC] at hnz ⊢
            fin_cases t <;> simp at hnz ⊢ <;> norm_num <;> simpa using hm_div_30
  exact ⟨hbPos, hpbPos, hpbRatio, hOptProp, hlE, huE, hlC, huC, hlC, huC⟩

private lemma cexReqs_step_accept {m k : ℕ} (hk : k < 25)
    (heq : runCESPrefix cexBattery cexBounds (cexReqs m) k =
      runCESGuardedPrefix cexBattery cexBounds (cexReqs m) k)
    (opt : ScheduleOption 4) (hreq : cexReqs m ⟨k, hk⟩ = ⟨0, [opt]⟩)
    (hfeas : IsStepFeasible cexBattery (runCESPrefix cexBattery cexBounds (cexReqs m) k).yE
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yC opt)
    (hpos : 0 < scheduleUtility (runCESPrefix cexBattery cexBounds (cexReqs m) k).pE
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).pC
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).pD opt) :
    runCESPrefix cexBattery cexBounds (cexReqs m) (k + 1) =
      acceptOptionState cexBattery cexBounds (cexReqs m)
        (runCESPrefix cexBattery cexBounds (cexReqs m) k) ⟨k, hk⟩
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ ∧
    runCESPrefix cexBattery cexBounds (cexReqs m) (k + 1) =
      runCESGuardedPrefix cexBattery cexBounds (cexReqs m) (k + 1) := by
  set st := runCESPrefix cexBattery cexBounds (cexReqs m) k
  have hopt0 : (cexReqs m ⟨k, hk⟩).optionAt
      ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ = opt := by
    rw [StorageRequest.optionAt_def]; simp [hreq]
  have hbest : bestOptionIdx? (cexReqs m ⟨k, hk⟩) st.pE st.pC st.pD =
      some ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ := by
    cases h : bestOptionIdx? (cexReqs m ⟨k, hk⟩) st.pE st.pC st.pD with
    | none =>
      have hle := ((bestUtility_eq_zero_iff (cexReqs m ⟨k, hk⟩) st.pE st.pC st.pD).mp
        ((bestOptionIdx?_eq_none_iff _ _ _ _).mp h))
        ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩
      rw [hopt0] at hle; exact (not_lt_of_ge hle hpos).elim
    | some s => congr 1; exact cexReqs_option_eq m ⟨k, hk⟩ s
  have hbestG : bestFeasibleOptionIdx? cexBattery (cexReqs m ⟨k, hk⟩) st.yE st.yC
      st.pE st.pC st.pD = bestOptionIdx? (cexReqs m ⟨k, hk⟩) st.pE st.pC st.pD := by
    refine bestFeasibleOptionIdx?_eq_bestOptionIdx?_of_feasible _ _ _ _ _ _ _ fun s hs ↦ ?_
    obtain rfl := cexReqs_option_eq m ⟨k, hk⟩ s; rwa [hopt0]
  rw [runCESPrefix_succ_of_lt _ _ _ hk, runCESGuardedPrefix_succ_of_lt _ _ _ hk,
    ← heq, stepCES_def, stepCESGuarded_def, hbestG, hbest]
  exact ⟨rfl, rfl⟩

private lemma cexReqs_step_reject {m k : ℕ} (hk : k < 25)
    (heq : runCESPrefix cexBattery cexBounds (cexReqs m) k =
      runCESGuardedPrefix cexBattery cexBounds (cexReqs m) k)
    (opt : ScheduleOption 4) (hreq : cexReqs m ⟨k, hk⟩ = ⟨0, [opt]⟩)
    (hle : scheduleUtility (runCESPrefix cexBattery cexBounds (cexReqs m) k).pE
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).pC
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).pD opt ≤ 0) :
    runCESPrefix cexBattery cexBounds (cexReqs m) (k + 1) =
      rejectOptionState (runCESPrefix cexBattery cexBounds (cexReqs m) k) ⟨k, hk⟩ ∧
    runCESPrefix cexBattery cexBounds (cexReqs m) (k + 1) =
      runCESGuardedPrefix cexBattery cexBounds (cexReqs m) (k + 1) := by
  set st := runCESPrefix cexBattery cexBounds (cexReqs m) k
  have hopt0 : ∀ s : Fin (cexReqs m ⟨k, hk⟩).options.length,
      (cexReqs m ⟨k, hk⟩).optionAt s = opt := fun s ↦ by
    rw [cexReqs_option_eq m ⟨k, hk⟩ s, StorageRequest.optionAt_def]; simp [hreq]
  have hbest : bestOptionIdx? (cexReqs m ⟨k, hk⟩) st.pE st.pC st.pD = none := by
    rw [bestOptionIdx?_eq_none_iff, bestUtility_eq_zero_iff]
    intro s; rwa [hopt0 s]
  have hbestG : bestFeasibleOptionIdx? cexBattery (cexReqs m ⟨k, hk⟩) st.yE st.yC
      st.pE st.pC st.pD = none := by
    rw [bestFeasibleOptionIdx?_eq_none_iff]; intro s _; rwa [hopt0 s]
  rw [runCESPrefix_succ_of_lt _ _ _ hk, runCESGuardedPrefix_succ_of_lt _ _ _ hk,
    ← heq, stepCES_def, stepCESGuarded_def, hbest, hbestG]
  exact ⟨rfl, rfl⟩

private lemma runCESPrefix_u_frozen {N T : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (reqs : Fin N → StorageRequest T) (n : Fin N) {k j : ℕ} (hnk : n.1 < k) (hkj : k ≤ j) :
    (runCESPrefix b pb reqs j).u n = (runCESPrefix b pb reqs k).u n := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    by_cases hilt : i < N
    · rw [runCESPrefix_succ_of_lt b pb reqs hilt, stepCES_def]
      have hne : n ≠ ⟨i, hilt⟩ := fun h ↦ by
        have hval : n.1 = i := congrArg Fin.val h
        omega
      cases bestOptionIdx? (reqs ⟨i, hilt⟩) (runCESPrefix b pb reqs i).pE
          (runCESPrefix b pb reqs i).pC (runCESPrefix b pb reqs i).pD with
      | none => simp [rejectOptionState_u, Function.update_of_ne hne, ih]
      | some s => simp [acceptOptionState_u, Function.update_of_ne hne, ih]
    · rw [runCESPrefix_succ_of_ge b pb reqs (not_lt.mp hilt), ih]

private lemma cexPrice_facts :
    cexBattery.Pos ∧ cexBounds.PosOrder ∧
      energyPrice cexBattery cexBounds 0 = 30 / 2 ^ 120 ∧
      chargePrice cexBattery cexBounds 0 = 15 / 2 ^ 120 ∧
      dischargePrice cexBattery cexBounds 0 = 15 / 2 ^ 120 ∧
      energyPrice cexBattery cexBounds (9 / 10) ≤ 30 / 2 ^ 66 ∧
      energyPrice cexBattery cexBounds (4 / 10) ≤ 30 / 2 ^ 96 ∧
      energyPrice cexBattery cexBounds 1 ≤ 30 / 2 ^ 60 ∧
      chargePrice cexBattery cexBounds (9 / 10) ≤ 15 / 2048 ∧
      dischargePrice cexBattery cexBounds (-(9 / 10)) ≤ 15 / 2048 ∧
      chargePrice cexBattery cexBounds (1 / 2) ≤ 15 / 2 ^ 59 ∧
      dischargePrice cexBattery cexBounds (-(1 / 2)) ≤ 15 / 2 ^ 59 ∧
      chargePrice cexBattery cexBounds 1 = 30 ∧
      dischargePrice cexBattery cexBounds (-1) = 30 := by
  have hbPos : cexBattery.Pos := (BatteryParams.pos_def cexBattery).mpr
    ⟨by norm_num [cexBattery], by norm_num [cexBattery], by norm_num [cexBattery]⟩
  have hpbPos : cexBounds.PosOrder := (PriceBounds.posOrder_def cexBounds).mpr
    ⟨by norm_num [cexBounds], by norm_num [cexBounds], by norm_num [cexBounds],
     by norm_num [cexBounds], by norm_num [cexBounds], by norm_num [cexBounds]⟩
  refine ⟨hbPos, hpbPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [energyPrice_zero hbPos hpbPos]; norm_num [cexBounds]
  · rw [chargePrice_zero hbPos hpbPos]; norm_num [cexBounds]
  · rw [dischargePrice_zero hbPos hpbPos]; norm_num [cexBounds]
  · rw [energyPrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 30) (e := 120) (m := -120) (n := 54)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [energyPrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 30) (e := 120) (m := -120) (n := 24)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [energyPrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 30) (e := 120) (m := -120) (n := 60)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [chargePrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 109)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [dischargePrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 109)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [chargePrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 61)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · rw [dischargePrice_def]
    exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 61)
      (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
      (by norm_num [cexBattery])).trans (by norm_num)
  · simpa [cexBattery, cexBounds] using chargePrice_pChargeCap hbPos hpbPos
  · simpa [cexBattery, cexBounds] using dischargePrice_neg_pDischargeCap hbPos hpbPos

private lemma cexReqs_phaseA {m : ℕ} (hm2 : 2 ≤ m) (hm250 : m ≤ 250) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      runCESPrefix cexBattery cexBounds (cexReqs m) k =
        runCESGuardedPrefix cexBattery cexBounds (cexReqs m) k ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yE = ![0, (k : ℝ) / 10, 0, 0] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yC =
        ![0, (k : ℝ) / 10, -((k : ℝ) / 10), 0] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).welfare =
        54 / 2 ^ 120 + ((k - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ∧
      (∀ n : Fin 25, n.1 < k →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n ≤ 1 / (m : ℝ)) := by
  set b := cexBattery
  set pb := cexBounds
  set reqs := cexReqs m
  obtain ⟨hbPos, hpbPos, hpE0, hpC0, hpD0, hpE_9, _, _, hpC_9, hpD_m9, _⟩ := cexPrice_facts
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm_le : (m : ℝ) ≤ 250 := by exact_mod_cast hm250
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2_60 : (10000 : ℝ) ≤ 2 ^ 60 := by
    have : (2 : ℝ) ^ 14 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (10000 : ℝ) ≤ 2 ^ 14 by norm_num]
  have hstep1 : runCESPrefix b pb reqs 1 = acceptOptionState b pb reqs (initCESState b pb) 0
      ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩ ∧
      runCESPrefix b pb reqs 1 = runCESGuardedPrefix b pb reqs 1 := by
    refine cexReqs_step_accept (m := m) (k := 0) (by omega) rfl (cexOptA (54 / 2 ^ 120))
      (by simp [cexReqs]) ?_ ?_
    · rw [runCESPrefix_zero, isStepFeasible_def]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;> fin_cases t <;>
        simp [cexOptA, cexBattery] <;> norm_num
    · rw [runCESPrefix_zero, scheduleUtility_def, cexOptA_schedulePrice]
      simp only [initCESState_pE, initCESState_pC, initCESState_pD, cexOptA]
      change 0 < (54 : ℝ) / 2 ^ 120 - 1 / 10 * (energyPrice b pb 0 +
        (chargePrice b pb 0 - dischargePrice b pb 0) -
        (chargePrice b pb 0 - dischargePrice b pb 0))
      rw [hpE0, hpC0, hpD0]; norm_num
  intro k hk1 hk10
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨hstep1.2, ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · ext t; rw [hstep1.1, acceptOptionState_yE, initCESState_yE, cexReqs_optionAt_eq]
      fin_cases t <;> simp [cexOptA]
    · ext t; rw [hstep1.1, acceptOptionState_yC, initCESState_yC, cexReqs_optionAt_eq]
      fin_cases t <;> norm_num [cexOptA]
    · rw [hstep1.1, acceptOptionState_welfare, initCESState_welfare, cexReqs_optionAt_eq]
      simp [cexOptA]
    · obtain rfl : n = 0 := Fin.ext (Nat.lt_one_iff.mp hn)
      rw [hstep1.1, acceptOptionState_u, Function.update_self, cexReqs_optionAt_eq,
        scheduleUtility_def]
      simp only [Fin.val_zero, ↓reduceIte]
      rw [cexOptA_schedulePrice, initCESState_pE, initCESState_pC, initCESState_pD]
      simp only [cexOptA]
      change (54 : ℝ) / 2 ^ 120 - 1 / 10 * (energyPrice b pb 0 +
        (chargePrice b pb 0 - dischargePrice b pb 0) -
        (chargePrice b pb 0 - dischargePrice b pb 0)) ≤ 1 / (m : ℝ)
      rw [hpE0, hpC0, hpD0]
      calc (54 : ℝ) / 2 ^ 120 - 1 / 10 * (30 / 2 ^ 120 + (15 / 2 ^ 120 - 15 / 2 ^ 120) -
          (15 / 2 ^ 120 - 15 / 2 ^ 120))
          = 51 / 2 ^ 120 := by ring
        _ ≤ 1 / 250 := by linarith
        _ ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hm_le
  | succ i hi1 ih =>
    obtain ⟨heqi, hyE, hyC, hw, hu⟩ := ih (by omega)
    have hlt10 : i < 10 := by omega
    have hne0 : i ≠ 0 := by omega
    have hreq_i : reqs ⟨i, by omega⟩ = ⟨0, [cexOptA (1 / (m : ℝ))]⟩ := by
      simp [reqs, cexReqs, hne0, hlt10]
    set st := runCESPrefix b pb reqs i
    have hcons := isStateConsistent_runCESPrefix b pb reqs i
    have hi_le9 : (i : ℝ) ≤ 9 := by exact_mod_cast (by omega : i ≤ 9)
    have hi_nonneg : (0 : ℝ) ≤ i := by positivity
    have hyE1_le : st.yE 1 ≤ 9 / 10 := by rw [hyE]; simp; linarith
    have hyC1_le : st.yC 1 ≤ 9 / 10 := by rw [hyC]; simp; linarith
    have hyC2_ge : -(9 / 10) ≤ st.yC 2 := by rw [hyC]; simp; linarith
    have hyC1_ge0 : 0 ≤ st.yC 1 := by rw [hyC]; simp; linarith
    have hyC2_le0 : st.yC 2 ≤ 0 := by rw [hyC]; simp; linarith
    have hpE_i : st.pE 1 ≤ 30 / 2 ^ 66 :=
      (hcons.2.2.2.1 1).le.trans ((energyPrice_mono hbPos hpbPos hyE1_le).trans hpE_9)
    have hpC1_i : st.pC 1 ≤ 15 / 2048 :=
      (hcons.2.2.2.2.1 1).le.trans ((chargePrice_mono hbPos hpbPos hyC1_le).trans hpC_9)
    have hpD2_i : st.pD 2 ≤ 15 / 2048 :=
      (hcons.2.2.2.2.2.1 2).le.trans ((dischargePrice_antitone hbPos hpbPos hyC2_ge).trans hpD_m9)
    have hpD1_pos : 0 < st.pD 1 := by rw [hcons.2.2.2.2.2.1 1]; exact dischargePrice_pos b hpbPos _
    have hpC2_pos : 0 < st.pC 2 := by rw [hcons.2.2.2.2.1 2]; exact chargePrice_pos b hpbPos _
    have hsp_le : schedulePrice st.pE st.pC st.pD (cexOptA (1 / (m : ℝ))) < 1 / (m : ℝ) := by
      rw [cexOptA_schedulePrice]
      have h1 : (1 / 10 : ℝ) * (st.pE 1 + (st.pC 1 - st.pD 1) - (st.pC 2 - st.pD 2)) <
          (1 / 10) * (30 / 2 ^ 66 + 15 / 2048 + 15 / 2048) := by
        linarith only [hpE_i, hpC1_i, hpD2_i, hpD1_pos, hpC2_pos, h2_60]
      have h2 : (1 / 10 : ℝ) * (30 / 2 ^ 66 + 15 / 2048 + 15 / 2048) ≤ 1 / 250 := by
        have : (2 : ℝ) ^ 11 ≤ 2 ^ 66 := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (2048 : ℝ) ≤ 2 ^ 11 := by norm_num
        linarith
      have h3 : (1 / 250 : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hm_le
      linarith only [h1, h2, h3]
    have hsp_nonneg : 0 ≤ schedulePrice st.pE st.pC st.pD (cexOptA (1 / (m : ℝ))) := by
      rw [cexOptA_schedulePrice]
      have h1 : 0 ≤ st.pC 1 - st.pD 1 := by
        rw [hcons.2.2.2.2.1 1, hcons.2.2.2.2.2.1 1]
        exact chargePrice_sub_dischargePrice_nonneg_of_nonneg hbPos hpbPos
          (by norm_num [pb, cexBounds]) hyC1_ge0
      have h2 : st.pC 2 - st.pD 2 ≤ 0 := by
        rw [hcons.2.2.2.2.1 2, hcons.2.2.2.2.2.1 2]
        exact chargePrice_sub_dischargePrice_nonpos_of_nonpos hbPos hpbPos
          (by norm_num [pb, cexBounds]) hyC2_le0
      have h3 : 0 < st.pE 1 := by rw [hcons.2.2.2.1 1]; exact energyPrice_pos b hpbPos _
      linarith only [h1, h2, h3]
    have hfeas_i : IsStepFeasible b st.yE st.yC (cexOptA (1 / (m : ℝ))) := by
      rw [isStepFeasible_def]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;> fin_cases t <;>
        simp [hyE, hyC, cexOptA, b, cexBattery] <;> linarith
    obtain ⟨hacc, heq_succ⟩ := cexReqs_step_accept (m := m) (k := i) (by omega) heqi
      (cexOptA (1 / (m : ℝ))) hreq_i hfeas_i (by rw [scheduleUtility_def]; exact sub_pos.mpr hsp_le)
    refine ⟨heq_succ, ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · ext t; rw [hacc, acceptOptionState_yE, hyE, cexReqs_optionAt_eq]
      fin_cases t <;> simp [hne0, hlt10, cexOptA]; ring
    · ext t; rw [hacc, acceptOptionState_yC, hyC, cexReqs_optionAt_eq]
      fin_cases t <;> simp [hne0, hlt10, cexOptA] <;> [push_cast; push_cast] <;> ring
    · rw [hacc, acceptOptionState_welfare, hw, cexReqs_optionAt_eq]
      simp only [hne0, ↓reduceIte, hlt10, cexOptA, show i + 1 - 1 = (i - 1) + 1 by omega]
      push_cast; ring
    · by_cases hni : n.1 = i
      · have hn_eq : n = ⟨i, by omega⟩ := Fin.ext hni
        rw [hn_eq, hacc, acceptOptionState_u, Function.update_self, cexReqs_optionAt_eq]
        simp only [hne0, ↓reduceIte, hlt10, scheduleUtility_def, cexOptA]
        change 1 / (m : ℝ) - schedulePrice st.pE st.pC st.pD (cexOptA (1 / (m : ℝ))) ≤ _
        linarith only [hsp_nonneg]
      · have hni_lt : n.1 < i := by omega
        rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) hni_lt (by omega)]
        exact hu n hni_lt

private lemma cexReqs_phaseB {m : ℕ} (hm2 : 2 ≤ m) (hm250 : m ≤ 250) :
    ∀ k : ℕ, 10 ≤ k → k ≤ 20 →
      runCESPrefix cexBattery cexBounds (cexReqs m) k =
        runCESGuardedPrefix cexBattery cexBounds (cexReqs m) k ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yE = ![0, 1, 0, 0] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yC = ![0, 1, -1, 0] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).welfare =
        (runCESPrefix cexBattery cexBounds (cexReqs m) 10).welfare ∧
      (∀ n : Fin 25, n.1 < 10 →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n ≤ 1 / (m : ℝ)) ∧
      (∀ n : Fin 25, 10 ≤ n.1 → n.1 < k →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n = 0) := by
  set b := cexBattery
  set pb := cexBounds
  set reqs := cexReqs m
  obtain ⟨hbPos, hpbPos, _, hpC0, hpD0, _, _, _, _, _, _, _, hpC1, hpDm1⟩ := cexPrice_facts
  have h2_60 : (10000 : ℝ) ≤ 2 ^ 60 := by
    have : (2 : ℝ) ^ 14 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (10000 : ℝ) ≤ 2 ^ 14 by norm_num]
  have hpC_nonpos : ∀ y ≤ 0, chargePrice b pb y ≤ 15 / 2 ^ 120 := fun y hy ↦
    (chargePrice_mono hbPos hpbPos hy).trans hpC0.le
  have hpD_nonneg : ∀ y, 0 ≤ y → dischargePrice b pb y ≤ 15 / 2 ^ 120 := fun y hy ↦
    (dischargePrice_antitone hbPos hpbPos hy).trans hpD0.le
  have h10 := cexReqs_phaseA hm2 hm250 10 (by omega) le_rfl
  intro k hk10 hk20
  induction k, hk10 using Nat.le_induction with
  | base =>
    refine ⟨h10.1, ?_, ?_, rfl, h10.2.2.2.2, fun n h1 h2 ↦ (Nat.not_lt_of_ge h1 h2).elim⟩
    · rw [h10.2.1]; norm_num
    · rw [h10.2.2.1]; norm_num
  | succ i hi10 ih =>
    obtain ⟨heqi, hyE, hyC, hw, huA, huB⟩ := ih (by omega)
    have hlt20 : i < 20 := by omega
    have hge10 : ¬ (i < 10) := by omega
    have hne0 : i ≠ 0 := by omega
    have hreq_i : reqs ⟨i, by omega⟩ = ⟨0, [cexOptA 3]⟩ := by
      simp [reqs, cexReqs, hne0, hge10, hlt20]
    set st := runCESPrefix b pb reqs i
    have hcons := isStateConsistent_runCESPrefix b pb reqs i
    have hpE1_pos : 0 < st.pE 1 := by rw [hcons.2.2.2.1 1]; exact energyPrice_pos b hpbPos _
    have hpC1_val : st.pC 1 = 30 := by rw [hcons.2.2.2.2.1 1, hyC]; simpa using hpC1
    have hpD2_val : st.pD 2 = 30 := by rw [hcons.2.2.2.2.2.1 2, hyC]; simpa using hpDm1
    have hpD1_le : st.pD 1 ≤ 15 / 2 ^ 120 := by
      rw [hcons.2.2.2.2.2.1 1, hyC]; exact hpD_nonneg _ (by simp)
    have hpC2_le : st.pC 2 ≤ 15 / 2 ^ 120 := by
      rw [hcons.2.2.2.2.1 2, hyC]; exact hpC_nonpos _ (by simp)
    have hutil_le : scheduleUtility st.pE st.pC st.pD (cexOptA 3) ≤ 0 := by
      rw [scheduleUtility_def, cexOptA_schedulePrice]
      change 3 - (1 / 10) * (st.pE 1 + (st.pC 1 - st.pD 1) - (st.pC 2 - st.pD 2)) ≤ 0
      have : (15 : ℝ) / 2 ^ 120 ≤ 1 := by linarith
      linarith only [hpE1_pos, hpC1_val, hpD2_val, hpD1_le, hpC2_le, this]
    obtain ⟨hrej, heq_succ⟩ := cexReqs_step_reject (m := m) (k := i) (by omega) heqi
      (cexOptA 3) hreq_i hutil_le
    refine ⟨heq_succ, by rw [hrej, rejectOptionState_yE]; exact hyE,
      by rw [hrej, rejectOptionState_yC]; exact hyC,
      by rw [hrej, rejectOptionState_welfare]; exact hw, fun n hn ↦ ?_, fun n hn1 hn2 ↦ ?_⟩
    · rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) (by omega) (by omega)]
      exact huA n hn
    · by_cases hni : n.1 = i
      · have hn_eq : n = ⟨i, by omega⟩ := Fin.ext hni
        rw [hn_eq, hrej, rejectOptionState_u, Function.update_self]
      · rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) (by omega) (by omega)]
        exact huB n hn1 (by omega)

private lemma cexReqs_phaseC {m : ℕ} (hm2 : 2 ≤ m) (hm250 : m ≤ 250) :
    ∀ k : ℕ, 20 ≤ k → k ≤ 25 →
      runCESPrefix cexBattery cexBounds (cexReqs m) k =
        runCESGuardedPrefix cexBattery cexBounds (cexReqs m) k ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yE =
        ![((k - 20 : ℕ) : ℝ) / 10, 1, ((k - 20 : ℕ) : ℝ) / 10, 0] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).yC =
        ![((k - 20 : ℕ) : ℝ) / 10, 1 - ((k - 20 : ℕ) : ℝ) / 10,
          -(1 - ((k - 20 : ℕ) : ℝ) / 10), -(((k - 20 : ℕ) : ℝ) / 10)] ∧
      (runCESPrefix cexBattery cexBounds (cexReqs m) k).welfare =
        54 / 2 ^ 120 + (9 + ((k - 20 : ℕ) : ℝ)) * (1 / (m : ℝ)) ∧
      (∀ n : Fin 25, n.1 < 10 →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n ≤ 1 / (m : ℝ)) ∧
      (∀ n : Fin 25, 10 ≤ n.1 → n.1 < 20 →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n = 0) ∧
      (∀ n : Fin 25, 20 ≤ n.1 → n.1 < k →
        (runCESPrefix cexBattery cexBounds (cexReqs m) k).u n ≤
          if n.1 = 20 then 1 / (m : ℝ) + 7 else 1 / (m : ℝ) + 1) := by
  set b := cexBattery
  set pb := cexBounds
  set reqs := cexReqs m
  obtain ⟨hbPos, hpbPos, _, hpC0, hpD0, _, hpE_4, _, hpC_9, hpD_m9, _, _, hpC1, hpDm1⟩ :=
    cexPrice_facts
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm_le : (m : ℝ) ≤ 250 := by exact_mod_cast hm250
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2_60 : (10000 : ℝ) ≤ 2 ^ 60 := by
    have : (2 : ℝ) ^ 14 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (10000 : ℝ) ≤ 2 ^ 14 by norm_num]
  have hpC_nonpos : ∀ y ≤ 0, chargePrice b pb y ≤ 15 / 2 ^ 120 := fun y hy ↦
    (chargePrice_mono hbPos hpbPos hy).trans hpC0.le
  have hpD_nonneg : ∀ y, 0 ≤ y → dischargePrice b pb y ≤ 15 / 2 ^ 120 := fun y hy ↦
    (dischargePrice_antitone hbPos hpbPos hy).trans hpD0.le
  have h10 := cexReqs_phaseA hm2 hm250 10 (by omega) le_rfl
  have h20 := cexReqs_phaseB hm2 hm250 20 (by omega) le_rfl
  intro k hk20 hk25
  induction k, hk20 using Nat.le_induction with
  | base =>
    refine ⟨h20.1, ?_, ?_, ?_, h20.2.2.2.2.1, h20.2.2.2.2.2,
      fun n h1 h2 ↦ (Nat.not_lt_of_ge h1 h2).elim⟩
    · rw [h20.2.1]; norm_num
    · rw [h20.2.2.1]; norm_num
    · rw [h20.2.2.2.1, h10.2.2.2.1]; norm_num
  | succ i hi20 ih =>
    obtain ⟨heqi, hyE, hyC, hw, huA, huB, huC⟩ := ih (by omega)
    have hne0 : i ≠ 0 := by omega
    have hge10 : ¬ (i < 10) := by omega
    have hge20 : ¬ (i < 20) := by omega
    have hreq_i : reqs ⟨i, by omega⟩ = ⟨0, [cexOptC (1 / (m : ℝ))]⟩ := by
      simp [reqs, cexReqs, hne0, hge10, hge20]
    set st := runCESPrefix b pb reqs i
    have hcons := isStateConsistent_runCESPrefix b pb reqs i
    have hi_le4 : ((i - 20 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : i - 20 ≤ 4)
    have hi_nonneg : (0 : ℝ) ≤ ((i - 20 : ℕ) : ℝ) := by positivity
    have hyE0_le : st.yE 0 ≤ 4 / 10 := by rw [hyE]; simp; linarith
    have hyE2_le : st.yE 2 ≤ 4 / 10 := by rw [hyE]; simp; linarith
    have hpE0_le : st.pE 0 ≤ 30 / 2 ^ 96 :=
      (hcons.2.2.2.1 0).le.trans ((energyPrice_mono hbPos hpbPos hyE0_le).trans hpE_4)
    have hpE2_le : st.pE 2 ≤ 30 / 2 ^ 96 :=
      (hcons.2.2.2.1 2).le.trans ((energyPrice_mono hbPos hpbPos hyE2_le).trans hpE_4)
    have hp_pair1 : st.pC 0 - st.pD 0 ≤ st.pC 1 - st.pD 1 := by
      rw [hcons.2.2.2.2.1 0, hcons.2.2.2.2.2.1 0, hcons.2.2.2.2.1 1, hcons.2.2.2.2.2.1 1, hyC]
      exact chargePrice_sub_dischargePrice_mono hbPos hpbPos (by simp; linarith)
    have hp_pair2 : st.pC 2 - st.pD 2 ≤ st.pC 3 - st.pD 3 := by
      rw [hcons.2.2.2.2.1 2, hcons.2.2.2.2.2.1 2, hcons.2.2.2.2.1 3, hcons.2.2.2.2.2.1 3, hyC]
      exact chargePrice_sub_dischargePrice_mono hbPos hpbPos (by simp; linarith)
    have hsp_lt : schedulePrice st.pE st.pC st.pD (cexOptC (1 / (m : ℝ))) < 1 / (m : ℝ) := by
      rw [cexOptC_schedulePrice]
      have h1 : (1 / 10 : ℝ) * (st.pE 0 + st.pE 2 + (st.pC 0 - st.pD 0) -
          (st.pC 1 - st.pD 1) + (st.pC 2 - st.pD 2) - (st.pC 3 - st.pD 3)) ≤
          (1 / 10) * (30 / 2 ^ 96 + 30 / 2 ^ 96) := by
        linarith only [hpE0_le, hpE2_le, hp_pair1, hp_pair2]
      have h2 : (1 / 10 : ℝ) * (30 / 2 ^ 96 + 30 / 2 ^ 96) < 1 / 250 := by
        have : (2 : ℝ) ^ 60 ≤ 2 ^ 96 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [this, h2_60]
      have h3 : (1 / 250 : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hm_le
      linarith only [h1, h2, h3]
    have hfeas_i : IsStepFeasible b st.yE st.yC (cexOptC (1 / (m : ℝ))) := by
      rw [isStepFeasible_def]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;> fin_cases t <;>
        simp [hyE, hyC, cexOptC, b, cexBattery] <;> linarith
    obtain ⟨hacc, heq_succ⟩ := cexReqs_step_accept (m := m) (k := i) (by omega) heqi
      (cexOptC (1 / (m : ℝ))) hreq_i hfeas_i (by rw [scheduleUtility_def]; exact sub_pos.mpr hsp_lt)
    refine ⟨heq_succ, ?_, ?_, ?_, fun n hn ↦ ?_, fun n hn1 hn2 ↦ ?_, fun n hn1 hn2 ↦ ?_⟩
    · ext t; rw [hacc, acceptOptionState_yE, hyE, cexReqs_optionAt_eq]
      fin_cases t <;>
        simp [hne0, hge10, hge20, cexOptC, show i + 1 - 20 = (i - 20) + 1 by omega] <;>
        [push_cast; push_cast] <;> ring
    · ext t; rw [hacc, acceptOptionState_yC, hyC, cexReqs_optionAt_eq]
      fin_cases t <;>
        simp [hne0, hge10, hge20, cexOptC, show i + 1 - 20 = (i - 20) + 1 by omega] <;>
        [push_cast; push_cast; push_cast; push_cast] <;> ring
    · rw [hacc, acceptOptionState_welfare, hw, cexReqs_optionAt_eq]
      simp only [hne0, ↓reduceIte, hge10, hge20, cexOptC, show i + 1 - 20 = (i - 20) + 1 by omega]
      push_cast; ring
    · rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) (by omega) (by omega)]
      exact huA n hn
    · rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) (by omega) (by omega)]
      exact huB n hn1 hn2
    · by_cases hni : n.1 = i
      · have hn_eq : n = ⟨i, by omega⟩ := Fin.ext hni
        rw [hn_eq, hacc, acceptOptionState_u, Function.update_self, cexReqs_optionAt_eq,
          scheduleUtility_def]
        simp only [hne0, ↓reduceIte, hge10, hge20]
        rw [cexOptC_schedulePrice]; simp only [cexOptC]
        change 1 / (m : ℝ) - (1 / 10) * (st.pE 0 + st.pE 2 + (st.pC 0 - st.pD 0) -
          (st.pC 1 - st.pD 1) + (st.pC 2 - st.pD 2) - (st.pC 3 - st.pD 3)) ≤ _
        have hpE0_pos : 0 < st.pE 0 := by rw [hcons.2.2.2.1 0]; exact energyPrice_pos b hpbPos _
        have hpE2_pos : 0 < st.pE 2 := by rw [hcons.2.2.2.1 2]; exact energyPrice_pos b hpbPos _
        have hpC0_pos : 0 < st.pC 0 := by rw [hcons.2.2.2.2.1 0]; exact chargePrice_pos b hpbPos _
        have hpD1_pos : 0 < st.pD 1 := by
          rw [hcons.2.2.2.2.2.1 1]; exact dischargePrice_pos b hpbPos _
        have hpC2_pos : 0 < st.pC 2 := by rw [hcons.2.2.2.2.1 2]; exact chargePrice_pos b hpbPos _
        have hpD3_pos : 0 < st.pD 3 := by
          rw [hcons.2.2.2.2.2.1 3]; exact dischargePrice_pos b hpbPos _
        have hpD0_le : st.pD 0 ≤ 15 / 2 ^ 120 := by
          rw [hcons.2.2.2.2.2.1 0, hyC]; exact hpD_nonneg _ (by simp; linarith)
        have hpC3_le : st.pC 3 ≤ 15 / 2 ^ 120 := by
          rw [hcons.2.2.2.2.1 3, hyC]; exact hpC_nonpos _ (by simp; linarith)
        have h15_120 : (15 : ℝ) / 2 ^ 120 ≤ 1 := by linarith only [h2_60]
        split_ifs with hi20
        · have hpC1_le30 : st.pC 1 ≤ 30 := by
            rw [hcons.2.2.2.2.1 1, hyC, hi20]; norm_num; exact hpC1.le
          have hpD2_le30 : st.pD 2 ≤ 30 := by
            rw [hcons.2.2.2.2.2.1 2, hyC, hi20]; norm_num; simpa using hpDm1.le
          linarith only [hpE0_pos, hpE2_pos, hpC0_pos, hpD1_pos, hpC2_pos, hpD3_pos,
            hpD0_le, hpC3_le, hpC1_le30, hpD2_le30, h15_120]
        · have hge21 : 1 ≤ ((i - 20 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 20)
          have hpC1_le : st.pC 1 ≤ 15 / 2048 := by
            rw [hcons.2.2.2.2.1 1, hyC]
            exact (chargePrice_mono hbPos hpbPos (by simp; linarith)).trans hpC_9
          have hpD2_le : st.pD 2 ≤ 15 / 2048 := by
            rw [hcons.2.2.2.2.2.1 2, hyC]
            exact (dischargePrice_antitone hbPos hpbPos (by simp; linarith)).trans hpD_m9
          linarith only [hpE0_pos, hpE2_pos, hpC0_pos, hpD1_pos, hpC2_pos, hpD3_pos,
            hpD0_le, hpC3_le, hpC1_le, hpD2_le, h15_120]
      · rw [runCESPrefix_u_frozen b pb reqs n (k := i) (j := i + 1) (by omega) (by omega)]
        exact huC n hn1 (by omega)

private lemma cexReqs_offlineOpt_ge (m : ℕ) : 30 ≤ offlineOpt cexBattery (cexReqs m) := by
  set b := cexBattery
  set reqs := cexReqs m
  let xOff : ∀ n : Fin 25, Fin (reqs n).options.length → ℝ :=
    fun n _ ↦ if 10 ≤ n.1 ∧ n.1 < 20 then 1 else 0
  have hcard : (Finset.univ.filter (fun n : Fin 25 ↦ 10 ≤ n.1 ∧ n.1 < 20)).card = 10 := by
    decide
  have hsumE : ∀ t : Fin 4, totalEnergy reqs xOff t = if t.1 = 1 then 1 else 0 := fun t ↦ by
    rw [totalEnergy_def]
    have hs : ∀ n : Fin 25, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).capProfile t * xOff n s =
        if 10 ≤ n.1 ∧ n.1 < 20 then (if t.1 = 1 then 1 / 10 else 0) else 0 := fun n ↦ by
      rw [cexReqs_sum_options, cexReqs_optionAt_eq]
      by_cases h1020 : 10 ≤ n.1 ∧ n.1 < 20
      · simp only [h1020, ↓reduceIte, show n.1 ≠ 0 by omega, show ¬ n.1 < 10 by omega, xOff]
        fin_cases t <;> simp [cexOptA]
      · simp [h1020, xOff]
    rw [Finset.sum_congr rfl fun n _ ↦ hs n]
    fin_cases t <;> simp [← Finset.sum_filter, hcard]
  have hsumC : ∀ t : Fin 4, totalCharge reqs xOff t =
      if t.1 = 1 then 1 else if t.1 = 2 then -1 else 0 := fun t ↦ by
    rw [totalCharge_def]
    have hs : ∀ n : Fin 25, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).chargeProfile t * xOff n s =
        if 10 ≤ n.1 ∧ n.1 < 20 then
          (if t.1 = 1 then 1 / 10 else if t.1 = 2 then -1 / 10 else 0) else 0 := fun n ↦ by
      rw [cexReqs_sum_options, cexReqs_optionAt_eq]
      by_cases h1020 : 10 ≤ n.1 ∧ n.1 < 20
      · simp only [h1020, ↓reduceIte, show n.1 ≠ 0 by omega, show ¬ n.1 < 10 by omega, xOff]
        fin_cases t <;> simp [cexOptA]
      · simp [h1020, xOff]
    rw [Finset.sum_congr rfl fun n _ ↦ hs n]
    fin_cases t <;> simp [← Finset.sum_filter, hcard]; norm_num
  have hxFeas : IsIntegerPrimalFeasible b reqs xOff := by
    rw [isIntegerPrimalFeasible_iff]
    refine ⟨fun n s ↦ by dsimp [xOff]; split_ifs <;> simp, fun n ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [cexReqs_sum_options]; dsimp [xOff]; split_ifs <;> norm_num
    · rw [hsumE t]; fin_cases t <;> norm_num [b, cexBattery]
    · rw [hsumC t]; fin_cases t <;> norm_num [b, cexBattery]
    · rw [hsumC t]; fin_cases t <;> norm_num [b, cexBattery]
  have hw : primalWelfare reqs xOff = 30 := by
    rw [primalWelfare_def]
    have hs : ∀ n : Fin 25, ∑ s : Fin (reqs n).options.length,
        ((reqs n).optionAt s).valuation * xOff n s =
        if 10 ≤ n.1 ∧ n.1 < 20 then 3 else 0 := fun n ↦ by
      rw [cexReqs_sum_options, cexReqs_optionAt_eq]
      by_cases h1020 : 10 ≤ n.1 ∧ n.1 < 20
      · simp [h1020, show n.1 ≠ 0 by omega, show ¬ n.1 < 10 by omega, cexOptA, xOff]
      · simp [h1020, xOff]
    rw [Finset.sum_congr rfl fun n _ ↦ hs n, ← Finset.sum_filter]
    simp [hcard]; norm_num
  rw [← hw]; exact primalWelfare_le_offlineOpt hxFeas

private lemma cexReqs_run_spec {m : ℕ} (hm2 : 2 ≤ m) (hm250 : m ≤ 250) :
    let st := runCES cexBattery cexBounds (cexReqs m)
    st = runCESGuarded cexBattery cexBounds (cexReqs m) ∧
      st.yE = ![1 / 2, 1, 1 / 2, 0] ∧
      st.yC = ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)] ∧
      st.welfare = 54 / 2 ^ 120 + 14 / (m : ℝ) ∧
      (∀ n : Fin 25, n.1 < 10 → st.u n ≤ 1 / (m : ℝ)) ∧
      (∀ n : Fin 25, 10 ≤ n.1 → n.1 < 20 → st.u n = 0) ∧
      st.u 20 ≤ 1 / (m : ℝ) + 7 ∧
      (∀ n : Fin 25, 21 ≤ n.1 → st.u n ≤ 1 / (m : ℝ) + 1) ∧
      30 ≤ offlineOpt cexBattery (cexReqs m) ∧
      dualObj cexBattery (dualVarsOfState (initCESState cexBattery cexBounds :
        OnlineCESState 25 4)) ≤ (1 / 2) * offlineOpt cexBattery (cexReqs m) ∧
      ¬ IsDualFeasible (cexReqs m) (dualVarsOfState st) := by
  dsimp only
  set b := cexBattery
  set pb := cexBounds
  set reqs := cexReqs m
  obtain ⟨hbPos, hpbPos, hpE0, hpC0, hpD0, _, _, hpE_1, _, _, hpC_half, hpD_mhalf, _, _⟩ :=
    cexPrice_facts
  have h25 := cexReqs_phaseC hm2 hm250 25 (by omega) le_rfl
  have hoff_ge : 30 ≤ offlineOpt b reqs := cexReqs_offlineOpt_ge m
  have h2_60 : (10000 : ℝ) ≤ 2 ^ 60 := by
    have : (2 : ℝ) ^ 14 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (10000 : ℝ) ≤ 2 ^ 14 by norm_num]
  have hD0_le : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 25 4)) ≤
      (1 / 2) * offlineOpt b reqs := by
    have hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 25 4)) =
        360 / 2 ^ 120 := by
      rw [dualObj_def, Fin.sum_univ_four]
      simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
        initCESState_u, initCESState_pE, initCESState_pC, initCESState_pD]
      dsimp only [b, pb]; rw [hpE0, hpC0, hpD0]; norm_num [cexBattery]
    rw [hD0]; linarith
  have hnotDual : ¬ IsDualFeasible reqs (dualVarsOfState (runCES b pb reqs)) := by
    intro hdual
    have hcons := isStateConsistent_runCES b pb reqs
    have h10_util := hdual.2.2.2.2 10 ⟨0, by rw [cexReqs_options_len]; exact zero_lt_one⟩
    rw [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
      runCES_def, h25.2.2.2.2.2.1 10 (by decide) (by decide), cexReqs_optionAt_eq,
      scheduleUtility_def, ← runCES_def] at h10_util
    simp only [show (10 : Fin 25).1 ≠ 0 by decide, ↓reduceIte,
      show ¬ ((10 : Fin 25).1 < 10) by decide, show (10 : Fin 25).1 < 20 by decide] at h10_util
    rw [cexOptA_schedulePrice] at h10_util; simp only [cexOptA] at h10_util
    have h_yE1 : (runCES b pb reqs).yE 1 = 1 := by
      rw [runCES_def, h25.2.1]; norm_num
    have h_yC1 : (runCES b pb reqs).yC 1 = 1 / 2 := by
      rw [runCES_def, h25.2.2.1]; norm_num
    have h_yC2 : (runCES b pb reqs).yC 2 = -(1 / 2) := by
      rw [runCES_def, h25.2.2.1]; norm_num
    have hpE1_le : (runCES b pb reqs).pE 1 ≤ 30 / 2 ^ 60 := by
      rw [hcons.2.2.2.1 1, h_yE1]; exact hpE_1
    have hpC1_le : (runCES b pb reqs).pC 1 - (runCES b pb reqs).pD 1 ≤ 15 / 2 ^ 59 := by
      rw [hcons.2.2.2.2.1 1, hcons.2.2.2.2.2.1 1, h_yC1]
      linarith only [dischargePrice_pos b hpbPos (1 / 2 : ℝ), hpC_half]
    have hpD2_le : -((runCES b pb reqs).pC 2 - (runCES b pb reqs).pD 2) ≤ 15 / 2 ^ 59 := by
      rw [hcons.2.2.2.2.1 2, hcons.2.2.2.2.2.1 2, h_yC2]
      linarith only [chargePrice_pos b hpbPos (-(1 / 2) : ℝ), hpD_mhalf]
    have h2_59 : (1000 : ℝ) ≤ 2 ^ 59 := by
      have : (2 : ℝ) ^ 10 ≤ 2 ^ 59 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1000 : ℝ) ≤ 2 ^ 10 by norm_num]
    linarith only [h10_util, hpE1_le, hpC1_le, hpD2_le, h2_59, h2_60]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hoff_ge, hD0_le, hnotDual⟩
  · rw [runCES_def, runCESGuarded_def, h25.1]
  · rw [runCES_def, h25.2.1]; norm_num
  · rw [runCES_def, h25.2.2.1]; norm_num
  · rw [runCES_def, h25.2.2.2.1]; push_cast; ring
  · intro n hn; rw [runCES_def]; exact h25.2.2.2.2.1 n hn
  · intro n h1 h2; rw [runCES_def]; exact h25.2.2.2.2.2.1 n h1 h2
  · rw [runCES_def]; exact h25.2.2.2.2.2.2 20 (by decide) (by decide)
  · intro n hn; rw [runCES_def]
    have hne20 : n.1 ≠ 20 := by omega
    have hle := h25.2.2.2.2.2.2 n (by omega) n.2
    simp only [hne20, ↓reduceIte] at hle; exact hle

/-- Cancellation counterexample to dual feasibility and weak duality: on `cexReqs 4` (`N = 25`,
`T = 4`), every standing assumption holds, `runCES = runCESGuarded` (primal-feasible without
overshoots), and `D^0 ≤ (1 / 2) * offlineOpt`, yet concurrent cancellations violate `IsDualFeasible`
and make `dualObj < offlineOpt`. -/
theorem erratum1_dual_counterexample :
    let b := cexBattery
    let pb := cexBounds
    let reqs := cexReqs 4
    let st := runCES b pb reqs
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 25) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 20) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 10) * b.pChargeCap)) ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      st = runCESGuarded b pb reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs st) ∧
      dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 25 4)) ≤
        (1 / 2) * offlineOpt b reqs ∧
      ¬ IsDualFeasible reqs (dualVarsOfState st) ∧
      dualObj b (dualVarsOfState st) < offlineOpt b reqs := by
  dsimp only
  obtain ⟨hbPos, hpbPos, hpbRatio, hOptProp, hlE, huE, hlC, huC, hlD, huD⟩ :=
    cexReqs_opt_props (m := 4) (by omega) (by omega)
  obtain ⟨heqG, hyE, hyC, _, huA, huB, hu20, huTail, hoff_ge, hD0_le, hnotDual⟩ :=
    cexReqs_run_spec (m := 4) (by omega) (by omega)
  set st := runCES cexBattery cexBounds (cexReqs 4)
  have hIntFeas : IsIntegerPrimalFeasible cexBattery (cexReqs 4)
      (assignmentOfState (cexReqs 4) st) := by
    rw [heqG]; exact isIntegerPrimalFeasible_runCESGuarded hbPos.toNonneg cexBounds (cexReqs 4)
  have hcons := isStateConsistent_runCES cexBattery cexBounds (cexReqs 4)
  have hsum_u : ∑ n : Fin 25, st.u n ≤ 59 / 4 := by
    have hpt : ∀ n : Fin 25, st.u n ≤
        (if n.1 < 10 then (1 / 4 : ℝ) else 0) + (if n.1 = 20 then 29 / 4 else 0) +
          (if 21 ≤ n.1 then 5 / 4 else 0) := fun n ↦ by
      by_cases hn10 : n.1 < 10
      · have h20 : n.1 ≠ 20 := by omega
        have h21 : ¬ (21 ≤ n.1) := by omega
        simp only [hn10, h20, h21, ↓reduceIte, add_zero]
        exact (huA n hn10).trans_eq (by norm_num)
      · by_cases hn20 : n.1 < 20
        · have h20 : n.1 ≠ 20 := by omega
          have h21 : ¬ (21 ≤ n.1) := by omega
          simp [hn10, h20, h21, huB n (by omega) hn20]
        · by_cases hn20' : n.1 = 20
          · have hn_eq : n = 20 := Fin.ext hn20'
            have hu20' : st.u 20 ≤ 29 / 4 := by norm_num at hu20; exact hu20
            rw [hn_eq]; dsimp; norm_num; exact hu20'
          · have hn21 : 21 ≤ n.1 := by omega
            simp only [hn10, hn20', hn21, ↓reduceIte, zero_add]
            exact (huTail n hn21).trans_eq (by norm_num)
    have c1 : (Finset.univ.filter (fun n : Fin 25 ↦ n.1 < 10)).card = 10 := by decide
    have c2 : (Finset.univ.filter (fun n : Fin 25 ↦ n.1 = 20)).card = 1 := by decide
    have c3 : (Finset.univ.filter (fun n : Fin 25 ↦ 21 ≤ n.1)).card = 4 := by decide
    have hsum_bd : ∑ n : Fin 25,
        ((if n.1 < 10 then (1 / 4 : ℝ) else 0) + (if n.1 = 20 then 29 / 4 else 0) +
          (if 21 ≤ n.1 then 5 / 4 else 0)) = 59 / 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, ← Finset.sum_filter]
      simp [c1, c2, c3]; norm_num
    exact (Finset.sum_le_sum fun n _ ↦ hpt n).trans_eq hsum_bd
  have hdual_p_lt : ∑ t : Fin 4,
      (cexBattery.eCap * st.pE t + cexBattery.pChargeCap * st.pC t +
        cexBattery.pDischargeCap * st.pD t) < 1 := by
    have hpE_all : ∀ t : Fin 4, st.pE t ≤ 30 / 2 ^ 60 := fun t ↦ by
      have h_le : st.yE t ≤ 1 := by rw [hyE]; fin_cases t <;> simp <;> norm_num
      rw [hcons.2.2.2.1 t]
      refine (energyPrice_mono hbPos hpbPos h_le).trans ?_
      rw [energyPrice_def]
      exact (expPostedPrice_twoPow_le_cex (a := 30) (e := 120) (m := -120) (n := 60)
        (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
        (by norm_num [cexBattery])).trans (by norm_num)
    have hpC_all : ∀ t : Fin 4, st.pC t ≤ 15 / 2 ^ 59 := fun t ↦ by
      have h_le : st.yC t ≤ 1 / 2 := by rw [hyC]; fin_cases t <;> simp
      rw [hcons.2.2.2.2.1 t]
      refine (chargePrice_mono hbPos hpbPos h_le).trans ?_
      rw [chargePrice_def]
      exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 61)
        (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
        (by norm_num [cexBattery])).trans (by norm_num)
    have hpD_all : ∀ t : Fin 4, st.pD t ≤ 15 / 2 ^ 59 := fun t ↦ by
      have h_ge : -(1 / 2) ≤ st.yC t := by rw [hyC]; fin_cases t <;> simp
      rw [hcons.2.2.2.2.2.1 t]
      refine (dischargePrice_antitone hbPos hpbPos h_ge).trans ?_
      rw [dischargePrice_def]
      exact (expPostedPrice_twoPow_le_cex (a := 15) (e := 121) (m := -120) (n := 61)
        (by norm_num) (by norm_num [cexBounds]) (by norm_num [cexBounds])
        (by norm_num [cexBattery])).trans (by norm_num)
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      show cexBattery.eCap * st.pE t + cexBattery.pChargeCap * st.pC t +
          cexBattery.pDischargeCap * st.pD t ≤
        2 * (30 / 2 ^ 60) + 1 * (15 / 2 ^ 59) + 1 * (15 / 2 ^ 59) by
        dsimp [cexBattery]; linarith [hpE_all t, hpC_all t, hpD_all t]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
    have h2_59 : (1000 : ℝ) ≤ 2 ^ 59 := by
      have : (2 : ℝ) ^ 10 ≤ 2 ^ 59 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1000 : ℝ) ≤ 2 ^ 10 by norm_num]
    have hpow59_60 : (2 : ℝ) ^ 59 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hD_lt : dualObj cexBattery (dualVarsOfState st) < offlineOpt cexBattery (cexReqs 4) := by
    rw [dualObj_def]
    simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD]
    linarith
  exact ⟨hbPos, hpbPos, hpbRatio, hOptProp, hlE, huE, hlC, huC, hlD, huD, heqG, hIntFeas,
    hD0_le, hnotDual, hD_lt⟩

/-- Cancellation counterexample to logarithmic competitiveness: on `cexReqs 250` (`N = 25`,
`T = 4`), every standing assumption holds, `runCES = runCESGuarded`, and
`D^0 ≤ (1 / 2) * offlineOpt`, yet `α * st.welfare < offlineOpt` for the logarithmic competitive
ratio `α = max (2 * Real.log (6 * uE / lE)) (2 * Real.log (6 * uC / lC))`. -/
theorem erratum1_competitive_counterexample :
    let b := cexBattery
    let pb := cexBounds
    let reqs := cexReqs 250
    let st := runCES b pb reqs
    let α := max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC))
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 25) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 20) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 10) * b.pChargeCap)) ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      st = runCESGuarded b pb reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs st) ∧
      dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 25 4)) ≤
        (1 / 2) * offlineOpt b reqs ∧
      ¬ IsDualFeasible reqs (dualVarsOfState st) ∧
      α * st.welfare < offlineOpt b reqs := by
  dsimp only
  obtain ⟨hbPos, hpbPos, hpbRatio, hOptProp, hlE, huE, hlC, huC, hlD, huD⟩ :=
    cexReqs_opt_props (m := 250) (by omega) (by omega)
  obtain ⟨heqG, _, _, hw, _, _, _, _, hoff_ge, hD0_le, hnotDual⟩ :=
    cexReqs_run_spec (m := 250) (by omega) (by omega)
  set st := runCES cexBattery cexBounds (cexReqs 250)
  have hIntFeas : IsIntegerPrimalFeasible cexBattery (cexReqs 250)
      (assignmentOfState (cexReqs 250) st) := by
    rw [heqG]; exact isIntegerPrimalFeasible_runCESGuarded hbPos.toNonneg cexBounds (cexReqs 250)
  have hα_lt : max (2 * Real.log (6 * cexBounds.uE / cexBounds.lE))
      (2 * Real.log (6 * cexBounds.uC / cexBounds.lC)) < 170 := by
    rw [show 6 * cexBounds.uE / cexBounds.lE = (2 : ℝ) ^ (120 : ℕ) by norm_num [cexBounds],
      show 6 * cexBounds.uC / cexBounds.lC = (2 : ℝ) ^ (121 : ℕ) by norm_num [cexBounds],
      Real.log_pow, Real.log_pow]
    push_cast; rw [max_lt_iff]; constructor <;> linarith [Real.log_two_lt_d9]
  have hw_nonneg : 0 ≤ st.welfare := by
    have hweq : st.welfare = 54 / 2 ^ 120 + 14 / 250 := by
      change (runCES cexBattery cexBounds (cexReqs 250)).welfare = _; rw [hw]; norm_num
    rw [hweq]; positivity
  have hw_lt : st.welfare < 3 / 50 := by
    have hweq : st.welfare = 54 / 2 ^ 120 + 14 / 250 := by
      change (runCES cexBattery cexBounds (cexReqs 250)).welfare = _; rw [hw]; norm_num
    rw [hweq]
    have h2_120 : (1000 : ℝ) ≤ 2 ^ 120 := by
      have : (2 : ℝ) ^ 10 ≤ 2 ^ 120 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1000 : ℝ) ≤ 2 ^ 10 by norm_num]
    linarith
  exact ⟨hbPos, hpbPos, hpbRatio, hOptProp, hlE, huE, hlC, huC, hlD, huD, heqG, hIntFeas,
    hD0_le, hnotDual, by nlinarith⟩

end Papers.arxiv_2110_02396
