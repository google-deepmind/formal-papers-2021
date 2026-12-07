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
public import Papers.arxiv_2110_02396.Algorithm
public import Papers.arxiv_2110_02396.Defs
public import Papers.arxiv_2110_02396.Problem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Counterexamples for Source Discrepancies 2–4

Formal counterexamples demonstrating Errata 2, 3, and 4 in `arXiv:2110.02396v3` ("An Online
Scheduling Algorithm for a Community Energy Storage System" by Nathaniel Tucker and Mahnoosh
Alizadeh), constructed strictly on the paper's domain carriers (`BatteryParams`, `PriceBounds`,
`ScheduleOption`, `StorageRequest`, `runCES`, `runCESGuarded`, `offlineOpt`, `IsCausal`,
`IsStrictPrefixEnergy`) while satisfying every standing assumption of the paper. (Erratum 1 —
failure of dual feasibility and Theorem 1's competitive ratio under cancellations — is proved in
`Papers.arxiv_2110_02396.CancellationCounterexamples`.)

## Main declarations

- **Single-slot helpers**: `singleSlotOpt2`, `singleSlotOpt2_def`, `singleSlotReqs2`,
  `singleSlotReqs2_def`.
- **Erratum 2 (unguarded capacity overshoot and guard-blocking loss)**:
  `erratum2_unguarded_overshoot_counterexample`, `erratum2_guarded_blocking_witness`.
- **Erratum 3 (discrete step gap above `Real.log` and Lemma 5 Case 2 sign reversal)**:
  `erratum3a_discrete_step_gap_counterexample`, `erratum3b_lemma5_sign_counterexample`.
- **Erratum 4 (missing initial-dual bound `D^0 ≤ (1 / 2) * OPT`)**:
  `erratum4_ces_init_dual_counterexample`, `erratum4_abstract_telescoping_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Section 3.1, Theorem 1, and Appendix Lemmas 1–5.

## Formalization Notes

1. **Erratum 2 (Unguarded Algorithm 1 overshoot and guard blocking)**: Unguarded `runCES` can
   exceed hard capacity `b.eCap` (`¬ IsIntegerPrimalFeasible`), while hard-guarding
   (`runCESGuarded`) without a step-size headroom buffer can block requests below `b.eCap` and
   violate dual feasibility and Theorem 1's competitive ratio.
2. **Erratum 3 (Discrete `expStepFactor > Real.log` gap and Lemma 5 Case 2 sign reversal)**:
   Discrete price updates satisfy `expStepFactor (6 * U / L) δ > Real.log (6 * U / L)`, so
   step payments and dual increments strictly violate the infinitesimal `Real.log` rate; moreover,
   when `(p_c - p_d) * dy_c < 0`, `HasCoupledDiffAllocPayment` requires
   `α ≤ Real.log (6 * U_c / L_c)`, failing whenever
   `Real.log (6 * U_e / L_e) > Real.log (6 * U_c / L_c)`.
3. **Erratum 4 (Missing `D^0 ≤ (1 / 2) * OPT` hypothesis in Lemma 3 and Theorem 1)**: On large
   batteries relative to total demand, `D^0` can exceed `(1 / 2) * OPT`, invalidating the
   `2 * α`-competitive conclusion of Lemma 3 without an explicit initial-dual assumption.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-! ### Singleton-option decision, `T = 2` schedule, and posted-price helpers -/

section SingletonHelpers

/-- Single active-slot schedule option over `T = 2`: reserves capacity `c` at `t = 0`,
charges `+c` at `t = 0`, discharges `-c` at `t = 1`, with valuation `v`. -/
def singleSlotOpt2 (c v : ℝ) : ScheduleOption 2 where
  tStart := 0
  tEnd := 1
  capProfile := fun t ↦ if t.1 = 0 then c else 0
  chargeProfile := fun t ↦ if t.1 = 0 then c else -c
  valuation := v

theorem singleSlotOpt2_def (c v : ℝ) :
    singleSlotOpt2 c v =
      ⟨0, 1, fun t ↦ if t.1 = 0 then c else 0, fun t ↦ if t.1 = 0 then c else -c, v⟩ :=
  rfl

private lemma singleSlotOpt2_isStrictPrefixEnergy (c v : ℝ) :
    (singleSlotOpt2 c v).IsStrictPrefixEnergy := by
  rw [ScheduleOption.isStrictPrefixEnergy_def]; intro t
  fin_cases t <;> simp [singleSlotOpt2_def, Finset.sum_filter, Fin.sum_univ_two]

private lemma singleSlotOpt2_isCausal {c v : ℝ} (hc : 0 ≤ c) :
    (singleSlotOpt2 c v).IsCausal :=
  (singleSlotOpt2_isStrictPrefixEnergy c v).isCausal_of_nonneg_sum_zero
    (fun t ↦ by fin_cases t <;> simp [singleSlotOpt2_def, hc])
    (by simp [singleSlotOpt2_def, Fin.sum_univ_two])

private lemma singleSlotOpt2_schedulePrice (c v : ℝ) (pE pC pD : Fin 2 → ℝ) :
    schedulePrice pE pC pD (singleSlotOpt2 c v) =
      c * (pE 0 + (pC 0 - pD 0) - (pC 1 - pD 1)) := by
  rw [schedulePrice_def, Fin.sum_univ_two]; simp only [singleSlotOpt2_def]; norm_num; ring

/-- Request sequence over `T = 2` where each request `n` has a single option
`singleSlotOpt2 (c n) (v n)`. -/
def singleSlotReqs2 {N : ℕ} (c v : Fin N → ℝ) : Fin N → StorageRequest 2 :=
  fun n ↦ ⟨0, [singleSlotOpt2 (c n) (v n)]⟩

theorem singleSlotReqs2_def {N : ℕ} (c v : Fin N → ℝ) (n : Fin N) :
    singleSlotReqs2 c v n = ⟨0, [singleSlotOpt2 (c n) (v n)]⟩ :=
  rfl

private lemma singleSlotReqs2_option_eq {N : ℕ} (c v : Fin N → ℝ) (n : Fin N)
    (s : Fin (singleSlotReqs2 c v n).options.length) :
    s = ⟨0, by simp [singleSlotReqs2_def]⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (s.2.trans_eq (by simp [singleSlotReqs2_def])))

private lemma singleSlotReqs2_optionAt_eq {N : ℕ} (c v : Fin N → ℝ) (n : Fin N)
    (s : Fin (singleSlotReqs2 c v n).options.length) :
    (singleSlotReqs2 c v n).optionAt s = singleSlotOpt2 (c n) (v n) := by
  rw [singleSlotReqs2_option_eq c v n s, StorageRequest.optionAt_def]; simp [singleSlotReqs2_def]

private lemma singleSlotReqs2_sum_options {N : ℕ} (c v : Fin N → ℝ) (n : Fin N)
    (f : Fin (singleSlotReqs2 c v n).options.length → ℝ) :
    ∑ s, f s = f ⟨0, by simp [singleSlotReqs2_def]⟩ :=
  Finset.sum_eq_single _ (fun s _ hne ↦ (hne (singleSlotReqs2_option_eq c v n s)).elim)
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)

private lemma singleSlotReqs2_nonCancelling {N : ℕ} (c v : Fin N → ℝ) (hc : ∀ n, 0 ≤ c n) :
    NonCancelling (singleSlotReqs2 c v) := by
  rw [nonCancelling_def]
  refine ⟨fun n s t ↦ ?_, fun t ↦ ?_⟩
  · rw [singleSlotReqs2_optionAt_eq]; fin_cases t <;> simp [singleSlotOpt2_def, hc n]
  · fin_cases t
    · exact Or.inl fun n s ↦ by rw [singleSlotReqs2_optionAt_eq]; simp [singleSlotOpt2_def, hc n]
    · exact Or.inr fun n s ↦ by rw [singleSlotReqs2_optionAt_eq]; simp [singleSlotOpt2_def, hc n]

private lemma singleSlotReqs2_capValuationLowerBound {N : ℕ} [NeZero N]
    (c v : Fin N → ℝ) (hc : ∀ n, 0 < c n) (l : ℝ)
    (hle : ∀ n, l ≤ v n / (3 * c n)) (n₀ : Fin N) (heq : v n₀ / (3 * c n₀) = l) :
    capValuationLowerBound (singleSlotReqs2 c v) = l := by
  have hs : ∀ (n : Fin N) (s : Fin (singleSlotReqs2 c v n).options.length),
      ∑ t : Fin 2, ((singleSlotReqs2 c v n).optionAt s).capProfile t = c n ∧
      ((singleSlotReqs2 c v n).optionAt s).valuation = v n := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def, Fin.sum_univ_two]; norm_num
  refine le_antisymm ?_ (le_capValuationLowerBound (singleSlotReqs2 c v)
      ⟨0, ⟨0, by simp [singleSlotReqs2_def]⟩, by rw [(hs 0 _).1]; exact hc 0⟩ fun n s _ ↦ by
    rw [(hs n s).1, (hs n s).2]; exact hle n)
  have hle₀ := capValuationLowerBound_le (singleSlotReqs2 c v) n₀ ⟨0, by simp [singleSlotReqs2_def]⟩
    (by rw [(hs n₀ _).1]; exact hc n₀)
  rwa [(hs n₀ _).1, (hs n₀ _).2, heq] at hle₀

private lemma singleSlotReqs2_capValuationUpperBound {N : ℕ} [NeZero N]
    (c v : Fin N → ℝ) (hc : ∀ n, 0 < c n) (u : ℝ)
    (hle : ∀ n, v n / c n ≤ u) (n₀ : Fin N) (heq : v n₀ / c n₀ = u) :
    capValuationUpperBound (singleSlotReqs2 c v) = u := by
  refine le_antisymm (capValuationUpperBound_le (singleSlotReqs2 c v)
      ⟨0, ⟨0, by simp [singleSlotReqs2_def]⟩, 0,
        by rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]; simpa using hc 0⟩
      fun n s t hpos ↦ by
        rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def] at hpos ⊢
        fin_cases t <;> [simpa using hle n; simp at hpos]) ?_
  have hge := le_capValuationUpperBound (singleSlotReqs2 c v) n₀
    ⟨0, by simp [singleSlotReqs2_def]⟩ 0
    (by rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]; simpa using hc n₀)
  rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def] at hge; simpa [heq] using hge

private lemma singleSlotReqs2_powerValuationLowerBound {N : ℕ} [NeZero N]
    (c v : Fin N → ℝ) (hc : ∀ n, 0 < c n) (l : ℝ)
    (hle : ∀ n, l ≤ v n / (6 * c n)) (n₀ : Fin N) (heq : v n₀ / (6 * c n₀) = l) :
    powerValuationLowerBound (singleSlotReqs2 c v) = l := by
  have hs : ∀ (n : Fin N) (s : Fin (singleSlotReqs2 c v n).options.length),
      ∑ t : Fin 2, |((singleSlotReqs2 c v n).optionAt s).chargeProfile t| = 2 * c n ∧
      ((singleSlotReqs2 c v n).optionAt s).valuation = v n := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def, Fin.sum_univ_two]
    refine ⟨?_, rfl⟩
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, abs_neg, abs_of_pos (hc n)]
    ring
  refine le_antisymm ?_ (le_powerValuationLowerBound (singleSlotReqs2 c v)
      ⟨0, ⟨0, by simp [singleSlotReqs2_def]⟩, by rw [(hs 0 _).1]; linarith [hc 0]⟩ fun n s _ ↦ by
    rw [(hs n s).1, (hs n s).2, show 3 * (2 * c n) = 6 * c n by ring]; exact hle n)
  have hle₀ := powerValuationLowerBound_le (singleSlotReqs2 c v) n₀
    ⟨0, by simp [singleSlotReqs2_def]⟩ (by rw [(hs n₀ _).1]; linarith [hc n₀])
  rw [(hs n₀ _).1, (hs n₀ _).2, show 3 * (2 * c n₀) = 6 * c n₀ by ring, heq] at hle₀
  exact hle₀

private lemma singleSlotReqs2_powerValuationUpperBound {N : ℕ} [NeZero N]
    (c v : Fin N → ℝ) (hc : ∀ n, 0 < c n) (u : ℝ)
    (hle : ∀ n, v n / c n ≤ u) (n₀ : Fin N) (heq : v n₀ / c n₀ = u) :
    powerValuationUpperBound (singleSlotReqs2 c v) = u := by
  refine le_antisymm (powerValuationUpperBound_le (singleSlotReqs2 c v)
      ⟨0, ⟨0, by simp [singleSlotReqs2_def]⟩, 0,
        by rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]; simpa using (hc 0).ne'⟩
      fun n s t _ ↦ by
        rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]
        fin_cases t <;> simp [abs_of_pos (hc n), hle n]) ?_
  have hge := le_powerValuationUpperBound (singleSlotReqs2 c v) n₀
    ⟨0, by simp [singleSlotReqs2_def]⟩ 0
    (by rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]; simpa using (hc n₀).ne')
  rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def] at hge
  simpa [abs_of_pos (hc n₀), heq] using hge

private lemma singleton_bestOptionIdx?_pos {T : ℕ} (t0 : ℕ) (opt : ScheduleOption T)
    (pE pC pD : Fin T → ℝ) (hpos : 0 < scheduleUtility pE pC pD opt) :
    bestOptionIdx? ⟨t0, [opt]⟩ pE pC pD = some ⟨0, by simp⟩ := by
  cases h : bestOptionIdx? ⟨t0, [opt]⟩ pE pC pD with
  | none =>
    have hle := ((bestUtility_eq_zero_iff ⟨t0, [opt]⟩ pE pC pD).mp
      ((bestOptionIdx?_eq_none_iff ⟨t0, [opt]⟩ pE pC pD).mp h)) ⟨0, by simp⟩
    exact (not_lt_of_ge hle hpos).elim
  | some s => exact congrArg some (Fin.ext (Nat.lt_one_iff.mp s.2))

private lemma singleton_bestOptionIdx?_nonpos {T : ℕ} (t0 : ℕ) (opt : ScheduleOption T)
    (pE pC pD : Fin T → ℝ) (hle : scheduleUtility pE pC pD opt ≤ 0) :
    bestOptionIdx? ⟨t0, [opt]⟩ pE pC pD = none := by
  rw [bestOptionIdx?_eq_none_iff, bestUtility_eq_zero_iff]
  intro s; obtain rfl : s = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp s.2); exact hle

private lemma singleSlotReqs2_bestOptionIdx?_pos {N : ℕ} (c v : Fin N → ℝ) (n : Fin N)
    (pE pC pD : Fin 2 → ℝ) (hpos : 0 < scheduleUtility pE pC pD (singleSlotOpt2 (c n) (v n))) :
    bestOptionIdx? (singleSlotReqs2 c v n) pE pC pD = some ⟨0, by simp [singleSlotReqs2_def]⟩ :=
  singleton_bestOptionIdx?_pos 0 (singleSlotOpt2 (c n) (v n)) pE pC pD hpos

private lemma singleSlotReqs2_bestFeasibleOptionIdx?_pos {N : ℕ} (b : BatteryParams)
    (c v : Fin N → ℝ) (n : Fin N) (yE yC pE pC pD : Fin 2 → ℝ)
    (hfeas : IsStepFeasible b yE yC (singleSlotOpt2 (c n) (v n)))
    (hpos : 0 < scheduleUtility pE pC pD (singleSlotOpt2 (c n) (v n))) :
    bestFeasibleOptionIdx? b (singleSlotReqs2 c v n) yE yC pE pC pD =
      some ⟨0, by simp [singleSlotReqs2_def]⟩ := by
  cases h : bestFeasibleOptionIdx? b (singleSlotReqs2 c v n) yE yC pE pC pD with
  | none =>
    have hle := ((bestFeasibleOptionIdx?_eq_none_iff b (singleSlotReqs2 c v n) yE yC pE pC pD).mp h)
      ⟨0, by simp [singleSlotReqs2_def]⟩ (by rwa [singleSlotReqs2_optionAt_eq])
    rw [singleSlotReqs2_optionAt_eq] at hle; exact (not_lt_of_ge hle hpos).elim
  | some s => congr 1; exact singleSlotReqs2_option_eq c v n s

private lemma singleSlotReqs2_bestFeasibleOptionIdx?_infeasible {N : ℕ} (b : BatteryParams)
    (c v : Fin N → ℝ) (n : Fin N) (yE yC pE pC pD : Fin 2 → ℝ)
    (hinfeas : ¬ IsStepFeasible b yE yC (singleSlotOpt2 (c n) (v n))) :
    bestFeasibleOptionIdx? b (singleSlotReqs2 c v n) yE yC pE pC pD = none := by
  rw [bestFeasibleOptionIdx?_eq_none_iff]
  intro s hfeas; rw [singleSlotReqs2_optionAt_eq] at hfeas; exact (hinfeas hfeas).elim

private lemma singleSlotReqs2_bool_feasible {N : ℕ} {b : BatteryParams} (hb : b.Nonneg)
    (c v : Fin N → ℝ) (hc : ∀ n, 0 ≤ c n) (pick : Fin N → Bool)
    (hE : ∑ n : Fin N, (if pick n then c n else 0) ≤ b.eCap)
    (hC : ∑ n : Fin N, (if pick n then c n else 0) ≤ b.pChargeCap)
    (hD : ∑ n : Fin N, (if pick n then c n else 0) ≤ b.pDischargeCap) :
    let xOff : ∀ n : Fin N, Fin (singleSlotReqs2 c v n).options.length → ℝ :=
      fun n _ ↦ if pick n then 1 else 0
    IsIntegerPrimalFeasible b (singleSlotReqs2 c v) xOff ∧
      primalWelfare (singleSlotReqs2 c v) xOff = ∑ n : Fin N, (if pick n then v n else 0) := by
  dsimp only
  set xOff : ∀ n : Fin N, Fin (singleSlotReqs2 c v n).options.length → ℝ :=
    fun n _ ↦ if pick n then 1 else 0
  have hsumE : ∀ t : Fin 2, totalEnergy (singleSlotReqs2 c v) xOff t =
      if t.1 = 0 then ∑ n : Fin N, (if pick n then c n else 0) else 0 := by
    intro t; rw [totalEnergy_def]
    have hs : ∀ n : Fin N, ∑ s : Fin (singleSlotReqs2 c v n).options.length,
        ((singleSlotReqs2 c v n).optionAt s).capProfile t * xOff n s =
        if t.1 = 0 then (if pick n then c n else 0) else 0 := fun n ↦ by
      rw [singleSlotReqs2_sum_options, singleSlotReqs2_optionAt_eq]
      fin_cases t <;> simp [singleSlotOpt2_def, xOff]
    rw [Finset.sum_congr rfl fun n _ ↦ hs n]; fin_cases t <;> simp
  have hsumC : ∀ t : Fin 2, totalCharge (singleSlotReqs2 c v) xOff t =
      if t.1 = 0 then ∑ n : Fin N, (if pick n then c n else 0)
      else -∑ n : Fin N, (if pick n then c n else 0) := by
    intro t; rw [totalCharge_def]
    have hs : ∀ n : Fin N, ∑ s : Fin (singleSlotReqs2 c v n).options.length,
        ((singleSlotReqs2 c v n).optionAt s).chargeProfile t * xOff n s =
        if t.1 = 0 then (if pick n then c n else 0) else -(if pick n then c n else 0) := fun n ↦ by
      rw [singleSlotReqs2_sum_options, singleSlotReqs2_optionAt_eq]
      fin_cases t <;> [simp [singleSlotOpt2_def, xOff];
        (dsimp [singleSlotOpt2_def, xOff]; by_cases h : pick n <;> simp [h])]
    rw [Finset.sum_congr rfl fun n _ ↦ hs n]; fin_cases t <;> simp [Finset.sum_neg_distrib]
  have hnonneg : 0 ≤ ∑ n : Fin N, (if pick n then c n else 0) :=
    Finset.sum_nonneg fun n _ ↦ by split_ifs <;> simp [hc n]
  refine ⟨?_, ?_⟩
  · rw [isIntegerPrimalFeasible_iff]
    refine ⟨fun n s ↦ by dsimp [xOff]; split_ifs <;> simp, fun n ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [singleSlotReqs2_sum_options]; dsimp [xOff]; split_ifs <;> norm_num
    · rw [hsumE t]; fin_cases t <;> [exact hE; simpa using hb.1]
    · rw [hsumC t]; fin_cases t <;> [exact hC; exact (neg_nonpos.mpr hnonneg).trans hb.2.1]
    · rw [hsumC t]; fin_cases t <;>
        [exact (neg_nonpos.mpr hb.2.2).trans hnonneg; exact neg_le_neg hD]
  · rw [primalWelfare_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [singleSlotReqs2_sum_options, singleSlotReqs2_optionAt_eq]; simp [singleSlotOpt2_def, xOff]

private lemma singleSlotReqs2_accept_eq {N : ℕ} (b : BatteryParams) (pb : PriceBounds)
    (c v : Fin N → ℝ) (st : OnlineCESState N 2) (n : Fin N) :
    let st' := acceptOptionState b pb (singleSlotReqs2 c v) st n ⟨0, by simp [singleSlotReqs2_def]⟩
    st'.yE 0 = st.yE 0 + c n ∧ st'.yE 1 = st.yE 1 ∧
      st'.yC 0 = st.yC 0 + c n ∧ st'.yC 1 = st.yC 1 - c n ∧
      st'.welfare = st.welfare + v n := by
  simp [acceptOptionState_yE, acceptOptionState_yC, acceptOptionState_welfare,
    singleSlotReqs2_optionAt_eq, singleSlotOpt2_def, sub_eq_add_neg]

private lemma expPostedPrice_twoPow_exact {L U cap y a : ℝ} {e : ℕ} {m n : ℤ}
    (hl : L / 6 = a * (2 : ℝ) ^ m) (h6 : 6 * U / L = (2 : ℝ) ^ (e : ℕ))
    (hy : (e : ℝ) * (y / cap) = (n : ℝ)) :
    Optimization.expPostedPrice L U cap y = a * (2 : ℝ) ^ (m + n) := by
  rw [Optimization.expPostedPrice_def, hl, h6, ← Real.rpow_natCast (2 : ℝ) e,
    ← Real.rpow_mul (by norm_num), hy, Real.rpow_intCast, mul_assoc, ← zpow_add₀ (by norm_num)]

private lemma expPostedPrice_twoPow_le {L U cap y a : ℝ} {e : ℕ} {m n : ℤ}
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

end SingletonHelpers

/-! ### Erratum 3: Discrete exponential step gap and Lemma 5 Case 2 sign reversal -/

section Erratum3

private lemma log_two_pow_70_lt_49 : Real.log ((2 : ℝ) ^ 70) < 49 := by
  rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]

/-- Small-step discrete step-gap counterexample: on a causal, non-cancelling `N = 10`, `T = 2`
instance where every request consumes `1 / 10` of battery capacity and power (`≤ (1 / 10) * b.eCap`
and `≤ (1 / 10) * min b.pChargeCap b.pDischargeCap`), with symmetric power lower bounds
`pb.lC = pb.lD`, `pb.EqualPowerRatio`, exact equality on all six valuation bounds,
`runCES = runCESGuarded`, `IsIntegerPrimalFeasible`, `IsDualFeasible`, and
`D^0 ≤ (1 / 2) * offlineOpt`, the accepted step `0` (`st0` to `st1`) causes both the dual increase
`D^1 - D^0` and the single-step payment inequality to strictly violate the infinitesimal `Real.log`
rates `αE = Real.log (6 * pb.uE / pb.lE)` and
`αMax = max (Real.log (6 * pb.uE / pb.lE)) (Real.log (6 * pb.uC / pb.lC))`. -/
theorem erratum3a_discrete_step_gap_counterexample :
    let b : BatteryParams := ⟨1, 1, 1⟩
    let pb : PriceBounds := ⟨12 / 2 ^ 70, 1, 6 / 2 ^ 70, 1, 6 / 2 ^ 70, 1⟩
    let c : Fin 10 → ℝ := fun _ ↦ 1 / 10
    let v : Fin 10 → ℝ := fun n ↦ if n.1 = 0 then 18 / (5 * 2 ^ 70) else 1 / 10
    let reqs : Fin 10 → StorageRequest 2 := singleSlotReqs2 c v
    let st0 : OnlineCESState 10 2 := runCESPrefix b pb reqs 0
    let st1 : OnlineCESState 10 2 := runCESPrefix b pb reqs 1
    let stN : OnlineCESState 10 2 := runCES b pb reqs
    let αE := Real.log (6 * pb.uE / pb.lE)
    let αMax := max (Real.log (6 * pb.uE / pb.lE)) (Real.log (6 * pb.uC / pb.lC))
    b.Pos ∧ pb.PosOrder ∧ pb.lC = pb.lD ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 10) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤
          (1 / 10) * min b.pChargeCap b.pDischargeCap)) ∧
      NonCancelling reqs ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      stN = runCESGuarded b pb reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs stN) ∧
      IsDualFeasible reqs (dualVarsOfState stN) ∧
      dualObj b (dualVarsOfState st0) ≤ (1 / 2) * offlineOpt b reqs ∧
      αE * (st1.welfare - st0.welfare) <
        dualObj b (dualVarsOfState st1) - dualObj b (dualVarsOfState st0) ∧
      αMax * (st1.welfare - st0.welfare) <
        dualObj b (dualVarsOfState st1) - dualObj b (dualVarsOfState st0) ∧
      schedulePrice st0.pE st0.pC st0.pD (singleSlotOpt2 (c 0) (v 0)) <
        (1 / αMax) * (dualObj b (dualVarsOfState st1) - dualObj b (dualVarsOfState st0) -
          st1.u 0) := by
  dsimp only
  set b : BatteryParams := ⟨1, 1, 1⟩
  set pb : PriceBounds := ⟨12 / 2 ^ 70, 1, 6 / 2 ^ 70, 1, 6 / 2 ^ 70, 1⟩
  set c : Fin 10 → ℝ := fun _ ↦ 1 / 10
  set v : Fin 10 → ℝ := fun n ↦ if n.1 = 0 then 18 / (5 * 2 ^ 70) else 1 / 10
  set reqs : Fin 10 → StorageRequest 2 := singleSlotReqs2 c v
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpbPos : pb.PosOrder := (PriceBounds.posOrder_def pb).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpbRatio : pb.EqualPowerRatio := by rw [PriceBounds.equalPowerRatio_def]
  have hOptProp : ∀ (n : Fin 10) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
      (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
      (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤
        (1 / 10) * min b.pChargeCap b.pDischargeCap) := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq]
    refine ⟨singleSlotOpt2_isStrictPrefixEnergy _ _, singleSlotOpt2_isCausal (by norm_num [c]),
      fun t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> norm_num [singleSlotOpt2_def, c, b]
    · fin_cases t <;> norm_num [singleSlotOpt2_def, c, b]
  have hnc : NonCancelling reqs := singleSlotReqs2_nonCancelling _ _ (fun _ ↦ by norm_num [c])
  have hlE : pb.lE = capValuationLowerBound reqs :=
    (singleSlotReqs2_capValuationLowerBound c v (fun _ ↦ by norm_num [c]) (12 / 2 ^ 70)
      (fun n ↦ by dsimp [c, v]; split_ifs <;> norm_num) 0 (by norm_num [c, v])).symm
  have huE : pb.uE = capValuationUpperBound reqs :=
    (singleSlotReqs2_capValuationUpperBound c v (fun _ ↦ by norm_num [c]) 1
      (fun n ↦ by dsimp [c, v]; split_ifs <;> norm_num) 1 (by norm_num [c, v])).symm
  have hlC : pb.lC = powerValuationLowerBound reqs :=
    (singleSlotReqs2_powerValuationLowerBound c v (fun _ ↦ by norm_num [c]) (6 / 2 ^ 70)
      (fun n ↦ by dsimp [c, v]; split_ifs <;> norm_num) 0 (by norm_num [c, v])).symm
  have huC : pb.uC = powerValuationUpperBound reqs :=
    (singleSlotReqs2_powerValuationUpperBound c v (fun _ ↦ by norm_num [c]) 1
      (fun n ↦ by dsimp [c, v]; split_ifs <;> norm_num) 1 (by norm_num [c, v])).symm
  have hpref_bounds : ∀ k : ℕ, k ≤ 10 → ∀ t : Fin 2,
      (runCESPrefix b pb reqs k).yE t ≤ (k : ℝ) / 10 ∧
      (runCESPrefix b pb reqs k).yC t ≤ (k : ℝ) / 10 ∧
      -((k : ℝ) / 10) ≤ (runCESPrefix b pb reqs k).yC t := by
    intro k
    induction k with
    | zero =>
      intro _ t; rw [runCESPrefix_zero]; simp [initCESState_yE, initCESState_yC]
    | succ k ih =>
      intro hk1 t
      obtain ⟨hE_k, hC_k, hD_k⟩ := ih (Nat.le_of_succ_le hk1) t
      rw [runCESPrefix_succ_of_lt b pb reqs (by omega), stepCES_def]
      cases bestOptionIdx? (reqs ⟨k, by omega⟩) (runCESPrefix b pb reqs k).pE
          (runCESPrefix b pb reqs k).pC (runCESPrefix b pb reqs k).pD with
      | none =>
        rw [rejectOptionState_yE, rejectOptionState_yC]
        push_cast; exact ⟨by linarith, by linarith, by linarith⟩
      | some s =>
        have hcap := (hOptProp ⟨k, by omega⟩ s).2.2.1 t
        have hch := abs_le.mp ((hOptProp ⟨k, by omega⟩ s).2.2.2 t)
        have h1 : (1 / 10 : ℝ) * b.eCap = 1 / 10 := by norm_num [b]
        have h2 : (1 / 10 : ℝ) * min b.pChargeCap b.pDischargeCap = 1 / 10 := by norm_num [b]
        rw [acceptOptionState_yE, acceptOptionState_yC]
        push_cast
        exact ⟨by linarith, by linarith, by linarith⟩
  have hfeasRun : ∀ t : Fin 2, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t := by
    intro t; rw [runCES_def]
    obtain ⟨h1, h2, h3⟩ := hpref_bounds 10 le_rfl t
    exact ⟨by norm_num [b] at h1 ⊢; linarith, by norm_num [b] at h2 ⊢; linarith,
      by norm_num [b] at h3 ⊢; linarith⟩
  have heqGuarded : runCES b pb reqs = runCESGuarded b pb reqs :=
    runCES_eq_runCESGuarded_of_feasible hbPos.toNonneg pb hnc hfeasRun
  have hIntFeas : IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCES b pb reqs)) := by
    rw [heqGuarded]; exact isIntegerPrimalFeasible_runCESGuarded hbPos.toNonneg pb reqs
  have hoff_ge : (9 / 10 : ℝ) ≤ offlineOpt b reqs := by
    have hsum_c : ∑ n : Fin 10, (if decide (n.1 ≠ 0) then c n else 0) = 9 / 10 := by
      simp [Fin.sum_univ_succ, c]; norm_num
    have hsum_v : ∑ n : Fin 10, (if decide (n.1 ≠ 0) then v n else 0) = 9 / 10 := by
      simp [Fin.sum_univ_succ, v]; norm_num
    obtain ⟨hxOff, hpwOff⟩ := singleSlotReqs2_bool_feasible hbPos.toNonneg c v
      (fun _ ↦ by norm_num [c]) (fun n ↦ decide (n.1 ≠ 0))
      (by rw [hsum_c]; norm_num [b]) (by rw [hsum_c]; norm_num [b]) (by rw [hsum_c]; norm_num [b])
    linarith [primalWelfare_le_offlineOpt hxOff, hpwOff, hsum_v]
  have hpE0 : energyPrice b pb 0 = 2 / 2 ^ 70 := by
    rw [energyPrice_zero hbPos hpbPos]; norm_num [pb]
  have hpC0 : chargePrice b pb 0 = 1 / 2 ^ 70 := by
    rw [chargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpD0 : dischargePrice b pb 0 = 1 / 2 ^ 70 := by
    rw [dischargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpC_pos : chargePrice b pb (1 / 10) = 128 / 2 ^ 70 := by
    rw [chargePrice_def, expPostedPrice_twoPow_exact (a := 1) (e := 70) (m := -70) (n := 7)
      (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])]
    norm_num
  have hpC_neg : chargePrice b pb (-1 / 10) = 1 / (128 * 2 ^ 70) := by
    rw [chargePrice_def, expPostedPrice_twoPow_exact (a := 1) (e := 70) (m := -70) (n := -7)
      (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])]
    norm_num
  have hpD_neg : dischargePrice b pb (-1 / 10) = 128 / 2 ^ 70 := by
    rw [dischargePrice_def, show -(-1 / 10 : ℝ) = 1 / 10 by norm_num,
      expPostedPrice_twoPow_exact (a := 1) (e := 70) (m := -70) (n := 7)
        (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])]
    norm_num
  have hpD_pos : dischargePrice b pb (1 / 10) = 1 / (128 * 2 ^ 70) := by
    rw [dischargePrice_def, show -(1 / 10 : ℝ) = -1 / 10 by norm_num,
      expPostedPrice_twoPow_exact (a := 1) (e := 70) (m := -70) (n := -7)
        (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])]
    norm_num
  have hpE_ge : 2 / 2 ^ 70 ≤ energyPrice b pb (1 / 10) :=
    hpE0 ▸ energyPrice_mono hbPos hpbPos (by norm_num)
  have hsched0 : schedulePrice (runCESPrefix b pb reqs 0).pE (runCESPrefix b pb reqs 0).pC
      (runCESPrefix b pb reqs 0).pD (singleSlotOpt2 (c 0) (v 0)) = 1 / (5 * 2 ^ 70) := by
    rw [runCESPrefix_zero, singleSlotOpt2_schedulePrice]
    simp only [initCESState_pE, initCESState_pC, initCESState_pD, hpE0, hpC0, hpD0, c]; norm_num
  have hutil0 : scheduleUtility (runCESPrefix b pb reqs 0).pE (runCESPrefix b pb reqs 0).pC
      (runCESPrefix b pb reqs 0).pD (singleSlotOpt2 (c 0) (v 0)) = 17 / (5 * 2 ^ 70) := by
    rw [scheduleUtility_def, hsched0]; norm_num [singleSlotOpt2_def, v]
  have hrun1 : runCESPrefix b pb reqs 1 = acceptOptionState b pb reqs (initCESState b pb) 0
      ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ := by
    rw [runCESPrefix_succ_of_lt b pb reqs (by omega), stepCES_def]
    have h0 : (⟨0, by omega⟩ : Fin 10) = 0 := rfl
    rw [h0, singleSlotReqs2_bestOptionIdx?_pos c v 0 _ _ _ (by linarith [hutil0]),
      runCESPrefix_zero]
  have hD0 : dualObj b (dualVarsOfState (runCESPrefix b pb reqs 0)) = 8 / 2 ^ 70 := by
    rw [runCESPrefix_zero, dualObj_def, Fin.sum_univ_two]
    simp [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
      hpE0, hpC0, hpD0, b]; norm_num
  have hsum_u1 : ∑ n : Fin 10, (runCESPrefix b pb reqs 1).u n = 17 / (5 * 2 ^ 70) := by
    rw [hrun1, acceptOptionState_u, Finset.sum_eq_single 0
      (fun n _ hne ↦ by rw [Function.update_of_ne hne, initCESState_u, Pi.zero_apply])
      (fun h ↦ (h (Finset.mem_univ 0)).elim),
      Function.update_self, singleSlotReqs2_optionAt_eq, ← runCESPrefix_zero, hutil0]
  have hD1_ge : (17 / 5 + 260 + 1 / 64 : ℝ) / 2 ^ 70 ≤
      dualObj b (dualVarsOfState (runCESPrefix b pb reqs 1)) := by
    rw [dualObj_def, Fin.sum_univ_two]
    simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD]
    rw [hsum_u1, hrun1]
    simp only [acceptOptionState_pE, acceptOptionState_pC, acceptOptionState_pD, initCESState_yE,
      initCESState_yC, Pi.zero_apply, zero_add]
    rw [singleSlotReqs2_optionAt_eq]
    simp only [singleSlotOpt2_def]; norm_num [c, b]
    rw [show -(1 / 10 : ℝ) = -1 / 10 by norm_num, hpE0, hpC_pos, hpC_neg, hpD_pos, hpD_neg]
    linarith [hpE_ge]
  have hw_diff : (runCESPrefix b pb reqs 1).welfare - (runCESPrefix b pb reqs 0).welfare =
      18 / (5 * 2 ^ 70) := by
    rw [hrun1, runCESPrefix_zero, acceptOptionState_welfare, initCESState_welfare,
      singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]; norm_num [v]
  have hu0 : (runCESPrefix b pb reqs 1).u 0 = 17 / (5 * 2 ^ 70) := by
    rw [hrun1, acceptOptionState_u, Function.update_self, singleSlotReqs2_optionAt_eq,
      ← runCESPrefix_zero, hutil0]
  have hαE_lt : Real.log (6 * pb.uE / pb.lE) < Real.log ((2 : ℝ) ^ 70) := by
    rw [show 6 * pb.uE / pb.lE = (2 : ℝ) ^ 69 by norm_num [pb]]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hαMax_eq : max (Real.log (6 * pb.uE / pb.lE)) (Real.log (6 * pb.uC / pb.lC)) =
      Real.log ((2 : ℝ) ^ 70) := by
    rw [show 6 * pb.uC / pb.lC = (2 : ℝ) ^ 70 by norm_num [pb], max_eq_right hαE_lt.le]
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ 70) := Real.log_pos (by norm_num)
  refine ⟨hbPos, hpbPos, rfl, hpbRatio, hOptProp, hnc, hlE, huE, hlC, huC, hlC, huC,
    heqGuarded, hIntFeas, isDualFeasible_runCES hbPos hpbPos hnc,
    by linarith [hD0, hoff_ge], ?_, ?_, ?_⟩
  · rw [hw_diff, hD0]
    have hmul : Real.log (6 * pb.uE / pb.lE) * (18 / (5 * 2 ^ 70)) <
        49 * (18 / (5 * 2 ^ 70)) :=
      mul_lt_mul_of_pos_right (hαE_lt.trans log_two_pow_70_lt_49) (by positivity)
    linarith [hD1_ge]
  · rw [hw_diff, hD0, hαMax_eq]
    have hmul : Real.log ((2 : ℝ) ^ 70) * (18 / (5 * 2 ^ 70)) < 49 * (18 / (5 * 2 ^ 70)) :=
      mul_lt_mul_of_pos_right log_two_pow_70_lt_49 (by positivity)
    linarith [hD1_ge]
  · rw [hsched0, hαMax_eq, hD0, hu0]
    have hsub : (252 : ℝ) / 2 ^ 70 ≤ dualObj b (dualVarsOfState (runCESPrefix b pb reqs 1)) -
        8 / 2 ^ 70 - 17 / (5 * 2 ^ 70) := by linarith [hD1_ge]
    have hinv : (1 / 49 : ℝ) < 1 / Real.log ((2 : ℝ) ^ 70) :=
      one_div_lt_one_div_of_lt hlog_pos log_two_pow_70_lt_49
    have hstep1 : (1 / 49 : ℝ) * (252 / 2 ^ 70) <
        (1 / Real.log ((2 : ℝ) ^ 70)) * (252 / 2 ^ 70) :=
      mul_lt_mul_of_pos_right hinv (by positivity)
    have hstep2 : (1 / Real.log ((2 : ℝ) ^ 70)) * (252 / 2 ^ 70) ≤
        (1 / Real.log ((2 : ℝ) ^ 70)) *
          (dualObj b (dualVarsOfState (runCESPrefix b pb reqs 1)) -
            8 / 2 ^ 70 - 17 / (5 * 2 ^ 70)) :=
      mul_le_mul_of_nonneg_left hsub (one_div_nonneg.mpr hlog_pos.le)
    linarith

/-- Coupled differential sign-reversal counterexample: when `pb.lC < pb.lD` and
`Real.log (6 * pb.uC / pb.lC) < Real.log (6 * pb.uE / pb.lE)`, at `y = 0`, `dy = 1` we have
`(chargePrice b pb y - dischargePrice b pb y) * dy < 0`, so setting
`α = max (Real.log (6 * pb.uE / pb.lE)) (Real.log (6 * pb.uC / pb.lC))` violates
`Optimization.HasCoupledDiffAllocPayment`. -/
theorem erratum3b_lemma5_sign_counterexample :
    let b : BatteryParams := ⟨1, 1, 1⟩
    let pb : PriceBounds := ⟨1, 4, 1, 2, 2, 4⟩
    let y : ℝ := 0
    let dy : ℝ := 1
    let α := max (Real.log (6 * pb.uE / pb.lE)) (Real.log (6 * pb.uC / pb.lC))
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧ pb.lC < pb.lD ∧
      Real.log (6 * pb.uC / pb.lC) < Real.log (6 * pb.uE / pb.lE) ∧
      (chargePrice b pb y - dischargePrice b pb y) * dy < 0 ∧
      ¬ Optimization.HasCoupledDiffAllocPayment (chargePrice b pb) (fun _ ↦ 0)
          (fun _ ↦ b.pChargeCap) (Optimization.expPostedPrice pb.lD pb.uD b.pDischargeCap)
          (fun _ ↦ 0) (fun _ ↦ b.pDischargeCap) α y (-y) dy (-dy) := by
  dsimp only
  set b : BatteryParams := ⟨1, 1, 1⟩
  set pb : PriceBounds := ⟨1, 4, 1, 2, 2, 4⟩
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpbPos : pb.PosOrder := (PriceBounds.posOrder_def pb).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpbRatio : pb.EqualPowerRatio := by rw [PriceBounds.equalPowerRatio_def]; norm_num [pb]
  have hlog : Real.log (6 * pb.uC / pb.lC) < Real.log (6 * pb.uE / pb.lE) := by
    rw [show 6 * pb.uC / pb.lC = 12 by norm_num [pb],
      show 6 * pb.uE / pb.lE = 24 by norm_num [pb]]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hc0 : chargePrice b pb 0 = 1 / 6 := chargePrice_zero hbPos hpbPos
  have hd0 : dischargePrice b pb 0 = 1 / 3 := by
    rw [dischargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hneg : (chargePrice b pb 0 - dischargePrice b pb 0) * 1 < 0 := by rw [hc0, hd0]; norm_num
  refine ⟨hbPos, hpbPos, hpbRatio, by norm_num [pb], hlog, hneg, ?_⟩
  rw [max_eq_left hlog.le]
  have hnot := Optimization.not_hasCoupledDiffAllocPayment_of_neg_gt_log
    (L₁ := pb.lC) (U₁ := pb.uC) (cap₁ := b.pChargeCap)
    (L₂ := pb.lD) (U₂ := pb.uD) (cap₂ := b.pDischargeCap)
    (α := Real.log (6 * pb.uE / pb.lE)) (ya := 0) (dya := 1)
    (fa' := fun _ ↦ 0) (faStar' := fun _ ↦ b.pChargeCap)
    (fb' := fun _ ↦ 0) (fbStar' := fun _ ↦ b.pDischargeCap)
    hpbPos.2.2.1 hpbPos.2.2.2.1 hbPos.2.1 hpbPos.2.2.2.2.1 hpbPos.2.2.2.2.2 hbPos.2.2
    hpbRatio hlog rfl rfl rfl rfl (by
      simpa only [chargePrice_def, dischargePrice_def, neg_zero] using hneg)
  rw [show chargePrice b pb = Optimization.expPostedPrice pb.lC pb.uC b.pChargeCap from
    funext (chargePrice_def b pb)]
  exact hnot

end Erratum3

/-! ### Erratum 4: Missing initial-dual hypothesis `D^0 ≤ (1 / 2) * OPT` -/

section Erratum4

/-- Large-battery CES instance (`b = ⟨1000, 1000, 1000⟩`, `N = 1`, `T = 2`): causal and
non-cancelling, satisfying all standing assumptions, exact valuation bounds,
`runCES = runCESGuarded`, `IsIntegerPrimalFeasible`, and `IsDualFeasible`, yet
`(1 / 2) * offlineOpt b reqs < dualObj b (dualVarsOfState (initCESState b pb))`. -/
theorem erratum4_ces_init_dual_counterexample :
    let b : BatteryParams := ⟨1000, 1000, 1000⟩
    let pb : PriceBounds := ⟨2, 6, 1, 6, 1, 6⟩
    let reqs : Fin 1 → StorageRequest 2 := singleSlotReqs2 (fun _ ↦ 1) (fun _ ↦ 6)
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 1) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 1000) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 1000) * b.pChargeCap)) ∧
      NonCancelling reqs ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      runCES b pb reqs = runCESGuarded b pb reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCES b pb reqs)) ∧
      IsDualFeasible reqs (dualVarsOfState (runCES b pb reqs)) ∧
      (1 / 2) * offlineOpt b reqs <
        dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 1 2)) := by
  dsimp only
  set b : BatteryParams := ⟨1000, 1000, 1000⟩
  set pb : PriceBounds := ⟨2, 6, 1, 6, 1, 6⟩
  set reqs : Fin 1 → StorageRequest 2 := singleSlotReqs2 (fun _ ↦ 1) (fun _ ↦ 6)
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpbPos : pb.PosOrder := (PriceBounds.posOrder_def pb).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpbRatio : pb.EqualPowerRatio := by rw [PriceBounds.equalPowerRatio_def]
  have hOptProp : ∀ (n : Fin 1) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
      (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 1000) * b.eCap) ∧
      (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 1000) * b.pChargeCap) := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq]
    refine ⟨singleSlotOpt2_isStrictPrefixEnergy 1 6, singleSlotOpt2_isCausal (by norm_num),
      fun t ↦ by fin_cases t <;> simp [singleSlotOpt2_def, b],
      fun t ↦ by fin_cases t <;> norm_num [singleSlotOpt2_def, b]⟩
  have hnc : NonCancelling reqs := singleSlotReqs2_nonCancelling _ _ (fun _ ↦ by norm_num)
  have hlE : pb.lE = capValuationLowerBound reqs :=
    (singleSlotReqs2_capValuationLowerBound _ _ (fun _ ↦ by norm_num) 2
      (fun _ ↦ by norm_num) 0 (by norm_num)).symm
  have huE : pb.uE = capValuationUpperBound reqs :=
    (singleSlotReqs2_capValuationUpperBound _ _ (fun _ ↦ by norm_num) 6
      (fun _ ↦ by norm_num) 0 (by norm_num)).symm
  have hlC : pb.lC = powerValuationLowerBound reqs :=
    (singleSlotReqs2_powerValuationLowerBound _ _ (fun _ ↦ by norm_num) 1
      (fun _ ↦ by norm_num) 0 (by norm_num)).symm
  have huC : pb.uC = powerValuationUpperBound reqs :=
    (singleSlotReqs2_powerValuationUpperBound _ _ (fun _ ↦ by norm_num) 6
      (fun _ ↦ by norm_num) 0 (by norm_num)).symm
  have hpE0 : energyPrice b pb 0 = 1 / 3 := by rw [energyPrice_zero hbPos hpbPos]; norm_num [pb]
  have hpC0 : chargePrice b pb 0 = 1 / 6 := chargePrice_zero hbPos hpbPos
  have hpD0 : dischargePrice b pb 0 = 1 / 6 := dischargePrice_zero hbPos hpbPos
  have hutil0 : scheduleUtility (initCESState b pb : OnlineCESState 1 2).pE
      (initCESState b pb : OnlineCESState 1 2).pC
      (initCESState b pb : OnlineCESState 1 2).pD (singleSlotOpt2 1 6) = 17 / 3 := by
    rw [scheduleUtility_def, singleSlotOpt2_schedulePrice]
    simp [hpE0, hpC0, hpD0, singleSlotOpt2_def]; norm_num
  have hrun1 : runCES b pb reqs = acceptOptionState b pb reqs (initCESState b pb) 0
      ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ := by
    rw [runCES_def, runCESPrefix_succ_of_lt b pb reqs (by omega), runCESPrefix_zero, stepCES_def]
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    rw [h0, singleSlotReqs2_bestOptionIdx?_pos _ _ 0 _ _ _ (by linarith [hutil0])]
  have hfeasRun : ∀ t : Fin 2, (runCES b pb reqs).yE t ≤ b.eCap ∧
      (runCES b pb reqs).yC t ≤ b.pChargeCap ∧ -b.pDischargeCap ≤ (runCES b pb reqs).yC t := by
    intro t
    rw [hrun1, acceptOptionState_yE, acceptOptionState_yC, initCESState_yE,
      initCESState_yC, singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]
    fin_cases t <;> norm_num [b]
  have heqGuarded : runCES b pb reqs = runCESGuarded b pb reqs :=
    runCES_eq_runCESGuarded_of_feasible hbPos.toNonneg pb hnc hfeasRun
  have hIntFeas : IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCES b pb reqs)) := by
    rw [heqGuarded]; exact isIntegerPrimalFeasible_runCESGuarded hbPos.toNonneg pb reqs
  have hoff_le : offlineOpt b reqs ≤ 6 := by
    refine offlineOpt_le_of_all_le hbPos.toNonneg fun x hx ↦ ?_
    rw [primalWelfare_def, Fin.sum_univ_one, singleSlotReqs2_sum_options]
    have hx0 := hx.2.1 0 ⟨0, by simp [reqs, singleSlotReqs2_def]⟩
    have hsum1 := hx.2.2.1 0; rw [singleSlotReqs2_sum_options] at hsum1
    rw [show ((reqs 0).optionAt ⟨0, by simp [reqs, singleSlotReqs2_def]⟩).valuation = 6 by
      rw [singleSlotReqs2_optionAt_eq, singleSlotOpt2_def]]; linarith
  have hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 1 2)) = 4000 / 3 := by
    rw [dualObj_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
      hpE0, hpC0, hpD0, b]; norm_num
  refine ⟨hbPos, hpbPos, hpbRatio, hOptProp, hnc, hlE, huE, hlC, huC, hlC, huC,
    heqGuarded, hIntFeas, isDualFeasible_runCES hbPos hpbPos hnc, by rw [hD0]; linarith⟩

/-- Telescoping sharpness counterexample: bridging
`Optimization.not_competitiveRatio_without_initDual_bound` and
`Optimization.oneStep_primal_dual_of_allocPayment` shows that the incremental step hypothesis
`∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n` with `P 0 = 0`, `1 ≤ α`, and
`OPT ≤ D N` does not yield `OPT ≤ (2 * α) * P N` without the hypothesis `D 0 ≤ (1 / 2) * OPT`. -/
theorem erratum4_abstract_telescoping_counterexample :
    ∃ (P D v pStep Δf u : ℕ → ℝ) (α OPT : ℝ) (N : ℕ),
      0 < N ∧ 0 < OPT ∧ 0 < P N ∧ 1 ≤ α ∧ P 0 = 0 ∧ OPT ≤ D N ∧
        (∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n) ∧
        (∀ n < N, 0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
          (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n) ∧
        α * P N + D 0 = OPT ∧ ¬ (OPT ≤ (2 * α) * P N) := by
  obtain ⟨P, D, v, pStep, Δf, u, α, OPT, N, hN, hOPTpos, hPN, hα, hP0, hOPT, hstep, hadd,
      hnot⟩ := Optimization.not_competitiveRatio_without_initDual_bound
  refine ⟨P, D, v, pStep, Δf, u, α, OPT, N, hN, hOPTpos, hPN, hα, hP0, hOPT, ?_, hstep, hadd, hnot⟩
  intro n hn; obtain ⟨hu, hv, hΔP, halloc⟩ := hstep n hn
  exact Optimization.oneStep_primal_dual_of_allocPayment hu hα hv hΔP halloc

end Erratum4

/-! ### Erratum 2: Unguarded capacity overshoot and guard-blocking loss -/

section Erratum2

private lemma singleSlotReqs2_step_util_pos {N : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {c v : Fin N → ℝ} {k : ℕ} (hk : k < N) (hb : b.Pos) (hpb : pb.PosOrder)
    {st : OnlineCESState N 2}
    (hpE : st.pE 0 = energyPrice b pb (st.yE 0))
    (hpC : ∀ t, st.pC t = chargePrice b pb (st.yC t))
    (hpD : ∀ t, st.pD t = dischargePrice b pb (st.yC t))
    (hyC0_le : st.yC 0 ≤ 1) (hyC1_ge : -1 ≤ st.yC 1) (yEmax : ℝ) (hyE_le : st.yE 0 ≤ yEmax)
    (hval : c ⟨k, hk⟩ *
      (energyPrice b pb yEmax + chargePrice b pb 1 + dischargePrice b pb (-1)) < v ⟨k, hk⟩)
    (hc_nonneg : 0 ≤ c ⟨k, hk⟩) :
    0 < scheduleUtility st.pE st.pC st.pD (singleSlotOpt2 (c ⟨k, hk⟩) (v ⟨k, hk⟩)) := by
  have hpE0_le : st.pE 0 ≤ energyPrice b pb yEmax := by
    rw [hpE]; exact energyPrice_mono hb hpb hyE_le
  have hpC0_le : st.pC 0 - st.pD 0 ≤ chargePrice b pb 1 := by
    rw [hpC 0, hpD 0]
    linarith [dischargePrice_pos b hpb (st.yC 0), chargePrice_mono hb hpb hyC0_le]
  have hpC1_le : -(st.pC 1 - st.pD 1) ≤ dischargePrice b pb (-1) := by
    rw [hpC 1, hpD 1]
    linarith [chargePrice_pos b hpb (st.yC 1), dischargePrice_antitone hb hpb hyC1_ge]
  have hsched : schedulePrice st.pE st.pC st.pD (singleSlotOpt2 (c ⟨k, hk⟩) (v ⟨k, hk⟩)) ≤
      c ⟨k, hk⟩ * (energyPrice b pb yEmax + chargePrice b pb 1 + dischargePrice b pb (-1)) := by
    rw [singleSlotOpt2_schedulePrice]; exact mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
  rw [scheduleUtility_def]
  change 0 < v ⟨k, hk⟩ - schedulePrice st.pE st.pC st.pD (singleSlotOpt2 (c ⟨k, hk⟩) (v ⟨k, hk⟩))
  linarith

private lemma singleSlotReqs2_stepCES_accept {N : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {c v : Fin N → ℝ} {k : ℕ} (hk : k < N) (hb : b.Pos) (hpb : pb.PosOrder)
    (hyC0_le : (runCESPrefix b pb (singleSlotReqs2 c v) k).yC 0 ≤ 1)
    (hyC1_ge : -1 ≤ (runCESPrefix b pb (singleSlotReqs2 c v) k).yC 1)
    (yEmax : ℝ) (hyE_le : (runCESPrefix b pb (singleSlotReqs2 c v) k).yE 0 ≤ yEmax)
    (hval : c ⟨k, hk⟩ *
      (energyPrice b pb yEmax + chargePrice b pb 1 + dischargePrice b pb (-1)) < v ⟨k, hk⟩)
    (hc_nonneg : 0 ≤ c ⟨k, hk⟩) :
    runCESPrefix b pb (singleSlotReqs2 c v) (k + 1) =
      acceptOptionState b pb (singleSlotReqs2 c v)
        (runCESPrefix b pb (singleSlotReqs2 c v) k) ⟨k, hk⟩
        ⟨0, by simp [singleSlotReqs2_def]⟩ := by
  set st := runCESPrefix b pb (singleSlotReqs2 c v) k
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, _⟩ :=
    isStateConsistent_runCESPrefix b pb (singleSlotReqs2 c v) k
  have hutil_pos := singleSlotReqs2_step_util_pos hk hb hpb (hpE 0) hpC hpD
    hyC0_le hyC1_ge yEmax hyE_le hval hc_nonneg
  rw [runCESPrefix_succ_of_lt b pb (singleSlotReqs2 c v) hk, stepCES_def,
    singleSlotReqs2_bestOptionIdx?_pos c v ⟨k, hk⟩ st.pE st.pC st.pD hutil_pos]

private lemma singleSlotReqs2_stepCESGuarded_accept {N : ℕ} {b : BatteryParams} {pb : PriceBounds}
    {c v : Fin N → ℝ} {k : ℕ} (hk : k < N) (hb : b.Pos) (hpb : pb.PosOrder)
    (hyE0 : (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yE 0 + c ⟨k, hk⟩ ≤ b.eCap)
    (hyE1 : (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yE 1 ≤ b.eCap)
    (hyC0_le : (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 0 ≤ 1)
    (hyC1_ge : -1 ≤ (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 1)
    (hC0_cap :
      (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 0 + c ⟨k, hk⟩ ≤ b.pChargeCap)
    (hC0_dis :
      -b.pDischargeCap ≤ (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 0 + c ⟨k, hk⟩)
    (hC1_cap :
      (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 1 - c ⟨k, hk⟩ ≤ b.pChargeCap)
    (hC1_dis :
      -b.pDischargeCap ≤ (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yC 1 - c ⟨k, hk⟩)
    (yEmax : ℝ) (hyE_le : (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k).yE 0 ≤ yEmax)
    (hval : c ⟨k, hk⟩ *
      (energyPrice b pb yEmax + chargePrice b pb 1 + dischargePrice b pb (-1)) < v ⟨k, hk⟩)
    (hc_nonneg : 0 ≤ c ⟨k, hk⟩) :
    runCESGuardedPrefix b pb (singleSlotReqs2 c v) (k + 1) =
      acceptOptionState b pb (singleSlotReqs2 c v)
        (runCESGuardedPrefix b pb (singleSlotReqs2 c v) k) ⟨k, hk⟩
        ⟨0, by simp [singleSlotReqs2_def]⟩ := by
  set st := runCESGuardedPrefix b pb (singleSlotReqs2 c v) k
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, _⟩ :=
    isStateConsistent_runCESGuardedPrefix b pb (singleSlotReqs2 c v) k
  have hutil_pos := singleSlotReqs2_step_util_pos hk hb hpb (hpE 0) hpC hpD
    hyC0_le hyC1_ge yEmax hyE_le hval hc_nonneg
  have hfeas : IsStepFeasible b st.yE st.yC (singleSlotOpt2 (c ⟨k, hk⟩) (v ⟨k, hk⟩)) := by
    rw [isStepFeasible_def]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;> fin_cases t
    · simpa [singleSlotOpt2_def] using hyE0
    · simpa [singleSlotOpt2_def] using hyE1
    · simpa [singleSlotOpt2_def] using hC0_cap
    · simpa [singleSlotOpt2_def, sub_eq_add_neg] using hC1_cap
    · simpa [singleSlotOpt2_def] using hC0_dis
    · simpa [singleSlotOpt2_def, sub_eq_add_neg] using hC1_dis
  rw [runCESGuardedPrefix_succ_of_lt b pb (singleSlotReqs2 c v) hk, stepCESGuarded_def,
    singleSlotReqs2_bestFeasibleOptionIdx?_pos b c v ⟨k, hk⟩ st.yE st.yC st.pE st.pC st.pD
      hfeas hutil_pos]

/-- Unguarded capacity-overshoot counterexample: on a causal, non-cancelling `N = 12`, `T = 2`
instance where every request uses at most `(1 / 10) * b.eCap`, `pb` matches the exact valuation
bounds, and `D^0 ≤ (1 / 2) * offlineOpt`, the unguarded algorithm `runCES` accepts all `12`
requests and reaches `yE 0 = 21 / 20 > 1 = b.eCap`, violating integer primal feasibility. -/
theorem erratum2_unguarded_overshoot_counterexample :
    let b : BatteryParams := ⟨1, 10, 10⟩
    let pb : PriceBounds := ⟨6 / 2 ^ 20, 1, 3 / 2 ^ 20, 1, 3 / 2 ^ 20, 1⟩
    let c : Fin 12 → ℝ := fun n ↦
      if n.1 < 10 then 9 / 100 else if n.1 = 10 then 5 / 100 else 1 / 10
    let v : Fin 12 → ℝ := fun n ↦
      if n.1 = 0 then (18 / 2 ^ 20) * (9 / 100) else c n
    let reqs : Fin 12 → StorageRequest 2 := singleSlotReqs2 c v
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 12) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 10) * b.pChargeCap)) ∧
      NonCancelling reqs ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 12 2)) ≤
        (1 / 2) * offlineOpt b reqs ∧
      b.eCap < (runCES b pb reqs).yE 0 ∧
      ¬ IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCES b pb reqs)) := by
  dsimp only
  set b : BatteryParams := ⟨1, 10, 10⟩
  set pb : PriceBounds := ⟨6 / 2 ^ 20, 1, 3 / 2 ^ 20, 1, 3 / 2 ^ 20, 1⟩
  set c : Fin 12 → ℝ := fun n ↦
    if n.1 < 10 then 9 / 100 else if n.1 = 10 then 5 / 100 else 1 / 10
  set v : Fin 12 → ℝ := fun n ↦ if n.1 = 0 then (18 / 2 ^ 20) * (9 / 100) else c n
  set reqs : Fin 12 → StorageRequest 2 := singleSlotReqs2 c v
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpbPos : pb.PosOrder := (PriceBounds.posOrder_def pb).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpbRatio : pb.EqualPowerRatio := by rw [PriceBounds.equalPowerRatio_def]
  have hc_pos : ∀ n : Fin 12, 0 < c n := fun n ↦ by fin_cases n <;> norm_num [c]
  have hOptProp : ∀ (n : Fin 12) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
      (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
      (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 10) * b.pChargeCap) := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq]
    refine ⟨singleSlotOpt2_isStrictPrefixEnergy _ _, singleSlotOpt2_isCausal (hc_pos n).le,
      fun t ↦ by fin_cases t <;> [fin_cases n; skip] <;> norm_num [singleSlotOpt2_def, c, b],
      fun t ↦ by fin_cases t <;> fin_cases n <;> norm_num [singleSlotOpt2_def, c, b]⟩
  have hnc : NonCancelling reqs := singleSlotReqs2_nonCancelling _ _ (fun n ↦ (hc_pos n).le)
  have hlE : pb.lE = capValuationLowerBound reqs :=
    (singleSlotReqs2_capValuationLowerBound c v hc_pos (6 / 2 ^ 20)
      (fun n ↦ by fin_cases n <;> norm_num [c, v]) 0 (by norm_num [c, v])).symm
  have huE : pb.uE = capValuationUpperBound reqs :=
    (singleSlotReqs2_capValuationUpperBound c v hc_pos 1
      (fun n ↦ by fin_cases n <;> norm_num [c, v]) ⟨1, by decide⟩ (by norm_num [c, v])).symm
  have hlC : pb.lC = powerValuationLowerBound reqs :=
    (singleSlotReqs2_powerValuationLowerBound c v hc_pos (3 / 2 ^ 20)
      (fun n ↦ by fin_cases n <;> norm_num [c, v]) 0 (by norm_num [c, v])).symm
  have huC : pb.uC = powerValuationUpperBound reqs :=
    (singleSlotReqs2_powerValuationUpperBound c v hc_pos 1
      (fun n ↦ by fin_cases n <;> norm_num [c, v]) ⟨1, by decide⟩ (by norm_num [c, v])).symm
  have hpE0 : energyPrice b pb 0 = 1 / 2 ^ 20 := by
    rw [energyPrice_zero hbPos hpbPos]; norm_num [pb]
  have hpC0 : chargePrice b pb 0 = 1 / 2 ^ 21 := by
    rw [chargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpD0 : dischargePrice b pb 0 = 1 / 2 ^ 21 := by
    rw [dischargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpE95 : energyPrice b pb (95 / 100) = 1 / 2 := by
    rw [energyPrice_def]
    simpa using (expPostedPrice_twoPow_exact (L := pb.lE) (U := pb.uE) (cap := b.eCap)
      (y := 95 / 100) (a := 1) (e := 20) (m := -20) (n := 19)
      (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hpC1_le : chargePrice b pb 1 ≤ 8 / 2 ^ 21 := by
    rw [chargePrice_def]
    exact (expPostedPrice_twoPow_le (L := pb.lC) (U := pb.uC) (cap := b.pChargeCap)
      (y := 1) (a := 1) (e := 21) (m := -21) (n := 3)
      (by norm_num) (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hpDm1_le : dischargePrice b pb (-1) ≤ 8 / 2 ^ 21 := by
    rw [dischargePrice_def]
    exact (expPostedPrice_twoPow_le (L := pb.lD) (U := pb.uD) (cap := b.pDischargeCap)
      (y := -(-1)) (a := 1) (e := 21) (m := -21) (n := 3)
      (by norm_num) (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hstep0 : runCESPrefix b pb reqs 1 = acceptOptionState b pb reqs (initCESState b pb) 0
      ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ := by
    have hutil0 : 0 < scheduleUtility (initCESState b pb : OnlineCESState 12 2).pE
        (initCESState b pb : OnlineCESState 12 2).pC
        (initCESState b pb : OnlineCESState 12 2).pD (singleSlotOpt2 (c 0) (v 0)) := by
      rw [scheduleUtility_def, singleSlotOpt2_schedulePrice]
      simp [hpE0, hpC0, hpD0, singleSlotOpt2_def, c, v]; norm_num
    rw [runCESPrefix_succ_of_lt b pb reqs (by omega), runCESPrefix_zero, stepCES_def]
    have h0 : (⟨0, by omega⟩ : Fin 12) = 0 := rfl
    rw [h0, singleSlotReqs2_bestOptionIdx?_pos c v 0 _ _ _ hutil0]
  have hprefix10 : ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      (runCESPrefix b pb reqs k).yE 0 = (k : ℝ) * (9 / 100) ∧
      (runCESPrefix b pb reqs k).yC 0 = (k : ℝ) * (9 / 100) ∧
      (runCESPrefix b pb reqs k).yC 1 = -((k : ℝ) * (9 / 100)) := by
    intro k hk1 hk10
    induction k, hk1 using Nat.le_induction with
    | base =>
      rw [hstep0]
      have heq := singleSlotReqs2_accept_eq b pb c v (initCESState b pb : OnlineCESState 12 2) 0
      dsimp only at heq; rw [heq.1, heq.2.2.1, heq.2.2.2.1]; simp [c]
    | succ m hm1 ih =>
      obtain ⟨hyE0, hyC0, hyC1⟩ := ih (by omega)
      have hc_m : c ⟨m, by omega⟩ = 9 / 100 := by simp [c, show m < 10 by omega]
      have hv_m : v ⟨m, by omega⟩ = 9 / 100 := by simp [v, show m ≠ 0 by omega, hc_m]
      have hm_le9 : (m : ℝ) ≤ 9 := by exact_mod_cast (by omega : m ≤ 9)
      have hacc := singleSlotReqs2_stepCES_accept (b := b) (pb := pb) (c := c) (v := v)
        (k := m) (by omega) hbPos hpbPos (by rw [hyC0]; linarith) (by rw [hyC1]; linarith)
        (95 / 100) (by rw [hyE0]; linarith)
        (by rw [hc_m, hv_m, hpE95]; linarith [hpC1_le, hpDm1_le]) (by rw [hc_m]; norm_num)
      change runCESPrefix b pb reqs (m + 1) = _ at hacc; rw [hacc]
      have heq := singleSlotReqs2_accept_eq b pb c v
        (runCESPrefix b pb (singleSlotReqs2 c v) m) ⟨m, by omega⟩
      dsimp only at heq; rw [heq.1, heq.2.2.1, heq.2.2.2.1, hyE0, hyC0, hyC1, hc_m]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
  have h10 := hprefix10 10 (by omega) le_rfl
  have hstep11 : runCESPrefix b pb reqs 11 =
      acceptOptionState b pb reqs (runCESPrefix b pb reqs 10) ⟨10, by omega⟩
        ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ :=
    singleSlotReqs2_stepCES_accept (b := b) (pb := pb) (c := c) (v := v) (k := 10) (by omega)
      hbPos hpbPos (by rw [h10.2.1]; norm_num) (by rw [h10.2.2]; norm_num) (95 / 100)
      (by rw [h10.1]; norm_num) (by simp [c, v, hpE95]; linarith [hpC1_le, hpDm1_le])
      (by simp [c]; norm_num)
  have h11 : (runCESPrefix b pb reqs 11).yE 0 = 95 / 100 ∧
      (runCESPrefix b pb reqs 11).yC 0 = 95 / 100 ∧
      (runCESPrefix b pb reqs 11).yC 1 = -(95 / 100) := by
    rw [hstep11]
    have heq := singleSlotReqs2_accept_eq b pb c v
      (runCESPrefix b pb (singleSlotReqs2 c v) 10) ⟨10, by omega⟩
    dsimp only at heq; rw [heq.1, heq.2.2.1, heq.2.2.2.1, h10.1, h10.2.1, h10.2.2]
    simp [c]; norm_num
  have hstep12 : runCESPrefix b pb reqs 12 =
      acceptOptionState b pb reqs (runCESPrefix b pb reqs 11) ⟨11, by omega⟩
        ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ :=
    singleSlotReqs2_stepCES_accept (b := b) (pb := pb) (c := c) (v := v) (k := 11) (by omega)
      hbPos hpbPos (by rw [h11.2.1]; norm_num) (by rw [h11.2.2]; norm_num) (95 / 100)
      h11.1.le (by simp [c, v, hpE95]; linarith [hpC1_le, hpDm1_le]) (by simp [c])
  have hyE_final : (runCES b pb reqs).yE 0 = 21 / 20 := by
    rw [runCES_def, hstep12]
    have heq := singleSlotReqs2_accept_eq b pb c v
      (runCESPrefix b pb (singleSlotReqs2 c v) 11) ⟨11, by omega⟩
    dsimp only at heq; rw [heq.1, h11.1]; simp [c]; norm_num
  have hnotFeas : ¬ IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCES b pb reqs)) := by
    intro hfeas; have hE := hfeas.2.2.2.1 0
    rw [← congrFun (isStateConsistent_runCES b pb reqs).1 0, hyE_final] at hE; norm_num [b] at hE
  have hoff_ge : 86 / 100 ≤ offlineOpt b reqs := by
    let pick : Fin 12 → Bool := fun n ↦ decide (1 ≤ n.1 ∧ n.1 ≤ 10)
    have hpick := singleSlotReqs2_bool_feasible hbPos.toNonneg c v (fun n ↦ (hc_pos n).le) pick
      (by simp [pick, c, Fin.sum_univ_succ]; norm_num [b])
      (by simp [pick, c, Fin.sum_univ_succ]; norm_num [b])
      (by simp [pick, c, Fin.sum_univ_succ]; norm_num [b])
    rw [← show ∑ n : Fin 12, (if pick n then v n else 0) = 86 / 100 by
        simp [pick, v, c, Fin.sum_univ_succ]; norm_num, ← hpick.2]
    exact primalWelfare_le_offlineOpt hpick.1
  have hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 12 2)) =
      22 / 2 ^ 20 := by
    rw [dualObj_def, Fin.sum_univ_two]
    simp [dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD, hpE0, hpC0, hpD0, b]; norm_num
  refine ⟨hbPos, hpbPos, hpbRatio, hOptProp, hnc, hlE, huE, hlC, huC, hlC, huC,
    by rw [hD0]; linarith, by rw [hyE_final]; norm_num [b], hnotFeas⟩

/-- Hard-guard blocking witness without headroom: on a causal, non-cancelling `N = 21`, `T = 2`
instance with `b = ⟨1, 100, 100⟩` where every request uses at most `(1 / 10) * b.eCap`, `pb`
matches the exact valuation bounds, and `D^0 ≤ (1 / 2) * offlineOpt`, `runCESGuarded` remains
integer primal-feasible (`yE 0 = 91 / 100`), yet blocks all `10` high-value `(1 / 10)`-sized
requests (`11..20`), violating both `IsDualFeasible` and the logarithmic competitive ratio. -/
theorem erratum2_guarded_blocking_witness :
    let b : BatteryParams := ⟨1, 100, 100⟩
    let pb : PriceBounds := ⟨6 / 2 ^ 100, 1, 3 / 2 ^ 100, 1, 3 / 2 ^ 100, 1⟩
    let c : Fin 21 → ℝ := fun n ↦
      if n.1 < 10 then 9 / 100 else if n.1 = 10 then 1 / 100 else 1 / 10
    let v : Fin 21 → ℝ := fun n ↦
      if n.1 = 0 then (18 / 2 ^ 100) * (9 / 100)
      else if n.1 ≤ 10 then c n / 512
      else c n
    let reqs : Fin 21 → StorageRequest 2 := singleSlotReqs2 c v
    let st := runCESGuarded b pb reqs
    let α := max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC))
    b.Pos ∧ pb.PosOrder ∧ pb.EqualPowerRatio ∧
      (∀ (n : Fin 21) (s : Fin (reqs n).options.length),
        ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
        (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
        (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 1000) * b.pChargeCap)) ∧
      NonCancelling reqs ∧
      pb.lE = capValuationLowerBound reqs ∧ pb.uE = capValuationUpperBound reqs ∧
      pb.lC = powerValuationLowerBound reqs ∧ pb.uC = powerValuationUpperBound reqs ∧
      pb.lD = powerValuationLowerBound reqs ∧ pb.uD = powerValuationUpperBound reqs ∧
      dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 21 2)) ≤
        (1 / 2) * offlineOpt b reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs st) ∧
      9 / 10 < st.yE 0 ∧ st.yE 0 ≤ b.eCap ∧
      ¬ IsDualFeasible reqs (dualVarsOfState st) ∧
      α * st.welfare < offlineOpt b reqs := by
  dsimp only
  set b : BatteryParams := ⟨1, 100, 100⟩
  set pb : PriceBounds := ⟨6 / 2 ^ 100, 1, 3 / 2 ^ 100, 1, 3 / 2 ^ 100, 1⟩
  set c : Fin 21 → ℝ := fun n ↦
    if n.1 < 10 then 9 / 100 else if n.1 = 10 then 1 / 100 else 1 / 10
  set v : Fin 21 → ℝ := fun n ↦
    if n.1 = 0 then (18 / 2 ^ 100) * (9 / 100) else if n.1 ≤ 10 then c n / 512 else c n
  set reqs : Fin 21 → StorageRequest 2 := singleSlotReqs2 c v
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hpbPos : pb.PosOrder := (PriceBounds.posOrder_def pb).mpr
    ⟨by positivity, by norm_num, by positivity, by norm_num, by positivity, by norm_num⟩
  have hpbRatio : pb.EqualPowerRatio := by rw [PriceBounds.equalPowerRatio_def]
  have hc_pos : ∀ n : Fin 21, 0 < c n := fun n ↦ by dsimp [c]; split_ifs <;> norm_num
  have hc_le : ∀ n : Fin 21, c n ≤ 1 / 10 := fun n ↦ by dsimp [c]; split_ifs <;> norm_num
  have hOptProp : ∀ (n : Fin 21) (s : Fin (reqs n).options.length),
      ((reqs n).optionAt s).IsStrictPrefixEnergy ∧ ((reqs n).optionAt s).IsCausal ∧
      (∀ t, ((reqs n).optionAt s).capProfile t ≤ (1 / 10) * b.eCap) ∧
      (∀ t, |((reqs n).optionAt s).chargeProfile t| ≤ (1 / 1000) * b.pChargeCap) := fun n s ↦ by
    rw [singleSlotReqs2_optionAt_eq]
    refine ⟨singleSlotOpt2_isStrictPrefixEnergy _ _, singleSlotOpt2_isCausal (hc_pos n).le,
      fun t ↦ by fin_cases t <;> [simpa [singleSlotOpt2_def, b] using hc_le n;
        norm_num [singleSlotOpt2_def, b]],
      fun t ↦ by fin_cases t <;> simpa [singleSlotOpt2_def, abs_of_pos (hc_pos n), b] using
        (hc_le n).trans (by norm_num)⟩
  have hnc : NonCancelling reqs := singleSlotReqs2_nonCancelling _ _ (fun n ↦ (hc_pos n).le)
  have h2_14 : (2 : ℝ) ^ 14 ≤ 2 ^ 99 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2_5 : (2 : ℝ) ^ 5 ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hv_le_one : ∀ n : Fin 21, v n / c n ≤ 1 := fun n ↦ by
    have hcn := hc_pos n
    by_cases hn0 : n.1 = 0
    · simp only [v, hn0, ↓reduceIte, show c n = 9 / 100 by simp [c, hn0]]
      calc (18 : ℝ) / 2 ^ 100 * (9 / 100) / (9 / 100) = 18 / 2 ^ 100 := by ring
        _ ≤ 1 := by linarith
    · by_cases hn10 : n.1 ≤ 10
      · simp only [v, hn0, ↓reduceIte, hn10]
        rw [show c n / 512 / c n = 1 / 512 by field_simp [hcn.ne']]; norm_num
      · simp only [v, hn0, ↓reduceIte, hn10]; exact (div_self hcn.ne').le
  have hlE : pb.lE = capValuationLowerBound reqs :=
    (singleSlotReqs2_capValuationLowerBound c v hc_pos (6 / 2 ^ 100) (fun n ↦ by
      have hcn := hc_pos n
      by_cases hn0 : n.1 = 0
      · simp only [v, hn0, ↓reduceIte, show c n = 9 / 100 by simp [c, hn0]]; norm_num
      · by_cases hn10 : n.1 ≤ 10
        · simp only [v, hn0, ↓reduceIte, hn10]
          rw [show c n / 512 / (3 * c n) = 1 / 1536 by field_simp [hcn.ne']; norm_num]; linarith
        · simp only [v, hn0, ↓reduceIte, hn10]
          rw [show c n / (3 * c n) = 1 / 3 by field_simp [hcn.ne']]; linarith)
      0 (by simp [c, v]; ring)).symm
  have huE : pb.uE = capValuationUpperBound reqs :=
    (singleSlotReqs2_capValuationUpperBound c v hc_pos 1 hv_le_one ⟨11, by omega⟩
      (by simp [c, v])).symm
  have hlC : pb.lC = powerValuationLowerBound reqs :=
    (singleSlotReqs2_powerValuationLowerBound c v hc_pos (3 / 2 ^ 100) (fun n ↦ by
      have hcn := hc_pos n
      by_cases hn0 : n.1 = 0
      · simp only [v, hn0, ↓reduceIte, show c n = 9 / 100 by simp [c, hn0]]; norm_num
      · by_cases hn10 : n.1 ≤ 10
        · simp only [v, hn0, ↓reduceIte, hn10]
          rw [show c n / 512 / (6 * c n) = 1 / 3072 by field_simp [hcn.ne']; norm_num]; linarith
        · simp only [v, hn0, ↓reduceIte, hn10]
          rw [show c n / (6 * c n) = 1 / 6 by field_simp [hcn.ne']]; linarith)
      0 (by simp [c, v]; ring)).symm
  have huC : pb.uC = powerValuationUpperBound reqs :=
    (singleSlotReqs2_powerValuationUpperBound c v hc_pos 1 hv_le_one ⟨11, by omega⟩
      (by simp [c, v])).symm
  have hpE0 : energyPrice b pb 0 = 1 / 2 ^ 100 := by
    rw [energyPrice_zero hbPos hpbPos]; norm_num [pb]
  have hpC0 : chargePrice b pb 0 = 1 / 2 ^ 101 := by
    rw [chargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpD0 : dischargePrice b pb 0 = 1 / 2 ^ 101 := by
    rw [dischargePrice_zero hbPos hpbPos]; norm_num [pb]
  have hpE90 : energyPrice b pb (90 / 100) = 1 / 1024 := by
    rw [energyPrice_def]
    simpa using (expPostedPrice_twoPow_exact (L := pb.lE) (U := pb.uE) (cap := b.eCap)
      (y := 90 / 100) (a := 1) (e := 100) (m := -100) (n := 90)
      (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hpE95 : energyPrice b pb (95 / 100) = 1 / 32 := by
    rw [energyPrice_def]
    simpa using (expPostedPrice_twoPow_exact (L := pb.lE) (U := pb.uE) (cap := b.eCap)
      (y := 95 / 100) (a := 1) (e := 100) (m := -100) (n := 95)
      (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hpC1_le : chargePrice b pb 1 ≤ 1 / 2 ^ 99 := by
    rw [chargePrice_def]
    exact (expPostedPrice_twoPow_le (L := pb.lC) (U := pb.uC) (cap := b.pChargeCap)
      (y := 1) (a := 1) (e := 101) (m := -101) (n := 2)
      (by norm_num) (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hpDm1_le : dischargePrice b pb (-1) ≤ 1 / 2 ^ 99 := by
    rw [dischargePrice_def]
    exact (expPostedPrice_twoPow_le (L := pb.lD) (U := pb.uD) (cap := b.pDischargeCap)
      (y := -(-1)) (a := 1) (e := 101) (m := -101) (n := 2)
      (by norm_num) (by norm_num [pb]) (by norm_num [pb]) (by norm_num [b])).trans (by norm_num)
  have hstep0 : runCESGuardedPrefix b pb reqs 1 = acceptOptionState b pb reqs (initCESState b pb) 0
      ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ := by
    have hutil0 : 0 < scheduleUtility (initCESState b pb : OnlineCESState 21 2).pE
        (initCESState b pb : OnlineCESState 21 2).pC
        (initCESState b pb : OnlineCESState 21 2).pD (singleSlotOpt2 (c 0) (v 0)) := by
      rw [scheduleUtility_def, singleSlotOpt2_schedulePrice]
      simp [hpE0, hpC0, hpD0, singleSlotOpt2_def, c, v]; norm_num
    have hfeas0 : IsStepFeasible b (initCESState b pb : OnlineCESState 21 2).yE
        (initCESState b pb : OnlineCESState 21 2).yC (singleSlotOpt2 (c 0) (v 0)) := by
      rw [isStepFeasible_def]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;> fin_cases t <;>
        simp [singleSlotOpt2_def, c, b] <;> norm_num
    rw [runCESGuardedPrefix_succ_of_lt b pb reqs (by omega), runCESGuardedPrefix_zero,
      stepCESGuarded_def]
    have h0 : (⟨0, by omega⟩ : Fin 21) = 0 := rfl
    rw [h0, singleSlotReqs2_bestFeasibleOptionIdx?_pos b c v 0 _ _ _ _ _ hfeas0 hutil0]
  have hprefix10 : ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      (runCESGuardedPrefix b pb reqs k).yE 0 = (k : ℝ) * (9 / 100) ∧
      (runCESGuardedPrefix b pb reqs k).yE 1 = 0 ∧
      (runCESGuardedPrefix b pb reqs k).yC 0 = (k : ℝ) * (9 / 100) ∧
      (runCESGuardedPrefix b pb reqs k).yC 1 = -((k : ℝ) * (9 / 100)) ∧
      (runCESGuardedPrefix b pb reqs k).welfare =
        (18 / 2 ^ 100) * (9 / 100) + ((k - 1 : ℕ) : ℝ) * ((9 / 100) / 512) := by
    intro k hk1 hk10
    induction k, hk1 using Nat.le_induction with
    | base =>
      rw [hstep0]
      have heq := singleSlotReqs2_accept_eq b pb c v (initCESState b pb : OnlineCESState 21 2) 0
      dsimp only at heq; rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2]; simp [c, v]
    | succ m hm1 ih =>
      obtain ⟨hyE0, hyE1, hyC0, hyC1, hw⟩ := ih (by omega)
      have hc_m : c ⟨m, by omega⟩ = 9 / 100 := by simp [c, show m < 10 by omega]
      have hv_m : v ⟨m, by omega⟩ = (9 / 100) / 512 := by
        simp [v, show m ≠ 0 by omega, show m ≤ 10 by omega, hc_m]
      have hm_le9 : (m : ℝ) ≤ 9 := by exact_mod_cast (by omega : m ≤ 9)
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hacc := singleSlotReqs2_stepCESGuarded_accept (b := b) (pb := pb) (c := c) (v := v)
        (k := m) (by omega) hbPos hpbPos
        (by rw [hyE0, hc_m]; norm_num [b]; linarith) (by rw [hyE1]; norm_num [b])
        (by rw [hyC0]; linarith) (by rw [hyC1]; linarith)
        (by rw [hyC0, hc_m]; norm_num [b]; linarith) (by rw [hyC0, hc_m]; norm_num [b]; linarith)
        (by rw [hyC1, hc_m]; norm_num [b]; linarith) (by rw [hyC1, hc_m]; norm_num [b]; linarith)
        (90 / 100) (by rw [hyE0]; linarith)
        (by rw [hc_m, hv_m, hpE90]; linarith [hpC1_le, hpDm1_le]) (by rw [hc_m]; norm_num)
      change runCESGuardedPrefix b pb reqs (m + 1) = _ at hacc; rw [hacc]
      have heq := singleSlotReqs2_accept_eq b pb c v
        (runCESGuardedPrefix b pb (singleSlotReqs2 c v) m) ⟨m, by omega⟩
      dsimp only at heq
      rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2, hyE0, hyE1, hyC0, hyC1, hw,
        hc_m, hv_m]
      refine ⟨?_, rfl, ?_, ?_, ?_⟩ <;> [push_cast; push_cast; push_cast;
        (rw [show m + 1 - 1 = (m - 1) + 1 by omega]; push_cast)] <;> ring
  have h10 := hprefix10 10 (by omega) le_rfl
  have hstep11 : runCESGuardedPrefix b pb reqs 11 =
      acceptOptionState b pb reqs (runCESGuardedPrefix b pb reqs 10) ⟨10, by omega⟩
        ⟨0, by simp [reqs, singleSlotReqs2_def]⟩ := by
    have hc10 : c ⟨10, by omega⟩ = 1 / 100 := by simp [c]
    have hv10 : v ⟨10, by omega⟩ = (1 / 100) / 512 := by simp [v]; norm_num [c]
    exact singleSlotReqs2_stepCESGuarded_accept (b := b) (pb := pb) (c := c) (v := v) (k := 10)
      (by omega) hbPos hpbPos (by rw [h10.1, hc10]; norm_num [b]) (by rw [h10.2.1]; norm_num [b])
      (by rw [h10.2.2.1]; norm_num) (by rw [h10.2.2.2.1]; norm_num)
      (by rw [h10.2.2.1, hc10]; norm_num [b]) (by rw [h10.2.2.1, hc10]; norm_num [b])
      (by rw [h10.2.2.2.1, hc10]; norm_num [b]) (by rw [h10.2.2.2.1, hc10]; norm_num [b])
      (90 / 100) (by rw [h10.1]; norm_num)
      (by rw [hc10, hv10, hpE90]; linarith [hpC1_le, hpDm1_le]) (by rw [hc10]; norm_num)
  have h11 : (runCESGuardedPrefix b pb reqs 11).yE 0 = 91 / 100 ∧
      (runCESGuardedPrefix b pb reqs 11).yC 0 = 91 / 100 ∧
      (runCESGuardedPrefix b pb reqs 11).yC 1 = -(91 / 100) ∧
      (runCESGuardedPrefix b pb reqs 11).welfare =
        (18 / 2 ^ 100) * (9 / 100) + 9 * ((9 / 100) / 512) + (1 / 100) / 512 := by
    rw [hstep11]
    have heq := singleSlotReqs2_accept_eq b pb c v
      (runCESGuardedPrefix b pb (singleSlotReqs2 c v) 10) ⟨10, by omega⟩
    dsimp only at heq
    rw [heq.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2, h10.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2]
    simp only [c, v]; norm_num
  have htail : ∀ k : ℕ, 11 ≤ k → k ≤ 21 →
      (runCESGuardedPrefix b pb reqs k).yE 0 = 91 / 100 ∧
      (runCESGuardedPrefix b pb reqs k).yC 0 = 91 / 100 ∧
      (runCESGuardedPrefix b pb reqs k).yC 1 = -(91 / 100) ∧
      (runCESGuardedPrefix b pb reqs k).welfare = (runCESGuardedPrefix b pb reqs 11).welfare ∧
      (runCESGuardedPrefix b pb reqs k).u 11 = 0 := by
    intro k hk11 hk21
    induction k, hk11 using Nat.le_induction with
    | base =>
      exact ⟨h11.1, h11.2.1, h11.2.2.1, rfl,
        ((isStateConsistent_runCESGuardedPrefix b pb reqs 11).2.2.2.2.2.2.1 11 le_rfl).2⟩
    | succ m hm11 ih =>
      have hm_lt : m < 21 := by omega
      obtain ⟨hyE0, hyC0, hyC1, hw, hu11⟩ := ih (by omega)
      have hc_m : c ⟨m, hm_lt⟩ = 1 / 10 := by
        simp [c, show ¬ (m < 10) by omega, show m ≠ 10 by omega]
      have hinfeas : ¬ IsStepFeasible b (runCESGuardedPrefix b pb reqs m).yE
          (runCESGuardedPrefix b pb reqs m).yC (singleSlotOpt2 (c ⟨m, hm_lt⟩) (v ⟨m, hm_lt⟩)) := by
        intro hfeas; have h0 := hfeas.1 0
        simp only [singleSlotOpt2_def, Fin.val_zero, ↓reduceIte] at h0
        rw [hyE0, hc_m] at h0; norm_num [b] at h0
      rw [runCESGuardedPrefix_succ_of_lt b pb reqs hm_lt, stepCESGuarded_def,
        show bestFeasibleOptionIdx? b (reqs ⟨m, hm_lt⟩)
          (runCESGuardedPrefix b pb reqs m).yE (runCESGuardedPrefix b pb reqs m).yC
          (runCESGuardedPrefix b pb reqs m).pE (runCESGuardedPrefix b pb reqs m).pC
          (runCESGuardedPrefix b pb reqs m).pD = none from
          singleSlotReqs2_bestFeasibleOptionIdx?_infeasible b c v ⟨m, hm_lt⟩ _ _ _ _ _ hinfeas]
      refine ⟨hyE0, hyC0, hyC1, hw, ?_⟩
      simp only [rejectOptionState_u]
      by_cases hm11' : m = 11
      · subst hm11'; simp
      · rw [Function.update_of_ne (fun h ↦ hm11' (Fin.ext_iff.mp h).symm), hu11]
  have hfinal := htail 21 (by omega) le_rfl
  have hoff_ge : 1 ≤ offlineOpt b reqs := by
    let pick : Fin 21 → Bool := fun n ↦ decide (11 ≤ n.1)
    have hcard : (Finset.univ.filter (fun n : Fin 21 ↦ 11 ≤ n.1)).card = 10 := by decide
    have hsumC : ∑ n : Fin 21, (if pick n then c n else 0) = 1 := by
      have hcongr : ∑ n : Fin 21, (if pick n then c n else 0) =
          ∑ n : Fin 21, (if 11 ≤ n.1 then (1 / 10 : ℝ) else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by
          by_cases hn : 11 ≤ n.1
          · simp [pick, hn, c, show ¬ (n.1 < 10) by omega, show n.1 ≠ 10 by omega]
          · simp [pick, hn]
      rw [hcongr, ← Finset.sum_filter]; simp [hcard]
    have hpick := singleSlotReqs2_bool_feasible hbPos.toNonneg c v (fun n ↦ (hc_pos n).le) pick
      (by rw [hsumC]) (by rw [hsumC]; norm_num [b]) (by rw [hsumC]; norm_num [b])
    have hw : ∑ n : Fin 21, (if pick n then v n else 0) = 1 := by
      have hcongr : ∑ n : Fin 21, (if pick n then v n else 0) =
          ∑ n : Fin 21, (if 11 ≤ n.1 then (1 / 10 : ℝ) else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by
          by_cases hn : 11 ≤ n.1
          · have hne0 : n ≠ 0 := Fin.ne_of_val_ne (by omega)
            have hle10 : ¬ (n.1 ≤ 10) := by omega
            have hlt10 : ¬ (n.1 < 10) := by omega
            have hne10 : n.1 ≠ 10 := by omega
            simp [pick, hn, v, c, hne0, hle10, hlt10, hne10]
          · simp [pick, hn]
      rw [hcongr, ← Finset.sum_filter]; simp [hcard]
    rw [← hw, ← hpick.2]; exact primalWelfare_le_offlineOpt hpick.1
  have hD0 : dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 21 2)) =
      202 / 2 ^ 100 := by
    rw [dualObj_def, Fin.sum_univ_two]
    simp [dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD, hpE0, hpC0, hpD0, b]; ring
  have hnotDual : ¬ IsDualFeasible reqs (dualVarsOfState (runCESGuarded b pb reqs)) := by
    intro hdual
    have hcons := isStateConsistent_runCESGuarded b pb reqs
    have h11_util := hdual.2.2.2.2 11 ⟨0, by simp [reqs, singleSlotReqs2_def]⟩
    rw [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
      show (runCESGuarded b pb reqs).u 11 = 0 by simpa [runCESGuarded_def] using hfinal.2.2.2.2,
      singleSlotReqs2_optionAt_eq, scheduleUtility_def, singleSlotOpt2_schedulePrice] at h11_util
    have hpE_le : (runCESGuarded b pb reqs).pE 0 ≤ 1 / 32 := by
      rw [hcons.2.2.2.1 0, runCESGuarded_def, hfinal.1, ← hpE95]
      exact energyPrice_mono hbPos hpbPos (by norm_num)
    have hpC_le : (runCESGuarded b pb reqs).pC 0 - (runCESGuarded b pb reqs).pD 0 ≤ 1 / 2 ^ 99 := by
      rw [hcons.2.2.2.2.1 0, hcons.2.2.2.2.2.1 0, runCESGuarded_def, hfinal.2.1]
      linarith [dischargePrice_pos b hpbPos (91 / 100),
        chargePrice_mono hbPos hpbPos (by norm_num : (91 / 100 : ℝ) ≤ 1), hpC1_le]
    have hpD_le :
        -((runCESGuarded b pb reqs).pC 1 - (runCESGuarded b pb reqs).pD 1) ≤ 1 / 2 ^ 99 := by
      rw [hcons.2.2.2.2.1 1, hcons.2.2.2.2.2.1 1, runCESGuarded_def, hfinal.2.2.1]
      linarith [chargePrice_pos b hpbPos (-(91 / 100)),
        dischargePrice_antitone hbPos hpbPos (by norm_num : (-1 : ℝ) ≤ -(91 / 100)), hpDm1_le]
    have hc11 : c 11 = 1 / 10 := by simp [c]
    have hv11 : v 11 = 1 / 10 := by simp [v, hc11]
    simp only [singleSlotOpt2_def, hc11, hv11] at h11_util; linarith
  have hw_lt : (runCESGuarded b pb reqs).welfare < 1 / 512 := by
    rw [runCESGuarded_def, hfinal.2.2.2.1, h11.2.2.2]; linarith
  have hα_lt : max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC)) < 142 := by
    rw [show 6 * pb.uE / pb.lE = (2 : ℝ) ^ (100 : ℕ) by norm_num [pb],
      show 6 * pb.uC / pb.lC = (2 : ℝ) ^ (101 : ℕ) by norm_num [pb], Real.log_pow, Real.log_pow]
    push_cast; rw [max_lt_iff]; constructor <;> linarith [Real.log_two_lt_d9]
  have hw_nonneg : 0 ≤ (runCESGuarded b pb reqs).welfare := by
    rw [runCESGuarded_def, hfinal.2.2.2.1, h11.2.2.2]; positivity
  refine ⟨hbPos, hpbPos, hpbRatio, hOptProp, hnc, hlE, huE, hlC, huC, hlC, huC,
    by rw [hD0]; linarith, isIntegerPrimalFeasible_runCESGuarded hbPos.toNonneg pb reqs,
    by rw [runCESGuarded_def, hfinal.1]; norm_num,
    by rw [runCESGuarded_def, hfinal.1]; norm_num [b], hnotDual, by nlinarith⟩

end Erratum2

end Papers.arxiv_2110_02396
