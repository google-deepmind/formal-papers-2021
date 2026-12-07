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

public import Papers.arxiv_2110_02396.Algorithm
public import Papers.arxiv_2110_02396.Analysis
public import Papers.arxiv_2110_02396.Defs
public import Papers.arxiv_2110_02396.Problem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Section 4.1 Illustrative Sequences and Joint Witness

Formal verification of rationalized representative 10-user valuation sequences modeling Sequences
1–3 of Section 4.1 (`\label{subsec: intuitive example}`, Figure `\label{fig: intuitive}`, Table 1
`\label{table: FCFS}`) under explicit valuation bounds `intuitiveBounds`, together with a joint
intended-domain hypothesis witness (`analysis_nondegenerate_witness`) for `arXiv:2110.02396v3`
("An Online Scheduling Algorithm for a Community Energy Storage System" by Nathaniel Tucker and
Mahnoosh Alizadeh).

Note on Figure 2 / Table 1: `main.tex` depicts all four 10-user valuation sequences graphically as
bar charts (with continuous `Uniform(1, 10)` random draws in Columns 3–4 and an undocumented
simulation price parameterization in Figure 2). Here `col1Vals`, `col2Vals`, and `col3Vals` specify
explicit rational 10-user sequences on `intuitiveBattery = ⟨5, 5, 5⟩` and `intuitiveBounds` whose
`ALG1/OPT` welfare shares (`12/50 = 24%`, `50/50 = 100%`, `27/37 ≈ 73%`) match Sequences 1–3 of
Table 1, while the plotted random draw in Sequence 4 and the dataset simulations in Sections
4.2–4.3 remain out of scope.

## Main declarations

- **Benchmark setup**: `intuitiveBattery`, `intuitiveBounds`, `intuitiveOption`, `intuitiveReqs`,
  `col1Vals`, `col2Vals`, `col3Vals`.
- **Sequence verifications**: `intuitiveExample_col1`, `intuitiveExample_col2`,
  `intuitiveExample_col3`.
- **Joint hypothesis witness**: `analysis_nondegenerate_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-- Battery parameters for the Section 4.1 5kWh / 5kW illustrative setup: `E = P_c = P_d = 5`. -/
noncomputable def intuitiveBattery : BatteryParams := ⟨5, 5, 5⟩

/-- Explicit price bounds for the Section 4.1 `[1, 10]` valuation range on `intuitiveOption`:
`L_E = 1/6`, `U_E = 10/3`, `L_C = L_D = 1/3`, `U_C = U_D = 10/3` (with `U_E / L_E = 20` and
`U_C / L_C = U_D / L_D = 10`). -/
noncomputable def intuitiveBounds : PriceBounds := ⟨1 / 6, 10 / 3, 1 / 3, 10 / 3, 1 / 3, 10 / 3⟩

/-- Single schedule option over `T = 3` time slots with energy reservation `![1, 1, 0]`,
charging/discharging profile `![1, 0, -1]`, and valuation `v`. -/
noncomputable def intuitiveOption (v : ℝ) : ScheduleOption 3 := ⟨0, 2, ![1, 1, 0], ![1, 0, -1], v⟩

/-- Request sequence of length `N = 10` assigning `intuitiveOption (vals n)` to each user `n`. -/
noncomputable def intuitiveReqs (vals : Fin 10 → ℝ) : Fin 10 → StorageRequest 3 :=
  fun n ↦ ⟨0, [intuitiveOption (vals n)]⟩

/-- Rationalized rising valuation sequence (`1, 1, 3/2, 3, 11/2, 10, 10, 10, 10, 10`) modeling
Sequence 1 (`ALG1/OPT = 12/50 = 24%`). -/
noncomputable def col1Vals : Fin 10 → ℝ := ![1, 1, 3 / 2, 3, 11 / 2, 10, 10, 10, 10, 10]

/-- Uniform valuation sequence (all `10`) modeling Sequence 2 (`ALG1/OPT = 50/50 = 100%`). -/
noncomputable def col2Vals : Fin 10 → ℝ := fun _ ↦ 10

/-- Rationalized mixed valuation sequence (`2, 8, 4, 6, 2, 7, 3, 7, 7, 8`) modeling Sequence 3
(`ALG1/OPT = 27/37 ≈ 73%`). -/
noncomputable def col3Vals : Fin 10 → ℝ := ![2, 8, 4, 6, 2, 7, 3, 7, 7, 8]

theorem intuitiveBattery_def : intuitiveBattery = ⟨5, 5, 5⟩ := rfl
theorem intuitiveBounds_def :
    intuitiveBounds = ⟨1 / 6, 10 / 3, 1 / 3, 10 / 3, 1 / 3, 10 / 3⟩ := rfl
theorem intuitiveOption_def (v : ℝ) : intuitiveOption v = ⟨0, 2, ![1, 1, 0], ![1, 0, -1], v⟩ := rfl
theorem intuitiveReqs_def (vals : Fin 10 → ℝ) (n : Fin 10) :
    intuitiveReqs vals n = ⟨0, [intuitiveOption (vals n)]⟩ := rfl
theorem col1Vals_def : col1Vals = ![1, 1, 3 / 2, 3, 11 / 2, 10, 10, 10, 10, 10] := rfl
theorem col2Vals_def : col2Vals = fun _ ↦ 10 := rfl
theorem col3Vals_def : col3Vals = ![2, 8, 4, 6, 2, 7, 3, 7, 7, 8] := rfl

private lemma intuitiveBattery_pos : intuitiveBattery.Pos := by
  rw [BatteryParams.pos_def, intuitiveBattery_def]; norm_num

private lemma intuitiveBounds_posOrder : intuitiveBounds.PosOrder := by
  rw [PriceBounds.posOrder_def, intuitiveBounds_def]; norm_num

private lemma intuitiveBounds_equalPowerRatio : intuitiveBounds.EqualPowerRatio := by
  rw [PriceBounds.equalPowerRatio_def, intuitiveBounds_def]

private lemma intuitive_nonCancelling (vals : Fin 10 → ℝ) :
    NonCancelling (intuitiveReqs vals) := by
  refine ⟨fun n s t ↦ ?_, fun t ↦ ?_⟩
  · fin_cases s; fin_cases t <;>
      simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
  · fin_cases t
    · exact Or.inl fun _ s ↦ by
        fin_cases s; simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    · exact Or.inl fun _ s ↦ by
        fin_cases s; simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    · exact Or.inr fun _ s ↦ by
        fin_cases s; simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]

private noncomputable def intuitivePrice (m : ℕ) : ℝ :=
  (1 / 18) * (120 : ℝ) ^ ((m : ℝ) / 5) +
    (1 / 9) * (60 : ℝ) ^ ((m : ℝ) / 5) - (1 / 9) * (60 : ℝ) ^ (-((m : ℝ) / 5))

private lemma intuitive_schedulePrice_eq (m : ℕ) (v : ℝ) {pE pC pD : Fin 3 → ℝ}
    (hpE : ∀ t, pE t = energyPrice intuitiveBattery intuitiveBounds ((![(m : ℝ), m, 0]) t))
    (hpC : ∀ t, pC t = chargePrice intuitiveBattery intuitiveBounds ((![(m : ℝ), 0, -m]) t))
    (hpD : ∀ t, pD t = dischargePrice intuitiveBattery intuitiveBounds ((![(m : ℝ), 0, -m]) t)) :
    schedulePrice pE pC pD (intuitiveOption v) = intuitivePrice m := by
  rw [schedulePrice_def, Fin.sum_univ_three]
  simp only [hpE, hpC, hpD, intuitiveOption_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, energyPrice_def, chargePrice_def,
    dischargePrice_def, Optimization.expPostedPrice_def, intuitiveBattery_def, intuitiveBounds_def]
  rw [show (6 * (10 / 3 : ℝ) / (1 / 6)) = 120 by norm_num,
    show (6 * (10 / 3 : ℝ) / (1 / 3)) = 60 by norm_num,
    show -(0 : ℝ) / 5 = 0 by norm_num, Real.rpow_zero,
    show -(-(m : ℝ)) / 5 = (m : ℝ) / 5 by ring, show -(m : ℝ) / 5 = -((m : ℝ) / 5) by ring]
  dsimp only [intuitivePrice]; ring

private lemma intuitive_step_accept (vals : Fin 10 → ℝ) {k m : ℕ} (hk : k < 10)
    (hyE : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).yE =
      ![(m : ℝ), m, 0])
    (hyC : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).yC =
      ![(m : ℝ), 0, -m])
    (hlt : intuitivePrice m < vals ⟨k, hk⟩) :
    (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).yE =
        ![((m + 1 : ℕ) : ℝ), ↑(m + 1), 0] ∧
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).yC =
        ![((m + 1 : ℕ) : ℝ), 0, -(↑(m + 1) : ℝ)] ∧
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).welfare =
        (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).welfare +
          vals ⟨k, hk⟩ := by
  let st := runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, _⟩ :=
    isStateConsistent_runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k
  let req := intuitiveReqs vals ⟨k, hk⟩
  let s0 : Fin req.options.length := ⟨0, by simp [req, intuitiveReqs_def]⟩
  have hutil_pos : 0 < scheduleUtility st.pE st.pC st.pD (req.optionAt s0) := by
    rw [scheduleUtility_def, show req.optionAt s0 = intuitiveOption (vals ⟨k, hk⟩) from rfl,
      intuitive_schedulePrice_eq m (vals ⟨k, hk⟩) (fun t ↦ by rw [hpE t, hyE])
        (fun t ↦ by rw [hpC t, hyC]) (fun t ↦ by rw [hpD t, hyC])]
    exact sub_pos.mpr hlt
  obtain ⟨sStar, hsStar⟩ : ∃ sStar, bestOptionIdx? req st.pE st.pC st.pD = some sStar := by
    cases hres : bestOptionIdx? req st.pE st.pC st.pD with
    | some sStar => exact ⟨sStar, rfl⟩
    | none =>
      have hbu0 := (bestOptionIdx?_eq_none_iff req st.pE st.pC st.pD).mp hres
      linarith [scheduleUtility_le_bestUtility req st.pE st.pC st.pD s0]
  have hs0 : sStar = s0 := Fin.ext (Nat.lt_one_iff.mp sStar.2)
  subst hs0
  rw [runCESPrefix_succ_of_lt intuitiveBattery intuitiveBounds (intuitiveReqs vals) hk,
    stepCES_def, hsStar]
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_, by rw [acceptOptionState_welfare]; rfl⟩
  · rw [acceptOptionState_yE, hyE]; fin_cases t <;> simp [req, s0, intuitiveReqs_def,
      StorageRequest.optionAt_def, intuitiveOption_def, Nat.cast_add, Nat.cast_one]
  · rw [acceptOptionState_yC, hyC]; fin_cases t <;> simp [req, s0, intuitiveReqs_def,
      StorageRequest.optionAt_def, intuitiveOption_def, Nat.cast_add, Nat.cast_one]; ring

private lemma intuitive_step_reject (vals : Fin 10 → ℝ) {k m : ℕ} (hk : k < 10)
    (hyE : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).yE =
      ![(m : ℝ), m, 0])
    (hyC : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).yC =
      ![(m : ℝ), 0, -m])
    (hle : vals ⟨k, hk⟩ ≤ intuitivePrice m) :
    (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).yE =
        ![(m : ℝ), m, 0] ∧
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).yC =
        ![(m : ℝ), 0, -m] ∧
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) (k + 1)).welfare =
        (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k).welfare := by
  let st := runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k
  obtain ⟨_, _, _, hpE, hpC, hpD, _, _, _⟩ :=
    isStateConsistent_runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) k
  let req := intuitiveReqs vals ⟨k, hk⟩
  have hnone : bestOptionIdx? req st.pE st.pC st.pD = none := by
    rw [bestOptionIdx?_eq_none_iff, bestUtility_eq_zero_iff]; intro s
    have hs0 : s = ⟨0, by simp [req, intuitiveReqs_def]⟩ := Fin.ext (Nat.lt_one_iff.mp s.2)
    subst hs0
    rw [scheduleUtility_def,
      show req.optionAt ⟨0, by simp [req, intuitiveReqs_def]⟩ =
        intuitiveOption (vals ⟨k, hk⟩) from rfl,
      intuitive_schedulePrice_eq m (vals ⟨k, hk⟩) (fun t ↦ by rw [hpE t, hyE])
        (fun t ↦ by rw [hpC t, hyC]) (fun t ↦ by rw [hpD t, hyC])]
    dsimp [intuitiveOption]; linarith
  rw [runCESPrefix_succ_of_lt intuitiveBattery intuitiveBounds (intuitiveReqs vals) hk,
    stepCES_def, hnone]
  exact ⟨hyE, hyC, rfl⟩

private lemma rpow_div5_lt_div {a : ℝ} (num den : ℝ) {m : ℕ} (ha : 0 ≤ a) (hnum : 0 ≤ num)
    (hden : 0 < den) (hpow : a ^ m * den ^ 5 < num ^ 5) :
    a ^ ((m : ℝ) / 5) < num / den := by
  rw [lt_div_iff₀ hden]
  refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
  calc
    (a ^ ((m : ℝ) / 5) * den) ^ 5 = (a ^ ((m : ℝ) / 5)) ^ (5 : ℕ) * den ^ 5 := by ring
    _ = a ^ (((m : ℝ) / 5) * (5 : ℕ)) * den ^ 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    _ = a ^ (m : ℝ) * den ^ 5 := by rw [show ((m : ℝ) / 5) * (5 : ℕ) = m by push_cast; ring]
    _ = a ^ m * den ^ 5 := by rw [Real.rpow_natCast]
    _ < num ^ 5 := hpow

private lemma intuitivePrice_lt_of_upper {m : ℕ} {bE bC B : ℝ}
    (hE : (120 : ℝ) ^ ((m : ℝ) / 5) < bE) (hC : (60 : ℝ) ^ ((m : ℝ) / 5) < bC)
    (hB : (1 / 18) * bE + (1 / 9) * bC ≤ B) : intuitivePrice m < B := by
  have h60n : 0 < (60 : ℝ) ^ (-((m : ℝ) / 5)) := by positivity
  dsimp only [intuitivePrice]; linarith

private lemma intuitivePrice_zero_lt : intuitivePrice 0 < 1 := by
  dsimp only [intuitivePrice]; norm_num

private lemma intuitivePrice_one_lt : intuitivePrice 1 < 1 :=
  intuitivePrice_lt_of_upper
    (rpow_div5_lt_div 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_div5_lt_div 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

private lemma intuitivePrice_two_lt : intuitivePrice 2 < 3 / 2 :=
  intuitivePrice_lt_of_upper
    (rpow_div5_lt_div 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_div5_lt_div 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

private lemma intuitivePrice_three_lt : intuitivePrice 3 < 3 :=
  intuitivePrice_lt_of_upper
    (rpow_div5_lt_div 18 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_div5_lt_div 12 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

private lemma intuitivePrice_four_lt : intuitivePrice 4 < 11 / 2 :=
  intuitivePrice_lt_of_upper
    (rpow_div5_lt_div 4607 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_div5_lt_div 5292 200 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)

private lemma two_lt_intuitivePrice_four : 2 < intuitivePrice 4 := by
  have h120 : (40 : ℝ) < (120 : ℝ) ^ ((4 : ℝ) / 5) := by
    refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    calc
      (40 : ℝ) ^ 5 < (120 : ℝ) ^ (4 : ℕ) := by norm_num
      _ = (120 : ℝ) ^ (((4 : ℝ) / 5) * (5 : ℕ)) := by
        rw [show ((4 : ℝ) / 5) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      _ = ((120 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h60 : (60 : ℝ) ^ (-((4 : ℝ) / 5)) < (60 : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  dsimp only [intuitivePrice]; linarith

private lemma ten_lt_intuitivePrice_five : 10 < intuitivePrice 5 := by
  dsimp only [intuitivePrice]
  rw [show ((5 : ℕ) : ℝ) / 5 = 1 by norm_num, Real.rpow_one, Real.rpow_neg (by norm_num),
    Real.rpow_one]
  norm_num

private lemma intuitive_prefix_state_all_accepted (vals : Fin 10 → ℝ)
    (h0 : intuitivePrice 0 < vals 0) (h1 : intuitivePrice 1 < vals 1)
    (h2 : intuitivePrice 2 < vals 2) (h3 : intuitivePrice 3 < vals 3)
    (h4 : intuitivePrice 4 < vals 4)
    (h5 : vals 5 ≤ intuitivePrice 5) (h6 : vals 6 ≤ intuitivePrice 5)
    (h7 : vals 7 ≤ intuitivePrice 5) (h8 : vals 8 ≤ intuitivePrice 5)
    (h9 : vals 9 ≤ intuitivePrice 5) :
    (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yE = ![5, 5, 0] ∧
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yC = ![5, 0, -5] ∧
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).welfare =
        vals 0 + vals 1 + vals 2 + vals 3 + vals 4 := by
  have hy0 : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) 0).yE =
      ![((0 : ℕ) : ℝ), (0 : ℕ), 0] := by funext t; fin_cases t <;> simp
  have hc0 : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) 0).yC =
      ![((0 : ℕ) : ℝ), 0, -((0 : ℕ) : ℝ)] := by funext t; fin_cases t <;> simp
  have hw0 :
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs vals) 0).welfare = 0 := rfl
  obtain ⟨hy1, hc1, hw1⟩ := intuitive_step_accept vals (k := 0) (m := 0) (by decide) hy0 hc0 h0
  obtain ⟨hy2, hc2, hw2⟩ := intuitive_step_accept vals (k := 1) (m := 1) (by decide) hy1 hc1 h1
  obtain ⟨hy3, hc3, hw3⟩ := intuitive_step_accept vals (k := 2) (m := 2) (by decide) hy2 hc2 h2
  obtain ⟨hy4, hc4, hw4⟩ := intuitive_step_accept vals (k := 3) (m := 3) (by decide) hy3 hc3 h3
  obtain ⟨hy5, hc5, hw5⟩ := intuitive_step_accept vals (k := 4) (m := 4) (by decide) hy4 hc4 h4
  obtain ⟨hy6, hc6, hw6⟩ := intuitive_step_reject vals (k := 5) (m := 5) (by decide) hy5 hc5 h5
  obtain ⟨hy7, hc7, hw7⟩ := intuitive_step_reject vals (k := 6) (m := 5) (by decide) hy6 hc6 h6
  obtain ⟨hy8, hc8, hw8⟩ := intuitive_step_reject vals (k := 7) (m := 5) (by decide) hy7 hc7 h7
  obtain ⟨hy9, hc9, hw9⟩ := intuitive_step_reject vals (k := 8) (m := 5) (by decide) hy8 hc8 h8
  obtain ⟨hy10, hc10, hw10⟩ := intuitive_step_reject vals (k := 9) (m := 5) (by decide) hy9 hc9 h9
  rw [runCES_def]
  refine ⟨by simpa using hy10, by simpa using hc10, ?_⟩
  rw [hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1, hw0, zero_add]; rfl

private lemma intuitive_feasible_of_y5 (vals : Fin 10 → ℝ)
    (hyE : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yE = ![5, 5, 0])
    (hyC : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yC = ![5, 0, -5]) :
    ∀ t : Fin 3,
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yE t ≤
          intuitiveBattery.eCap ∧
        (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yC t ≤
          intuitiveBattery.pChargeCap ∧
        -intuitiveBattery.pDischargeCap ≤
          (runCES intuitiveBattery intuitiveBounds (intuitiveReqs vals)).yC t := by
  intro t; rw [hyE, hyC, intuitiveBattery_def]; fin_cases t <;> norm_num

private lemma sum_fin_one_intuitive (vals : Fin 10 → ℝ) (n : Fin 10)
    (f : Fin (intuitiveReqs vals n).options.length → ℝ) :
    ∑ s : Fin (intuitiveReqs vals n).options.length, f s =
      f ⟨0, by simp [intuitiveReqs_def]⟩ := by
  rw [Finset.sum_eq_single ⟨0, by simp [intuitiveReqs_def]⟩]
  · intro s _ hs; exact False.elim (hs (Fin.ext (Nat.lt_one_iff.mp s.2)))
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma intuitive_isIntegerPrimalFeasible_subset (vals : Fin 10 → ℝ)
    (S : Finset (Fin 10)) (hS : S.card ≤ 5) :
    IsIntegerPrimalFeasible intuitiveBattery (intuitiveReqs vals)
      (fun n _ ↦ if n ∈ S then 1 else 0) := by
  have hsumS : ∑ n : Fin 10, (if n ∈ S then (1 : ℝ) else 0) ≤ 5 := by
    have hcard : ∑ n : Fin 10, (if n ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      simp [Finset.sum_ite_mem]
    rw [hcard]; exact_mod_cast hS
  have hcard_nn : 0 ≤ ∑ n : Fin 10, (if n ∈ S then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  rw [isIntegerPrimalFeasible_iff]
  refine ⟨fun _ _ ↦ by split_ifs <;> simp, fun n ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [sum_fin_one_intuitive]; split_ifs <;> norm_num
  · rw [totalEnergy_def]; simp_rw [sum_fin_one_intuitive]
    simp only [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    fin_cases t <;> simp [intuitiveBattery_def] <;> linarith
  · rw [totalCharge_def]; simp_rw [sum_fin_one_intuitive]
    simp only [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    fin_cases t <;> simp [intuitiveBattery_def] <;> linarith
  · rw [totalCharge_def]; simp_rw [sum_fin_one_intuitive]
    simp only [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    fin_cases t <;> simp [intuitiveBattery_def] <;> linarith

private lemma intuitive_primalWelfare_eq (vals : Fin 10 → ℝ)
    (x : ∀ n : Fin 10, Fin (intuitiveReqs vals n).options.length → ℝ) :
    primalWelfare (intuitiveReqs vals) x =
      ∑ n : Fin 10, vals n * x n ⟨0, by simp [intuitiveReqs_def]⟩ := by
  rw [primalWelfare_def]; simp_rw [sum_fin_one_intuitive]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]; rfl

private lemma intuitive_totalEnergy_zero (vals : Fin 10 → ℝ)
    {x : ∀ n : Fin 10, Fin (intuitiveReqs vals n).options.length → ℝ}
    (hx : IsIntegerPrimalFeasible intuitiveBattery (intuitiveReqs vals) x) :
    ∑ n : Fin 10, x n ⟨0, by simp [intuitiveReqs_def]⟩ ≤ 5 := by
  have he := hx.2.2.2.1 0
  rw [totalEnergy_def] at he; simp_rw [sum_fin_one_intuitive] at he
  have hcap1 : ∀ n : Fin 10,
      ((intuitiveReqs vals n).optionAt ⟨0, by simp [intuitiveReqs_def]⟩).capProfile 0 = 1 :=
    fun _ ↦ rfl
  simp_rw [hcap1, one_mul, intuitiveBattery_def] at he
  exact he

private lemma intuitive_offlineOpt_le_of_le_ten (vals : Fin 10 → ℝ)
    (hle : ∀ n : Fin 10, vals n ≤ 10) :
    offlineOpt intuitiveBattery (intuitiveReqs vals) ≤ 50 := by
  refine offlineOpt_le_of_all_le intuitiveBattery_pos.toNonneg fun x hx ↦ ?_
  have hcap := intuitive_totalEnergy_zero vals hx
  rw [intuitive_primalWelfare_eq]
  calc
    ∑ n : Fin 10, vals n * x n ⟨0, by simp [intuitiveReqs_def]⟩
      ≤ ∑ n : Fin 10, 10 * x n ⟨0, by simp [intuitiveReqs_def]⟩ :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hle n) (hx.2.1 n _)
    _ = 10 * ∑ n : Fin 10, x n ⟨0, by simp [intuitiveReqs_def]⟩ := (Finset.mul_sum ..).symm
    _ ≤ 10 * 5 := by linarith
    _ = 50 := by norm_num

/-- Rationalized Sequence 1 (`col1Vals`) under `intuitiveBounds`: `runCES` and `runCESGuarded`
agree, achieve social welfare `12` (`24%` of optimal), and the offline optimum is `50`. -/
theorem intuitiveExample_col1 :
    runCES intuitiveBattery intuitiveBounds (intuitiveReqs col1Vals) =
        runCESGuarded intuitiveBattery intuitiveBounds (intuitiveReqs col1Vals) ∧
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col1Vals)).welfare = 12 ∧
      offlineOpt intuitiveBattery (intuitiveReqs col1Vals) = 50 := by
  have h5p : ∀ k : Fin 10, 5 ≤ k.1 → col1Vals k ≤ intuitivePrice 5 := fun k hk ↦ by
    have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
      simpa [col1Vals_def] using ten_lt_intuitivePrice_five.le
  obtain ⟨hyE, hyC, hw⟩ := intuitive_prefix_state_all_accepted col1Vals
    (by simpa [col1Vals_def] using intuitivePrice_zero_lt)
    (by simpa [col1Vals_def] using intuitivePrice_one_lt)
    (by simpa [col1Vals_def] using intuitivePrice_two_lt)
    (by simpa [col1Vals_def] using intuitivePrice_three_lt)
    (by simpa [col1Vals_def] using intuitivePrice_four_lt)
    (h5p 5 (by decide)) (h5p 6 (by decide)) (h5p 7 (by decide)) (h5p 8 (by decide))
    (h5p 9 (by decide))
  have hw12 : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col1Vals)).welfare = 12 := by
    rw [hw]; simp [col1Vals_def, Fin.isValue]; norm_num
  have heq := runCES_eq_runCESGuarded_of_feasible intuitiveBattery_pos.toNonneg intuitiveBounds
    (intuitive_nonCancelling col1Vals) (intuitive_feasible_of_y5 col1Vals hyE hyC)
  have hopt_le : offlineOpt intuitiveBattery (intuitiveReqs col1Vals) ≤ 50 :=
    intuitive_offlineOpt_le_of_le_ten col1Vals fun n ↦ by
      fin_cases n <;> simp [col1Vals_def, Fin.isValue] <;> norm_num
  let S : Finset (Fin 10) := {5, 6, 7, 8, 9}
  have hxOpt := intuitive_isIntegerPrimalFeasible_subset col1Vals S (by decide)
  have hwOpt : primalWelfare (intuitiveReqs col1Vals) (fun n _ ↦ if n ∈ S then 1 else 0) = 50 := by
    rw [intuitive_primalWelfare_eq]; simp [Fin.sum_univ_succ, S, col1Vals_def]; norm_num
  exact ⟨heq, hw12, le_antisymm hopt_le (hwOpt ▸ primalWelfare_le_offlineOpt hxOpt)⟩

/-- Uniform Sequence 2 (`col2Vals`) under `intuitiveBounds`: `runCES` and `runCESGuarded` agree and
achieve the full offline optimum welfare `50` (`100%` of optimal). -/
theorem intuitiveExample_col2 :
    runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals) =
        runCESGuarded intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals) ∧
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)).welfare = 50 ∧
      offlineOpt intuitiveBattery (intuitiveReqs col2Vals) = 50 := by
  have h5p : ∀ k : Fin 10, col2Vals k ≤ intuitivePrice 5 := fun _ ↦ by
    simpa [col2Vals_def] using ten_lt_intuitivePrice_five.le
  obtain ⟨hyE, hyC, hw⟩ := intuitive_prefix_state_all_accepted col2Vals
    (by simpa [col2Vals_def] using intuitivePrice_zero_lt.trans (by norm_num))
    (by simpa [col2Vals_def] using intuitivePrice_one_lt.trans (by norm_num))
    (by simpa [col2Vals_def] using intuitivePrice_two_lt.trans (by norm_num))
    (by simpa [col2Vals_def] using intuitivePrice_three_lt.trans (by norm_num))
    (by simpa [col2Vals_def] using intuitivePrice_four_lt.trans (by norm_num))
    (h5p 5) (h5p 6) (h5p 7) (h5p 8) (h5p 9)
  have hw50 : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)).welfare = 50 := by
    rw [hw]; simp [col2Vals_def]; norm_num
  have heq := runCES_eq_runCESGuarded_of_feasible intuitiveBattery_pos.toNonneg intuitiveBounds
    (intuitive_nonCancelling col2Vals) (intuitive_feasible_of_y5 col2Vals hyE hyC)
  have hopt_le : offlineOpt intuitiveBattery (intuitiveReqs col2Vals) ≤ 50 :=
    intuitive_offlineOpt_le_of_le_ten col2Vals fun _ ↦ by simp [col2Vals_def]
  have hopt_ge : 50 ≤ offlineOpt intuitiveBattery (intuitiveReqs col2Vals) := by
    have hfeasG := isIntegerPrimalFeasible_runCESGuarded intuitiveBattery_pos.toNonneg
      intuitiveBounds (intuitiveReqs col2Vals)
    rw [← heq] at hfeasG
    have hle := primalWelfare_le_offlineOpt hfeasG
    have hcons := isStateConsistent_runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)
    rw [← hcons.2.2.1, hw50] at hle; exact hle
  exact ⟨heq, hw50, le_antisymm hopt_le hopt_ge⟩

private lemma col3_excess_le (n : Fin 10) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (col3Vals n - 7) * t ≤ if n = 1 ∨ n = 9 then 1 else 0 := by
  fin_cases n <;> simp [col3Vals_def, Fin.isValue] <;> nlinarith

/-- Rationalized mixed Sequence 3 (`col3Vals`) under `intuitiveBounds`: `runCES` and
`runCESGuarded` agree, reject user `4` (`v = 2`) and users `6..9`, achieve social welfare `27`
(`73%` rounded), and the offline optimum is `37`. -/
theorem intuitiveExample_col3 :
    runCES intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals) =
        runCESGuarded intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals) ∧
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals)).welfare = 27 ∧
      offlineOpt intuitiveBattery (intuitiveReqs col3Vals) = 37 := by
  have hy0 : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals) 0).yE =
      ![((0 : ℕ) : ℝ), (0 : ℕ), 0] := by funext t; fin_cases t <;> simp
  have hc0 : (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals) 0).yC =
      ![((0 : ℕ) : ℝ), 0, -((0 : ℕ) : ℝ)] := by funext t; fin_cases t <;> simp
  obtain ⟨hy1, hc1, hw1⟩ := intuitive_step_accept col3Vals (k := 0) (m := 0) (by decide) hy0 hc0
    (by simpa [col3Vals_def] using intuitivePrice_zero_lt.trans (by norm_num))
  obtain ⟨hy2, hc2, hw2⟩ := intuitive_step_accept col3Vals (k := 1) (m := 1) (by decide) hy1 hc1
    (by simpa [col3Vals_def] using intuitivePrice_one_lt.trans (by norm_num))
  obtain ⟨hy3, hc3, hw3⟩ := intuitive_step_accept col3Vals (k := 2) (m := 2) (by decide) hy2 hc2
    (by simpa [col3Vals_def] using intuitivePrice_two_lt.trans (by norm_num))
  obtain ⟨hy4, hc4, hw4⟩ := intuitive_step_accept col3Vals (k := 3) (m := 3) (by decide) hy3 hc3
    (by simpa [col3Vals_def] using intuitivePrice_three_lt.trans (by norm_num))
  obtain ⟨hy5, hc5, hw5⟩ := intuitive_step_reject col3Vals (k := 4) (m := 4) (by decide) hy4 hc4
    (by simpa [col3Vals_def] using two_lt_intuitivePrice_four.le)
  obtain ⟨hy6, hc6, hw6⟩ := intuitive_step_accept col3Vals (k := 5) (m := 4) (by decide) hy5 hc5
    (by simpa [col3Vals_def] using intuitivePrice_four_lt.trans (by norm_num))
  obtain ⟨hy7, hc7, hw7⟩ := intuitive_step_reject col3Vals (k := 6) (m := 5) (by decide) hy6 hc6
    (by simpa [col3Vals_def] using (by norm_num : (3 : ℝ) ≤ 10).trans ten_lt_intuitivePrice_five.le)
  obtain ⟨hy8, hc8, hw8⟩ := intuitive_step_reject col3Vals (k := 7) (m := 5) (by decide) hy7 hc7
    (by simpa [col3Vals_def] using (by norm_num : (7 : ℝ) ≤ 10).trans ten_lt_intuitivePrice_five.le)
  obtain ⟨hy9, hc9, hw9⟩ := intuitive_step_reject col3Vals (k := 8) (m := 5) (by decide) hy8 hc8
    (by simpa [col3Vals_def] using (by norm_num : (7 : ℝ) ≤ 10).trans ten_lt_intuitivePrice_five.le)
  obtain ⟨hy10, hc10, hw10⟩ := intuitive_step_reject col3Vals (k := 9) (m := 5) (by decide) hy9 hc9
    (by simpa [col3Vals_def] using (by norm_num : (8 : ℝ) ≤ 10).trans ten_lt_intuitivePrice_five.le)
  have hyE : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals)).yE =
      ![5, 5, 0] := by rw [runCES_def]; simpa using hy10
  have hyC : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals)).yC =
      ![5, 0, -5] := by rw [runCES_def]; simpa using hc10
  have hw0 :
      (runCESPrefix intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals) 0).welfare = 0 := rfl
  have hw27 : (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col3Vals)).welfare = 27 := by
    rw [runCES_def, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1, hw0, zero_add]
    simp [col3Vals_def, Fin.isValue]; norm_num
  have heq := runCES_eq_runCESGuarded_of_feasible intuitiveBattery_pos.toNonneg intuitiveBounds
    (intuitive_nonCancelling col3Vals) (intuitive_feasible_of_y5 col3Vals hyE hyC)
  have hopt_le : offlineOpt intuitiveBattery (intuitiveReqs col3Vals) ≤ 37 := by
    refine offlineOpt_le_of_all_le intuitiveBattery_pos.toNonneg fun x hx ↦ ?_
    have hcap := intuitive_totalEnergy_zero col3Vals hx
    have hrem : ∑ n : Fin 10, (col3Vals n - 7) * x n ⟨0, by simp [intuitiveReqs_def]⟩ ≤ 2 := by
      calc
        ∑ n : Fin 10, (col3Vals n - 7) * x n ⟨0, by simp [intuitiveReqs_def]⟩
          ≤ ∑ n : Fin 10, (if n = 1 ∨ n = 9 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun n _ ↦ col3_excess_le n (hx.2.1 n _)
              (by rcases hx.1 n ⟨0, by simp [intuitiveReqs_def]⟩ with h0 | h1 <;> linarith)
        _ = 2 := by
            rw [← Finset.sum_filter,
              show Finset.univ.filter (fun n : Fin 10 ↦ n = 1 ∨ n = 9) = {1, 9} from by decide]
            norm_num
    rw [intuitive_primalWelfare_eq]
    calc
      ∑ n : Fin 10, col3Vals n * x n ⟨0, by simp [intuitiveReqs_def]⟩
        = 7 * ∑ n : Fin 10, x n ⟨0, by simp [intuitiveReqs_def]⟩ +
            ∑ n : Fin 10, (col3Vals n - 7) * x n ⟨0, by simp [intuitiveReqs_def]⟩ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ 7 * 5 + 2 := by linarith
      _ = 37 := by norm_num
  let S : Finset (Fin 10) := {1, 5, 7, 8, 9}
  have hxOpt := intuitive_isIntegerPrimalFeasible_subset col3Vals S (by decide)
  have hwOpt : primalWelfare (intuitiveReqs col3Vals) (fun n _ ↦ if n ∈ S then 1 else 0) = 37 := by
    rw [intuitive_primalWelfare_eq]; simp [Fin.sum_univ_succ, S, col3Vals_def]; norm_num
  exact ⟨heq, hw27, le_antisymm hopt_le (hwOpt ▸ primalWelfare_le_offlineOpt hxOpt)⟩

/-- Joint intended-domain non-vacuity witness instantiating every hypothesis of the repaired
competitive-ratio theorems (`competitiveRatio_runCESGuarded_of_eq_powerLower` and
`competitiveRatio_runCESGuarded_of_feasible`) and the small-step logarithmic convergence theorem
(`tendsto_two_mul_symmetricStepAlpha`) simultaneously on `intuitiveBattery`, `intuitiveBounds`
(where `uC / lC = 10 < 20 = uE / lE`), `intuitiveReqs col2Vals`, and `δE = δCD = 1 / 5`. -/
theorem analysis_nondegenerate_witness :
    let b := intuitiveBattery; let pb := intuitiveBounds; let reqs := intuitiveReqs col2Vals
    b.Pos ∧ pb.PosOrder ∧ pb.lC = pb.lD ∧ pb.EqualPowerRatio ∧ pb.uC / pb.lC < pb.uE / pb.lE ∧
      NonCancelling reqs ∧ (∀ n s, ((reqs n).optionAt s).IsCausal) ∧
      pb.lE ≤ capValuationLowerBound reqs ∧ pb.lC ≤ powerValuationLowerBound reqs ∧
      pb.lD ≤ powerValuationLowerBound reqs ∧
      (∀ n s t, ((reqs n).optionAt s).capProfile t ≤ (1 / 5 : ℝ) * b.eCap) ∧
      (∀ n s t, |((reqs n).optionAt s).chargeProfile t| ≤
          (1 / 5 : ℝ) * min b.pChargeCap b.pDischargeCap) ∧
      dualObj b (dualVarsOfState (initCESState b pb : OnlineCESState 10 3)) ≤
        (1 / 2) * offlineOpt b reqs ∧
      IsIntegerPrimalFeasible b reqs (assignmentOfState reqs (runCESGuarded b pb reqs)) ∧
      offlineOpt b reqs ≤
        2 * symmetricStepAlpha pb (1 / 5) (1 / 5) * (runCESGuarded b pb reqs).welfare ∧
      offlineOpt b reqs ≤
        2 * effectiveStepAlpha pb (1 / 5) (1 / 5) * (runCESGuarded b pb reqs).welfare ∧
      Filter.Tendsto (fun δ : ℝ ↦ 2 * symmetricStepAlpha pb δ δ) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (max (2 * Real.log (6 * pb.uE / pb.lE)) (2 * Real.log (6 * pb.uC / pb.lC)))) := by
  dsimp only
  have hlCD : intuitiveBounds.lC = intuitiveBounds.lD := by simp [intuitiveBounds_def]
  have hltEC : intuitiveBounds.uC / intuitiveBounds.lC <
      intuitiveBounds.uE / intuitiveBounds.lE := by
    simp [intuitiveBounds_def]; norm_num
  have hcausal : ∀ (n : Fin 10) (s : Fin (intuitiveReqs col2Vals n).options.length),
      ((intuitiveReqs col2Vals n).optionAt s).IsCausal := fun _ s ↦ by
    fin_cases s; refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · fin_cases t <;> simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def]
    · fin_cases t <;> simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def,
        Finset.sum_filter, Fin.sum_univ_three]
    · fin_cases t <;> simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def,
        Finset.sum_filter, Fin.sum_univ_three]
    · simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def, Fin.sum_univ_three]
  have hlE : intuitiveBounds.lE ≤ capValuationLowerBound (intuitiveReqs col2Vals) := by
    refine le_capValuationLowerBound _ ⟨0, ⟨0, by simp [intuitiveReqs_def]⟩, ?_⟩ ?_
    · simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def, Fin.sum_univ_three]
    · intro _ s _; fin_cases s; simp [intuitiveReqs_def, StorageRequest.optionAt_def,
        intuitiveOption_def, col2Vals_def, intuitiveBounds_def, Fin.sum_univ_three]; norm_num
  have hlC : intuitiveBounds.lC ≤ powerValuationLowerBound (intuitiveReqs col2Vals) := by
    refine le_powerValuationLowerBound _ ⟨0, ⟨0, by simp [intuitiveReqs_def]⟩, ?_⟩ ?_
    · simp [intuitiveReqs_def, StorageRequest.optionAt_def, intuitiveOption_def, Fin.sum_univ_three]
    · intro _ s _; fin_cases s; simp [intuitiveReqs_def, StorageRequest.optionAt_def,
        intuitiveOption_def, col2Vals_def, intuitiveBounds_def, Fin.sum_univ_three]; norm_num
  have hlD : intuitiveBounds.lD ≤ powerValuationLowerBound (intuitiveReqs col2Vals) := by
    simpa [intuitiveBounds_def] using hlC
  have hcapE : ∀ (n : Fin 10) (s : Fin (intuitiveReqs col2Vals n).options.length) (t : Fin 3),
      ((intuitiveReqs col2Vals n).optionAt s).capProfile t ≤
        (1 / 5 : ℝ) * intuitiveBattery.eCap := fun _ s t ↦ by
    fin_cases s; fin_cases t <;> simp [intuitiveReqs_def, StorageRequest.optionAt_def,
      intuitiveOption_def, intuitiveBattery_def]
  have hcharge : ∀ (n : Fin 10) (s : Fin (intuitiveReqs col2Vals n).options.length) (t : Fin 3),
      |((intuitiveReqs col2Vals n).optionAt s).chargeProfile t| ≤
        (1 / 5 : ℝ) * min intuitiveBattery.pChargeCap intuitiveBattery.pDischargeCap :=
    fun _ s t ↦ by
      fin_cases s; fin_cases t <;> simp [intuitiveReqs_def, StorageRequest.optionAt_def,
        intuitiveOption_def, intuitiveBattery_def]
  have hD0 : dualObj intuitiveBattery
      (dualVarsOfState (initCESState intuitiveBattery intuitiveBounds : OnlineCESState 10 3)) ≤
      (1 / 2) * offlineOpt intuitiveBattery (intuitiveReqs col2Vals) := by
    rw [intuitiveExample_col2.2.2, dualObj_def]
    simp only [dualVarsOfState_u, dualVarsOfState_pE, dualVarsOfState_pC, dualVarsOfState_pD,
      initCESState_u, initCESState_pE, initCESState_pC, initCESState_pD]
    rw [energyPrice_zero intuitiveBattery_pos intuitiveBounds_posOrder,
      chargePrice_zero intuitiveBattery_pos intuitiveBounds_posOrder,
      dischargePrice_zero intuitiveBattery_pos intuitiveBounds_posOrder]
    simp [intuitiveBattery_def, intuitiveBounds_def]; norm_num
  have hfeas : ∀ t : Fin 3,
      (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)).yE t ≤
          intuitiveBattery.eCap ∧
        (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)).yC t ≤
          intuitiveBattery.pChargeCap ∧
        -intuitiveBattery.pDischargeCap ≤
          (runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)).yC t := by
    intro t
    have hfeasG := isIntegerPrimalFeasible_runCESGuarded intuitiveBattery_pos.toNonneg
      intuitiveBounds (intuitiveReqs col2Vals)
    have hcons := isStateConsistent_runCES intuitiveBattery intuitiveBounds (intuitiveReqs col2Vals)
    rw [← intuitiveExample_col2.1] at hfeasG; rw [hcons.1, hcons.2.1]
    exact ⟨hfeasG.2.2.2.1 t, hfeasG.2.2.2.2.1 t, hfeasG.2.2.2.2.2 t⟩
  obtain ⟨hP_feas, hcomp_sym⟩ := competitiveRatio_runCESGuarded_of_eq_powerLower
    intuitiveBattery_pos intuitiveBounds_posOrder hlCD (intuitive_nonCancelling col2Vals) hlC
    (by norm_num) (by norm_num) hcapE hcharge hD0 hfeas
  obtain ⟨_, hcomp_eff⟩ := competitiveRatio_runCESGuarded_of_feasible intuitiveBattery_pos
    intuitiveBounds_posOrder (intuitive_nonCancelling col2Vals) hlC hlD (by norm_num)
    (by norm_num) hcapE hcharge hD0 hfeas
  exact ⟨intuitiveBattery_pos, intuitiveBounds_posOrder, hlCD, intuitiveBounds_equalPowerRatio,
    hltEC, intuitive_nonCancelling col2Vals, hcausal, hlE, hlC, hlD, hcapE, hcharge, hD0,
    hP_feas, hcomp_sym, hcomp_eff,
    tendsto_two_mul_symmetricStepAlpha intuitiveBounds_posOrder intuitiveBounds_equalPowerRatio⟩

end Papers.arxiv_2110_02396
