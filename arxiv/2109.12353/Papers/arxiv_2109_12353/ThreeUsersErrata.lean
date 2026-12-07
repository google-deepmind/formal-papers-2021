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

public import Papers.arxiv_2109_12353.ThreeUsersSubIntervals
import Mathlib.Tactic

/-!
# Formal Counterexamples for Appendix Cases 2 and 3

This module formalizes the two explicit 3-user `MA-CSIT` counterexample trajectories for
arXiv:2109.12353v2 (`README.md`, `## Formalization Notes`):

- **Appendix Case 3 Counterexample** (`case3CounterEnv`, `case3CounterMA`,
  `errata_appendix_case3_counterexample`): $T = 26$ adversarial channel sequence refuting the
  Case 3 dominance claim at `comsnets.tex:628`.
- **Appendix Case 2 Counterexample** (`case2CounterEnv`, `case2CounterMA`,
  `errata_appendix_case2_a_ne_l`): $T = 21$ adversarial channel sequence refuting the
  Case 2 equality $a_{i-1} = l_{J_{i-1}}^{i-1} = l_{i-1}$ at `comsnets.tex:574`.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

private def simAgeVec {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) : ℕ → Fin N → ℕ
  | 0, u => initAge u
  | t + 1, u =>
    if π (t + 1) = some u ∧ σ (t + 1) u = ChannelState.good then 1
    else simAgeVec σ π initAge t u + 1

private lemma age_eq_simAgeVec {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (t : ℕ) (u : Fin N) :
    age σ π initAge t u = simAgeVec σ π initAge t u := by
  induction t with
  | zero => exact age_zero σ π initAge u
  | succ k ih =>
    rw [age_succ]
    have hcond : IsServed σ π (k + 1) u ↔
        (π (k + 1) = some u ∧ σ (k + 1) u = ChannelState.good) := isServed_iff σ π (k + 1) u
    by_cases h : IsServed σ π (k + 1) u
    · have h' := hcond.mp h
      simp [simAgeVec, h, h']
    · have h' : ¬ (π (k + 1) = some u ∧ σ (k + 1) u = ChannelState.good) := mt hcond.mpr h
      simp [simAgeVec, h, h', ih]

private lemma unserved_run_Icc_cost_ge {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (u : Fin N)
    (huns : ∀ t : ℕ, a + 1 ≤ t → t ≤ b → ¬ IsServed σ π t u) :
    ∑ k ∈ Finset.Icc 1 (b - a + 1), k ≤
      ∑ t ∈ Finset.Icc a b, age σ π (fun _ => 0) t u := by
  have htop : a + (b - a + 1) - 1 = b := by omega
  have hbij : ∑ t ∈ Finset.Icc a b, age σ π (fun _ => 0) t u =
      ∑ k ∈ Finset.Icc 1 (b - a + 1), age σ π (fun _ => 0) (a + k - 1) u := by
    have h := sum_Icc_shift_eq_interval (fun t => age σ π (fun _ => 0) t u)
      ha (by omega : 1 ≤ b - a + 1)
    rwa [htop] at h
  rw [hbij]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hstep := age_add_of_unserved (fun _ => 0) a (k - 1) u (π := π)
    fun s hs1 hs2 => huns (a + s) (by omega) (by omega)
  have h1 := one_le_age σ π (fun _ => 0) ha u
  have hslot : a + k - 1 = a + (k - 1) := by omega
  rw [hslot, hstep]
  omega

/-- Adversarial 3-user channel sequence over horizon $T = 26$ refuting the Appendix Case 3
dominance claim at `comsnets.tex:628`. -/
def case3CounterEnv : ChannelEnv 3 :=
  fun t u =>
    if t = 1 then ChannelState.good
    else if t = 2 then if u = 1 then ChannelState.good else ChannelState.bad
    else if t = 3 then if u = 0 then ChannelState.good else ChannelState.bad
    else if t = 7 then if u = 0 ∨ u = 2 then ChannelState.good else ChannelState.bad
    else if t = 8 then if u = 2 then ChannelState.good else ChannelState.bad
    else if t = 11 then if u = 1 then ChannelState.good else ChannelState.bad
    else ChannelState.bad

/-- `MA-CSIT` schedule on `case3CounterEnv` from initial age $0$:
serves $1 \mapsto 0$, $2 \mapsto 1$, $3 \mapsto 0$, $7 \mapsto 2$, $8 \mapsto 2$, $11 \mapsto 1$. -/
def case3CounterMA : Schedule 3 :=
  fun t =>
    if t = 1 then some 0
    else if t = 2 then some 1
    else if t = 3 then some 0
    else if t = 7 then some 2
    else if t = 8 then some 2
    else if t = 11 then some 1
    else none

private def case3CounterCand : Schedule 3 :=
  fun t =>
    if t = 1 then some 0
    else if t = 2 then some 1
    else if t = 3 then some 0
    else if t = 7 then some 0
    else if t = 8 then some 2
    else if t = 11 then some 1
    else none

/-- Formal counterexample for Appendix Case 3 (`comsnets.tex:628`):
On `case3CounterEnv` over $T = 26$, `case3CounterMA` is a genuine `MA-CSIT` schedule with
consecutive intervals $I_0 = [3..6]$ ($I_0 = 4, u_{\max}^0 = 2$),
$I_1 = [7..10]$ ($I_1 = 4, u_{\max}^1 = 1$), and $I_2 = [11..26]$ ($I_2 = 16, u_{\max}^2 = 0$),
satisfying the exact Case 3 condition $l_2 = 11 - 3 = 8 = I_0 + I_1$, yet for **every** offline
optimal schedule `πOpt` (`IsOfflineOptimal case3CounterEnv (fun _ => 0) 26 πOpt`, which is
inhabited), `OPT` incurs strictly **smaller** AoI cost on $u_{\max}^2 = 0$ over $I_2$ ($200 < 264$),
refuting the claim at `comsnets.tex:628`. -/
theorem errata_appendix_case3_counterexample :
    IsMACSITSchedule case3CounterEnv case3CounterMA (fun _ => 0) ∧
    (∃ (intv₀ intv₁ intv₂ : MACSITInterval 3 case3CounterEnv case3CounterMA (fun _ => 0)),
      intv₀.tStart = 3 ∧ intv₀.length = 4 ∧ intv₀.maxUser = 2 ∧
      intv₁.tStart = 7 ∧ intv₁.length = 4 ∧ intv₁.maxUser = 1 ∧
      intv₂.tStart = 11 ∧ intv₂.length = 16 ∧ intv₂.maxUser = 0 ∧
      IsServed case3CounterEnv case3CounterMA 3 0 ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ 11 - 3 → ¬ IsServed case3CounterEnv case3CounterMA (3 + s) 0) ∧
      11 - 3 = intv₀.length + intv₁.length) ∧
    (∃ πOpt : Schedule 3, IsOfflineOptimal case3CounterEnv (fun _ => 0) 26 πOpt) ∧
    (∀ πOpt : Schedule 3, IsOfflineOptimal case3CounterEnv (fun _ => 0) 26 πOpt →
      intervalUserCost case3CounterEnv πOpt (fun _ => 0) 11 16 0 <
        intervalUserCost case3CounterEnv case3CounterMA (fun _ => 0) 11 16 0) := by
  classical
  have hMA : IsMACSITSchedule case3CounterEnv case3CounterMA (fun _ => 0) := by
    rw [isMACSITSchedule_iff]
    intro t ht
    by_cases hlt : t ≤ 11
    · simp only [age_eq_simAgeVec]
      interval_cases t <;> decide
    · have hbad : ∀ u : Fin 3, case3CounterEnv t u = ChannelState.bad := fun u => by
        have : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 11 := by omega
        simp [case3CounterEnv, this]
      have hnone : case3CounterMA t = none := by
        have : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 11 := by omega
        simp [case3CounterMA, this]
      exact ⟨fun ⟨u, hgood⟩ => by rw [hbad u] at hgood; contradiction, fun _ => hnone⟩
  let intv₀ : MACSITInterval 3 case3CounterEnv case3CounterMA (fun _ => 0) :=
    { tStart := 3, length := 4, maxUser := 2
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  let intv₁ : MACSITInterval 3 case3CounterEnv case3CounterMA (fun _ => 0) :=
    { tStart := 7, length := 4, maxUser := 1
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  let intv₂ : MACSITInterval 3 case3CounterEnv case3CounterMA (fun _ => 0) :=
    { tStart := 11, length := 16, maxUser := 0
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  have hEx : ∃ c : ℕ, ∃ π : Schedule 3, totalAoI case3CounterEnv π (fun _ => 0) 26 = c :=
    ⟨_, case3CounterCand, rfl⟩
  let πMin := (Nat.find_spec hEx).choose
  have hπMin : totalAoI case3CounterEnv πMin (fun _ => 0) 26 = Nat.find hEx :=
    (Nat.find_spec hEx).choose_spec
  have hOptMin : IsOfflineOptimal case3CounterEnv (fun _ => 0) 26 πMin := by
    rw [isOfflineOptimal_iff]; intro π; rw [hπMin]; exact Nat.find_min' hEx ⟨π, rfl⟩
  refine ⟨hMA, ⟨intv₀, intv₁, intv₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, fun s hs1 hs2 => by interval_cases s <;> decide, rfl⟩, ⟨πMin, hOptMin⟩, ?_⟩
  intro πOpt hOpt
  have hCand : totalAoI case3CounterEnv case3CounterCand (fun _ => 0) 26 = 623 := by
    rw [totalAoI_def]
    simp only [age_eq_simAgeVec]
    decide
  have hOptLe : totalAoI case3CounterEnv πOpt (fun _ => 0) 26 ≤ 623 := by
    rw [isOfflineOptimal_iff] at hOpt; have := hOpt case3CounterCand; omega
  have hSvd7 : IsServed case3CounterEnv πOpt 7 0 := by
    by_contra hns7
    have hu0a := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 1) (b := 2) le_rfl (by decide)
      0 (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t; decide))
    have hu0b := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 3) (b := 26)
      (by decide) (by decide) 0 fun t ht1 ht2 => by
        by_cases ht7 : t = 7
        · rwa [ht7]
        · exact not_isServed_of_bad (by interval_cases t <;> first | exact absurd rfl ht7 | decide)
    have hu1a := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 1) (b := 1) le_rfl le_rfl
      1 (fun t ht1 ht2 => by omega)
    have hu1b := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 2) (b := 10)
      (by decide) (by decide) 1
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu1c := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 11) (b := 26)
      (by decide) (by decide) 1
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu2a := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 1) (b := 6) le_rfl (by decide)
      2 (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu2b := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 7) (b := 7)
      (by decide) le_rfl 2 (fun t ht1 ht2 => by omega)
    have hu2c := unserved_run_Icc_cost_ge case3CounterEnv πOpt (a := 8) (b := 26)
      (by decide) (by decide) 2
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hSplitU0 := sum_Icc_split (fun t => age case3CounterEnv πOpt (fun _ => 0) t 0)
      (a := 1) (b := 2) (c := 26) (by decide) (by decide)
    have hSplitU1a := sum_Icc_split (fun t => age case3CounterEnv πOpt (fun _ => 0) t 1)
      (a := 1) (b := 1) (c := 26) (by decide) (by decide)
    have hSplitU1b := sum_Icc_split (fun t => age case3CounterEnv πOpt (fun _ => 0) t 1)
      (a := 2) (b := 10) (c := 26) (by decide) (by decide)
    have hSplitU2a := sum_Icc_split (fun t => age case3CounterEnv πOpt (fun _ => 0) t 2)
      (a := 1) (b := 6) (c := 26) (by decide) (by decide)
    have hSplitU2b := sum_Icc_split (fun t => age case3CounterEnv πOpt (fun _ => 0) t 2)
      (a := 7) (b := 7) (c := 26) (by decide) (by decide)
    norm_num at hSplitU0 hSplitU1a hSplitU1b hSplitU2a hSplitU2b
    rw [totalAoI_def, Finset.sum_comm] at hOptLe
    have hSum3 : ∑ u : Fin 3, ∑ t ∈ Finset.Icc 1 26, age case3CounterEnv πOpt (fun _ => 0) t u =
        (∑ t ∈ Finset.Icc 1 26, age case3CounterEnv πOpt (fun _ => 0) t 0) +
          (∑ t ∈ Finset.Icc 1 26, age case3CounterEnv πOpt (fun _ => 0) t 1) +
          (∑ t ∈ Finset.Icc 1 26, age case3CounterEnv πOpt (fun _ => 0) t 2) := by
      rw [Fin.sum_univ_three]
    rw [hSum3, hSplitU0, hSplitU1a, hSplitU1b, hSplitU2a, hSplitU2b] at hOptLe
    norm_num at hu0a hu0b hu1a hu1b hu1c hu2a hu2b hu2c
    have hs1 : (∑ k ∈ Finset.Icc 1 2, k) = 3 := by decide
    have hs2 : (∑ k ∈ Finset.Icc 1 24, k) = 300 := by decide
    have hs3 : (∑ k ∈ Finset.Icc 1 1, k) = 1 := by decide
    have hs4 : (∑ k ∈ Finset.Icc 1 9, k) = 45 := by decide
    have hs5 : (∑ k ∈ Finset.Icc 1 16, k) = 136 := by decide
    have hs6 : (∑ k ∈ Finset.Icc 1 6, k) = 21 := by decide
    have hs7 : (∑ k ∈ Finset.Icc 1 19, k) = 190 := by decide
    omega
  have hOptCost : intervalUserCost case3CounterEnv πOpt (fun _ => 0) 11 16 0 = 200 := by
    have hBad8_26 : ∀ s : ℕ, 1 ≤ s → s ≤ 19 → ¬ IsServed case3CounterEnv πOpt (7 + s) 0 :=
      fun s hs1 hs2 => not_isServed_of_bad (by interval_cases s <;> decide)
    have hAge11 : age case3CounterEnv πOpt (fun _ => 0) 11 0 = 5 := by
      have h := age_add_of_unserved (fun _ => 0) 7 4 0 (fun s hs1 hs2 => hBad8_26 s hs1 (by omega))
      rw [age_eq_one_of_isServed (fun _ => 0) (by decide) hSvd7] at h; exact h
    rw [intervalUserCost_def]
    have hcongr : ∑ t ∈ Finset.Icc 1 16, age case3CounterEnv πOpt (fun _ => 0) (11 + t - 1) 0 =
        ∑ t ∈ Finset.Icc 1 16, (t + 4) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      have hlin := age_add_of_bad_range (σ := case3CounterEnv) πOpt (fun _ => 0) 11 (t - 1) 0
        (fun s hs1 hs2 => by
          have hne : 11 + s ≠ 1 ∧ 11 + s ≠ 2 ∧ 11 + s ≠ 3 ∧ 11 + s ≠ 7 ∧
              11 + s ≠ 8 ∧ 11 + s ≠ 11 := by omega
          simp [case3CounterEnv, hne])
      have hslot : 11 + t - 1 = 11 + (t - 1) := by omega
      rw [hslot, hlin, hAge11]; omega
    rw [hcongr]; decide
  have hMACost : intervalUserCost case3CounterEnv case3CounterMA (fun _ => 0) 11 16 0 = 264 := by
    rw [intervalUserCost_def]
    simp only [age_eq_simAgeVec]
    decide
  omega

/-- Adversarial 3-user channel sequence over horizon $T = 21$ refuting the Appendix Case 2
equality $a_{i-1} = l_{J_{i-1}}^{i-1} = l_{i-1}$ at `comsnets.tex:574`. -/
def case2CounterEnv : ChannelEnv 3 :=
  fun t u =>
    if t = 1 then ChannelState.good
    else if t = 2 then if u = 1 then ChannelState.good else ChannelState.bad
    else if t = 3 then if u = 2 then ChannelState.good else ChannelState.bad
    else if t = 4 then if u = 0 then ChannelState.good else ChannelState.bad
    else if t = 6 then if u = 2 then ChannelState.good else ChannelState.bad
    else if t = 8 then ChannelState.good
    else if t = 9 then if u = 1 then ChannelState.good else ChannelState.bad
    else if t = 11 then if u = 0 then ChannelState.good else ChannelState.bad
    else ChannelState.bad

/-- `MA-CSIT` schedule on `case2CounterEnv` from initial age $0$:
serves $1 \mapsto 0$, $2 \mapsto 1$, $3 \mapsto 2$, $4 \mapsto 0$, $6 \mapsto 2$,
$8 \mapsto 1$, $9 \mapsto 1$, $11 \mapsto 0$. -/
def case2CounterMA : Schedule 3 :=
  fun t =>
    if t = 1 then some 0
    else if t = 2 then some 1
    else if t = 3 then some 2
    else if t = 4 then some 0
    else if t = 6 then some 2
    else if t = 8 then some 1
    else if t = 9 then some 1
    else if t = 11 then some 0
    else none

private def case2CounterCand : Schedule 3 :=
  fun t =>
    if t = 1 then some 0
    else if t = 2 then some 1
    else if t = 3 then some 2
    else if t = 4 then some 0
    else if t = 6 then some 2
    else if t = 8 then some 2
    else if t = 9 then some 1
    else if t = 11 then some 0
    else none

/-- Formal counterexample for Appendix Case 2 (`comsnets.tex:574`):
On `case2CounterEnv` over $T = 21$, `case2CounterMA` is a genuine `MA-CSIT` schedule with
$I_0 = [4..7]$ ($I_0 = 4$, partitioned into sub-intervals $[4..5]$ and $[6..7]$ so
$a_1 = l_1^0 = 6 - 4 = 2$ and $b_1 = 2$), $I_1 = [8..10]$ ($I_1 = 3, l_1 = 8 - 4 = 4$), and
$I_2 = [11..21]$ ($I_2 = 11, l_2 = 11 - 6 = 5$, satisfying $I_1 < l_2 < I_0 + I_1$). After
$T_{l_2}^2 = 6$, user $0$ (the $2^{\mathrm{nd}}$ Max-age user at the end of $I_0$, which
becomes $u_{\max}^1$) has a $\textsf{Bad}$ channel at slot $7$
(`case2CounterEnv 7 0 = ChannelState.bad`), while at slot $8$ all three users have $\textsf{Good}$
channels (`case2CounterEnv 8 0 = ChannelState.good`, `case2CounterEnv 8 2 = ChannelState.good`,
and `MA-CSIT` serves user $1$). Every offline optimal schedule `πOpt` serves $u_{\max}^2 = 2$ at
slot $8$, realizing the exact bullet-2 scenario of `comsnets.tex:572`, yet $a_1 = 2 \ne 4 = l_1$,
refuting `comsnets.tex:574`. -/
theorem errata_appendix_case2_a_ne_l :
    IsMACSITSchedule case2CounterEnv case2CounterMA (fun _ => 0) ∧
    (∃ (intv₀ intv₁ intv₂ : MACSITInterval 3 case2CounterEnv case2CounterMA (fun _ => 0))
       (sub₀₀ sub₀₁ : MACSITSubInterval case2CounterEnv case2CounterMA (fun _ => 0)),
      intv₀.tStart = 4 ∧ intv₀.length = 4 ∧ intv₀.maxUser = 1 ∧
      sub₀₀.tStart = 4 ∧ sub₀₀.length = 2 ∧
      sub₀₀.secondMaxUser = 2 ∧ sub₀₀.thirdMaxUser = 0 ∧
      sub₀₁.tStart = 6 ∧ sub₀₁.length = 2 ∧
      sub₀₁.secondMaxUser = 0 ∧ sub₀₁.thirdMaxUser = 2 ∧
      intv₁.tStart = 8 ∧ intv₁.length = 3 ∧ intv₁.maxUser = 0 ∧
      intv₂.tStart = 11 ∧ intv₂.length = 11 ∧ intv₂.maxUser = 2 ∧
      IsServed case2CounterEnv case2CounterMA 4 0 ∧
      IsServed case2CounterEnv case2CounterMA 6 2 ∧
      IsServed case2CounterEnv case2CounterMA 8 1 ∧
      case2CounterEnv 7 0 = ChannelState.bad ∧
      case2CounterEnv 8 0 = ChannelState.good ∧
      case2CounterEnv 8 2 = ChannelState.good ∧
      intv₁.length < 11 - 6 ∧ 11 - 6 < intv₀.length + intv₁.length ∧
      subResidueLength 4 6 ≠ 8 - 4) ∧
    (∃ πOpt : Schedule 3, IsOfflineOptimal case2CounterEnv (fun _ => 0) 21 πOpt) ∧
    (∀ πOpt : Schedule 3, IsOfflineOptimal case2CounterEnv (fun _ => 0) 21 πOpt →
      IsServed case2CounterEnv πOpt 8 2) := by
  classical
  have hMA : IsMACSITSchedule case2CounterEnv case2CounterMA (fun _ => 0) := by
    rw [isMACSITSchedule_iff]
    intro t ht
    by_cases hlt : t ≤ 11
    · simp only [age_eq_simAgeVec]
      interval_cases t <;> decide
    · have hbad : ∀ u : Fin 3, case2CounterEnv t u = ChannelState.bad := fun u => by
        have : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 6 ∧ t ≠ 8 ∧ t ≠ 9 ∧ t ≠ 11 := by omega
        simp [case2CounterEnv, this]
      have hnone : case2CounterMA t = none := by
        have : t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 6 ∧ t ≠ 8 ∧ t ≠ 9 ∧ t ≠ 11 := by omega
        simp [case2CounterMA, this]
      exact ⟨fun ⟨u, hgood⟩ => by rw [hbad u] at hgood; contradiction, fun _ => hnone⟩
  let sub₀₀ : MACSITSubInterval case2CounterEnv case2CounterMA (fun _ => 0) :=
    { tStart := 4, length := 2, maxUser := 1, secondMaxUser := 2, thirdMaxUser := 0
      one_le_tStart := by decide, one_le_length := by decide
      max_ne_second := by decide, max_ne_third := by decide, second_ne_third := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t; decide
      secondMaxUser_bad := fun t ht2 htl => by interval_cases t; decide }
  let sub₀₁ : MACSITSubInterval case2CounterEnv case2CounterMA (fun _ => 0) :=
    { tStart := 6, length := 2, maxUser := 1, secondMaxUser := 0, thirdMaxUser := 2
      one_le_tStart := by decide, one_le_length := by decide
      max_ne_second := by decide, max_ne_third := by decide, second_ne_third := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t; decide
      secondMaxUser_bad := fun t ht2 htl => by interval_cases t; decide }
  let intv₀ : MACSITInterval 3 case2CounterEnv case2CounterMA (fun _ => 0) :=
    { tStart := 4, length := 4, maxUser := 1
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  let intv₁ : MACSITInterval 3 case2CounterEnv case2CounterMA (fun _ => 0) :=
    { tStart := 8, length := 3, maxUser := 0
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  let intv₂ : MACSITInterval 3 case2CounterEnv case2CounterMA (fun _ => 0) :=
    { tStart := 11, length := 11, maxUser := 2
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := by decide
      maxUser_bad := fun t ht2 htl => by interval_cases t <;> decide }
  have hEx : ∃ c : ℕ, ∃ π : Schedule 3, totalAoI case2CounterEnv π (fun _ => 0) 21 = c :=
    ⟨_, case2CounterCand, rfl⟩
  let πMin := (Nat.find_spec hEx).choose
  have hπMin : totalAoI case2CounterEnv πMin (fun _ => 0) 21 = Nat.find hEx :=
    (Nat.find_spec hEx).choose_spec
  have hOptMin : IsOfflineOptimal case2CounterEnv (fun _ => 0) 21 πMin := by
    rw [isOfflineOptimal_iff]; intro π; rw [hπMin]; exact Nat.find_min' hEx ⟨π, rfl⟩
  refine ⟨hMA, ⟨intv₀, intv₁, intv₂, sub₀₀, sub₀₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by rw [subResidueLength_def]; decide⟩, ⟨πMin, hOptMin⟩, ?_⟩
  intro πOpt hOpt
  have hCand : totalAoI case2CounterEnv case2CounterCand (fun _ => 0) 21 = 337 := by
    rw [totalAoI_def]
    simp only [age_eq_simAgeVec]
    decide
  have hOptLe : totalAoI case2CounterEnv πOpt (fun _ => 0) 21 ≤ 337 := by
    rw [isOfflineOptimal_iff] at hOpt; have := hOpt case2CounterCand; omega
  by_contra hns8
  have hu2a := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 1) (b := 2) le_rfl (by decide)
    2 (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t; decide))
  have hu2b := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 3) (b := 5)
    (by decide) (by decide) 2
    (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
  have hu2c := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 6) (b := 21)
    (by decide) (by decide) 2 fun t ht1 ht2 => by
      by_cases ht8 : t = 8
      · rwa [ht8]
      · exact not_isServed_of_bad (by interval_cases t <;> first | exact absurd rfl ht8 | decide)
  have hSplitU2a := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 2)
    (a := 1) (b := 2) (c := 21) (by decide) (by decide)
  have hSplitU2b := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 2)
    (a := 3) (b := 5) (c := 21) (by decide) (by decide)
  norm_num at hSplitU2a hSplitU2b
  rw [totalAoI_def, Finset.sum_comm] at hOptLe
  have hSum3 : ∑ u : Fin 3, ∑ t ∈ Finset.Icc 1 21, age case2CounterEnv πOpt (fun _ => 0) t u =
      (∑ t ∈ Finset.Icc 1 21, age case2CounterEnv πOpt (fun _ => 0) t 0) +
        (∑ t ∈ Finset.Icc 1 21, age case2CounterEnv πOpt (fun _ => 0) t 1) +
        (∑ t ∈ Finset.Icc 1 21, age case2CounterEnv πOpt (fun _ => 0) t 2) := by
    rw [Fin.sum_univ_three]
  rw [hSum3, hSplitU2a, hSplitU2b] at hOptLe
  norm_num at hu2a hu2b hu2c
  have hs1 : (∑ k ∈ Finset.Icc 1 1, k) = 1 := by decide
  have hs2 : (∑ k ∈ Finset.Icc 1 2, k) = 3 := by decide
  have hs3 : (∑ k ∈ Finset.Icc 1 3, k) = 6 := by decide
  have hs7 : (∑ k ∈ Finset.Icc 1 7, k) = 28 := by decide
  have hs11 : (∑ k ∈ Finset.Icc 1 11, k) = 66 := by decide
  have hs13 : (∑ k ∈ Finset.Icc 1 13, k) = 91 := by decide
  have hs16 : (∑ k ∈ Finset.Icc 1 16, k) = 136 := by decide
  by_cases h0 : IsServed case2CounterEnv πOpt 8 0
  · have hns1_8 : ¬ IsServed case2CounterEnv πOpt 8 1 :=
      fun h1 => absurd (isServed_unique h0 h1) (by decide)
    have hu0a := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 1) (b := 3)
      le_rfl (by decide) 0 (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu0b := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 4) (b := 7)
      (by decide) (by decide) 0
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu0c := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 8) (b := 10)
      (by decide) (by decide) 0
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu0d := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 11) (b := 21)
      (by decide) (by decide) 0
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu1a := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 1) (b := 1)
      le_rfl le_rfl 1 (fun t ht1 ht2 => by omega)
    have hu1b := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 2) (b := 8)
      (by decide) (by decide) 1 fun t ht1 ht2 => by
        by_cases ht8 : t = 8
        · rwa [ht8]
        · exact not_isServed_of_bad (by interval_cases t <;> first | exact absurd rfl ht8 | decide)
    have hu1c := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 9) (b := 21)
      (by decide) (by decide) 1
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hSplitU0a := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 0)
      (a := 1) (b := 3) (c := 21) (by decide) (by decide)
    have hSplitU0b := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 0)
      (a := 4) (b := 7) (c := 21) (by decide) (by decide)
    have hSplitU0c := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 0)
      (a := 8) (b := 10) (c := 21) (by decide) (by decide)
    have hSplitU1a := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 1)
      (a := 1) (b := 1) (c := 21) (by decide) (by decide)
    have hSplitU1b := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 1)
      (a := 2) (b := 8) (c := 21) (by decide) (by decide)
    norm_num at hSplitU0a hSplitU0b hSplitU0c hSplitU1a hSplitU1b
    rw [hSplitU0a, hSplitU0b, hSplitU0c, hSplitU1a, hSplitU1b] at hOptLe
    norm_num at hu0a hu0b hu0c hu0d hu1a hu1b hu1c
    have hs4 : (∑ k ∈ Finset.Icc 1 4, k) = 10 := by decide
    omega
  · have hu0a := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 1) (b := 3)
      le_rfl (by decide) 0 (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu0b := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 4) (b := 10)
      (by decide) (by decide) 0 fun t ht1 ht2 => by
        by_cases ht8 : t = 8
        · rwa [ht8]
        · exact not_isServed_of_bad (by interval_cases t <;> first | exact absurd rfl ht8 | decide)
    have hu0c := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 11) (b := 21)
      (by decide) (by decide) 0
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu1a := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 1) (b := 1)
      le_rfl le_rfl 1 (fun t ht1 ht2 => by omega)
    have hu1b := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 2) (b := 7)
      (by decide) (by decide) 1
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hu1c := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 8) (b := 8)
      (by decide) le_rfl 1 (fun t ht1 ht2 => by omega)
    have hu1d := unserved_run_Icc_cost_ge case2CounterEnv πOpt (a := 9) (b := 21)
      (by decide) (by decide) 1
      (fun t ht1 ht2 => not_isServed_of_bad (by interval_cases t <;> decide))
    have hSplitU0a := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 0)
      (a := 1) (b := 3) (c := 21) (by decide) (by decide)
    have hSplitU0b := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 0)
      (a := 4) (b := 10) (c := 21) (by decide) (by decide)
    have hSplitU1a := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 1)
      (a := 1) (b := 1) (c := 21) (by decide) (by decide)
    have hSplitU1b := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 1)
      (a := 2) (b := 7) (c := 21) (by decide) (by decide)
    have hSplitU1c := sum_Icc_split (fun t => age case2CounterEnv πOpt (fun _ => 0) t 1)
      (a := 8) (b := 8) (c := 21) (by decide) (by decide)
    norm_num at hSplitU0a hSplitU0b hSplitU1a hSplitU1b hSplitU1c
    rw [hSplitU0a, hSplitU0b, hSplitU1a, hSplitU1b, hSplitU1c] at hOptLe
    norm_num at hu0a hu0b hu0c hu1a hu1b hu1c hu1d
    have hs6 : (∑ k ∈ Finset.Icc 1 6, k) = 21 := by decide
    omega

end

end Papers.arxiv_2109_12353
