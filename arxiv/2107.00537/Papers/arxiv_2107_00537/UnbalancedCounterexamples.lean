module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_00537.Counterexamples
public import Papers.arxiv_2107_00537.EmpiricalCurve
public import Papers.arxiv_2107_00537.Setting
public import Papers.arxiv_2107_00537.VarianceReduction

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sections 5.3–5.4 Counterexamples: Unbalanced RCT Failures and Balanced RCT Optimality

This module formalizes Sections 5.3 and 5.4 of Christophe Renaudin and Matthieu Martin,
*About evaluation metrics for contextual uplift modeling* (`arXiv:2107.00537v3`), under standard
Lean axioms:

- **Section 5.3 (Toy Example 2: Unbalanced RCT Failure & Balanced RCT Optimality)**: uniform
  propensity `q₀`, Table 4 slopes, concavity and non-distinguishing optimality of `catITE`
  (`toyExample2_uniform_rct_concavity_and_3block_opt`), strict inversion at `q₀ = 3 / 4`
  (`toyExample2_unbalanced_RCT_inversion`) plus an explicit `N = 16` finite-dataset realization
  (`exists_finite_dataset_toyExample2_inversion`), and global optimality of `catITE` across all
  4-group distinguishing orderings when `q₀ = 1 / 2`
  (`toyExample2_balanced_RCT_global_optimality`).
- **Section 5.4 (Toy Example 3: Unbalanced RCT with Identical Model Capacity)**: the genuine
  2-group mutually independent Bernoulli probability measure `twoGroupBernoulliMeasure`, Table 5
  slopes and conditional independence identities (`twoGroupBernoulliMeasure_table5_identities`),
  the general inversion theorem for all `q₀ ∈ (0, 1) \ {1 / 2}`
  (`exists_twoGroup_unbalanced_inversion`), the concrete `toyExample3_concrete_inversion` at
  `q₀ = 1 / 10`, and the `q₀ = 1 / 2` global optimality theorem (`Remark 9`,
  `toyExample3_balanced_RCT_optimality`).

## Main declarations

- `Papers.arxiv_2107_00537.toyExample2_uniform_rct_concavity_and_3block_opt`,
  `Papers.arxiv_2107_00537.toyExample2_unbalanced_RCT_inversion`,
  `Papers.arxiv_2107_00537.exists_finite_dataset_toyExample2_inversion`,
  `Papers.arxiv_2107_00537.toyExample2_balanced_RCT_global_optimality`.
- `Papers.arxiv_2107_00537.twoGroupBernoulliMeasure`,
  `Papers.arxiv_2107_00537.twoGroupBernoulliMeasure_table5_identities`,
  `Papers.arxiv_2107_00537.twoGroupV1AUNUC`, `Papers.arxiv_2107_00537.twoGroupV1DeltaAUNUC`,
  `Papers.arxiv_2107_00537.exists_twoGroup_unbalanced_inversion`,
  `Papers.arxiv_2107_00537.toyExample3_concrete_inversion`,
  `Papers.arxiv_2107_00537.toyExample3_balanced_RCT_optimality`.

## Source correspondence

Source: `main.tex` (`arXiv:2107.00537v3`, lines 917–1012,
Tables 4–5, `\label{eq:inversion}`, Remark 9).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_00537

noncomputable section

/-! ### Part 4: Section 5.3 — Toy Example 2: Unbalanced RCT Dataset Failure -/

section ToyExample2

/-- Under constant RCT propensity $q(c) = q_0 \in (0, 1)$, the three `catITE` slopes
$q_0 > q_0 - 1/2 > q_0 - 1$ are strictly decreasing (concave uplift curve), and `catITE` maximizes
`fourGroupV1AUNUC` among all non-distinguishing 3-block models `uHatN`. -/
theorem toyExample2_uniform_rct_concavity_and_3block_opt (q₀ : ℝ) (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let q : ResponseCategory → ℝ := fun _ ↦ q₀
    let hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hq₀
    fourGroupV1CondSlope q hq .CO = q₀ ∧
      fourGroupV1MergedSlope q hq = q₀ - 1 / 2 ∧
      fourGroupV1CondSlope q hq .SD = q₀ - 1 ∧
      fourGroupV1CondSlope q hq .CO > fourGroupV1MergedSlope q hq ∧
      fourGroupV1MergedSlope q hq > fourGroupV1CondSlope q hq .SD ∧
      (∀ uHatN : ResponseCategory → ℝ,
        fourGroupV1AUNUC q hq uHatN ≤ fourGroupV1AUNUC q hq catITE) := by
  intro q hq
  have hs := fourGroupV1CondSlope_eq q hq
  have hm := fourGroupV1MergedSlope_eq q hq
  have hsCO : fourGroupV1CondSlope q hq .CO = q₀ := hs.1
  have hsSD : fourGroupV1CondSlope q hq .SD = q₀ - 1 := hs.2.2.2
  have hsMid : fourGroupV1MergedSlope q hq = q₀ - 1 / 2 := hm
  have hseg_true := fourGroupThreeBlockSegments_catITE q hq
  have hval_true : fourGroupV1AUNUC q hq catITE = q₀ / 2 - 5 / 32 := by
    rw [fourGroupV1AUNUC_def, hseg_true, piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    ring
  refine ⟨hsCO, hsMid, hsSD, by linarith, by linarith, fun uHatN ↦ ?_⟩
  rw [hval_true, fourGroupV1AUNUC_def]
  simp only [fourGroupThreeBlockSegments_def]
  split_ifs
  all_goals
    rw [piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    linarith

/-- Under uniform unbalanced RCT propensity $q_0 = 3/4$, the 4-group distinguishing model
`uHatD := (CO ↦ 1, ST ↦ 1/2, LC ↦ -1/2, SD ↦ -1)` (which sorts the four groups as
`(CO, ST, LC, SD)`) achieves strictly higher expected `AUNUC` (`15 / 64 > 7 / 32`) and
$\Delta\mathrm{AUNUC}$ (`7 / 64 > 3 / 32`) than the true uplift `catITE`. -/
theorem toyExample2_unbalanced_RCT_inversion :
    let q : ResponseCategory → ℝ := fun _ ↦ 3 / 4
    let hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    let ord : Fin 4 → ResponseCategory := ![.CO, .ST, .LC, .SD]
    let uHatD : ResponseCategory → ℝ := fun
      | .CO => 1
      | .ST => 1 / 2
      | .LC => -1 / 2
      | .SD => -1
    (∀ i j : Fin 4, i < j → uHatD (ord j) < uHatD (ord i)) ∧
      fourGroupV1AUNUC q hq catITE = 7 / 32 ∧
      fourGroupV1AUNUCDist q hq ord = 15 / 64 ∧
      fourGroupV1AUNUC q hq catITE < fourGroupV1AUNUCDist q hq ord ∧
      fourGroupV1DeltaAUNUC q hq catITE < fourGroupV1DeltaAUNUCDist q hq ord := by
  intro q hq ord uHatD
  have hs := fourGroupV1CondSlope_eq q hq
  have hm := fourGroupV1MergedSlope_eq q hq
  have hsCO : fourGroupV1CondSlope q hq .CO = 3 / 4 := hs.1
  have hsST : fourGroupV1CondSlope q hq .ST = 1 / 2 := by
    have h := hs.2.1; norm_num [q] at h; exact h
  have hsLC : fourGroupV1CondSlope q hq .LC = 0 := hs.2.2.1
  have hsSD : fourGroupV1CondSlope q hq .SD = -1 / 4 := by
    have h := hs.2.2.2; norm_num [q] at h; linarith
  have hsMid : fourGroupV1MergedSlope q hq = 1 / 4 := by
    rw [hm]; norm_num [q]
  have hseg_true := fourGroupThreeBlockSegments_catITE q hq
  have ha_true : fourGroupV1AUNUC q hq catITE = 7 / 32 := by
    rw [fourGroupV1AUNUC_def, hseg_true, piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    norm_num
  have ha_dist : fourGroupV1AUNUCDist q hq ord = 15 / 64 := by
    rw [fourGroupV1AUNUCDist_def, fourGroupFourBlockSegments_def, piecewiseLinearBlockAUNUC_four]
    simp only [ord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsCO, hsST, hsLC, hsSD]; norm_num
  have hd_true : fourGroupV1DeltaAUNUC q hq catITE = 3 / 32 := by
    rw [fourGroupV1DeltaAUNUC_def, ha_true, hseg_true, piecewiseLinearEndHeight_three, hsCO,
      hsMid, hsSD]
    norm_num
  have hd_dist : fourGroupV1DeltaAUNUCDist q hq ord = 7 / 64 := by
    rw [fourGroupV1DeltaAUNUCDist_def, ha_dist, fourGroupFourBlockSegments_def,
      piecewiseLinearEndHeight_four]
    simp only [ord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsCO, hsST, hsLC, hsSD]; norm_num
  refine ⟨?_, ha_true, ha_dist, by linarith, by linarith⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ord, uHatD] <;>
    (first | exact absurd hij (by decide) | norm_num)

private def catOut16 (m : ℕ) : Bool :=
  if m < 4 then decide (m % 4 < 3)
  else if m < 8 then true
  else if m < 12 then false
  else decide (3 ≤ m % 4)

private def σ16 (m : ℕ) : ℕ :=
  if m < 4 then m else if m < 8 then m + 4 else if m < 12 then m - 4 else m

/-- Explicit finite $N = 16$ unbalanced RCT dataset (`4` units per category, `3` treated and `1`
control in every category so $q_0 = 3/4$ uniformly, with realized outcomes
`y i = catOutcome (x i) (t i)`) for which `uHatD` achieves strictly higher `empiricalAUNUC` and
`deltaAUNUC` than `catITE` under `IsDecreasingScorePerm`. -/
theorem exists_finite_dataset_toyExample2_inversion :
    ∃ (x : Fin 16 → ResponseCategory) (t y : Fin 16 → Bool)
      (ϕTrue ϕHat : Equiv.Perm (Fin 16)) (uHatD : ResponseCategory → ℝ),
      (∀ i : Fin 16, y i = catOutcome (x i) (t i)) ∧
      (∀ c : ResponseCategory,
        (Finset.univ.filter fun i : Fin 16 ↦ x i = c).card = 4 ∧
        (Finset.univ.filter fun i : Fin 16 ↦ x i = c ∧ t i = true).card = 3) ∧
      IsDecreasingScorePerm catITE x ϕTrue ∧
      IsDecreasingScorePerm uHatD x ϕHat ∧
      empiricalAUNUC 16 ϕTrue y t < empiricalAUNUC 16 ϕHat y t ∧
      deltaAUNUC 16 ϕTrue y t < deltaAUNUC 16 ϕHat y t := by
  let x : Fin 16 → ResponseCategory := fun i ↦
    if i.1 < 4 then .CO else if i.1 < 8 then .ST else if i.1 < 12 then .LC else .SD
  let t : Fin 16 → Bool := fun i ↦ decide (i.1 % 4 < 3)
  let y : Fin 16 → Bool := fun i ↦ catOutcome (x i) (t i)
  let uHatD : ResponseCategory → ℝ := fun
    | .CO => 1
    | .ST => 1 / 2
    | .LC => -1 / 2
    | .SD => -1
  let ϕHat : Equiv.Perm (Fin 16) := Equiv.refl (Fin 16)
  let σ : Fin 16 → Fin 16 := fun i ↦
    if h1 : i.1 < 4 then i
    else if h2 : i.1 < 8 then ⟨i.1 + 4, by omega⟩
    else if h3 : i.1 < 12 then ⟨i.1 - 4, by omega⟩
    else i
  have hσInv : Function.Involutive σ := fun i ↦ by
    ext; dsimp only [σ]
    by_cases h4 : i.1 < 4
    · simp [h4]
    · by_cases h8 : i.1 < 8
      · have h1 : ¬ i.1 + 4 < 4 := by omega
        have h2 : ¬ i.1 + 4 < 8 := by omega
        have h3 : i.1 + 4 < 12 := by omega
        simp [h4, h8, h1, h2, h3]
      · by_cases h12 : i.1 < 12
        · have h1 : ¬ i.1 - 4 < 4 := by omega
          have h2 : i.1 - 4 < 8 := by omega
          simp [h4, h8, h12, h1, h2]
          omega
        · simp [h4, h8, h12]
  let ϕTrue : Equiv.Perm (Fin 16) := ⟨σ, σ, hσInv, hσInv⟩
  have hdecTrue : IsDecreasingScorePerm catITE x ϕTrue := by
    intro i j hij
    change catITE (x (σ j)) ≤ catITE (x (σ i))
    have hlt : i.1 < j.1 := hij
    have hc (k : Fin 16) :
        catITE (x (σ k)) = if k.1 < 4 then 1 else if k.1 < 12 then 0 else -1 := by
      dsimp only [σ, x]
      by_cases h4 : k.1 < 4
      · simp [h4]
      · by_cases h8 : k.1 < 8
        · have h4' : ¬ k.1 + 4 < 4 := by omega
          have h8' : ¬ k.1 + 4 < 8 := by omega
          have h12' : k.1 + 4 < 12 := by omega
          have hk12 : k.1 < 12 := by omega
          simp [h4, h8, h4', h8', h12', hk12]
        · by_cases h12 : k.1 < 12
          · have h4' : ¬ k.1 - 4 < 4 := by omega
            have h8' : k.1 - 4 < 8 := by omega
            simp [h4, h8, h12, h4', h8']
          · simp [h4, h8, h12]
    rw [hc i, hc j]
    split_ifs <;> linarith
  have hdecHat : IsDecreasingScorePerm uHatD x ϕHat := by
    intro i j hij
    change uHatD (x j) ≤ uHatD (x i)
    have hlt : i.1 < j.1 := hij
    have hu (k : Fin 16) :
        uHatD (x k) =
          if k.1 < 4 then 1 else if k.1 < 8 then 1 / 2 else if k.1 < 12 then -1 / 2 else -1 := by
      dsimp only [x]
      split_ifs <;> simp [uHatD]
    rw [hu i, hu j]
    split_ifs <;> linarith
  have hwt (i : Fin 16) :
      v1IntB (y (ϕTrue i)) (t (ϕTrue i)) =
        v1IntB (catOut16 (σ16 i.1)) (decide (σ16 i.1 % 4 < 3)) := by
    have hσ_val : (ϕTrue i).1 = σ16 i.1 := by
      change (σ i).1 = σ16 i.1
      dsimp only [σ, σ16]
      split_ifs <;> rfl
    dsimp only [y, x, t, catOut16]
    rw [hσ_val]
    by_cases h4 : σ16 i.1 < 4
    · simp [h4]
    · by_cases h8 : σ16 i.1 < 8
      · simp [h4, h8]
      · by_cases h12 : σ16 i.1 < 12
        · simp [h4, h8, h12]
        · have hnot : (!decide (σ16 i.1 % 4 < 3)) = decide (3 ≤ σ16 i.1 % 4) := by
            cases hdec : decide (σ16 i.1 % 4 < 3) <;> simp_all
          simp [h4, h8, h12, hnot]
  have hwh (i : Fin 16) :
      v1IntB (y (ϕHat i)) (t (ϕHat i)) = v1IntB (catOut16 i.1) (decide (i.1 % 4 < 3)) := by
    dsimp only [y, x, t, ϕHat, Equiv.refl_apply, catOut16]
    by_cases h4 : i.1 < 4
    · simp [h4]
    · by_cases h8 : i.1 < 8
      · simp [h4, h8]
      · by_cases h12 : i.1 < 12
        · simp [h4, h8, h12]
        · have hnot : (!decide (i.1 % 4 < 3)) = decide (3 ≤ i.1 % 4) := by
            cases hdec : decide (i.1 % 4 < 3) <;> simp_all
          simp [h4, h8, h12, hnot]
  have haux_cmp :
      (trapSumAux (fun m ↦ v1IntB (catOut16 (σ16 m)) (decide (σ16 m % 4 < 3))) 16).2 <
        (trapSumAux (fun m ↦ v1IntB (catOut16 m) (decide (m % 4 < 3))) 16).2 := by
    decide
  have haux_end :
      (trapSumAux (fun m ↦ v1IntB (catOut16 (σ16 m)) (decide (σ16 m % 4 < 3))) 16).1 =
        (trapSumAux (fun m ↦ v1IntB (catOut16 m) (decide (m % 4 < 3))) 16).1 := by
    decide
  have hsum_cmp :
      (∑ k ∈ Finset.range 16,
          ((∑ i ∈ Finset.range k, v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3))) +
           (∑ i ∈ Finset.range (k + 1), v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3))))) <
        (∑ k ∈ Finset.range 16,
          ((∑ i ∈ Finset.range k, v1IntB (catOut16 i) (decide (i % 4 < 3))) +
           (∑ i ∈ Finset.range (k + 1), v1IntB (catOut16 i) (decide (i % 4 < 3))))) := by
    rw [← trapSumAux_snd, ← trapSumAux_snd]
    exact haux_cmp
  have hsum_end :
      (∑ i ∈ Finset.range 16, v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3))) =
        (∑ i ∈ Finset.range 16, v1IntB (catOut16 i) (decide (i % 4 < 3))) := by
    rw [← trapSumAux_fst, ← trapSumAux_fst]
    exact haux_end
  have hsumV1_true {k : ℕ} (hk : k ≤ 16) :
      empiricalV1 16 ϕTrue y t k =
        (1 / (16 : ℝ)) *
          ((∑ i ∈ Finset.range k, v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3)) : ℤ) : ℝ) := by
    rw [empiricalV1_def]
    congr 1
    have hs : (∑ i ∈ (Finset.univ : Finset (Fin 16)).filter (fun i ↦ i.1 < k),
        v1Step (y (ϕTrue i)) (t (ϕTrue i))) =
        ((∑ i ∈ (Finset.univ : Finset (Fin 16)).filter (fun i ↦ i.1 < k),
          v1IntB (y (ϕTrue i)) (t (ϕTrue i)) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ v1Step_eq_v1IntB _ _
    rw [hs, sum_filter_lt_eq_range (by omega) _
      (fun m ↦ v1IntB (catOut16 (σ16 m)) (decide (σ16 m % 4 < 3))) hwt hk]
  have hsumV1_hat {k : ℕ} (hk : k ≤ 16) :
      empiricalV1 16 ϕHat y t k =
        (1 / (16 : ℝ)) *
          ((∑ i ∈ Finset.range k, v1IntB (catOut16 i) (decide (i % 4 < 3)) : ℤ) : ℝ) := by
    rw [empiricalV1_def]
    congr 1
    have hs : (∑ i ∈ (Finset.univ : Finset (Fin 16)).filter (fun i ↦ i.1 < k),
        v1Step (y (ϕHat i)) (t (ϕHat i))) =
        ((∑ i ∈ (Finset.univ : Finset (Fin 16)).filter (fun i ↦ i.1 < k),
          v1IntB (y (ϕHat i)) (t (ϕHat i)) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ v1Step_eq_v1IntB _ _
    rw [hs, sum_filter_lt_eq_range (by omega) _
      (fun m ↦ v1IntB (catOut16 m) (decide (m % 4 < 3))) hwh hk]
  have ha_lt : empiricalAUNUC 16 ϕTrue y t < empiricalAUNUC 16 ϕHat y t := by
    rw [empiricalAUNUC_eq_trapezoidal (by norm_num), empiricalAUNUC_eq_trapezoidal (by norm_num)]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    have hL : (∑ k ∈ Finset.range 16,
        (empiricalV1 16 ϕTrue y t k + empiricalV1 16 ϕTrue y t (k + 1))) =
        (1 / (16 : ℝ)) *
          ((∑ k ∈ Finset.range 16,
            ((∑ i ∈ Finset.range k, v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3))) +
             (∑ i ∈ Finset.range (k + 1),
               v1IntB (catOut16 (σ16 i)) (decide (σ16 i % 4 < 3)))) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hsumV1_true hk.le, hsumV1_true hk, ← mul_add]
      push_cast; rfl
    have hR : (∑ k ∈ Finset.range 16,
        (empiricalV1 16 ϕHat y t k + empiricalV1 16 ϕHat y t (k + 1))) =
        (1 / (16 : ℝ)) *
          ((∑ k ∈ Finset.range 16,
            ((∑ i ∈ Finset.range k, v1IntB (catOut16 i) (decide (i % 4 < 3))) +
             (∑ i ∈ Finset.range (k + 1), v1IntB (catOut16 i) (decide (i % 4 < 3)))) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hsumV1_hat hk.le, hsumV1_hat hk, ← mul_add]
      push_cast; rfl
    rw [hL, hR]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    exact_mod_cast hsum_cmp
  have hend : empiricalV1 16 ϕTrue y t 16 = empiricalV1 16 ϕHat y t 16 := by
    rw [hsumV1_true le_rfl, hsumV1_hat le_rfl, hsum_end]
  have hd_lt : deltaAUNUC 16 ϕTrue y t < deltaAUNUC 16 ϕHat y t := by
    rw [deltaAUNUC_eq_sub_half (by norm_num), deltaAUNUC_eq_sub_half (by norm_num), hend]
    linarith
  have hrct_cards : ∀ c : ResponseCategory,
      (Finset.univ.filter fun i : Fin 16 ↦ x i = c).card = 4 ∧
      (Finset.univ.filter fun i : Fin 16 ↦ x i = c ∧ t i = true).card = 3 := by
    intro c; cases c <;> decide
  exact ⟨x, t, y, ϕTrue, ϕHat, uHatD, fun _ ↦ rfl, hrct_cards, hdecTrue, hdecHat, ha_lt, hd_lt⟩

/-- Under a balanced RCT ($q_0 = 1/2$), the four category slopes become $(1/2, 0, 0, -1/2)$, so
`catITE` achieves `3 / 32` and globally maximizes both `fourGroupV1AUNUCDist` and
`fourGroupV1DeltaAUNUCDist` across every injective 4-group ordering
`ord : Fin 4 → ResponseCategory`. -/
theorem toyExample2_balanced_RCT_global_optimality :
    let q : ResponseCategory → ℝ := fun _ ↦ 1 / 2
    let hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    fourGroupV1AUNUC q hq catITE = 3 / 32 ∧
      (∀ ord : Fin 4 → ResponseCategory, Function.Injective ord →
        fourGroupV1AUNUCDist q hq ord ≤ fourGroupV1AUNUC q hq catITE) ∧
      (∀ ord : Fin 4 → ResponseCategory, Function.Injective ord →
        fourGroupV1DeltaAUNUCDist q hq ord ≤ fourGroupV1DeltaAUNUC q hq catITE) := by
  intro q hq
  have hs := fourGroupV1CondSlope_eq q hq
  have hm := fourGroupV1MergedSlope_eq q hq
  have hsCO : fourGroupV1CondSlope q hq .CO = 1 / 2 := hs.1
  have hsST : fourGroupV1CondSlope q hq .ST = 0 := by
    have h := hs.2.1; norm_num [q] at h; exact h
  have hsLC : fourGroupV1CondSlope q hq .LC = 0 := hs.2.2.1
  have hsSD : fourGroupV1CondSlope q hq .SD = -1 / 2 := by
    rw [hs.2.2.2]; dsimp [q]; norm_num
  have hsMid : fourGroupV1MergedSlope q hq = 0 := by
    rw [hm]; norm_num [q]
  have hslope_eq : ∀ c : ResponseCategory, fourGroupV1CondSlope q hq c = (1 / 2 : ℝ) * catITE c :=
    fun c ↦ by cases c <;> simp [hsCO, hsST, hsLC, hsSD]; norm_num
  have hseg_true := fourGroupThreeBlockSegments_catITE q hq
  have ha_true : fourGroupV1AUNUC q hq catITE = 3 / 32 := by
    rw [fourGroupV1AUNUC_def, hseg_true, piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    norm_num
  have hd_true : fourGroupV1DeltaAUNUC q hq catITE = 3 / 32 := by
    rw [fourGroupV1DeltaAUNUC_def, ha_true, hseg_true, piecewiseLinearEndHeight_three, hsCO,
      hsMid, hsSD]
    norm_num
  have hcard : Fintype.card ResponseCategory = 4 := by
    rw [Fintype.card_eq_sum_ones, sum_responseCategory]
  have hdist_bound : ∀ ord : Fin 4 → ResponseCategory, Function.Injective ord →
      fourGroupV1AUNUCDist q hq ord ≤ 3 / 32 ∧ fourGroupV1DeltaAUNUCDist q hq ord ≤ 3 / 32 := by
    intro ord hinj
    have hbij : Function.Bijective ord := (Fintype.bijective_iff_injective_and_card ord).mpr
      ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
    let e : Fin 4 ≃ ResponseCategory := Equiv.ofBijective ord hbij
    have hsum_eq : catITE (ord 0) + catITE (ord 1) + catITE (ord 2) + catITE (ord 3) = 0 := by
      have hs' := Fintype.sum_equiv e (fun i ↦ catITE (ord i)) catITE fun _ ↦ rfl
      rw [Fin.sum_univ_four, sum_responseCategory] at hs'
      simp only [catITE_CO, catITE_ST, catITE_LC, catITE_SD] at hs'
      linarith
    have hbound : ∀ c : ResponseCategory, -1 ≤ catITE c ∧ catITE c ≤ 1 := fun c ↦ by
      cases c <;> norm_num
    have h0_le : catITE (ord 0) ≤ 1 := (hbound (ord 0)).2
    have h3_ge : -1 ≤ catITE (ord 3) := (hbound (ord 3)).1
    have h01_le : catITE (ord 0) + catITE (ord 1) ≤ 1 := by
      by_contra hlt; push Not at hlt
      have h0_eq : catITE (ord 0) = 1 := by
        rcases (show catITE (ord 0) = 1 ∨ catITE (ord 0) = 0 ∨ catITE (ord 0) = -1 by
          cases ord 0 <;> simp) with h | h | h <;> linarith [(hbound (ord 1)).2]
      have h1_eq : catITE (ord 1) = 1 := by
        rcases (show catITE (ord 1) = 1 ∨ catITE (ord 1) = 0 ∨ catITE (ord 1) = -1 by
          cases ord 1 <;> simp) with h | h | h <;> linarith
      have hord0 : ord 0 = .CO := by
        cases hc : ord 0 <;> simp only [hc, catITE_CO, catITE_ST, catITE_LC, catITE_SD] at h0_eq <;>
          first | rfl | norm_num at h0_eq
      have hord1 : ord 1 = .CO := by
        cases hc : ord 1 <;> simp only [hc, catITE_CO, catITE_ST, catITE_LC, catITE_SD] at h1_eq <;>
          first | rfl | norm_num at h1_eq
      exact Fin.zero_ne_one (hinj (hord0.trans hord1.symm))
    have ha_ord : fourGroupV1AUNUCDist q hq ord =
        (7 * catITE (ord 0) + 5 * catITE (ord 1) + 3 * catITE (ord 2) + catITE (ord 3)) / 64 := by
      rw [fourGroupV1AUNUCDist_def, fourGroupFourBlockSegments_def, piecewiseLinearBlockAUNUC_four,
        hslope_eq, hslope_eq, hslope_eq, hslope_eq]
      ring
    have hend_ord : piecewiseLinearEndHeight (fourGroupFourBlockSegments q hq ord) 0 = 0 := by
      rw [fourGroupFourBlockSegments_def, piecewiseLinearEndHeight_four, hslope_eq, hslope_eq,
        hslope_eq, hslope_eq]
      linarith
    have ha_le : fourGroupV1AUNUCDist q hq ord ≤ 3 / 32 := by
      rw [ha_ord]
      have hdecomp : 7 * catITE (ord 0) + 5 * catITE (ord 1) + 3 * catITE (ord 2) + catITE (ord 3) =
          2 * catITE (ord 0) + 2 * (catITE (ord 0) + catITE (ord 1)) - 2 * catITE (ord 3) +
            3 * (catITE (ord 0) + catITE (ord 1) + catITE (ord 2) + catITE (ord 3)) := by ring
      rw [hdecomp, hsum_eq]
      linarith
    have hd_le : fourGroupV1DeltaAUNUCDist q hq ord ≤ 3 / 32 := by
      rw [fourGroupV1DeltaAUNUCDist_def, hend_ord, zero_div, sub_zero]
      exact ha_le
    exact ⟨ha_le, hd_le⟩
  refine ⟨ha_true, fun ord hinj ↦ ?_, fun ord hinj ↦ ?_⟩
  · rw [ha_true]; exact (hdist_bound ord hinj).1
  · rw [hd_true]; exact (hdist_bound ord hinj).2

end ToyExample2

/-! ### Part 5: Section 5.4 — Toy Example 3: Unbalanced RCT with Identical Model Capacity -/

section ToyExample3

/-- Atom probability for the 2-group mutually independent Bernoulli probability space
`(g, t, y₁, y₀) : Bool × Bool × Bool × Bool`, where `g ∈ {false (X₁), true (X₂)}` is uniform `1/2`,
`t ~ Ber(q₀)`, `y₁ ~ Ber(β_g^1)`, and `y₀ ~ Ber(β_g^0)` mutually independently given `g`. -/
def twoGroupAtomProb (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ) (ω : Bool × Bool × Bool × Bool) : ℝ :=
  let (g, t, y₁, y₀) := ω
  let b1 := if g then β₂₁ else β₁₁
  let b0 := if g then β₂₀ else β₁₀
  (1 / 2 : ℝ) *
    (if t then q₀ else 1 - q₀) *
    (if y₁ then b1 else 1 - b1) *
    (if y₀ then b0 else 1 - b0)

theorem twoGroupAtomProb_def (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ) (ω : Bool × Bool × Bool × Bool) :
    twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω =
      (1 / 2 : ℝ) *
        (if ω.2.1 then q₀ else 1 - q₀) *
        (if ω.2.2.1 then (if ω.1 then β₂₁ else β₁₁) else 1 - (if ω.1 then β₂₁ else β₁₁)) *
        (if ω.2.2.2 then (if ω.1 then β₂₀ else β₁₀)
          else 1 - (if ω.1 then β₂₀ else β₁₀)) := rfl

theorem twoGroupAtomProb_nonneg {q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) (ω : Bool × Bool × Bool × Bool) :
    0 ≤ twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω := by
  rcases ω with ⟨g, t, y₁, y₀⟩
  simp only [twoGroupAtomProb]
  refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ?_) ?_) ?_
  · cases t <;> [exact sub_nonneg.mpr hq₀.2; exact hq₀.1]
  · cases g <;> cases y₁
    · exact sub_nonneg.mpr h11.2
    · exact h11.1
    · exact sub_nonneg.mpr h21.2
    · exact h21.1
  · cases g <;> cases y₀
    · exact sub_nonneg.mpr h10.2
    · exact h10.1
    · exact sub_nonneg.mpr h20.2
    · exact h20.1

theorem sum_twoGroupAtomProb_ennreal {q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ ω : Bool × Bool × Bool × Bool,
      ENNReal.ofReal (twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ twoGroupAtomProb_nonneg hq₀ h11 h10 h21 h20 ω)]
  have hsum : ∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, twoGroupAtomProb]
    norm_num
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- PMF for the 2-group independent Bernoulli probability model. -/
def twoGroupBernoulliPMF (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) : PMF (Bool × Bool × Bool × Bool) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω))
    (sum_twoGroupAtomProb_ennreal hq₀ h11 h10 h21 h20)

/-- Genuine 2-group Bernoulli probability measure `twoGroupBernoulliMeasure` on
`Bool × Bool × Bool × Bool`, modeling two equal-size groups `X₁` (`false`) and `X₂` (`true`),
uniform treatment `t ~ Ber(q₀)` independent of `(g, y₁, y₀)`, and mutually independent group
potential outcomes `y₁ ~ Ber(β_g^1)`, `y₀ ~ Ber(β_g^0)`. -/
def twoGroupBernoulliMeasure (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) : Measure (Bool × Bool × Bool × Bool) :=
  (twoGroupBernoulliPMF q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20).toMeasure

theorem twoGroupBernoulliMeasure_def (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) :
    twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20 =
      (twoGroupBernoulliPMF q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20).toMeasure := rfl

/-- `twoGroupBernoulliMeasure` is a probability measure on `Bool × Bool × Bool × Bool`. -/
instance instIsProbabilityMeasureTwoGroupBernoulliMeasure (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp] theorem twoGroupBernoulliMeasure_real_singleton (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) (ω : Bool × Bool × Bool × Bool) :
    (twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20).real {ω} =
      twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω := by
  rw [Measure.real, twoGroupBernoulliMeasure_def,
    PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), twoGroupBernoulliPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (twoGroupAtomProb_nonneg hq₀ h11 h10 h21 h20 ω)]

theorem integral_twoGroupBernoulliMeasure (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) (f : Bool × Bool × Bool × Bool → ℝ) :
    ∫ ω, f ω ∂(twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20) =
      ∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω * f ω := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, twoGroupBernoulliMeasure_real_singleton]

/-- Under `twoGroupBernoulliMeasure`, treatment `t` is independent (`IndepFun`) of `(g, y₁, y₀)`,
the conditional treatment probability given group `g` equals `q₀`, the conditional potential-outcome
probabilities equal `β_g^1` and `β_g^0`, the group CATEs equal `β_g^1 - β_g^0`, and the expected
`v1Step` group slopes equal `q₀ * (β_g^1 + β_g^0) - β_g^0`. -/
theorem twoGroupBernoulliMeasure_table5_identities (q₀ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1)
    (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1) (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1)
    (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) :
    let μ := twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20
    let yObs : Bool × Bool × Bool × Bool → Bool := fun ω ↦ if ω.2.1 then ω.2.2.1 else ω.2.2.2
    let cate (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, (boolToReal01 ω.2.2.1 - boolToReal01 ω.2.2.2) ∂μ
    let v1Slope (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, v1Step (yObs ω) ω.2.1 ∂μ
    IndepFun (fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1)
        (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) μ ∧
      (∀ g : Bool, ((μ[|{ω | ω.1 = g}]).real {ω | ω.2.1 = true} = q₀)) ∧
      (∀ g : Bool, ((μ[|{ω | ω.1 = g}]).real {ω | ω.2.2.1 = true} = if g then β₂₁ else β₁₁)) ∧
      (∀ g : Bool, ((μ[|{ω | ω.1 = g}]).real {ω | ω.2.2.2 = true} = if g then β₂₀ else β₁₀)) ∧
      cate false = β₁₁ - β₁₀ ∧
      cate true = β₂₁ - β₂₀ ∧
      v1Slope false = q₀ * (β₁₁ + β₁₀) - β₁₀ ∧
      v1Slope true = q₀ * (β₂₁ + β₂₀) - β₂₀ := by
  intro μ yObs cate v1Slope
  have hgroup : ∀ g : Bool, μ.real {ω | ω.1 = g} = 1 / 2 := fun g ↦ by
    rw [← integral_indicator_one .of_discrete, integral_twoGroupBernoulliMeasure]
    cases g <;> simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator] <;> ring
  have hind : IndepFun (fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1)
      (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s r _ _
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)), ENNReal.toReal_mul]
    change μ.real ((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s ∩
        (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r) =
      μ.real ((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s) *
        μ.real ((fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r)
    rw [← integral_indicator_one .of_discrete, ← integral_indicator_one .of_discrete,
      ← integral_indicator_one .of_discrete, integral_twoGroupBernoulliMeasure,
      integral_twoGroupBernoulliMeasure, integral_twoGroupBernoulliMeasure]
    let wt : Bool → ℝ := fun t ↦ if t then q₀ else 1 - q₀
    let wu : Bool × Bool × Bool → ℝ := fun u ↦
      (1 / 2 : ℝ) *
        (if u.2.1 then (if u.1 then β₂₁ else β₁₁) else 1 - (if u.1 then β₂₁ else β₁₁)) *
        (if u.2.2 then (if u.1 then β₂₀ else β₁₀) else 1 - (if u.1 then β₂₀ else β₁₀))
    have hsplit (f : Bool × Bool × Bool × Bool → ℝ) :
        ∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω * f ω =
          ∑ t : Bool, wt t * ∑ u : Bool × Bool × Bool, wu u * f (u.1, t, u.2.1, u.2.2) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, twoGroupAtomProb, wt, wu]
      ring
    have hwt_sum : ∑ t : Bool, wt t = 1 := by simp [wt]
    have hwu_sum : ∑ u : Bool × Bool × Bool, wu u = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, wu]; norm_num; ring
    classical
    have hL :
        (∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω *
          ((fun ω ↦ ω.2.1) ⁻¹' s ∩ (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator 1 ω) =
          (∑ t : Bool, if t ∈ s then wt t else 0) *
            (∑ u : Bool × Bool × Bool, if u ∈ r then wu u else 0) := by
      rw [hsplit]
      have hterm : ∀ (t : Bool) (u : Bool × Bool × Bool),
          wu u *
            (((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s ∩
              (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator 1 (u.1, t, u.2.1, u.2.2)) =
            (if t ∈ s then (if u ∈ r then wu u else 0) else 0) := fun t u ↦ by
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply]
        by_cases ht : t ∈ s <;> by_cases hu : u ∈ r <;> simp [ht, hu]
      have hsub (t : Bool) :
          (∑ u : Bool × Bool × Bool, wu u *
            (((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s ∩
              (fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator 1 (u.1, t, u.2.1, u.2.2))) =
            if t ∈ s then ∑ u : Bool × Bool × Bool, if u ∈ r then wu u else 0 else 0 := by
        simp_rw [hterm t]
        by_cases ht : t ∈ s <;> simp [ht]
      simp_rw [hsub]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ s <;> simp [ht]
    have hS :
        (∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω *
          ((fun ω ↦ ω.2.1) ⁻¹' s).indicator 1 ω) =
          ∑ t : Bool, if t ∈ s then wt t else 0 := by
      rw [hsplit]
      have hterm : ∀ (t : Bool) (u : Bool × Bool × Bool),
          wu u * (((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s).indicator 1
            (u.1, t, u.2.1, u.2.2)) = (if t ∈ s then wu u else 0) := fun t u ↦ by
        simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
        by_cases ht : t ∈ s <;> simp [ht]
      have hsub (t : Bool) :
          (∑ u : Bool × Bool × Bool, wu u *
            (((fun ω : Bool × Bool × Bool × Bool ↦ ω.2.1) ⁻¹' s).indicator 1
              (u.1, t, u.2.1, u.2.2))) = if t ∈ s then 1 else 0 := by
        simp_rw [hterm t]
        by_cases ht : t ∈ s <;> simp [ht, hwu_sum]
      simp_rw [hsub]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ s <;> simp [ht]
    have hR :
        (∑ ω : Bool × Bool × Bool × Bool, twoGroupAtomProb q₀ β₁₁ β₁₀ β₂₁ β₂₀ ω *
          ((fun ω ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator 1 ω) =
          ∑ u : Bool × Bool × Bool, if u ∈ r then wu u else 0 := by
      rw [hsplit]
      have hterm : ∀ (t : Bool) (u : Bool × Bool × Bool),
          wu u * (((fun ω : Bool × Bool × Bool × Bool ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator
            1 (u.1, t, u.2.1, u.2.2)) = (if u ∈ r then wu u else 0) := fun t u ↦ by
        simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
        by_cases hu : u ∈ r <;> simp [hu]
      have hsub (t : Bool) :
          (∑ u : Bool × Bool × Bool, wu u *
            (((fun ω : Bool × Bool × Bool × Bool ↦ (ω.1, ω.2.2.1, ω.2.2.2)) ⁻¹' r).indicator 1
              (u.1, t, u.2.1, u.2.2))) = ∑ u : Bool × Bool × Bool, if u ∈ r then wu u else 0 :=
        Finset.sum_congr rfl fun u _ ↦ hterm t u
      simp_rw [hsub, ← Finset.sum_mul, hwt_sum, one_mul]
    rw [hL, hS, hR]
  have hcond_prob (g : Bool) (P : Bool × Bool × Bool × Bool → Bool) (val : ℝ)
      (hnum : μ.real ({ω | ω.1 = g} ∩ {ω | P ω = true}) = (1 / 2 : ℝ) * val) :
      (μ[|{ω | ω.1 = g}]).real {ω | P ω = true} = val := by
    have hm : MeasurableSet {ω : Bool × Bool × Bool × Bool | ω.1 = g} := .of_discrete
    rw [Measure.real, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hgroup g, hnum]
    ring
  have hcT : ∀ g : Bool, (μ[|{ω | ω.1 = g}]).real {ω | ω.2.1 = true} = q₀ := fun g ↦ by
    refine hcond_prob g (fun ω ↦ ω.2.1) q₀ ?_
    rw [← integral_indicator_one .of_discrete, integral_twoGroupBernoulliMeasure]
    cases g <;> simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator] <;> ring
  have hcY1 : ∀ g : Bool, (μ[|{ω | ω.1 = g}]).real {ω | ω.2.2.1 = true} =
      if g then β₂₁ else β₁₁ := fun g ↦ by
    refine hcond_prob g (fun ω ↦ ω.2.2.1) (if g then β₂₁ else β₁₁) ?_
    rw [← integral_indicator_one .of_discrete, integral_twoGroupBernoulliMeasure]
    cases g <;> simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator] <;> ring
  have hcY0 : ∀ g : Bool, (μ[|{ω | ω.1 = g}]).real {ω | ω.2.2.2 = true} =
      if g then β₂₀ else β₁₀ := fun g ↦ by
    refine hcond_prob g (fun ω ↦ ω.2.2.2) (if g then β₂₀ else β₁₀) ?_
    rw [← integral_indicator_one .of_discrete, integral_twoGroupBernoulliMeasure]
    cases g <;> simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator] <;> ring
  have hcate0 : cate false = β₁₁ - β₁₀ := by
    dsimp only [cate]
    rw [← integral_indicator .of_discrete, integral_twoGroupBernoulliMeasure]
    simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator]
    ring
  have hcate1 : cate true = β₂₁ - β₂₀ := by
    dsimp only [cate]
    rw [← integral_indicator .of_discrete, integral_twoGroupBernoulliMeasure]
    simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator]
    ring
  have hsl0 : v1Slope false = q₀ * (β₁₁ + β₁₀) - β₁₀ := by
    dsimp only [v1Slope]
    rw [← integral_indicator .of_discrete, integral_twoGroupBernoulliMeasure]
    simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator, yObs]
    ring
  have hsl1 : v1Slope true = q₀ * (β₂₁ + β₂₀) - β₂₀ := by
    dsimp only [v1Slope]
    rw [← integral_indicator .of_discrete, integral_twoGroupBernoulliMeasure]
    simp [Fintype.sum_prod_type, twoGroupAtomProb, Set.indicator, yObs]
    ring
  exact ⟨hind, hcT, hcY1, hcY0, hcate0, hcate1, hsl0, hsl1⟩

/-- Expected `V_1` uplift curve area for any 2-group score function `uHat : Bool → ℝ` (`false` for
`X₁`, `true` for `X₂`), where each group has population share `1/2` and slopes `s₁, s₂`. -/
def twoGroupV1AUNUC (s₁ s₂ : ℝ) (uHat : Bool → ℝ) : ℝ :=
  if uHat false ≥ uHat true then
    piecewiseLinearBlockAUNUC [(1 / 2, s₁), (1 / 2, s₂)] 0
  else
    piecewiseLinearBlockAUNUC [(1 / 2, s₂), (1 / 2, s₁)] 0

theorem twoGroupV1AUNUC_def (s₁ s₂ : ℝ) (uHat : Bool → ℝ) :
    twoGroupV1AUNUC s₁ s₂ uHat =
      if uHat false ≥ uHat true then
        piecewiseLinearBlockAUNUC [(1 / 2, s₁), (1 / 2, s₂)] 0
      else
        piecewiseLinearBlockAUNUC [(1 / 2, s₂), (1 / 2, s₁)] 0 := rfl

/-- Expected `V_1` $\Delta\mathrm{AUNUC}$ for a 2-group score function `uHat : Bool → ℝ`. -/
def twoGroupV1DeltaAUNUC (s₁ s₂ : ℝ) (uHat : Bool → ℝ) : ℝ :=
  twoGroupV1AUNUC s₁ s₂ uHat - (s₁ + s₂) / 4

theorem twoGroupV1DeltaAUNUC_def (s₁ s₂ : ℝ) (uHat : Bool → ℝ) :
    twoGroupV1DeltaAUNUC s₁ s₂ uHat =
      twoGroupV1AUNUC s₁ s₂ uHat - (s₁ + s₂) / 4 := rfl

theorem twoGroupV1AUNUC_diff (s₁ s₂ : ℝ) (u₁ u₂ : Bool → ℝ)
    (h1 : u₁ false ≥ u₁ true) (h2 : u₂ true > u₂ false) :
    twoGroupV1AUNUC s₁ s₂ u₂ - twoGroupV1AUNUC s₁ s₂ u₁ = (s₂ - s₁) / 4 := by
  have hnot : ¬ (u₂ false ≥ u₂ true) := not_le.mpr h2
  rw [twoGroupV1AUNUC, twoGroupV1AUNUC, ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
    ite_eq_right hnot, piecewiseLinearBlockAUNUC_two, piecewiseLinearBlockAUNUC_two]
  ring

theorem twoGroupV1DeltaAUNUC_diff (s₁ s₂ : ℝ) (u₁ u₂ : Bool → ℝ)
    (h1 : u₁ false ≥ u₁ true) (h2 : u₂ true > u₂ false) :
    twoGroupV1DeltaAUNUC s₁ s₂ u₂ - twoGroupV1DeltaAUNUC s₁ s₂ u₁ = (s₂ - s₁) / 4 := by
  simp only [twoGroupV1DeltaAUNUC]
  linarith [twoGroupV1AUNUC_diff s₁ s₂ u₁ u₂ h1 h2]

/-- For every unbalanced RCT propensity $q_0 \in (0, 1)$ with $q_0 \neq 1/2$, there exist interior
Bernoulli parameters $\beta_{11}, \beta_{10}, \beta_{21}, \beta_{20} \in (0, 1)$ satisfying
$\beta_{11} - \beta_{10} > \beta_{21} - \beta_{20}$ and
$q_0 (\beta_{11} + \beta_{10}) - \beta_{10} < q_0 (\beta_{21} + \beta_{20}) - \beta_{20}$
together with an inverted 2-group model `uHat` whose `twoGroupV1AUNUC` and `twoGroupV1DeltaAUNUC`
strictly exceed those of the true uplift `u`. -/
theorem exists_twoGroup_unbalanced_inversion {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hne : q₀ ≠ 1 / 2) :
    ∃ β₁₁ β₁₀ β₂₁ β₂₀ : ℝ,
      β₁₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₁₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      β₂₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₂₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      β₂₁ - β₂₀ < β₁₁ - β₁₀ ∧
      q₀ * (β₁₁ + β₁₀) - β₁₀ < q₀ * (β₂₁ + β₂₀) - β₂₀ ∧
      let u : Bool → ℝ := fun g ↦ if g then β₂₁ - β₂₀ else β₁₁ - β₁₀
      let uHat : Bool → ℝ := fun g ↦ if g then 1 else 0
      let s₁ := q₀ * (β₁₁ + β₁₀) - β₁₀
      let s₂ := q₀ * (β₂₁ + β₂₀) - β₂₀
      twoGroupV1AUNUC s₁ s₂ u < twoGroupV1AUNUC s₁ s₂ uHat ∧
      twoGroupV1DeltaAUNUC s₁ s₂ u < twoGroupV1DeltaAUNUC s₁ s₂ uHat := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_lo : 0 < 1 - q₀ / 2 := by linarith [hq₀.2]
    have hq_hi : 1 - q₀ / 2 < 1 := by linarith [hq₀.1]
    refine ⟨1 - q₀ / 2, 3 / 4, 1 / 4, 1 / 4,
      ⟨hq_lo, hq_hi⟩,
      ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by linarith, ?_, ?_⟩
    · have hdiff : (q₀ * (1 / 4 + 1 / 4) - 1 / 4) -
          (q₀ * ((1 - q₀ / 2) + 3 / 4) - 3 / 4) = (1 - 2 * q₀) * (2 - q₀) / 4 := by ring
      have hpos : 0 < (1 - 2 * q₀) * (2 - q₀) / 4 :=
        div_pos (mul_pos (by linarith) (by linarith [hq₀.2])) (by norm_num)
      linarith
    · intro u uHat s₁ s₂
      have hu : u false ≥ u true := by
        dsimp only [u]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      have huHat : uHat true > uHat false := by dsimp only [uHat]; norm_num
      have hgap : s₁ < s₂ := by
        dsimp only [s₁, s₂]
        have hdiff : (q₀ * (1 / 4 + 1 / 4) - 1 / 4) -
            (q₀ * ((1 - q₀ / 2) + 3 / 4) - 3 / 4) = (1 - 2 * q₀) * (2 - q₀) / 4 := by ring
        have hpos : 0 < (1 - 2 * q₀) * (2 - q₀) / 4 :=
          div_pos (mul_pos (by linarith) (by linarith [hq₀.2])) (by norm_num)
        linarith
      constructor
      · have hd := twoGroupV1AUNUC_diff s₁ s₂ u uHat hu huHat
        linarith
      · have hd := twoGroupV1DeltaAUNUC_diff s₁ s₂ u uHat hu huHat
        linarith
  · let ε : ℝ := (q₀ - 1 / 2) / 4
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hε_lt : ε < 1 / 8 := by dsimp [ε]; linarith [hq₀.2]
    refine ⟨1 / 2 + ε, 1 / 2, 3 / 4, 3 / 4,
      ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by linarith, ?_, ?_⟩
    · have hdiff : (q₀ * (3 / 4 + 3 / 4) - 3 / 4) -
          (q₀ * ((1 / 2 + ε) + 1 / 2) - 1 / 2) = ε * (2 - q₀) := by
        dsimp [ε]; ring
      have hpos : 0 < ε * (2 - q₀) := mul_pos hε_pos (by linarith [hq₀.2])
      linarith
    · intro u uHat s₁ s₂
      have hu : u false ≥ u true := by
        dsimp only [u]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      have huHat : uHat true > uHat false := by dsimp only [uHat]; norm_num
      have hgap : s₁ < s₂ := by
        dsimp only [s₁, s₂]
        have hdiff : (q₀ * (3 / 4 + 3 / 4) - 3 / 4) -
            (q₀ * ((1 / 2 + ε) + 1 / 2) - 1 / 2) = ε * (2 - q₀) := by
          dsimp [ε]; ring
        have hpos : 0 < ε * (2 - q₀) := mul_pos hε_pos (by linarith [hq₀.2])
        linarith
      constructor
      · have hd := twoGroupV1AUNUC_diff s₁ s₂ u uHat hu huHat
        linarith
      · have hd := twoGroupV1DeltaAUNUC_diff s₁ s₂ u uHat hu huHat
        linarith

/-- For $q_0 = 1/10$, $\beta_1^1 = 2/5$, $\beta_1^0 = 1/5$, $\beta_2^1 = 1/5$, $\beta_2^0 = 1/10$,
and 2-group model $\widehat{u}(\mathrm{false}) = 1/10$, $\widehat{u}(\mathrm{true}) = 1/5$ under
`twoGroupBernoulliMeasure`, the true group CATE satisfies `cate true ≤ cate false` while the
expected `v1Step` slope satisfies `s false < s true`, so $\widehat{u}$ achieves strictly higher
`twoGroupV1AUNUC` and `twoGroupV1DeltaAUNUC` than `cate`. -/
theorem toyExample3_concrete_inversion :
    let q₀ : ℝ := 1 / 10
    let β₁₁ : ℝ := 2 / 5
    let β₁₀ : ℝ := 1 / 5
    let β₂₁ : ℝ := 1 / 5
    let β₂₀ : ℝ := 1 / 10
    have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let μ := twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20
    let yObs : Bool × Bool × Bool × Bool → Bool := fun ω ↦ if ω.2.1 then ω.2.2.1 else ω.2.2.2
    let cate (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, (boolToReal01 ω.2.2.1 - boolToReal01 ω.2.2.2) ∂μ
    let s (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, v1Step (yObs ω) ω.2.1 ∂μ
    let uHat : Bool → ℝ := fun g ↦ if g then 1 / 5 else 1 / 10
    cate true ≤ cate false ∧
      s false < s true ∧
      twoGroupV1AUNUC (s false) (s true) cate < twoGroupV1AUNUC (s false) (s true) uHat ∧
      twoGroupV1DeltaAUNUC (s false) (s true) cate <
        twoGroupV1DeltaAUNUC (s false) (s true) uHat := by
  intro q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20 μ yObs cate s uHat
  have hid := twoGroupBernoulliMeasure_table5_identities q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20
  have hcf : cate false = 1 / 5 := by
    have h := hid.2.2.2.2.1; dsimp only [cate, μ] at h ⊢; rw [h]; norm_num [β₁₁, β₁₀]
  have hct : cate true = 1 / 10 := by
    have h := hid.2.2.2.2.2.1; dsimp only [cate, μ] at h ⊢; rw [h]; norm_num [β₂₁, β₂₀]
  have hsf : s false = -7 / 50 := by
    have h := hid.2.2.2.2.2.2.1; dsimp only [s, μ, yObs] at h ⊢; rw [h]; norm_num [q₀, β₁₁, β₁₀]
  have hst : s true = -7 / 100 := by
    have h := hid.2.2.2.2.2.2.2; dsimp only [s, μ, yObs] at h ⊢; rw [h]; norm_num [q₀, β₂₁, β₂₀]
  have hle_c : cate false ≥ cate true := by linarith
  have hgt_u : uHat true > uHat false := by dsimp only [uHat]; norm_num
  have hda := twoGroupV1AUNUC_diff (s false) (s true) cate uHat hle_c hgt_u
  have hdd := twoGroupV1DeltaAUNUC_diff (s false) (s true) cate uHat hle_c hgt_u
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Under a balanced 2-group RCT ($q_0 = 1/2$), the expected `v1Step` slope on each group equals
half of its true CATE ($q_0 (\beta_g^1 + \beta_g^0) - \beta_g^0 = (\beta_g^1 - \beta_g^0) / 2$), so
slope inversion is impossible and `cate` globally maximizes `twoGroupV1AUNUC` and
`twoGroupV1DeltaAUNUC` across all 2-group models `uHat : Bool → ℝ`. -/
theorem toyExample3_balanced_RCT_optimality (β₁₁ β₁₀ β₂₁ β₂₀ : ℝ)
    (h11 : β₁₁ ∈ Set.Icc (0 : ℝ) 1) (h10 : β₁₀ ∈ Set.Icc (0 : ℝ) 1)
    (h21 : β₂₁ ∈ Set.Icc (0 : ℝ) 1) (h20 : β₂₀ ∈ Set.Icc (0 : ℝ) 1) :
    let q₀ : ℝ := 1 / 2
    let hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let μ := twoGroupBernoulliMeasure q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20
    let yObs : Bool × Bool × Bool × Bool → Bool := fun ω ↦ if ω.2.1 then ω.2.2.1 else ω.2.2.2
    let cate (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, (boolToReal01 ω.2.2.1 - boolToReal01 ω.2.2.2) ∂μ
    let s (g : Bool) : ℝ :=
      2 * ∫ ω in {ω | ω.1 = g}, v1Step (yObs ω) ω.2.1 ∂μ
    s false = cate false / 2 ∧
      s true = cate true / 2 ∧
      ¬ (cate true ≤ cate false ∧ s false < s true) ∧
      (∀ uHat : Bool → ℝ,
        twoGroupV1AUNUC (s false) (s true) uHat ≤ twoGroupV1AUNUC (s false) (s true) cate) ∧
      (∀ uHat : Bool → ℝ,
        twoGroupV1DeltaAUNUC (s false) (s true) uHat ≤
          twoGroupV1DeltaAUNUC (s false) (s true) cate) := by
  intro q₀ hq₀ μ yObs cate s
  have hid := twoGroupBernoulliMeasure_table5_identities q₀ β₁₁ β₁₀ β₂₁ β₂₀ hq₀ h11 h10 h21 h20
  have hcf : cate false = β₁₁ - β₁₀ := hid.2.2.2.2.1
  have hct : cate true = β₂₁ - β₂₀ := hid.2.2.2.2.2.1
  have hsf : s false = (β₁₁ - β₁₀) / 2 := by
    have h := hid.2.2.2.2.2.2.1; dsimp only [s, μ, yObs] at h ⊢; rw [h]; dsimp [q₀]; ring
  have hst : s true = (β₂₁ - β₂₀) / 2 := by
    have h := hid.2.2.2.2.2.2.2; dsimp only [s, μ, yObs] at h ⊢; rw [h]; dsimp [q₀]; ring
  have hsf_eq : s false = cate false / 2 := by rw [hsf, hcf]
  have hst_eq : s true = cate true / 2 := by rw [hst, hct]
  refine ⟨hsf_eq, hst_eq, ?_, ?_, ?_⟩
  · rintro ⟨hc, hs⟩; linarith
  · intro uHat
    simp only [twoGroupV1AUNUC]
    by_cases hc : cate false ≥ cate true <;> by_cases hu : uHat false ≥ uHat true
    · simp [hc, hu]
    · simp only [hc, hu, ↓reduceIte, piecewiseLinearBlockAUNUC_two]; linarith
    · simp only [hc, hu, ↓reduceIte, piecewiseLinearBlockAUNUC_two]; linarith
    · simp [hc, hu]
  · intro uHat
    simp only [twoGroupV1DeltaAUNUC, twoGroupV1AUNUC]
    by_cases hc : cate false ≥ cate true <;> by_cases hu : uHat false ≥ uHat true
    · simp [hc, hu]
    · simp only [hc, hu, ↓reduceIte, piecewiseLinearBlockAUNUC_two]; linarith
    · simp only [hc, hu, ↓reduceIte, piecewiseLinearBlockAUNUC_two]; linarith
    · simp [hc, hu]

end ToyExample3


end

end Papers.arxiv_2107_00537
