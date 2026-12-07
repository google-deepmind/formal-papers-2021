module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerdus Benade, Nam Ho-Nguyen, J. N. Hooker,
   "Political districting without geography", arXiv:2108.06381 (v2),
   https://arxiv.org/abs/2108.06381. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_06381.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seat-Share Identities and Average-Vote Bounds

This module formalizes Section 2 ("The Basic Model") of Benadè, Ho-Nguyen, and Hooker
(`arXiv:2108.06381v2`), establishing the fundamental seat-share identity and sharp upper and
lower bounds on the average majority-party vote fractions $\bar{\alpha}$ and $\bar{\beta}$ under
equal-population districting.

## Main declarations

- `DistrictingPlan.overallShareA_eq_sum_split`: partition decomposition of $\alpha$ across
  majority-A and majority-B districts.
- `DistrictingPlan.overallShareA_eq_weighted_avg`: weighted-average identity
  $\frac{m}{n}\bar{\alpha} + (1 - \frac{m}{n})(1 - \bar{\beta}) = \alpha$.
- `DistrictingPlan.seatsA_ratio_eq`: Proposition 1, proving
  $\frac{m}{n} = \frac{\alpha + \bar{\beta} - 1}{\bar{\alpha} + \bar{\beta} - 1}$.
- `DistrictingPlan.avgShareA_eq_of_equalPop`, `DistrictingPlan.avgShareB_eq_of_equalPop`:
  explicit formulas for $\bar{\alpha}$ and $\bar{\beta}$ in terms of $m/n$.
- `DistrictingPlan.avgShareA_bounds`, `DistrictingPlan.avgShareB_bounds`: Proposition 2,
  proving $\frac{1}{2} + \frac{n}{m}(\alpha - \frac{1}{2}) < \bar{\alpha} \le
  \min\{1, \frac{n}{m}\alpha\}$ and
  $\frac{1}{2} < \bar{\beta} \le \min\{1, \frac{n}{n-m}\beta\}$.

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Equation `eq:00` (lines
  635–647), Proposition `prop:1` / Equation `eq:02` (lines 650–656), Equation `eq:03` (lines
  660–670), Equation `eq:04` (lines 671–674), Proposition 2 / Equations `eq:04a`–`eq:06`
  (lines 676–682), and the running example (line 685).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06381

open Finset
open scoped BigOperators

namespace DistrictingPlan

variable {n : ℕ}

/-- Partition decomposition of the electorate-wide party-A share under equal district
populations: $\alpha = \frac{1}{n}\left(\sum_{i \in \mathcal{A}} \alpha_i +
\sum_{i \in \mathcal{B}} (1 - \beta_i)\right)$. -/
theorem overallShareA_eq_sum_split (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation) :
    plan.overallShareA =
      ((∑ i ∈ plan.majorityA, plan.voteShare i) +
        ∑ i ∈ plan.majorityB, (1 - plan.partyBVoteShare i)) / (n : ℝ) := by
  rw [plan.overallShareA_of_isEqualPopulation heq]
  have hsplit : ∑ i, plan.voteShare i =
      (∑ i ∈ plan.majorityA, plan.voteShare i) +
        ∑ i ∈ plan.majorityB, plan.voteShare i := by
    rw [majorityB_def]
    exact (Finset.sum_add_sum_compl plan.majorityA plan.voteShare).symm
  have hB : ∑ i ∈ plan.majorityB, plan.voteShare i =
      ∑ i ∈ plan.majorityB, (1 - plan.partyBVoteShare i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partyBVoteShare_def]
    ring
  rw [hsplit, hB]

/-- Weighted-average vote-share identity under equal district populations when both parties win
at least one seat:
$\frac{m}{n}\bar{\alpha} + \left(1 - \frac{m}{n}\right)(1 - \bar{\beta}) = \alpha$. -/
theorem overallShareA_eq_weighted_avg (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    ((plan.seatsA : ℝ) / (n : ℝ)) * plan.avgShareA +
      (1 - (plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareB) = plan.overallShareA := by
  have hmA_ne : (plan.seatsA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmA)
  have hmB_ne : (plan.seatsB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmB)
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hsumA : ∑ i ∈ plan.majorityA, plan.voteShare i = (plan.seatsA : ℝ) * plan.avgShareA := by
    rw [avgShareA_def, mul_div_cancel₀ _ hmA_ne]
  have hsumB : ∑ i ∈ plan.majorityB, plan.partyBVoteShare i =
      (plan.seatsB : ℝ) * plan.avgShareB := by
    rw [avgShareB_def, mul_div_cancel₀ _ hmB_ne]
  have hsumB_one : ∑ i ∈ plan.majorityB, (1 - plan.partyBVoteShare i) =
      (plan.seatsB : ℝ) * (1 - plan.avgShareB) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← seatsB_def, nsmul_eq_mul, mul_one, hsumB]
    ring
  rw [plan.overallShareA_eq_sum_split heq, hsumA, hsumB_one, plan.cast_seatsB_eq_sub]
  field_simp

/-- **Proposition 1** (`prop:1`, equation `eq:02`): if all districts have equal population and
both parties win at least one seat, then the fraction of seats won by party A is determined
solely by $\alpha$, $\bar{\alpha}$, and $\bar{\beta}$:
$$
  \frac{m}{n} = \frac{\alpha + \bar{\beta} - 1}{\bar{\alpha} + \bar{\beta} - 1}.
$$ -/
theorem seatsA_ratio_eq (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    (plan.seatsA : ℝ) / (n : ℝ) =
      (plan.overallShareA + plan.avgShareB - 1) / (plan.avgShareA + plan.avgShareB - 1) := by
  have hden : plan.avgShareA + plan.avgShareB - 1 ≠ 0 := by
    have ha := plan.avgShareA_gt_half hmA
    have hb := plan.avgShareB_gt_half hmB
    linarith
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  rw [eq_div_iff hden]
  linarith

/-- First equation of `eq:03`: under equal district populations and `0 < m < n`,
$\bar{\alpha} = \frac{\alpha - (1 - m/n)(1 - \bar{\beta})}{m/n}$. -/
theorem avgShareA_eq_of_equalPop (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    plan.avgShareA =
      (plan.overallShareA - (1 - (plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareB)) /
        ((plan.seatsA : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hratio_ne : (plan.seatsA : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmA))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos))
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  rw [eq_div_iff hratio_ne]
  linarith

/-- Second equation of `eq:03`: under equal district populations and `0 < m < n`,
$\bar{\beta} = \frac{\beta - (m/n)(1 - \bar{\alpha})}{1 - m/n}$. -/
theorem avgShareB_eq_of_equalPop (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    plan.avgShareB =
      (plan.overallShareB - ((plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareA)) /
        (1 - (plan.seatsA : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hmb_ne : (plan.seatsB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmB)
  have hrem_eq : 1 - (plan.seatsA : ℝ) / (n : ℝ) = (plan.seatsB : ℝ) / (n : ℝ) := by
    rw [plan.cast_seatsB_eq_sub]
    field_simp
  have hrem_ne : 1 - (plan.seatsA : ℝ) / (n : ℝ) ≠ 0 := by
    rw [hrem_eq]
    exact div_ne_zero hmb_ne hn_ne
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  have hsum := plan.overallShareA_add_overallShareB
  rw [eq_div_iff hrem_ne]
  linarith

/-- Lower bound in equation `eq:04`: under equal district populations and `0 < m < n`,
$\frac{1}{2} + \frac{n}{m}(\alpha - \frac{1}{2}) < \bar{\alpha}$. -/
theorem half_add_mul_lt_avgShareA (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    1 / 2 + ((n : ℝ) / (plan.seatsA : ℝ)) * (plan.overallShareA - 1 / 2) < plan.avgShareA := by
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hmA_pos : (0 : ℝ) < (plan.seatsA : ℝ) := Nat.cast_pos.mpr hmA
  have hmB_pos : (0 : ℝ) < (plan.seatsB : ℝ) := Nat.cast_pos.mpr hmB
  have hb_gt := plan.avgShareB_gt_half hmB
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  have hcastB := plan.cast_seatsB_eq_sub
  have hscaled : (plan.seatsA : ℝ) * plan.avgShareA +
      (plan.seatsB : ℝ) * (1 - plan.avgShareB) = (n : ℝ) * plan.overallShareA := by
    have hmul := congrArg (fun x ↦ (n : ℝ) * x) hwt
    have h1 : (n : ℝ) * (((plan.seatsA : ℝ) / (n : ℝ)) * plan.avgShareA +
        (1 - (plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareB)) =
        (plan.seatsA : ℝ) * plan.avgShareA + (plan.seatsB : ℝ) * (1 - plan.avgShareB) := by
      rw [hcastB]
      field_simp
    linarith
  have hstep : (n : ℝ) * plan.overallShareA - (plan.seatsB : ℝ) * (1 / 2) <
      (plan.seatsA : ℝ) * plan.avgShareA := by
    have : (plan.seatsB : ℝ) * (1 - plan.avgShareB) < (plan.seatsB : ℝ) * (1 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hmB_pos
    linarith
  have hdiff : 0 < plan.avgShareA -
      (1 / 2 + ((n : ℝ) / (plan.seatsA : ℝ)) * (plan.overallShareA - 1 / 2)) := by
    have heq_diff : plan.avgShareA -
        (1 / 2 + ((n : ℝ) / (plan.seatsA : ℝ)) * (plan.overallShareA - 1 / 2)) =
        ((plan.seatsA : ℝ) * plan.avgShareA -
          ((n : ℝ) * plan.overallShareA - (plan.seatsB : ℝ) * (1 / 2))) / (plan.seatsA : ℝ) := by
      rw [hcastB]
      field_simp
      ring
    rw [heq_diff]
    exact div_pos (by linarith) hmA_pos
  linarith

/-- Upper bound in equation `eq:04`: under equal district populations and `0 < m < n`,
$\bar{\alpha} \le \frac{n}{m}\alpha$. -/
theorem avgShareA_le_mul_overallShareA (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    plan.avgShareA ≤ ((n : ℝ) / (plan.seatsA : ℝ)) * plan.overallShareA := by
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hmA_pos : (0 : ℝ) < (plan.seatsA : ℝ) := Nat.cast_pos.mpr hmA
  have hmB_pos : (0 : ℝ) < (plan.seatsB : ℝ) := Nat.cast_pos.mpr hmB
  have hb_le := plan.avgShareB_le_one hmB
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  have hcastB := plan.cast_seatsB_eq_sub
  have hscaled : (plan.seatsA : ℝ) * plan.avgShareA +
      (plan.seatsB : ℝ) * (1 - plan.avgShareB) = (n : ℝ) * plan.overallShareA := by
    have hmul := congrArg (fun x ↦ (n : ℝ) * x) hwt
    have h1 : (n : ℝ) * (((plan.seatsA : ℝ) / (n : ℝ)) * plan.avgShareA +
        (1 - (plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareB)) =
        (plan.seatsA : ℝ) * plan.avgShareA + (plan.seatsB : ℝ) * (1 - plan.avgShareB) := by
      rw [hcastB]
      field_simp
    linarith
  have hstep : (plan.seatsA : ℝ) * plan.avgShareA ≤ (n : ℝ) * plan.overallShareA := by
    have : 0 ≤ (plan.seatsB : ℝ) * (1 - plan.avgShareB) :=
      mul_nonneg (le_of_lt hmB_pos) (by linarith)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hmA_pos]
  linarith

/-- **Proposition 2 (Part 1)** (equation `eq:04a`): under equal district populations and
`0 < m < n`, the average party-A share $\bar{\alpha}$ in majority-A districts satisfies
$$
  \frac{1}{2} + \frac{n}{m}\left(\alpha - \frac{1}{2}\right) < \bar{\alpha} \le
  \min\left\{1, \frac{n}{m}\alpha\right\}.
$$ -/
theorem avgShareA_bounds (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    1 / 2 + ((n : ℝ) / (plan.seatsA : ℝ)) * (plan.overallShareA - 1 / 2) < plan.avgShareA ∧
      plan.avgShareA ≤ min 1 (((n : ℝ) / (plan.seatsA : ℝ)) * plan.overallShareA) :=
  ⟨plan.half_add_mul_lt_avgShareA heq hmA hmB,
    le_min (plan.avgShareA_le_one hmA) (plan.avgShareA_le_mul_overallShareA heq hmA hmB)⟩

/-- **Proposition 2 (Part 2)** (equation `eq:06`): under equal district populations and
`0 < m < n`, the average party-B share $\bar{\beta}$ in majority-B districts satisfies
$$
  \frac{1}{2} < \bar{\beta} \le \min\left\{1, \frac{n}{n - m}\beta\right\}.
$$ -/
theorem avgShareB_bounds (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) :
    (1 / 2 : ℝ) < plan.avgShareB ∧
      plan.avgShareB ≤ min 1 (((n : ℝ) / (plan.seatsB : ℝ)) * plan.overallShareB) := by
  refine ⟨plan.avgShareB_gt_half hmB, le_min (plan.avgShareB_le_one hmB) ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hmB plan.seatsB_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hmA_pos : (0 : ℝ) < (plan.seatsA : ℝ) := Nat.cast_pos.mpr hmA
  have hmB_pos : (0 : ℝ) < (plan.seatsB : ℝ) := Nat.cast_pos.mpr hmB
  have ha_le := plan.avgShareA_le_one hmA
  have hwt := plan.overallShareA_eq_weighted_avg heq hmA hmB
  have hsum := plan.overallShareA_add_overallShareB
  have hcastB := plan.cast_seatsB_eq_sub
  have hscaled : (plan.seatsA : ℝ) * (1 - plan.avgShareA) +
      (plan.seatsB : ℝ) * plan.avgShareB = (n : ℝ) * plan.overallShareB := by
    have hmul := congrArg (fun x ↦ (n : ℝ) * x) hwt
    have h1 : (n : ℝ) * (((plan.seatsA : ℝ) / (n : ℝ)) * plan.avgShareA +
        (1 - (plan.seatsA : ℝ) / (n : ℝ)) * (1 - plan.avgShareB)) =
        (plan.seatsA : ℝ) * plan.avgShareA + (plan.seatsB : ℝ) * (1 - plan.avgShareB) := by
      rw [hcastB]
      field_simp
    have h2 : (plan.seatsA : ℝ) + (plan.seatsB : ℝ) = (n : ℝ) := by linarith
    nlinarith
  have hstep : (plan.seatsB : ℝ) * plan.avgShareB ≤ (n : ℝ) * plan.overallShareB := by
    have : 0 ≤ (plan.seatsA : ℝ) * (1 - plan.avgShareA) :=
      mul_nonneg (le_of_lt hmA_pos) (by linarith)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hmB_pos]
  linarith

/-- Concrete 10-district plan realizing the Section 2 running example (`n = 10`, $\alpha = 0.6$,
$m = 7$ majority-A districts with $\alpha_i = 0.7$ and $3$ majority-B districts with
$\alpha_i = 11/30$). -/
def runningExampleSec2Plan : DistrictingPlan 10 where
  voteShare := fun i ↦ if i.val < 7 then (7 / 10 : ℝ) else (11 / 30 : ℝ)
  population := fun _ ↦ 1
  majorityA := Finset.univ.filter fun i : Fin 10 ↦ i.val < 7
  voteShare_nonneg := fun i ↦ by
    split_ifs <;> norm_num
  voteShare_le_one := fun i ↦ by
    split_ifs <;> norm_num
  population_nonneg := fun _ ↦ zero_le_one
  totalPopulation_pos := by norm_num
  majorityA_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    norm_num
  majorityB_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    norm_num

theorem runningExampleSec2Plan_properties :
    runningExampleSec2Plan.seatsA = 7 ∧
      runningExampleSec2Plan.seatsB = 3 ∧
      runningExampleSec2Plan.overallShareA = 3 / 5 ∧
      (9 / 14 : ℝ) < runningExampleSec2Plan.avgShareA ∧
      runningExampleSec2Plan.avgShareA ≤ 6 / 7 ∧
      (1 / 2 : ℝ) < runningExampleSec2Plan.avgShareB ∧
      runningExampleSec2Plan.avgShareB ≤ 1 := by
  have hcardA : runningExampleSec2Plan.seatsA = 7 := by
    rw [seatsA_def]
    decide
  have hcardB : runningExampleSec2Plan.seatsB = 3 := by
    have h := runningExampleSec2Plan.seatsA_add_seatsB
    omega
  have heq_pop : runningExampleSec2Plan.IsEqualPopulation := by
    rw [isEqualPopulation_iff]
    intro _ _
    rfl
  have hoverall : runningExampleSec2Plan.overallShareA = 3 / 5 := by
    rw [runningExampleSec2Plan.overallShareA_of_isEqualPopulation heq_pop]
    simp [runningExampleSec2Plan, Fin.sum_univ_succ]
    norm_num
  have hbA := runningExampleSec2Plan.avgShareA_bounds heq_pop (by omega) (by omega)
  have hbB := runningExampleSec2Plan.avgShareB_bounds heq_pop (by omega) (by omega)
  rw [hcardA, hoverall] at hbA
  rw [hcardB] at hbB
  have hminA : min (1 : ℝ) ((10 : ℝ) / 7 * (3 / 5)) = 6 / 7 := by norm_num
  have hminB : min (1 : ℝ) ((10 : ℝ) / 3 * runningExampleSec2Plan.overallShareB) = 1 := by
    have hsum := runningExampleSec2Plan.overallShareA_add_overallShareB
    rw [hoverall] at hsum
    have hB : runningExampleSec2Plan.overallShareB = 2 / 5 := by linarith
    rw [hB]
    norm_num
  refine ⟨hcardA, hcardB, hoverall, ?_, ?_, hbB.1, ?_⟩
  · linarith [hbA.1]
  · simpa [hminA] using hbA.2
  · simpa [hminB] using hbB.2

end DistrictingPlan

end Papers.arxiv_2108_06381

end

end
