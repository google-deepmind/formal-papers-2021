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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import «Papers».arxiv_2108_06381.ProportionalityCompetitiveness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Efficiency Gap, Minimum Gap, and Proportionality-Competitiveness Failure

This module formalizes Section 5 ("Efficiency Gap") of Benadè, Ho-Nguyen, and Hooker
(`arXiv:2108.06381v2`), proving that the efficiency gap $\Delta_{\mathrm{eff}}$ depends solely
on the population fraction $p_B / P$ of majority-B districts, computing its non-geographical
minimum, and establishing that minimizing $\Delta_{\mathrm{eff}}$ forces severe
disproportionality and wide victory margins.

## Main declarations

- `DistrictingPlan.wastedVotesA_sub_wastedVotesB`, `DistrictingPlan.efficiencyGap_eq_abs_sub`:
  Proposition 5, proving $\Delta_{\mathrm{eff}} = |\alpha - \beta + \frac{p_B}{P} - \frac{1}{2}|
  = |\frac{p_B}{P} - 2\beta + \frac{1}{2}|$ for general district populations.
- `DistrictingPlan.efficiencyGap_lower_bound`, `minEfficiencyGap_achievable`: Proposition 6
  (`prop:minGap`, equations `eq:300`–`eq:301`), proving that $\Delta_{\mathrm{eff}}$ is minimized
  at $\max\{0, \frac{1}{2} - 2\beta\}$ when $\frac{p_B}{P} = \max\{2\beta - \frac{1}{2}, 0\}$,
  and realizing this minimum on an explicit districting plan.
- `equalPopMinGapSeatsA`, `equalPopMinGapProportionalityRatio`: equal-population integer rounding
  formula (`eq:rho`) $m = \lfloor (\frac{3}{2} - 2\beta)n + \frac{1}{2} \rfloor$ and resulting
  proportionality ratio.
- `DistrictingPlan.uniformMargin_eq_of_equalPop_popB`,
  `DistrictingPlan.minGap_table_of_isEqualPopulation_hasUniformMargin`,
  `minGap_table_row1`, `minGap_table_row2`: Proposition 7 and Table `ta:minGap`, showing that
  minimizing $\Delta_{\mathrm{eff}}$ yields
  $(\Delta_{\mathrm{eff}}, \rho, \delta) = (\frac{1}{2} - 2\beta, 0, 1 - 2\beta)$ for
  $0 < \beta \le \frac{1}{4}$ and $(0, 2 - \frac{1}{2\beta}, \frac{1}{2})$ for
  $\frac{1}{4} \le \beta < \frac{1}{2}$.

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Proposition 5 (lines
  808–815), Proposition `prop:minGap` / Equations `eq:300`–`eq:301` (lines 823–839),
  Equation `eq:rho` (lines 845–853), Proposition 7 (lines 867–869), and Table `ta:minGap`
  (lines 876–887).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06381

open Finset
open scoped BigOperators

namespace DistrictingPlan

variable {n : ℕ}

/-- Algebraic wasted-vote difference identity (`main.tex:804–805`):
$W_A - W_B = \sum_{i=1}^n \alpha_i p_i - \sum_{i=1}^n \beta_i p_i + p_B - \frac{1}{2}P$. -/
theorem wastedVotesA_sub_wastedVotesB (plan : DistrictingPlan n) :
    plan.wastedVotesA - plan.wastedVotesB =
      (∑ i, plan.voteShare i * plan.population i) -
        (∑ i, plan.partyBVoteShare i * plan.population i) +
        plan.popB - (1 / 2) * plan.totalPopulation := by
  have hA_split : ∑ i, plan.voteShare i * plan.population i =
      (∑ i ∈ plan.majorityA, plan.voteShare i * plan.population i) +
        ∑ i ∈ plan.majorityB, plan.voteShare i * plan.population i := by
    rw [majorityB_def]
    exact (Finset.sum_add_sum_compl plan.majorityA
      fun i ↦ plan.voteShare i * plan.population i).symm
  have hB_split : ∑ i, plan.partyBVoteShare i * plan.population i =
      (∑ i ∈ plan.majorityA, plan.partyBVoteShare i * plan.population i) +
        ∑ i ∈ plan.majorityB, plan.partyBVoteShare i * plan.population i := by
    rw [majorityB_def]
    exact (Finset.sum_add_sum_compl plan.majorityA
      fun i ↦ plan.partyBVoteShare i * plan.population i).symm
  have hsumA : ∑ i ∈ plan.majorityA, (plan.voteShare i - 1 / 2) * plan.population i =
      (∑ i ∈ plan.majorityA, plan.voteShare i * plan.population i) - (1 / 2) * plan.popA := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, popA_def]
  have hsumB : ∑ i ∈ plan.majorityB, (plan.partyBVoteShare i - 1 / 2) * plan.population i =
      (∑ i ∈ plan.majorityB, plan.partyBVoteShare i * plan.population i) - (1 / 2) * plan.popB := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, popB_def]
  have hpop := plan.popA_add_popB
  rw [wastedVotesA_def, wastedVotesB_def, hsumA, hsumB, hA_split, hB_split]
  linarith

/-- **Proposition 5** (`main.tex:808–815`): for general district populations $p_i$, the efficiency
gap depends solely on $\beta$ and the population fraction $p_B / P$ of majority-B districts:
$$
  \Delta_{\mathrm{eff}} = \left|\alpha - \beta + \frac{p_B}{P} - \frac{1}{2}\right|
  = \left|\frac{p_B}{P} - 2\beta + \frac{1}{2}\right|.
$$ -/
theorem efficiencyGap_eq_abs_sub (plan : DistrictingPlan n) :
    plan.efficiencyGap =
      |plan.overallShareA - plan.overallShareB + plan.popB / plan.totalPopulation - 1 / 2| ∧
    plan.efficiencyGap =
      |plan.popB / plan.totalPopulation - 2 * plan.overallShareB + 1 / 2| := by
  have hP_pos : 0 < plan.totalPopulation := plan.totalPopulation_pos'
  have hP_ne : plan.totalPopulation ≠ 0 := plan.totalPopulation_ne_zero
  have hdiff := plan.wastedVotesA_sub_wastedVotesB
  have hdiv : (plan.wastedVotesA - plan.wastedVotesB) / plan.totalPopulation =
      plan.overallShareA - plan.overallShareB + plan.popB / plan.totalPopulation - 1 / 2 := by
    rw [hdiff, overallShareA_def, overallShareB_def]
    field_simp
  have h1 : plan.efficiencyGap =
      |plan.overallShareA - plan.overallShareB + plan.popB / plan.totalPopulation - 1 / 2| := by
    have habs : |plan.wastedVotesA - plan.wastedVotesB| / |plan.totalPopulation| =
        |(plan.wastedVotesA - plan.wastedVotesB) / plan.totalPopulation| :=
      (abs_div _ _).symm
    rw [efficiencyGap_def, ← abs_of_pos hP_pos, habs, hdiv, abs_of_pos hP_pos]
  have hsum := plan.overallShareA_add_overallShareB
  have h2 : plan.overallShareA - plan.overallShareB + plan.popB / plan.totalPopulation - 1 / 2 =
      plan.popB / plan.totalPopulation - 2 * plan.overallShareB + 1 / 2 := by
    linarith
  exact ⟨h1, by rw [h1, h2]⟩

/-- **Proposition 6 (Lower Bound & Minimizer Characterization)** (`prop:minGap`, equations
`eq:300`–`eq:301`): any districting plan satisfies
$\Delta_{\mathrm{eff}} \ge \max\{0, \frac{1}{2} - 2\beta\}$, with equality if and only if
$\frac{p_B}{P} = \max\{2\beta - \frac{1}{2}, 0\}$. -/
theorem efficiencyGap_lower_bound (plan : DistrictingPlan n) :
    max 0 (1 / 2 - 2 * plan.overallShareB) ≤ plan.efficiencyGap ∧
      (plan.efficiencyGap = max 0 (1 / 2 - 2 * plan.overallShareB) ↔
        plan.popB / plan.totalPopulation = max (2 * plan.overallShareB - 1 / 2) 0) := by
  have heff : plan.efficiencyGap =
      |plan.popB / plan.totalPopulation - 2 * plan.overallShareB + 1 / 2| :=
    (plan.efficiencyGap_eq_abs_sub).2
  have hr_nonneg : 0 ≤ plan.popB / plan.totalPopulation :=
    div_nonneg plan.popB_nonneg (le_of_lt plan.totalPopulation_pos')
  rw [heff]
  by_cases hquarter : plan.overallShareB ≤ 1 / 4
  · have hmax_low : max (0 : ℝ) (1 / 2 - 2 * plan.overallShareB) = 1 / 2 - 2 * plan.overallShareB :=
      max_eq_right (by linarith)
    have hmax_r : max (2 * plan.overallShareB - 1 / 2) 0 = 0 :=
      max_eq_right (by linarith)
    have habs : |plan.popB / plan.totalPopulation - 2 * plan.overallShareB + 1 / 2| =
        plan.popB / plan.totalPopulation + (1 / 2 - 2 * plan.overallShareB) := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hmax_low, hmax_r, habs]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      linarith
    · intro hr0
      rw [hr0]
      ring
  · push Not at hquarter
    have hmax_low : max (0 : ℝ) (1 / 2 - 2 * plan.overallShareB) = 0 :=
      max_eq_left (by linarith)
    have hmax_r : max (2 * plan.overallShareB - 1 / 2) 0 = 2 * plan.overallShareB - 1 / 2 :=
      max_eq_left (by linarith)
    rw [hmax_low, hmax_r]
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_eq_zero]
    constructor
    · intro heq
      linarith
    · intro hr
      linarith

/-- Uniform-margin formula (`main.tex:864`): when all districts have equal population and uniform
competitiveness margin $\delta$,
$\delta = \frac{\frac{1}{2} - \beta}{\frac{1}{2} - p_B / P}$. -/
theorem uniformMargin_eq_of_equalPop_popB (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) {δ : ℝ} (hδ : plan.HasUniformMargin δ)
    (hden : 1 / 2 - plan.popB / plan.totalPopulation ≠ 0) :
    δ = (1 / 2 - plan.overallShareB) / (1 / 2 - plan.popB / plan.totalPopulation) := by
  have hβ := plan.overallShareB_of_hasUniformMargin heq hδ
  have hpop := plan.popB_div_totalPopulation_of_isEqualPopulation heq
  have hlin : (1 / 2 - plan.overallShareB) =
      ((plan.seatsA : ℝ) / (n : ℝ) - 1 / 2) * δ := by linarith
  rw [eq_div_iff hden, hlin, hpop]
  ring

end DistrictingPlan

/-- **Proposition 6 (Achievability)** (`prop:minGap`, equations `eq:300`–`eq:301`): for any
$n \ge 2$ and $\beta \in [0, 1/2)$, there exists a districting plan with party-B share $\beta$
achieving $\frac{p_B}{P} = \max\{2\beta - \frac{1}{2}, 0\}$ and minimum efficiency gap
$\Delta_{\mathrm{eff}} = \max\{0, \frac{1}{2} - 2\beta\}$. -/
theorem minEfficiencyGap_achievable {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < 1 / 2) :
    ∃ plan : DistrictingPlan n,
      plan.overallShareB = β ∧
        plan.popB / plan.totalPopulation = max (2 * β - 1 / 2) 0 ∧
        plan.efficiencyGap = max 0 (1 / 2 - 2 * β) := by
  have hn_pos : 0 < n := by omega
  by_cases hquarter : β ≤ 1 / 4
  · let hplan := DistrictingPlan.homogeneous n hn_pos (1 - β) (by linarith) (by linarith)
    have hB_eq : hplan.overallShareB = β := by
      have hsum := hplan.overallShareA_add_overallShareB
      rw [DistrictingPlan.homogeneous_overallShareA] at hsum
      linarith
    have hp0 : hplan.popB = 0 := DistrictingPlan.homogeneous_popB _ _ _ _ _
    have hpB : hplan.popB / hplan.totalPopulation = max (2 * β - 1 / 2) 0 := by
      rw [hp0, zero_div]
      exact (max_eq_right (by linarith)).symm
    have hlb := hplan.efficiencyGap_lower_bound
    have hp_match : hplan.popB / hplan.totalPopulation =
        max (2 * hplan.overallShareB - 1 / 2) 0 := by
      rw [hpB, hB_eq]
    refine ⟨hplan, hB_eq, hpB, ?_⟩
    rw [hlb.2.mpr hp_match, hB_eq]
  · push Not at hquarter
    set r : ℝ := 2 * β - 1 / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt_half : r < 1 / 2 := by dsimp [r]; linarith
    have h1r_pos : 0 < 1 - r := by linarith
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1_pos
    set shareA : ℝ := 1 - (β - r) / (1 - r)
    have hshareA_gt : 1 / 2 < shareA := by
      dsimp [shareA, r]
      have hnum : β - (2 * β - 1 / 2) < (1 / 2) * (1 - (2 * β - 1 / 2)) := by linarith
      have hdiv : (β - (2 * β - 1 / 2)) / (1 - (2 * β - 1 / 2)) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]
        exact hnum
      linarith
    have hshareA_lt_one : shareA < 1 := by
      dsimp [shareA, r]
      rw [sub_lt_self_iff]
      exact div_pos (by linarith) (by linarith)
    let majA : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0
    have hmajB_eq : majAᶜ = {⟨0, hn_pos⟩} := by
      ext i
      simp [majA, Fin.ext_iff]
    have hmajA_card : majA.card = n - 1 := by
      have htot := Finset.card_add_card_compl majA
      rw [hmajB_eq, Finset.card_singleton, Fintype.card_fin] at htot
      omega
    let plan : DistrictingPlan n := {
      voteShare := fun i ↦ if i.val ≠ 0 then shareA else 0
      population := fun i ↦ if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r
      majorityA := majA
      voteShare_nonneg := fun i ↦ by
        split_ifs <;> linarith
      voteShare_le_one := fun i ↦ by
        split_ifs <;> linarith
      population_nonneg := fun i ↦ by
        split_ifs
        · exact div_nonneg (le_of_lt h1r_pos) (le_of_lt hn1_pos)
        · exact le_of_lt hr_pos
      totalPopulation_pos := by
        have hsplit : ∑ i : Fin n, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r) =
            (∑ i ∈ majA, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r)) +
              ∑ i ∈ majAᶜ, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r) :=
          (Finset.sum_add_sum_compl majA _).symm
        have hA_sum : ∑ i ∈ majA, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r) =
            1 - r := by
          have h1 : ∑ i ∈ majA, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r) =
              ∑ _i ∈ majA, ((1 - r) / ((n - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [majA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          rw [h1, Finset.sum_const, hmajA_card, nsmul_eq_mul, mul_div_cancel₀ _ hn1_ne]
        have hB_sum : ∑ i ∈ majAᶜ, (if i.val ≠ 0 then (1 - r) / ((n - 1 : ℕ) : ℝ) else r) = r := by
          rw [hmajB_eq, Finset.sum_singleton]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by simp : (⟨0, hn_pos⟩ : Fin n).val = 0) h
        rw [hsplit, hA_sum, hB_sum]
        linarith
      majorityA_spec := fun i hi ↦ by
        simp only [majA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        exact hshareA_gt
      majorityB_spec := fun i hi ↦ by
        simp only [majA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        norm_num
    }
    have hP_eq : plan.totalPopulation = 1 := by
      have hsplit : plan.totalPopulation = plan.popA + plan.popB :=
        plan.popA_add_popB.symm
      have hA_sum : plan.popA = 1 - r := by
        rw [DistrictingPlan.popA_def]
        have h1 : ∑ i ∈ plan.majorityA, plan.population i =
            ∑ _i ∈ majA, ((1 - r) / ((n - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i.val ≠ 0 := by
            simpa [plan, majA] using hi
          simp [plan, hi']
        rw [h1, Finset.sum_const, hmajA_card, nsmul_eq_mul, mul_div_cancel₀ _ hn1_ne]
      have hB_sum : plan.popB = r := by
        rw [DistrictingPlan.popB_def, DistrictingPlan.majorityB_def]
        change ∑ i ∈ majAᶜ, plan.population i = r
        rw [hmajB_eq, Finset.sum_singleton]
        simp [plan]
      rw [hsplit, hA_sum, hB_sum]
      ring
    have hpB_eq : plan.popB = r := by
      rw [DistrictingPlan.popB_def, DistrictingPlan.majorityB_def]
      change ∑ i ∈ majAᶜ, plan.population i = r
      rw [hmajB_eq, Finset.sum_singleton]
      simp [plan]
    have hB_share : plan.overallShareB = β := by
      rw [DistrictingPlan.overallShareB_def, hP_eq, div_one]
      have hsplit : ∑ i : Fin n, plan.partyBVoteShare i * plan.population i =
          (∑ i ∈ majA, plan.partyBVoteShare i * plan.population i) +
            ∑ i ∈ majAᶜ, plan.partyBVoteShare i * plan.population i :=
        (Finset.sum_add_sum_compl majA _).symm
      have hA_sum : ∑ i ∈ majA, plan.partyBVoteShare i * plan.population i = β - r := by
        have h1 : ∑ i ∈ majA, plan.partyBVoteShare i * plan.population i =
            ∑ _i ∈ majA, ((1 - shareA) * ((1 - r) / ((n - 1 : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i.val ≠ 0 := by
            simpa [majA] using hi
          rw [DistrictingPlan.partyBVoteShare_def]
          simp [plan, hi']
        rw [h1, Finset.sum_const, hmajA_card, nsmul_eq_mul]
        have hsub : 1 - shareA = (β - r) / (1 - r) := by dsimp [shareA]; ring
        rw [hsub]
        field_simp
      have hB_sum : ∑ i ∈ majAᶜ, plan.partyBVoteShare i * plan.population i = r := by
        rw [hmajB_eq, Finset.sum_singleton, DistrictingPlan.partyBVoteShare_def]
        simp [plan]
      rw [hsplit, hA_sum, hB_sum]
      ring
    refine ⟨plan, hB_share, ?_, ?_⟩
    · rw [hpB_eq, hP_eq, div_one]
      exact (max_eq_left (by linarith)).symm
    · have hlb := plan.efficiencyGap_lower_bound
      have hp_match : plan.popB / plan.totalPopulation =
          max (2 * plan.overallShareB - 1 / 2) 0 := by
        rw [hpB_eq, hP_eq, div_one, hB_share]
        exact (max_eq_left (by linarith)).symm
      rw [hlb.2.mpr hp_match, hB_share]

/-- Equal-population efficiency-gap-minimizing party-A seat count (`main.tex:845–851`):
$m = n$ if $0 \le \beta \le \frac{1}{4}$ and
$m = \lfloor (\frac{3}{2} - 2\beta)n + \frac{1}{2} \rfloor$ if
$\frac{1}{4} \le \beta \le \frac{1}{2}$. -/
def equalPopMinGapSeatsA (n : ℕ) (β : ℝ) : ℤ :=
  if β ≤ 1 / 4 then (n : ℤ) else ⌊(3 / 2 - 2 * β) * (n : ℝ) + 1 / 2⌋

theorem equalPopMinGapSeatsA_def (n : ℕ) (β : ℝ) :
    equalPopMinGapSeatsA n β =
      if β ≤ 1 / 4 then (n : ℤ) else ⌊(3 / 2 - 2 * β) * (n : ℝ) + 1 / 2⌋ := by
  simp [equalPopMinGapSeatsA]

/-- Proportionality ratio (`eq:rho`, `main.tex:847`) under equal-population efficiency-gap
minimization for $\frac{1}{4} \le \beta \le \frac{1}{2}$:
$\rho = \frac{1 - (1/n)\lfloor (\frac{3}{2} - 2\beta)n + \frac{1}{2} \rfloor}{\beta}$. -/
def equalPopMinGapProportionalityRatio (n : ℕ) (β : ℝ) : ℝ :=
  (1 - (1 / (n : ℝ)) * (⌊(3 / 2 - 2 * β) * (n : ℝ) + 1 / 2⌋ : ℝ)) / β

theorem equalPopMinGapProportionalityRatio_def (n : ℕ) (β : ℝ) :
    equalPopMinGapProportionalityRatio n β =
      (1 - (1 / (n : ℝ)) * (⌊(3 / 2 - 2 * β) * (n : ℝ) + 1 / 2⌋ : ℝ)) / β := by
  simp [equalPopMinGapProportionalityRatio]

/-- Running example (`main.tex:853`): with `n = 10` equal-population districts and $\beta = 0.40$,
minimizing the efficiency gap sets $m = 7$ and yields proportionality ratio $\rho = 3/4$. -/
theorem equalPopMinGap_example_40 :
    equalPopMinGapSeatsA 10 (40 / 100) = 7 ∧
      equalPopMinGapProportionalityRatio 10 (40 / 100) = 3 / 4 := by
  have hfl : ⌊(3 / 2 - 2 * (40 / 100 : ℝ)) * ((10 : ℕ) : ℝ) + 1 / 2⌋ = 7 := by
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [equalPopMinGapSeatsA_def]
    split_ifs with hle
    · exfalso
      linarith
    · rw [hfl]
  · rw [equalPopMinGapProportionalityRatio_def, hfl]
    norm_num

/-- **Proposition 7 (Row 1 of Table `ta:minGap`)** (`main.tex:867–886`): when
$0 < \beta \le \frac{1}{4}$ and $p_B / P = \max\{2\beta - \frac{1}{2}, 0\} = 0$, the minimum
efficiency gap is $\Delta_{\mathrm{eff}} = \frac{1}{2} - 2\beta$, the proportionality ratio is
$\rho = 0$, and the uniform district competitiveness margin is $\delta = 1 - 2\beta$. -/
theorem minGap_table_row1 {β : ℝ} (hβ_le : β ≤ 1 / 4) :
    let pBRatio := max (2 * β - 1 / 2) 0
    |pBRatio - 2 * β + 1 / 2| = 1 / 2 - 2 * β ∧
      (pBRatio / β) = 0 ∧
      ((1 / 2 - β) / (1 / 2 - pBRatio)) = 1 - 2 * β := by
  dsimp only
  have hp : max (2 * β - 1 / 2) 0 = 0 := max_eq_right (by linarith)
  rw [hp, zero_div]
  refine ⟨?_, rfl, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    ring
  · field_simp
    ring

/-- **Proposition 7 (Row 2 of Table `ta:minGap`)** (`main.tex:867–886`): when
$\frac{1}{4} \le \beta < \frac{1}{2}$ and $p_B / P = \max\{2\beta - \frac{1}{2}, 0\} =
2\beta - \frac{1}{2}$, the minimum efficiency gap is $\Delta_{\mathrm{eff}} = 0$, the
proportionality ratio is $\rho = 2 - \frac{1}{2\beta}$, and the uniform district competitiveness
margin is $\delta = \frac{1}{2}$. -/
theorem minGap_table_row2 {β : ℝ} (hβ_ge : 1 / 4 ≤ β) (hβ_lt : β < 1 / 2) :
    let pBRatio := max (2 * β - 1 / 2) 0
    |pBRatio - 2 * β + 1 / 2| = 0 ∧
      (pBRatio / β) = 2 - 1 / (2 * β) ∧
      ((1 / 2 - β) / (1 / 2 - pBRatio)) = 1 / 2 := by
  dsimp only
  have hβ_ne : β ≠ 0 := by linarith
  have hp : max (2 * β - 1 / 2) 0 = 2 * β - 1 / 2 := max_eq_left (by linarith)
  rw [hp]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 2 * β - 1 / 2 - 2 * β + 1 / 2 = 0 := by ring
    rw [h0, abs_zero]
  · field_simp
  · have hden : 1 / 2 - (2 * β - 1 / 2) ≠ 0 := by linarith
    rw [div_eq_iff hden]
    ring

/-- **Proposition 7 (Plan-Level Characterization)** (`main.tex:867–886`): on an equal-population
districting plan with uniform competitiveness margin $\delta$, $\beta < 1/2$, and
efficiency-gap-minimizing population share $p_B / P = \max\{2\beta - 1/2, 0\}$, the triple
$(\Delta_{\mathrm{eff}}, \rho, \delta)$ equals $(\frac{1}{2} - 2\beta, 0, 1 - 2\beta)$ when
$\beta \le \frac{1}{4}$ and $(0, 2 - \frac{1}{2\beta}, \frac{1}{2})$ when
$\frac{1}{4} \le \beta$. -/
theorem DistrictingPlan.minGap_table_of_isEqualPopulation_hasUniformMargin {n : ℕ}
    (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    {δ : ℝ} (hδ : plan.HasUniformMargin δ)
    (hβ_lt : plan.overallShareB < 1 / 2)
    (hmin : plan.popB / plan.totalPopulation = max (2 * plan.overallShareB - 1 / 2) 0) :
    (plan.overallShareB ≤ 1 / 4 →
      plan.efficiencyGap = 1 / 2 - 2 * plan.overallShareB ∧
        proportionalityRatio n plan.seatsA plan.overallShareB = 0 ∧
        δ = 1 - 2 * plan.overallShareB) ∧
    (1 / 4 ≤ plan.overallShareB →
      plan.efficiencyGap = 0 ∧
        proportionalityRatio n plan.seatsA plan.overallShareB = 2 - 1 / (2 * plan.overallShareB) ∧
        δ = 1 / 2) := by
  have hlb := plan.efficiencyGap_lower_bound
  have hgap : plan.efficiencyGap = max 0 (1 / 2 - 2 * plan.overallShareB) := hlb.2.mpr hmin
  have hpop_seat := plan.popB_div_totalPopulation_of_isEqualPopulation heq
  have hρ : proportionalityRatio n plan.seatsA plan.overallShareB =
      (plan.popB / plan.totalPopulation) / plan.overallShareB := by
    rw [proportionalityRatio_def, hpop_seat]
  have hden : 1 / 2 - plan.popB / plan.totalPopulation ≠ 0 := by
    rw [hmin]
    by_cases hq : plan.overallShareB ≤ 1 / 4
    · rw [max_eq_right (by linarith)]
      norm_num
    · push Not at hq
      rw [max_eq_left (by linarith)]
      linarith
  have hδ_eq := plan.uniformMargin_eq_of_equalPop_popB heq hδ hden
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hr1 := minGap_table_row1 hle
    dsimp only at hr1
    have hmax_gap : max (0 : ℝ) (1 / 2 - 2 * plan.overallShareB) = 1 / 2 - 2 * plan.overallShareB :=
      max_eq_right (by linarith)
    refine ⟨by rw [hgap, hmax_gap], ?_, ?_⟩
    · rw [hρ, hmin]
      exact hr1.2.1
    · rw [hδ_eq, hmin]
      exact hr1.2.2
  · have hr2 := minGap_table_row2 hge hβ_lt
    dsimp only at hr2
    have hmax_gap : max (0 : ℝ) (1 / 2 - 2 * plan.overallShareB) = 0 :=
      max_eq_left (by linarith)
    refine ⟨by rw [hgap, hmax_gap], ?_, ?_⟩
    · rw [hρ, hmin]
      exact hr2.2.1
    · rw [hδ_eq, hmin]
      exact hr2.2.2

/-- Running example (`main.tex:871`): at $\beta = 30\%$, minimizing the efficiency gap yields
$\rho = 1/3$ simultaneously with a wide competitiveness margin $\delta = 1/2$. -/
theorem minGap_example_30 :
    (2 : ℝ) - 1 / (2 * (30 / 100)) = 1 / 3 := by
  norm_num

end Papers.arxiv_2108_06381

end

end
