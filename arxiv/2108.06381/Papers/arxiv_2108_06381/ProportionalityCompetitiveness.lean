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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proportionality versus Uniform Competitiveness

This module formalizes Section 4 ("Proportionality and Competitiveness") of Benadè, Ho-Nguyen,
and Hooker (`arXiv:2108.06381v2`), proving that requiring a uniform competitiveness margin $\delta$
in every equal-population district enforces an exact trade-off between $\delta$ and the party-B
proportionality ratio $\rho = (1 - m / n) / \beta$.

## Main declarations

- `DistrictingPlan.overallShareB_of_hasUniformMargin`,
  `DistrictingPlan.seatsA_ratio_of_hasUniformMargin`: Equations `eq:023`, expressing $\beta$ and
  $m / n$ in terms of the uniform district margin $\delta$.
- `DistrictingPlan.proportionalityRatio_of_hasUniformMargin`: Proposition 4 (`eq:010`), proving
  $\rho = \frac{1 - \Delta / \delta}{1 - \Delta}$ where $\Delta = \alpha - \beta$.
- `uniformMarginProportionality`: closed-form formula $\frac{1 - \Delta / \delta}{1 - \Delta}$
  together with its monotonicity, upper bound $\rho \le 1$, lower bound $\delta \ge \Delta$ when
  $\rho \ge 0$, and zero-seat boundary $\rho = 0$ at $\delta = \Delta$.
- `DistrictingPlan.ofUniformMargin`: constructive realization of uniform-margin districting
  plans, instantiated on the Section 4 running examples ($\beta = 0.48$, $\delta = 0.20$ giving
  $\rho = 5/6$, and $\delta = 0.08$ giving $\rho = 13/25$).

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Equations `eq:023` (lines
  751–756), Proposition 4 / Equation `eq:010` (lines 758–764), and trade-off analysis and
  running examples (lines 766–770).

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

/-- First equation of `eq:023`: under equal district populations and uniform competitiveness
margin $\delta$ in every district,
$\beta = \frac{1}{2} - \left(\frac{m}{n} - \frac{1}{2}\right)\delta$. -/
theorem overallShareB_of_hasUniformMargin (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    {δ : ℝ} (hδ : plan.HasUniformMargin δ) :
    plan.overallShareB = 1 / 2 - ((plan.seatsA : ℝ) / (n : ℝ) - 1 / 2) * δ := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hpos := plan.totalPopulation_pos
    simp at hpos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hsumA : ∑ i ∈ plan.majorityA, plan.voteShare i =
      (plan.seatsA : ℝ) * ((1 + δ) / 2) := by
    have h1 : ∑ i ∈ plan.majorityA, plan.voteShare i =
        ∑ _i ∈ plan.majorityA, ((1 + δ) / 2) :=
      Finset.sum_congr rfl fun i hi ↦ plan.voteShare_of_hasUniformMargin_A hδ hi
    rw [h1, Finset.sum_const, ← seatsA_def, nsmul_eq_mul]
  have hsumB : ∑ i ∈ plan.majorityB, plan.voteShare i =
      (plan.seatsB : ℝ) * ((1 - δ) / 2) := by
    have h1 : ∑ i ∈ plan.majorityB, plan.voteShare i =
        ∑ _i ∈ plan.majorityB, ((1 - δ) / 2) :=
      Finset.sum_congr rfl fun i hi ↦ plan.voteShare_of_hasUniformMargin_B hδ hi
    rw [h1, Finset.sum_const, ← seatsB_def, nsmul_eq_mul]
  have hsplit : ∑ i, plan.voteShare i =
      (∑ i ∈ plan.majorityA, plan.voteShare i) +
        ∑ i ∈ plan.majorityB, plan.voteShare i := by
    rw [majorityB_def]
    exact (Finset.sum_add_sum_compl plan.majorityA plan.voteShare).symm
  have hA : plan.overallShareA =
      ((plan.seatsA : ℝ) * ((1 + δ) / 2) + (plan.seatsB : ℝ) * ((1 - δ) / 2)) / (n : ℝ) := by
    rw [plan.overallShareA_of_isEqualPopulation heq, hsplit, hsumA, hsumB]
  have hAB := plan.overallShareA_add_overallShareB
  have hcastB := plan.cast_seatsB_eq_sub
  rw [hA, hcastB] at hAB
  rw [eq_sub_iff_add_eq]
  have hlin : ((plan.seatsA : ℝ) * ((1 + δ) / 2) +
      ((n : ℝ) - (plan.seatsA : ℝ)) * ((1 - δ) / 2)) / (n : ℝ) +
      (1 / 2 - ((plan.seatsA : ℝ) / (n : ℝ) - 1 / 2) * δ) = 1 := by
    field_simp
    ring
  linarith

/-- Second equation of `eq:023`: under equal district populations and uniform nonzero
competitiveness margin $\delta$,
$\frac{m}{n} = \frac{1}{2} + \frac{\frac{1}{2} - \beta}{\delta}$. -/
theorem seatsA_ratio_of_hasUniformMargin (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    {δ : ℝ} (hδ : plan.HasUniformMargin δ) (hδ_ne : δ ≠ 0) :
    (plan.seatsA : ℝ) / (n : ℝ) = 1 / 2 + (1 / 2 - plan.overallShareB) / δ := by
  have hβ := plan.overallShareB_of_hasUniformMargin heq hδ
  have hdiff : (plan.seatsA : ℝ) / (n : ℝ) - 1 / 2 = (1 / 2 - plan.overallShareB) / δ := by
    rw [eq_div_iff hδ_ne]
    linarith
  linarith

/-- **Proposition 4** (equation `eq:010`): if all districts have equal population and uniform
competitiveness margin $\delta \ne 0$, and $\Delta = \alpha - \beta$ is the electorate-wide
voting margin with $\beta > 0$ (equivalently $\Delta < 1$), then the proportionality ratio is
$$
  \rho = \frac{1 - \Delta / \delta}{1 - \Delta}.
$$ -/
theorem proportionalityRatio_of_hasUniformMargin (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) {δ : ℝ} (hδ : plan.HasUniformMargin δ) (hδ_ne : δ ≠ 0)
    (hβ_ne : plan.overallShareB ≠ 0) :
    proportionalityRatio n plan.seatsA plan.overallShareB =
      (1 - votingMargin plan.overallShareA plan.overallShareB / δ) /
        (1 - votingMargin plan.overallShareA plan.overallShareB) := by
  have hm := plan.seatsA_ratio_of_hasUniformMargin heq hδ hδ_ne
  have hΔ : votingMargin plan.overallShareA plan.overallShareB = 1 - 2 * plan.overallShareB :=
    votingMargin_eq_one_sub_two_mul plan.overallShareA_add_overallShareB
  have h1Δ_ne : 1 - votingMargin plan.overallShareA plan.overallShareB ≠ 0 := by
    rw [hΔ]
    intro h0
    apply hβ_ne
    linarith
  rw [proportionalityRatio_def, hm, hΔ]
  field_simp
  ring

end DistrictingPlan

/-- Closed-form proportionality ratio
$\rho(\Delta, \delta) = \frac{1 - \Delta / \delta}{1 - \Delta}$ as a function of the electorate
margin $\Delta$ and uniform district margin $\delta$. -/
def uniformMarginProportionality (Δ δ : ℝ) : ℝ :=
  (1 - Δ / δ) / (1 - Δ)

theorem uniformMarginProportionality_def (Δ δ : ℝ) :
    uniformMarginProportionality Δ δ = (1 - Δ / δ) / (1 - Δ) := by
  simp [uniformMarginProportionality]

/-- Upper bound $\rho \le 1$ whenever $0 < \Delta < 1$ and $0 < \delta \le 1$. -/
theorem uniformMarginProportionality_le_one {Δ δ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    uniformMarginProportionality Δ δ ≤ 1 := by
  rw [uniformMarginProportionality_def, div_le_one (by linarith)]
  have hle : Δ ≤ Δ / δ := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  linarith

/-- Monotonicity: smaller district margin $\delta_1 \le \delta_2$ (more competitive districts)
forces smaller proportionality ratio $\rho(\Delta, \delta_1) \le \rho(\Delta, \delta_2)$. -/
theorem uniformMarginProportionality_mono {Δ δ₁ δ₂ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1) (hδ₁_pos : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    uniformMarginProportionality Δ δ₁ ≤ uniformMarginProportionality Δ δ₂ := by
  rw [uniformMarginProportionality_def, uniformMarginProportionality_def]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hdiv : Δ / δ₂ ≤ Δ / δ₁ := div_le_div_of_nonneg_left (le_of_lt hΔ_pos) hδ₁_pos hδ
  linarith

/-- Nonnegative proportionality ($\rho \ge 0$) requires $\delta \ge \Delta$. -/
theorem margin_ge_votingMargin_of_nonneg {Δ δ : ℝ}
    (hΔ_lt : Δ < 1) (hδ_pos : 0 < δ)
    (hρ : 0 ≤ uniformMarginProportionality Δ δ) :
    Δ ≤ δ := by
  rw [uniformMarginProportionality_def, div_nonneg_iff] at hρ
  rcases hρ with ⟨hnum, _⟩ | ⟨_, hden⟩
  · have hle : Δ / δ ≤ 1 := by linarith
    exact (div_le_one hδ_pos).mp hle
  · linarith

/-- When $\delta = \Delta$, the proportionality ratio vanishes ($\rho = 0$), so party B wins no
seats. -/
theorem uniformMarginProportionality_self {Δ : ℝ} (hΔ_ne0 : Δ ≠ 0) :
    uniformMarginProportionality Δ Δ = 0 := by
  rw [uniformMarginProportionality_def, div_self hΔ_ne0, sub_self, zero_div]

/-- Construct an equal-population `n`-district plan with `m` majority-A districts (`m ≤ n`) and
`n - m` majority-B districts having uniform margin `δ ∈ (0, 1]`. -/
def DistrictingPlan.ofUniformMargin (n m : ℕ) (hn : 0 < n)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) : DistrictingPlan n where
  voteShare := fun i ↦ if i.val < m then (1 + δ) / 2 else (1 - δ) / 2
  population := fun _ ↦ 1
  majorityA := Finset.univ.filter fun i : Fin n ↦ i.val < m
  voteShare_nonneg := fun i ↦ by
    split_ifs <;> linarith
  voteShare_le_one := fun i ↦ by
    split_ifs <;> linarith
  population_nonneg := fun _ ↦ zero_le_one
  totalPopulation_pos := by simp [Nat.cast_pos.mpr hn]
  majorityA_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    linarith
  majorityB_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    linarith

theorem DistrictingPlan.ofUniformMargin_seatsA (n m : ℕ) (hn : 0 < n) (hm : m ≤ n)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (DistrictingPlan.ofUniformMargin n m hn δ hδ_pos hδ_le).seatsA = m := by
  rw [DistrictingPlan.seatsA_def]
  exact card_filter_lt_fin n m hm

theorem DistrictingPlan.ofUniformMargin_hasUniformMargin (n m : ℕ) (hn : 0 < n)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (DistrictingPlan.ofUniformMargin n m hn δ hδ_pos hδ_le).HasUniformMargin δ := by
  rw [DistrictingPlan.hasUniformMargin_def]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [DistrictingPlan.ofUniformMargin, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [DistrictingPlan.ofUniformMargin, DistrictingPlan.partyBVoteShare_def, hi]
    ring
  · simp only [DistrictingPlan.mem_majorityB_iff, DistrictingPlan.ofUniformMargin,
      Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [DistrictingPlan.ofUniformMargin, DistrictingPlan.partyBVoteShare_def, hi]
    ring

/-- Running examples (`main.tex:768–769`): with `n = 10` and $\beta = 48\%$ ($\Delta = 4\%$),
a uniform margin of $\delta = 20\%$ yields $m = 6$ ($\rho = 5/6$), whereas tightening the margin
to $\delta = 8\%$ yields $\rho = 25/48 \approx 52\%$. -/
theorem uniformMargin_running_examples :
    uniformMarginProportionality (4 / 100) (20 / 100) = 5 / 6 ∧
      uniformMarginProportionality (4 / 100) (8 / 100) = 25 / 48 := by
  simp [uniformMarginProportionality_def]
  norm_num

end Papers.arxiv_2108_06381

end

end
