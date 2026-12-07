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

public import «Papers».arxiv_2108_06381.ProportionalityCompetitiveness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconciling Proportionality and Competitiveness via Mixed Margins

This module formalizes Section 6 ("Designing an Objective Function") and Figure 1
(`fig:districtingORP`) of Benadè, Ho-Nguyen, and Hooker (`arXiv:2108.06381v2`), proving that
allowing $k \le \min\{m, n - m\}$ majority-A districts and $k$ majority-B districts to have an
arbitrarily small competitiveness margin $\epsilon > 0$ while the remaining $n - 2k$ districts
have margin $\delta'$ leaves the electorate-wide vote share $\beta$ and proportionality ratio
$\rho = \frac{1 - \Delta / \delta'}{1 - \Delta}$ completely unchanged.

## Main declarations

- `mixedMargin_overallShareB_eq`: algebraic cancellation identity (`main.tex:1054–1059`)
  showing that $k$ majority-A and $k$ majority-B competitive districts cancel out of $\beta$.
- `mixedCompetitiveness_exists`: Proposition 8 (`eq:010a`), constructing an explicit
  equal-population `n`-district plan together with $k$-element subsets `C_A ⊆ majorityA` and
  `C_B ⊆ majorityB` of competitive districts with margin $\epsilon \in (0, 1)$, such that all
  remaining $n - 2k$ districts have margin $\delta'$ and the proportionality ratio is
  $\rho = \frac{1 - \Delta / \delta'}{1 - \Delta}$.
- `figureOneBeforePlan`, `figureOneAfterPlan`, `figureOne_redistribution_invariance`: exact
  formalization of Figure `fig:districtingORP` (`main.tex:903–1049`), showing how `8` of `10`
  districts become competitive while preserving $\beta = 0.48$, $m = 6$, and $\rho = 5/6$.
- `mixedCompetitiveness_sub_sign_witness`: integer witness (`n = 10`, `m = 6`) illustrating the
  symbol-order typo `k ≤ m - n` in `main.tex:1066` versus `k ≤ n - m` in `main.tex:1053`.

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Figure `fig:districtingORP`
  (lines 903–1049), mixed-margin calculation (lines 1051–1060), and Proposition 8 / Equation
  `eq:010a` (lines 1065–1073).

## Formalization Notes

See `README.md#formalization-notes` (Item 2) regarding `k ≤ m - n` in `main.tex:1066`
(and `2(m - n)` in `main.tex:1051`), repaired to `k ≤ min m (n - m)` (`k ≤ n - m` when
$m \ge n / 2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06381

open Finset
open scoped BigOperators

/-- Mixed-margin vote-share identity (`main.tex:1054–1059`): `k` majority-A districts and `k`
majority-B districts with margin $\epsilon$ cancel out of $\beta$, yielding
$\beta = \frac{1}{2} - \left(\frac{m}{n} - \frac{1}{2}\right)\delta'$. -/
theorem mixedMargin_overallShareB_eq (n m k : ℕ) (ε δ' : ℝ) :
    ((k : ℝ) / (n : ℝ)) * (1 / 2 + ε) + ((k : ℝ) / (n : ℝ)) * (1 / 2 - ε) +
      (1 - (m : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)) * (1 / 2 + (1 / 2) * δ') +
      ((m : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)) * (1 / 2 - (1 / 2) * δ') =
    1 / 2 - ((m : ℝ) / (n : ℝ) - 1 / 2) * δ' := by
  ring

/-- **Proposition 8** (`eq:010a`, `main.tex:1065–1073`, with `k ≤ min m (n - m)`): for any
equal-population seat split `(m, n - m)` satisfying $\frac{m}{n} = \frac{1}{2} +
\frac{\Delta}{2\delta'}$ with $\Delta \in (0, 1)$ and $\delta' \in [\Delta, 1]$, any integer
$k \le \min\{m, n - m\}$, and any arbitrarily small competitiveness margin $\epsilon \in (0, 1)$,
there exists an equal-population districting plan with $m$ majority-A and $n - m$ majority-B
seats, $k$ majority-A districts and $k$ majority-B districts of margin $\epsilon$, and the
remaining $n - 2k$ districts of margin $\delta'$, achieving proportionality ratio
$\rho = \frac{1 - \Delta / \delta'}{1 - \Delta}$. -/
theorem mixedCompetitiveness_exists {n m k : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hk : k ≤ min m (n - m)) {Δ δ' ε : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1) (hδ'_ge : Δ ≤ δ') (hδ'_le : δ' ≤ 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hseat : (m : ℝ) / (n : ℝ) = 1 / 2 + Δ / (2 * δ')) :
    ∃ (plan : DistrictingPlan n) (CA CB : Finset (Fin n)),
      plan.IsEqualPopulation ∧
        plan.seatsA = m ∧
        plan.seatsB = n - m ∧
        plan.overallShareB = (1 - Δ) / 2 ∧
        votingMargin plan.overallShareA plan.overallShareB = Δ ∧
        CA ⊆ plan.majorityA ∧
        CB ⊆ plan.majorityB ∧
        CA.card = k ∧
        CB.card = k ∧
        (∀ i ∈ CA, plan.voteShare i - plan.partyBVoteShare i = ε) ∧
        (∀ i ∈ CB, plan.partyBVoteShare i - plan.voteShare i = ε) ∧
        (∀ i ∉ CA ∪ CB, |plan.voteShare i - plan.partyBVoteShare i| = δ') ∧
        (Finset.univ \ (CA ∪ CB)).card = n - 2 * k ∧
        proportionalityRatio n plan.seatsA plan.overallShareB =
          uniformMarginProportionality Δ δ' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le hΔ_pos hδ'_ge
  have hδ'_ne : δ' ≠ 0 := ne_of_gt hδ'_pos
  have hkm : k ≤ m := le_trans hk (min_le_left _ _)
  have hknm : k ≤ n - m := le_trans hk (min_le_right _ _)
  have h2k_le : 2 * k ≤ n := by omega
  have hmk_le_n : m + k ≤ n := by omega
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
  let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < m
  let S3 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ i.val < m + k
  let S4 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m + k ≤ i.val
  have hA_card : A.card = m := card_filter_lt_fin n m hm
  have hS1_card : S1.card = k := card_filter_lt_fin n k (by omega)
  have hS2_card : S2.card = m - k := by
    have hsub : S2 = A \ S1 := by
      ext i
      simp [S2, A, S1]
      omega
    have hsub_le : S1 ⊆ A := by
      intro i hi
      simp only [S1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    rw [hsub, Finset.card_sdiff_of_subset hsub_le, hA_card, hS1_card]
  let Smk : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m + k
  have hSmk_card : Smk.card = m + k := card_filter_lt_fin n (m + k) hmk_le_n
  have hS3_card : S3.card = k := by
    have hsub : S3 = Smk \ A := by
      ext i
      simp [S3, Smk, A]
      omega
    have hsub_le : A ⊆ Smk := by
      intro i hi
      simp only [A, Smk, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    rw [hsub, Finset.card_sdiff_of_subset hsub_le, hSmk_card, hA_card]
    omega
  have hS4_card : S4.card = n - (m + k) := by
    have hsub : S4 = Smkᶜ := by
      ext i
      simp [S4, Smk]
    have htot := Finset.card_add_card_compl Smk
    simp only [Fintype.card_fin, hSmk_card] at htot
    rw [hsub]
    omega
  let plan : DistrictingPlan n := {
    voteShare := fun i ↦
      if i.val < k then (1 + ε) / 2
      else if i.val < m then (1 + δ') / 2
      else if i.val < m + k then (1 - ε) / 2
      else (1 - δ') / 2
    population := fun _ ↦ 1
    majorityA := A
    voteShare_nonneg := fun i ↦ by
      split_ifs <;> linarith
    voteShare_le_one := fun i ↦ by
      split_ifs <;> linarith
    population_nonneg := fun _ ↦ zero_le_one
    totalPopulation_pos := by simp [hn_pos]
    majorityA_spec := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hk_i : i.val < k
      · simp [hk_i]
        linarith
      · simp [hk_i, hi]
        linarith
    majorityB_spec := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h1 : ¬ (i.val < k) := by omega
      by_cases hk_i : i.val < m + k
      · simp [h1, hi, hk_i]
        linarith
      · simp [h1, hi, hk_i]
        linarith
  }
  have hseatsA : plan.seatsA = m := by
    rw [DistrictingPlan.seatsA_def]
    exact hA_card
  have hseatsB : plan.seatsB = n - m := by
    rw [plan.seatsB_eq_sub, hseatsA]
  have hshareA : plan.overallShareA = (1 + Δ) / 2 := by
    rw [plan.overallShareA_of_isEqualPopulation ((plan.isEqualPopulation_iff).mpr fun _ _ ↦ rfl)]
    have hpart1 : ∑ i : Fin n, plan.voteShare i =
        (∑ i ∈ Smk, plan.voteShare i) + ∑ i ∈ S4, plan.voteShare i := by
      have hcompl : S4 = Smkᶜ := by ext i; simp [S4, Smk]
      rw [hcompl]
      exact (Finset.sum_add_sum_compl Smk plan.voteShare).symm
    have hpart2 : ∑ i ∈ Smk, plan.voteShare i =
        (∑ i ∈ A, plan.voteShare i) + ∑ i ∈ S3, plan.voteShare i := by
      have hsub_le : A ⊆ Smk := by
        intro i hi
        simp only [A, Smk, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have h3 : S3 = Smk \ A := by ext i; simp [S3, Smk, A]; omega
      rw [h3, ← Finset.sum_sdiff hsub_le, add_comm]
    have hpart3 : ∑ i ∈ A, plan.voteShare i =
        (∑ i ∈ S1, plan.voteShare i) + ∑ i ∈ S2, plan.voteShare i := by
      have hsub_le : S1 ⊆ A := by
        intro i hi
        simp only [S1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have h2 : S2 = A \ S1 := by ext i; simp [S2, A, S1]; omega
      rw [h2, ← Finset.sum_sdiff hsub_le, add_comm]
    have hsum1 : ∑ i ∈ S1, plan.voteShare i = (k : ℝ) * ((1 + ε) / 2) := by
      have h1 : ∑ i ∈ S1, plan.voteShare i = ∑ _i ∈ S1, ((1 + ε) / 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [plan, hi]
      rw [h1, Finset.sum_const, hS1_card, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ S2, plan.voteShare i = ((m - k : ℕ) : ℝ) * ((1 + δ') / 2) := by
      have h1 : ∑ i ∈ S2, plan.voteShare i = ∑ _i ∈ S2, ((1 + δ') / 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt1 : ¬ (i.val < k) := by omega
        simp [plan, hlt1, hi.2]
      rw [h1, Finset.sum_const, hS2_card, nsmul_eq_mul]
    have hsum3 : ∑ i ∈ S3, plan.voteShare i = (k : ℝ) * ((1 - ε) / 2) := by
      have h1 : ∑ i ∈ S3, plan.voteShare i = ∑ _i ∈ S3, ((1 - ε) / 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt1 : ¬ (i.val < k) := by omega
        have hlt2 : ¬ (i.val < m) := by omega
        simp [plan, hlt1, hlt2, hi.2]
      rw [h1, Finset.sum_const, hS3_card, nsmul_eq_mul]
    have hsum4 : ∑ i ∈ S4, plan.voteShare i = ((n - (m + k) : ℕ) : ℝ) * ((1 - δ') / 2) := by
      have h1 : ∑ i ∈ S4, plan.voteShare i = ∑ _i ∈ S4, ((1 - δ') / 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt1 : ¬ (i.val < k) := by omega
        have hlt2 : ¬ (i.val < m) := by omega
        have hlt3 : ¬ (i.val < m + k) := by omega
        simp [plan, hlt1, hlt2, hlt3]
      rw [h1, Finset.sum_const, hS4_card, nsmul_eq_mul]
    rw [hpart1, hpart2, hpart3, hsum1, hsum2, hsum3, hsum4]
    have hcast2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
    have hcast4 : ((n - (m + k) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + (k : ℝ)) := by
      rw [Nat.cast_sub hmk_le_n, Nat.cast_add]
    rw [hcast2, hcast4]
    have hm_eq : (m : ℝ) = (n : ℝ) * (1 / 2 + Δ / (2 * δ')) := by
      rw [← hseat, mul_div_cancel₀ _ hn_ne]
    rw [hm_eq]
    field_simp
    ring
  have hshareB : plan.overallShareB = (1 - Δ) / 2 := by
    have hsum := plan.overallShareA_add_overallShareB
    linarith
  have hmargin : votingMargin plan.overallShareA plan.overallShareB = Δ := by
    rw [votingMargin_def, hshareA, hshareB]
    ring
  have hS1_sub : S1 ⊆ plan.majorityA := by
    intro i hi
    simp only [S1, plan, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hS3_sub : S3 ⊆ plan.majorityB := by
    intro i hi
    rw [DistrictingPlan.mem_majorityB_iff]
    simp only [S3, plan, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hdisj : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi3
    simp only [S1, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi3
    omega
  refine ⟨plan, S1, S3, (plan.isEqualPopulation_iff).mpr fun _ _ ↦ rfl,
    hseatsA, hseatsB, hshareB, hmargin,
    hS1_sub, hS3_sub, hS1_card, hS3_card, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [DistrictingPlan.partyBVoteShare_def]
    simp [plan, hi]
    ring
  · intro i hi
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : ¬ (i.val < k) := by omega
    have h2 : ¬ (i.val < m) := by omega
    rw [DistrictingPlan.partyBVoteShare_def]
    simp [plan, h1, h2, hi.2]
    ring
  · intro i hi
    simp only [Finset.mem_union, S1, S3, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hi
    have h1 : ¬ (i.val < k) := hi.1
    by_cases him : i.val < m
    · rw [DistrictingPlan.partyBVoteShare_def]
      simp only [plan, h1, him, ↓reduceIte]
      have hdiff : (1 + δ') / 2 - (1 - (1 + δ') / 2) = δ' := by ring
      rw [hdiff, abs_of_pos hδ'_pos]
    · have h3 : ¬ (i.val < m + k) := by omega
      rw [DistrictingPlan.partyBVoteShare_def]
      simp only [plan, h1, him, h3, ↓reduceIte]
      have hdiff : (1 - δ') / 2 - (1 - (1 - δ') / 2) = -δ' := by ring
      rw [hdiff, abs_neg, abs_of_pos hδ'_pos]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, hS1_card, hS3_card]
    omega
  · have hβ_ne : plan.overallShareB ≠ 0 := by rw [hshareB]; linarith
    have h1Δ_ne : 1 - Δ ≠ 0 := by linarith
    rw [proportionalityRatio_def, uniformMarginProportionality_def, hseatsA, hseat, hshareB]
    field_simp
    ring

/-- Top half of Figure `fig:districtingORP` (`main.tex:903–989`): 10 equal-population districts
with 6 districts having `(6, 4)` voters (`α_i = 0.6`) and 4 districts having `(4, 6)` voters
(`α_i = 0.4`), yielding $\beta = 0.48$, $m = 6$, $\rho = 5/6$, and uniform margin $20\%$. -/
def figureOneBeforePlan : DistrictingPlan 10 where
  voteShare := fun i ↦ if i.val < 6 then (6 / 10 : ℝ) else (4 / 10 : ℝ)
  population := fun _ ↦ 10
  majorityA := Finset.univ.filter fun i : Fin 10 ↦ i.val < 6
  voteShare_nonneg := fun i ↦ by split_ifs <;> norm_num
  voteShare_le_one := fun i ↦ by split_ifs <;> norm_num
  population_nonneg := fun _ ↦ by norm_num
  totalPopulation_pos := by norm_num
  majorityA_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    norm_num
  majorityB_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
    norm_num

/-- Bottom half of Figure `fig:districtingORP` (`main.tex:991–1041`): 10 equal-population districts
obtained by exchanging $1 - \epsilon$ voters between 4 majority-A and 4 majority-B districts:
districts `1..4` have `(5 + ε, 5 - ε)` voters, districts `5..6` have `(6, 4)` voters, and
districts `7..10` have `(5 - ε, 5 + ε)` voters. -/
def figureOneAfterPlan (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) : DistrictingPlan 10 where
  voteShare := fun i ↦
    if i.val < 4 then (5 + ε) / 10
    else if i.val < 6 then 6 / 10
    else (5 - ε) / 10
  population := fun _ ↦ 10
  majorityA := Finset.univ.filter fun i : Fin 10 ↦ i.val < 6
  voteShare_nonneg := fun i ↦ by split_ifs <;> linarith
  voteShare_le_one := fun i ↦ by split_ifs <;> linarith
  population_nonneg := fun _ ↦ by norm_num
  totalPopulation_pos := by norm_num
  majorityA_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases h4 : i.val < 4
    · simp [h4]
      linarith
    · simp [h4, hi]
      norm_num
  majorityB_spec := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h4 : ¬ (i.val < 4) := by omega
    simp [h4, hi]
    linarith

/-- Verification of Figure `fig:districtingORP` (`main.tex:903–1060`): both plans have equal
district populations, `m = 6` majority-A seats, `n - m = 4` majority-B seats, $\beta = 48/100$,
and proportionality ratio $\rho = 5/6$, while `figureOneAfterPlan ε` makes `8` districts
competitive with margin $\epsilon / 5$ and leaves only `2` districts with margin $1 / 5$. -/
theorem figureOne_redistribution_invariance (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    figureOneBeforePlan.IsEqualPopulation ∧
      (figureOneAfterPlan ε hε_pos hε_lt).IsEqualPopulation ∧
      figureOneBeforePlan.seatsA = 6 ∧
      (figureOneAfterPlan ε hε_pos hε_lt).seatsA = 6 ∧
      figureOneBeforePlan.overallShareB = 48 / 100 ∧
      (figureOneAfterPlan ε hε_pos hε_lt).overallShareB = 48 / 100 ∧
      proportionalityRatio 10 figureOneBeforePlan.seatsA figureOneBeforePlan.overallShareB = 5 / 6 ∧
      proportionalityRatio 10 (figureOneAfterPlan ε hε_pos hε_lt).seatsA
        (figureOneAfterPlan ε hε_pos hε_lt).overallShareB = 5 / 6 ∧
      (∀ i : Fin 10, i.val < 4 →
        (figureOneAfterPlan ε hε_pos hε_lt).voteShare i -
          (figureOneAfterPlan ε hε_pos hε_lt).partyBVoteShare i = ε / 5) ∧
      (∀ i : Fin 10, 6 ≤ i.val →
        (figureOneAfterPlan ε hε_pos hε_lt).partyBVoteShare i -
          (figureOneAfterPlan ε hε_pos hε_lt).voteShare i = ε / 5) := by
  have hcard : (Finset.univ.filter fun i : Fin 10 ↦ i.val < 6).card = 6 := by decide
  have hseats1 : figureOneBeforePlan.seatsA = 6 := by
    rw [DistrictingPlan.seatsA_def]
    exact hcard
  have hseats2 : (figureOneAfterPlan ε hε_pos hε_lt).seatsA = 6 := by
    rw [DistrictingPlan.seatsA_def]
    exact hcard
  have heq1 : figureOneBeforePlan.IsEqualPopulation :=
    (figureOneBeforePlan.isEqualPopulation_iff).mpr fun _ _ ↦ rfl
  have heq2 : (figureOneAfterPlan ε hε_pos hε_lt).IsEqualPopulation :=
    ((figureOneAfterPlan ε hε_pos hε_lt).isEqualPopulation_iff).mpr fun _ _ ↦ rfl
  have hB1 : figureOneBeforePlan.overallShareB = 48 / 100 := by
    have hsum := figureOneBeforePlan.overallShareA_add_overallShareB
    have hA : figureOneBeforePlan.overallShareA = 52 / 100 := by
      rw [figureOneBeforePlan.overallShareA_of_isEqualPopulation heq1]
      simp [figureOneBeforePlan, Fin.sum_univ_succ]
      norm_num
    linarith
  have hB2 : (figureOneAfterPlan ε hε_pos hε_lt).overallShareB = 48 / 100 := by
    have hsum := (figureOneAfterPlan ε hε_pos hε_lt).overallShareA_add_overallShareB
    have hA : (figureOneAfterPlan ε hε_pos hε_lt).overallShareA = 52 / 100 := by
      rw [(figureOneAfterPlan ε hε_pos hε_lt).overallShareA_of_isEqualPopulation heq2]
      simp [figureOneAfterPlan, Fin.sum_univ_succ]
      ring
    linarith
  refine ⟨heq1, heq2, hseats1, hseats2, hB1, hB2, ?_, ?_, ?_, ?_⟩
  · rw [proportionalityRatio_def, hseats1, hB1]
    norm_num
  · rw [proportionalityRatio_def, hseats2, hB2]
    norm_num
  · intro i hi
    rw [DistrictingPlan.partyBVoteShare_def]
    simp [figureOneAfterPlan, hi]
    ring
  · intro i hi
    have h1 : ¬ (i.val < 4) := by omega
    have h2 : ¬ (i.val < 6) := by omega
    rw [DistrictingPlan.partyBVoteShare_def]
    simp [figureOneAfterPlan, h1, h2]
    ring

/-- Integer witness (`README.md#formalization-notes` Item 2): in the Figure `fig:districtingORP`
parameter regime
(`n = 10`, `m = 6`), the literal expression `m - n` from `main.tex:1066` is `-4 < 0`, whereas
`n - m = 4` matches `k ≤ n - m` in `main.tex:1053`. -/
theorem mixedCompetitiveness_sub_sign_witness :
    (6 : ℤ) - (10 : ℤ) < 0 ∧ (10 : ℤ) - (6 : ℤ) = 4 := by
  norm_num

end Papers.arxiv_2108_06381

end

end
