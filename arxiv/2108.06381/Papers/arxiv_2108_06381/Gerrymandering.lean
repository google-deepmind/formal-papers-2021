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
public import «Papers».arxiv_2108_06381.SeatShareBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gerrymandering via Packing and Cracking

This module formalizes Section 3 ("Gerrymandering") of Benadè, Ho-Nguyen, and Hooker
(`arXiv:2108.06381v2`), analyzing how a minority party B ($0 < \beta < 1/2$) can maximize its
legislative seat count $n - m$ under equal-population districting by cracking party-B voters to
win $n - m$ districts by an arbitrarily small margin $\epsilon > 0$ while packing party-A
voters into the remaining $m$ districts.

## Main declarations

- `DistrictingPlan.packingShareA_eq`: Equation `eq:20`, expressing the required packed party-A
  average share $\bar{\alpha} = \frac{n}{m}\alpha - \frac{1}{2}(1 - \epsilon)(\frac{n}{m} - 1)$
  when $\bar{\beta} = \frac{1}{2}(1 + \epsilon)$.
- `DistrictingPlan.seatsA_ratio_of_crackedMargin`: Equation `eq:07`, relating $m/n$ to
  $\alpha$, $\bar{\alpha}$, and $\epsilon$.
- `ceil_crackedSeatsA_eq_sub_floor`: ceiling-to-floor identity
  $\lceil n \frac{\alpha - (1-\epsilon)/2}{1 - (1-\epsilon)/2} \rceil =
  n - \lfloor \frac{2n\beta}{1+\epsilon} \rfloor$.
- `maxGerrymanderSeatsB`: the maximum integer seat count $b_{\max}(n, \beta)$ equal to
  $\lfloor 2n\beta \rfloor$ when $2n\beta \notin \mathbb{Z}$ and $2n\beta - 1$ when
  $2n\beta \in \mathbb{Z}$.
- `floor_cracked_eq_maxGerrymanderSeatsB`: convergence of
  $\lfloor \frac{2n\beta}{1+\epsilon} \rfloor$ to `maxGerrymanderSeatsB n β` for sufficiently
  small $\epsilon > 0$.
- `gerrymander_seatsB_le`, `gerrymander_achievable`: Proposition 3 (first sentence), proving
  that `maxGerrymanderSeatsB n β` is both an upper bound and achievable by an explicit
  equal-population districting plan.
- `gerrymander_strict_majority_iff`, `gerrymander_half_seats_of_quarter_even`,
  `gerrymander_quarter_tie_counterexample`: sharp analysis of legislature control ($n - m > n/2$),
  recording the exact threshold $\beta > \frac{\lfloor n/2 \rfloor + 1}{2n}$ and the `n = 10`,
  $\beta = 0.26$ tie example (`5` of `10` seats).

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Equations `eq:20` (lines
  693–696), `eq:07` (lines 702–705), ceiling/floor calculation (lines 708–721), Proposition 3
  (lines 725–727), and numerical examples (line 729).

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the strict-majority control threshold
in the second sentence of Proposition 3 (`main.tex:726–727`).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06381

open Finset
open scoped BigOperators

namespace DistrictingPlan

variable {n : ℕ}

/-- Equation `eq:20`: when majority-B districts have average party-B share
$\bar{\beta} = \frac{1}{2}(1 + \epsilon)$, the average party-A share packed into majority-A
districts is $\bar{\alpha} = \frac{n}{m}\alpha - \frac{1}{2}(1 - \epsilon)(\frac{n}{m} - 1)$. -/
theorem packingShareA_eq (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) {ε : ℝ}
    (hβ : plan.avgShareB = (1 + ε) / 2) :
    plan.avgShareA =
      ((n : ℝ) / (plan.seatsA : ℝ)) * plan.overallShareA -
        (1 / 2) * (1 - ε) * ((n : ℝ) / (plan.seatsA : ℝ) - 1) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hmA plan.seatsA_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hmA_ne : (plan.seatsA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmA)
  rw [plan.avgShareA_eq_of_equalPop heq hmA hmB, hβ]
  field_simp
  ring

/-- Equation `eq:07`: when $\bar{\beta} = \frac{1}{2}(1 + \epsilon)$,
$\frac{m}{n} = \frac{\alpha - \frac{1}{2}(1 - \epsilon)}
{\bar{\alpha} - \frac{1}{2}(1 - \epsilon)}$. -/
theorem seatsA_ratio_of_crackedMargin (plan : DistrictingPlan n) (heq : plan.IsEqualPopulation)
    (hmA : 0 < plan.seatsA) (hmB : 0 < plan.seatsB) {ε : ℝ}
    (hβ : plan.avgShareB = (1 + ε) / 2) :
    (plan.seatsA : ℝ) / (n : ℝ) =
      (plan.overallShareA - (1 - ε) / 2) / (plan.avgShareA - (1 - ε) / 2) := by
  rw [plan.seatsA_ratio_eq heq hmA hmB, hβ]
  have h1 : plan.overallShareA + (1 + ε) / 2 - 1 = plan.overallShareA - (1 - ε) / 2 := by ring
  have h2 : plan.avgShareA + (1 + ε) / 2 - 1 = plan.avgShareA - (1 - ε) / 2 := by ring
  rw [h1, h2]

end DistrictingPlan

/-- Ceiling-to-floor identity (`main.tex:708–709`): for $\alpha + \beta = 1$ and
$1 + \epsilon \ne 0$,
$$
  \left\lceil n \frac{\alpha - \frac{1}{2}(1 - \epsilon)}
    {1 - \frac{1}{2}(1 - \epsilon)} \right\rceil
  = n - \left\lfloor \frac{2n\beta}{1 + \epsilon} \right\rfloor.
$$ -/
theorem ceil_crackedSeatsA_eq_sub_floor (n : ℕ) {α β ε : ℝ}
    (hsum : α + β = 1) (hε : 1 + ε ≠ 0) :
    ⌈(n : ℝ) * ((α - (1 - ε) / 2) / (1 - (1 - ε) / 2))⌉ =
      (n : ℤ) - ⌊2 * (n : ℝ) * β / (1 + ε)⌋ := by
  have hα : α = 1 - β := by linarith
  have hden2 : 1 - (1 - ε) / 2 ≠ 0 := by
    intro h0
    apply hε
    linarith
  have hfrac : (n : ℝ) * ((α - (1 - ε) / 2) / (1 - (1 - ε) / 2)) =
      (n : ℝ) - 2 * (n : ℝ) * β / (1 + ε) := by
    have h1 : (α - (1 - ε) / 2) / (1 - (1 - ε) / 2) = 1 - 2 * β / (1 + ε) := by
      rw [div_eq_iff hden2]
      field_simp
      rw [hα]
      ring
    rw [h1]
    ring
  rw [hfrac, Int.ceil_eq_iff]
  have hfl_le : (⌊2 * (n : ℝ) * β / (1 + ε)⌋ : ℝ) ≤ 2 * (n : ℝ) * β / (1 + ε) := Int.floor_le _
  have hfl_gt : 2 * (n : ℝ) * β / (1 + ε) < (⌊2 * (n : ℝ) * β / (1 + ε)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  push_cast
  refine ⟨by linarith, by linarith⟩

/-- Maximum number of legislative seats $b_{\max}(n, \beta)$ that minority party B can win under
equal-population districting: $\lfloor 2n\beta \rfloor$ if $2n\beta$ is not an integer, and
$\lfloor 2n\beta \rfloor - 1$ if $2n\beta$ is an integer. -/
def maxGerrymanderSeatsB (n : ℕ) (β : ℝ) : ℤ :=
  if ⌊2 * (n : ℝ) * β⌋ < 2 * (n : ℝ) * β then
    ⌊2 * (n : ℝ) * β⌋
  else
    ⌊2 * (n : ℝ) * β⌋ - 1

theorem maxGerrymanderSeatsB_def (n : ℕ) (β : ℝ) :
    maxGerrymanderSeatsB n β =
      if ⌊2 * (n : ℝ) * β⌋ < 2 * (n : ℝ) * β then
        ⌊2 * (n : ℝ) * β⌋
      else
        ⌊2 * (n : ℝ) * β⌋ - 1 := by
  simp [maxGerrymanderSeatsB]

theorem maxGerrymanderSeatsB_lt_two_mul (n : ℕ) (β : ℝ) :
    (maxGerrymanderSeatsB n β : ℝ) < 2 * (n : ℝ) * β := by
  rw [maxGerrymanderSeatsB_def]
  split_ifs with hlt
  · exact hlt
  · have hle : (⌊2 * (n : ℝ) * β⌋ : ℝ) ≤ 2 * (n : ℝ) * β := Int.floor_le _
    push_cast
    linarith

theorem maxGerrymanderSeatsB_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : 0 < n) :
    0 ≤ maxGerrymanderSeatsB n β := by
  have hpos : 0 < 2 * (n : ℝ) * β := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  rw [maxGerrymanderSeatsB_def]
  split_ifs with hlt
  · exact Int.floor_nonneg.mpr (le_of_lt hpos)
  · have heq : (⌊2 * (n : ℝ) * β⌋ : ℝ) = 2 * (n : ℝ) * β :=
      le_antisymm (Int.floor_le _) (not_lt.mp hlt)
    have h1 : (1 : ℤ) ≤ ⌊2 * (n : ℝ) * β⌋ := by
      by_contra hle
      push Not at hle
      have hle0 : (⌊2 * (n : ℝ) * β⌋ : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hle
      linarith
    omega

theorem maxGerrymanderSeatsB_lt_nat {n : ℕ} {β : ℝ} (hβ : β < 1 / 2) (hn : 0 < n) :
    maxGerrymanderSeatsB n β < (n : ℤ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (maxGerrymanderSeatsB n β : ℝ) < (n : ℝ) := by
    calc (maxGerrymanderSeatsB n β : ℝ) < 2 * (n : ℝ) * β := maxGerrymanderSeatsB_lt_two_mul n β
      _ < 2 * (n : ℝ) * (1 / 2) := by nlinarith
      _ = (n : ℝ) := by ring
  exact Int.cast_lt.mp hlt

/-- Small-$\epsilon$ limit (`main.tex:713–720`): for any $n \ge 1$ and $\beta > 0$, there exists
$\epsilon_0 > 0$ such that for all $0 < \epsilon < \epsilon_0$,
$$
  \left\lfloor \frac{2n\beta}{1 + \epsilon} \right\rfloor = b_{\max}(n, \beta).
$$ -/
theorem floor_cracked_eq_maxGerrymanderSeatsB {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ⌊2 * (n : ℝ) * β / (1 + ε)⌋ = maxGerrymanderSeatsB n β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2nb_pos : 0 < 2 * (n : ℝ) * β := by positivity
  set b : ℤ := maxGerrymanderSeatsB n β
  have hb_nonneg : 0 ≤ b := maxGerrymanderSeatsB_nonneg hβ hn
  have hb_nonneg_real : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_nonneg
  have hb_add_pos : 0 < (b : ℝ) + 1 := by linarith
  have hb_lt : (b : ℝ) < 2 * (n : ℝ) * β := maxGerrymanderSeatsB_lt_two_mul n β
  have h2nb_le : 2 * (n : ℝ) * β ≤ (b : ℝ) + 1 := by
    dsimp only [b]
    rw [maxGerrymanderSeatsB_def]
    split_ifs with hlt
    · exact le_of_lt (Int.lt_floor_add_one _)
    · have heq : (⌊2 * (n : ℝ) * β⌋ : ℝ) = 2 * (n : ℝ) * β :=
        le_antisymm (Int.floor_le _) (not_lt.mp hlt)
      push_cast
      linarith
  refine ⟨(2 * (n : ℝ) * β - (b : ℝ)) / ((b : ℝ) + 1), div_pos (by linarith) hb_add_pos, ?_⟩
  intro ε hε_pos hε_lt
  rw [Int.floor_eq_iff]
  have h1ε_pos : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ h1ε_pos]
    have hmul : ε * ((b : ℝ) + 1) < 2 * (n : ℝ) * β - (b : ℝ) :=
      (lt_div_iff₀ hb_add_pos).mp hε_lt
    nlinarith
  · rw [div_lt_iff₀ h1ε_pos]
    nlinarith

/-- **Proposition 3 (Upper Bound)** (`main.tex:725–727`): in any equal-population districting plan
with positive party-B support ($0 < \beta$), the number of seats $n - m$ won by party B is at most
`maxGerrymanderSeatsB n β`. -/
theorem gerrymander_seatsB_le {n : ℕ} (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) (hn : 0 < n) (hβ : 0 < plan.overallShareB) :
    (plan.seatsB : ℤ) ≤ maxGerrymanderSeatsB n plan.overallShareB := by
  by_cases hmB : plan.seatsB = 0
  · rw [hmB]
    exact maxGerrymanderSeatsB_nonneg hβ hn
  · have hmB_pos : 0 < plan.seatsB := Nat.pos_of_ne_zero hmB
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hsumB : plan.overallShareB = (∑ i, plan.partyBVoteShare i) / (n : ℝ) := by
      have h1 := plan.overallShareA_add_overallShareB
      have h2 := plan.overallShareA_of_isEqualPopulation heq
      have hsplit : ∑ i, (plan.voteShare i + plan.partyBVoteShare i) = (n : ℝ) := by
        simp
      rw [Finset.sum_add_distrib] at hsplit
      rw [h2] at h1
      have hmul1 : (∑ i, plan.voteShare i) + (n : ℝ) * plan.overallShareB = (n : ℝ) := by
        have hmul := congrArg (fun x ↦ (n : ℝ) * x) h1
        rw [mul_add, mul_div_cancel₀ _ hn_ne, mul_one] at hmul
        exact hmul
      rw [eq_div_iff hn_ne]
      linarith
    have hsplitB : ∑ i, plan.partyBVoteShare i =
        (∑ i ∈ plan.majorityA, plan.partyBVoteShare i) +
          ∑ i ∈ plan.majorityB, plan.partyBVoteShare i := by
      rw [DistrictingPlan.majorityB_def]
      exact (Finset.sum_add_sum_compl plan.majorityA plan.partyBVoteShare).symm
    have hA_nonneg : 0 ≤ ∑ i ∈ plan.majorityA, plan.partyBVoteShare i :=
      Finset.sum_nonneg fun i _ ↦ plan.partyBVoteShare_nonneg i
    have hB_gt : (plan.seatsB : ℝ) * (1 / 2) <
        ∑ i ∈ plan.majorityB, plan.partyBVoteShare i := by
      have hmB_card : 0 < plan.majorityB.card := by
        rwa [← DistrictingPlan.seatsB_def]
      have hne : plan.majorityB.Nonempty := Finset.card_pos.mp hmB_card
      have hlt : ∑ _i ∈ plan.majorityB, (1 / 2 : ℝ) <
          ∑ i ∈ plan.majorityB, plan.partyBVoteShare i :=
        Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
          plan.partyBVoteShare_gt_half_of_mem_majorityB hi
      rw [Finset.sum_const, ← DistrictingPlan.seatsB_def, nsmul_eq_mul] at hlt
      linarith
    have hstrict : (plan.seatsB : ℝ) < 2 * (n : ℝ) * plan.overallShareB := by
      rw [hsumB]
      have hmul : 2 * (n : ℝ) * ((∑ i, plan.partyBVoteShare i) / (n : ℝ)) =
          2 * ∑ i, plan.partyBVoteShare i := by
        field_simp
      rw [hmul, hsplitB]
      linarith
    rw [maxGerrymanderSeatsB_def]
    split_ifs with hlt
    · exact Int.le_floor.mpr (le_of_lt hstrict)
    · have heq_fl : (⌊2 * (n : ℝ) * plan.overallShareB⌋ : ℝ) =
          2 * (n : ℝ) * plan.overallShareB :=
        le_antisymm (Int.floor_le _) (not_lt.mp hlt)
      have hlt_fl : (plan.seatsB : ℤ) < ⌊2 * (n : ℝ) * plan.overallShareB⌋ :=
        Int.cast_lt.mp (heq_fl ▸ hstrict)
      omega

/-- **Proposition 3 (Achievability)** (`main.tex:725–727`): for any $n \ge 1$ and minority vote
share $\beta \in (0, 1/2)$, there exists an equal-population districting plan with electorate-wide
party-B share $\beta$ in which party B wins `maxGerrymanderSeatsB n β` seats. -/
theorem gerrymander_achievable {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2) :
    ∃ plan : DistrictingPlan n,
      plan.IsEqualPopulation ∧
        plan.overallShareB = β ∧
        (plan.seatsB : ℤ) = maxGerrymanderSeatsB n β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hb_nonneg : 0 ≤ maxGerrymanderSeatsB n β := maxGerrymanderSeatsB_nonneg hβ_pos hn
  have hb_lt_n : maxGerrymanderSeatsB n β < (n : ℤ) := maxGerrymanderSeatsB_lt_nat hβ_lt hn
  have hb_lt_2nb : (maxGerrymanderSeatsB n β : ℝ) < 2 * (n : ℝ) * β :=
    maxGerrymanderSeatsB_lt_two_mul n β
  set bNat : ℕ := (maxGerrymanderSeatsB n β).toNat
  have hbNat_cast : (bNat : ℤ) = maxGerrymanderSeatsB n β := Int.toNat_of_nonneg hb_nonneg
  have hbNat_real : (bNat : ℝ) = (maxGerrymanderSeatsB n β : ℝ) := by exact_mod_cast hbNat_cast
  have hbNat_lt_n : bNat < n := by exact_mod_cast hbNat_cast ▸ hb_lt_n
  set mNat : ℕ := n - bNat
  have hmNat_pos : 0 < mNat := Nat.sub_pos_of_lt hbNat_lt_n
  have hmNat_real : (mNat : ℝ) = (n : ℝ) - (bNat : ℝ) := Nat.cast_sub (le_of_lt hbNat_lt_n)
  have hmNat_pos_real : (0 : ℝ) < (mNat : ℝ) := Nat.cast_pos.mpr hmNat_pos
  set ε : ℝ := min (1 / 2) ((2 * (n : ℝ) * β - (bNat : ℝ)) / (2 * ((bNat : ℝ) + 1)))
  have hε_pos : 0 < ε := by
    apply lt_min (by norm_num)
    have hden : 0 < 2 * ((bNat : ℝ) + 1) := by positivity
    exact div_pos (by linarith) hden
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hbε_lt : (bNat : ℝ) * (1 + ε) < 2 * (n : ℝ) * β := by
    have h1 : ε ≤ (2 * (n : ℝ) * β - (bNat : ℝ)) / (2 * ((bNat : ℝ) + 1)) := min_le_right _ _
    have hden : 0 < 2 * ((bNat : ℝ) + 1) := by positivity
    have h2 : ε * (2 * ((bNat : ℝ) + 1)) ≤ 2 * (n : ℝ) * β - (bNat : ℝ) :=
      (le_div_iff₀ hden).mp h1
    nlinarith [Nat.cast_nonneg (α := ℝ) bNat]
  set βB : ℝ := (1 + ε) / 2
  set βA : ℝ := ((n : ℝ) * β - (bNat : ℝ) * βB) / (mNat : ℝ)
  have hβB_gt : 1 / 2 < βB := by dsimp [βB]; linarith
  have hβB_lt_one : βB < 1 := by dsimp [βB]; linarith
  have hβA_pos : 0 < βA := by
    dsimp [βA, βB]
    rw [lt_div_iff₀ hmNat_pos_real]
    linarith
  have hβA_lt_half : βA < 1 / 2 := by
    dsimp [βA, βB]
    rw [div_lt_iff₀ hmNat_pos_real, hmNat_real]
    have h2nb_lt_n : 2 * (n : ℝ) * β < (n : ℝ) := by nlinarith
    have hbε_nonneg : 0 ≤ (bNat : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
    linarith
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ bNat ≤ i.val
  have hA_card : A.card = mNat := by
    have hcompl_eq : Aᶜ = Finset.univ.filter fun i : Fin n ↦ i.val < bNat := by
      ext i
      simp [A]
    have hcompl_card : Aᶜ.card = bNat := by
      rw [hcompl_eq]
      exact card_filter_lt_fin n bNat (le_of_lt hbNat_lt_n)
    have htot := Finset.card_add_card_compl A
    simp only [Fintype.card_fin, hcompl_card] at htot
    omega
  refine ⟨{
    voteShare := fun i ↦ if bNat ≤ i.val then 1 - βA else 1 - βB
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
      simp [hi]
      linarith
    majorityB_spec := fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
      linarith
  }, by rw [DistrictingPlan.isEqualPopulation_iff]; intro _ _; rfl, ?_, ?_⟩
  · have hAc_card : Aᶜ.card = bNat := by
      have h := Finset.card_add_card_compl A
      simp only [Fintype.card_fin, hA_card] at h
      omega
    have hsumA : ∑ i ∈ A, (1 - (1 - βA)) = (mNat : ℝ) * βA := by
      have h1 : ∑ i ∈ A, (1 - (1 - βA)) = ∑ _i ∈ A, βA :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Finset.sum_const, hA_card, nsmul_eq_mul]
    have hsumB : ∑ i ∈ Aᶜ, (1 - (1 - βB)) = (bNat : ℝ) * βB := by
      have h1 : ∑ i ∈ Aᶜ, (1 - (1 - βB)) = ∑ _i ∈ Aᶜ, βB :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Finset.sum_const, hAc_card, nsmul_eq_mul]
    have hsplit : ∑ i : Fin n, (1 - if bNat ≤ i.val then 1 - βA else 1 - βB) =
        (∑ i ∈ A, (1 - (1 - βA))) + ∑ i ∈ Aᶜ, (1 - (1 - βB)) := by
      rw [← Finset.sum_add_sum_compl A]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_compl, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    rw [DistrictingPlan.overallShareB_def, DistrictingPlan.totalPopulation_def]
    simp only [DistrictingPlan.partyBVoteShare_def, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsplit, hsumA, hsumB]
    have hcancel : (mNat : ℝ) * βA + (bNat : ℝ) * βB = (n : ℝ) * β := by
      dsimp [βA]
      rw [mul_div_cancel₀ _ (ne_of_gt hmNat_pos_real)]
      ring
    rw [hcancel, mul_div_cancel_left₀ β hn_ne]
  · rw [DistrictingPlan.seatsB_def, DistrictingPlan.majorityB_def]
    change Aᶜ.card = maxGerrymanderSeatsB n β
    have h := Finset.card_add_card_compl A
    simp only [Fintype.card_fin, hA_card] at h
    have hcard_eq : Aᶜ.card = bNat := by omega
    rw [hcard_eq, hbNat_cast]

/-- Sharp threshold for strict majority control (`README.md#formalization-notes` Item 1):
$b_{\max}(n, \beta) > n / 2$ holds if and only if $2n\beta > \lfloor n/2 \rfloor + 1$. -/
theorem gerrymander_strict_majority_iff {n : ℕ} {β : ℝ} :
    (n : ℝ) / 2 < (maxGerrymanderSeatsB n β : ℝ) ↔ ((n / 2 : ℕ) + 1 : ℝ) < 2 * (n : ℝ) * β := by
  have h1 : (n : ℝ) / 2 < (maxGerrymanderSeatsB n β : ℝ) ↔
      ((n / 2 : ℕ) : ℤ) < maxGerrymanderSeatsB n β := by
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      have hcast : (maxGerrymanderSeatsB n β : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.mpr hle
      rw [Int.cast_natCast] at hcast
      have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have hmul : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hmul' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
        linarith
      linarith
    · intro hgt
      have hge : ((n / 2 : ℕ) : ℤ) + 1 ≤ maxGerrymanderSeatsB n β := hgt
      have hcast : ((((n / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ (maxGerrymanderSeatsB n β : ℝ) :=
        Int.cast_le.mpr hge
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hcast
      have hhalf : (n : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
        have hlt_nat : n < 2 * (n / 2) + 2 := by omega
        exact_mod_cast hlt_nat
      linarith
  rw [h1, maxGerrymanderSeatsB_def]
  split_ifs with hlt
  · constructor
    · intro hgt
      have hge : ((n / 2 : ℕ) : ℤ) + 1 ≤ ⌊2 * (n : ℝ) * β⌋ := hgt
      have hcast : ((((n / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ≤ (⌊2 * (n : ℝ) * β⌋ : ℝ) :=
        Int.cast_le.mpr hge
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hcast
      linarith
    · intro hgt
      have hge : ((n / 2 : ℕ) : ℤ) + 1 ≤ ⌊2 * (n : ℝ) * β⌋ :=
        Int.le_floor.mpr (by push_cast; exact le_of_lt hgt)
      omega
  · have heq : (⌊2 * (n : ℝ) * β⌋ : ℝ) = 2 * (n : ℝ) * β :=
      le_antisymm (Int.floor_le _) (not_lt.mp hlt)
    constructor
    · intro hgt
      have hge : ((n / 2 : ℕ) : ℤ) + 2 ≤ ⌊2 * (n : ℝ) * β⌋ := by omega
      have hcast : ((((n / 2 : ℕ) : ℤ) + 2 : ℤ) : ℝ) ≤ (⌊2 * (n : ℝ) * β⌋ : ℝ) :=
        Int.cast_le.mpr hge
      rw [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hcast
      linarith
    · intro hgt
      have hlt_int : ((n / 2 : ℕ) : ℤ) + 1 < ⌊2 * (n : ℝ) * β⌋ := by
        rw [← Int.cast_lt (R := ℝ), Int.cast_add, Int.cast_natCast, Int.cast_one]
        linarith
      omega

/-- When `n ≥ 2` is even and $\beta > 1/4$, gerrymandering achieves at least half of all seats
($b_{\max}(n, \beta) \ge n/2$). -/
theorem gerrymander_half_seats_of_quarter_even {n : ℕ} (hn : 0 < n) (heven : Even n)
    {β : ℝ} (hβ : 1 / 4 < β) :
    (n : ℝ) / 2 ≤ (maxGerrymanderSeatsB n β : ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact Nat.cast_pos.mpr this
  have h2nb : (k : ℝ) < 2 * ((k + k : ℕ) : ℝ) * β := by
    have hcast : ((k + k : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) := Nat.cast_add k k
    rw [hcast]
    have h1 : 2 * ((k : ℝ) + (k : ℝ)) * β = (k : ℝ) * (4 * β) := by ring
    rw [h1]
    nlinarith
  have hle_k : (k : ℤ) ≤ maxGerrymanderSeatsB (k + k) β := by
    rw [maxGerrymanderSeatsB_def]
    split_ifs with hlt
    · exact Int.le_floor.mpr (by exact_mod_cast le_of_lt h2nb)
    · have heq : (⌊2 * ((k + k : ℕ) : ℝ) * β⌋ : ℝ) = 2 * ((k + k : ℕ) : ℝ) * β :=
        le_antisymm (Int.floor_le _) (not_lt.mp hlt)
      have hgt : (k : ℤ) < ⌊2 * ((k + k : ℕ) : ℝ) * β⌋ := by
        rw [← Int.cast_lt (R := ℝ), Int.cast_natCast]
        linarith
      omega
  have hcast : ((k : ℤ) : ℝ) ≤ (maxGerrymanderSeatsB (k + k) β : ℝ) := Int.cast_le.mpr hle_k
  rw [Int.cast_natCast] at hcast
  rw [Nat.cast_add]
  linarith

/-- Running example (`main.tex:729`): with `n = 10` districts and $\beta = 0.41$, party B can win
`8` of the `10` seats. -/
theorem gerrymander_example_41 :
    maxGerrymanderSeatsB 10 (41 / 100) = 8 := by
  rw [maxGerrymanderSeatsB_def]
  have hfl : ⌊2 * ((10 : ℕ) : ℝ) * (41 / 100)⌋ = 8 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl]
  split_ifs with hlt
  · rfl
  · exfalso
    apply hlt
    norm_num

/-- Counterexample witness (`README.md#formalization-notes` Item 1): with `n = 10` districts and
$\beta = 0.26 > 1/4$,
party B wins at most `5 = n / 2` seats (a tie rather than strict majority control $n - m > n/2$). -/
theorem gerrymander_quarter_tie_counterexample :
    (1 / 4 : ℝ) < 26 / 100 ∧
      maxGerrymanderSeatsB 10 (26 / 100) = 5 ∧
      ¬ ((10 : ℝ) / 2 < (maxGerrymanderSeatsB 10 (26 / 100) : ℝ)) := by
  have hfl : ⌊2 * ((10 : ℕ) : ℝ) * (26 / 100)⌋ = 5 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hmax : maxGerrymanderSeatsB 10 (26 / 100) = 5 := by
    rw [maxGerrymanderSeatsB_def, hfl]
    split_ifs with hlt
    · rfl
    · exfalso
      apply hlt
      norm_num
  refine ⟨by norm_num, hmax, ?_⟩
  rw [hmax]
  norm_num

end Papers.arxiv_2108_06381

end

end
