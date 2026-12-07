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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Political Districting without Geography: Core Definitions

This module defines the non-geographical two-party political districting framework of
Benadè, Ho-Nguyen, and Hooker (`arXiv:2108.06381v2`, Section 2 and Section 5.1).

## Main declarations

- `DistrictingPlan`: an `n`-district partition specifying each district's party-A vote share
  $\alpha_i \in [0, 1]$, nonnegative district population $p_i$ with positive total population, and
  the partition into majority-A districts $\mathcal{A}$ and majority-B districts
  $\mathcal{B} = \mathcal{A}^c$.
- `DistrictingPlan.partyBVoteShare`: the party-B vote fraction $\beta_i = 1 - \alpha_i$ in each
  district.
- `DistrictingPlan.seatsA`, `DistrictingPlan.seatsB`: seat counts $m = |\mathcal{A}|$ and
  $n - m = |\mathcal{B}|$.
- `DistrictingPlan.overallShareA`, `DistrictingPlan.overallShareB`: electorate-wide vote shares
  $\alpha$ and $\beta$.
- `DistrictingPlan.avgShareA`, `DistrictingPlan.avgShareB`: average majority-party vote shares
  $\bar{\alpha}$ across $\mathcal{A}$ and $\bar{\beta}$ across $\mathcal{B}$.
- `DistrictingPlan.IsEqualPopulation`: equal-population condition $p_i = p_j$ for all districts.
- `proportionalityRatio`: party-B proportionality ratio $\rho = (1 - m / n) / \beta$.
- `votingMargin`: electorate-wide voting margin $\Delta = \alpha - \beta$.
- `DistrictingPlan.HasUniformMargin`: constant district-level victory margin $\delta$ across all
  districts.
- `DistrictingPlan.wastedVotesA`, `DistrictingPlan.wastedVotesB`, `DistrictingPlan.efficiencyGap`:
  wasted votes and the efficiency gap $\Delta_{\mathrm{eff}} = |W_A - W_B| / P$.

## Source correspondence

- `main.tex` (`arXiv:2108.06381v2`): Table `ta:symbols` (lines
  609–631), Section 2 (lines 588–648), Section 4 (lines 740–757), and Section 5.1 (lines
  786–807).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06381

open Finset
open scoped BigOperators

/-- A two-party political districting plan across `n` districts with party-A vote fractions
`voteShare i = α_i`, district populations `population i = p_i`, and majority-A district index set
`majorityA = 𝒜` (so majority-B districts form the complement `𝒜ᶜ`). -/
@[ext]
structure DistrictingPlan (n : ℕ) where
  /-- Fraction $\alpha_i \in [0, 1]$ of voters in district $i$ aligned with party A. -/
  voteShare : Fin n → ℝ
  /-- Voting population $p_i \ge 0$ of district $i$. -/
  population : Fin n → ℝ
  /-- Index set $\mathcal{A}$ of majority-A districts. -/
  majorityA : Finset (Fin n)
  /-- Party-A vote fractions are nonnegative. -/
  voteShare_nonneg : ∀ i, 0 ≤ voteShare i
  /-- Party-A vote fractions are at most `1`. -/
  voteShare_le_one : ∀ i, voteShare i ≤ 1
  /-- District populations are nonnegative. -/
  population_nonneg : ∀ i, 0 ≤ population i
  /-- Total electorate population is strictly positive. -/
  totalPopulation_pos : 0 < ∑ i, population i
  /-- Every district in `majorityA` has strict party-A majority ($\alpha_i > 1/2$). -/
  majorityA_spec : ∀ i, i ∈ majorityA → (1 / 2 : ℝ) < voteShare i
  /-- Every district outside `majorityA` has strict party-B majority ($\alpha_i < 1/2$). -/
  majorityB_spec : ∀ i, i ∉ majorityA → voteShare i < (1 / 2 : ℝ)

namespace DistrictingPlan

variable {n : ℕ}

/-- Fraction $\beta_i = 1 - \alpha_i$ of voters in district `i` aligned with party B. -/
def partyBVoteShare (plan : DistrictingPlan n) (i : Fin n) : ℝ :=
  1 - plan.voteShare i

theorem partyBVoteShare_def (plan : DistrictingPlan n) (i : Fin n) :
    plan.partyBVoteShare i = 1 - plan.voteShare i := by
  simp [partyBVoteShare]

@[simp]
theorem voteShare_add_partyBVoteShare (plan : DistrictingPlan n) (i : Fin n) :
    plan.voteShare i + plan.partyBVoteShare i = 1 := by
  simp [partyBVoteShare]

theorem partyBVoteShare_nonneg (plan : DistrictingPlan n) (i : Fin n) :
    0 ≤ plan.partyBVoteShare i := by
  have h := plan.voteShare_le_one i
  simp only [partyBVoteShare]
  linarith

theorem partyBVoteShare_le_one (plan : DistrictingPlan n) (i : Fin n) :
    plan.partyBVoteShare i ≤ 1 := by
  have h := plan.voteShare_nonneg i
  simp only [partyBVoteShare]
  linarith

/-- Index set $\mathcal{B} = \mathcal{A}^c$ of majority-B districts. -/
def majorityB (plan : DistrictingPlan n) : Finset (Fin n) :=
  plan.majorityAᶜ

theorem majorityB_def (plan : DistrictingPlan n) :
    plan.majorityB = plan.majorityAᶜ := by
  simp [majorityB]

@[simp]
theorem mem_majorityB_iff (plan : DistrictingPlan n) (i : Fin n) :
    i ∈ plan.majorityB ↔ i ∉ plan.majorityA := by
  simp [majorityB]

theorem partyBVoteShare_gt_half_of_mem_majorityB (plan : DistrictingPlan n) {i : Fin n}
    (hi : i ∈ plan.majorityB) : (1 / 2 : ℝ) < plan.partyBVoteShare i := by
  rw [mem_majorityB_iff] at hi
  have h := plan.majorityB_spec i hi
  simp only [partyBVoteShare]
  linarith

/-- Number of legislative seats $m = |\mathcal{A}|$ won by party A. -/
def seatsA (plan : DistrictingPlan n) : ℕ :=
  plan.majorityA.card

theorem seatsA_def (plan : DistrictingPlan n) :
    plan.seatsA = plan.majorityA.card := by
  simp [seatsA]

/-- Number of legislative seats $n - m = |\mathcal{B}|$ won by party B. -/
def seatsB (plan : DistrictingPlan n) : ℕ :=
  plan.majorityB.card

theorem seatsB_def (plan : DistrictingPlan n) :
    plan.seatsB = plan.majorityB.card := by
  simp [seatsB]

@[simp]
theorem seatsA_add_seatsB (plan : DistrictingPlan n) :
    plan.seatsA + plan.seatsB = n := by
  simp [seatsA, seatsB, majorityB]

theorem seatsA_le (plan : DistrictingPlan n) : plan.seatsA ≤ n := by
  have h := plan.seatsA_add_seatsB
  omega

theorem seatsB_le (plan : DistrictingPlan n) : plan.seatsB ≤ n := by
  have h := plan.seatsA_add_seatsB
  omega

theorem seatsB_eq_sub (plan : DistrictingPlan n) :
    plan.seatsB = n - plan.seatsA := by
  have h := plan.seatsA_add_seatsB
  omega

theorem cast_seatsB_eq_sub (plan : DistrictingPlan n) :
    (plan.seatsB : ℝ) = (n : ℝ) - (plan.seatsA : ℝ) := by
  have h : plan.seatsA + plan.seatsB = n := plan.seatsA_add_seatsB
  have h' : (plan.seatsA : ℝ) + (plan.seatsB : ℝ) = (n : ℝ) := by exact_mod_cast h
  linarith

/-- Total voting population $P = \sum_{i=1}^n p_i$ across all districts. -/
def totalPopulation (plan : DistrictingPlan n) : ℝ :=
  ∑ i, plan.population i

theorem totalPopulation_def (plan : DistrictingPlan n) :
    plan.totalPopulation = ∑ i, plan.population i := by
  simp [totalPopulation]

theorem totalPopulation_pos' (plan : DistrictingPlan n) :
    0 < plan.totalPopulation :=
  plan.totalPopulation_pos

theorem totalPopulation_ne_zero (plan : DistrictingPlan n) :
    plan.totalPopulation ≠ 0 :=
  ne_of_gt plan.totalPopulation_pos

/-- Total population $p_A = \sum_{i \in \mathcal{A}} p_i$ of majority-A districts. -/
def popA (plan : DistrictingPlan n) : ℝ :=
  ∑ i ∈ plan.majorityA, plan.population i

theorem popA_def (plan : DistrictingPlan n) :
    plan.popA = ∑ i ∈ plan.majorityA, plan.population i := by
  simp [popA]

/-- Total population $p_B = \sum_{i \in \mathcal{B}} p_i$ of majority-B districts. -/
def popB (plan : DistrictingPlan n) : ℝ :=
  ∑ i ∈ plan.majorityB, plan.population i

theorem popB_def (plan : DistrictingPlan n) :
    plan.popB = ∑ i ∈ plan.majorityB, plan.population i := by
  simp [popB]

theorem popA_nonneg (plan : DistrictingPlan n) : 0 ≤ plan.popA :=
  Finset.sum_nonneg fun i _ ↦ plan.population_nonneg i

theorem popB_nonneg (plan : DistrictingPlan n) : 0 ≤ plan.popB :=
  Finset.sum_nonneg fun i _ ↦ plan.population_nonneg i

@[simp]
theorem popA_add_popB (plan : DistrictingPlan n) :
    plan.popA + plan.popB = plan.totalPopulation := by
  simpa [popA, popB, majorityB, totalPopulation] using
    Finset.sum_add_sum_compl plan.majorityA plan.population

theorem popB_le_totalPopulation (plan : DistrictingPlan n) :
    plan.popB ≤ plan.totalPopulation := by
  linarith [plan.popA_nonneg, plan.popA_add_popB]

/-- Electorate-wide vote share $\alpha = \frac{1}{P}\sum_{i=1}^n \alpha_i p_i$ of party A. -/
def overallShareA (plan : DistrictingPlan n) : ℝ :=
  (∑ i, plan.voteShare i * plan.population i) / plan.totalPopulation

theorem overallShareA_def (plan : DistrictingPlan n) :
    plan.overallShareA =
      (∑ i, plan.voteShare i * plan.population i) / plan.totalPopulation := by
  simp [overallShareA]

/-- Electorate-wide vote share $\beta = \frac{1}{P}\sum_{i=1}^n \beta_i p_i$ of party B. -/
def overallShareB (plan : DistrictingPlan n) : ℝ :=
  (∑ i, plan.partyBVoteShare i * plan.population i) / plan.totalPopulation

theorem overallShareB_def (plan : DistrictingPlan n) :
    plan.overallShareB =
      (∑ i, plan.partyBVoteShare i * plan.population i) / plan.totalPopulation := by
  simp [overallShareB]

@[simp]
theorem overallShareA_add_overallShareB (plan : DistrictingPlan n) :
    plan.overallShareA + plan.overallShareB = 1 := by
  have hP : plan.totalPopulation ≠ 0 := plan.totalPopulation_ne_zero
  rw [overallShareA, overallShareB, ← add_div, ← Finset.sum_add_distrib]
  have hsum : ∑ i, (plan.voteShare i * plan.population i +
      plan.partyBVoteShare i * plan.population i) = plan.totalPopulation := by
    simp only [← add_mul, voteShare_add_partyBVoteShare, one_mul, totalPopulation]
  rw [hsum, div_self hP]

theorem overallShareA_nonneg (plan : DistrictingPlan n) : 0 ≤ plan.overallShareA := by
  apply div_nonneg _ (le_of_lt plan.totalPopulation_pos)
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (plan.voteShare_nonneg i) (plan.population_nonneg i)

theorem overallShareB_nonneg (plan : DistrictingPlan n) : 0 ≤ plan.overallShareB := by
  apply div_nonneg _ (le_of_lt plan.totalPopulation_pos)
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (plan.partyBVoteShare_nonneg i) (plan.population_nonneg i)

theorem overallShareA_le_one (plan : DistrictingPlan n) : plan.overallShareA ≤ 1 := by
  linarith [plan.overallShareB_nonneg, plan.overallShareA_add_overallShareB]

theorem overallShareB_le_one (plan : DistrictingPlan n) : plan.overallShareB ≤ 1 := by
  linarith [plan.overallShareA_nonneg, plan.overallShareA_add_overallShareB]

/-- Average party-A vote share $\bar{\alpha} = \frac{1}{m}\sum_{i \in \mathcal{A}} \alpha_i$
across majority-A districts. -/
def avgShareA (plan : DistrictingPlan n) : ℝ :=
  (∑ i ∈ plan.majorityA, plan.voteShare i) / (plan.seatsA : ℝ)

theorem avgShareA_def (plan : DistrictingPlan n) :
    plan.avgShareA = (∑ i ∈ plan.majorityA, plan.voteShare i) / (plan.seatsA : ℝ) := by
  simp [avgShareA]

/-- Average party-B vote share $\bar{\beta} = \frac{1}{n-m}\sum_{i \in \mathcal{B}} \beta_i$
across majority-B districts. -/
def avgShareB (plan : DistrictingPlan n) : ℝ :=
  (∑ i ∈ plan.majorityB, plan.partyBVoteShare i) / (plan.seatsB : ℝ)

theorem avgShareB_def (plan : DistrictingPlan n) :
    plan.avgShareB = (∑ i ∈ plan.majorityB, plan.partyBVoteShare i) / (plan.seatsB : ℝ) := by
  simp [avgShareB]

theorem avgShareA_gt_half (plan : DistrictingPlan n) (hm : 0 < plan.seatsA) :
    (1 / 2 : ℝ) < plan.avgShareA := by
  have hm_pos : (0 : ℝ) < (plan.seatsA : ℝ) := Nat.cast_pos.mpr hm
  have hne : plan.majorityA.Nonempty := Finset.card_pos.mp hm
  rw [avgShareA, lt_div_iff₀ hm_pos]
  have hsum : ∑ _i ∈ plan.majorityA, (1 / 2 : ℝ) < ∑ i ∈ plan.majorityA, plan.voteShare i :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ plan.majorityA_spec i hi
  simpa [seatsA, mul_comm] using hsum

theorem avgShareA_le_one (plan : DistrictingPlan n) (hm : 0 < plan.seatsA) :
    plan.avgShareA ≤ 1 := by
  have hm_pos : (0 : ℝ) < (plan.seatsA : ℝ) := Nat.cast_pos.mpr hm
  rw [avgShareA, div_le_one hm_pos]
  have hsum : ∑ i ∈ plan.majorityA, plan.voteShare i ≤ ∑ _i ∈ plan.majorityA, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ plan.voteShare_le_one i
  simpa [seatsA] using hsum

theorem avgShareB_gt_half (plan : DistrictingPlan n) (hmb : 0 < plan.seatsB) :
    (1 / 2 : ℝ) < plan.avgShareB := by
  have hmb_pos : (0 : ℝ) < (plan.seatsB : ℝ) := Nat.cast_pos.mpr hmb
  have hne : plan.majorityB.Nonempty := Finset.card_pos.mp hmb
  rw [avgShareB, lt_div_iff₀ hmb_pos]
  have hsum : ∑ _i ∈ plan.majorityB, (1 / 2 : ℝ) <
      ∑ i ∈ plan.majorityB, plan.partyBVoteShare i :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ plan.partyBVoteShare_gt_half_of_mem_majorityB hi
  simpa [seatsB, mul_comm] using hsum

theorem avgShareB_le_one (plan : DistrictingPlan n) (hmb : 0 < plan.seatsB) :
    plan.avgShareB ≤ 1 := by
  have hmb_pos : (0 : ℝ) < (plan.seatsB : ℝ) := Nat.cast_pos.mpr hmb
  rw [avgShareB, div_le_one hmb_pos]
  have hsum : ∑ i ∈ plan.majorityB, plan.partyBVoteShare i ≤ ∑ _i ∈ plan.majorityB, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ plan.partyBVoteShare_le_one i
  simpa [seatsB] using hsum

/-- Equal-population condition: all districts have the same voting population. -/
def IsEqualPopulation (plan : DistrictingPlan n) : Prop :=
  ∀ i j, plan.population i = plan.population j

theorem isEqualPopulation_iff (plan : DistrictingPlan n) :
    plan.IsEqualPopulation ↔ ∀ i j, plan.population i = plan.population j := by
  simp [IsEqualPopulation]

theorem population_eq_totalPopulation_div (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) (i : Fin n) :
    plan.population i = plan.totalPopulation / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    have hn0 : n = 0 := Nat.cast_eq_zero.mp h0
    subst hn0
    have hpos := plan.totalPopulation_pos
    simp at hpos
  rw [eq_div_iff hn, totalPopulation]
  have hsum : ∑ j : Fin n, plan.population j = ∑ _j : Fin n, plan.population i :=
    Finset.sum_congr rfl fun j _ ↦ heq j i
  rw [hsum]
  simp [mul_comm]

theorem popB_div_totalPopulation_of_isEqualPopulation (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) :
    plan.popB / plan.totalPopulation = 1 - (plan.seatsA : ℝ) / (n : ℝ) := by
  have hP : plan.totalPopulation ≠ 0 := plan.totalPopulation_ne_zero
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    have hn0 : n = 0 := Nat.cast_eq_zero.mp h0
    subst hn0
    have hpos := plan.totalPopulation_pos
    simp at hpos
  have hpopB : plan.popB = (plan.seatsB : ℝ) * (plan.totalPopulation / (n : ℝ)) := by
    rw [popB]
    have hsum : ∑ i ∈ plan.majorityB, plan.population i =
        ∑ _i ∈ plan.majorityB, (plan.totalPopulation / (n : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ plan.population_eq_totalPopulation_div heq i
    rw [hsum, Finset.sum_const, seatsB, nsmul_eq_mul]
  rw [hpopB, mul_div_assoc, div_div_cancel_left₀ hP, plan.cast_seatsB_eq_sub]
  field_simp

theorem overallShareA_of_isEqualPopulation (plan : DistrictingPlan n)
    (heq : plan.IsEqualPopulation) :
    plan.overallShareA = (∑ i, plan.voteShare i) / (n : ℝ) := by
  have hP : plan.totalPopulation ≠ 0 := plan.totalPopulation_ne_zero
  rw [overallShareA]
  have hsum : ∑ i, plan.voteShare i * plan.population i =
      (∑ i, plan.voteShare i) * (plan.totalPopulation / (n : ℝ)) := by
    have h1 : ∑ i, plan.voteShare i * plan.population i =
        ∑ i, plan.voteShare i * (plan.totalPopulation / (n : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [plan.population_eq_totalPopulation_div heq i]
    rw [h1, ← Finset.sum_mul]
  rw [hsum, mul_div_assoc, div_div_cancel_left₀ hP, div_eq_mul_inv]

/-- District-level competitiveness margin condition: every majority-A district has margin
$\alpha_i - \beta_i = \delta$ and every majority-B district has margin
$\beta_i - \alpha_i = \delta$. -/
def HasUniformMargin (plan : DistrictingPlan n) (δ : ℝ) : Prop :=
  (∀ i ∈ plan.majorityA, plan.voteShare i - plan.partyBVoteShare i = δ) ∧
    (∀ i ∈ plan.majorityB, plan.partyBVoteShare i - plan.voteShare i = δ)

theorem hasUniformMargin_def (plan : DistrictingPlan n) (δ : ℝ) :
    plan.HasUniformMargin δ ↔
      (∀ i ∈ plan.majorityA, plan.voteShare i - plan.partyBVoteShare i = δ) ∧
        (∀ i ∈ plan.majorityB, plan.partyBVoteShare i - plan.voteShare i = δ) := by
  simp [HasUniformMargin]

theorem voteShare_of_hasUniformMargin_A (plan : DistrictingPlan n) {δ : ℝ}
    (hδ : plan.HasUniformMargin δ) {i : Fin n} (hi : i ∈ plan.majorityA) :
    plan.voteShare i = (1 + δ) / 2 := by
  have h := hδ.1 i hi
  simp only [partyBVoteShare] at h
  linarith

theorem voteShare_of_hasUniformMargin_B (plan : DistrictingPlan n) {δ : ℝ}
    (hδ : plan.HasUniformMargin δ) {i : Fin n} (hi : i ∈ plan.majorityB) :
    plan.voteShare i = (1 - δ) / 2 := by
  have h := hδ.2 i hi
  simp only [partyBVoteShare] at h
  linarith

theorem partyBVoteShare_of_hasUniformMargin_B (plan : DistrictingPlan n) {δ : ℝ}
    (hδ : plan.HasUniformMargin δ) {i : Fin n} (hi : i ∈ plan.majorityB) :
    plan.partyBVoteShare i = (1 + δ) / 2 := by
  rw [partyBVoteShare, plan.voteShare_of_hasUniformMargin_B hδ hi]
  ring

/-- Total wasted votes $W_A = \sum_{i \in \mathcal{A}} (\alpha_i - 1/2) p_i +
\sum_{i \in \mathcal{B}} \alpha_i p_i$ cast for party A. -/
def wastedVotesA (plan : DistrictingPlan n) : ℝ :=
  (∑ i ∈ plan.majorityA, (plan.voteShare i - 1 / 2) * plan.population i) +
    ∑ i ∈ plan.majorityB, plan.voteShare i * plan.population i

theorem wastedVotesA_def (plan : DistrictingPlan n) :
    plan.wastedVotesA =
      (∑ i ∈ plan.majorityA, (plan.voteShare i - 1 / 2) * plan.population i) +
        ∑ i ∈ plan.majorityB, plan.voteShare i * plan.population i := by
  simp [wastedVotesA]

/-- Total wasted votes $W_B = \sum_{i \in \mathcal{B}} (\beta_i - 1/2) p_i +
\sum_{i \in \mathcal{A}} \beta_i p_i$ cast for party B. -/
def wastedVotesB (plan : DistrictingPlan n) : ℝ :=
  (∑ i ∈ plan.majorityB, (plan.partyBVoteShare i - 1 / 2) * plan.population i) +
    ∑ i ∈ plan.majorityA, plan.partyBVoteShare i * plan.population i

theorem wastedVotesB_def (plan : DistrictingPlan n) :
    plan.wastedVotesB =
      (∑ i ∈ plan.majorityB, (plan.partyBVoteShare i - 1 / 2) * plan.population i) +
        ∑ i ∈ plan.majorityA, plan.partyBVoteShare i * plan.population i := by
  simp [wastedVotesB]

/-- Efficiency gap $\Delta_{\mathrm{eff}} = |W_A - W_B| / P$ measuring the normalized difference
between wasted votes of party A and party B. -/
def efficiencyGap (plan : DistrictingPlan n) : ℝ :=
  |plan.wastedVotesA - plan.wastedVotesB| / plan.totalPopulation

theorem efficiencyGap_def (plan : DistrictingPlan n) :
    plan.efficiencyGap = |plan.wastedVotesA - plan.wastedVotesB| / plan.totalPopulation := by
  simp [efficiencyGap]

theorem efficiencyGap_nonneg (plan : DistrictingPlan n) :
    0 ≤ plan.efficiencyGap :=
  div_nonneg (abs_nonneg _) (le_of_lt plan.totalPopulation_pos)

/-- Construct an equal-population homogeneous districting plan in which every district mirrors
the electorate-wide majority-A vote share $\alpha \in (1/2, 1]$, giving all `n` seats to party A. -/
def homogeneous (n : ℕ) (hn : 0 < n) (α : ℝ) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1) :
    DistrictingPlan n where
  voteShare := fun _ ↦ α
  population := fun _ ↦ 1
  majorityA := Finset.univ
  voteShare_nonneg := fun _ ↦ by linarith
  voteShare_le_one := fun _ ↦ hα_le
  population_nonneg := fun _ ↦ zero_le_one
  totalPopulation_pos := by
    simp [Nat.cast_pos.mpr hn]
  majorityA_spec := fun _ _ ↦ hα_gt
  majorityB_spec := fun i hi ↦ False.elim (hi (Finset.mem_univ i))

@[simp]
theorem homogeneous_seatsA (n : ℕ) (hn : 0 < n) (α : ℝ) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1) :
    (homogeneous n hn α hα_gt hα_le).seatsA = n := by
  simp [homogeneous, seatsA]

@[simp]
theorem homogeneous_overallShareA (n : ℕ) (hn : 0 < n) (α : ℝ) (hα_gt : 1 / 2 < α)
    (hα_le : α ≤ 1) :
    (homogeneous n hn α hα_gt hα_le).overallShareA = α := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [homogeneous, overallShareA, totalPopulation, mul_div_cancel_left₀ α hn_ne]

theorem homogeneous_isEqualPopulation (n : ℕ) (hn : 0 < n) (α : ℝ) (hα_gt : 1 / 2 < α)
    (hα_le : α ≤ 1) :
    (homogeneous n hn α hα_gt hα_le).IsEqualPopulation :=
  fun _ _ ↦ rfl

@[simp]
theorem homogeneous_popB (n : ℕ) (hn : 0 < n) (α : ℝ) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1) :
    (homogeneous n hn α hα_gt hα_le).popB = 0 := by
  simp [homogeneous, popB, majorityB]

end DistrictingPlan

/-- Proportionality ratio $\rho = (1 - m / n) / \beta$ comparing party B's legislative seat share
to its population vote share $\beta$. -/
def proportionalityRatio (n m : ℕ) (β : ℝ) : ℝ :=
  (1 - (m : ℝ) / (n : ℝ)) / β

theorem proportionalityRatio_def (n m : ℕ) (β : ℝ) :
    proportionalityRatio n m β = (1 - (m : ℝ) / (n : ℝ)) / β := by
  simp [proportionalityRatio]

/-- Electorate-wide voting margin $\Delta = \alpha - \beta$ of party A over party B. -/
def votingMargin (α β : ℝ) : ℝ :=
  α - β

theorem votingMargin_def (α β : ℝ) :
    votingMargin α β = α - β := by
  simp [votingMargin]

theorem votingMargin_eq_one_sub_two_mul {α β : ℝ} (hsum : α + β = 1) :
    votingMargin α β = 1 - 2 * β := by
  rw [votingMargin]
  linarith

/-- Cardinality of `{i : Fin n | i.val < m}` equals `m` whenever `m ≤ n`. -/
theorem card_filter_lt_fin (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le hm
    have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : ⟨k, hk⟩ ∉ (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
      simp
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, ih (Nat.le_of_succ_le hm)]

end Papers.arxiv_2108_06381

end

end
