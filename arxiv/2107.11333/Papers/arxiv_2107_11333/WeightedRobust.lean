module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Robust Adaptive Submodular
   Maximization", arXiv:2107.11333 (v4), https://arxiv.org/abs/2107.11333. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11333.RobustCardinality
public import Papers.arxiv_2107_11333.RobustPartitionMatroid

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Robust Adaptive Submodular Maximization

This module formalizes Section 5.3 of Shaojie Tang, "Robust Adaptive Submodular Maximization"
(`arXiv:2107.11333v4`), covering the $\beta$-robustness ratio under cardinality constraints
(Section 5.3.1) and partition matroid constraints (Section 5.3.2):

* **Weighted cardinality policies (`weightedAvgCardGreedyDet`, `weightedHybridCardDet`,
  `weightedHybridCardPolicy`)**: `π^{a+}` and `π^{h+}` with budget split
  `⌊q * k⌋₊ + ⌈(1 - q) * k⌉₊ = k` (`floor_mul_add_ceil_one_sub_mul`), recovery of `π^h` at
  `q = 1 / 2`, feasibility, `(eq:lastlast1)`, `(eq:lastlast12)`, and `(755-758)`
  (`weightedHybridCardPolicy_simultaneous_approx`,
  `weightedRobustnessRatio_weightedHybridCardPolicy_ge`).
* **Cardinality optimizers (`optCardWeight`, `optDiscreteCardSteps`, `optDiscreteCardWeight`)**:
  membership in `(0, 1)`, value `1 / 2` at `β = 1 / 2`, equalized branches, global optimality,
  `StrictAntiOn optCardWeight (Set.Ioo 0 1)`, and finite-`k` discrete maximizer antitonicity.
* **Weighted partition matroid policies (`weightedAvgPartMatroidGreedyDet`,
  `weightedWcPartMatroidGreedyDet`, `weightedHybridPartMatroidDet`,
  `weightedHybridPartMatroidPolicy`)**: `π^{ma+}`, `π^{mw+}`, `π^{m+}`, recovery of `π^m` at
  `q = 1 / 2`, feasibility, `weightedPartitionGamma`, and `(776-778)` (both `γ^+` and
  `(1 - ε) * q` forms).
* **Partition matroid optimizer (`optPartMatroidWeight`)**: membership in `(0, 1)`, value `1 / 2`
  at `β = 1 / 2`, equalized branches, global optimality on `(0, 1)` and `[0, 1]`, and
  `StrictAntiOn optPartMatroidWeight (Set.Ioo 0 1)`.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Function

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section FloorCeilHelpers

/-- For every `q ∈ [0, 1]` and `k : ℕ`, `⌊q * k⌋₊ + ⌈(1 - q) * k⌉₊ = k`. -/
theorem floor_mul_add_ceil_one_sub_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    ⌊q * (k : ℝ)⌋₊ + ⌈(1 - q) * (k : ℝ)⌉₊ = k := by
  have hxk_nn : 0 ≤ q * (k : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg k)
  have hxk_le : q * (k : ℝ) ≤ (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rcases eq_or_lt_of_le (Nat.floor_le_of_le (by exact_mod_cast hxk_le)) with hm_eq | hm_lt
  · have hm_le := Nat.floor_le hxk_nn; rw [hm_eq] at hm_le
    rw [hm_eq, show (1 - q) * (k : ℝ) = 0 by linarith [le_antisymm hxk_le hm_le],
      Nat.ceil_zero, add_zero]
  · set m := ⌊q * (k : ℝ)⌋₊
    have hm_le := Nat.floor_le hxk_nn; have hlt_succ := Nat.lt_floor_add_one (q * (k : ℝ))
    have hceil_eq : ⌈(1 - q) * (k : ℝ)⌉₊ = k - m := by
      rw [Nat.ceil_eq_iff (by omega : k - m ≠ 0)]
      exact ⟨by rw [Nat.cast_sub (by omega : 1 ≤ k - m), Nat.cast_sub hm_lt.le,
        Nat.cast_one]; linarith, by rw [Nat.cast_sub hm_lt.le]; linarith⟩
    rw [hceil_eq]; omega

private lemma floor_mul_le {q : ℝ} (hq1 : q ≤ 1) (k : ℕ) : ⌊q * (k : ℝ)⌋₊ ≤ k :=
  Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private lemma floor_half_mul (k : ℕ) : ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ = k / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have h2 : (k : ℝ) < ((2 * (k / 2) + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k < 2 * (k / 2) + 2)
  push_cast at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma ceil_one_sub_half_mul (k : ℕ) : ⌈(1 - 1 / 2 : ℝ) * (k : ℝ)⌉₊ = (k + 1) / 2 := by
  have hsum := floor_mul_add_ceil_one_sub_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) k
  rw [floor_half_mul] at hsum; omega

private lemma ofDet_concat_wr {E O : Type*} (d₁ d₂ : DetPolicy E O) :
    (AdaptivePolicy.ofDet d₁).concat (AdaptivePolicy.ofDet d₂) =
      AdaptivePolicy.ofDet (d₁.concat d₂) := by
  ext : 1; simp [AdaptivePolicy.law_concat, AdaptivePolicy.law_ofDet, PMF.pure_map]

private lemma min_branch_crossing {β₁ β₂ L₁ L₂ R₁ R₂ : ℝ}
    (hβ1 : 0 < β₁) (hβ12 : β₁ < β₂) (hβ2 : β₂ < 1)
    (hL1 : 0 < L₁) (hL : L₁ < L₂) (hR2 : 0 < R₂) (hR : R₂ < R₁)
    (hmax2 : min (β₂ * L₁) ((1 - β₂) * R₁) ≤ min (β₂ * L₂) ((1 - β₂) * R₂)) :
    min (β₁ * L₁) ((1 - β₁) * R₁) < min (β₁ * L₂) ((1 - β₁) * R₂) := by
  have hmin1_lt : min (β₂ * L₁) ((1 - β₂) * R₁) < (1 - β₂) * R₁ :=
    hmax2.trans_lt ((min_le_right _ _).trans_lt (mul_lt_mul_of_pos_left hR (sub_pos.mpr hβ2)))
  have hL1_le_R2 : β₂ * L₁ ≤ (1 - β₂) * R₂ := by
    have heq : min (β₂ * L₁) ((1 - β₂) * R₁) = β₂ * L₁ := min_eq_left
      (le_of_not_gt fun hgt ↦ by rw [min_eq_right hgt.le] at hmin1_lt; exact lt_irrefl _ hmin1_lt)
    exact heq ▸ hmax2.trans (min_le_right _ _)
  exact (min_le_left _ _).trans_lt (lt_min (mul_lt_mul_of_pos_left hL hβ1)
    ((mul_lt_mul_of_pos_right hβ12 hL1).trans
      (hL1_le_R2.trans_lt (mul_lt_mul_of_pos_right (sub_lt_sub_left hβ12 1) hR2))))

end FloorCeilHelpers

section WeightedCardinality

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Section 5.3.1: Weighted cardinality policies and approximation guarantees -/

/-- Weighted average-case greedy policy `π^{a+}` running `⌈(1 - q) * k⌉₊` steps. -/
noncomputable def weightedAvgCardGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) (q : ℝ) : DetPolicy E O :=
  cardGreedyDet f p ⌈(1 - q) * (k : ℝ)⌉₊

/-- Definitional formula for `weightedAvgCardGreedyDet`. -/
theorem weightedAvgCardGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) (q : ℝ) :
    weightedAvgCardGreedyDet f p k q = cardGreedyDet f p ⌈(1 - q) * (k : ℝ)⌉₊ := by
  unfold weightedAvgCardGreedyDet; rfl

/-- At `q = 1 / 2`, `weightedAvgCardGreedyDet` recovers `avgCardGreedyDet`. -/
theorem weightedAvgCardGreedyDet_half (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    weightedAvgCardGreedyDet f p k (1 / 2) = avgCardGreedyDet f p k := by
  rw [weightedAvgCardGreedyDet_def, avgCardGreedyDet_def, ceil_one_sub_half_mul]

/-- Deterministic weighted hybrid cardinality policy `π^g_{\lfloor q * k \rfloor} @ π^{a+}`. -/
noncomputable def weightedHybridCardDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) (q : ℝ) : DetPolicy E O :=
  ((wcCardGreedyDet f p k).truncate ⌊q * (k : ℝ)⌋₊).concat (weightedAvgCardGreedyDet f p k q)

/-- Definitional formula for `weightedHybridCardDet`. -/
theorem weightedHybridCardDet_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) (q : ℝ) :
    weightedHybridCardDet f p k q =
      ((wcCardGreedyDet f p k).truncate ⌊q * (k : ℝ)⌋₊).concat
        (weightedAvgCardGreedyDet f p k q) := by
  unfold weightedHybridCardDet; rfl

/-- Adaptive weighted hybrid cardinality policy `π^{h+}`. -/
noncomputable def weightedHybridCardPolicy [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) (q : ℝ) : AdaptivePolicy E O :=
  .ofDet (weightedHybridCardDet f p k q)

/-- Definitional formula for `weightedHybridCardPolicy`. -/
theorem weightedHybridCardPolicy_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) (q : ℝ) :
    weightedHybridCardPolicy f p k q = .ofDet (weightedHybridCardDet f p k q) := by
  unfold weightedHybridCardPolicy; rfl

/-- At `q = 1 / 2`, `weightedHybridCardDet` recovers `hybridCardDet`. -/
theorem weightedHybridCardDet_half [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) :
    weightedHybridCardDet f p k (1 / 2) = hybridCardDet f p k := by
  rw [weightedHybridCardDet_def, hybridCardDet_def, floor_half_mul, weightedAvgCardGreedyDet_half]

/-- At `q = 1 / 2`, `weightedHybridCardPolicy` recovers `hybridCardPolicy`. -/
theorem weightedHybridCardPolicy_half [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) :
    weightedHybridCardPolicy f p k (1 / 2) = hybridCardPolicy f p k := by
  rw [weightedHybridCardPolicy_def, weightedHybridCardDet_half, hybridCardPolicy_def]

/-- For `q ∈ [0, 1]`, `weightedHybridCardDet f p k q` is feasible for
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasibleDetPolicy_weightedHybridCardDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsFeasibleDetPolicy {S : Finset E | S.card ≤ k} p (weightedHybridCardDet f p k q) := by
  rw [isFeasibleDetPolicy_iff]
  intro φ _
  rw [weightedHybridCardDet_def, DetPolicy.selectedSet_concat, weightedAvgCardGreedyDet_def]
  have h1 := DetPolicy.card_selectedSet_truncate_le (wcCardGreedyDet f p k) ⌊q * (k : ℝ)⌋₊ φ
  have h2 := card_selectedSet_cardGreedyDet_le f p ⌈(1 - q) * (k : ℝ)⌉₊ φ
  exact (Finset.card_union_le _ _).trans
    ((add_le_add h1 h2).trans (floor_mul_add_ceil_one_sub_mul hq0 hq1 k).le)

/-- For `q ∈ [0, 1]`, `weightedHybridCardPolicy f p k q` is feasible for
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_weightedHybridCardPolicy [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (weightedHybridCardPolicy f p k q).IsFeasiblePolicy {S : Finset E | S.card ≤ k} p := by
  rw [weightedHybridCardPolicy_def, isFeasiblePolicy_ofDet_iff]
  exact isFeasibleDetPolicy_weightedHybridCardDet f p k hq0 hq1

/-- Equation `(eq:lastlast1)` (exact step form): `weightedAvgCardGreedyDet f p k q` achieves at
least `1 - exp (- ⌈(1 - q) * k⌉₊ / k)` of `avgCaseOpt {S : Finset E | S.card ≤ k} f p`. -/
theorem one_sub_exp_mul_avgCaseOpt_le_weightedAvgCardGreedyDet {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ) (ham : IsAdaptiveMonotone f p)
    (has : IsAdaptiveSubmodular f p) (k : ℕ) (q : ℝ) :
    (1 - Real.exp (- (⌈(1 - q) * (k : ℝ)⌉₊ : ℝ) / (k : ℝ))) *
        avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (AdaptivePolicy.ofDet (weightedAvgCardGreedyDet f p k q)).expectedUtility f p := by
  obtain ⟨π_opt, hopt, heq⟩ :=
    exists_isOptimalPolicy_avgCaseOpt_eq (by simp : ∅ ∈ {S | S.card ≤ k}) f p
  rw [← heq, weightedAvgCardGreedyDet_def]
  exact mul_expectedUtility_le_cardGreedyDet_of_nonneg has ham hf0 ⌈(1 - q) * (k : ℝ)⌉₊ hopt.1

/-- Equation `(eq:lastlast1)` (`1 - q` relaxation): for `1 ≤ k`, `weightedAvgCardGreedyDet`
achieves at least `1 - exp (- (1 - q))` of `avgCaseOpt {S : Finset E | S.card ≤ k} f p`. -/
theorem one_sub_exp_one_sub_mul_avgCaseOpt_le_weightedAvgCardGreedyDet
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (ham : IsAdaptiveMonotone f p) (has : IsAdaptiveSubmodular f p) {k : ℕ} (hk : 1 ≤ k)
    (q : ℝ) :
    (1 - Real.exp (- (1 - q))) * avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (AdaptivePolicy.ofDet (weightedAvgCardGreedyDet f p k q)).expectedUtility f p := by
  have havg_nn : 0 ≤ avgCaseOpt {S : Finset E | S.card ≤ k} f p :=
    avgCaseOpt_nonneg (by simp) hf0 p
  have hdiv : 1 - q ≤ (⌈(1 - q) * (k : ℝ)⌉₊ : ℝ) / (k : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (Nat.le_ceil _)
  have hexp : Real.exp (- (⌈(1 - q) * (k : ℝ)⌉₊ : ℝ) / (k : ℝ)) ≤ Real.exp (- (1 - q)) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hexp 1) havg_nn).trans
    (one_sub_exp_mul_avgCaseOpt_le_weightedAvgCardGreedyDet hf0 ham has k q)

/-- Equation `(eq:lastlast12)`: for `q ≤ 1`, truncating `wcCardGreedyDet f p k` at `⌊q * k⌋₊`
achieves at least `1 - exp (- ⌊q * k⌋₊ / k)` of `worstCaseOpt {S : Finset E | S.card ≤ k} f p`.
-/
theorem one_sub_exp_floor_mul_worstCaseOpt_le_truncate_wcCardGreedyDet [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))) *
        worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      detWorstCaseUtility f p ((wcCardGreedyDet f p k).truncate ⌊q * (k : ℝ)⌋₊) := by
  rw [truncate_wcCardGreedyDet_of_le f p (floor_mul_le hq1 k)]
  exact one_sub_exp_mul_worstCaseOpt_le_wcCardGreedyDet hf0 hwm hws hmd k ⌊q * (k : ℝ)⌋₊

/-- Worst-case approximation guarantee for `weightedHybridCardPolicy f p k q`. -/
theorem worstCaseUtility_weightedHybridCardPolicy_ge [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))) *
        worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      worstCaseUtility f p (weightedHybridCardPolicy f p k q) := by
  have htrunc :=
    one_sub_exp_floor_mul_worstCaseOpt_le_truncate_wcCardGreedyDet hf0 hwm hws hmd k hq1
  refine htrunc.trans ?_
  rw [weightedHybridCardPolicy_def, worstCaseUtility_ofDet, weightedHybridCardDet_def]
  exact detWorstCaseUtility_le_concat_left hwm hmd _ _

/-- Average-case approximation guarantee for `weightedHybridCardPolicy f p k q` when `1 ≤ k`. -/
theorem expectedUtility_weightedHybridCardPolicy_ge [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (has : IsAdaptiveSubmodular f p) {k : ℕ} (hk : 1 ≤ k)
    (q : ℝ) :
    (1 - Real.exp (- (1 - q))) * avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (weightedHybridCardPolicy f p k q).expectedUtility f p := by
  have ham := hwm.isAdaptiveMonotone
  refine (one_sub_exp_one_sub_mul_avgCaseOpt_le_weightedAvgCardGreedyDet
    hf0 ham has hk q).trans ?_
  rw [weightedHybridCardPolicy_def, weightedHybridCardDet_def, ← ofDet_concat_wr]
  exact ham.expectedUtility_le_concat_right _ _

/-- Division-free simultaneous weighted guarantee (`eq:755-758`) for `weightedHybridCardPolicy`:
for `β ∈ [0, 1]`, `q ≤ 1`, and `1 ≤ k`, `weightedHybridCardPolicy f p k q` guarantees both the
worst-case and average-case branches of the `β`-robustness bound. -/
theorem weightedHybridCardPolicy_simultaneous_approx [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) {β q : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    min (β * (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))))
        ((1 - β) * (1 - Real.exp (- (1 - q)))) *
        worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      β * worstCaseUtility f p (weightedHybridCardPolicy f p k q) ∧
    min (β * (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))))
        ((1 - β) * (1 - Real.exp (- (1 - q)))) *
        avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (1 - β) * (weightedHybridCardPolicy f p k q).expectedUtility f p := by
  have hwc_nn := worstCaseOpt_nonneg (by simp : ∅ ∈ {S : Finset E | S.card ≤ k}) hf0 p
  have havg_nn := avgCaseOpt_nonneg (by simp : ∅ ∈ {S : Finset E | S.card ≤ k}) hf0 p
  have hwc := worstCaseUtility_weightedHybridCardPolicy_ge hf0 hwm hws hmd k hq1
  have havg := expectedUtility_weightedHybridCardPolicy_ge hf0 hwm has hk q
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hwc_nn).trans
      ((by ring : _ = _).trans_le (mul_le_mul_of_nonneg_left hwc hβ0))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) havg_nn).trans
      ((by ring : _ = _).trans_le (mul_le_mul_of_nonneg_left havg (sub_nonneg.mpr hβ1)))

/-- Weighted `β`-robustness ratio lower bound (`eq:755-758`) for `weightedHybridCardPolicy`
when both `worstCaseOpt` and `avgCaseOpt` are strictly positive. -/
theorem weightedRobustnessRatio_weightedHybridCardPolicy_ge [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) {β q : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hwcOpt : 0 < worstCaseOpt {S : Finset E | S.card ≤ k} f p)
    (havgOpt : 0 < avgCaseOpt {S : Finset E | S.card ≤ k} f p) :
    min (β * (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))))
        ((1 - β) * (1 - Real.exp (- (1 - q)))) ≤
      weightedRobustnessRatio β {S : Finset E | S.card ≤ k} f p
        (weightedHybridCardPolicy f p k q) := by
  obtain ⟨hwc, havg⟩ :=
    weightedHybridCardPolicy_simultaneous_approx hf0 hwm hws has hmd hβ0 hβ1 hq1 hk
  rw [weightedRobustnessRatio_def, le_min_iff]
  exact ⟨by rw [mul_div_assoc']; exact (le_div_iff₀ hwcOpt).mpr hwc,
    by rw [mul_div_assoc']; exact (le_div_iff₀ havgOpt).mpr havg⟩

end WeightedCardinality

section CardOptimizer

/-! ### Closed-form cardinality optimizer `optCardWeight` and finite-`k` antitonicity -/

/-- Closed-form asymptotic optimal weight `q*(β)` (`FINAL.tex:760`) for weighted cardinality
constraints. -/
noncomputable def optCardWeight (β : ℝ) : ℝ :=
  - Real.log
    ((2 * β - 1 + Real.sqrt ((2 * β - 1) ^ 2 + 4 * β * (1 - β) / Real.exp 1)) / (2 * β))

/-- Definitional formula for `optCardWeight`. -/
theorem optCardWeight_def (β : ℝ) :
    optCardWeight β =
      - Real.log
        ((2 * β - 1 + Real.sqrt ((2 * β - 1) ^ 2 + 4 * β * (1 - β) / Real.exp 1)) /
          (2 * β)) := by
  unfold optCardWeight; rfl

private noncomputable def optCardExpNeg (β : ℝ) : ℝ :=
  (2 * β - 1 + Real.sqrt ((2 * β - 1) ^ 2 + 4 * β * (1 - β) / Real.exp 1)) / (2 * β)

private lemma optCardExpNeg_bounds {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    (Real.exp 1)⁻¹ < optCardExpNeg β ∧ optCardExpNeg β < 1 := by
  set e1 : ℝ := Real.exp 1
  set d : ℝ := (2 * β - 1) ^ 2 + 4 * β * (1 - β) / e1
  have he1_gt_one : 1 < e1 := Real.one_lt_exp_iff.mpr one_pos
  have he1_pos : 0 < e1 := zero_lt_one.trans he1_gt_one
  have hsub_pos : 0 < 1 - 1 / e1 := sub_pos.mpr ((div_lt_one he1_pos).mpr he1_gt_one)
  have h1_sub_d : 1 - d = 4 * β * (1 - β) * (1 - 1 / e1) := by
    dsimp [d]; field_simp [he1_pos.ne']; ring
  have hd_lt_one : d < 1 := by
    have hpos : 0 < 4 * β * (1 - β) * (1 - 1 / e1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) h0) (sub_pos.mpr h1)) hsub_pos
    linarith
  have hsqrt_lt_one : Real.sqrt d < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hd_lt_one)
  have hd_diff : d - (1 - 2 * β * (1 - 1 / e1)) ^ 2 = 4 * β ^ 2 * (1 - 1 / e1) / e1 := by
    dsimp [d]; field_simp [he1_pos.ne']; ring
  have hd_gt_sq : (1 - 2 * β * (1 - 1 / e1)) ^ 2 < d := by
    have hpos : 0 < 4 * β ^ 2 * (1 - 1 / e1) / e1 := by positivity
    linarith
  have hsqrt_gt : 1 - 2 * β * (1 - 1 / e1) < Real.sqrt d :=
    (le_abs_self _).trans_lt
      ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hd_gt_sq)
  have h2β_pos : 0 < 2 * β := by linarith
  refine ⟨?_, (div_lt_one h2β_pos).mpr (by linarith)⟩
  change e1⁻¹ < (2 * β - 1 + Real.sqrt d) / (2 * β)
  rw [lt_div_iff₀ h2β_pos, inv_mul_eq_div]
  have hmul : 2 * β / e1 = 2 * β - 2 * β * (1 - 1 / e1) := by ring
  linarith

private lemma optCardExpNeg_quad {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    β * (1 - optCardExpNeg β) = (1 - β) * (1 - 1 / (Real.exp 1 * optCardExpNeg β)) := by
  have ⟨hinv, _⟩ := optCardExpNeg_bounds h0 h1
  have hx_pos : 0 < optCardExpNeg β := (inv_pos.mpr (Real.exp_pos 1)).trans hinv
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set d : ℝ := (2 * β - 1) ^ 2 + 4 * β * (1 - β) / Real.exp 1
  have hsqrt_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
  have hx_def : 2 * β * optCardExpNeg β - (2 * β - 1) = Real.sqrt d := by
    dsimp [optCardExpNeg]; rw [mul_div_cancel₀ _ (by linarith : 2 * β ≠ 0)]; ring
  have hsq : (2 * β * optCardExpNeg β - (2 * β - 1)) ^ 2 = d := by rw [hx_def, hsqrt_sq]
  have h4 : 4 * β * (β * (optCardExpNeg β) ^ 2 - (2 * β - 1) * optCardExpNeg β -
      (1 - β) / Real.exp 1) = (2 * β * optCardExpNeg β - (2 * β - 1)) ^ 2 - d := by
    dsimp [d]; ring
  rw [hsq, sub_self] at h4
  have hquad : β * (optCardExpNeg β) ^ 2 - (2 * β - 1) * optCardExpNeg β -
      (1 - β) / Real.exp 1 = 0 := (mul_eq_zero.mp h4).resolve_left (by positivity)
  have hdiff : β * (1 - optCardExpNeg β) - (1 - β) * (1 - 1 / (Real.exp 1 * optCardExpNeg β)) =
      - (β * (optCardExpNeg β) ^ 2 - (2 * β - 1) * optCardExpNeg β -
        (1 - β) / Real.exp 1) / optCardExpNeg β := by
    field_simp [hx_pos.ne', he1_pos.ne']; ring
  rw [hquad, neg_zero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

/-- At `β = 1 / 2`, `optCardWeight (1 / 2) = 1 / 2`. -/
theorem optCardWeight_half : optCardWeight (1 / 2) = 1 / 2 := by
  rw [optCardWeight_def]
  have hexp : (2 * (1 / 2 : ℝ) - 1) ^ 2 + 4 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) / Real.exp 1 =
      (Real.exp (- (1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (- (1 / 2 : ℝ)) = -1 := by ring
    rw [h1, Real.exp_neg]; norm_num
  have hdiv : (2 * (1 / 2 : ℝ) - 1 + Real.sqrt ((2 * (1 / 2 : ℝ) - 1) ^ 2 +
      4 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) / Real.exp 1)) / (2 * (1 / 2 : ℝ)) =
      Real.exp (- (1 / 2 : ℝ)) := by
    rw [hexp, Real.sqrt_sq (Real.exp_pos _).le]; norm_num
  rw [hdiv, Real.log_exp]; ring

/-- For `β ∈ (0, 1)`, `optCardWeight β ∈ (0, 1)`. -/
theorem optCardWeight_mem_Ioo {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    optCardWeight β ∈ Set.Ioo 0 1 := by
  have ⟨hinv, hlt1⟩ := optCardExpNeg_bounds h0 h1
  have hx_pos : 0 < optCardExpNeg β := (inv_pos.mpr (Real.exp_pos 1)).trans hinv
  change - Real.log (optCardExpNeg β) ∈ Set.Ioo 0 1
  refine ⟨neg_pos.mpr (Real.log_neg hx_pos hlt1), ?_⟩
  rw [neg_lt, show -(1 : ℝ) = Real.log (Real.exp 1)⁻¹ by simp,
    Real.log_lt_log_iff (inv_pos.mpr (Real.exp_pos 1)) hx_pos]
  exact hinv

/-- For `β ∈ (0, 1)`, `optCardWeight β` equalizes the two branches of the asymptotic
`β`-robustness bound. -/
theorem optCardWeight_eq_branches {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    β * (1 - Real.exp (- optCardWeight β)) =
      (1 - β) * (1 - Real.exp (- (1 - optCardWeight β))) := by
  have ⟨hinv, _⟩ := optCardExpNeg_bounds h0 h1
  have hx_pos : 0 < optCardExpNeg β := (inv_pos.mpr (Real.exp_pos 1)).trans hinv
  have hexp1 : Real.exp (- optCardWeight β) = optCardExpNeg β := by
    change Real.exp (- (- Real.log (optCardExpNeg β))) = optCardExpNeg β
    rw [neg_neg, Real.exp_log hx_pos]
  have hexp2 : Real.exp (- (1 - optCardWeight β)) = 1 / (Real.exp 1 * optCardExpNeg β) := by
    rw [show - (1 - optCardWeight β) = -1 + optCardWeight β by ring, Real.exp_add,
      Real.exp_neg, show optCardWeight β = - (- optCardWeight β) by ring, Real.exp_neg, hexp1,
      one_div, mul_inv]
  rw [hexp1, hexp2]
  exact optCardExpNeg_quad h0 h1

/-- Global optimality of `optCardWeight β` on `[0, 1]` (in fact on `ℝ`) for the asymptotic
cardinality trade-off when `β ∈ (0, 1)`. -/
theorem cardAsympObj_le_optCardWeight {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (q : ℝ) :
    min (β * (1 - Real.exp (- q))) ((1 - β) * (1 - Real.exp (- (1 - q)))) ≤
      β * (1 - Real.exp (- optCardWeight β)) := by
  rcases le_total q (optCardWeight β) with hle | hge
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hle)) 1) h0.le)
  · refine (min_le_right _ _).trans ?_
    rw [optCardWeight_eq_branches h0 h1]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (sub_le_sub_left hge 1))) 1)
      (sub_nonneg.mpr h1.le)

/-- Uniqueness of the global maximizer `optCardWeight β` for `β ∈ (0, 1)`. -/
theorem cardAsympObj_eq_optCardWeight_iff {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (q : ℝ) :
    min (β * (1 - Real.exp (- q))) ((1 - β) * (1 - Real.exp (- (1 - q)))) =
        β * (1 - Real.exp (- optCardWeight β)) ↔
      q = optCardWeight β := by
  constructor
  · intro heq
    rcases lt_trichotomy q (optCardWeight β) with hlt | rfl | hgt
    · have hlt_val := mul_lt_mul_of_pos_left
        (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) 1) h0
      linarith [min_le_left (β * (1 - Real.exp (- q))) ((1 - β) * (1 - Real.exp (- (1 - q))))]
    · rfl
    · have hlt_val := mul_lt_mul_of_pos_left
        (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (sub_lt_sub_left hgt 1))) 1)
        (sub_pos.mpr h1)
      rw [← optCardWeight_eq_branches h0 h1] at hlt_val
      linarith [min_le_right (β * (1 - Real.exp (- q))) ((1 - β) * (1 - Real.exp (- (1 - q))))]
  · rintro rfl; rw [optCardWeight_eq_branches h0 h1, min_self]

/-- Comparative statics (`FINAL.tex:760`): `optCardWeight` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_optCardWeight : StrictAntiOn optCardWeight (Set.Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  by_contra hnot
  have hle : optCardWeight β₁ ≤ optCardWeight β₂ := le_of_not_gt hnot
  have hq1 := optCardWeight_mem_Ioo hβ₁.1 hβ₁.2
  have hq2 := optCardWeight_mem_Ioo hβ₂.1 hβ₂.2
  have ha_pos : 0 < 1 - Real.exp (- optCardWeight β₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq1.1))
  have ha_mono : 1 - Real.exp (- optCardWeight β₁) ≤ 1 - Real.exp (- optCardWeight β₂) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hle)) 1
  have hleft : β₁ * (1 - Real.exp (- optCardWeight β₁)) <
      β₂ * (1 - Real.exp (- optCardWeight β₂)) :=
    (mul_lt_mul_of_pos_right h12 ha_pos).trans_le (mul_le_mul_of_nonneg_left ha_mono hβ₂.1.le)
  have hb_pos : 0 < 1 - Real.exp (- (1 - optCardWeight β₂)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr hq2.2)))
  have hb_mono : 1 - Real.exp (- (1 - optCardWeight β₂)) ≤
      1 - Real.exp (- (1 - optCardWeight β₁)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (sub_le_sub_left hle 1))) 1
  have hright : (1 - β₂) * (1 - Real.exp (- (1 - optCardWeight β₂))) <
      (1 - β₁) * (1 - Real.exp (- (1 - optCardWeight β₁))) :=
    (mul_lt_mul_of_pos_right (sub_lt_sub_left h12 1) hb_pos).trans_le
      (mul_le_mul_of_nonneg_left hb_mono (sub_nonneg.mpr hβ₁.2.le))
  linarith [optCardWeight_eq_branches hβ₁.1 hβ₁.2, optCardWeight_eq_branches hβ₂.1 hβ₂.2]

/-- Finite-`k` lower-bound objective maximized over `q ∈ [0, 1]` in Section 5.3.1. -/
noncomputable def weightedCardLowerBound (β : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  min (β * (1 - Real.exp (- (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))))
    ((1 - β) * (1 - Real.exp (- (1 - q))))

/-- Finite grid objective evaluated at step count `m` (`q = m / k`). -/
noncomputable def weightedCardGridBound (β : ℝ) (k m : ℕ) : ℝ :=
  min (β * (1 - Real.exp (- (m : ℝ) / (k : ℝ))))
    ((1 - β) * (1 - Real.exp (- (1 - (m : ℝ) / (k : ℝ)))))

private lemma weightedCardLowerBound_eq_grid (β : ℝ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} :
    weightedCardLowerBound β k ((m : ℝ) / (k : ℝ)) = weightedCardGridBound β k m := by
  dsimp [weightedCardLowerBound, weightedCardGridBound]
  rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hk).ne', Nat.floor_natCast]

/-- On `[0, 1]`, `weightedCardLowerBound β k q` is bounded above by its value at the floor grid
point `⌊q * k⌋₊ / k`. -/
theorem weightedCardLowerBound_le_grid {β : ℝ} (hβ1 : β ≤ 1) {k : ℕ} (hk : 1 ≤ k) {q : ℝ}
    (hq0 : 0 ≤ q) :
    weightedCardLowerBound β k q ≤ weightedCardGridBound β k ⌊q * (k : ℝ)⌋₊ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle_q : (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ) ≤ q :=
    (div_le_iff₀ hk_pos).mpr (Nat.floor_le (mul_nonneg hq0 hk_pos.le))
  have hexp : Real.exp (- (1 - (⌊q * (k : ℝ)⌋₊ : ℝ) / (k : ℝ))) ≤ Real.exp (- (1 - q)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) (sub_nonneg.mpr hβ1))

private noncomputable def cardArgmaxFinset (k : ℕ) (β : ℝ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun m ↦
    weightedCardGridBound β k m =
      (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (weightedCardGridBound β k)

private lemma cardArgmaxFinset_nonempty (k : ℕ) (β : ℝ) :
    (cardArgmaxFinset k β).Nonempty := by
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (weightedCardGridBound β k)
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsup.symm⟩⟩

/-- Canonical finite-`k` discrete maximizer step count in `{0, …, k}` (smallest on ties). -/
noncomputable def optDiscreteCardSteps (k : ℕ) (β : ℝ) : ℕ :=
  (cardArgmaxFinset k β).min' (cardArgmaxFinset_nonempty k β)

/-- Canonical finite-`k` discrete maximizer weight `optDiscreteCardSteps k β / k ∈ [0, 1]`. -/
noncomputable def optDiscreteCardWeight (k : ℕ) (β : ℝ) : ℝ :=
  (optDiscreteCardSteps k β : ℝ) / (k : ℝ)

/-- `optDiscreteCardSteps k β ≤ k` for all `k : ℕ` and `β : ℝ`. -/
theorem optDiscreteCardSteps_le (k : ℕ) (β : ℝ) : optDiscreteCardSteps k β ≤ k :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ (cardArgmaxFinset_nonempty k β))).1)

/-- `optDiscreteCardSteps k β` maximizes `weightedCardGridBound β k` over all `m ≤ k`. -/
theorem weightedCardGridBound_le_optDiscreteCardSteps (k : ℕ) (β : ℝ) {m : ℕ} (hm : m ≤ k) :
    weightedCardGridBound β k m ≤ weightedCardGridBound β k (optDiscreteCardSteps k β) := by
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (cardArgmaxFinset_nonempty k β))).2
  change weightedCardGridBound β k (optDiscreteCardSteps k β) = _ at hmem
  rw [hmem]
  exact Finset.le_sup' (weightedCardGridBound β k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

private lemma optDiscreteCardSteps_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    optDiscreteCardSteps 1 β = 0 := by
  have h0_val : weightedCardGridBound β 1 0 = 0 := by
    dsimp [weightedCardGridBound]; simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero,
      sub_self, mul_zero]
    exact min_eq_left (mul_nonneg (sub_nonneg.mpr h1) (by norm_num [Real.exp_le_one_iff]))
  have h1_val : weightedCardGridBound β 1 1 = 0 := by
    dsimp [weightedCardGridBound]; simp only [Nat.cast_one, div_one, sub_self, neg_zero,
      Real.exp_zero, mul_zero]
    exact min_eq_right (mul_nonneg h0 (by norm_num [Real.exp_le_one_iff]))
  have hsup : (Finset.range 2).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 1)⟩
      (weightedCardGridBound β 1) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_)
      (h0_val ▸ Finset.le_sup' (weightedCardGridBound β 1) (Finset.mem_range.mpr (by omega)))
    rw [Finset.mem_range] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm0 | rfl
    · rw [show m = 0 by omega]; exact h0_val.le
    · exact h1_val.le
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [hsup, h0_val]⟩)) (Nat.zero_le _)

/-- `optDiscreteCardWeight k β ∈ [0, 1]` for all `k : ℕ` and `β : ℝ`. -/
theorem optDiscreteCardWeight_mem_Icc (k : ℕ) (β : ℝ) :
    optDiscreteCardWeight k β ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [optDiscreteCardWeight]
  · rw [optDiscreteCardWeight, div_le_one (Nat.cast_pos.mpr hk)]
    exact_mod_cast optDiscreteCardSteps_le k β

/-- Global optimality of `optDiscreteCardWeight k β` over all `q ∈ [0, 1]` for `β ≤ 1` and
`1 ≤ k`. -/
theorem weightedCardLowerBound_le_optDiscreteCardWeight {β : ℝ} (hβ1 : β ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    weightedCardLowerBound β k q ≤ weightedCardLowerBound β k (optDiscreteCardWeight k β) := by
  refine (weightedCardLowerBound_le_grid hβ1 hk hq0).trans ?_
  refine (weightedCardGridBound_le_optDiscreteCardSteps k β (floor_mul_le hq1 k)).trans_eq ?_
  rw [optDiscreteCardWeight, weightedCardLowerBound_eq_grid β hk]

/-- Universal finite-`k` discrete maximizer antitonicity (`2 ≤ k`): if `0 < β₁ < β₂ < 1`, then
every maximizer `m₂` for `β₂` is at most every maximizer `m₁` for `β₁`. -/
theorem discreteCardMaximizer_antitone {k : ℕ} (hk : 2 ≤ k) {β₁ β₂ : ℝ} (hβ1 : 0 < β₁)
    (hβ12 : β₁ < β₂) (hβ2 : β₂ < 1) {m₁ m₂ : ℕ} (hm1_le : m₁ ≤ k) (hm2_le : m₂ ≤ k)
    (hm1 : ∀ m ≤ k, weightedCardGridBound β₁ k m ≤ weightedCardGridBound β₁ k m₁)
    (hm2 : ∀ m ≤ k, weightedCardGridBound β₂ k m ≤ weightedCardGridBound β₂ k m₂) :
    m₂ ≤ m₁ := by
  by_contra hnot
  have hlt : m₁ < m₂ := Nat.lt_of_not_ge hnot
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1k : (1 : ℝ) / (k : ℝ) < 1 :=
    (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))
  have hpos1 : 0 < weightedCardGridBound β₁ k 1 := lt_min
    (mul_pos hβ1
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))))
    (mul_pos (sub_pos.mpr (hβ12.trans hβ2)) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
  have hpos2 : 0 < weightedCardGridBound β₂ k 1 := lt_min
    (mul_pos (hβ1.trans hβ12)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))))
    (mul_pos (sub_pos.mpr hβ2) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
  have hm1_pos : 1 ≤ m₁ := by
    by_contra hm0
    have hm1_eq : m₁ = 0 := by omega
    have h0_val : weightedCardGridBound β₁ k 0 = 0 := by
      dsimp [weightedCardGridBound]; simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero,
        sub_self, mul_zero]
      exact min_eq_left (mul_nonneg (sub_nonneg.mpr (hβ12.le.trans hβ2.le))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))))
    have hle0 := hm1 1 (by omega)
    rw [hm1_eq, h0_val] at hle0
    linarith
  have hm2_lt : m₂ < k := by
    by_contra hge
    have hm2_eq : m₂ = k := by omega
    have h_k : weightedCardGridBound β₂ k k = 0 := by
      dsimp [weightedCardGridBound]
      rw [div_self hk_pos.ne', sub_self, neg_zero, Real.exp_zero, sub_self, mul_zero]
      exact min_eq_right (mul_nonneg (hβ1.le.trans hβ12.le)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))))
    have hle_k := hm2 1 (by omega)
    rw [hm2_eq, h_k] at hle_k
    linarith
  set A1 : ℝ := 1 - Real.exp (- (m₁ : ℝ) / (k : ℝ))
  set A2 : ℝ := 1 - Real.exp (- (m₂ : ℝ) / (k : ℝ))
  set B1 : ℝ := 1 - Real.exp (- (1 - (m₁ : ℝ) / (k : ℝ)))
  set B2 : ℝ := 1 - Real.exp (- (1 - (m₂ : ℝ) / (k : ℝ)))
  have hA1_pos : 0 < A1 := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by rw [neg_div, neg_lt_zero]; exact div_pos (by exact_mod_cast hm1_pos) hk_pos))
  have hA_lt : A1 < A2 := by
    refine sub_lt_sub_left (Real.exp_lt_exp.mpr ?_) 1
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hk_pos
  have hB2_pos : 0 < B2 := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by rw [neg_lt_zero, sub_pos, div_lt_one hk_pos]; exact_mod_cast hm2_lt))
  have hB_lt : B2 < B1 := sub_lt_sub_left (Real.exp_lt_exp.mpr (by
    have hdiv : (m₁ : ℝ) / (k : ℝ) < (m₂ : ℝ) / (k : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) hk_pos
    linarith)) 1
  have hlt_obj : weightedCardGridBound β₁ k m₁ < weightedCardGridBound β₁ k m₂ :=
    min_branch_crossing hβ1 hβ12 hβ2 hA1_pos hA_lt hB2_pos hB_lt (hm2 m₁ hm1_le)
  exact absurd hlt_obj (not_lt.mpr (hm1 m₂ hm2_le))

/-- Canonical discrete maximizer steps `optDiscreteCardSteps k β` are antitone on `(0, 1)`. -/
theorem antitoneOn_optDiscreteCardSteps (k : ℕ) :
    AntitoneOn (optDiscreteCardSteps k) (Set.Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      have ha := optDiscreteCardSteps_le 0 β₁
      have hb := optDiscreteCardSteps_le 0 β₂
      omega
    · rw [optDiscreteCardSteps_one hβ₁.1.le hβ₁.2.le, optDiscreteCardSteps_one hβ₂.1.le hβ₂.2.le]
    · exact discreteCardMaximizer_antitone hk2 hβ₁.1 hlt hβ₂.2
        (optDiscreteCardSteps_le k β₁) (optDiscreteCardSteps_le k β₂)
        (fun _ hm ↦ weightedCardGridBound_le_optDiscreteCardSteps k β₁ hm)
        (fun _ hm ↦ weightedCardGridBound_le_optDiscreteCardSteps k β₂ hm)

/-- Canonical discrete maximizer weights `optDiscreteCardWeight k β` are antitone on `(0, 1)`. -/
theorem antitoneOn_optDiscreteCardWeight (k : ℕ) :
    AntitoneOn (optDiscreteCardWeight k) (Set.Ioo 0 1) := fun _ h1 _ h2 h12 ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (antitoneOn_optDiscreteCardSteps k h1 h2 h12))
    (Nat.cast_nonneg k)

/-- For any `2 ≤ k`, `0 < β₁ < β₂ < 1`, and *arbitrary* global maximizers `q₁, q₂ ∈ [0, 1]` of
`weightedCardLowerBound`, the worst-case step count `⌊q * k⌋₊` does not increase and the
average-case step count `⌈(1 - q) * k⌉₊` does not decrease as `β` increases (`FINAL.tex:760`). -/
theorem weightedCardMaximizer_steps_antitone {k : ℕ} (hk : 2 ≤ k) {β₁ β₂ : ℝ} (hβ1 : 0 < β₁)
    (hβ12 : β₁ < β₂) (hβ2 : β₂ < 1) {q₁ q₂ : ℝ} (hq1 : q₁ ∈ Set.Icc 0 1)
    (hq2 : q₂ ∈ Set.Icc 0 1)
    (hmax1 : ∀ q ∈ Set.Icc 0 1, weightedCardLowerBound β₁ k q ≤ weightedCardLowerBound β₁ k q₁)
    (hmax2 : ∀ q ∈ Set.Icc 0 1, weightedCardLowerBound β₂ k q ≤ weightedCardLowerBound β₂ k q₂) :
    ⌊q₂ * (k : ℝ)⌋₊ ≤ ⌊q₁ * (k : ℝ)⌋₊ ∧ ⌈(1 - q₁) * (k : ℝ)⌉₊ ≤ ⌈(1 - q₂) * (k : ℝ)⌉₊ := by
  have hk1 : 1 ≤ k := by omega
  have hgrid : ∀ {β q₀ : ℝ}, β ≤ 1 → 0 ≤ q₀ →
      (∀ q ∈ Set.Icc 0 1, weightedCardLowerBound β k q ≤ weightedCardLowerBound β k q₀) →
      ∀ m ≤ k, weightedCardGridBound β k m ≤ weightedCardGridBound β k ⌊q₀ * (k : ℝ)⌋₊ :=
    fun hβ hq₀ hmax m hm ↦ by
      have hm_mem : ((m : ℝ) / (k : ℝ)) ∈ Set.Icc 0 1 := ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hm)⟩
      rw [← weightedCardLowerBound_eq_grid _ hk1]
      exact (hmax _ hm_mem).trans (weightedCardLowerBound_le_grid hβ hk1 hq₀)
  have hfloor := discreteCardMaximizer_antitone hk hβ1 hβ12 hβ2
    (floor_mul_le hq1.2 k) (floor_mul_le hq2.2 k)
    (hgrid (hβ12.le.trans hβ2.le) hq1.1 hmax1) (hgrid hβ2.le hq2.1 hmax2)
  have hsum1 := floor_mul_add_ceil_one_sub_mul hq1.1 hq1.2 k
  have hsum2 := floor_mul_add_ceil_one_sub_mul hq2.1 hq2.2 k
  exact ⟨hfloor, by omega⟩

end CardOptimizer

section WeightedPartitionMatroid

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Section 5.3.2: Weighted partition matroid policies and bounds -/

/-- Weighted average-case partition matroid greedy policy `π^{ma+}` running
`⌈(1 - q) * cap z⌉₊` steps in block `part z`. -/
noncomputable def weightedAvgPartMatroidGreedyDet (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    DetPolicy E O :=
  blockGreedyDet f p part (fun z ↦ ⌈(1 - q) * (cap z : ℝ)⌉₊)

/-- Definitional formula for `weightedAvgPartMatroidGreedyDet`. -/
theorem weightedAvgPartMatroidGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    weightedAvgPartMatroidGreedyDet f p part cap q =
      blockGreedyDet f p part (fun z ↦ ⌈(1 - q) * (cap z : ℝ)⌉₊) := by
  unfold weightedAvgPartMatroidGreedyDet; rfl

/-- Weighted worst-case partition matroid greedy policy `π^{mw+}` running `⌊q * cap z⌋₊`
steps in block `part z`. -/
noncomputable def weightedWcPartMatroidGreedyDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    DetPolicy E O :=
  wcBlockGreedyDet f p part (fun z ↦ ⌊q * (cap z : ℝ)⌋₊)

/-- Definitional formula for `weightedWcPartMatroidGreedyDet`. -/
theorem weightedWcPartMatroidGreedyDet_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    weightedWcPartMatroidGreedyDet f p part cap q =
      wcBlockGreedyDet f p part (fun z ↦ ⌊q * (cap z : ℝ)⌋₊) := by
  unfold weightedWcPartMatroidGreedyDet; rfl

/-- Deterministic weighted hybrid partition matroid policy `π^{mw+} @ π^{ma+}`. -/
noncomputable def weightedHybridPartMatroidDet [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    DetPolicy E O :=
  (weightedWcPartMatroidGreedyDet f p part cap q).concat
    (weightedAvgPartMatroidGreedyDet f p part cap q)

/-- Definitional formula for `weightedHybridPartMatroidDet`. -/
theorem weightedHybridPartMatroidDet_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    weightedHybridPartMatroidDet f p part cap q =
      (weightedWcPartMatroidGreedyDet f p part cap q).concat
        (weightedAvgPartMatroidGreedyDet f p part cap q) := by
  unfold weightedHybridPartMatroidDet; rfl

/-- Adaptive weighted hybrid partition matroid policy `π^{m+}`. -/
noncomputable def weightedHybridPartMatroidPolicy [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    AdaptivePolicy E O :=
  .ofDet (weightedHybridPartMatroidDet f p part cap q)

/-- Definitional formula for `weightedHybridPartMatroidPolicy`. -/
theorem weightedHybridPartMatroidPolicy_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) (q : ℝ) :
    weightedHybridPartMatroidPolicy f p part cap q =
      .ofDet (weightedHybridPartMatroidDet f p part cap q) := by
  unfold weightedHybridPartMatroidPolicy; rfl

/-- At `q = 1 / 2`, `weightedAvgPartMatroidGreedyDet` recovers `avgPartMatroidGreedyDet`. -/
theorem weightedAvgPartMatroidGreedyDet_half (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    weightedAvgPartMatroidGreedyDet f p part cap (1 / 2) =
      avgPartMatroidGreedyDet f p part cap := by
  rw [weightedAvgPartMatroidGreedyDet_def, avgPartMatroidGreedyDet_def]
  congr 1; funext z; exact ceil_one_sub_half_mul (cap z)

/-- At `q = 1 / 2`, `weightedWcPartMatroidGreedyDet` recovers `wcPartMatroidGreedyDet`. -/
theorem weightedWcPartMatroidGreedyDet_half [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    weightedWcPartMatroidGreedyDet f p part cap (1 / 2) =
      wcPartMatroidGreedyDet f p part cap := by
  rw [weightedWcPartMatroidGreedyDet_def, wcPartMatroidGreedyDet_def]
  congr 1; funext z; exact floor_half_mul (cap z)

/-- At `q = 1 / 2`, `weightedHybridPartMatroidDet` recovers `hybridPartMatroidDet`. -/
theorem weightedHybridPartMatroidDet_half [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    weightedHybridPartMatroidDet f p part cap (1 / 2) = hybridPartMatroidDet f p part cap := by
  rw [weightedHybridPartMatroidDet_def, hybridPartMatroidDet_def,
    weightedWcPartMatroidGreedyDet_half, weightedAvgPartMatroidGreedyDet_half]

/-- At `q = 1 / 2`, `weightedHybridPartMatroidPolicy` recovers `hybridPartMatroidPolicy`. -/
theorem weightedHybridPartMatroidPolicy_half [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (cap : Fin b → ℕ) :
    weightedHybridPartMatroidPolicy f p part cap (1 / 2) =
      hybridPartMatroidPolicy f p part cap := by
  rw [weightedHybridPartMatroidPolicy_def, weightedHybridPartMatroidDet_half,
    hybridPartMatroidPolicy_def]

/-- For `q ∈ [0, 1]` and pairwise-disjoint blocks `part`, `weightedHybridPartMatroidDet` is a
feasible deterministic policy for `partitionMatroidFamily part cap`. -/
theorem isFeasibleDetPolicy_weightedHybridPartMatroidDet [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    IsFeasibleDetPolicy (partitionMatroidFamily part cap) p
      (weightedHybridPartMatroidDet f p part cap q) := by
  refine isFeasibleDetPolicy_iff.mpr fun φ _ ↦ ?_
  rw [weightedHybridPartMatroidDet_def, DetPolicy.selectedSet_concat,
    mem_partitionMatroidFamily_iff, weightedWcPartMatroidGreedyDet_def,
    weightedAvgPartMatroidGreedyDet_def]
  refine ⟨Finset.union_subset (selectedSet_wcBlockGreedyDet_subset f p part _ φ)
    (selectedSet_blockGreedyDet_subset f p part _ φ), fun z ↦ ?_⟩
  rw [Finset.union_inter_distrib_right]
  have hwc := card_selectedSet_inter_wcBlockGreedyDet_le f p hdisj
    (fun w ↦ ⌊q * (cap w : ℝ)⌋₊) φ z
  have havg := card_selectedSet_inter_blockGreedyDet_le f p hdisj
    (fun w ↦ ⌈(1 - q) * (cap w : ℝ)⌉₊) φ z
  exact (Finset.card_union_le _ _).trans
    ((add_le_add hwc havg).trans (floor_mul_add_ceil_one_sub_mul hq0 hq1 (cap z)).le)

/-- For `q ∈ [0, 1]` and pairwise-disjoint blocks `part`, `weightedHybridPartMatroidPolicy` is
feasible for `partitionMatroidFamily part cap`. -/
theorem isFeasiblePolicy_weightedHybridPartMatroidPolicy [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (weightedHybridPartMatroidPolicy f p part cap q).IsFeasiblePolicy
      (partitionMatroidFamily part cap) p := by
  rw [weightedHybridPartMatroidPolicy_def, isFeasiblePolicy_ofDet_iff]
  exact isFeasibleDetPolicy_weightedHybridPartMatroidDet f p hdisj cap hq0 hq1

/-- Parameter `γ^+ = min_{z : Fin b} ⌊q * cap z⌋₊ / cap z` (`1 ≤ b`, `FINAL.tex:774`). -/
noncomputable def weightedPartitionGamma {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (q : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
    (fun z ↦ (⌊q * (cap z : ℝ)⌋₊ : ℝ) / (cap z : ℝ))

/-- Definitional formula for `weightedPartitionGamma`. -/
theorem weightedPartitionGamma_def {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (q : ℝ) :
    weightedPartitionGamma hb cap q =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
        (fun z ↦ (⌊q * (cap z : ℝ)⌋₊ : ℝ) / (cap z : ℝ)) := by
  unfold weightedPartitionGamma; rfl

/-- `weightedPartitionGamma hb cap q` is bounded above by every block ratio
`⌊q * cap z⌋₊ / cap z`. -/
theorem weightedPartitionGamma_le {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (q : ℝ) (z : Fin b) :
    weightedPartitionGamma hb cap q ≤ (⌊q * (cap z : ℝ)⌋₊ : ℝ) / (cap z : ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ z)

/-- At `q = 1 / 2`, `weightedPartitionGamma hb cap (1 / 2)` equals `partitionGamma hb cap`. -/
theorem weightedPartitionGamma_half {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    weightedPartitionGamma hb cap (1 / 2) = partitionGamma hb cap := by
  rw [weightedPartitionGamma_def, partitionGamma_def]
  refine Finset.inf'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩) rfl fun z _ ↦ ?_
  rw [floor_half_mul]

/-- `0 ≤ weightedPartitionGamma hb cap q` for all `cap` and `q`. -/
theorem weightedPartitionGamma_nonneg {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (q : ℝ) :
    0 ≤ weightedPartitionGamma hb cap q :=
  Finset.le_inf' _ _ fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `0 ≤ q`, `weightedPartitionGamma hb cap q ≤ q`. -/
theorem weightedPartitionGamma_le_of_nonneg {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) :
    weightedPartitionGamma hb cap q ≤ q := by
  let z₀ : Fin b := ⟨0, hb⟩
  refine (weightedPartitionGamma_le hb cap q z₀).trans ?_
  rcases Nat.eq_zero_or_pos (cap z₀) with h0 | hpos
  · simp [h0, hq0]
  · have hc_pos : (0 : ℝ) < cap z₀ := Nat.cast_pos.mpr hpos
    exact (div_le_iff₀ hc_pos).mpr (Nat.floor_le (mul_nonneg hq0 hc_pos.le))

/-- Unconditionally, `weightedPartitionGamma hb cap q * cap z ≤ ⌊q * cap z⌋₊` for all
`z : Fin b`. -/
theorem weightedPartitionGamma_mul_cap_le {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (q : ℝ)
    (z : Fin b) :
    weightedPartitionGamma hb cap q * (cap z : ℝ) ≤ (⌊q * (cap z : ℝ)⌋₊ : ℝ) := by
  rcases Nat.eq_zero_or_pos (cap z) with h0 | hpos
  · simp [h0]
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hpos)).mp (weightedPartitionGamma_le hb cap q z)

/-- Worst-case charging bound (`FINAL.tex:774`) for `weightedHybridPartMatroidPolicy`: when
`0 < weightedPartitionGamma hb cap q`,
`worstCaseOpt ≤ (1 + 1 / weightedPartitionGamma hb cap q) * worstCaseUtility`. -/
theorem worstCaseOpt_le_weightedHybridPartMatroidPolicy [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) {q : ℝ}
    (hγ : 0 < weightedPartitionGamma hb cap q) :
    worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      (1 + 1 / weightedPartitionGamma hb cap q) *
        worstCaseUtility f p (weightedHybridPartMatroidPolicy f p part cap q) := by
  have hwc := worstCaseOpt_le_one_add_inv_mul_wcBlockGreedyDet hf0 hwm hws hmd hdisj cap
    (fun z ↦ ⌊q * (cap z : ℝ)⌋₊) hγ (weightedPartitionGamma_mul_cap_le hb cap q)
  refine hwc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [weightedHybridPartMatroidPolicy_def, worstCaseUtility_ofDet,
    weightedHybridPartMatroidDet_def, weightedWcPartMatroidGreedyDet_def]
  exact detWorstCaseUtility_le_concat_left hwm hmd _ _

/-- Ratio-ready worst-case bound for `weightedHybridPartMatroidPolicy` holding for all `cap` and
`q` (including `γ^+ = 0`). -/
theorem gamma_div_add_one_mul_worstCaseOpt_le_weightedHybridPartMatroidPolicy [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b) {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) (q : ℝ) :
    (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)) *
        worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      worstCaseUtility f p (weightedHybridPartMatroidPolicy f p part cap q) := by
  have hγ_nn := weightedPartitionGamma_nonneg hb cap q
  rcases hγ_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div, zero_mul]; exact worstCaseUtility_nonneg hf0 p _
  · have hwc := worstCaseOpt_le_weightedHybridPartMatroidPolicy hf0 hwm hws hmd hb hdisj cap hpos
    set γ := weightedPartitionGamma hb cap q
    have hden : 0 < γ + 1 := by linarith
    have h1 : 1 + 1 / γ = (γ + 1) / γ := by rw [one_add_div hpos.ne']
    have hcancel : (γ / (γ + 1)) * (1 + 1 / γ) = 1 := by
      rw [h1, div_mul_div_cancel₀ hden.ne', div_self hpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hwc (div_nonneg hγ_nn hden.le)
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul

/-- Average-case charging bound (`FINAL.tex:774`) for `weightedHybridPartMatroidPolicy` when
`q < 1`: `avgCaseOpt ≤ (1 + 1 / (1 - q)) * expectedUtility`. -/
theorem avgCaseOpt_le_weightedHybridPartMatroidPolicy [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (ham : IsAdaptiveMonotone f p) (has : IsAdaptiveSubmodular f p) {b : ℕ}
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) {q : ℝ}
    (hq1 : q < 1) :
    avgCaseOpt (partitionMatroidFamily part cap) f p ≤
      (1 + 1 / (1 - q)) *
        (weightedHybridPartMatroidPolicy f p part cap q).expectedUtility f p := by
  obtain ⟨d_star, hd_star, havg_eq⟩ :=
    exists_isFeasibleDetPolicy_avgCaseOpt_eq (empty_mem_partitionMatroidFamily part cap) f p
  have hfeas : (AdaptivePolicy.ofDet d_star).IsFeasiblePolicy
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z}
      p := isFeasiblePolicy_ofDet_iff.mpr (isFeasibleDetPolicy_iff.mpr fun φ hφ ↦
    mem_partitionMatroidFamily_iff.mp ((isFeasibleDetPolicy_iff.mp hd_star) φ hφ))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hcap_le : ∀ z : Fin b,
      (cap z : ℝ) ≤ (1 / (1 - q)) * (⌈(1 - q) * (cap z : ℝ)⌉₊ : ℝ) := fun z ↦ by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1q_pos, mul_comm (cap z : ℝ)]
    exact Nat.le_ceil _
  have hblock := expectedUtility_le_one_add_mul_blockGreedyDet has ham
    (emptyExpected_nonneg p fun φ ↦ hf0 ∅ φ) hdisj cap (fun z ↦ ⌈(1 - q) * (cap z : ℝ)⌉₊)
    (α := 1 / (1 - q)) (div_nonneg zero_le_one h1q_pos.le) hcap_le hfeas
  refine (havg_eq ▸ hblock).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [weightedHybridPartMatroidPolicy_def, weightedHybridPartMatroidDet_def, ← ofDet_concat_wr,
    weightedAvgPartMatroidGreedyDet_def]
  exact ham.expectedUtility_le_concat_right _ _

/-- Ratio-ready average-case bound for `weightedHybridPartMatroidPolicy` holding for all
`q ≤ 1` (including `q = 1`). -/
theorem one_sub_div_two_sub_mul_avgCaseOpt_le_weightedHybridPartMatroidPolicy [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (ham : IsAdaptiveMonotone f p) (has : IsAdaptiveSubmodular f p) {b : ℕ}
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ) {q : ℝ}
    (hq1 : q ≤ 1) :
    ((1 - q) / (2 - q)) * avgCaseOpt (partitionMatroidFamily part cap) f p ≤
      (weightedHybridPartMatroidPolicy f p part cap q).expectedUtility f p := by
  rcases eq_or_lt_of_le hq1 with rfl | hlt
  · rw [sub_self, zero_div, zero_mul]; exact AdaptivePolicy.expectedUtility_nonneg hf0 p _
  · have havg := avgCaseOpt_le_weightedHybridPartMatroidPolicy hf0 ham has hdisj cap hlt
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hlt
    have h2q_pos : 0 < 2 - q := by linarith
    have hcancel : ((1 - q) / (2 - q)) * (1 + 1 / (1 - q)) = 1 := by
      field_simp [h1q_pos.ne', h2q_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left havg (div_nonneg h1q_pos.le h2q_pos.le)
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul

/-- Division-free simultaneous weighted guarantee for `weightedHybridPartMatroidPolicy` holding
for all `β ∈ [0, 1]` and `q ≤ 1`. -/
theorem weightedHybridPartMatroidPolicy_simultaneous_approx [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b)
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ)
    {β q : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q ≤ 1) :
    min (β * (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)))
        ((1 - β) * ((1 - q) / (2 - q))) *
        worstCaseOpt (partitionMatroidFamily part cap) f p ≤
      β * worstCaseUtility f p (weightedHybridPartMatroidPolicy f p part cap q) ∧
    min (β * (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)))
        ((1 - β) * ((1 - q) / (2 - q))) *
        avgCaseOpt (partitionMatroidFamily part cap) f p ≤
      (1 - β) * (weightedHybridPartMatroidPolicy f p part cap q).expectedUtility f p := by
  have h0 := empty_mem_partitionMatroidFamily part cap
  have hwc_nn := worstCaseOpt_nonneg h0 hf0 p
  have havg_nn := avgCaseOpt_nonneg h0 hf0 p
  have hwc := gamma_div_add_one_mul_worstCaseOpt_le_weightedHybridPartMatroidPolicy
    hf0 hwm hws hmd hb hdisj cap q
  have havg := one_sub_div_two_sub_mul_avgCaseOpt_le_weightedHybridPartMatroidPolicy
    hf0 hwm.isAdaptiveMonotone has hdisj cap hq1
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hwc_nn).trans
      ((by ring : _ = _).trans_le (mul_le_mul_of_nonneg_left hwc hβ0))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) havg_nn).trans
      ((by ring : _ = _).trans_le (mul_le_mul_of_nonneg_left havg (sub_nonneg.mpr hβ1)))

/-- Weighted `β`-robustness ratio lower bound (`eq:776-778`) for
`weightedHybridPartMatroidPolicy` in terms of `weightedPartitionGamma`. -/
theorem weightedRobustnessRatio_weightedHybridPartMatroidPolicy_ge [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b)
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ)
    {β q : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q ≤ 1)
    (hwcOpt : 0 < worstCaseOpt (partitionMatroidFamily part cap) f p)
    (havgOpt : 0 < avgCaseOpt (partitionMatroidFamily part cap) f p) :
    min (β * (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)))
        ((1 - β) * ((1 - q) / (2 - q))) ≤
      weightedRobustnessRatio β (partitionMatroidFamily part cap) f p
        (weightedHybridPartMatroidPolicy f p part cap q) := by
  obtain ⟨hwc, havg⟩ := weightedHybridPartMatroidPolicy_simultaneous_approx
    hf0 hwm hws has hmd hb hdisj cap hβ0 hβ1 hq1
  rw [weightedRobustnessRatio_def, le_min_iff]
  constructor
  · exact ((le_div_iff₀ hwcOpt).mpr hwc).trans_eq (mul_div_assoc _ _ _)
  · exact ((le_div_iff₀ havgOpt).mpr havg).trans_eq (mul_div_assoc _ _ _)

/-- Exact `(1 - ε) * q` specialization of `(eq:776-778)` (`FINAL.tex:777`) when
`weightedPartitionGamma hb cap q = (1 - ε) * q > 0` and `q < 1`. -/
theorem weightedRobustnessRatio_weightedHybridPartMatroidPolicy_ge_of_eps [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) {b : ℕ} (hb : 1 ≤ b)
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap : Fin b → ℕ)
    {β q ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q < 1)
    (hγ_eq : weightedPartitionGamma hb cap q = (1 - ε) * q)
    (hγ_pos : 0 < (1 - ε) * q)
    (hwcOpt : 0 < worstCaseOpt (partitionMatroidFamily part cap) f p)
    (havgOpt : 0 < avgCaseOpt (partitionMatroidFamily part cap) f p) :
    min (β / (1 + 1 / ((1 - ε) * q))) ((1 - β) / (1 + 1 / (1 - q))) ≤
      weightedRobustnessRatio β (partitionMatroidFamily part cap) f p
        (weightedHybridPartMatroidPolicy f p part cap q) := by
  have hratio := weightedRobustnessRatio_weightedHybridPartMatroidPolicy_ge
    hf0 hwm hws has hmd hb hdisj cap hβ0 hβ1 hq1.le hwcOpt havgOpt
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have heq1 : β / (1 + 1 / ((1 - ε) * q)) =
      β * (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)) := by
    rw [hγ_eq, one_add_div hγ_pos.ne', div_div_eq_mul_div, mul_div_assoc]
  have heq2 : (1 - β) / (1 + 1 / (1 - q)) = (1 - β) * ((1 - q) / (2 - q)) := by
    have h1 : 1 + 1 / (1 - q) = (2 - q) / (1 - q) := by rw [one_add_div h1q_pos.ne']; ring_nf
    rw [h1, div_div_eq_mul_div, mul_div_assoc]
  rwa [heq1, heq2]

end WeightedPartitionMatroid

section PartMatroidOptimizer

/-! ### Closed-form partition matroid optimizer `optPartMatroidWeight` and comparative statics -/

/-- Closed-form asymptotic optimal weight `q*_{pm}(β)` (`FINAL.tex:780`) for weighted partition
matroid constraints. -/
noncomputable def optPartMatroidWeight (β : ℝ) : ℝ :=
  (1 - β) / (β + Real.sqrt (3 * β ^ 2 - 3 * β + 1))

/-- Definitional formula for `optPartMatroidWeight`. -/
theorem optPartMatroidWeight_def (β : ℝ) :
    optPartMatroidWeight β = (1 - β) / (β + Real.sqrt (3 * β ^ 2 - 3 * β + 1)) := by
  unfold optPartMatroidWeight; rfl

/-- At `β = 1 / 2`, `optPartMatroidWeight (1 / 2) = 1 / 2`. -/
theorem optPartMatroidWeight_half : optPartMatroidWeight (1 / 2) = 1 / 2 := by
  rw [optPartMatroidWeight_def]
  have hdisc : 3 * (1 / 2 : ℝ) ^ 2 - 3 * (1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hdisc, Real.sqrt_sq (by norm_num)]; norm_num

/-- For `β ∈ (0, 1)`, `optPartMatroidWeight β ∈ (0, 1)`. -/
theorem optPartMatroidWeight_mem_Ioo {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    optPartMatroidWeight β ∈ Set.Ioo 0 1 := by
  set D : ℝ := 3 * β ^ 2 - 3 * β + 1
  have hdiff : D - (1 - 2 * β) ^ 2 = β * (1 - β) := by dsimp [D]; ring
  have hD_gt : (1 - 2 * β) ^ 2 < D := by nlinarith
  have hsqrt_gt : 1 - 2 * β < Real.sqrt D :=
    (le_abs_self _).trans_lt
      ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt)
  have hden_gt : 1 - β < β + Real.sqrt D := by linarith
  have h1β_pos : 0 < 1 - β := sub_pos.mpr h1
  exact ⟨div_pos h1β_pos (h1β_pos.trans hden_gt),
    (div_lt_one (h1β_pos.trans hden_gt)).mpr hden_gt⟩

/-- For `β ∈ (0, 1)`, `optPartMatroidWeight β` equalizes the continuous partition matroid
branches `β * q / (1 + q)` and `(1 - β) * (1 - q) / (2 - q)`. -/
theorem optPartMatroidWeight_eq_branches_cont {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    β * optPartMatroidWeight β / (1 + optPartMatroidWeight β) =
      (1 - β) * (1 - optPartMatroidWeight β) / (2 - optPartMatroidWeight β) := by
  have hmem := optPartMatroidWeight_mem_Ioo h0 h1
  set q := optPartMatroidWeight β
  set D : ℝ := 3 * β ^ 2 - 3 * β + 1
  have hD_nn : 0 ≤ D := by
    have hsq : D = 3 * (β - 1 / 2) ^ 2 + 1 / 4 := by dsimp [D]; ring
    rw [hsq]; positivity
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
  have h1β_pos : 0 < 1 - β := sub_pos.mpr h1
  have hq_eq : q = (1 - β) / (β + Real.sqrt D) := optPartMatroidWeight_def β
  have hu_quad : (1 - β) * (1 / q) ^ 2 - 2 * β * (1 / q) - (1 - 2 * β) = 0 := by
    rw [hq_eq, one_div_div]; field_simp [h1β_pos.ne']; nlinarith [hsqrt_sq]
  have hq_quad : (1 - 2 * β) * q ^ 2 + 2 * β * q - (1 - β) = 0 := by
    have hclear : q ^ 2 * ((1 - β) * (1 / q) ^ 2 - 2 * β * (1 / q) - (1 - 2 * β)) = 0 := by
      rw [hu_quad, mul_zero]
    have hident : q ^ 2 * ((1 - β) * (1 / q) ^ 2 - 2 * β * (1 / q) - (1 - 2 * β)) =
        -((1 - 2 * β) * q ^ 2 + 2 * β * q - (1 - β)) := by
      field_simp [hmem.1.ne']; ring
    linarith
  field_simp [(by linarith [hmem.1] : 0 < 1 + q).ne', (by linarith [hmem.2] : 0 < 2 - q).ne']
  linarith

/-- For `β ∈ (0, 1)`, `optPartMatroidWeight β` equalizes the `(777)` branches
`β / (1 + 1 / q)` and `(1 - β) / (1 + 1 / (1 - q))`. -/
theorem optPartMatroidWeight_eq_branches {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    β / (1 + 1 / optPartMatroidWeight β) =
      (1 - β) / (1 + 1 / (1 - optPartMatroidWeight β)) := by
  have hmem := optPartMatroidWeight_mem_Ioo h0 h1
  set q := optPartMatroidWeight β
  have hL : β / (1 + 1 / q) = β * q / (1 + q) := by
    rw [one_add_div hmem.1.ne', add_comm 1 q, div_div_eq_mul_div]
  have hR : (1 - β) / (1 + 1 / (1 - q)) = (1 - β) * (1 - q) / (2 - q) := by
    have h1 : 1 + 1 / (1 - q) = (2 - q) / (1 - q) := by
      rw [one_add_div (sub_pos.mpr hmem.2).ne']; ring_nf
    rw [h1, div_div_eq_mul_div]
  rw [hL, hR]
  exact optPartMatroidWeight_eq_branches_cont h0 h1

private lemma partMatroidLeft_strictMono :
    StrictMonoOn (fun q : ℝ ↦ q / (1 + q)) (Set.Ici 0) := by
  intro q₁ hq1 q₂ hq2 h12
  rw [div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp hq1]) (by linarith [Set.mem_Ici.mp hq2])]
  linarith

private lemma partMatroidRight_strictAnti :
    StrictAntiOn (fun q : ℝ ↦ (1 - q) / (2 - q)) (Set.Iic 1) := by
  intro q₁ hq1 q₂ hq2 h12
  rw [div_lt_div_iff₀ (by linarith [Set.mem_Iic.mp hq2]) (by linarith [Set.mem_Iic.mp hq1])]
  nlinarith

/-- Global optimality of `optPartMatroidWeight β` on `[0, 1]` for the continuous asymptotic
partition matroid objective when `β ∈ (0, 1)`. -/
theorem partMatroidAsympObj_le_optPartMatroidWeight_Icc {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    min (β * q / (1 + q)) ((1 - β) * (1 - q) / (2 - q)) ≤
      β * optPartMatroidWeight β / (1 + optPartMatroidWeight β) := by
  have hmem := optPartMatroidWeight_mem_Ioo h0 h1
  rcases le_total q (optPartMatroidWeight β) with hle | hge
  · refine (min_le_left _ _).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (mul_lt_mul_of_pos_left (partMatroidLeft_strictMono hq.1 hmem.1.le hlt) h0).le
  · refine (min_le_right _ _).trans ?_
    rw [optPartMatroidWeight_eq_branches_cont h0 h1, mul_div_assoc, mul_div_assoc]
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact (mul_lt_mul_of_pos_left
        (partMatroidRight_strictAnti hmem.2.le hq.2 hlt) (sub_pos.mpr h1)).le

/-- Uniqueness of the global maximizer `optPartMatroidWeight β` on `[0, 1]`. -/
theorem partMatroidAsympObj_eq_optPartMatroidWeight_iff_Icc {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    min (β * q / (1 + q)) ((1 - β) * (1 - q) / (2 - q)) =
        β * optPartMatroidWeight β / (1 + optPartMatroidWeight β) ↔
      q = optPartMatroidWeight β := by
  have hmem := optPartMatroidWeight_mem_Ioo h0 h1
  constructor
  · intro heq
    rcases lt_trichotomy q (optPartMatroidWeight β) with hlt | rfl | hgt
    · have hlt_val : β * q / (1 + q) <
          β * optPartMatroidWeight β / (1 + optPartMatroidWeight β) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_lt_mul_of_pos_left (partMatroidLeft_strictMono hq.1 hmem.1.le hlt) h0
      linarith [min_le_left (β * q / (1 + q)) ((1 - β) * (1 - q) / (2 - q))]
    · rfl
    · have hlt_val : (1 - β) * (1 - q) / (2 - q) <
          (1 - β) * (1 - optPartMatroidWeight β) / (2 - optPartMatroidWeight β) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_lt_mul_of_pos_left
          (partMatroidRight_strictAnti hmem.2.le hq.2 hgt) (sub_pos.mpr h1)
      rw [← optPartMatroidWeight_eq_branches_cont h0 h1] at hlt_val
      linarith [min_le_right (β * q / (1 + q)) ((1 - β) * (1 - q) / (2 - q))]
  · rintro rfl; rw [optPartMatroidWeight_eq_branches_cont h0 h1, min_self]

/-- Global optimality of `optPartMatroidWeight β` on `(0, 1)` in the exact `(777)` form
`min (β / (1 + 1 / q)) ((1 - β) / (1 + 1 / (1 - q)))`. -/
theorem partMatroidAsympObj_le_optPartMatroidWeight_Ioo {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    min (β / (1 + 1 / q)) ((1 - β) / (1 + 1 / (1 - q))) ≤
      β / (1 + 1 / optPartMatroidWeight β) := by
  have hmem := optPartMatroidWeight_mem_Ioo h0 h1
  have hL : β / (1 + 1 / q) = β * q / (1 + q) := by
    rw [one_add_div hq.1.ne', add_comm 1 q, div_div_eq_mul_div]
  have hR : (1 - β) / (1 + 1 / (1 - q)) = (1 - β) * (1 - q) / (2 - q) := by
    have h1 : 1 + 1 / (1 - q) = (2 - q) / (1 - q) := by
      rw [one_add_div (sub_pos.mpr hq.2).ne']; ring_nf
    rw [h1, div_div_eq_mul_div]
  have hM : β / (1 + 1 / optPartMatroidWeight β) =
      β * optPartMatroidWeight β / (1 + optPartMatroidWeight β) := by
    rw [one_add_div hmem.1.ne', add_comm 1 (optPartMatroidWeight β), div_div_eq_mul_div]
  rw [hL, hR, hM]
  exact partMatroidAsympObj_le_optPartMatroidWeight_Icc h0 h1 ⟨hq.1.le, hq.2.le⟩

/-- Comparative statics (`FINAL.tex:780`): `optPartMatroidWeight` is strictly decreasing on
`(0, 1)`. -/
theorem strictAntiOn_optPartMatroidWeight : StrictAntiOn optPartMatroidWeight (Set.Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  by_contra hnot
  have hle : optPartMatroidWeight β₁ ≤ optPartMatroidWeight β₂ := le_of_not_gt hnot
  have hq1 := optPartMatroidWeight_mem_Ioo hβ₁.1 hβ₁.2
  have hq2 := optPartMatroidWeight_mem_Ioo hβ₂.1 hβ₂.2
  have ha_pos : 0 < optPartMatroidWeight β₁ / (1 + optPartMatroidWeight β₁) :=
    div_pos hq1.1 (by linarith [hq1.1])
  have ha_mono : optPartMatroidWeight β₁ / (1 + optPartMatroidWeight β₁) ≤
      optPartMatroidWeight β₂ / (1 + optPartMatroidWeight β₂) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (partMatroidLeft_strictMono hq1.1.le hq2.1.le hlt).le
  have hleft : β₁ * optPartMatroidWeight β₁ / (1 + optPartMatroidWeight β₁) <
      β₂ * optPartMatroidWeight β₂ / (1 + optPartMatroidWeight β₂) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact (mul_lt_mul_of_pos_right h12 ha_pos).trans_le
      (mul_le_mul_of_nonneg_left ha_mono hβ₂.1.le)
  have hb_pos : 0 < (1 - optPartMatroidWeight β₂) / (2 - optPartMatroidWeight β₂) :=
    div_pos (sub_pos.mpr hq2.2) (by linarith [hq2.2])
  have hb_mono : (1 - optPartMatroidWeight β₂) / (2 - optPartMatroidWeight β₂) ≤
      (1 - optPartMatroidWeight β₁) / (2 - optPartMatroidWeight β₁) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (partMatroidRight_strictAnti hq1.2.le hq2.2.le hlt).le
  have hright : (1 - β₂) * (1 - optPartMatroidWeight β₂) / (2 - optPartMatroidWeight β₂) <
      (1 - β₁) * (1 - optPartMatroidWeight β₁) / (2 - optPartMatroidWeight β₁) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact (mul_lt_mul_of_pos_right (sub_lt_sub_left h12 1) hb_pos).trans_le
      (mul_le_mul_of_nonneg_left hb_mono (sub_nonneg.mpr hβ₁.2.le))
  linarith [optPartMatroidWeight_eq_branches_cont hβ₁.1 hβ₁.2,
    optPartMatroidWeight_eq_branches_cont hβ₂.1 hβ₂.2]

/-- Finite-`{cap z}` lower-bound objective maximized over `q ∈ [0, 1]` in Section 5.3.2. -/
noncomputable def weightedPartMatroidLowerBound {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    (β q : ℝ) : ℝ :=
  min (β * (weightedPartitionGamma hb cap q / (weightedPartitionGamma hb cap q + 1)))
    ((1 - β) * ((1 - q) / (2 - q)))

private lemma weightedPartitionGamma_mono {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    Monotone (weightedPartitionGamma hb cap) := fun q₁ _ h12 ↦
  Finset.le_inf' _ _ fun z _ ↦ (weightedPartitionGamma_le hb cap q₁ z).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.floor_mono (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)))) (Nat.cast_nonneg _))

private def partMatroidGridRat {b : ℕ} (cap : Fin b → ℕ) : Finset ℚ :=
  Finset.univ.biUnion fun z : Fin b ↦
    (Finset.range (cap z + 1)).image fun m : ℕ ↦ (m : ℚ) / (cap z : ℚ)

private lemma zero_mem_partMatroidGridRat {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    (0 : ℚ) ∈ partMatroidGridRat cap :=
  Finset.mem_biUnion.mpr ⟨⟨0, hb⟩, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

private lemma partMatroidGridRat_mem_Icc {b : ℕ} (cap : Fin b → ℕ) {r : ℚ}
    (hr : r ∈ partMatroidGridRat cap) : (r : ℝ) ∈ Set.Icc 0 1 := by
  obtain ⟨z, _, hm⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨m, hm', hEq⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_range, Nat.lt_succ_iff] at hm'
  subst hEq; simp only [Rat.cast_div, Rat.cast_natCast]
  rcases Nat.eq_zero_or_pos (cap z) with h0 | hpos
  · simp [h0]
  · exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast hm')⟩

private noncomputable def partMatroidSnapRat {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    (q : ℝ) : ℚ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩) fun z ↦
    (⌊q * (cap z : ℝ)⌋₊ : ℚ) / (cap z : ℚ)

private lemma partMatroidSnapRat_mem {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) {q : ℝ}
    (hq1 : q ≤ 1) : partMatroidSnapRat hb cap q ∈ partMatroidGridRat cap := by
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
    fun z ↦ (⌊q * (cap z : ℝ)⌋₊ : ℚ) / (cap z : ℚ)
  refine Finset.mem_biUnion.mpr ⟨z₀, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨⌊q * (cap z₀ : ℝ)⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (floor_mul_le hq1 _)),
      by unfold partMatroidSnapRat; rw [hz₀]⟩⟩

private lemma partMatroidSnapRat_le {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) : (partMatroidSnapRat hb cap q : ℝ) ≤ q := by
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
    fun z ↦ (⌊q * (cap z : ℝ)⌋₊ : ℚ) / (cap z : ℚ)
  have hcast : (partMatroidSnapRat hb cap q : ℝ) = (⌊q * (cap z₀ : ℝ)⌋₊ : ℝ) / (cap z₀ : ℝ) := by
    unfold partMatroidSnapRat; rw [hz₀]; simp
  rw [hcast]
  rcases Nat.eq_zero_or_pos (cap z₀) with h0 | hpos
  · simp [h0, hq0]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr (Nat.floor_le (by positivity))

private lemma floor_partMatroidSnapRat_eq {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (z : Fin b) :
    ⌊(partMatroidSnapRat hb cap q : ℝ) * (cap z : ℝ)⌋₊ = ⌊q * (cap z : ℝ)⌋₊ := by
  refine le_antisymm (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (partMatroidSnapRat_le hb cap hq0) (Nat.cast_nonneg _))) ?_
  rcases Nat.eq_zero_or_pos (cap z) with h0 | hpos
  · simp [h0]
  · have hrat : (⌊q * (cap z : ℝ)⌋₊ : ℚ) / (cap z : ℚ) ≤ partMatroidSnapRat hb cap q :=
      Finset.le_sup' (fun w ↦ (⌊q * (cap w : ℝ)⌋₊ : ℚ) / (cap w : ℚ)) (Finset.mem_univ z)
    have hreal : (⌊q * (cap z : ℝ)⌋₊ : ℝ) / (cap z : ℝ) ≤ (partMatroidSnapRat hb cap q : ℝ) := by
      simpa [Rat.cast_div, Rat.cast_natCast] using Rat.cast_le (K := ℝ).mpr hrat
    exact Nat.le_floor ((div_le_iff₀ (Nat.cast_pos.mpr hpos)).mp hreal)

private lemma weightedPartMatroidLowerBound_le_snap {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    {β : ℝ} (hβ1 : β ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    weightedPartMatroidLowerBound hb cap β q ≤
      weightedPartMatroidLowerBound hb cap β (partMatroidSnapRat hb cap q : ℝ) := by
  have hγ : weightedPartitionGamma hb cap (partMatroidSnapRat hb cap q : ℝ) =
      weightedPartitionGamma hb cap q :=
    Finset.inf'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩) rfl fun z _ ↦ by
      rw [floor_partMatroidSnapRat_eq hb cap hq0 z]
  have hs_le := partMatroidSnapRat_le hb cap hq0
  have hR : (1 - q) / (2 - q) ≤
      (1 - (partMatroidSnapRat hb cap q : ℝ)) / (2 - (partMatroidSnapRat hb cap q : ℝ)) := by
    rcases eq_or_lt_of_le hs_le with heq | hlt
    · rw [heq]
    · exact (partMatroidRight_strictAnti (hs_le.trans hq1) hq1 hlt).le
  exact min_le_min (by rw [hγ]) (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hβ1))

private noncomputable def partMatroidArgmax {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (β : ℝ) :
    Finset ℚ :=
  (partMatroidGridRat cap).filter fun r : ℚ ↦
    weightedPartMatroidLowerBound hb cap β (r : ℝ) =
      (partMatroidGridRat cap).sup' ⟨0, zero_mem_partMatroidGridRat hb cap⟩
        (fun s : ℚ ↦ weightedPartMatroidLowerBound hb cap β (s : ℝ))

private lemma partMatroidArgmax_nonempty {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) (β : ℝ) :
    (partMatroidArgmax hb cap β).Nonempty := by
  obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_partMatroidGridRat hb cap⟩
    (fun s : ℚ ↦ weightedPartMatroidLowerBound hb cap β (s : ℝ))
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, hsup.symm⟩⟩

/-- Canonical finite-`{cap z}` discrete maximizer weight in `[0, 1]` (smallest on ties). -/
noncomputable def optDiscretePartMatroidWeight {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    (β : ℝ) : ℝ :=
  ((partMatroidArgmax hb cap β).min' (partMatroidArgmax_nonempty hb cap β) : ℝ)

/-- `optDiscretePartMatroidWeight hb cap β ∈ [0, 1]`. -/
theorem optDiscretePartMatroidWeight_mem_Icc {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    (β : ℝ) :
    optDiscretePartMatroidWeight hb cap β ∈ Set.Icc 0 1 :=
  partMatroidGridRat_mem_Icc cap
    (Finset.mem_filter.mp (Finset.min'_mem _ (partMatroidArgmax_nonempty hb cap β))).1

/-- Global optimality of `optDiscretePartMatroidWeight hb cap β` over all `q ∈ [0, 1]` for
`β ≤ 1`. -/
theorem weightedPartMatroidLowerBound_le_optDiscretePartMatroidWeight {b : ℕ} (hb : 1 ≤ b)
    (cap : Fin b → ℕ) {β : ℝ} (hβ1 : β ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    weightedPartMatroidLowerBound hb cap β q ≤
      weightedPartMatroidLowerBound hb cap β (optDiscretePartMatroidWeight hb cap β) := by
  refine (weightedPartMatroidLowerBound_le_snap hb cap hβ1 hq0 hq1).trans ?_
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (partMatroidArgmax_nonempty hb cap β))).2
  unfold optDiscretePartMatroidWeight; rw [hmem]
  exact Finset.le_sup' (fun s : ℚ ↦ weightedPartMatroidLowerBound hb cap β (s : ℝ))
    (partMatroidSnapRat_mem hb cap hq1)

private lemma gamma_left_strictMono {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₁) (h12 : γ₁ < γ₂) :
    γ₁ / (γ₁ + 1) < γ₂ / (γ₂ + 1) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma weightedPartMatroid_gamma_le_of_maximizers {b : ℕ} (hb : 1 ≤ b)
    (cap : Fin b → ℕ) {β₁ β₂ : ℝ} (hβ1 : 0 < β₁) (hβ12 : β₁ < β₂) (hβ2 : β₂ < 1)
    {q₁ q₂ : ℝ} (hq1 : q₁ ∈ Set.Icc 0 1) (hq2 : q₂ ∈ Set.Icc 0 1) (hq1_lt : q₁ < q₂)
    (hmax1 : ∀ q ∈ Set.Icc 0 1,
      weightedPartMatroidLowerBound hb cap β₁ q ≤ weightedPartMatroidLowerBound hb cap β₁ q₁)
    (hmax2 : ∀ q ∈ Set.Icc 0 1,
      weightedPartMatroidLowerBound hb cap β₂ q ≤ weightedPartMatroidLowerBound hb cap β₂ q₂)
    (hpos2 : 0 < weightedPartMatroidLowerBound hb cap β₂ q₂) :
    weightedPartitionGamma hb cap q₂ ≤ weightedPartitionGamma hb cap q₁ := by
  by_contra hnot
  have hγ_lt := lt_of_not_ge hnot
  have hγ1_nn := weightedPartitionGamma_nonneg hb cap q₁
  have hL_lt := gamma_left_strictMono hγ1_nn hγ_lt
  have hR_lt := partMatroidRight_strictAnti hq1.2 hq2.2 hq1_lt
  set L1 := weightedPartitionGamma hb cap q₁ / (weightedPartitionGamma hb cap q₁ + 1)
  set L2 := weightedPartitionGamma hb cap q₂ / (weightedPartitionGamma hb cap q₂ + 1)
  set R1 := (1 - q₁) / (2 - q₁); set R2 := (1 - q₂) / (2 - q₂)
  have hR2_pos : 0 < R2 := lt_of_not_ge fun hle' ↦ by
    have h2 : weightedPartMatroidLowerBound hb cap β₂ q₂ ≤ (1 - β₂) * R2 := min_le_right _ _
    nlinarith [sub_pos.mpr hβ2]
  have hL1_pos : 0 < L1 := by
    by_contra hle
    have hL1_eq : L1 = 0 := le_antisymm (le_of_not_gt hle) (div_nonneg hγ1_nn (by linarith))
    have h1_le : weightedPartMatroidLowerBound hb cap β₁ q₁ ≤ 0 := by
      simp [weightedPartMatroidLowerBound, L1, hL1_eq]
    have hL2_pos : 0 < L2 := (div_nonneg hγ1_nn (by linarith)).trans_lt hL_lt
    have hval2_pos : 0 < weightedPartMatroidLowerBound hb cap β₁ q₂ :=
      lt_min (mul_pos hβ1 hL2_pos) (mul_pos (sub_pos.mpr (hβ12.trans hβ2)) hR2_pos)
    linarith [hmax1 q₂ hq2]
  exact absurd (min_branch_crossing hβ1 hβ12 hβ2 hL1_pos hL_lt hR2_pos hR_lt (hmax2 q₁ hq1))
    (not_lt.mpr (hmax1 q₂ hq2))

/-- Whenever `0 < weightedPartitionGamma hb cap q₀` for some `q₀ ∈ (0, 1)`, any pair of global
maximizers `q₁, q₂ ∈ [0, 1]` for `0 < β₁ < β₂ < 1` satisfies
`weightedPartitionGamma hb cap q₂ ≤ weightedPartitionGamma hb cap q₁`. -/
theorem weightedPartitionGamma_maximizer_antitone {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    {q₀ : ℝ} (hq0 : q₀ ∈ Set.Ioo 0 1) (hγ0 : 0 < weightedPartitionGamma hb cap q₀)
    {β₁ β₂ : ℝ} (hβ1 : 0 < β₁) (hβ12 : β₁ < β₂) (hβ2 : β₂ < 1) {q₁ q₂ : ℝ}
    (hq1 : q₁ ∈ Set.Icc 0 1) (hq2 : q₂ ∈ Set.Icc 0 1)
    (hmax1 : ∀ q ∈ Set.Icc 0 1,
      weightedPartMatroidLowerBound hb cap β₁ q ≤ weightedPartMatroidLowerBound hb cap β₁ q₁)
    (hmax2 : ∀ q ∈ Set.Icc 0 1,
      weightedPartMatroidLowerBound hb cap β₂ q ≤ weightedPartMatroidLowerBound hb cap β₂ q₂) :
    weightedPartitionGamma hb cap q₂ ≤ weightedPartitionGamma hb cap q₁ := by
  rcases le_or_gt q₂ q₁ with hle | hlt
  · exact weightedPartitionGamma_mono hb cap hle
  · have hpos0 : 0 < weightedPartMatroidLowerBound hb cap β₂ q₀ :=
      lt_min (mul_pos (hβ1.trans hβ12)
          (div_pos hγ0 (by linarith [weightedPartitionGamma_nonneg hb cap q₀])))
        (mul_pos (sub_pos.mpr hβ2) (div_pos (sub_pos.mpr hq0.2) (by linarith [hq0.2])))
    exact weightedPartMatroid_gamma_le_of_maximizers hb cap hβ1 hβ12 hβ2 hq1 hq2 hlt hmax1 hmax2
      (hpos0.trans_le (hmax2 q₀ ⟨hq0.1.le, hq0.2.le⟩))

/-- Finite-`{cap z}` discrete maximizer weights `optDiscretePartMatroidWeight hb cap β` are
antitone on `(0, 1)` (`FINAL.tex:780`). -/
theorem antitoneOn_optDiscretePartMatroidWeight {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ) :
    AntitoneOn (optDiscretePartMatroidWeight hb cap) (Set.Ioo 0 1) := by
  intro β₁ hβ1 β₂ hβ2 h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    have hq_lt := lt_of_not_ge hnot
    set q₁ := optDiscretePartMatroidWeight hb cap β₁
    set q₂ := optDiscretePartMatroidWeight hb cap β₂
    have hm1 := optDiscretePartMatroidWeight_mem_Icc hb cap β₁
    have hm2 := optDiscretePartMatroidWeight_mem_Icc hb cap β₂
    have hmax1 : ∀ q ∈ Set.Icc 0 1,
        weightedPartMatroidLowerBound hb cap β₁ q ≤ weightedPartMatroidLowerBound hb cap β₁ q₁ :=
      fun _ hq ↦ weightedPartMatroidLowerBound_le_optDiscretePartMatroidWeight hb cap hβ1.2.le
        hq.1 hq.2
    have hmax2 : ∀ q ∈ Set.Icc 0 1,
        weightedPartMatroidLowerBound hb cap β₂ q ≤ weightedPartMatroidLowerBound hb cap β₂ q₂ :=
      fun _ hq ↦ weightedPartMatroidLowerBound_le_optDiscretePartMatroidWeight hb cap hβ2.2.le
        hq.1 hq.2
    have hsup2 := (Finset.mem_filter.mp
      (Finset.min'_mem _ (partMatroidArgmax_nonempty hb cap β₂))).2
    have hpos2 : 0 < weightedPartMatroidLowerBound hb cap β₂ q₂ := by
      by_contra hle
      have h0_val : weightedPartMatroidLowerBound hb cap β₂ 0 = 0 := by
        have hγ0 : weightedPartitionGamma hb cap 0 = 0 := le_antisymm
          (weightedPartitionGamma_le_of_nonneg hb cap le_rfl)
          (weightedPartitionGamma_nonneg hb cap 0)
        dsimp [weightedPartMatroidLowerBound]; rw [hγ0, zero_div, mul_zero]
        exact min_eq_left (mul_nonneg (sub_nonneg.mpr hβ2.2.le) (by norm_num))
      have h0_in : (0 : ℚ) ∈ partMatroidArgmax hb cap β₂ := Finset.mem_filter.mpr
        ⟨zero_mem_partMatroidGridRat hb cap, by
          rw [Rat.cast_zero, h0_val, ← le_antisymm (le_of_not_gt hle)
            (h0_val ▸ hmax2 0 ⟨le_rfl, zero_le_one⟩)]; exact hsup2⟩
      have hq2_le0 : q₂ ≤ 0 := by
        dsimp [q₂, optDiscretePartMatroidWeight]; exact_mod_cast Finset.min'_le _ _ h0_in
      linarith [hm1.1]
    have hγ_le := weightedPartMatroid_gamma_le_of_maximizers hb cap hβ1.1 hlt hβ2.2
      hm1 hm2 hq_lt hmax1 hmax2 hpos2
    have hL_le : weightedPartitionGamma hb cap q₂ / (weightedPartitionGamma hb cap q₂ + 1) ≤
        weightedPartitionGamma hb cap q₁ / (weightedPartitionGamma hb cap q₁ + 1) := by
      rcases eq_or_lt_of_le hγ_le with heq | hltγ
      · rw [heq]
      · exact (gamma_left_strictMono (weightedPartitionGamma_nonneg hb cap q₂) hltγ).le
    have hobj_le : weightedPartMatroidLowerBound hb cap β₂ q₂ ≤
        weightedPartMatroidLowerBound hb cap β₂ q₁ :=
      min_le_min (mul_le_mul_of_nonneg_left hL_le hβ2.1.le) (mul_le_mul_of_nonneg_left
        (partMatroidRight_strictAnti hm1.2 hm2.2 hq_lt).le (sub_nonneg.mpr hβ2.2.le))
    have hq1_in : ((partMatroidArgmax hb cap β₁).min'
        (partMatroidArgmax_nonempty hb cap β₁)) ∈ partMatroidArgmax hb cap β₂ :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp
        (Finset.min'_mem _ (partMatroidArgmax_nonempty hb cap β₁))).1,
        le_antisymm (hsup2 ▸ hmax2 q₁ hm1) (hsup2 ▸ hobj_le)⟩
    have hmin_le : q₂ ≤ q₁ := by
      dsimp [q₂, q₁, optDiscretePartMatroidWeight]; exact_mod_cast Finset.min'_le _ _ hq1_in
    linarith

/-- Under `optDiscretePartMatroidWeight hb cap β`, for every block `z : Fin b`, the worst-case
step count `⌊q*(β) * cap z⌋₊` is antitone and the average-case step count
`⌈(1 - q*(β)) * cap z⌉₊` is monotone on `β ∈ (0, 1)` (`FINAL.tex:780`). -/
theorem weightedPartMatroid_steps_monotone {b : ℕ} (hb : 1 ≤ b) (cap : Fin b → ℕ)
    {β₁ β₂ : ℝ} (hβ1 : β₁ ∈ Set.Ioo 0 1) (hβ2 : β₂ ∈ Set.Ioo 0 1) (h12 : β₁ ≤ β₂)
    (z : Fin b) :
    ⌊optDiscretePartMatroidWeight hb cap β₂ * (cap z : ℝ)⌋₊ ≤
      ⌊optDiscretePartMatroidWeight hb cap β₁ * (cap z : ℝ)⌋₊ ∧
    ⌈(1 - optDiscretePartMatroidWeight hb cap β₁) * (cap z : ℝ)⌉₊ ≤
      ⌈(1 - optDiscretePartMatroidWeight hb cap β₂) * (cap z : ℝ)⌉₊ := by
  have hm1 := optDiscretePartMatroidWeight_mem_Icc hb cap β₁
  have hm2 := optDiscretePartMatroidWeight_mem_Icc hb cap β₂
  have hfl := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (antitoneOn_optDiscretePartMatroidWeight hb cap hβ1 hβ2 h12) (Nat.cast_nonneg (cap z)))
  have hs1 := floor_mul_add_ceil_one_sub_mul hm1.1 hm1.2 (cap z)
  have hs2 := floor_mul_add_ceil_one_sub_mul hm2.1 hm2.2 (cap z)
  exact ⟨hfl, by omega⟩

end PartMatroidOptimizer

end Papers.arxiv_2107_11333
