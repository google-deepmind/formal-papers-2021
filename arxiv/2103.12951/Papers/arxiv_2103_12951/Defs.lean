module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Goal Seeking
   Quadratic Unconstrained Binary Optimization", arXiv:2103.12951 (v2),
   https://arxiv.org/abs/2103.12951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Algebraic Identities for Goal-Seeking QUBO

Core definitions and algebraic API for the goal-seeking Quadratic Unconstrained Binary
Optimization (QUBO) models of Verma and Lewis (`arXiv:2103.12951v2`), built on
`UnitCommitment.IsBinaryVec`, `Optimization.Qubo.quboObj`, and `hammingDist`.

## Main declarations

- **Achievement functions & satisficing sets**: `exactAF`, `intervalAF`, `GoalVariant`,
  `GoalVariant.WellFormed`, `goalAF`, `IsExactGoalSat`, `IsIntervalGoalSat`, `IsGoalSat`,
  and quartic/completed-square expansions (`exactAF_expand`, `intervalAF_expand`,
  `intervalAF_eq_sq_sub`, `intervalAF_ge_neg_quarter_sq`, `intervalAF_eq_neg_quarter_sq_iff`).
- **Rosenberg quadratization**: `rosenbergPenalty`, `rosenbergPenalty_nonneg`,
  `rosenbergPenalty_eq_zero_iff`.
- **One-flip neighborhood & incremental evaluation**: `oneFlip`, `oneFlipDelta`,
  `isBinaryVec_oneFlip`, `oneFlip_oneFlip`, `oneFlip_ne_self`, `hammingDist_oneFlip`,
  `qubo_oneFlip_sub_eq_oneFlipDelta`, `exactAF_oneFlip_eq`, `intervalAF_oneFlip_eq`.
- **Landscape size estimators**: `hammingBallCard`, `localOptimaEstimate`,
  `lovaszLocalOptimaBound`.
- **Tabu search heuristic (Algorithm 1)**: `TabuState`, `nonTabuIndices`, `minAFVal`,
  `bestNonTabuIndex`, `updateTenure`, `tabuStep`, `tabuSearchLoop`, `tabuSearch`.
- **Diversity & multi-target extensions**: `orderedPairHammingSum`, `meanHammingDist`,
  `weightedMultiGoalAF`, `twoTargetExactAF`.

## Source correspondence

Corresponds to `targetQv8a.tex` (`arXiv:2103.12951v2`):

- Section 1 & Section 2 (lines 142–160, 197–200): `exactAF`, `intervalAF`, `GoalVariant`,
  `IsExactGoalSat`, `IsIntervalGoalSat`, `rosenbergPenalty`, `oneFlip`, `oneFlipDelta`,
  and incremental QUBO evaluation `qubo_oneFlip_sub_eq_oneFlipDelta`.
- Section 2 Equations (1)–(4) (lines 171–194): `hammingBallCard`, `localOptimaEstimate`,
  and `lovaszLocalOptimaBound`.
- Section 3 Algorithm 1 (``, lines 219–250): `TabuState`, `nonTabuIndices`,
  `bestNonTabuIndex`, `updateTenure`, `tabuStep`, `tabuSearchLoop`, `tabuSearch`.
- Section 4 & Section 5 (lines 329, 364): `orderedPairHammingSum`, `meanHammingDist`,
  `weightedMultiGoalAF`, and `twoTargetExactAF`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` and
`Papers/arxiv_2103_12951/Landscape.lean` for the monotonicity analysis of `localOptimaEstimate`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2103_12951

/-! ### Achievement functions and satisficing predicates -/

section AchievementFunctions

variable {ι : Type*} [Fintype ι]

/-- Achievement function `(xᵀ Q x - t)^2` for exact goal-seeking QUBO with target `t`. -/
def exactAF (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ Q *ᵥ x - t) ^ 2

lemma exactAF_def (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    exactAF Q t x = (x ⬝ᵥ Q *ᵥ x - t) ^ 2 := rfl

@[simp, grind =]
lemma exactAF_apply (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    exactAF Q t x = (x ⬝ᵥ Q *ᵥ x - t) ^ 2 := rfl

/-- Expanded quartic form `(xᵀ Q x)^2 - 2 t (xᵀ Q x) + t^2` of the exact achievement function. -/
theorem exactAF_expand (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    exactAF Q t x = (x ⬝ᵥ Q *ᵥ x) ^ 2 - 2 * t * (x ⬝ᵥ Q *ᵥ x) + t ^ 2 := by
  rw [exactAF_def]
  ring

/-- The exact achievement function is always nonnegative. -/
theorem exactAF_nonneg (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : 0 ≤ exactAF Q t x := by
  rw [exactAF_def]
  exact sq_nonneg _

/-- Achievement function `(xᵀ Q x - lb)(xᵀ Q x - ub)` for interval goal-seeking QUBO. -/
def intervalAF (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ Q *ᵥ x - lb) * (x ⬝ᵥ Q *ᵥ x - ub)

lemma intervalAF_def (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    intervalAF Q lb ub x = (x ⬝ᵥ Q *ᵥ x - lb) * (x ⬝ᵥ Q *ᵥ x - ub) := rfl

@[simp, grind =]
lemma intervalAF_apply (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    intervalAF Q lb ub x = (x ⬝ᵥ Q *ᵥ x - lb) * (x ⬝ᵥ Q *ᵥ x - ub) := rfl

/-- Expanded quartic form `(xᵀ Q x)^2 - (lb + ub)(xᵀ Q x) + lb * ub` of `intervalAF`. -/
theorem intervalAF_expand (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    intervalAF Q lb ub x =
      (x ⬝ᵥ Q *ᵥ x) ^ 2 - (lb + ub) * (x ⬝ᵥ Q *ᵥ x) + lb * ub := by
  rw [intervalAF_def]
  ring

/-- Completed-square form of `intervalAF` centered at the interval midpoint `(lb + ub) / 2`. -/
theorem intervalAF_eq_sq_sub (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    intervalAF Q lb ub x =
      (x ⬝ᵥ Q *ᵥ x - (lb + ub) / 2) ^ 2 - ((ub - lb) / 2) ^ 2 := by
  rw [intervalAF_def]
  ring

/-- Global lower bound `-((ub - lb) / 2)^2` on the interval achievement function. -/
theorem intervalAF_ge_neg_quarter_sq (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    -((ub - lb) / 2) ^ 2 ≤ intervalAF Q lb ub x := by
  rw [intervalAF_eq_sq_sub]
  linarith [sq_nonneg (x ⬝ᵥ Q *ᵥ x - (lb + ub) / 2)]

/-- `intervalAF` attains its minimum `-((ub - lb) / 2)^2` iff `xᵀ Q x = (lb + ub) / 2`. -/
theorem intervalAF_eq_neg_quarter_sq_iff (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    intervalAF Q lb ub x = -((ub - lb) / 2) ^ 2 ↔ x ⬝ᵥ Q *ᵥ x = (lb + ub) / 2 := by
  rw [intervalAF_eq_sq_sub, sub_eq_neg_self, sq_eq_zero_iff, sub_eq_zero]

/-- Goal specification for goal-seeking QUBO: either an exact target `t` or an interval
`[lb, ub]`. -/
inductive GoalVariant : Type
  | exact (t : ℝ)
  | interval (lb ub : ℝ)

/-- Well-formedness predicate for a goal specification (`lb ≤ ub` in the interval case). -/
def GoalVariant.WellFormed : GoalVariant → Prop
  | .exact _ => True
  | .interval lb ub => lb ≤ ub

@[simp, grind =]
lemma GoalVariant.wellFormed_exact (t : ℝ) : (GoalVariant.exact t).WellFormed ↔ True := Iff.rfl

@[simp, grind =]
lemma GoalVariant.wellFormed_interval (lb ub : ℝ) :
    (GoalVariant.interval lb ub).WellFormed ↔ lb ≤ ub := Iff.rfl

/-- Unified achievement function dispatching to `exactAF` or `intervalAF`. -/
def goalAF (Q : Matrix ι ι ℝ) : GoalVariant → (ι → ℝ) → ℝ
  | .exact t => exactAF Q t
  | .interval lb ub => intervalAF Q lb ub

@[simp, grind =]
lemma goalAF_exact (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    goalAF Q (.exact t) x = exactAF Q t x := rfl

@[simp, grind =]
lemma goalAF_interval (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    goalAF Q (.interval lb ub) x = intervalAF Q lb ub x := rfl

/-- Predicate that `x` is a binary satisficing solution for exact target `t`: `x ∈ {0, 1}^ι` and
`xᵀ Q x = t`. -/
def IsExactGoalSat (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x = t

lemma isExactGoalSat_def (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    IsExactGoalSat Q t x = (UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x = t) := rfl

@[simp, grind =]
lemma isExactGoalSat_iff (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    IsExactGoalSat Q t x ↔ UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x = t := Iff.rfl

/-- Predicate that `x` is a binary satisficing solution for interval target `[lb, ub]`:
`x ∈ {0, 1}^ι` and `xᵀ Q x ∈ [lb, ub]`. -/
def IsIntervalGoalSat (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x ∈ Set.Icc lb ub

lemma isIntervalGoalSat_def (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    IsIntervalGoalSat Q lb ub x =
      (UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x ∈ Set.Icc lb ub) := rfl

@[simp, grind =]
lemma isIntervalGoalSat_iff (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    IsIntervalGoalSat Q lb ub x ↔
      UnitCommitment.IsBinaryVec x ∧ x ⬝ᵥ Q *ᵥ x ∈ Set.Icc lb ub := Iff.rfl

/-- Unified satisficing-solution predicate for a `GoalVariant`. -/
def IsGoalSat (Q : Matrix ι ι ℝ) : GoalVariant → (ι → ℝ) → Prop
  | .exact t => IsExactGoalSat Q t
  | .interval lb ub => IsIntervalGoalSat Q lb ub

@[simp, grind =]
lemma isGoalSat_exact (Q : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    IsGoalSat Q (.exact t) x ↔ IsExactGoalSat Q t x := Iff.rfl

@[simp, grind =]
lemma isGoalSat_interval (Q : Matrix ι ι ℝ) (lb ub : ℝ) (x : ι → ℝ) :
    IsGoalSat Q (.interval lb ub) x ↔ IsIntervalGoalSat Q lb ub x := Iff.rfl

end AchievementFunctions

/-! ### Rosenberg quadratization penalty -/

section Rosenberg

/-- Rosenberg quadratic penalty `M (x_i x_j - 2 x_i z - 2 x_j z + 3 z)` enforcing `z = x_i x_j`
for binary variables `x_i, x_j, z ∈ {0, 1}`. -/
def rosenbergPenalty (M xᵢ xⱼ z : ℝ) : ℝ :=
  M * (xᵢ * xⱼ - 2 * xᵢ * z - 2 * xⱼ * z + 3 * z)

lemma rosenbergPenalty_def (M xᵢ xⱼ z : ℝ) :
    rosenbergPenalty M xᵢ xⱼ z = M * (xᵢ * xⱼ - 2 * xᵢ * z - 2 * xⱼ * z + 3 * z) := rfl

@[simp, grind =]
lemma rosenbergPenalty_apply (M xᵢ xⱼ z : ℝ) :
    rosenbergPenalty M xᵢ xⱼ z = M * (xᵢ * xⱼ - 2 * xᵢ * z - 2 * xⱼ * z + 3 * z) := rfl

/-- For binary `x_i, x_j, z ∈ {0, 1}` and `0 ≤ M`, the Rosenberg penalty is nonnegative. -/
theorem rosenbergPenalty_nonneg {M xᵢ xⱼ z : ℝ} (hM : 0 ≤ M)
    (hxi : xᵢ = 0 ∨ xᵢ = 1) (hxj : xⱼ = 0 ∨ xⱼ = 1) (hz : z = 0 ∨ z = 1) :
    0 ≤ rosenbergPenalty M xᵢ xⱼ z := by
  rw [rosenbergPenalty_def]
  refine mul_nonneg hM ?_
  rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- For binary `x_i, x_j, z ∈ {0, 1}` and `0 < M`, the Rosenberg penalty vanishes if and only if
`z = x_i * x_j`. -/
theorem rosenbergPenalty_eq_zero_iff {M xᵢ xⱼ z : ℝ} (hM : 0 < M)
    (hxi : xᵢ = 0 ∨ xᵢ = 1) (hxj : xⱼ = 0 ∨ xⱼ = 1) (hz : z = 0 ∨ z = 1) :
    rosenbergPenalty M xᵢ xⱼ z = 0 ↔ z = xᵢ * xⱼ := by
  rw [rosenbergPenalty_def, mul_eq_zero]
  have hMne : M ≠ 0 := hM.ne'
  simp only [hMne, false_or]
  rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

end Rosenberg

/-! ### One-flip neighborhood and incremental QUBO evaluation -/

section OneFlip

variable {ι : Type*} [DecidableEq ι]

/-- One-flip neighbor of `x` obtained by replacing coordinate `i` with `1 - x i`. -/
def oneFlip (x : ι → ℝ) (i : ι) : ι → ℝ :=
  Function.update x i (1 - x i)

lemma oneFlip_def (x : ι → ℝ) (i : ι) :
    oneFlip x i = Function.update x i (1 - x i) := rfl

@[simp, grind =]
lemma oneFlip_apply_self (x : ι → ℝ) (i : ι) :
    oneFlip x i i = 1 - x i := by
  simp [oneFlip]

@[simp, grind =]
lemma oneFlip_apply_of_ne (x : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    oneFlip x i j = x j := by
  simp [oneFlip, hij]

/-- Flipping one coordinate of a binary vector produces a binary vector. -/
theorem isBinaryVec_oneFlip {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) (i : ι) :
    UnitCommitment.IsBinaryVec (oneFlip x i) := by
  rw [UnitCommitment.isBinaryVec_iff] at hx ⊢
  intro j
  by_cases hji : j = i
  · subst hji
    rw [oneFlip_apply_self]
    rcases hx j with h0 | h1
    · right; linarith
    · left; linarith
  · rw [oneFlip_apply_of_ne x hji]
    exact hx j

/-- Flipping coordinate `i` twice returns the original vector. -/
@[simp]
theorem oneFlip_oneFlip (x : ι → ℝ) (i : ι) :
    oneFlip (oneFlip x i) i = x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- For a binary vector `x`, flipping coordinate `i` yields a distinct vector. -/
theorem oneFlip_ne_self {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) (i : ι) :
    oneFlip x i ≠ x := by
  intro h
  have hi := congr_fun h i
  rw [oneFlip_apply_self] at hi
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1 <;> linarith

/-- Every one-flip move on a binary vector has Hamming distance `1`. -/
theorem hammingDist_oneFlip [Fintype ι] {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) (i : ι) :
    hammingDist x (oneFlip x i) = 1 := by
  have hfilt : (Finset.univ.filter fun j : ι ↦ x j ≠ oneFlip x i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      simp only [oneFlip_apply_self, iff_true]
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx j with h0 | h1 <;> linarith
    · simp [hji]
  rw [hammingDist, hfilt, Finset.card_singleton]

/-- Incremental change in `xᵀ Q x` when flipping coordinate `i` of a binary vector `x` for a
symmetric matrix `Q`. -/
def oneFlipDelta [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (1 - 2 * x i) * (Q i i + 2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j)

lemma oneFlipDelta_def [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    oneFlipDelta Q x i =
      (1 - 2 * x i) * (Q i i + 2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j) := rfl

@[simp, grind =]
lemma oneFlipDelta_apply [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    oneFlipDelta Q x i =
      (1 - 2 * x i) * (Q i i + 2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j) := rfl

/-- Exact incremental QUBO objective update: for symmetric `Q` and any `x : ι → ℝ`, the one-flip
change `(oneFlip x i)ᵀ Q (oneFlip x i) - xᵀ Q x` equals `oneFlipDelta Q x i`. -/
theorem qubo_oneFlip_sub_eq_oneFlipDelta [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x : ι → ℝ) (i : ι) :
    oneFlip x i ⬝ᵥ Q *ᵥ oneFlip x i - x ⬝ᵥ Q *ᵥ x = oneFlipDelta Q x i := by
  have hquad : ∀ y : ι → ℝ, y ⬝ᵥ Q *ᵥ y = ∑ a : ι, ∑ b : ι, Q a b * y a * y b := by
    intro y
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad (oneFlip x i), hquad x, ← Finset.sum_sub_distrib]
  have hsplit : ∀ f : ι → ℝ, ∑ a : ι, f a = f i + ∑ a ∈ Finset.univ.erase i, f a :=
    fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  rw [hsplit]
  have hrow_i :
      (∑ b : ι, Q i b * oneFlip x i i * oneFlip x i b) - (∑ b : ι, Q i b * x i * x b) =
        (1 - 2 * x i) * Q i i +
          (1 - 2 * x i) * ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
    rw [← Finset.sum_sub_distrib, hsplit]
    simp only [oneFlip_apply_self]
    have hdiag :
        Q i i * (1 - x i) * (1 - x i) - Q i i * x i * x i = (1 - 2 * x i) * Q i i := by
      ring
    have hoff :
        (∑ j ∈ Finset.univ.erase i,
          (Q i j * (1 - x i) * oneFlip x i j - Q i j * x i * x j)) =
          (1 - 2 * x i) * ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [oneFlip_apply_of_ne x hji]
      ring
    rw [hdiag, hoff]
  have hrows_other :
      (∑ a ∈ Finset.univ.erase i,
        ((∑ b : ι, Q a b * oneFlip x i a * oneFlip x i b) -
          (∑ b : ι, Q a b * x a * x b))) =
        (1 - 2 * x i) * ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    rw [← Finset.sum_sub_distrib, hsplit]
    have h1 :
        Q a i * oneFlip x i a * oneFlip x i i - Q a i * x a * x i =
          (1 - 2 * x i) * (Q i a * x a) := by
      rw [oneFlip_apply_of_ne x hai, oneFlip_apply_self]
      have hQai : Q a i = Q i a := (congr_fun (congr_fun hQ a) i).symm
      rw [hQai]
      ring
    have h2 :
        (∑ b ∈ Finset.univ.erase i,
          (Q a b * oneFlip x i a * oneFlip x i b - Q a b * x a * x b)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
      rw [oneFlip_apply_of_ne x hai, oneFlip_apply_of_ne x hbi, sub_self]
    rw [h1, h2, add_zero]
  rw [hrow_i, hrows_other, oneFlipDelta_def]
  ring

/-- Incremental evaluation formula for `exactAF` under a one-flip move. -/
theorem exactAF_oneFlip_eq [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x : ι → ℝ) (t : ℝ) (i : ι) :
    exactAF Q t (oneFlip x i) = (x ⬝ᵥ Q *ᵥ x + oneFlipDelta Q x i - t) ^ 2 := by
  have hsub := qubo_oneFlip_sub_eq_oneFlipDelta hQ x i
  have heq : oneFlip x i ⬝ᵥ Q *ᵥ oneFlip x i = x ⬝ᵥ Q *ᵥ x + oneFlipDelta Q x i := by linarith
  rw [exactAF_def, heq]

/-- Incremental evaluation formula for `intervalAF` under a one-flip move. -/
theorem intervalAF_oneFlip_eq [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (x : ι → ℝ) (lb ub : ℝ) (i : ι) :
    intervalAF Q lb ub (oneFlip x i) =
      (x ⬝ᵥ Q *ᵥ x + oneFlipDelta Q x i - lb) *
        (x ⬝ᵥ Q *ᵥ x + oneFlipDelta Q x i - ub) := by
  have hsub := qubo_oneFlip_sub_eq_oneFlipDelta hQ x i
  have heq : oneFlip x i ⬝ᵥ Q *ᵥ oneFlip x i = x ⬝ᵥ Q *ᵥ x + oneFlipDelta Q x i := by linarith
  rw [intervalAF_def, heq]

end OneFlip

/-! ### Landscape local-optima estimators (Section 2, Equations (1)–(4)) -/

section LandscapeDefs

/-- Number of binary vectors in `{0, 1}^n` within Hamming distance `l` of a reference vector:
`∑_{i=0}^l choose(n, i)`. -/
def hammingBallCard (n l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (l + 1), n.choose i

lemma hammingBallCard_def (n l : ℕ) :
    hammingBallCard n l = ∑ i ∈ Finset.range (l + 1), n.choose i := rfl

@[simp, grind =]
lemma hammingBallCard_apply (n l : ℕ) :
    hammingBallCard n l = ∑ i ∈ Finset.range (l + 1), n.choose i := rfl

/-- Equation (2) landscape estimator `M(n, l) = 2^n / ∑_{i=0}^l choose(n, i)` for the number of
local optima in an `l`-flip neighborhood on `{0, 1}^n`. -/
noncomputable def localOptimaEstimate (n l : ℕ) : ℝ :=
  (2 : ℝ) ^ n / (hammingBallCard n l : ℝ)

lemma localOptimaEstimate_def (n l : ℕ) :
    localOptimaEstimate n l = (2 : ℝ) ^ n / (hammingBallCard n l : ℝ) := rfl

@[simp, grind =]
lemma localOptimaEstimate_apply (n l : ℕ) :
    localOptimaEstimate n l = (2 : ℝ) ^ n / (hammingBallCard n l : ℝ) := rfl

/-- Equation (4) exponential expression `2 exp(-(n - 2 l - 2)^2 / (4 (n - l - 1)))` arising from
the Lovász binomial tail bound in Equation (3). -/
noncomputable def lovaszLocalOptimaBound (n l : ℝ) : ℝ :=
  2 * Real.exp (-((n - 2 * l - 2) ^ 2 / (4 * (n - l - 1))))

lemma lovaszLocalOptimaBound_def (n l : ℝ) :
    lovaszLocalOptimaBound n l = 2 * Real.exp (-((n - 2 * l - 2) ^ 2 / (4 * (n - l - 1)))) := rfl

@[simp, grind =]
lemma lovaszLocalOptimaBound_apply (n l : ℝ) :
    lovaszLocalOptimaBound n l = 2 * Real.exp (-((n - 2 * l - 2) ^ 2 / (4 * (n - l - 1)))) := rfl

end LandscapeDefs

/-! ### Tabu search heuristic (Section 3, Algorithm 1) -/

section TabuSearchDefs

/-- Internal state of the Tabu Search heuristic (Algorithm 1) on `Fin n → ℝ`:
current binary vector `xCurr`, per-variable remaining tabu tenure `tenure`, and collected
satisficing solution list `collected`. -/
structure TabuState (n : ℕ) where
  /-- Current binary vector `x_*`. -/
  xCurr : Fin n → ℝ
  /-- Remaining tabu tenure of each variable (`0` means non-tabu). -/
  tenure : Fin n → ℕ
  /-- List of satisficing vectors accumulated during the search. -/
  collected : List (Fin n → ℝ)

/-- Set of variable indices currently eligible for a non-tabu one-flip move (`tenure i = 0`). -/
def nonTabuIndices {n : ℕ} (tenure : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ tenure i = 0

lemma nonTabuIndices_def {n : ℕ} (tenure : Fin n → ℕ) :
    nonTabuIndices tenure = Finset.univ.filter fun i ↦ tenure i = 0 := rfl

@[simp, grind =]
lemma mem_nonTabuIndices {n : ℕ} (tenure : Fin n → ℕ) (i : Fin n) :
    i ∈ nonTabuIndices tenure ↔ tenure i = 0 := by
  simp [nonTabuIndices]

/-- Minimum achievement function value achieved over a nonempty candidate index set `S`. -/
def minAFVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS fun i ↦ goalAF Q v (oneFlip xCurr i)

lemma minAFVal_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    minAFVal Q v xCurr S hS = S.inf' hS fun i ↦ goalAF Q v (oneFlip xCurr i) := rfl

/-- The subset of `S` attaining the minimum one-flip achievement function is nonempty. -/
lemma bestNonTabuCandidates_nonempty {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : GoalVariant) (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (S.filter fun i ↦ goalAF Q v (oneFlip xCurr i) = minAFVal Q v xCurr S hS).Nonempty := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ goalAF Q v (oneFlip xCurr i))
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmin.symm⟩⟩

/-- Best non-tabu variable index in `S` minimizing the one-flip achievement function (breaking ties
deterministically by smallest index). -/
noncomputable def bestNonTabuIndex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  (S.filter fun i ↦ goalAF Q v (oneFlip xCurr i) = minAFVal Q v xCurr S hS).min'
    (bestNonTabuCandidates_nonempty Q v xCurr S hS)

/-- `bestNonTabuIndex` always lies in the candidate set `S`. -/
theorem bestNonTabuIndex_mem {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    bestNonTabuIndex Q v xCurr S hS ∈ S :=
  (Finset.mem_filter.mp
    (Finset.min'_mem _ (bestNonTabuCandidates_nonempty Q v xCurr S hS))).1

/-- `bestNonTabuIndex` achieves the minimum one-flip achievement function over all `j ∈ S`. -/
theorem bestNonTabuIndex_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (xCurr : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) {j : Fin n} (hj : j ∈ S) :
    goalAF Q v (oneFlip xCurr (bestNonTabuIndex Q v xCurr S hS)) ≤
      goalAF Q v (oneFlip xCurr j) := by
  have hspec :
      goalAF Q v (oneFlip xCurr (bestNonTabuIndex Q v xCurr S hS)) = minAFVal Q v xCurr S hS :=
    (Finset.mem_filter.mp
      (Finset.min'_mem _ (bestNonTabuCandidates_nonempty Q v xCurr S hS))).2
  rw [hspec, minAFVal_def]
  exact Finset.inf'_le _ hj

/-- Update tabu tenures after flipping variable `iStar`: decrement existing positive tenures by `1`
and assign `maxTenure` to `iStar`. -/
def updateTenure {n : ℕ} (tenure : Fin n → ℕ) (iStar : Fin n) (maxTenure : ℕ) : Fin n → ℕ :=
  Function.update (fun j ↦ tenure j - 1) iStar maxTenure

lemma updateTenure_def {n : ℕ} (tenure : Fin n → ℕ) (iStar : Fin n) (maxTenure : ℕ) :
    updateTenure tenure iStar maxTenure =
      Function.update (fun j ↦ tenure j - 1) iStar maxTenure := rfl

@[simp, grind =]
lemma updateTenure_apply_self {n : ℕ} (tenure : Fin n → ℕ) (iStar : Fin n) (maxTenure : ℕ) :
    updateTenure tenure iStar maxTenure iStar = maxTenure := by
  simp [updateTenure]

@[simp, grind =]
lemma updateTenure_apply_of_ne {n : ℕ} (tenure : Fin n → ℕ) {iStar j : Fin n}
    (hij : j ≠ iStar) (maxTenure : ℕ) :
    updateTenure tenure iStar maxTenure j = tenure j - 1 := by
  simp [updateTenure, hij]

/-- One iteration of the Tabu Search while-loop (Algorithm 1, lines 231–244): select the best
non-tabu one-flip neighbor, update the tabu list, and record `x_*` whenever `AF(x_*) ≤ 0`. -/
noncomputable def tabuStep {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) (st : TabuState n) : TabuState n :=
  if hS : (nonTabuIndices st.tenure).Nonempty then
    let iStar := bestNonTabuIndex Q v st.xCurr (nonTabuIndices st.tenure) hS
    let xNext := oneFlip st.xCurr iStar
    let tenureNext := updateTenure st.tenure iStar maxTenure
    let collectedNext := if goalAF Q v xNext ≤ 0 then xNext :: st.collected else st.collected
    { xCurr := xNext, tenure := tenureNext, collected := collectedNext }
  else
    { st with tenure := fun j ↦ st.tenure j - 1 }

/-- `K`-step iteration of `tabuStep`. -/
noncomputable def tabuSearchLoop {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) : ℕ → TabuState n → TabuState n
  | 0, st => st
  | k + 1, st => tabuSearchLoop Q v maxTenure k (tabuStep Q v maxTenure st)

@[simp, grind =]
lemma tabuSearchLoop_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure : ℕ) (st : TabuState n) :
    tabuSearchLoop Q v maxTenure 0 st = st := rfl

@[simp, grind =]
lemma tabuSearchLoop_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure k : ℕ) (st : TabuState n) :
    tabuSearchLoop Q v maxTenure (k + 1) st =
      tabuSearchLoop Q v maxTenure k (tabuStep Q v maxTenure st) := rfl

/-- Complete Tabu Search heuristic (Algorithm 1, lines 224–248) starting from `xInit` with fixed
tabu tenure `maxTenure` and iteration budget `K`, returning the deduplicated `Finset` of collected
satisficing vectors. -/
noncomputable def tabuSearch {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure K : ℕ) (xInit : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  let := Classical.decEq (Fin n → ℝ)
  (tabuSearchLoop Q v maxTenure K
    { xCurr := xInit, tenure := 0, collected := [] }).collected.toFinset

lemma tabuSearch_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : GoalVariant)
    (maxTenure K : ℕ) (xInit : Fin n → ℝ) :
    tabuSearch Q v maxTenure K xInit =
      let := Classical.decEq (Fin n → ℝ)
      (tabuSearchLoop Q v maxTenure K
        { xCurr := xInit, tenure := 0, collected := [] }).collected.toFinset := rfl

end TabuSearchDefs

/-! ### Diversity metrics and multi-target extensions (Sections 4–5) -/

section DiversityAndMultiTarget

/-- Sum of pairwise Hamming distances `∑_{x ∈ S} ∑_{y ∈ S} hammingDist x y` over ordered pairs in
`S`. -/
noncomputable def orderedPairHammingSum {n : ℕ} (S : Finset (Fin n → ℝ)) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, hammingDist x y

lemma orderedPairHammingSum_def {n : ℕ} (S : Finset (Fin n → ℝ)) :
    orderedPairHammingSum S = ∑ x ∈ S, ∑ y ∈ S, hammingDist x y := rfl

/-- Mean Hamming distance `∑_{x ≠ y ∈ S} h(x, y) / (|S| (|S| - 1))` of a finite set `S` of
vectors in `ℝ^n` (Section 4, line 329). -/
noncomputable def meanHammingDist {n : ℕ} (S : Finset (Fin n → ℝ)) : ℝ :=
  (orderedPairHammingSum S : ℝ) / ((S.card : ℝ) * ((S.card : ℝ) - 1))

lemma meanHammingDist_def {n : ℕ} (S : Finset (Fin n → ℝ)) :
    meanHammingDist S =
      (orderedPairHammingSum S : ℝ) / ((S.card : ℝ) * ((S.card : ℝ) - 1)) := rfl

/-- Weighted multi-objective goal-seeking achievement function
`w₁ (xᵀ Q₁ x - t₁)^2 + w₂ (xᵀ Q₂ x - t₂)^2` (Section 5, line 364). -/
def weightedMultiGoalAF {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ)
    (t₁ t₂ w₁ w₂ : ℝ) (x : ι → ℝ) : ℝ :=
  w₁ * exactAF Q₁ t₁ x + w₂ * exactAF Q₂ t₂ x

lemma weightedMultiGoalAF_def {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ)
    (t₁ t₂ w₁ w₂ : ℝ) (x : ι → ℝ) :
    weightedMultiGoalAF Q₁ Q₂ t₁ t₂ w₁ w₂ x =
      w₁ * exactAF Q₁ t₁ x + w₂ * exactAF Q₂ t₂ x := rfl

@[simp, grind =]
lemma weightedMultiGoalAF_apply {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ)
    (t₁ t₂ w₁ w₂ : ℝ) (x : ι → ℝ) :
    weightedMultiGoalAF Q₁ Q₂ t₁ t₂ w₁ w₂ x =
      w₁ * exactAF Q₁ t₁ x + w₂ * exactAF Q₂ t₂ x := rfl

/-- Product achievement function `(xᵀ Q x - t₁)^2 (xᵀ Q x - t₂)^2` for disjunctive target
satisfaction `xᵀ Q x = t₁ ∨ xᵀ Q x = t₂` (Section 5, line 364). -/
def twoTargetExactAF {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (t₁ t₂ : ℝ) (x : ι → ℝ) : ℝ :=
  exactAF Q t₁ x * exactAF Q t₂ x

lemma twoTargetExactAF_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (t₁ t₂ : ℝ) (x : ι → ℝ) :
    twoTargetExactAF Q t₁ t₂ x = exactAF Q t₁ x * exactAF Q t₂ x := rfl

@[simp, grind =]
lemma twoTargetExactAF_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (t₁ t₂ : ℝ) (x : ι → ℝ) :
    twoTargetExactAF Q t₁ t₂ x = exactAF Q t₁ x * exactAF Q t₂ x := rfl

end DiversityAndMultiTarget

end Papers.arxiv_2103_12951
