module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Convex.StdSimplex
public import Papers.arxiv_2101_12146.EdgeCachingHitRate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constrained Linear Demand Prediction and Mean Prediction Special Case

This module formalizes normalized file request shares, temporal lag indexing over observation
windows, constrained least-squares linear demand prediction, convex and closed feasibility sets,
the equal-weight mean prediction special case, global minimizer existence, and the per-BS
`LP` and `MP` prediction operators from Section II.C, Algorithm 2, and Section IV of Navneet Garg
and Tharmalingam Ratnarajah, *"Low-complexity Rank-Efficient Tensor Completion For Prediction And
Online Wireless Edge Caching"* (`arXiv:2101.12146v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_12146.normalizedRequest`, `Papers.arxiv_2101_12146.lagTargetIndex`,
  `Papers.arxiv_2101_12146.lagRegressorIndex`, `Papers.arxiv_2101_12146.predictionLagIndex`,
  and `Papers.arxiv_2101_12146.extractPredictionLags`: normalized file request shares
  $\bar{D}_{fbj}$ and chronological window lag indices without subtraction truncation.
* `Papers.arxiv_2101_12146.linearPredictionEstimate`,
  `Papers.arxiv_2101_12146.linearPredictionLSObjective`,
  `Papers.arxiv_2101_12146.IsLinearPredictionFeasible`, and
  `Papers.arxiv_2101_12146.meanPredictionCoeffs`: order-$M$ linear demand predictor, convex
  least-squares objective, closed convex feasibility set, and mean coefficients $c_m = 1 / M$.
* `Papers.arxiv_2101_12146.IsLinearPredictionMinimizer`,
  `Papers.arxiv_2101_12146.IsSimplexPredictionMinimizer`,
  `Papers.arxiv_2101_12146.linearPredictionOperator`,
  `Papers.arxiv_2101_12146.simplexLinearPredictionOperator`, and
  `Papers.arxiv_2101_12146.meanPredictionOperator`: constrained least-squares and simplex
  minimizers and the `LP` and `MP` tensor-to-popularity operators.

## Source correspondence

* Section II.C (`newfile4TNSEreject.tex`, lines 448–480, Eq. (3) and Eq. (4a)–(4c)):
  `normalizedRequest`, `normalizedRequest_eq_sum_div`, `normalizedRequest_mem_stdSimplex`,
  `lagTargetIndex`, `lagRegressorIndex`, `lagRegressorIndex_add_lag_eq_lagTargetIndex`,
  `predictionLagIndex`, `extractPredictionLags`, `linearPredictionEstimate`,
  `linearPredictionLSObjective`, `continuous_linearPredictionLSObjective`,
  `convexOn_linearPredictionLSObjective`, `IsLinearPredictionFeasible`,
  `convex_isLinearPredictionFeasible`, `isClosed_isLinearPredictionFeasible`,
  `meanPredictionCoeffs`, `isLinearPredictionFeasible_meanPredictionCoeffs`.
* Section II.C (line 478), Algorithm 2 (`alg:ALGO2`, line 839), and Section IV (lines 871–872):
  `IsLinearPredictionMinimizer`, `exists_isLinearPredictionMinimizer_of_isCompact`,
  `IsSimplexPredictionMinimizer`, `exists_isSimplexPredictionMinimizer`, `optimalSimplexCoeffs`,
  `linearPredictionCoeffs`, `linearPredictionOperator`, `simplexLinearPredictionOperator`,
  `meanPredictionOperator`, `exists_periodic_requestTensor_lp_strictly_beats_mp`.

## Formalization Notes

* In Section II.C (`arXiv:2101.12146v3`, line 472), the mean-based special case is written
  $c_{bi} = 1 / d, \forall i = 1, \dots, d$, using $d$ (Section II.D's shift parameter) in place
  of the prediction order $M$ of Eq. (3) and Eq. (4a)–(4c);
  `not_isLinearPredictionFeasible_const_inv` and `exists_inv_shift_not_isLinearPredictionFeasible`
  show this violates Eq. (4c) whenever $M / d \ne 1$ (e.g. $M = 6, d = 1$ from Section IV), whereas
  `meanPredictionCoeffs` ($1 / M$) satisfies Eq. (4b)–(4c)
  (`isLinearPredictionFeasible_meanPredictionCoeffs`).
* In Section II.C (`arXiv:2101.12146v3`, lines 456, 465–466, and 470), Eq. (3), Eq. (4b)–(4c), and
  $\hat{\bar{D}}_{fb,t+1} = \sum_{m=1}^M c_{bm} \bar{D}_{fbm}$ write shorthand subscript $m$ for
  the $M$ most recent observations $t, t - 1, \dots, t - M + 1$ (`predictionLagIndex`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2101_12146

open Set Convexity

/-! ### Normalized File Request Shares -/

section NormalizedRequests
variable {F nBS τ : ℕ}

/-- Normalized file request share $\bar{D}_{fbj}$ for file `f` at base station `b` in slot `j`. -/
noncomputable def normalizedRequest (D : RequestTensor F nBS τ) (f : Fin F) (b : Fin nBS)
    (j : Fin τ) : ℝ :=
  recommendedFileDemand (requestTensorSlice D j) b f / totalBSDemand (requestTensorSlice D j) b
theorem normalizedRequest_def (D : RequestTensor F nBS τ) :
    normalizedRequest D = fun f b j ↦
      recommendedFileDemand (requestTensorSlice D j) b f /
        totalBSDemand (requestTensorSlice D j) b := by rfl
@[simp, grind =] theorem normalizedRequest_apply (D : RequestTensor F nBS τ) (f : Fin F)
    (b : Fin nBS) (j : Fin τ) :
    normalizedRequest D f b j =
      recommendedFileDemand (requestTensorSlice D j) b f /
        totalBSDemand (requestTensorSlice D j) b := by rfl

/-- Double-sum quotient formula $(\sum_i D_{ifbj}) / (\sum_{f', i} D_{if'bj})$ for
`normalizedRequest`. -/
theorem normalizedRequest_eq_sum_div (D : RequestTensor F nBS τ) (f : Fin F) (b : Fin nBS)
    (j : Fin τ) :
    normalizedRequest D f b j =
      (∑ i : Fin F, D i f b j) / (∑ f' : Fin F, ∑ i : Fin F, D i f' b j) := by
  rw [normalizedRequest_apply, recommendedFileDemand_apply, totalBSDemand_apply]
  simp only [requestTensorSlice_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun f' i ↦ D f' i b j)]

/-- When total base-station demand vanishes at `(b, j)`, `normalizedRequest` evaluates to `0`. -/
theorem normalizedRequest_eq_zero_of_totalBSDemand_eq_zero (D : RequestTensor F nBS τ)
    (f : Fin F) (b : Fin nBS) (j : Fin τ) (htot : totalBSDemand (requestTensorSlice D j) b = 0) :
    normalizedRequest D f b j = 0 := by rw [normalizedRequest_apply, htot, div_zero]

/-- Under a nonnegative request tensor, every normalized request share is nonnegative. -/
theorem normalizedRequest_nonneg {D : RequestTensor F nBS τ} (hD : IsNonnegRequestTensor D)
    (f : Fin F) (b : Fin nBS) (j : Fin τ) : 0 ≤ normalizedRequest D f b j := by
  have hSlice := hD.isNonnegSlotRequest j; rw [normalizedRequest_apply]
  exact div_nonneg (recommendedFileDemand_nonneg hSlice b f) (totalBSDemand_nonneg hSlice b)

/-- Under a nonnegative request tensor, every normalized request share is at most `1`. -/
theorem normalizedRequest_le_one {D : RequestTensor F nBS τ} (hD : IsNonnegRequestTensor D)
    (f : Fin F) (b : Fin nBS) (j : Fin τ) : normalizedRequest D f b j ≤ 1 := by
  have hSlice := hD.isNonnegSlotRequest j; rw [normalizedRequest_apply]
  by_cases htot : totalBSDemand (requestTensorSlice D j) b ≤ 0
  · rw [le_antisymm htot (totalBSDemand_nonneg hSlice b), div_zero]; exact zero_le_one
  · push Not at htot; rw [div_le_one htot, ← sum_recommendedFileDemand_eq_totalBSDemand]
    exact Finset.single_le_sum (fun f' _ ↦ recommendedFileDemand_nonneg hSlice b f')
      (Finset.mem_univ f)

/-- When total demand at `(b, j)` is positive, `normalizedRequest D · b j` sums to `1`. -/
theorem sum_normalizedRequest_eq_one (D : RequestTensor F nBS τ) (b : Fin nBS) (j : Fin τ)
    (hpos : 0 < totalBSDemand (requestTensorSlice D j) b) :
    (∑ f : Fin F, normalizedRequest D f b j) = 1 := by
  simp only [normalizedRequest_apply]
  rw [← Finset.sum_div, sum_recommendedFileDemand_eq_totalBSDemand, div_self (ne_of_gt hpos)]

/-- Under nonnegative `D` and positive demand at `(b, j)`, `fun f ↦ normalizedRequest D f b j`
lies in the standard simplex on `Fin F`. -/
theorem normalizedRequest_mem_stdSimplex {D : RequestTensor F nBS τ}
    (hD : IsNonnegRequestTensor D) (b : Fin nBS) (j : Fin τ)
    (hpos : 0 < totalBSDemand (requestTensorSlice D j) b) :
    (fun f ↦ normalizedRequest D f b j) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) :=
  StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun f ↦ normalizedRequest_nonneg hD f b j, sum_normalizedRequest_eq_one D b j hpos⟩

end NormalizedRequests

/-! ### Temporal Lag Indexing and Least-Squares Linear Prediction Model -/

section LagModel
variable {F nBS τ M : ℕ}

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a t)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Target window index representing slot $t - j$ in a window of length `τ` (`M < τ`). -/
def lagTargetIndex (hM : M < τ) (j : Fin (τ - M)) : Fin τ := ⟨τ - 1 - j.1, by omega⟩
theorem lagTargetIndex_def (hM : M < τ) :
    lagTargetIndex hM = fun j : Fin (τ - M) ↦ (⟨τ - 1 - j.1, by omega⟩ : Fin τ) := by rfl
@[simp, grind =] theorem lagTargetIndex_val (hM : M < τ) (j : Fin (τ - M)) :
    (lagTargetIndex hM j).1 = τ - 1 - j.1 := by rfl

/-- Regressor window index representing slot $t - j - (m + 1)$ in a window of length `τ`. -/
def lagRegressorIndex (hM : M < τ) (j : Fin (τ - M)) (m : Fin M) : Fin τ :=
  ⟨τ - 1 - j.1 - (m.1 + 1), by omega⟩
theorem lagRegressorIndex_def (hM : M < τ) :
    lagRegressorIndex hM =
      fun (j : Fin (τ - M)) (m : Fin M) ↦ (⟨τ - 1 - j.1 - (m.1 + 1), by omega⟩ : Fin τ) := by rfl
@[simp, grind =] theorem lagRegressorIndex_val (hM : M < τ) (j : Fin (τ - M)) (m : Fin M) :
    (lagRegressorIndex hM j m).1 = τ - 1 - j.1 - (m.1 + 1) := by rfl

/-- `lagRegressorIndex hM j m` precedes `lagTargetIndex hM j` by `m.1 + 1` slots without
natural-number subtraction truncation. -/
theorem lagRegressorIndex_add_lag_eq_lagTargetIndex (hM : M < τ) (j : Fin (τ - M)) (m : Fin M) :
    (lagRegressorIndex hM j m).1 + (m.1 + 1) = (lagTargetIndex hM j).1 := by
  simp only [lagRegressorIndex_val, lagTargetIndex_val]; omega

/-- Window index `τ - 1 - m.1` of the $(m.1 + 1)$-th most recent observation (`M ≤ τ`). -/
def predictionLagIndex (hM : M ≤ τ) (m : Fin M) : Fin τ := ⟨τ - 1 - m.1, by omega⟩
theorem predictionLagIndex_def (hM : M ≤ τ) :
    predictionLagIndex hM = fun m : Fin M ↦ (⟨τ - 1 - m.1, by omega⟩ : Fin τ) := by rfl
@[simp, grind =] theorem predictionLagIndex_val (hM : M ≤ τ) (m : Fin M) :
    (predictionLagIndex hM m).1 = τ - 1 - m.1 := by rfl

/-- Extraction of the `M` most recent normalized request shares at base station `b` from `D`. -/
noncomputable def extractPredictionLags (hM : M ≤ τ) (D : RequestTensor F nBS τ) (b : Fin nBS) :
    Fin F → Fin M → ℝ := fun f m ↦ normalizedRequest D f b (predictionLagIndex hM m)
theorem extractPredictionLags_def (hM : M ≤ τ) (D : RequestTensor F nBS τ) (b : Fin nBS) :
    extractPredictionLags hM D b =
      fun f m ↦ normalizedRequest D f b (predictionLagIndex hM m) := by rfl
@[simp, grind =] theorem extractPredictionLags_apply (hM : M ≤ τ) (D : RequestTensor F nBS τ)
    (b : Fin nBS) (f : Fin F) (m : Fin M) :
    extractPredictionLags hM D b f m = normalizedRequest D f b (predictionLagIndex hM m) := by rfl

/-- Under nonnegative `D` and positive demand on the `M` prediction lag slots at `b`, every column
of `extractPredictionLags` lies in the standard simplex on `Fin F`. -/
theorem extractPredictionLags_mem_stdSimplex (hM : M ≤ τ) {D : RequestTensor F nBS τ}
    (hD : IsNonnegRequestTensor D) (b : Fin nBS)
    (hpos : ∀ m : Fin M, 0 < totalBSDemand (requestTensorSlice D (predictionLagIndex hM m)) b)
    (m : Fin M) :
    (fun f ↦ extractPredictionLags hM D b f m) ∈
      range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) :=
  normalizedRequest_mem_stdSimplex hD b (predictionLagIndex hM m) (hpos m)

/-- Order-`M` linear demand prediction estimate $\sum_{m=1}^M c_m \bar{D}_{fm}$ for file `f`. -/
def linearPredictionEstimate (Dbar : Fin F → Fin M → ℝ) (c : Fin M → ℝ) (f : Fin F) : ℝ :=
  ∑ m : Fin M, c m * Dbar f m
theorem linearPredictionEstimate_def (Dbar : Fin F → Fin M → ℝ) (c : Fin M → ℝ) :
    linearPredictionEstimate Dbar c = fun f ↦ ∑ m : Fin M, c m * Dbar f m := by rfl
@[simp, grind =] theorem linearPredictionEstimate_apply (Dbar : Fin F → Fin M → ℝ)
    (c : Fin M → ℝ) (f : Fin F) :
    linearPredictionEstimate Dbar c f = ∑ m : Fin M, c m * Dbar f m := by rfl

/-- Least-squares fitting objective over a window of length `τ` (`M < τ`) for coefficients `c`. -/
def linearPredictionLSObjective (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ f : Fin F, ∑ j : Fin (τ - M),
    (Dbar f (lagTargetIndex hM j) - ∑ m : Fin M, Dbar f (lagRegressorIndex hM j m) * c m) ^ 2
theorem linearPredictionLSObjective_def (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ) :
    linearPredictionLSObjective hM Dbar = fun c ↦
      ∑ f : Fin F, ∑ j : Fin (τ - M),
        (Dbar f (lagTargetIndex hM j) -
          ∑ m : Fin M, Dbar f (lagRegressorIndex hM j m) * c m) ^ 2 := by rfl
@[simp, grind =] theorem linearPredictionLSObjective_apply (hM : M < τ)
    (Dbar : Fin F → Fin τ → ℝ) (c : Fin M → ℝ) :
    linearPredictionLSObjective hM Dbar c = ∑ f : Fin F, ∑ j : Fin (τ - M),
      (Dbar f (lagTargetIndex hM j) - ∑ m : Fin M, Dbar f (lagRegressorIndex hM j m) * c m) ^ 2 :=
  by rfl

/-- Identity between `linearPredictionLSObjective` and the sum of squared absolute residuals. -/
theorem linearPredictionLSObjective_eq_sum_abs_sq (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ)
    (c : Fin M → ℝ) :
    linearPredictionLSObjective hM Dbar c = ∑ f : Fin F, ∑ j : Fin (τ - M),
      |Dbar f (lagTargetIndex hM j) - ∑ m : Fin M, Dbar f (lagRegressorIndex hM j m) * c m| ^ 2 :=
  by simp_rw [linearPredictionLSObjective_apply, sq_abs]

/-- The least-squares linear prediction objective is nonnegative for all coefficients `c`. -/
theorem linearPredictionLSObjective_nonneg (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ)
    (c : Fin M → ℝ) : 0 ≤ linearPredictionLSObjective hM Dbar c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Continuity of `linearPredictionLSObjective hM Dbar` as a polynomial function of `c`. -/
theorem continuous_linearPredictionLSObjective (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ) :
    Continuous (linearPredictionLSObjective hM Dbar) := by
  rw [linearPredictionLSObjective_def]
  refine continuous_finset_sum_aux .univ fun f _ ↦
    continuous_finset_sum_aux .univ fun j _ ↦ Continuous.pow (continuous_const.sub
      (continuous_finset_sum_aux .univ fun m _ ↦ continuous_const.mul (continuous_apply m))) 2

private lemma sq_affine_combo_le (y : ℝ) (w u v : Fin M → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (y - ∑ m : Fin M, w m * (a * u m + b * v m)) ^ 2 ≤
      a * (y - ∑ m : Fin M, w m * u m) ^ 2 + b * (y - ∑ m : Fin M, w m * v m) ^ 2 := by
  set ru : ℝ := y - ∑ m : Fin M, w m * u m; set rv : ℝ := y - ∑ m : Fin M, w m * v m
  have hsum : (∑ m : Fin M, w m * (a * u m + b * v m)) =
      a * (∑ m : Fin M, w m * u m) + b * (∑ m : Fin M, w m * v m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcomb : y - ∑ m : Fin M, w m * (a * u m + b * v m) = a * ru + b * rv := by
    rw [hsum]; dsimp [ru, rv]
    calc y - (a * ∑ m : Fin M, w m * u m + b * ∑ m : Fin M, w m * v m)
      _ = (a + b) * y - (a * ∑ m : Fin M, w m * u m + b * ∑ m : Fin M, w m * v m) := by
          rw [hab, one_mul]
      _ = a * (y - ∑ m : Fin M, w m * u m) + b * (y - ∑ m : Fin M, w m * v m) := by ring
  have hdiff : a * ru ^ 2 + b * rv ^ 2 - (a * ru + b * rv) ^ 2 = a * b * (ru - rv) ^ 2 := by
    calc a * ru ^ 2 + b * rv ^ 2 - (a * ru + b * rv) ^ 2
      _ = (a + b) * (a * ru ^ 2 + b * rv ^ 2) - (a * ru + b * rv) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (ru - rv) ^ 2 := by ring
  rw [hcomb]; linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (ru - rv))]

/-- Convexity of `linearPredictionLSObjective hM Dbar` over `Fin M → ℝ`. -/
theorem convexOn_linearPredictionLSObjective (hM : M < τ) (Dbar : Fin F → Fin τ → ℝ) :
    ConvexOn ℝ univ (linearPredictionLSObjective hM Dbar) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [linearPredictionLSObjective_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ sq_affine_combo_le (Dbar f (lagTargetIndex hM j))
    (fun m ↦ Dbar f (lagRegressorIndex hM j m)) u v ha hb hab

end LagModel

/-! ### Constrained Least-Squares Feasibility and Mean Prediction Special Case -/

section FeasibilityAndMeanPrediction
variable {F M : ℕ}

/-- Feasibility predicate requiring that `linearPredictionEstimate Dbar c` is entrywise
nonnegative and sums to `1` across files. -/
def IsLinearPredictionFeasible (Dbar : Fin F → Fin M → ℝ) (c : Fin M → ℝ) : Prop :=
  (∀ f : Fin F, 0 ≤ linearPredictionEstimate Dbar c f) ∧
    (∑ f : Fin F, linearPredictionEstimate Dbar c f) = 1
theorem isLinearPredictionFeasible_def (Dbar : Fin F → Fin M → ℝ) (c : Fin M → ℝ) :
    IsLinearPredictionFeasible Dbar c = ((∀ f : Fin F, 0 ≤ linearPredictionEstimate Dbar c f) ∧
      (∑ f : Fin F, linearPredictionEstimate Dbar c f) = 1) := by rfl
@[simp, grind =] theorem isLinearPredictionFeasible_iff {Dbar : Fin F → Fin M → ℝ}
    {c : Fin M → ℝ} : IsLinearPredictionFeasible Dbar c ↔
      (∀ f : Fin F, 0 ≤ linearPredictionEstimate Dbar c f) ∧
        (∑ f : Fin F, linearPredictionEstimate Dbar c f) = 1 := by rfl

/-- `linearPredictionEstimate Dbar c` lies in the standard simplex on `Fin F` iff
`IsLinearPredictionFeasible Dbar c` holds. -/
theorem linearPredictionEstimate_mem_stdSimplex {Dbar : Fin F → Fin M → ℝ} {c : Fin M → ℝ} :
    linearPredictionEstimate Dbar c ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) ↔
      IsLinearPredictionFeasible Dbar c := StdSimplex.mem_range_toFun_comp_weights_iff

/-- Under `IsLinearPredictionFeasible Dbar c`, every predicted file share is at most `1`. -/
theorem linearPredictionEstimate_le_one {Dbar : Fin F → Fin M → ℝ} {c : Fin M → ℝ}
    (h : IsLinearPredictionFeasible Dbar c) (f : Fin F) : linearPredictionEstimate Dbar c f ≤ 1 :=
  h.2 ▸ Finset.single_le_sum (fun f' _ ↦ h.1 f') (Finset.mem_univ f)

private lemma linearPredictionEstimate_combo (Dbar : Fin F → Fin M → ℝ) (u v : Fin M → ℝ)
    (a b : ℝ) (f : Fin F) : linearPredictionEstimate Dbar (a • u + b • v) f =
      a * linearPredictionEstimate Dbar u f + b * linearPredictionEstimate Dbar v f := by
  simp only [linearPredictionEstimate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The set of feasible linear prediction coefficient vectors is convex. -/
theorem convex_isLinearPredictionFeasible (Dbar : Fin F → Fin M → ℝ) :
    Convex ℝ {c : Fin M → ℝ | IsLinearPredictionFeasible Dbar c} := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun f ↦ linearPredictionEstimate_combo Dbar u v a b f ▸
    add_nonneg (mul_nonneg ha (hu.1 f)) (mul_nonneg hb (hv.1 f)), ?_⟩
  simp_rw [linearPredictionEstimate_combo, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one]; exact hab

/-- The set of feasible linear prediction coefficient vectors is closed in `Fin M → ℝ`. -/
theorem isClosed_isLinearPredictionFeasible (Dbar : Fin F → Fin M → ℝ) :
    IsClosed {c : Fin M → ℝ | IsLinearPredictionFeasible Dbar c} := by
  have hCont : ∀ f : Fin F, Continuous fun c : Fin M → ℝ ↦ linearPredictionEstimate Dbar c f :=
    fun f ↦ continuous_finset_sum_aux Finset.univ fun m _ ↦
      (continuous_apply m).mul continuous_const
  have hEq : {c : Fin M → ℝ | IsLinearPredictionFeasible Dbar c} =
      (⋂ f : Fin F, {c : Fin M → ℝ | 0 ≤ linearPredictionEstimate Dbar c f}) ∩
        {c : Fin M → ℝ | (∑ f : Fin F, linearPredictionEstimate Dbar c f) = 1} := by
    ext c; simp [isLinearPredictionFeasible_iff]
  rw [hEq]; exact IsClosed.inter (isClosed_iInter fun f ↦ isClosed_le continuous_const (hCont f))
    (isClosed_eq (continuous_finset_sum_aux Finset.univ fun f _ ↦ hCont f) continuous_const)

/-- If every lagged column of `Dbar` belongs to the standard simplex on `Fin F` and `c` belongs to
the standard simplex on `Fin M`, then `IsLinearPredictionFeasible Dbar c` holds. -/
theorem isLinearPredictionFeasible_of_mem_stdSimplex {Dbar : Fin F → Fin M → ℝ} {c : Fin M → ℝ}
    (hD : ∀ m : Fin M, (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights))
    (hc : c ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights)) :
    IsLinearPredictionFeasible Dbar c := by
  rcases StdSimplex.mem_range_toFun_comp_weights_iff.mp hc with ⟨hc0, hc1⟩
  refine ⟨fun f ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc0 m)
    ((StdSimplex.mem_range_toFun_comp_weights_iff.mp (hD m)).1 f), ?_⟩
  simp only [linearPredictionEstimate_apply]; rw [Finset.sum_comm]
  calc (∑ m : Fin M, ∑ f : Fin F, c m * Dbar f m)
    _ = ∑ m : Fin M, c m * (∑ f : Fin F, Dbar f m) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ m : Fin M, c m := Finset.sum_congr rfl fun m _ ↦ by
        rw [(StdSimplex.mem_range_toFun_comp_weights_iff.mp (hD m)).2, mul_one]
    _ = 1 := hc1

/-- Equal-weight mean prediction coefficients $c_m = 1 / M$ for order-`M` temporal averaging. -/
noncomputable def meanPredictionCoeffs (M : ℕ) : Fin M → ℝ := fun _ ↦ (1 : ℝ) / (M : ℝ)
theorem meanPredictionCoeffs_def (M : ℕ) :
    meanPredictionCoeffs M = fun _ ↦ (1 : ℝ) / (M : ℝ) := by rfl
@[simp, grind =] theorem meanPredictionCoeffs_apply (M : ℕ) (m : Fin M) :
    meanPredictionCoeffs M m = (1 : ℝ) / (M : ℝ) := by rfl

/-- For `[NeZero M]`, `meanPredictionCoeffs M` belongs to the standard simplex on `Fin M`. -/
theorem meanPredictionCoeffs_mem_stdSimplex (M : ℕ) [NeZero M] :
    meanPredictionCoeffs M ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun _ ↦ by simp, ?_⟩
  simp only [meanPredictionCoeffs_apply, one_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hM

/-- For `[NeZero M]`, if every lagged column of `Dbar` lies in the standard simplex on `Fin F`,
then `meanPredictionCoeffs M` satisfies `IsLinearPredictionFeasible Dbar`. -/
theorem isLinearPredictionFeasible_meanPredictionCoeffs [NeZero M] {Dbar : Fin F → Fin M → ℝ}
    (hD : ∀ m : Fin M, (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights)) :
    IsLinearPredictionFeasible Dbar (meanPredictionCoeffs M) :=
  isLinearPredictionFeasible_of_mem_stdSimplex hD (meanPredictionCoeffs_mem_stdSimplex M)

/-- When every lagged column of `Dbar` lies in the standard simplex on `Fin F`, constant weights
`fun _ : Fin M ↦ 1 / d` yield predicted file-share sum `M / d`. -/
theorem sum_linearPredictionEstimate_const_inv (d : ℕ) {Dbar : Fin F → Fin M → ℝ}
    (hD : ∀ m : Fin M, (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights)) :
    (∑ f : Fin F, linearPredictionEstimate Dbar (fun _ : Fin M ↦ (1 : ℝ) / (d : ℝ)) f) =
      (M : ℝ) / (d : ℝ) := by
  simp only [linearPredictionEstimate_apply]
  rw [Finset.sum_comm]
  calc (∑ m : Fin M, ∑ f : Fin F, ((1 : ℝ) / (d : ℝ)) * Dbar f m)
    _ = ∑ m : Fin M, ((1 : ℝ) / (d : ℝ)) * ∑ f : Fin F, Dbar f m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ _m : Fin M, (1 : ℝ) / (d : ℝ) := Finset.sum_congr rfl fun m _ ↦ by
        rw [(StdSimplex.mem_range_toFun_comp_weights_iff.mp (hD m)).2, mul_one]
    _ = (M : ℝ) / (d : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Constant weights `fun _ : Fin M ↦ 1 / d` fail `IsLinearPredictionFeasible` whenever
`(M : ℝ) / (d : ℝ) ≠ 1`. -/
theorem not_isLinearPredictionFeasible_const_inv (d : ℕ) {Dbar : Fin F → Fin M → ℝ}
    (hD : ∀ m : Fin M, (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights))
    (hMd : (M : ℝ) / (d : ℝ) ≠ 1) :
    ¬ IsLinearPredictionFeasible Dbar (fun _ : Fin M ↦ (1 : ℝ) / (d : ℝ)) := by
  intro hFeas
  exact hMd ((sum_linearPredictionEstimate_const_inv d hD).symm.trans hFeas.2)

/-- Concrete Section IV parameter witness (`F = 2`, `M = 6`, `d = 1`) showing that the literal
mean-prediction formula `c_m = 1 / d` fails Eq. (4c) feasibility (`sum = 6 ≠ 1`), whereas
`meanPredictionCoeffs 6` (`1 / 6`) is feasible. -/
theorem exists_inv_shift_not_isLinearPredictionFeasible :
    ∃ Dbar : Fin 2 → Fin 6 → ℝ,
      (∀ m : Fin 6, (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin 2) ↦ ⇑t.weights)) ∧
      ¬ IsLinearPredictionFeasible Dbar (fun _ : Fin 6 ↦ (1 : ℝ) / (1 : ℕ)) ∧
      IsLinearPredictionFeasible Dbar (meanPredictionCoeffs 6) := by
  let Dbar : Fin 2 → Fin 6 → ℝ := fun f _ ↦ if f = 0 then 1 else 0
  have hD : ∀ m : Fin 6,
      (fun f ↦ Dbar f m) ∈ range (fun t : StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) := fun _ ↦
    StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun f ↦ by dsimp [Dbar]; split_ifs <;> norm_num, by simp [Dbar]⟩
  exact ⟨Dbar, hD, not_isLinearPredictionFeasible_const_inv 1 hD (by norm_num),
    isLinearPredictionFeasible_meanPredictionCoeffs hD⟩

end FeasibilityAndMeanPrediction

/-! ### Constrained Least-Squares Minimizers and the `LP` and `MP` Operators -/

section MinimizersAndOperators
variable {F nBS τ M : ℕ}

/-- Global optimality predicate for constrained least-squares linear prediction minimizing
`linearPredictionLSObjective hM DbarFull` over `IsLinearPredictionFeasible DbarLag`. -/
def IsLinearPredictionMinimizer (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ)
    (DbarLag : Fin F → Fin M → ℝ) (c : Fin M → ℝ) : Prop :=
  IsLinearPredictionFeasible DbarLag c ∧
    ∀ c' : Fin M → ℝ, IsLinearPredictionFeasible DbarLag c' →
      linearPredictionLSObjective hM DbarFull c ≤ linearPredictionLSObjective hM DbarFull c'
theorem isLinearPredictionMinimizer_def (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ)
    (DbarLag : Fin F → Fin M → ℝ) (c : Fin M → ℝ) :
    IsLinearPredictionMinimizer hM DbarFull DbarLag c =
      (IsLinearPredictionFeasible DbarLag c ∧
        ∀ c' : Fin M → ℝ, IsLinearPredictionFeasible DbarLag c' →
          linearPredictionLSObjective hM DbarFull c ≤
            linearPredictionLSObjective hM DbarFull c') := by rfl
@[simp, grind =] theorem isLinearPredictionMinimizer_iff {hM : M < τ}
    {DbarFull : Fin F → Fin τ → ℝ} {DbarLag : Fin F → Fin M → ℝ} {c : Fin M → ℝ} :
    IsLinearPredictionMinimizer hM DbarFull DbarLag c ↔
      IsLinearPredictionFeasible DbarLag c ∧
        ∀ c' : Fin M → ℝ, IsLinearPredictionFeasible DbarLag c' →
          linearPredictionLSObjective hM DbarFull c ≤
            linearPredictionLSObjective hM DbarFull c' := by rfl

/-- Existence of a global constrained least-squares linear prediction minimizer whenever the
feasible coefficient set is compact and nonempty. -/
theorem exists_isLinearPredictionMinimizer_of_isCompact (hM : M < τ)
    (DbarFull : Fin F → Fin τ → ℝ) {DbarLag : Fin F → Fin M → ℝ}
    (hComp : IsCompact {c : Fin M → ℝ | IsLinearPredictionFeasible DbarLag c})
    (hNe : {c : Fin M → ℝ | IsLinearPredictionFeasible DbarLag c}.Nonempty) :
    ∃ c : Fin M → ℝ, IsLinearPredictionMinimizer hM DbarFull DbarLag c :=
  let ⟨c, hcMem, hcMin⟩ := hComp.exists_isMinOn hNe
    (continuous_linearPredictionLSObjective hM DbarFull).continuousOn
  ⟨c, hcMem, fun c' hc' ↦ isMinOn_iff.mp hcMin c' hc'⟩

/-- When `linearPredictionEstimate DbarLag` is injective (full column rank), the constrained
least-squares feasible set `{c | IsLinearPredictionFeasible DbarLag c}` is compact. -/
theorem isCompact_isLinearPredictionFeasible_of_injective {DbarLag : Fin F → Fin M → ℝ}
    (hinj : Function.Injective (linearPredictionEstimate DbarLag)) :
    IsCompact {c : Fin M → ℝ | IsLinearPredictionFeasible DbarLag c} := by
  let L : (Fin M → ℝ) →ₗ[ℝ] (Fin F → ℝ) :=
    { toFun := linearPredictionEstimate DbarLag
      map_add' := fun u v ↦ funext fun f ↦ by
        simpa using linearPredictionEstimate_combo DbarLag u v 1 1 f
      map_smul' := fun a u ↦ funext fun f ↦ by
        simpa using linearPredictionEstimate_combo DbarLag u 0 a 0 f }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L hker
  let K : Set (Fin F → ℝ) := Set.univ.pi fun _ : Fin F ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgK : IsCompact (g '' K) := hK.image g.continuous_of_finiteDimensional
  refine hgK.of_isClosed_subset (isClosed_isLinearPredictionFeasible DbarLag) fun c hc ↦ ?_
  refine ⟨L c, fun f _ ↦ ⟨hc.1 f, linearPredictionEstimate_le_one hc f⟩, ?_⟩
  exact congrFun (congrArg DFunLike.coe hg) c

/-- When `linearPredictionEstimate DbarLag` is injective and the feasible set is nonempty, a
global constrained least-squares linear prediction minimizer exists unconditionally. -/
theorem exists_isLinearPredictionMinimizer_of_injective (hM : M < τ)
    (DbarFull : Fin F → Fin τ → ℝ) {DbarLag : Fin F → Fin M → ℝ}
    (hinj : Function.Injective (linearPredictionEstimate DbarLag))
    (hNe : {c : Fin M → ℝ | IsLinearPredictionFeasible DbarLag c}.Nonempty) :
    ∃ c : Fin M → ℝ, IsLinearPredictionMinimizer hM DbarFull DbarLag c :=
  exists_isLinearPredictionMinimizer_of_isCompact hM DbarFull
    (isCompact_isLinearPredictionFeasible_of_injective hinj) hNe

/-- Global optimality predicate minimizing `linearPredictionLSObjective hM DbarFull` over
coefficient vectors in the standard simplex on `Fin M`. -/
def IsSimplexPredictionMinimizer (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ)
    (c : Fin M → ℝ) : Prop :=
  c ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) ∧
    ∀ c' ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights),
      linearPredictionLSObjective hM DbarFull c ≤ linearPredictionLSObjective hM DbarFull c'
theorem isSimplexPredictionMinimizer_def (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ)
    (c : Fin M → ℝ) :
    IsSimplexPredictionMinimizer hM DbarFull c =
      (c ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) ∧
        ∀ c' ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights),
          linearPredictionLSObjective hM DbarFull c ≤
            linearPredictionLSObjective hM DbarFull c') := by rfl
@[simp, grind =] theorem isSimplexPredictionMinimizer_iff {hM : M < τ}
    {DbarFull : Fin F → Fin τ → ℝ} {c : Fin M → ℝ} :
    IsSimplexPredictionMinimizer hM DbarFull c ↔
      c ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) ∧
        ∀ c' ∈ range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights),
          linearPredictionLSObjective hM DbarFull c ≤
            linearPredictionLSObjective hM DbarFull c' := by rfl

/-- Unconditional existence of a standard-simplex least-squares minimizer for `[NeZero M]`. -/
theorem exists_isSimplexPredictionMinimizer [NeZero M] (hM : M < τ)
    (DbarFull : Fin F → Fin τ → ℝ) : ∃ c, IsSimplexPredictionMinimizer hM DbarFull c :=
  have hComp : IsCompact (range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights)) :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin M)).continuous
  let ⟨c, hcMem, hcMin⟩ := hComp.exists_isMinOn
    ⟨meanPredictionCoeffs M, meanPredictionCoeffs_mem_stdSimplex M⟩
    (continuous_linearPredictionLSObjective hM DbarFull).continuousOn
  ⟨c, hcMem, fun c' hc' ↦ isMinOn_iff.mp hcMin c' hc'⟩

/-- Every simplex prediction minimizer satisfies `IsLinearPredictionFeasible DbarLag` when the
lagged columns of `DbarLag` belong to the standard simplex on `Fin F`. -/
theorem IsSimplexPredictionMinimizer.isLinearPredictionFeasible {hM : M < τ}
    {DbarFull : Fin F → Fin τ → ℝ} {DbarLag : Fin F → Fin M → ℝ} {c : Fin M → ℝ}
    (hc : IsSimplexPredictionMinimizer hM DbarFull c)
    (hD : ∀ m, (fun f ↦ DbarLag f m) ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights)) :
    IsLinearPredictionFeasible DbarLag c :=
  isLinearPredictionFeasible_of_mem_stdSimplex hD hc.1

/-- For `[NeZero M]`, every simplex prediction minimizer achieves least-squares fitting error at
most that of equal-weight `meanPredictionCoeffs M`. -/
theorem IsSimplexPredictionMinimizer.le_meanPredictionCoeffs [NeZero M] {hM : M < τ}
    {DbarFull : Fin F → Fin τ → ℝ} {c : Fin M → ℝ}
    (hc : IsSimplexPredictionMinimizer hM DbarFull c) :
    linearPredictionLSObjective hM DbarFull c ≤
      linearPredictionLSObjective hM DbarFull (meanPredictionCoeffs M) :=
  hc.2 (meanPredictionCoeffs M) (meanPredictionCoeffs_mem_stdSimplex M)

/-- Optimal standard-simplex prediction coefficient vector for `[NeZero M]`. -/
noncomputable def optimalSimplexCoeffs [NeZero M] (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ) :
    Fin M → ℝ := Classical.choose (exists_isSimplexPredictionMinimizer hM DbarFull)
theorem optimalSimplexCoeffs_def [NeZero M] (hM : M < τ) (DbarFull : Fin F → Fin τ → ℝ) :
    optimalSimplexCoeffs hM DbarFull =
      Classical.choose (exists_isSimplexPredictionMinimizer hM DbarFull) := by rfl
@[simp, grind =] theorem optimalSimplexCoeffs_apply [NeZero M] (hM : M < τ)
    (DbarFull : Fin F → Fin τ → ℝ) (m : Fin M) :
    optimalSimplexCoeffs hM DbarFull m =
      Classical.choose (exists_isSimplexPredictionMinimizer hM DbarFull) m := by rfl

/-- `optimalSimplexCoeffs hM DbarFull` satisfies `IsSimplexPredictionMinimizer`. -/
theorem isSimplexPredictionMinimizer_optimalSimplexCoeffs [NeZero M] (hM : M < τ)
    (DbarFull : Fin F → Fin τ → ℝ) :
    IsSimplexPredictionMinimizer hM DbarFull (optimalSimplexCoeffs hM DbarFull) :=
  Classical.choose_spec (exists_isSimplexPredictionMinimizer hM DbarFull)

/-- Selected linear prediction coefficients at base station `b` for tensor `X`: chooses an exact
constrained minimizer when one exists, otherwise `optimalSimplexCoeffs` when `0 < M`,
and `0` when `M = 0`. -/
noncomputable def linearPredictionCoeffs (hM : M < τ) (X : RequestTensor F nBS τ) (b : Fin nBS) :
    Fin M → ℝ :=
  have := Classical.propDecidable (∃ c, IsLinearPredictionMinimizer hM
    (fun f j ↦ normalizedRequest X f b j) (extractPredictionLags hM.le X b) c)
  if h : ∃ c, IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
      (extractPredictionLags hM.le X b) c then Classical.choose h
  else if hM0 : 0 < M then
    have : NeZero M := ⟨Nat.ne_of_gt hM0⟩
    optimalSimplexCoeffs hM (fun f j ↦ normalizedRequest X f b j)
  else 0
theorem linearPredictionCoeffs_def (hM : M < τ) (X : RequestTensor F nBS τ) (b : Fin nBS) :
    linearPredictionCoeffs hM X b =
      (have := Classical.propDecidable (∃ c, IsLinearPredictionMinimizer hM
        (fun f j ↦ normalizedRequest X f b j) (extractPredictionLags hM.le X b) c)
      if h : ∃ c, IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
          (extractPredictionLags hM.le X b) c then Classical.choose h
      else if hM0 : 0 < M then
        have : NeZero M := ⟨Nat.ne_of_gt hM0⟩
        optimalSimplexCoeffs hM (fun f j ↦ normalizedRequest X f b j)
      else 0) := by rfl

/-- When a constrained minimizer exists at `b`, `linearPredictionCoeffs` selects it. -/
theorem linearPredictionCoeffs_of_exists (hM : M < τ) (X : RequestTensor F nBS τ) (b : Fin nBS)
    (hex : ∃ c, IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
      (extractPredictionLags hM.le X b) c) :
    linearPredictionCoeffs hM X b = Classical.choose hex := by
  rw [linearPredictionCoeffs_def]; simp only [dite_eq_left_of_eq_true (eq_true hex)]

/-- Linear prediction operator `LP` mapping `X` to predicted file popularity profiles. -/
noncomputable def linearPredictionOperator (hM : M < τ) (X : RequestTensor F nBS τ) (b : Fin nBS)
    (f : Fin F) : ℝ :=
  linearPredictionEstimate (extractPredictionLags hM.le X b) (linearPredictionCoeffs hM X b) f
theorem linearPredictionOperator_def (hM : M < τ) (X : RequestTensor F nBS τ) :
    linearPredictionOperator hM X = fun b f ↦ linearPredictionEstimate
      (extractPredictionLags hM.le X b) (linearPredictionCoeffs hM X b) f := by rfl
@[simp, grind =] theorem linearPredictionOperator_apply (hM : M < τ) (X : RequestTensor F nBS τ)
    (b : Fin nBS) (f : Fin F) : linearPredictionOperator hM X b f = linearPredictionEstimate
      (extractPredictionLags hM.le X b) (linearPredictionCoeffs hM X b) f := by rfl

/-- Simplex-constrained linear prediction operator using `optimalSimplexCoeffs`. -/
noncomputable def simplexLinearPredictionOperator [NeZero M] (hM : M < τ)
    (X : RequestTensor F nBS τ) (b : Fin nBS) (f : Fin F) : ℝ :=
  linearPredictionEstimate (extractPredictionLags hM.le X b)
    (optimalSimplexCoeffs hM (fun f' j ↦ normalizedRequest X f' b j)) f
theorem simplexLinearPredictionOperator_def [NeZero M] (hM : M < τ) (X : RequestTensor F nBS τ) :
    simplexLinearPredictionOperator hM X = fun b f ↦ linearPredictionEstimate
      (extractPredictionLags hM.le X b)
      (optimalSimplexCoeffs hM (fun f' j ↦ normalizedRequest X f' b j)) f := by rfl
@[simp, grind =] theorem simplexLinearPredictionOperator_apply [NeZero M] (hM : M < τ)
    (X : RequestTensor F nBS τ) (b : Fin nBS) (f : Fin F) :
    simplexLinearPredictionOperator hM X b f = linearPredictionEstimate
      (extractPredictionLags hM.le X b)
      (optimalSimplexCoeffs hM (fun f' j ↦ normalizedRequest X f' b j)) f := by rfl

/-- Mean prediction operator `MP` using equal-weight `meanPredictionCoeffs M`. -/
noncomputable def meanPredictionOperator (hM : M ≤ τ) (X : RequestTensor F nBS τ) (b : Fin nBS)
    (f : Fin F) : ℝ :=
  linearPredictionEstimate (extractPredictionLags hM X b) (meanPredictionCoeffs M) f
theorem meanPredictionOperator_def (hM : M ≤ τ) (X : RequestTensor F nBS τ) :
    meanPredictionOperator hM X = fun b f ↦
      linearPredictionEstimate (extractPredictionLags hM X b) (meanPredictionCoeffs M) f := by rfl
@[simp, grind =] theorem meanPredictionOperator_apply (hM : M ≤ τ) (X : RequestTensor F nBS τ)
    (b : Fin nBS) (f : Fin F) :
    meanPredictionOperator hM X b f =
      linearPredictionEstimate (extractPredictionLags hM X b) (meanPredictionCoeffs M) f := by rfl

/-- Whenever the constrained least-squares problem admits a minimizer at base station `b`,
`linearPredictionCoeffs hM X b` attains the minimum and `linearPredictionOperator hM X b` lies in
the standard simplex on `Fin F`. -/
theorem linearPredictionOperator_optimal_of_exists_minimizer (hM : M < τ)
    (X : RequestTensor F nBS τ) (b : Fin nBS)
    (hex : ∃ c, IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
      (extractPredictionLags hM.le X b) c) :
    IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
        (extractPredictionLags hM.le X b) (linearPredictionCoeffs hM X b) ∧
      linearPredictionOperator hM X b ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) :=
  let hmin := linearPredictionCoeffs_of_exists hM X b hex ▸ Classical.choose_spec hex
  ⟨hmin, linearPredictionEstimate_mem_stdSimplex.mpr hmin.1⟩

/-- Unconditionally for `[NeZero M]`, under nonnegative `X` and positive slot demands on the `M`
prediction lags at `b`, `linearPredictionOperator hM X b` lies in the standard simplex on `Fin F`
and `linearPredictionCoeffs hM X b` achieves objective at most `meanPredictionCoeffs M`. -/
theorem linearPredictionOperator_mem_stdSimplex_and_le_mean [NeZero M] (hM : M < τ)
    {X : RequestTensor F nBS τ} (hX : IsNonnegRequestTensor X) (b : Fin nBS)
    (hpos : ∀ m : Fin M,
      0 < totalBSDemand (requestTensorSlice X (predictionLagIndex hM.le m)) b) :
    linearPredictionOperator hM X b ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) ∧
      linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j)
          (linearPredictionCoeffs hM X b) ≤
        linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j)
          (meanPredictionCoeffs M) := by
  classical
  have hLag := extractPredictionLags_mem_stdSimplex hM.le hX b hpos
  by_cases hex : ∃ c, IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
      (extractPredictionLags hM.le X b) c
  · have hopt := linearPredictionOperator_optimal_of_exists_minimizer hM X b hex
    exact ⟨hopt.2, hopt.1.2 (meanPredictionCoeffs M)
      (isLinearPredictionFeasible_meanPredictionCoeffs hLag)⟩
  · have hM0 : 0 < M := NeZero.pos M
    have hcoe : linearPredictionCoeffs hM X b =
        optimalSimplexCoeffs hM (fun f j ↦ normalizedRequest X f b j) := by
      rw [linearPredictionCoeffs_def]
      simp only [dite_eq_right_of_eq_false (eq_false hex), dite_eq_left_of_eq_true (eq_true hM0)]
    have hsimp := isSimplexPredictionMinimizer_optimalSimplexCoeffs hM
      (fun f j ↦ normalizedRequest X f b j)
    exact ⟨linearPredictionEstimate_mem_stdSimplex.mpr (hcoe ▸ hsimp.isLinearPredictionFeasible
      hLag), hcoe ▸ hsimp.le_meanPredictionCoeffs⟩

/-- For `[NeZero M]`, under nonnegative `X` and positive demands on the `M` prediction lags at
`b`, both `simplexLinearPredictionOperator hM X b` and `meanPredictionOperator hM.le X b` lie in
the standard simplex on `Fin F`, and `optimalSimplexCoeffs` achieves least-squares error at most
`meanPredictionCoeffs M`. -/
theorem simplex_and_meanPredictionOperator_spec [NeZero M] (hM : M < τ)
    {X : RequestTensor F nBS τ} (hX : IsNonnegRequestTensor X) (b : Fin nBS)
    (hpos : ∀ m : Fin M,
      0 < totalBSDemand (requestTensorSlice X (predictionLagIndex hM.le m)) b) :
    simplexLinearPredictionOperator hM X b ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) ∧
      meanPredictionOperator hM.le X b ∈ range (fun t : StdSimplex ℝ (Fin F) ↦ ⇑t.weights) ∧
      linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j)
          (optimalSimplexCoeffs hM (fun f j ↦ normalizedRequest X f b j)) ≤
        linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j)
          (meanPredictionCoeffs M) :=
  let hLag := extractPredictionLags_mem_stdSimplex hM.le hX b hpos
  let hsimp := isSimplexPredictionMinimizer_optimalSimplexCoeffs hM
    (fun f j ↦ normalizedRequest X f b j)
  ⟨linearPredictionEstimate_mem_stdSimplex.mpr (hsimp.isLinearPredictionFeasible hLag),
    linearPredictionEstimate_mem_stdSimplex.mpr (isLinearPredictionFeasible_meanPredictionCoeffs
      hLag), hsimp.le_meanPredictionCoeffs⟩

/-- Non-vacuity and strict separation witness on a fourth-order multi-cell tensor (`F = 2`,
`nBS = 2`, `τ = 4`, `M = 2`): `X` is entrywise nonnegative with positive slot demand at every base
station and slot, admits a global constrained least-squares minimizer with zero fitting error, and
`LP` strictly outperforms equal-weight `MP` (`0 < 1`). -/
theorem exists_periodic_requestTensor_lp_strictly_beats_mp :
    ∃ X : RequestTensor 2 2 4, IsNonnegRequestTensor X ∧
      (∀ b : Fin 2, ∀ j : Fin 4, 0 < totalBSDemand (requestTensorSlice X j) b) ∧
      (∀ b : Fin 2,
        (∃ c : Fin 2 → ℝ, IsLinearPredictionMinimizer (by decide : 2 < 4)
          (fun f j ↦ normalizedRequest X f b j) (extractPredictionLags (by decide : 2 ≤ 4) X b)
          c) ∧
        linearPredictionOperator (by decide : 2 < 4) X b ∈
          range (fun t : StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) ∧
        linearPredictionLSObjective (by decide : 2 < 4) (fun f j ↦ normalizedRequest X f b j)
          (linearPredictionCoeffs (by decide : 2 < 4) X b) = 0 ∧
        linearPredictionLSObjective (by decide : 2 < 4) (fun f j ↦ normalizedRequest X f b j)
          (meanPredictionCoeffs 2) = 1) := by
  let hM : 2 < 4 := by decide
  let X : RequestTensor 2 2 4 :=
    fun i f _ j ↦ if i = 0 ∧ ((j.1 % 2 = 0 ∧ f = 0) ∨ (j.1 % 2 = 1 ∧ f = 1)) then 1 else 0
  have hNonneg : IsNonnegRequestTensor X := isNonnegRequestTensor_iff.mpr fun i f b j ↦ by
    dsimp [X]; split_ifs <;> norm_num
  have hTot : ∀ b j, totalBSDemand (requestTensorSlice X j) b = 1 := fun b j ↦ by
    rw [totalBSDemand_apply]; simp only [requestTensorSlice_apply, Fin.sum_univ_two]
    fin_cases j <;> norm_num [X]
  have hNorm : ∀ b f : Fin 2, ∀ j : Fin 4, normalizedRequest X f b j =
      if (j.1 % 2 = 0 ∧ f = 0) ∨ (j.1 % 2 = 1 ∧ f = 1) then 1 else 0 := fun b f j ↦ by
    rw [normalizedRequest_apply, hTot b j, div_one, recommendedFileDemand_apply]
    simp only [requestTensorSlice_apply, Fin.sum_univ_two]; fin_cases f <;> fin_cases j <;>
      norm_num [X]
  refine ⟨X, hNonneg, fun b j ↦ by rw [hTot b j]; exact zero_lt_one, fun b ↦ ?_⟩
  let cStar : Fin 2 → ℝ := ![0, 1]
  have hcSimp : cStar ∈ range (fun t : StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) :=
    StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun m ↦ by fin_cases m <;> norm_num [cStar], by simp [Fin.sum_univ_two, cStar]⟩
  have hcFeas := isLinearPredictionFeasible_of_mem_stdSimplex
    (extractPredictionLags_mem_stdSimplex hM.le hNonneg b
      fun m ↦ by rw [hTot]; exact zero_lt_one) hcSimp
  have hc0 : linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j) cStar = 0 := by
    rw [linearPredictionLSObjective_apply]
    change (∑ f : Fin 2, ∑ j : Fin 2, (normalizedRequest X f b (lagTargetIndex hM j) -
      ∑ m : Fin 2, normalizedRequest X f b (lagRegressorIndex hM j m) * cStar m) ^ 2) = 0
    simp only [hNorm b, Fin.sum_univ_two, lagTargetIndex_val, lagRegressorIndex_val, cStar]
    norm_num
  have hcMin : IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest X f b j)
      (extractPredictionLags hM.le X b) cStar :=
    ⟨hcFeas, fun c' _ ↦ hc0.symm ▸ linearPredictionLSObjective_nonneg hM _ c'⟩
  have hOpt := linearPredictionOperator_optimal_of_exists_minimizer hM X b ⟨cStar, hcMin⟩
  have hMean : linearPredictionLSObjective hM (fun f j ↦ normalizedRequest X f b j)
      (meanPredictionCoeffs 2) = 1 := by
    rw [linearPredictionLSObjective_apply]
    change (∑ f : Fin 2, ∑ j : Fin 2, (normalizedRequest X f b (lagTargetIndex hM j) -
      ∑ m : Fin 2, normalizedRequest X f b (lagRegressorIndex hM j m) *
        meanPredictionCoeffs 2 m) ^ 2) = 1
    simp only [hNorm b, Fin.sum_univ_two, lagTargetIndex_val, lagRegressorIndex_val,
      meanPredictionCoeffs_apply]; norm_num
  exact ⟨⟨cStar, hcMin⟩, hOpt.2, le_antisymm (hc0 ▸ hOpt.1.2 cStar hcFeas)
    (linearPredictionLSObjective_nonneg hM _ _), hMean⟩

end MinimizersAndOperators

end Papers.arxiv_2101_12146
