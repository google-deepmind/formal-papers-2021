module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2111_06281.ConcaveDuality

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.EReal.BigOperators

/-!
# Iteratively Reweighted `ℓ¹`-Minimization for Flexible Sparsity Regularization

Formalization of Section 6 of Ghilli, Lorenz, and Resmerita,
*Nonconvex flexible sparsity regularization: theory and monotone numerical schemes*
(`arXiv:2111.06281v1`).

We work in finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin N)` with a continuous linear
forward operator `A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y` into a real Hilbert space `Y`,
regularization parameter `α > 0`, shift `ε ≥ 0`, and coordinate penalties `φ : Fin N → ℝ → ℝ`.

## Main declarations

- **Objective, surrogate, and weighted `ℓ¹` subproblem**:
  `Papers.arxiv_2111_06281.irl1Obj`, `Papers.arxiv_2111_06281.irl1Surrogate`,
  `Papers.arxiv_2111_06281.weightedL1Obj`, `Papers.arxiv_2111_06281.IsWeightedL1Min`,
  `Papers.arxiv_2111_06281.exists_isWeightedL1Min`,
  `Papers.arxiv_2111_06281.IsIRL1Seq`.
- **Absolute-value subdifferential and Fermat optimality**:
  `Papers.arxiv_2111_06281.absSubdiff`, `Papers.arxiv_2111_06281.mem_absSubdiff_iff`,
  `Papers.arxiv_2111_06281.absSubdiff_closed_graph`,
  `Papers.arxiv_2111_06281.exists_absSubdiff_optimality_of_isWeightedL1Min`.
- **Bregman distance and monotone descent**:
  `Papers.arxiv_2111_06281.bregmanConv`, `Papers.arxiv_2111_06281.bregmanNegSubdiff`,
  `Papers.arxiv_2111_06281.bregmanNegSubdiff_eq_subgradBregmanDiv`,
  `Papers.arxiv_2111_06281.bregmanNegSubdiff_nonneg`,
  `Papers.arxiv_2111_06281.irl1_descent`.
- **Sequential consistency and Clarke stationarity**:
  `Papers.arxiv_2111_06281.IsSeqConsistentOn`,
  `Papers.arxiv_2111_06281.isSeqConsistentOn_of_strongConvexOn`,
  `Papers.arxiv_2111_06281.not_isSeqConsistentOn_zero`,
  `Papers.arxiv_2111_06281.IsClarkeStationary`,
  `Papers.arxiv_2111_06281.isClarkeStationary_of_isLocalMin`,
  `Papers.arxiv_2111_06281.isClarkeStationary_irl1Obj_of_kkt`.
- **Convergence and stationarity of cluster points**:
  `Papers.arxiv_2111_06281.irl1_bounded`,
  `Papers.arxiv_2111_06281.irl1_tendsto_step_zero`,
  `Papers.arxiv_2111_06281.irl1_exists_clusterPt`,
  `Papers.arxiv_2111_06281.irl1_isClarkeStationary_of_clusterPt`.
- **Concrete penalty families and 2D witness**:
  `Papers.arxiv_2111_06281.isSeqConsistentOn_neg_rpow`,
  `Papers.arxiv_2111_06281.isSeqConsistentOn_neg_log_rpow`,
  `Papers.arxiv_2111_06281.irl1_witness_2d_exists_stationary_clusterPt`.

## Source correspondence

Read against `Arxiv2.tex` (`arXiv:2111.06281v1`, Section 6):

- `\label{1-section}`,
  `\label{shifted}`: `irl1Surrogate`, `weightedL1Obj`, `IsWeightedL1Min`, `exists_isWeightedL1Min`,
  `irl1Obj`, `IsIRL1Seq`.
- `\label{objective_mon}`, `\label{long}`:
  `exists_absSubdiff_optimality_of_isWeightedL1Min`, `bregmanNegSubdiff`, `irl1_descent`.
- `\label{consistent}`: `IsSeqConsistentOn`, `isSeqConsistentOn_of_strongConvexOn`,
  `not_isSeqConsistentOn_zero`.
- Clarke subdifferential & stationarity: `IsClarkeStationary`, `isClarkeStationary_of_isLocalMin`,
  `isClarkeStationary_irl1Obj_of_kkt`.
- Convergence proposition: `irl1_bounded`, `irl1_tendsto_step_zero`,
  `irl1_exists_clusterPt`, `irl1_isClarkeStationary_of_clusterPt`.
- Remark on sequential consistency of power and log-power penalties:
  `isSeqConsistentOn_neg_rpow`, `isSeqConsistentOn_neg_log_rpow`.

## Formalization Notes

1. **Sequential consistency criterion (lines 1284–1285)**: the cited sufficient condition
   stating that a convex, lower semicontinuous, Fréchet differentiable function with uniformly
   continuous derivative on bounded sets is sequentially consistent is false without strict or
   uniform convexity (for instance, `g ≡ 0` has identically zero Bregman distance; formalized in
   `not_isSeqConsistentOn_zero`). Strong convexity on bounded closed intervals `[a, b]`
   (`isSeqConsistentOn_of_strongConvexOn`) yields sequential consistency and applies directly to
   `-t^p` and `-log(t^p + 1)` for `p ∈ (0, 1)` on `[ε, L]` with `0 < ε ≤ L`
   (`isSeqConsistentOn_neg_rpow`, `isSeqConsistentOn_neg_log_rpow`). Note that the linear
   boundary case `p = 1` in `t^p` fails sequential consistency.
2. **Case 2 in the proof of `x^{n+1} - x^n → 0` (lines 1338–1345)**: when `x_k^{n+1} = 0`
   infinitely often, the source argument establishes `x_k^{n_j + 1} - x_k^{n_j} → 0` only along the
   zero subsequence `(n_j)`. The full-sequence limit `x_k^{n+1} - x_k^n → 0` nevertheless holds
   by combining the pointwise bound
   `|x_k^{n+1} - x_k^n| ≤ max ||x_k^{n+1}| - |x_k^n|| |(x_k^{n+1} - x_k^n) * ξ_k^{n+1}|`
   (using `|ξ_k^{n+1}| = 1` whenever `x_k^{n+1} ≠ 0`) with the strict positivity of `φ_k'` on
   `(0, ∞)` forced by concavity and coercivity (`deriv_pos_of_concaveOn_tendsto_atTop`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_06281

/-! ### Absolute-value subdifferential -/

/-- The convex subdifferential `∂(|·|)(t)` of the real absolute value at `t : ℝ`, consisting of all
`ξ : ℝ` with `|ξ| ≤ 1` and `ξ * t = |t|`. -/
def absSubdiff (t : ℝ) : Set ℝ := {ξ : ℝ | |ξ| ≤ 1 ∧ ξ * t = |t|}

theorem absSubdiff_def (t : ℝ) : absSubdiff t = {ξ : ℝ | |ξ| ≤ 1 ∧ ξ * t = |t|} := rfl

@[simp]
theorem mem_absSubdiff_iff {t ξ : ℝ} : ξ ∈ absSubdiff t ↔ |ξ| ≤ 1 ∧ ξ * t = |t| := Iff.rfl

/-- Subgradient inequality for `absSubdiff`: if `ξ ∈ ∂(|·|)(t)`, then `ξ * u ≤ |u|` for all `u`. -/
theorem mul_le_abs_of_mem_absSubdiff {t ξ : ℝ} (hξ : ξ ∈ absSubdiff t) (u : ℝ) :
    ξ * u ≤ |u| := by
  calc ξ * u ≤ |ξ * u| := le_abs_self _
    _ = |ξ| * |u| := abs_mul ξ u
    _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hξ.1 (abs_nonneg u)
    _ = |u| := one_mul _

/-- Equivalent convex-subdifferential characterization: `ξ ∈ absSubdiff t` iff
`|t| + ξ * (u - t) ≤ |u|` for all `u : ℝ`. -/
theorem mem_absSubdiff_iff_subgradient {t ξ : ℝ} :
    ξ ∈ absSubdiff t ↔ ∀ u : ℝ, |t| + ξ * (u - t) ≤ |u| := by
  constructor
  · intro hξ u
    have hu := mul_le_abs_of_mem_absSubdiff hξ u
    have ht := hξ.2
    linarith
  · intro h
    have h0 := h 0
    simp only [abs_zero, zero_sub, mul_neg] at h0
    have h2 := h (2 * t)
    have h2abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2abs] at h2
    have hxt : ξ * t = |t| := by linarith
    have h1 := h (t + 1)
    have hm1 := h (t - 1)
    have hle1 : ξ ≤ 1 := by
      have habs : |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
      linarith
    have hge1 : -1 ≤ ξ := by
      have habs : |t - 1| ≤ |t| + 1 := by simpa using abs_sub t 1
      linarith
    exact ⟨abs_le.2 ⟨hge1, hle1⟩, hxt⟩

/-- At a positive argument `t > 0`, `ξ ∈ absSubdiff t` forces `ξ = 1`. -/
theorem eq_one_of_mem_absSubdiff_of_pos {t ξ : ℝ} (ht : 0 < t) (hξ : ξ ∈ absSubdiff t) :
    ξ = 1 := by
  have h := hξ.2
  rw [abs_of_pos ht] at h
  exact mul_right_cancel₀ ht.ne' (by linarith)

/-- At a negative argument `t < 0`, `ξ ∈ absSubdiff t` forces `ξ = -1`. -/
theorem eq_neg_one_of_mem_absSubdiff_of_neg {t ξ : ℝ} (ht : t < 0) (hξ : ξ ∈ absSubdiff t) :
    ξ = -1 := by
  have h := hξ.2
  rw [abs_of_neg ht] at h
  exact mul_right_cancel₀ ht.ne (by linarith)

/-- At any nonzero argument `t ≠ 0`, every `ξ ∈ absSubdiff t` satisfies `|ξ| = 1`. -/
theorem abs_eq_one_of_mem_absSubdiff_of_ne_zero {t ξ : ℝ} (ht : t ≠ 0) (hξ : ξ ∈ absSubdiff t) :
    |ξ| = 1 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [eq_neg_one_of_mem_absSubdiff_of_neg hneg hξ]; norm_num
  · rw [eq_one_of_mem_absSubdiff_of_pos hpos hξ]; norm_num

/-- Closed-graph property of `absSubdiff`: if `t_n → t`, `ξ_n → ξ`, and `ξ_n ∈ absSubdiff (t_n)`
for all `n`, then `ξ ∈ absSubdiff t`. -/
theorem absSubdiff_closed_graph {t ξ : ℕ → ℝ} {t₀ ξ₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    (hmem : ∀ n, ξ n ∈ absSubdiff (t n)) : ξ₀ ∈ absSubdiff t₀ := by
  refine ⟨le_of_tendsto hξ.abs (Eventually.of_forall fun n ↦ (hmem n).1), ?_⟩
  exact tendsto_nhds_unique ((hξ.mul ht).congr fun n ↦ (hmem n).2) ht.abs

/-! ### Objective, surrogate, weighted `ℓ¹` subproblem, and IRL1 sequences -/

section ObjectiveAndSubproblem

variable {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Shifted nonconvex flexible-sparsity objective:
`F(x) = (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑ k, φ k (|x k| + ε)`. -/
def irl1Obj (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * ∑ k : Fin N, φ k (|x k| + ε)

theorem irl1Obj_def (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    irl1Obj φ A y α ε x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * ∑ k : Fin N, φ k (|x k| + ε) := rfl

/-- Alternating-minimization surrogate functional:
`G(x, s) = (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑ k, (s k * (|x k| + ε) - φ_k^⊕(s k))` in `EReal`. -/
def irl1Surrogate (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) (s : Fin N → ℝ) : EReal :=
  (((1 / 2 : ℝ) * ‖A x - y‖ ^ 2 : ℝ) : EReal) +
    (α : EReal) * ∑ k : Fin N,
      ((((s k * (|x k| + ε) : ℝ) : EReal) - concaveConj (fun r ↦ (φ k r : EReal)) (s k)))

theorem irl1Surrogate_def (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) (s : Fin N → ℝ) :
    irl1Surrogate φ A y α ε x s =
      (((1 / 2 : ℝ) * ‖A x - y‖ ^ 2 : ℝ) : EReal) +
        (α : EReal) * ∑ k : Fin N,
          ((((s k * (|x k| + ε) : ℝ) : EReal) - concaveConj (fun r ↦ (φ k r : EReal)) (s k))) :=
  rfl

private lemma ereal_coe_mul_le_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) {b c : EReal} (hbc : b ≤ c) :
    (a : EReal) * b ≤ (a : EReal) * c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · cases b <;> cases c
    · simp
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · simp [EReal.coe_mul_bot_of_pos ha_pos]
    · simp at hbc
    · rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hbc) ha_pos.le
    · simp [EReal.coe_mul_top_of_pos ha_pos]
    · simp at hbc
    · simp at hbc
    · simp [EReal.coe_mul_top_of_pos ha_pos]

/-- Surrogate majorization property: for `α ≥ 0` and `ε ≥ 0`,
`(irl1Obj φ A y α ε x : EReal) ≤ irl1Surrogate φ A y α ε x s` for every `x` and `s`. -/
theorem irl1Obj_le_irl1Surrogate (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin N)) (s : Fin N → ℝ) :
    (irl1Obj φ A y α ε x : EReal) ≤ irl1Surrogate φ A y α ε x s := by
  rw [irl1Obj_def, irl1Surrogate_def, EReal.coe_add]
  refine add_le_add le_rfl ?_
  rw [EReal.coe_mul]
  refine ereal_coe_mul_le_mul_of_nonneg hα ?_
  rw [EReal.coe_finsetSum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle := le_sub_concaveConj_coe (φ k) (add_nonneg (abs_nonneg (x k)) hε) (s k)
  simpa [mul_comm] using hle

/-- Surrogate exactness at supergradients: if each `φ k` is concave and nondecreasing on `[0, ∞)`
and `s k ∈ superdiffReal (φ k) (|x k| + ε)` for all `k`, then
`irl1Surrogate φ A y α ε x s = (irl1Obj φ A y α ε x : EReal)`. -/
theorem irl1Surrogate_eq_irl1Obj_of_mem_superdiffReal {φ : Fin N → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (φ k)) (hmono : ∀ k, MonotoneOn (φ k) (Ici 0))
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y) {α ε : ℝ} (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin N)} {s : Fin N → ℝ}
    (hs : ∀ k, s k ∈ superdiffReal (φ k) (|x k| + ε)) :
    irl1Surrogate φ A y α ε x s = (irl1Obj φ A y α ε x : EReal) := by
  rw [irl1Obj_def, irl1Surrogate_def, EReal.coe_add]
  congr 1
  rw [EReal.coe_mul]
  congr 1
  have hsum : ∑ k : Fin N,
      (((s k * (|x k| + ε) : ℝ) : EReal) - concaveConj (fun r ↦ (φ k r : EReal)) (s k)) =
      ∑ k : Fin N, (φ k (|x k| + ε) : EReal) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj := concaveConj_coe_eq_of_mem_superdiffReal (hconc k) (hmono k)
      (add_nonneg (abs_nonneg (x k)) hε) (hs k)
    rw [hconj, ← EReal.coe_sub]
    congr 1; ring
  rw [hsum, EReal.coe_finsetSum]

/-- Weighted `ℓ¹` convex subproblem objective:
`x ↦ (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑ k, s k * |x k|`. -/
def weightedL1Obj (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α : ℝ) (s : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * ∑ k : Fin N, s k * |x k|

theorem weightedL1Obj_def (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α : ℝ) (s : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    weightedL1Obj A y α s x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * ∑ k : Fin N, s k * |x k| := rfl

/-- Predicate asserting that `x` globally minimizes `weightedL1Obj A y α s`. -/
def IsWeightedL1Min (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α : ℝ) (s : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  IsMinOn (weightedL1Obj A y α s) Set.univ x

theorem isWeightedL1Min_iff (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α : ℝ) (s : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsWeightedL1Min A y α s x ↔
      ∀ z : EuclideanSpace ℝ (Fin N), weightedL1Obj A y α s x ≤ weightedL1Obj A y α s z := by
  simp [IsWeightedL1Min, isMinOn_univ_iff]

/-- Continuity of `weightedL1Obj A y α s`. -/
theorem continuous_weightedL1Obj (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α : ℝ) (s : Fin N → ℝ) : Continuous (weightedL1Obj A y α s) := by
  unfold weightedL1Obj
  refine (continuous_const.mul ((A.continuous.sub continuous_const).norm.pow 2)).add ?_
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
  exact continuous_const.mul ((EuclideanSpace.proj k).continuous.abs)

/-- Existence of a global minimizer of the weighted `ℓ¹` subproblem
whenever `α > 0` and every weight satisfies `s k > 0`. -/
theorem exists_isWeightedL1Min (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) {s : Fin N → ℝ} (hs : ∀ k, 0 < s k) :
    ∃ x : EuclideanSpace ℝ (Fin N), IsWeightedL1Min A y α s x := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, (isWeightedL1Min_iff _ _ _ _ _).2 fun z ↦ ?_⟩
    have hz : z = 0 := by ext k; exact Fin.elim0 k
    rw [hz]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let sMin : ℝ := Finset.univ.inf' hne s
  have hsMin_pos : 0 < sMin := (Finset.lt_inf'_iff hne).2 fun k _ ↦ hs k
  let c₀ : ℝ := weightedL1Obj A y α s 0
  let R : ℝ := max 1 (c₀ / (α * sMin))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
    isCompact_closedBall 0 R
  have hneBall : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x, _, hx_min⟩ :=
    hcomp.exists_isMinOn hneBall (continuous_weightedL1Obj A y α s).continuousOn
  refine ⟨x, (isWeightedL1Min_iff _ _ _ _ _).2 fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  · exact hx_min hz
  · have hnorm_gt : R < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hnorm_le_sum : ‖z‖ ≤ ∑ k : Fin N, |z k| := by
      have hsq : ‖z‖ ^ 2 ≤ (∑ k : Fin N, |z k|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin N, ‖z k‖ ^ 2 = |z k| ^ 2 := fun k ↦ by rw [Real.norm_eq_abs]
        simp_rw [hterm]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (z k)
      have hsum_nonneg : 0 ≤ ∑ k : Fin N, |z k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (z k)
      nlinarith [norm_nonneg z]
    have hsum_ge : sMin * ‖z‖ ≤ ∑ k : Fin N, s k * |z k| := by
      calc sMin * ‖z‖ ≤ sMin * ∑ k : Fin N, |z k| :=
            mul_le_mul_of_nonneg_left hnorm_le_sum hsMin_pos.le
        _ = ∑ k : Fin N, sMin * |z k| := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin N, s k * |z k| := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le s (Finset.mem_univ k)) (abs_nonneg (z k))
    have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall 0 R :=
      Metric.mem_closedBall_self hR_pos.le
    have hx_le_c0 : weightedL1Obj A y α s x ≤ c₀ := hx_min h0_mem
    have hc0_le : c₀ ≤ α * (sMin * ‖z‖) := by
      have hR_ge : c₀ / (α * sMin) ≤ R := le_max_right _ _
      have hαs : 0 < α * sMin := mul_pos hα hsMin_pos
      have h1 : c₀ ≤ R * (α * sMin) := (div_le_iff₀ hαs).1 hR_ge
      nlinarith
    have hz_ge : α * (sMin * ‖z‖) ≤ weightedL1Obj A y α s z := by
      rw [weightedL1Obj_def]
      have hquad : 0 ≤ (1 / 2 : ℝ) * ‖A z - y‖ ^ 2 := by positivity
      have hpen : α * (sMin * ‖z‖) ≤ α * ∑ k : Fin N, s k * |z k| :=
        mul_le_mul_of_nonneg_left hsum_ge hα.le
      linarith
    exact hx_le_c0.trans (hc0_le.trans hz_ge)

/-- First-order Fermat optimality condition for a global minimizer `x` of the
weighted `ℓ¹` convex subproblem `weightedL1Obj A y α s`, proved directly via one-sided coordinate
directional derivatives. -/
theorem exists_absSubdiff_optimality_of_isWeightedL1Min [CompleteSpace Y]
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α : ℝ} (hα : 0 ≤ α)
    {s : Fin N → ℝ} (hs : ∀ k, 0 ≤ s k) {x : EuclideanSpace ℝ (Fin N)}
    (hmin : IsWeightedL1Min A y α s x) :
    ∃ ξ : Fin N → ℝ, (∀ k, ξ k ∈ absSubdiff (x k)) ∧
      ∀ k, (A.adjoint (A x - y)) k + α * s k * ξ k = 0 := by
  have hcoord : ∀ k : Fin N, ∀ d : ℝ,
      0 ≤ (A.adjoint (A x - y)) k * d +
        α * s k * (if 0 < x k then d else if x k < 0 then -d else |d|) := by
    intro k d
    let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k (1 : ℝ)
    let r : Y := A x - y
    have hinner : ⟪r, A e⟫_ℝ = (A.adjoint r) k := by
      rw [← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]
      simp
    have hstep : ∀ t : ℝ, 0 < t →
        0 ≤ (A.adjoint r) k * d + (1 / 2 : ℝ) * t * (d ^ 2 * ‖A e‖ ^ 2) +
          α * s k * ((|x k + t * d| - |x k|) / t) := by
      intro t ht
      let z : EuclideanSpace ℝ (Fin N) := x + (t * d) • e
      have hle : weightedL1Obj A y α s x ≤ weightedL1Obj A y α s z :=
        (isWeightedL1Min_iff _ _ _ _ _).1 hmin z
      have hAz : A z - y = r + (t * d) • A e := by
        simp only [z, r, map_add, map_smul]; abel
      have hnorm : (1 / 2 : ℝ) * ‖A z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖r‖ ^ 2 =
          (t * d) * (A.adjoint r) k + (1 / 2 : ℝ) * (t * d) ^ 2 * ‖A e‖ ^ 2 := by
        rw [hAz, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hinner]
        have hsq : |t * d| ^ 2 = (t * d) ^ 2 := sq_abs _
        rw [mul_pow, hsq]; ring
      have hsum : ∑ j : Fin N, s j * |z j| - ∑ j : Fin N, s j * |x j| =
          s k * (|x k + t * d| - |x k|) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · have hzk : z k = x k + t * d := by simp [z, e]
          rw [hzk]; ring
        · intro j _ hjk
          have hzj : z j = x j := by simp [z, e, hjk]
          rw [hzj, sub_self]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hdiff : 0 ≤ weightedL1Obj A y α s z - weightedL1Obj A y α s x := sub_nonneg.2 hle
      rw [weightedL1Obj_def, weightedL1Obj_def] at hdiff
      have hdiff' : 0 ≤ ((1 / 2 : ℝ) * ‖A z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖r‖ ^ 2) +
          α * (∑ j : Fin N, s j * |z j| - ∑ j : Fin N, s j * |x j|) := by
        dsimp only [r]; linarith
      rw [hnorm, hsum] at hdiff'
      have hdiv := div_nonneg hdiff' ht.le
      have halg : (((t * d) * (A.adjoint r) k + (1 / 2 : ℝ) * (t * d) ^ 2 * ‖A e‖ ^ 2) +
          α * (s k * (|x k + t * d| - |x k|))) / t =
          (A.adjoint r) k * d + (1 / 2 : ℝ) * t * (d ^ 2 * ‖A e‖ ^ 2) +
          α * s k * ((|x k + t * d| - |x k|) / t) := by
        field_simp [ht.ne']
      rwa [halg] at hdiv
    have hlim_abs : Tendsto (fun t : ℝ ↦ (|x k + t * d| - |x k|) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (if 0 < x k then d else if x k < 0 then -d else |d|)) := by
      split_ifs with hpos hneg
      · refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsGT (div_pos hpos (add_pos_of_nonneg_of_pos (abs_nonneg d)
          zero_lt_one))] with t ⟨ht0, htb⟩
        have hxt : 0 < x k + t * d := by
          have h2 : t * (|d| + 1) < x k := (lt_div_iff₀ (by positivity)).1 htb
          have h3 : -(t * |d|) ≤ t * d := by
            have := neg_abs_le d; nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
          nlinarith
        rw [abs_of_pos hxt, abs_of_pos hpos]; field_simp [ht0.ne']; ring
      · refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsGT (div_pos (neg_pos.2 hneg)
          (add_pos_of_nonneg_of_pos (abs_nonneg d) zero_lt_one))] with t ⟨ht0, htb⟩
        have hxt : x k + t * d < 0 := by
          have h2 : t * (|d| + 1) < -x k := (lt_div_iff₀ (by positivity)).1 htb
          have h3 : t * d ≤ t * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) ht0.le
          linarith
        rw [abs_of_neg hxt, abs_of_neg hneg]; field_simp [ht0.ne']; ring
      · have hx0 : x k = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        rw [hx0, zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos ht]; field_simp [ht.ne']
    have hlim_all : Tendsto (fun t : ℝ ↦
        (A.adjoint r) k * d + (1 / 2 : ℝ) * t * (d ^ 2 * ‖A e‖ ^ 2) +
          α * s k * ((|x k + t * d| - |x k|) / t)) (𝓝[>] (0 : ℝ))
        (𝓝 ((A.adjoint r) k * d + 0 +
          α * s k * (if 0 < x k then d else if x k < 0 then -d else |d|))) := by
      have ht0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (d ^ 2 * ‖A e‖ ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (d ^ 2 * ‖A e‖ ^ 2)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.add ht0).add (tendsto_const_nhds.mul hlim_abs)
    have hge := ge_of_tendsto hlim_all (eventually_nhdsWithin_of_forall fun t ht ↦ hstep t ht)
    simpa [r] using hge
  choose ξ hξ_mem hξ_eq using fun k : Fin N ↦ show ∃ ξ : ℝ, ξ ∈ absSubdiff (x k) ∧
      (A.adjoint (A x - y)) k + α * s k * ξ = 0 by
    let g : ℝ := (A.adjoint (A x - y)) k
    by_cases hpos : 0 < x k
    · refine ⟨1, ⟨by norm_num, by rw [one_mul, abs_of_pos hpos]⟩, ?_⟩
      have h1 := hcoord k 1; have hm1 := hcoord k (-1)
      simp only [hpos, ↓reduceIte, mul_one, mul_neg] at h1 hm1; linarith
    · by_cases hneg : x k < 0
      · refine ⟨-1, ⟨by norm_num, by rw [neg_one_mul, abs_of_neg hneg]⟩, ?_⟩
        have h1 := hcoord k 1; have hm1 := hcoord k (-1)
        simp only [hpos, hneg, ↓reduceIte, mul_one, mul_neg, neg_neg] at h1 hm1; linarith
      · have hx0 : x k = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
        have h1 := hcoord k 1; have hm1 := hcoord k (-1)
        simp only [hpos, hneg, ↓reduceIte, abs_one, abs_neg, mul_one, mul_neg] at h1 hm1
        by_cases hαs : α * s k = 0
        · refine ⟨0, ⟨by norm_num, by simp [hx0]⟩, ?_⟩
          have hg0 : g = 0 := by linarith
          change g + α * s k * 0 = 0; rw [hg0, mul_zero, add_zero]
        · have hαs_pos : 0 < α * s k := lt_of_le_of_ne (mul_nonneg hα (hs k)) (Ne.symm hαs)
          refine ⟨-g / (α * s k), ⟨?_, by simp [hx0]⟩, ?_⟩
          · rw [abs_div, abs_neg, abs_of_pos hαs_pos, div_le_one hαs_pos]
            exact abs_le.2 ⟨by linarith, by linarith⟩
          · change g + α * s k * (-g / (α * s k)) = 0
            rw [mul_div_cancel₀ _ hαs, add_neg_cancel]
  exact ⟨ξ, hξ_mem, hξ_eq⟩

/-- Iteratively reweighted `ℓ¹` (IRL1) sequence (`\label{reweighted_conv_gen}`–`\label{eps}`):
`x (n + 1)` minimizes `weightedL1Obj A y α (s n)` and `s n k ∈ superdiffReal (φ k) (|x n k| + ε)`
for every `n` and `k`. -/
structure IsIRL1Seq (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (s : ℕ → Fin N → ℝ) : Prop where
  /-- Each iterate `x (n + 1)` solves the weighted `ℓ¹` subproblem with weights `s n`. -/
  step_min : ∀ n, IsWeightedL1Min A y α (s n) (x (n + 1))
  /-- Each weight `s n k` lies in the superdifferential `∂̂φ_k(|x n k| + ε)`. -/
  weight_mem : ∀ n k, s n k ∈ superdiffReal (φ k) (|x n k| + ε)

theorem isIRL1Seq_iff (φ : Fin N → ℝ → ℝ) (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y)
    (α ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (s : ℕ → Fin N → ℝ) :
    IsIRL1Seq φ A y α ε x s ↔
      (∀ n, IsWeightedL1Min A y α (s n) (x (n + 1))) ∧
        (∀ n k, s n k ∈ superdiffReal (φ k) (|x n k| + ε)) :=
  ⟨fun h ↦ ⟨h.step_min, h.weight_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end ObjectiveAndSubproblem

/-! ### Bregman distances and monotone descent (Proposition 6.1) -/

/-- Bregman distance associated to a differentiable convex function `g : ℝ → ℝ`:
`D_g(u, v) = g u - g v - deriv g v * (u - v)`. -/
def bregmanConv (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  g u - g v - deriv g v * (u - v)

theorem bregmanConv_def (g : ℝ → ℝ) (u v : ℝ) :
    bregmanConv g u v = g u - g v - deriv g v * (u - v) := rfl

@[simp]
theorem bregmanConv_self (g : ℝ → ℝ) (u : ℝ) : bregmanConv g u u = 0 := by
  simp [bregmanConv_def]

/-- Subgradient-based Bregman distance associated to the convex function `-φ` with supergradient
`s ∈ ∂̂φ(v)`:
`D_{-φ}^s(u, v) = φ v - φ u - s * (v - u)`. -/
def bregmanNegSubdiff (φ : ℝ → ℝ) (u v s : ℝ) : ℝ :=
  φ v - φ u - s * (v - u)

theorem bregmanNegSubdiff_def (φ : ℝ → ℝ) (u v s : ℝ) :
    bregmanNegSubdiff φ u v s = φ v - φ u - s * (v - u) := rfl

@[simp]
theorem bregmanNegSubdiff_self (φ : ℝ → ℝ) (u s : ℝ) : bregmanNegSubdiff φ u u s = 0 := by
  simp [bregmanNegSubdiff_def]

/-- Exact identity connecting `bregmanNegSubdiff φ u v s` to `Optimization.subgradBregmanDiv`
applied to `g = -φ` with subgradient `-s`. -/
theorem bregmanNegSubdiff_eq_subgradBregmanDiv (φ : ℝ → ℝ) (u v s : ℝ) :
    bregmanNegSubdiff φ u v s = Optimization.subgradBregmanDiv (fun t ↦ -φ t) (-s) u v := by
  rw [bregmanNegSubdiff_def, Optimization.subgradBregmanDiv_def, Real.inner_apply]
  ring

/-- When `s = deriv φ v`, `bregmanNegSubdiff φ u v s` equals `bregmanConv (-φ) u v`. -/
theorem bregmanNegSubdiff_eq_bregmanConv_neg (φ : ℝ → ℝ) (u v : ℝ) :
    bregmanNegSubdiff φ u v (deriv φ v) = bregmanConv (fun t ↦ -φ t) u v := by
  rw [bregmanNegSubdiff_def, bregmanConv_def, deriv.fun_neg]
  ring

/-- Nonnegativity of `bregmanNegSubdiff φ u v s` when `u ≥ 0` and `s ∈ superdiffReal φ v`. -/
theorem bregmanNegSubdiff_nonneg {φ : ℝ → ℝ} {u v s : ℝ} (hu : 0 ≤ u)
    (hs : s ∈ superdiffReal φ v) : 0 ≤ bregmanNegSubdiff φ u v s := by
  rw [bregmanNegSubdiff_def]
  have h := hs.2 u hu
  linarith

/-- Nonnegativity of `bregmanConv g u v` for a convex function `g` differentiable at `v ∈ S`. -/
theorem bregmanConv_nonneg {g : ℝ → ℝ} {S : Set ℝ} (hg : ConvexOn ℝ S g) {u v : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hd : DifferentiableAt ℝ g v) : 0 ≤ bregmanConv g u v := by
  rw [bregmanConv_def]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hslope := hg.slope_le_of_hasDerivAt hu hv huv hd.hasDerivAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 huv)] at hslope
    linarith
  · simp
  · have hslope := hg.le_slope_of_hasDerivAt hv hu hvu hd.hasDerivAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hvu)] at hslope
    linarith

/-- Every supergradient of a function differentiable at an interior point `v > 0` of `[0, ∞)`
equals `deriv φ v`. -/
theorem eq_deriv_of_mem_superdiffReal {φ : ℝ → ℝ} {v s : ℝ} (hv : 0 < v)
    (hd : DifferentiableAt ℝ φ v) (hs : s ∈ superdiffReal φ v) : s = deriv φ v := by
  have h1 : deriv φ v ≤ s := by
    have hlim : Tendsto (fun t : ℝ ↦ (φ (v + t) - φ v) / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ v)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.1 ht).ne')
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hsup := hs.2 (v + t) (by linarith [mem_Ioi.1 ht])
    rw [div_le_iff₀ ht]; linarith
  have h2 : s ≤ deriv φ v := by
    have hlim : Tendsto (fun t : ℝ ↦ (φ (v + t) - φ v) / t) (𝓝[<] (0 : ℝ)) (𝓝 (deriv φ v)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 hd.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Iio (0 : ℝ)) ↦ (mem_Iio.1 ht).ne)
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hv)] with t ⟨ht1, ht2⟩
    have hsup := hs.2 (v + t) (by linarith)
    rw [le_div_iff_of_neg ht2]; linarith
  exact le_antisymm h2 h1

section Descent

variable {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Exact step identity**: for an IRL1 step with optimality multiplier `ξ`,
`F(x^n) - F(x^{n+1}) = (1 / 2) * ‖A x^n - A x^{n+1}‖ ^ 2 +`
`α * ∑ k, (x^{n+1}_k - x^n_k) * s^n_k * ξ_k + α * ∑ k, (φ_k(|x^n_k| + ε) - φ_k(|x^{n+1}_k| + ε))`.
-/
theorem irl1_step_identity {φ : Fin N → ℝ → ℝ} {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y}
    {α ε : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin N)} {s ξ : Fin N → ℝ}
    (hopt : ∀ k, (A.adjoint (A x₁ - y)) k + α * s k * ξ k = 0) :
    irl1Obj φ A y α ε x₀ - irl1Obj φ A y α ε x₁ =
      (1 / 2 : ℝ) * ‖A x₀ - A x₁‖ ^ 2 +
        α * ∑ k : Fin N, (x₁ k - x₀ k) * s k * ξ k +
        α * ∑ k : Fin N, (φ k (|x₀ k| + ε) - φ k (|x₁ k| + ε)) := by
  have hquad : (1 / 2 : ℝ) * ‖A x₀ - y‖ ^ 2 - (1 / 2 : ℝ) * ‖A x₁ - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A x₀ - A x₁‖ ^ 2 + ⟪A x₀ - A x₁, A x₁ - y⟫_ℝ := by
    have h := norm_add_sq_real (A x₀ - A x₁) (A x₁ - y)
    have hadd : (A x₀ - A x₁) + (A x₁ - y) = A x₀ - y := by abel
    rw [hadd] at h
    linarith
  have hinner : ⟪A x₀ - A x₁, A x₁ - y⟫_ℝ = α * ∑ k : Fin N, (x₁ k - x₀ k) * s k * ξ k := by
    rw [← map_sub A x₀ x₁, ← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hopt k
    have hsub : (x₀ - x₁) k = x₀ k - x₁ k := rfl
    rw [RCLike.inner_apply, conj_trivial, hsub]
    have hmul : (A.adjoint (A x₁ - y)) k = -(α * s k * ξ k) := by linarith
    rw [hmul]; ring
  rw [irl1Obj_def, irl1Obj_def]
  have hpen : α * ∑ k : Fin N, φ k (|x₀ k| + ε) - α * ∑ k : Fin N, φ k (|x₁ k| + ε) =
      α * ∑ k : Fin N, (φ k (|x₀ k| + ε) - φ k (|x₁ k| + ε)) := by
    rw [← mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Monotone descent for IRL1**:
for any sequence `(x, s)` generated by the iteratively reweighted `ℓ¹` scheme with `α ≥ 0` and
`ε ≥ 0`, every step satisfies
`F(x^{n+1}) ≤ F(x^n) - (1 / 2) * ‖A (x^{n+1}) - A (x^n)‖ ^ 2 -`
`α * ∑ k, bregmanNegSubdiff (φ k) (|x (n+1) k| + ε) (|x n k| + ε) (s n k)`. -/
theorem irl1_descent {φ : Fin N → ℝ → ℝ} {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y}
    {α ε : ℝ} (hα : 0 ≤ α) {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) (n : ℕ) :
    irl1Obj φ A y α ε (x (n + 1)) ≤
      irl1Obj φ A y α ε (x n) -
        (1 / 2 : ℝ) * ‖A (x (n + 1)) - A (x n)‖ ^ 2 -
        α * ∑ k : Fin N,
          bregmanNegSubdiff (φ k) (|x (n + 1) k| + ε) (|x n k| + ε) (s n k) := by
  have hs_nonneg : ∀ k, 0 ≤ s n k := fun k ↦ (hseq.weight_mem n k).1
  obtain ⟨ξ, hξ_mem, hξ_opt⟩ :=
    exists_absSubdiff_optimality_of_isWeightedL1Min hα hs_nonneg (hseq.step_min n)
  have hid := irl1_step_identity (φ := φ) (ε := ε) (x₀ := x n) hξ_opt
  have hsum_le : ∑ k : Fin N, (|x (n + 1) k| - |x n k|) * s n k ≤
      ∑ k : Fin N, (x (n + 1) k - x n k) * s n k * ξ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : ξ k * x (n + 1) k = |x (n + 1) k| := (hξ_mem k).2
    have h2 : ξ k * x n k ≤ |x n k| := mul_le_abs_of_mem_absSubdiff (hξ_mem k) (x n k)
    have h3 : |x (n + 1) k| - |x n k| ≤ (x (n + 1) k - x n k) * ξ k := by linarith
    have hmul := mul_le_mul_of_nonneg_right h3 (hs_nonneg k)
    linarith
  have hnorm_symm : ‖A (x n) - A (x (n + 1))‖ = ‖A (x (n + 1)) - A (x n)‖ := norm_sub_rev _ _
  have hbreg_eq : ∑ k : Fin N,
        bregmanNegSubdiff (φ k) (|x (n + 1) k| + ε) (|x n k| + ε) (s n k) =
      ∑ k : Fin N, (|x (n + 1) k| - |x n k|) * s n k +
        ∑ k : Fin N, (φ k (|x n k| + ε) - φ k (|x (n + 1) k| + ε)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bregmanNegSubdiff_def]; ring
  have hα_mul : α * ∑ k : Fin N, (|x (n + 1) k| - |x n k|) * s n k ≤
      α * ∑ k : Fin N, (x (n + 1) k - x n k) * s n k * ξ k :=
    mul_le_mul_of_nonneg_left hsum_le hα
  rw [hnorm_symm] at hid
  rw [hbreg_eq]
  linarith

/-- Nonincreasing objective values along an IRL1 sequence: `F(x^{n+1}) ≤ F(x^n)`. -/
theorem irl1_antitone_step {φ : Fin N → ℝ → ℝ} {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y}
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) (n : ℕ) :
    irl1Obj φ A y α ε (x (n + 1)) ≤ irl1Obj φ A y α ε (x n) := by
  have hdesc := irl1_descent hα hseq n
  have hquad : 0 ≤ (1 / 2 : ℝ) * ‖A (x (n + 1)) - A (x n)‖ ^ 2 := by positivity
  have hbreg : 0 ≤ α * ∑ k : Fin N,
      bregmanNegSubdiff (φ k) (|x (n + 1) k| + ε) (|x n k| + ε) (s n k) :=
    mul_nonneg hα (Finset.sum_nonneg fun k _ ↦
      bregmanNegSubdiff_nonneg (add_nonneg (abs_nonneg _) hε) (hseq.weight_mem n k))
  linarith

/-- The IRL1 objective sequence `n ↦ irl1Obj φ A y α ε (x n)` is antitone. -/
theorem irl1_antitone {φ : Fin N → ℝ → ℝ} {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y}
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) : Antitone (fun n ↦ irl1Obj φ A y α ε (x n)) :=
  antitone_nat_of_succ_le (irl1_antitone_step hα hε hseq)

end Descent

/-! ### Sequential consistency and strong convexity criterion -/

/-- Sequential consistency of a differentiable function `g : ℝ → ℝ` on a set `S ⊆ ℝ`: for any
two sequences `u, v : ℕ → ℝ` in `S` with `v` bounded,
`bregmanConv g (u n) (v n) → 0` implies `u n - v n → 0`. -/
def IsSeqConsistentOn (g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ n, u n ∈ S) → (∀ n, v n ∈ S) → (∃ C : ℝ, ∀ n, |v n| ≤ C) →
    Tendsto (fun n ↦ bregmanConv g (u n) (v n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)

theorem isSeqConsistentOn_def (g : ℝ → ℝ) (S : Set ℝ) :
    IsSeqConsistentOn g S ↔
      ∀ u v : ℕ → ℝ, (∀ n, u n ∈ S) → (∀ n, v n ∈ S) → (∃ C : ℝ, ∀ n, |v n| ≤ C) →
        Tendsto (fun n ↦ bregmanConv g (u n) (v n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ u n - v n) atTop (𝓝 0) := Iff.rfl

/-- Lower quadratic bound on the Bregman distance of a `μ`-strongly convex differentiable function
on `S`: `(μ / 2) * (u - v) ^ 2 ≤ bregmanConv g u v`. -/
theorem strongConvexOn_le_bregmanConv {g : ℝ → ℝ} {S : Set ℝ} {μ : ℝ}
    (hstrong : StrongConvexOn S μ g) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (hd : DifferentiableAt ℝ g v) :
    (μ / 2 : ℝ) * (u - v) ^ 2 ≤ bregmanConv g u v := by
  have hconv : ConvexOn ℝ S (fun t ↦ g t - (μ / 2 : ℝ) * t ^ 2) := by
    have h := (strongConvexOn_iff_convex.1 hstrong)
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hd_sub : HasDerivAt (fun t ↦ g t - (μ / 2 : ℝ) * t ^ 2) (deriv g v - μ * v) v := by
    have hq : HasDerivAt (fun t : ℝ ↦ (μ / 2 : ℝ) * t ^ 2) (μ * v) v := by
      have h1 := (hasDerivAt_pow 2 v).const_mul (μ / 2 : ℝ)
      convert h1 using 1; ring
    exact hd.hasDerivAt.sub hq
  have hbreg := bregmanConv_nonneg hconv hu hv hd_sub.differentiableAt
  rw [bregmanConv_def, hd_sub.deriv] at hbreg
  rw [bregmanConv_def]
  linarith

/-- Any `μ`-strongly convex (`μ > 0`) function on `S` that is differentiable at every point of `S`
is sequentially consistent on `S`. -/
theorem isSeqConsistentOn_of_strongConvexOn {g : ℝ → ℝ} {S : Set ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn S μ g) (hd : ∀ x ∈ S, DifferentiableAt ℝ g x) :
    IsSeqConsistentOn g S := by
  intro u v hu hv _ hlim
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hpos : 0 < (μ / 2 : ℝ) * δ ^ 2 := by positivity
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ((μ / 2 : ℝ) * δ ^ 2) hpos] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hquad := strongConvexOn_le_bregmanConv hstrong (hu n) (hv n) (hd (v n) (hv n))
  have hlt : (μ / 2 : ℝ) * (u n - v n) ^ 2 < (μ / 2 : ℝ) * δ ^ 2 :=
    lt_of_le_of_lt hquad ((le_abs_self _).trans_lt hn)
  have hsq : (u n - v n) ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left hlt (by positivity)
  have habs_sq : |u n - v n| ^ 2 < δ ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (u n - v n)]

/-- Counterexample to the prose sequential-consistency criterion (lines 1284–1285): the identically
zero function `g ≡ 0` is convex, continuous, and Fréchet differentiable everywhere with uniformly
continuous (zero) derivative on bounded sets, yet fails `IsSeqConsistentOn` on every interval
`[a, b]` with `a < b`. -/
theorem not_isSeqConsistentOn_zero {a b : ℝ} (hab : a < b) :
    ¬ IsSeqConsistentOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) := by
  intro hsc
  have hlim : Tendsto (fun _ : ℕ ↦ b - a) atTop (𝓝 0) :=
    hsc (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ right_mem_Icc.2 hab.le)
      (fun _ ↦ left_mem_Icc.2 hab.le) ⟨|a|, fun _ ↦ le_rfl⟩
      (by simp [bregmanConv_def])
  have h0 : b - a = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- Second-derivative criterion for strong convexity on `[a, b]`: if `g` is `C¹` on `[a, b]` with
derivative `g'` differentiable on `(a, b)` satisfying `μ ≤ g''(t)` on `(a, b)`, then `g` is
`μ`-strongly convex on `[a, b]`. -/
theorem strongConvexOn_Icc_of_deriv2_ge {g g' : ℝ → ℝ} {a b μ : ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hderiv2 : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt g' d t ∧ μ ≤ d) :
    StrongConvexOn (Icc a b) μ g := by
  rw [strongConvexOn_iff_convex]
  have hsub_eq : (fun x ↦ g x - μ / (2 : ℝ) * ‖x‖ ^ 2) = fun x ↦ g x - (μ / 2 : ℝ) * x ^ 2 := by
    ext x; simp [Real.norm_eq_abs]
  rw [hsub_eq]
  have hcont : ContinuousOn (fun x ↦ g x - (μ / 2 : ℝ) * x ^ 2) (Icc a b) :=
    hg.sub (continuousOn_const.mul (continuousOn_pow 2))
  have hmono : MonotoneOn (fun t ↦ g' t - μ * t) (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) ?_ ?_ ?_
    · intro t ht
      obtain ⟨d, hd, _⟩ := hderiv2 t ht
      exact (hd.continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨d, hd, _⟩ := hderiv2 t ht
      have hμt : HasDerivAt (fun y : ℝ ↦ μ * y) μ t := by
        simpa using (hasDerivAt_id' t).const_mul μ
      exact (hd.sub hμt).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨d, hd, hμ⟩ := hderiv2 t ht
      have hμt : HasDerivAt (fun y : ℝ ↦ μ * y) μ t := by
        simpa using (hasDerivAt_id' t).const_mul μ
      have h1 : HasDerivAt (fun x ↦ g' x - μ * x) (d - μ) t := hd.sub hμt
      rw [h1.deriv]; linarith
  have hdx : ∀ t ∈ Ioo a b, deriv (fun s ↦ g s - (μ / 2 : ℝ) * s ^ 2) t = g' t - μ * t :=
    fun t ht ↦ by
      have hq : HasDerivAt (fun s : ℝ ↦ (μ / 2 : ℝ) * s ^ 2) (μ * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (μ / 2 : ℝ) using 1; ring
      exact ((hderiv t ht).sub hq).deriv
  refine MonotoneOn.convexOn_of_deriv (convex_Icc a b) hcont ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact ((hderiv t ht).sub ((hasDerivAt_pow 2 t).const_mul
      (μ / 2 : ℝ))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [hdx x hx, hdx y hy]
    exact hmono hx hy hxy

/-! ### Clarke stationarity and KKT characterization -/

section ClarkeStationarity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clarke stationarity of `f : E → ℝ` at `x : E`: `0 ∈ VariationalAnalysis.clarkeSubdiff f x`. -/
def IsClarkeStationary (f : E → ℝ) (x : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.clarkeSubdiff f x

theorem isClarkeStationary_def (f : E → ℝ) (x : E) :
    IsClarkeStationary f x ↔ (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.clarkeSubdiff f x := Iff.rfl

@[simp]
theorem isClarkeStationary_iff (f : E → ℝ) (x : E) :
    IsClarkeStationary f x ↔ ∀ v : E, (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f x v := by
  simp [IsClarkeStationary, VariationalAnalysis.mem_clarkeSubdiff_iff]

/-- Fermat's necessary optimality condition: every local minimizer of `f` is Clarke stationary. -/
theorem isClarkeStationary_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    IsClarkeStationary f x :=
  VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin hmin

private lemma tendsto_r_le_clarkeDirDeriv {f : E → ℝ} {x v : E} {r : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    (r : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f x v := by
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  have hcomp : Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤
      Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun a ha ↦ ?_
    have hΦ : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
      tendsto_const_nhds.prodMk tendsto_id
    exact hΦ.eventually ha
  have heq : Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = (r : EReal) :=
    (EReal.continuous_coe_iff.2 continuous_id |>.continuousAt.tendsto.comp hlim).limsup_eq
  exact heq ▸ hcomp

end ClarkeStationarity

section IRL1Stationarity

variable {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Coordinate KKT condition implies Clarke stationarity for the shifted objective `irl1Obj`:
if `ε > 0`, `α ≥ 0`, each `φ k` is differentiable at `|x k| + ε` with `0 ≤ deriv (φ k) (|x k| + ε)`,
and there exists `ξ : Fin N → ℝ` with `ξ k ∈ absSubdiff (x k)` and
`(A.adjoint (A x - y)) k + α * deriv (φ k) (|x k| + ε) * ξ k = 0` for all `k`, then `x` is a
Clarke stationary point of `irl1Obj φ A y α ε`. -/
theorem isClarkeStationary_irl1Obj_of_kkt {φ : Fin N → ℝ → ℝ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α ε : ℝ} (hα : 0 ≤ α) (_hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)}
    (hdiff : ∀ k, DifferentiableAt ℝ (φ k) (|x k| + ε))
    (hd_nonneg : ∀ k, 0 ≤ deriv (φ k) (|x k| + ε))
    {ξ : Fin N → ℝ} (hξ : ∀ k, ξ k ∈ absSubdiff (x k))
    (hkkt : ∀ k, (A.adjoint (A x - y)) k + α * deriv (φ k) (|x k| + ε) * ξ k = 0) :
    IsClarkeStationary (irl1Obj φ A y α ε) x := by
  rw [isClarkeStationary_iff]
  intro v
  let dir : Fin N → ℝ := fun k ↦ if 0 < x k then v k else if x k < 0 then -v k else |v k|
  have hlim_quad : Tendsto
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * ‖A (x + t • v) - y‖ ^ 2 - (1 / 2 : ℝ) * ‖A x - y‖ ^ 2) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ k : Fin N, (A.adjoint (A x - y)) k * v k)) := by
    have hinner : ⟪A x - y, A v⟫_ℝ = ∑ k : Fin N, (A.adjoint (A x - y)) k * v k := by
      rw [← ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have ht0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t * ‖A v‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t * ‖A v‖ ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun t : ℝ ↦ ⟪A x - y, A v⟫_ℝ + (1 / 2 : ℝ) * t * ‖A v‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (⟪A x - y, A v⟫_ℝ + 0)) := tendsto_const_nhds.add ht0
    rw [add_zero, hinner] at h0
    refine Tendsto.congr' ?_ h0
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hAv : A (x + t • v) - y = (A x - y) + t • A v := by
      rw [map_add, map_smul]; abel
    rw [hAv, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hinner]
    field_simp [ht.ne']; ring
  have hlim_coord : ∀ k : Fin N, Tendsto
      (fun t : ℝ ↦ (φ k (|(x + t • v) k| + ε) - φ k (|x k| + ε)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (φ k) (|x k| + ε) * dir k)) := by
    intro k
    have hlin : HasDerivAt (fun t : ℝ ↦ |x k| + ε + t * dir k) (dir k) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (dir k)).const_add (|x k| + ε)
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ k (|x k| + ε + t * dir k))
        (deriv (φ k) (|x k| + ε) * dir k) 0 := by
      have h0 : |x k| + ε = |x k| + ε + (0 : ℝ) * dir k := by ring
      exact (hdiff k).hasDerivAt.comp_of_eq 0 hlin h0
    have hlim0 : Tendsto (fun t : ℝ ↦ (φ k (|x k| + ε + t * dir k) - φ k (|x k| + ε)) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv (φ k) (|x k| + ε) * dir k)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.1 ht).ne')
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    refine Tendsto.congr' ?_ hlim0
    have hcoord_eq : ∀ t : ℝ, (x + t • v) k = x k + t * v k := fun _ ↦ rfl
    dsimp only [dir]
    split_ifs with hpos hneg
    · filter_upwards [Ioo_mem_nhdsGT (div_pos hpos (add_pos_of_nonneg_of_pos (abs_nonneg (v k))
        zero_lt_one))] with t ⟨ht0, htb⟩
      rw [hcoord_eq]
      have hxt : 0 < x k + t * v k := by
        have h2 : t * (|v k| + 1) < x k := (lt_div_iff₀ (by positivity)).1 htb
        have h3 : -(t * |v k|) ≤ t * v k := by
          have := neg_abs_le (v k); nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
        nlinarith
      rw [abs_of_pos hxt, abs_of_pos hpos]; ring_nf
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (neg_pos.2 hneg)
        (add_pos_of_nonneg_of_pos (abs_nonneg (v k)) zero_lt_one))] with t ⟨ht0, htb⟩
      rw [hcoord_eq]
      have hxt : x k + t * v k < 0 := by
        have h2 : t * (|v k| + 1) < -x k := (lt_div_iff₀ (by positivity)).1 htb
        have h3 : t * v k ≤ t * |v k| := mul_le_mul_of_nonneg_left (le_abs_self (v k)) ht0.le
        linarith
      rw [abs_of_neg hxt, abs_of_neg hneg]; ring_nf
    · have hx0 : x k = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [hcoord_eq, hx0, zero_add, abs_zero, zero_add, abs_mul, abs_of_pos ht]; ring_nf
  have hlim_sum : Tendsto
      (fun t : ℝ ↦ (irl1Obj φ A y α ε (x + t • v) - irl1Obj φ A y α ε x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ k : Fin N, (A.adjoint (A x - y)) k * v k) +
        α * ∑ k : Fin N, deriv (φ k) (|x k| + ε) * dir k)) := by
    have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hlim_coord k
    refine Tendsto.congr' ?_ (hlim_quad.add (tendsto_const_nhds.mul hsum_lim))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [irl1Obj_def, irl1Obj_def, ← Finset.sum_div, Finset.sum_sub_distrib]
    field_simp [ht.ne']; ring
  have hge_zero : 0 ≤ (∑ k : Fin N, (A.adjoint (A x - y)) k * v k) +
      α * ∑ k : Fin N, deriv (φ k) (|x k| + ε) * dir k := by
    have hterm : ∀ k : Fin N, ξ k * v k ≤ dir k := fun k ↦ by
      dsimp only [dir]; split_ifs with hpos hneg
      · rw [eq_one_of_mem_absSubdiff_of_pos hpos (hξ k), one_mul]
      · rw [eq_neg_one_of_mem_absSubdiff_of_neg hneg (hξ k)]; ring_nf; exact le_rfl
      · exact mul_le_abs_of_mem_absSubdiff (hξ k) (v k)
    have hsum_kkt : (∑ k : Fin N, (A.adjoint (A x - y)) k * v k) +
        α * ∑ k : Fin N, deriv (φ k) (|x k| + ε) * (ξ k * v k) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := hkkt k
      calc (A.adjoint (A x - y)) k * v k + α * (deriv (φ k) (|x k| + ε) * (ξ k * v k))
          = ((A.adjoint (A x - y)) k + α * deriv (φ k) (|x k| + ε) * ξ k) * v k := by ring
        _ = 0 := by rw [hk, zero_mul]
    have hpen_le : α * ∑ k : Fin N, deriv (φ k) (|x k| + ε) * (ξ k * v k) ≤
        α * ∑ k : Fin N, deriv (φ k) (|x k| + ε) * dir k :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (hd_nonneg k)) hα
    linarith
  exact (EReal.coe_nonneg.2 hge_zero).trans (tendsto_r_le_clarkeDirDeriv hlim_sum)

end IRL1Stationarity

/-! ### Convergence and stationarity of cluster points (Proposition 6.2) -/

/-- A coercive (`Tendsto φ atTop atTop`), concave, differentiable function on `(0, ∞)` has
strictly positive derivative at every `t > 0`. -/
theorem deriv_pos_of_concaveOn_tendsto_atTop {φ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hmono : MonotoneOn φ (Ici 0))
    (hcoerc : Tendsto φ atTop atTop) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ φ t) : 0 < deriv φ t := by
  by_contra! hle
  have hsup : deriv φ t ∈ superdiffReal φ t :=
    mem_superdiffReal_of_hasDerivAt hconc hmono ht.le hd.hasDerivAt
  have hbd : ∀ r ≥ t, φ r ≤ φ t := fun r hr ↦ by
    have h1 := hsup.2 r (ht.le.trans hr)
    have h2 : deriv φ t * (r - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.2 hr)
    linarith
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hcoerc (φ t + 1))
  linarith [hbd (max R t) (le_max_right R t), hR (max R t) (le_max_left R t)]

section Convergence

variable {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Boundedness of IRL1 iterates** (first conclusion of Proposition 6.2):
if `α > 0`, `ε ≥ 0`, each `φ k` is nondecreasing on `[0, ∞)` with `φ k 0 ≥ 0` and coercive
(`Tendsto (φ k) atTop atTop`), then every IRL1 sequence `(x n)` is bounded in
`EuclideanSpace ℝ (Fin N)`. -/
theorem irl1_bounded {φ : Fin N → ℝ → ℝ}
    (hmono : ∀ k, MonotoneOn (φ k) (Ici 0))
    (hnonneg : ∀ k, 0 ≤ φ k 0)
    (hcoerc : ∀ k, Tendsto (φ k) atTop atTop)
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖x n‖ ≤ M := by
  have hφ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ φ k t := fun k t ht ↦
    (hnonneg k).trans (hmono k le_rfl ht ht)
  let B : ℝ := irl1Obj φ A y α ε (x 0) / α
  choose R hR_nonneg hR_bd using fun k : Fin N ↦ show ∃ R : ℝ, 0 ≤ R ∧ ∀ n, |x n k| ≤ R by
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 (hcoerc k) (B + 1))
    refine ⟨max 0 R₀, le_max_left _ _, fun n ↦ ?_⟩
    by_contra! hgt
    have hφ_ge : B + 1 ≤ φ k (|x n k| + ε) := hR₀ _ (by linarith [le_max_right (0 : ℝ) R₀])
    have hFn_le := irl1_antitone hα.le hε hseq (Nat.zero_le n)
    have hterm_le : α * φ k (|x n k| + ε) ≤ irl1Obj φ A y α ε (x n) := by
      rw [irl1Obj_def]
      have hquad : 0 ≤ (1 / 2 : ℝ) * ‖A (x n) - y‖ ^ 2 := by positivity
      have hsum : φ k (|x n k| + ε) ≤ ∑ j : Fin N, φ j (|x n j| + ε) :=
        Finset.single_le_sum (fun j _ ↦ hφ_nonneg j _ (add_nonneg (abs_nonneg _) hε))
          (Finset.mem_univ k)
      linarith [mul_le_mul_of_nonneg_left hsum hα.le]
    have hleB : φ k (|x n k| + ε) ≤ B := (le_div_iff₀ hα).2 (by linarith)
    linarith
  refine ⟨∑ k : Fin N, R k, Finset.sum_nonneg fun k _ ↦ hR_nonneg k, fun n ↦ ?_⟩
  have hsq : ‖x n‖ ^ 2 ≤ (∑ k : Fin N, |x n k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ k : Fin N, ‖x n k‖ ^ 2 = |x n k| ^ 2 from fun k ↦ by rw [Real.norm_eq_abs]]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  have hsum_nonneg : 0 ≤ ∑ k : Fin N, |x n k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hle_sum : ‖x n‖ ≤ ∑ k : Fin N, |x n k| := by nlinarith [norm_nonneg (x n)]
  exact hle_sum.trans (Finset.sum_le_sum fun k _ ↦ hR_bd k n)

/-- **Asymptotic vanishing of step differences** (second conclusion of Proposition 6.2): under
`ε > 0`, `α > 0`, `φ_k ∈ CI` coercive and `C¹` on `(0, ∞)`, and
sequential consistency of `-φ_k` on every compact interval `[ε, L]` (`ε ≤ L`), every IRL1 sequence
satisfies `x (n + 1) - x n → 0`. -/
theorem irl1_tendsto_step_zero {φ : Fin N → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (φ k))
    (hmono : ∀ k, MonotoneOn (φ k) (Ici 0))
    (hnonneg : ∀ k, 0 ≤ φ k 0)
    (hcoerc : ∀ k, Tendsto (φ k) atTop atTop)
    (hdiff : ∀ k, ∀ t > 0, DifferentiableAt ℝ (φ k) t)
    (hcont_deriv : ∀ k, ContinuousOn (deriv (φ k)) (Ioi 0))
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hsc : ∀ k, ∀ L ≥ ε, IsSeqConsistentOn (fun t ↦ -φ k t) (Icc ε L))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) :
    Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  have hφ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ φ k t := fun k t ht ↦
    (hnonneg k).trans (hmono k le_rfl ht ht)
  obtain ⟨M, _, hM_bd⟩ := irl1_bounded hmono hnonneg hcoerc hα hε.le hseq
  have hcoord_le : ∀ n k, |x n k| ≤ M := fun n k ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x n) k).trans (hM_bd n)
  have hF_nonneg : ∀ n, 0 ≤ irl1Obj φ A y α ε (x n) := fun n ↦ by
    rw [irl1Obj_def]
    exact add_nonneg (by positivity) (mul_nonneg hα.le
      (Finset.sum_nonneg fun k _ ↦ hφ_nonneg k _ (add_nonneg (abs_nonneg _) hε.le)))
  obtain ⟨F_lim, hF_lim⟩ : ∃ F_lim : ℝ, Tendsto (fun n ↦ irl1Obj φ A y α ε (x n)) atTop (𝓝 F_lim) :=
    ⟨_, tendsto_atTop_ciInf (irl1_antitone hα.le hε.le hseq)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hF_nonneg n⟩⟩
  have hF_diff_zero : Tendsto (fun n ↦ irl1Obj φ A y α ε (x n) - irl1Obj φ A y α ε (x (n + 1)))
      atTop (𝓝 0) := by
    simpa using hF_lim.sub (hF_lim.comp (tendsto_add_atTop_nat 1))
  have hnormA_zero : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖A (x (n + 1)) - A (x n)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hF_diff_zero
    have hdesc := irl1_descent hα.le hseq n
    have hbreg : 0 ≤ α * ∑ k : Fin N,
        bregmanNegSubdiff (φ k) (|x (n + 1) k| + ε) (|x n k| + ε) (s n k) :=
      mul_nonneg hα.le (Finset.sum_nonneg fun k _ ↦
        bregmanNegSubdiff_nonneg (add_nonneg (abs_nonneg _) hε.le) (hseq.weight_mem n k))
    linarith
  have hs_eq : ∀ n k, s n k = deriv (φ k) (|x n k| + ε) := fun n k ↦
    eq_deriv_of_mem_superdiffReal (add_pos_of_nonneg_of_pos (abs_nonneg _) hε)
      (hdiff k _ (add_pos_of_nonneg_of_pos (abs_nonneg _) hε)) (hseq.weight_mem n k)
  have hbreg_zero : ∀ k : Fin N, Tendsto
      (fun n ↦ bregmanConv (fun t ↦ -φ k t) (|x (n + 1) k| + ε) (|x n k| + ε))
      atTop (𝓝 0) := by
    intro k
    have hmul : Tendsto (fun n ↦
        α * bregmanConv (fun t ↦ -φ k t) (|x (n + 1) k| + ε) (|x n k| + ε))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hF_diff_zero
      · rw [← bregmanNegSubdiff_eq_bregmanConv_neg, ← hs_eq]
        exact mul_nonneg hα.le
          (bregmanNegSubdiff_nonneg (add_nonneg (abs_nonneg _) hε.le) (hseq.weight_mem n k))
      · have hdesc := irl1_descent hα.le hseq n
        have hquad : 0 ≤ (1 / 2 : ℝ) * ‖A (x (n + 1)) - A (x n)‖ ^ 2 := by positivity
        have hsingle : bregmanNegSubdiff (φ k) (|x (n + 1) k| + ε) (|x n k| + ε) (s n k) ≤
            ∑ j : Fin N, bregmanNegSubdiff (φ j) (|x (n + 1) j| + ε) (|x n j| + ε) (s n j) :=
          Finset.single_le_sum
            (fun j _ ↦ bregmanNegSubdiff_nonneg (add_nonneg (abs_nonneg _) hε.le)
              (hseq.weight_mem n j))
            (Finset.mem_univ k)
        have hmul_le := mul_le_mul_of_nonneg_left hsingle hα.le
        rw [← bregmanNegSubdiff_eq_bregmanConv_neg, ← hs_eq]
        linarith
    have hdiv := hmul.const_mul α⁻¹
    simpa [inv_mul_cancel_left₀ hα.ne'] using hdiv
  have habs_diff_zero : ∀ k : Fin N, Tendsto (fun n ↦ |x (n + 1) k| - |x n k|) atTop (𝓝 0) := by
    intro k
    have hL : ε ≤ M + ε := by linarith [norm_nonneg (x 0), hM_bd 0]
    have hlim := hsc k (M + ε) hL
      (fun n ↦ |x (n + 1) k| + ε) (fun n ↦ |x n k| + ε)
      (fun n ↦ ⟨by linarith [abs_nonneg (x (n + 1) k)], by linarith [hcoord_le (n + 1) k]⟩)
      (fun n ↦ ⟨by linarith [abs_nonneg (x n k)], by linarith [hcoord_le n k]⟩)
      ⟨M + ε, fun n ↦ by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hε.le)]
        linarith [hcoord_le n k]⟩
      (hbreg_zero k)
    exact hlim.congr fun n ↦ by ring
  have hφ_diff_zero : ∀ k : Fin N,
      Tendsto (fun n ↦ φ k (|x n k| + ε) - φ k (|x (n + 1) k| + ε)) atTop (𝓝 0) := by
    intro k
    have hcont : ContinuousOn (φ k) (Icc ε (M + ε)) := fun t ht ↦
      (hdiff k t (lt_of_lt_of_le hε ht.1)).continuousAt.continuousWithinAt
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) δ hδ
    filter_upwards [(Metric.tendsto_nhds.1 (habs_diff_zero k)) η hη_pos] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hmem1 : |x n k| + ε ∈ Icc ε (M + ε) :=
      ⟨by linarith [abs_nonneg (x n k)], by linarith [hcoord_le n k]⟩
    have hmem2 : |x (n + 1) k| + ε ∈ Icc ε (M + ε) :=
      ⟨by linarith [abs_nonneg (x (n + 1) k)], by linarith [hcoord_le (n + 1) k]⟩
    have hdist : dist (|x n k| + ε) (|x (n + 1) k| + ε) < η := by
      rw [Real.dist_eq, show |x n k| + ε - (|x (n + 1) k| + ε) = -(|x (n + 1) k| - |x n k|) by ring,
        abs_neg]
      exact hn
    simpa [Real.dist_eq] using hη _ hmem1 _ hmem2 hdist
  choose ξ hξ_mem hξ_opt using fun n ↦
    exists_absSubdiff_optimality_of_isWeightedL1Min hα.le
      (fun k ↦ (hseq.weight_mem n k).1) (hseq.step_min n)
  have hsum_term_zero : Tendsto
      (fun n ↦ ∑ k : Fin N, (x (n + 1) k - x n k) * s n k * ξ n k) atTop (𝓝 0) := by
    have hsum_φ : Tendsto
        (fun n ↦ α * ∑ k : Fin N, (φ k (|x n k| + ε) - φ k (|x (n + 1) k| + ε)))
        atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
        hφ_diff_zero k).const_mul α
    have hαsum : Tendsto
        (fun n ↦ α * ∑ k : Fin N, (x (n + 1) k - x n k) * s n k * ξ n k) atTop (𝓝 0) := by
      have hcomb := (hF_diff_zero.sub hnormA_zero).sub hsum_φ
      simp only [sub_zero] at hcomb
      refine hcomb.congr fun n ↦ ?_
      have hid := irl1_step_identity (φ := φ) (ε := ε) (x₀ := x n) (hξ_opt n)
      rw [norm_sub_rev (A (x n)) (A (x (n + 1)))] at hid; linarith
    simpa [inv_mul_cancel_left₀ hα.ne'] using hαsum.const_mul α⁻¹
  have hs_bounds : ∀ k : Fin N, ∃ sMin sMax : ℝ, 0 < sMin ∧ ∀ n, sMin ≤ s n k ∧ s n k ≤ sMax := by
    intro k
    have hsub : Icc ε (M + ε) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hε ht.1
    have hcont : ContinuousOn (deriv (φ k)) (Icc ε (M + ε)) := (hcont_deriv k).mono hsub
    have hne : (Icc ε (M + ε)).Nonempty :=
      ⟨ε, left_mem_Icc.2 (by linarith [norm_nonneg (x 0), hM_bd 0])⟩
    obtain ⟨tMin, htMin_mem, htMin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    refine ⟨deriv (φ k) tMin, deriv (φ k) tMax,
      deriv_pos_of_concaveOn_tendsto_atTop (hconc k) (hmono k) (hcoerc k)
        (hsub htMin_mem) (hdiff k tMin (hsub htMin_mem)), fun n ↦ ?_⟩
    have hmem : |x n k| + ε ∈ Icc ε (M + ε) :=
      ⟨by linarith [abs_nonneg (x n k)], by linarith [hcoord_le n k]⟩
    rw [hs_eq n k]
    exact ⟨htMin hmem, htMax hmem⟩
  choose sMin sMax hsMin_pos hs_bd using hs_bounds
  have hs_abs_zero : ∀ k : Fin N, Tendsto (fun n ↦ s n k * (|x (n + 1) k| - |x n k|))
      atTop (𝓝 0) := fun k ↦ tendsto_zero_iff_norm_tendsto_zero.2 <| by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (habs_diff_zero k).abs.const_mul (sMax k))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hseq.weight_mem n k).1]
    exact mul_le_mul_of_nonneg_right (hs_bd k n).2 (abs_nonneg _)
  have hgap_sum_zero : Tendsto (fun n ↦ ∑ k : Fin N,
      ((x (n + 1) k - x n k) * s n k * ξ n k - s n k * (|x (n + 1) k| - |x n k|)))
      atTop (𝓝 0) := by
    simpa [Finset.sum_sub_distrib] using
      hsum_term_zero.sub (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hs_abs_zero k)
  have hgap_nonneg : ∀ n k,
      0 ≤ (x (n + 1) k - x n k) * s n k * ξ n k - s n k * (|x (n + 1) k| - |x n k|) := fun n k ↦ by
    have h1 : ξ n k * x (n + 1) k = |x (n + 1) k| := (hξ_mem n k).2
    have h2 : ξ n k * x n k ≤ |x n k| := mul_le_abs_of_mem_absSubdiff (hξ_mem n k) (x n k)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : |x (n + 1) k| - |x n k| ≤
      (x (n + 1) k - x n k) * ξ n k) (hseq.weight_mem n k).1
    linarith
  have hcoord_zero : ∀ k : Fin N, Tendsto (fun n ↦ x (n + 1) k - x n k) atTop (𝓝 0) := by
    intro k
    have hgap_k : Tendsto (fun n ↦
        (x (n + 1) k - x n k) * s n k * ξ n k - s n k * (|x (n + 1) k| - |x n k|))
        atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ hgap_nonneg n k) (fun n ↦
        Finset.single_le_sum (fun j _ ↦ hgap_nonneg n j) (Finset.mem_univ k)) hgap_sum_zero
    have hprod_s_zero : Tendsto (fun n ↦ (x (n + 1) k - x n k) * s n k * ξ n k) atTop (𝓝 0) := by
      simpa using hgap_k.add (hs_abs_zero k)
    have hprod_zero : Tendsto (fun n ↦ |(x (n + 1) k - x n k) * ξ n k|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
        (by simpa using hprod_s_zero.abs.const_mul (sMin k)⁻¹)
      have h1 : sMin k * |(x (n + 1) k - x n k) * ξ n k| ≤
          |(x (n + 1) k - x n k) * s n k * ξ n k| := by
        rw [show (x (n + 1) k - x n k) * s n k * ξ n k =
            s n k * ((x (n + 1) k - x n k) * ξ n k) by ring,
          abs_mul (s n k) ((x (n + 1) k - x n k) * ξ n k),
          abs_of_nonneg (hseq.weight_mem n k).1]
        exact mul_le_mul_of_nonneg_right (hs_bd k n).1 (abs_nonneg _)
      simpa [inv_mul_cancel_left₀ (hsMin_pos k).ne'] using
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hsMin_pos k)).le
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (habs_diff_zero k).abs.max hprod_zero)
    rw [Real.norm_eq_abs]
    by_cases h0 : x (n + 1) k = 0
    · refine le_trans ?_ (le_max_left _ _)
      rw [h0, zero_sub, abs_neg, abs_zero, zero_sub, abs_neg, abs_abs]
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_eq_one_of_mem_absSubdiff_of_ne_zero h0 (hξ_mem n k), mul_one]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ (hcoord_zero k).abs)
  have hsq : ‖x (n + 1) - x n‖ ^ 2 ≤ (∑ k : Fin N, |x (n + 1) k - x n k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin N, ‖(x (n + 1) - x n) k‖ ^ 2 = |x (n + 1) k - x n k| ^ 2 := fun k ↦ by
      rw [Real.norm_eq_abs]; rfl
    simp_rw [hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  have hsum_nonneg : 0 ≤ ∑ k : Fin N, |x (n + 1) k - x n k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  nlinarith [norm_nonneg (x (n + 1) - x n)]

/-- Existence of a cluster point of any bounded IRL1 sequence in `EuclideanSpace ℝ (Fin N)`. -/
theorem irl1_exists_clusterPt {φ : Fin N → ℝ → ℝ}
    (hmono : ∀ k, MonotoneOn (φ k) (Ici 0))
    (hnonneg : ∀ k, 0 ≤ φ k 0)
    (hcoerc : ∀ k, Tendsto (φ k) atTop atTop)
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s) :
    ∃ xBar : EuclideanSpace ℝ (Fin N), MapClusterPt xBar atTop x := by
  obtain ⟨M, _, hM⟩ := irl1_bounded hmono hnonneg hcoerc hα hε hseq
  obtain ⟨xBar, _, φ_idx, hmono_idx, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) M).tendsto_subseq
      fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hM n
  exact ⟨xBar, hlim.mapClusterPt.of_comp hmono_idx.tendsto_atTop⟩

/-- **Clarke stationarity of every cluster point** (third conclusion of Proposition 6.2): under
the hypotheses of `irl1_tendsto_step_zero`, every cluster point `xBar` of
the IRL1 sequence `(x n)` is a Clarke stationary point of `irl1Obj φ A y α ε`. -/
theorem irl1_isClarkeStationary_of_clusterPt {φ : Fin N → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Ici 0) (φ k))
    (hmono : ∀ k, MonotoneOn (φ k) (Ici 0))
    (hnonneg : ∀ k, 0 ≤ φ k 0)
    (hcoerc : ∀ k, Tendsto (φ k) atTop atTop)
    (hdiff : ∀ k, ∀ t > 0, DifferentiableAt ℝ (φ k) t)
    (hcont_deriv : ∀ k, ContinuousOn (deriv (φ k)) (Ioi 0))
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y} {y : Y} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hsc : ∀ k, ∀ L ≥ ε, IsSeqConsistentOn (fun t ↦ -φ k t) (Icc ε L))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {s : ℕ → Fin N → ℝ}
    (hseq : IsIRL1Seq φ A y α ε x s)
    {xBar : EuclideanSpace ℝ (Fin N)} (hclust : MapClusterPt xBar atTop x) :
    IsClarkeStationary (irl1Obj φ A y α ε) xBar := by
  have hstep_zero := irl1_tendsto_step_zero hconc hmono hnonneg hcoerc hdiff hcont_deriv
    hα hε hsc hseq
  obtain ⟨idx, hidx_mono, hidx_lim⟩ := hclust.tendsto_subseq
  let idx' : ℕ → ℕ := fun j ↦ idx (j + 1) - 1
  have hidx'_succ : ∀ j, idx' j + 1 = idx (j + 1) := fun j ↦
    Nat.sub_add_cancel (le_trans (Nat.succ_le_succ (Nat.zero_le j)) (hidx_mono.id_le _))
  have hidx'_top : Tendsto idx' atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun j hj ↦ ?_⟩
    have hge : b + 1 ≤ idx (j + 1) := le_trans (Nat.add_le_add_right hj 1) (hidx_mono.id_le _)
    dsimp only [idx']; omega
  have hx_succ_lim : Tendsto (fun j ↦ x (idx' j + 1)) atTop (𝓝 xBar) :=
    (hidx_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [hidx'_succ]
  have hx_prev_lim : Tendsto (fun j ↦ x (idx' j)) atTop (𝓝 xBar) := by
    simpa using hx_succ_lim.sub (hstep_zero.comp hidx'_top)
  choose ξ hξ_mem hξ_opt using fun n ↦
    exists_absSubdiff_optimality_of_isWeightedL1Min hα.le
      (fun k ↦ (hseq.weight_mem n k).1) (hseq.step_min n)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨ξBar, _, sub, hsub_mono, hξ_lim⟩ := hbox.tendsto_subseq
    (fun j k _ ↦ abs_le.1 (hξ_mem (idx' j) k).1)
  have hξBar_mem : ∀ k, ξBar k ∈ absSubdiff (xBar k) := fun k ↦
    absSubdiff_closed_graph
      (((EuclideanSpace.proj k).continuous.tendsto xBar).comp
        (hx_succ_lim.comp hsub_mono.tendsto_atTop))
      ((continuous_apply k).tendsto ξBar |>.comp hξ_lim)
      fun j ↦ hξ_mem (idx' (sub j)) k
  have hs_eq : ∀ n k, s n k = deriv (φ k) (|x n k| + ε) := fun n k ↦
    eq_deriv_of_mem_superdiffReal (add_pos_of_nonneg_of_pos (abs_nonneg _) hε)
      (hdiff k _ (add_pos_of_nonneg_of_pos (abs_nonneg _) hε)) (hseq.weight_mem n k)
  have hkkt : ∀ k, (A.adjoint (A xBar - y)) k + α * deriv (φ k) (|xBar k| + ε) * ξBar k = 0 := by
    intro k
    have hx_succ_sub : Tendsto (fun j ↦ x (idx' (sub j) + 1)) atTop (𝓝 xBar) :=
      hx_succ_lim.comp hsub_mono.tendsto_atTop
    have hx_prev_sub : Tendsto (fun j ↦ x (idx' (sub j))) atTop (𝓝 xBar) :=
      hx_prev_lim.comp hsub_mono.tendsto_atTop
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ (A.adjoint (A z - y)) k) :=
      (EuclideanSpace.proj k).continuous.comp
        (A.adjoint.continuous.comp (A.continuous.sub continuous_const))
    have hgrad_lim : Tendsto (fun j ↦ (A.adjoint (A (x (idx' (sub j) + 1)) - y)) k)
        atTop (𝓝 ((A.adjoint (A xBar - y)) k)) := (hc.tendsto xBar).comp hx_succ_sub
    have harg_lim : Tendsto (fun j ↦ |x (idx' (sub j)) k| + ε) atTop (𝓝 (|xBar k| + ε)) :=
      (((EuclideanSpace.proj k).continuous.abs.add continuous_const).tendsto xBar).comp hx_prev_sub
    have hderiv_lim : Tendsto (fun j ↦ s (idx' (sub j)) k) atTop
        (𝓝 (deriv (φ k) (|xBar k| + ε))) := by
      have hpos : 0 < |xBar k| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
      exact (((hcont_deriv k).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp harg_lim).congr
        fun j ↦ (hs_eq _ k).symm
    have hξk_lim : Tendsto (fun j ↦ ξ (idx' (sub j)) k) atTop (𝓝 (ξBar k)) :=
      (continuous_apply k).tendsto ξBar |>.comp hξ_lim
    have hαd : Tendsto (fun j ↦ α * s (idx' (sub j)) k) atTop
        (𝓝 (α * deriv (φ k) (|xBar k| + ε))) :=
      (tendsto_const_nhds (x := α)).mul hderiv_lim
    have htot := hgrad_lim.add (hαd.mul hξk_lim)
    exact tendsto_nhds_unique htot (tendsto_const_nhds.congr fun j ↦ (hξ_opt (idx' (sub j)) k).symm)
  exact isClarkeStationary_irl1Obj_of_kkt hα.le hε
    (fun k ↦ hdiff k _ (add_pos_of_nonneg_of_pos (abs_nonneg _) hε))
    (fun k ↦ (deriv_pos_of_concaveOn_tendsto_atTop (hconc k) (hmono k) (hcoerc k)
      (add_pos_of_nonneg_of_pos (abs_nonneg _) hε)
      (hdiff k _ (add_pos_of_nonneg_of_pos (abs_nonneg _) hε))).le)
    hξBar_mem hkkt

end Convergence

/-! ### Remark 6.3: Sequential consistency of power and log-power penalties -/

/-- Strong convexity of `t ↦ -(t ^ p)` on `[ε, L]` for `0 < p < 1` and `0 < ε ≤ L`. -/
theorem strongConvexOn_neg_rpow {p ε L : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (_hL : ε ≤ L) :
    StrongConvexOn (Icc ε L) (p * (1 - p) * L ^ (p - 2)) (fun t : ℝ ↦ -(t ^ p)) := by
  refine strongConvexOn_Icc_of_deriv2_ge
    (g' := fun t : ℝ ↦ -(p * t ^ (p - 1))) ?_ ?_ ?_
  · exact (continuousOn_id.rpow_const fun t ht ↦ by
      left; exact (lt_of_lt_of_le hε ht.1).ne').neg
  · intro t ht
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl (lt_trans hε ht.1).ne')).neg
  · intro t ht
    have ht_pos : 0 < t := lt_trans hε ht.1
    have hd : HasDerivAt (fun x : ℝ ↦ -(p * x ^ (p - 1)))
        (p * (1 - p) * t ^ (p - 2)) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht_pos.ne')).const_mul p).neg
      convert h1 using 1; rw [show p - 1 - 1 = p - 2 by ring]; ring
    refine ⟨p * (1 - p) * t ^ (p - 2), hd, ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (by linarith))
      (mul_nonneg hp₀.le (sub_nonneg.2 hp₁.le))

/-- **Remark 6.3 (power penalty)**: for `0 < p < 1` and `0 < ε ≤ L`, `t ↦ -(t ^ p)` is
sequentially consistent on `[ε, L]`. -/
theorem isSeqConsistentOn_neg_rpow {p ε L : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (hL : ε ≤ L) :
    IsSeqConsistentOn (fun t : ℝ ↦ -(t ^ p)) (Icc ε L) := by
  have hμ : 0 < p * (1 - p) * L ^ (p - 2) :=
    mul_pos (mul_pos hp₀ (sub_pos.2 hp₁)) (Real.rpow_pos_of_pos (lt_of_lt_of_le hε hL) _)
  refine isSeqConsistentOn_of_strongConvexOn hμ (strongConvexOn_neg_rpow hp₀ hp₁ hε hL)
    fun t ht ↦ (Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (lt_of_lt_of_le hε ht.1).ne')).neg.differentiableAt

/-- Strong convexity of `t ↦ -Real.log (t ^ p + 1)` on `[ε, L]` for `0 < p < 1` and `0 < ε ≤ L`.
-/
theorem strongConvexOn_neg_log_rpow {p ε L : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (hL : ε ≤ L) :
    StrongConvexOn (Icc ε L) (p * (1 - p) * L ^ (p - 2) / (L ^ p + 1) ^ 2)
      (fun t : ℝ ↦ -Real.log (t ^ p + 1)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hε hL
  refine strongConvexOn_Icc_of_deriv2_ge
    (g' := fun t ↦ -(p * t ^ (p - 1) / (t ^ p + 1))) ?_ ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
    have hden : t ^ p + 1 ≠ 0 := by positivity
    exact (((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).add_const 1).log
      hden).neg.continuousAt.continuousWithinAt
  · intro t ht
    have ht_pos : 0 < t := lt_trans hε ht.1
    have hden : t ^ p + 1 ≠ 0 := by positivity
    exact (((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).add_const 1).log hden).neg
  · intro t ht
    have ht_pos : 0 < t := lt_trans hε ht.1
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hden_pos : 0 < t ^ p + 1 := by positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ p * x ^ (p - 1)) (p * (p - 1) * t ^ (p - 2)) t := by
      have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht_pos.ne')).const_mul p
      convert h using 1; rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ p + 1) (p * t ^ (p - 1)) t :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).add_const 1
    refine ⟨_, (hnum.div hden hden_pos.ne').neg, ?_⟩
    rw [show -((p * (p - 1) * t ^ (p - 2) * (t ^ p + 1) -
        p * t ^ (p - 1) * (p * t ^ (p - 1))) / (t ^ p + 1) ^ 2) =
      (p * (1 - p) * t ^ (p - 2) * (t ^ p + 1) + p ^ 2 * (t ^ (p - 1)) ^ 2) /
        (t ^ p + 1) ^ 2 by ring]
    have hnum_ge : p * (1 - p) * L ^ (p - 2) ≤
        p * (1 - p) * t ^ (p - 2) * (t ^ p + 1) + p ^ 2 * (t ^ (p - 1)) ^ 2 := by
      have h1 : p * (1 - p) * L ^ (p - 2) ≤ p * (1 - p) * t ^ (p - 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (by linarith))
          (mul_nonneg hp₀.le (sub_nonneg.2 hp₁.le))
      have h2 : p * (1 - p) * t ^ (p - 2) ≤ p * (1 - p) * t ^ (p - 2) * (t ^ p + 1) := by
        have hpos1 : 0 ≤ p * (1 - p) * t ^ (p - 2) :=
          mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.2 hp₁.le)) (Real.rpow_pos_of_pos ht_pos _).le
        nlinarith
      have h3 : 0 ≤ p ^ 2 * (t ^ (p - 1)) ^ 2 := by positivity
      linarith
    have hden_le : (t ^ p + 1) ^ 2 ≤ (L ^ p + 1) ^ 2 := by
      have htp_le : t ^ p ≤ L ^ p := Real.rpow_le_rpow ht_pos.le ht.2.le hp₀.le
      nlinarith
    have hnum_nonneg : 0 ≤ p * (1 - p) * L ^ (p - 2) :=
      mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.2 hp₁.le)) (Real.rpow_pos_of_pos hL_pos _).le
    exact (div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hden_pos) hden_le).trans
      (div_le_div_of_nonneg_right hnum_ge (sq_nonneg _))

/-- **Remark 6.3 (log-power penalty)**: for `0 < p < 1` and `0 < ε ≤ L`,
`t ↦ -Real.log (t ^ p + 1)` is sequentially consistent on `[ε, L]`. -/
theorem isSeqConsistentOn_neg_log_rpow {p ε L : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hε : 0 < ε) (hL : ε ≤ L) :
    IsSeqConsistentOn (fun t : ℝ ↦ -Real.log (t ^ p + 1)) (Icc ε L) := by
  have hμ : 0 < p * (1 - p) * L ^ (p - 2) / (L ^ p + 1) ^ 2 := by
    have hLp : 0 ≤ L ^ p := Real.rpow_nonneg (lt_of_lt_of_le hε hL).le p
    exact div_pos (mul_pos (mul_pos hp₀ (sub_pos.2 hp₁))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hε hL) _)) (sq_pos_of_pos (by linarith))
  refine isSeqConsistentOn_of_strongConvexOn hμ (strongConvexOn_neg_log_rpow hp₀ hp₁ hε hL)
    fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le hε ht.1
  have hden : t ^ p + 1 ≠ 0 := by positivity
  exact (((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).add_const 1).log
    hden).neg.differentiableAt

/-! ### Non-degenerate 2D intended-domain witness -/

private lemma exists_irl1_seq_rpow {N : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y]
    {p : Fin N → ℝ} (hp₀ : ∀ k, 0 < p k) (hp₁ : ∀ k, p k < 1)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] Y) (y : Y) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin N)) (s : ℕ → Fin N → ℝ),
      x 0 = x₀ ∧ IsIRL1Seq (fun k t ↦ t ^ p k) A y α ε x s := by
  let w : EuclideanSpace ℝ (Fin N) → Fin N → ℝ :=
    fun z k ↦ p k * (|z k| + ε) ^ (p k - 1)
  have hw_pos : ∀ z k, 0 < w z k := fun z k ↦
    mul_pos (hp₀ k) (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hε) _)
  have hw_mem : ∀ z k, w z k ∈ superdiffReal (fun t ↦ t ^ p k) (|z k| + ε) := fun z k ↦ by
    have hpos : 0 < |z k| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    exact mem_superdiffReal_of_hasDerivAt (Real.concaveOn_rpow (hp₀ k).le (hp₁ k).le)
      (fun a ha _ _ hab ↦ Real.rpow_le_rpow ha hab (hp₀ k).le) hpos.le
      (Real.hasDerivAt_rpow_const (p := p k) (Or.inl hpos.ne'))
  choose step hstep_min using fun z ↦ exists_isWeightedL1Min A y hα (hw_pos z)
  let x : ℕ → EuclideanSpace ℝ (Fin N) := Nat.rec x₀ fun _ z ↦ step z
  exact ⟨x, fun n ↦ w (x n), rfl, fun n ↦ hstep_min (x n), fun n k ↦ hw_mem (x n) k⟩

/-- Concrete non-degenerate 2D witness satisfying all hypotheses of Propositions 6.1 and 6.2:
with `N = 2`, `Y = EuclideanSpace ℝ (Fin 2)`, `A = id`, `y = (1, 2) ≠ 0`, variable exponents
`p = ![1 / 2, 2 / 3]`, `α = 1`, `ε = 1 / 4`, there exists an IRL1 sequence `(x, s)` starting at
`x 0 = 0` that satisfies monotone descent, `x (n + 1) - x n → 0`, and admits a Clarke stationary
cluster point `xBar`. -/
theorem irl1_witness_2d_exists_stationary_clusterPt :
    let φ : Fin 2 → ℝ → ℝ := fun k t ↦ t ^ (![(1 / 2 : ℝ), (2 / 3 : ℝ)] k)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let y : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℕ → Fin 2 → ℝ) (xBar : EuclideanSpace ℝ (Fin 2)),
      IsIRL1Seq φ A y 1 (1 / 4) x s ∧
      Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) ∧
      MapClusterPt xBar atTop x ∧
      IsClarkeStationary (irl1Obj φ A y 1 (1 / 4)) xBar := by
  intro φ A y
  let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), (2 / 3 : ℝ)]
  have hp₀ : ∀ k, 0 < p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp₁ : ∀ k, p k < 1 := fun k ↦ by fin_cases k <;> norm_num [p]
  have hconc : ∀ k, ConcaveOn ℝ (Ici 0) (φ k) := fun k ↦
    Real.concaveOn_rpow (hp₀ k).le (hp₁ k).le
  have hmono : ∀ k, MonotoneOn (φ k) (Ici 0) := fun k a ha _ _ hab ↦
    Real.rpow_le_rpow ha hab (hp₀ k).le
  have hnonneg : ∀ k, 0 ≤ φ k 0 := fun k ↦ Real.rpow_nonneg le_rfl (p k)
  have hcoerc : ∀ k, Tendsto (φ k) atTop atTop := fun k ↦ tendsto_rpow_atTop (hp₀ k)
  have hdiff : ∀ k, ∀ t > 0, DifferentiableAt ℝ (φ k) t := fun k t ht ↦
    (Real.hasDerivAt_rpow_const (p := p k) (Or.inl ht.ne')).differentiableAt
  have hcont_deriv : ∀ k, ContinuousOn (deriv (φ k)) (Ioi 0) := fun k ↦ by
    have heq : EqOn (deriv (φ k)) (fun t : ℝ ↦ p k * t ^ (p k - 1)) (Ioi 0) := fun t ht ↦
      (Real.hasDerivAt_rpow_const (p := p k) (Or.inl (mem_Ioi.1 ht).ne')).deriv
    exact (continuousOn_const.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.1 ht).ne')).congr heq
  have hsc : ∀ k, ∀ L ≥ (1 / 4 : ℝ), IsSeqConsistentOn (fun t ↦ -φ k t) (Icc (1 / 4) L) :=
    fun k L hL ↦ isSeqConsistentOn_neg_rpow (hp₀ k) (hp₁ k) (by norm_num) hL
  obtain ⟨x, s, _, hseq⟩ :=
    exists_irl1_seq_rpow hp₀ hp₁ A y (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4) 0
  have hstep := irl1_tendsto_step_zero hconc hmono hnonneg hcoerc hdiff hcont_deriv
    (by norm_num) (by norm_num) hsc hseq
  obtain ⟨xBar, hclust⟩ := irl1_exists_clusterPt hmono hnonneg hcoerc
    (by norm_num) (by norm_num) hseq
  have hstat := irl1_isClarkeStationary_of_clusterPt hconc hmono hnonneg hcoerc hdiff hcont_deriv
    (by norm_num) (by norm_num) hsc hseq hclust
  exact ⟨x, s, xBar, hseq, hstep, hclust, hstat⟩

end Papers.arxiv_2111_06281
