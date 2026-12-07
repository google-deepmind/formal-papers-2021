module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2110_01278.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Proximable Mode Regularization Penalties and Unimodal Constraint Sets

Closed-form proximal operators, homogeneity laws, closedness, proximal-resolvent existence, and
non-convex non-uniqueness for the mode-wise regularization penalties and hard constraints of
Section 4.7 and Table 2 (``): non-negativity, graph Laplacian quadratic
regularization, discrete total variation, unimodality, and non-negative unimodality.

## Main declarations

* `Papers.arxiv_2110_01278.nonnegCone`, `Papers.arxiv_2110_01278.isClosed_nonnegCone`,
  `Papers.arxiv_2110_01278.nonnegProx`,
  `Papers.arxiv_2110_01278.isMinOn_nonnegCone_iff_eq_nonnegProx`,
  `Papers.arxiv_2110_01278.moreauYosidaResolvent_nonnegCone`,
  `Papers.arxiv_2110_01278.proximalMap_nonnegCone` — non-negative orthant and its proximal map.
* `Papers.arxiv_2110_01278.tvPenalty`, `Papers.arxiv_2110_01278.tvPenalty_eq_zero_iff`,
  `Papers.arxiv_2110_01278.tvPenalty_smul` — discrete total variation seminorm and properties.
* `Papers.arxiv_2110_01278.graphLaplacianMatrix`, `Papers.arxiv_2110_01278.graphLaplacianProx`,
  `Papers.arxiv_2110_01278.graphLaplacianProx_isUniqueMin`,
  `Papers.arxiv_2110_01278.graphLaplacianProx_rho_one`,
  `Papers.arxiv_2110_01278.graphLaplacian_unscaled_formula_counterexample` — graph Laplacian
  quadratic penalty, repaired proximal operator, and 2-vertex counterexample.
* `Papers.arxiv_2110_01278.unimodalSet`,
  `Papers.arxiv_2110_01278.mem_unimodalSet_iff_exists_peak`,
  `Papers.arxiv_2110_01278.isClosed_unimodalSet`,
  `Papers.arxiv_2110_01278.isClosed_unimodalSet_inter_nonnegCone`,
  `Papers.arxiv_2110_01278.moreauYosidaResolvent_unimodalSet_nonempty`,
  `Papers.arxiv_2110_01278.moreauYosidaResolvent_unimodalNonneg_nonempty`,
  `Papers.arxiv_2110_01278.not_convex_unimodalSet_three`,
  `Papers.arxiv_2110_01278.exists_nonunique_moreauYosidaResolvent_unimodalSet` — discrete
  unimodal and non-negative unimodal constraint sets, peak characterization, resolvent
  non-emptiness, non-convexity, and non-unique proximal solutions.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* ``, `` (lines 422–444): `nonnegCone` through
  `exists_nonunique_moreauYosidaResolvent_unimodalSet`.

## Formalization Notes

In `arXiv:2110.01278v3`, Table 2 (``, `main.tex:435`), the unit-step proximal
operator of the graph Laplacian penalty `xᵀ L x` under Equation (17) (``,
`main.tex:224`) is printed as `(L + 0.5 I)⁻¹ x`, omitting the numerator factor `0.5` from
`2 L y + (y - x) = 0`. It is repaired here to
`(0.5 : ℝ) • ((L + (0.5 : ℝ) • 1)⁻¹ *ᵥ x) = (2 • L + 1)⁻¹ *ᵥ x` alongside a counterexample on the
connected 2-vertex path graph (`graphLaplacian_unscaled_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius NNReal

/-! ### 1. Non-Negative Orthant and Thresholding Proximal Operator -/

/-- Non-negative orthant `{ x ∈ ℝ^n | ∀ i, 0 ≤ x_i }` in Euclidean `n`-space. -/
def nonnegCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := { x | ∀ i : Fin n, 0 ≤ x i }

/-- Definitional characterization of `nonnegCone`. -/
theorem nonnegCone_def (n : ℕ) :
    nonnegCone n = { x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i } := by rfl

/-- Membership in `nonnegCone n` holds iff every coordinate is non-negative. -/
@[simp] theorem mem_nonnegCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegCone n ↔ ∀ i : Fin n, 0 ≤ x i := by rfl

/-- The non-negative orthant `nonnegCone n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegCone (n : ℕ) : IsClosed (nonnegCone n) := by
  have hEq : nonnegCone n = ⋂ i : Fin n, { x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i } := by
    ext x; simp [mem_nonnegCone_iff]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- Coordinatewise thresholding operator `x ↦ (max(0, x_i))_i` projecting onto `nonnegCone n`. -/
def nonnegProx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max 0 (x i))

/-- Definitional formula for `nonnegProx`. -/
theorem nonnegProx_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    nonnegProx x = WithLp.toLp 2 (fun i ↦ max 0 (x i)) := by rfl

/-- Coordinate evaluation of `nonnegProx`. -/
@[simp] theorem nonnegProx_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonnegProx x i = max 0 (x i) := by rfl

/-- Coordinatewise thresholding always produces a vector in `nonnegCone n`. -/
theorem nonnegProx_mem_nonnegCone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    nonnegProx x ∈ nonnegCone n := by rw [mem_nonnegCone_iff]; intro _; simp

private lemma euclideanSpace_norm_sub_sq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ ^ 2 = ∑ i : Fin n, (u i - v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma nonnegProx_strong_sq_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ nonnegCone n) :
    ‖nonnegProx x - x‖ ^ 2 + ‖y - nonnegProx x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  rw [euclideanSpace_norm_sub_sq, euclideanSpace_norm_sub_sq, euclideanSpace_norm_sub_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : 0 ≤ y i := (mem_nonnegCone_iff.mp hy) i
  simp only [nonnegProx_apply]
  rcases le_or_gt 0 (x i) with hxi | hxi
  · rw [max_eq_right hxi]; linarith
  · rw [max_eq_left hxi.le]; nlinarith

/-- Coordinatewise thresholding minimizes `(1 / 2) ‖y - x‖²` over `nonnegCone n`. -/
theorem nonnegProx_isMinOn {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ (1 / 2 : ℝ) * ‖y - x‖ ^ 2) (nonnegCone n) (nonnegProx x) := by
  rw [isMinOn_iff]; intro y hy
  linarith [nonnegProx_strong_sq_le x hy, sq_nonneg ‖y - nonnegProx x‖]

/-- Among points `y ∈ nonnegCone n`, `nonnegProx x` uniquely minimizes `(1 / 2) ‖z - x‖²`. -/
theorem isMinOn_nonnegCone_iff_eq_nonnegProx {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ nonnegCone n) :
    IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2) (nonnegCone n) y ↔ y = nonnegProx x := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ nonnegProx_isMinOn x⟩
  have hle := isMinOn_iff.mp hmin (nonnegProx x) (nonnegProx_mem_nonnegCone x)
  have heq : ‖y - nonnegProx x‖ = 0 := by
    nlinarith [nonnegProx_strong_sq_le x hy, norm_nonneg (y - nonnegProx x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

private lemma mem_moreauYosidaResolvent_charIndicator_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty) {τ : ℝ≥0} (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator S) τ x ↔
      y ∈ S ∧ IsMinOn (fun z ↦ ‖z - x‖ ^ 2) S y := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  have hpos : (0 : ℝ) < 2 * (τ : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr hτ)
  have hdist : ∀ z : EuclideanSpace ℝ (Fin n), dist x z ^ 2 = ‖z - x‖ ^ 2 := fun z ↦ by
    rw [dist_comm, dist_eq_norm]
  simp_rw [hdist]
  refine ⟨fun hmin ↦ ?_, fun ⟨hyS, hmin⟩ z ↦ ?_⟩
  · by_cases hyS : y ∈ S
    · refine ⟨hyS, isMinOn_iff.mpr fun z hzS ↦ ?_⟩
      have hspec := hmin z
      rw [VariationalAnalysis.charIndicator_of_mem hyS,
        VariationalAnalysis.charIndicator_of_mem hzS, zero_add, zero_add,
        EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right hpos] at hspec
      exact hspec
    · exfalso
      rcases hSne with ⟨w, hw⟩
      have hspec := hmin w
      rw [VariationalAnalysis.charIndicator_of_notMem hyS,
        VariationalAnalysis.charIndicator_of_mem hw,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), zero_add, top_le_iff] at hspec
      exact EReal.coe_ne_top _ hspec
  · rw [VariationalAnalysis.charIndicator_of_mem hyS, zero_add]
    by_cases hzS : z ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hzS, zero_add, EReal.coe_le_coe_iff,
        div_le_div_iff_of_pos_right hpos]
      exact isMinOn_iff.mp hmin z hzS
    · rw [VariationalAnalysis.charIndicator_of_notMem hzS,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- The Moreau-Yosida resolvent of `charIndicator (nonnegCone n)` at step `1` equals
`{nonnegProx x}`. -/
theorem moreauYosidaResolvent_nonnegCone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator (nonnegCone n)) 1 x =
      {nonnegProx x} := by
  ext y
  rw [Set.mem_singleton_iff,
    mem_moreauYosidaResolvent_charIndicator_iff ⟨nonnegProx x, nonnegProx_mem_nonnegCone x⟩
      (zero_lt_one' ℝ≥0)]
  refine ⟨fun ⟨hy, hmin⟩ ↦ (isMinOn_nonnegCone_iff_eq_nonnegProx x hy).mp
    (isMinOn_iff.mpr fun z hz ↦ by linarith [isMinOn_iff.mp hmin z hz]),
    fun h ↦ h ▸ ⟨nonnegProx_mem_nonnegCone x,
      isMinOn_iff.mpr fun z hz ↦ by linarith [isMinOn_iff.mp (nonnegProx_isMinOn x) z hz]⟩⟩

/-- The Hilbert proximal map of `charIndicator (nonnegCone n)` at step `1` equals `nonnegProx x`. -/
theorem proximalMap_nonnegCone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator (nonnegCone n)) 1 x = nonnegProx x := by
  have hne : (TauCeti.moreauYosidaResolvent
      (VariationalAnalysis.charIndicator (nonnegCone n)) 1 x).Nonempty := by
    rw [moreauYosidaResolvent_nonnegCone]; exact Set.singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [moreauYosidaResolvent_nonnegCone, Set.mem_singleton_iff] at hmem

/-! ### 2. Discrete Total Variation and Graph Laplacian Regularization -/

/-- Discrete total variation seminorm `∑_{i < n} |x_{i+1} - x_i|` on `Fin (n + 1) → ℝ`. -/
def tvPenalty {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := ∑ i : Fin n, |x i.succ - x i.castSucc|

/-- Definitional formula for `tvPenalty`. -/
theorem tvPenalty_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    tvPenalty x = ∑ i : Fin n, |x i.succ - x i.castSucc| := by rfl

/-- The total variation seminorm is everywhere non-negative. -/
theorem tvPenalty_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) : 0 ≤ tvPenalty x := by
  rw [tvPenalty_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The total variation seminorm vanishes iff all coordinates of `x` are equal. -/
theorem tvPenalty_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → ℝ) :
    tvPenalty x = 0 ↔ ∀ i j : Fin (n + 1), x i = x j := by
  rw [tvPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by rw [h i.succ i.castSucc, sub_self, abs_zero]⟩
  have hconst : ∀ (k : ℕ) (hk : k < n + 1), x ⟨k, hk⟩ = x 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hs := sub_eq_zero.mp (abs_eq_zero.mp
        (h ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Finset.mem_univ _)))
      exact hs.trans (ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hk)))
  exact fun i j ↦ (hconst i.1 i.2).trans (hconst j.1 j.2).symm

/-- The total variation seminorm is absolutely homogeneous of degree `1`. -/
theorem tvPenalty_smul {n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℝ) :
    tvPenalty (c • x) = |c| ^ (1 : ℝ) * tvPenalty x := by
  rw [tvPenalty_def, tvPenalty_def, Real.rpow_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]

/-- Unnormalized graph Laplacian matrix `D - W` for edge weights `W`, with `D_{ii} = ∑_j W_{ij}`. -/
def graphLaplacianMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i ↦ ∑ j : Fin n, W i j) - W

/-- Definitional formula for `graphLaplacianMatrix`. -/
theorem graphLaplacianMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    graphLaplacianMatrix W = diagonal (fun i ↦ ∑ j : Fin n, W i j) - W := by rfl

/-- Entrywise formula for `graphLaplacianMatrix`. -/
@[simp] theorem graphLaplacianMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    graphLaplacianMatrix W i j = (if i = j then ∑ k : Fin n, W i k else 0) - W i j := by
  rw [graphLaplacianMatrix_def]; simp [Matrix.sub_apply, Matrix.diagonal_apply]

/-- For symmetric weights `Wᵀ = W`, `xᵀ L x` equals half the weighted sum of squared pairwise
coordinate differences. -/
theorem dotProduct_graphLaplacianMatrix_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : Wᵀ = W) (x : Fin n → ℝ) :
    dotProduct x (graphLaplacianMatrix W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 := by
  have hswap : (∑ i : Fin n, ∑ j : Fin n, W i j * x j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : W j i = W i j := by rw [← Matrix.transpose_apply W i j, hW_symm]
    rw [hji]
  have hexp : (∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2) =
      2 * (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j)) := by
    have hpt : ∀ i j : Fin n, W i j * (x i - x j) ^ 2 =
        (W i j * x i ^ 2 + W i j * x j ^ 2) - 2 * (W i j * (x i * x j)) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]; ring
  have hlhs : dotProduct x (graphLaplacianMatrix W *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) -
        ∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j) := by
    rw [graphLaplacianMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hexp]; ring

/-- For symmetric non-negative weights, `graphLaplacianMatrix W` is positive semidefinite. -/
theorem posSemidef_graphLaplacianMatrix {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : Wᵀ = W) (hW_nonneg : ∀ i j : Fin n, 0 ≤ W i j) :
    (graphLaplacianMatrix W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, graphLaplacianMatrix_def,
      Matrix.transpose_sub, Matrix.diagonal_transpose, hW_symm]
  · simp only [star_trivial, dotProduct_graphLaplacianMatrix_mulVec hW_symm x]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nonneg i j) (sq_nonneg _))

/-- The graph Laplacian quadratic form `x ↦ xᵀ L x` is absolutely homogeneous of degree `2`. -/
theorem dotProduct_graphLaplacianMatrix_smul {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) :
    dotProduct (c • x) (graphLaplacianMatrix W *ᵥ (c • x)) =
      |c| ^ (2 : ℝ) * dotProduct x (graphLaplacianMatrix W *ᵥ x) := by
  rw [show |c| ^ (2 : ℝ) = c ^ 2 by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- Scaled proximal operator `(L + (ρ / 2) I)⁻¹ *ᵥ ((ρ / 2) • x)` for the quadratic penalty
`y ↦ yᵀ L y` with penalty parameter `ρ`. -/
def graphLaplacianProx {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := (L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ((ρ / 2) • x)

/-- Definitional formula for `graphLaplacianProx`. -/
theorem graphLaplacianProx_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    graphLaplacianProx L ρ x =
      (L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ((ρ / 2) • x) := by rfl

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)))

private lemma posDef_add_half_smul_one {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hL : L.PosSemidef) (hρ : 0 < ρ) :
    (L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  exact Matrix.PosDef.posSemidef_add hL (posDef_smul_one (half_pos hρ))

private lemma mulVec_graphLaplacianProx {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hL : L.PosSemidef) (hρ : 0 < ρ) (x : Fin n → ℝ) :
    (L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ graphLaplacianProx L ρ x = (ρ / 2) • x := by
  set M := L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp (posDef_add_half_smul_one hL hρ).isUnit
  rw [graphLaplacianProx_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec]

/-- Equivalent cleared-denominator form `(2 • L + ρ • 1)⁻¹ *ᵥ (ρ • x)` of `graphLaplacianProx`. -/
theorem graphLaplacianProx_eq_two_smul_inv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hL : L.PosSemidef) (hρ : 0 < ρ) (x : Fin n → ℝ) :
    graphLaplacianProx L ρ x = (2 • L + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (ρ • x) := by
  set K := 2 • L + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hK_pd : K.PosDef :=
    Matrix.PosDef.posSemidef_add (by rw [two_smul]; exact hL.add hL) (posDef_smul_one hρ)
  have hK_det := (Matrix.isUnit_iff_isUnit_det K).mp hK_pd.isUnit
  have hK_eq : K = (2 : ℝ) • (L + (ρ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j; simp only [K, Matrix.add_apply, Matrix.smul_apply, two_smul, smul_eq_mul]; ring
  have hKy : K *ᵥ graphLaplacianProx L ρ x = ρ • x := by
    rw [hK_eq, Matrix.smul_mulVec, mulVec_graphLaplacianProx hL hρ x, smul_smul]; congr 1; ring
  rw [← hKy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hK_det, Matrix.one_mulVec]

/-- For `L` positive semidefinite and `0 < ρ`, `graphLaplacianProx L ρ x` is the unique global
minimizer of `y ↦ yᵀ L y + (ρ / 2) ∑_i (y_i - x_i)²`. -/
theorem graphLaplacianProx_isUniqueMin {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hL : L.PosSemidef) (hρ : 0 < ρ) (x y : Fin n → ℝ) :
    IsMinOn (fun z : Fin n → ℝ ↦ dotProduct z (L *ᵥ z) + (ρ / 2) * ∑ i : Fin n, (z i - x i) ^ 2)
      Set.univ y ↔ y = graphLaplacianProx L ρ x := by
  set y₀ := graphLaplacianProx L ρ x
  set Φ : (Fin n → ℝ) → ℝ := fun z ↦
    dotProduct z (L *ᵥ z) + (ρ / 2) * ∑ i : Fin n, (z i - x i) ^ 2
  have hL_symm : Lᵀ = L := (Matrix.isHermitian_iff_isSymm.mp hL.isHermitian).eq
  have hstat : L *ᵥ y₀ + (ρ / 2) • (y₀ - x) = 0 := by
    have hM := mulVec_graphLaplacianProx hL hρ x
    ext i; have hi := congr_fun hM i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢; linarith
  have hdecomp : ∀ z : Fin n → ℝ, Φ z = Φ y₀ + dotProduct (z - y₀) (L *ᵥ (z - y₀)) +
      (ρ / 2) * ∑ i : Fin n, (z i - y₀ i) ^ 2 := fun z ↦ by
    set d := z - y₀
    have hcross : dotProduct y₀ (L *ᵥ d) = dotProduct d (L *ᵥ y₀) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_symm, dotProduct_comm]
    have hquadL : dotProduct z (L *ᵥ z) =
        dotProduct y₀ (L *ᵥ y₀) + 2 * dotProduct d (L *ᵥ y₀) + dotProduct d (L *ᵥ d) := by
      rw [show z = y₀ + d from (add_sub_cancel y₀ z).symm, Matrix.mulVec_add, add_dotProduct,
        dotProduct_add, dotProduct_add, hcross]; ring
    have hquadN : (∑ i : Fin n, (z i - x i) ^ 2) =
        (∑ i : Fin n, (y₀ i - x i) ^ 2) + 2 * dotProduct d (y₀ - x) + ∑ i : Fin n, (d i) ^ 2 := by
      have hpt : ∀ i : Fin n, (z i - x i) ^ 2 =
          (y₀ i - x i) ^ 2 + 2 * (d i * (y₀ i - x i)) + (d i) ^ 2 := fun i ↦ by
        simp only [d, Pi.sub_apply]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hlin : dotProduct d (L *ᵥ y₀) + (ρ / 2) * dotProduct d (y₀ - x) = 0 := by
      have hd0 : dotProduct d (L *ᵥ y₀ + (ρ / 2) • (y₀ - x)) = 0 := by rw [hstat, dotProduct_zero]
      rwa [dotProduct_add, dotProduct_smul, smul_eq_mul] at hd0
    simp only [Φ, hquadL, hquadN, d, Pi.sub_apply]; linarith
  have hmin₀ : IsMinOn Φ Set.univ y₀ := isMinOn_univ_iff.mpr fun z ↦ by
    rw [hdecomp z]
    have h1 : 0 ≤ dotProduct (z - y₀) (L *ᵥ (z - y₀)) := by
      simpa using hL.dotProduct_mulVec_nonneg (z - y₀)
    linarith [mul_nonneg (half_pos hρ).le
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (z i - y₀ i))]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hmin₀⟩
  have hle : Φ y ≤ Φ y₀ := isMinOn_univ_iff.mp hy y₀
  rw [hdecomp y] at hle
  have h1 : 0 ≤ dotProduct (y - y₀) (L *ᵥ (y - y₀)) := by
    simpa using hL.dotProduct_mulVec_nonneg (y - y₀)
  have hsum_eq : ∑ i : Fin n, (y i - y₀ i) ^ 2 = 0 := by
    nlinarith [half_pos hρ, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (y i - y₀ i)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum_eq i (Finset.mem_univ i)))

/-- Repaired unit-step (`ρ = 1`) proximal operator identities and unique global optimality for
the graph Laplacian penalty `z ↦ zᵀ L z`. -/
theorem graphLaplacianProx_rho_one {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef)
    (x : Fin n → ℝ) :
    graphLaplacianProx L 1 x =
        (0.5 : ℝ) • ((L + (0.5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ x) ∧
      graphLaplacianProx L 1 x = (2 • L + (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ x ∧
      ∀ y : Fin n → ℝ,
        IsMinOn (fun z : Fin n → ℝ ↦
          dotProduct z (L *ᵥ z) + (1 / 2 : ℝ) * ∑ i : Fin n, (z i - x i) ^ 2) Set.univ y ↔
          y = graphLaplacianProx L 1 x := by
  exact ⟨by rw [graphLaplacianProx_def, show (1 / 2 : ℝ) = (0.5 : ℝ) by norm_num,
      Matrix.mulVec_smul],
    by simpa using graphLaplacianProx_eq_two_smul_inv hL zero_lt_one x,
    fun y ↦ graphLaplacianProx_isUniqueMin hL zero_lt_one x y⟩

/-- On the connected 2-vertex unit-weight path graph, all standing Laplacian assumptions hold at
`x = (1, 1)`, the repaired proximal point is `graphLaplacianProx L 1 x = (1, 1)`, whereas the
unscaled expression `(L + 0.5 • 1)⁻¹ *ᵥ x` equals `(2, 2)` and fails to minimize the objective. -/
theorem graphLaplacian_unscaled_formula_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := graphLaplacianMatrix W
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let y_unscaled : Fin 2 → ℝ := (L + (0.5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ x
    Wᵀ = W ∧ (∀ i j : Fin 2, 0 ≤ W i j) ∧ (∀ i : Fin 2, W i i = 0) ∧
      L.PosSemidef ∧ L ≠ 0 ∧ x ≠ 0 ∧ graphLaplacianProx L 1 x = x ∧
      y_unscaled = (fun _ ↦ 2) ∧
      ¬ IsMinOn (fun y : Fin 2 → ℝ ↦
        dotProduct y (L *ᵥ y) + (1 / 2 : ℝ) * ∑ i : Fin 2, (y i - x i) ^ 2)
        Set.univ y_unscaled := by
  intro W L x y_unscaled
  have hW_symm : Wᵀ = W := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hW_nonneg : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hL_psd : L.PosSemidef := posSemidef_graphLaplacianMatrix hW_symm hW_nonneg
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [L, W, Fin.sum_univ_two] at h00
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h00 := congr_fun h0 0; norm_num [x] at h00
  set M : Matrix (Fin 2) (Fin 2) ℝ := L + (0.5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM_pd : M.PosDef := by
    simpa [M, show (1 / 2 : ℝ) = (0.5 : ℝ) by norm_num] using
      posDef_add_half_smul_one hL_psd (ρ := 1) zero_lt_one
  have hM_two : M *ᵥ (fun _ : Fin 2 ↦ (2 : ℝ)) = x := by
    ext i; fin_cases i <;> simp [M, L, W, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hy_unscaled : y_unscaled = (fun _ : Fin 2 ↦ (2 : ℝ)) := by
    change M⁻¹ *ᵥ x = (fun _ : Fin 2 ↦ (2 : ℝ))
    rw [← hM_two, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit),
      Matrix.one_mulVec]
  have hprox : graphLaplacianProx L 1 x = x := by
    rw [(graphLaplacianProx_rho_one hL_psd x).1]
    change (0.5 : ℝ) • y_unscaled = x; rw [hy_unscaled]; ext _; norm_num [x]
  refine ⟨hW_symm, hW_nonneg, fun i ↦ by simp [W], hL_psd, hL_ne, hx_ne, hprox, hy_unscaled, ?_⟩
  rw [(graphLaplacianProx_rho_one hL_psd x).2.2 y_unscaled, hprox, hy_unscaled]
  intro heq; have h0 := congr_fun heq 0; norm_num [x] at h0

/-! ### 3. Discrete Unimodal and Non-Negative Unimodal Constraint Sets -/

/-- Discrete unimodal constraint set `𝒰 ⊆ ℝ^n`: vectors without interior strict valleys
(`min (x i) (x k) ≤ x j` whenever `i ≤ j ≤ k`), equivalently admitting a single
non-decreasing-then-non-increasing peak index when `0 < n`. -/
def unimodalSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | ∀ i j k : Fin n, i ≤ j → j ≤ k → min (x i) (x k) ≤ x j }

/-- Definitional characterization of `unimodalSet`. -/
theorem unimodalSet_def (n : ℕ) :
    unimodalSet n =
      { x : EuclideanSpace ℝ (Fin n) | ∀ i j k : Fin n, i ≤ j → j ≤ k → min (x i) (x k) ≤ x j } :=
  by rfl

/-- Membership characterization for `unimodalSet n`. -/
@[simp] theorem mem_unimodalSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unimodalSet n ↔ ∀ i j k : Fin n, i ≤ j → j ≤ k → min (x i) (x k) ≤ x j := by rfl

/-- The zero vector belongs to `unimodalSet n` for every `n`. -/
theorem zero_mem_unimodalSet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unimodalSet n := by
  rw [mem_unimodalSet_iff]; intro _ _ _ _ _; simp

/-- For `0 < n`, `x ∈ unimodalSet n` iff there exists a mode/peak index `m : Fin n` such that `x`
is non-decreasing up to `m` and non-increasing from `m` onwards. -/
theorem mem_unimodalSet_iff_exists_peak {n : ℕ} (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unimodalSet n ↔ ∃ m : Fin n,
      (∀ i j : Fin n, i ≤ j → j ≤ m → x i ≤ x j) ∧
      (∀ i j : Fin n, m ≤ i → i ≤ j → x j ≤ x i) := by
  rw [mem_unimodalSet_iff]
  refine ⟨fun hU ↦ ?_, fun ⟨m, hUp, hDown⟩ i j k hij hjk ↦ ?_⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ (fun t : Fin n ↦ x t) hne
    refine ⟨m, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · have hmin := hU i j m hij hjm
      rwa [min_eq_left (hm_max i (Finset.mem_univ i))] at hmin
    · have hmin := hU m i j hmi hij
      rwa [min_eq_right (hm_max j (Finset.mem_univ j))] at hmin
  · rcases le_total j m with hjm | hmj
    · exact (min_le_left _ _).trans (hUp i j hij hjm)
    · exact (min_le_right _ _).trans (hDown j k hmj hjk)

/-- The discrete unimodal constraint set `unimodalSet n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_unimodalSet (n : ℕ) : IsClosed (unimodalSet n) := by
  have hEq : unimodalSet n = ⋂ (i : Fin n) (j : Fin n) (k : Fin n) (_ : i ≤ j) (_ : j ≤ k),
      { x : EuclideanSpace ℝ (Fin n) | min (x i) (x k) ≤ x j } := by
    ext x; simp [mem_unimodalSet_iff]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le ((PiLp.continuous_apply 2 _ i).min (PiLp.continuous_apply 2 _ k))
        (PiLp.continuous_apply 2 _ j)

/-- The combined unimodal and non-negative set `unimodalSet n ∩ nonnegCone n` is closed. -/
theorem isClosed_unimodalSet_inter_nonnegCone (n : ℕ) :
    IsClosed (unimodalSet n ∩ nonnegCone n) :=
  (isClosed_unimodalSet n).inter (isClosed_nonnegCone n)

private lemma exists_isMinOn_norm_sub_sq_of_isClosed {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hClosed : IsClosed S) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y ∈ S, IsMinOn (fun z ↦ ‖z - x‖ ^ 2) S y := by
  let K := S ∩ Metric.closedBall x ‖x‖
  have hComp : IsCompact K := (isCompact_closedBall x ‖x‖).inter_left hClosed
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
    ⟨h0, by simp [Metric.mem_closedBall, dist_zero_left]⟩
  have hCont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ ^ 2) := by fun_prop
  obtain ⟨y, hyK, hMinK⟩ := hComp.exists_isMinOn ⟨0, h0K⟩ hCont.continuousOn
  refine ⟨y, hyK.1, isMinOn_iff.mpr fun z hzS ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall x ‖x‖
  · exact isMinOn_iff.mp hMinK z ⟨hzS, hzB⟩
  · have hy0 : ‖y - x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa using isMinOn_iff.mp hMinK 0 h0K
    have hlt : ‖x‖ < ‖z - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzB
    exact hy0.trans (sq_le_sq' (by linarith [norm_nonneg x]) hlt.le)

/-- For every `0 < τ` and `x ∈ ℝ^n`, the Moreau-Yosida resolvent of
`charIndicator (unimodalSet n)` is non-empty. -/
theorem moreauYosidaResolvent_unimodalSet_nonempty {n : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.moreauYosidaResolvent
      (VariationalAnalysis.charIndicator (unimodalSet n)) τ x).Nonempty :=
  let ⟨y, hyS, hMin⟩ := exists_isMinOn_norm_sub_sq_of_isClosed (isClosed_unimodalSet n)
    (zero_mem_unimodalSet n) x
  ⟨y, (mem_moreauYosidaResolvent_charIndicator_iff ⟨y, hyS⟩ hτ x y).mpr ⟨hyS, hMin⟩⟩

/-- For every `0 < τ` and `x ∈ ℝ^n`, the Moreau-Yosida resolvent of
`charIndicator (unimodalSet n ∩ nonnegCone n)` is non-empty. -/
theorem moreauYosidaResolvent_unimodalNonneg_nonempty {n : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.moreauYosidaResolvent
      (VariationalAnalysis.charIndicator (unimodalSet n ∩ nonnegCone n)) τ x).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ unimodalSet n ∩ nonnegCone n :=
    ⟨zero_mem_unimodalSet n, by rw [mem_nonnegCone_iff]; intro _; simp⟩
  obtain ⟨y, hyS, hMin⟩ :=
    exists_isMinOn_norm_sub_sq_of_isClosed (isClosed_unimodalSet_inter_nonnegCone n) h0 x
  exact ⟨y, (mem_moreauYosidaResolvent_charIndicator_iff ⟨y, hyS⟩ hτ x y).mpr ⟨hyS, hMin⟩⟩

/-- Neither `unimodalSet 3` nor `unimodalSet 3 ∩ nonnegCone 3` is convex in `ℝ^3`. -/
theorem not_convex_unimodalSet_three :
    ¬ Convex ℝ (unimodalSet 3) ∧ ¬ Convex ℝ (unimodalSet 3 ∩ nonnegCone 3) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he₀ : e₀ ∈ unimodalSet 3 ∩ nonnegCone 3 := by
    refine ⟨mem_unimodalSet_iff.mpr fun i j k hij hjk ↦ ?_, mem_nonnegCone_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [e₀]
    · fin_cases i <;> norm_num [e₀]
  have he₂ : e₂ ∈ unimodalSet 3 ∩ nonnegCone 3 := by
    refine ⟨mem_unimodalSet_iff.mpr fun i j k hij hjk ↦ ?_, mem_nonnegCone_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [e₂]
    · fin_cases i <;> norm_num [e₂]
  have hMidNot : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₂ ∉ unimodalSet 3 := fun hMem ↦ by
    have h012 := (mem_unimodalSet_iff.mp hMem) 0 1 2 (by decide) (by decide)
    norm_num [e₀, e₂] at h012
  refine ⟨fun hC ↦ hMidNot (hC he₀.1 he₂.1 (by positivity) (by positivity) (by norm_num)),
    fun hC ↦ hMidNot (hC he₀ he₂ (by positivity) (by positivity) (by norm_num)).1⟩

/-- Explicit non-uniqueness of the unit-step proximal resolvent for both
`charIndicator (unimodalSet 3)` and `charIndicator (unimodalSet 3 ∩ nonnegCone 3)` at
`x = (1, 0, 1)`: the distinct vectors `(1/2, 1/2, 1)` and `(1, 1/2, 1/2)` both belong to both
Moreau-Yosida resolvents. -/
theorem exists_nonunique_moreauYosidaResolvent_unimodalSet :
    ∃ x y₁ y₂ : EuclideanSpace ℝ (Fin 3),
      y₁ ≠ y₂ ∧
      y₁ ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator (unimodalSet 3)) 1 x ∧
      y₂ ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator (unimodalSet 3)) 1 x ∧
      y₁ ∈ TauCeti.moreauYosidaResolvent
        (VariationalAnalysis.charIndicator (unimodalSet 3 ∩ nonnegCone 3)) 1 x ∧
      y₂ ∈ TauCeti.moreauYosidaResolvent
        (VariationalAnalysis.charIndicator (unimodalSet 3 ∩ nonnegCone 3)) 1 x := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1]
  let y₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 2, 1 / 2]
  have hne : y₁ ≠ y₂ := fun h ↦ by
    have h0 : y₁ 0 = y₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [y₁, y₂] at h0
  have hy₁_mem : y₁ ∈ unimodalSet 3 ∩ nonnegCone 3 := by
    refine ⟨mem_unimodalSet_iff.mpr fun i j k hij hjk ↦ ?_, mem_nonnegCone_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [y₁]
    · fin_cases i <;> norm_num [y₁]
  have hy₂_mem : y₂ ∈ unimodalSet 3 ∩ nonnegCone 3 := by
    refine ⟨mem_unimodalSet_iff.mpr fun i j k hij hjk ↦ ?_, mem_nonnegCone_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [y₂]
    · fin_cases i <;> norm_num [y₂]
  have hy₁_sq : ‖y₁ - x‖ ^ 2 = 1 / 2 := by
    rw [euclideanSpace_norm_sub_sq, Fin.sum_univ_three]; norm_num [y₁, x]
  have hy₂_sq : ‖y₂ - x‖ ^ 2 = 1 / 2 := by
    rw [euclideanSpace_norm_sub_sq, Fin.sum_univ_three]; norm_num [y₂, x]
  have hlb : ∀ z : EuclideanSpace ℝ (Fin 3), z ∈ unimodalSet 3 → 1 / 2 ≤ ‖z - x‖ ^ 2 :=
    fun z hz ↦ by
      rw [euclideanSpace_norm_sub_sq, Fin.sum_univ_three]
      have hmid : min (z 0) (z 2) ≤ z 1 :=
        (mem_unimodalSet_iff.mp hz) 0 1 2 (by decide) (by decide)
      have hx0 : x 0 = 1 := rfl
      have hx1 : x 1 = 0 := rfl
      have hx2 : x 2 = 1 := rfl
      rw [hx0, hx1, hx2]
      rcases min_cases (z 0) (z 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hmid
        nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1 - 1 / 2), sq_nonneg (z 2 - 1)]
      · rw [hmin] at hmid
        nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1 - 1 / 2), sq_nonneg (z 2 - 1 / 2)]
  have hmin₁_U : IsMinOn (fun z ↦ ‖z - x‖ ^ 2) (unimodalSet 3) y₁ :=
    isMinOn_iff.mpr fun z hz ↦ hy₁_sq.symm ▸ hlb z hz
  have hmin₂_U : IsMinOn (fun z ↦ ‖z - x‖ ^ 2) (unimodalSet 3) y₂ :=
    isMinOn_iff.mpr fun z hz ↦ hy₂_sq.symm ▸ hlb z hz
  refine ⟨x, y₁, y₂, hne,
    (mem_moreauYosidaResolvent_charIndicator_iff ⟨y₁, hy₁_mem.1⟩ (zero_lt_one' ℝ≥0) x y₁).mpr
      ⟨hy₁_mem.1, hmin₁_U⟩,
    (mem_moreauYosidaResolvent_charIndicator_iff ⟨y₂, hy₂_mem.1⟩ (zero_lt_one' ℝ≥0) x y₂).mpr
      ⟨hy₂_mem.1, hmin₂_U⟩,
    (mem_moreauYosidaResolvent_charIndicator_iff ⟨y₁, hy₁_mem⟩ (zero_lt_one' ℝ≥0) x y₁).mpr
      ⟨hy₁_mem, hmin₁_U.of_subset Set.inter_subset_left⟩,
    (mem_moreauYosidaResolvent_charIndicator_iff ⟨y₂, hy₂_mem⟩ (zero_lt_one' ℝ≥0) x y₂).mpr
      ⟨hy₂_mem, hmin₂_U.of_subset Set.inter_subset_left⟩⟩

end

end Papers.arxiv_2110_01278
