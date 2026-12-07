module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Hyperplane Separation and Gordan's Theorem

This module formalizes §1.5 (hyperplanes and half-spaces) and §2.5 ("A self-contained proof of
Gordan's Theorem", ``) of Daniele Mundici's *"De Finetti for mathematics
undergraduates"* (`arXiv:2107.00250v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_00250.real_inner_eq_sum`: coordinate sum formula for the Euclidean inner
  product on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2107_00250.Hyperplane`, `ClosedHalfSpacePos`, `ClosedHalfSpaceNeg`,
  `OpenHalfSpacePos`, `OpenHalfSpaceNeg`: hyperplanes and closed/open half-spaces in
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2107_00250.infDist_hyperplane`: exact formula `|⟪l, z⟫_ℝ - w| / ‖l‖` for the
  Euclidean distance from `z` to `{x | ⟪l, x⟫_ℝ = w}` (`l ≠ 0`).
- `Papers.arxiv_2107_00250.StronglySeparates`, `StronglySeparatesPoint`: strong hyperplane
  separation of sets and of a point from a set.
- `Papers.arxiv_2107_00250.convex_closure`: closure of a convex set is convex.
- `Papers.arxiv_2107_00250.existsUnique_shortest_vector`,
  `existsUnique_closest_point`, `shortest_inner_gt`, `strong_separation_origin`,
  `closest_inner_gt`, `strong_separation_point`: shortest/closest vectors and strong separation.
- `Papers.arxiv_2107_00250.IsSupportingHyperplane`, `exists_supporting_hyperplane`: supporting
  hyperplane theorem at boundary points of closed convex sets.
- `Papers.arxiv_2107_00250.southWestOctant`, `hyperplane_separation_octant`: hyperplane
  separation of a linear subspace disjoint from the south-west open octant.
- `Papers.arxiv_2107_00250.gordan_theorem`, `gordan_alternative`, `gordan_not_both`,
  `not_gordanPrimal_iff_gordanDual`: Gordan's theorem of the alternative.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - `main.tex` L1728–1742: `Hyperplane`, `ClosedHalfSpacePos`, `ClosedHalfSpaceNeg`.
  - ``: `gordan_theorem`, `gordan_alternative`, `gordan_not_both`,
    `not_gordanPrimal_iff_gordanDual`.
  - ``: `convex_closure`.
  - `` (i)–(iv): `existsUnique_shortest_vector`,
    `existsUnique_closest_point`, `shortest_inner_gt`, `strong_separation_origin`,
    `closest_inner_gt`, `strong_separation_point`.
  - ``: `exists_supporting_hyperplane`.
  - ``: `hyperplane_separation_octant`.

## Formalization Notes

- `main.tex` L3372 (`` (iv), `arXiv:2107.00250v2`): the concluding sentence
  states that the hyperplane `K` *"strongly separates `e` from `K`"*, where `K` is the hyperplane
  itself rather than the closed convex set `Y` (`e ∈ ℝⁿ \ Y`). Since every point of `K` has
  distance `0` from `K`, `K` cannot strongly separate `e` from `K`
  (`not_stronglySeparatesPoint_self_hyperplane`, `fact_molteplice_self_separation_counterexample`);
  the intended statement immediate from `(x_* - e)ᵀ (x - e) > |x_* - e|² / 2` (`∀ x ∈ Y`) is that
  `K` strongly separates `e` from `Y` (`strong_separation_point`).
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators InnerProductSpace Matrix Topology
open Filter Metric Set

section EuclideanHelpers

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin n)` equals the coordinate sum
`∑ i, u i * v i`. -/
theorem real_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma dotProduct_transpose_mulVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin n → ℝ) (s : Fin m → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ s = u ⬝ᵥ (M *ᵥ s) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma real_inner_mulVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (s : Fin m → ℝ) :
    ⟪u, WithLp.toLp 2 (M *ᵥ s)⟫_ℝ = (Mᵀ *ᵥ u.ofLp) ⬝ᵥ s := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    ← dotProduct_transpose_mulVec]

end EuclideanHelpers

section HyperplanesAndSeparation

/-- The hyperplane `{x ∈ ℝⁿ | ⟪l, x⟫_ℝ = w}` in `EuclideanSpace ℝ (Fin n)`. -/
def Hyperplane {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪l, x⟫_ℝ = w}

/-- The upper closed half-space `{x ∈ ℝⁿ | w ≤ ⟪l, x⟫_ℝ}` bounded by `Hyperplane l w`. -/
def ClosedHalfSpacePos {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | w ≤ ⟪l, x⟫_ℝ}

/-- The lower closed half-space `{x ∈ ℝⁿ | ⟪l, x⟫_ℝ ≤ w}` bounded by `Hyperplane l w`. -/
def ClosedHalfSpaceNeg {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪l, x⟫_ℝ ≤ w}

/-- The upper open half-space `{x ∈ ℝⁿ | w < ⟪l, x⟫_ℝ}` bounded by `Hyperplane l w`. -/
def OpenHalfSpacePos {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | w < ⟪l, x⟫_ℝ}

/-- The lower open half-space `{x ∈ ℝⁿ | ⟪l, x⟫_ℝ < w}` bounded by `Hyperplane l w`. -/
def OpenHalfSpaceNeg {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪l, x⟫_ℝ < w}

@[simp, grind =] lemma mem_hyperplane_iff {n : ℕ} {l x : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    x ∈ Hyperplane l w ↔ ⟪l, x⟫_ℝ = w := Iff.rfl

@[simp, grind =]
lemma mem_closedHalfSpacePos_iff {n : ℕ} {l x : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    x ∈ ClosedHalfSpacePos l w ↔ w ≤ ⟪l, x⟫_ℝ := Iff.rfl

@[simp, grind =]
lemma mem_closedHalfSpaceNeg_iff {n : ℕ} {l x : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    x ∈ ClosedHalfSpaceNeg l w ↔ ⟪l, x⟫_ℝ ≤ w := Iff.rfl

@[simp, grind =] lemma mem_openHalfSpacePos_iff {n : ℕ} {l x : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    x ∈ OpenHalfSpacePos l w ↔ w < ⟪l, x⟫_ℝ := Iff.rfl

@[simp, grind =] lemma mem_openHalfSpaceNeg_iff {n : ℕ} {l x : EuclideanSpace ℝ (Fin n)} {w : ℝ} :
    x ∈ OpenHalfSpaceNeg l w ↔ ⟪l, x⟫_ℝ < w := Iff.rfl

/-- Every hyperplane is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_hyperplane {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    IsClosed (Hyperplane l w) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every hyperplane is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_hyperplane {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Convex ℝ (Hyperplane l w) := fun _ hx _ hy _ _ _ _ hab ↦ by
  simp only [mem_hyperplane_iff] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, ← add_mul, hab, one_mul]

/-- The upper closed half-space bounded by `Hyperplane l w` is closed. -/
theorem isClosed_closedHalfSpacePos {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    IsClosed (ClosedHalfSpacePos l w) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- The lower closed half-space bounded by `Hyperplane l w` is closed. -/
theorem isClosed_closedHalfSpaceNeg {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    IsClosed (ClosedHalfSpaceNeg l w) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The upper closed half-space bounded by `Hyperplane l w` is convex. -/
theorem convex_closedHalfSpacePos {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Convex ℝ (ClosedHalfSpacePos l w) := fun _ hx _ hy _ _ ha hb hab ↦ by
  simp only [mem_closedHalfSpacePos_iff] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right, ← one_mul w, ← hab, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The lower closed half-space bounded by `Hyperplane l w` is convex. -/
theorem convex_closedHalfSpaceNeg {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    Convex ℝ (ClosedHalfSpaceNeg l w) := fun _ hx _ hy _ _ ha hb hab ↦ by
  simp only [mem_closedHalfSpaceNeg_iff] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right, ← one_mul w, ← hab, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- For `l ≠ 0`, `Hyperplane l w` is nonempty: `(w / ‖l‖^2) • l` lies on it. -/
theorem nonempty_hyperplane {n : ℕ} {l : EuclideanSpace ℝ (Fin n)} (hl : l ≠ 0) (w : ℝ) :
    (Hyperplane l w).Nonempty :=
  ⟨(w / ‖l‖ ^ 2) • l, by
    rw [mem_hyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ w (pow_ne_zero 2 (norm_ne_zero_iff.mpr hl))⟩

/-- Explicit formula for the metric distance from `z ∈ ℝⁿ` to `H = Hyperplane l w` (`l ≠ 0`):
`infDist z H = |⟪l, z⟫_ℝ - w| / ‖l‖`. -/
theorem infDist_hyperplane {n : ℕ} {l : EuclideanSpace ℝ (Fin n)} (hl : l ≠ 0)
    (w : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    infDist z (Hyperplane l w) = |⟪l, z⟫_ℝ - w| / ‖l‖ := by
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  let p : EuclideanSpace ℝ (Fin n) := z - ((⟪l, z⟫_ℝ - w) / ‖l‖ ^ 2) • l
  have hp : p ∈ Hyperplane l w := by
    rw [mem_hyperplane_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hnorm_pos.ne')]; ring
  have hdist_p : dist z p = |⟪l, z⟫_ℝ - w| / ‖l‖ := by
    rw [dist_eq_norm, show z - p = ((⟪l, z⟫_ℝ - w) / ‖l‖ ^ 2) • l by simp [p],
      norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq ‖l‖, div_mul_eq_div_div,
      div_mul_cancel₀ _ hnorm_pos.ne']
  refine le_antisymm (hdist_p ▸ infDist_le_dist_of_mem hp)
    ((le_infDist ⟨p, hp⟩).mpr fun y hy ↦ ?_)
  rw [dist_eq_norm, div_le_iff₀ hnorm_pos, ← mem_hyperplane_iff.mp hy, ← inner_sub_right,
    mul_comm]
  exact abs_real_inner_le_norm l (z - y)

/-- A hyperplane `H = Hyperplane l w` (`l ≠ 0`) **strongly separates** two sets `A` and `B` if
every point of `A` and every point of `B` has strictly positive metric distance from `H`, and `A`
and `B` lie in opposite closed half-spaces bounded by `H`. -/
def StronglySeparates {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ)
    (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  l ≠ 0 ∧ (∀ a ∈ A, 0 < infDist a (Hyperplane l w)) ∧
    (∀ b ∈ B, 0 < infDist b (Hyperplane l w)) ∧
    ((A ⊆ ClosedHalfSpaceNeg l w ∧ B ⊆ ClosedHalfSpacePos l w) ∨
      (A ⊆ ClosedHalfSpacePos l w ∧ B ⊆ ClosedHalfSpaceNeg l w))

/-- Strong separation of a single point `e` from a set `Y` by `Hyperplane l w`. -/
def StronglySeparatesPoint {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) (w : ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (Y : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  StronglySeparates l w {e} Y

lemma stronglySeparates_iff {n : ℕ} {l : EuclideanSpace ℝ (Fin n)} {w : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} :
    StronglySeparates l w A B ↔
      l ≠ 0 ∧ (∀ a ∈ A, 0 < infDist a (Hyperplane l w)) ∧
      (∀ b ∈ B, 0 < infDist b (Hyperplane l w)) ∧
      ((A ⊆ ClosedHalfSpaceNeg l w ∧ B ⊆ ClosedHalfSpacePos l w) ∨
        (A ⊆ ClosedHalfSpacePos l w ∧ B ⊆ ClosedHalfSpaceNeg l w)) := Iff.rfl

lemma stronglySeparatesPoint_iff {n : ℕ} {l : EuclideanSpace ℝ (Fin n)} {w : ℝ}
    {e : EuclideanSpace ℝ (Fin n)} {Y : Set (EuclideanSpace ℝ (Fin n))} :
    StronglySeparatesPoint l w e Y ↔
      l ≠ 0 ∧ 0 < infDist e (Hyperplane l w) ∧ (∀ y ∈ Y, 0 < infDist y (Hyperplane l w)) ∧
      ((⟪l, e⟫_ℝ ≤ w ∧ ∀ y ∈ Y, w ≤ ⟪l, y⟫_ℝ) ∨
        (w ≤ ⟪l, e⟫_ℝ ∧ ∀ y ∈ Y, ⟪l, y⟫_ℝ ≤ w)) := by
  simp [StronglySeparatesPoint, StronglySeparates, Set.subset_def]

/-- Strict opposite half-space inequalities imply `StronglySeparatesPoint`. -/
theorem stronglySeparatesPoint_of_strict {n : ℕ} {l : EuclideanSpace ℝ (Fin n)} (hl : l ≠ 0)
    {w : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (he : ⟪l, e⟫_ℝ < w) (hY : ∀ y ∈ Y, w < ⟪l, y⟫_ℝ) :
    StronglySeparatesPoint l w e Y := by
  have hnorm : 0 < ‖l‖ := norm_pos_iff.mpr hl
  rw [stronglySeparatesPoint_iff]
  refine ⟨hl, ?_, fun y hy ↦ ?_, Or.inl ⟨he.le, fun y hy ↦ (hY y hy).le⟩⟩
  · rw [infDist_hyperplane hl]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr he.ne)) hnorm
  · rw [infDist_hyperplane hl]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hY y hy).ne')) hnorm

/-- No hyperplane `K = Hyperplane l w` can strongly separate a point `e` from `K` itself, since
every `z ∈ K` has metric distance `0` to `K`. -/
theorem not_stronglySeparatesPoint_self_hyperplane {n : ℕ}
    (l : EuclideanSpace ℝ (Fin n)) (w : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    ¬ StronglySeparatesPoint l w e (Hyperplane l w) := by
  rw [stronglySeparatesPoint_iff]
  rintro ⟨hl, _, hpos, _⟩
  obtain ⟨z, hz⟩ := nonempty_hyperplane hl w
  have hz_pos := hpos z hz
  rw [infDist_hyperplane hl, mem_hyperplane_iff.mp hz, sub_self, abs_zero, zero_div] at hz_pos
  exact lt_irrefl 0 hz_pos

end HyperplanesAndSeparation

section ClosureAndShortestVector

/-- The closure `closure X` of any convex set `X ⊆ ℝⁿ` is convex. -/
theorem convex_closure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : Convex ℝ X) : Convex ℝ (closure X) :=
  hX.closure

/-- Every nonempty closed convex set `X ⊆ ℝⁿ` has a unique shortest vector `x_* ∈ X`, satisfying
`‖x_*‖ = ⨅ x : X, ‖(x : _)‖`. -/
theorem existsUnique_shortest_vector {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hne : X.Nonempty) (hcl : IsClosed X) (hconv : Convex ℝ X) :
    ∃! x_star : EuclideanSpace ℝ (Fin n),
      x_star ∈ X ∧ ‖x_star‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
  obtain ⟨v, hvX, hv_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv 0
  have hv_norm : ‖v‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    simpa [zero_sub, norm_neg] using hv_min
  refine ⟨v, ⟨hvX, hv_norm⟩, fun y ⟨hyX, hy_norm⟩ ↦ ?_⟩
  by_contra hne_yv
  have _ : Nonempty X := hne.to_subtype
  have hbdd : BddBelow (Set.range fun x : X ↦ ‖(x : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • y
  have hmX : m ∈ X := hconv hvX hyX (by norm_num) (by norm_num) (by norm_num)
  have hm_ge : ‖v‖ ≤ ‖m‖ := hv_norm ▸ ciInf_le hbdd ⟨m, hmX⟩
  have hpara : ‖v + y‖ ^ 2 + ‖v - y‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    linarith [norm_add_sq_real v y, norm_sub_sq_real v y]
  have hm_eq : ‖v + y‖ ^ 2 = 4 * ‖m‖ ^ 2 := by
    have hvy : v + y = (2 : ℝ) • m := by simp only [m, smul_add, smul_smul]; module
    rw [hvy, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hdiff_pos : 0 < ‖v - y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne_yv h.symm))
  have hv_eq_y : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by rw [hy_norm.trans hv_norm.symm]
  linarith [pow_le_pow_left₀ (norm_nonneg v) hm_ge 2]

/-- Given a nonempty closed convex set `X ⊆ ℝⁿ` and `t ∈ ℝⁿ`, there is a unique closest point
`u ∈ X` to `t`, satisfying `‖u - t‖ = ⨅ x : X, ‖(x : _) - t‖`. -/
theorem existsUnique_closest_point {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hne : X.Nonempty) (hcl : IsClosed X) (hconv : Convex ℝ X)
    (t : EuclideanSpace ℝ (Fin n)) :
    ∃! u : EuclideanSpace ℝ (Fin n),
      u ∈ X ∧ ‖u - t‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n)) - t‖ := by
  let Y : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ x ∈ X, y = x - t}
  have hYne : Y.Nonempty := let ⟨x₀, hx₀⟩ := hne; ⟨x₀ - t, x₀, hx₀, rfl⟩
  have hYcl : IsClosed Y := by
    have heq : Y = (fun y ↦ y + t) ⁻¹' X := by
      ext y
      simp only [Y, mem_ofPred_eq, Set.mem_preimage]
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
        fun hy ↦ ⟨y + t, hy, (add_sub_cancel_right y t).symm⟩⟩
    exact heq ▸ hcl.preimage (continuous_id.add continuous_const)
  have hYconv : Convex ℝ Y := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x₁ + β • x₂, hconv hx₁ hx₂ hα hβ hαβ, ?_⟩
    have ht : t = (α + β) • t := by rw [hαβ, one_smul]
    calc
      α • (x₁ - t) + β • (x₂ - t) = α • x₁ + β • x₂ - (α + β) • t := by module
      _ = α • x₁ + β • x₂ - t := by rw [← ht]
  obtain ⟨w, ⟨⟨u, huX, rfl⟩, hw_min⟩, hw_uniq⟩ :=
    existsUnique_shortest_vector hYne hYcl hYconv
  have _ : Nonempty X := hne.to_subtype
  have _ : Nonempty Y := hYne.to_subtype
  have hbdd_Y : BddBelow (Set.range fun y : Y ↦ ‖(y : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hbdd_X : BddBelow (Set.range fun x : X ↦ ‖(x : EuclideanSpace ℝ (Fin n)) - t‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hiInf_eq : (⨅ y : Y, ‖(y : EuclideanSpace ℝ (Fin n))‖) =
      ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n)) - t‖ :=
    le_antisymm
      (le_ciInf fun x ↦ ciInf_le hbdd_Y ⟨x.1 - t, ⟨x.1, x.2, rfl⟩⟩)
      (le_ciInf fun ⟨_, ⟨x, hxX, rfl⟩⟩ ↦ ciInf_le hbdd_X ⟨x, hxX⟩)
  refine ⟨u, ⟨huX, hw_min.trans hiInf_eq⟩, fun u' ⟨hu'X, hu'_min⟩ ↦ ?_⟩
  exact sub_left_inj.mp (hw_uniq (u' - t) ⟨⟨u', hu'X, rfl⟩, hu'_min.trans hiInf_eq.symm⟩)

/-- If `X ⊆ ℝⁿ` is convex, `0 ∉ X`, and `x_*` is a shortest vector in `X`, then
`‖x_*‖ ^ 2 / 2 < ⟪x_*, y⟫_ℝ` for every `y ∈ X`. -/
theorem shortest_inner_gt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ X) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ X)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_mem : x_star ∈ X)
    (hx_min : ‖x_star‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n))‖)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ X) :
    ‖x_star‖ ^ 2 / 2 < ⟪x_star, y⟫_ℝ := by
  have hx_pos : 0 < ‖x_star‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ h0 (h ▸ hx_mem))
  have hmin0 : ‖(0 : EuclideanSpace ℝ (Fin n)) - x_star‖ =
      ⨅ w : X, ‖(0 : EuclideanSpace ℝ (Fin n)) - w‖ := by
    simpa [zero_sub, norm_neg] using hx_min
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv hx_mem).mp hmin0 y hy
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hinner
  linarith

/-- If `X ⊆ ℝⁿ` is convex with `0 ∉ X`, and `x_*` is the shortest vector in `X`, then the
hyperplane `H = {z ∈ ℝⁿ | ⟪x_*, z⟫_ℝ = ‖x_*‖^2 / 2}` strongly separates `0` from `X`. -/
theorem strong_separation_origin {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ X) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ X)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_mem : x_star ∈ X)
    (hx_min : ‖x_star‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n))‖) :
    StronglySeparatesPoint x_star (‖x_star‖ ^ 2 / 2) 0 X := by
  have hx_ne : x_star ≠ 0 := fun h ↦ h0 (h ▸ hx_mem)
  have hx_pos : 0 < ‖x_star‖ ^ 2 / 2 :=
    half_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
  refine stronglySeparatesPoint_of_strict hx_ne ?_ fun y hy ↦
    shortest_inner_gt hconv h0 hx_mem hx_min hy
  simpa using hx_pos

/-- For a convex set `Y ⊆ ℝⁿ`, a point `e ∉ Y`, and the closest point `x_* ∈ Y` to `e`, we have
`‖x_* - e‖ ^ 2 / 2 < ⟪x_* - e, x - e⟫_ℝ` for every `x ∈ Y`. -/
theorem closest_inner_gt {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ Y) {e : EuclideanSpace ℝ (Fin n)} (he : e ∉ Y)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_mem : x_star ∈ Y)
    (hx_min : ‖x_star - e‖ = ⨅ x : Y, ‖(x : EuclideanSpace ℝ (Fin n)) - e‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y) :
    ‖x_star - e‖ ^ 2 / 2 < ⟪x_star - e, x - e⟫_ℝ := by
  have hpos : 0 < ‖x_star - e‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ he (h ▸ hx_mem)))
  have hmin_e : ‖e - x_star‖ = ⨅ w : Y, ‖e - (w : EuclideanSpace ℝ (Fin n))‖ := by
    rw [norm_sub_rev, hx_min]; congr 1; ext w; exact norm_sub_rev _ _
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv hx_mem).mp hmin_e x hx
  have h_rewrite : ⟪e - x_star, x - x_star⟫_ℝ =
      ‖x_star - e‖ ^ 2 - ⟪x_star - e, x - e⟫_ℝ := by
    rw [show x - x_star = (x - e) - (x_star - e) by abel,
      show e - x_star = -(x_star - e) by abel,
      inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  linarith

/-- Given a convex set `Y ⊆ ℝⁿ`, a point `e ∉ Y`, and the closest point `x_* ∈ Y` to `e`, the
hyperplane `K = {z ∈ ℝⁿ | ⟪x_* - e, z - e⟫_ℝ = ‖x_* - e‖ ^ 2 / 2}` (written in normal form as
`Hyperplane (x_* - e) (⟪x_* - e, e⟫_ℝ + ‖x_* - e‖ ^ 2 / 2)`) strongly separates `e` from `Y`. -/
theorem strong_separation_point {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ Y) {e : EuclideanSpace ℝ (Fin n)} (he : e ∉ Y)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_mem : x_star ∈ Y)
    (hx_min : ‖x_star - e‖ = ⨅ x : Y, ‖(x : EuclideanSpace ℝ (Fin n)) - e‖) :
    StronglySeparatesPoint (x_star - e) (⟪x_star - e, e⟫_ℝ + ‖x_star - e‖ ^ 2 / 2) e Y ∧
      Hyperplane (x_star - e) (⟪x_star - e, e⟫_ℝ + ‖x_star - e‖ ^ 2 / 2) =
        {z | ⟪x_star - e, z - e⟫_ℝ = ‖x_star - e‖ ^ 2 / 2} := by
  have hne : x_star - e ≠ 0 := sub_ne_zero.mpr fun h ↦ he (h ▸ hx_mem)
  have hpos : 0 < ‖x_star - e‖ ^ 2 / 2 :=
    half_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
  refine ⟨stronglySeparatesPoint_of_strict hne (by linarith) fun y hy ↦ ?_, ?_⟩
  · have hgt := closest_inner_gt hconv he hx_mem hx_min hy
    rw [inner_sub_right] at hgt; linarith
  · ext z
    simp only [mem_hyperplane_iff, mem_ofPred_eq, inner_sub_right]
    constructor <;> intro h <;> linarith

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` for self-separation by a closest-point
bisecting hyperplane (`Y = {x | 1 ≤ x 0}`, `e = 0 ∉ Y`, closest point `x_* = (1)`): `Y` is
nonempty, closed, and convex, `K` strongly separates `e` from `Y`, yet `K` does not strongly
separate `e` from `K` itself. -/
theorem fact_molteplice_self_separation_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := ClosedHalfSpacePos e₁ 1
    let e : EuclideanSpace ℝ (Fin 1) := 0
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {z | ⟪e₁ - e, z - e⟫_ℝ = ‖e₁ - e‖ ^ 2 / 2}
    Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ e ∉ Y ∧
      e₁ ∈ Y ∧ ‖e₁ - e‖ = (⨅ x : Y, ‖(x : EuclideanSpace ℝ (Fin 1)) - e‖) ∧
      StronglySeparatesPoint (e₁ - e) (⟪e₁ - e, e⟫_ℝ + ‖e₁ - e‖ ^ 2 / 2) e Y ∧
      ¬ StronglySeparatesPoint (e₁ - e) (⟪e₁ - e, e⟫_ℝ + ‖e₁ - e‖ ^ 2 / 2) e K := by
  intro e₁ Y e K
  have he₁_ne : e₁ ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₁, EuclideanSpace.single] at this
  have he₁_mem : e₁ ∈ Y := by
    rw [mem_closedHalfSpacePos_iff, real_inner_self_eq_norm_sq]
    simp [e₁]
  have he_notMem : e ∉ Y := by simp [Y, e]
  have hne : Y.Nonempty := ⟨e₁, he₁_mem⟩
  have _ : Nonempty Y := hne.to_subtype
  have hbdd : BddBelow (Set.range fun x : Y ↦ ‖(x : EuclideanSpace ℝ (Fin 1)) - e‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hmin : ‖e₁ - e‖ = ⨅ x : Y, ‖(x : EuclideanSpace ℝ (Fin 1)) - e‖ := by
    refine le_antisymm ?_ (ciInf_le hbdd ⟨e₁, he₁_mem⟩)
    refine le_ciInf fun ⟨x, hx⟩ ↦ ?_
    have hx1 : 1 ≤ ⟪e₁, x⟫_ℝ := hx
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at hx1
    have hnorm1 : ‖e₁ - e‖ = 1 := by simp [e₁, e]
    have hle : 1 ≤ ‖x - e‖ := by
      calc (1 : ℝ) ≤ |x 0| := le_trans hx1 (le_abs_self _)
        _ = ‖x 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
        _ = ‖x - e‖ := by simp [e]
    rwa [hnorm1]
  obtain ⟨hsep, hK_eq⟩ := strong_separation_point (convex_closedHalfSpacePos e₁ 1)
    he_notMem he₁_mem hmin
  refine ⟨hne, isClosed_closedHalfSpacePos e₁ 1, convex_closedHalfSpacePos e₁ 1, he_notMem,
    he₁_mem, hmin, hsep, ?_⟩
  dsimp only [K]
  rw [← hK_eq]
  exact not_stronglySeparatesPoint_self_hyperplane _ _ _

end ClosureAndShortestVector

section SupportingHyperplane

/-- A hyperplane `H = Hyperplane u ⟪u, b⟫_ℝ` (`u ≠ 0`) is a **supporting hyperplane** for `X`
at `b` if `b ∈ H` and `X` is contained in one of the two closed half-spaces bounded by `H`. -/
def IsSupportingHyperplane {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ≠ 0 ∧ b ∈ Hyperplane u ⟪u, b⟫_ℝ ∧
    (X ⊆ ClosedHalfSpacePos u ⟪u, b⟫_ℝ ∨ X ⊆ ClosedHalfSpaceNeg u ⟪u, b⟫_ℝ)

lemma isSupportingHyperplane_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {b : EuclideanSpace ℝ (Fin n)} :
    IsSupportingHyperplane u X b ↔
      u ≠ 0 ∧ ((∀ x ∈ X, ⟪u, b⟫_ℝ ≤ ⟪u, x⟫_ℝ) ∨ (∀ x ∈ X, ⟪u, x⟫_ℝ ≤ ⟪u, b⟫_ℝ)) := by
  simp [IsSupportingHyperplane, Set.subset_def]

/-- **Supporting hyperplane theorem**: Let `X ⊆ ℝⁿ` be a closed convex set having a boundary
point `b ∈ frontier X`. Then there exists a unit vector `u ∈ ℝⁿ` (`‖u‖ = 1`, hence `u ≠ 0`) such
that `b ∈ X` and `⟪u, b⟫_ℝ ≤ ⟪u, x⟫_ℝ` for every `x ∈ X`; in particular `Hyperplane u ⟪u, b⟫_ℝ`
is a supporting hyperplane for `X` at `b`. -/
theorem exists_supporting_hyperplane {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hcl : IsClosed X) (hconv : Convex ℝ X)
    {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ frontier X) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ u ≠ 0 ∧ b ∈ X ∧ (∀ x ∈ X, ⟪u, b⟫_ℝ ≤ ⟪u, x⟫_ℝ) ∧
        IsSupportingHyperplane u X b := by
  rw [frontier_eq_closure_inter_closure, hcl.closure_eq] at hb
  rcases hb with ⟨hbX, hbXc⟩
  have hne : X.Nonempty := ⟨b, hbX⟩
  obtain ⟨seq, hseq_notMem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hbXc
  have hex_closest : ∀ k : ℕ, ∃ xk ∈ X,
      ‖xk - seq k‖ = ⨅ x : X, ‖(x : EuclideanSpace ℝ (Fin n)) - seq k‖ := fun k ↦
    let ⟨xk, ⟨hxk, hmin⟩, _⟩ := existsUnique_closest_point hne hcl hconv (seq k)
    ⟨xk, hxk, hmin⟩
  choose xseq hxseq_mem hxseq_min using hex_closest
  have hnorm_pos : ∀ k, 0 < ‖xseq k - seq k‖ := fun k ↦
    norm_pos_iff.mpr fun h ↦ hseq_notMem k (sub_eq_zero.mp h ▸ hxseq_mem k)
  let useq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (‖xseq k - seq k‖)⁻¹ • (xseq k - seq k)
  have huseq_sphere : ∀ k, useq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, useq, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm]
    exact inv_mul_cancel₀ (hnorm_pos k).ne'
  have hcrossed : ∀ k, ∀ x ∈ X, ‖xseq k - seq k‖ / 2 < ⟪useq k, x - seq k⟫_ℝ := by
    intro k x hx
    have hgt := closest_inner_gt hconv (hseq_notMem k) (hxseq_mem k) (hxseq_min k) hx
    simp only [useq, inner_smul_left, RCLike.conj_to_real]
    have hp := hnorm_pos k
    rw [show ‖xseq k - seq k‖ / 2 =
        (‖xseq k - seq k‖)⁻¹ * (‖xseq k - seq k‖ ^ 2 / 2) by field_simp [hp.ne']]
    exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hp)
  obtain ⟨u, hu_sphere, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq huseq_sphere
  have hu_norm : ‖u‖ = 1 := by simpa using hu_sphere
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  have hseq_sub : Tendsto (seq ∘ φ) atTop (𝓝 b) := hseq_tendsto.comp hφ_mono.tendsto_atTop
  have hsupp : ∀ x ∈ X, ⟪u, b⟫_ℝ ≤ ⟪u, x⟫_ℝ := fun x hx ↦ by
    have hlim_rhs : Tendsto (fun k ↦ ⟪useq (φ k), x - seq (φ k)⟫_ℝ) atTop (𝓝 ⟪u, x - b⟫_ℝ) :=
      Filter.Tendsto.inner hφ_tendsto (tendsto_const_nhds.sub hseq_sub)
    have hnonneg : ∀ k, 0 ≤ ⟪useq (φ k), x - seq (φ k)⟫_ℝ := fun k ↦
      le_of_lt ((half_pos (hnorm_pos (φ k))).trans (hcrossed (φ k) x hx))
    have h0_le : 0 ≤ ⟪u, x - b⟫_ℝ :=
      ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hnonneg)
    rw [inner_sub_right] at h0_le; linarith
  exact ⟨u, hu_norm, hu_ne, hbX, hsupp, isSupportingHyperplane_iff.mpr ⟨hu_ne, Or.inl hsupp⟩⟩

end SupportingHyperplane

section OctantAndGordan

/-- The **south-west open octant** `O = {v ∈ ℝⁿ | ∀ i, v i < 0}`. -/
def southWestOctant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ i : Fin n, v i < 0}

@[simp, grind =] lemma mem_southWestOctant_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ southWestOctant n ↔ ∀ i : Fin n, v i < 0 := Iff.rfl

/-- The south-west open octant is convex. -/
theorem convex_southWestOctant (n : ℕ) : Convex ℝ (southWestOctant n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i; have hyi := hy i
  change a * x i + b * y i < 0
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · linarith [mul_neg_of_pos_of_neg ha_pos hxi, mul_nonpos_of_nonneg_of_nonpos hb hyi.le]

/-- The south-west open octant is an open subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_southWestOctant (n : ℕ) : IsOpen (southWestOctant n) := by
  have heq : southWestOctant n = ⋂ i : Fin n, {v : EuclideanSpace ℝ (Fin n) | v i < 0} := by
    ext v; simp [southWestOctant]
  exact heq ▸ isOpen_iInter_of_finite fun i ↦
    isOpen_lt (EuclideanSpace.proj i).continuous continuous_const

/-- The south-west open octant is always nonempty (witnessed by the all-`(-1)` vector). -/
theorem nonempty_southWestOctant (n : ℕ) : (southWestOctant n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ)), fun _ ↦ by norm_num⟩

/-- If `v ∈ ℝⁿ` satisfies `0 ≤ ⟪v, z⟫_ℝ` for every `z ∈ southWestOctant n`, then `v i ≤ 0` for
every coordinate `i`. -/
private lemma coord_nonpos_of_inner_nonneg_southWestOctant {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ z ∈ southWestOctant n, 0 ≤ ⟪v, z⟫_ℝ) (i : Fin n) :
    v i ≤ 0 := by
  by_contra hpos; push Not at hpos
  let o₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))
  let c : ℝ := ((∑ j : Fin n, |v j|) + 1) / v i
  have hc : 0 < c := div_pos
    (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ abs_nonneg (v k)]) hpos
  let z : EuclideanSpace ℝ (Fin n) := o₀ - c • EuclideanSpace.single i (1 : ℝ)
  have hz_O : z ∈ southWestOctant n := fun j ↦ by
    change o₀ j - c * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j < 0
    rw [PiLp.single_apply]
    have ho₀j : o₀ j = -1 := rfl
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, mul_one]; linarith
    · simp only [hji, ↓reduceIte, mul_zero, sub_zero]; linarith
  have hz_ge := hv z hz_O
  rw [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
    one_mul, RCLike.conj_to_real, div_mul_cancel₀ _ hpos.ne'] at hz_ge
  have hvo₀ : ⟪v, o₀⟫_ℝ ≤ ∑ k : Fin n, |v k| := by
    rw [real_inner_eq_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change v k * (-1) ≤ |v k|; rw [mul_neg_one]; exact neg_le_abs (v k)
  linarith

/-- **Hyperplane Separation Theorem**: Let `O` be the south-west open octant in `ℝⁿ`, and let
`R` be a linear subspace of `ℝⁿ` disjoint from `O`. Then there exists a nonzero vector `u ∈ ℝⁿ`
such that `R ⊆ Hyperplane u 0` (`∀ r ∈ R, ⟪u, r⟫_ℝ = 0`) and `∀ y ∈ O, ⟪u, y⟫_ℝ < 0` (whence
`Hyperplane u 0 ∩ O = ∅`). -/
theorem hyperplane_separation_octant {n : ℕ}
    (R : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdisj : Disjoint (R : Set (EuclideanSpace ℝ (Fin n))) (southWestOctant n)) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      u ≠ 0 ∧ (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ Hyperplane u 0 ∧
      (∀ r ∈ R, ⟪u, r⟫_ℝ = 0) ∧ (∀ y ∈ southWestOctant n, ⟪u, y⟫_ℝ < 0) ∧
      Hyperplane u 0 ∩ southWestOctant n = ∅ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {z | ∃ r ∈ R, ∃ o ∈ southWestOctant n, z = r + o}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨r₁, hr₁, o₁, ho₁, rfl⟩ _ ⟨r₂, hr₂, o₂, ho₂, rfl⟩ a b ha hb hab
    exact ⟨a • r₁ + b • r₂, R.add_mem (R.smul_mem a hr₁) (R.smul_mem b hr₂),
      a • o₁ + b • o₂, convex_southWestOctant n ho₁ ho₂ ha hb hab, by module⟩
  have hS_open : IsOpen S := by
    have heq : S = ⋃ r ∈ R, (fun x ↦ r + x) '' southWestOctant n := by
      ext z; simp only [S, mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨fun ⟨r, hr, o, ho, hz⟩ ↦ ⟨r, hr, o, ho, hz.symm⟩,
        fun ⟨r, hr, o, ho, hz⟩ ↦ ⟨r, hr, o, ho, hz.symm⟩⟩
    exact heq ▸ isOpen_biUnion fun r _ ↦
      (Homeomorph.addLeft r).isOpenMap _ (isOpen_southWestOctant n)
  have h0_notMem_S : (0 : EuclideanSpace ℝ (Fin n)) ∉ S := fun ⟨r, hr, o, ho, h0⟩ ↦
    Set.disjoint_left.mp hdisj (eq_neg_of_add_eq_zero_right h0.symm ▸ R.neg_mem hr) ho
  let o₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ))
  have ho₀_scale : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ • o₀ ∈ southWestOctant n := fun k _ ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    change ((k : ℝ) + 1)⁻¹ * (-1 : ℝ) < 0; rw [mul_neg_one, neg_lt_zero]; exact inv_pos.mpr hk
  have ho₀_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • o₀) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hinv.smul_const o₀
  have h_add_cl : ∀ s ∈ R, s ∈ closure S := fun s hs ↦
    mem_closure_iff_seq_limit.mpr ⟨fun k ↦ s + ((k : ℝ) + 1)⁻¹ • o₀,
      fun k ↦ ⟨s, hs, _, ho₀_scale k, rfl⟩, by simpa using tendsto_const_nhds.add ho₀_tendsto⟩
  have hneg_notMem_cl : ∀ z ∈ S, -z ∉ closure S := fun z hzS hz_cl ↦ by
    have hU : IsOpen ((fun w ↦ -w) '' S) := (Homeomorph.neg _).isOpenMap _ hS_open
    obtain ⟨_, ⟨⟨w, hwS, rfl⟩, hyS⟩⟩ := mem_closure_iff.mp hz_cl _ hU ⟨z, hzS, rfl⟩
    have hmid := hS_conv hwS hyS (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (-w) = 0 by module] at hmid
    exact h0_notMem_S hmid
  have h0_frontier : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier (closure S) := by
    rw [frontier_eq_closure_inter_closure, closure_closure]
    exact ⟨h_add_cl 0 R.zero_mem, mem_closure_iff_seq_limit.mpr
      ⟨fun k ↦ -(((k : ℝ) + 1)⁻¹ • o₀),
        fun k ↦ hneg_notMem_cl _ ⟨0, R.zero_mem, _, ho₀_scale k, (zero_add _).symm⟩,
        by simpa using ho₀_tendsto.neg⟩⟩
  obtain ⟨v, _, hv_ne, _, hv_supp, _⟩ :=
    exists_supporting_hyperplane isClosed_closure (convex_closure hS_conv) h0_frontier
  have hv_nonneg : ∀ z ∈ closure S, 0 ≤ ⟪v, z⟫_ℝ := fun z hz ↦ by simpa using hv_supp z hz
  have hv_R : ∀ r ∈ R, ⟪v, r⟫_ℝ = 0 := fun r hr ↦ by
    have h1 := hv_nonneg r (h_add_cl r hr)
    have h2 := hv_nonneg (-r) (h_add_cl (-r) (R.neg_mem hr))
    rw [inner_neg_right] at h2; linarith
  let u : EuclideanSpace ℝ (Fin n) := -v
  have hu_ne : u ≠ 0 := neg_ne_zero.mpr hv_ne
  have hu_R : ∀ r ∈ R, ⟪u, r⟫_ℝ = 0 := fun r hr ↦ by simp [u, hv_R r hr]
  have hu_O : ∀ y ∈ southWestOctant n, ⟪u, y⟫_ℝ < 0 := fun y hy ↦ by
    have hv_O : ∀ z ∈ southWestOctant n, 0 ≤ ⟪v, z⟫_ℝ := fun z hz ↦
      hv_nonneg z (subset_closure ⟨0, R.zero_mem, z, hz, (zero_add z).symm⟩)
    have hv_coord := coord_nonpos_of_inner_nonneg_southWestOctant hv_O
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h_all; push Not at h_all; exact hv_ne (by ext i; exact h_all i)
    have hsum_pos : 0 < ⟪v, y⟫_ℝ := by
      rw [real_inner_eq_sum]
      exact Finset.sum_pos'
        (fun i _ ↦ mul_nonneg_of_nonpos_of_nonpos (hv_coord i) (hy i).le)
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos_of_neg_of_neg (lt_of_le_of_ne (hv_coord i₀) hi₀) (hy i₀)⟩
    simp only [u, inner_neg_left]; linarith
  refine ⟨u, hu_ne, fun r hr ↦ hu_R r hr, hu_R, hu_O, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_hyperplane_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx0 hxO ↦ (hu_O x hxO).ne hx0

/-- Primal condition of Gordan's theorem: there exists `s ∈ ℝᵐ` such that every coordinate of
`M *ᵥ s ∈ ℝⁿ` is strictly negative. -/
def GordanPrimal {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ s : Fin m → ℝ, ∀ i : Fin n, (M *ᵥ s) i < 0

/-- Dual condition of Gordan's theorem: there exists a nonzero vector `u ∈ ℝⁿ` with nonnegative
coordinates such that `Mᵀ *ᵥ u = 0` (`uᵀ M = 0`). -/
def GordanDual {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ Mᵀ *ᵥ u = 0

lemma gordanPrimal_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ} :
    GordanPrimal M ↔ ∃ s : Fin m → ℝ, ∀ i : Fin n, (M *ᵥ s) i < 0 := Iff.rfl

lemma gordanDual_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ} :
    GordanDual M ↔ ∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ Mᵀ *ᵥ u = 0 := Iff.rfl

/-- Primal and dual conditions in Gordan's theorem are mutually incompatible. -/
theorem gordan_not_both {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ¬ (GordanPrimal M ∧ GordanDual M) := by
  rintro ⟨⟨s, hs⟩, ⟨u, hu_ne, hu_nonneg, huM⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  have hneg : u ⬝ᵥ (M *ᵥ s) < 0 :=
    Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu_nonneg i) (hs i).le)
      ⟨i₀, Finset.mem_univ i₀,
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (hu_nonneg i₀) hi₀.symm) (hs i₀)⟩
  have hzero : u ⬝ᵥ (M *ᵥ s) = 0 := by
    rw [← dotProduct_transpose_mulVec, huM, zero_dotProduct]
  exact hneg.ne hzero

/-- **Gordan's theorem**: For any real `n × m` matrix `M`, precisely one (`Xor`) of
`GordanPrimal M` and `GordanDual M` holds. -/
theorem gordan_alternative {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Xor (GordanPrimal M) (GordanDual M) := by
  by_cases h1 : GordanPrimal M
  · exact Or.inl ⟨h1, fun h2 ↦ gordan_not_both M ⟨h1, h2⟩⟩
  · refine Or.inr ⟨?_, h1⟩
    let linM : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin M)
    let R : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range linM
    have hdisj : Disjoint (R : Set (EuclideanSpace ℝ (Fin n))) (southWestOctant n) := by
      rw [Set.disjoint_left]; rintro _ ⟨s, rfl⟩ hsO; exact h1 ⟨s, fun i ↦ hsO i⟩
    obtain ⟨uE, huE_ne, _, huE_R, huE_O, _⟩ := hyperplane_separation_octant R hdisj
    let u : Fin n → ℝ := uE.ofLp
    have hu_ne : u ≠ 0 := fun h ↦ huE_ne ((WithLp.ofLp_eq_zero 2).mp h)
    have hu_nonneg : ∀ i : Fin n, 0 ≤ u i := fun i ↦ by
      have hv_O : ∀ z ∈ southWestOctant n, 0 ≤ ⟪-uE, z⟫_ℝ := fun z hz ↦ by
        rw [inner_neg_left]; linarith [huE_O z hz]
      have hle := coord_nonpos_of_inner_nonneg_southWestOctant hv_O i
      change -u i ≤ 0 at hle; linarith
    have huM : Mᵀ *ᵥ u = 0 := by
      by_contra hne0
      obtain ⟨j, hj⟩ : ∃ j : Fin m, (Mᵀ *ᵥ u) j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (funext hall)
      let q : Fin m → ℝ := Pi.single j 1
      have horth := huE_R (linM q) ⟨q, rfl⟩
      rw [show linM q = WithLp.toLp 2 (M *ᵥ q) from rfl, real_inner_mulVec] at horth
      have hdot : (Mᵀ *ᵥ u) ⬝ᵥ q = (Mᵀ *ᵥ u) j := by simp [q]
      exact hj (hdot ▸ horth)
    exact ⟨u, hu_ne, hu_nonneg, huM⟩

/-- Unfolded statement of **Gordan's theorem**: for any `M : Matrix (Fin n) (Fin m) ℝ`, either
`(∃ s, ∀ i, (M *ᵥ s) i < 0)` or `(∃ u, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧ Mᵀ *ᵥ u = 0)`, and never both. -/
theorem gordan_theorem {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Xor (∃ s : Fin m → ℝ, ∀ i : Fin n, (M *ᵥ s) i < 0)
      (∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ Mᵀ *ᵥ u = 0) :=
  gordan_alternative M

/-- Equivalence form of **Gordan's theorem**: failure of primal strict inequality is equivalent to
existence of a nonzero nonnegative left-kernel vector. -/
theorem not_gordanPrimal_iff_gordanDual {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ¬ (∃ s : Fin m → ℝ, ∀ i : Fin n, (M *ᵥ s) i < 0) ↔
      ∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ i : Fin n, 0 ≤ u i) ∧ Mᵀ *ᵥ u = 0 := by
  rcases gordan_theorem M with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨fun hn ↦ (hn h1).elim, fun hd ↦ (h2 hd).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

end OctantAndGordan

end Papers.arxiv_2107_00250
