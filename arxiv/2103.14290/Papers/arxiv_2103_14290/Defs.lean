module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai, Jiawei
   Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, Chunyu Qi, "A Graph-based
   Conflict-free Cooperation Method for Intelligent Electric Vehicles at Unsignalized
   Intersections", arXiv:2103.14290, https://arxiv.org/abs/2103.14290. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai,
Jiawei Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, and Chunyu Qi,
"A Graph-based Conflict-free Cooperation Method for Intelligent Electric Vehicles at
Unsignalized Intersections", arXiv:2103.14290 (v3), https://arxiv.org/abs/2103.14290.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unsignalized Three-Lane Four-Arm Intersection Geometry, Conflict Sets, and Conflict Graphs

This module defines the Euclidean three-lane four-arm intersection geometry, lane crossing and
coexistence graphs, arriving vehicle scenarios, crossing and diverging conflict sets, the conflict
directed graph (`CDG`), and the coexisting undirected graph (`CUG`) from Chaoyi Chen et al.,
*"A Graph-based Conflict-free Cooperation Method for Intelligent Electric Vehicles at Unsignalized
Intersections"* (`arXiv:2103.14290v3`, Sections II–III).

## Main declarations

* `Papers.arxiv_2103_14290.Approach`, `Papers.arxiv_2103_14290.LaneRole`,
  `Papers.arxiv_2103_14290.IntersectionLane`, `Papers.arxiv_2103_14290.card_intersectionLane`,
  `Papers.arxiv_2103_14290.exitLane`, `Papers.arxiv_2103_14290.exitLane_bijective`
* `Papers.arxiv_2103_14290.laneStart`, `Papers.arxiv_2103_14290.laneEnd`,
  `Papers.arxiv_2103_14290.laneTrajectory`,
  `Papers.arxiv_2103_14290.laneTrajectory_injective`, `Papers.arxiv_2103_14290.LanesCross`,
  `Papers.arxiv_2103_14290.lanesCross_iff_bool`, `Papers.arxiv_2103_14290.laneCrossingGraph`,
  `Papers.arxiv_2103_14290.laneCoexistGraph`,
  `Papers.arxiv_2103_14290.card_edgeFinset_laneCrossingGraph`,
  `Papers.arxiv_2103_14290.not_lanesCross_of_rightTurn`,
  `Papers.arxiv_2103_14290.cliqueFree_three_nonRightTurn_laneCoexistGraph`,
  `Papers.arxiv_2103_14290.crossingPointSet`,
  `Papers.arxiv_2103_14290.crossingPointSet_def`,
  `Papers.arxiv_2103_14290.mem_crossingPointSet_iff`,
  `Papers.arxiv_2103_14290.existsUnique_mem_inter_range_laneTrajectory_of_lanesCross`,
  `Papers.arxiv_2103_14290.ncard_crossingPointSet`
* `Papers.arxiv_2103_14290.IntersectionScenario`, `Papers.arxiv_2103_14290.crossingSet`,
  `Papers.arxiv_2103_14290.laneDivergingSet`, `Papers.arxiv_2103_14290.exampleOneScenario`,
  `Papers.arxiv_2103_14290.IsLaneLeader`, `Papers.arxiv_2103_14290.divergingSet`
* `Papers.arxiv_2103_14290.unidirDigraph`, `Papers.arxiv_2103_14290.bidirDigraph`,
  `Papers.arxiv_2103_14290.conflictDigraph`,
  `Papers.arxiv_2103_14290.conflictDigraph_adj_succ_succ`,
  `Papers.arxiv_2103_14290.isLoopless_conflictDigraph`,
  `Papers.arxiv_2103_14290.isSource_zero_conflictDigraph`,
  `Papers.arxiv_2103_14290.coexistGraph`, `Papers.arxiv_2103_14290.coexistGraph_adj`,
  `Papers.arxiv_2103_14290.isFalseTwin_coexistGraph_of_lane_eq`,
  `Papers.arxiv_2103_14290.coexistGraph_cliqueFree_three_of_no_rightTurn`

## Source correspondence

Corresponds to `arXiv:2103.14290v3` (`root.tex`):
* Section II (``, ``, lines 121–172): `IntersectionLane`,
  `exitLane_bijective`, `laneTrajectory`, `LanesCross`, `card_edgeFinset_laneCrossingGraph`,
  `crossingPointSet`, `existsUnique_mem_inter_range_laneTrajectory_of_lanesCross`,
  `ncard_crossingPointSet`, `IntersectionScenario`, `crossingSet`, `laneDivergingSet`,
  `exampleOneScenario`.
* Section III.A (``, Definition 1, lines 178–190): `IsLaneLeader`,
  `divergingSet`, `unidirDigraph`, `bidirDigraph`, `conflictDigraph`.
* Section III.B (``, line 266, Definition 2, lines 268–272):
  `not_lanesCross_of_rightTurn`, `cliqueFree_three_nonRightTurn_laneCoexistGraph`, `coexistGraph`,
  `coexistGraph_adj`, `isFalseTwin_coexistGraph_of_lane_eq`,
  `coexistGraph_cliqueFree_three_of_no_rightTurn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_14290

open Finset Function

/-! ### 1. Three-Lane Four-Arm Intersection Geometry in `EuclideanSpace ℝ (Fin 2)` -/

section Geometry

/-- The four cardinal approaches of a four-arm intersection. -/
inductive Approach where
  /-- Incoming approach from the east arm. -/ | east
  /-- Incoming approach from the south arm. -/ | south
  /-- Incoming approach from the west arm. -/ | west
  /-- Incoming approach from the north arm. -/ | north
  deriving DecidableEq, Repr

/-- Finite enumeration of the four cardinal intersection approaches. -/
instance instFintypeApproach : Fintype Approach where
  elems := {.east, .south, .west, .north}
  complete a := by cases a <;> decide

/-- The three dedicated movement lanes on each incoming approach in right-hand traffic. -/
inductive LaneRole where
  /-- Dedicated inner left-turn lane. -/ | left
  /-- Dedicated center straight-through lane. -/ | middle
  /-- Dedicated outer right-turn lane. -/ | right
  deriving DecidableEq, Repr

/-- Finite enumeration of the three movement lane roles on an approach. -/
instance instFintypeLaneRole : Fintype LaneRole where
  elems := {.left, .middle, .right}
  complete r := by cases r <;> decide

/-- An incoming lane of the three-lane four-arm intersection, specified by `approach` and `role`. -/
@[ext] structure IntersectionLane where
  /-- Cardinal arm from which vehicles enter the intersection. -/ approach : Approach
  /-- Movement lane role within the approach arm. -/ role : LaneRole
  deriving DecidableEq, Repr

/-- Computable finite enumeration of all `12` incoming intersection lanes. -/
instance instFintypeIntersectionLane : Fintype IntersectionLane where
  elems := ⟨Multiset.ofList
    [⟨.east, .left⟩, ⟨.east, .middle⟩, ⟨.east, .right⟩,
     ⟨.south, .left⟩, ⟨.south, .middle⟩, ⟨.south, .right⟩,
     ⟨.west, .left⟩, ⟨.west, .middle⟩, ⟨.west, .right⟩,
     ⟨.north, .left⟩, ⟨.north, .middle⟩, ⟨.north, .right⟩], by decide⟩
  complete := fun ⟨a, r⟩ ↦ by cases a <;> cases r <;> decide

/-- The three-lane four-arm intersection has `12` incoming lanes. -/
@[simp] theorem card_intersectionLane : Fintype.card IntersectionLane = 12 := by decide

/-- Outgoing `(arm, laneIndex)` destination of each incoming lane under right-hand traffic. -/
def exitLane (l : IntersectionLane) : Approach × Fin 3 :=
  match l.approach, l.role with
  | .east, .left => (.south, 0) | .east, .middle => (.west, 1) | .east, .right => (.north, 2)
  | .north, .left => (.east, 0) | .north, .middle => (.south, 1) | .north, .right => (.west, 2)
  | .west, .left => (.north, 0) | .west, .middle => (.east, 1) | .west, .right => (.south, 2)
  | .south, .left => (.west, 0) | .south, .middle => (.north, 1) | .south, .right => (.east, 2)

/-- Distinct incoming lanes exit into distinct outgoing lanes (`exitLane` is bijective), proving
that converging conflicts cannot occur in the three-lane four-arm scenario. -/
theorem exitLane_bijective : Bijective exitLane := by
  refine (Fintype.bijective_iff_injective_and_card exitLane).mpr ⟨?_, by decide⟩
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩; cases a₁ <;> cases r₁ <;> cases a₂ <;> cases r₂ <;> decide

/-- Entry point in `[-4, 4]² ⊂ EuclideanSpace ℝ (Fin 2)` of each incoming lane. -/
noncomputable def laneStart (l : IntersectionLane) : EuclideanSpace ℝ (Fin 2) :=
  match l.approach, l.role with
  | .east, .left => !₂[(4 : ℝ), 1] | .east, .middle => !₂[(4 : ℝ), 2]
  | .east, .right => !₂[(4 : ℝ), 3] | .north, .left => !₂[(-1 : ℝ), 4]
  | .north, .middle => !₂[(-2 : ℝ), 4] | .north, .right => !₂[(-3 : ℝ), 4]
  | .west, .left => !₂[(-4 : ℝ), -1] | .west, .middle => !₂[(-4 : ℝ), -2]
  | .west, .right => !₂[(-4 : ℝ), -3] | .south, .left => !₂[(1 : ℝ), -4]
  | .south, .middle => !₂[(2 : ℝ), -4] | .south, .right => !₂[(3 : ℝ), -4]

/-- Exit point in `[-4, 4]² ⊂ EuclideanSpace ℝ (Fin 2)` of each incoming lane. -/
noncomputable def laneEnd (l : IntersectionLane) : EuclideanSpace ℝ (Fin 2) :=
  match l.approach, l.role with
  | .east, .left => !₂[(-1 : ℝ), -4] | .east, .middle => !₂[(-4 : ℝ), 2]
  | .east, .right => !₂[(3 : ℝ), 4] | .north, .left => !₂[(4 : ℝ), -1]
  | .north, .middle => !₂[(-2 : ℝ), -4] | .north, .right => !₂[(-4 : ℝ), 3]
  | .west, .left => !₂[(1 : ℝ), 4] | .west, .middle => !₂[(4 : ℝ), -2]
  | .west, .right => !₂[(-3 : ℝ), -4] | .south, .left => !₂[(-4 : ℝ), 1]
  | .south, .middle => !₂[(2 : ℝ), 4] | .south, .right => !₂[(4 : ℝ), -3]

/-- Affine Euclidean trajectory `t ↦ (1 - t) • laneStart l + t • laneEnd l` over `t ∈ [0, 1]`. -/
noncomputable def laneTrajectory (l : IntersectionLane) (t : Set.Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 2) := (1 - (t : ℝ)) • laneStart l + (t : ℝ) • laneEnd l

lemma laneTrajectory_def (l : IntersectionLane) (t : Set.Icc (0 : ℝ) 1) :
    laneTrajectory l t = (1 - (t : ℝ)) • laneStart l + (t : ℝ) • laneEnd l := rfl

@[simp] theorem laneTrajectory_zero (l : IntersectionLane) :
    laneTrajectory l 0 = laneStart l := by simp [laneTrajectory]

@[simp] theorem laneTrajectory_one (l : IntersectionLane) :
    laneTrajectory l 1 = laneEnd l := by simp [laneTrajectory]

private lemma euclidean_fin2_eq_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u.ofLp 0 = v.ofLp 0 ∧ u.ofLp 1 = v.ofLp 1 := by rw [PiLp.ext_iff, Fin.forall_fin_two]

/-- Every incoming lane has distinct entry and exit points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem laneStart_ne_laneEnd (l : IntersectionLane) : laneStart l ≠ laneEnd l := by
  rcases l with ⟨a, r⟩; intro h; rw [euclidean_fin2_eq_iff] at h
  cases a <;> cases r <;> norm_num [laneStart, laneEnd] at h

/-- Every lane trajectory segment `laneTrajectory l : [0, 1] → EuclideanSpace ℝ (Fin 2)` is
injective. -/
theorem laneTrajectory_injective (l : IntersectionLane) : Injective (laneTrajectory l) := by
  intro t₁ t₂ h; ext
  rw [laneTrajectory_def, laneTrajectory_def, euclidean_fin2_eq_iff] at h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
  rcases l with ⟨a, r⟩; cases a <;> cases r <;> simp [laneStart, laneEnd] at h <;> linarith

/-- Two distinct incoming lanes cross if their Euclidean trajectory segments intersect. -/
def LanesCross (l₁ l₂ : IntersectionLane) : Prop :=
  l₁ ≠ l₂ ∧ (Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)).Nonempty

lemma lanesCross_def (l₁ l₂ : IntersectionLane) : LanesCross l₁ l₂ =
    (l₁ ≠ l₂ ∧ (Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)).Nonempty) := rfl

@[grind =] theorem lanesCross_iff {l₁ l₂ : IntersectionLane} : LanesCross l₁ l₂ ↔
    l₁ ≠ l₂ ∧ ∃ t₁ t₂ : Set.Icc (0 : ℝ) 1, laneTrajectory l₁ t₁ = laneTrajectory l₂ t₂ := by
  rw [lanesCross_def]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t₁, rfl⟩, ⟨t₂, heq⟩⟩; exact ⟨t₁, t₂, heq.symm⟩
  · rintro ⟨t₁, t₂, heq⟩; exact ⟨laneTrajectory l₁ t₁, ⟨t₁, rfl⟩, ⟨t₂, heq.symm⟩⟩

/-- Crossing lanes are distinct. -/
theorem LanesCross.ne {l₁ l₂ : IntersectionLane} (h : LanesCross l₁ l₂) : l₁ ≠ l₂ := h.1

/-- Symmetry of `LanesCross`. -/
theorem LanesCross.symm {l₁ l₂ : IntersectionLane} (h : LanesCross l₁ l₂) : LanesCross l₂ l₁ := by
  obtain ⟨hne, t₁, t₂, heq⟩ := lanesCross_iff.mp h
  exact lanesCross_iff.mpr ⟨hne.symm, t₂, t₁, heq.symm⟩

/-- Commutativity of `LanesCross`. -/
theorem lanesCross_comm {l₁ l₂ : IntersectionLane} : LanesCross l₁ l₂ ↔ LanesCross l₂ l₁ :=
  ⟨LanesCross.symm, LanesCross.symm⟩

@[simp] theorem not_lanesCross_self (l : IntersectionLane) : ¬ LanesCross l l := fun h ↦ h.1 rfl

private def rotApproach : Approach → Approach
  | .east => .north | .north => .west | .west => .south | .south => .east

private def rotLane (l : IntersectionLane) : IntersectionLane := ⟨rotApproach l.approach, l.role⟩

private noncomputable def rotVec (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-p.ofLp 1, p.ofLp 0]

private lemma rotLane_injective : Injective rotLane := by
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h; cases a₁ <;> cases a₂ <;> cases r₁ <;> cases r₂ <;> cases h <;> rfl

private lemma rotVec_injective : Injective rotVec := by
  intro u v h; rw [euclidean_fin2_eq_iff] at h ⊢
  simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact ⟨h.2, by linarith⟩

private lemma laneTrajectory_rotLane (l : IntersectionLane) (t : Set.Icc (0 : ℝ) 1) :
    laneTrajectory (rotLane l) t = rotVec (laneTrajectory l t) := by
  rw [euclidean_fin2_eq_iff]; rcases l with ⟨a, r⟩
  cases a <;> cases r <;>
    simp [rotLane, rotApproach, rotVec, laneTrajectory, laneStart, laneEnd] <;> ring

private lemma lanesCross_rotLane_iff {l₁ l₂ : IntersectionLane} :
    LanesCross (rotLane l₁) (rotLane l₂) ↔ LanesCross l₁ l₂ := by
  simp only [lanesCross_iff, rotLane_injective.ne_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t₁, t₂, heq⟩; rw [laneTrajectory_rotLane, laneTrajectory_rotLane] at heq
    exact ⟨t₁, t₂, rotVec_injective heq⟩
  · rintro ⟨t₁, t₂, heq⟩
    exact ⟨t₁, t₂, by rw [laneTrajectory_rotLane, laneTrajectory_rotLane, heq]⟩

private lemma coord_sum_le_six_of_ne_east_right {l : IntersectionLane}
    (hl : l ≠ ⟨.east, .right⟩) (t : Set.Icc (0 : ℝ) 1) :
    (laneTrajectory l t).ofLp 0 + (laneTrajectory l t).ofLp 1 ≤ 6 := by
  have hstart : (laneStart l).ofLp 0 + (laneStart l).ofLp 1 ≤ 6 := by
    rcases l with ⟨a, r⟩; cases a <;> cases r <;> first | exact (hl rfl).elim | norm_num [laneStart]
  have hend : (laneEnd l).ofLp 0 + (laneEnd l).ofLp 1 ≤ 6 := by
    rcases l with ⟨a, r⟩; cases a <;> cases r <;> first | exact (hl rfl).elim | norm_num [laneEnd]
  simp only [laneTrajectory, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [t.2.1, t.2.2]

private lemma not_lanesCross_east_right (l : IntersectionLane) :
    ¬ LanesCross ⟨.east, .right⟩ l := by
  rw [lanesCross_iff]; rintro ⟨hne, t₁, t₂, heq⟩
  have hsum := coord_sum_le_six_of_ne_east_right hne.symm t₂; rw [← heq] at hsum
  simp only [laneTrajectory, laneStart, laneEnd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum; linarith

private lemma not_lanesCross_of_role_right_left {l₁ l₂ : IntersectionLane}
    (h : l₁.role = .right) : ¬ LanesCross l₁ l₂ := by
  rcases l₁ with ⟨a, r⟩; dsimp only at h; subst h; cases a
  · exact not_lanesCross_east_right l₂
  · rw [← lanesCross_rotLane_iff]; exact not_lanesCross_east_right _
  · rw [← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff]; exact not_lanesCross_east_right _
  · rw [← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff]
    exact not_lanesCross_east_right _

/-- Right-turn traffic flows have no geometric crossing conflict with any other traffic flow. -/
theorem not_lanesCross_of_rightTurn {l₁ l₂ : IntersectionLane}
    (h : l₁.role = .right ∨ l₂.role = .right) : ¬ LanesCross l₁ l₂ :=
  h.elim not_lanesCross_of_role_right_left fun h₂ hc ↦ not_lanesCross_of_role_right_left h₂ hc.symm

/-- Exact Boolean decision function for the Euclidean crossing relation `LanesCross`. -/
def lanesCrossBool (l₁ l₂ : IntersectionLane) : Bool :=
  let a₂ := match l₁.approach, l₂.approach with
    | .east, a => a
    | .south, .east => .north | .south, .north => .west
    | .south, .west => .south | .south, .south => .east
    | .west, .east => .west | .west, .north => .south
    | .west, .west => .east | .west, .south => .north
    | .north, .east => .south | .north, .north => .east
    | .north, .west => .north | .north, .south => .west
  match l₁.role, a₂, l₂.role with
  | .right, _, _ => false
  | .middle, .north, .left | .middle, .north, .middle
  | .middle, .west, .left | .middle, .south, .middle => true
  | .middle, _, _ => false
  | .left, .north, .left | .left, .west, .middle
  | .left, .south, .left | .left, .south, .middle => true
  | .left, _, _ => false

private lemma lanesCrossBool_rotLane (l₁ l₂ : IntersectionLane) :
    lanesCrossBool (rotLane l₁) (rotLane l₂) = lanesCrossBool l₁ l₂ := by
  rcases l₁ with ⟨a₁, r₁⟩; rcases l₂ with ⟨a₂, r₂⟩
  cases a₁ <;> cases a₂ <;> cases r₁ <;> cases r₂ <;> rfl

private lemma lanesCross_of_params {l₁ l₂ : IntersectionLane} (hne : l₁ ≠ l₂)
    (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hx : (1 - t₁) * (laneStart l₁).ofLp 0 + t₁ * (laneEnd l₁).ofLp 0 =
      (1 - t₂) * (laneStart l₂).ofLp 0 + t₂ * (laneEnd l₂).ofLp 0)
    (hy : (1 - t₁) * (laneStart l₁).ofLp 1 + t₁ * (laneEnd l₁).ofLp 1 =
      (1 - t₂) * (laneStart l₂).ofLp 1 + t₂ * (laneEnd l₂).ofLp 1) : LanesCross l₁ l₂ :=
  lanesCross_iff.mpr ⟨hne, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩,
    euclidean_fin2_eq_iff.mpr ⟨by simpa [laneTrajectory] using hx,
      by simpa [laneTrajectory] using hy⟩⟩

private lemma not_lanesCross_of_sep {l₁ l₂ : IntersectionLane}
    (h : ∀ t₁ t₂ : Set.Icc (0 : ℝ) 1,
      (laneTrajectory l₁ t₁).ofLp 0 = (laneTrajectory l₂ t₂).ofLp 0 →
      (laneTrajectory l₁ t₁).ofLp 1 = (laneTrajectory l₂ t₂).ofLp 1 → False) :
    ¬ LanesCross l₁ l₂ := by
  rw [lanesCross_iff]; rintro ⟨_, t₁, t₂, heq⟩
  rw [euclidean_fin2_eq_iff] at heq; exact h t₁ t₂ heq.1 heq.2

private lemma lanesCross_east_iff_bool (r : LaneRole) (l₂ : IntersectionLane) :
    LanesCross ⟨.east, r⟩ l₂ ↔ lanesCrossBool ⟨.east, r⟩ l₂ = true := by
  cases r
  · rcases l₂ with ⟨a₂, r₂⟩; cases r₂
    · cases a₂
      · simp [lanesCrossBool]
      · exact iff_of_true (lanesCross_of_params (by decide) (4 / 5) (1 / 5) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
      · exact iff_of_false (not_lanesCross_of_sep fun _ _ hx hy ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hx hy; linarith) (by decide)
      · exact iff_of_true (lanesCross_of_params (by decide) (1 / 5) (4 / 5) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
    · cases a₂
      · exact iff_of_false (not_lanesCross_of_sep fun t₁ _ _ hy ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hy; linarith [t₁.2.1]) (by decide)
      · exact iff_of_true (lanesCross_of_params (by decide) (2 / 5) (3 / 8) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
      · exact iff_of_true (lanesCross_of_params (by decide) (3 / 5) (5 / 8) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
      · exact iff_of_false (not_lanesCross_of_sep fun t₁ _ hx _ ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hx; linarith [t₁.2.2]) (by decide)
    · cases a₂ <;> exact iff_of_false (not_lanesCross_of_rightTurn (.inr rfl)) (by decide)
  · rcases l₂ with ⟨a₂, r₂⟩; cases r₂
    · cases a₂
      · exact iff_of_false (not_lanesCross_of_sep fun _ t₂ _ hy ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hy; linarith [t₂.2.1]) (by decide)
      · exact iff_of_false (not_lanesCross_of_sep fun _ t₂ _ hy ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hy; linarith [t₂.2.2]) (by decide)
      · exact iff_of_true (lanesCross_of_params (by decide) (5 / 8) (3 / 5) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
      · exact iff_of_true (lanesCross_of_params (by decide) (3 / 8) (2 / 5) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
    · cases a₂
      · simp [lanesCrossBool]
      · exact iff_of_true (lanesCross_of_params (by decide) (1 / 4) (3 / 4) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
      · exact iff_of_false (not_lanesCross_of_sep fun _ _ _ hy ↦ by
          simp [laneTrajectory, laneStart, laneEnd] at hy; linarith) (by decide)
      · exact iff_of_true (lanesCross_of_params (by decide) (3 / 4) (1 / 4) (by norm_num)
          (by norm_num) (by norm_num [laneStart, laneEnd]) (by norm_num [laneStart, laneEnd])) rfl
    · cases a₂ <;> exact iff_of_false (not_lanesCross_of_rightTurn (.inr rfl)) (by decide)
  · exact iff_of_false (not_lanesCross_east_right l₂)
      (by rcases l₂ with ⟨a₂, r₂⟩; cases a₂ <;> cases r₂ <;> decide)

/-- Equivalence between the Euclidean trajectory-crossing relation `LanesCross` and its Boolean
decision table `lanesCrossBool`. -/
theorem lanesCross_iff_bool {l₁ l₂ : IntersectionLane} :
    LanesCross l₁ l₂ ↔ lanesCrossBool l₁ l₂ = true := by
  rcases l₁ with ⟨a₁, r₁⟩; cases a₁
  · exact lanesCross_east_iff_bool r₁ l₂
  · rw [← lanesCross_rotLane_iff, ← lanesCrossBool_rotLane]
    exact lanesCross_east_iff_bool r₁ (rotLane l₂)
  · rw [← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff,
      ← lanesCrossBool_rotLane, ← lanesCrossBool_rotLane]
    exact lanesCross_east_iff_bool r₁ (rotLane (rotLane l₂))
  · rw [← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff, ← lanesCross_rotLane_iff,
      ← lanesCrossBool_rotLane, ← lanesCrossBool_rotLane, ← lanesCrossBool_rotLane]
    exact lanesCross_east_iff_bool r₁ (rotLane (rotLane (rotLane l₂)))

/-- Decidability of `LanesCross`. -/
instance instDecidableRelLanesCross : DecidableRel LanesCross :=
  fun _ _ ↦ decidable_of_iff' _ lanesCross_iff_bool

/-- Undirected crossing-conflict graph on the `12` incoming intersection lanes. -/
def laneCrossingGraph : SimpleGraph IntersectionLane where
  Adj := LanesCross
  symm := ⟨fun _ _ ↦ LanesCross.symm⟩
  loopless := ⟨not_lanesCross_self⟩

lemma laneCrossingGraph_def : laneCrossingGraph =
    { Adj := LanesCross, symm := ⟨fun _ _ ↦ LanesCross.symm⟩, loopless := ⟨not_lanesCross_self⟩ } :=
  rfl

@[simp, grind =] theorem laneCrossingGraph_adj {l₁ l₂ : IntersectionLane} :
    laneCrossingGraph.Adj l₁ l₂ ↔ LanesCross l₁ l₂ := .rfl

/-- Decidability of adjacency in `laneCrossingGraph`. -/
instance instDecidableRelLaneCrossingGraphAdj : DecidableRel laneCrossingGraph.Adj :=
  instDecidableRelLanesCross

/-- Undirected lane-coexistence graph `laneCrossingGraphᶜ` on the `12` incoming lanes. -/
def laneCoexistGraph : SimpleGraph IntersectionLane := laneCrossingGraphᶜ

lemma laneCoexistGraph_def : laneCoexistGraph = laneCrossingGraphᶜ := rfl

@[simp, grind =] theorem laneCoexistGraph_adj {l₁ l₂ : IntersectionLane} :
    laneCoexistGraph.Adj l₁ l₂ ↔ l₁ ≠ l₂ ∧ ¬ LanesCross l₁ l₂ := SimpleGraph.compl_adj _ _ _

/-- Decidability of adjacency in `laneCoexistGraph`. -/
instance instDecidableRelLaneCoexistGraphAdj : DecidableRel laneCoexistGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ laneCoexistGraph_adj

/-- The three-lane four-arm intersection has `16` crossing conflict pairs among its `12` lanes. -/
theorem card_edgeFinset_laneCrossingGraph : laneCrossingGraph.edgeFinset.card = 16 := by decide

private lemma not_three_nonRight_pairwise_coexist {l₁ l₂ l₃ : IntersectionLane}
    (h₁ : l₁.role ≠ .right) (h₂ : l₂.role ≠ .right) (h₃ : l₃.role ≠ .right)
    (h₁₂ : laneCoexistGraph.Adj l₁ l₂) (h₁₃ : laneCoexistGraph.Adj l₁ l₃) :
    ¬ laneCoexistGraph.Adj l₂ l₃ := by
  rcases l₁ with ⟨a₁, r₁⟩; rcases l₂ with ⟨a₂, r₂⟩; rcases l₃ with ⟨a₃, r₃⟩
  dsimp only at h₁ h₂ h₃
  simp only [laneCoexistGraph_adj, lanesCross_iff_bool, Bool.not_eq_true] at h₁₂ h₁₃ ⊢
  revert a₂ r₂ a₃ r₃ h₂ h₃ h₁₂ h₁₃
  cases a₁ <;> cases r₁ <;> first | exact (h₁ rfl).elim | decide

/-- Among the `8` left-turn and straight-through incoming lanes, at most `2` can traverse the
intersection simultaneously without crossing (`CliqueFree 3`). -/
theorem cliqueFree_three_nonRightTurn_laneCoexistGraph :
    (laneCoexistGraph.induce {l : IntersectionLane | l.role ≠ .right}).CliqueFree 3 := by
  intro t ht; obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact not_three_nonRight_pairwise_coexist a.2 b.2 c.2 hab hac hbc

/-- Set of geometric crossing conflict points in `EuclideanSpace ℝ (Fin 2)` where two distinct
incoming lane trajectories intersect. -/
noncomputable def crossingPointSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ l₁ l₂ : IntersectionLane,
    l₁ ≠ l₂ ∧ p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)}

lemma crossingPointSet_def : crossingPointSet =
    {p | ∃ l₁ l₂ : IntersectionLane,
      l₁ ≠ l₂ ∧ p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)} := rfl

@[grind =] theorem mem_crossingPointSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ crossingPointSet ↔ ∃ l₁ l₂ : IntersectionLane,
      l₁ ≠ l₂ ∧ p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂) := .rfl

private noncomputable def invRotVec (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.ofLp 1, -p.ofLp 0]

private lemma invRotVec_rotVec (p : EuclideanSpace ℝ (Fin 2)) : invRotVec (rotVec p) = p := by
  rw [euclidean_fin2_eq_iff]
  simp only [invRotVec, rotVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_neg, and_self]

private noncomputable def intVec (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(z.1 : ℝ), (z.2 : ℝ)]

private lemma intVec_injective : Injective intVec := by
  intro z₁ z₂ h
  rw [euclidean_fin2_eq_iff] at h
  simp only [intVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_inj] at h
  exact Prod.ext h.1 h.2

private def eastCrossingIntPt (r₁ : LaneRole) (l₂ : IntersectionLane) : ℤ × ℤ :=
  match r₁, l₂.approach, l₂.role with
  | .left, .south, .left => (0, -3)
  | .left, .south, .middle => (2, -1)
  | .left, .west, .middle => (1, -2)
  | .left, .north, .left => (3, 0)
  | .middle, .south, .middle => (2, 2)
  | .middle, .west, .left => (-1, 2)
  | .middle, .north, .left => (1, 2)
  | .middle, .north, .middle => (-2, 2)
  | _, _, _ => (0, 0)

private def invRotInt (z : ℤ × ℤ) : ℤ × ℤ := (z.2, -z.1)

private def crossingIntPt (l₁ l₂ : IntersectionLane) : ℤ × ℤ :=
  match l₁.approach with
  | .east => eastCrossingIntPt l₁.role l₂
  | .south => invRotInt (eastCrossingIntPt l₁.role (rotLane l₂))
  | .west => invRotInt (invRotInt (eastCrossingIntPt l₁.role (rotLane (rotLane l₂))))
  | .north =>
      invRotInt (invRotInt (invRotInt
        (eastCrossingIntPt l₁.role (rotLane (rotLane (rotLane l₂))))))

private lemma intVec_invRotInt (z : ℤ × ℤ) : intVec (invRotInt z) = invRotVec (intVec z) := by
  rw [euclidean_fin2_eq_iff]
  simp [intVec, invRotInt, invRotVec]

private lemma eq_intVec_eastCrossingIntPt_of_mem_inter {l₁ l₂ : IntersectionLane}
    (ha : l₁.approach = .east) (hc : LanesCross l₁ l₂) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)) :
    p = intVec (eastCrossingIntPt l₁.role l₂) := by
  rcases l₁ with ⟨a₁, r₁⟩; cases ha
  have hbool := lanesCross_iff_bool.mp hc
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hp
  rw [euclidean_fin2_eq_iff] at ht₁ ht₂ ⊢
  rcases l₂ with ⟨a₂, r₂⟩
  cases r₁ <;> cases a₂ <;> cases r₂
  all_goals try exact absurd hbool (by decide)
  all_goals
    simp only [intVec, eastCrossingIntPt, laneTrajectory, laneStart, laneEnd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at ht₁ ht₂ ⊢
    norm_num at ht₁ ht₂ ⊢
    exact ⟨by linarith, by linarith⟩

private lemma existsUnique_east {r₁ : LaneRole} {l₂ : IntersectionLane}
    (hc : LanesCross ⟨.east, r₁⟩ l₂) :
    ∃! p : EuclideanSpace ℝ (Fin 2),
      p ∈ Set.range (laneTrajectory ⟨.east, r₁⟩) ∩ Set.range (laneTrajectory l₂) := by
  obtain ⟨q, hq⟩ := hc.2
  exact ⟨q, hq, fun p hp ↦ (eq_intVec_eastCrossingIntPt_of_mem_inter rfl hc hp).trans
    (eq_intVec_eastCrossingIntPt_of_mem_inter rfl hc hq).symm⟩

private lemma existsUnique_of_rotLane {l₁ l₂ : IntersectionLane}
    (h : ∃! q : EuclideanSpace ℝ (Fin 2),
      q ∈ Set.range (laneTrajectory (rotLane l₁)) ∩ Set.range (laneTrajectory (rotLane l₂))) :
    ∃! p : EuclideanSpace ℝ (Fin 2),
      p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂) := by
  obtain ⟨q, ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩, huniq⟩ := h
  rw [laneTrajectory_rotLane] at ht₁ ht₂
  refine ⟨laneTrajectory l₁ t₁, ⟨⟨t₁, rfl⟩,
    ⟨t₂, rotVec_injective (ht₂.trans ht₁.symm)⟩⟩, fun p ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ ↦ ?_⟩
  apply rotVec_injective
  rw [ht₁]
  exact huniq (rotVec p)
    ⟨⟨s₁, by rw [laneTrajectory_rotLane, hs₁]⟩, ⟨s₂, by rw [laneTrajectory_rotLane, hs₂]⟩⟩

/-- Every pair of crossing incoming lanes intersects at a unique geometric point in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem existsUnique_mem_inter_range_laneTrajectory_of_lanesCross {l₁ l₂ : IntersectionLane}
    (h : LanesCross l₁ l₂) :
    ∃! p : EuclideanSpace ℝ (Fin 2),
      p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂) := by
  rcases l₁ with ⟨a₁, r₁⟩; cases a₁
  · exact existsUnique_east h
  · exact existsUnique_of_rotLane (existsUnique_east (lanesCross_rotLane_iff.mpr h))
  · exact existsUnique_of_rotLane (existsUnique_of_rotLane
      (existsUnique_east (lanesCross_rotLane_iff.mpr (lanesCross_rotLane_iff.mpr h))))
  · exact existsUnique_of_rotLane (existsUnique_of_rotLane (existsUnique_of_rotLane
      (existsUnique_east (lanesCross_rotLane_iff.mpr
        (lanesCross_rotLane_iff.mpr (lanesCross_rotLane_iff.mpr h))))))

private lemma mem_inter_rotLane {l₁ l₂ : IntersectionLane} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)) :
    rotVec p ∈
      Set.range (laneTrajectory (rotLane l₁)) ∩ Set.range (laneTrajectory (rotLane l₂)) := by
  obtain ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩ := hp
  exact ⟨⟨t₁, laneTrajectory_rotLane l₁ t₁⟩, ⟨t₂, by rw [laneTrajectory_rotLane, ht₂]⟩⟩

private lemma eq_intVec_invRotInt_of_rotVec_eq {p : EuclideanSpace ℝ (Fin 2)} {z : ℤ × ℤ}
    (h : rotVec p = intVec z) : p = intVec (invRotInt z) := by
  have h' := congrArg invRotVec h
  rwa [invRotVec_rotVec, ← intVec_invRotInt] at h'

private lemma eq_intVec_crossingIntPt_of_mem_inter {l₁ l₂ : IntersectionLane}
    (hc : LanesCross l₁ l₂) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.range (laneTrajectory l₁) ∩ Set.range (laneTrajectory l₂)) :
    p = intVec (crossingIntPt l₁ l₂) := by
  rcases l₁ with ⟨a₁, r₁⟩; cases a₁ <;> dsimp only [crossingIntPt]
  · exact eq_intVec_eastCrossingIntPt_of_mem_inter rfl hc hp
  · exact eq_intVec_invRotInt_of_rotVec_eq (eq_intVec_eastCrossingIntPt_of_mem_inter
      rfl (lanesCross_rotLane_iff.mpr hc) (mem_inter_rotLane hp))
  · exact eq_intVec_invRotInt_of_rotVec_eq (eq_intVec_invRotInt_of_rotVec_eq
      (eq_intVec_eastCrossingIntPt_of_mem_inter rfl
        (lanesCross_rotLane_iff.mpr (lanesCross_rotLane_iff.mpr hc))
        (mem_inter_rotLane (mem_inter_rotLane hp))))
  · exact eq_intVec_invRotInt_of_rotVec_eq (eq_intVec_invRotInt_of_rotVec_eq
      (eq_intVec_invRotInt_of_rotVec_eq (eq_intVec_eastCrossingIntPt_of_mem_inter rfl
        (lanesCross_rotLane_iff.mpr (lanesCross_rotLane_iff.mpr (lanesCross_rotLane_iff.mpr hc)))
        (mem_inter_rotLane (mem_inter_rotLane (mem_inter_rotLane hp))))))

private def crossingIntPointFinset : Finset (ℤ × ℤ) :=
  {(2, 2), (-2, 2), (-2, -2), (2, -2),
   (3, 0), (0, 3), (-3, 0), (0, -3),
   (2, -1), (1, 2), (-2, 1), (-1, -2),
   (1, -2), (2, 1), (-1, 2), (-2, -1)}

private noncomputable def crossingPointFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(2 : ℝ), 2], !₂[(-2 : ℝ), 2], !₂[(-2 : ℝ), -2], !₂[(2 : ℝ), -2],
   !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 3], !₂[(-3 : ℝ), 0], !₂[(0 : ℝ), -3],
   !₂[(2 : ℝ), -1], !₂[(1 : ℝ), 2], !₂[(-2 : ℝ), 1], !₂[(-1 : ℝ), -2],
   !₂[(1 : ℝ), -2], !₂[(2 : ℝ), 1], !₂[(-1 : ℝ), 2], !₂[(-2 : ℝ), -1]}

private lemma crossingIntPt_mem_of_lanesCrossBool {l₁ l₂ : IntersectionLane}
    (h : lanesCrossBool l₁ l₂ = true) : crossingIntPt l₁ l₂ ∈ crossingIntPointFinset := by
  revert l₁ l₂ h; decide

private lemma exists_lanesCrossBool_of_mem_crossingIntPointFinset {z : ℤ × ℤ}
    (hz : z ∈ crossingIntPointFinset) :
    ∃ l₁ l₂ : IntersectionLane, lanesCrossBool l₁ l₂ = true ∧ crossingIntPt l₁ l₂ = z := by
  revert z hz; decide

/-- The `16` crossing lane pairs intersect at `16` pairwise distinct geometric points in
`EuclideanSpace ℝ (Fin 2)`: `(±2, ±2)`, `(±3, 0)`, `(0, ±3)`, `(±2, ±1)`, and `(±1, ±2)`. -/
theorem ncard_crossingPointSet : crossingPointSet.ncard = 16 := by
  classical
  have hfin : crossingPointFinset = crossingIntPointFinset.image intVec := by
    simp [crossingPointFinset, crossingIntPointFinset, intVec]
  have hset : crossingPointSet = (crossingPointFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p; rw [mem_crossingPointSet_iff, Finset.mem_coe, hfin, Finset.mem_image]
    constructor
    · rintro ⟨l₁, l₂, hne, hp⟩
      have hc : LanesCross l₁ l₂ := ⟨hne, ⟨p, hp⟩⟩
      exact ⟨crossingIntPt l₁ l₂,
        crossingIntPt_mem_of_lanesCrossBool (lanesCross_iff_bool.mp hc),
        (eq_intVec_crossingIntPt_of_mem_inter hc hp).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨l₁, l₂, hbool, rfl⟩ := exists_lanesCrossBool_of_mem_crossingIntPointFinset hz
      have hc : LanesCross l₁ l₂ := lanesCross_iff_bool.mpr hbool
      obtain ⟨q, hq⟩ := hc.2
      rw [eq_intVec_crossingIntPt_of_mem_inter hc hq] at hq
      exact ⟨l₁, l₂, hc.1, hq⟩
  rw [hset, Set.ncard_coe_finset, hfin, Finset.card_image_of_injective _ intVec_injective]
  decide

end Geometry

/-! ### 2. Incoming Vehicle Scenarios, Conflict Sets, and Benchmark Example -/

section Scenario

/-- An incoming intersection scenario of `N` arriving vehicles `0, …, N - 1`. -/
@[ext] structure IntersectionScenario (N : ℕ) where
  /-- Dedicated incoming lane of each arriving vehicle `i : Fin N`. -/
  lane : Fin N → IntersectionLane
  deriving DecidableEq

/-- Finite enumeration of all `12 ^ N` incoming vehicle scenarios of length `N`. -/
noncomputable instance instFintypeIntersectionScenario (N : ℕ) :
    Fintype (IntersectionScenario N) :=
  Fintype.ofEquiv (Fin N → IntersectionLane)
    { toFun := IntersectionScenario.mk, invFun := IntersectionScenario.lane,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Crossing conflict set of vehicle `i` among earlier-arriving vehicles `m < i`. -/
def crossingSet {N : ℕ} (S : IntersectionScenario N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun m ↦ m < i ∧ LanesCross (S.lane m) (S.lane i))

lemma crossingSet_def {N : ℕ} (S : IntersectionScenario N) (i : Fin N) :
    crossingSet S i = Finset.univ.filter (fun m ↦ m < i ∧ LanesCross (S.lane m) (S.lane i)) := rfl

@[simp, grind =] theorem mem_crossingSet_iff {N : ℕ} {S : IntersectionScenario N} {i m : Fin N} :
    m ∈ crossingSet S i ↔ m < i ∧ LanesCross (S.lane m) (S.lane i) := by simp [crossingSet_def]

/-- Same-lane diverging conflict set of vehicle `i` among earlier-arriving vehicles `m < i`. -/
def laneDivergingSet {N : ℕ} (S : IntersectionScenario N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun m ↦ m < i ∧ S.lane m = S.lane i)

lemma laneDivergingSet_def {N : ℕ} (S : IntersectionScenario N) (i : Fin N) :
    laneDivergingSet S i = Finset.univ.filter (fun m ↦ m < i ∧ S.lane m = S.lane i) := rfl

@[simp, grind =] theorem mem_laneDivergingSet_iff {N : ℕ} {S : IntersectionScenario N}
    {i m : Fin N} : m ∈ laneDivergingSet S i ↔ m < i ∧ S.lane m = S.lane i := by
  simp [laneDivergingSet_def]

/-- Six-vehicle benchmark intersection scenario: east middle, east left, south middle, west middle,
north middle, north middle. -/
def exampleOneScenario : IntersectionScenario 6 where
  lane := ![⟨.east, .middle⟩, ⟨.east, .left⟩, ⟨.south, .middle⟩,
    ⟨.west, .middle⟩, ⟨.north, .middle⟩, ⟨.north, .middle⟩]

lemma exampleOneScenario_def : exampleOneScenario =
    ⟨![⟨.east, .middle⟩, ⟨.east, .left⟩, ⟨.south, .middle⟩,
      ⟨.west, .middle⟩, ⟨.north, .middle⟩, ⟨.north, .middle⟩]⟩ := rfl

/-- Crossing conflict sets of vehicles `0..5` in `exampleOneScenario`. -/
theorem crossingSet_exampleOneScenario :
    crossingSet exampleOneScenario 0 = ∅ ∧
    crossingSet exampleOneScenario 1 = ∅ ∧
    crossingSet exampleOneScenario 2 = {0, 1} ∧
    crossingSet exampleOneScenario 3 = {1, 2} ∧
    crossingSet exampleOneScenario 4 = {0, 3} ∧
    crossingSet exampleOneScenario 5 = {0, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext m; fin_cases m <;> decide)

/-- Same-lane diverging conflict sets of vehicles `0..5` in `exampleOneScenario`. -/
theorem laneDivergingSet_exampleOneScenario :
    laneDivergingSet exampleOneScenario 0 = ∅ ∧
    laneDivergingSet exampleOneScenario 1 = ∅ ∧
    laneDivergingSet exampleOneScenario 2 = ∅ ∧
    laneDivergingSet exampleOneScenario 3 = ∅ ∧
    laneDivergingSet exampleOneScenario 4 = ∅ ∧
    laneDivergingSet exampleOneScenario 5 = {4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext m; fin_cases m <;> decide)

end Scenario

/-! ### 3. Conflict Directed Graph and Coexisting Undirected Graph -/

section ConflictGraphs

variable {N : ℕ}

/-- Vehicle `i` is the leading vehicle on its lane if no earlier vehicle `m < i` occupies
`S.lane i`. -/
def IsLaneLeader (S : IntersectionScenario N) (i : Fin N) : Prop :=
  ∀ m : Fin N, m < i → S.lane m ≠ S.lane i

lemma isLaneLeader_def (S : IntersectionScenario N) (i : Fin N) :
    IsLaneLeader S i = ∀ m : Fin N, m < i → S.lane m ≠ S.lane i := rfl

@[simp, grind =] theorem isLaneLeader_iff {S : IntersectionScenario N} {i : Fin N} :
    IsLaneLeader S i ↔ ∀ m : Fin N, m < i → S.lane m ≠ S.lane i := .rfl

/-- Decidability of `IsLaneLeader`. -/
instance instDecidableIsLaneLeader (S : IntersectionScenario N) (i : Fin N) :
    Decidable (IsLaneLeader S i) := decidable_of_iff' _ isLaneLeader_iff

/-- A vehicle is a lane leader if and only if its same-lane diverging set is empty. -/
theorem isLaneLeader_iff_laneDivergingSet_eq_empty {S : IntersectionScenario N} {i : Fin N} :
    IsLaneLeader S i ↔ laneDivergingSet S i = ∅ := by simp [Finset.eq_empty_iff_forall_notMem]

/-- Augmented diverging set of vehicle `i` in `Fin (N + 1)`: earlier same-lane vehicles `m.succ`
together with virtual leading vertex `0` when `i` is a lane leader. -/
def divergingSet (S : IntersectionScenario N) (i : Fin N) : Finset (Fin (N + 1)) :=
  (laneDivergingSet S i).map ⟨Fin.succ, Fin.succ_injective _⟩ ∪ if IsLaneLeader S i then {0} else ∅

lemma divergingSet_def (S : IntersectionScenario N) (i : Fin N) : divergingSet S i =
    ((laneDivergingSet S i).map ⟨Fin.succ, Fin.succ_injective _⟩ ∪
      if IsLaneLeader S i then {0} else ∅) := rfl

@[simp, grind =] theorem mem_divergingSet_iff {S : IntersectionScenario N} {i : Fin N}
    {x : Fin (N + 1)} : x ∈ divergingSet S i ↔
      (∃ m : Fin N, (m < i ∧ S.lane m = S.lane i) ∧ m.succ = x) ∨ (IsLaneLeader S i ∧ x = 0) := by
  rw [divergingSet_def, Finset.mem_union, Finset.mem_map]
  simp only [mem_laneDivergingSet_iff, Function.Embedding.coeFn_mk]
  refine or_congr_right ?_; split_ifs with h
  · simp only [Finset.mem_singleton, iff_and_self]; exact fun _ ↦ h
  · simp only [Finset.notMem_empty, false_iff, not_and]; exact fun h' _ ↦ h h'

/-- Every element of `divergingSet S i` is strictly smaller than `i.succ` in `Fin (N + 1)`. -/
theorem lt_succ_of_mem_divergingSet {S : IntersectionScenario N} {i : Fin N} {x : Fin (N + 1)}
    (hx : x ∈ divergingSet S i) : x < i.succ := by
  rcases mem_divergingSet_iff.mp hx with ⟨m, ⟨hmi, -⟩, rfl⟩ | ⟨-, rfl⟩
  · exact Fin.succ_lt_succ_iff.mpr hmi
  · exact Fin.succ_pos i

/-- Augmented diverging sets of vehicles `0..5` in `exampleOneScenario`. -/
theorem divergingSet_exampleOneScenario :
    divergingSet exampleOneScenario 0 = {0} ∧
    divergingSet exampleOneScenario 1 = {0} ∧
    divergingSet exampleOneScenario 2 = {0} ∧
    divergingSet exampleOneScenario 3 = {0} ∧
    divergingSet exampleOneScenario 4 = {0} ∧
    divergingSet exampleOneScenario 5 = {(4 : Fin 6).succ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> decide)

/-- Unidirectional diverging-conflict digraph on `Fin (N + 1)`. -/
def unidirDigraph (S : IntersectionScenario N) : Digraph (Fin (N + 1)) where
  Adj x y := ∃ j : Fin N, y = j.succ ∧ x ∈ divergingSet S j

lemma unidirDigraph_def (S : IntersectionScenario N) :
    unidirDigraph S = ⟨fun x y ↦ ∃ j : Fin N, y = j.succ ∧ x ∈ divergingSet S j⟩ := rfl

@[simp, grind =] theorem unidirDigraph_adj {S : IntersectionScenario N} {x y : Fin (N + 1)} :
    (unidirDigraph S).Adj x y ↔ ∃ j : Fin N, y = j.succ ∧ x ∈ divergingSet S j := .rfl

/-- Every arc `x → y` in `unidirDigraph S` satisfies `x < y`. -/
theorem lt_of_unidirDigraph_adj {S : IntersectionScenario N} {x y : Fin (N + 1)}
    (h : (unidirDigraph S).Adj x y) : x < y := by
  obtain ⟨j, rfl, hx⟩ := h; exact lt_succ_of_mem_divergingSet hx

/-- Bidirectional crossing-conflict digraph on `Fin (N + 1)`. -/
def bidirDigraph (S : IntersectionScenario N) : Digraph (Fin (N + 1)) where
  Adj x y := ∃ i j : Fin N, x = i.succ ∧ y = j.succ ∧ LanesCross (S.lane i) (S.lane j)

lemma bidirDigraph_def (S : IntersectionScenario N) : bidirDigraph S =
    ⟨fun x y ↦ ∃ i j : Fin N, x = i.succ ∧ y = j.succ ∧ LanesCross (S.lane i) (S.lane j)⟩ := rfl

@[simp, grind =] theorem bidirDigraph_adj {S : IntersectionScenario N} {x y : Fin (N + 1)} :
    (bidirDigraph S).Adj x y ↔
      ∃ i j : Fin N, x = i.succ ∧ y = j.succ ∧ LanesCross (S.lane i) (S.lane j) := .rfl

/-- The crossing-conflict subdigraph `bidirDigraph S` is symmetric. -/
theorem isSymmetric_bidirDigraph (S : IntersectionScenario N) : (bidirDigraph S).IsSymmetric := by
  rintro _ _ ⟨i, j, rfl, rfl, hcross⟩; exact ⟨j, i, rfl, rfl, hcross.symm⟩

/-- Conflict directed graph `unidirDigraph S ⊔ bidirDigraph S` on `Fin (N + 1)`. -/
def conflictDigraph (S : IntersectionScenario N) : Digraph (Fin (N + 1)) :=
  unidirDigraph S ⊔ bidirDigraph S

lemma conflictDigraph_def (S : IntersectionScenario N) :
    conflictDigraph S = unidirDigraph S ⊔ bidirDigraph S := rfl

@[simp, grind =] theorem conflictDigraph_adj {S : IntersectionScenario N} {x y : Fin (N + 1)} :
    (conflictDigraph S).Adj x y ↔ (unidirDigraph S).Adj x y ∨ (bidirDigraph S).Adj x y := .rfl

/-- Characterization of conflict-digraph arcs between real vehicle vertices `i.succ` and `j.succ`.
-/
theorem conflictDigraph_adj_succ_succ {S : IntersectionScenario N} {i j : Fin N} :
    (conflictDigraph S).Adj i.succ j.succ ↔
      (i < j ∧ S.lane i = S.lane j) ∨ LanesCross (S.lane i) (S.lane j) := by
  rw [conflictDigraph_adj, unidirDigraph_adj, bidirDigraph_adj]; constructor
  · rintro (⟨k, hk, hmem⟩ | ⟨a, b, ha, hb, hcross⟩)
    · cases Fin.succ_injective _ hk
      rcases mem_divergingSet_iff.mp hmem with ⟨m, hm, hms⟩ | ⟨_, h0⟩
      · cases Fin.succ_injective _ hms; exact .inl hm
      · exact absurd h0 (Fin.succ_ne_zero i)
    · cases Fin.succ_injective _ ha; cases Fin.succ_injective _ hb; exact .inr hcross
  · rintro (hdiv | hcross)
    · exact .inl ⟨j, rfl, mem_divergingSet_iff.mpr (.inl ⟨i, hdiv, rfl⟩)⟩
    · exact .inr ⟨i, j, rfl, rfl, hcross⟩

/-- The conflict directed graph is loopless. -/
theorem isLoopless_conflictDigraph (S : IntersectionScenario N) :
    (conflictDigraph S).IsLoopless := by
  intro v hv; rcases hv with hu | ⟨i, j, rfl, hj, hcross⟩
  · exact (lt_irrefl v) (lt_of_unidirDigraph_adj hu)
  · cases Fin.succ_injective _ hj; exact not_lanesCross_self _ hcross

/-- Virtual leading vertex `0` has no incoming arcs in `conflictDigraph S`. -/
theorem isSource_zero_conflictDigraph (S : IntersectionScenario N) :
    (conflictDigraph S).IsSource 0 := by
  intro u hu; rcases hu with ⟨j, hj, -⟩ | ⟨_, j, -, hj, -⟩ <;> exact Fin.succ_ne_zero j hj.symm

/-- Coexisting undirected graph on the `N` real vehicles `Fin N`, placing an undirected edge
between distinct vehicles without conflict arcs in either direction in `conflictDigraph S`. -/
def coexistGraph (S : IntersectionScenario N) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ¬ (conflictDigraph S).Adj i.succ j.succ ∧
    ¬ (conflictDigraph S).Adj j.succ i.succ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma coexistGraph_def (S : IntersectionScenario N) : coexistGraph S =
    { Adj := fun i j ↦ i ≠ j ∧ ¬ (conflictDigraph S).Adj i.succ j.succ ∧
        ¬ (conflictDigraph S).Adj j.succ i.succ
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Characterization of `coexistGraph` adjacency via absence of arcs in `conflictDigraph S`. -/
theorem coexistGraph_adj_iff_not_conflictDigraph {S : IntersectionScenario N} {i j : Fin N} :
    (coexistGraph S).Adj i j ↔
      i ≠ j ∧ ¬ (conflictDigraph S).Adj i.succ j.succ ∧
        ¬ (conflictDigraph S).Adj j.succ i.succ := .rfl

/-- Two vehicles are adjacent in `coexistGraph S` if and only if they occupy distinct, non-crossing
incoming lanes. -/
@[simp, grind =] theorem coexistGraph_adj {S : IntersectionScenario N} {i j : Fin N} :
    (coexistGraph S).Adj i j ↔ S.lane i ≠ S.lane j ∧ ¬ LanesCross (S.lane i) (S.lane j) := by
  rw [coexistGraph_adj_iff_not_conflictDigraph, conflictDigraph_adj_succ_succ,
    conflictDigraph_adj_succ_succ]; constructor
  · rintro ⟨hne, h₁, h₂⟩; refine ⟨fun hlane ↦ ?_, fun hcross ↦ h₁ (.inr hcross)⟩
    exact (lt_or_gt_of_ne hne).elim (fun hij ↦ h₁ (.inl ⟨hij, hlane⟩))
      fun hji ↦ h₂ (.inl ⟨hji, hlane.symm⟩)
  · rintro ⟨hlane, hncross⟩; refine ⟨fun heq ↦ hlane (congrArg S.lane heq), ?_, ?_⟩
    · rintro (⟨-, hl⟩ | hc); exacts [hlane hl, hncross hc]
    · rintro (⟨-, hl⟩ | hc); exacts [hlane hl.symm, hncross hc.symm]

/-- Decidability of adjacency in `coexistGraph S`. -/
instance instDecidableRelCoexistGraphAdj (S : IntersectionScenario N) :
    DecidableRel (coexistGraph S).Adj := fun _ _ ↦ decidable_of_iff' _ coexistGraph_adj

/-- Distinct vehicles occupying the same incoming lane are false twins in `coexistGraph S`. -/
theorem isFalseTwin_coexistGraph_of_lane_eq {S : IntersectionScenario N} {i j : Fin N}
    (hlane : S.lane i = S.lane j) (hne : i ≠ j) : (coexistGraph S).IsFalseTwin i j :=
  SimpleGraph.isFalseTwin_iff.mpr ⟨hne, by simp [hlane], fun _ _ _ ↦ by simp [hlane]⟩

/-- Without right-turn vehicles, at most `2` vehicles can coexist pairwise (`CliqueFree 3`). -/
theorem coexistGraph_cliqueFree_three_of_no_rightTurn {S : IntersectionScenario N}
    (h : ∀ i : Fin N, (S.lane i).role ≠ .right) : (coexistGraph S).CliqueFree 3 := by
  intro t ht; obtain ⟨i, j, k, hij, hik, hjk, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact cliqueFree_three_nonRightTurn_laneCoexistGraph
    {⟨S.lane i, h i⟩, ⟨S.lane j, h j⟩, ⟨S.lane k, h k⟩}
    (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨laneCoexistGraph_adj.mpr (coexistGraph_adj.mp hij),
       laneCoexistGraph_adj.mpr (coexistGraph_adj.mp hik),
       laneCoexistGraph_adj.mpr (coexistGraph_adj.mp hjk)⟩)

end ConflictGraphs

end Papers.arxiv_2103_14290
