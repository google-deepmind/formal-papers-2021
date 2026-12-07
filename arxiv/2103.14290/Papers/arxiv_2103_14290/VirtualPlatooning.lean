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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_14290.Scenario
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Virtual Platooning Topology, Depth-Telescoping Alignment, and Closed-Loop Feedback Dynamics

This module formalizes the virtual platooning topology, depth-telescoping asymptotic position and
velocity alignment along spanning trees, conflict-free simultaneous intersection traversal for
equal-depth vehicles, and the closed-loop second-order longitudinal vehicle dynamics under linear
proportional-derivative feedback control from Chaoyi Chen et al., *"A Graph-based Conflict-free
Cooperation Method for Intelligent Electric Vehicles at Unsignalized Intersections"*
(`arXiv:2103.14290v3`).

## Main declarations

* `Papers.arxiv_2103_14290.IsVirtualPlatoon`, `Papers.arxiv_2103_14290.isVirtualPlatoon_def`,
  `Papers.arxiv_2103_14290.isVirtualPlatoon_iff`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_norm_vel_sub_of_adj`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_vel_sub_of_adj`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_pos_sub_des_of_adj`
* `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_vel_sub_zero`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_norm_vel_sub`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_pos_offset`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_pos_sub_depth_diff`,
  `Papers.arxiv_2103_14290.IsVirtualPlatoon.tendsto_pos_sub_of_treeDepth_eq`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree.tendsto_pos_sub_and_coexist_of_treeDepth_eq`
* `Papers.arxiv_2103_14290.IsSecondOrderLinearFeedbackPlatoon`,
  `Papers.arxiv_2103_14290.isSecondOrderLinearFeedbackPlatoon_def`,
  `Papers.arxiv_2103_14290.isSecondOrderLinearFeedbackPlatoon_iff`,
  `Papers.arxiv_2103_14290.IsSecondOrderLinearFeedbackPlatoon.pos_zero_eq`,
  `Papers.arxiv_2103_14290.exists_secondOrderLinearFeedbackPlatoon_isVirtualPlatoon`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree.exists_secondOrderLinearFeedbackPlatoon`,
  `Papers.arxiv_2103_14290.exists_secondOrderLinearFeedbackPlatoon_exampleOneScenario`,
  `Papers.arxiv_2103_14290.exists_not_isVirtualPlatoon_of_zero_gain`

## Source correspondence

Corresponds to `arXiv:2103.14290v3` (`root.tex`):
* Section III.C (`Virtual Platooning Topology`, lines 324–332, Equation (1)):
  `IsVirtualPlatoon`, `isVirtualPlatoon_iff`, `IsVirtualPlatoon.tendsto_norm_vel_sub_of_adj`,
  `IsVirtualPlatoon.tendsto_pos_sub_des_of_adj`.
* Section III.C (lines 333–337, Equation (2), invoking ``):
  `IsVirtualPlatoon.tendsto_vel_sub_zero`, `IsVirtualPlatoon.tendsto_norm_vel_sub`,
  `IsVirtualPlatoon.tendsto_pos_offset`, `IsVirtualPlatoon.tendsto_pos_sub_of_treeDepth_eq`,
  `IsConflictFeasibleTree.tendsto_pos_sub_and_coexist_of_treeDepth_eq`.
* Section III.A (line 180) and Section III.C (line 339, second-order vehicle state
  `x_i = [p_i; v_i]` and linear feedback controller):
  `IsSecondOrderLinearFeedbackPlatoon`, `IsSecondOrderLinearFeedbackPlatoon.pos_zero_eq`,
  `exists_secondOrderLinearFeedbackPlatoon_isVirtualPlatoon`,
  `IsConflictFeasibleTree.exists_secondOrderLinearFeedbackPlatoon`,
  `exists_secondOrderLinearFeedbackPlatoon_exampleOneScenario`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_14290

open Filter

/-! ### 1. Virtual Platooning Topology and Car-Following Asymptotics -/

section VirtualPlatoon

variable {N : ℕ}

/-- Longitudinal position trajectories `p` and velocity trajectories `v` on `Fin (N + 1)` form a
virtual platoon along spanning digraph `T` with desired inter-vehicle spacing `D_des` if every real
vehicle `i.succ` asymptotically tracks the velocity of each preceding neighbor `j`
(`T.Adj j i.succ`) and maintains asymptotic spacing `p j t - p i.succ t → D_des` as `t → ∞`. -/
def IsVirtualPlatoon (T : Digraph (Fin (N + 1))) (p v : Fin (N + 1) → ℝ → ℝ) (D_des : ℝ) : Prop :=
  ∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ →
    Filter.Tendsto (fun t ↦ ‖v i.succ t - v j t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t ↦ p j t - p i.succ t - D_des) Filter.atTop (nhds 0)

lemma isVirtualPlatoon_def (T : Digraph (Fin (N + 1))) (p v : Fin (N + 1) → ℝ → ℝ) (D_des : ℝ) :
    IsVirtualPlatoon T p v D_des =
      ∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ →
        Filter.Tendsto (fun t ↦ ‖v i.succ t - v j t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ p j t - p i.succ t - D_des) Filter.atTop (nhds 0) := rfl

@[grind =] theorem isVirtualPlatoon_iff {T : Digraph (Fin (N + 1))} {p v : Fin (N + 1) → ℝ → ℝ}
    {D_des : ℝ} : IsVirtualPlatoon T p v D_des ↔
      ∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ →
        Filter.Tendsto (fun t ↦ ‖v i.succ t - v j t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ p j t - p i.succ t - D_des) Filter.atTop (nhds 0) := .rfl

/-- Along any arc `j → i.succ` of `T`, the velocity norm error `‖v i.succ t - v j t‖` tends to `0`.
-/
theorem IsVirtualPlatoon.tendsto_norm_vel_sub_of_adj {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hvp : IsVirtualPlatoon T p v D_des)
    {i : Fin N} {j : Fin (N + 1)} (hadj : T.Adj j i.succ) :
    Filter.Tendsto (fun t ↦ ‖v i.succ t - v j t‖) Filter.atTop (nhds 0) :=
  (hvp i j hadj).1

/-- Along any arc `j → i.succ` of `T`, the signed velocity error `v i.succ t - v j t` tends to `0`.
-/
theorem IsVirtualPlatoon.tendsto_vel_sub_of_adj {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hvp : IsVirtualPlatoon T p v D_des)
    {i : Fin N} {j : Fin (N + 1)} (hadj : T.Adj j i.succ) :
    Filter.Tendsto (fun t ↦ v i.succ t - v j t) Filter.atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (hvp.tendsto_norm_vel_sub_of_adj hadj)

/-- Along any arc `j → i.succ` of `T`, the spacing error `p j t - p i.succ t - D_des` tends to `0`.
-/
theorem IsVirtualPlatoon.tendsto_pos_sub_des_of_adj {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hvp : IsVirtualPlatoon T p v D_des)
    {i : Fin N} {j : Fin (N + 1)} (hadj : T.Adj j i.succ) :
    Filter.Tendsto (fun t ↦ p j t - p i.succ t - D_des) Filter.atTop (nhds 0) :=
  (hvp i j hadj).2

/-! ### 2. Depth-Telescoping Along Strict Rooted Trees and Conflict-Free Alignment -/

private lemma exists_parent_of_treeDepth_eq_succ {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) {x : Fin (N + 1)} {k : ℕ}
    (hx : treeDepth T x = k + 1) :
    ∃ (i : Fin N) (j : Fin (N + 1)), x = i.succ ∧ T.Adj j i.succ ∧ treeDepth T j = k := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [treeDepth_zero] at hx
    exact Nat.succ_ne_zero k hx.symm
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
  have hmem : i.succ ∈ T.reverse.inTreeLevel 0 (k + 1) := by
    rw [Digraph.mem_inTreeLevel_iff, ← treeDepth_def]
    exact hx
  rw [hT.inTreeLevel_succ k] at hmem
  obtain ⟨j, hj, hadj⟩ := hmem
  rw [Digraph.mem_inTreeLevel_iff, ← treeDepth_def] at hj
  exact ⟨i, j, rfl, hadj, hj⟩

/-- In a virtual platoon along a spanning tree `T` whose reverse is a strict rooted in-tree at `0`,
every vertex `x` asymptotically synchronizes its velocity with the virtual leader `0`. -/
theorem IsVirtualPlatoon.tendsto_vel_sub_zero {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hT : T.reverse.IsStrictRootedInTree 0)
    (hvp : IsVirtualPlatoon T p v D_des) (x : Fin (N + 1)) :
    Filter.Tendsto (fun t ↦ v x t - v 0 t) Filter.atTop (nhds 0) := by
  suffices h : ∀ (d : ℕ) (y : Fin (N + 1)), treeDepth T y = d →
      Filter.Tendsto (fun t ↦ v y t - v 0 t) Filter.atTop (nhds 0) from h (treeDepth T x) x rfl
  intro d
  induction d with
  | zero =>
    intro y hy
    have hmem : y ∈ T.reverse.inTreeLevel 0 0 := by
      rw [Digraph.mem_inTreeLevel_iff, ← treeDepth_def]
      exact hy
    rw [Digraph.inTreeLevel_zero hT.isRootedInTree, Set.mem_singleton_iff] at hmem
    subst hmem
    simp [sub_self]
  | succ k ih =>
    intro y hy
    obtain ⟨i, j, rfl, hadj, hj⟩ := exists_parent_of_treeDepth_eq_succ hT hy
    have hsum := (hvp.tendsto_vel_sub_of_adj hadj).add (ih j hj)
    rw [add_zero] at hsum
    refine hsum.congr fun t ↦ ?_
    ring

/-- In a virtual platoon along a spanning tree `T` whose reverse is a strict rooted in-tree at `0`,
every pair of vertices `x, y : Fin (N + 1)` achieves asymptotic velocity synchronization
`‖v x t - v y t‖ → 0`. -/
theorem IsVirtualPlatoon.tendsto_norm_vel_sub {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hT : T.reverse.IsStrictRootedInTree 0)
    (hvp : IsVirtualPlatoon T p v D_des) (x y : Fin (N + 1)) :
    Filter.Tendsto (fun t ↦ ‖v x t - v y t‖) Filter.atTop (nhds 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hsub := (hvp.tendsto_vel_sub_zero hT x).sub (hvp.tendsto_vel_sub_zero hT y)
  rw [sub_self] at hsub
  exact hsub.congr fun t ↦ by ring

/-- In a virtual platoon along a spanning tree `T` whose reverse is a strict rooted in-tree at `0`,
every vertex `x` converges longitudinally to offset `(treeDepth T x : ℝ) * D_des` behind the
virtual leading vehicle `0`. -/
theorem IsVirtualPlatoon.tendsto_pos_offset {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hT : T.reverse.IsStrictRootedInTree 0)
    (hvp : IsVirtualPlatoon T p v D_des) (x : Fin (N + 1)) :
    Filter.Tendsto (fun t ↦ p 0 t - p x t - (treeDepth T x : ℝ) * D_des)
      Filter.atTop (nhds 0) := by
  suffices h : ∀ (d : ℕ) (y : Fin (N + 1)), treeDepth T y = d →
      Filter.Tendsto (fun t ↦ p 0 t - p y t - (d : ℝ) * D_des) Filter.atTop (nhds 0) from
    h (treeDepth T x) x rfl
  intro d
  induction d with
  | zero =>
    intro y hy
    have hmem : y ∈ T.reverse.inTreeLevel 0 0 := by
      rw [Digraph.mem_inTreeLevel_iff, ← treeDepth_def]
      exact hy
    rw [Digraph.inTreeLevel_zero hT.isRootedInTree, Set.mem_singleton_iff] at hmem
    subst hmem
    simp
  | succ k ih =>
    intro y hy
    obtain ⟨i, j, rfl, hadj, hj⟩ := exists_parent_of_treeDepth_eq_succ hT hy
    have hsum := (ih j hj).add (hvp.tendsto_pos_sub_des_of_adj hadj)
    rw [add_zero] at hsum
    refine hsum.congr fun t ↦ ?_
    push_cast
    ring

/-- Longitudinal spacing between any two vertices `x` and `y` in a virtual platoon along a strict
rooted tree converges to `((treeDepth T y : ℝ) - (treeDepth T x : ℝ)) * D_des`. -/
theorem IsVirtualPlatoon.tendsto_pos_sub_depth_diff {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hT : T.reverse.IsStrictRootedInTree 0)
    (hvp : IsVirtualPlatoon T p v D_des) (x y : Fin (N + 1)) :
    Filter.Tendsto
      (fun t ↦ p x t - p y t - ((treeDepth T y : ℝ) - (treeDepth T x : ℝ)) * D_des)
      Filter.atTop (nhds 0) := by
  have hsub := (hvp.tendsto_pos_offset hT y).sub (hvp.tendsto_pos_offset hT x)
  rw [sub_self] at hsub
  exact hsub.congr fun t ↦ by ring

/-- Two real vehicles `i.succ` and `j.succ` of equal depth in a strict rooted virtual-platooning
spanning tree asymptotically align their longitudinal positions: `p i.succ t - p j.succ t → 0`. -/
theorem IsVirtualPlatoon.tendsto_pos_sub_of_treeDepth_eq {T : Digraph (Fin (N + 1))}
    {p v : Fin (N + 1) → ℝ → ℝ} {D_des : ℝ} (hT : T.reverse.IsStrictRootedInTree 0)
    (hvp : IsVirtualPlatoon T p v D_des) {i j : Fin N}
    (hd : treeDepth T i.succ = treeDepth T j.succ) :
    Filter.Tendsto (fun t ↦ p i.succ t - p j.succ t) Filter.atTop (nhds 0) := by
  have h := hvp.tendsto_pos_sub_depth_diff hT i.succ j.succ
  rw [hd] at h
  simpa using h

/-- Distinct real vehicles `i ≠ j` at the same depth in a conflict-feasible passing tree `T` are
adjacent in `coexistGraph S`, traverse disjoint Euclidean lane trajectories across the intersection,
and asymptotically align their virtual longitudinal positions (`p i.succ t - p j.succ t → 0`). -/
theorem IsConflictFeasibleTree.tendsto_pos_sub_and_coexist_of_treeDepth_eq
    {S : IntersectionScenario N} {T : Digraph (Fin (N + 1))} {p v : Fin (N + 1) → ℝ → ℝ}
    {D_des : ℝ} (hT : IsConflictFeasibleTree S T) (hvp : IsVirtualPlatoon T p v D_des)
    {i j : Fin N} (hne : i ≠ j) (hd : treeDepth T i.succ = treeDepth T j.succ) :
    (coexistGraph S).Adj i j ∧
      Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ ∧
      Filter.Tendsto (fun t ↦ p i.succ t - p j.succ t) Filter.atTop (nhds 0) := by
  obtain ⟨-, hstrict, hcoex, -⟩ := isConflictFeasibleTree_iff.mp hT
  have hadj : (coexistGraph S).Adj i j := hcoex i j hd hne
  obtain ⟨hlane, hncross⟩ := coexistGraph_adj.mp hadj
  refine ⟨hadj, Set.eq_empty_iff_forall_notMem.mpr ?_,
    hvp.tendsto_pos_sub_of_treeDepth_eq hstrict hd⟩
  rintro _ ⟨⟨t₁, rfl⟩, ⟨t₂, heq⟩⟩
  exact hncross (lanesCross_iff.mpr ⟨hlane, t₁, t₂, heq.symm⟩)

end VirtualPlatoon

/-! ### 3. Closed-Loop Second-Order Vehicle Dynamics and Linear Feedback Realization -/

section SecondOrderFeedback

variable {N : ℕ}

/-- Closed-loop second-order longitudinal vehicle dynamics (`ṗ = v`, `v̇ = u`) on `Fin (N + 1)`
with constant-velocity virtual leader `0` (`v 0 t = v_des`, `u 0 t = 0`) and linear
proportional-derivative car-following feedback along every spanning-tree edge `(j, i.succ)`. -/
def IsSecondOrderLinearFeedbackPlatoon (T : Digraph (Fin (N + 1)))
    (p v u : Fin (N + 1) → ℝ → ℝ) (v_des D_des kp kv : ℝ) : Prop :=
  (∀ t : ℝ, v 0 t = v_des ∧ u 0 t = 0) ∧
  (∀ (x : Fin (N + 1)) (t : ℝ), HasDerivAt (p x) (v x t) t ∧ HasDerivAt (v x) (u x t) t) ∧
  (∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ → ∀ t : ℝ,
    u i.succ t = kp * (p j t - p i.succ t - D_des) + kv * (v j t - v i.succ t))

lemma isSecondOrderLinearFeedbackPlatoon_def (T : Digraph (Fin (N + 1)))
    (p v u : Fin (N + 1) → ℝ → ℝ) (v_des D_des kp kv : ℝ) :
    IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des kp kv =
      ((∀ t : ℝ, v 0 t = v_des ∧ u 0 t = 0) ∧
      (∀ (x : Fin (N + 1)) (t : ℝ), HasDerivAt (p x) (v x t) t ∧ HasDerivAt (v x) (u x t) t) ∧
      (∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ → ∀ t : ℝ,
        u i.succ t = kp * (p j t - p i.succ t - D_des) + kv * (v j t - v i.succ t))) := rfl

@[grind =] theorem isSecondOrderLinearFeedbackPlatoon_iff {T : Digraph (Fin (N + 1))}
    {p v u : Fin (N + 1) → ℝ → ℝ} {v_des D_des kp kv : ℝ} :
    IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des kp kv ↔
      (∀ t : ℝ, v 0 t = v_des ∧ u 0 t = 0) ∧
      (∀ (x : Fin (N + 1)) (t : ℝ), HasDerivAt (p x) (v x t) t ∧ HasDerivAt (v x) (u x t) t) ∧
      (∀ (i : Fin N) (j : Fin (N + 1)), T.Adj j i.succ → ∀ t : ℝ,
        u i.succ t = kp * (p j t - p i.succ t - D_des) + kv * (v j t - v i.succ t)) := .rfl

/-- In any second-order linear feedback platoon, the virtual leader `0` moves with exact affine
constant-velocity trajectory `p 0 t = p 0 0 + v_des * t` for all `t : ℝ`. -/
theorem IsSecondOrderLinearFeedbackPlatoon.pos_zero_eq {T : Digraph (Fin (N + 1))}
    {p v u : Fin (N + 1) → ℝ → ℝ} {v_des D_des kp kv : ℝ}
    (h : IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des kp kv) (t : ℝ) :
    p 0 t = p 0 0 + v_des * t := by
  let g : ℝ → ℝ := fun s ↦ p 0 s - (p 0 0 + v_des * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hp : HasDerivAt (p 0) v_des s := (h.1 s).1 ▸ (h.2.1 0 s).1
    have hlin : HasDerivAt (fun r ↦ p 0 0 + v_des * r) v_des s := by
      have hid : HasDerivAt (fun r : ℝ ↦ v_des * r) (v_des * 1) s :=
        (hasDerivAt_id' s).const_mul v_des
      rw [mul_one] at hid
      exact hid.const_add (p 0 0)
    exact (hp.sub hlin).congr_deriv (sub_self v_des)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  dsimp only [g] at hconst
  linarith

private lemma exists_unique_parent {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (i : Fin N) :
    ∃! j : Fin (N + 1), T.Adj j i.succ := by
  have hd_ne : treeDepth T i.succ ≠ 0 := fun h0 ↦ by
    have hmem : i.succ ∈ T.reverse.inTreeLevel 0 0 := by
      rw [Digraph.mem_inTreeLevel_iff, ← treeDepth_def]
      exact h0
    rw [Digraph.inTreeLevel_zero hT.isRootedInTree, Set.mem_singleton_iff] at hmem
    exact Fin.succ_ne_zero i hmem
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
  obtain ⟨i', j, hi', hadj, -⟩ := exists_parent_of_treeDepth_eq_succ hT hk
  cases Fin.succ_injective _ hi'
  exact ⟨j, hadj, fun j' hadj' ↦ hT.eq_of_adj_left hadj' hadj⟩

private noncomputable def treeParent {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (i : Fin N) : Fin (N + 1) :=
  (exists_unique_parent hT i).choose

private lemma adj_treeParent {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (i : Fin N) :
    T.Adj (treeParent hT i) i.succ :=
  (exists_unique_parent hT i).choose_spec.1

private lemma eq_treeParent_of_adj {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) {i : Fin N} {j : Fin (N + 1)}
    (hadj : T.Adj j i.succ) : j = treeParent hT i :=
  (exists_unique_parent hT i).choose_spec.2 j hadj

private lemma treeDepth_succ_eq_treeParent {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (i : Fin N) :
    treeDepth T i.succ = treeDepth T (treeParent hT i) + 1 := by
  rw [treeDepth_def, treeDepth_def]
  exact hT.inTreeDepth_eq_succ_of_adj (adj_treeParent hT i)

private noncomputable def intPoly (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun k a ↦ Polynomial.monomial (k + 1) (a / (k + 1 : ℝ))

private lemma eval_zero_intPoly (P : Polynomial ℝ) : (intPoly P).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, intPoly, Polynomial.sum_def]
  simp

private lemma derivative_intPoly (P : Polynomial ℝ) :
    Polynomial.derivative (intPoly P) = P := by
  rw [intPoly, Polynomial.sum_def, map_sum]
  conv_rhs => rw [P.as_sum_support]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_monomial]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk]

private noncomputable def dampedDerivPoly (lam : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative P - Polynomial.C lam * P

private noncomputable def polyExp (lam : ℝ) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  P.eval t * Real.exp (-lam * t)

private lemma hasDerivAt_polyExp (lam : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (polyExp lam P) (polyExp lam (dampedDerivPoly lam P) t) t := by
  have hpoly : HasDerivAt (fun s ↦ P.eval s) ((Polynomial.derivative P).eval t) t := P.hasDerivAt t
  have hexp_in : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
    have h := (hasDerivAt_id' t).const_mul (-lam)
    rwa [mul_one] at h
  have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t :=
    (Real.hasDerivAt_exp (-lam * t)).comp t hexp_in
  refine (hpoly.mul hexp).congr_deriv ?_
  simp only [polyExp, dampedDerivPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma tendsto_polyExp_atTop {lam : ℝ} (hlam : 0 < lam) (P : Polynomial ℝ) :
    Filter.Tendsto (polyExp lam P) Filter.atTop (nhds 0) := by
  have hmon : ∀ k : ℕ,
      Filter.Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-lam * t)) Filter.atTop (nhds 0) := fun k ↦ by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.tendsto_id.const_mul_atTop hlam)
    have hmul := hcomp.const_mul (lam ^ k)⁻¹
    rw [mul_zero] at hmul
    have hlamk : lam ^ k ≠ 0 := pow_ne_zero k hlam.ne'
    refine hmul.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow, ← neg_mul, mul_assoc (lam ^ k), inv_mul_cancel_left₀ hlamk]
  have hrange : ∀ n : ℕ, Filter.Tendsto
      (fun t : ℝ ↦ ∑ k ∈ Finset.range n, P.coeff k * (t ^ k * Real.exp (-lam * t)))
      Filter.atTop (nhds 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hterm := (hmon m).const_mul (P.coeff m)
      rw [mul_zero] at hterm
      have hadd := ih.add hterm
      rw [add_zero] at hadd
      exact hadd.congr fun t ↦ (Finset.sum_range_succ _ m).symm
  refine (hrange (P.natDegree + 1)).congr fun t ↦ ?_
  simp only [polyExp, Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]

private noncomputable def envPolyAux {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ)
    (vInit : Fin N → ℝ) (lam : ℝ) : ℕ → Fin (N + 1) → Polynomial ℝ
  | 0, _ => 0
  | d + 1, x =>
    Fin.cases 0 (fun i ↦
      let Wj := envPolyAux hT v_des D_des pInit vInit lam d (treeParent hT i)
      let Q := Polynomial.C (2 * lam) * Polynomial.derivative Wj - Polynomial.C (lam ^ 2) * Wj
      let e0 := pInit i.succ - (pInit 0 - (treeDepth T i.succ : ℝ) * D_des)
      let de0 := vInit i - v_des
      Polynomial.C e0 + Polynomial.C (de0 + lam * e0) * Polynomial.X + intPoly (intPoly Q)) x

private noncomputable def envPoly {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ)
    (vInit : Fin N → ℝ) (lam : ℝ) (x : Fin (N + 1)) : Polynomial ℝ :=
  envPolyAux hT v_des D_des pInit vInit lam (treeDepth T x) x

private lemma envPoly_zero {T : Digraph (Fin (N + 1))} (hT : T.reverse.IsStrictRootedInTree 0)
    (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ) (vInit : Fin N → ℝ) (lam : ℝ) :
    envPoly hT v_des D_des pInit vInit lam 0 = 0 := by
  simp [envPoly, envPolyAux]

private lemma envPoly_succ {T : Digraph (Fin (N + 1))} (hT : T.reverse.IsStrictRootedInTree 0)
    (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ) (vInit : Fin N → ℝ) (lam : ℝ) (i : Fin N) :
    let Wj := envPoly hT v_des D_des pInit vInit lam (treeParent hT i)
    let Q := Polynomial.C (2 * lam) * Polynomial.derivative Wj - Polynomial.C (lam ^ 2) * Wj
    let e0 := pInit i.succ - (pInit 0 - (treeDepth T i.succ : ℝ) * D_des)
    let de0 := vInit i - v_des
    envPoly hT v_des D_des pInit vInit lam i.succ =
      Polynomial.C e0 + Polynomial.C (de0 + lam * e0) * Polynomial.X + intPoly (intPoly Q) := by
  dsimp only [envPoly]
  conv_lhs => rw [treeDepth_succ_eq_treeParent hT i]
  simp only [envPolyAux, Fin.cases_succ]

/-- For every spanning tree `T` whose reverse is a strict rooted in-tree at `0`, every desired
velocity `v_des` and spacing `D_des`, every initial position vector `pInit` and real-vehicle
initial velocity vector `vInit`, and every positive feedback pole `0 < lam`, there exist smooth
closed-loop trajectories `(p, v, u)` realizing the prescribed initial conditions, satisfying
`IsSecondOrderLinearFeedbackPlatoon` with gains `kp = lam ^ 2` and `kv = 2 * lam`, and converging
asymptotically as a virtual platoon (`IsVirtualPlatoon T p v D_des`). -/
theorem exists_secondOrderLinearFeedbackPlatoon_isVirtualPlatoon {T : Digraph (Fin (N + 1))}
    (hT : T.reverse.IsStrictRootedInTree 0) (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ)
    (vInit : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ p v u : Fin (N + 1) → ℝ → ℝ,
      p 0 0 = pInit 0 ∧
      (∀ i : Fin N, p i.succ 0 = pInit i.succ ∧ v i.succ 0 = vInit i) ∧
      IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des (lam ^ 2) (2 * lam) ∧
      IsVirtualPlatoon T p v D_des := by
  let W := envPoly hT v_des D_des pInit vInit lam
  let err : Fin (N + 1) → ℝ → ℝ := fun x ↦ polyExp lam (W x)
  let derr : Fin (N + 1) → ℝ → ℝ := fun x ↦ polyExp lam (dampedDerivPoly lam (W x))
  let dderr : Fin (N + 1) → ℝ → ℝ :=
    fun x ↦ polyExp lam (dampedDerivPoly lam (dampedDerivPoly lam (W x)))
  let p : Fin (N + 1) → ℝ → ℝ :=
    fun x t ↦ pInit 0 + v_des * t - (treeDepth T x : ℝ) * D_des + err x t
  let v : Fin (N + 1) → ℝ → ℝ := fun x t ↦ v_des + derr x t
  let u : Fin (N + 1) → ℝ → ℝ := dderr
  refine ⟨p, v, u, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [p, err, W, envPoly_zero, polyExp]
  · intro i
    have hW := envPoly_succ hT v_des D_des pInit vInit lam i
    have hderivW : Polynomial.derivative (W i.succ) =
        Polynomial.C (vInit i - v_des +
          lam * (pInit i.succ - (pInit 0 - (treeDepth T i.succ : ℝ) * D_des))) +
          intPoly (Polynomial.C (2 * lam) * Polynomial.derivative (W (treeParent hT i)) -
            Polynomial.C (lam ^ 2) * W (treeParent hT i)) := by
      dsimp only [W]
      rw [hW]
      simp [derivative_intPoly]
    have heval0 : (W i.succ).eval 0 =
        pInit i.succ - (pInit 0 - (treeDepth T i.succ : ℝ) * D_des) := by
      dsimp only [W]
      rw [hW]
      simp [eval_zero_intPoly]
    have hdeval0 : (Polynomial.derivative (W i.succ)).eval 0 =
        vInit i - v_des + lam * (pInit i.succ - (pInit 0 - (treeDepth T i.succ : ℝ) * D_des)) := by
      rw [hderivW]
      simp [eval_zero_intPoly]
    constructor
    · simp only [p, err, polyExp, heval0, mul_zero, Real.exp_zero, mul_one]
      ring
    · simp only [v, derr, polyExp, dampedDerivPoly, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hdeval0, heval0, mul_zero, Real.exp_zero, mul_one]
      ring
  · intro t
    simp [v, u, dderr, derr, W, envPoly_zero, dampedDerivPoly, polyExp]
  · intro x t
    constructor
    · have hlin : HasDerivAt (fun s ↦ pInit 0 + v_des * s - (treeDepth T x : ℝ) * D_des)
          v_des t := by
        have hid : HasDerivAt (fun s : ℝ ↦ v_des * s) (v_des * 1) t :=
          (hasDerivAt_id' t).const_mul v_des
        rw [mul_one] at hid
        exact (hid.const_add (pInit 0)).sub_const ((treeDepth T x : ℝ) * D_des)
      exact hlin.add (hasDerivAt_polyExp lam (W x) t)
    · exact (hasDerivAt_polyExp lam (dampedDerivPoly lam (W x)) t).const_add v_des
  · intro i j hadj t
    have hj : j = treeParent hT i := eq_treeParent_of_adj hT hadj
    subst hj
    have hd : treeDepth T i.succ = treeDepth T (treeParent hT i) + 1 :=
      treeDepth_succ_eq_treeParent hT i
    have hW := envPoly_succ hT v_des D_des pInit vInit lam i
    have hddW : Polynomial.derivative (Polynomial.derivative (W i.succ)) =
        Polynomial.C (2 * lam) * Polynomial.derivative (W (treeParent hT i)) -
          Polynomial.C (lam ^ 2) * W (treeParent hT i) := by
      dsimp only [W]
      rw [hW]
      simp [derivative_intPoly]
    have hp_diff : p (treeParent hT i) t - p i.succ t - D_des =
        err (treeParent hT i) t - err i.succ t := by
      dsimp only [p]
      rw [hd]
      push_cast
      ring
    have hv_diff : v (treeParent hT i) t - v i.succ t =
        derr (treeParent hT i) t - derr i.succ t := by
      dsimp only [v]
      ring
    rw [hp_diff, hv_diff]
    dsimp only [u, dderr, derr, err, polyExp, dampedDerivPoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, hddW, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  · intro i j hadj
    have hd : treeDepth T i.succ = treeDepth T j + 1 := by
      rw [eq_treeParent_of_adj hT hadj]
      exact treeDepth_succ_eq_treeParent hT i
    constructor
    · rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hsub := (tendsto_polyExp_atTop hlam (dampedDerivPoly lam (W i.succ))).sub
        (tendsto_polyExp_atTop hlam (dampedDerivPoly lam (W j)))
      rw [sub_self] at hsub
      exact hsub.congr fun t ↦ by dsimp only [v, derr]; ring
    · have hsub := (tendsto_polyExp_atTop hlam (W j)).sub
        (tendsto_polyExp_atTop hlam (W i.succ))
      rw [sub_self] at hsub
      refine hsub.congr fun t ↦ ?_
      dsimp only [p, err]
      rw [hd]
      push_cast
      ring

/-- Closed-loop synthesis for any conflict-feasible passing tree `T` of scenario `S`: for every
`v_des`, `D_des`, initial state `(pInit, vInit)`, and positive feedback pole `0 < lam`, there exist
second-order linear feedback trajectories `(p, v, u)` forming a virtual platoon in which distinct
vehicles of equal depth coexist without lane-crossing conflict and asymptotically align in
position. -/
theorem IsConflictFeasibleTree.exists_secondOrderLinearFeedbackPlatoon
    {S : IntersectionScenario N} {T : Digraph (Fin (N + 1))} (hT : IsConflictFeasibleTree S T)
    (v_des D_des : ℝ) (pInit : Fin (N + 1) → ℝ) (vInit : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ p v u : Fin (N + 1) → ℝ → ℝ,
      p 0 0 = pInit 0 ∧
      (∀ i : Fin N, p i.succ 0 = pInit i.succ ∧ v i.succ 0 = vInit i) ∧
      IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des (lam ^ 2) (2 * lam) ∧
      IsVirtualPlatoon T p v D_des ∧
      ∀ i j : Fin N, i ≠ j → treeDepth T i.succ = treeDepth T j.succ →
        (coexistGraph S).Adj i j ∧
          Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ ∧
          Filter.Tendsto (fun t ↦ p i.succ t - p j.succ t) Filter.atTop (nhds 0) := by
  obtain ⟨-, hstrict, -, -⟩ := isConflictFeasibleTree_iff.mp hT
  obtain ⟨p, v, u, hp0, hinit, hdyn, hvp⟩ :=
    exists_secondOrderLinearFeedbackPlatoon_isVirtualPlatoon hstrict v_des D_des pInit vInit hlam
  exact ⟨p, v, u, hp0, hinit, hdyn, hvp,
    fun _ _ hne hd ↦ hT.tendsto_pos_sub_and_coexist_of_treeDepth_eq hvp hne hd⟩

/-- Intended-domain realization on `exampleOneScenario`: there exist a conflict-feasible passing
tree `T` of evacuation depth `3` and closed-loop second-order linear feedback trajectories
`(p, v, u)` forming a virtual platoon from arbitrary initial states for any `0 < lam`. -/
theorem exists_secondOrderLinearFeedbackPlatoon_exampleOneScenario (v_des D_des : ℝ)
    (pInit : Fin 7 → ℝ) (vInit : Fin 6 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (T : Digraph (Fin 7)) (p v u : Fin 7 → ℝ → ℝ),
      IsConflictFeasibleTree exampleOneScenario T ∧
      evacuationDepth T = 3 ∧
      p 0 0 = pInit 0 ∧
      (∀ i : Fin 6, p i.succ 0 = pInit i.succ ∧ v i.succ 0 = vInit i) ∧
      IsSecondOrderLinearFeedbackPlatoon T p v u v_des D_des (lam ^ 2) (2 * lam) ∧
      IsVirtualPlatoon T p v D_des := by
  obtain ⟨T, hT, hevac⟩ := exists_isConflictFeasibleTree_exampleOneScenario
  obtain ⟨p, v, u, hp0, hinit, hdyn, hvp, -⟩ :=
    hT.exists_secondOrderLinearFeedbackPlatoon v_des D_des pInit vInit hlam
  exact ⟨T, p, v, u, hT, hevac, hp0, hinit, hdyn, hvp⟩

/-- Positive feedback gain (`0 < lam`) is necessary: at zero feedback gains (`kp = 0`, `kv = 0`) on
the single-follower tree `(Digraph.inStar 1).reverse`, uncoupled constant-velocity trajectories
with mismatched initial velocity satisfy `IsSecondOrderLinearFeedbackPlatoon` while failing
`IsVirtualPlatoon`. -/
theorem exists_not_isVirtualPlatoon_of_zero_gain :
    ∃ p v u : Fin 2 → ℝ → ℝ,
      (Digraph.inStar 1).IsStrictRootedInTree 0 ∧
      IsSecondOrderLinearFeedbackPlatoon (Digraph.inStar 1).reverse p v u 0 1 0 0 ∧
      ¬ IsVirtualPlatoon (Digraph.inStar 1).reverse p v 1 := by
  have hstar : (Digraph.inStar 1).IsStrictRootedInTree 0 := by
    refine Digraph.isStrictRootedInTree_of_parentMap (Digraph.inStar 1) 0 (fun _ ↦ 0) Fin.val ?_ ?_
    · intro x y
      simp only [Digraph.inStar_adj, eq_comm]
    · intro x hx
      exact Fin.pos_iff_ne_zero.mpr hx
  let p : Fin 2 → ℝ → ℝ := fun x t ↦ if x = 0 then 0 else t
  let v : Fin 2 → ℝ → ℝ := fun x _ ↦ if x = 0 then 0 else 1
  let u : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  refine ⟨p, v, u, hstar, ⟨fun _ ↦ ⟨rfl, rfl⟩, fun x t ↦ ?_, fun _ _ _ _ ↦ by ring⟩, ?_⟩
  · fin_cases x
    · exact ⟨hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩
    · exact ⟨hasDerivAt_id' t, hasDerivAt_const t (1 : ℝ)⟩
  · intro hvp
    have hadj : (Digraph.inStar 1).reverse.Adj 0 (0 : Fin 1).succ := by simp
    have hlim := (hvp 0 0 hadj).1
    have hconst : (fun t : ℝ ↦ ‖v (0 : Fin 1).succ t - v 0 t‖) = fun _ ↦ (1 : ℝ) := by
      funext t
      simp [v]
    rw [hconst] at hlim
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h10

end SecondOrderFeedback

end Papers.arxiv_2103_14290
