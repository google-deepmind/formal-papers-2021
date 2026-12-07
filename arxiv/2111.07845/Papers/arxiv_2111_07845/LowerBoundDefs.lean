module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
public import TauCeti.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Terminal, Major, and Degree-Two Vertices, Path Graphs, and the Parameter `lowerBoundL`

This module defines the Chartrand–Eroh–Johnson–Oellermann vertex classification extended from
trees to arbitrary finite simple graphs—terminal vertices, major vertices, terminal vertices of a
major vertex, terminal degree `ter(v)`, exterior and interior major vertices, exterior and
interior degree-2 vertices, path graphs `IsPathGraph`, the auxiliary counts `sigmaParam` and
`exParam`, and the lower-bound parameter `lowerBoundL`—together with graph-isomorphism invariance
and pendant degree-2 path characterizations.

## Main declarations

* `Papers.arxiv_2111_07845.IsMajorVertex`, `Papers.arxiv_2111_07845.IsTerminalOf`,
  `Papers.arxiv_2111_07845.terminalDegree`
* `Papers.arxiv_2111_07845.IsExteriorMajorVertex`,
  `Papers.arxiv_2111_07845.IsInteriorMajorVertex`
* `Papers.arxiv_2111_07845.IsExteriorDegTwoVertex`,
  `Papers.arxiv_2111_07845.IsInteriorDegTwoVertex`
* `Papers.arxiv_2111_07845.sigmaParam`, `Papers.arxiv_2111_07845.exParam`,
  `Papers.arxiv_2111_07845.IsPathGraph`, `Papers.arxiv_2111_07845.lowerBoundL`
* `Papers.arxiv_2111_07845.iso_lowerBoundL_eq`,
  `Papers.arxiv_2111_07845.lowerBoundL_eq_sum_sub_one`
* `Papers.arxiv_2111_07845.isTerminalOf_iff_exists_degTwo_path`,
  `Papers.arxiv_2111_07845.isPathGraph_iff_connected_deg_le_two_of_isAcyclic`

## Source correspondence

* Subsection "Resolving sets and zero forcing sets on trees" (`main.tex` lines 263–279 of
  `arXiv:2111.07845v2`): definitions of terminal vertex, major vertex, terminal vertex of a major
  vertex, terminal degree, exterior/interior major and degree-2 vertices, `σ(G)`, `ex(G)`, and
  `L(G)`.
* Definition `` (`main.tex` lines 368–370 of `arXiv:2111.07845v2`): recall of
  `L(G)` on general graphs (`1` on path graphs `P_n` with `n ≥ 1`, and `σ(G) - ex(G)` otherwise).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Terminal, Major, and Degree-Two Vertices, Path Graphs, and `lowerBoundL` -/

section Definitions

variable {V W : Type*}

/-- On a locally finite simple graph, `G.IsTerminalVertex u` holds if and only if
`G.degree u = 1`. -/
theorem isTerminalVertex_iff_degree_eq_one {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] : G.IsTerminalVertex u ↔ G.degree u = 1 := by
  rw [isTerminalVertex_def, degree_eq_one_iff_existsUnique_adj]

/-- Graph isomorphisms preserve terminal vertices. -/
theorem iso_isTerminalVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    H.IsTerminalVertex (e u) ↔ G.IsTerminalVertex u := by
  simp only [isTerminalVertex_def]
  refine ⟨fun ⟨w, hadj, huniq⟩ ↦ ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hadj,
      fun z hz ↦ e.injective (by simpa using huniq (e z) (e.map_adj_iff.mpr hz))⟩,
    fun ⟨w, hadj, huniq⟩ ↦ ⟨e w, e.map_adj_iff.mpr hadj, fun z hz ↦ ?_⟩⟩
  obtain ⟨z', rfl⟩ := e.surjective z
  exact congrArg e (huniq z' (e.map_adj_iff.mp hz))

section FiniteDefs

variable [Fintype V]

/-- A vertex `v` of `G` is a *major vertex* if `3 ≤ G.degree v`. -/
def IsMajorVertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  3 ≤ G.degree v

theorem isMajorVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsMajorVertex G v ↔ 3 ≤ G.degree v := by rfl

@[simp]
theorem isMajorVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsMajorVertex G v ↔ 3 ≤ G.degree v := by rfl

/-- Decidability of `IsMajorVertex G`. -/
instance instDecidablePredIsMajorVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsMajorVertex G) :=
  fun v ↦ inferInstanceAs (Decidable (3 ≤ G.degree v))

/-- A terminal vertex `u` is a *terminal vertex of a major vertex `v`* if `G.edist u v` is
strictly smaller than `G.edist u w` for every other major vertex `w ≠ v`. -/
def IsTerminalOf (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  G.IsTerminalVertex u ∧ IsMajorVertex G v ∧
    ∀ w, IsMajorVertex G w → w ≠ v → G.edist u v < G.edist u w

theorem isTerminalOf_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    IsTerminalOf G u v ↔
      G.IsTerminalVertex u ∧ IsMajorVertex G v ∧
        ∀ w, IsMajorVertex G w → w ≠ v → G.edist u v < G.edist u w := by rfl

@[simp]
theorem isTerminalOf_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    IsTerminalOf G u v ↔
      G.IsTerminalVertex u ∧ IsMajorVertex G v ∧
        ∀ w, IsMajorVertex G w → w ≠ v → G.edist u v < G.edist u w := by rfl

/-- The *terminal degree* `ter(v)` of a vertex `v` in `G`: the number of terminal vertices of
`v`. -/
noncomputable def terminalDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ({u : V | IsTerminalOf G u v}).ncard

theorem terminalDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    terminalDegree G v = ({u : V | IsTerminalOf G u v}).ncard := by rfl

/-- A major vertex `v` is an *exterior major vertex* if `0 < terminalDegree G v`. -/
def IsExteriorMajorVertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  IsMajorVertex G v ∧ 0 < terminalDegree G v

theorem isExteriorMajorVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsExteriorMajorVertex G v ↔ IsMajorVertex G v ∧ 0 < terminalDegree G v := by rfl

@[simp]
theorem isExteriorMajorVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsExteriorMajorVertex G v ↔ IsMajorVertex G v ∧ 0 < terminalDegree G v := by rfl

/-- A major vertex `v` is an *interior major vertex* if `terminalDegree G v = 0`. -/
def IsInteriorMajorVertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  IsMajorVertex G v ∧ terminalDegree G v = 0

theorem isInteriorMajorVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsInteriorMajorVertex G v ↔ IsMajorVertex G v ∧ terminalDegree G v = 0 := by rfl

@[simp]
theorem isInteriorMajorVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsInteriorMajorVertex G v ↔ IsMajorVertex G v ∧ terminalDegree G v = 0 := by rfl

/-- A degree-2 vertex `x` is an *exterior degree-2 vertex* if it lies on a path between a terminal
vertex `u` and its major vertex `v` whose internal vertices all have degree `2`. -/
def IsExteriorDegTwoVertex (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  G.degree x = 2 ∧ ∃ u v, IsTerminalOf G u v ∧
    ∃ p : G.Walk u v, p.IsPath ∧ x ∈ p.support ∧ ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2

theorem isExteriorDegTwoVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    IsExteriorDegTwoVertex G x ↔
      G.degree x = 2 ∧ ∃ u v, IsTerminalOf G u v ∧
        ∃ p : G.Walk u v, p.IsPath ∧ x ∈ p.support ∧
          ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2 := by rfl

@[simp]
theorem isExteriorDegTwoVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} :
    IsExteriorDegTwoVertex G x ↔
      G.degree x = 2 ∧ ∃ u v, IsTerminalOf G u v ∧
        ∃ p : G.Walk u v, p.IsPath ∧ x ∈ p.support ∧
          ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2 := by rfl

/-- A degree-2 vertex `x` is an *interior degree-2 vertex* if it is not an exterior degree-2
vertex. -/
def IsInteriorDegTwoVertex (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  G.degree x = 2 ∧ ¬ IsExteriorDegTwoVertex G x

theorem isInteriorDegTwoVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    IsInteriorDegTwoVertex G x ↔ G.degree x = 2 ∧ ¬ IsExteriorDegTwoVertex G x := by rfl

@[simp]
theorem isInteriorDegTwoVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} :
    IsInteriorDegTwoVertex G x ↔ G.degree x = 2 ∧ ¬ IsExteriorDegTwoVertex G x := by rfl

/-- The parameter `σ(G)`: the sum of terminal degrees over all major vertices of `G`. -/
noncomputable def sigmaParam (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ Finset.univ.filter (IsMajorVertex G), terminalDegree G v

theorem sigmaParam_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    sigmaParam G = ∑ v ∈ Finset.univ.filter (IsMajorVertex G), terminalDegree G v := by rfl

/-- The parameter `ex(G)`: the number of exterior major vertices in `G`. -/
noncomputable def exParam (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ({v : V | IsExteriorMajorVertex G v}).ncard

theorem exParam_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    exParam G = ({v : V | IsExteriorMajorVertex G v}).ncard := by rfl

end FiniteDefs

/-- A graph `G` is a *path graph* (`P_n` for some `n ≥ 1`) if it is isomorphic to `pathGraph n`
for some `1 ≤ n`. -/
def IsPathGraph (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n)

theorem isPathGraph_def (G : SimpleGraph V) :
    IsPathGraph G ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by rfl

@[simp]
theorem isPathGraph_iff {G : SimpleGraph V} :
    IsPathGraph G ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by rfl

/-- Every path graph is a tree. -/
theorem IsPathGraph.isTree {G : SimpleGraph V} (h : IsPathGraph G) : G.IsTree := by
  obtain ⟨n, hn, ⟨e⟩⟩ := h
  exact e.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))

/-- The Chartrand–Eroh–Johnson–Oellermann lower-bound parameter `L(G)`: `1` when `G` is a path
`P_n` (`n ≥ 1`), and `σ(G) - ex(G)` otherwise. -/
noncomputable def lowerBoundL [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  @ite _ (IsPathGraph G) (Classical.propDecidable _) 1 (sigmaParam G - exParam G)

theorem lowerBoundL_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerBoundL G =
      @ite _ (IsPathGraph G) (Classical.propDecidable _) 1 (sigmaParam G - exParam G) := by rfl

/-- When `G` is a path graph `P_n` (`n ≥ 1`), `lowerBoundL G = 1`. -/
theorem lowerBoundL_of_isPathGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsPathGraph G) : lowerBoundL G = 1 := by
  classical rw [lowerBoundL_def, ite_eq_left_iff]; exact fun hn ↦ (hn h).elim

/-- When `G` is not a path graph, `lowerBoundL G = sigmaParam G - exParam G`. -/
theorem lowerBoundL_of_not_isPathGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ¬ IsPathGraph G) : lowerBoundL G = sigmaParam G - exParam G := by
  classical rw [lowerBoundL_def, ite_eq_right_iff]; exact fun hp ↦ (h hp).elim

end Definitions

/-! ### 2. Isomorphism Invariance and Basic Structural Characterizations -/

section IsoInvariance

variable {V W : Type*}

/-- Graph isomorphisms preserve path graphs. -/
theorem iso_isPathGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsPathGraph H ↔ IsPathGraph G := by
  simp only [isPathGraph_iff]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.trans f⟩, fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩⟩

section FiniteIsoInvariance

variable [Fintype V] [Fintype W]

/-- Graph isomorphisms preserve major vertices. -/
theorem iso_isMajorVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    IsMajorVertex H (e v) ↔ IsMajorVertex G v := by
  simp [isMajorVertex_iff, e.degree_eq]

/-- Graph isomorphisms preserve `IsTerminalOf`. -/
theorem iso_isTerminalOf_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u v : V) :
    IsTerminalOf H (e u) (e v) ↔ IsTerminalOf G u v := by
  simp only [isTerminalOf_iff, iso_isTerminalVertex_iff e, iso_isMajorVertex_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h w hw hne ↦ ?_, fun h w' hw' hne ↦ ?_⟩
  · simpa [e.edist_eq] using h (e w) ((iso_isMajorVertex_iff e w).mpr hw) (e.injective.ne hne)
  · obtain ⟨w, rfl⟩ := e.surjective w'
    simpa [e.edist_eq] using h w ((iso_isMajorVertex_iff e w).mp hw')
      fun heq ↦ hne (congrArg e heq)

/-- Graph isomorphisms preserve `terminalDegree`. -/
theorem iso_terminalDegree_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    terminalDegree H (e v) = terminalDegree G v := by
  have himg : e '' {u : V | IsTerminalOf G u v} = {u' : W | IsTerminalOf H u' (e v)} := by
    ext u'
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (iso_isTerminalOf_iff e u v).mpr hu, fun hu' ↦
      ⟨e.symm u', (iso_isTerminalOf_iff e _ v).mp (by simpa using hu'), e.apply_symm_apply u'⟩⟩
  rw [terminalDegree_def, terminalDegree_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve exterior major vertices. -/
theorem iso_isExteriorMajorVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    IsExteriorMajorVertex H (e v) ↔ IsExteriorMajorVertex G v := by
  simp only [isExteriorMajorVertex_iff, iso_isMajorVertex_iff e, iso_terminalDegree_eq e]

/-- Graph isomorphisms preserve interior major vertices. -/
theorem iso_isInteriorMajorVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    IsInteriorMajorVertex H (e v) ↔ IsInteriorMajorVertex G v := by
  simp only [isInteriorMajorVertex_iff, iso_isMajorVertex_iff e, iso_terminalDegree_eq e]

/-- Graph isomorphisms preserve exterior degree-2 vertices. -/
theorem iso_isExteriorDegTwoVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x : V) :
    IsExteriorDegTwoVertex H (e x) ↔ IsExteriorDegTwoVertex G x := by
  refine ⟨fun ⟨hdeg, u', v', hterm', p', hp', hx', hdeg2'⟩ ↦ ?_,
    fun ⟨hdeg, u, v, hterm, p, hp, hx, hdeg2⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    refine ⟨by simpa [e.degree_eq] using hdeg, u, v, (iso_isTerminalOf_iff e u v).mp hterm', ?_⟩
    let q : G.Walk u v := (p'.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    refine ⟨q, ?_, ?_, fun y hy hyu hyv ↦ ?_⟩
    · simp only [q, Walk.isPath_copy]; exact hp'.map e.symm.injective
    · simp only [q, Walk.support_copy, Walk.support_map, List.mem_map]
      exact ⟨e x, hx', e.symm_apply_apply x⟩
    · simp only [q, Walk.support_copy, Walk.support_map, List.mem_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      simpa [e.symm.degree_eq] using hdeg2' y' hy' (fun h ↦ hyu (by simp [h]))
        (fun h ↦ hyv (by simp [h]))
  · refine ⟨by simp [e.degree_eq, hdeg], e u, e v, (iso_isTerminalOf_iff e u v).mpr hterm,
      p.map e.toHom, hp.map e.injective, Walk.support_map _ _ ▸ List.mem_map_of_mem hx,
      fun y' hy' hyu hyv ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    change H.degree (e y) = 2; rw [e.degree_eq]
    exact hdeg2 y hy (fun h ↦ hyu (congrArg e h)) (fun h ↦ hyv (congrArg e h))

/-- Graph isomorphisms preserve interior degree-2 vertices. -/
theorem iso_isInteriorDegTwoVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x : V) :
    IsInteriorDegTwoVertex H (e x) ↔ IsInteriorDegTwoVertex G x := by
  rw [isInteriorDegTwoVertex_def, isInteriorDegTwoVertex_def,
    e.degree_eq, iso_isExteriorDegTwoVertex_iff e]

/-- Graph isomorphisms preserve `sigmaParam`. -/
theorem iso_sigmaParam_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    sigmaParam G = sigmaParam H := by
  rw [sigmaParam_def, sigmaParam_def]
  refine Finset.sum_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun w hw ↦ ?_) (fun v _ ↦ (iso_terminalDegree_eq e v).symm)
  · rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, (iso_isMajorVertex_iff e v).mpr hv.2⟩
  · rw [Finset.mem_filter] at hw
    exact ⟨e.symm w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (iso_isMajorVertex_iff e _).mp (by simpa using hw.2)⟩,
      e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve `exParam`. -/
theorem iso_exParam_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    exParam G = exParam H := by
  have himg : e '' {v : V | IsExteriorMajorVertex G v} =
      {v' : W | IsExteriorMajorVertex H v'} := by
    ext v'
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (iso_isExteriorMajorVertex_iff e v).mpr hv,
      fun hv' ↦ ⟨e.symm v', (iso_isExteriorMajorVertex_iff e _).mp (by simpa using hv'),
        e.apply_symm_apply v'⟩⟩
  rw [exParam_def, exParam_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `lowerBoundL`. -/
theorem iso_lowerBoundL_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    lowerBoundL G = lowerBoundL H := by
  by_cases hP : IsPathGraph G
  · rw [lowerBoundL_of_isPathGraph hP,
      lowerBoundL_of_isPathGraph ((iso_isPathGraph_iff e).mpr hP)]
  · rw [lowerBoundL_of_not_isPathGraph hP,
      lowerBoundL_of_not_isPathGraph (mt (iso_isPathGraph_iff e).mp hP),
      iso_sigmaParam_eq e, iso_exParam_eq e]

end FiniteIsoInvariance

end IsoInvariance

section Characterizations

variable {V : Type*} [Fintype V]

/-- Every major vertex has degree at least `3`. -/
theorem IsMajorVertex.three_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (h : IsMajorVertex G v) : 3 ≤ G.degree v := h

/-- The first vertex in `IsTerminalOf G u v` is a terminal vertex of `G`. -/
theorem IsTerminalOf.isTerminalVertex {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : IsTerminalOf G u v) : G.IsTerminalVertex u := h.1

/-- The first vertex in `IsTerminalOf G u v` has degree `1` in `G`. -/
theorem IsTerminalOf.degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : IsTerminalOf G u v) : G.degree u = 1 :=
  isTerminalVertex_iff_degree_eq_one.mp h.1

/-- The second vertex in `IsTerminalOf G u v` is a major vertex of `G`. -/
theorem IsTerminalOf.isMajorVertex {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : IsTerminalOf G u v) : IsMajorVertex G v := h.2.1

/-- A terminal vertex belongs to at most one major vertex. -/
theorem IsTerminalOf.unique {G : SimpleGraph V} [DecidableRel G.Adj] {u v₁ v₂ : V}
    (h₁ : IsTerminalOf G u v₁) (h₂ : IsTerminalOf G u v₂) : v₁ = v₂ := by
  by_contra hne
  exact lt_asymm (h₁.2.2 v₂ h₂.2.1 (Ne.symm hne)) (h₂.2.2 v₁ h₁.2.1 hne)

/-- If `terminalDegree G v` is positive, then `v` is a major vertex of `G`. -/
theorem isMajorVertex_of_terminalDegree_pos {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (h : 0 < terminalDegree G v) : IsMajorVertex G v := by
  rw [terminalDegree_def, Set.ncard_pos (Set.toFinite _)] at h
  obtain ⟨u, hu⟩ := h
  exact hu.2.1

/-- Non-major vertices have terminal degree `0`. -/
theorem terminalDegree_eq_zero_of_not_isMajorVertex {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : ¬ IsMajorVertex G v) : terminalDegree G v = 0 :=
  Nat.eq_zero_of_not_pos fun hpos ↦ hv (isMajorVertex_of_terminalDegree_pos hpos)

/-- When `¬ IsPathGraph G`, `lowerBoundL G` equals the sum of `terminalDegree G v - 1` over all
exterior major vertices `v`. -/
theorem lowerBoundL_eq_sum_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnp : ¬ IsPathGraph G) :
    lowerBoundL G =
      ∑ v ∈ @Finset.filter V (IsExteriorMajorVertex G) (Classical.decPred _) Finset.univ,
        (terminalDegree G v - 1) := by
  let _ : DecidablePred (IsExteriorMajorVertex G) := Classical.decPred _
  rw [lowerBoundL_of_not_isPathGraph hnp, sigmaParam_def, exParam_def]
  have hex_card : ({v : V | IsExteriorMajorVertex G v}).ncard =
      (Finset.univ.filter (IsExteriorMajorVertex G)).card := by
    rw [show ({v : V | IsExteriorMajorVertex G v} : Set V) =
        ((Finset.univ.filter (IsExteriorMajorVertex G) : Finset V) : Set V) by ext; simp,
      Set.ncard_coe_finset]
  have hsub_filt : Finset.univ.filter (IsExteriorMajorVertex G) ⊆
      Finset.univ.filter (IsMajorVertex G) := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
  have hsum_maj : ∑ v ∈ Finset.univ.filter (IsMajorVertex G), terminalDegree G v =
      ∑ v ∈ Finset.univ.filter (IsExteriorMajorVertex G), terminalDegree G v := by
    refine (Finset.sum_subset hsub_filt fun v hv hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hv hnot
    have hnpos : ¬ 0 < terminalDegree G v := fun hp ↦ hnot ⟨Finset.mem_univ v, hv.2, hp⟩
    omega
  rw [hex_card, hsum_maj]
  have hones : (Finset.univ.filter (IsExteriorMajorVertex G)).card =
      ∑ _v ∈ Finset.univ.filter (IsExteriorMajorVertex G), 1 := by simp
  have hadd : (∑ v ∈ Finset.univ.filter (IsExteriorMajorVertex G), (terminalDegree G v - 1)) +
      (Finset.univ.filter (IsExteriorMajorVertex G)).card =
      ∑ v ∈ Finset.univ.filter (IsExteriorMajorVertex G), terminalDegree G v := by
    rw [hones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hp : 0 < terminalDegree G v := (Finset.mem_filter.mp hv).2.2
    omega
  omega

/-- Step determinism along a pendant path `p : G.Walk u v` from a degree-1 vertex `u` whose
internal vertices have degree `2`: any neighbor of `p.getVert k` (`k < p.length`) other than the
predecessor `p.getVert (k - 1)` must be `p.getVert (k + 1)`. -/
theorem step_eq_succ_of_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {k : ℕ} (hk : k < p.length) {w : V} (hadj : G.Adj (p.getVert k) w)
    (hprev : 0 < k → w ≠ p.getVert (k - 1)) : w = p.getVert (k + 1) := by
  classical
  cases k with
  | zero =>
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    exact (huniq w (by simpa using hadj)).trans
      (huniq _ (by simpa using p.adj_getVert_succ hk)).symm
  | succ k =>
    have hkne_u : p.getVert (k + 1) ≠ u := fun heq ↦ by
      have := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_zero.symm); omega
    have hkne_v : p.getVert (k + 1) ≠ v := fun heq ↦ by
      have := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_length.symm); omega
    have hd2 : G.degree (p.getVert (k + 1)) = 2 := hdeg _ (p.getVert_mem_support _) hkne_u hkne_v
    have ha1 : G.Adj (p.getVert (k + 1)) (p.getVert k) := (p.adj_getVert_succ (by omega)).symm
    have ha2 : G.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := p.adj_getVert_succ hk
    have hne12 : p.getVert k ≠ p.getVert (k + 2) := fun heq ↦ by
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne1 : w ≠ p.getVert k := by simpa using hprev (Nat.succ_pos k)
    by_contra hne2
    have hsub : ({w, p.getVert k, p.getVert (k + 2)} : Finset V) ⊆
        G.neighborFinset (p.getVert (k + 1)) := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12,
      card_neighborFinset_eq_degree, hd2] at hle
    omega

/-- Any simple path `q : G.Walk u z` starting at the degree-1 endpoint `u` of a degree-2 internal
path `p : G.Walk u v` agrees vertex-by-vertex with `p` up to `min p.length q.length`. -/
theorem getVert_eq_of_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj] {u v z : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {q : G.Walk u z} (hq : q.IsPath) {m : ℕ} (hmp : m ≤ p.length) (hmq : m ≤ q.length) :
    q.getVert m = p.getVert m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hqm : q.getVert m = p.getVert m := ih m (Nat.lt_succ_self m) (by omega) (by omega)
      refine step_eq_succ_of_degTwo_path hp hu hdeg hmp (hqm ▸ q.adj_getVert_succ hmq)
        fun hmpos heq ↦ ?_
      have hqprev := ih (m - 1) (by omega) (by omega) (by omega)
      have := hq.getVert_injOn (by simp; omega) (by simp; omega) (heq.trans hqprev.symm); omega

/-- Along a degree-2 internal path `p : G.Walk u v` from a degree-1 vertex `u`, any simple path
`q : G.Walk u z` either ends on `p.support` with `q.length ≤ p.length` and
`z = p.getVert q.length`, or passes through `v = q.getVert p.length` with `p.length < q.length`
and `z ∉ p.support`. -/
theorem path_prefix_or_passes_end_of_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v z : V} {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {q : G.Walk u z} (hq : q.IsPath) :
    (q.length ≤ p.length ∧ z = p.getVert q.length) ∨
      (p.length < q.length ∧ v ∈ q.support ∧ z ∉ p.support) := by
  rcases le_or_gt q.length p.length with hle | hgt
  · exact Or.inl ⟨hle, by simpa using getVert_eq_of_degTwo_path hp hu hdeg hq hle le_rfl⟩
  · have hqp : q.getVert p.length = v := by
      simpa using getVert_eq_of_degTwo_path hp hu hdeg hq le_rfl hgt.le
    refine Or.inr ⟨hgt, hqp ▸ q.getVert_mem_support p.length, fun hzp ↦ ?_⟩
    obtain ⟨k, hkz, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
    have hqk : q.getVert k = z :=
      (getVert_eq_of_degTwo_path hp hu hdeg hq hkle (hkle.trans hgt.le)).trans hkz
    have := hq.getVert_injOn (by simp; omega) (by simp) (hqk.trans q.getVert_length.symm); omega

private lemma dist_along_and_off_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2) :
    (∀ k ≤ p.length, G.dist u (p.getVert k) = k) ∧
      (∀ z, G.Reachable u z → z ∉ p.support → p.length < G.dist u z) := by
  refine ⟨fun k hk ↦ ?_, fun z hrz hznot ↦ ?_⟩
  · obtain ⟨q, hq, hqlen⟩ := (p.take k).reachable.exists_path_of_dist
    rcases path_prefix_or_passes_end_of_degTwo_path hp hu hdeg hq with ⟨hle, hzeq⟩ | ⟨_, _, hnot⟩
    · have := hp.getVert_injOn hk hle hzeq; omega
    · exact (hnot (p.getVert_mem_support k)).elim
  · obtain ⟨q, hq, hqlen⟩ := hrz.exists_path_of_dist
    rcases path_prefix_or_passes_end_of_degTwo_path hp hu hdeg hq with ⟨_, hzeq⟩ | ⟨hlt, _, _⟩
    · exact (hznot (hzeq ▸ p.getVert_mem_support _)).elim
    · omega

/-- Every edge along a degree-2 internal path `p : G.Walk u v` from a degree-1 vertex `u` is a
bridge of `G`. -/
theorem isBridge_of_mem_edges_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {e : Sym2 V} (he : e ∈ p.edges) : G.IsBridge e := by
  classical
  obtain ⟨i, hi_ed, rfl⟩ := List.mem_iff_getElem.mp he
  have hi : i < p.length := by simpa using hi_ed
  rw [p.getElem_edges hi_ed, isBridge_iff]
  rintro ⟨r⟩
  have hnot_take : s(p.getVert i, p.getVert (i + 1)) ∉ (p.take i).edges := by
    intro hmem; rw [Walk.mk_mem_edges_iff_exists] at hmem; obtain ⟨j, hj, hjeq⟩ := hmem
    rw [show (p.take i).length = i by simp [Nat.min_eq_left hi.le]] at hj
    rw [show (p.take i).getVert j = p.getVert j by simp [Nat.min_eq_right (by omega : j ≤ i)],
      show (p.take i).getVert (j + 1) = p.getVert (j + 1) by
        simp [Nat.min_eq_right (by omega : j + 1 ≤ i)]] at hjeq
    rcases Sym2.eq_iff.mp hjeq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      { have := hp.getVert_injOn (by simp; omega) (by simp; omega) h1; omega }
  let q_del := (((p.take i).toDeleteEdge _ hnot_take).append r).toPath
  let q : G.Walk u (p.getVert (i + 1)) := q_del.1.mapLe (deleteEdges_le _)
  have hq : q.IsPath := q_del.2.mapLe _
  rcases path_prefix_or_passes_end_of_degTwo_path hp hu hdeg hq with ⟨hle, hzeq⟩ | ⟨_, _, hnot⟩
  · have hinj := hp.getVert_injOn (by simp; omega) hle hzeq
    have hqi : q.getVert i = p.getVert i :=
      getVert_eq_of_degTwo_path hp hu hdeg hq hi.le (by omega)
    have hqi1 : q.getVert (i + 1) = p.getVert (i + 1) :=
      getVert_eq_of_degTwo_path hp hu hdeg hq (by omega) (by omega)
    have hedge_in : s(p.getVert i, p.getVert (i + 1)) ∈ q.edges :=
      (Walk.mk_mem_edges_iff_exists q).mpr ⟨i, by omega, by rw [hqi, hqi1]⟩
    rw [Walk.edges_mapLe_eq_edges] at hedge_in
    have hsub := q_del.1.edges_subset_edgeSet hedge_in
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
    exact hsub.2 rfl
  · exact hnot (p.getVert_mem_support (i + 1))

/-- Two degree-2 internal paths `p₁ : G.Walk u₁ v` and `p₂ : G.Walk u₂ v` from degree-1 vertices
`u₁, u₂ ≠ v` to the same vertex `v` that share their penultimate vertex must have `u₁ = u₂`. -/
theorem eq_terminal_of_penultimate_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v : V} {p₁ : G.Walk u₁ v} {p₂ : G.Walk u₂ v}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hu₁ : G.degree u₁ = 1) (hu₂ : G.degree u₂ = 1)
    (hne₁ : u₁ ≠ v) (hne₂ : u₂ ≠ v)
    (hdeg₁ : ∀ y ∈ p₁.support, y ≠ u₁ → y ≠ v → G.degree y = 2)
    (hpen : p₁.penultimate = p₂.penultimate) : u₁ = u₂ := by
  classical
  have hn1 : ¬ p₁.Nil := Walk.not_nil_of_ne hne₁
  have hn2 : ¬ p₂.Nil := Walk.not_nil_of_ne hne₂
  have hm1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support _
  have hm2 : p₂.penultimate ∈ p₂.support := p₂.getVert_mem_support _
  have hv_not1 := Walk.endpoint_notMem_support_takeUntil hp₁ hm1 (p₁.adj_penultimate hn1).ne.symm
  have hv_not2 := Walk.endpoint_notMem_support_takeUntil hp₂ hm2 (p₂.adj_penultimate hn2).ne.symm
  let w : G.Walk u₁ u₂ :=
    ((p₁.takeUntil p₁.penultimate hm1).copy rfl hpen).append
      (p₂.takeUntil p₂.penultimate hm2).reverse
  let q := w.toPath
  have hv_not_q : v ∉ q.1.support := fun hmem ↦ by
    have hmem_w := w.support_toPath_subset_support hmem
    simp only [w, Walk.mem_support_append_iff, Walk.support_copy, Walk.support_reverse,
      List.mem_reverse] at hmem_w
    exact hmem_w.elim hv_not1 hv_not2
  rcases path_prefix_or_passes_end_of_degTwo_path hp₁ hu₁ hdeg₁ q.2 with
    ⟨_, hzeq⟩ | ⟨_, hvin, _⟩
  · by_contra h12
    have := hdeg₁ u₂ (hzeq ▸ p₁.getVert_mem_support _) (Ne.symm h12) hne₂; omega
  · exact (hv_not_q hvin).elim

/-- For a connected finite graph `G`, `u` is a terminal vertex of `v` if and only if
`G.degree u = 1`, `3 ≤ G.degree v`, and there exists a path `p : G.Walk u v` whose internal
vertices all have degree `2`. -/
theorem isTerminalOf_iff_exists_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} :
    IsTerminalOf G u v ↔
      G.degree u = 1 ∧ 3 ≤ G.degree v ∧
        ∃ p : G.Walk u v, p.IsPath ∧ ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2 := by
  constructor
  · rintro ⟨huterm, hvmaj, hmin⟩
    have hu1 : G.degree u = 1 := isTerminalVertex_iff_degree_eq_one.mp huterm
    obtain ⟨p, hp, hplen⟩ := hconn.exists_path_of_dist u v
    refine ⟨hu1, hvmaj, p, hp, fun y hy hyu hyv ↦ ?_⟩
    classical
    obtain ⟨p₁, p₂, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hy
    have hp₁_nontriv : ¬ p₁.Nil := Walk.not_nil_of_ne hyu.symm
    have hp₂_nontriv : ¬ p₂.Nil := Walk.not_nil_of_ne hyv
    have hadj₁ : G.Adj y p₁.penultimate := (p₁.adj_penultimate hp₁_nontriv).symm
    have hadj₂ : G.Adj y p₂.snd := p₂.adj_snd hp₂_nontriv
    have hne₁₂ : p₁.penultimate ≠ p₂.snd := fun heq ↦
      (hp_eq ▸ hp).ne_of_mem_support_of_append (G.ne_of_adj hadj₁).symm
        (p₁.getVert_mem_support _) (heq ▸ p₂.getVert_mem_support 1) rfl
    have hdeg_ge2 : 2 ≤ G.degree y := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({p₁.penultimate, p₂.snd} : Finset V) ⊆ G.neighborFinset y := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hne₁₂).symm.trans_le (Finset.card_le_card hsub)
    by_contra hne2
    have hlt_edist : G.edist u v < G.edist u y := hmin y (show 3 ≤ G.degree y by omega) hyv
    rw [← (hconn u v).coe_dist_eq_edist, ← (hconn u y).coe_dist_eq_edist, Nat.cast_lt]
      at hlt_edist
    have hdist_le : G.dist u y ≤ p₁.length := dist_le p₁
    have hp₂_pos : 0 < p₂.length := Walk.not_nil_iff_lt_length.mp hp₂_nontriv
    have hlen_sum : p.length = p₁.length + p₂.length := by rw [hp_eq, Walk.length_append]
    omega
  · rintro ⟨hu1, hv3, p, hp, hdeg⟩
    refine ⟨isTerminalVertex_iff_degree_eq_one.mpr hu1, hv3, fun w hwmaj hwv ↦ ?_⟩
    rw [← (hconn u v).coe_dist_eq_edist, ← (hconn u w).coe_dist_eq_edist, Nat.cast_lt]
    obtain ⟨hdist_on, hdist_off⟩ := dist_along_and_off_degTwo_path hp hu1 hdeg
    have hdist_uv : G.dist u v = p.length := by simpa using hdist_on p.length le_rfl
    have hw_not_supp : w ∉ p.support := fun hwsupp ↦ by
      have hwu : w ≠ u := by rintro rfl; have : 3 ≤ G.degree w := hwmaj; omega
      have := hdeg w hwsupp hwu hwv; have : 3 ≤ G.degree w := hwmaj; omega
    rw [hdist_uv]
    exact hdist_off w (hconn u w) hw_not_supp

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rcases n with _ | n
  · exact Fin.elim0 v
  · rw [← card_neighborFinset_eq_degree]
    let a : Fin (n + 1) := ⟨v.1 - 1, by omega⟩
    let b : Fin (n + 1) := ⟨min (v.1 + 1) n, by omega⟩
    have hsub : (pathGraph (n + 1)).neighborFinset v ⊆ {a, b} := fun w hw ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with h1 | h2
      · exact Or.inr (Fin.ext (by change w.1 = min (v.1 + 1) n; have := w.isLt; omega))
      · exact Or.inl (Fin.ext (by change w.1 = v.1 - 1; omega))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A finite acyclic graph is a path graph (`IsPathGraph`) if and only if it is connected and has
no major vertex (`∀ v, G.degree v ≤ 2`). -/
theorem isPathGraph_iff_connected_deg_le_two_of_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) :
    IsPathGraph G ↔ G.Connected ∧ ∀ v : V, G.degree v ≤ 2 := by
  constructor
  · rintro ⟨n, hn, ⟨e⟩⟩
    exact ⟨e.connected_iff.mpr (connected_pathGraph.mpr (by omega)),
      fun v ↦ (e.degree_eq v).symm ▸ degree_pathGraph_le_two n (e v)⟩
  · rintro ⟨hconn, hdeg⟩
    exact ⟨Fintype.card V, Fintype.card_pos_iff.mpr hconn.nonempty,
      (⟨hconn, hacyc⟩ : G.IsTree).nonempty_iso_pathGraph_of_degree_le_two hdeg⟩

end Characterizations

end Papers.arxiv_2111_07845
