module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, César Massri, Gabriel
   Taubin, "Minimum Spanning Tree Cycle Intersection Problem", arXiv:2102.13193 (v2),
   https://arxiv.org/abs/2102.13193, DOI: https://doi.org/10.1016/j.dam.2021.01.031. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13193.TreeCycles

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric

/-!
# Minimum Spanning Tree Cycle Intersection: Closest Points and Intersection Partition

Geodesic closest-point projections onto fundamental tree-cycles, closest-point-sets, the
internal/external/transit partition of intersecting tree-cycles, and chord-intersection criteria
from Manuel Dubinsky, César Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection
Problem* (`arXiv:2102.13193v2`, Sections 2.3, 2.4, and 3.2).

## Main declarations

* `Papers.«arxiv-2102.13193».existsUnique_cycleClosestPoint_dist`,
  `Papers.«arxiv-2102.13193».existsUnique_cycleClosestPoint`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_mem_cycleVerts`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_spec`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_eq_iff`,
  `Papers.«arxiv-2102.13193».dist_eq_add_dist_cycleClosestPoint`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_of_mem`,
  `Papers.«arxiv-2102.13193».uniquePath_eq_append_cycleClosestPoint`,
  `Papers.«arxiv-2102.13193».support_uniquePath_cycleClosestPoint_inter_cycleVerts`,
  `Papers.«arxiv-2102.13193».disjoint_edges_uniquePath_cycleClosestPoint`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_of_mem_uniquePath_support`
* `Papers.«arxiv-2102.13193».cycleClosestPointSet`,
  `Papers.«arxiv-2102.13193».mem_cycleClosestPointSet_iff`,
  `Papers.«arxiv-2102.13193».cycleClosestPointSet_def`,
  `Papers.«arxiv-2102.13193».disjoint_cycleClosestPointSet_of_ne`,
  `Papers.«arxiv-2102.13193».cycleClosestPointSet_eq_empty_of_notMem`,
  `Papers.«arxiv-2102.13193».biUnion_cycleClosestPointSet`,
  `Papers.«arxiv-2102.13193».sum_card_cycleClosestPointSet`
* `Papers.«arxiv-2102.13193».internalTreeCycles`,
  `Papers.«arxiv-2102.13193».externalTreeCycles`,
  `Papers.«arxiv-2102.13193».transitTreeCycles`,
  `Papers.«arxiv-2102.13193».disjoint_internalTreeCycles_externalTreeCycles`,
  `Papers.«arxiv-2102.13193».disjoint_internalTreeCycles_transitTreeCycles`,
  `Papers.«arxiv-2102.13193».disjoint_externalTreeCycles_transitTreeCycles`,
  `Papers.«arxiv-2102.13193».internalTreeCycles_union_external_union_transit`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_eq_card_add_card_add_card`
* `Papers.«arxiv-2102.13193».treeCycleOfAdj_eq_iff_mem_edges`,
  `Papers.«arxiv-2102.13193».cycleIntersectsIndicator_treeCycleOfAdj_of_internal`,
  `Papers.«arxiv-2102.13193».cycleIntersectsIndicator_treeCycleOfAdj_of_external`,
  `Papers.«arxiv-2102.13193».cycleIntersectsIndicator_treeCycleOfAdj_of_intraset`,
  `Papers.«arxiv-2102.13193».cycleIntersectsIndicator_treeCycleOfAdj_of_interset`,
  `Papers.«arxiv-2102.13193».cycleClosestPoint_eq_of_adj`

## Source correspondence

* Section 2.3, Lemma 1 and Definition 1 (`main.tex`, lines 366–403):
  `existsUnique_cycleClosestPoint_dist`, `existsUnique_cycleClosestPoint`,
  `cycleClosestPoint`, `cycleClosestPointSet`, `sum_card_cycleClosestPointSet`.
* Section 2.4 (`main.tex`, lines 404–428): `internalTreeCycles`, `externalTreeCycles`,
  `transitTreeCycles`, `internalTreeCycles_union_external_union_transit`,
  `cycleIntersectionNumber_eq_card_add_card_add_card`.
* Section 3.2 chord intersection criteria (`main.tex`, lines 461–511):
  `treeCycleOfAdj_eq_iff_mem_edges`, `cycleIntersectsIndicator_treeCycleOfAdj_of_internal`,
  `cycleIntersectsIndicator_treeCycleOfAdj_of_external`,
  `cycleIntersectsIndicator_treeCycleOfAdj_of_intraset`,
  `cycleIntersectsIndicator_treeCycleOfAdj_of_interset`, `cycleClosestPoint_eq_of_adj`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Closest Point and Closest-Point-Set on Trees -/

section ClosestPointAndSet
variable {V : Type*} {G T : SimpleGraph V}

/-- Unique geodesic projection `w ∈ cycleVerts c` in `T` satisfying distance additivity to
`cycleVerts c`. -/
theorem existsUnique_cycleClosestPoint_dist (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
    (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) (v : V) :
    ∃! w : V, w ∈ cycleVerts c ∧
      ∀ u ∈ cycleVerts c, T.dist v u = T.dist v w + T.dist w u := by
  obtain ⟨e, he, hce⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc
  let H : T.Subgraph := hT.pathSubgraph e.out.1 e.out.2
  have hverts : ∀ x : V, x ∈ cycleVerts c ↔ x ∈ H.verts := fun x ↦ by
    rw [hce, mem_cycleVerts_treeCycleOfEdge_iff, ← hT.mem_verts_pathSubgraph_iff]
  obtain ⟨⟨w, hwH⟩, hw_spec, hw_uniq⟩ :=
    hT.existsUnique_nearestSubtreeVertex (hT.isSubtree_pathSubgraph e.out.1 e.out.2) v
  exact ⟨w, ⟨(hverts w).mpr hwH, fun u hu ↦ hw_spec ⟨u, (hverts u).mp hu⟩⟩,
    fun w' ⟨hw'c, hw'_spec⟩ ↦ congrArg Subtype.val <| hw_uniq ⟨w', (hverts w').mp hw'c⟩ fun z ↦
      hw'_spec z.1 ((hverts z.1).mpr z.2)⟩

/-- Unique vertex `w ∈ cycleVerts c` minimizing `(hT.uniquePath v u).length` over
`u ∈ cycleVerts c`. -/
theorem existsUnique_cycleClosestPoint (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
    (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) (v : V) :
    ∃! w : V, w ∈ cycleVerts c ∧
      ∀ u ∈ cycleVerts c, (hT.uniquePath v w).length ≤ (hT.uniquePath v u).length := by
  obtain ⟨w, ⟨hwc, hw_dist⟩, _⟩ := existsUnique_cycleClosestPoint_dist hTG hT hc v
  refine ⟨w, ⟨hwc, fun u hu ↦ ?_⟩, fun w' ⟨hw'c, hw'le⟩ ↦ ?_⟩
  · rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hw_dist u hu]
    exact Nat.le_add_right _ _
  · have hle : T.dist v w' ≤ T.dist v w := by
      simpa only [hT.uniquePath_length_eq_dist] using hw'le w hwc
    have hadd := hw_dist w' hw'c; exact (hT.connected.dist_eq_zero_iff.mp (by omega)).symm

section CycleClosestPointAPI
variable (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
  (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1)

/-- The unique closest vertex in `cycleVerts c` to `v` along the spanning tree `T`. -/
noncomputable def cycleClosestPoint (v : V) : V :=
  Classical.choose (existsUnique_cycleClosestPoint hTG hT hc v).exists

/-- Definitional unfolding of `cycleClosestPoint`. -/
theorem cycleClosestPoint_def (v : V) :
    cycleClosestPoint hTG hT hc v =
      Classical.choose (existsUnique_cycleClosestPoint hTG hT hc v).exists := rfl

@[simp]
theorem cycleClosestPoint_mem_cycleVerts (v : V) :
    cycleClosestPoint hTG hT hc v ∈ cycleVerts c :=
  (Classical.choose_spec (existsUnique_cycleClosestPoint hTG hT hc v).exists).1

/-- Minimality of the `T`-path length to `cycleClosestPoint hTG hT hc v` among
`u ∈ cycleVerts c`. -/
theorem cycleClosestPoint_spec (v : V) {u : V} (hu : u ∈ cycleVerts c) :
    (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).length ≤ (hT.uniquePath v u).length :=
  (Classical.choose_spec (existsUnique_cycleClosestPoint hTG hT hc v).exists).2 u hu

/-- Uniqueness characterization of `cycleClosestPoint hTG hT hc v`. -/
theorem cycleClosestPoint_eq_iff {v w : V} :
    cycleClosestPoint hTG hT hc v = w ↔
      w ∈ cycleVerts c ∧ ∀ u ∈ cycleVerts c,
        (hT.uniquePath v w).length ≤ (hT.uniquePath v u).length :=
  ⟨by rintro rfl; exact ⟨cycleClosestPoint_mem_cycleVerts hTG hT hc v,
    fun u hu ↦ cycleClosestPoint_spec hTG hT hc v hu⟩,
   fun hw ↦ (existsUnique_cycleClosestPoint hTG hT hc v).unique
    ⟨cycleClosestPoint_mem_cycleVerts hTG hT hc v,
      fun u hu ↦ cycleClosestPoint_spec hTG hT hc v hu⟩ hw⟩

/-- Tree-distance additivity through `cycleClosestPoint hTG hT hc v` to any
`u ∈ cycleVerts c`. -/
theorem dist_eq_add_dist_cycleClosestPoint (v : V) {u : V} (hu : u ∈ cycleVerts c) :
    T.dist v u =
      T.dist v (cycleClosestPoint hTG hT hc v) + T.dist (cycleClosestPoint hTG hT hc v) u := by
  obtain ⟨w, ⟨hwc, hw_dist⟩, _⟩ := existsUnique_cycleClosestPoint_dist hTG hT hc v
  have hweq : cycleClosestPoint hTG hT hc v = w := (cycleClosestPoint_eq_iff hTG hT hc).mpr
    ⟨hwc, fun z hz ↦ by
      rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hw_dist z hz]
      exact Nat.le_add_right _ _⟩
  exact hweq ▸ hw_dist u hu

@[simp, grind =]
theorem cycleClosestPoint_of_mem {v : V} (hv : v ∈ cycleVerts c) :
    cycleClosestPoint hTG hT hc v = v :=
  (cycleClosestPoint_eq_iff hTG hT hc).mpr ⟨hv, fun _ _ ↦ by simp⟩

/-- Unique-path concatenation through `cycleClosestPoint hTG hT hc v` for any
`u ∈ cycleVerts c`. -/
theorem uniquePath_eq_append_cycleClosestPoint (v : V) {u : V} (hu : u ∈ cycleVerts c) :
    hT.uniquePath v u =
      (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).append
        (hT.uniquePath (cycleClosestPoint hTG hT hc v) u) := by
  let q := (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).append
    (hT.uniquePath (cycleClosestPoint hTG hT hc v) u)
  refine (hT.uniquePath_eq_of_isPath (q.isPath_of_length_eq_dist ?_)).symm
  rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    ← dist_eq_add_dist_cycleClosestPoint hTG hT hc v hu]

/-- The unique `T`-path from `v` to `w = cycleClosestPoint hTG hT hc v` meets `cycleVerts c` in
`{w}`. -/
theorem support_uniquePath_cycleClosestPoint_inter_cycleVerts (v : V) :
    {x : V | x ∈ (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).support} ∩
      (cycleVerts c : Set V) = {cycleClosestPoint hTG hT hc v} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred, Finset.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_supp, hxc⟩ ↦ ?_, by rintro rfl; exact
    ⟨(hT.uniquePath _ _).end_mem_support, cycleClosestPoint_mem_cycleVerts hTG hT hc v⟩⟩
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_supp
  have h2 := dist_eq_add_dist_cycleClosestPoint hTG hT hc v hxc
  have hcomm : T.dist x (cycleClosestPoint hTG hT hc v) =
    T.dist (cycleClosestPoint hTG hT hc v) x := dist_comm
  exact hT.connected.dist_eq_zero_iff.mp (by omega)

/-- No edge on the unique `T`-path from `v` to `cycleClosestPoint hTG hT hc v` lies in
`c.edges`. -/
theorem disjoint_edges_uniquePath_cycleClosestPoint (v : V) :
    Disjoint {e : Sym2 V | e ∈ (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).edges}
      (c.edges : Set (Sym2 V)) := by
  refine Set.disjoint_left.mpr fun e he_path he_cyc ↦ ?_
  rw [Finset.mem_coe] at he_cyc; have hnd : ¬ e.IsDiag := c.not_isDiag_of_mem_edges he_cyc
  induction e using Sym2.ind with | _ a b =>
    have ha_eq : a = cycleClosestPoint hTG hT hc v := Set.mem_singleton_iff.mp
      (support_uniquePath_cycleClosestPoint_inter_cycleVerts hTG hT hc v ▸
        ⟨(hT.uniquePath _ _).fst_mem_support_of_mem_edges he_path,
          mem_cycleVerts_iff.mpr ⟨_, he_cyc, Sym2.mem_mk_left a b⟩⟩)
    have hb_eq : b = cycleClosestPoint hTG hT hc v := Set.mem_singleton_iff.mp
      (support_uniquePath_cycleClosestPoint_inter_cycleVerts hTG hT hc v ▸
        ⟨(hT.uniquePath _ _).snd_mem_support_of_mem_edges he_path,
          mem_cycleVerts_iff.mpr ⟨_, he_cyc, Sym2.mem_mk_right a b⟩⟩)
    exact (by simpa using hnd : a ≠ b) (ha_eq.trans hb_eq.symm)

/-- Vertices along the `T`-path from `v` to `cycleClosestPoint hTG hT hc v` share that closest
point on `c`. -/
theorem cycleClosestPoint_of_mem_uniquePath_support {v z : V}
    (hz : z ∈ (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).support) :
    cycleClosestPoint hTG hT hc z = cycleClosestPoint hTG hT hc v := by
  rw [cycleClosestPoint_eq_iff hTG hT hc]
  refine ⟨cycleClosestPoint_mem_cycleVerts hTG hT hc v, fun u hu ↦ ?_⟩
  rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have h2 := dist_eq_add_dist_cycleClosestPoint hTG hT hc v hu
  have htri : T.dist v u ≤ T.dist v z + T.dist z u := hT.connected.dist_triangle
  omega

/-- The *closest-point-set* of `u` with respect to `c`. -/
noncomputable def cycleClosestPointSet [Fintype V] (u : V) : Finset V := by
  classical exact (Finset.univ \ cycleVerts c).filter fun v ↦ cycleClosestPoint hTG hT hc v = u

@[simp, grind =]
theorem mem_cycleClosestPointSet_iff [Fintype V] {u v : V} :
    v ∈ cycleClosestPointSet hTG hT hc u ↔
      v ∉ cycleVerts c ∧ cycleClosestPoint hTG hT hc v = u := by
  classical
  change v ∈ (Finset.univ \ cycleVerts c).filter _ ↔ _; simp

/-- Definitional unfolding of `cycleClosestPointSet`. -/
theorem cycleClosestPointSet_def [Fintype V] [DecidableEq V] (u : V) :
    cycleClosestPointSet hTG hT hc u =
      (Finset.univ \ cycleVerts c).filter fun v ↦ cycleClosestPoint hTG hT hc v = u := by
  ext v; simp [mem_cycleClosestPointSet_iff]

/-- Closest-point-sets associated to distinct vertices `u₁ ≠ u₂` are disjoint. -/
theorem disjoint_cycleClosestPointSet_of_ne [Fintype V] {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    Disjoint (cycleClosestPointSet hTG hT hc u₁) (cycleClosestPointSet hTG hT hc u₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <|
    ((mem_cycleClosestPointSet_iff hTG hT hc).mp hv₁).2.symm.trans
      ((mem_cycleClosestPointSet_iff hTG hT hc).mp hv₂).2

/-- For `u ∉ cycleVerts c`, `cycleClosestPointSet hTG hT hc u` is empty. -/
theorem cycleClosestPointSet_eq_empty_of_notMem [Fintype V] {u : V} (hu : u ∉ cycleVerts c) :
    cycleClosestPointSet hTG hT hc u = ∅ := by
  ext v; simp only [mem_cycleClosestPointSet_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun _ heq ↦ hu (heq ▸ cycleClosestPoint_mem_cycleVerts hTG hT hc v)

/-- The closest-point-sets over `u ∈ cycleVerts c` partition `Finset.univ \ cycleVerts c`. -/
theorem biUnion_cycleClosestPointSet [Fintype V] [DecidableEq V] :
    (cycleVerts c).biUnion (cycleClosestPointSet hTG hT hc) = Finset.univ \ cycleVerts c := by
  ext v; simp only [Finset.mem_biUnion, mem_cycleClosestPointSet_iff, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, hvc, _⟩ ↦ hvc,
    fun hvc ↦ ⟨_, cycleClosestPoint_mem_cycleVerts hTG hT hc v, hvc, rfl⟩⟩

/-- Exact cardinality sum of closest-point-sets:
`∑ u ∈ cycleVerts c, (cycleClosestPointSet hTG hT hc u).card = Fintype.card V - c.length`. -/
theorem sum_card_cycleClosestPointSet [Fintype V] :
    ∑ u ∈ cycleVerts c, (cycleClosestPointSet hTG hT hc u).card =
      Fintype.card V - c.length := by
  classical
  have hpw : (cycleVerts c : Set V).PairwiseDisjoint (cycleClosestPointSet hTG hT hc) :=
    fun _ _ _ _ hne ↦ disjoint_cycleClosestPointSet_of_ne hTG hT hc hne
  rw [← Finset.card_biUnion hpw, biUnion_cycleClosestPointSet hTG hT hc,
    Finset.card_sdiff_of_subset (Finset.subset_univ (cycleVerts c)), Finset.card_univ,
    card_cycleVerts_eq_length]

end CycleClosestPointAPI
end ClosestPointAndSet

/-! ### 2. Tree-Cycle Intersection Partition and Chord Characterization -/

section IntersectionPartition
variable {V : Type*} {G T : SimpleGraph V}

/-- *Internal* intersecting tree-cycles $\cap^i_{T, c}$: chord has both endpoints in
`cycleVerts c`. -/
noncomputable def internalTreeCycles (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    Finset (SimpleCycle G) := by
  classical exact (cycleIntersectingSet G T c).filter fun c' ↦
    ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∈ cycleVerts c

@[simp, grind =]
theorem mem_internalTreeCycles_iff [Fintype V] {c c' : SimpleCycle G} :
    c' ∈ internalTreeCycles G T c ↔
      c' ∈ cycleIntersectingSet G T c ∧
        ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∈ cycleVerts c := by
  classical
  change c' ∈ (cycleIntersectingSet G T c).filter _ ↔ _; simp

/-- Definitional unfolding of `internalTreeCycles`. -/
theorem internalTreeCycles_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G)
    [DecidablePred fun c' : SimpleCycle G ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∈ cycleVerts c] :
    internalTreeCycles G T c = (cycleIntersectingSet G T c).filter fun c' ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∈ cycleVerts c := by
  ext c'; simp [mem_internalTreeCycles_iff]

/-- *External* intersecting tree-cycles $\cap^e_{T, c}$: chord has one endpoint in `cycleVerts c`
and one outside. -/
noncomputable def externalTreeCycles (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    Finset (SimpleCycle G) := by
  classical exact (cycleIntersectingSet G T c).filter fun c' ↦
    ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ (∃ v ∈ e, v ∉ cycleVerts c) ∧ (∃ w ∈ e, w ∈ cycleVerts c)

@[simp, grind =]
theorem mem_externalTreeCycles_iff [Fintype V] {c c' : SimpleCycle G} :
    c' ∈ externalTreeCycles G T c ↔ c' ∈ cycleIntersectingSet G T c ∧
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧
        (∃ v ∈ e, v ∉ cycleVerts c) ∧ (∃ w ∈ e, w ∈ cycleVerts c) := by
  classical
  change c' ∈ (cycleIntersectingSet G T c).filter _ ↔ _; simp

/-- Definitional unfolding of `externalTreeCycles`. -/
theorem externalTreeCycles_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G)
    [DecidablePred fun c' : SimpleCycle G ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧
        (∃ v ∈ e, v ∉ cycleVerts c) ∧ (∃ w ∈ e, w ∈ cycleVerts c)] :
    externalTreeCycles G T c = (cycleIntersectingSet G T c).filter fun c' ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧
        (∃ v ∈ e, v ∉ cycleVerts c) ∧ (∃ w ∈ e, w ∈ cycleVerts c) := by
  ext c'; simp [mem_externalTreeCycles_iff]

/-- *Transit* intersecting tree-cycles $\cap^t_{T, c}$: chord endpoints lie outside
`cycleVerts c`. -/
noncomputable def transitTreeCycles (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    Finset (SimpleCycle G) := by
  classical exact (cycleIntersectingSet G T c).filter fun c' ↦
    ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∉ cycleVerts c

@[simp, grind =]
theorem mem_transitTreeCycles_iff [Fintype V] {c c' : SimpleCycle G} :
    c' ∈ transitTreeCycles G T c ↔
      c' ∈ cycleIntersectingSet G T c ∧
        ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∉ cycleVerts c := by
  classical
  change c' ∈ (cycleIntersectingSet G T c).filter _ ↔ _; simp

/-- Definitional unfolding of `transitTreeCycles`. -/
theorem transitTreeCycles_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G)
    [DecidablePred fun c' : SimpleCycle G ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∉ cycleVerts c] :
    transitTreeCycles G T c = (cycleIntersectingSet G T c).filter fun c' ↦
      ∃ e ∈ c'.edges, e ∉ T.edgeSet ∧ ∀ x ∈ e, x ∉ cycleVerts c := by
  ext c'; simp [mem_transitTreeCycles_iff]

private lemma unique_nonTree_edge_of_mem_cycleIntersectingSet [Fintype V] {c c' : SimpleCycle G}
    (hc' : c' ∈ cycleIntersectingSet G T c) : ∃ e₀, (c'.edges : Set (Sym2 V)) \ T.edgeSet = {e₀} :=
  Set.ncard_eq_one.mp (mem_treeCycles_iff.mp (mem_cycleIntersectingSet_iff.mp hc').1)

private lemma eq_of_mem_cycleIntersectingSet_nonTree [Fintype V] {c c' : SimpleCycle G}
    (hc' : c' ∈ cycleIntersectingSet G T c) {e₁ e₂ : Sym2 V}
    (h1c : e₁ ∈ c'.edges) (h1T : e₁ ∉ T.edgeSet) (h2c : e₂ ∈ c'.edges) (h2T : e₂ ∉ T.edgeSet) :
    e₁ = e₂ := by
  obtain ⟨e₀, he₀⟩ := unique_nonTree_edge_of_mem_cycleIntersectingSet hc'
  have hm₁ : e₁ ∈ (c'.edges : Set (Sym2 V)) \ T.edgeSet := ⟨h1c, h1T⟩
  have hm₂ : e₂ ∈ (c'.edges : Set (Sym2 V)) \ T.edgeSet := ⟨h2c, h2T⟩
  rw [he₀, Set.mem_singleton_iff] at hm₁ hm₂; exact hm₁.trans hm₂.symm

/-- Internal and external intersecting tree-cycle sets are disjoint. -/
theorem disjoint_internalTreeCycles_externalTreeCycles (G T : SimpleGraph V) [Fintype V]
    (c : SimpleCycle G) : Disjoint (internalTreeCycles G T c) (externalTreeCycles G T c) := by
  refine Finset.disjoint_left.mpr fun c' h1 h2 ↦ ?_
  obtain ⟨hc', e₁, h1c, h1T, hall⟩ := mem_internalTreeCycles_iff.mp h1
  obtain ⟨_, e₂, h2c, h2T, ⟨v, hv, hvc⟩, _⟩ := mem_externalTreeCycles_iff.mp h2
  exact hvc (hall v (eq_of_mem_cycleIntersectingSet_nonTree hc' h1c h1T h2c h2T ▸ hv))

/-- Internal and transit intersecting tree-cycle sets are disjoint. -/
theorem disjoint_internalTreeCycles_transitTreeCycles (G T : SimpleGraph V) [Fintype V]
    (c : SimpleCycle G) : Disjoint (internalTreeCycles G T c) (transitTreeCycles G T c) := by
  refine Finset.disjoint_left.mpr fun c' h1 h2 ↦ ?_
  obtain ⟨hc', e₁, h1c, h1T, hall₁⟩ := mem_internalTreeCycles_iff.mp h1
  obtain ⟨_, e₂, h2c, h2T, hall₂⟩ := mem_transitTreeCycles_iff.mp h2
  have h12 := eq_of_mem_cycleIntersectingSet_nonTree hc' h1c h1T h2c h2T
  induction e₁ using Sym2.ind with
  | _ a b => exact hall₂ a (h12 ▸ Sym2.mem_mk_left a b) (hall₁ a (Sym2.mem_mk_left a b))

/-- External and transit intersecting tree-cycle sets are disjoint. -/
theorem disjoint_externalTreeCycles_transitTreeCycles (G T : SimpleGraph V) [Fintype V]
    (c : SimpleCycle G) : Disjoint (externalTreeCycles G T c) (transitTreeCycles G T c) := by
  refine Finset.disjoint_left.mpr fun c' h1 h2 ↦ ?_
  obtain ⟨hc', e₁, h1c, h1T, _, ⟨w, hw, hwc⟩⟩ := mem_externalTreeCycles_iff.mp h1
  obtain ⟨_, e₂, h2c, h2T, hall₂⟩ := mem_transitTreeCycles_iff.mp h2
  exact hall₂ w (eq_of_mem_cycleIntersectingSet_nonTree hc' h1c h1T h2c h2T ▸ hw) hwc

/-- Internal, external, and transit tree-cycles union to `cycleIntersectingSet G T c`. -/
theorem internalTreeCycles_union_external_union_transit (G T : SimpleGraph V) [Fintype V]
    [DecidableEq V] (c : SimpleCycle G) :
    internalTreeCycles G T c ∪ externalTreeCycles G T c ∪ transitTreeCycles G T c =
      cycleIntersectingSet G T c := by
  ext c'; simp only [Finset.mem_union, mem_internalTreeCycles_iff, mem_externalTreeCycles_iff,
    mem_transitTreeCycles_iff]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hc' ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := unique_nonTree_edge_of_mem_cycleIntersectingSet hc'
  have he₀_mem : e₀ ∈ (c'.edges : Set (Sym2 V)) \ T.edgeSet := he₀ ▸ Set.mem_singleton e₀
  induction e₀ using Sym2.ind with | _ a b =>
    by_cases ha : a ∈ cycleVerts c <;> by_cases hb : b ∈ cycleVerts c
    · exact .inl (.inl ⟨hc', _, he₀_mem.1, he₀_mem.2,
        fun _ hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩)
    · exact .inl (.inr ⟨hc', _, he₀_mem.1, he₀_mem.2,
        ⟨b, Sym2.mem_mk_right a b, hb⟩, ⟨a, Sym2.mem_mk_left a b, ha⟩⟩)
    · exact .inl (.inr ⟨hc', _, he₀_mem.1, he₀_mem.2,
        ⟨a, Sym2.mem_mk_left a b, ha⟩, ⟨b, Sym2.mem_mk_right a b, hb⟩⟩)
    · exact .inr ⟨hc', _, he₀_mem.1, he₀_mem.2,
        fun _ hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩

/-- Partition formula for `cycleIntersectionNumber` into internal, external, and transit counts. -/
theorem cycleIntersectionNumber_eq_card_add_card_add_card (G T : SimpleGraph V) [Fintype V]
    (c : SimpleCycle G) :
    cycleIntersectionNumber G T c =
      (internalTreeCycles G T c).card + (externalTreeCycles G T c).card +
        (transitTreeCycles G T c).card := by
  classical
  rw [← card_cycleIntersectingSet G T c,
    ← internalTreeCycles_union_external_union_transit G T c,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_internalTreeCycles_transitTreeCycles G T c,
        disjoint_externalTreeCycles_transitTreeCycles G T c⟩),
    Finset.card_union_of_disjoint (disjoint_internalTreeCycles_externalTreeCycles G T c)]

private lemma ne_of_mem_tail_support_of_isPath {a b z : V} {p : T.Walk a b} (hp : p.IsPath)
    (hz : z ∈ p.support.tail) : z ≠ a := by
  cases p with
  | nil => simp at hz
  | cons _ _ => exact fun hEq ↦ (List.nodup_cons.mp hp.support_nodup).1 (hEq ▸ hz)

section ChordCharacterization

private lemma edges_uniquePath_subset_of_mem_cycleVerts (hTG : T ≤ G) (hT : T.IsTree)
    {c : SimpleCycle G} (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1)
    {x y : V} (hx : x ∈ cycleVerts c) (hy : y ∈ cycleVerts c) :
    ∀ f ∈ (hT.uniquePath x y).edges, f ∈ c.edges ∧ f ∈ T.edgeSet := by
  obtain ⟨e₀, he₀, rfl⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc
  rw [mem_cycleVerts_treeCycleOfEdge_iff, ← hT.mem_verts_pathSubgraph_iff] at hx hy
  have hle := hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph _ _) hx hy
  intro f hf; refine ⟨?_, (hT.uniquePath x y).edges_subset_edgeSet hf⟩
  have hf_sup : f ∈ (hT.pathSubgraph e₀.out.1 e₀.out.2).edgeSet :=
    Subgraph.edgeSet_mono hle (by rw [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph]; exact hf)
  rw [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph] at hf_sup
  exact (mem_edges_treeCycleOfEdge_iff hTG hT he₀).mpr (.inr hf_sup)

private lemma verts_uniquePath_subset_of_mem_cycleVerts (hTG : T ≤ G) (hT : T.IsTree)
    {c : SimpleCycle G} (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1)
    {x y : V} (hx : x ∈ cycleVerts c) (hy : y ∈ cycleVerts c) :
    ∀ z ∈ (hT.uniquePath x y).support, z ∈ cycleVerts c := by
  obtain ⟨e₀, he₀, rfl⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc
  rw [mem_cycleVerts_treeCycleOfEdge_iff, ← hT.mem_verts_pathSubgraph_iff] at hx hy
  have hle := hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph _ _) hx hy
  intro z hz; rw [mem_cycleVerts_treeCycleOfEdge_iff, ← hT.mem_verts_pathSubgraph_iff]
  exact hle.1 (hT.mem_verts_pathSubgraph_iff.mpr hz)

/-- A fundamental tree-cycle `treeCycleOfAdj hTG hT hc_adj` equals `c` iff its chord `s(v, w)`
belongs to `c.edges`. -/
theorem treeCycleOfAdj_eq_iff_mem_edges (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
    (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) {v w : V}
    (hc_adj : (G.coTree T).Adj v w) :
    treeCycleOfAdj hTG hT hc_adj = c ↔ s(v, w) ∈ c.edges := by
  refine ⟨fun hEq ↦ hEq ▸ (mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mpr (.inl rfl), fun hm ↦ ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc
  have he_vw : s(v, w) ∈ (G.coTree T).edgeSet := (G.coTree T).mem_edgeSet.mpr hc_adj
  rw [← treeCycleOfEdge_mk hTG hT he_vw, treeCycleOfEdge_inj]
  exact Set.mem_singleton_iff.mp
    (sdiff_edgeSet_treeCycleOfEdge hTG hT he₀ ▸ ⟨hm, mt T.mem_edgeSet.mp hc_adj.2⟩)

/-- **Internal Chord Intersection**: if `v, w ∈ cycleVerts c`, any co-tree chord with
`treeCycleOfAdj hTG hT hc_adj ≠ c` intersects `c` in `T`. -/
theorem cycleIntersectsIndicator_treeCycleOfAdj_of_internal (hTG : T ≤ G) (hT : T.IsTree)
    {c : SimpleCycle G} (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) {v w : V}
    (hc_adj : (G.coTree T).Adj v w) (hv : v ∈ cycleVerts c) (hw : w ∈ cycleVerts c)
    (hne : treeCycleOfAdj hTG hT hc_adj ≠ c) :
    cycleIntersectsIndicator G T c (treeCycleOfAdj hTG hT hc_adj) = 1 := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (hT.uniquePath v w).edges
    (by simp [Walk.not_nil_of_ne hc_adj.1.ne])
  obtain ⟨hfc, hfT⟩ := edges_uniquePath_subset_of_mem_cycleVerts hTG hT hc hv hw f hf
  exact cycleIntersectsIndicator_eq_one_iff.mpr
    ⟨⟨f, hfc, (mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mpr (.inr hf), hfT⟩, hne.symm⟩

variable (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
  (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1)

/-- **External Chord Intersection**: for `(G.coTree T).Adj v w` with `v ∉ cycleVerts c` and
`w ∈ cycleVerts c`, `treeCycleOfAdj` intersects `c` in `T` iff
`w ≠ cycleClosestPoint hTG hT hc v`. -/
theorem cycleIntersectsIndicator_treeCycleOfAdj_of_external {v w : V}
    (hc_adj : (G.coTree T).Adj v w) (hv : v ∉ cycleVerts c) (hw : w ∈ cycleVerts c) :
    cycleIntersectsIndicator G T c (treeCycleOfAdj hTG hT hc_adj) = 1 ↔
      w ≠ cycleClosestPoint hTG hT hc v := by
  have hne_c : c ≠ treeCycleOfAdj hTG hT hc_adj := fun hEq ↦ hv <| hEq ▸
    (mem_cycleVerts_treeCycleOfAdj_iff hTG hT hc_adj).mpr (hT.uniquePath v w).start_mem_support
  rw [cycleIntersectsIndicator_eq_one_iff, and_iff_left hne_c]
  refine ⟨fun ⟨f, hfc, hfc', hfT⟩ ↦ ?_, fun hne_w ↦ ?_⟩
  · have hf_ne : f ≠ s(v, w) := fun hEq ↦ hc_adj.2 (T.mem_edgeSet.mp (hEq ▸ hfT))
    have hf_app := ((mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mp hfc').resolve_left hf_ne
    rw [uniquePath_eq_append_cycleClosestPoint hTG hT hc v hw, Walk.edges_append,
      List.mem_append] at hf_app
    rcases hf_app with hleft | hright
    · exact (Set.disjoint_left.mp (disjoint_edges_uniquePath_cycleClosestPoint hTG hT hc v)
        hleft hfc).elim
    · rintro rfl; rw [hT.uniquePath_self] at hright; simp at hright
  · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil
      (hT.uniquePath (cycleClosestPoint hTG hT hc v) w).edges
      (by simp [Walk.not_nil_of_ne hne_w.symm])
    obtain ⟨hfc, hfT⟩ := edges_uniquePath_subset_of_mem_cycleVerts hTG hT hc
      (cycleClosestPoint_mem_cycleVerts hTG hT hc v) hw f hf
    refine ⟨f, hfc, (mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mpr (.inr ?_), hfT⟩
    rw [uniquePath_eq_append_cycleClosestPoint hTG hT hc v hw, Walk.edges_append]
    exact List.mem_append_right _ hf

/-- **Intraset Transit Chord Non-Intersection**: if `v` and `w` share the same closest point on
`c`, `treeCycleOfAdj hTG hT hc_adj` does not intersect `c` in `T`. -/
theorem cycleIntersectsIndicator_treeCycleOfAdj_of_intraset {v w : V}
    (hc_adj : (G.coTree T).Adj v w)
    (heq : cycleClosestPoint hTG hT hc v = cycleClosestPoint hTG hT hc w) :
    cycleIntersectsIndicator G T c (treeCycleOfAdj hTG hT hc_adj) = 0 := by
  classical
  rw [cycleIntersectsIndicator_eq_zero_iff]; rintro ⟨⟨f, hfc, hfc', hfT⟩, _⟩
  have hf_ne : f ≠ s(v, w) := fun hEq ↦ hc_adj.2 (T.mem_edgeSet.mp (hEq ▸ hfT))
  have hf_path := ((mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mp hfc').resolve_left hf_ne
  let q : T.Walk v w := (hT.uniquePath v (cycleClosestPoint hTG hT hc v)).append
    ((hT.uniquePath w (cycleClosestPoint hTG hT hc w)).copy rfl heq.symm).reverse
  rw [← hT.uniquePath_eq_of_isPath q.toPath.property] at hf_path
  rcases List.mem_append.mp (Walk.edges_append _ _ ▸ Walk.edges_toPath_subset_edges q hf_path) with
    hleft | hright
  · exact Set.disjoint_left.mp (disjoint_edges_uniquePath_cycleClosestPoint hTG hT hc v) hleft hfc
  · rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_copy] at hright
    exact Set.disjoint_left.mp (disjoint_edges_uniquePath_cycleClosestPoint hTG hT hc w) hright hfc

private lemma uniquePath_eq_of_cycleClosestPoint_ne {v w : V}
    (hne : cycleClosestPoint hTG hT hc v ≠ cycleClosestPoint hTG hT hc w) :
    hT.uniquePath v w =
      ((hT.uniquePath v (cycleClosestPoint hTG hT hc v)).append
        (hT.uniquePath (cycleClosestPoint hTG hT hc v)
          (cycleClosestPoint hTG hT hc w))).append
        (hT.uniquePath (cycleClosestPoint hTG hT hc w) w) := by
  have hp₁₂ := (uniquePath_eq_append_cycleClosestPoint hTG hT hc v
    (cycleClosestPoint_mem_cycleVerts hTG hT hc w)).symm
  let p : T.Walk v w := (hT.uniquePath v (cycleClosestPoint hTG hT hc w)).append
    (hT.uniquePath (cycleClosestPoint hTG hT hc w) w)
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath _ _).support_nodup,
      (hT.uniquePath_isPath _ _).support_nodup.tail, fun z hz₁ y hy₂ hzy ↦ ?_⟩
    subst hzy
    have hz_wu₂ : z ∈ (hT.uniquePath w (cycleClosestPoint hTG hT hc w)).support := by
      rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
      exact List.mem_of_mem_tail hy₂
    have hcz := cycleClosestPoint_of_mem_uniquePath_support hTG hT hc hz_wu₂
    have hzu₂_ne := ne_of_mem_tail_support_of_isPath (hT.uniquePath_isPath _ _) hy₂
    rw [← hp₁₂, Walk.mem_support_append_iff] at hz₁
    rcases hz₁ with hleft | hmid
    · exact hne ((cycleClosestPoint_of_mem_uniquePath_support hTG hT hc hleft).symm.trans hcz)
    · have hzc := verts_uniquePath_subset_of_mem_cycleVerts hTG hT hc
        (cycleClosestPoint_mem_cycleVerts hTG hT hc v)
        (cycleClosestPoint_mem_cycleVerts hTG hT hc w) z hmid
      exact hzu₂_ne ((cycleClosestPoint_of_mem hTG hT hc hzc).symm.trans hcz)
  rw [hp₁₂]; exact (hT.uniquePath_eq_of_isPath hp_path).symm

/-- **Interset Transit Chord Intersection**: if `v ∉ cycleVerts c` and `v, w` have distinct
closest points on `c`, `treeCycleOfAdj hTG hT hc_adj` intersects `c` in `T`. -/
theorem cycleIntersectsIndicator_treeCycleOfAdj_of_interset {v w : V}
    (hc_adj : (G.coTree T).Adj v w) (hv : v ∉ cycleVerts c)
    (hne : cycleClosestPoint hTG hT hc v ≠ cycleClosestPoint hTG hT hc w) :
    cycleIntersectsIndicator G T c (treeCycleOfAdj hTG hT hc_adj) = 1 := by
  have hne_c : c ≠ treeCycleOfAdj hTG hT hc_adj := fun hEq ↦ hv <| hEq ▸
    (mem_cycleVerts_treeCycleOfAdj_iff hTG hT hc_adj).mpr (hT.uniquePath v w).start_mem_support
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil
    (hT.uniquePath (cycleClosestPoint hTG hT hc v) (cycleClosestPoint hTG hT hc w)).edges
    (by simp [Walk.not_nil_of_ne hne])
  obtain ⟨hfc, hfT⟩ := edges_uniquePath_subset_of_mem_cycleVerts hTG hT hc
    (cycleClosestPoint_mem_cycleVerts hTG hT hc v)
    (cycleClosestPoint_mem_cycleVerts hTG hT hc w) f hf
  refine cycleIntersectsIndicator_eq_one_iff.mpr
    ⟨⟨f, hfc, (mem_edges_treeCycleOfAdj_iff hTG hT hc_adj).mpr (.inr ?_), hfT⟩, hne_c⟩
  rw [uniquePath_eq_of_cycleClosestPoint_ne hTG hT hc hne, Walk.edges_append, Walk.edges_append]
  exact List.mem_append_left _ (List.mem_append_right _ hf)

end ChordCharacterization

/-- No tree-edge of `T` can join two distinct closest-point-sets: if `v, w ∉ cycleVerts c` and
`T.Adj v w`, then `v` and `w` share the same closest point on `c`. -/
theorem cycleClosestPoint_eq_of_adj (hTG : T ≤ G) (hT : T.IsTree) {c : SimpleCycle G}
    (hc : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) {v w : V} (hv : v ∉ cycleVerts c)
    (hw : w ∉ cycleVerts c) (hadj : T.Adj v w) :
    cycleClosestPoint hTG hT hc v = cycleClosestPoint hTG hT hc w := by
  by_contra hne
  have hpath := congrArg Walk.length (uniquePath_eq_of_cycleClosestPoint_ne hTG hT hc hne)
  rw [Walk.length_append, Walk.length_append, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    dist_eq_one_iff_adj.mpr hadj] at hpath
  have h1 : 0 < T.dist v (cycleClosestPoint hTG hT hc v) := hT.connected.pos_dist_of_ne
    fun hEq ↦ hv (hEq ▸ cycleClosestPoint_mem_cycleVerts hTG hT hc v)
  have h2 : 0 < T.dist (cycleClosestPoint hTG hT hc v) (cycleClosestPoint hTG hT hc w) :=
    hT.connected.pos_dist_of_ne hne
  have h3 : 0 < T.dist (cycleClosestPoint hTG hT hc w) w := hT.connected.pos_dist_of_ne
    fun hEq ↦ hw (hEq.symm ▸ cycleClosestPoint_mem_cycleVerts hTG hT hc w)
  omega

end IntersectionPartition

end Papers.arxiv_2102_13193

end
