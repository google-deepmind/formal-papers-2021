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

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Minimum Spanning Tree Cycle Intersection: Fundamental Tree-Cycles and MSTCI Problem

Core definitions, fundamental tree-cycle API, cycle and tree intersection numbers, and star
spanning-tree characterizations from Manuel Dubinsky, César Massri, and Gabriel Taubin,
*Minimum Spanning Tree Cycle Intersection Problem* (`arXiv:2102.13193v2`, Section 2.2).

## Main declarations

* `Papers.«arxiv-2102.13193».cycleVerts`, `Papers.«arxiv-2102.13193».card_cycleVerts_eq_length`
* `Papers.«arxiv-2102.13193».treeCycleOfAdj`, `Papers.«arxiv-2102.13193».treeCycleOfEdge`,
  `Papers.«arxiv-2102.13193».treeCycles`, `Papers.«arxiv-2102.13193».treeCycleEquivCoTreeEdge`,
  `Papers.«arxiv-2102.13193».card_treeCycles`,
  `Papers.«arxiv-2102.13193».card_treeCycles_add_card_verts`
* `Papers.«arxiv-2102.13193».cycleIntersectsIndicator`,
  `Papers.«arxiv-2102.13193».cycleIntersectingSet`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber`,
  `Papers.«arxiv-2102.13193».two_mul_treeIntersectionNumber`,
  `Papers.«arxiv-2102.13193».two_mul_treeIntersectionNumber_eq_card_chord_pairs`
* `Papers.«arxiv-2102.13193».IsMSTCISolution`,
  `Papers.«arxiv-2102.13193».exists_isMSTCISolution_of_connected`
* `Papers.«arxiv-2102.13193».isTree_of_isStar`,
  `Papers.«arxiv-2102.13193».isStar_iff_exists_forall_adj`,
  `Papers.«arxiv-2102.13193».isStar_iff_exists_degree_eq`

## Source correspondence

* Section 2.2 (`main.tex`, lines 292–365): `cycleVerts`, `treeCycleOfAdj`, `treeCycleOfEdge`,
  `treeCycles`, `treeCycleEquivCoTreeEdge`, `cycleIntersectsIndicator`, `cycleIntersectingSet`,
  `cycleIntersectionNumber`, `treeIntersectionNumber`, `IsMSTCISolution`,
  `exists_isMSTCISolution_of_connected`, `isTree_of_isStar`, `isStar_iff_exists_forall_adj`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Vertices of Unoriented Simple Cycles -/

section CycleVerts
variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of vertices incident to an unoriented simple cycle `c`. -/
noncomputable def cycleVerts (c : SimpleCycle G) : Finset V := by
  classical exact c.edges.biUnion fun e ↦ e.toMultiset.toFinset

@[grind =]
theorem mem_cycleVerts_iff {c : SimpleCycle G} {v : V} :
    v ∈ cycleVerts c ↔ ∃ e ∈ c.edges, v ∈ e := by
  classical
  change v ∈ c.edges.biUnion (fun e ↦ e.toMultiset.toFinset) ↔ _; simp

/-- Definitional unfolding of `cycleVerts`. -/
theorem cycleVerts_def [DecidableEq V] (c : SimpleCycle G) :
    cycleVerts c = c.edges.biUnion fun e ↦ e.toMultiset.toFinset := by
  ext v; simp [mem_cycleVerts_iff]

private lemma exists_mem_edges_of_mem_support :
    ∀ {a b : V} {p : G.Walk a b}, ¬ p.Nil → ∀ {v : V}, v ∈ p.support → ∃ e ∈ p.edges, v ∈ e
  | _, _, .nil, hp, _, _ => (hp .nil).elim
  | _, _, .cons _ .nil, _, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left _ _⟩
    · obtain rfl : v = _ := List.mem_singleton.mp hv'
      exact ⟨_, List.mem_cons_self, Sym2.mem_mk_right _ _⟩
  | _, _, .cons _ (.cons _ _), _, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left _ _⟩
    · obtain ⟨e, he, hve⟩ := exists_mem_edges_of_mem_support (by rintro ⟨⟩) hv'
      exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

@[simp, grind =]
theorem mem_cycleVerts_ofWalk_iff {u : V} (w : G.Walk u u) (hw : w.IsCycle) {v : V} :
    v ∈ cycleVerts (SimpleCycle.ofWalk w hw) ↔ v ∈ w.support := by
  rw [mem_cycleVerts_iff]
  refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, exists_mem_edges_of_mem_support hw.not_nil⟩
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [w.fst_mem_support_of_mem_edges he, w.snd_mem_support_of_mem_edges he]

/-- The number of vertices of an unoriented simple cycle equals its edge length. -/
@[simp, grind =]
theorem card_cycleVerts_eq_length (c : SimpleCycle G) : (cycleVerts c).card = c.length := by
  classical
  have hsum_v :
      (∑ v ∈ cycleVerts c, ∑ e ∈ c.edges, if v ∈ e then 1 else 0) = 2 * (cycleVerts c).card := by
    have h2 : ∀ v ∈ cycleVerts c, (∑ e ∈ c.edges, if v ∈ e then 1 else 0) = 2 := fun v hv ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      exact c.card_edges_incident_of_mem (mem_cycleVerts_iff.mp hv)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_e : (∑ e ∈ c.edges, ∑ v ∈ cycleVerts c, if v ∈ e then 1 else 0) = 2 * c.length := by
    have h2 : ∀ e ∈ c.edges, (∑ v ∈ cycleVerts c, if v ∈ e then 1 else 0) = 2 := fun e he ↦ by
      have hnd : ¬ e.IsDiag := c.not_isDiag_of_mem_edges he
      induction e using Sym2.ind with | _ a b =>
        have hflt : (cycleVerts c).filter (fun v ↦ v ∈ s(a, b)) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, mem_cycleVerts_iff, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, by rintro (rfl | rfl); exacts [
            ⟨⟨_, he, Sym2.mem_mk_left _ _⟩, .inl rfl⟩,
            ⟨⟨_, he, Sym2.mem_mk_right _ _⟩, .inr rfl⟩]⟩
        rw [Finset.sum_boole, Nat.cast_id, hflt, Finset.card_pair (by simpa using hnd)]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm, SimpleCycle.length_def]
  rw [Finset.sum_comm, hsum_e] at hsum_v; omega

/-- Every unoriented simple cycle has a nonempty vertex set. -/
theorem cycleVerts_nonempty (c : SimpleCycle G) : (cycleVerts c).Nonempty :=
  Finset.card_pos.mp (by have := c.three_le_length; rw [card_cycleVerts_eq_length]; omega)

end CycleVerts

/-! ### 2. Fundamental Tree-Cycles and Cycle-Intersection Functions -/

section TreeCyclesAndIntersections
variable {V : Type*} {G T : SimpleGraph V}

private lemma mem_coTree_edgeSet_iff {e : Sym2 V} :
    e ∈ (G.coTree T).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ T.edgeSet := by
  rw [edgeSet_coTree, Set.mem_sdiff]

private lemma exists_cons_of_mem_edges_isCycle {x u v : V} {w : G.Walk x x} (hw : w.IsCycle)
    (hmem : s(u, v) ∈ w.edges) :
    ∃ (huv : G.Adj v u) (q : G.Walk u v) (hq : (Walk.cons huv q).IsCycle),
      SimpleCycle.ofWalk (Walk.cons huv q) hq = SimpleCycle.ofWalk w hw := by
  classical
  have hv_supp : v ∈ w.support := w.snd_mem_support_of_mem_edges hmem
  suffices h : ∃ (w₂ : G.Walk v v) (hw₂ : w₂.IsCycle),
      SimpleCycle.ofWalk w₂ hw₂ = SimpleCycle.ofWalk w hw ∧ w₂.snd = u by
    obtain ⟨w₂, hw₂, heq, hsnd⟩ := h
    cases w₂ with
    | nil => exact (hw₂.ne_nil rfl).elim
    | cons hvz q => rw [Walk.snd_cons] at hsnd; subst hsnd; exact ⟨hvz, q, hw₂, heq⟩
  obtain ⟨w₁, hw₁, heq₁, hmem₁⟩ : ∃ (w₁ : G.Walk v v) (hw₁ : w₁.IsCycle),
      SimpleCycle.ofWalk w₁ hw₁ = SimpleCycle.ofWalk w hw ∧ s(v, u) ∈ w₁.edges :=
    ⟨w.rotate v hv_supp, hw.rotate hv_supp, SimpleCycle.ofWalk_rotate w hw hv_supp,
      (w.rotate_edges v hv_supp).mem_iff.mpr (Sym2.eq_swap ▸ hmem)⟩
  cases w₁ with
  | nil => exact (hw₁.ne_nil rfl).elim
  | cons hvz q₁ =>
    rcases (Walk.cons_isCycle_iff q₁ hvz).mp hw₁ with ⟨hq₁_path, _⟩
    rcases List.mem_cons.mp hmem₁ with hhead | htail
    · rcases Sym2.eq_iff.mp hhead with ⟨-, rfl⟩ | ⟨hvv, -⟩
      exacts [⟨Walk.cons hvz q₁, hw₁, heq₁, Walk.snd_cons q₁ hvz⟩, (hvz.ne hvv).elim]
    · have hrev_mem : s(v, u) ∈ q₁.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
      have hu_snd : u = q₁.reverse.snd := hq₁_path.reverse.eq_snd_of_mem_edges hrev_mem
      refine ⟨(Walk.cons hvz q₁).reverse, hw₁.reverse,
        (SimpleCycle.ofWalk_reverse _ hw₁).trans heq₁, ?_⟩
      rw [Walk.reverse_cons]; cases hqr : q₁.reverse with
      | nil => rw [hqr] at hrev_mem; simp at hrev_mem
      | cons _ _ =>
        rw [hqr, Walk.snd_cons] at hu_snd; rw [Walk.cons_append, Walk.snd_cons]; exact hu_snd.symm

section FundamentalTreeCycleAPI
variable (hTG : T ≤ G) (hT : T.IsTree)

/-- The unoriented fundamental tree-cycle induced by `(G.coTree T).Adj u v` relative to `T ≤ G`. -/
noncomputable def treeCycleOfAdj {u v : V} (hc : (G.coTree T).Adj u v) : SimpleCycle G :=
  SimpleCycle.ofWalk (fundamentalCycle hTG hT hc) (fundamentalCycle_isCycle hTG hT hc)

/-- Definitional unfolding of `treeCycleOfAdj`. -/
theorem treeCycleOfAdj_def {u v : V} (hc : (G.coTree T).Adj u v) :
    treeCycleOfAdj hTG hT hc =
      SimpleCycle.ofWalk (fundamentalCycle hTG hT hc) (fundamentalCycle_isCycle hTG hT hc) := rfl

@[simp, grind =]
theorem mem_edges_treeCycleOfAdj_iff {u v : V} (hc : (G.coTree T).Adj u v) {f : Sym2 V} :
    f ∈ (treeCycleOfAdj hTG hT hc).edges ↔ f = s(u, v) ∨ f ∈ (hT.uniquePath u v).edges := by
  rw [treeCycleOfAdj_def, SimpleCycle.mem_edges_ofWalk_iff, mem_fundamentalCycle_edges_iff]

/-- Reversing the endpoint order of a co-tree chord yields the same unoriented tree-cycle. -/
theorem treeCycleOfAdj_symm {u v : V} (hc : (G.coTree T).Adj u v) :
    treeCycleOfAdj hTG hT hc.symm = treeCycleOfAdj hTG hT hc := by
  ext f; rw [mem_edges_treeCycleOfAdj_iff, mem_edges_treeCycleOfAdj_iff, Sym2.eq_swap,
    ← hT.uniquePath_reverse u v, Walk.edges_reverse, List.mem_reverse]

@[simp, grind =]
theorem mem_cycleVerts_treeCycleOfAdj_iff {u v : V} (hc : (G.coTree T).Adj u v) {w : V} :
    w ∈ cycleVerts (treeCycleOfAdj hTG hT hc) ↔ w ∈ (hT.uniquePath u v).support := by
  rw [treeCycleOfAdj_def, mem_cycleVerts_ofWalk_iff, fundamentalCycle_def,
    Walk.support_cons, List.mem_cons]
  have hmap : ((hT.uniquePath u v).mapLe hTG).support = (hT.uniquePath u v).support := by
    simp [Walk.mapLe]
  rw [hmap]
  exact ⟨fun h ↦ h.elim (fun hEq ↦ hEq ▸ (hT.uniquePath u v).end_mem_support) id, .inr⟩

@[simp, grind =]
theorem length_treeCycleOfAdj {u v : V} (hc : (G.coTree T).Adj u v) :
    (treeCycleOfAdj hTG hT hc).length = (hT.uniquePath u v).length + 1 := by
  rw [treeCycleOfAdj_def, SimpleCycle.length_ofWalk, fundamentalCycle_def, Walk.length_cons,
    Walk.length_mapLe]

/-- The unoriented fundamental tree-cycle induced by an undirected co-tree edge `e`. -/
noncomputable def treeCycleOfEdge {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) : SimpleCycle G :=
  treeCycleOfAdj hTG hT ((G.coTree T).mem_edgeSet.mp (e.mk_fst_out_snd_out.symm ▸ he))

/-- Definitional unfolding of `treeCycleOfEdge`. -/
theorem treeCycleOfEdge_def {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    treeCycleOfEdge hTG hT he =
      treeCycleOfAdj hTG hT ((G.coTree T).mem_edgeSet.mp (e.mk_fst_out_snd_out.symm ▸ he)) := rfl

@[simp, grind =]
theorem mem_edges_treeCycleOfEdge_iff {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    {f : Sym2 V} :
    f ∈ (treeCycleOfEdge hTG hT he).edges ↔
      f = e ∨ f ∈ (hT.uniquePath e.out.1 e.out.2).edges := by
  rw [treeCycleOfEdge_def, mem_edges_treeCycleOfAdj_iff, Sym2.mk_fst_out_snd_out]

@[simp, grind =]
theorem mem_cycleVerts_treeCycleOfEdge_iff {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    {w : V} :
    w ∈ cycleVerts (treeCycleOfEdge hTG hT he) ↔ w ∈ (hT.uniquePath e.out.1 e.out.2).support := by
  rw [treeCycleOfEdge_def, mem_cycleVerts_treeCycleOfAdj_iff]

/-- Evaluating `treeCycleOfEdge` on `s(u, v)` agrees with `treeCycleOfAdj`. -/
theorem treeCycleOfEdge_mk {u v : V} (he : s(u, v) ∈ (G.coTree T).edgeSet) :
    treeCycleOfEdge hTG hT he = treeCycleOfAdj hTG hT ((G.coTree T).mem_edgeSet.mp he) := by
  ext f; rw [mem_edges_treeCycleOfEdge_iff, mem_edges_treeCycleOfAdj_iff]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, ← hT.uniquePath_reverse u v, Walk.edges_reverse, List.mem_reverse]

@[simp]
theorem sdiff_edgeSet_treeCycleOfEdge {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    ((treeCycleOfEdge hTG hT he).edges : Set (Sym2 V)) \ T.edgeSet = {e} := by
  ext f; simp only [Set.mem_sdiff, Finset.mem_coe, mem_edges_treeCycleOfEdge_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | hf, hfT⟩; · rfl
            exact (hfT ((hT.uniquePath _ _).edges_subset_edgeSet hf)).elim,
    by rintro rfl; exact ⟨.inl rfl, (mem_coTree_edgeSet_iff.mp he).2⟩⟩

/-- Filtering the edges of `treeCycleOfEdge hTG hT he` outside `T.edgeSet` yields `{e}`. -/
theorem filter_notMem_edgeSet_treeCycleOfEdge {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    [DecidablePred fun f : Sym2 V ↦ f ∉ T.edgeSet] :
    ((treeCycleOfEdge hTG hT he).edges.filter fun f ↦ f ∉ T.edgeSet) = {e} := by
  ext f; simp only [Finset.mem_filter, Finset.mem_singleton, ← Set.mem_singleton_iff,
    ← sdiff_edgeSet_treeCycleOfEdge hTG hT he, Set.mem_sdiff, Finset.mem_coe]

@[simp]
theorem treeCycleOfEdge_inj {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) :
    treeCycleOfEdge hTG hT he₁ = treeCycleOfEdge hTG hT he₂ ↔ e₁ = e₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hs := congrArg (fun c : SimpleCycle G ↦ ((c.edges : Set (Sym2 V)) \ T.edgeSet)) h
  rwa [sdiff_edgeSet_treeCycleOfEdge, sdiff_edgeSet_treeCycleOfEdge,
    Set.singleton_eq_singleton_iff] at hs

/-- The map sending each co-tree edge to its fundamental tree-cycle is injective. -/
theorem treeCycleOfEdge_injective :
    Function.Injective (fun e : (G.coTree T).edgeSet ↦ treeCycleOfEdge hTG hT e.2) :=
  fun e₁ e₂ h ↦ Subtype.ext ((treeCycleOfEdge_inj hTG hT e₁.2 e₂.2).mp h)

/-- A simple cycle of `G` has one non-`T` edge iff it is a fundamental tree-cycle of `T ≤ G`. -/
theorem ncard_sdiff_edgeSet_eq_one_iff {c : SimpleCycle G} :
    ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1 ↔
      ∃ (e : Sym2 V) (he : e ∈ (G.coTree T).edgeSet), c = treeCycleOfEdge hTG hT he := by
  refine ⟨fun hc ↦ ?_, fun ⟨e, he, hEq⟩ ↦ by rw [hEq, sdiff_edgeSet_treeCycleOfEdge]; simp⟩
  obtain ⟨e, he_set⟩ := Set.ncard_eq_one.mp hc
  have he_mem : e ∈ (c.edges : Set (Sym2 V)) \ T.edgeSet := he_set ▸ Set.mem_singleton e
  have he_co : e ∈ (G.coTree T).edgeSet :=
    mem_coTree_edgeSet_iff.mpr ⟨c.edges_subset_edgeSet he_mem.1, he_mem.2⟩
  refine ⟨e, he_co, ?_⟩; obtain ⟨x, w, hw, rfl⟩ := c.exists_ofWalk_eq
  have hout : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
  obtain ⟨hvu, q, hq_cyc, hcw⟩ := exists_cons_of_mem_edges_isCycle hw (hout.symm ▸ he_mem.1)
  rcases (Walk.cons_isCycle_iff q hvu).mp hq_cyc with ⟨hq_path, hnot_mem⟩
  have hq_in_T : ∀ f ∈ q.edges, f ∈ T.edgeSet := fun f hf ↦ by
    by_contra hfT
    have hfc : f ∈ (SimpleCycle.ofWalk w hw).edges := by
      rw [← hcw, SimpleCycle.mem_edges_ofWalk_iff]; exact List.mem_cons_of_mem _ hf
    have hfe : f = e := Set.mem_singleton_iff.mp (he_set ▸ ⟨hfc, hfT⟩)
    exact hnot_mem (Sym2.eq_swap ▸ hout.symm ▸ hfe ▸ hf)
  rw [← hcw, treeCycleOfEdge_def]; ext f
  rw [SimpleCycle.mem_edges_ofWalk_iff, mem_edges_treeCycleOfAdj_iff]
  simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_swap (a := e.out.2) (b := e.out.1),
    ← Walk.edges_transfer q hq_in_T, hT.uniquePath_eq_of_isPath (hq_path.transfer hq_in_T)]

end FundamentalTreeCycleAPI

/-- The finite set $C_T$ of simple cycles of `G` having exactly one edge outside `T`. -/
noncomputable def treeCycles (G T : SimpleGraph V) [Fintype V] : Finset (SimpleCycle G) := by
  classical exact G.allSimpleCycles.filter fun c ↦ (c.edges.filter fun e ↦ e ∉ T.edgeSet).card = 1

@[simp, grind =]
theorem mem_treeCycles_iff [Fintype V] {c : SimpleCycle G} :
    c ∈ treeCycles G T ↔ ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1 := by
  classical
  change c ∈ G.allSimpleCycles.filter _ ↔ _
  simp only [Finset.mem_filter, mem_allSimpleCycles, true_and]
  have hcoe : ((c.edges.filter fun e ↦ e ∉ T.edgeSet : Finset (Sym2 V)) : Set (Sym2 V)) =
      (c.edges : Set (Sym2 V)) \ T.edgeSet := by ext e; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Definitional unfolding of `treeCycles`. -/
theorem treeCycles_def (G T : SimpleGraph V) [Fintype V]
    [DecidablePred fun e : Sym2 V ↦ e ∉ T.edgeSet] :
    treeCycles G T =
      G.allSimpleCycles.filter fun c ↦ (c.edges.filter fun e ↦ e ∉ T.edgeSet).card = 1 := by
  ext c; simp only [mem_treeCycles_iff, Finset.mem_filter, mem_allSimpleCycles, true_and]
  have hcoe : ((c.edges.filter fun e ↦ e ∉ T.edgeSet : Finset (Sym2 V)) : Set (Sym2 V)) =
      (c.edges : Set (Sym2 V)) \ T.edgeSet := by ext e; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Every cycle in `treeCycles G T` has `ncard` of non-`T` edges equal to `1`. -/
theorem ncard_sdiff_edgeSet_eq_one_of_mem_treeCycles [Fintype V] {c : SimpleCycle G}
    (hc : c ∈ treeCycles G T) : ((c.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1 :=
  mem_treeCycles_iff.mp hc

theorem mem_treeCycles_iff_exists_treeCycleOfEdge [Fintype V] (hTG : T ≤ G) (hT : T.IsTree)
    {c : SimpleCycle G} :
    c ∈ treeCycles G T ↔
      ∃ (e : Sym2 V) (he : e ∈ (G.coTree T).edgeSet), c = treeCycleOfEdge hTG hT he :=
  mem_treeCycles_iff.trans (ncard_sdiff_edgeSet_eq_one_iff hTG hT)

/-- Every fundamental cycle `treeCycleOfEdge hTG hT he` belongs to `treeCycles G T`. -/
theorem treeCycleOfEdge_mem_treeCycles [Fintype V] (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ (G.coTree T).edgeSet) : treeCycleOfEdge hTG hT he ∈ treeCycles G T :=
  (mem_treeCycles_iff_exists_treeCycleOfEdge hTG hT).mpr ⟨e, he, rfl⟩

/-- Every fundamental cycle `treeCycleOfAdj hTG hT hc` belongs to `treeCycles G T`. -/
theorem treeCycleOfAdj_mem_treeCycles [Fintype V] (hTG : T ≤ G) (hT : T.IsTree) {u v : V}
    (hc : (G.coTree T).Adj u v) : treeCycleOfAdj hTG hT hc ∈ treeCycles G T := by
  have he : s(u, v) ∈ (G.coTree T).edgeSet := (G.coTree T).mem_edgeSet.mpr hc
  exact treeCycleOfEdge_mk hTG hT he ▸ treeCycleOfEdge_mem_treeCycles hTG hT he

/-- Canonical bijection between co-tree chords and fundamental tree-cycles of `T ≤ G`. -/
noncomputable def treeCycleEquivCoTreeEdge [Fintype V] (hTG : T ≤ G) (hT : T.IsTree) :
    (G.coTree T).edgeSet ≃ treeCycles G T :=
  Equiv.ofBijective
    (fun e ↦ ⟨treeCycleOfEdge hTG hT e.2, treeCycleOfEdge_mem_treeCycles hTG hT e.2⟩)
    ⟨fun _ _ h ↦ treeCycleOfEdge_injective hTG hT (Subtype.ext_iff.mp h), fun ⟨c, hc⟩ ↦ by
      obtain ⟨e, he, rfl⟩ := (mem_treeCycles_iff_exists_treeCycleOfEdge hTG hT).mp hc
      exact ⟨⟨e, he⟩, rfl⟩⟩

@[simp, grind =]
theorem coe_treeCycleEquivCoTreeEdge_apply [Fintype V] (hTG : T ≤ G)
    (hT : T.IsTree) (e : (G.coTree T).edgeSet) :
    (treeCycleEquivCoTreeEdge hTG hT e : SimpleCycle G) = treeCycleOfEdge hTG hT e.2 := rfl

/-- The number of fundamental tree-cycles equals the number of co-tree edges. -/
theorem card_treeCycles [Fintype V] (hTG : T ≤ G) (hT : T.IsTree) :
    (treeCycles G T).card = Nat.card (G.coTree T).edgeSet := by
  classical
  have hcard : Nat.card (treeCycles G T) = (treeCycles G T).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard.symm.trans (Nat.card_congr (treeCycleEquivCoTreeEdge hTG hT).symm)

/-- Cyclomatic cardinality identity: `|C_T| + |V| = |E(G)| + 1`. -/
theorem card_treeCycles_add_card_verts [Fintype V] (hTG : T ≤ G) (hT : T.IsTree) :
    (treeCycles G T).card + Fintype.card V = Nat.card G.edgeSet + 1 := by
  classical
  rw [card_treeCycles hTG hT, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← coe_edgeFinset,
    ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact card_edgeFinset_coTree_add_card_verts hTG hT

/-- Pairwise tree-cycle intersection indicator $\cap_T(c_1, c_2) \in \{0, 1\}$. -/
noncomputable def cycleIntersectsIndicator (G T : SimpleGraph V) (c₁ c₂ : SimpleCycle G) : ℕ := by
  classical exact if (∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ∧ c₁ ≠ c₂ then 1 else 0

/-- Definitional unfolding of `cycleIntersectsIndicator`. -/
theorem cycleIntersectsIndicator_def (G T : SimpleGraph V) (c₁ c₂ : SimpleCycle G)
    [Decidable ((∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ∧ c₁ ≠ c₂)] :
    cycleIntersectsIndicator G T c₁ c₂ =
      if (∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ∧ c₁ ≠ c₂ then 1 else 0 := by
  dsimp only [cycleIntersectsIndicator]; convert rfl

@[grind =]
theorem cycleIntersectsIndicator_eq_one_iff {c₁ c₂ : SimpleCycle G} :
    cycleIntersectsIndicator G T c₁ c₂ = 1 ↔
      (∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ∧ c₁ ≠ c₂ := by
  classical
  rw [cycleIntersectsIndicator_def]; split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false (by decide) h]

@[grind =]
theorem cycleIntersectsIndicator_eq_zero_iff {c₁ c₂ : SimpleCycle G} :
    cycleIntersectsIndicator G T c₁ c₂ = 0 ↔
      ¬ ((∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ∧ c₁ ≠ c₂) := by
  classical
  rw [cycleIntersectsIndicator_def]; split_ifs with h
  exacts [iff_of_false (by decide) (not_not.mpr h), iff_of_true rfl h]

/-- Symmetry of `cycleIntersectsIndicator`. -/
theorem cycleIntersectsIndicator_comm (G T : SimpleGraph V) (c₁ c₂ : SimpleCycle G) :
    cycleIntersectsIndicator G T c₁ c₂ = cycleIntersectsIndicator G T c₂ c₁ := by
  classical
  rw [cycleIntersectsIndicator_def, cycleIntersectsIndicator_def]; congr 1
  exact propext ⟨fun ⟨⟨e, h1, h2, h3⟩, hne⟩ ↦ ⟨⟨e, h2, h1, h3⟩, hne.symm⟩,
    fun ⟨⟨e, h2, h1, h3⟩, hne⟩ ↦ ⟨⟨e, h1, h2, h3⟩, hne.symm⟩⟩

@[simp, grind =]
theorem cycleIntersectsIndicator_self (G T : SimpleGraph V) (c : SimpleCycle G) :
    cycleIntersectsIndicator G T c c = 0 := by
  rw [cycleIntersectsIndicator_eq_zero_iff]; simp

/-- The pairwise intersection indicator `cycleIntersectsIndicator` is at most `1`. -/
theorem cycleIntersectsIndicator_le_one (G T : SimpleGraph V) (c₁ c₂ : SimpleCycle G) :
    cycleIntersectsIndicator G T c₁ c₂ ≤ 1 := by
  classical rw [cycleIntersectsIndicator_def]; split_ifs <;> decide

/-- The pairwise intersection indicator `cycleIntersectsIndicator` takes values in `{0, 1}`. -/
theorem cycleIntersectsIndicator_eq_zero_or_one (G T : SimpleGraph V) (c₁ c₂ : SimpleCycle G) :
    cycleIntersectsIndicator G T c₁ c₂ = 0 ∨ cycleIntersectsIndicator G T c₁ c₂ = 1 := by
  classical rw [cycleIntersectsIndicator_def]; split_ifs <;> simp

/-- For distinct fundamental tree-cycles of `T ≤ G`, sharing an edge in `T` is equivalent to
sharing any edge. -/
theorem exists_mem_edges_and_mem_tree_iff_set_inter_nonempty (hTG : T ≤ G) (hT : T.IsTree)
    {c₁ c₂ : SimpleCycle G} (hc₁ : ((c₁.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1)
    (hc₂ : ((c₂.edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1) (hne : c₁ ≠ c₂) :
    (∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ↔
      ((c₁.edges : Set (Sym2 V)) ∩ c₂.edges).Nonempty := by
  refine ⟨fun ⟨e, h1, h2, _⟩ ↦ ⟨e, h1, h2⟩, fun ⟨e, h1, h2⟩ ↦ ⟨e, h1, h2, ?_⟩⟩; by_contra heT
  obtain ⟨e₁, he₁, rfl⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc₁
  obtain ⟨e₂, he₂, rfl⟩ := (ncard_sdiff_edgeSet_eq_one_iff hTG hT).mp hc₂
  have h1' : e = e₁ :=
    Set.mem_singleton_iff.mp (sdiff_edgeSet_treeCycleOfEdge hTG hT he₁ ▸ ⟨h1, heT⟩)
  have h2' : e = e₂ :=
    Set.mem_singleton_iff.mp (sdiff_edgeSet_treeCycleOfEdge hTG hT he₂ ▸ ⟨h2, heT⟩)
  exact hne ((treeCycleOfEdge_inj hTG hT he₁ he₂).mpr (h1'.symm.trans h2'))

/-- Finset version of `exists_mem_edges_and_mem_tree_iff_set_inter_nonempty`. -/
theorem exists_mem_edges_and_mem_tree_iff_inter_nonempty [Fintype V] [DecidableEq V]
    (hTG : T ≤ G) (hT : T.IsTree) {c₁ c₂ : SimpleCycle G}
    (hc₁ : c₁ ∈ treeCycles G T) (hc₂ : c₂ ∈ treeCycles G T) (hne : c₁ ≠ c₂) :
    (∃ e ∈ c₁.edges, e ∈ c₂.edges ∧ e ∈ T.edgeSet) ↔ (c₁.edges ∩ c₂.edges).Nonempty := by
  rw [exists_mem_edges_and_mem_tree_iff_set_inter_nonempty hTG hT (mem_treeCycles_iff.mp hc₁)
    (mem_treeCycles_iff.mp hc₂) hne, ← Finset.coe_inter, Finset.coe_nonempty]

/-- The set $\cap_{T, c}$ of tree-cycles intersecting `c` in `T` and distinct from `c`. -/
noncomputable def cycleIntersectingSet (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    Finset (SimpleCycle G) := by
  classical exact (treeCycles G T).filter fun c' ↦ cycleIntersectsIndicator G T c c' = 1

@[simp, grind =]
theorem mem_cycleIntersectingSet_iff [Fintype V] {c c' : SimpleCycle G} :
    c' ∈ cycleIntersectingSet G T c ↔
      c' ∈ treeCycles G T ∧ cycleIntersectsIndicator G T c c' = 1 := by
  classical
  change c' ∈ (treeCycles G T).filter _ ↔ _; simp

/-- Definitional unfolding of `cycleIntersectingSet`. -/
theorem cycleIntersectingSet_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G)
    [DecidablePred fun c' : SimpleCycle G ↦ cycleIntersectsIndicator G T c c' = 1] :
    cycleIntersectingSet G T c =
      (treeCycles G T).filter fun c' ↦ cycleIntersectsIndicator G T c c' = 1 := by ext c'; simp

/-- The *cycle intersection number* $\cap_T(c) = \sum_{c' \in C_T} \cap_T(c, c')$. -/
noncomputable def cycleIntersectionNumber (G T : SimpleGraph V) [Fintype V]
    (c : SimpleCycle G) : ℕ :=
  ∑ c' ∈ treeCycles G T, cycleIntersectsIndicator G T c c'

/-- Definitional unfolding of `cycleIntersectionNumber`. -/
theorem cycleIntersectionNumber_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    cycleIntersectionNumber G T c =
      ∑ c' ∈ treeCycles G T, cycleIntersectsIndicator G T c c' := rfl

@[simp, grind =]
theorem card_cycleIntersectingSet (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    (cycleIntersectingSet G T c).card = cycleIntersectionNumber G T c := by
  classical
  rw [cycleIntersectingSet_def, Finset.card_filter, cycleIntersectionNumber_def]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rcases cycleIntersectsIndicator_eq_zero_or_one G T c c' with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The *tree intersection number* $\cap_G(T) = \frac{1}{2} \sum_{c \in C_T} \cap_T(c)$. -/
noncomputable def treeIntersectionNumber (G T : SimpleGraph V) [Fintype V] : ℕ :=
  (∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c) / 2

/-- Definitional unfolding of `treeIntersectionNumber`. -/
theorem treeIntersectionNumber_def (G T : SimpleGraph V) [Fintype V] :
    treeIntersectionNumber G T = (∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c) / 2 := rfl

private lemma even_sum_sum_of_symm_of_diag_zero {α : Type*} (s : Finset α) (f : α → α → ℕ)
    (hsym : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) : Even (∑ a ∈ s, ∑ b ∈ s, f a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, hdiag x, zero_add]
    have hrest : (∑ a ∈ s, ∑ b ∈ insert x s, f a b) =
        (∑ a ∈ s, f x a) + ∑ a ∈ s, ∑ b ∈ s, f a b := by
      simp_rw [Finset.sum_insert hx, Finset.sum_add_distrib, hsym _ x]
    rw [hrest, ← add_assoc, ← two_mul]; exact (even_two_mul _).add ih

/-- The sum of cycle intersection numbers over `treeCycles G T` is even. -/
theorem even_sum_cycleIntersectionNumber (G T : SimpleGraph V) [Fintype V] :
    Even (∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c) :=
  even_sum_sum_of_symm_of_diag_zero (treeCycles G T) (cycleIntersectsIndicator G T)
    (cycleIntersectsIndicator_comm G T) (cycleIntersectsIndicator_self G T)

/-- Exact doubling identity for `treeIntersectionNumber` without floor-division remainder. -/
theorem two_mul_treeIntersectionNumber (G T : SimpleGraph V) [Fintype V] :
    2 * treeIntersectionNumber G T = ∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c :=
  Nat.two_mul_div_two_of_even (even_sum_cycleIntersectionNumber G T)

/-- Ordered co-tree chord-pair characterization of `2 * treeIntersectionNumber G T`. -/
theorem two_mul_treeIntersectionNumber_eq_card_chord_pairs [Fintype V] (hTG : T ≤ G)
    (hT : T.IsTree) :
    2 * treeIntersectionNumber G T =
      Nat.card {p : (G.coTree T).edgeSet × (G.coTree T).edgeSet |
        p.1 ≠ p.2 ∧ ∃ f, f ∈ (hT.uniquePath p.1.1.out.1 p.1.1.out.2).edges ∧
          f ∈ (hT.uniquePath p.2.1.out.1 p.2.1.out.2).edges} := by
  classical
  let ev := treeCycleEquivCoTreeEdge hTG hT
  have hsum : (∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c) =
      ∑ p : (G.coTree T).edgeSet × (G.coTree T).edgeSet,
        cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT p.1.2)
          (treeCycleOfEdge hTG hT p.2.2) := by
    simp_rw [cycleIntersectionNumber_def]; rw [← Finset.sum_coe_sort (treeCycles G T)]
    have h1 := Fintype.sum_congr (α := treeCycles G T)
      (fun c ↦ ∑ c' ∈ treeCycles G T, cycleIntersectsIndicator G T c.1 c')
      (fun c ↦ ∑ c' : treeCycles G T, cycleIntersectsIndicator G T c.1 c'.1)
      fun _ ↦ (Finset.sum_coe_sort (treeCycles G T) _).symm
    rw [h1, ← ev.sum_comp, Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun _ ↦ by rw [← ev.sum_comp]; rfl
  have hboole : ∀ p : (G.coTree T).edgeSet × (G.coTree T).edgeSet,
      cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT p.1.2)
          (treeCycleOfEdge hTG hT p.2.2) =
        if p.1 ≠ p.2 ∧ ∃ f, f ∈ (hT.uniquePath p.1.1.out.1 p.1.1.out.2).edges ∧
          f ∈ (hT.uniquePath p.2.1.out.1 p.2.1.out.2).edges then 1 else 0 := fun p ↦ by
    have hiff : cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT p.1.2)
          (treeCycleOfEdge hTG hT p.2.2) = 1 ↔
        p.1 ≠ p.2 ∧ ∃ f, f ∈ (hT.uniquePath p.1.1.out.1 p.1.1.out.2).edges ∧
          f ∈ (hT.uniquePath p.2.1.out.1 p.2.1.out.2).edges := by
      rw [cycleIntersectsIndicator_eq_one_iff, Ne, treeCycleOfEdge_inj, ← Subtype.ext_iff, and_comm]
      refine and_congr_right fun _ ↦ ⟨fun ⟨f, hf1, hf2, hfT⟩ ↦ ⟨f,
        ((mem_edges_treeCycleOfEdge_iff hTG hT p.1.2).mp hf1).resolve_left
          fun hEq ↦ (mem_coTree_edgeSet_iff.mp p.1.2).2 (hEq ▸ hfT),
        ((mem_edges_treeCycleOfEdge_iff hTG hT p.2.2).mp hf2).resolve_left
          fun hEq ↦ (mem_coTree_edgeSet_iff.mp p.2.2).2 (hEq ▸ hfT)⟩,
        fun ⟨f, hf1, hf2⟩ ↦ ⟨f, (mem_edges_treeCycleOfEdge_iff hTG hT p.1.2).mpr (.inr hf1),
          (mem_edges_treeCycleOfEdge_iff hTG hT p.2.2).mpr (.inr hf2),
          (hT.uniquePath _ _).edges_subset_edgeSet hf1⟩⟩
    rcases cycleIntersectsIndicator_eq_zero_or_one G T (treeCycleOfEdge hTG hT p.1.2)
        (treeCycleOfEdge hTG hT p.2.2) with h0 | h1
    · simp [h0, mt hiff.mpr (by rw [h0]; decide)]
    · simp [h1, hiff.mp h1]
  rw [two_mul_treeIntersectionNumber, hsum]; simp_rw [hboole]
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl

/-- Predicate asserting that `T` is a spanning tree of `G` minimizing `treeIntersectionNumber`. -/
def IsMSTCISolution (G T : SimpleGraph V) [Fintype V] : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
    treeIntersectionNumber G T ≤ treeIntersectionNumber G T'

/-- Definitional unfolding of `IsMSTCISolution`. -/
theorem isMSTCISolution_def (G T : SimpleGraph V) [Fintype V] :
    IsMSTCISolution G T = (T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
      treeIntersectionNumber G T ≤ treeIntersectionNumber G T') := rfl

@[simp, grind =]
theorem isMSTCISolution_iff [Fintype V] :
    IsMSTCISolution G T ↔ T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
      treeIntersectionNumber G T ≤ treeIntersectionNumber G T' := Iff.rfl

/-- Every finite connected graph admits at least one MSTCI-optimal spanning tree. -/
theorem exists_isMSTCISolution_of_connected [Fintype V] (hG : G.Connected) :
    ∃ T : SimpleGraph V, IsMSTCISolution G T := by
  classical
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_spanning_tree
  obtain ⟨T, hTS, hmin⟩ := (Finset.univ.filter fun T : SimpleGraph V ↦ T ≤ G ∧ T.IsTree)
    |>.exists_min_image (fun T ↦ treeIntersectionNumber G T)
      ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀G, hT₀⟩⟩
  obtain ⟨hTG, hT⟩ := (Finset.mem_filter.mp hTS).2
  exact ⟨T, hTG, hT, fun T' hT'G hT' ↦
    hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'G, hT'⟩)⟩

/-- Every star graph is a tree. -/
theorem isTree_of_isStar (hT : T.IsStar) : T.IsTree := by
  obtain ⟨r, rfl⟩ := isStar_iff.mp hT; exact isTree_starGraph r

/-- A tree `T` is a star iff it has a vertex adjacent to all other vertices. -/
theorem isStar_iff_exists_forall_adj (hT : T.IsTree) :
    T.IsStar ↔ ∃ r : V, ∀ v : V, v ≠ r → T.Adj r v := by
  rw [isStar_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun v hv ↦ hr ▸ starGraph_adj.mpr ⟨hv.symm, .inl rfl⟩⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, le_antisymm ?_ (starGraph_le_iff.mpr fun v hv ↦ hr v hv.symm)⟩⟩
  intro x y hxy; rw [starGraph_adj]; refine ⟨hxy.ne, ?_⟩; by_contra hnr; push Not at hnr
  let p₁ : T.Walk r x := Walk.cons (hr x hnr.1) Walk.nil
  let p₂ : T.Walk r x := Walk.cons (hr y hnr.2) (Walk.cons hxy.symm Walk.nil)
  have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; simp [p₂, hnr.1.symm, hnr.2.symm, hxy.ne.symm]
  have hlen := congrArg Walk.length <| Subtype.ext_iff.mp <|
    (hT.isAcyclic.subsingleton_path r x).elim ⟨p₁, Walk.IsPath.of_adj (hr x hnr.1)⟩ ⟨p₂, hp₂⟩
  simp [p₁, p₂] at hlen

/-- On a finite vertex type, a tree `T` is a star iff some vertex has degree `|V| - 1` in `T`. -/
theorem isStar_iff_exists_degree_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    T.IsStar ↔ ∃ r : V, T.degree r = Fintype.card V - 1 := by
  rw [isStar_iff_exists_forall_adj hT]; refine exists_congr fun r ↦ ?_
  rw [degree_eq_card_sub_one_iff_isUniversal]
  exact ⟨fun h _ hne ↦ h _ hne.symm, fun h _ hne ↦ h hne.symm⟩

end TreeCyclesAndIntersections

end Papers.arxiv_2102_13193

end
