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

public import Papers.arxiv_2102_13193.IntrinsicInvariants

/-!
# Minimum Spanning Tree Cycle Intersection: Conjecture and Interbranch Reduction

Formalization of Section 4.5 (Conjecture `\label{conj}`, Definition of interbranch cycle-edges,
and Lemma `\label{lemma:reduction1}`, `main.tex`, lines 1160–1255) of Manuel Dubinsky, César
Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2102.13193v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13193».StarTreeIntersectionConjecture`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_starGraph_eq_of_le`,
  `Papers.«arxiv-2102.13193».not_isStar_of_treeIntersectionNumber_lt_star`
* `Papers.«arxiv-2102.13193».IsInterbranchCycleEdge`,
  `Papers.«arxiv-2102.13193».isInterbranchCycleEdge_iff_not_isAncestor`,
  `Papers.«arxiv-2102.13193».isInterbranchCycleEdge_mk_iff`,
  `Papers.«arxiv-2102.13193».interbranchCycleEdges`
* `Papers.«arxiv-2102.13193».cycleIntersectionNumber_starGraph_le_of_isInterbranch`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_deleteEdges_interbranch_lt`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_deleteEdges_interbranch_lt_of_isStar`,
  `Papers.«arxiv-2102.13193».interbranchCycleEdges_deleteEdges_interbranch_eq_empty`

## Source correspondence

* Section 4.5 (`\label{conj}`, `main.tex`, lines 1180–1186): Star Spanning Tree Intersection
  Conjecture predicate (`StarTreeIntersectionConjecture`) and invariance across star centers.
* Section 4.5 (`main.tex`, lines 1208–1219): interbranch cycle-edges and rooted-tree
  collinearity characterization (`isInterbranchCycleEdge_iff_not_isAncestor`).
* Section 4.5 (`\label{lemma:reduction1}`, `main.tex`, lines 1226–1254): cycle-intersection
  bound and interbranch deletion preserving strict counterexamples.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. The Intersection Number Conjecture (`\label{conj}`) -/

section ConjectureStatement

universe u

/-- **Star Tree Intersection Conjecture (`\label{conj}`, `main.tex:1180-1186`)**: if a finite
graph `G` admits a star spanning tree `T_s`, then
`treeIntersectionNumber G T_s ≤ treeIntersectionNumber G T` for every spanning tree `T` of `G`. -/
def StarTreeIntersectionConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] (G T_s T : SimpleGraph V),
    T_s ≤ G → T_s.IsStar → T ≤ G → T.IsTree →
      treeIntersectionNumber G T_s ≤ treeIntersectionNumber G T

/-- Definitional unfolding of `StarTreeIntersectionConjecture`. -/
theorem starTreeIntersectionConjecture_def :
    StarTreeIntersectionConjecture.{u} =
      (∀ {V : Type u} [Fintype V] (G T_s T : SimpleGraph V),
        T_s ≤ G → T_s.IsStar → T ≤ G → T.IsTree →
          treeIntersectionNumber G T_s ≤ treeIntersectionNumber G T) := rfl

/-- Characterization of `StarTreeIntersectionConjecture`. -/
theorem starTreeIntersectionConjecture_iff :
    StarTreeIntersectionConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G T_s T : SimpleGraph V),
        T_s ≤ G → T_s.IsStar → T ≤ G → T.IsTree →
          treeIntersectionNumber G T_s ≤ treeIntersectionNumber G T := Iff.rfl

/-- All star spanning trees of the same finite graph `G` have the same
`treeIntersectionNumber`. -/
theorem treeIntersectionNumber_starGraph_eq_of_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v₁ v₂ : V} (h₁ : starGraph v₁ ≤ G) (h₂ : starGraph v₂ ≤ G) :
    treeIntersectionNumber G (starGraph v₁) = treeIntersectionNumber G (starGraph v₂) := by
  classical
  have h1 := two_mul_treeIntersectionNumber_starGraph_degreeVec_int h₁
  have h2 := two_mul_treeIntersectionNumber_starGraph_degreeVec_int h₂
  omega

/-- Any spanning tree strictly outperforming a star spanning tree cannot itself be a star. -/
theorem not_isStar_of_treeIntersectionNumber_lt_star {V : Type*} [Fintype V] {G T : SimpleGraph V}
    {v : V} (hStarG : starGraph v ≤ G) (hTG : T ≤ G)
    (hlt : treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v)) :
    ¬ T.IsStar := by
  rintro ⟨r, rfl⟩
  rw [treeIntersectionNumber_starGraph_eq_of_le hTG hStarG] at hlt
  exact lt_irrefl _ hlt

end ConjectureStatement

/-! ### 2. Interbranch Cycle-Edges and Reduction Lemma (`\label{lemma:reduction1}`) -/

section InterbranchReduction

variable {V : Type*}

/-- Fundamental tree-cycles have exactly one edge outside `T`. -/
theorem ncard_sdiff_treeCycleOfEdge_eq_one {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    (((treeCycleOfEdge hTG hT he).edges : Set (Sym2 V)) \ T.edgeSet).ncard = 1 := by
  rw [sdiff_edgeSet_treeCycleOfEdge hTG hT he, Set.ncard_singleton]

/-- A co-tree chord `e` of `T ≤ G` is an *interbranch cycle-edge* relative to center `v` if the
closest point of `v` to the induced fundamental tree-cycle of `e` is neither endpoint of `e`
(`main.tex:1208-1215`). -/
def IsInterbranchCycleEdge {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) (v : V)
    (e : Sym2 V) : Prop :=
  ∃ he : e ∈ (G.coTree T).edgeSet,
    cycleClosestPoint hTG hT (ncard_sdiff_treeCycleOfEdge_eq_one hTG hT he) v ∉ e

/-- Definitional unfolding of `IsInterbranchCycleEdge`. -/
theorem isInterbranchCycleEdge_def {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (v : V) (e : Sym2 V) :
    IsInterbranchCycleEdge hTG hT v e =
      (∃ he : e ∈ (G.coTree T).edgeSet,
        cycleClosestPoint hTG hT (ncard_sdiff_treeCycleOfEdge_eq_one hTG hT he) v ∉ e) := rfl

/-- Characterization of `IsInterbranchCycleEdge`. -/
theorem isInterbranchCycleEdge_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (v : V) (e : Sym2 V) :
    IsInterbranchCycleEdge hTG hT v e ↔
      ∃ he : e ∈ (G.coTree T).edgeSet,
        cycleClosestPoint hTG hT (ncard_sdiff_treeCycleOfEdge_eq_one hTG hT he) v ∉ e := Iff.rfl

/-- An interbranch cycle-edge belongs to `(G.coTree T).edgeSet`. -/
theorem mem_coTree_of_isInterbranch {G T : SimpleGraph V} {hTG : T ≤ G} {hT : T.IsTree}
    {v : V} {e : Sym2 V} (h : IsInterbranchCycleEdge hTG hT v e) :
    e ∈ (G.coTree T).edgeSet := h.elim fun he _ ↦ he

private lemma closestPoint_notMem_iff_not_isAncestor {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (v : V) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    cycleClosestPoint hTG hT (ncard_sdiff_treeCycleOfEdge_eq_one hTG hT he) v ∉ e ↔
      ¬ hT.IsAncestor v e.out.1 e.out.2 ∧ ¬ hT.IsAncestor v e.out.2 e.out.1 := by
  have hc := ncard_sdiff_treeCycleOfEdge_eq_one hTG hT he
  let p := cycleClosestPoint hTG hT hc v
  have hp_eq : cycleClosestPoint hTG hT hc v = p := rfl
  have hp_mem : p ∈ (hT.uniquePath e.out.1 e.out.2).support :=
    (mem_cycleVerts_treeCycleOfEdge_iff hTG hT he).mp (cycleClosestPoint_mem_cycleVerts hTG hT hc v)
  have hu_mem : e.out.1 ∈ cycleVerts (treeCycleOfEdge hTG hT he) :=
    (mem_cycleVerts_treeCycleOfEdge_iff hTG hT he).mpr (hT.uniquePath _ _).start_mem_support
  have hw_mem : e.out.2 ∈ cycleVerts (treeCycleOfEdge hTG hT he) :=
    (mem_cycleVerts_treeCycleOfEdge_iff hTG hT he).mpr (hT.uniquePath _ _).end_mem_support
  have hpu := dist_eq_add_dist_cycleClosestPoint hTG hT hc v hu_mem
  have hpw := dist_eq_add_dist_cycleClosestPoint hTG hT hc v hw_mem
  rw [hp_eq] at hpu hpw
  have huwp := hT.dist_add_dist_eq_of_mem_uniquePath_support hp_mem
  have hcomm_up : T.dist e.out.1 p = T.dist p e.out.1 := dist_comm
  have hcomm_pw : T.dist p e.out.2 = T.dist e.out.2 p := dist_comm
  have hcomm_uw : T.dist e.out.2 e.out.1 = T.dist e.out.1 e.out.2 := dist_comm
  change p ∉ e ↔ _
  have hmem_iff : p ∈ e ↔ p = e.out.1 ∨ p = e.out.2 := by
    nth_rw 1 [← e.mk_fst_out_snd_out]; exact Sym2.mem_iff
  rw [hmem_iff, not_or]
  constructor
  · rintro ⟨hne1, hne2⟩
    refine ⟨fun hanc ↦ hne1 ?_, fun hanc ↦ hne2 ?_⟩
    · have hdist := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
      exact (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
    · have hdist := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
      exact (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
  · rintro ⟨hna1, hna2⟩
    refine ⟨fun hp1 ↦ hna1 ?_, fun hp2 ↦ hna2 ?_⟩
    · rw [hT.isAncestor_iff_dist_add_dist_eq, ← hp1]; exact hpw.symm
    · rw [hT.isAncestor_iff_dist_add_dist_eq, ← hp2]; exact hpu.symm

/-- Rooted-tree collinearity characterization: a co-tree chord `e` is interbranch relative to `v`
iff neither endpoint is an ancestor of the other in `(T, v)` (`main.tex:1217-1219`). -/
theorem isInterbranchCycleEdge_iff_not_isAncestor {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (v : V) (e : Sym2 V) :
    IsInterbranchCycleEdge hTG hT v e ↔
      e ∈ (G.coTree T).edgeSet ∧ ¬ hT.IsAncestor v e.out.1 e.out.2 ∧
        ¬ hT.IsAncestor v e.out.2 e.out.1 :=
  ⟨fun ⟨he, h⟩ ↦ ⟨he, (closestPoint_notMem_iff_not_isAncestor hTG hT v he).mp h⟩,
   fun ⟨he, h⟩ ↦ ⟨he, (closestPoint_notMem_iff_not_isAncestor hTG hT v he).mpr h⟩⟩

/-- Endpoint-pair characterization of `IsInterbranchCycleEdge` for `e = s(u, w)`. -/
theorem isInterbranchCycleEdge_mk_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (v u w : V) :
    IsInterbranchCycleEdge hTG hT v s(u, w) ↔
      s(u, w) ∈ (G.coTree T).edgeSet ∧ ¬ hT.IsAncestor v u w ∧ ¬ hT.IsAncestor v w u := by
  rw [isInterbranchCycleEdge_iff_not_isAncestor]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, w)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, and_comm (a := ¬ hT.IsAncestor v w u)]

/-- An interbranch cycle-edge relative to root `v` is never incident to `v`, hence lies outside
`starGraph v`. -/
theorem not_mem_of_isInterbranchCycleEdge {G T : SimpleGraph V} {hTG : T ≤ G} {hT : T.IsTree}
    {v : V} {e : Sym2 V} (h : IsInterbranchCycleEdge hTG hT v e) : v ∉ e := by
  obtain ⟨_, h1, h2⟩ := (isInterbranchCycleEdge_iff_not_isAncestor hTG hT v e).mp h
  intro hv
  conv at hv => rw [← e.mk_fst_out_snd_out]
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact h1 (hT.isAncestor_root _ _)
  · exact h2 (hT.isAncestor_root _ _)

/-- An interbranch cycle-edge relative to `v` is a co-tree chord of `starGraph v`. -/
theorem mem_coTree_starGraph_of_isInterbranch {G T : SimpleGraph V} {hTG : T ≤ G} {hT : T.IsTree}
    {v : V} {e : Sym2 V} (h : IsInterbranchCycleEdge hTG hT v e) :
    e ∈ (G.coTree (starGraph v)).edgeSet := by
  have h1 := mem_coTree_of_isInterbranch h
  rw [edgeSet_coTree] at h1 ⊢
  refine ⟨h1.1, fun hm ↦ not_mem_of_isInterbranchCycleEdge h ?_⟩
  induction e using Sym2.ind with | _ a b =>
    rcases (starGraph_adj.mp ((starGraph v).mem_edgeSet.mp hm)).2 with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

/-- The finite set $\Delta_T$ of interbranch cycle-edges of `T ≤ G` relative to `v`. -/
noncomputable def interbranchCycleEdges [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G)
    (hT : T.IsTree) (v : V) : Finset (Sym2 V) := by
  classical
  exact (G.coTree T).edgeFinset.filter fun e ↦ IsInterbranchCycleEdge hTG hT v e

@[simp, grind =]
theorem mem_interbranchCycleEdges_iff [Fintype V] {G T : SimpleGraph V} {hTG : T ≤ G}
    {hT : T.IsTree} {v : V} {e : Sym2 V} :
    e ∈ interbranchCycleEdges G T hTG hT v ↔ IsInterbranchCycleEdge hTG hT v e := by
  classical
  change e ∈ (G.coTree T).edgeFinset.filter _ ↔ _
  simp only [Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_coTree_of_isInterbranch h, h⟩⟩

/-- `interbranchCycleEdges G T hTG hT v` is disjoint from `T.edgeSet`. -/
theorem disjoint_interbranchCycleEdges_tree [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G)
    (hT : T.IsTree) (v : V) :
    Disjoint (interbranchCycleEdges G T hTG hT v : Set (Sym2 V)) T.edgeSet :=
  Set.disjoint_left.mpr fun _ he hm ↦ by
    have h1 := mem_coTree_of_isInterbranch (mem_interbranchCycleEdges_iff.mp he)
    rw [edgeSet_coTree] at h1
    exact h1.2 hm

/-- `interbranchCycleEdges G T hTG hT v` is disjoint from `(starGraph v).edgeSet`. -/
theorem disjoint_interbranchCycleEdges_starGraph [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G)
    (hT : T.IsTree) (v : V) :
    Disjoint (interbranchCycleEdges G T hTG hT v : Set (Sym2 V)) (starGraph v).edgeSet :=
  Set.disjoint_left.mpr fun e he hm ↦ by
    have hv := not_mem_of_isInterbranchCycleEdge (mem_interbranchCycleEdges_iff.mp he)
    induction e using Sym2.ind with | _ a b =>
      rcases (starGraph_adj.mp ((starGraph v).mem_edgeSet.mp hm)).2 with rfl | rfl
      · exact hv (Sym2.mem_mk_left _ _)
      · exact hv (Sym2.mem_mk_right _ _)

/-- Deleting a set of edges disjoint from `(starGraph v).edgeSet` preserves `starGraph v ≤ G`. -/
theorem le_deleteEdges_starGraph {G : SimpleGraph V} {v : V} (hStarG : starGraph v ≤ G)
    {Δ : Set (Sym2 V)} (hv : ∀ e ∈ Δ, v ∉ e) : starGraph v ≤ G.deleteEdges Δ := by
  intro x y hxy
  refine deleteEdges_adj.mpr ⟨hStarG hxy, fun hm ↦ hv s(x, y) hm ?_⟩
  rcases (starGraph_adj.mp hxy).2 with rfl | rfl
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

private lemma adj_mem_sector_notMem_sector {T : SimpleGraph V} (hT : T.IsTree) {v u a b : V}
    (huv : u ≠ v) (hadj : T.Adj a b) (ha : a ∈ hT.sector v u) (hb : b ∉ hT.sector v u) :
    a = u ∧ b = hT.treeParent v u := by
  have hau : a = u := by
    by_contra hne
    rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hadj with hc | hc
    · exact hb (hT.isAncestor_trans ha hc.isAncestor)
    · have hav : a ≠ v := fun hEq ↦ huv (hT.isAncestor_root_iff.mp (hEq ▸ ha))
      have hpar := (hT.isAncestor_iff_eq_or_isAncestor_treeParent (u := u) hav).mp ha
      rw [hT.isAncestor_treeParent_of_isChild hc] at hpar
      exact hb (hpar.resolve_left (Ne.symm hne))
  subst hau
  rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hadj with hc | hc
  · exact (hb hc.isAncestor).elim
  · exact ⟨rfl, (hT.isAncestor_treeParent_of_isChild hc).symm⟩

private lemma mem_edges_treeParent_of_sector_of_notMem_sector {T : SimpleGraph V} (hT : T.IsTree)
    {v u a x : V} (huv : u ≠ v) (q : T.Walk a x) (ha : a ∈ hT.sector v u)
    (hx : x ∉ hT.sector v u) : s(u, hT.treeParent v u) ∈ q.edges := by
  induction q with
  | nil => exact (hx ha).elim
  | @cons a b x hab tail ih =>
    by_cases hb : b ∈ hT.sector v u
    · exact List.mem_cons_of_mem _ (ih hb hx)
    · obtain ⟨rfl, rfl⟩ := adj_mem_sector_notMem_sector hT huv hab ha hb
      exact List.mem_cons_self

private lemma mem_edges_uniquePath_treeParent {T : SimpleGraph V} (hT : T.IsTree)
    {v u : V} (huv : u ≠ v) : s(u, hT.treeParent v u) ∈ (hT.uniquePath v u).edges := by
  have hchild := hT.isChild_treeParent (o := v) huv
  have hcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath v (hT.treeParent v u))
    (hT.uniquePath_isPath v u) hchild.adj hchild.isAncestor
  simp [hcat, Sym2.eq_swap]

private lemma disjoint_sector_of_not_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {v u w : V}
    (huw : ¬ hT.IsAncestor v u w) (hwu : ¬ hT.IsAncestor v w u) :
    Disjoint (hT.sector v u) (hT.sector v w) := by
  rw [Set.disjoint_left]
  intro z hzu hzw
  rw [IsTree.mem_sector_iff, IsTree.isAncestor_def] at hzu hzw
  have hzw' := hzw
  rw [← hT.uniquePath_append_of_mem_support hzu, Walk.mem_support_append_iff] at hzw'
  rcases hzw' with hw_vu | hw_uz
  · exact hwu hw_vu
  · have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hzw
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_uz
    exact huw (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))

private noncomputable def branchPartner {T : SimpleGraph V} (hT : T.IsTree) (v a x : V) :
    Sym2 V := by
  classical
  exact if x = hT.treeParent v a then s(v, a)
    else if x ∈ hT.sector v a then s(v, x) else s(a, x)

private lemma branchPartner_of_eq_treeParent {T : SimpleGraph V} (hT : T.IsTree) {v a x : V}
    (hpar : x = hT.treeParent v a) : branchPartner hT v a x = s(v, a) := by
  classical
  dsimp only [branchPartner]
  split_ifs
  rfl

private lemma branchPartner_of_mem_sector {T : SimpleGraph V} (hT : T.IsTree) {v a x : V}
    (hpar : x ≠ hT.treeParent v a) (hsec : x ∈ hT.sector v a) :
    branchPartner hT v a x = s(v, x) := by
  classical
  dsimp only [branchPartner]
  split_ifs <;> first | rfl | contradiction

private lemma branchPartner_of_notMem_sector {T : SimpleGraph V} (hT : T.IsTree) {v a x : V}
    (hpar : x ≠ hT.treeParent v a) (hsec : x ∉ hT.sector v a) :
    branchPartner hT v a x = s(a, x) := by
  classical
  dsimp only [branchPartner]
  split_ifs <;> first | rfl | contradiction

private lemma branchPartner_coTree {G T : SimpleGraph V} {v a b x : V}
    (hStarG : starGraph v ≤ G) (hT : T.IsTree) (hav : a ≠ v) (hbv : b ≠ v) (hxa : x ≠ v)
    (hxb : x ≠ b) (hGax : G.Adj a x) :
    branchPartner hT v a x ∈ (G.coTree T).edgeSet ∧
      branchPartner hT v a x ≠ s(a, b) := by
  have hGv : ∀ {y : V}, y ≠ v → G.Adj v y :=
    fun hy ↦ hStarG (starGraph_adj.mpr ⟨hy.symm, .inl rfl⟩)
  by_cases hpar : x = hT.treeParent v a
  · rw [branchPartner_of_eq_treeParent hT hpar]
    have hnt : ¬ T.Adj v a := fun hTva ↦
      hxa (hpar.trans (hT.isAncestor_treeParent_of_isChild ⟨hTva, hT.isAncestor_root v a⟩))
    refine ⟨(G.coTree T).mem_edgeSet.mpr ⟨hGv hav, hnt⟩, fun hEq ↦ ?_⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hav h.symm
    · exact hbv h.symm
  · by_cases hsec : x ∈ hT.sector v a
    · rw [branchPartner_of_mem_sector hT hpar hsec]
      have hnt : ¬ T.Adj v x := fun hTvx ↦ by
        have hdx : T.vertexLength v x = 1 := by
          rw [vertexLength_def, dist_eq_one_iff_adj.mpr hTvx]
        have hdu : 0 < T.vertexLength v a := hT.vertexLength_pos_of_ne hav
        have h0 : T.dist v a + T.dist a x = T.dist v x :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hsec
        rw [vertexLength_def] at hdx hdu
        exact hGax.ne (hT.connected.dist_eq_zero_iff.mp (by omega))
      refine ⟨(G.coTree T).mem_edgeSet.mpr ⟨hGv hxa, hnt⟩, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hav h.symm
      · exact hGax.ne h.symm
    · rw [branchPartner_of_notMem_sector hT hpar hsec]
      have hnt : ¬ T.Adj a x := fun hTax ↦ by
        rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hTax with hc | hc
        · exact hsec hc.isAncestor
        · exact hpar (hT.isAncestor_treeParent_of_isChild hc).symm
      refine ⟨(G.coTree T).mem_edgeSet.mpr ⟨hGax, hnt⟩, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
      · exact hxb h
      · exact hGax.ne h.symm

private lemma branchPartner_hits {T : SimpleGraph V} (hT : T.IsTree) {v a x : V}
    (hav : a ≠ v) :
    s(a, hT.treeParent v a) ∈
      (hT.uniquePath (branchPartner hT v a x).out.1 (branchPartner hT v a x).out.2).edges := by
  have hout {p q : V} : s(a, hT.treeParent v a) ∈
      (hT.uniquePath (s(p, q)).out.1 (s(p, q)).out.2).edges ↔
      s(a, hT.treeParent v a) ∈ (hT.uniquePath p q).edges := by
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(p, q)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, ← hT.uniquePath_reverse p q, Walk.edges_reverse, List.mem_reverse]
  by_cases hpar : x = hT.treeParent v a
  · rw [branchPartner_of_eq_treeParent hT hpar, hout]
    exact mem_edges_uniquePath_treeParent hT hav
  · by_cases hsec : x ∈ hT.sector v a
    · rw [branchPartner_of_mem_sector hT hpar hsec, hout,
        ← hT.uniquePath_append_of_mem_support hsec, Walk.edges_append, List.mem_append]
      exact .inl (mem_edges_uniquePath_treeParent hT hav)
    · rw [branchPartner_of_notMem_sector hT hpar hsec, hout]
      exact mem_edges_treeParent_of_sector_of_notMem_sector hT hav _ (hT.self_mem_sector v a) hsec

private lemma branchPartner_inj {G T : SimpleGraph V} (hT : T.IsTree) {v a : V} (hav : a ≠ v)
    {x₁ x₂ : V} (hx₁v : x₁ ≠ v) (hx₂v : x₂ ≠ v) (ha₁ : G.Adj a x₁) (ha₂ : G.Adj a x₂)
    (hEq : branchPartner hT v a x₁ = branchPartner hT v a x₂) : x₁ = x₂ := by
  have hneq_va_ax {y : V} (hyv : y ≠ v) (h : s(v, a) = s(a, y)) : False :=
    (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left v a)).elim (fun heq ↦ hav heq.symm)
      fun heq ↦ hyv heq.symm
  have hneq_vx_ay {x y : V} (hyv : y ≠ v) (h : s(v, x) = s(a, y)) : False :=
    (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left v x)).elim (fun heq ↦ hav heq.symm)
      fun heq ↦ hyv heq.symm
  by_cases h1 : x₁ = hT.treeParent v a <;> by_cases h2 : x₂ = hT.treeParent v a
  · exact h1.trans h2.symm
  · rw [branchPartner_of_eq_treeParent hT h1] at hEq
    by_cases hs2 : x₂ ∈ hT.sector v a
    · rw [branchPartner_of_mem_sector hT h2 hs2] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact (ha₂.ne h).elim
      · exact (hx₂v h.symm).elim
    · rw [branchPartner_of_notMem_sector hT h2 hs2] at hEq
      exact (hneq_va_ax hx₂v hEq).elim
  · rw [branchPartner_of_eq_treeParent hT h2] at hEq
    by_cases hs1 : x₁ ∈ hT.sector v a
    · rw [branchPartner_of_mem_sector hT h1 hs1] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
      · exact (ha₁.ne h.symm).elim
      · exact (hx₁v h).elim
    · rw [branchPartner_of_notMem_sector hT h1 hs1] at hEq
      exact (hneq_va_ax hx₁v hEq.symm).elim
  · by_cases hs1 : x₁ ∈ hT.sector v a <;> by_cases hs2 : x₂ ∈ hT.sector v a
    · rw [branchPartner_of_mem_sector hT h1 hs1, branchPartner_of_mem_sector hT h2 hs2] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (hx₁v h).elim
    · rw [branchPartner_of_mem_sector hT h1 hs1, branchPartner_of_notMem_sector hT h2 hs2] at hEq
      exact (hneq_vx_ay hx₂v hEq).elim
    · rw [branchPartner_of_notMem_sector hT h1 hs1, branchPartner_of_mem_sector hT h2 hs2] at hEq
      exact (hneq_vx_ay hx₁v hEq.symm).elim
    · rw [branchPartner_of_notMem_sector hT h1 hs1,
        branchPartner_of_notMem_sector hT h2 hs2] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (ha₁.ne h.symm).elim

private lemma branchPartner_ne_other {T : SimpleGraph V} (hT : T.IsTree) {v u w x y : V}
    (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hdj : Disjoint (hT.sector v u) (hT.sector v w)) :
    branchPartner hT v u x ≠ branchPartner hT v w y := by
  intro hEq
  have hmem_v (a z : V) (hav : a ≠ v) (hzv : z ≠ v) (hv : v ∈ branchPartner hT v a z) :
      ∃ q ∈ hT.sector v a, branchPartner hT v a z = s(v, q) := by
    by_cases hp : z = hT.treeParent v a
    · rw [branchPartner_of_eq_treeParent hT hp]; exact ⟨a, hT.self_mem_sector v a, rfl⟩
    · by_cases hs : z ∈ hT.sector v a
      · rw [branchPartner_of_mem_sector hT hp hs]; exact ⟨z, hs, rfl⟩
      · rw [branchPartner_of_notMem_sector hT hp hs] at hv
        exact ((Sym2.mem_iff.mp hv).elim (fun h ↦ hav h.symm) (fun h ↦ hzv h.symm)).elim
  have hnot_v (a z : V) (hv : v ∉ branchPartner hT v a z) :
      branchPartner hT v a z = s(a, z) := by
    by_cases hp : z = hT.treeParent v a
    · rw [branchPartner_of_eq_treeParent hT hp] at hv; exact absurd (Sym2.mem_mk_left v a) hv
    · by_cases hs : z ∈ hT.sector v a
      · rw [branchPartner_of_mem_sector hT hp hs] at hv; exact absurd (Sym2.mem_mk_left v z) hv
      · exact branchPartner_of_notMem_sector hT hp hs
  by_cases hv : v ∈ branchPartner hT v u x
  · obtain ⟨q₁, hq₁, h1⟩ := hmem_v u x huv hxv hv
    obtain ⟨q₂, hq₂, h2⟩ := hmem_v w y hwv hyv (hEq ▸ hv)
    rw [h1, h2] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, hqq⟩ | ⟨_, hqv⟩
    · subst hqq; exact Set.disjoint_left.mp hdj hq₁ hq₂
    · exact huv (hT.isAncestor_root_iff.mp (hqv ▸ hq₁))
  · have hu := hnot_v u x hv
    have hw := hnot_v w y (hEq ▸ hv)
    rw [hu, hw] at hEq
    have hum : u ∈ s(w, y) := hEq ▸ Sym2.mem_mk_left u x
    exact (Sym2.mem_iff.mp hum).elim huw hyu.symm

/-- **Cycle-intersection lower bound for interbranch chords** (`main.tex:1236-1246`):
for any interbranch chord `e` of `T ≤ G`, `cap_{T_s}(c) ≤ cap_T(c')`. -/
theorem cycleIntersectionNumber_starGraph_le_of_isInterbranch [Fintype V] {G T : SimpleGraph V}
    {v : V} (hStarG : starGraph v ≤ G) (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : IsInterbranchCycleEdge hTG hT v e) :
    cycleIntersectionNumber G (starGraph v)
        (treeCycleOfEdge hStarG (isTree_starGraph v) (mem_coTree_starGraph_of_isInterbranch he)) ≤
      cycleIntersectionNumber G T (treeCycleOfEdge hTG hT (mem_coTree_of_isInterbranch he)) := by
  classical
  let u := e.out.1
  let w := e.out.2
  have he_uw : s(u, w) = e := Sym2.mk_fst_out_snd_out e
  obtain ⟨he_co, hnuw, hnwu⟩ := (isInterbranchCycleEdge_iff_not_isAncestor hTG hT v e).mp he
  have hco_adj : (G.coTree T).Adj u w := (G.coTree T).mem_edgeSet.mp (he_uw.symm ▸ he_co)
  have huw : u ≠ w := hco_adj.1.ne
  have huv : u ≠ v := fun h ↦
    hnuw (by rw [show e.out.1 = v from h]; exact hT.isAncestor_root v _)
  have hwv : w ≠ v := fun h ↦
    hnwu (by rw [show e.out.2 = v from h]; exact hT.isAncestor_root v _)
  have hGv {z : V} (hzv : z ≠ v) : G.Adj z v := hStarG (starGraph_adj.mpr ⟨hzv, .inr rfl⟩)
  have hdeg_u : (((G.neighborFinset u).erase v).erase w).card = G.degree u - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hwv, (mem_neighborFinset G u w).mpr hco_adj.1⟩),
      Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr (hGv huv)),
      card_neighborFinset_eq_degree]
    omega
  have hdeg_w : (((G.neighborFinset w).erase v).erase u).card = G.degree w - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨huv, (mem_neighborFinset G w u).mpr hco_adj.1.symm⟩),
      Finset.card_erase_of_mem ((mem_neighborFinset G w v).mpr (hGv hwv)),
      card_neighborFinset_eq_degree]
    omega
  rw [cycleIntersectionNumber_starGraph_treeCycleOfEdge hStarG, ← hdeg_u, ← hdeg_w]
  let Nu := ((G.neighborFinset u).erase v).erase w
  let Nw := ((G.neighborFinset w).erase v).erase u
  let Eu := Nu.image (branchPartner hT v u)
  let Ew := Nw.image (branchPartner hT v w)
  have hNu_card : Eu.card = Nu.card := Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hEq ↦ by
    have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hx₁).2
    have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp hx₂).2
    exact branchPartner_inj hT huv h1.1 h2.1
      ((mem_neighborFinset G u x₁).mp h1.2) ((mem_neighborFinset G u x₂).mp h2.2) hEq
  have hNw_card : Ew.card = Nw.card := Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hy₁).2
    have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp hy₂).2
    exact branchPartner_inj hT hwv h1.1 h2.1
      ((mem_neighborFinset G w y₁).mp h1.2) ((mem_neighborFinset G w y₂).mp h2.2) hEq
  have hdj_sec : Disjoint (hT.sector v u) (hT.sector v w) :=
    disjoint_sector_of_not_isAncestor hT hnuw hnwu
  have hdj_E : Disjoint Eu Ew := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hz2
    have hx' := Finset.mem_erase.mp hx
    have hxv := (Finset.mem_erase.mp hx'.2).1
    have hy' := Finset.mem_erase.mp hy
    have hyv := (Finset.mem_erase.mp hy'.2).1
    exact branchPartner_ne_other hT huv hwv huw hxv hy'.1 hyv hdj_sec hEq.symm
  have hpath_u : s(u, hT.treeParent v u) ∈ (hT.uniquePath u w).edges :=
    mem_edges_treeParent_of_sector_of_notMem_sector hT huv _ (hT.self_mem_sector v u) hnuw
  have hpath_w : s(w, hT.treeParent v w) ∈ (hT.uniquePath u w).edges := by
    rw [← hT.uniquePath_reverse w u, Walk.edges_reverse, List.mem_reverse]
    exact mem_edges_treeParent_of_sector_of_notMem_sector hT hwv _ (hT.self_mem_sector v w) hnwu
  have hmem_E : ∀ z ∈ Eu ∪ Ew, ∃ (hz : z ∈ (G.coTree T).edgeSet), z ≠ e ∧
      ∃ f, f ∈ (hT.uniquePath u w).edges ∧ f ∈ (hT.uniquePath z.out.1 z.out.2).edges := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzu | hzw
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzu
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      have hGux := (mem_neighborFinset G u x).mp hx2.2
      obtain ⟨hco, hne⟩ := branchPartner_coTree hStarG hT huv hwv hx2.1 hx1.1 hGux
      exact ⟨hco, he_uw ▸ hne, s(u, hT.treeParent v u), hpath_u,
        branchPartner_hits hT huv⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzw
      have hy1 := Finset.mem_erase.mp hy
      have hy2 := Finset.mem_erase.mp hy1.2
      have hGwy := (mem_neighborFinset G w y).mp hy2.2
      obtain ⟨hco, hne⟩ := branchPartner_coTree hStarG hT hwv huv hy2.1 hy1.1 hGwy
      exact ⟨hco, fun hEq ↦ hne (hEq.trans (he_uw ▸ Sym2.eq_swap)),
        s(w, hT.treeParent v w), hpath_w, branchPartner_hits hT hwv⟩
  rw [← hNu_card, ← hNw_card, ← Finset.card_union_of_disjoint hdj_E, ← card_cycleIntersectingSet,
    ← Fintype.card_coe (Eu ∪ Ew), ← Fintype.card_coe _]
  refine Fintype.card_le_of_injective
    (fun z ↦ ⟨treeCycleOfEdge hTG hT (hmem_E z.1 z.2).1, ?_⟩)
    (fun z₁ z₂ hEq ↦ Subtype.ext <|
      (treeCycleOfEdge_inj hTG hT (hmem_E z₁.1 z₁.2).1 (hmem_E z₂.1 z₂.2).1).mp
        (Subtype.ext_iff.mp hEq))
  obtain ⟨hco, hne, f, hf1, hf2⟩ := hmem_E z.1 z.2
  refine mem_cycleIntersectingSet_iff.mpr ⟨treeCycleOfEdge_mem_treeCycles hTG hT hco, ?_⟩
  rw [cycleIntersectsIndicator_eq_one_iff]
  refine ⟨⟨f,
    (mem_edges_treeCycleOfEdge_iff hTG hT (mem_coTree_of_isInterbranch he)).mpr (.inr hf1),
    (mem_edges_treeCycleOfEdge_iff hTG hT hco).mpr (.inr hf2),
    (hT.uniquePath u w).edges_subset_edgeSet hf1⟩, ?_⟩
  rw [Ne, treeCycleOfEdge_inj]
  exact hne.symm

private lemma deleteEdges_insert_eq {G : SimpleGraph V} (e : Sym2 V) (Δ : Set (Sym2 V)) :
    G.deleteEdges (insert e Δ) = (G.deleteEdges Δ).deleteEdges {e} := by
  ext x y; simp only [deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma deleteEdges_interbranch_subset_lt [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) (S : Finset (Sym2 V)) :
    ∀ {G : SimpleGraph V}, starGraph v ≤ G → T ≤ G →
      (∀ e ∈ S, e ∈ (G.coTree T).edgeSet ∧
        ¬ hT.IsAncestor v e.out.1 e.out.2 ∧ ¬ hT.IsAncestor v e.out.2 e.out.1) →
      treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v) →
      treeIntersectionNumber (G.deleteEdges (S : Set (Sym2 V))) T <
        treeIntersectionNumber (G.deleteEdges (S : Set (Sym2 V))) (starGraph v) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro G _ _ _ hlt; simpa using hlt
  | @insert e S heS ih =>
    intro G hStarG hTG hS hlt
    have hS' : ∀ f ∈ S, f ∈ (G.coTree T).edgeSet ∧
        ¬ hT.IsAncestor v f.out.1 f.out.2 ∧ ¬ hT.IsAncestor v f.out.2 f.out.1 :=
      fun f hf ↦ hS f (Finset.mem_insert_of_mem hf)
    have hlt₁ := ih hStarG hTG hS' hlt
    let G₁ := G.deleteEdges (S : Set (Sym2 V))
    change treeIntersectionNumber G₁ T < treeIntersectionNumber G₁ (starGraph v) at hlt₁
    have hvS : ∀ f ∈ (S : Set (Sym2 V)), v ∉ f := fun f hf hvf ↦ by
      obtain ⟨_, h1, h2⟩ := hS' f hf
      conv at hvf => rw [← f.mk_fst_out_snd_out]
      rcases Sym2.mem_iff.mp hvf with rfl | rfl
      · exact h1 (hT.isAncestor_root _ _)
      · exact h2 (hT.isAncestor_root _ _)
    have hStarG₁ : starGraph v ≤ G₁ := le_deleteEdges_starGraph hStarG hvS
    have hTG₁ : T ≤ G₁ := le_deleteEdges_of_disjoint hTG <|
      Set.disjoint_left.mpr fun f hf hT' ↦ by
        have h1 := (hS' f hf).1
        rw [edgeSet_coTree] at h1
        exact h1.2 hT'
    obtain ⟨heG, hn1, hn2⟩ := hS e (Finset.mem_insert_self e S)
    have he₁ : e ∈ (G₁.coTree T).edgeSet := by
      rw [edgeSet_coTree_deleteEdges]
      exact ⟨heG, heS⟩
    have hib₁ : IsInterbranchCycleEdge hTG₁ hT v e :=
      (isInterbranchCycleEdge_iff_not_isAncestor hTG₁ hT v e).mpr ⟨he₁, hn1, hn2⟩
    have hrT := treeIntersectionNumber_deleteEdges_singleton_add hTG₁ hT he₁
    have hrS := treeIntersectionNumber_deleteEdges_singleton_add hStarG₁ (isTree_starGraph v)
      (mem_coTree_starGraph_of_isInterbranch hib₁)
    have hle := cycleIntersectionNumber_starGraph_le_of_isInterbranch hStarG₁ hTG₁ hT hib₁
    rw [Finset.coe_insert, deleteEdges_insert_eq]
    change treeIntersectionNumber (G₁.deleteEdges {e}) T <
      treeIntersectionNumber (G₁.deleteEdges {e}) (starGraph v)
    omega

/-- **Interbranch Edge-Removal Reduction (`\label{lemma:reduction1}`, `main.tex:1226-1254`)**:
removing all interbranch cycle-edges `interbranchCycleEdges G T hTG hT v` preserves strict
counterexample inequality `treeIntersectionNumber _ T < treeIntersectionNumber _ (starGraph v)`. -/
theorem treeIntersectionNumber_deleteEdges_interbranch_lt [Fintype V] {G T : SimpleGraph V}
    {v : V} (hStarG : starGraph v ≤ G) (hTG : T ≤ G) (hT : T.IsTree)
    (hlt : treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v)) :
    treeIntersectionNumber (G.deleteEdges (interbranchCycleEdges G T hTG hT v)) T <
      treeIntersectionNumber (G.deleteEdges (interbranchCycleEdges G T hTG hT v))
        (starGraph v) :=
  deleteEdges_interbranch_subset_lt hT v (interbranchCycleEdges G T hTG hT v) hStarG hTG
    (fun e he ↦ (isInterbranchCycleEdge_iff_not_isAncestor hTG hT v e).mp
      (mem_interbranchCycleEdges_iff.mp he))
    hlt

/-- `IsStar` formulation of `treeIntersectionNumber_deleteEdges_interbranch_lt`. -/
theorem treeIntersectionNumber_deleteEdges_interbranch_lt_of_isStar [Fintype V]
    {G T_s T : SimpleGraph V} {v : V} (hTsG : T_s ≤ G) (hstar : T_s = starGraph v)
    (hTG : T ≤ G) (hT : T.IsTree)
    (hlt : treeIntersectionNumber G T < treeIntersectionNumber G T_s) :
    treeIntersectionNumber (G.deleteEdges (interbranchCycleEdges G T hTG hT v)) T <
      treeIntersectionNumber (G.deleteEdges (interbranchCycleEdges G T hTG hT v)) T_s := by
  subst hstar; exact treeIntersectionNumber_deleteEdges_interbranch_lt hTsG hTG hT hlt

/-- After deleting `interbranchCycleEdges G T hTG hT v`, no interbranch cycle-edges remain. -/
theorem interbranchCycleEdges_deleteEdges_interbranch_eq_empty [Fintype V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) (v : V)
    (hTG' : T ≤ G.deleteEdges (interbranchCycleEdges G T hTG hT v) :=
      le_deleteEdges_of_disjoint hTG (disjoint_interbranchCycleEdges_tree G T hTG hT v)) :
    interbranchCycleEdges (G.deleteEdges (interbranchCycleEdges G T hTG hT v)) T hTG' hT v = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨he_co, hn1, hn2⟩ := (isInterbranchCycleEdge_iff_not_isAncestor hTG' hT v e).mp
    (mem_interbranchCycleEdges_iff.mp he)
  rw [edgeSet_coTree_deleteEdges] at he_co
  exact he_co.2 (mem_interbranchCycleEdges_iff.mpr
    ((isInterbranchCycleEdge_iff_not_isAncestor hTG hT v e).mpr ⟨he_co.1, hn1, hn2⟩))

end InterbranchReduction

end Papers.arxiv_2102_13193

end
