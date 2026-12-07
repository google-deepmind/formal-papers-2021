module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Papers.arxiv_2111_07845.CycleDecomposition
public import Papers.arxiv_2111_07845.LowerBoundDefs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.LowerBoundEdge
import Papers.arxiv_2111_07845.ZeroForcingCycles

/-!
# Odd Unicyclic Rooted Cycle Branches and Technical Reduction Lemmas

Formalizes the odd unicyclic graph predicate, the decomposition into rooted cycle-branch trees
`T_u` along the unique cycle, the classification of cycle branches into trivial branches, rooted
paths, and rooted trees, the branch terminal degree `ℓ_u`, and the incident pendant-path edge
deletion and cycle-resolution lemmas from Section 4.2 of Bousquet, Deschamps, Parreau, and Pelayo,
*Metric dimension on sparse graphs and its applications to zero forcing sets* (`arXiv:2111.07845v2`,
`main.tex`).

## Main declarations

* `IsOddUnicyclic`, `isOddUnicyclic_iff_exists`, `IsOddUnicyclic.existsUnique_simpleCycle`: odd
  unicyclic graphs and existence/uniqueness of the odd simple cycle.
* `cycleBranchSet`, `cycleBranchGraph`, `isTree_cycleBranchGraph`, `dist_cycleBranchGraph_eq`:
  rooted cycle-branch vertex sets and induced trees `T_u`.
* `IsTrivialCycleBranch`, `IsRootedPathBranch`, `IsRootedTreeBranch`, `cycleBranchTermDeg`:
  classification of cycle branches and branch terminal degree `ℓ_u`.
* `exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_cycleBranchTermDeg`:
  incident cycle-edge deletion preserving `Z(G-e) ≤ Z(G)` when `ℓ_u ≥ 1`.
* `isOddUnicyclic_resolves_cycleVerts_of_not_subset_branch`: cycle resolution by sets not
  contained in a single branch `T_u`.

## Source correspondence

* `main.tex` lines 819–822: `IsOddUnicyclic`, `cycleBranchSet`,
  `cycleBranchGraph`, `IsTrivialCycleBranch`, `IsRootedPathBranch`, `IsRootedTreeBranch`,
  `cycleBranchTermDeg`.
* `` (`main.tex` lines 824–831):
  `exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_cycleBranchTermDeg`.
* `` (`main.tex` lines 833–840):
  `isOddUnicyclic_resolves_cycleVerts_of_not_subset_branch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Odd Unicyclic Graphs and Unique Simple Cycles -/

section OddUnicyclicDefs

variable {V : Type*} [Fintype V]

/-- Any two simple cycles in a finite unicyclic graph coincide. -/
theorem IsUnicyclic.simpleCycle_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ₁ γ₂ : G.SimpleCycle) : γ₁ = γ₂ := by
  obtain ⟨γ₀, -, huniq⟩ := hG.existsUnique_simpleCycle
  exact (huniq γ₁ trivial).trans (huniq γ₂ trivial).symm

/-- Every finite unicyclic graph possesses at least one simple cycle. -/
theorem IsUnicyclic.nonempty_simpleCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Nonempty G.SimpleCycle :=
  let ⟨γ₀, _, _⟩ := hG.existsUnique_simpleCycle
  ⟨γ₀⟩

/-- A finite simple graph `G` is *odd unicyclic* if it is unicyclic and every simple cycle of `G`
has odd length. -/
def IsOddUnicyclic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsUnicyclic ∧ ∀ γ : G.SimpleCycle, Odd γ.length

/-- Definitional expansion of `IsOddUnicyclic`. -/
theorem isOddUnicyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsOddUnicyclic G ↔ G.IsUnicyclic ∧ ∀ γ : G.SimpleCycle, Odd γ.length := by rfl

@[simp] theorem isOddUnicyclic_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsOddUnicyclic G ↔ G.IsUnicyclic ∧ ∀ γ : G.SimpleCycle, Odd γ.length := by rfl

/-- An odd unicyclic graph is unicyclic. -/
theorem IsOddUnicyclic.isUnicyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) : G.IsUnicyclic := hG.1

/-- Any simple cycle of an odd unicyclic graph has odd length. -/
theorem IsOddUnicyclic.odd_length {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) : Odd γ.length := hG.2 γ

/-- Equivalence of `IsOddUnicyclic` with existence of an odd simple cycle in a unicyclic graph. -/
theorem isOddUnicyclic_iff_exists {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsOddUnicyclic G ↔ G.IsUnicyclic ∧ ∃ γ : G.SimpleCycle, Odd γ.length := by
  refine ⟨fun ⟨hG, hall⟩ ↦ ?_, fun ⟨hG, γ₀, hodd⟩ ↦ ⟨hG, fun γ ↦ ?_⟩⟩
  · obtain ⟨γ₀⟩ := IsUnicyclic.nonempty_simpleCycle hG; exact ⟨hG, γ₀, hall γ₀⟩
  · exact IsUnicyclic.simpleCycle_eq hG γ γ₀ ▸ hodd

/-- Every odd unicyclic graph admits a unique (odd) simple cycle. -/
theorem IsOddUnicyclic.existsUnique_simpleCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) : ∃! γ : G.SimpleCycle, Odd γ.length := by
  obtain ⟨γ₀, -, huniq⟩ := hG.1.existsUnique_simpleCycle
  exact ⟨γ₀, hG.2 γ₀, fun γ _ ↦ huniq γ trivial⟩

end OddUnicyclicDefs

/-! ### 2. Rooted Cycle Branches and Induced Branch Trees -/

section CycleBranches

variable {V : Type*} {G : SimpleGraph V}
  (hG : G.Connected) (γ : G.SimpleCycle)
  (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
    ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)

section BasicBranchAPI

include hG γ hdisj

/-- The vertex set `V(T_u)` of the connected component of `u` in `G \ γ.edges`, consisting of
all vertices whose `cycleRoot` along `γ` equals `u`. -/
def cycleBranchSet (u : V) : Set V := {x : V | cycleRoot hG γ hdisj x = u}

/-- Definitional expansion of `cycleBranchSet`. -/
theorem cycleBranchSet_def (u : V) :
    cycleBranchSet hG γ hdisj u = {x : V | cycleRoot hG γ hdisj x = u} := by rfl

@[simp] theorem mem_cycleBranchSet_iff (u x : V) :
    x ∈ cycleBranchSet hG γ hdisj u ↔ cycleRoot hG γ hdisj x = u := by rfl

/-- Every vertex `u ∈ cycleVerts γ` belongs to its own branch `cycleBranchSet`. -/
theorem self_mem_cycleBranchSet {u : V} (hu : u ∈ cycleVerts γ) :
    u ∈ cycleBranchSet hG γ hdisj u := cycleRoot_of_mem_cycleVerts hG γ hdisj hu

/-- Every vertex `x : V` belongs to the `cycleBranchSet` of its `cycleRoot`. -/
theorem mem_cycleBranchSet_cycleRoot (x : V) :
    x ∈ cycleBranchSet hG γ hdisj (cycleRoot hG γ hdisj x) := by rfl

/-- For `u ∈ cycleVerts γ`, `x ∈ cycleBranchSet hG γ hdisj u` iff `x` is reachable from `u` in
`G \ γ.edges`. -/
theorem mem_cycleBranchSet_iff_reachable {u : V} (hu : u ∈ cycleVerts γ) {x : V} :
    x ∈ cycleBranchSet hG γ hdisj u ↔
      (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u :=
  ⟨fun hx ↦ hx ▸ reachable_deleteEdges_cycleRoot hG γ hdisj x,
    cycleRoot_eq_of_reachable hG γ hdisj hu⟩

/-- The only vertex of `cycleVerts γ` inside `cycleBranchSet hG γ hdisj u` is `u` itself. -/
theorem eq_of_mem_cycleBranchSet_of_mem_cycleVerts {u x : V}
    (hx : x ∈ cycleBranchSet hG γ hdisj u) (hxc : x ∈ cycleVerts γ) : x = u :=
  (cycleRoot_of_mem_cycleVerts hG γ hdisj hxc).symm.trans hx

/-- Distinct roots have disjoint `cycleBranchSet`s. -/
theorem disjoint_cycleBranchSet_of_ne {u v : V} (huv : u ≠ v) :
    Disjoint (cycleBranchSet hG γ hdisj u) (cycleBranchSet hG γ hdisj v) :=
  Set.disjoint_left.mpr fun _ hxu hxv ↦ huv (hxu.symm.trans hxv)

/-- No edge of `γ` has both endpoints in a single `cycleBranchSet`. -/
theorem adj_notMem_cycle_edges_of_mem_cycleBranchSet {u x y : V}
    (hx : x ∈ cycleBranchSet hG γ hdisj u) (hy : y ∈ cycleBranchSet hG γ hdisj u)
    (hadj : G.Adj x y) : s(x, y) ∉ γ.edges := fun he ↦
  hadj.ne ((eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG γ hdisj hx
    (mem_cycleVerts_of_mem_edges γ he)).trans
    (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG γ hdisj hy
      (mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ he))).symm)

/-- Every neighbor in `G` of a non-root vertex `x ∈ cycleBranchSet hG γ hdisj u` (`x ≠ u`) also
lies in `cycleBranchSet hG γ hdisj u`. -/
theorem adj_mem_cycleBranchSet_of_ne {u x y : V}
    (hu : u ∈ cycleVerts γ) (hx : x ∈ cycleBranchSet hG γ hdisj u) (hxu : x ≠ u)
    (hadj : G.Adj x y) : y ∈ cycleBranchSet hG γ hdisj u := by
  have hne_edge : s(x, y) ∉ (γ.edges : Set (Sym2 V)) := fun hm ↦
    hxu (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG γ hdisj hx
      (mem_cycleVerts_of_mem_edges γ (Finset.mem_coe.mp hm)))
  exact (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mpr
    ((Adj.reachable (deleteEdges_adj.mpr ⟨hadj.symm, Sym2.eq_swap ▸ hne_edge⟩)).trans
      ((mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp hx))

/-- For any vertex `x : V` and any cycle vertex `w ∈ cycleVerts γ`, the distance from `x` to `w`
decomposes through `cycleRoot hG γ hdisj x`. -/
theorem dist_eq_add_cycleRoot_of_mem_cycleVerts (x : V) {w : V} (hw : w ∈ cycleVerts γ) :
    G.dist x w = G.dist x (cycleRoot hG γ hdisj x) + G.dist (cycleRoot hG γ hdisj x) w := by
  by_cases hxw : cycleRoot hG γ hdisj x = w
  · simp [hxw]
  · simpa using dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj
      (cycleRoot_mem_cycleVerts hG γ hdisj x) hw hxw
      (reachable_deleteEdges_cycleRoot hG γ hdisj x) .rfl

/-- Distance from a vertex `α ∈ cycleBranchSet hG γ hdisj u` (`u ∈ cycleVerts γ`) to a vertex
`x ∉ cycleBranchSet hG γ hdisj u` decomposes through `u`. -/
theorem dist_eq_add_of_mem_cycleBranchSet_of_notMem {u α x : V} (hu : u ∈ cycleVerts γ)
    (hα : α ∈ cycleBranchSet hG γ hdisj u) (hx : x ∉ cycleBranchSet hG γ hdisj u) :
    G.dist α x = G.dist α u + G.dist u x := by
  have h1 := dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj hu
    (cycleRoot_mem_cycleVerts hG γ hdisj x) (Ne.symm hx)
    ((mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp hα)
    (reachable_deleteEdges_cycleRoot hG γ hdisj x)
  have h2 := dist_eq_add_cycleRoot_of_mem_cycleVerts hG γ hdisj x hu
  rw [SimpleGraph.dist_comm (u := u) (v := x), h2,
    SimpleGraph.dist_comm (u := x) (v := cycleRoot hG γ hdisj x),
    SimpleGraph.dist_comm (u := cycleRoot hG γ hdisj x) (v := u), h1]
  omega

/-- The rooted branch subgraph `T_u` induced by `G` on `cycleBranchSet hG γ hdisj u`. -/
def cycleBranchGraph (u : V) : SimpleGraph (cycleBranchSet hG γ hdisj u) :=
  G.induce (cycleBranchSet hG γ hdisj u)

/-- Definitional expansion of `cycleBranchGraph`. -/
theorem cycleBranchGraph_def (u : V) :
    cycleBranchGraph hG γ hdisj u = G.induce (cycleBranchSet hG γ hdisj u) := by rfl

@[simp] theorem cycleBranchGraph_adj {u : V} (a b : cycleBranchSet hG γ hdisj u) :
    (cycleBranchGraph hG γ hdisj u).Adj a b ↔ G.Adj a.1 b.1 := by rfl

private lemma lift_walk_deleteEdges_to_cycleBranchGraph {u : V} (hu : u ∈ cycleVerts γ) :
    ∀ {x y : V} (p : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk x y)
      (hx : x ∈ cycleBranchSet hG γ hdisj u) (hy : y ∈ cycleBranchSet hG γ hdisj u),
      ∃ q : (cycleBranchGraph hG γ hdisj u).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length
  | _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons (v := z) hadj p', hx, hy => by
    have hz : z ∈ cycleBranchSet hG γ hdisj u :=
      (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mpr
        ((Adj.reachable hadj.symm).trans ((mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp hx))
    obtain ⟨q', hlen⟩ := lift_walk_deleteEdges_to_cycleBranchGraph hu p' hz hy
    have hadj' : (cycleBranchGraph hG γ hdisj u).Adj ⟨_, hx⟩ ⟨z, hz⟩ :=
      (deleteEdges_adj.mp hadj).1
    exact ⟨.cons hadj' q', by simp [hlen]⟩

/-- For `u ∈ cycleVerts γ`, the branch graph `cycleBranchGraph hG γ hdisj u` is connected. -/
theorem connected_cycleBranchGraph {u : V} (hu : u ∈ cycleVerts γ) :
    (cycleBranchGraph hG γ hdisj u).Connected := by
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩⟩ }
  have ha := (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp a.2
  have hb := (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp b.2
  obtain ⟨p⟩ := ha.trans hb.symm
  obtain ⟨q, -⟩ := lift_walk_deleteEdges_to_cycleBranchGraph hG γ hdisj hu p a.2 b.2
  exact q.reachable

/-- For `u ∈ cycleVerts γ`, `cycleBranchGraph hG γ hdisj u` is an isometric subgraph of `G`. -/
theorem dist_cycleBranchGraph_eq {u : V} (hu : u ∈ cycleVerts γ)
    (a b : cycleBranchSet hG γ hdisj u) :
    (cycleBranchGraph hG γ hdisj u).dist a b = G.dist a.1 b.1 := by
  have ha := (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp a.2
  have hb := (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mp b.2
  apply le_antisymm
  · obtain ⟨p, -, hplen⟩ := (ha.trans hb.symm).exists_path_of_dist
    obtain ⟨q, hqlen⟩ := lift_walk_deleteEdges_to_cycleBranchGraph hG γ hdisj hu p a.2 b.2
    exact (dist_le q).trans_eq
      (hqlen.trans (hplen.trans (dist_deleteEdges_cycle_eq_of_reachable hdisj hu ha hb)))
  · obtain ⟨q, -, hqlen⟩ := (connected_cycleBranchGraph hG γ hdisj hu a b).exists_path_of_dist
    exact (dist_le (q.map (Embedding.induce _).toHom)).trans_eq ((Walk.length_map _ _).trans hqlen)

/-- Along any branch `cycleBranchSet hG γ hdisj u` (`u ∈ cycleVerts γ`), for every `x` in the
branch and every `d ≤ G.dist u x`, there exists `z` in the branch with `G.dist u z = d`. -/
theorem exists_mem_cycleBranchSet_dist_eq {u x : V} (hu : u ∈ cycleVerts γ)
    (hx : x ∈ cycleBranchSet hG γ hdisj u) {d : ℕ} (hd : d ≤ G.dist u x) :
    ∃ z ∈ cycleBranchSet hG γ hdisj u, G.dist u z = d := by
  let u' : cycleBranchSet hG γ hdisj u := ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩
  let x' : cycleBranchSet hG γ hdisj u := ⟨x, hx⟩
  have hconn := connected_cycleBranchGraph hG γ hdisj hu
  obtain ⟨p, -, hplen⟩ := (hconn u' x').exists_path_of_dist
  have hplen_G : p.length = G.dist u x :=
    hplen.trans (dist_cycleBranchGraph_eq hG γ hdisj hu u' x')
  let z' := p.getVert d
  refine ⟨z'.1, z'.2, ?_⟩
  rw [← dist_cycleBranchGraph_eq hG γ hdisj hu u' z']
  have h1 : (cycleBranchGraph hG γ hdisj u).dist u' z' ≤ d :=
    (dist_le (p.take d)).trans_eq (by rw [Walk.take_length, Nat.min_eq_left (hplen_G ▸ hd)])
  have h2 : (cycleBranchGraph hG γ hdisj u).dist z' x' ≤ p.length - d :=
    (dist_le (p.drop d)).trans_eq (Walk.drop_length p d)
  have htri : (cycleBranchGraph hG γ hdisj u).dist u' x' ≤
      (cycleBranchGraph hG γ hdisj u).dist u' z' + (cycleBranchGraph hG γ hdisj u).dist z' x' :=
    hconn.dist_triangle
  omega

/-- Every walk in `cycleBranchGraph hG γ hdisj u` maps to a walk in `G \ γ.edges` of the same
support. -/
theorem map_cycleBranchGraph_walk_deleteEdges {u : V}
    {a b : cycleBranchSet hG γ hdisj u} (p : (cycleBranchGraph hG γ hdisj u).Walk a b) :
    ∃ q : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk a.1 b.1,
      q.support = p.support.map Subtype.val := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hadj p' ih =>
    obtain ⟨q', hq'⟩ := ih
    have hadjG : G.Adj x.1 y.1 := (cycleBranchGraph_adj hG γ hdisj x y).mp hadj
    have hnot : s(x.1, y.1) ∉ (γ.edges : Set (Sym2 V)) := fun hm ↦
      adj_notMem_cycle_edges_of_mem_cycleBranchSet hG γ hdisj x.2 y.2 hadjG (Finset.mem_coe.mp hm)
    refine ⟨.cons (deleteEdges_adj.mpr ⟨hadjG, hnot⟩) q', ?_⟩
    simp [hq']

end BasicBranchAPI

/-- In a finite unicyclic graph `G`, every branch `cycleBranchGraph` rooted at `u ∈ cycleVerts γ`
is a tree. -/
theorem isTree_cycleBranchGraph [Fintype V] [DecidableRel G.Adj]
    (hG_uni : G.IsUnicyclic) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) {u : V} (hu : u ∈ cycleVerts γ) :
    (cycleBranchGraph hG_uni.1 γ hdisj u).IsTree := by
  refine ⟨connected_cycleBranchGraph hG_uni.1 γ hdisj hu, fun a c hc ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ : γ.edges.Nonempty := Finset.card_pos.mp
    (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  have hTree := hG_uni.deleteEdge_isTree_of_mem he₀
  let hhom : cycleBranchGraph hG_uni.1 γ hdisj u →g G.deleteEdges {e₀} :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy ↦ deleteEdges_adj.mpr ⟨hxy, fun hm ↦
        adj_notMem_cycle_edges_of_mem_cycleBranchSet hG_uni.1 γ hdisj x.2 y.2 hxy
          ((Set.mem_singleton_iff.mp hm) ▸ he₀)⟩ }
  exact hTree.isAcyclic (c.map hhom) (hc.map (f := hhom) Subtype.val_injective)

/-- For a non-root vertex `x ∈ cycleBranchSet hG γ hdisj u` (`x ≠ u`), its neighbor-set
cardinality in `cycleBranchGraph` equals `G.degree x`. -/
theorem ncard_neighborSet_cycleBranchGraph_of_ne [Fintype V] [DecidableRel G.Adj]
    {u x : V} (hu : u ∈ cycleVerts γ) (hx : x ∈ cycleBranchSet hG γ hdisj u) (hxu : x ≠ u) :
    ((cycleBranchGraph hG γ hdisj u).neighborSet ⟨x, hx⟩).ncard = G.degree x := by
  have himg : Subtype.val '' ((cycleBranchGraph hG γ hdisj u).neighborSet ⟨x, hx⟩) =
      G.neighborSet x := by
    ext y
    refine ⟨fun ⟨⟨z, _⟩, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ?_⟩
    exact ⟨⟨y, adj_mem_cycleBranchSet_of_ne hG γ hdisj hu hx hxu hy⟩, hy, rfl⟩
  rw [← ncard_neighborSet, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- For a root vertex `u ∈ cycleVerts γ`, `G.degree u` equals `2` plus its neighbor-set
cardinality in `cycleBranchGraph hG γ hdisj u`. -/
theorem degree_root_eq_ncard_neighborSet_add_two [Fintype V] [DecidableRel G.Adj]
    {u : V} (hu : u ∈ cycleVerts γ) :
    G.degree u = ((cycleBranchGraph hG γ hdisj u).neighborSet
      ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩).ncard + 2 := by
  classical
  let u' : cycleBranchSet hG γ hdisj u := ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩
  have hcard : (γ.edges.filter fun e ↦ u ∈ e).card = 2 :=
    γ.card_edges_incident_of_mem ((mem_cycleVerts_iff γ u).mp hu)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (hcard ▸ Nat.one_lt_two)
  have heq_pair : γ.edges.filter (fun e ↦ u ∈ e) = {e₁, e₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [hcard, Finset.card_pair hne]
  rw [Finset.mem_filter] at he₁ he₂
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp he₁.2
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp he₂.2
  have huw₁ : u ≠ w₁ := fun h ↦ γ.not_isDiag_of_mem_edges he₁.1 (Sym2.mk_isDiag_iff.mpr h)
  have huw₂ : u ≠ w₂ := fun h ↦ γ.not_isDiag_of_mem_edges he₂.1 (Sym2.mk_isDiag_iff.mpr h)
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hne (congrArg (fun x ↦ s(u, x)) h)
  have hsdiff : G.neighborSet u \ cycleBranchSet hG γ hdisj u = {w₁, w₂} := by
    ext w; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hadj, hnot⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hmem_c : s(u, w) ∈ γ.edges := by_contra fun hn ↦ hnot <|
        (mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mpr <| Adj.reachable <|
          deleteEdges_adj.mpr ⟨hadj.symm, Sym2.eq_swap ▸ Finset.mem_coe.not.mpr hn⟩
      have hfilt : s(u, w) ∈ γ.edges.filter (fun e ↦ u ∈ e) :=
        Finset.mem_filter.mpr ⟨hmem_c, Sym2.mem_mk_left u w⟩
      rw [heq_pair, Finset.mem_insert, Finset.mem_singleton] at hfilt
      rcases hfilt with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact (huw₁ rfl).elim
      · rcases Sym2.eq_iff.mp h2 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact (huw₂ rfl).elim
    · rcases hw with rfl | rfl
      · exact ⟨γ.edges_subset_edgeSet he₁.1, fun hm ↦ huw₁
          (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG γ hdisj hm
            (mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ he₁.1))).symm⟩
      · exact ⟨γ.edges_subset_edgeSet he₂.1, fun hm ↦ huw₂
          (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG γ hdisj hm
            (mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ he₂.1))).symm⟩
  have hinter : G.neighborSet u ∩ cycleBranchSet hG γ hdisj u =
      Subtype.val '' ((cycleBranchGraph hG γ hdisj u).neighborSet u') := by
    ext w
    exact ⟨fun ⟨hadj, hw⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩, fun ⟨⟨z, hz⟩, hadj, hzw⟩ ↦ hzw ▸ ⟨hadj, hz⟩⟩
  have hunion : G.neighborSet u =
      (G.neighborSet u ∩ cycleBranchSet hG γ hdisj u) ∪
        (G.neighborSet u \ cycleBranchSet hG γ hdisj u) :=
    (Set.inter_union_sdiff _ _).symm
  rw [← ncard_neighborSet, hunion, Set.ncard_union_eq disjoint_inf_sdiff
    (Set.toFinite _) (Set.toFinite _), hinter, hsdiff,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_pair hw₁₂]

end CycleBranches

/-! ### 3. Classification of Rooted Cycle Branches and Branch Terminal Degree -/

section BranchClassification

variable {V : Type*} {G : SimpleGraph V}
  (hG : G.Connected) (γ : G.SimpleCycle)
  (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
    ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)

/-- The rooted cycle branch `T_u` is *trivial* if `V(T_u) = {u}`. -/
def IsTrivialCycleBranch (u : V) : Prop :=
  cycleBranchSet hG γ hdisj u = {u}

/-- Definitional expansion of `IsTrivialCycleBranch`. -/
theorem isTrivialCycleBranch_def (u : V) :
    IsTrivialCycleBranch hG γ hdisj u ↔ cycleBranchSet hG γ hdisj u = {u} := by rfl

@[simp] theorem isTrivialCycleBranch_iff (u : V) :
    IsTrivialCycleBranch hG γ hdisj u ↔ cycleBranchSet hG γ hdisj u = {u} := by rfl

/-- For `u ∈ cycleVerts γ` in a finite graph, `T_u` is trivial iff `G.degree u = 2`. -/
theorem isTrivialCycleBranch_iff_degree_eq_two [Fintype V] [DecidableRel G.Adj]
    {u : V} (hu : u ∈ cycleVerts γ) :
    IsTrivialCycleBranch hG γ hdisj u ↔ G.degree u = 2 := by
  rw [isTrivialCycleBranch_iff]
  let u' : cycleBranchSet hG γ hdisj u := ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩
  have hdeg := degree_root_eq_ncard_neighborSet_add_two hG γ hdisj hu
  change G.degree u = ((cycleBranchGraph hG γ hdisj u).neighborSet u').ncard + 2 at hdeg
  rw [hdeg]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hemp : (cycleBranchGraph hG γ hdisj u).neighborSet u' = ∅ := by
      ext ⟨w, hw⟩; simp only [mem_neighborSet, cycleBranchGraph_adj, Set.mem_empty_iff_false,
        iff_false]
      exact fun hadj ↦ hadj.ne (Set.mem_singleton_iff.mp (h ▸ hw)).symm
    rw [hemp, Set.ncard_empty, zero_add]
  · have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp
      (show ((cycleBranchGraph hG γ hdisj u).neighborSet u').ncard = 0 by omega)
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr u'.2)
    by_contra hxu
    obtain ⟨p, -⟩ := (connected_cycleBranchGraph hG γ hdisj hu u' ⟨x, hx⟩).exists_isPath
    have hw : p.snd ∈ (cycleBranchGraph hG γ hdisj u).neighborSet u' :=
      p.adj_snd (Walk.not_nil_of_ne (Subtype.coe_ne_coe.mp (Ne.symm hxu)))
    rw [hemp] at hw; exact hw

/-- The rooted cycle branch `T_u` is a *rooted path* if `T_u` is a path graph with `u` at an
extremity (having at most `1` neighbor in `T_u`; note that trivial branches are rooted paths). -/
def IsRootedPathBranch (u : V) : Prop :=
  IsPathGraph (cycleBranchGraph hG γ hdisj u) ∧
    ∀ hu : u ∈ cycleBranchSet hG γ hdisj u,
      ((cycleBranchGraph hG γ hdisj u).neighborSet ⟨u, hu⟩).ncard ≤ 1

/-- Definitional expansion of `IsRootedPathBranch`. -/
theorem isRootedPathBranch_def (u : V) :
    IsRootedPathBranch hG γ hdisj u ↔
      IsPathGraph (cycleBranchGraph hG γ hdisj u) ∧
        ∀ hu : u ∈ cycleBranchSet hG γ hdisj u,
          ((cycleBranchGraph hG γ hdisj u).neighborSet ⟨u, hu⟩).ncard ≤ 1 := by rfl

/-- Every trivial cycle branch `T_u = {u}` is a rooted path branch. -/
theorem IsTrivialCycleBranch.isRootedPathBranch {u : V}
    (htriv : IsTrivialCycleBranch hG γ hdisj u) : IsRootedPathBranch hG γ hdisj u := by
  rw [isTrivialCycleBranch_iff] at htriv
  have hu_mem : u ∈ cycleBranchSet hG γ hdisj u := htriv ▸ Set.mem_singleton u
  have h_eq : ∀ x : cycleBranchSet hG γ hdisj u, x.1 = u := fun x ↦
    Set.mem_singleton_iff.mp (htriv ▸ x.2)
  refine ⟨isPathGraph_iff.mpr ⟨1, le_rfl, ⟨{
    toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩, invFun := fun _ ↦ ⟨u, hu_mem⟩,
    left_inv := fun x ↦ Subtype.ext (h_eq x).symm,
    right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (Nat.lt_one_iff.mp hk).symm,
    map_rel_iff' := fun {a b} ↦ by
      have hab : a = b := Subtype.ext ((h_eq a).trans (h_eq b).symm); subst hab; simp }⟩⟩,
    fun hu ↦ ?_⟩
  have hemp : (cycleBranchGraph hG γ hdisj u).neighborSet ⟨u, hu⟩ = ∅ := by
    ext w; simp only [mem_neighborSet, cycleBranchGraph_adj, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ hadj.ne (h_eq w).symm
  rw [hemp, Set.ncard_empty]; exact Nat.zero_le 1

/-- In a finite unicyclic graph `G`, for `u ∈ cycleVerts γ`, `IsRootedPathBranch` holds iff
`G.degree u ≤ 3` and every non-root vertex in `cycleBranchSet` has degree `≤ 2` in `G`. -/
theorem isRootedPathBranch_iff_degree [Fintype V] [DecidableRel G.Adj]
    (hG_uni : G.IsUnicyclic) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) {u : V} (hu : u ∈ cycleVerts γ) :
    IsRootedPathBranch hG_uni.1 γ hdisj u ↔
      G.degree u ≤ 3 ∧ ∀ w ∈ cycleBranchSet hG_uni.1 γ hdisj u, w ≠ u → G.degree w ≤ 2 := by
  classical
  let _ : Fintype (cycleBranchSet hG_uni.1 γ hdisj u) := Fintype.ofFinite _
  have hTree := isTree_cycleBranchGraph hG_uni γ hdisj hu
  have hu_mem := self_mem_cycleBranchSet hG_uni.1 γ hdisj hu
  have hdeg_u := degree_root_eq_ncard_neighborSet_add_two hG_uni.1 γ hdisj hu
  rw [isRootedPathBranch_def, isPathGraph_iff_connected_deg_le_two_of_isAcyclic hTree.isAcyclic]
  refine ⟨fun ⟨⟨_, hall⟩, hroot⟩ ↦ ⟨by have := hroot hu_mem; omega, fun w hw hwu ↦ ?_⟩,
    fun ⟨hu3, hall⟩ ↦ ⟨⟨hTree.connected, fun ⟨w, hw⟩ ↦ ?_⟩, fun _ ↦ by omega⟩⟩
  · rw [← ncard_neighborSet_cycleBranchGraph_of_ne hG_uni.1 γ hdisj hu hw hwu, ncard_neighborSet]
    exact hall ⟨w, hw⟩
  · by_cases hwu : w = u
    · subst hwu; rw [← ncard_neighborSet]; omega
    · rw [← ncard_neighborSet, ncard_neighborSet_cycleBranchGraph_of_ne hG_uni.1 γ hdisj hu hw hwu]
      exact hall w hw hwu

/-- Along a rooted path branch `T_u` (`u ∈ cycleVerts γ`), distance from the root `u` uniquely
determines each vertex in `cycleBranchSet hG γ hdisj u`. -/
theorem eq_of_dist_root_eq_of_isRootedPathBranch [Finite V] {u x y : V}
    (hu : u ∈ cycleVerts γ) (hpath : IsRootedPathBranch hG γ hdisj u)
    (hx : x ∈ cycleBranchSet hG γ hdisj u) (hy : y ∈ cycleBranchSet hG γ hdisj u)
    (hdist : G.dist u x = G.dist u y) : x = y := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (cycleBranchSet hG γ hdisj u) := Fintype.ofFinite _
  let H := cycleBranchGraph hG γ hdisj u
  let u' : cycleBranchSet hG γ hdisj u := ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩
  have hdeg_le2 : ∀ z : cycleBranchSet hG γ hdisj u, H.degree z ≤ 2 :=
    ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hpath.1.isTree.isAcyclic).mp hpath.1).2
  have hdeg_u1 : H.degree u' ≤ 1 := by rw [← ncard_neighborSet]; exact hpath.2 u'.2
  have hconn := connected_cycleBranchGraph hG γ hdisj hu
  obtain ⟨px, hpx, hpx_len⟩ := (hconn u' ⟨x, hx⟩).exists_path_of_dist
  obtain ⟨py, hpy, hpy_len⟩ := (hconn u' ⟨y, hy⟩).exists_path_of_dist
  have hlen_eq : px.length = py.length := by
    rw [hpx_len, hpy_len, dist_cycleBranchGraph_eq hG γ hdisj hu,
      dist_cycleBranchGraph_eq hG γ hdisj hu, hdist]
  have hget_eq : ∀ m ≤ px.length, px.getVert m = py.getVert m := by
    intro m hm; induction m using Nat.strongRecOn with | ind m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hkm : px.getVert k = py.getVert k := ih k (Nat.lt_succ_self k) (by omega)
        have ha1 : H.Adj (px.getVert k) (px.getVert (k + 1)) := px.adj_getVert_succ hm
        have ha2 : H.Adj (px.getVert k) (py.getVert (k + 1)) :=
          hkm ▸ py.adj_getVert_succ (hlen_eq ▸ hm)
        cases k with
        | zero =>
          by_contra hne
          have hsub : ({px.getVert 1, py.getVert 1} : Finset _) ⊆ H.neighborFinset u' :=
            fun w hw ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_neighborFinset]
              rcases hw with rfl | rfl <;> [simpa using ha1; simpa using ha2]
          have hle := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
          rw [card_neighborFinset_eq_degree] at hle; omega
        | succ k' =>
          have hprev := ih k' (by omega) (by omega)
          have ha0 : H.Adj (px.getVert (k' + 1)) (px.getVert k') :=
            (px.adj_getVert_succ (by omega)).symm
          have hne_x0 : px.getVert (k' + 2) ≠ px.getVert k' := fun heq ↦ by
            have := hpx.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
          have hne_y0 : py.getVert (k' + 2) ≠ px.getVert k' := fun heq ↦ by
            have := hpy.getVert_injOn (by simp; omega) (by simp; omega) (heq.trans hprev); omega
          by_contra hne
          have hsub : ({px.getVert (k' + 2), py.getVert (k' + 2), px.getVert k'} : Finset _) ⊆
              H.neighborFinset (px.getVert (k' + 1)) := fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_neighborFinset]
            rcases hw with rfl | rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne, hne_x0]), Finset.card_pair hne_y0,
            card_neighborFinset_eq_degree] at hle
          have := hdeg_le2 (px.getVert (k' + 1)); omega
  have hend := hget_eq px.length le_rfl
  rw [Walk.getVert_length, hlen_eq, Walk.getVert_length] at hend
  exact congrArg Subtype.val hend

/-- The rooted cycle branch `T_u` is a *rooted tree* if it is not a rooted path. -/
def IsRootedTreeBranch (u : V) : Prop := ¬ IsRootedPathBranch hG γ hdisj u

/-- Definitional expansion of `IsRootedTreeBranch`. -/
theorem isRootedTreeBranch_def (u : V) :
    IsRootedTreeBranch hG γ hdisj u ↔ ¬ IsRootedPathBranch hG γ hdisj u := by rfl

@[simp] theorem isRootedTreeBranch_iff (u : V) :
    IsRootedTreeBranch hG γ hdisj u ↔ ¬ IsRootedPathBranch hG γ hdisj u := by rfl

/-- No rooted tree branch is trivial. -/
theorem IsRootedTreeBranch.not_isTrivialCycleBranch {u : V}
    (htree : IsRootedTreeBranch hG γ hdisj u) : ¬ IsTrivialCycleBranch hG γ hdisj u :=
  fun htriv ↦ htree (htriv.isRootedPathBranch hG γ hdisj)

/-- For `u ∈ cycleVerts γ`, any rooted tree branch `cycleBranchSet hG γ hdisj u` has at least two
vertices. -/
theorem IsRootedTreeBranch.nontrivial_cycleBranchSet {u : V} (hu : u ∈ cycleVerts γ)
    (htree : IsRootedTreeBranch hG γ hdisj u) : Nontrivial (cycleBranchSet hG γ hdisj u) := by
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  refine htree.not_isTrivialCycleBranch hG γ hdisj (Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr (self_mem_cycleBranchSet hG γ hdisj hu)))
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
    (hnot.elim ⟨x, hx⟩ ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩))

/-- Degree characterization of `IsRootedTreeBranch` in a finite unicyclic graph: either
`4 ≤ G.degree u`, or some non-root vertex `w ∈ cycleBranchSet` has `3 ≤ G.degree w`. -/
theorem isRootedTreeBranch_iff_degree [Fintype V] [DecidableRel G.Adj]
    (hG_uni : G.IsUnicyclic) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) {u : V} (hu : u ∈ cycleVerts γ) :
    IsRootedTreeBranch hG_uni.1 γ hdisj u ↔
      4 ≤ G.degree u ∨ ∃ w ∈ cycleBranchSet hG_uni.1 γ hdisj u, w ≠ u ∧ 3 ≤ G.degree w := by
  rw [isRootedTreeBranch_iff, isRootedPathBranch_iff_degree hG_uni γ hdisj hu]; push Not
  refine ⟨fun h ↦ ?_, fun h hu3 ↦ ?_⟩
  · by_cases hu4 : 4 ≤ G.degree u
    · exact Or.inl hu4
    · obtain ⟨w, hw, hwu, hw3⟩ := h (by omega); exact Or.inr ⟨w, hw, hwu, hw3⟩
  · rcases h with hu4 | ⟨w, hw, hwu, hw3⟩ <;> [omega; exact ⟨w, hw, hwu, hw3⟩]

/-- The branch terminal degree `ℓ_u` of `u`: `0` if `T_u` is trivial, and `terminalDegree G u`
otherwise. -/
noncomputable def cycleBranchTermDeg [Fintype V] [DecidableRel G.Adj] (u : V) : ℕ :=
  @ite _ (IsTrivialCycleBranch hG γ hdisj u) (Classical.propDecidable _) 0 (terminalDegree G u)

/-- Definitional expansion of `cycleBranchTermDeg`. -/
theorem cycleBranchTermDeg_def [Fintype V] [DecidableRel G.Adj] (u : V) :
    cycleBranchTermDeg hG γ hdisj u =
      @ite _ (IsTrivialCycleBranch hG γ hdisj u) (Classical.propDecidable _) 0
        (terminalDegree G u) := by rfl

/-- For `u ∈ cycleVerts γ`, `cycleBranchTermDeg` agrees unconditionally with `terminalDegree G u`
(since a trivial branch has `G.degree u = 2`, hence `terminalDegree G u = 0`). -/
theorem cycleBranchTermDeg_eq_terminalDegree [Fintype V] [DecidableRel G.Adj]
    {u : V} (hu : u ∈ cycleVerts γ) : cycleBranchTermDeg hG γ hdisj u = terminalDegree G u := by
  rw [cycleBranchTermDeg_def]; split_ifs with htriv
  · have hdeg2 := (isTrivialCycleBranch_iff_degree_eq_two hG γ hdisj hu).mp htriv
    exact (terminalDegree_eq_zero_of_not_isMajorVertex
      (fun hm ↦ by have := hm.three_le_degree; omega)).symm
  · rfl

end BranchClassification

/-! ### 4. Technical Reduction Lemmas on Odd Unicyclic Graphs -/

section TechnicalLemmas

variable {V : Type*}

/-- Every walk in `G` between two vertices in distinct `cycleRoot` branches visits the `cycleRoot`
of its starting vertex. -/
theorem mem_support_cycleRoot_of_ne_branch {G : SimpleGraph V} (hG : G.Connected)
    (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {a b : V} (hne : cycleRoot hG γ hdisj a ≠ cycleRoot hG γ hdisj b) (p : G.Walk a b) :
    cycleRoot hG γ hdisj a ∈ p.support := by
  obtain ⟨z, hzp, hz⟩ : ∃ z ∈ p.support, z ∈ cycleVerts γ := by
    by_contra hnot; push Not at hnot
    have havoid : ∀ e ∈ p.edges, e ∉ (γ.edges : Set (Sym2 V)) := fun e he hm ↦ by
      induction e using Sym2.ind with | _ x₁ x₂ =>
        exact hnot x₁ (p.fst_mem_support_of_mem_edges he) (mem_cycleVerts_of_mem_edges γ hm)
    exact hdisj _ (cycleRoot_mem_cycleVerts hG γ hdisj a)
      _ (cycleRoot_mem_cycleVerts hG γ hdisj b) hne
      ((reachable_deleteEdges_cycleRoot hG γ hdisj a).symm.trans
        ((p.toDeleteEdges _ havoid).reachable.trans
          (reachable_deleteEdges_cycleRoot hG γ hdisj b)))
  classical
  obtain ⟨w, hw, q₁, _, hqr₁⟩ :=
    exists_walk_to_cycleVerts_avoiding_edges γ (p.takeUntil z hzp) hz
  have hw_eq : w = cycleRoot hG γ hdisj a :=
    (cycleRoot_eq_of_reachable hG γ hdisj hw q₁.reachable).symm
  exact Walk.support_takeUntil_subset_support _ _
    (hw_eq ▸ hqr₁ ▸ Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _))

/-- Every neighbor `w` in `G` of a cycle vertex `u ∈ cycleVerts γ` is either joined to `u` by an
edge of `γ` or belongs to `cycleBranchSet hG γ hdisj u \ {u}`. -/
theorem adj_root_cycle_or_branch {G : SimpleGraph V} (hG : G.Connected) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {u w : V} (hu : u ∈ cycleVerts γ) (hadj : G.Adj u w) :
    s(u, w) ∈ γ.edges ∨ (w ∈ cycleBranchSet hG γ hdisj u ∧ w ≠ u) := by
  by_cases he : s(u, w) ∈ γ.edges
  · exact Or.inl he
  · refine Or.inr ⟨(mem_cycleBranchSet_iff_reachable hG γ hdisj hu).mpr ?_, hadj.ne.symm⟩
    exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj.symm, Sym2.eq_swap ▸ Finset.mem_coe.not.mpr he⟩)

/-- Every non-trivial cycle branch `T_u` (`u ∈ cycleVerts γ`) has at least one neighbor of `u`
inside `cycleBranchSet hG γ hdisj u \ {u}`. -/
theorem exists_adj_mem_cycleBranchSet_of_not_isTrivialCycleBranch {G : SimpleGraph V}
    (hG : G.Connected) (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {u : V} (hu : u ∈ cycleVerts γ) (hnt : ¬ IsTrivialCycleBranch hG γ hdisj u) :
    ∃ b ∈ cycleBranchSet hG γ hdisj u, b ≠ u ∧ G.Adj u b := by
  have hnot_sub : ¬ (cycleBranchSet hG γ hdisj u ⊆ {u}) := fun hsub ↦
    hnt (Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (self_mem_cycleBranchSet hG γ hdisj hu)))
  obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_singleton_iff] at hxu
  let u' : cycleBranchSet hG γ hdisj u := ⟨u, self_mem_cycleBranchSet hG γ hdisj hu⟩
  obtain ⟨p, -⟩ := (connected_cycleBranchGraph hG γ hdisj hu u' ⟨x, hx⟩).exists_isPath
  have hn : ¬ p.Nil := Walk.not_nil_of_ne (Subtype.coe_ne_coe.mp (Ne.symm hxu))
  have hadj : G.Adj u p.snd.1 := p.adj_snd hn
  exact ⟨p.snd.1, p.snd.2, hadj.ne.symm, hadj⟩

variable [Fintype V]

/-- Deleting any single edge decreases a vertex degree by at most `1`. -/
theorem degree_deleteEdges_singleton_ge_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Sym2 V) [DecidableRel (G.deleteEdges {e}).Adj] (v : V) :
    G.degree v - 1 ≤ (G.deleteEdges {e}).degree v := by
  by_cases hve : v ∈ e
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hsub : G.neighborSet v \ {w} ⊆ (G.deleteEdges {s(v, w)}).neighborSet v := fun z hz ↦ by
      rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet] at hz
      refine deleteEdges_adj.mpr ⟨hz.1, fun hm ↦ hz.2 ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hz.1.ne rfl).elim
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hadd : (G.neighborSet v \ {w}).ncard + 1 ≥ (G.neighborSet v).ncard := by
      by_cases hw : w ∈ G.neighborSet v
      · exact (Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)).ge
      · rw [Set.sdiff_singleton_eq_self hw]; omega
    rw [ncard_neighborSet] at hle hadd; omega
  · have heq : (G.deleteEdges {e}).neighborSet v = G.neighborSet v := by
      ext z; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦ hve (hm ▸ Sym2.mem_mk_left v z)⟩⟩
    rw [← ncard_neighborSet, ← ncard_neighborSet, heq]; omega

/-- Deleting a cycle edge `e ∈ γ.edges` preserves the degree of every non-root vertex in a cycle
branch. -/
theorem degree_deleteEdges_eq_of_mem_branch_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    [DecidableRel (G.deleteEdges {e}).Adj] {u w : V}
    (hw : w ∈ cycleBranchSet hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u)
    (hwu : w ≠ u) : (G.deleteEdges {e}).degree w = G.degree w := by
  have hw_not_e : w ∉ e := fun hwe ↦ by
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hwe
    exact hwu (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) hw (mem_cycleVerts_of_mem_edges γ he))
  rw [← ncard_neighborSet, ← ncard_neighborSet]; congr 1; ext z
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦ hw_not_e (hm ▸ Sym2.mem_mk_left w z)⟩⟩

/-- Every rooted-tree branch `T_u` (`u ∈ cycleVerts γ`) contains a major vertex of
`G.deleteEdges {e}` for every `e ∈ γ.edges`. -/
theorem exists_major_in_deleteEdges_of_isRootedTreeBranch {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    [DecidableRel (G.deleteEdges {e}).Adj] {u : V} (hu : u ∈ cycleVerts γ)
    (htree_u : IsRootedTreeBranch hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u) :
    ∃ r ∈ cycleBranchSet hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u,
      IsMajorVertex (G.deleteEdges {e}) r := by
  let hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG γ
  rcases (isRootedTreeBranch_iff_degree hG γ hdisj hu).mp htree_u with hu4 | ⟨w, hw, hwu, hw3⟩
  · refine ⟨u, self_mem_cycleBranchSet hG.1 γ hdisj hu, isMajorVertex_iff.mpr ?_⟩
    have := degree_deleteEdges_singleton_ge_sub_one (G := G) e u; omega
  · refine ⟨w, hw, isMajorVertex_iff.mpr ?_⟩
    rw [degree_deleteEdges_eq_of_mem_branch_ne hG γ he hw hwu]; exact hw3

/-- If `G` is an odd unicyclic graph with cycle `γ` and `u ∈ cycleVerts γ` satisfies
`1 ≤ cycleBranchTermDeg`, then some cycle edge `e ∈ γ.edges` incident to `u` satisfies
`(G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber`. -/
theorem exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_cycleBranchTermDeg
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    {u : V} (hu : u ∈ cycleVerts γ)
    (hℓ : 1 ≤ cycleBranchTermDeg hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u) :
    ∃ e ∈ γ.edges, u ∈ e ∧ (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber := by
  rw [cycleBranchTermDeg_eq_terminalDegree _ _ _ hu, terminalDegree_def] at hℓ
  have hpos : 0 < ({l : V | IsTerminalOf G l u}).ncard := by omega
  obtain ⟨l, hl⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  let p := terminalPath hG.isUnicyclic.1 hl
  obtain ⟨_, hdeg⟩ := terminalPath_spec hG.isUnicyclic.1 hl
  exact exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_pendantPath γ
    ((mem_cycleVerts_iff γ u).mp hu) p (terminalPath_ne hl) hl.degree_eq_one
    fun x hx hxu ↦ by
      by_cases hxl : x = l
      · subst hxl; rw [hl.degree_eq_one]; omega
      · rw [hdeg x hx hxl hxu]

/-- On an odd unicyclic graph `G` with cycle `γ`, any set `S : Set V` that is not contained in
any single branch `cycleBranchSet` resolves `cycleVerts γ`. -/
theorem isOddUnicyclic_resolves_cycleVerts_of_not_subset_branch {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {S : Set V}
    (hS : ∀ u ∈ cycleVerts γ, ¬ (S ⊆ cycleBranchSet hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)) :
    ∀ x ∈ cycleVerts γ, ∀ y ∈ cycleVerts γ, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  let hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨u₀, hu₀⟩ := cycleVerts_nonempty γ
  obtain ⟨α, hαS, -⟩ := Set.not_subset.mp (hS u₀ hu₀)
  let u := cycleRoot hG.isUnicyclic.1 γ hdisj α
  have hu : u ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj α
  obtain ⟨β, hβS, hβnot⟩ := Set.not_subset.mp (hS u hu)
  let v := cycleRoot hG.isUnicyclic.1 γ hdisj β
  have hv : v ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj β
  have huv : u ≠ v := fun heq ↦ hβnot (heq.symm ▸ rfl)
  intro x hx y hy hxy
  by_contra hnot; push Not at hnot
  have hα := hnot α hαS; have hβ := hnot β hβS
  rw [dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj α hx,
    dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj α hy] at hα
  rw [dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj β hx,
    dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj β hy] at hβ
  have hdu : G.dist u x = G.dist u y := by dsimp [u]; omega
  have hdv : G.dist v x = G.dist v y := by dsimp [v]; omega
  exact (isUnicyclic_resolves_cycleVerts_of_odd_length hG.isUnicyclic (hG.odd_length γ)
    hu hv huv hx hy hxy).elim (fun h ↦ h hdu) (fun h ↦ h hdv)

end TechnicalLemmas

end Papers.arxiv_2111_07845
