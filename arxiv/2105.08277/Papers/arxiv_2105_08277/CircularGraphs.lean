module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2105_08277.CaterpillarBond

import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.MatchingEnumeration.DegreeBound
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import TauCeti.Combinatorics.Graph.Delete

/-!
# Circular Multigraphs, Deletion Identities, and Caterpillar-Bond Transformations

Formalization of the Gutman–Polansky edge-deletion, vertex-deletion, and component-product
identities for the Hosoya index (Lemma 2, ``), the general ring-bond multigraph carrier
and closing-bundle decomposition, uniform circular multigraphs `C_{n,a,b}`, monocycle Lucas
evaluations `Z(C_n) = L_n`, and cyclic comb graphs `CU_n` and `CV_n` from Sections 1–3 of Komatsu
(`arXiv:2105.08277v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08277.hosoyaIndex_deleteEdge`,
  `Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_simple`,
  `Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_incidence`,
  `Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_neighbors`,
  `Papers.arxiv_2105_08277.hosoyaIndex_prod_connectedComponents`:
  deletion and connected-component product identities on simple graphs and loopless multigraphs,
  together with connected loopless multigraph counterexamples
  `hosoyaIndex_pathThree_ne_edgeDeletion_sum` and
  `hosoyaIndex_doubleBond_ne_unweighted_neighbor_sum`.
- `Papers.arxiv_2105_08277.RingBondVert`,
  `Papers.arxiv_2105_08277.RingBondEdge`,
  `Papers.arxiv_2105_08277.ringBondEnds`,
  `Papers.arxiv_2105_08277.ringBondGraph`,
  `Papers.arxiv_2105_08277.loopless_ringBondGraph`,
  `Papers.arxiv_2105_08277.connected_ringBondGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_ringBondGraph_decomp`:
  general circular multigraph carrier on `N` ring vertices with `m` pendant leaves per ring vertex
  and arbitrary bond-multiplicity profile `w`, together with its closing-bundle caterpillar-bond
  decomposition.
- `Papers.arxiv_2105_08277.uniformCircularGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph`,
  `Papers.arxiv_2105_08277.uniformCircularGraphIsoCycleGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_cycleGraph`,
  `Papers.arxiv_2105_08277.cyclicUniCombGraph`,
  `Papers.arxiv_2105_08277.cyclicCombGraph`:
  construction of `C_{n,a,b}`, transformation into `D_n(a+1, ..., a+1; 2b, b, ..., b)`,
  isomorphism `C_{n,0,1} ≅ C_n`, Lucas evaluation `Z(C_n) = L_n`, cyclohexane `Z(C_6) = 18`,
  and cyclic comb specializations `CU_n = C_{n,1,1}`, `CV_n = C_{n,2,1}`, and `C_{4,3,3}`.

## Source correspondence

- Monocycle Lucas formula `Z(C_n) = L_n` and contracted caterpillar-bond transformation
  `D_{n-1}(1, ..., 1, 2; 2, 1, ..., 1)` with cyclohexane `C_6` (Section 1 line 104, Section 2
  lines 189–213 of `main.tex`).
- Cyclic comb graphs `CU_n` and `CV_n` and uniform circular multigraph `C_{n,a,b}` transformations
  including `CV_4` and `C_{4,3,3}` (Section 2, lines 216–265).
- Lemma 2 (``, Section 3, lines 294–301).

## Formalization Notes

In Lemma 2(2) (``, line 297), the formula `Z(G) = Z(G - v) + ∑_{uv} Z(G - uv)` writes
`G - uv` (matching edge-deletion notation `G - e` in Lemma 2(1)) and sums unweightedly over
adjacent vertices `u`. Both literal readings fail on finite connected loopless multigraphs in the
paper's `D_n` family (`hosoyaIndex_pathThree_ne_edgeDeletion_sum` on `S_3 = D_3(1,1,1; 1,1)` and
`hosoyaIndex_doubleBond_ne_unweighted_neighbor_sum` on `D_2(1,1; 2)`). Repaired for simple graphs
by `hosoyaIndex_vertex_deletion_simple` and for general loopless multigraphs by
`hosoyaIndex_vertex_deletion_incidence` and `hosoyaIndex_vertex_deletion_neighbors`. See
`README.md#formalization-notes`.
-/

public section

open Set
open scoped Graph Finset

namespace Papers.arxiv_2105_08277

/-! ### Small Edgeless and Single-Edge Multigraph Helpers -/

section InternalBridges

private theorem hosoyaIndex_eq_one_of_no_isLink {α β : Type*} (H : Graph α β)
    (h : ∀ e x y, ¬ H.IsLink e x y) : H.hosoyaIndex = 1 := by
  have hno : H = Graph.noEdge V(H) β := Graph.ext rfl fun e x y ↦ by simp [h e x y]
  rw [hno, Graph.hosoyaIndex_noEdge]

private theorem hosoyaIndex_eq_two_of_unique_link {α β : Type*} (H : Graph α β) [Finite E(H)]
    {e : β} {u v : α} (he : H.IsLink e u v) (huv : u ≠ v)
    (huniq : ∀ f x y, H.IsLink f x y → f = e) : H.hosoyaIndex = 2 := by
  rw [Graph.hosoyaIndex_deleteEdges_singleton he huv]
  have hE : (H.deleteEdges {e}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun f x y hf ↦ by
      rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hf
      exact hf.2 (huniq f x y hf.1)
  have hV : (H.deleteVerts {u, v}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun f x y hf ↦ by
      rw [Graph.deleteVerts_isLink] at hf
      have hfe := huniq f x y hf.1
      subst hfe
      rcases hf.1.eq_and_eq_or_eq_and_eq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hf
  rw [hE, hV]

end InternalBridges

/-! ### Deletion Identities, Component Factorization, and Multigraph Counterexamples -/

section DeletionAndComponents

/-- Deleting a non-loop edge `e` linking distinct endpoints `u ≠ v` decomposes the Hosoya index
as `Z(G) = Z(G - {e}) + Z(G - {u, v})`. -/
theorem hosoyaIndex_deleteEdge_of_ne {α β : Type*} (G : Graph α β) [Finite E(G)]
    {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) :
    G.hosoyaIndex = (G.deleteEdges {e}).hosoyaIndex + (G.deleteVerts {u, v}).hosoyaIndex :=
  Graph.hosoyaIndex_deleteEdges_singleton he huv

/-- For any edge `e` linking `u` and `v` in a loopless finite-edge multigraph `G`, the Hosoya
index satisfies `Z(G) = Z(G - {e}) + Z(G - {u, v})`. -/
theorem hosoyaIndex_deleteEdge {α β : Type*} (G : Graph α β) [G.Loopless] [Finite E(G)]
    {e : β} {u v : α} (he : G.IsLink e u v) :
    G.hosoyaIndex = (G.deleteEdges {e}).hosoyaIndex + (G.deleteVerts {u, v}).hosoyaIndex :=
  Graph.hosoyaIndex_deleteEdges_singleton_of_loopless he

/-- For any vertex `v` of a finite simple graph `G`, deleting `v` and its incident edges yields
`Z(G) = Z(G - {v}) + ∑_{u ∼ v} Z(G - {v, u})`. -/
theorem hosoyaIndex_vertex_deletion_simple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.hosoyaIndex =
      (G.induce {w : V | w ≠ v}).hosoyaIndex +
        ∑ u ∈ G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u}).hosoyaIndex :=
  SimpleGraph.hosoyaIndex_eq_induce_add_sum_neighbors G v

/-- For any vertex `v` of a loopless finite-edge multigraph `G`, summing over incident edges
`e ∈ I_G(v)` and deleting both endpoints of `e` yields
`Z(G) = Z(G - {v}) + ∑_{e ∈ I_G(v)} Z(G - ends(e))`. -/
theorem hosoyaIndex_vertex_deletion_incidence {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite E(G)] (v : α) :
    G.hosoyaIndex =
      (G.deleteVerts {v}).hosoyaIndex +
        ∑ e ∈ (G.finite_incidenceSet v).toFinset, (G.deleteVerts {x | G.Inc e x}).hosoyaIndex := by
  rw [Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G v,
    Graph.satHosoyaIndex_eq_sum_incidenceSet G v]

/-- For any vertex `v` of a loopless finite multigraph `G`, weighting each adjacent vertex `u` by
the bond multiplicity `G.edgeMultiplicity v u` yields
`Z(G) = Z(G - {v}) + ∑_{u ∼ v} μ_G(v, u) · Z(G - {v, u})`. -/
theorem hosoyaIndex_vertex_deletion_neighbors {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (v : α) :
    G.hosoyaIndex =
      (G.deleteVerts {v}).hosoyaIndex +
        ∑ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset,
          G.edgeMultiplicity v u * (G.deleteVerts {v, u}).hosoyaIndex :=
  Graph.hosoyaIndex_eq_deleteVerts_add_sum_neighbors G v

/-- The Hosoya index of a finite-vertex multigraph factors as the product of the Hosoya indices of
its connected components. -/
theorem hosoyaIndex_prod_connectedComponents {α β : Type*} (G : Graph α β) [Finite V(G)] :
    G.hosoyaIndex = ∏ᶠ C : G.ConnectedComponent, C.1.hosoyaIndex :=
  Graph.hosoyaIndex_eq_prod_connectedComponent G

/-- A caterpillar-bond multigraph `D_n` (`n ≥ 1`) with at least one bond edge on each spine step
is connected. -/
theorem connected_caterpillarBondGraph (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hb : ∀ k, 1 ≤ k → k < n → 1 ≤ b k) :
    (caterpillarBondGraph a b n).Connected := by
  let G := caterpillarBondGraph a b n
  rw [Graph.connected_iff_forall_reachable]
  have hv₀ : (.inl ⟨0, hn⟩ : CBVert a n) ∈ V(G) := by simp [G]
  have hspine : ∀ m (hm : m < n), G.Reachable (.inl ⟨0, hn⟩) (.inl ⟨m, hm⟩) := by
    intro m hm
    induction m with
    | zero => exact Graph.Reachable.refl hv₀
    | succ k ih =>
      have hk : k < n := Nat.lt_of_succ_lt hm
      have hpos : 1 ≤ b (k + 1) := hb (k + 1) (by omega) hm
      have hlink : G.IsLink (.inr ⟨⟨k, by omega⟩, ⟨0, hpos⟩⟩)
          (.inl ⟨k, hk⟩) (.inl ⟨k + 1, hm⟩) := by
        simp [G, cbEnds_inr]
      exact (ih hk).trans hlink.reachable
  have hreach : ∀ x : CBVert a n, G.Reachable (.inl ⟨0, hn⟩) x := by
    rintro (i | ⟨i, k⟩)
    · exact hspine i.val i.isLt
    · have hleaf : G.IsLink (.inl ⟨i, k⟩) (.inl i) (.inr ⟨i, k⟩) := by
        simp [G, cbEnds_inl]
      exact (hspine i.val i.isLt).trans hleaf.reachable
  exact ⟨⟨.inl ⟨0, hn⟩, hv₀⟩, fun x _ _ _ ↦ (hreach x).symm.trans (hreach _)⟩

/-- On the connected loopless three-vertex path `D_3(1, 1, 1; 1, 1)` at middle vertex `v = .inl 1`,
`Z(G) = 3`, whereas deleting single incident edges instead of their endpoint pairs yields
`Z(G - {v}) + ∑_{e ∈ I(v)} Z(G - {e}) = 1 + 2 + 2 = 5 ≠ 3`. -/
theorem hosoyaIndex_pathThree_ne_edgeDeletion_sum :
    let G := caterpillarBondGraph (fun _ ↦ 1) (fun _ ↦ 1) 3
    let v : CBVert (fun _ ↦ 1) 3 := .inl 1
    G.Connected ∧ G.Loopless ∧ G.hosoyaIndex = 3 ∧
      (G.deleteVerts {v}).hosoyaIndex +
        ∑ e ∈ (G.finite_incidenceSet v).toFinset, (G.deleteEdges {e}).hosoyaIndex = 5 ∧
      G.hosoyaIndex ≠
        (G.deleteVerts {v}).hosoyaIndex +
          ∑ e ∈ (G.finite_incidenceSet v).toFinset, (G.deleteEdges {e}).hosoyaIndex := by
  classical
  dsimp only
  let G := caterpillarBondGraph (fun _ ↦ 1) (fun _ ↦ 1) 3
  let v : CBVert (fun _ ↦ 1) 3 := .inl 1
  let e₀ : CBEdge (fun _ ↦ 1) (fun _ ↦ 1) 3 := .inr ⟨0, 0⟩
  let e₁ : CBEdge (fun _ ↦ 1) (fun _ ↦ 1) 3 := .inr ⟨1, 0⟩
  have hconn : G.Connected :=
    connected_caterpillarBondGraph _ _ (by omega) (fun _ _ _ ↦ le_rfl)
  have hZ : G.hosoyaIndex = 3 := by
    rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ le_rfl)]
    rfl
  have hdelV : (G.deleteVerts {v}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun e x y hxy ↦ by
      rw [Graph.deleteVerts_isLink] at hxy
      rcases hxy with ⟨hlink, hx, hy⟩
      rcases e with ⟨_, k⟩ | ⟨i, j⟩
      · exact Fin.elim0 k
      · fin_cases i <;> fin_cases j <;>
          simp only [G, isLink_caterpillarBondGraph, cbEnds_inr, Sym2.eq_iff] at hlink <;>
          rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [v] at hx hy
  have hinc : (G.finite_incidenceSet v).toFinset = {e₀, e₁} := by
    ext e
    simp only [Set.Finite.mem_toFinset, Graph.mem_incidenceSet, Finset.mem_insert,
      Finset.mem_singleton]
    rcases e with ⟨_, k⟩ | ⟨i, j⟩
    · exact Fin.elim0 k
    · fin_cases i <;> fin_cases j
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨.inl 0, ?_⟩⟩
        rw [isLink_caterpillarBondGraph, cbEnds_inr, Sym2.eq_swap]
        rfl
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨.inl 2, ?_⟩⟩
        rw [isLink_caterpillarBondGraph, cbEnds_inr]
        rfl
  have hdele0 : (G.deleteEdges {e₀}).hosoyaIndex = 2 :=
    hosoyaIndex_eq_two_of_unique_link _ (e := e₁) (u := .inl 1) (v := .inl 2)
      (by
        rw [Graph.deleteEdges_isLink]
        exact ⟨by simp only [G, isLink_caterpillarBondGraph, e₁, cbEnds_inr]; rfl, by decide⟩)
      (by decide) fun f _ _ hf ↦ by
        rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hf
        rcases f with ⟨_, k⟩ | ⟨i, j⟩
        · exact Fin.elim0 k
        · fin_cases i <;> fin_cases j
          · exact absurd rfl hf.2
          · rfl
  have hdele1 : (G.deleteEdges {e₁}).hosoyaIndex = 2 :=
    hosoyaIndex_eq_two_of_unique_link _ (e := e₀) (u := .inl 0) (v := .inl 1)
      (by
        rw [Graph.deleteEdges_isLink]
        exact ⟨by simp only [G, isLink_caterpillarBondGraph, e₀, cbEnds_inr]; rfl, by decide⟩)
      (by decide) fun f _ _ hf ↦ by
        rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hf
        rcases f with ⟨_, k⟩ | ⟨i, j⟩
        · exact Fin.elim0 k
        · fin_cases i <;> fin_cases j
          · rfl
          · exact absurd rfl hf.2
  have hsum : (G.deleteVerts {v}).hosoyaIndex +
      ∑ e ∈ (G.finite_incidenceSet v).toFinset, (G.deleteEdges {e}).hosoyaIndex = 5 := by
    rw [hdelV, hinc, Finset.sum_pair (by decide), hdele0, hdele1]
    rfl
  exact ⟨hconn, inferInstance, hZ, hsum, by rw [hZ, hsum]; decide⟩

/-- On the connected loopless two-vertex double-bond multigraph `D_2(1, 1; 2)` at vertex
`v = .inl 0`, `Z(G) = 3`, whereas summing unweightedly over adjacent vertices `u ∼ v` yields
`Z(G - {v}) + ∑_{u ∼ v} Z(G - {v, u}) = 1 + 1 = 2 ≠ 3`. -/
theorem hosoyaIndex_doubleBond_ne_unweighted_neighbor_sum :
    let G := caterpillarBondGraph (fun _ ↦ 1) (fun _ ↦ 2) 2
    let v : CBVert (fun _ ↦ 1) 2 := .inl 0
    G.Connected ∧ G.Loopless ∧ G.hosoyaIndex = 3 ∧
      (G.deleteVerts {v}).hosoyaIndex +
        ∑ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset,
          (G.deleteVerts {v, u}).hosoyaIndex = 2 ∧
      G.hosoyaIndex ≠
        (G.deleteVerts {v}).hosoyaIndex +
          ∑ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset,
            (G.deleteVerts {v, u}).hosoyaIndex := by
  classical
  dsimp only
  let G := caterpillarBondGraph (fun _ ↦ 1) (fun _ ↦ 2) 2
  let v : CBVert (fun _ ↦ 1) 2 := .inl 0
  have hconn : G.Connected :=
    connected_caterpillarBondGraph _ _ (by omega) (fun _ _ _ ↦ by omega)
  have hZ : G.hosoyaIndex = 3 := by
    rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ le_rfl)]
    rfl
  have hdelV : (G.deleteVerts {v}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun e x y hxy ↦ by
      rw [Graph.deleteVerts_isLink] at hxy
      rcases hxy with ⟨hlink, hx, hy⟩
      rcases e with ⟨_, k⟩ | ⟨i, _⟩
      · exact Fin.elim0 k
      · fin_cases i
        simp only [G, isLink_caterpillarBondGraph, cbEnds_inr, Sym2.eq_iff] at hlink
        rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [v] at hx hy
  have hnbr : (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset = {.inl 1} := by
    ext u
    simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, G,
      vertexSet_caterpillarBondGraph, mem_univ, true_and, Graph.Adj, isLink_caterpillarBondGraph]
    rcases u with iu | ⟨_, k⟩
    · fin_cases iu
      · simp only [Fin.zero_eta, Sum.inl.injEq, Fin.zero_eq_one_iff, Nat.reduceEqDiff,
          iff_false, not_exists]
        rintro (⟨_, k⟩ | ⟨i, _⟩)
        · exact Fin.elim0 k
        · have hi : i = 0 := Fin.ext (by omega)
          subst hi
          rw [cbEnds_inr]
          decide
      · simp only [Fin.mk_one, iff_true]
        exact ⟨.inr ⟨0, 0⟩, by rw [cbEnds_inr]; rfl⟩
    · exact Fin.elim0 k
  have hdelVU : (G.deleteVerts {v, .inl 1}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun e x y hxy ↦ by
      rw [Graph.deleteVerts_isLink] at hxy
      rcases hxy with ⟨hlink, hx, hy⟩
      rcases e with ⟨_, k⟩ | ⟨i, _⟩
      · exact Fin.elim0 k
      · fin_cases i
        simp only [G, isLink_caterpillarBondGraph, cbEnds_inr, Sym2.eq_iff] at hlink
        rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [v] at hx hy
  have hsum : (G.deleteVerts {v}).hosoyaIndex +
      ∑ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset,
        (G.deleteVerts {v, u}).hosoyaIndex = 2 := by
    rw [hdelV, hnbr, Finset.sum_singleton, hdelVU]
  exact ⟨hconn, inferInstance, hZ, hsum, by rw [hZ, hsum]; decide⟩

end DeletionAndComponents

/-! ### General Ring-Bond Multigraph Carrier and Closing-Bundle Decomposition -/

section RingBond

/-- Vertex type of a circular ring-bond multigraph on `N` ring vertices `Fin N`, each carrying `m`
pendant leaf vertices. -/
abbrev RingBondVert (N m : ℕ) : Type :=
  Fin N ⊕ (Fin N × Fin m)

/-- Edge type of a circular ring-bond multigraph on `N` ring vertices with `m` pendant leaf edges
at each ring vertex and `w i` parallel bond edges from ring vertex `i` to `(i + 1) mod N`. -/
abbrev RingBondEdge (N m : ℕ) (w : ℕ → ℕ) : Type :=
  (Fin N × Fin m) ⊕ (Σ i : Fin N, Fin (w i.val))

/-- Endpoint map for `ringBondGraph N m w`. -/
def ringBondEnds (N m : ℕ) (w : ℕ → ℕ) :
    RingBondEdge N m w → Sym2 (RingBondVert N m)
  | .inl (i, k) => s(.inl i, .inr (i, k))
  | .inr ⟨i, _⟩ => s(.inl i, .inl ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩)

/-- Endpoint pair of a pendant leaf edge `.inl (i, k)` in `ringBondEnds`. -/
@[simp]
theorem ringBondEnds_inl (N m : ℕ) (w : ℕ → ℕ) (i : Fin N) (k : Fin m) :
    ringBondEnds N m w (.inl (i, k)) = s(.inl i, .inr (i, k)) := by
  rfl

/-- Endpoint pair of a cycle bond edge `.inr ⟨i, j⟩` in `ringBondEnds`. -/
@[simp]
theorem ringBondEnds_inr (N m : ℕ) (w : ℕ → ℕ) (i : Fin N) (j : Fin (w i.val)) :
    ringBondEnds N m w (.inr ⟨i, j⟩) =
      s(.inl i, .inl ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩) := by
  rfl

/-- Circular ring-bond multigraph on `N` ring vertices with `m` pendant branches per ring vertex
and `w i` parallel bond edges between ring vertices `i` and `(i + 1) mod N`. -/
def ringBondGraph (N m : ℕ) (w : ℕ → ℕ) :
    Graph (RingBondVert N m) (RingBondEdge N m w) :=
  graphOfEnds (ringBondEnds N m w)

/-- Unfolding characterization of `ringBondGraph`. -/
theorem ringBondGraph_def (N m : ℕ) (w : ℕ → ℕ) :
    ringBondGraph N m w = graphOfEnds (ringBondEnds N m w) := by
  rfl

/-- Vertex set of `ringBondGraph N m w`. -/
@[simp]
theorem vertexSet_ringBondGraph (N m : ℕ) (w : ℕ → ℕ) :
    V(ringBondGraph N m w) = Set.univ := by
  rfl

/-- Edge set of `ringBondGraph N m w`. -/
@[simp]
theorem edgeSet_ringBondGraph (N m : ℕ) (w : ℕ → ℕ) :
    E(ringBondGraph N m w) = Set.univ := by
  rfl

/-- Link relation of `ringBondGraph N m w` in terms of `ringBondEnds`. -/
@[simp]
theorem isLink_ringBondGraph (N m : ℕ) (w : ℕ → ℕ)
    (e : RingBondEdge N m w) (x y : RingBondVert N m) :
    (ringBondGraph N m w).IsLink e x y ↔ ringBondEnds N m w e = s(x, y) := by
  rfl

private def ringBondIdx {N m : ℕ} : RingBondVert N m → ℕ
  | .inl i => i.val
  | .inr (i, _) => i.val

private theorem next_mod_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (i.val + 1) % N ≠ i.val := by
  by_cases hlt : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : i.val + 1 = N := by have := i.isLt; omega
    rw [heq, Nat.mod_self]; omega

/-- For `N ≥ 2`, `ringBondGraph N m w` is loopless. -/
theorem loopless_ringBondGraph {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (w : ℕ → ℕ) :
    (ringBondGraph N m w).Loopless := by
  rw [ringBondGraph_def]
  refine loopless_graphOfEnds_of_not_isDiag fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, _⟩
  · simp
  · simp only [ringBondEnds_inr, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]
    exact (next_mod_ne_self hN i).symm

/-- For `N ≥ 1`, `ringBondGraph N m w` is connected whenever every ring step `0 ≤ i < N` has bond
multiplicity `w i ≥ 1` (or vacuously along the zero ring steps when `N = 1`). -/
theorem connected_ringBondGraph {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i, i < N → 1 ≤ w i) :
    (ringBondGraph N m w).Connected := by
  let G := ringBondGraph N m w
  rw [Graph.connected_iff_forall_reachable]
  have hv₀ : (.inl ⟨0, hN⟩ : RingBondVert N m) ∈ V(G) := by simp [G]
  have hring : ∀ t (ht : t < N), G.Reachable (.inl ⟨0, hN⟩) (.inl ⟨t, ht⟩) := by
    intro t ht
    induction t with
    | zero => exact Graph.Reachable.refl hv₀
    | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_lt ht
      have hmod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt ht
      have hlink : G.IsLink (.inr ⟨⟨k, hk⟩, ⟨0, hw k hk⟩⟩)
          (.inl ⟨k, hk⟩) (.inl ⟨k + 1, ht⟩) := by
        simp [G, hmod]
      exact (ih hk).trans hlink.reachable
  have hreach : ∀ x : RingBondVert N m, G.Reachable (.inl ⟨0, hN⟩) x := by
    rintro (i | ⟨i, k⟩)
    · exact hring i.val i.isLt
    · have hleaf : G.IsLink (.inl (i, k)) (.inl i) (.inr (i, k)) := by simp [G]
      exact (hring i.val i.isLt).trans hleaf.reachable
  exact ⟨⟨.inl ⟨0, hN⟩, hv₀⟩, fun x _ _ _ ↦ (hreach x).symm.trans (hreach _)⟩

private theorem hosoyaIndex_ringBondGraph_two (m : ℕ) (w : ℕ → ℕ) :
    (ringBondGraph 2 m w).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) 2).hosoyaIndex +
        w 1 * (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w k) 0).hosoyaIndex := by
  let G := ringBondGraph 2 m w
  let u : RingBondVert 2 m := .inl 0
  let v : RingBondVert 2 m := .inl 1
  have huv : u ≠ v := by simp [u, v]
  rw [Graph.hosoyaIndex_deleteEdges_linkBundle (G := G) huv]
  have hmult : G.edgeMultiplicity u v = w 0 + w 1 := by
    let embFun : Fin (w 0 + w 1) → RingBondEdge 2 m w := fun x ↦
      match finSumFinEquiv.symm x with
      | .inl j₀ => .inr ⟨0, j₀⟩
      | .inr j₁ => .inr ⟨1, j₁⟩
    let emb : Fin (w 0 + w 1) ↪ RingBondEdge 2 m w :=
      ⟨embFun, fun x₁ x₂ h ↦ by
        apply finSumFinEquiv.symm.injective
        rcases hx₁ : finSumFinEquiv.symm x₁ with j₀ | j₁ <;>
          rcases hx₂ : finSumFinEquiv.symm x₂ with k₀ | k₁ <;>
          simp only [embFun, hx₁, hx₂, Sum.inr.injEq, Sigma.mk.inj_iff] at h
        · exact congrArg Sum.inl (eq_of_heq h.2)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact congrArg Sum.inr (eq_of_heq h.2)⟩
    rw [show G = graphOfEnds (ringBondEnds 2 m w) from ringBondGraph_def 2 m w]
    refine edgeMultiplicity_graphOfEnds_of_equiv (ringBondEnds 2 m w) u v emb ?_
    ext e
    simp only [Set.mem_range, mem_ofPred_eq]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      change ringBondEnds 2 m w (embFun x) = s(u, v)
      dsimp only [embFun]
      rcases hx : finSumFinEquiv.symm x with j₀ | j₁ <;>
        simp [u, v, Sym2.eq_swap]
    · rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · simp [u, v] at he
      · fin_cases i
        · refine ⟨finSumFinEquiv (.inl j), ?_⟩
          change embFun (finSumFinEquiv (.inl j)) = .inr ⟨0, j⟩
          simp [embFun]
        · refine ⟨finSumFinEquiv (.inr j), ?_⟩
          change embFun (finSumFinEquiv (.inr j)) = .inr ⟨1, j⟩
          simp [embFun]
  have hdelV : (G.deleteVerts {u, v}).hosoyaIndex = 1 :=
    hosoyaIndex_eq_one_of_no_isLink _ fun e x y hxy ↦ by
      rw [Graph.deleteVerts_isLink] at hxy
      rcases hxy with ⟨hlink, hx, hy⟩
      rcases e with ⟨i, _⟩ | ⟨i, _⟩ <;> fin_cases i <;>
        simp only [G, isLink_ringBondGraph, ringBondEnds_inl, ringBondEnds_inr,
          Sym2.eq_iff] at hlink <;>
        rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u, v] at hx hy
  have hdelE : (G.deleteEdges (G.linkEdgeSet u v)).hosoyaIndex = (m + 1) * (m + 1) := by
    let G' := G.deleteEdges (G.linkEdgeSet u v)
    let L : Set (RingBondVert 2 m) := {x | ringBondIdx x = 0}
    let R : Set (RingBondVert 2 m) := {x | ringBondIdx x = 1}
    have hLR : L ∪ R = V(G') := by
      ext x
      simp only [mem_union, mem_ofPred_eq, L, R, G', Graph.vertexSet_deleteEdges, G,
        vertexSet_ringBondGraph, mem_univ, iff_true]
      rcases x with i | ⟨i, _⟩ <;> (have := i.isLt; simp only [ringBondIdx]; omega)
    have hdisj : Disjoint L R := Set.disjoint_left.mpr fun _ hxL hxR ↦ by
      simp only [L, R, mem_ofPred_eq] at hxL hxR; omega
    have hnoCross : ∀ e x y, G'.IsLink e x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R) := by
      intro e x y hxy
      simp only [G', Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff, G,
        isLink_ringBondGraph] at hxy
      rcases e with ⟨i, k⟩ | ⟨i, _⟩
      · fin_cases i <;> simp only [ringBondEnds_inl, Sym2.eq_iff] at hxy <;>
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · exfalso
        apply hxy.2
        fin_cases i <;> simp [ringBondEnds_inr, u, v, Sym2.eq_swap]
    have hLsub : L ⊆ V(G') := fun _ _ ↦ by simp [G', G]
    have hRsub : R ⊆ V(G') := fun _ _ ↦ by simp [G', G]
    rw [hosoyaIndex_induce_split G' L R hLsub hRsub hLR hdisj hnoCross]
    have hstar : ∀ c : Fin 2,
        (G'.induce {x | ringBondIdx x = c.val}).hosoyaIndex = m + 1 := by
      intro c
      let S : Set (RingBondVert 2 m) := {x | ringBondIdx x = c.val}
      have hSsub : S ⊆ V(G') := fun _ _ ↦ by simp [G', G]
      let vMap : CBVert (fun _ ↦ m + 1) 1 → V(G'.induce S) := fun
        | .inl _ => ⟨.inl c, by rw [Graph.vertexSet_induce]; exact rfl⟩
        | .inr ⟨_, k⟩ => ⟨.inr (c, k), by rw [Graph.vertexSet_induce]; exact rfl⟩
      have hvBij : Function.Bijective vMap := by
        refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
          · exact congrArg Sum.inl (Subsingleton.elim i j)
          · simp [vMap] at hval
          · simp [vMap] at hval
          · simp only [vMap, Sum.inr.injEq, Prod.mk.injEq] at hval
            rw [Subsingleton.elim i j, hval.2]
        · rw [Graph.vertexSet_induce] at hx
          have hxS : ringBondIdx x = c.val := hx
          rcases x with i | ⟨i, k⟩
          · have hic : i = c := Fin.ext hxS
            subst hic
            exact ⟨.inl 0, rfl⟩
          · have hic : i = c := Fin.ext hxS
            subst hic
            exact ⟨.inr ⟨0, k⟩, rfl⟩
      let eMap : CBEdge (fun _ ↦ m + 1) (fun _ ↦ 0) 1 → E(G'.induce S) := fun
        | .inl ⟨_, k⟩ => ⟨.inl (c, k), by
            rw [Graph.edgeSet_induce]
            refine ⟨.inl c, .inr (c, k), ?_, rfl, rfl⟩
            rw [Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff]
            exact ⟨by simp [G], by simp [G, u, v]⟩⟩
        | .inr ⟨i, _⟩ => Fin.elim0 i
      have heBij : Function.Bijective eMap := by
        refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, _⟩
          · rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, _⟩
            · simp only [eMap, Sum.inl.injEq, Prod.mk.injEq] at hval
              rw [Subsingleton.elim i₁ i₂, hval.2]
            · exact Fin.elim0 i₂
          · exact Fin.elim0 i₁
        · rw [Graph.edgeSet_induce] at he
          rcases he with ⟨x, y, hxy, hxS, _⟩
          simp only [G', Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff, G,
            isLink_ringBondGraph] at hxy
          rcases e with ⟨i, k⟩ | ⟨i, _⟩
          · have hi : i = c := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Fin.ext hxS
            subst hi
            exact ⟨.inl ⟨0, k⟩, rfl⟩
          · exfalso
            apply hxy.2
            fin_cases i <;> simp [ringBondEnds_inr, u, v, Sym2.eq_swap]
      have hiso := hosoyaIndex_eq_of_bijective (G'.induce S)
        (cbEnds (fun _ ↦ m + 1) (fun _ ↦ 0) 1) vMap hvBij eMap heBij fun e x y ↦ by
          rw [Graph.induce_isLink, Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff]
          have hxv : (vMap x).1 ∈ S := by simpa [Graph.vertexSet_induce] using (vMap x).2
          have hyv : (vMap y).1 ∈ S := by simpa [Graph.vertexSet_induce] using (vMap y).2
          simp only [hxv, hyv, and_true]
          rcases e with ⟨i, k⟩ | ⟨i, _⟩
          · rw [Subsingleton.elim i 0]
            have hnot : ¬ G.IsLink (eMap (.inl ⟨0, k⟩)).1 u v := by
              simp [G, eMap, u, v]
            simp only [hnot, not_false_eq_true, and_true, cbEnds_inl, G, isLink_ringBondGraph]
            rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩
            · simp [vMap, eMap]
            · rw [Subsingleton.elim ix 0, Subsingleton.elim iy 0]
              simp [vMap, eMap]
            · rw [Subsingleton.elim ix 0, Subsingleton.elim iy 0]
              simp [vMap, eMap]
            · simp [vMap, eMap]
          · exact Fin.elim0 i
      rw [hiso, ← caterpillarBondGraph_def, hosoyaIndex_caterpillarBondGraph_one _ _ (by omega)]
    exact congrArg₂ (· * ·) (hstar 0) (hstar 1)
  rw [hmult, hdelV, hdelE, hosoyaIndex_caterpillarBondGraph_zero,
    hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
  change (m + 1) * (m + 1) + (w 0 + w 1) * 1 =
    continuantNum (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) 1 + w 1 * 1
  rw [continuantNum_one]
  ring

/-- For every `N ≥ 2`, deleting the closing bond bundle between ring vertices `N - 1` and `0`
decomposes the Hosoya index of `ringBondGraph N m w` into the sum of the Hosoya index of a
length-`N` caterpillar-bond graph and `w (N - 1)` times the Hosoya index of a length-`(N - 2)`
caterpillar-bond graph. -/
theorem hosoyaIndex_ringBondGraph_decomp {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (w : ℕ → ℕ) :
    (ringBondGraph N m w).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) N).hosoyaIndex +
        w (N - 1) * (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w k) (N - 2)).hosoyaIndex := by
  rcases N with _ | _ | _ | d
  · omega
  · omega
  · exact hosoyaIndex_ringBondGraph_two m w
  · let G := ringBondGraph (d + 3) m w
    let u : RingBondVert (d + 3) m := .inl ⟨d + 2, by omega⟩
    let v : RingBondVert (d + 3) m := .inl ⟨0, by omega⟩
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    rw [Graph.hosoyaIndex_deleteEdges_linkBundle (G := G) huv]
    have hmult : G.edgeMultiplicity u v = w (d + 2) := by
      let emb : Fin (w (d + 2)) ↪ RingBondEdge (d + 3) m w :=
        ⟨fun j ↦ .inr ⟨⟨d + 2, by omega⟩, j⟩,
         fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
      rw [show G = graphOfEnds (ringBondEnds (d + 3) m w) from ringBondGraph_def (d + 3) m w]
      refine edgeMultiplicity_graphOfEnds_of_equiv (ringBondEnds (d + 3) m w) u v emb ?_
      ext e
      simp only [Set.mem_range, mem_ofPred_eq]
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun he ↦ ?_⟩
      · subst hj
        change ringBondEnds (d + 3) m w (.inr ⟨⟨d + 2, _⟩, j⟩) = _
        simp [u, v, Nat.mod_self]
      · rcases e with ⟨i, _⟩ | ⟨i, j⟩
        · simp [ringBondEnds_inl, u, v] at he
        · simp only [ringBondEnds_inr, u, v, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at he
          rcases he with ⟨hi, _⟩ | ⟨hi, hmod⟩
          · obtain ⟨iv, hil⟩ := i
            dsimp at hi
            subst hi
            exact ⟨j, rfl⟩
          · exfalso
            rw [hi, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
    have hdelE : (G.deleteEdges (G.linkEdgeSet u v)).hosoyaIndex =
        (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) (d + 3)).hosoyaIndex := by
      let G' := G.deleteEdges (G.linkEdgeSet u v)
      let vMap : CBVert (fun _ ↦ m + 1) (d + 3) → V(G') := fun
        | .inl i => ⟨.inl i, by simp [G', G]⟩
        | .inr ⟨i, k⟩ => ⟨.inr (i, k), by simp [G', G]⟩
      have hvBij : Function.Bijective vMap := by
        refine ⟨fun x y h ↦ ?_, fun ⟨x, _⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
          · exact congrArg Sum.inl (Sum.inl.inj hval)
          · simp [vMap] at hval
          · simp [vMap] at hval
          · simp only [vMap, Sum.inr.injEq, Prod.mk.injEq] at hval
            rcases hval with ⟨rfl, rfl⟩; rfl
        · rcases x with i | ⟨i, k⟩
          · exact ⟨.inl i, rfl⟩
          · exact ⟨.inr ⟨i, k⟩, rfl⟩
      let eMap : CBEdge (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) (d + 3) → E(G') := fun
        | .inl ⟨i, k⟩ => ⟨.inl (i, k), by
            rw [Graph.edgeSet_deleteEdges, mem_sdiff, Graph.mem_linkEdgeSet_iff]
            exact ⟨by simp [G], by simp [G, u, v]⟩⟩
        | .inr ⟨i, j⟩ => ⟨.inr ⟨⟨i.val, by omega⟩, j⟩, by
            rw [Graph.edgeSet_deleteEdges, mem_sdiff, Graph.mem_linkEdgeSet_iff]
            refine ⟨by simp [G], ?_⟩
            simp only [G, isLink_ringBondGraph, ringBondEnds_inr, u, v, Sym2.eq_iff,
              Sum.inl.injEq, Fin.ext_iff]
            have hil := i.isLt
            rw [Nat.mod_eq_of_lt (show i.val + 1 < d + 3 by omega)]
            omega⟩
      have heBij : Function.Bijective eMap := by
        refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
          · simp only [eMap, Sum.inl.injEq, Prod.mk.injEq] at hval
            rcases hval with ⟨rfl, rfl⟩; rfl
          · simp [eMap] at hval
          · simp [eMap] at hval
          · simp only [eMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
            have hi : i₁ = i₂ := Fin.ext hval.1
            subst hi
            cases eq_of_heq hval.2; rfl
        · rw [Graph.edgeSet_deleteEdges, mem_sdiff, Graph.mem_linkEdgeSet_iff] at he
          rcases e with ⟨i, k⟩ | ⟨i, j⟩
          · exact ⟨.inl ⟨i, k⟩, rfl⟩
          · have hne : i.val ≠ d + 2 := fun h ↦ he.2 (by
              obtain ⟨iv, hil⟩ := i; dsimp at h; subst h
              simp [G, u, v, Nat.mod_self])
            exact ⟨.inr ⟨⟨i.val, by have := i.isLt; omega⟩, j⟩, rfl⟩
      rw [caterpillarBondGraph_def]
      refine hosoyaIndex_eq_of_bijective G'
        (cbEnds (fun _ ↦ m + 1) (fun k ↦ w (k - 1)) (d + 3)) vMap hvBij eMap heBij fun e x y ↦ ?_
      rw [Graph.deleteEdges_isLink]
      have hnot : (eMap e).1 ∉ G.linkEdgeSet u v := (eMap e).2.2
      simp only [hnot, not_false_eq_true, and_true]
      rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · rw [cbEnds_inl]
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp [G, vMap, eMap]
      · rw [cbEnds_inr]
        have hmod : (i.val + 1) % (d + 3) = i.val + 1 :=
          Nat.mod_eq_of_lt (by have := i.isLt; omega)
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp [G, vMap, eMap, hmod, Fin.ext_iff]
    have hdelV : (G.deleteVerts {u, v}).hosoyaIndex =
        (caterpillarBondGraph (fun _ ↦ m + 1) (fun k ↦ w k) (d + 1)).hosoyaIndex := by
      let G'' := G.deleteVerts {u, v}
      let L : Set (RingBondVert (d + 3) m) := {x | 1 ≤ ringBondIdx x ∧ ringBondIdx x ≤ d + 1}
      have hLnot : ∀ x ∈ L, x ∉ ({u, v} : Set (RingBondVert (d + 3) m)) := by
        intro x hx hmem
        have hx' : 1 ≤ ringBondIdx x ∧ ringBondIdx x ≤ d + 1 := hx
        rcases x with i | ⟨i, k⟩
        · simp only [mem_insert_iff, mem_singleton_iff, u, v, Sum.inl.injEq,
            Fin.ext_iff] at hmem
          simp only [ringBondIdx] at hx'
          omega
        · simp only [mem_insert_iff, mem_singleton_iff, u, v, reduceCtorEq, or_self] at hmem
      have hLsub : L ⊆ V(G'') := fun x hx ↦ by
        rw [Graph.vertexSet_deleteVerts]
        exact ⟨by simp [G], hLnot x hx⟩
      have hinside : ∀ e x y, G''.IsLink e x y → x ∈ L ∧ y ∈ L := by
        intro e x y hxy
        simp only [G'', Graph.deleteVerts_isLink, mem_insert_iff, mem_singleton_iff, not_or,
          G, isLink_ringBondGraph] at hxy
        rcases hxy with ⟨hlink, hxne, hyne⟩
        rcases e with ⟨i, k⟩ | ⟨i, j⟩
        · simp only [ringBondEnds_inl] at hlink
          have hi0 : i.val ≠ 0 := fun h ↦ by
            have hieq : Sum.inl i = v := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.2 hieq
            · exact hyne.2 hieq
          have hid : i.val ≠ d + 2 := fun h ↦ by
            have hieq : Sum.inl i = u := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.1 hieq
            · exact hyne.1 hieq
          have hmem : 1 ≤ i.val ∧ i.val ≤ d + 1 := by have := i.isLt; omega
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hmem, hmem⟩
        · simp only [ringBondEnds_inr] at hlink
          have hi0 : i.val ≠ 0 := fun h ↦ by
            have hieq : Sum.inl i = v := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.2 hieq
            · exact hyne.2 hieq
          have hid : i.val ≠ d + 2 := fun h ↦ by
            have hieq : Sum.inl i = u := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.1 hieq
            · exact hyne.1 hieq
          have hmod : (i.val + 1) % (d + 3) = i.val + 1 :=
            Nat.mod_eq_of_lt (by have := i.isLt; omega)
          have hid1 : i.val + 1 ≠ d + 2 := fun h ↦ by
            have hieq : (Sum.inl ⟨(i.val + 1) % (d + 3), Nat.mod_lt _ i.pos⟩ :
                RingBondVert (d + 3) m) = u :=
              congrArg Sum.inl (Fin.ext (hmod.trans h))
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hyne.1 hieq
            · exact hxne.1 hieq
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp [L, ringBondIdx, hmod]; omega,
              by simp [L, ringBondIdx, hmod]; omega⟩
      rw [hosoyaIndex_induce_eq_of_no_outside_edges G'' L hLsub hinside]
      let vMap : CBVert (fun _ ↦ m + 1) (d + 1) → V(G''.induce L) := fun
        | .inl i => ⟨.inl ⟨i.val + 1, by omega⟩, by
            rw [Graph.vertexSet_induce]
            simp [L, ringBondIdx]; omega⟩
        | .inr ⟨i, k⟩ => ⟨.inr (⟨i.val + 1, by omega⟩, k), by
            rw [Graph.vertexSet_induce]
            simp [L, ringBondIdx]; omega⟩
      have hvBij : Function.Bijective vMap := by
        refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
          · simp only [vMap, Sum.inl.injEq, Fin.ext_iff] at hval
            exact congrArg Sum.inl (Fin.ext (by omega))
          · simp [vMap] at hval
          · simp [vMap] at hval
          · simp only [vMap, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at hval
            have hij : i = j := Fin.ext (by omega)
            subst hij
            exact congrArg Sum.inr (congrArg (Sigma.mk i) (Fin.ext hval.2))
        · have hxL : 1 ≤ ringBondIdx x ∧ ringBondIdx x ≤ d + 1 := by
            simpa [Graph.vertexSet_induce, L] using hx
          rcases x with i | ⟨i, k⟩
          · simp only [ringBondIdx] at hxL
            exact ⟨.inl ⟨i.val - 1, by omega⟩,
              Subtype.ext (congrArg Sum.inl (Fin.ext (by simp; omega)))⟩
          · simp only [ringBondIdx] at hxL
            exact ⟨.inr ⟨⟨i.val - 1, by omega⟩, k⟩,
              Subtype.ext (congrArg Sum.inr (Prod.ext (Fin.ext (by simp; omega)) rfl))⟩
      let eMap : CBEdge (fun _ ↦ m + 1) (fun k ↦ w k) (d + 1) → E(G''.induce L) := fun
        | .inl ⟨i, k⟩ => ⟨.inl (⟨i.val + 1, by omega⟩, k), by
            rw [Graph.edgeSet_induce]
            have hil := i.isLt
            have hmem : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ d + 1 := by omega
            refine ⟨.inl ⟨i.val + 1, by omega⟩, .inr (⟨i.val + 1, by omega⟩, k), ?_, hmem, hmem⟩
            rw [Graph.deleteVerts_isLink]
            refine ⟨by simp [G], ?_, ?_⟩
            · simp only [mem_insert_iff, mem_singleton_iff, u, v, Sum.inl.injEq, Fin.ext_iff]
              omega
            · simp only [mem_insert_iff, mem_singleton_iff, u, v, reduceCtorEq, or_self,
                not_false_eq_true]⟩
        | .inr ⟨i, j⟩ => ⟨.inr ⟨⟨i.val + 1, by omega⟩, j⟩, by
            rw [Graph.edgeSet_induce]
            have hil := i.isLt
            have hmod : (i.val + 1 + 1) % (d + 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
            have hm1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ d + 1 := by omega
            have hm2 : 1 ≤ i.val + 2 ∧ i.val + 2 ≤ d + 1 := by omega
            refine ⟨.inl ⟨i.val + 1, by omega⟩, .inl ⟨i.val + 2, by omega⟩, ?_, hm1, hm2⟩
            rw [Graph.deleteVerts_isLink]
            refine ⟨by simp [G, hmod], ?_, ?_⟩
            · simp only [mem_insert_iff, mem_singleton_iff, u, v, Sum.inl.injEq, Fin.ext_iff]
              omega
            · simp only [mem_insert_iff, mem_singleton_iff, u, v, Sum.inl.injEq, Fin.ext_iff]
              omega⟩
      have heBij : Function.Bijective eMap := by
        refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
          · simp only [eMap, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at hval
            have hi : i₁ = i₂ := Fin.ext (by omega)
            subst hi
            exact congrArg Sum.inl (congrArg (Sigma.mk i₁) (Fin.ext hval.2))
          · simp [eMap] at hval
          · simp [eMap] at hval
          · simp only [eMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
            have hi : i₁ = i₂ := Fin.ext (by omega)
            subst hi
            cases eq_of_heq hval.2; rfl
        · rw [Graph.edgeSet_induce] at he
          rcases he with ⟨x, y, hxy, hxL, hyL⟩
          simp only [G'', Graph.deleteVerts_isLink, G, isLink_ringBondGraph] at hxy
          rcases e with ⟨i, k⟩ | ⟨i, j⟩
          · simp only [ringBondEnds_inl] at hxy
            obtain ⟨iv, hil⟩ := i
            have hmem : 1 ≤ iv ∧ iv ≤ d + 1 := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxL
            rcases iv with _ | iv'
            · omega
            · exact ⟨.inl ⟨⟨iv', by omega⟩, k⟩, rfl⟩
          · simp only [ringBondEnds_inr] at hxy
            obtain ⟨iv, hil⟩ := i
            have hiv1 : 1 ≤ iv ∧ iv ≤ d + 1 := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxL
              · exact hyL
            have hmod : (iv + 1) % (d + 3) = iv + 1 := Nat.mod_eq_of_lt (by omega)
            have hiv2 : 1 ≤ iv + 1 ∧ iv + 1 ≤ d + 1 := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa [L, ringBondIdx, hmod] using hyL
              · simpa [L, ringBondIdx, hmod] using hxL
            rcases iv with _ | iv'
            · omega
            · exact ⟨.inr ⟨⟨iv', by omega⟩, j⟩, rfl⟩
      rw [caterpillarBondGraph_def]
      refine hosoyaIndex_eq_of_bijective (G''.induce L)
        (cbEnds (fun _ ↦ m + 1) (fun k ↦ w k) (d + 1)) vMap hvBij eMap heBij fun e x y ↦ ?_
      rw [Graph.induce_isLink, Graph.deleteVerts_isLink]
      have hxmem : (vMap x).1 ∈ L := by simpa [Graph.vertexSet_induce] using (vMap x).2
      have hymem : (vMap y).1 ∈ L := by simpa [Graph.vertexSet_induce] using (vMap y).2
      simp only [hxmem, hymem, hLnot _ hxmem, hLnot _ hymem, not_false_eq_true, and_true]
      rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · rw [cbEnds_inl]
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp [G, vMap, eMap, Fin.ext_iff]
      · rw [cbEnds_inr]
        have hmod : (i.val + 1 + 1) % (d + 3) = i.val + 2 :=
          Nat.mod_eq_of_lt (by have := i.isLt; omega)
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp [G, vMap, eMap, hmod, Fin.ext_iff]
    rw [hmult, hdelE, hdelV]
    rfl

end RingBond

/-! ### Uniform Circular Multigraphs, Monocycles, and Cyclic Comb Graphs -/

section UniformCircular

/-- Vertex type of the uniform circular multigraph `C_{n,a,b}`: `n` ring vertices `Fin n` together
with `a` pendant leaf vertices attached to each ring vertex. -/
abbrev UniformCircularVert (n a : ℕ) : Type :=
  Fin n ⊕ (Fin n × Fin a)

/-- Edge type of `C_{n,a,b}`: `a` pendant leaf edges at each ring vertex together with `b`
parallel cycle bond edges from each ring vertex `i` to `(i + 1) mod n`. -/
abbrev UniformCircularEdge (n a b : ℕ) : Type :=
  (Fin n × Fin a) ⊕ (Fin n × Fin b)

/-- Endpoint map for `uniformCircularGraph n a b`. -/
def uniformCircularEnds (n a b : ℕ) :
    UniformCircularEdge n a b → Sym2 (UniformCircularVert n a)
  | .inl (i, k) => s(.inl i, .inr (i, k))
  | .inr (i, _) => s(.inl i, .inl ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩)

/-- Endpoint pair of a pendant leaf edge `.inl (i, k)` in `uniformCircularEnds`. -/
@[simp]
theorem uniformCircularEnds_inl (n a b : ℕ) (i : Fin n) (k : Fin a) :
    uniformCircularEnds n a b (.inl (i, k)) = s(.inl i, .inr (i, k)) := by
  rfl

/-- Endpoint pair of a cycle bond edge `.inr (i, j)` in `uniformCircularEnds`. -/
@[simp]
theorem uniformCircularEnds_inr (n a b : ℕ) (i : Fin n) (j : Fin b) :
    uniformCircularEnds n a b (.inr (i, j)) =
      s(.inl i, .inl ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) := by
  rfl

/-- Uniform circular multigraph `C_{n,a,b}` with `n` ring vertices, `a` pendant branches at each
ring vertex, and `b`-fold bond multiplicity on each cycle step. -/
def uniformCircularGraph (n a b : ℕ) :
    Graph (UniformCircularVert n a) (UniformCircularEdge n a b) :=
  graphOfEnds (uniformCircularEnds n a b)

/-- Unfolding characterization of `uniformCircularGraph`. -/
theorem uniformCircularGraph_def (n a b : ℕ) :
    uniformCircularGraph n a b = graphOfEnds (uniformCircularEnds n a b) := by
  rfl

/-- Vertex set of `uniformCircularGraph n a b`. -/
@[simp]
theorem vertexSet_uniformCircularGraph (n a b : ℕ) :
    V(uniformCircularGraph n a b) = Set.univ := by
  rfl

/-- Edge set of `uniformCircularGraph n a b`. -/
@[simp]
theorem edgeSet_uniformCircularGraph (n a b : ℕ) :
    E(uniformCircularGraph n a b) = Set.univ := by
  rfl

/-- Link relation of `uniformCircularGraph n a b` in terms of `uniformCircularEnds`. -/
@[simp]
theorem isLink_uniformCircularGraph (n a b : ℕ)
    (e : UniformCircularEdge n a b) (x y : UniformCircularVert n a) :
    (uniformCircularGraph n a b).IsLink e x y ↔ uniformCircularEnds n a b e = s(x, y) := by
  rfl

private def ringBondIsoUniformCircular (n a b : ℕ) :
    (ringBondGraph n a (fun _ ↦ b)).Iso (uniformCircularGraph n a b) := by
  rw [ringBondGraph_def, uniformCircularGraph_def]
  let φE : RingBondEdge n a (fun _ ↦ b) ≃ UniformCircularEdge n a b :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaEquivProd (Fin n) (Fin b))
  refine isoGraphOfEnds (Equiv.refl _) φE fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;> simp [φE]

/-- For `n ≥ 2`, `uniformCircularGraph n a b` is loopless. -/
theorem loopless_uniformCircularGraph {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) :
    (uniformCircularGraph n a b).Loopless := by
  rw [uniformCircularGraph_def]
  refine loopless_graphOfEnds_of_not_isDiag fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, _⟩
  · simp
  · simp only [uniformCircularEnds_inr, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]
    exact (next_mod_ne_self hn i).symm

/-- For `n ≥ 1` and `b ≥ 1`, `uniformCircularGraph n a b` is connected. -/
theorem connected_uniformCircularGraph {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (a : ℕ) :
    (uniformCircularGraph n a b).Connected :=
  (ringBondIsoUniformCircular n a b).connected
    (connected_ringBondGraph hn a (fun _ ↦ b) (fun _ _ ↦ hb))

/-- Transforming `C_{n,a,b}` into `D_n(a+1, ..., a+1; 2b, b, ..., b)` preserves the vertex count
`n * (a + 1)`. -/
theorem natCard_vertexSet_uniformCircularGraph_eq (n a b : ℕ) :
    Nat.card V(uniformCircularGraph n a b) =
      Nat.card V(caterpillarBondGraph (fun _ ↦ a + 1)
        (fun k ↦ if k = 1 then 2 * b else b) n) := by
  rw [vertexSet_uniformCircularGraph, vertexSet_caterpillarBondGraph]
  simp

/-- For `n ≥ 2`, transforming `C_{n,a,b}` into `D_n(a+1, ..., a+1; 2b, b, ..., b)` preserves the
edge count `n * (a + b)`. -/
theorem natCard_edgeSet_uniformCircularGraph_eq {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) :
    Nat.card E(uniformCircularGraph n a b) =
      Nat.card E(caterpillarBondGraph (fun _ ↦ a + 1)
        (fun k ↦ if k = 1 then 2 * b else b) n) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rw [edgeSet_uniformCircularGraph, edgeSet_caterpillarBondGraph]
  simp only [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_sum, Nat.card_prod, Nat.card_sigma,
    Nat.card_fin, Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  change (d + 2) * a + (d + 2) * b =
    (d + 2) * a + ∑ i : Fin (d + 1), (if i.val + 1 = 1 then 2 * b else b)
  have hsum : ∑ i : Fin (d + 1), (if i.val + 1 = 1 then 2 * b else b) = (d + 2) * b := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, ↓reduceIte, Fin.val_succ, Nat.add_eq_right,
      Nat.succ_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hsum]

/-- For all `n ≥ 2` and `a, b : ℕ`, the Hosoya index of the uniform circular multigraph
`C_{n,a,b}` equals the Hosoya index of the caterpillar-bond multigraph
`D_n(a + 1, ..., a + 1; 2b, b, ..., b)`. -/
theorem hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph {n : ℕ} (hn : 2 ≤ n)
    (a b : ℕ) :
    (uniformCircularGraph n a b).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ a + 1)
        (fun k ↦ if k = 1 then 2 * b else b) n).hosoyaIndex := by
  rw [← (ringBondIsoUniformCircular n a b).hosoyaIndex_eq,
    hosoyaIndex_ringBondGraph_decomp hn a (fun _ ↦ b)]
  rcases n with _ | _ | _ | d
  · omega
  · omega
  · rw [hosoyaIndex_caterpillarBondGraph_zero,
      hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega),
      hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
    change continuantNum (fun _ ↦ a + 1) (fun _ ↦ b) 1 + b * 1 =
      continuantNum (fun _ ↦ a + 1) (fun k ↦ if k = 1 then 2 * b else b) 1
    simp only [continuantNum_one, ↓reduceIte]
    ring
  · rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega),
      hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega),
      hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
    let aSeq : ℕ → ℕ := fun _ ↦ a + 1
    let bConst : ℕ → ℕ := fun _ ↦ b
    let bHead : ℕ → ℕ := fun k ↦ if k = 1 then 2 * b else b
    change continuantNum aSeq bConst (d + 2) + b * continuantNum aSeq bConst d =
      continuantNum aSeq bHead (d + 2)
    have hshiftHead := continuantNum_succ_eq_shift aSeq bHead (d + 1)
    have hshiftConst : continuantNum aSeq bConst (d + 2) =
        (a + 1) * continuantNum aSeq bConst (d + 1) + b * continuantDen aSeq bConst (d + 1) :=
      continuantNum_succ_eq_shift aSeq bConst (d + 1)
    have hnumCongr : continuantNum (fun k ↦ aSeq (k + 1)) (fun k ↦ bHead (k + 1)) (d + 1) =
        continuantNum aSeq bConst (d + 1) :=
      continuantNum_congr (fun _ _ ↦ rfl) (fun k hk _ ↦ ite_eq_right_iff.mpr (by omega))
    have hdenCongr : continuantDen (fun k ↦ aSeq (k + 1)) (fun k ↦ bHead (k + 1)) (d + 1) =
        continuantDen aSeq bConst (d + 1) :=
      continuantDen_congr (fun _ _ _ ↦ rfl) (fun k hk _ ↦ ite_eq_right_iff.mpr (by omega))
    rw [hshiftHead, hnumCongr, hdenCongr, hshiftConst, continuantDen_succ_eq_shift aSeq bConst d]
    change _ = (a + 1) * continuantNum aSeq bConst (d + 1) +
      2 * b * continuantNum aSeq bConst d
    ring

/-- For `n ≥ 3`, the branchless unit-bond uniform circular multigraph `uniformCircularGraph n 0 1`
is isomorphic as a multigraph to `Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)`. -/
noncomputable def uniformCircularGraphIsoCycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (uniformCircularGraph n 0 1).Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)) := by
  rcases n with _ | _ | _ | d
  · omega
  · omega
  · omega
  · rw [uniformCircularGraph_def]
    let G := Graph.ofSimpleGraph (SimpleGraph.cycleGraph (d + 3))
    let vMap : UniformCircularVert (d + 3) 0 → V(G) := fun
      | .inl i => ⟨i, trivial⟩
      | .inr (_, k) => Fin.elim0 k
    have hvBij : Function.Bijective vMap := by
      refine ⟨fun x y h ↦ ?_, fun ⟨i, _⟩ ↦ ⟨.inl i, rfl⟩⟩
      rcases x with i | ⟨_, k⟩ <;> rcases y with j | ⟨_, l⟩
      · exact congrArg Sum.inl (Subtype.mk.inj h)
      · exact Fin.elim0 l
      · exact Fin.elim0 k
      · exact Fin.elim0 k
    have hstepEq : ∀ i : Fin (d + 3),
        (⟨(i.val + 1) % (d + 3), Nat.mod_lt _ i.pos⟩ : Fin (d + 3)) = i + 1 :=
      fun i ↦ Fin.ext (by simp [Fin.add_def])
    have hstepAdj : ∀ i : Fin (d + 3),
        (SimpleGraph.cycleGraph (d + 3)).Adj i ⟨(i.val + 1) % (d + 3), Nat.mod_lt _ i.pos⟩ := by
      intro i
      rw [hstepEq i, SimpleGraph.cycleGraph_adj]
      exact Or.inr (add_sub_cancel_left i 1)
    let eMap : UniformCircularEdge (d + 3) 0 1 → E(G) := fun
      | .inl (_, k) => Fin.elim0 k
      | .inr (i, _) => ⟨s(i, ⟨(i.val + 1) % (d + 3), Nat.mod_lt _ i.pos⟩), by
          simp [G, hstepAdj i]⟩
    have heBij : Function.Bijective eMap := by
      refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · rcases e₁ with ⟨_, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨_, k₂⟩ | ⟨i₂, j₂⟩
        · exact Fin.elim0 k₁
        · exact Fin.elim0 k₁
        · exact Fin.elim0 k₂
        · have hval := Subtype.mk.inj h
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨hi, _⟩ | ⟨h1, h2⟩
          · exact congrArg Sum.inr (Prod.ext hi (Subsingleton.elim j₁ j₂))
          · exfalso
            have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            have hi₁ := i₁.isLt
            have hi₂ := i₂.isLt
            by_cases hc₁ : i₁.val + 1 < d + 3 <;> by_cases hc₂ : i₂.val + 1 < d + 3
            · rw [Nat.mod_eq_of_lt hc₁] at hv2; rw [Nat.mod_eq_of_lt hc₂] at hv1; omega
            · rw [Nat.mod_eq_of_lt hc₁] at hv2
              rw [show i₂.val + 1 = d + 3 by omega, Nat.mod_self] at hv1; omega
            · rw [show i₁.val + 1 = d + 3 by omega, Nat.mod_self] at hv2
              rw [Nat.mod_eq_of_lt hc₂] at hv1; omega
            · rw [show i₂.val + 1 = d + 3 by omega, Nat.mod_self] at hv1; omega
      · induction e using Sym2.ind with
        | _ x y =>
          simp only [G, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet,
            SimpleGraph.cycleGraph_adj] at he
          rcases he with hxy | hyx
          · have hx : x = y + 1 := (sub_eq_iff_eq_add.mp hxy).trans (add_comm 1 y)
            subst hx
            refine ⟨.inr (y, 0), Subtype.ext ?_⟩
            simp [eMap, hstepEq y, Sym2.eq_swap]
          · have hy : y = x + 1 := (sub_eq_iff_eq_add.mp hyx).trans (add_comm 1 x)
            subst hy
            refine ⟨.inr (x, 0), Subtype.ext ?_⟩
            simp [eMap, hstepEq x]
    refine isoGraphOfEndsOfBijective G (uniformCircularEnds (d + 3) 0 1)
      vMap hvBij eMap heBij fun e x y ↦ ?_
    rcases e with ⟨_, k⟩ | ⟨i, j⟩
    · exact Fin.elim0 k
    · rcases x with ix | ⟨_, kx⟩ <;> rcases y with iy | ⟨_, ky⟩
      · simp only [G, Graph.ofSimpleGraph_isLink, vMap, eMap, uniformCircularEnds_inr,
          Sym2.eq_iff, Sum.inl.injEq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [SimpleGraph.mem_edgeSet]; exact hstepAdj i⟩⟩
      · exact Fin.elim0 ky
      · exact Fin.elim0 kx
      · exact Fin.elim0 kx

private theorem continuantNum_one_two_lucas (k : ℕ) :
    continuantNum (fun _ ↦ 1) (fun j ↦ if j = 1 then 2 else 1) k = Nat.lucas (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [Nat.lucas_one]
    · simp
    · rw [continuantNum_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, one_mul]
      rw [add_comm, ← Nat.lucas_add_two (m + 1)]

/-- For every `n ≥ 3`, the Hosoya index of the simple cycle graph `C_n` equals the `n`-th Lucas
number `Nat.lucas n`. -/
theorem hosoyaIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).hosoyaIndex = Nat.lucas n := by
  rw [← Graph.ofSimpleGraph_hosoyaIndex,
    ← (uniformCircularGraphIsoCycleGraph hn).hosoyaIndex_eq,
    hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph (by omega),
    hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
  simpa [show n - 1 + 1 = n by omega] using continuantNum_one_two_lucas (n - 1)

/-- For every `n ≥ 3`, the contracted caterpillar-bond multigraph
`D_{n-1}(1, ..., 1, 2; 2, 1, ..., 1)` has Hosoya index `Nat.lucas n`. -/
theorem hosoyaIndex_cycleGraph_contracted_caterpillarBond {n : ℕ} (hn : 3 ≤ n) :
    (caterpillarBondGraph (fun k ↦ if k = n - 2 then 2 else 1)
      (fun k ↦ if k = 1 then 2 else 1) (n - 1)).hosoyaIndex = Nat.lucas n := by
  rw [hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun k _ ↦ by split_ifs <;> omega)]
  rcases n with _ | _ | _ | d
  · omega
  · omega
  · omega
  · rcases d with _ | d'
    · rw [show (0 + 1 + 1 + 1 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two]
      simp [Nat.lucas_one]
    · change continuantNum (fun k ↦ if k = d' + 2 then 2 else 1)
        (fun k ↦ if k = 1 then 2 else 1) (d' + 2) = Nat.lucas (d' + 4)
      rw [continuantNum_succ_succ]
      have hc1 : continuantNum (fun k ↦ if k = d' + 2 then 2 else 1)
          (fun k ↦ if k = 1 then 2 else 1) (d' + 1) = Nat.lucas (d' + 2) := by
        rw [continuantNum_congr (a₂ := fun _ ↦ 1) (b₂ := fun k ↦ if k = 1 then 2 else 1)
          (fun k hk ↦ ite_eq_right_iff.mpr (by omega)) (fun _ _ _ ↦ rfl)]
        exact continuantNum_one_two_lucas (d' + 1)
      have hc0 : continuantNum (fun k ↦ if k = d' + 2 then 2 else 1)
          (fun k ↦ if k = 1 then 2 else 1) d' = Nat.lucas (d' + 1) := by
        rw [continuantNum_congr (a₂ := fun _ ↦ 1) (b₂ := fun k ↦ if k = 1 then 2 else 1)
          (fun k hk ↦ ite_eq_right_iff.mpr (by omega)) (fun _ _ _ ↦ rfl)]
        exact continuantNum_one_two_lucas d'
      simp only [↓reduceIte, show d' + 2 ≠ 1 by omega, hc1, hc0, one_mul]
      rw [show d' + 4 = (d' + 2) + 2 by omega, Nat.lucas_add_two (d' + 2),
        show d' + 2 + 1 = (d' + 1) + 2 by omega, Nat.lucas_add_two (d' + 1)]
      ring

/-- Both the six-membered cycle `C_6` (cyclohexane) and its contracted caterpillar-bond
multigraph `D_5(1, 1, 1, 1, 2; 2, 1, 1, 1)` have Hosoya index `18`. -/
theorem hosoyaIndex_cyclohexane :
    (SimpleGraph.cycleGraph 6).hosoyaIndex = 18 ∧
      (caterpillarBondGraph (fun k ↦ if k = 4 then 2 else 1)
        (fun k ↦ if k = 1 then 2 else 1) 5).hosoyaIndex = 18 := by
  rw [hosoyaIndex_cycleGraph (by omega),
    hosoyaIndex_cycleGraph_contracted_caterpillarBond (n := 6) (by omega)]
  have h6 : Nat.lucas 6 = 18 := by simp [Nat.lucas_one]
  exact ⟨h6, h6⟩

/-- Cyclic comb graph `CU_n = C_{n,1,1}` with a single pendant branch attached to each vertex of
the `n`-cycle. -/
def cyclicUniCombGraph (n : ℕ) : Graph (UniformCircularVert n 1) (UniformCircularEdge n 1 1) :=
  uniformCircularGraph n 1 1

/-- Unfolding characterization of `cyclicUniCombGraph`. -/
theorem cyclicUniCombGraph_def (n : ℕ) : cyclicUniCombGraph n = uniformCircularGraph n 1 1 := by
  rfl

/-- For `n ≥ 2`, the Hosoya index of `cyclicUniCombGraph n` (`CU_n`) equals the Hosoya index of
`D_n(2, ..., 2; 2, 1, ..., 1)`. -/
theorem hosoyaIndex_cyclicUniCombGraph {n : ℕ} (hn : 2 ≤ n) :
    (cyclicUniCombGraph n).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ 2) (fun k ↦ if k = 1 then 2 else 1) n).hosoyaIndex := by
  rw [cyclicUniCombGraph_def, hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph hn]

/-- Cyclic comb graph `CV_n = C_{n,2,1}` with two pendant branches attached to each vertex of the
`n`-cycle. -/
def cyclicCombGraph (n : ℕ) : Graph (UniformCircularVert n 2) (UniformCircularEdge n 2 1) :=
  uniformCircularGraph n 2 1

/-- Unfolding characterization of `cyclicCombGraph`. -/
theorem cyclicCombGraph_def (n : ℕ) : cyclicCombGraph n = uniformCircularGraph n 2 1 := by
  rfl

/-- For `n ≥ 2`, the Hosoya index of `cyclicCombGraph n` (`CV_n`) equals the Hosoya index of
`D_n(3, ..., 3; 2, 1, ..., 1)`. -/
theorem hosoyaIndex_cyclicCombGraph {n : ℕ} (hn : 2 ≤ n) :
    (cyclicCombGraph n).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ 3) (fun k ↦ if k = 1 then 2 else 1) n).hosoyaIndex := by
  rw [cyclicCombGraph_def, hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph hn]

/-- The four-membered cyclic comb graph `CV_4` has Hosoya index `119`. -/
theorem hosoyaIndex_cyclicCombGraph_four : (cyclicCombGraph 4).hosoyaIndex = 119 := by
  rw [hosoyaIndex_cyclicCombGraph (by omega),
    hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
  rfl

/-- Transformation and evaluation for the uniform circular multigraph `C_{4,3,3}`:
`Z(C_{4,3,3}) = Z(D_4(4, 4, 4, 4; 6, 3, 3)) = 466`. -/
theorem hosoyaIndex_uniformCircularGraph_four_three_three :
    (uniformCircularGraph 4 3 3).hosoyaIndex =
      (caterpillarBondGraph (fun _ ↦ 4) (fun k ↦ if k = 1 then 6 else 3) 4).hosoyaIndex ∧
    (uniformCircularGraph 4 3 3).hosoyaIndex = 466 := by
  have htr := hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph (n := 4) (by omega) 3 3
  refine ⟨htr, ?_⟩
  rw [htr, hosoyaIndex_caterpillarBondGraph _ _ (by omega) (fun _ _ ↦ by omega)]
  rfl

end UniformCircular

end Papers.arxiv_2105_08277
