module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Dhiraj Madan, Debasmita
   Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay, "Optimizing Ansatz
   Design in QAOA for Max-cut", arXiv:2106.02812v4, https://arxiv.org/abs/2106.02812v4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02812.Equivalence
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.LocalMultigraphVizing
import TauCeti.Combinatorics.Graph.LineGraph

/-!
# Edge-Coloring-Based QAOA Ansatz Optimization (Section 4)

Formalizes Section 4 of Majumdar, Madan, Bhoumik, Vinayagamurthy, Raghunathan, and Sur-Kolay,
*Optimizing Ansatz Design in QAOA for Max-cut* (`arXiv:2106.02812`):

- **Vizing's theorem** proved unconditionally under standard Lean axioms via
  `PaperLib.Combinatorics.SimpleGraph.LocalMultigraphVizing`:
  `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1` and `G.EdgeColorable (G.maxDegree + 1)`.
- **Parallel layer decomposition**: proper `k`-edge-colorings correspond 1-to-1 to partitions of
  `E(G)` into `k` matchings (vertex-disjoint layers), and edge operators of the same color act on
  disjoint qubits and therefore commute (`same_color_edgeCircuitU1_comm`,
  `same_color_edgeCircuitU2_comm`).
- **Algorithm 1 (`alg:edgecol`) and Lemma 2 (`main.tex:314–320`)**: selecting the largest color
  class `S_max` as the first layer allows every edge in `S_max` to be optimized via Corollary 1.1
  under arbitrary control/target orientation, preserving the exact `p = 1` QAOA state (fidelity `1`)
  while reducing the CNOT count by `|S_max|`.
- **Bounds on optimized edges (Eq. (10), `eq:edge_col`)**:
  `⌈m / (Δ + 1)⌉ ≤ |S_max| ≤ ⌊n / 2⌋`.
- **Worst-case `K₄` example (`main.tex:322`)**: after the first layer of a proper `3`-edge-coloring
  of `K₄`, every vertex has been operated on, so no edge in any later layer satisfies
  Corollary 1.1.
-/

public section

namespace Papers.arxiv_2106_02812

open Cslib.Quantum Finset
open scoped BigOperators Graph

/-! ### Vizing's theorem on finite simple graphs -/

section Vizing

variable {V : Type*} [Fintype V]

/-- Lower bound `Δ(G) ≤ χ'(G)`: any proper edge-coloring uses at least `G.maxDegree` colors
(`main.tex:295`). -/
theorem simpleGraph_maxDegree_le_chromaticIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.chromaticIndex := by
  by_cases hV : Nonempty V
  · obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
    rw [hx, ← Graph.incidenceCount_ofSimpleGraph G x,
      ← Graph.chromaticNumber_lineGraph_ofSimpleGraph G]
    exact (Graph.ofSimpleGraph G).incidenceCount_le_chromaticNumber_lineGraph x
  · rw [not_nonempty_iff] at hV
    have h0 : G.maxDegree = 0 := by
      simp [SimpleGraph.maxDegree]
    rw [h0]
    exact bot_le

/-- Vertex-induction helper for Vizing's theorem on induced subgraphs of `Graph.ofSimpleGraph G`,
applying `Graph.nonempty_edgeColoring_of_hub_bound` one vertex at a time. -/
private theorem exists_edgeColoring_of_le_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (H : Graph V (Sym2 V)),
      H ≤ Graph.ofSimpleGraph G →
      V(H).ncard ≤ k →
      Nonempty (H.EdgeColoring (Fin (G.maxDegree + 1)))
  | 0, H, hle, hcard => by
    have hVempty : V(H) = ∅ :=
      (Set.ncard_eq_zero (s := V(H)) (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨Graph.EdgeColoring.mk (fun e ↦ ?_) (fun e _ _ _ _ _ _ ↦ ?_)⟩
    · exfalso
      obtain ⟨u, _, hlink⟩ := H.exists_isLink_of_mem_edgeSet e.2
      exact (hVempty ▸ hlink.left_mem : u ∈ (∅ : Set V))
    · exfalso
      obtain ⟨u, _, hlink⟩ := H.exists_isLink_of_mem_edgeSet e.2
      exact (hVempty ▸ hlink.left_mem : u ∈ (∅ : Set V))
  | k + 1, H, hle, hcard => by
    classical
    by_cases hVempty : V(H) = ∅
    · exact exists_edgeColoring_of_le_ofSimpleGraph G 0 H hle (by simp [hVempty])
    · obtain ⟨x, hxV⟩ := Set.nonempty_iff_ne_empty.mpr hVempty
      let H' : Graph V (Sym2 V) := H.deleteVerts {x}
      have hle' : H' ≤ Graph.ofSimpleGraph G := Graph.deleteVerts_le.trans hle
      have hlt : V(H').ncard < V(H).ncard := by
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (Set.toFinite _)
        · intro w hw
          exact (Graph.vertexSet_deleteVerts H {x} ▸ hw).1
        · intro heq
          have hx' : x ∈ V(H') := heq.symm ▸ hxV
          rw [Graph.vertexSet_deleteVerts] at hx'
          exact hx'.2 rfl
      have hsub : Nonempty (H'.EdgeColoring (Fin (G.maxDegree + 1))) :=
        exists_edgeColoring_of_le_ofSimpleGraph G k H' hle' (by omega)
      have _ : H.Loopless := ⟨fun e v hloop ↦
        (Graph.ofSimpleGraph G).not_isLoopAt e v (hle.isLink_mono hloop)⟩
      have _ : Finite E(H) := Set.Finite.to_subtype (Set.toFinite E(H))
      have hinc_le (v : V) : H.incidenceCount v ≤ G.maxDegree := by
        have hsub_inc : H.incidenceSet v ⊆ (Graph.ofSimpleGraph G).incidenceSet v :=
          fun e he ↦ by
            obtain ⟨w, hlw⟩ := he
            exact ⟨w, hle.isLink_mono hlw⟩
        calc H.incidenceCount v
            = (H.incidenceSet v).ncard := Graph.incidenceCount_def H v
          _ ≤ ((Graph.ofSimpleGraph G).incidenceSet v).ncard :=
              Set.ncard_le_ncard hsub_inc (Set.toFinite _)
          _ = G.degree v := by
              rw [← Graph.incidenceCount_def, Graph.incidenceCount_ofSimpleGraph]
          _ ≤ G.maxDegree := G.degree_le_maxDegree v
      have hmult_le (y : V) : {e : Sym2 V | H.IsLink e x y}.ncard ≤ 1 := by
        have hsub_s : {e : Sym2 V | H.IsLink e x y} ⊆ {s(x, y)} := by
          intro e he
          have hG : (Graph.ofSimpleGraph G).IsLink e x y := hle.isLink_mono he
          rw [Graph.ofSimpleGraph_isLink] at hG
          exact Set.mem_singleton_iff.mpr hG.1
        calc {e : Sym2 V | H.IsLink e x y}.ncard
            ≤ ({s(x, y)} : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub_s (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      exact H.nonempty_edgeColoring_of_hub_bound x hsub (Nat.le_succ_of_le (hinc_le x))
        fun y _ _ ↦ Nat.add_le_add (hinc_le y) (hmult_le y)

/-- **Vizing's Theorem (unconditional under standard Lean axioms)**: every finite simple graph `G`
admits a proper `(G.maxDegree + 1)`-edge-coloring (`main.tex:295`). -/
theorem simpleGraph_edgeColorable_maxDegree_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable (G.maxDegree + 1) := by
  obtain ⟨c⟩ := exists_edgeColoring_of_le_ofSimpleGraph G V(Graph.ofSimpleGraph G).ncard
    (Graph.ofSimpleGraph G) le_rfl le_rfl
  exact ⟨(SimpleGraph.edgeColoringEquivOfSimpleGraph G (Fin (G.maxDegree + 1))).symm c⟩

/-- Chromatic-index form of Vizing's theorem: `χ'(G) ≤ Δ(G) + 1`. -/
theorem simpleGraph_chromaticIndex_le_maxDegree_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
  (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).mpr
    (simpleGraph_edgeColorable_maxDegree_add_one G)

/-- Combined Vizing bounds `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1` (`main.tex:295`). -/
theorem simpleGraph_vizing_bounds (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.chromaticIndex ∧
      G.chromaticIndex ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
  ⟨simpleGraph_maxDegree_le_chromaticIndex G,
    simpleGraph_chromaticIndex_le_maxDegree_add_one G⟩

end Vizing

/-! ### Matching partitions and commutativity of same-color edge circuits -/

section ParallelLayers

variable {V : Type*}

/-- A set of edges of `G` forms a matching (parallel layer) when distinct edges in `M` are
vertex-disjoint. -/
def IsMatchingEdgeSet (G : SimpleGraph V) (M : Set G.edgeSet) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ∈ M → e₂ ∈ M → e₁ ≠ e₂ →
    ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∉ (e₂ : Sym2 V)

/-- **Matching-partition equivalence (`main.tex:286–293`)**: a simple graph `G` is
`k`-edge-colorable iff its edge set can be partitioned into `k` pairwise-disjoint matchings
(parallel circuit layers). Consequently, the minimum number of parallel layers is `χ'(G)`. -/
theorem edgeColorable_iff_exists_matching_partition (G : SimpleGraph V) (k : ℕ) :
    G.EdgeColorable k ↔
      ∃ M : Fin k → Set G.edgeSet,
        (∀ i, IsMatchingEdgeSet G (M i)) ∧
        (Pairwise fun i j ↦ Disjoint (M i) (M j)) ∧
        ⋃ i, M i = Set.univ := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun i ↦ {e : G.edgeSet | c e = i}, ?_, ?_, ?_⟩
    · intro i e₁ e₂ h₁ h₂ hne v hv₁ hv₂
      exact SimpleGraph.EdgeColoring.ne_of_mem c hne hv₁ hv₂ (h₁.trans h₂.symm)
    · intro i j hij
      refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hij (he₁.symm.trans he₂)
    · ext e
      simp
  · rintro ⟨M, hM, hdisj, hcover⟩
    have hex : ∀ e : G.edgeSet, ∃ i : Fin k, e ∈ M i := by
      intro e
      have he : e ∈ ⋃ i, M i := hcover.symm ▸ Set.mem_univ e
      exact Set.mem_iUnion.mp he
    refine ⟨SimpleGraph.EdgeColoring.mk (fun e ↦ (hex e).choose) ?_⟩
    intro e₁ e₂ v hne hv₁ hv₂ hcol
    have he₁ : e₁ ∈ M (hex e₁).choose := (hex e₁).choose_spec
    have he₂ : e₂ ∈ M (hex e₁).choose := hcol ▸ (hex e₂).choose_spec
    exact hM _ he₁ he₂ hne v hv₁ hv₂

/-- Two distinct edges receiving the same color in a proper edge-coloring have disjoint qubit wire
sets, so their unoptimized edge circuits `U₁` commute and can execute in parallel
(`main.tex:288–293`). -/
theorem same_color_edgeCircuitU1_comm {n : ℕ} {C : Type*} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring C) {j₁ k₁ j₂ k₂ : Fin n}
    (h₁ : G.Adj j₁ k₁) (h₂ : G.Adj j₂ k₂)
    (hne : s(j₁, k₁) ≠ s(j₂, k₂))
    (hcol : c ⟨s(j₁, k₁), h₁⟩ = c ⟨s(j₂, k₂), h₂⟩) (D₁ D₂ : Gate 1) :
    Circuit.matrix (edgeCircuitU1 h₁.ne D₁) * Circuit.matrix (edgeCircuitU1 h₂.ne D₂) =
      Circuit.matrix (edgeCircuitU1 h₂.ne D₂) * Circuit.matrix (edgeCircuitU1 h₁.ne D₁) := by
  have hdisj_v : ∀ v : Fin n, v ∈ s(j₁, k₁) → v ∉ s(j₂, k₂) := by
    intro v hv₁ hv₂
    exact SimpleGraph.EdgeColoring.ne_of_mem c (e := ⟨s(j₁, k₁), h₁⟩) (f := ⟨s(j₂, k₂), h₂⟩)
      (fun h ↦ hne (congrArg Subtype.val h)) hv₁ hv₂ hcol
  refine circuit_matrix_comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ i₁ i₂ hwire ↦ ?_
  have hw₁ : g₁.wires i₁ ∈ s(j₁, k₁) := edgeCircuitU1_wires_mem h₁.ne D₁ hg₁ i₁
  have hw₂ : g₂.wires i₂ ∈ s(j₂, k₂) := edgeCircuitU1_wires_mem h₂.ne D₂ hg₂ i₂
  exact hdisj_v (g₁.wires i₁) hw₁ (hwire ▸ hw₂)

/-- Two distinct edges receiving the same color in a proper edge-coloring also have commuting
optimized edge circuits `U₂`, enabling parallel execution of the first layer (`main.tex:312`). -/
theorem same_color_edgeCircuitU2_comm {n : ℕ} {C : Type*} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring C) {j₁ k₁ j₂ k₂ : Fin n}
    (h₁ : G.Adj j₁ k₁) (h₂ : G.Adj j₂ k₂)
    (hne : s(j₁, k₁) ≠ s(j₂, k₂))
    (hcol : c ⟨s(j₁, k₁), h₁⟩ = c ⟨s(j₂, k₂), h₂⟩) (D₁ D₂ : Gate 1) :
    Circuit.matrix (edgeCircuitU2 h₁.ne D₁) * Circuit.matrix (edgeCircuitU2 h₂.ne D₂) =
      Circuit.matrix (edgeCircuitU2 h₂.ne D₂) * Circuit.matrix (edgeCircuitU2 h₁.ne D₁) := by
  have hdisj_v : ∀ v : Fin n, v ∈ s(j₁, k₁) → v ∉ s(j₂, k₂) := by
    intro v hv₁ hv₂
    exact SimpleGraph.EdgeColoring.ne_of_mem c (e := ⟨s(j₁, k₁), h₁⟩) (f := ⟨s(j₂, k₂), h₂⟩)
      (fun h ↦ hne (congrArg Subtype.val h)) hv₁ hv₂ hcol
  refine circuit_matrix_comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ i₁ i₂ hwire ↦ ?_
  have hw₁ : g₁.wires i₁ ∈ s(j₁, k₁) := edgeCircuitU2_wires_mem h₁.ne D₁ hg₁ i₁
  have hw₂ : g₂.wires i₂ ∈ s(j₂, k₂) := edgeCircuitU2_wires_mem h₂.ne D₂ hg₂ i₂
  exact hdisj_v (g₁.wires i₁) hw₁ (hwire ▸ hw₂)

end ParallelLayers

/-! ### Algorithm 1 (`alg:edgecol`), Lemma 2, and Eq. (10) bounds -/

section Algorithm1AndBounds

variable {V : Type*} [Fintype V]

/-- Color class `S_i = {e ∈ E(G) | c(e) = i}` of a proper edge-coloring `c` (Algorithm 1,
line 2). -/
noncomputable def colorClassFinset {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (i : Fin k) : Finset G.edgeSet := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  exact Finset.univ.filter fun e : G.edgeSet ↦ c e = i

/-- Membership in `colorClassFinset c i`. -/
theorem mem_colorClassFinset_iff {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (i : Fin k) (e : G.edgeSet) :
    e ∈ colorClassFinset c i ↔ c e = i := by
  classical
  simp [colorClassFinset]

/-- Every color class of a proper edge-coloring is a matching. -/
theorem isMatchingEdgeSet_colorClassFinset {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (i : Fin k) :
    IsMatchingEdgeSet G (colorClassFinset c i : Set G.edgeSet) := by
  intro e₁ e₂ h₁ h₂ hne v hv₁ hv₂
  rw [Finset.mem_coe, mem_colorClassFinset_iff] at h₁ h₂
  exact SimpleGraph.EdgeColoring.ne_of_mem c hne hv₁ hv₂ (h₁.trans h₂.symm)

/-- A color index achieving maximum cardinality among `S_1, ..., S_k` (Algorithm 1, line 3). -/
noncomputable def maxColorIndex {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : Fin k :=
  (Finset.exists_max_image Finset.univ (fun i : Fin k ↦ (colorClassFinset c i).card)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩).choose

/-- Largest color class `S_max` returned by Algorithm 1 (`alg:edgecol`). -/
noncomputable def maxColorClass {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : Finset G.edgeSet :=
  colorClassFinset c (maxColorIndex c hk)

/-- `maxColorClass c hk` has cardinality at least as large as every other color class. -/
theorem card_colorClassFinset_le_maxColorClass {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) (i : Fin k) :
    (colorClassFinset c i).card ≤ (maxColorClass c hk).card :=
  (Finset.exists_max_image Finset.univ (fun j : Fin k ↦ (colorClassFinset c j).card)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

/-- The color classes partition `G.edgeSet`, so their cardinalities sum to `|E(G)|`. -/
theorem sum_card_colorClassFinset {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : G.EdgeColoring (Fin k)) :
    ∑ i : Fin k, (colorClassFinset c i).card = G.edgeFinset.card := by
  classical
  have h1 : ∑ i : Fin k, (colorClassFinset c i).card =
      (Finset.univ : Finset G.edgeSet).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (colorClassFinset c) := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun e hei hej ↦
        hij (((mem_colorClassFinset_iff c i e).mp hei).symm.trans
          ((mem_colorClassFinset_iff c j e).mp hej))
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext e
    simp [mem_colorClassFinset_iff]
  rw [h1, Finset.card_univ]
  exact Fintype.card_of_subtype G.edgeFinset fun _ ↦ SimpleGraph.mem_edgeFinset

/-- **Lower bound of Eq. (10) (`eq:edge_col`)** for any `k`-edge-coloring (`0 < k`):
`m ≤ k · |S_max|`, and hence `⌈m / k⌉ ≤ |S_max|`. -/
theorem edge_coloring_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) :
    G.edgeFinset.card ≤ k * (maxColorClass c hk).card ∧
      ⌈(G.edgeFinset.card : ℝ) / (k : ℝ)⌉₊ ≤ (maxColorClass c hk).card := by
  have hmul : G.edgeFinset.card ≤ k * (maxColorClass c hk).card := by
    calc G.edgeFinset.card
        = ∑ i : Fin k, (colorClassFinset c i).card := (sum_card_colorClassFinset c).symm
      _ ≤ ∑ _i : Fin k, (maxColorClass c hk).card :=
          Finset.sum_le_sum fun i _ ↦ card_colorClassFinset_le_maxColorClass c hk i
      _ = k * (maxColorClass c hk).card := by simp
  refine ⟨hmul, ?_⟩
  rw [Nat.ceil_le]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkpos, mul_comm]
  exact_mod_cast hmul

/-- **Upper bound of Eq. (10) (`eq:edge_col`)**: every matching (in particular every color class
`S_i` and `S_max`) has at most `⌊n / 2⌋` edges, because its endpoints are pairwise distinct. -/
theorem edge_coloring_upper_bound {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (i : Fin k) :
    2 * (colorClassFinset c i).card ≤ Fintype.card V ∧
      (colorClassFinset c i).card ≤ Fintype.card V / 2 := by
  classical
  let ep : G.edgeSet → Finset V := fun e ↦ e.1.toFinset
  have hcard2 (e : G.edgeSet) : (ep e).card = 2 := by
    have hnd : ¬e.1.IsDiag := G.not_isDiag_of_mem_edgeSet e.2
    induction h : e.1 using Sym2.ind with
    | _ u v =>
      rw [h] at hnd
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      simp [ep, h, Sym2.toFinset_mk_eq, Finset.card_pair huv]
  have hdisj : Set.PairwiseDisjoint (colorClassFinset c i : Set G.edgeSet) ep := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    have hm₁ : v ∈ (e₁ : Sym2 V) := Sym2.mem_toFinset.mp hv₁
    have hm₂ : v ∈ (e₂ : Sym2 V) := Sym2.mem_toFinset.mp hv₂
    exact isMatchingEdgeSet_colorClassFinset c i he₁ he₂ hne v hm₁ hm₂
  have h2 : 2 * (colorClassFinset c i).card ≤ Fintype.card V := by
    calc 2 * (colorClassFinset c i).card
        = ∑ _e ∈ colorClassFinset c i, 2 := by simp [mul_comm]
      _ = ∑ e ∈ colorClassFinset c i, (ep e).card :=
          Finset.sum_congr rfl fun e _ ↦ (hcard2 e).symm
      _ = ((colorClassFinset c i).biUnion ep).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  exact ⟨h2, by omega⟩

/-- Upper bound on the largest color class: `|S_max| ≤ ⌊n / 2⌋`. -/
theorem card_maxColorClass_le_half {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) :
    (maxColorClass c hk).card ≤ Fintype.card V / 2 :=
  (edge_coloring_upper_bound c (maxColorIndex c hk)).2

/-- **Eq. (10) (`eq:edge_col`, `main.tex:332`)**: for every finite simple graph `G`, there exists a
proper `(Δ + 1)`-edge-coloring `c` (by Vizing's theorem) whose largest color class `S_max`
satisfies `⌈m / (Δ + 1)⌉ ≤ |S_max| ≤ ⌊n / 2⌋`. -/
theorem edge_coloring_vizing_bounds (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : G.EdgeColoring (Fin (G.maxDegree + 1)),
      ⌈(G.edgeFinset.card : ℝ) / ((G.maxDegree : ℝ) + 1)⌉₊ ≤
        (maxColorClass c (Nat.succ_pos _)).card ∧
      (maxColorClass c (Nat.succ_pos _)).card ≤ Fintype.card V / 2 := by
  obtain ⟨c⟩ := simpleGraph_edgeColorable_maxDegree_add_one G
  refine ⟨c, ?_, (edge_coloring_upper_bound c (maxColorIndex c (Nat.succ_pos _))).2⟩
  have hlo := (edge_coloring_lower_bound c (Nat.succ_pos _)).2
  simpa [Nat.cast_add, Nat.cast_one] using hlo

/-! ### Lemma 2 (`main.tex:314–320`): first layer optimization -/

/-- **Lemma 2 (`main.tex:314–320`)**: any list of edge steps whose underlying undirected edges are
pairwise vertex-disjoint (for instance, any enumeration of the first color class `S_max` with
arbitrary control/target orientation on each edge) can have EVERY edge optimized under
Corollary 1.1 (`IsCorCondValid`). -/
theorem lemma_first_layer_isCorCondValid {n : ℕ} (firstLayer : List (EdgeStep n))
    (hdisj : ∀ (i j : ℕ) (hi : i < firstLayer.length) (hj : j < firstLayer.length),
      i ≠ j →
        firstLayer[i].ctrl ≠ firstLayer[j].ctrl ∧
        firstLayer[i].ctrl ≠ firstLayer[j].targ ∧
        firstLayer[i].targ ≠ firstLayer[j].ctrl ∧
        firstLayer[i].targ ≠ firstLayer[j].targ) :
    IsCorCondValid firstLayer := by
  rw [isCorCondValid_iff]
  intro i hi _ j hj
  have h := hdisj i j hi (hj.trans hi) (Nat.ne_of_gt hj)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Orient a graph edge `e : G.edgeSet` into an `EdgeStep n` with optimization flag `opt`. -/
noncomputable def orientEdge {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) (opt : Bool) :
    EdgeStep n := by
  classical
  have hex : ∃ p : Fin n × Fin n, s(p.1, p.2) = e.1 := by
    induction h : e.1 using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl⟩
  let p := hex.choose
  have hp : s(p.1, p.2) = e.1 := hex.choose_spec
  have hne : p.1 ≠ p.2 := by
    have hnd : ¬e.1.IsDiag := G.not_isDiag_of_mem_edgeSet e.2
    rw [← hp] at hnd
    simpa [Sym2.mk_isDiag_iff] using hnd
  exact ⟨p.1, p.2, hne, opt⟩

@[simp]
theorem orientEdge_sym2 {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) (opt : Bool) :
    (orientEdge e opt).sym2 = e.1 := by
  classical
  rw [EdgeStep.sym2_eq]
  unfold orientEdge
  exact (show ∃ p : Fin n × Fin n, s(p.1, p.2) = e.1 from by
    induction h : e.1 using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩).choose_spec

@[simp]
theorem orientEdge_opt {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) (opt : Bool) :
    (orientEdge e opt).opt = opt := by
  classical
  rfl

private noncomputable def edgeColoringRestFinset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : Finset G.edgeSet := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  exact Finset.univ \ maxColorClass c hk

private theorem mem_edgeColoringRestFinset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) (e : G.edgeSet) :
    e ∈ edgeColoringRestFinset c hk ↔ e ∉ maxColorClass c hk := by
  classical
  unfold edgeColoringRestFinset
  simp

private theorem card_maxColorClass_add_rest {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (c : G.EdgeColoring (Fin k)) (hk : 0 < k) :
    (maxColorClass c hk).card + (edgeColoringRestFinset c hk).card = G.edgeFinset.card := by
  have hdisj : Disjoint (maxColorClass c hk) (edgeColoringRestFinset c hk) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact (mem_edgeColoringRestFinset c hk e).mp he₂ he₁
  have hunion : maxColorClass c hk ∪ edgeColoringRestFinset c hk = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_edgeColoringRestFinset]
    exact em (e ∈ maxColorClass c hk)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  exact Fintype.card_of_subtype G.edgeFinset fun _ ↦ SimpleGraph.mem_edgeFinset

private noncomputable def edgeColoringFirst {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : List (EdgeStep n) :=
  (maxColorClass c hk).toList.map fun e ↦ orientEdge e true

private noncomputable def edgeColoringRest {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : List (EdgeStep n) :=
  (edgeColoringRestFinset c hk).toList.map fun e ↦ orientEdge e false

/-- Full QAOA edge schedule generated by Algorithm 1 (`alg:edgecol`): the largest color class
`S_max` is scheduled first with every edge optimized (`opt = true`), followed by all remaining
edges of `G` with `opt = false`. -/
noncomputable def edgeColoringSchedule {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) : List (EdgeStep n) :=
  edgeColoringFirst c hk ++ edgeColoringRest c hk

/-- Algorithm 1's schedule covers every edge of `G` exactly once, satisfies Corollary 1.1
(`IsCorCondValid`), optimizes `|S_max|` edges, reduces the CNOT count to `2m - |S_max|`, and
achieves exact `p = 1` QAOA state equality (fidelity `1`) for all `γ, β ∈ ℝ`. -/
theorem algorithm1_edgeColoring_correct {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : G.EdgeColoring (Fin k)) (hk : 0 < k) :
    let sched := edgeColoringSchedule G c hk
    CoversGraph G sched ∧
    IsCorCondValid sched ∧
    optimizedCount sched = (maxColorClass c hk).card ∧
    (∀ D : Gate 1, circuitTwoQubitCount (scheduleCircuit D sched) =
      2 * G.edgeFinset.card - (maxColorClass c hk).card) ∧
    (∀ γ β : ℝ,
      (mixerCircuit n β).eval ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
        qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) ∧
      stateFidelity (qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β))
        ((mixerCircuit n β).eval
          ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n))) = 1) := by
  classical
  let Smax := maxColorClass c hk
  let Srest := edgeColoringRestFinset c hk
  let first := edgeColoringFirst c hk
  let rest := edgeColoringRest c hk
  have hsched_eq : edgeColoringSchedule G c hk = first ++ rest := rfl
  have hcov : CoversGraph G (first ++ rest) := by
    rw [coversGraph_iff]
    have hmap_first : first.map EdgeStep.sym2 = Smax.toList.map Subtype.val := by
      simp [first, edgeColoringFirst, Smax, List.map_map, Function.comp_def]
    have hmap_rest : rest.map EdgeStep.sym2 = Srest.toList.map Subtype.val := by
      simp [rest, edgeColoringRest, Srest, List.map_map, Function.comp_def]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, hmap_first, hmap_rest, List.nodup_append]
      refine ⟨Smax.nodup_toList.map Subtype.val_injective,
        Srest.nodup_toList.map Subtype.val_injective, ?_⟩
      intro e he₁ f he₂ heq
      subst heq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he₁
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp he₂
      have hab : a = b := Subtype.ext hba.symm
      subst hab
      rw [Finset.mem_toList] at ha hb
      exact (mem_edgeColoringRestFinset c hk a).mp hb ha
    · intro e
      rw [List.map_append, hmap_first, hmap_rest, List.mem_append]
      constructor
      · intro he
        by_cases hm : (⟨e, he⟩ : G.edgeSet) ∈ Smax
        · left
          exact List.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_toList.mpr hm, rfl⟩
        · right
          exact List.mem_map.mpr ⟨⟨e, he⟩,
            Finset.mem_toList.mpr ((mem_edgeColoringRestFinset c hk ⟨e, he⟩).mpr hm), rfl⟩
      · rintro (h | h)
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; exact a.2
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; exact a.2
  have hfirst_valid : IsCorCondValid first := by
    refine lemma_first_layer_isCorCondValid first ?_
    intro i j hi hj hij
    have hi' : i < Smax.toList.length := by simpa [first, edgeColoringFirst, Smax] using hi
    have hj' : j < Smax.toList.length := by simpa [first, edgeColoringFirst, Smax] using hj
    have he_ne : Smax.toList[i] ≠ Smax.toList[j] :=
      fun h ↦ hij ((Smax.nodup_toList.getElem_inj_iff).mp h)
    have hmatch := isMatchingEdgeSet_colorClassFinset c (maxColorIndex c hk)
      (Finset.mem_coe.mpr (Finset.mem_toList.mp (List.getElem_mem hi')))
      (Finset.mem_coe.mpr (Finset.mem_toList.mp (List.getElem_mem hj')))
      he_ne
    have hsi : first[i].sym2 = (Smax.toList[i] : Sym2 (Fin n)) := by
      simp [first, edgeColoringFirst, Smax]
    have hsj : first[j].sym2 = (Smax.toList[j] : Sym2 (Fin n)) := by
      simp [first, edgeColoringFirst, Smax]
    have hci : first[i].ctrl ∈ (Smax.toList[i] : Sym2 (Fin n)) := hsi ▸ first[i].ctrl_mem_sym2
    have hti : first[i].targ ∈ (Smax.toList[i] : Sym2 (Fin n)) := hsi ▸ first[i].targ_mem_sym2
    have hcj : first[j].ctrl ∈ (Smax.toList[j] : Sym2 (Fin n)) := hsj ▸ first[j].ctrl_mem_sym2
    have htj : first[j].targ ∈ (Smax.toList[j] : Sym2 (Fin n)) := hsj ▸ first[j].targ_mem_sym2
    exact ⟨fun h ↦ hmatch _ hci (h ▸ hcj), fun h ↦ hmatch _ hci (h ▸ htj),
      fun h ↦ hmatch _ hti (h ▸ hcj), fun h ↦ hmatch _ hti (h ▸ htj)⟩
  have hval : IsCorCondValid (first ++ rest) := by
    refine isCorCondValid_append_unoptimized hfirst_valid fun s hs ↦ ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
    exact orientEdge_opt e false
  have hopt : optimizedCount (first ++ rest) = Smax.card := by
    rw [optimizedCount_append,
      optimizedCount_eq_length_of_forall_true (fun s hs ↦ by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs; exact orientEdge_opt e true),
      optimizedCount_eq_zero_of_forall_false (fun s hs ↦ by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs; exact orientEdge_opt e false)]
    simp [first, edgeColoringFirst, Smax]
  have hlen : (first ++ rest).length = G.edgeFinset.card := by
    have h1 : (first ++ rest).length = Smax.card + Srest.card := by
      simp [first, rest, edgeColoringFirst, edgeColoringRest, Smax, Srest]
    rw [h1]
    exact card_maxColorClass_add_rest G c hk
  rw [hsched_eq]
  refine ⟨hcov, hval, hopt, ?_, fun γ β ↦ corollary_cond_qaoa_p1_fidelity_one G γ β hcov hval⟩
  intro D
  rw [circuitTwoQubitCount_scheduleCircuit_eq, hlen, hopt]

/-! ### Worst-case `K₄` example (`main.tex:322`) -/

private def k4ColorFn (e : Sym2 (Fin 4)) : Fin 3 :=
  if e = s(0, 1) ∨ e = s(2, 3) then 0
  else if e = s(0, 2) ∨ e = s(1, 3) then 1
  else 2

private theorem k4ColorFn_valid :
    ∀ a b c d x : Fin 4, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      x ∈ s(a, b) → x ∈ s(c, d) → k4ColorFn s(a, b) ≠ k4ColorFn s(c, d) := by
  decide

/-- Explicit proper `3`-edge-coloring of the complete graph `K₄` on `Fin 4`, partitioning its `6`
edges into three perfect matchings of size `2`. -/
def k4EdgeColoring : (⊤ : SimpleGraph (Fin 4)).EdgeColoring (Fin 3) :=
  SimpleGraph.EdgeColoring.mk (fun e ↦ k4ColorFn e.1)
    (by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x hne hx₁ hx₂
      have hne' : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          exact k4ColorFn_valid a b c d x he₁ he₂ hne' hx₁ hx₂)

private theorem k4EdgeColoring_apply (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    k4EdgeColoring e = k4ColorFn e.1 := by
  rw [k4EdgeColoring]
  exact congrFun (SimpleGraph.EdgeColoring.coe_mk _ _) e

/-- Worst-case example (`main.tex:322`): in `K₄`, every color class of `k4EdgeColoring` has size
`2` and covers all `4` vertices of `Fin 4`; hence after executing the first layer, NO remaining
edge can be optimized under Corollary 1.1 (`IsCorCondValid`). -/
theorem k4_no_second_layer_optimization (i : Fin 3)
    (firstLayer : List (EdgeStep 4))
    (hcover : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      k4EdgeColoring e = i → e.1 ∈ firstLayer.map EdgeStep.sym2)
    (nextStep : EdgeStep 4) (hopt : nextStep.opt = true) :
    ¬ IsCorCondValid (firstLayer ++ [nextStep]) := by
  intro hval
  have hnot := (isCorCondValid_append_singleton.mp hval).2 hopt
  have hmem_all : ∀ v : Fin 4, v ∈ scheduleVertices firstLayer := by
    intro v
    have hex : ∃ (w : Fin 4) (hw : v ≠ w),
        k4EdgeColoring ⟨s(v, w), hw⟩ = i := by
      fin_cases i <;> fin_cases v
      · exact ⟨1, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨0, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨3, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨2, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨2, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨3, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨0, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨1, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨3, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨2, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨1, by decide, by rw [k4EdgeColoring_apply]; decide⟩
      · exact ⟨0, by decide, by rw [k4EdgeColoring_apply]; decide⟩
    obtain ⟨w, hvw, hcol⟩ := hex
    have hstep_mem := hcover ⟨s(v, w), hvw⟩ hcol
    obtain ⟨s, hs, hsym⟩ := List.mem_map.mp hstep_mem
    rw [mem_scheduleVertices_iff]
    have hv_in : v ∈ s.sym2 := hsym.symm ▸ Sym2.mem_mk_left v w
    exact ⟨s, hs, (s.mem_sym2_iff v).mp hv_in⟩
  exact hnot (hmem_all nextStep.targ)

end Algorithm1AndBounds

end Papers.arxiv_2106_02812
