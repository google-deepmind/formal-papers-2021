module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.Defs
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FinCases

/-!
# Coalition Bounds, Path and Cycle Upper Bounds, and Path Coalition Graphs

Formalizes the foundational degree, vertex-cover, and order bounds for coalition graphs, the
uniform upper bounds on coalition numbers of paths $P_n$ and cycles $C_n$, and the
characterization of coalition graphs of paths within the $18$-graph family $\mathcal{F}$, under
standard Lean axioms:

1. **Coalition graph structural bounds**: upper bounds on the maximum degree
   $\Delta(\mathrm{CG}(G, \pi)) \le \Delta(G) + 1$ (`maxDegree_coalitionGraph_le`), the vertex
   cover number $\beta(\mathrm{CG}(G, \pi)) \le \deg_G(v) + 1$
   (`vertexCoverNum_coalitionGraph_le`), and the coalition number
   $C(G) \le 2(\Delta(G) + 1)$ for graphs with $\delta(G) = 1$
   (`coalitionNumber_le_two_mul_maxDegree_add_one`).
2. **Uniform upper bounds on paths and cycles**: $C(P_n) \le 6$ (`coalitionNumber_le_six_pathGraph`)
   and $C(C_n) \le 6$ (`coalitionNumber_le_six_cycleGraph`).
3. **Coalition graphs of paths**: every coalition partition $\pi$ of $P_k$ ($k \ge 1$) produces a
   coalition graph $\mathrm{CG}(P_k, \pi)$ belonging to the $18$-graph family `IsCPGraphFamily`
   (`isCPGraphFamily_coalitionGraph_pathGraph`).

## Main declarations

- **Structural bounds**: `maxDegree_coalitionGraph_le`, `vertexCoverNum_coalitionGraph_le`,
  `coalitionNumber_le_two_mul_maxDegree_add_one`.
- **Paths and cycles**: `coalitionNumber_le_six_pathGraph`, `coalitionNumber_le_six_cycleGraph`.
- **Path coalition graphs**: `isCPGraphFamily_coalitionGraph_pathGraph`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 1.1:
- `\label{prop:Delta}`: `maxDegree_coalitionGraph_le`.
- `\label{p:path}`: `vertexCoverNum_coalitionGraph_le`.
- `\label{cor:path}`: `coalitionNumber_le_six_pathGraph` and `coalitionNumber_le_six_cycleGraph`.
- `\label{cor:bound1}`: `coalitionNumber_le_two_mul_maxDegree_add_one`.
- `\label{t:known1}`: `isCPGraphFamily_coalitionGraph_pathGraph`.

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes` for
source discrepancies in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Degree, Vertex-Cover, and Coalition-Number Bounds -/

section StructuralBounds

private noncomputable def closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    Finset π.parts := by
  classical
  exact Finset.univ.filter fun Q : π.parts ↦ ¬ Disjoint Q.1 (G.closedNeighborFinset v)

private lemma mem_closedNeighborParts_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) (Q : π.parts) :
    Q ∈ closedNeighborParts G π v ↔ ¬ Disjoint Q.1 (G.closedNeighborFinset v) := by
  classical simp [closedNeighborParts]

private lemma card_closedNeighborParts_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    (closedNeighborParts G π v).card ≤ (G.closedNeighborFinset v).card := by
  classical
  let f : G.closedNeighborFinset v → π.parts :=
    fun x ↦ ⟨π.part x.1, π.part_mem.mpr (Finset.mem_univ x.1)⟩
  have hsub : closedNeighborParts G π v ⊆ (G.closedNeighborFinset v).attach.image f := by
    intro Q hQ
    rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff] at hQ
    obtain ⟨x, hxQ, hxv⟩ := hQ
    exact Finset.mem_image.mpr ⟨⟨x, hxv⟩, Finset.mem_attach _ _,
      Subtype.ext (π.part_eq_of_mem Q.2 hxQ)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_attach)

private lemma card_closedNeighborFinset_le_degree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborFinset v).card ≤ G.degree v + 1 := by
  rw [G.closedNeighborFinset_def v]
  exact (Finset.card_insert_le v (G.neighborFinset v)).trans_eq
    (by rw [G.card_neighborFinset_eq_degree])

private lemma adj_mem_closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)} {v : V} {P Q : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v))
    (hadj : (G.coalitionGraph π).Adj P Q) : Q ∈ closedNeighborParts G π v := by
  rw [coalitionGraph_adj_iff, isCoalition_iff] at hadj
  rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff]
  by_cases hv : v ∈ (P.1 : Set V) ∪ (Q.1 : Set V)
  · rcases hv with hvP | hvQ
    · exact absurd (Finset.disjoint_left.mp hdisj hvP (G.self_mem_closedNeighborFinset v)) id
    · exact ⟨v, hvQ, G.self_mem_closedNeighborFinset v⟩
  · obtain ⟨w, hw, hadjvw⟩ := hadj.2.2.2 v hv
    have hwN : w ∈ G.closedNeighborFinset v := (G.mem_closedNeighborFinset v w).mpr (Or.inr hadjvw)
    rcases hw with hwP | hwQ
    · exact absurd (Finset.disjoint_left.mp hdisj hwP hwN) id
    · exact ⟨w, hwQ, hwN⟩

private lemma coalition_mem_closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) (v : V) {P Q : π.parts}
    (hadj : (G.coalitionGraph π).Adj P Q) :
    P ∈ closedNeighborParts G π v ∨ Q ∈ closedNeighborParts G π v := by
  by_cases h1 : Disjoint P.1 (G.closedNeighborFinset v)
  · exact Or.inr (adj_mem_closedNeighborParts h1 hadj)
  · exact Or.inl ((mem_closedNeighborParts_iff G π v P).mpr h1)

private lemma exists_disjoint_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (hD : ¬ G.IsDominatingSet (D : Set V)) :
    ∃ v : V, Disjoint D (G.closedNeighborFinset v) := by
  rw [isDominatingSet_iff] at hD; push Not at hD
  obtain ⟨v, hvD, hvn⟩ := hD
  refine ⟨v, Finset.disjoint_right.mpr fun w hw hmem ↦ ?_⟩
  rcases (G.mem_closedNeighborFinset v w).mp hw with rfl | hadj
  · exact hvD hmem
  · exact hvn w hmem hadj

private lemma neighborFinset_subset_closedNeighborParts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    [DecidableRel (G.coalitionGraph π).Adj] {v : V} {P : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v)) :
    (G.coalitionGraph π).neighborFinset P ⊆ closedNeighborParts G π v := fun _ hQ ↦
  adj_mem_closedNeighborParts hdisj ((mem_neighborFinset _ _ _).mp hQ)

private lemma card_le_degree_add_one_of_isDominatingSet_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (hdom : G.IsDominatingSet ({u} : Set V)) :
    Fintype.card V ≤ G.degree u + 1 := by
  classical
  have huniv : Finset.univ = G.closedNeighborFinset u := by
    ext w
    simp only [Finset.mem_univ, G.mem_closedNeighborFinset, true_iff]
    by_cases hwu : w = u
    · exact Or.inl hwu
    · obtain ⟨z, hz, hadj⟩ := hdom w (by simpa using hwu)
      exact Or.inr ((by simpa using hz : z = u) ▸ hadj.symm)
  rw [← Finset.card_univ, huniv]
  exact card_closedNeighborFinset_le_degree_add_one G u

private lemma exists_adj_of_two_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) (P : π.parts) (hcard : 2 ≤ P.1.card) :
    ∃ Q : π.parts, (G.coalitionGraph π).Adj P Q := by
  have hnd : ¬ G.IsDominatingSet (P.1 : Set V) := fun hdom ↦ by
    have := hπ.2 P.1 P.2 hdom
    omega
  obtain ⟨B, hB, hcoal⟩ := hπ.1 P.1 P.2 hnd
  exact ⟨⟨B, hB⟩, hcoal⟩

/-- The maximum degree of any coalition graph $\mathrm{CG}(G, \pi)$ is at most
$\Delta(G) + 1$. -/
theorem maxDegree_coalitionGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V))
    [DecidableRel (G.coalitionGraph π).Adj]
    (hπ : G.IsCoalitionPartition π) :
    (G.coalitionGraph π).maxDegree ≤ G.maxDegree + 1 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (G.maxDegree + 1) fun A ↦ ?_
  by_cases hdom_ex : ∃ P ∈ π.parts, G.IsDominatingSet (P : Set V)
  · obtain ⟨P, hP, hdom⟩ := hdom_ex
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hπ.2 P hP hdom)
    have hcardV :=
      (card_le_degree_add_one_of_isDominatingSet_singleton G (by simpa using hdom)).trans
        (Nat.add_le_add_right (G.degree_le_maxDegree u) 1)
    have hdeg := (G.coalitionGraph π).degree_lt_card_verts A
    have hparts : Fintype.card π.parts ≤ Fintype.card V := by
      rw [Fintype.card_coe]
      exact π.card_parts_le_card.trans_eq Finset.card_univ
    omega
  · push Not at hdom_ex
    obtain ⟨v, hv⟩ := exists_disjoint_closedNeighborFinset (hdom_ex A.1 A.2)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card (neighborFinset_subset_closedNeighborParts hv)).trans
      ((card_closedNeighborParts_le G π v).trans
        ((card_closedNeighborFinset_le_degree_add_one G v).trans
          (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)))

/-- For any coalition partition $\pi$ of $G$ and any vertex $v \in V(G)$, the vertex cover number
of $\mathrm{CG}(G, \pi)$ is at most $\deg_G(v) + 1$. -/
theorem vertexCoverNum_coalitionGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V))
    (hπ : G.IsCoalitionPartition π) (v : V) :
    (G.coalitionGraph π).vertexCoverNum ≤ G.degree v + 1 := by
  classical
  let Ψ' : Finset π.parts := Finset.univ.filter fun P : π.parts ↦
    ¬ Disjoint P.1 (G.closedNeighborFinset v) ∧
      (2 ≤ P.1.card → ∃ Q : π.parts, (G.coalitionGraph π).Adj P Q)
  have hcov : (G.coalitionGraph π).IsVertexCover (Ψ' : Set π.parts) := by
    intro P Q hadj
    simp only [Ψ', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases coalition_mem_closedNeighborParts G π v hadj with hP | hQ
    · rw [mem_closedNeighborParts_iff] at hP
      exact Or.inl ⟨hP, fun hc ↦ exists_adj_of_two_le_card hπ P hc⟩
    · rw [mem_closedNeighborParts_iff] at hQ
      exact Or.inr ⟨hQ, fun hc ↦ exists_adj_of_two_le_card hπ Q hc⟩
  have hsub : Ψ' ⊆ closedNeighborParts G π v := by
    intro P hP
    rw [mem_closedNeighborParts_iff]
    exact (Finset.mem_filter.mp hP).2.1
  have hle_encard : (G.coalitionGraph π).vertexCoverNum ≤ (Ψ' : Set π.parts).encard :=
    hcov.vertexCoverNum_le
  have hcard : Ψ'.card ≤ G.degree v + 1 :=
    (Finset.card_le_card hsub).trans
      ((card_closedNeighborParts_le G π v).trans (card_closedNeighborFinset_le_degree_add_one G v))
  rw [Set.encard_coe_eq_coe_finsetCard] at hle_encard
  exact hle_encard.trans (by exact_mod_cast hcard)

/-- Every finite graph $G$ with minimum degree $\delta(G) = 1$ satisfies
$C(G) \le 2(\Delta(G) + 1)$. -/
theorem coalitionNumber_le_two_mul_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 1) :
    G.coalitionNumber ≤ 2 * (G.maxDegree + 1) := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  rw [← hcard]
  by_cases hdom_ex : ∃ P ∈ π.parts, G.IsDominatingSet (P : Set V)
  · obtain ⟨P, hP, hdom⟩ := hdom_ex
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hπ.2 P hP hdom)
    have hcardV :=
      (card_le_degree_add_one_of_isDominatingSet_singleton G (by simpa using hdom)).trans
        (Nat.add_le_add_right (G.degree_le_maxDegree u) 1)
    have hparts : π.parts.card ≤ Fintype.card V :=
      π.card_parts_le_card.trans_eq Finset.card_univ
    omega
  · push Not at hdom_ex
    cases isEmpty_or_nonempty V
    · have := G.minDegree_of_subsingleton
      omega
    obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
    have hdegv : G.degree v = 1 := hv_min.symm.trans hδ
    have hΔ_pos : 1 ≤ G.maxDegree := by
      have := G.minDegree_le_maxDegree
      omega
    let CG := G.coalitionGraph π
    let Ψ₁ : Finset π.parts := closedNeighborParts G π v
    let Ψ₂ : Finset π.parts := Finset.univ \ Ψ₁
    have hsplit : π.parts.card = Ψ₁.card + Ψ₂.card := by
      rw [← Fintype.card_coe π.parts, ← Finset.card_univ,
        ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ Ψ₁)]
    have hΨ₁_le : Ψ₁.card ≤ 2 := by
      have h1 : (closedNeighborParts G π v).card ≤ G.degree v + 1 :=
        (card_closedNeighborParts_le G π v).trans (card_closedNeighborFinset_le_degree_add_one G v)
      change (closedNeighborParts G π v).card ≤ 2
      omega
    have hΨ₂_partner : ∀ X ∈ Ψ₂, ∃ Y ∈ Ψ₁, CG.Adj X Y := by
      intro X hX
      have hXdisj : Disjoint X.1 (G.closedNeighborFinset v) := by
        have hnot : X ∉ Ψ₁ := (Finset.mem_sdiff.mp hX).2
        rw [mem_closedNeighborParts_iff, not_not] at hnot
        exact hnot
      obtain ⟨B, hB, hcoal⟩ := hπ.1 X.1 X.2 (hdom_ex X.1 X.2)
      exact ⟨⟨B, hB⟩, adj_mem_closedNeighborParts hXdisj hcoal, hcoal⟩
    have hmax_cg : CG.maxDegree ≤ G.maxDegree + 1 := maxDegree_coalitionGraph_le G π hπ
    rw [hsplit]
    rcases (by omega : Ψ₁.card = 0 ∨ Ψ₁.card = 1 ∨ Ψ₁.card = 2) with h0 | h1 | h2
    · have hΨ₂_empty : Ψ₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro X hX
        obtain ⟨Y, hY, _⟩ := hΨ₂_partner X hX
        rw [Finset.card_eq_zero.mp h0] at hY
        exact Finset.notMem_empty Y hY
      rw [h0, hΨ₂_empty]
      simp
    · obtain ⟨Y, hY⟩ := Finset.card_eq_one.mp h1
      have hsub : Ψ₂ ⊆ CG.neighborFinset Y := by
        intro X hX
        obtain ⟨Y', hY', hadj⟩ := hΨ₂_partner X hX
        rw [hY, Finset.mem_singleton] at hY'
        exact (mem_neighborFinset CG Y X).mpr (hY' ▸ hadj.symm)
      have hΨ₂_le : Ψ₂.card ≤ G.maxDegree + 1 := by
        have hle := (Finset.card_le_card hsub).trans_eq (CG.card_neighborFinset_eq_degree Y)
        have hd := CG.degree_le_maxDegree Y
        omega
      omega
    · obtain ⟨Y₁, Y₂, hY₁₂, hΨ₁_eq⟩ := Finset.card_eq_two.mp h2
      by_cases hadj₁₂ : CG.Adj Y₁ Y₂
      · have hbound : ∀ {P Q : π.parts}, P ∈ Ψ₁ → Q ∈ Ψ₁ → CG.Adj P Q →
            (CG.neighborFinset P ∩ Ψ₂).card ≤ G.maxDegree := by
          intro P Q _ hQΨ hPQ
          have hQ_in : Q ∈ CG.neighborFinset P := (mem_neighborFinset CG P Q).mpr hPQ
          have hsub : CG.neighborFinset P ∩ Ψ₂ ⊆ (CG.neighborFinset P).erase Q := by
            intro Z hZ
            obtain ⟨hZP, hZΨ₂⟩ := Finset.mem_inter.mp hZ
            refine Finset.mem_erase.mpr ⟨fun hZQ ↦ ?_, hZP⟩
            exact (Finset.mem_sdiff.mp hZΨ₂).2 (hZQ ▸ hQΨ)
          have h1' := Finset.card_le_card hsub
          have h2' := Finset.card_erase_add_one hQ_in
          rw [CG.card_neighborFinset_eq_degree] at h2'
          have h3' := CG.degree_le_maxDegree P
          omega
        have hY₁Ψ : Y₁ ∈ Ψ₁ := by simp [hΨ₁_eq]
        have hY₂Ψ : Y₂ ∈ Ψ₁ := by simp [hΨ₁_eq]
        have hΨ₂_sub : Ψ₂ ⊆ (CG.neighborFinset Y₁ ∩ Ψ₂) ∪ (CG.neighborFinset Y₂ ∩ Ψ₂) := by
          intro X hX
          obtain ⟨Y, hY, hadj⟩ := hΨ₂_partner X hX
          rw [hΨ₁_eq, Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with hY | hY
          · rw [hY] at hadj
            exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(mem_neighborFinset CG Y₁ X).mpr hadj.symm, hX⟩)
          · rw [hY] at hadj
            exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(mem_neighborFinset CG Y₂ X).mpr hadj.symm, hX⟩)
        have hΨ₂_le : Ψ₂.card ≤ 2 * G.maxDegree := by
          have hu := (Finset.card_le_card hΨ₂_sub).trans
            (Finset.card_union_le (CG.neighborFinset Y₁ ∩ Ψ₂) (CG.neighborFinset Y₂ ∩ Ψ₂))
          have b1 := hbound hY₁Ψ hY₂Ψ hadj₁₂
          have b2 := hbound hY₂Ψ hY₁Ψ hadj₁₂.symm
          omega
        omega
      · have hn_dom : ¬ G.IsDominatingSet ((Y₁.1 ∪ Y₂.1 : Finset V) : Set V) := by
          intro hdom
          rw [Finset.coe_union] at hdom
          exact hadj₁₂
            ⟨Finset.disjoint_coe.mpr (π.disjoint Y₁.2 Y₂.2 (Subtype.coe_ne_coe.mpr hY₁₂)),
              hdom_ex Y₁.1 Y₁.2, hdom_ex Y₂.1 Y₂.2, hdom⟩
        obtain ⟨w, hw⟩ := exists_disjoint_closedNeighborFinset hn_dom
        have hsub₁ := neighborFinset_subset_closedNeighborParts (G := G) (π := π)
          (hw.mono_left Finset.subset_union_left)
        have hsub₂ := neighborFinset_subset_closedNeighborParts (G := G) (π := π)
          (hw.mono_left Finset.subset_union_right)
        have hΨ₂_sub : Ψ₂ ⊆ closedNeighborParts G π w := by
          intro X hX
          obtain ⟨Y, hY, hadj⟩ := hΨ₂_partner X hX
          rw [hΨ₁_eq, Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with hY | hY
          · rw [hY] at hadj
            exact hsub₁ ((mem_neighborFinset CG Y₁ X).mpr hadj.symm)
          · rw [hY] at hadj
            exact hsub₂ ((mem_neighborFinset CG Y₂ X).mpr hadj.symm)
        have hΨ₂_le : Ψ₂.card ≤ G.maxDegree + 1 :=
          (Finset.card_le_card hΨ₂_sub).trans
            ((card_closedNeighborParts_le G π w).trans
              ((card_closedNeighborFinset_le_degree_add_one G w).trans
                (Nat.add_le_add_right (G.degree_le_maxDegree w) 1)))
        omega

end StructuralBounds

/-! ### 2. Degree Bounds on Paths and Cycles and Path Coalition Graphs -/

section PathCoalitionGraphs

private lemma maxDegree_pathGraph_le_two (n : ℕ) : (pathGraph n).maxDegree ≤ 2 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun w : Fin n ↦ decide (v.val < w.val))
      ((pathGraph n).neighborFinset v : Set (Fin n)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_neighborFinset, pathGraph_adj] at hw₁ hw₂
    have hlt : v.val < w₁.val ↔ v.val < w₂.val := decide_eq_decide.mp heq
    ext
    omega
  calc ((pathGraph n).neighborFinset v).card
      = (((pathGraph n).neighborFinset v).image (fun w : Fin n ↦ decide (v.val < w.val))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by decide

private lemma maxDegree_cycleGraph_le_two (n : ℕ) : (cycleGraph n).maxDegree ≤ 2 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
  by_cases hn : n < 3
  · have hlt := (cycleGraph n).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact (cycleGraph_degree_three_le (n := m) (v := v)).le

/-- Every path graph $P_n$ has coalition number at most $6$. -/
theorem coalitionNumber_le_six_pathGraph (n : ℕ) : (pathGraph n).coalitionNumber ≤ 6 :=
  coalitionNumber_le_six_of_maxDegree_le_two (maxDegree_pathGraph_le_two n)

/-- Every cycle graph $C_n$ has coalition number at most $6$. -/
theorem coalitionNumber_le_six_cycleGraph (n : ℕ) : (cycleGraph n).coalitionNumber ≤ 6 :=
  coalitionNumber_le_six_of_maxDegree_le_two (maxDegree_cycleGraph_le_two n)

private def isoOfEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (toFun : V → W) (invFun : W → V)
    (left_inv : ∀ x, invFun (toFun x) = x)
    (right_inv : ∀ y, toFun (invFun y) = y)
    (map_rel : ∀ x y, G.Adj x y ↔ H.Adj (toFun x) (toFun y)) : G ≃g H where
  toEquiv := ⟨toFun, invFun, left_inv, right_inv⟩
  map_rel_iff' {x y} := (map_rel x y).symm

private def twoCenterAdjBool (e : Bool) {a b c : ℕ} :
    Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c) → Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c) → Bool
  | .inl x, .inl y => e && (x != y)
  | .inl false, .inr (.inl _) => true
  | .inr (.inl _), .inl false => true
  | .inl true, .inr (.inr (.inl _)) => true
  | .inr (.inr (.inl _)), .inl true => true
  | .inl _, .inr (.inr (.inr _)) => true
  | .inr (.inr (.inr _)), .inl _ => true
  | _, _ => false

private def twoCenterAdj (e : Bool) {a b c : ℕ}
    (x y : Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c)) : Prop :=
  twoCenterAdjBool e x y = true

private instance instDecidableRelTwoCenterAdj (e : Bool) (a b c : ℕ) :
    DecidableRel (twoCenterAdj e (a := a) (b := b) (c := c)) :=
  fun x y ↦ inferInstanceAs (Decidable (twoCenterAdjBool e x y = true))

private def twoCenterGraph (e : Bool) (a b c : ℕ) :
    SimpleGraph (Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c)) where
  Adj := twoCenterAdj e
  symm := ⟨fun x y h ↦ by
    rcases x with bx | (i | j | l) <;> rcases y with by_ | (i' | j' | l') <;>
      (try cases bx) <;> (try cases by_) <;> simp_all [twoCenterAdj, twoCenterAdjBool]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with bx | (i | j | l) <;> (try cases bx) <;>
      simp [twoCenterAdj, twoCenterAdjBool] at h⟩

private instance instDecidableRelTwoCenterGraph (e : Bool) (a b c : ℕ) :
    DecidableRel (twoCenterGraph e a b c).Adj :=
  instDecidableRelTwoCenterAdj e a b c

private def twoCenterCommIso (e : Bool) (a b c : ℕ) :
    twoCenterGraph e a b c ≃g twoCenterGraph e b a c where
  toFun
    | .inl x => .inl (!x)
    | .inr (.inl i) => .inr (.inr (.inl i))
    | .inr (.inr (.inl j)) => .inr (.inl j)
    | .inr (.inr (.inr l)) => .inr (.inr (.inr l))
  invFun
    | .inl x => .inl (!x)
    | .inr (.inl j) => .inr (.inr (.inl j))
    | .inr (.inr (.inl i)) => .inr (.inl i)
    | .inr (.inr (.inr l)) => .inr (.inr (.inr l))
  left_inv x := by rcases x with bx | (i | j | l) <;> [cases bx; rfl; rfl; rfl] <;> rfl
  right_inv x := by rcases x with bx | (j | i | l) <;> [cases bx; rfl; rfl; rfl] <;> rfl
  map_rel_iff' {x y} := by
    rcases x with bx | (i | j | l) <;> rcases y with by_ | (i' | j' | l') <;>
      (try cases bx) <;> (try cases by_) <;> simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool]

private noncomputable def isoTwoCenterOfPartition {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {u₀ u₁ : W} (hu : u₀ ≠ u₁)
    (hindep : ∀ x ∈ (Finset.univ.erase u₀).erase u₁,
      ∀ y ∈ (Finset.univ.erase u₀).erase u₁, ¬ H.Adj x y)
    (hcov : ∀ x ∈ (Finset.univ.erase u₀).erase u₁, H.Adj u₀ x ∨ H.Adj u₁ x) :
    H ≃g twoCenterGraph (decide (H.Adj u₀ u₁))
      (((Finset.univ.erase u₀).erase u₁).filter (fun x ↦ H.Adj u₀ x ∧ ¬ H.Adj u₁ x)).card
      (((Finset.univ.erase u₀).erase u₁).filter (fun x ↦ ¬ H.Adj u₀ x ∧ H.Adj u₁ x)).card
      (((Finset.univ.erase u₀).erase u₁).filter (fun x ↦ H.Adj u₀ x ∧ H.Adj u₁ x)).card := by
  let R := (Finset.univ.erase u₀).erase u₁
  let A := R.filter (fun x ↦ H.Adj u₀ x ∧ ¬ H.Adj u₁ x)
  let B := R.filter (fun x ↦ ¬ H.Adj u₀ x ∧ H.Adj u₁ x)
  let C := R.filter (fun x ↦ H.Adj u₀ x ∧ H.Adj u₁ x)
  let eA := A.equivFin
  let eB := B.equivFin
  let eC := C.equivFin
  let inv : Bool ⊕ (Fin A.card ⊕ Fin B.card ⊕ Fin C.card) → W
    | .inl false => u₀
    | .inl true => u₁
    | .inr (.inl i) => (eA.symm i).1
    | .inr (.inr (.inl j)) => (eB.symm j).1
    | .inr (.inr (.inr l)) => (eC.symm l).1
  have hmemR : ∀ {S : Finset W}, S ⊆ R → ∀ {x : W}, x ∈ S → x ≠ u₀ ∧ x ≠ u₁ := by
    intro S hS x hx
    have hxR := hS hx
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1, (Finset.mem_erase.mp hxR).1⟩
  have hA_sub : A ⊆ R := Finset.filter_subset _ _
  have hB_sub : B ⊆ R := Finset.filter_subset _ _
  have hC_sub : C ⊆ R := Finset.filter_subset _ _
  have hA_prop : ∀ i : Fin A.card, H.Adj u₀ (eA.symm i).1 ∧ ¬ H.Adj u₁ (eA.symm i).1 :=
    fun i ↦ (Finset.mem_filter.mp (eA.symm i).2).2
  have hB_prop : ∀ j : Fin B.card, ¬ H.Adj u₀ (eB.symm j).1 ∧ H.Adj u₁ (eB.symm j).1 :=
    fun j ↦ (Finset.mem_filter.mp (eB.symm j).2).2
  have hC_prop : ∀ l : Fin C.card, H.Adj u₀ (eC.symm l).1 ∧ H.Adj u₁ (eC.symm l).1 :=
    fun l ↦ (Finset.mem_filter.mp (eC.symm l).2).2
  have hinj : Function.Injective inv := by
    intro p q hpq
    rcases p with bp | (i | j | l) <;> rcases q with bq | (i' | j' | l') <;> dsimp only [inv] at hpq
    · cases bp <;> cases bq <;> first | rfl | exact absurd hpq hu | exact absurd hpq hu.symm
    · cases bp <;> [exact absurd hpq.symm (hmemR hA_sub (eA.symm i').2).1;
        exact absurd hpq.symm (hmemR hA_sub (eA.symm i').2).2]
    · cases bp <;> [exact absurd hpq.symm (hmemR hB_sub (eB.symm j').2).1;
        exact absurd hpq.symm (hmemR hB_sub (eB.symm j').2).2]
    · cases bp <;> [exact absurd hpq.symm (hmemR hC_sub (eC.symm l').2).1;
        exact absurd hpq.symm (hmemR hC_sub (eC.symm l').2).2]
    · cases bq <;> [exact absurd hpq (hmemR hA_sub (eA.symm i).2).1;
        exact absurd hpq (hmemR hA_sub (eA.symm i).2).2]
    · exact congrArg (Sum.inr ∘ Sum.inl) (eA.symm.injective (Subtype.ext hpq))
    · exact absurd (hpq ▸ (hA_prop i).1) (hB_prop j').1
    · exact absurd (hpq ▸ (hC_prop l').2) (hA_prop i).2
    · cases bq <;> [exact absurd hpq (hmemR hB_sub (eB.symm j).2).1;
        exact absurd hpq (hmemR hB_sub (eB.symm j).2).2]
    · exact absurd (hpq ▸ (hA_prop i').1) (hB_prop j).1
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (eB.symm.injective (Subtype.ext hpq))
    · exact absurd (hpq ▸ (hC_prop l').1) (hB_prop j).1
    · cases bq <;> [exact absurd hpq (hmemR hC_sub (eC.symm l).2).1;
        exact absurd hpq (hmemR hC_sub (eC.symm l).2).2]
    · exact absurd (hpq ▸ (hC_prop l).2) (hA_prop i').2
    · exact absurd (hpq ▸ (hC_prop l).1) (hB_prop j').1
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (eC.symm.injective (Subtype.ext hpq))
  have hsurj : Function.Surjective inv := by
    intro x
    by_cases hx0 : x = u₀
    · exact ⟨.inl false, hx0.symm⟩
    by_cases hx1 : x = u₁
    · exact ⟨.inl true, hx1.symm⟩
    have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
    by_cases ha0 : H.Adj u₀ x
    · by_cases ha1 : H.Adj u₁ x
      · exact ⟨.inr (.inr (.inr (eC ⟨x, Finset.mem_filter.mpr ⟨hxR, ha0, ha1⟩⟩))), by simp [inv]⟩
      · exact ⟨.inr (.inl (eA ⟨x, Finset.mem_filter.mpr ⟨hxR, ha0, ha1⟩⟩)), by simp [inv]⟩
    · have ha1 : H.Adj u₁ x := (hcov x hxR).resolve_left ha0
      exact ⟨.inr (.inr (.inl (eB ⟨x, Finset.mem_filter.mpr ⟨hxR, ha0, ha1⟩⟩))), by simp [inv]⟩
  let eW := Equiv.ofBijective inv ⟨hinj, hsurj⟩
  refine (RelIso.symm ⟨eW, ?_⟩)
  intro p q
  change H.Adj (inv p) (inv q) ↔ (twoCenterGraph _ _ _ _).Adj p q
  have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y := fun x hx y hy ↦ hindep x hx y hy
  have hA_n : ∀ i : Fin A.card, ¬ H.Adj (eA.symm i).1 u₁ := fun i h ↦ (hA_prop i).2 h.symm
  have hB_n : ∀ j : Fin B.card, ¬ H.Adj (eB.symm j).1 u₀ := fun j h ↦ (hB_prop j).1 h.symm
  rcases p with bp | (i | j | l) <;> rcases q with bq | (i' | j' | l')
  · cases bp <;> cases bq <;>
      simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, adj_comm]
  · cases bp <;>
      simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, (hA_prop i').1, (hA_prop i').2]
  · cases bp <;>
      simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, (hB_prop j').1, (hB_prop j').2]
  · cases bp <;>
      simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, (hC_prop l').1, (hC_prop l').2]
  · cases bq <;> simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, (hA_prop i).1.symm,
      hA_n i]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hA_sub (eA.symm i).2) _ (hA_sub (eA.symm i').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hA_sub (eA.symm i).2) _ (hB_sub (eB.symm j').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hA_sub (eA.symm i).2) _ (hC_sub (eC.symm l').2)]
  · cases bq <;> simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv, (hB_prop j).2.symm,
      hB_n j]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hB_sub (eB.symm j).2) _ (hA_sub (eA.symm i').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hB_sub (eB.symm j).2) _ (hB_sub (eB.symm j').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hB_sub (eB.symm j).2) _ (hC_sub (eC.symm l').2)]
  · cases bq <;> simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      (hC_prop l).1.symm, (hC_prop l).2.symm]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hC_sub (eC.symm l).2) _ (hA_sub (eA.symm i').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hC_sub (eC.symm l).2) _ (hB_sub (eB.symm j').2)]
  · simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool, inv,
      hR_ind _ (hC_sub (eC.symm l).2) _ (hC_sub (eC.symm l').2)]

private def isoTwoCenterTo {e : Bool} {a b c : ℕ} {W : Type*}
    (H : SimpleGraph W)
    (toFun : Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c) → W)
    (invFun : W → Bool ⊕ (Fin a ⊕ Fin b ⊕ Fin c))
    (left_inv : ∀ x, invFun (toFun x) = x := by decide)
    (right_inv : ∀ y, toFun (invFun y) = y := by decide)
    (map_rel : ∀ x y, (twoCenterGraph e a b c).Adj x y ↔ H.Adj (toFun x) (toFun y) :=
      by decide) :
    twoCenterGraph e a b c ≃g H where
  toEquiv := ⟨toFun, invFun, left_inv, right_inv⟩
  map_rel_iff' {x y} := (map_rel x y).symm

private lemma isCPGraphFamily_twoCenter_true_zero :
    ∀ a b, b ≤ a → a ≤ 2 → IsCPGraphFamily (twoCenterGraph true a b 0)
  | 0, 0, _, _ => ⟨⟨1, by decide⟩, ⟨isoTwoCenterTo (⊤ : SimpleGraph (Fin 2))
      (fun | .inl false => 0 | .inl true => 1
           | .inr (.inl i) | .inr (.inr (.inl i)) | .inr (.inr (.inr i)) => i.elim0)
      (fun | 0 => .inl false | 1 => .inl true)⟩⟩
  | 1, 0, _, _ => ⟨⟨4, by decide⟩, ⟨isoTwoCenterTo (pathGraph 3)
      (fun | .inl false => 1 | .inl true => 2 | .inr (.inl 0) => 0
           | .inr (.inr (.inl i)) | .inr (.inr (.inr i)) => i.elim0)
      (fun | 0 => .inr (.inl 0) | 1 => .inl false | 2 => .inl true)⟩⟩
  | 2, 0, _, _ => ⟨⟨6, by decide⟩, ⟨isoTwoCenterTo (starGraph (0 : Fin 4))
      (fun | .inl false => 0 | .inl true => 1 | .inr (.inl 0) => 2 | .inr (.inl 1) => 3
           | .inr (.inr (.inl i)) | .inr (.inr (.inr i)) => i.elim0)
      (fun | 0 => .inl false | 1 => .inl true | 2 => .inr (.inl 0) | 3 => .inr (.inl 1))⟩⟩
  | 1, 1, _, _ => ⟨⟨8, by decide⟩, ⟨isoTwoCenterTo (pathGraph 4)
      (fun | .inl false => 1 | .inl true => 2 | .inr (.inl 0) => 0 | .inr (.inr (.inl 0)) => 3
           | .inr (.inr (.inr i)) => i.elim0)
      (fun | 0 => .inr (.inl 0) | 1 => .inl false | 2 => .inl true | 3 => .inr (.inr (.inl 0)))⟩⟩
  | 2, 1, _, _ => ⟨⟨16, by decide⟩, ⟨isoTwoCenterTo (doubleStar 1 2)
      (fun | .inl true => .inl none | .inr (.inr (.inl 0)) => .inl (some 0)
           | .inl false => .inr none | .inr (.inl 0) => .inr (some 0)
           | .inr (.inl 1) => .inr (some 1) | .inr (.inr (.inr i)) => i.elim0)
      (fun | .inl none => .inl true | .inl (some 0) => .inr (.inr (.inl 0))
           | .inr none => .inl false | .inr (some 0) => .inr (.inl 0)
           | .inr (some 1) => .inr (.inl 1))⟩⟩
  | 2, 2, _, _ => ⟨⟨17, by decide⟩, ⟨isoTwoCenterTo (doubleStar 2 2)
      (fun | .inl false => .inl none | .inr (.inl i) => .inl (some i)
           | .inl true => .inr none | .inr (.inr (.inl j)) => .inr (some j)
           | .inr (.inr (.inr i)) => i.elim0)
      (fun | .inl none => .inl false | .inl (some i) => .inr (.inl i)
           | .inr none => .inl true | .inr (some j) => .inr (.inr (.inl j)))⟩⟩
  | 0, b + 1, hba, _ | 1, b + 2, hba, _ | a + 3, b, _, ha => by omega

private lemma isCPGraphFamily_twoCenter_true_pos :
    ∀ a b c, 1 ≤ c → b ≤ a → a + c ≤ 2 → IsCPGraphFamily (twoCenterGraph true a b c)
  | 0, 0, 1, _, _, _ => ⟨⟨5, by decide⟩, ⟨isoTwoCenterTo (⊤ : SimpleGraph (Fin 3))
      (fun | .inl false => 0 | .inl true => 1 | .inr (.inr (.inr 0)) => 2
           | .inr (.inl i) | .inr (.inr (.inl i)) => i.elim0)
      (fun | 0 => .inl false | 1 => .inl true | 2 => .inr (.inr (.inr 0)))⟩⟩
  | 1, 0, 1, _, _, _ => ⟨⟨10, by decide⟩, ⟨isoTwoCenterTo (panGraph 3)
      (fun | .inr (.inl 0) => none | .inl false => some 0 | .inl true => some 1
           | .inr (.inr (.inr 0)) => some 2 | .inr (.inr (.inl i)) => i.elim0)
      (fun | none => .inr (.inl 0) | some 0 => .inl false | some 1 => .inl true
           | some 2 => .inr (.inr (.inr 0)))⟩⟩
  | 1, 1, 1, _, _, _ => ⟨⟨14, by decide⟩, ⟨isoTwoCenterTo bullGraph
      (fun | .inl false => 0 | .inl true => 1 | .inr (.inr (.inr 0)) => 2
           | .inr (.inl 0) => 3 | .inr (.inr (.inl 0)) => 4)
      (fun | 0 => .inl false | 1 => .inl true | 2 => .inr (.inr (.inr 0))
           | 3 => .inr (.inl 0) | 4 => .inr (.inr (.inl 0)))⟩⟩
  | 0, 0, 2, _, _, _ => ⟨⟨11, by decide⟩, ⟨isoTwoCenterTo diamondGraph
      (fun | .inr (.inr (.inr 0)) => 0 | .inl false => 1 | .inl true => 2
           | .inr (.inr (.inr 1)) => 3 | .inr (.inl i) | .inr (.inr (.inl i)) => i.elim0)
      (fun | 0 => .inr (.inr (.inr 0)) | 1 => .inl false | 2 => .inl true
           | 3 => .inr (.inr (.inr 1)))⟩⟩
  | _, _, 0, hc, _, _ | 0, _ + 1, _, _, hba, _ | 1, _ + 2, _, _, hba, _
  | 1, _, _ + 2, _, _, hac | _ + 2, _, _ + 1, _, _, hac | _, _, _ + 3, _, _, hac => by omega

private lemma isCPGraphFamily_twoCenter_false :
    ∀ a b c, b ≤ a → 1 ≤ a + c → 1 ≤ b + c → a + b + c ≤ 3 → ¬ (a = 0 ∧ b = 0 ∧ c = 3) →
      IsCPGraphFamily (twoCenterGraph false a b c)
  | 1, 1, 0, _, _, _, _, _ => ⟨⟨7, by decide⟩, ⟨isoTwoCenterTo twoK2Graph
      (fun | .inl false => .inl 0 | .inr (.inl 0) => .inl 1 | .inl true => .inr 0
           | .inr (.inr (.inl 0)) => .inr 1 | .inr (.inr (.inr i)) => i.elim0)
      (fun | .inl 0 => .inl false | .inl 1 => .inr (.inl 0) | .inr 0 => .inl true
           | .inr 1 => .inr (.inr (.inl 0)))⟩⟩
  | 2, 1, 0, _, _, _, _, _ => ⟨⟨12, by decide⟩, ⟨isoOfEquiv (W := Fin 2 ⊕ Fin 3)
      (fun | .inl true => .inl 0 | .inr (.inr (.inl 0)) => .inl 1 | .inr (.inl 0) => .inr 0
           | .inl false => .inr 1 | .inr (.inl 1) => .inr 2 | .inr (.inr (.inr i)) => i.elim0)
      (fun | .inl 0 => .inl true | .inl 1 => .inr (.inr (.inl 0)) | .inr 0 => .inr (.inl 0)
           | .inr 1 => .inl false | .inr 2 => .inr (.inl 1))
      (by decide) (by decide)
      (fun x y ↦ by
        rcases x with bx | (⟨i, hi⟩ | ⟨j, hj⟩ | ⟨_, hl⟩) <;>
          rcases y with by_ | (⟨i', hi'⟩ | ⟨j', hj'⟩ | ⟨_, hl'⟩) <;>
          (try rcases i with _ | _ | i) <;> (try rcases j with _ | j) <;>
          (try rcases i' with _ | _ | i') <;> (try rcases j' with _ | j') <;>
          first
          | omega
          | ((try cases bx) <;> (try cases by_) <;>
              simp [twoCenterGraph, twoCenterAdj, twoCenterAdjBool,
                cpGraphFamily, pathGraph_adj]))⟩⟩
  | 0, 0, 1, _, _, _, _, _ => ⟨⟨4, by decide⟩, ⟨isoTwoCenterTo (pathGraph 3)
      (fun | .inl false => 0 | .inr (.inr (.inr 0)) => 1 | .inl true => 2
           | .inr (.inl i) | .inr (.inr (.inl i)) => i.elim0)
      (fun | 0 => .inl false | 1 => .inr (.inr (.inr 0)) | 2 => .inl true)⟩⟩
  | 1, 0, 1, _, _, _, _, _ => ⟨⟨8, by decide⟩, ⟨isoTwoCenterTo (pathGraph 4)
      (fun | .inr (.inl 0) => 0 | .inl false => 1 | .inr (.inr (.inr 0)) => 2 | .inl true => 3
           | .inr (.inr (.inl i)) => i.elim0)
      (fun | 0 => .inr (.inl 0) | 1 => .inl false | 2 => .inr (.inr (.inr 0)) | 3 => .inl true)⟩⟩
  | 2, 0, 1, _, _, _, _, _ => ⟨⟨16, by decide⟩, ⟨isoTwoCenterTo (doubleStar 1 2)
      (fun | .inr (.inr (.inr 0)) => .inl none | .inl true => .inl (some 0)
           | .inl false => .inr none | .inr (.inl 0) => .inr (some 0)
           | .inr (.inl 1) => .inr (some 1) | .inr (.inr (.inl i)) => i.elim0)
      (fun | .inl none => .inr (.inr (.inr 0)) | .inl (some 0) => .inl true
           | .inr none => .inl false | .inr (some 0) => .inr (.inl 0)
           | .inr (some 1) => .inr (.inl 1))⟩⟩
  | 1, 1, 1, _, _, _, _, _ => ⟨⟨15, by decide⟩, ⟨isoTwoCenterTo (pathGraph 5)
      (fun | .inr (.inl 0) => 0 | .inl false => 1 | .inr (.inr (.inr 0)) => 2
           | .inl true => 3 | .inr (.inr (.inl 0)) => 4)
      (fun | 0 => .inr (.inl 0) | 1 => .inl false | 2 => .inr (.inr (.inr 0))
           | 3 => .inl true | 4 => .inr (.inr (.inl 0)))⟩⟩
  | 0, 0, 2, _, _, _, _, _ => ⟨⟨9, by decide⟩, ⟨isoTwoCenterTo (cycleGraph 4)
      (fun | .inl false => 0 | .inr (.inr (.inr 0)) => 1 | .inl true => 2
           | .inr (.inr (.inr 1)) => 3 | .inr (.inl i) | .inr (.inr (.inl i)) => i.elim0)
      (fun | 0 => .inl false | 1 => .inr (.inr (.inr 0)) | 2 => .inl true
           | 3 => .inr (.inr (.inr 1)))⟩⟩
  | 1, 0, 2, _, _, _, _, _ => ⟨⟨13, by decide⟩, ⟨isoTwoCenterTo (panGraph 4)
      (fun | .inr (.inl 0) => none | .inl false => some 0 | .inr (.inr (.inr 0)) => some 1
           | .inl true => some 2 | .inr (.inr (.inr 1)) => some 3 | .inr (.inr (.inl i)) => i.elim0)
      (fun | none => .inr (.inl 0) | some 0 => .inl false | some 1 => .inr (.inr (.inr 0))
           | some 2 => .inl true | some 3 => .inr (.inr (.inr 1)))⟩⟩
  | 0, 0, 3, _, _, _, _, hne => absurd ⟨rfl, rfl, rfl⟩ hne
  | 0, 0, 0, _, hac, _, _, _ => by omega
  | 1, 0, 0, _, _, hbc, _, _ => by omega
  | 2, 0, 0, _, _, hbc, _, _ => by omega
  | 3, 0, 0, _, _, hbc, _, _ => by omega
  | 0, _ + 1, _, hba, _, _, _, _ | 1, _ + 2, _, hba, _, _, _, _ | 2, _ + 3, _, hba, _, _, _, _ =>
      by omega
  | _ + 4, _, _, _, _, _, hsum, _ | _, _ + 2, _ + 1, _, _, _, hsum, _
  | _, _ + 1, _ + 2, _, _, _, hsum, _ | _, _, _ + 4, _, _, _, hsum, _
  | _ + 2, _ + 2, _, _, _, _, hsum, _ | _ + 3, _, _ + 1, _, _, _, hsum, _
  | _ + 2, _, _ + 2, _, _, _, hsum, _ => by omega

private lemma isCPGraphFamily_starGraph_fin :
    ∀ n : ℕ, 1 ≤ n → n ≤ 3 → IsCPGraphFamily (starGraph (0 : Fin (n + 1)))
  | 1, _, _ => ⟨⟨1, by decide⟩, ⟨isoOfEquiv (W := Fin 2) id id (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [starGraph_adj, cpGraphFamily])⟩⟩
  | 2, _, _ => ⟨⟨4, by decide⟩, ⟨isoOfEquiv (W := Fin 3)
      (fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2)
      (fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2) (by decide) (by decide)
      (fun x y ↦ by
        fin_cases x <;> fin_cases y <;> simp [starGraph_adj, cpGraphFamily, pathGraph_adj])⟩⟩
  | 3, _, _ => ⟨⟨6, by decide⟩, ⟨SimpleGraph.Iso.refl⟩⟩
  | 0, h1, _ | _ + 4, _, h3 => by omega

private lemma isCPGraphFamily_star {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u₀ : V} (hcard : Fintype.card V ≤ 4) (h2 : 2 ≤ Fintype.card V)
    (hstar : ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ (x = u₀ ∨ y = u₀)) :
    IsCPGraphFamily G := by
  classical
  have heq : G = starGraph u₀ := by
    ext x y
    rw [hstar, starGraph_adj]
  rw [heq]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : V ≃ Fin (m + 1) :=
    (Fintype.equivFinOfCardEq hm).trans
      (Equiv.swap ((Fintype.equivFinOfCardEq hm) u₀) 0)
  have he0 : e u₀ = 0 := by simp [e]
  have hiso : starGraph u₀ ≃g starGraph (0 : Fin (m + 1)) :=
    { toEquiv := e
      map_rel_iff' {x y} := by simp [starGraph_adj, ← he0] }
  rw [Iso.isCPGraphFamily_iff hiso]
  exact isCPGraphFamily_starGraph_fin m (by omega) (by omega)

private def partOf {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (x : V) : π.parts :=
  ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩

private lemma mem_partOf_self {V : Type*} [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) (x : V) :
    x ∈ (partOf π x).1 :=
  (π.mem_part_self (a := x)).mpr (Finset.mem_univ x)

private lemma eq_partOf_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {x : V} {P : π.parts} (hx : x ∈ P.1) :
    P = partOf π x :=
  Subtype.ext (π.part_eq_of_mem P.2 hx).symm

private lemma closedNeighborParts_pathGraph_zero {k : ℕ} (hk : 2 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    closedNeighborParts (pathGraph k) π ⟨0, by omega⟩ ⊆
      {partOf π ⟨0, by omega⟩, partOf π ⟨1, by omega⟩} := by
  intro P hP
  rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff] at hP
  obtain ⟨z, hzP, hzn⟩ := hP
  rw [(pathGraph k).mem_closedNeighborFinset, pathGraph_adj] at hzn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hzn with rfl | h1 | h2
  · exact Or.inl (eq_partOf_of_mem hzP)
  · have hz1 : z = ⟨1, by omega⟩ := Fin.ext h1.symm
    exact Or.inr (eq_partOf_of_mem (hz1 ▸ hzP))
  · dsimp at h2; omega

private lemma closedNeighborParts_pathGraph_last {k : ℕ} (hk : 2 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    closedNeighborParts (pathGraph k) π ⟨k - 1, by omega⟩ ⊆
      {partOf π ⟨k - 2, by omega⟩, partOf π ⟨k - 1, by omega⟩} := by
  intro P hP
  rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff] at hP
  obtain ⟨z, hzP, hzn⟩ := hP
  rw [(pathGraph k).mem_closedNeighborFinset, pathGraph_adj] at hzn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hzn with rfl | h1 | h2
  · exact Or.inr (eq_partOf_of_mem hzP)
  · have := z.isLt; dsimp at h1; omega
  · have hzk : z = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp at h2 ⊢; omega)
    exact Or.inl (eq_partOf_of_mem (hzk ▸ hzP))

private lemma not_k23_coalitionGraph_pathGraph {k : ℕ} (hk : 4 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k)))
    [DecidableRel ((pathGraph k).coalitionGraph π).Adj]
    {u₀ u₁ : π.parts} (hu : u₀ ≠ u₁)
    (hnadj : ¬ ((pathGraph k).coalitionGraph π).Adj u₀ u₁)
    (hC_three : (((Finset.univ.erase u₀).erase u₁).filter
      (fun x ↦ ((pathGraph k).coalitionGraph π).Adj u₀ x ∧
        ((pathGraph k).coalitionGraph π).Adj u₁ x)).card = 3) :
    False := by
  let H := (pathGraph k).coalitionGraph π
  let R := (Finset.univ.erase u₀).erase u₁
  let C := R.filter (fun x ↦ H.Adj u₀ x ∧ H.Adj u₁ x)
  obtain ⟨y₀, y₁, y₂, hy01, hy02, hy12, hC_eq⟩ := Finset.card_eq_three.mp hC_three
  have hy_inC : ∀ y : π.parts, y ∈ C ↔ y = y₀ ∨ y = y₁ ∨ y = y₂ := by
    intro y
    change y ∈ ((Finset.univ.erase u₀).erase u₁).filter
      (fun x ↦ ((pathGraph k).coalitionGraph π).Adj u₀ x ∧
        ((pathGraph k).coalitionGraph π).Adj u₁ x) ↔ y = y₀ ∨ y = y₁ ∨ y = y₂
    rw [hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hy_adj₀ : ∀ y ∈ C, H.Adj u₀ y := fun _ hy ↦ (Finset.mem_filter.mp hy).2.1
  have hy_adj₁ : ∀ y ∈ C, H.Adj u₁ y := fun _ hy ↦ (Finset.mem_filter.mp hy).2.2
  have hy_ne_u₀ : ∀ y ∈ C, y ≠ u₀ := fun y hy ↦ (H.ne_of_adj (hy_adj₀ y hy)).symm
  have hy_ne_u₁ : ∀ y ∈ C, y ≠ u₁ := fun y hy ↦ (H.ne_of_adj (hy_adj₁ y hy)).symm
  have hcover_contains_centers : ∀ {v₀ v₁ : π.parts},
      (∀ x y : π.parts, H.Adj x y → (x = v₀ ∨ x = v₁) ∨ (y = v₀ ∨ y = v₁)) →
      (u₀ = v₀ ∧ u₁ = v₁) ∨ (u₀ = v₁ ∧ u₁ = v₀) := by
    intro v₀ v₁ hvc
    have hcenter : ∀ u : π.parts, (∀ y ∈ C, H.Adj u y) → u = v₀ ∨ u = v₁ := by
      intro u hadjC
      by_contra hnot
      have hnot' : ¬ (u = v₀ ∨ u = v₁) := hnot
      have hy0v : y₀ = v₀ ∨ y₀ = v₁ :=
        (hvc u y₀ (hadjC y₀ ((hy_inC y₀).mpr (Or.inl rfl)))).resolve_left hnot'
      have hy1v : y₁ = v₀ ∨ y₁ = v₁ :=
        (hvc u y₁ (hadjC y₁ ((hy_inC y₁).mpr (Or.inr (Or.inl rfl))))).resolve_left hnot'
      have hy2v : y₂ = v₀ ∨ y₂ = v₁ :=
        (hvc u y₂ (hadjC y₂ ((hy_inC y₂).mpr (Or.inr (Or.inr rfl))))).resolve_left hnot'
      rcases hy0v with h0 | h0 <;> rcases hy1v with h1 | h1 <;> rcases hy2v with h2 | h2
      · exact hy01 (h0.trans h1.symm)
      · exact hy01 (h0.trans h1.symm)
      · exact hy02 (h0.trans h2.symm)
      · exact hy12 (h1.trans h2.symm)
      · exact hy12 (h1.trans h2.symm)
      · exact hy02 (h0.trans h2.symm)
      · exact hy01 (h0.trans h1.symm)
      · exact hy01 (h0.trans h1.symm)
    rcases hcenter u₀ hy_adj₀ with h0 | h0 <;> rcases hcenter u₁ hy_adj₁ with h1 | h1
    · exact absurd (h0.trans h1.symm) hu
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hu
  have h01 : ⟨0, by omega⟩ ∈ u₀.1 ∪ u₁.1 ∧ ⟨1, by omega⟩ ∈ u₀.1 ∪ u₁.1 := by
    have hc := hcover_contains_centers fun x y hadj ↦ by
      rcases coalition_mem_closedNeighborParts (pathGraph k) π ⟨0, by omega⟩ hadj with hx | hy
      · exact Or.inl (by simpa using closedNeighborParts_pathGraph_zero (by omega) π hx)
      · exact Or.inr (by simpa using closedNeighborParts_pathGraph_zero (by omega) π hy)
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      exact ⟨Finset.mem_union_left _ (mem_partOf_self π ⟨0, by omega⟩),
        Finset.mem_union_right _ (mem_partOf_self π ⟨1, by omega⟩)⟩
    · rw [h0, h1]
      exact ⟨Finset.mem_union_right _ (mem_partOf_self π ⟨0, by omega⟩),
        Finset.mem_union_left _ (mem_partOf_self π ⟨1, by omega⟩)⟩
  have hlast : ⟨k - 2, by omega⟩ ∈ u₀.1 ∪ u₁.1 ∧ ⟨k - 1, by omega⟩ ∈ u₀.1 ∪ u₁.1 := by
    have hc := hcover_contains_centers fun x y hadj ↦ by
      rcases coalition_mem_closedNeighborParts (pathGraph k) π ⟨k - 1, by omega⟩ hadj with hx | hy
      · exact Or.inl (by simpa using closedNeighborParts_pathGraph_last (by omega) π hx)
      · exact Or.inr (by simpa using closedNeighborParts_pathGraph_last (by omega) π hy)
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      exact ⟨Finset.mem_union_left _ (mem_partOf_self π ⟨k - 2, by omega⟩),
        Finset.mem_union_right _ (mem_partOf_self π ⟨k - 1, by omega⟩)⟩
    · rw [h0, h1]
      exact ⟨Finset.mem_union_right _ (mem_partOf_self π ⟨k - 2, by omega⟩),
        Finset.mem_union_left _ (mem_partOf_self π ⟨k - 1, by omega⟩)⟩
  have hn_dom0 : ¬ (pathGraph k).IsDominatingSet (u₀.1 : Set (Fin k)) :=
    (hy_adj₀ y₀ ((hy_inC y₀).mpr (Or.inl rfl))).2.1
  have hn_dom1 : ¬ (pathGraph k).IsDominatingSet (u₁.1 : Set (Fin k)) :=
    (hy_adj₁ y₀ ((hy_inC y₀).mpr (Or.inl rfl))).2.1
  have hn_dom01 : ¬ (pathGraph k).IsDominatingSet
      ((u₀.1 ∪ u₁.1 : Finset (Fin k)) : Set (Fin k)) := by
    intro hdom
    rw [Finset.coe_union] at hdom
    exact hnadj ⟨Finset.disjoint_coe.mpr (π.disjoint u₀.2 u₁.2 (Subtype.coe_ne_coe.mpr hu)),
      hn_dom0, hn_dom1, hdom⟩
  obtain ⟨w, hw⟩ := exists_disjoint_closedNeighborFinset hn_dom01
  have hw_not_mem : w ∉ u₀.1 ∪ u₁.1 := fun hmem ↦
    Finset.disjoint_left.mp hw hmem ((pathGraph k).self_mem_closedNeighborFinset w)
  have hw_ge2 : 2 ≤ w.val := by
    by_contra hlt
    rcases (by omega : w.val = 0 ∨ w.val = 1) with hw0 | hw1
    · exact hw_not_mem ((Fin.ext hw0 : w = ⟨0, by omega⟩) ▸ h01.1)
    · exact hw_not_mem ((Fin.ext hw1 : w = ⟨1, by omega⟩) ▸ h01.2)
  have hw_lt : w.val + 1 < k := by
    by_contra hge
    rcases (by omega : w.val = k - 2 ∨ w.val = k - 1) with hw2 | hw1
    · exact hw_not_mem ((Fin.ext hw2 : w = ⟨k - 2, by omega⟩) ▸ hlast.1)
    · exact hw_not_mem ((Fin.ext hw1 : w = ⟨k - 1, by omega⟩) ▸ hlast.2)
  have hw_u₀ : Disjoint u₀.1 ((pathGraph k).closedNeighborFinset w) :=
    hw.mono_left Finset.subset_union_left
  have hy_hit : ∀ y ∈ C, ∃ z ∈ y.1,
      z = ⟨w.val - 1, by omega⟩ ∨ z = w ∨ z = ⟨w.val + 1, by omega⟩ := by
    intro y hy
    have hmem := adj_mem_closedNeighborParts hw_u₀ (hy_adj₀ y hy)
    rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff] at hmem
    obtain ⟨z, hzy, hzw⟩ := hmem
    rw [(pathGraph k).mem_closedNeighborFinset, pathGraph_adj] at hzw
    refine ⟨z, hzy, ?_⟩
    rcases hzw with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Fin.ext h1.symm))
    · have := z.isLt
      exact Or.inl (Fin.ext (by dsimp; omega))
  obtain ⟨z₀, hz₀, hzw₀⟩ := hy_hit y₀ ((hy_inC y₀).mpr (Or.inl rfl))
  obtain ⟨z₁, hz₁, hzw₁⟩ := hy_hit y₁ ((hy_inC y₁).mpr (Or.inr (Or.inl rfl)))
  obtain ⟨z₂, hz₂, hzw₂⟩ := hy_hit y₂ ((hy_inC y₂).mpr (Or.inr (Or.inr rfl)))
  have hz_ne01 : z₀ ≠ z₁ := fun h ↦
    Finset.disjoint_left.mp (π.disjoint y₀.2 y₁.2 (Subtype.coe_ne_coe.mpr hy01)) hz₀ (h ▸ hz₁)
  have hz_ne02 : z₀ ≠ z₂ := fun h ↦
    Finset.disjoint_left.mp (π.disjoint y₀.2 y₂.2 (Subtype.coe_ne_coe.mpr hy02)) hz₀ (h ▸ hz₂)
  have hz_ne12 : z₁ ≠ z₂ := fun h ↦
    Finset.disjoint_left.mp (π.disjoint y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hy12)) hz₁ (h ▸ hz₂)
  have hval_ne01 : z₀.val ≠ z₁.val := Fin.val_ne_of_ne hz_ne01
  have hval_ne02 : z₀.val ≠ z₂.val := Fin.val_ne_of_ne hz_ne02
  have hval_ne12 : z₁.val ≠ z₂.val := Fin.val_ne_of_ne hz_ne12
  have hval_of : ∀ {z : Fin k},
      (z = ⟨w.val - 1, by omega⟩ ∨ z = w ∨ z = ⟨w.val + 1, by omega⟩) →
      z.val = w.val - 1 ∨ z.val = w.val ∨ z.val = w.val + 1 := by
    intro z h
    rcases h with rfl | rfl | rfl <;> simp
  have hv₀ := hval_of hzw₀
  have hv₁ := hval_of hzw₁
  have hv₂ := hval_of hzw₂
  have hbase : ∃ P₁ ∈ C, ∃ P₂ ∈ C, P₁ ≠ P₂ ∧
      ⟨w.val - 1, by omega⟩ ∈ P₁.1 ∧ w ∈ P₂.1 := by
    have hdisj_self : ∀ {P : π.parts}, P ∈ C →
        ∀ {u v : Fin k}, u ∈ P.1 → v ∈ P.1 → u.val = w.val - 1 → v.val = w.val → False := by
      intro P hPC u v huP hvP hu_val hv_val
      have check_two : ∀ {Q₁ Q₂ : π.parts} {x₁ x₂ : Fin k},
          Q₁ ≠ P → Q₂ ≠ P → x₁ ∈ Q₁.1 → x₂ ∈ Q₂.1 →
          (x₁.val = w.val - 1 ∨ x₁.val = w.val ∨ x₁.val = w.val + 1) →
          (x₂.val = w.val - 1 ∨ x₂.val = w.val ∨ x₂.val = w.val + 1) →
          x₁.val ≠ x₂.val → False := by
        intro Q₁ Q₂ x₁ x₂ hQ₁ hQ₂ hx₁ hx₂ hvx₁ hvx₂ hne
        have hx₁_ne_u : x₁.val ≠ u.val := fun h ↦
          Finset.disjoint_left.mp (π.disjoint Q₁.2 P.2 (Subtype.coe_ne_coe.mpr hQ₁))
            hx₁ ((Fin.ext h : x₁ = u) ▸ huP)
        have hx₁_ne_v : x₁.val ≠ v.val := fun h ↦
          Finset.disjoint_left.mp (π.disjoint Q₁.2 P.2 (Subtype.coe_ne_coe.mpr hQ₁))
            hx₁ ((Fin.ext h : x₁ = v) ▸ hvP)
        have hx₂_ne_u : x₂.val ≠ u.val := fun h ↦
          Finset.disjoint_left.mp (π.disjoint Q₂.2 P.2 (Subtype.coe_ne_coe.mpr hQ₂))
            hx₂ ((Fin.ext h : x₂ = u) ▸ huP)
        have hx₂_ne_v : x₂.val ≠ v.val := fun h ↦
          Finset.disjoint_left.mp (π.disjoint Q₂.2 P.2 (Subtype.coe_ne_coe.mpr hQ₂))
            hx₂ ((Fin.ext h : x₂ = v) ▸ hvP)
        omega
      rcases (hy_inC P).mp hPC with rfl | rfl | rfl
      · exact check_two hy01.symm hy02.symm hz₁ hz₂ hv₁ hv₂ hval_ne12
      · exact check_two hy01 hy12.symm hz₀ hz₂ hv₀ hv₂ hval_ne02
      · exact check_two hy02 hy12 hz₀ hz₁ hv₀ hv₁ hval_ne01
    have hcov_wm1 : z₀.val = w.val - 1 ∨ z₁.val = w.val - 1 ∨ z₂.val = w.val - 1 := by omega
    have hcov_w : z₀.val = w.val ∨ z₁.val = w.val ∨ z₂.val = w.val := by omega
    have hex1 : ∃ P₁ ∈ C, ⟨w.val - 1, by omega⟩ ∈ P₁.1 := by
      rcases hcov_wm1 with h | h | h
      · exact ⟨y₀, (hy_inC y₀).mpr (Or.inl rfl), (Fin.ext h : z₀ = ⟨w.val - 1, by omega⟩) ▸ hz₀⟩
      · exact ⟨y₁, (hy_inC y₁).mpr (Or.inr (Or.inl rfl)),
          (Fin.ext h : z₁ = ⟨w.val - 1, by omega⟩) ▸ hz₁⟩
      · exact ⟨y₂, (hy_inC y₂).mpr (Or.inr (Or.inr rfl)),
          (Fin.ext h : z₂ = ⟨w.val - 1, by omega⟩) ▸ hz₂⟩
    have hex2 : ∃ P₂ ∈ C, w ∈ P₂.1 := by
      rcases hcov_w with h | h | h
      · exact ⟨y₀, (hy_inC y₀).mpr (Or.inl rfl), (Fin.ext h : z₀ = w) ▸ hz₀⟩
      · exact ⟨y₁, (hy_inC y₁).mpr (Or.inr (Or.inl rfl)), (Fin.ext h : z₁ = w) ▸ hz₁⟩
      · exact ⟨y₂, (hy_inC y₂).mpr (Or.inr (Or.inr rfl)), (Fin.ext h : z₂ = w) ▸ hz₂⟩
    obtain ⟨P₁, hP₁C, huP₁⟩ := hex1
    obtain ⟨P₂, hP₂C, hvP₂⟩ := hex2
    exact ⟨P₁, hP₁C, P₂, hP₂C, fun hPeq ↦
      hdisj_self hP₁C huP₁ (hPeq ▸ hvP₂) rfl rfl, huP₁, hvP₂⟩
  have hstep : ∀ (a : ℕ) (ha : a + 2 < k) {P₁ P₂ : π.parts},
      P₁ ∈ C → P₂ ∈ C → P₁ ≠ P₂ →
      ⟨a + 1, by omega⟩ ∈ P₁.1 → ⟨a + 2, by omega⟩ ∈ P₂.1 →
      ∃ P₃ ∈ C, P₃ ≠ P₁ ∧ ⟨a, by omega⟩ ∈ P₃.1 := by
    intro a ha P₁ P₂ hP₁C hP₂C hP₁₂ ha1 ha2
    have hex3 : ∃ P₃ ∈ C, P₃ ≠ P₁ ∧ P₃ ≠ P₂ := by
      rcases (hy_inC P₁).mp hP₁C with h1 | h1 | h1 <;>
        rcases (hy_inC P₂).mp hP₂C with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hP₁₂
      · exact ⟨y₂, (hy_inC y₂).mpr (Or.inr (Or.inr rfl)), h1 ▸ hy02.symm, h2 ▸ hy12.symm⟩
      · exact ⟨y₁, (hy_inC y₁).mpr (Or.inr (Or.inl rfl)), h1 ▸ hy01.symm, h2 ▸ hy12⟩
      · exact ⟨y₂, (hy_inC y₂).mpr (Or.inr (Or.inr rfl)), h1 ▸ hy12.symm, h2 ▸ hy02.symm⟩
      · exact absurd (h1.trans h2.symm) hP₁₂
      · exact ⟨y₀, (hy_inC y₀).mpr (Or.inl rfl), h1 ▸ hy01, h2 ▸ hy02⟩
      · exact ⟨y₁, (hy_inC y₁).mpr (Or.inr (Or.inl rfl)), h1 ▸ hy12, h2 ▸ hy01.symm⟩
      · exact ⟨y₀, (hy_inC y₀).mpr (Or.inl rfl), h1 ▸ hy02, h2 ▸ hy01⟩
      · exact absurd (h1.trans h2.symm) hP₁₂
    obtain ⟨P₃, hP₃C, hP₃₁, hP₃₂⟩ := hex3
    have hnot_P₃ : ⟨a + 1, by omega⟩ ∉ P₃.1 ∧ ⟨a + 2, by omega⟩ ∉ P₃.1 :=
      ⟨fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₁.2 P₃.2 (Subtype.coe_ne_coe.mpr hP₃₁.symm)) ha1 hm,
       fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₂.2 P₃.2 (Subtype.coe_ne_coe.mpr hP₃₂.symm)) ha2 hm⟩
    have hnot_u₀ : ⟨a + 1, by omega⟩ ∉ u₀.1 ∧ ⟨a + 2, by omega⟩ ∉ u₀.1 :=
      ⟨fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₁.2 u₀.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₀ P₁ hP₁C))) ha1 hm,
       fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₂.2 u₀.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₀ P₂ hP₂C))) ha2 hm⟩
    have hnot_u₁ : ⟨a + 1, by omega⟩ ∉ u₁.1 ∧ ⟨a + 2, by omega⟩ ∉ u₁.1 :=
      ⟨fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₁.2 u₁.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₁ P₁ hP₁C))) ha1 hm,
       fun hm ↦ Finset.disjoint_left.mp
          (π.disjoint P₂.2 u₁.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₁ P₂ hP₂C))) ha2 hm⟩
    have hdom_hit : ∀ {U : π.parts}, (pathGraph k).IsDominatingSet ((U.1 : Set (Fin k)) ∪ P₃.1) →
        ⟨a + 1, by omega⟩ ∉ U.1 → ⟨a + 2, by omega⟩ ∉ U.1 → ⟨a, by omega⟩ ∈ U.1 ∪ P₃.1 := by
      intro U hdom hn1 hn2
      by_cases hmem : ⟨a + 1, by omega⟩ ∈ (U.1 : Set (Fin k)) ∪ P₃.1
      · rcases hmem with h1 | h1
        · exact absurd h1 hn1
        · exact absurd h1 hnot_P₃.1
      · obtain ⟨z, hz, hadj⟩ := hdom ⟨a + 1, by omega⟩ hmem
        rw [pathGraph_adj] at hadj
        have hz_eq : z = ⟨a, by omega⟩ := by
          rcases hadj with h1 | h2
          · have hz2 : z = ⟨a + 2, by omega⟩ := Fin.ext h1.symm
            rw [hz2] at hz
            rcases hz with h | h
            · exact absurd h hn2
            · exact absurd h hnot_P₃.2
          · have := z.isLt
            exact Fin.ext (by dsimp at h2 ⊢; omega)
        rw [hz_eq] at hz
        exact Finset.mem_union.mpr (hz.imp Finset.mem_coe.mp Finset.mem_coe.mp)
    have ha_u₀ := hdom_hit (hy_adj₀ P₃ hP₃C).2.2.2 hnot_u₀.1 hnot_u₀.2
    have ha_u₁ := hdom_hit (hy_adj₁ P₃ hP₃C).2.2.2 hnot_u₁.1 hnot_u₁.2
    refine ⟨P₃, hP₃C, hP₃₁, ?_⟩
    by_contra ha_notP₃
    have ha0 : ⟨a, by omega⟩ ∈ u₀.1 := (Finset.mem_union.mp ha_u₀).resolve_right ha_notP₃
    have ha1 : ⟨a, by omega⟩ ∈ u₁.1 := (Finset.mem_union.mp ha_u₁).resolve_right ha_notP₃
    exact Finset.disjoint_left.mp (π.disjoint u₀.2 u₁.2 (Subtype.coe_ne_coe.mpr hu)) ha0 ha1
  have hind : ∀ d : ℕ, d ≤ w.val - 1 →
      ∃ P₁ ∈ C, ∃ P₂ ∈ C, P₁ ≠ P₂ ∧
        ⟨w.val - 1 - d, by omega⟩ ∈ P₁.1 ∧ ⟨w.val - d, by omega⟩ ∈ P₂.1 := by
    intro d hd
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      obtain ⟨P₁, hP₁C, P₂, hP₂C, hP₁₂, hm1, hm2⟩ := ih (by omega)
      have hm1' : ⟨(w.val - 1 - (d + 1)) + 1, by omega⟩ ∈ P₁.1 := by
        convert hm1 using 2; omega
      have hm2' : ⟨(w.val - 1 - (d + 1)) + 2, by omega⟩ ∈ P₂.1 := by
        convert hm2 using 2; omega
      obtain ⟨P₃, hP₃C, hP₃₁, hm0⟩ :=
        hstep (w.val - 1 - (d + 1)) (by omega) hP₁C hP₂C hP₁₂ hm1' hm2'
      refine ⟨P₃, hP₃C, P₁, hP₁C, hP₃₁, hm0, ?_⟩
      convert hm1 using 2; omega
  obtain ⟨P₁, hP₁C, _, _, _, h0_in_P₁, _⟩ := hind (w.val - 1) (le_refl _)
  have h0_eq : (⟨w.val - 1 - (w.val - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h0_eq] at h0_in_P₁
  rcases Finset.mem_union.mp h01.1 with h0 | h0
  · exact Finset.disjoint_left.mp
      (π.disjoint u₀.2 P₁.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₀ P₁ hP₁C).symm)) h0 h0_in_P₁
  · exact Finset.disjoint_left.mp
      (π.disjoint u₁.2 P₁.2 (Subtype.coe_ne_coe.mpr (hy_ne_u₁ P₁ hP₁C).symm)) h0 h0_in_P₁

/-- Every coalition graph $\mathrm{CG}(P_k, \pi)$ of a path $P_k$ ($k \ge 1$) belongs to the
$18$-graph family $\mathcal{F}$. -/
theorem isCPGraphFamily_coalitionGraph_pathGraph {k : ℕ} (hk : 1 ≤ k)
    (π : Finpartition (Finset.univ : Finset (Fin k)))
    (hπ : (pathGraph k).IsCoalitionPartition π) :
    IsCPGraphFamily ((pathGraph k).coalitionGraph π) := by
  classical
  let H := (pathGraph k).coalitionGraph π
  change IsCPGraphFamily H
  by_cases hk1 : k = 1
  · subst hk1
    have hcard1 : Fintype.card π.parts = 1 := by
      rw [Fintype.card_coe]
      have hle := π.card_parts_le_card.trans_eq (by simp : (Finset.univ : Finset (Fin 1)).card = 1)
      have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty (by decide))
      omega
    obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hiso : H ≃g (⊤ : SimpleGraph (Fin 1)) :=
      isoOfEquiv (W := Fin 1) (fun _ ↦ (0 : Fin 1)) (fun _ ↦ v₀)
        (fun x ↦ (hv₀ x).symm) (fun i ↦ Subsingleton.elim 0 i)
        (fun a b ↦ by rw [hv₀ a, hv₀ b]; simp)
    exact ⟨⟨0, by decide⟩, ⟨hiso⟩⟩
  by_cases hk2 : k = 2
  · subst hk2
    have hcard2 : Fintype.card π.parts = 2 := by
      rw [Fintype.card_coe]
      have hle := π.card_parts_le_card.trans_eq (by simp : (Finset.univ : Finset (Fin 2)).card = 2)
      have hge := two_le_card_parts_of_isCoalitionPartition (by simp) hπ
      omega
    have hbot : H = ⊥ := by
      ext A B
      simp only [bot_adj, iff_false]
      intro hadj
      obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts A.2
      have hdomA : (pathGraph 2).IsDominatingSet (A.1 : Set (Fin 2)) := by
        intro w hw
        refine ⟨x, hx, ?_⟩
        have hwx : w ≠ x := fun h ↦ hw (h ▸ Finset.mem_coe.mpr hx)
        fin_cases w <;> fin_cases x <;> first | exact absurd rfl hwx | decide
      exact hadj.2.1 hdomA
    have hiso : H ≃g (⊥ : SimpleGraph (Fin 2)) := by
      rw [hbot]
      exact ⟨Fintype.equivFinOfCardEq hcard2, by simp⟩
    exact ⟨⟨2, by decide⟩, ⟨hiso⟩⟩
  by_cases hk3 : k = 3
  · subst hk3
    have hsing : ∀ A ∈ π.parts, A.card = 1 := by
      intro A hA
      by_contra hne1
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
      have hge2 : 2 ≤ A.card := by omega
      have hdomA : (pathGraph 3).IsDominatingSet (A : Set (Fin 3)) := by
        have hall : ∀ S : Finset (Fin 3), 2 ≤ S.card →
            (pathGraph 3).IsDominatingSet (S : Set (Fin 3)) := by decide
        exact hall A hge2
      exact hne1 (hπ.2 A hA hdomA)
    have hpart_eq : ∀ u : Fin 3, (partOf π u).1 = {u} := fun u ↦
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_partOf_self π u))
        (by rw [hsing _ (partOf π u).2]; simp)).symm
    have hpart_inj : Function.Injective (partOf π) := by
      intro u v huv
      have hu : u ∈ ({v} : Finset (Fin 3)) := by
        rw [← hpart_eq v, ← huv]; exact mem_partOf_self π u
      exact Finset.mem_singleton.mp hu
    have hpart_surj : Function.Surjective (partOf π) := by
      intro P
      obtain ⟨u, hu⟩ := π.nonempty_of_mem_parts P.2
      exact ⟨u, (eq_partOf_of_mem hu).symm⟩
    let e3 : Fin 3 ≃ π.parts := Equiv.ofBijective (partOf π) ⟨hpart_inj, hpart_surj⟩
    have hadj_iff : ∀ u v : Fin 3, H.Adj (partOf π u) (partOf π v) ↔
        ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by
      intro u v
      have hcoal : H.Adj (partOf π u) (partOf π v) ↔
          (pathGraph 3).IsCoalition (({u} : Finset (Fin 3)) : Set (Fin 3))
            (({v} : Finset (Fin 3)) : Set (Fin 3)) := by
        simp only [H, coalitionGraph_adj_iff, hpart_eq]
      rw [hcoal]
      fin_cases u <;> fin_cases v <;> decide
    let G3 : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
    have hiso1 : H ≃g G3 := RelIso.symm ⟨e3, fun {u v} ↦ hadj_iff u v⟩
    have hiso2 : G3 ≃g ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
      ⟨{ toFun := fun | ⟨1, _⟩ => .inl 0 | ⟨0, _⟩ => .inr 0 | ⟨2, _⟩ => .inr 1
         invFun := fun | .inl _ => 1 | .inr ⟨0, _⟩ => 0 | .inr ⟨1, _⟩ => 2
         left_inv := fun u ↦ by fin_cases u <;> rfl
         right_inv := fun x ↦ by rcases x with u | u <;> fin_cases u <;> rfl },
       fun {u v} ↦ by fin_cases u <;> fin_cases v <;> simp [G3]⟩
    exact ⟨⟨3, by decide⟩, ⟨hiso1.trans hiso2⟩⟩
  have hk4 : 4 ≤ k := by omega
  have hnondom : ∀ A : π.parts, ¬ (pathGraph k).IsDominatingSet (A.1 : Set (Fin k)) := by
    intro A hdom
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hπ.2 A.1 A.2 hdom)
    have hcardV := card_le_degree_add_one_of_isDominatingSet_singleton (pathGraph k)
      (by simpa [hv] using hdom)
    have hdeg := (pathGraph k).degree_le_maxDegree v
    have hmax := maxDegree_pathGraph_le_two k
    rw [Fintype.card_fin] at hcardV
    omega
  have hdeg_pos : ∀ A : π.parts, 1 ≤ H.degree A := by
    intro A
    obtain ⟨B, hB, hcoal⟩ := hπ.1 A.1 A.2 (hnondom A)
    exact Finset.card_pos.mpr ⟨⟨B, hB⟩, (mem_neighborFinset H A ⟨B, hB⟩).mpr hcoal⟩
  have hdeg_le3 : ∀ A : π.parts, H.degree A ≤ 3 := by
    intro A
    have h1 := maxDegree_coalitionGraph_le (pathGraph k) π hπ
    change H.maxDegree ≤ (pathGraph k).maxDegree + 1 at h1
    have h2 := maxDegree_pathGraph_le_two k
    have h3 := H.degree_le_maxDegree A
    omega
  have hcard_le6 : Fintype.card π.parts ≤ 6 := by
    rw [Fintype.card_coe]
    exact (card_le_coalitionNumber_of_isCoalitionPartition hπ).trans
      (coalitionNumber_le_six_pathGraph k)
  let u₀ := partOf π ⟨0, by omega⟩
  let u₁ := partOf π ⟨1, by omega⟩
  have hcov : ∀ x y : π.parts, H.Adj x y → (x = u₀ ∨ x = u₁) ∨ (y = u₀ ∨ y = u₁) := by
    intro x y hadj
    rcases coalition_mem_closedNeighborParts (pathGraph k) π ⟨0, by omega⟩ hadj with hx | hy
    · exact Or.inl (by simpa using closedNeighborParts_pathGraph_zero (by omega) π hx)
    · exact Or.inr (by simpa using closedNeighborParts_pathGraph_zero (by omega) π hy)
  by_cases hu : u₀ = u₁
  · have hcard2 : 2 ≤ Fintype.card π.parts := by
      rw [Fintype.card_coe]
      exact two_le_card_parts_of_isCoalitionPartition (by simp; omega) hπ
    have hstar : ∀ x y : π.parts, H.Adj x y ↔ x ≠ y ∧ (x = u₀ ∨ y = u₀) := by
      intro x y
      refine ⟨fun hadj ↦ ⟨H.ne_of_adj hadj, ?_⟩, fun ⟨hne, hxy⟩ ↦ ?_⟩
      · rcases hcov x y hadj with (rfl | h) | (rfl | h)
        · exact Or.inl rfl
        · exact Or.inl (h.trans hu.symm)
        · exact Or.inr rfl
        · exact Or.inr (h.trans hu.symm)
      · rcases hxy with rfl | rfl
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hdeg_pos y)
          have hzy : H.Adj y z := (mem_neighborFinset H y z).mp hz
          rcases hcov y z hzy with (rfl | h) | (rfl | h)
          · exact absurd rfl hne.symm
          · exact absurd (h.trans hu.symm) hne.symm
          · exact hzy.symm
          · rw [h, hu.symm] at hzy
            exact hzy.symm
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hdeg_pos x)
          have hxz : H.Adj x z := (mem_neighborFinset H x z).mp hz
          rcases hcov x z hxz with (rfl | h) | (rfl | h)
          · exact absurd rfl hne
          · exact absurd (h.trans hu.symm) hne
          · exact hxz
          · rw [h, hu.symm] at hxz
            exact hxz
    have hcard4 : Fintype.card π.parts ≤ 4 := by
      have hsub : Finset.univ.erase u₀ ⊆ H.neighborFinset u₀ := by
        intro x hx
        exact (mem_neighborFinset H u₀ x).mpr
          ((hstar u₀ x).mpr ⟨(Finset.mem_erase.mp hx).1.symm, Or.inl rfl⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
        H.card_neighborFinset_eq_degree] at hle
      have := hdeg_le3 u₀
      omega
    exact isCPGraphFamily_star hcard4 hcard2 hstar
  · let R := (Finset.univ.erase u₀).erase u₁
    have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y := by
      intro x hx y hy hadj
      have hx₀ : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx₁ : x ≠ u₁ := (Finset.mem_erase.mp hx).1
      have hy₀ : y ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy₁ : y ≠ u₁ := (Finset.mem_erase.mp hy).1
      rcases hcov x y hadj with (h | h) | (h | h) <;> tauto
    have hR_cov : ∀ x ∈ R, H.Adj u₀ x ∨ H.Adj u₁ x := by
      intro x hx
      have hx₀ : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx₁ : x ≠ u₁ := (Finset.mem_erase.mp hx).1
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hdeg_pos x)
      have hxy : H.Adj x y := (mem_neighborFinset H x y).mp hy
      rcases hcov x y hxy with (h | h) | (rfl | rfl)
      · exact absurd h hx₀
      · exact absurd h hx₁
      · exact Or.inl hxy.symm
      · exact Or.inr hxy.symm
    let A := R.filter (fun x ↦ H.Adj u₀ x ∧ ¬ H.Adj u₁ x)
    let B := R.filter (fun x ↦ ¬ H.Adj u₀ x ∧ H.Adj u₁ x)
    let C := R.filter (fun x ↦ H.Adj u₀ x ∧ H.Adj u₁ x)
    have hiso := isoTwoCenterOfPartition H hu hR_ind hR_cov
    rw [Iso.isCPGraphFamily_iff hiso]
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_filter.mp hxA).2.2 (Finset.mem_filter.mp hxB).2.2
    have hdisjAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_filter.mp hxA).2.2 (Finset.mem_filter.mp hxC).2.2
    have hdisjBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact (Finset.mem_filter.mp hxB).2.1 (Finset.mem_filter.mp hxC).2.1
    have hR_union : A ∪ B ∪ C = R := by
      ext x
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      refine ⟨?_, fun hxR ↦ ?_⟩
      · rintro ((⟨hxR, _⟩ | ⟨hxR, _⟩) | ⟨hxR, _⟩) <;> exact hxR
      · by_cases h0 : H.Adj u₀ x <;> by_cases h1 : H.Adj u₁ x
        · exact Or.inr ⟨hxR, h0, h1⟩
        · exact Or.inl (Or.inl ⟨hxR, h0, h1⟩)
        · exact Or.inl (Or.inr ⟨hxR, h0, h1⟩)
        · exact absurd (hR_cov x hxR) (by tauto)
    have hR_card : A.card + B.card + C.card ≤ 4 := by
      have hc : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
          Finset.card_union_of_disjoint hdisjAB]
      rw [← hc, hR_union]
      have hR_le : R.card ≤ Fintype.card π.parts - 2 := by
        dsimp only [R]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ u₁⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
        omega
      omega
    by_cases hadj₀₁ : H.Adj u₀ u₁
    · simp only [decide_eq_true hadj₀₁]
      have hAC_le : A.card + C.card ≤ 2 := by
        have hsub : insert u₁ (A ∪ C) ⊆ H.neighborFinset u₀ := by
          intro x hx
          rw [mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_union, A, C, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact hadj₀₁
          · exact h
          · exact h
        have hu₁_not : u₁ ∉ A ∪ C := fun h ↦ by
          rcases Finset.mem_union.mp h with hA | hC
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hC).1).1 rfl
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_union_of_disjoint hdisjAC,
          H.card_neighborFinset_eq_degree] at hle
        have := hdeg_le3 u₀
        omega
      have hBC_le : B.card + C.card ≤ 2 := by
        have hsub : insert u₀ (B ∪ C) ⊆ H.neighborFinset u₁ := by
          intro x hx
          rw [mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_union, B, C, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact hadj₀₁.symm
          · exact h
          · exact h
        have hu₀_not : u₀ ∉ B ∪ C := fun h ↦ by
          rcases Finset.mem_union.mp h with hB | hC
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hC).1).2).1 rfl
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu₀_not, Finset.card_union_of_disjoint hdisjBC,
          H.card_neighborFinset_eq_degree] at hle
        have := hdeg_le3 u₁
        omega
      by_cases hba : B.card ≤ A.card
      · by_cases hc0 : C.card = 0
        · rw [hc0] at hAC_le ⊢
          exact isCPGraphFamily_twoCenter_true_zero A.card B.card hba hAC_le
        · exact isCPGraphFamily_twoCenter_true_pos A.card B.card C.card (by omega) hba hAC_le
      · rw [Iso.isCPGraphFamily_iff (twoCenterCommIso true A.card B.card C.card)]
        by_cases hc0 : C.card = 0
        · rw [hc0] at hBC_le ⊢
          exact isCPGraphFamily_twoCenter_true_zero B.card A.card (by omega) hBC_le
        · exact isCPGraphFamily_twoCenter_true_pos B.card A.card C.card (by omega) (by omega) hBC_le
    · simp only [decide_eq_false hadj₀₁]
      have hAC_pos : 1 ≤ A.card + C.card := by
        have hsub : H.neighborFinset u₀ ⊆ A ∪ C := by
          intro x hx
          rw [mem_neighborFinset] at hx
          have hxu₀ : x ≠ u₀ := (H.ne_of_adj hx).symm
          have hxu₁ : x ≠ u₁ := fun h ↦ hadj₀₁ (h ▸ hx)
          have hxR : x ∈ R := Finset.mem_erase.mpr
            ⟨hxu₁, Finset.mem_erase.mpr ⟨hxu₀, Finset.mem_univ x⟩⟩
          simp only [Finset.mem_union, A, C, Finset.mem_filter]
          by_cases h1 : H.Adj u₁ x
          · exact Or.inr ⟨hxR, hx, h1⟩
          · exact Or.inl ⟨hxR, hx, h1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjAC, H.card_neighborFinset_eq_degree] at hle
        have := hdeg_pos u₀
        omega
      have hBC_pos : 1 ≤ B.card + C.card := by
        have hsub : H.neighborFinset u₁ ⊆ B ∪ C := by
          intro x hx
          rw [mem_neighborFinset] at hx
          have hxu₁ : x ≠ u₁ := (H.ne_of_adj hx).symm
          have hxu₀ : x ≠ u₀ := fun h ↦ hadj₀₁ (h ▸ hx.symm)
          have hxR : x ∈ R := Finset.mem_erase.mpr
            ⟨hxu₁, Finset.mem_erase.mpr ⟨hxu₀, Finset.mem_univ x⟩⟩
          simp only [Finset.mem_union, B, C, Finset.mem_filter]
          by_cases h0 : H.Adj u₀ x
          · exact Or.inr ⟨hxR, h0, hx⟩
          · exact Or.inl ⟨hxR, h0, hx⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjBC, H.card_neighborFinset_eq_degree] at hle
        have := hdeg_pos u₁
        omega
      have hn_dom01 : ¬ (pathGraph k).IsDominatingSet
          ((u₀.1 ∪ u₁.1 : Finset (Fin k)) : Set (Fin k)) := by
        intro hdom
        rw [Finset.coe_union] at hdom
        exact hadj₀₁ ⟨Finset.disjoint_coe.mpr (π.disjoint u₀.2 u₁.2 (Subtype.coe_ne_coe.mpr hu)),
          hnondom u₀, hnondom u₁, hdom⟩
      obtain ⟨w, hw⟩ := exists_disjoint_closedNeighborFinset hn_dom01
      have hsub₀ := neighborFinset_subset_closedNeighborParts (G := pathGraph k) (π := π)
        (hw.mono_left Finset.subset_union_left)
      have hsub₁ := neighborFinset_subset_closedNeighborParts (G := pathGraph k) (π := π)
        (hw.mono_left Finset.subset_union_right)
      have hABC_sub : A ∪ B ∪ C ⊆ closedNeighborParts (pathGraph k) π w := by
        intro x hx
        rw [hR_union] at hx
        rcases hR_cov x hx with h0 | h1
        · exact hsub₀ ((mem_neighborFinset H u₀ x).mpr h0)
        · exact hsub₁ ((mem_neighborFinset H u₁ x).mpr h1)
      have hABC_le3 : A.card + B.card + C.card ≤ 3 := by
        have hc : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
            Finset.card_union_of_disjoint hdisjAB]
        have hle := (Finset.card_le_card hABC_sub).trans
          ((card_closedNeighborParts_le (pathGraph k) π w).trans
            ((card_closedNeighborFinset_le_degree_add_one (pathGraph k) w).trans
              (Nat.add_le_add_right ((pathGraph k).degree_le_maxDegree w) 1)))
        have := maxDegree_pathGraph_le_two k
        omega
      have hne003 : ¬ (A.card = 0 ∧ B.card = 0 ∧ C.card = 3) := by
        rintro ⟨hA0, hB0, hC3⟩
        exact not_k23_coalitionGraph_pathGraph hk4 π hu hadj₀₁ hC3
      by_cases hba : B.card ≤ A.card
      · exact isCPGraphFamily_twoCenter_false A.card B.card C.card hba hAC_pos hBC_pos
          hABC_le3 hne003
      · rw [Iso.isCPGraphFamily_iff (twoCenterCommIso false A.card B.card C.card)]
        exact isCPGraphFamily_twoCenter_false B.card A.card C.card (by omega) hBC_pos hAC_pos
          (by omega) (by omega)

end PathCoalitionGraphs

end Papers.arxiv_2111_08945
