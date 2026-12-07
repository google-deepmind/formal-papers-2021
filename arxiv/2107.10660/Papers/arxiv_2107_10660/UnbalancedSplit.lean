module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hany Ibrahim, "Characterisations for split
   graphs and unbalanced split graphs" (source metadata: "Characterizations for split graphs and
   unbalanced split graphs"), arXiv:2107.10660v2, https://arxiv.org/abs/2107.10660. Original paper
   copyright (c) 2021 Hany Ibrahim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NordhausGaddum
public import Papers.arxiv_2107_10660.SplitChar

/-!
# Edge-Contraction Partition, Unbalanced Split, Pseudo-Split, and Nordhaus–Gaddum Graphs

Formalization of the three-way edge-contraction partition of finite connected graphs, the balanced
and unbalanced split partition trichotomy and uniqueness, the edge-contraction characterization of
unbalanced split graphs, and the resulting characterizations of pseudo-split and Nordhaus–Gaddum
graphs from Hany Ibrahim's `arXiv:2107.10660v2`.

## Main declarations

- **Three-way graph partition under edge contraction**:
  `Papers.arxiv_2107_10660.IsFigureOneGraph.not_isSplit`,
  `Papers.arxiv_2107_10660.IsFigureOneGraph.contractEdge_isSplit`,
  `Papers.arxiv_2107_10660.graph_split_contraction_partition`.
- **Split-partition trichotomy and balanced uniqueness**:
  `Papers.arxiv_2107_10660.splitPartition_trichotomy_and_unique`.
- **Unbalanced split edge-contraction characterization and sharpness**:
  `Papers.arxiv_2107_10660.isSplitPartition_contractEdge_clique`,
  `Papers.arxiv_2107_10660.isSplitPartition_contractEdge_cross`,
  `Papers.arxiv_2107_10660.nonempty_iso_starGraph_of_isUnbalancedSplit_of_cliqueNum_le_two`,
  `Papers.arxiv_2107_10660.isBalancedSplit_contractEdge_or_cliqueNum_eq`,
  `Papers.arxiv_2107_10660.isUnbalancedSplit_of_contractEdge`,
  `Papers.arxiv_2107_10660.isUnbalancedSplit_iff_exists_contractEdge`,
  `Papers.arxiv_2107_10660.isUnbalancedSplit_iff_exists_contractEdge_int`,
  `Papers.arxiv_2107_10660.counterexample_unbalancedSplit_top_fin_one`.
- **Pseudo-split and Nordhaus–Gaddum characterizations**:
  `Papers.arxiv_2107_10660.pseudoSplit_partition_characterisation`,
  `Papers.arxiv_2107_10660.pseudoSplit_contraction_or_c5_partition`,
  `Papers.arxiv_2107_10660.nordhausGaddum_iff_pseudoSplit_and_not_balancedSplit`,
  `Papers.arxiv_2107_10660.nordhausGaddum_iff_unbalancedSplit_or_c5_partition`,
  `Papers.arxiv_2107_10660.nordhausGaddum_contraction_or_c5_partition`,
  `Papers.arxiv_2107_10660.nordhausGaddum_contraction_or_c5_partition_int`,
  `Papers.arxiv_2107_10660.counterexample_nordhausGaddum_top_fin_one`.

## Source correspondence

- Figure 2 (`splitGraphs.tex:392-431`):
  `IsFigureOneGraph.not_isSplit`, `IsFigureOneGraph.contractEdge_isSplit`,
  `graph_split_contraction_partition`.
- Theorem 13 (`splitGraphs.tex:587-593`):
  `splitPartition_trichotomy_and_unique`.
- Theorem 14 (`splitGraphs.tex:596-603`):
  `isSplitPartition_contractEdge_clique`, `isSplitPartition_contractEdge_cross`,
  `nonempty_iso_starGraph_of_isUnbalancedSplit_of_cliqueNum_le_two`,
  `isBalancedSplit_contractEdge_or_cliqueNum_eq`, `isUnbalancedSplit_of_contractEdge`,
  `isUnbalancedSplit_iff_exists_contractEdge`, `isUnbalancedSplit_iff_exists_contractEdge_int`,
  `counterexample_unbalancedSplit_top_fin_one`.
- Theorem 15 (`splitGraphs.tex:610-614`):
  `pseudoSplit_partition_characterisation`.
- Theorem 16 (`splitGraphs.tex:617-623`):
  `pseudoSplit_contraction_or_c5_partition`.
- Subsection 4.2, Theorems 17–19 (`splitGraphs.tex:626-648`, formalized on the canonical
  Nordhaus–Gaddum sum $\chi(G) + \chi(\overline{G}) = |V(G)| + 1$ of
  `SimpleGraph.IsNordhausGaddum`):
  `nordhausGaddum_iff_pseudoSplit_and_not_balancedSplit`,
  `nordhausGaddum_iff_unbalancedSplit_or_c5_partition`,
  `nordhausGaddum_contraction_or_c5_partition`,
  `nordhausGaddum_contraction_or_c5_partition_int`,
  `counterexample_nordhausGaddum_top_fin_one`.

## Formalization notes

In Theorem 14 (`splitGraphs.tex:596-598`) and Theorem 19 (`splitGraphs.tex:642-648`), on the
single-vertex complete graph $K_1$ (`(⊤ : SimpleGraph (Fin 1))`), $K_1$ is connected, split,
unbalanced split, and Nordhaus–Gaddum extremal ($\omega(K_1) = \alpha(K_1) = 1$ and
$\chi(K_1) + \chi(\overline{K_1}) = 2$), and is not isomorphic to $S_n$ for any $n \ge 2$, yet
$E(K_1) = \emptyset$ and $|V(K_1)| = 1 < 5$; adding `[Nontrivial V]` repairs both equivalences
(`counterexample_unbalancedSplit_top_fin_one`, `counterexample_nordhausGaddum_top_fin_one`). Also
in the proof of Theorem 14 (`splitGraphs.tex:600`), choosing two adjacent vertices $u, v \in K$
requires $|K| \ge 2$ ($\omega(G) \ge 3$); when $\omega(G) = 2$, a connected nontrivial unbalanced
split graph excluding $S_n$ ($n \ge 2$) is isomorphic to $S_1 \cong K_2$, whose unique edge
contracts to $K_1$ ($\omega(K_1) = 1 = \omega(K_2) - 1$, unbalanced split).
-/

public section

namespace Papers.arxiv_2107_10660

open SimpleGraph

/-! ### 1. Three-Way Partition of Connected Graphs Under Edge Contraction -/

section ContractionPartition

private lemma not_isSplit_completeBipartite_fin_two {l : ℕ} (hl : 2 ≤ l) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin l)).IsSplit := by
  intro hsplit
  let emb : cycleGraph 4 ↪g completeBipartiteGraph (Fin 2) (Fin l) :=
    cycleFourEmbeddingOfEdges
      (v₀ := .inl 0) (v₁ := .inr ⟨0, by omega⟩) (v₂ := .inl 1) (v₃ := .inr ⟨1, by omega⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact hsplit.isEmpty_cycleGraph_four_embedding.false emb

private lemma not_isSplit_wheelFourGraph : ¬ wheelFourGraph.IsSplit := by
  intro hsplit
  let emb : cycleGraph 4 ↪g wheelFourGraph :=
    cycleFourEmbeddingOfEdges
      (v₀ := .inr 0) (v₁ := .inr 1) (v₂ := .inr 2) (v₃ := .inr 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  exact hsplit.isEmpty_cycleGraph_four_embedding.false emb

private lemma not_isSplit_twoJoinCycleFourGraph : ¬ twoJoinCycleFourGraph.IsSplit := by
  intro hsplit
  let emb : cycleGraph 4 ↪g twoJoinCycleFourGraph :=
    cycleFourEmbeddingOfEdges
      (v₀ := .inr 0) (v₁ := .inr 1) (v₂ := .inr 2) (v₃ := .inr 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  exact hsplit.isEmpty_cycleGraph_four_embedding.false emb

/-- Every graph satisfying `IsFigureOneGraph` is non-split. -/
theorem IsFigureOneGraph.not_isSplit {V : Type*} {G : SimpleGraph V}
    (hFig : IsFigureOneGraph G) : ¬ G.IsSplit := by
  intro hsplit
  rcases (isFigureOneGraph_iff G).mp hFig with
    ⟨l, hl, ⟨e⟩⟩ | h | h | h | h | h | h
  · exact not_isSplit_completeBipartite_fin_two hl ((Iso.isSplit_iff e).mp hsplit)
  · obtain ⟨e⟩ := h
    exact not_isSplit_wheelFourGraph ((Iso.isSplit_iff e).mp hsplit)
  · obtain ⟨e⟩ := h
    exact not_isSplit_twoJoinCycleFourGraph ((Iso.isSplit_iff e).mp hsplit)
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_twoK2Graph
      ((Iso.isSplit_iff e).mp hsplit).isEmpty_twoK2Graph_embedding
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_pathGraph_five
      ((Iso.isSplit_iff e).mp hsplit).isEmpty_twoK2Graph_embedding
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_hammerGraph
      ((Iso.isSplit_iff e).mp hsplit).isEmpty_twoK2Graph_embedding
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_butterflyGraph
      ((Iso.isSplit_iff e).mp hsplit).isEmpty_twoK2Graph_embedding

/-- Split-partition constructor for `G.contractEdge s(u, v)` placing the contracted vertex into the
clique part `insert (contractProj s(u, v) u) (contractProj s(u, v) '' K₀)`. -/
private lemma isSplitPartition_contractEdge_clique_insert {V : Type*} {G : SimpleGraph V}
    {u v : V} {K₀ I₀ : Set V}
    (hdisj : Disjoint K₀ I₀) (huI : u ∉ I₀) (hvI : v ∉ I₀)
    (hcov : ∀ z : V, z ∈ K₀ ∨ z ∈ I₀ ∨ z = u ∨ z = v)
    (hK : G.IsClique K₀) (hI : G.IsIndepSet I₀)
    (hlink : ∀ k ∈ K₀, k ≠ u → k ≠ v → G.Adj k u ∨ G.Adj k v) :
    (G.contractEdge s(u, v)).IsSplitPartition
      (insert (contractProj s(u, v) u) (contractProj s(u, v) '' K₀))
      (contractProj s(u, v) '' I₀) := by
  let π := contractProj s(u, v)
  have hπuv : π v = π u := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hrepI : ∀ {z w : V}, w ∈ I₀ → π z = π w → z = w := fun {z w} hw hzw ↦ by
    rcases contractProj_eq_iff.mp hzw with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact False.elim (hvI hw)
      · exact False.elim (huI hw)
  rw [isSplitPartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ (rfl | ⟨k, hk, rfl⟩) ⟨x, hx, hkx⟩
    · exact huI (hrepI hx hkx.symm ▸ hx)
    · exact Set.disjoint_left.mp hdisj hk (hrepI hx hkx.symm ▸ hx)
  · ext c
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    rcases hcov z with hzK | hzI | rfl | rfl
    · exact .inl (.inr ⟨z, hzK, rfl⟩)
    · exact .inr ⟨z, hzI, rfl⟩
    · exact .inl (.inl rfl)
    · exact .inl (.inl hπuv)
  · rintro _ (rfl | ⟨k₁, hk₁, rfl⟩) _ (rfl | ⟨k₂, hk₂, rfl⟩) hne
    · exact False.elim (hne rfl)
    · have hku : k₂ ≠ u := fun h ↦ hne (congrArg π h).symm
      have hkv : k₂ ≠ v := fun h ↦ hne (hπuv.symm.trans (congrArg π h.symm))
      rcases hlink k₂ hk₂ hku hkv with hku_adj | hkv_adj
      · exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, u, k₂, hku_adj.symm, rfl, rfl⟩
      · exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, v, k₂, hkv_adj.symm, hπuv, rfl⟩
    · have hku : k₁ ≠ u := fun h ↦ hne (congrArg π h)
      have hkv : k₁ ≠ v := fun h ↦ hne ((congrArg π h).trans hπuv)
      rcases hlink k₁ hk₁ hku hkv with hku_adj | hkv_adj
      · exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, k₁, u, hku_adj, rfl, rfl⟩
      · exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, k₁, v, hkv_adj, rfl, hπuv⟩
    · have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg π h)
      exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, k₁, k₂, hK hk₁ hk₂ hk_ne, rfl, rfl⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ hadj
    obtain ⟨_, z₁, z₂, hz₁₂, hz₁, hz₂⟩ := contractEdge_adj_iff.mp hadj
    rw [hrepI hx₁ hz₁, hrepI hx₂ hz₂] at hz₁₂
    exact hI hx₁ hx₂ hz₁₂.ne hz₁₂

/-- Split-partition constructor for `G.contractEdge s(u, v)` placing the contracted vertex into the
independent part `insert (contractProj s(u, v) u) (contractProj s(u, v) '' I₀)`. -/
private lemma isSplitPartition_contractEdge_indep_insert {V : Type*} {G : SimpleGraph V}
    {u v : V} {K₀ I₀ : Set V}
    (hdisj : Disjoint K₀ I₀) (huK : u ∉ K₀) (hvK : v ∉ K₀) (huI : u ∉ I₀) (hvI : v ∉ I₀)
    (hcov : ∀ z : V, z ∈ K₀ ∨ z ∈ I₀ ∨ z = u ∨ z = v)
    (hK : G.IsClique K₀) (hI : G.IsIndepSet I₀)
    (hnadj : ∀ x ∈ I₀, ¬ G.Adj u x ∧ ¬ G.Adj v x) :
    (G.contractEdge s(u, v)).IsSplitPartition
      (contractProj s(u, v) '' K₀)
      (insert (contractProj s(u, v) u) (contractProj s(u, v) '' I₀)) := by
  let π := contractProj s(u, v)
  have hπuv : π v = π u := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hrep_of : ∀ {S : Set V}, u ∉ S → v ∉ S → ∀ {z w : V}, w ∈ S → π z = π w → z = w :=
    fun {_} huS hvS {z w} hw hzw ↦ by
      rcases contractProj_eq_iff.mp hzw with h | hpair
      · exact h
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hwv⟩ | ⟨_, hwu⟩
        · exact False.elim (hvS (hwv ▸ hw))
        · exact False.elim (huS (hwu ▸ hw))
  have hrep_uv : ∀ {z : V}, π z = π u → z = u ∨ z = v := fun {z} hzu ↦ by
    rcases contractProj_eq_iff.mp hzu with h | hpair
    · exact .inl h
    · rcases Sym2.eq_iff.mp hpair with ⟨hzu', _⟩ | ⟨hzv, _⟩
      · exact .inl hzu'
      · exact .inr hzv
  rw [isSplitPartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k, hk, rfl⟩ (hku | ⟨x, hx, hkx⟩)
    · rcases hrep_uv hku with rfl | rfl <;> [exact huK hk; exact hvK hk]
    · exact Set.disjoint_left.mp hdisj hk (hrep_of huI hvI hx hkx.symm ▸ hx)
  · ext c
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    rcases hcov z with hzK | hzI | rfl | rfl
    · exact .inl ⟨z, hzK, rfl⟩
    · exact .inr (.inr ⟨z, hzI, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inl hπuv)
  · rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ hne
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg π h)
    exact (contractEdge_adj_iff (e := s(u, v))).mpr ⟨hne, k₁, k₂, hK hk₁ hk₂ hk_ne, rfl, rfl⟩
  · rintro _ (rfl | ⟨x₁, hx₁, rfl⟩) _ (rfl | ⟨x₂, hx₂, rfl⟩) hne hadj
    · exact hne rfl
    · obtain ⟨_, z₁, z₂, hz₁₂, hz₁, hz₂⟩ := contractEdge_adj_iff.mp hadj
      rw [hrep_of huI hvI hx₂ hz₂] at hz₁₂
      rcases hrep_uv hz₁ with rfl | rfl
      · exact (hnadj x₂ hx₂).1 hz₁₂
      · exact (hnadj x₂ hx₂).2 hz₁₂
    · obtain ⟨_, z₁, z₂, hz₁₂, hz₁, hz₂⟩ := contractEdge_adj_iff.mp hadj
      rw [hrep_of huI hvI hx₁ hz₁] at hz₁₂
      rcases hrep_uv hz₂ with rfl | rfl
      · exact (hnadj x₁ hx₁).1 hz₁₂.symm
      · exact (hnadj x₁ hx₁).2 hz₁₂.symm
    · obtain ⟨_, z₁, z₂, hz₁₂, hz₁, hz₂⟩ := contractEdge_adj_iff.mp hadj
      rw [hrep_of huI hvI hx₁ hz₁, hrep_of huI hvI hx₂ hz₂] at hz₁₂
      exact hI hx₁ hx₂ hz₁₂.ne hz₁₂

private lemma contractEdge_isSplit_completeBipartite_fin_two (l : ℕ)
    {e : Sym2 (Fin 2 ⊕ Fin l)} (he : e ∈ (completeBipartiteGraph (Fin 2) (Fin l)).edgeSet) :
    ((completeBipartiteGraph (Fin 2) (Fin l)).contractEdge e).IsSplit := by
  have hpair : ∀ (a : Fin 2) (b : Fin l),
      ((completeBipartiteGraph (Fin 2) (Fin l)).contractEdge s(.inl a, .inr b)).IsSplit := by
    intro a b
    refine ⟨_, _, isSplitPartition_contractEdge_clique_insert
      (K₀ := {.inl (a + 1)}) (I₀ := (Set.range Sum.inr) \ {.inr b})
      ?_ ?_ ?_ ?_ (Set.pairwise_singleton _ _) ?_ ?_⟩
    · rw [Set.disjoint_left]; rintro _ rfl ⟨⟨_, h⟩, _⟩; cases h
    · rintro ⟨⟨_, h⟩, _⟩; cases h
    · exact fun h ↦ h.2 rfl
    · rintro (x | y)
      · have hx : x = a ∨ x = a + 1 := by fin_cases a <;> fin_cases x <;> decide
        rcases hx with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inl rfl
      · by_cases hy : y = b
        · subst hy; exact .inr (.inr (.inr rfl))
        · exact .inr (.inl ⟨⟨y, rfl⟩, fun h ↦ hy (Sum.inr.inj h)⟩)
    · rintro _ ⟨⟨y₁, rfl⟩, _⟩ _ ⟨⟨y₂, rfl⟩, _⟩ _ hadj
      simp [completeBipartiteGraph_adj] at hadj
    · rintro _ rfl _ _
      exact .inr (by simp [completeBipartiteGraph_adj])
  induction e with | h x y =>
  have hadj := (completeBipartiteGraph (Fin 2) (Fin l)).mem_edgeSet.mp he
  rcases x with a | b <;> rcases y with a' | b'
  · simp [completeBipartiteGraph_adj] at hadj
  · exact hpair a b'
  · rw [Sym2.eq_swap]; exact hpair a' b
  · simp [completeBipartiteGraph_adj] at hadj

private lemma contractEdge_isSplit_wheelFourGraph
    {e : Sym2 (Fin 1 ⊕ Fin 4)} (he : e ∈ wheelFourGraph.edgeSet) :
    (wheelFourGraph.contractEdge e).IsSplit := by
  have hhub : ∀ i : Fin 4, (wheelFourGraph.contractEdge s(.inl 0, .inr i)).IsSplit := by
    intro i
    refine ⟨_, _, isSplitPartition_contractEdge_clique_insert
      (K₀ := {.inr (i + 1), .inr (i + 2)}) (I₀ := {.inr (i + 3)})
      ?_ (by simp) ?_ ?_ ?_ (Set.pairwise_singleton _ _) ?_⟩
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) h <;>
        (simp only [Set.mem_singleton_iff, Sum.inr.injEq] at h;
          exact absurd h (by fin_cases i <;> decide))
    · intro h; simp only [Set.mem_singleton_iff, Sum.inr.injEq] at h
      exact absurd h (by fin_cases i <;> decide)
    · rintro (a | j)
      · rw [Subsingleton.elim a 0]; exact .inr (.inr (.inl rfl))
      · have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
          fin_cases i <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inr rfl))
        · exact .inl (.inl rfl)
        · exact .inl (.inr rfl)
        · exact .inr (.inl rfl)
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · exact wheelFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 1, i + 2, rfl, rfl, by fin_cases i <;> decide⟩)
      · exact wheelFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 2, i + 1, rfl, rfl, by fin_cases i <;> decide⟩)
      · exact absurd rfl hne
    · rintro _ (rfl | rfl) _ _ <;> exact .inl (by simp)
  have hrim : ∀ i : Fin 4,
      (wheelFourGraph.contractEdge s(.inr i, .inr (i + 1))).IsSplit := by
    intro i
    refine ⟨_, _, isSplitPartition_contractEdge_clique_insert
      (K₀ := {.inl 0, .inr (i + 2)}) (I₀ := {.inr (i + 3)})
      ?_ ?_ ?_ ?_ ?_ (Set.pairwise_singleton _ _) ?_⟩
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) h
      · simp at h
      · simp only [Set.mem_singleton_iff, Sum.inr.injEq] at h
        exact absurd h (by fin_cases i <;> decide)
    · simp
    · intro h; simp only [Set.mem_singleton_iff, Sum.inr.injEq] at h
      exact absurd h (by fin_cases i <;> decide)
    · rintro (a | j)
      · rw [Subsingleton.elim a 0]; exact .inl (.inl rfl)
      · have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
          fin_cases i <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
        · exact .inl (.inr rfl)
        · exact .inr (.inl rfl)
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · simp
      · simp
      · exact absurd rfl hne
    · rintro _ (rfl | rfl) _ _
      · exact .inl (by simp)
      · exact .inr (wheelFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 2, i + 1, rfl, rfl, by fin_cases i <;> decide⟩))
  induction e with | h x y =>
  have hadj := wheelFourGraph.mem_edgeSet.mp he
  rcases x with a | i <;> rcases y with b | j
  · simp at hadj
  · rw [Subsingleton.elim a 0]; exact hhub j
  · rw [Subsingleton.elim b 0, Sym2.eq_swap]; exact hhub i
  · have hij : (cycleGraph 4).Adj i j := by simpa [wheelFourGraph_def] using hadj
    have hstep : j = i + 1 ∨ i = j + 1 := by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide
    rcases hstep with rfl | rfl
    · exact hrim i
    · rw [Sym2.eq_swap]; exact hrim j

private lemma contractEdge_isSplit_twoJoinCycleFourGraph
    {e : Sym2 (Fin 2 ⊕ Fin 4)} (he : e ∈ twoJoinCycleFourGraph.edgeSet) :
    (twoJoinCycleFourGraph.contractEdge e).IsSplit := by
  have hcross : ∀ (a : Fin 2) (i : Fin 4),
      (twoJoinCycleFourGraph.contractEdge s(.inl a, .inr i)).IsSplit := by
    intro a i
    refine ⟨_, _, isSplitPartition_contractEdge_clique_insert
      (K₀ := {.inl (a + 1), .inr (i + 2)}) (I₀ := {.inr (i + 1), .inr (i + 3)})
      ?_ (by simp) ?_ ?_ ?_ ?_ ?_⟩
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) (h | h)
      · cases h
      · cases h
      · exact absurd (Sum.inr.inj h) (by fin_cases i <;> decide)
      · exact absurd (Sum.inr.inj h) (by fin_cases i <;> decide)
    · rintro (h | h)
      · exact absurd (Sum.inr.inj h) (by fin_cases i <;> decide)
      · exact absurd (Sum.inr.inj h) (by fin_cases i <;> decide)
    · rintro (b | j)
      · have hb : b = a ∨ b = a + 1 := by fin_cases a <;> fin_cases b <;> decide
        rcases hb with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inl (.inl rfl)
      · have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
          fin_cases i <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inl (.inl rfl))
        · exact .inl (.inr rfl)
        · exact .inr (.inl (.inr rfl))
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · simp
      · simp
      · exact absurd rfl hne
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne hadj
      · exact hne rfl
      · have hc : (cycleGraph 4).Adj (i + 1) (i + 3) := by
          simpa [twoJoinCycleFourGraph_def] using hadj
        exact absurd hc (by fin_cases i <;> decide)
      · have hc : (cycleGraph 4).Adj (i + 3) (i + 1) := by
          simpa [twoJoinCycleFourGraph_def] using hadj
        exact absurd hc (by fin_cases i <;> decide)
      · exact hne rfl
    · rintro _ (rfl | rfl) _ _
      · exact .inr (by simp)
      · exact .inl (by simp)
  have hrim : ∀ i : Fin 4,
      (twoJoinCycleFourGraph.contractEdge s(.inr i, .inr (i + 1))).IsSplit := by
    intro i
    refine ⟨_, _, isSplitPartition_contractEdge_clique_insert
      (K₀ := {.inr (i + 2), .inr (i + 3)}) (I₀ := {.inl 0, .inl 1})
      ?_ (by simp) (by simp) ?_ ?_ ?_ ?_⟩
    · rw [Set.disjoint_left]; rintro _ (rfl | rfl) (h | h) <;> cases h
    · rintro (a | j)
      · fin_cases a
        · exact .inr (.inl (.inl rfl))
        · exact .inr (.inl (.inr rfl))
      · have hj : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
          fin_cases i <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
        · exact .inl (.inl rfl)
        · exact .inl (.inr rfl)
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · exact twoJoinCycleFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 2, i + 3, rfl, rfl, by fin_cases i <;> decide⟩)
      · exact twoJoinCycleFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 3, i + 2, rfl, rfl, by fin_cases i <;> decide⟩)
      · exact absurd rfl hne
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne hadj <;> simp at hadj
    · rintro _ (rfl | rfl) _ _
      · exact .inr (twoJoinCycleFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 2, i + 1, rfl, rfl, by fin_cases i <;> decide⟩))
      · exact .inl (twoJoinCycleFourGraph_adj _ _ |>.mpr
          (.inl ⟨i + 3, i, rfl, rfl, by fin_cases i <;> decide⟩))
  induction e with | h x y =>
  have hadj := twoJoinCycleFourGraph.mem_edgeSet.mp he
  rcases x with a | i <;> rcases y with b | j
  · simp at hadj
  · exact hcross a j
  · rw [Sym2.eq_swap]; exact hcross b i
  · have hij : (cycleGraph 4).Adj i j := by simpa [twoJoinCycleFourGraph_def] using hadj
    have hstep : j = i + 1 ∨ i = j + 1 := by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide
    rcases hstep with rfl | rfl
    · exact hrim i
    · rw [Sym2.eq_swap]; exact hrim j

private lemma isSplit_contractEdge_fin5_clique {G : SimpleGraph (Fin 5)}
    (u v : Fin 5) (K₀ I₀ : Finset (Fin 5))
    (hok :
      K₀ ∩ I₀ = ∅ ∧ u ∉ I₀ ∧ v ∉ I₀ ∧
      (∀ z : Fin 5, z ∈ K₀ ∨ z ∈ I₀ ∨ z = u ∨ z = v) ∧
      (∀ x ∈ K₀, ∀ y ∈ K₀, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ I₀, ∀ y ∈ I₀, x ≠ y → ¬ G.Adj x y) ∧
      (∀ k ∈ K₀, G.Adj k u ∨ G.Adj k v)) :
    (G.contractEdge s(u, v)).IsSplit := by
  rcases hok with ⟨hd, huI, hvI, hcov, hK, hI, hlink⟩
  exact ⟨_, _, isSplitPartition_contractEdge_clique_insert
    (Finset.disjoint_coe.mpr (Finset.disjoint_iff_inter_eq_empty.mpr hd))
    huI hvI hcov hK hI (fun k hk _ _ ↦ hlink k hk)⟩

private lemma isSplit_contractEdge_fin5_indep {G : SimpleGraph (Fin 5)}
    (u v : Fin 5) (K₀ I₀ : Finset (Fin 5))
    (hok :
      K₀ ∩ I₀ = ∅ ∧ u ∉ K₀ ∧ v ∉ K₀ ∧ u ∉ I₀ ∧ v ∉ I₀ ∧
      (∀ z : Fin 5, z ∈ K₀ ∨ z ∈ I₀ ∨ z = u ∨ z = v) ∧
      (∀ x ∈ K₀, ∀ y ∈ K₀, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ I₀, ∀ y ∈ I₀, x ≠ y → ¬ G.Adj x y) ∧
      (∀ x ∈ I₀, ¬ G.Adj u x ∧ ¬ G.Adj v x)) :
    (G.contractEdge s(u, v)).IsSplit := by
  rcases hok with ⟨hd, huK, hvK, huI, hvI, hcov, hK, hI, hnadj⟩
  exact ⟨_, _, isSplitPartition_contractEdge_indep_insert
    (Finset.disjoint_coe.mpr (Finset.disjoint_iff_inter_eq_empty.mpr hd))
    huK hvK huI hvI hcov hK hI hnadj⟩

private lemma contractEdge_isSplit_twoK2Graph
    {e : Sym2 (Fin 2 ⊕ Fin 2)} (he : e ∈ twoK2Graph.edgeSet) :
    (twoK2Graph.contractEdge e).IsSplit := by
  have hinl : (twoK2Graph.contractEdge s(.inl 0, .inl 1)).IsSplit := by
    refine ⟨_, _, isSplitPartition_contractEdge_indep_insert
      (K₀ := {.inr 0, .inr 1}) (I₀ := ∅)
      disjoint_bot_right (by simp) (by simp) (by simp) (by simp) ?_ ?_ (Set.pairwise_empty _)
      (fun _ hx ↦ hx.elim)⟩
    · rintro (a | b) <;> [fin_cases a; fin_cases b] <;> simp
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      exacts [absurd rfl hne, by decide, by decide, absurd rfl hne]
  have hinr : (twoK2Graph.contractEdge s(.inr 0, .inr 1)).IsSplit := by
    refine ⟨_, _, isSplitPartition_contractEdge_indep_insert
      (K₀ := {.inl 0, .inl 1}) (I₀ := ∅)
      disjoint_bot_right (by simp) (by simp) (by simp) (by simp) ?_ ?_ (Set.pairwise_empty _)
      (fun _ hx ↦ hx.elim)⟩
    · rintro (a | b) <;> [fin_cases a; fin_cases b] <;> simp
    · rintro _ (rfl | rfl) _ (rfl | rfl) hne
      exacts [absurd rfl hne, by decide, by decide, absurd rfl hne]
  induction e with | h x y =>
  have hadj := twoK2Graph.mem_edgeSet.mp he
  have hcases : s(x, y) = s(.inl 0, .inl 1) ∨ s(x, y) = s(.inr 0, .inr 1) := by
    rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
      revert hadj <;> decide
  rcases hcases with h | h <;> rw [h] <;> assumption

private lemma contractEdge_isSplit_pathGraph_five
    {e : Sym2 (Fin 5)} (he : e ∈ (pathGraph 5).edgeSet) :
    ((pathGraph 5).contractEdge e).IsSplit := by
  have h01 : ((pathGraph 5).contractEdge s(0, 1)).IsSplit :=
    isSplit_contractEdge_fin5_indep 0 1 {2, 3} {4} (by decide)
  have h12 : ((pathGraph 5).contractEdge s(1, 2)).IsSplit :=
    isSplit_contractEdge_fin5_clique 1 2 {3} {0, 4} (by decide)
  have h23 : ((pathGraph 5).contractEdge s(2, 3)).IsSplit :=
    isSplit_contractEdge_fin5_clique 2 3 {1} {0, 4} (by decide)
  have h34 : ((pathGraph 5).contractEdge s(3, 4)).IsSplit :=
    isSplit_contractEdge_fin5_indep 3 4 {1, 2} {0} (by decide)
  induction e with | h u v =>
  have hadj := (pathGraph 5).mem_edgeSet.mp he
  have hcases :
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) := by
    fin_cases u <;> fin_cases v <;> revert hadj <;> decide
  rcases hcases with h | h | h | h <;> rw [h] <;> assumption

private lemma contractEdge_isSplit_hammerGraph
    {e : Sym2 (Fin 5)} (he : e ∈ hammerGraph.edgeSet) :
    (hammerGraph.contractEdge e).IsSplit := by
  have h01 : (hammerGraph.contractEdge s(0, 1)).IsSplit :=
    isSplit_contractEdge_fin5_indep 0 1 {2, 3, 4} ∅ (by decide)
  have h12 : (hammerGraph.contractEdge s(1, 2)).IsSplit :=
    isSplit_contractEdge_fin5_clique 1 2 {3, 4} {0} (by decide)
  have h23 : (hammerGraph.contractEdge s(2, 3)).IsSplit :=
    isSplit_contractEdge_fin5_clique 2 3 {1} {0, 4} (by decide)
  have h34 : (hammerGraph.contractEdge s(3, 4)).IsSplit :=
    isSplit_contractEdge_fin5_indep 3 4 {1, 2} {0} (by decide)
  have h24 : (hammerGraph.contractEdge s(2, 4)).IsSplit :=
    isSplit_contractEdge_fin5_clique 2 4 {1} {0, 3} (by decide)
  induction e with | h u v =>
  rcases (hammerGraph_adj u v).mp (hammerGraph.mem_edgeSet.mp he) with h | h | h | h | h <;>
    rw [h] <;> assumption

private lemma contractEdge_isSplit_butterflyGraph
    {e : Sym2 (Fin 5)} (he : e ∈ butterflyGraph.edgeSet) :
    (butterflyGraph.contractEdge e).IsSplit := by
  have h01 : (butterflyGraph.contractEdge s(0, 1)).IsSplit :=
    isSplit_contractEdge_fin5_indep 0 1 {2, 3, 4} ∅ (by decide)
  have h12 : (butterflyGraph.contractEdge s(1, 2)).IsSplit :=
    isSplit_contractEdge_fin5_clique 1 2 {3, 4} {0} (by decide)
  have h02 : (butterflyGraph.contractEdge s(0, 2)).IsSplit :=
    isSplit_contractEdge_fin5_clique 0 2 {3, 4} {1} (by decide)
  have h23 : (butterflyGraph.contractEdge s(2, 3)).IsSplit :=
    isSplit_contractEdge_fin5_clique 2 3 {0, 1} {4} (by decide)
  have h34 : (butterflyGraph.contractEdge s(3, 4)).IsSplit :=
    isSplit_contractEdge_fin5_indep 3 4 {0, 1, 2} ∅ (by decide)
  have h24 : (butterflyGraph.contractEdge s(2, 4)).IsSplit :=
    isSplit_contractEdge_fin5_clique 2 4 {0, 1} {3} (by decide)
  induction e with | h u v =>
  rcases (butterflyGraph_adj u v).mp (butterflyGraph.mem_edgeSet.mp he) with
    h | h | h | h | h | h <;> rw [h] <;> assumption

private lemma contractEdge_isSplit_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hH : ∀ f ∈ H.edgeSet, (H.contractEdge f).IsSplit)
    {u v : V} (hadj : G.Adj u v) :
    (G.contractEdge s(u, v)).IsSplit :=
  (Iso.isSplit_iff (contractEdgeCongrIso φ u v)).mpr
    (hH s(φ u, φ v) (H.mem_edgeSet.mpr (φ.map_adj_iff.mpr hadj)))

/-- Contracting any edge `e ∈ G.edgeSet` of a graph satisfying `IsFigureOneGraph G` produces a
split graph. -/
theorem IsFigureOneGraph.contractEdge_isSplit {V : Type*} {G : SimpleGraph V}
    (hFig : IsFigureOneGraph G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.contractEdge e).IsSplit := by
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  rcases (isFigureOneGraph_iff G).mp hFig with
    ⟨l, _, ⟨φ⟩⟩ | h | h | h | h | h | h
  · exact contractEdge_isSplit_of_iso φ
      (fun _ hf ↦ contractEdge_isSplit_completeBipartite_fin_two l hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ (fun _ hf ↦ contractEdge_isSplit_wheelFourGraph hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ
      (fun _ hf ↦ contractEdge_isSplit_twoJoinCycleFourGraph hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ (fun _ hf ↦ contractEdge_isSplit_twoK2Graph hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ (fun _ hf ↦ contractEdge_isSplit_pathGraph_five hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ (fun _ hf ↦ contractEdge_isSplit_hammerGraph hf) hadj
  · obtain ⟨φ⟩ := h
    exact contractEdge_isSplit_of_iso φ (fun _ hf ↦ contractEdge_isSplit_butterflyGraph hf) hadj

/-- Every finite connected simple graph `G` falls into one and only one of three classes:
(1) `G` is split and every single-edge contraction of `G` is split;
(2) `G` is non-split, belongs to `IsFigureOneGraph`, and every single-edge contraction of `G` is
    split;
(3) `G` is non-split, does not belong to `IsFigureOneGraph`, and at least one single-edge
    contraction of `G` is non-split. -/
theorem graph_split_contraction_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ((G.IsSplit ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∨
      (¬ G.IsSplit ∧ IsFigureOneGraph G ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∨
      (¬ G.IsSplit ∧ ¬ IsFigureOneGraph G ∧ ∃ e ∈ G.edgeSet, ¬ (G.contractEdge e).IsSplit)) ∧
    ¬ ((G.IsSplit ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∧
        (¬ G.IsSplit ∧ IsFigureOneGraph G ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit)) ∧
    ¬ ((G.IsSplit ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∧
        (¬ G.IsSplit ∧ ¬ IsFigureOneGraph G ∧ ∃ e ∈ G.edgeSet, ¬ (G.contractEdge e).IsSplit)) ∧
    ¬ ((¬ G.IsSplit ∧ IsFigureOneGraph G ∧ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∧
        (¬ G.IsSplit ∧ ¬ IsFigureOneGraph G ∧ ∃ e ∈ G.edgeSet, ¬ (G.contractEdge e).IsSplit)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hS : G.IsSplit
    · exact .inl ⟨hS, fun _ he ↦ IsSplit.contractEdge hS he⟩
    · by_cases hF : IsFigureOneGraph G
      · exact .inr (.inl ⟨hS, hF, fun _ he ↦ hF.contractEdge_isSplit he⟩)
      · have hnotall : ¬ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit :=
          mt (isSplit_iff_forall_contractEdge_isSplit hconn hF).mpr hS
        push Not at hnotall
        exact .inr (.inr ⟨hS, hF, hnotall⟩)
  · rintro ⟨⟨hS, _⟩, ⟨hnS, _⟩⟩; exact hnS hS
  · rintro ⟨⟨hS, _⟩, ⟨hnS, _⟩⟩; exact hnS hS
  · rintro ⟨⟨_, hF, _⟩, ⟨_, hnF, _⟩⟩; exact hnF hF

end ContractionPartition

/-! ### 2. Split-Partition Trichotomy and Uniqueness of Balanced Partitions -/

section SplitPartitionTrichotomy

/-- For any split partition `(K, S)` of a finite simple graph `G`, mutually exclusively either
`|K| = ω(G)` and `|S| = α(G)`, or `|K| + 1 = ω(G)` and `|S| = α(G)`, or `|K| = ω(G)` and
`|S| + 1 = α(G)`; moreover, when `|K| = ω(G)` and `|S| = α(G)`, `(K, S)` is the unique split
partition of `G`. -/
theorem splitPartition_trichotomy_and_unique {V : Type*} [Finite V] {G : SimpleGraph V}
    {K S : Set V} (h : G.IsSplitPartition K S) :
    ((K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∨
      (K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum) ∨
      (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum)) ∧
    (¬ ((K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
          (K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum)) ∧
      ¬ ((K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
          (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum)) ∧
      ¬ ((K.ncard + 1 = G.cliqueNum ∧ S.ncard = G.indepNum) ∧
          (K.ncard = G.cliqueNum ∧ S.ncard + 1 = G.indepNum))) ∧
    (K.ncard = G.cliqueNum ∧ S.ncard = G.indepNum →
      ∀ K₂ S₂ : Set V, G.IsSplitPartition K₂ S₂ → K = K₂ ∧ S = S₂) :=
  ⟨isSplitPartition_trichotomy h, isSplitPartition_trichotomy_exclusive G K S,
    fun ⟨hK, hS⟩ _ _ h₂ ↦ h.eq_of_balanced h₂ hK hS⟩

end SplitPartitionTrichotomy

/-! ### 3. Edge-Contraction Characterization of Unbalanced Split Graphs -/

section UnbalancedSplitCharacterisation

private lemma isClique_image_contractProj {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : G.IsClique s) (e : Sym2 V) :
    (G.contractEdge e).IsClique (contractProj e '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (contractProj e) h)
  exact contractEdge_adj_iff.mpr ⟨hne, x, y, hs hx hy hxy, rfl, rfl⟩

private lemma ncard_le_cliqueNum_of_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : Set V} (hs : G.IsClique s) : s.ncard ≤ G.cliqueNum := by
  have hfin := Set.toFinite s
  have hcl : G.IsClique (hfin.toFinset : Set V) := by
    simpa [Set.Finite.coe_toFinset] using hs
  simpa [Set.ncard_eq_toFinset_card s hfin] using hcl.card_le_cliqueNum

private lemma ncard_le_indepNum_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : Set V} (hs : G.IsIndepSet s) : s.ncard ≤ G.indepNum := by
  simpa only [G.cliqueNum_compl] using ncard_le_cliqueNum_of_isClique (G.isClique_compl.mpr hs)

private lemma indepNum_contractEdge_le {V : Type*} [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    (G.contractEdge e).indepNum ≤ G.indepNum := by
  obtain ⟨I', hI'⟩ := (G.contractEdge e).exists_isNIndepSet_indepNum
  have hinj : Function.Injective (Quotient.out (s := edgeSetoid e)) := fun c₁ c₂ h ↦ by
    have := congrArg (contractProj e) h
    simpa [contractProj_def] using this
  have hind : G.IsIndepSet (Quotient.out '' (I' : Set (Quotient (edgeSetoid e)))) := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne hadj
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg Quotient.out h)
    have hadj' : (G.contractEdge e).Adj c₁ c₂ :=
      contractEdge_adj_iff.mpr ⟨hc_ne, Quotient.out c₁, Quotient.out c₂, hadj,
        Quotient.out_eq c₁, Quotient.out_eq c₂⟩
    exact hI'.isIndepSet hc₁ hc₂ hc_ne hadj'
  have hle := ncard_le_indepNum_of_isIndepSet hind
  rwa [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hI'.card_eq] at hle

private lemma cliqueNum_le_cliqueNum_contractEdge_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    G.cliqueNum ≤ (G.contractEdge e).cliqueNum + 1 := by
  induction e with | h u v =>
  obtain ⟨M, hM⟩ := G.exists_isNClique_cliqueNum
  let Ms : Set V := M
  have hcl : (G.contractEdge s(u, v)).IsClique (contractProj s(u, v) '' Ms) :=
    isClique_image_contractProj hM.isClique s(u, v)
  have hle1 : (contractProj s(u, v) '' Ms).ncard ≤ (G.contractEdge s(u, v)).cliqueNum :=
    ncard_le_cliqueNum_of_isClique hcl
  have hsub : contractProj s(u, v) '' (Ms \ {v}) ⊆ contractProj s(u, v) '' Ms :=
    Set.image_mono Set.sdiff_subset
  have hv_not : v ∉ Ms \ {v} := Set.notMem_sdiff_of_mem (Set.mem_singleton v)
  have hle2 : (Ms \ {v}).ncard ≤ (contractProj s(u, v) '' Ms).ncard := by
    rw [← (contractProj_injOn_of_notMem (u := u) hv_not).ncard_image]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hMs_card : Ms.ncard = G.cliqueNum := by rw [Set.ncard_coe_finset, hM.card_eq]
  by_cases hvM : v ∈ Ms
  · have hdiff := Set.ncard_sdiff_singleton_add_one hvM (Set.toFinite Ms)
    omega
  · have heq : Ms \ {v} = Ms := by
      ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, fun hzv ↦ hvM (hzv ▸ hz)⟩⟩
    rw [heq] at hle2
    omega

/-- Contracting an edge `s(u, v)` between two distinct clique vertices `u, v ∈ K` of a split
partition `(K, S)` produces a split partition
`(contractProj s(u, v) '' K, contractProj s(u, v) '' S)` whose clique cardinality drops by `1` and
whose independent-set cardinality is preserved. -/
theorem isSplitPartition_contractEdge_clique {V : Type*} [Finite V] {G : SimpleGraph V}
    {K S : Set V} (h : G.IsSplitPartition K S) {u v : V}
    (hu : u ∈ K) (hv : v ∈ K) (hne : u ≠ v) :
    (G.contractEdge s(u, v)).IsSplitPartition
      (contractProj s(u, v) '' K) (contractProj s(u, v) '' S) ∧
    (contractProj s(u, v) '' K).ncard + 1 = K.ncard ∧
    (contractProj s(u, v) '' S).ncard = S.ncard := by
  have hv_notS : v ∉ S := h.disjoint.notMem_of_mem_left hv
  have hu_notS : u ∉ S := h.disjoint.notMem_of_mem_left hu
  refine ⟨(isSplitPartition_iff).mpr ⟨?_, ?_, isClique_image_contractProj h.isClique s(u, v), ?_⟩,
    ?_, (contractProj_injOn_of_notMem (u := u) hv_notS).ncard_image⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyS, hxy⟩
    rcases contractProj_eq_iff.mp hxy with rfl | hpair
    · exact h.disjoint.notMem_of_mem_left hxK hyS
    · rcases Sym2.eq_iff.mp hpair with ⟨hyu, _⟩ | ⟨hyv, _⟩
      · exact hu_notS (hyu ▸ hyS)
      · exact hv_notS (hyv ▸ hyS)
  · ext c
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    exact (h.mem_or_mem z).imp (fun hz ↦ ⟨z, hz, rfl⟩) (fun hz ↦ ⟨z, hz, rfl⟩)
  · rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ _ hadj
    obtain ⟨_, x', y', hx'y', hx', hy'⟩ := contractEdge_adj_iff.mp hadj
    have hmemS : ∀ {z w : V}, w ∈ S → contractProj s(u, v) z = contractProj s(u, v) w → z ∈ S :=
      fun {z w} hw hzw ↦ by
        rcases contractProj_eq_iff.mp hzw with rfl | hpair
        · exact hw
        · rcases Sym2.eq_iff.mp hpair with ⟨_, hwv⟩ | ⟨_, hwu⟩
          · exact False.elim (hv_notS (hwv ▸ hw))
          · exact False.elim (hu_notS (hwu ▸ hw))
    exact h.isIndepSet (hmemS hxS hx') (hmemS hyS hy') hx'y'.ne hx'y'
  · have himg : contractProj s(u, v) '' K = contractProj s(u, v) '' (K \ {v}) := by
      ext c
      refine ⟨?_, fun ⟨x, ⟨hx, _⟩, hc⟩ ↦ ⟨x, hx, hc⟩⟩
      rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · subst hxv
        exact ⟨u, ⟨hu, hne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
    have hv_not : v ∉ K \ {v} := Set.notMem_sdiff_of_mem (Set.mem_singleton v)
    rw [himg, (contractProj_injOn_of_notMem (u := u) hv_not).ncard_image]
    exact Set.ncard_sdiff_singleton_add_one hv (Set.toFinite K)

/-- Contracting `s(u, v)` for `u ∈ K` and `v ∈ S` in a split partition `(K, S)` produces a split
partition `(contractProj s(u, v) '' K, contractProj s(u, v) '' (S \ {v}))` preserving the clique
cardinality and decreasing the independent-set cardinality by `1`. -/
theorem isSplitPartition_contractEdge_cross {V : Type*} [Finite V] {G : SimpleGraph V}
    {K S : Set V} (h : G.IsSplitPartition K S) {u v : V}
    (hu : u ∈ K) (hv : v ∈ S) :
    (G.contractEdge s(u, v)).IsSplitPartition
      (contractProj s(u, v) '' K) (contractProj s(u, v) '' (S \ {v})) ∧
    (contractProj s(u, v) '' K).ncard = K.ncard ∧
    (contractProj s(u, v) '' (S \ {v})).ncard + 1 = S.ncard := by
  have hv_notK : v ∉ K := h.disjoint.notMem_of_mem_right hv
  refine ⟨(isSplitPartition_iff).mpr ⟨?_, ?_, isClique_image_contractProj h.isClique s(u, v), ?_⟩,
    (contractProj_injOn_of_notMem (u := u) hv_notK).ncard_image, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hxK, rfl⟩ ⟨y, ⟨hyS, hyv⟩, hxy⟩
    rcases contractProj_eq_iff.mp hxy with rfl | hpair
    · exact h.disjoint.notMem_of_mem_left hxK hyS
    · rcases Sym2.eq_iff.mp hpair with ⟨_, hxv⟩ | ⟨hyv_eq, _⟩
      · exact hv_notK (hxv ▸ hxK)
      · exact hyv (Set.mem_singleton_iff.mpr hyv_eq)
  · ext c
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    by_cases hzK : z ∈ K
    · exact .inl ⟨z, hzK, rfl⟩
    · by_cases hzv : z = v
      · subst hzv
        exact .inl ⟨u, hu, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact .inr ⟨z, ⟨(h.mem_or_mem z).resolve_left hzK, hzv⟩, rfl⟩
  · rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ _ hadj
    obtain ⟨_, x', y', hx'y', hx', hy'⟩ := contractEdge_adj_iff.mp hadj
    have hmemS : ∀ {z w : V}, w ∈ S \ {v} →
        contractProj s(u, v) z = contractProj s(u, v) w → z ∈ S :=
      fun {z w} hw hzw ↦ by
        rcases contractProj_eq_iff.mp hzw with rfl | hpair
        · exact hw.1
        · rcases Sym2.eq_iff.mp hpair with ⟨_, hwv⟩ | ⟨_, hwu⟩
          · exact False.elim (hw.2 (Set.mem_singleton_iff.mpr hwv))
          · exact False.elim (h.disjoint.notMem_of_mem_left hu (hwu ▸ hw.1))
    exact h.isIndepSet (hmemS hxS hx') (hmemS hyS hy') hx'y'.ne hx'y'
  · have hv_not : v ∉ S \ {v} := Set.notMem_sdiff_of_mem (Set.mem_singleton v)
    rw [(contractProj_injOn_of_notMem (u := u) hv_not).ncard_image]
    exact Set.ncard_sdiff_singleton_add_one hv (Set.toFinite S)

/-- Every finite nontrivial connected unbalanced split graph `G` with `G.cliqueNum ≤ 2` is
isomorphic to `starGraph n` for some `n ≥ 1`. -/
theorem nonempty_iso_starGraph_of_isUnbalancedSplit_of_cliqueNum_le_two
    {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hunbal : G.IsUnbalancedSplit) (hcl : G.cliqueNum ≤ 2) :
    ∃ n ≥ 1, Nonempty (G ≃g starGraph n) := by
  classical
  have hex_edge : ∃ a b : V, G.Adj a b := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact absurd rfl hxy
    | @cons _ w _ hxw _ => exact ⟨x, w, hxw⟩
  obtain ⟨a, b, hab⟩ := hex_edge
  have hcl2 : 2 ≤ G.cliqueNum := by
    have hpair : G.IsClique ({a, b} : Set V) := by
      rintro x (rfl | rfl) y (rfl | rfl) hne
      exacts [absurd rfl hne, hab, hab.symm, absurd rfl hne]
    have hle := ncard_le_cliqueNum_of_isClique hpair
    rwa [Set.ncard_pair hab.ne] at hle
  have hcl_eq : G.cliqueNum = 2 := le_antisymm hcl hcl2
  obtain ⟨K, S, hKS, hK, _⟩ := hunbal.exists_isSplitPartition_cliqueNum_sub_one
  obtain ⟨c, hcK⟩ := Set.ncard_eq_one.mp (by omega : K.ncard = 1)
  have hmemS_iff : ∀ {x : V}, x ∈ S ↔ x ≠ c := fun {x} ↦ by
    rw [hKS.eq_compl_right, hcK, Set.mem_compl_iff, Set.mem_singleton_iff]
  have hcadj : ∀ s ∈ S, G.Adj c s := by
    intro s hs
    obtain ⟨p⟩ := hconn.preconnected s c
    cases p with
    | nil => exact absurd rfl (hmemS_iff.mp hs)
    | @cons _ w _ hsw _ =>
      have hwK : w ∈ K := (hKS.mem_or_mem w).resolve_right fun hwS ↦
        hKS.isIndepSet hs hwS hsw.ne hsw
      rw [hcK, Set.mem_singleton_iff] at hwK
      exact hwK ▸ hsw.symm
  obtain ⟨z, hzc⟩ := exists_ne c
  have hn_pos : 1 ≤ S.ncard :=
    (Set.ncard_pos (Set.toFinite S)).mpr ⟨z, hmemS_iff.mpr hzc⟩
  have hS_card : Nat.card S = S.ncard := Nat.card_coe_set_eq S
  let eS : S ≃ Fin S.ncard := (Finite.equivFin S).trans (Equiv.cast (congrArg Fin hS_card))
  let φ : V ≃ Fin 1 ⊕ Fin S.ncard :=
    { toFun := fun x ↦ if hx : x = c then .inl 0 else .inr (eS ⟨x, hmemS_iff.mpr hx⟩)
      invFun := fun | .inl _ => c | .inr j => (eS.symm j).1
      left_inv := fun x ↦ by by_cases hx : x = c <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [Subsingleton.elim i 0]
        · simp [hmemS_iff.mp (eS.symm j).2] }
  refine ⟨S.ncard, hn_pos, ⟨{ toEquiv := φ, map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
  by_cases hx : x = c <;> by_cases hy : y = c
  · subst hx hy; simp [φ]
  · subst hx; simp only [φ, Equiv.coe_fn_mk, ↓reduceDIte, hy, starGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inr, and_self, true_or, true_iff]
    exact hcadj y (hmemS_iff.mpr hy)
  · subst hy; simp only [φ, Equiv.coe_fn_mk, hx, ↓reduceDIte, starGraph_adj, Sum.isRight_inr,
      Sum.isLeft_inl, and_self, or_true, true_iff]
    exact (hcadj x (hmemS_iff.mpr hx)).symm
  · simp only [φ, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, starGraph_adj, Sum.isLeft_inr,
      Sum.isRight_inr]
    exact ⟨by simp, fun hadj ↦
      (hKS.isIndepSet (hmemS_iff.mpr hx) (hmemS_iff.mpr hy) hadj.ne hadj).elim⟩

/-- Contracting any edge `e ∈ G.edgeSet` of a finite balanced split graph `G` yields a graph
`G.contractEdge e` that is either balanced split or satisfies
`(G.contractEdge e).cliqueNum = G.cliqueNum`. -/
theorem isBalancedSplit_contractEdge_or_cliqueNum_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbal : G.IsBalancedSplit) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.contractEdge e).IsBalancedSplit ∨ (G.contractEdge e).cliqueNum = G.cliqueNum := by
  obtain ⟨K, S, hKS, hK, hS⟩ := hbal
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  have hcross_eq : ∀ {a b : V}, a ∈ K → b ∈ S →
      (G.contractEdge s(a, b)).cliqueNum = G.cliqueNum := by
    intro a b ha hb
    obtain ⟨hK'S', hK'_card, _⟩ := isSplitPartition_contractEdge_cross hKS ha hb
    have hge : G.cliqueNum ≤ (G.contractEdge s(a, b)).cliqueNum := by
      rw [← hK, ← hK'_card]
      exact ncard_le_cliqueNum_of_isClique hK'S'.isClique
    by_contra hne_cl
    have hgt : G.cliqueNum < (G.contractEdge s(a, b)).cliqueNum :=
      lt_of_le_of_ne hge (Ne.symm hne_cl)
    have hH_cl : K.ncard + 1 = (G.contractEdge s(a, b)).cliqueNum := by
      rcases isSplitPartition_trichotomy hK'S' with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega
    obtain ⟨M', hM'⟩ := (G.contractEdge s(a, b)).exists_isNClique_cliqueNum
    have hM'_inter :
        ((M' : Set (Quotient (edgeSetoid s(a, b)))) ∩
          (contractProj s(a, b) '' (S \ {b}))).ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      intro c₁ hc₁ c₂ hc₂
      by_contra hne_c
      exact hK'S'.isIndepSet hc₁.2 hc₂.2 hne_c (hM'.isClique hc₁.1 hc₂.1 hne_c)
    have hM'_sdiff_sub :
        (M' : Set (Quotient (edgeSetoid s(a, b)))) \ (contractProj s(a, b) '' (S \ {b})) ⊆
          contractProj s(a, b) '' K :=
      fun c hc ↦ (hK'S'.mem_or_mem c).resolve_right hc.2
    have hM'_sdiff_le :
        ((M' : Set (Quotient (edgeSetoid s(a, b)))) \
          (contractProj s(a, b) '' (S \ {b}))).ncard ≤ (contractProj s(a, b) '' K).ncard :=
      Set.ncard_le_ncard hM'_sdiff_sub (Set.toFinite _)
    have hM'_sum :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard
        (M' : Set (Quotient (edgeSetoid s(a, b))))
        (contractProj s(a, b) '' (S \ {b})) (Set.toFinite _)
    rw [Set.ncard_coe_finset, hM'.card_eq] at hM'_sum
    have hK'_eq :
        (M' : Set (Quotient (edgeSetoid s(a, b)))) \ (contractProj s(a, b) '' (S \ {b})) =
          contractProj s(a, b) '' K :=
      Set.eq_of_subset_of_ncard_le hM'_sdiff_sub (by omega) (Set.toFinite _)
    have hK'_sub_M' : contractProj s(a, b) '' K ⊆ (M' : Set (Quotient (edgeSetoid s(a, b)))) :=
      hK'_eq ▸ Set.sdiff_subset
    have hpos_inter :
        0 < ((M' : Set (Quotient (edgeSetoid s(a, b)))) ∩
          (contractProj s(a, b) '' (S \ {b}))).ncard := by omega
    obtain ⟨c₀, hc₀M', x₀, ⟨hx₀S, hx₀b⟩, rfl⟩ :=
      (Set.ncard_pos (Set.toFinite _)).mp hpos_inter
    have hx₀_notK : x₀ ∉ K := hKS.disjoint.notMem_of_mem_right hx₀S
    have hadj_all : ∀ k ∈ K, G.Adj x₀ k := by
      intro k hk
      have hne_c : contractProj s(a, b) x₀ ≠ contractProj s(a, b) k :=
        (hK'S'.disjoint.ne_of_mem ⟨k, hk, rfl⟩ ⟨x₀, ⟨hx₀S, hx₀b⟩, rfl⟩).symm
      have hadj_H :
          (G.contractEdge s(a, b)).Adj (contractProj s(a, b) x₀) (contractProj s(a, b) k) :=
        hM'.isClique hc₀M' (hK'_sub_M' ⟨k, hk, rfl⟩) hne_c
      obtain ⟨_, z₁, z₂, hz₁₂, hz₁, hz₂⟩ := contractEdge_adj_iff.mp hadj_H
      have hz₁_eq : z₁ = x₀ := by
        rcases contractProj_eq_iff.mp hz₁ with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨_, hx₀_eq⟩ | ⟨_, hx₀_eq⟩
          · exact False.elim (hx₀b (Set.mem_singleton_iff.mpr hx₀_eq))
          · exact False.elim (hx₀_notK (hx₀_eq ▸ ha))
      subst hz₁_eq
      rcases contractProj_eq_iff.mp hz₂ with rfl | hpair
      · exact hz₁₂
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hk_eq⟩ | ⟨rfl, hk_eq⟩
        · exact False.elim (hKS.disjoint.notMem_of_mem_right hb (hk_eq ▸ hk))
        · exact False.elim (hKS.isIndepSet hx₀S hb hx₀b hz₁₂)
    have hcl_big : G.IsClique (insert x₀ K) := by
      rintro x (rfl | hxK) y (rfl | hyK) hne_xy
      · exact absurd rfl hne_xy
      · exact hadj_all y hyK
      · exact (hadj_all x hxK).symm
      · exact hKS.isClique hxK hyK hne_xy
    have hle_big := ncard_le_cliqueNum_of_isClique hcl_big
    rw [Set.ncard_insert_of_notMem hx₀_notK (Set.toFinite K), hK] at hle_big
    omega
  rcases hKS.mem_or_mem u with huK | huS <;> rcases hKS.mem_or_mem v with hvK | hvS
  · obtain ⟨hK'S', hK'_card, hS'_card⟩ := isSplitPartition_contractEdge_clique hKS huK hvK hadj.ne
    have hind_le : (G.contractEdge s(u, v)).indepNum ≤ G.indepNum :=
      indepNum_contractEdge_le G s(u, v)
    rcases isSplitPartition_trichotomy hK'S' with ⟨hc, hi⟩ | ⟨hc, _⟩ | ⟨_, hi⟩
    · exact .inl ⟨_, _, hK'S', hc, hi⟩
    · exact .inr (by omega)
    · omega
  · exact .inr (hcross_eq huK hvS)
  · rw [Sym2.eq_swap]; exact .inr (hcross_eq hvK huS)
  · exact False.elim (hKS.isIndepSet huS hvS hadj.ne hadj)

/-- If a finite graph `G` has an edge `e ∈ G.edgeSet` such that
`(G.contractEdge e).cliqueNum + 1 = G.cliqueNum` and `(G.contractEdge e).IsUnbalancedSplit`, then
`G` itself is unbalanced split. -/
theorem isUnbalancedSplit_of_contractEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hcl : (G.contractEdge e).cliqueNum + 1 = G.cliqueNum)
    (hunbal : (G.contractEdge e).IsUnbalancedSplit) :
    G.IsUnbalancedSplit := by
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  obtain ⟨M_fin, hM⟩ := G.exists_isNClique_cliqueNum
  let M : Set V := M_fin
  have hM_card : M.ncard = G.cliqueNum := by rw [Set.ncard_coe_finset, hM.card_eq]
  have hM'_cl : (G.contractEdge s(u, v)).IsClique (contractProj s(u, v) '' M) :=
    isClique_image_contractProj hM.isClique s(u, v)
  have hM'_le : (contractProj s(u, v) '' M).ncard ≤ (G.contractEdge s(u, v)).cliqueNum :=
    ncard_le_cliqueNum_of_isClique hM'_cl
  have hv_mem : v ∈ M := by
    by_contra hvM
    have heq := (contractProj_injOn_of_notMem (u := u) hvM).ncard_image
    omega
  have hu_mem : u ∈ M := by
    by_contra huM
    have hinj : Set.InjOn (contractProj s(u, v)) M := fun x hx y hy hxy ↦ by
      rcases contractProj_eq_iff.mp hxy with hEq | hpair
      · exact hEq
      · rcases Sym2.eq_iff.mp hpair with ⟨hxu, _⟩ | ⟨_, hyu⟩
        · exact False.elim (huM (hxu ▸ hx))
        · exact False.elim (huM (hyu ▸ hy))
    have heq := hinj.ncard_image
    omega
  have hM'_card : (contractProj s(u, v) '' M).ncard = (G.contractEdge s(u, v)).cliqueNum := by
    have himg : contractProj s(u, v) '' M = contractProj s(u, v) '' (M \ {v}) := by
      ext c
      refine ⟨?_, fun ⟨x, ⟨hx, _⟩, hc⟩ ↦ ⟨x, hx, hc⟩⟩
      rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · subst hxv
        exact ⟨u, ⟨hu_mem, hadj.ne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
    have hv_not : v ∉ M \ {v} := Set.notMem_sdiff_of_mem (Set.mem_singleton v)
    have h1 : (contractProj s(u, v) '' M).ncard + 1 = M.ncard := by
      rw [himg, (contractProj_injOn_of_notMem (u := u) hv_not).ncard_image]
      exact Set.ncard_sdiff_singleton_add_one hv_mem (Set.toFinite M)
    omega
  obtain ⟨KH, SH, hKSH, hKH, _⟩ := hunbal.exists_isSplitPartition_cliqueNum_sub_one
  have hinter_le : ((contractProj s(u, v) '' M) ∩ SH).ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro c₁ hc₁ c₂ hc₂
    by_contra hne_c
    exact hKSH.isIndepSet hc₁.2 hc₂.2 hne_c (hM'_cl hc₁.1 hc₂.1 hne_c)
  have hsdiff_sub : (contractProj s(u, v) '' M) \ SH ⊆ KH :=
    fun c hc ↦ (hKSH.mem_or_mem c).resolve_right hc.2
  have hsdiff_le : ((contractProj s(u, v) '' M) \ SH).ncard ≤ KH.ncard :=
    Set.ncard_le_ncard hsdiff_sub (Set.toFinite KH)
  have hsum_M' :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard (contractProj s(u, v) '' M) SH (Set.toFinite _)
  have hsdiff_eq : (contractProj s(u, v) '' M) \ SH = KH :=
    Set.eq_of_subset_of_ncard_le hsdiff_sub (by omega) (Set.toFinite KH)
  have hKH_sub : KH ⊆ contractProj s(u, v) '' M := hsdiff_eq ▸ Set.sdiff_subset
  have hM'c_indep : (G.contractEdge s(u, v)).IsIndepSet (contractProj s(u, v) '' M)ᶜ :=
    hKSH.isIndepSet.mono fun c hc ↦ (hKSH.mem_or_mem c).resolve_left fun hcKH ↦ hc (hKH_sub hcKH)
  have hMc_indep : G.IsIndepSet Mᶜ := by
    intro x hx y hy hxy hadj_xy
    have hnot_img : ∀ {z : V}, z ∈ Mᶜ → contractProj s(u, v) z ∉ contractProj s(u, v) '' M :=
      fun {z} hz ⟨m, hm, hmz⟩ ↦ by
        rcases contractProj_eq_iff.mp hmz with rfl | hpair
        · exact hz hm
        · rcases Sym2.eq_iff.mp hpair with ⟨_, hzv⟩ | ⟨_, hzu⟩
          · exact hz (hzv ▸ hv_mem)
          · exact hz (hzu ▸ hu_mem)
    have hπ_ne : contractProj s(u, v) x ≠ contractProj s(u, v) y := fun hπ ↦ by
      rcases contractProj_eq_iff.mp hπ with hEq | hpair
      · exact hxy hEq
      · rcases Sym2.eq_iff.mp hpair with ⟨hxu, _⟩ | ⟨hxv, _⟩
        · exact hx (hxu ▸ hu_mem)
        · exact hx (hxv ▸ hv_mem)
    exact hM'c_indep (hnot_img hx) (hnot_img hy) hπ_ne
      (contractEdge_adj_iff.mpr ⟨hπ_ne, x, y, hadj_xy, rfl, rfl⟩)
  have hSplitG : G.IsSplitPartition M Mᶜ :=
    isSplitPartition_compl_right_iff.mpr ⟨hM.isClique, hMc_indep⟩
  have hcard_V := hadj.natCard_quotient_edgeSetoid_add_one
  obtain ⟨_, hcard_H⟩ := isUnbalancedSplit_iff_natCard_add_one_eq.mp hunbal
  have hind_le : (G.contractEdge s(u, v)).indepNum ≤ G.indepNum :=
    indepNum_contractEdge_le G s(u, v)
  have hsum_G : M.ncard + Mᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hSplitG.disjoint (Set.toFinite M) (Set.toFinite Mᶜ),
      hSplitG.union_eq_univ, Set.ncard_univ]
  have hupper : G.cliqueNum + G.indepNum ≤ Nat.card V + 1 := by
    rcases isSplitPartition_trichotomy hSplitG with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  exact isUnbalancedSplit_iff_natCard_add_one_eq.mpr ⟨⟨M, Mᶜ, hSplitG⟩, by omega⟩

private lemma isUnbalancedSplit_and_cliqueNum_of_natCard_eq_one {W : Type*} [Finite W]
    (H : SimpleGraph W) (hW : Nat.card W = 1) :
    H.cliqueNum = 1 ∧ H.IsUnbalancedSplit := by
  let eW : W ≃ Fin 1 := (Finite.equivFin W).trans (finCongr hW)
  have hsub : Subsingleton W := eW.injective.subsingleton
  let isoTop : H ≃g (⊤ : SimpleGraph (Fin 1)) :=
    { toEquiv := eW
      map_rel_iff' := fun {x y} ↦ by
        rw [Subsingleton.elim x y]
        simp }
  have hcl : H.cliqueNum = 1 := by
    rw [cliqueNum_congr isoTop, cliqueNum_top, Nat.card_fin]
  have hind : H.indepNum = 1 := by
    have hind1 : (⊤ : SimpleGraph (Fin 1)).indepNum = 1 := by
      rw [← cliqueNum_compl, compl_top]
      have hbot_eq_top : (⊥ : SimpleGraph (Fin 1)) = ⊤ := by
        ext x y; rw [Subsingleton.elim x y]; simp
      rw [hbot_eq_top, cliqueNum_top, Nat.card_fin]
    have hIsoCompl : Hᶜ ≃g (⊤ : SimpleGraph (Fin 1))ᶜ :=
      { toEquiv := eW
        map_rel_iff' := fun {x y} ↦ by rw [Subsingleton.elim x y]; simp }
    rw [← H.cliqueNum_compl, cliqueNum_congr hIsoCompl, (⊤ : SimpleGraph (Fin 1)).cliqueNum_compl,
      hind1]
  refine ⟨hcl, isUnbalancedSplit_iff_natCard_add_one_eq.mpr ⟨?_, by omega⟩⟩
  exact (Iso.isSplit_iff isoTop).mpr isSplit_top

/-- On a finite nontrivial vertex type `V`, a connected split graph `G` that is not isomorphic to
`starGraph n` for any `n ≥ 2` is unbalanced split if and only if there exists an edge
`e ∈ G.edgeSet` such that `(G.contractEdge e).cliqueNum + 1 = G.cliqueNum` and
`(G.contractEdge e).IsUnbalancedSplit`. -/
theorem isUnbalancedSplit_iff_exists_contractEdge {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hsplit : G.IsSplit)
    (hnoStar : ∀ n ≥ 2, IsEmpty (G ≃g starGraph n)) :
    G.IsUnbalancedSplit ↔
      ∃ e ∈ G.edgeSet,
        (G.contractEdge e).cliqueNum + 1 = G.cliqueNum ∧
          (G.contractEdge e).IsUnbalancedSplit := by
  refine ⟨fun hunbal ↦ ?_, fun ⟨e, he, hcl, hunbal⟩ ↦ ?_⟩
  · by_cases hcl2 : G.cliqueNum ≤ 2
    · obtain ⟨n, hn1, ⟨φ⟩⟩ :=
        nonempty_iso_starGraph_of_isUnbalancedSplit_of_cliqueNum_le_two hconn hunbal hcl2
      have hn_eq : n = 1 := by
        by_contra hne1
        exact (hnoStar n (by omega)).false φ
      subst hn_eq
      have hadj : G.Adj (φ.symm (.inl 0)) (φ.symm (.inr 0)) :=
        φ.symm.map_adj_iff.mpr (by simp)
      have hcardV : Nat.card V = 2 := by
        rw [Nat.card_congr φ.toEquiv, Nat.card_sum, Nat.card_fin]
      have hcardQ : Nat.card (Quotient (edgeSetoid s(φ.symm (.inl 0), φ.symm (.inr 0)))) = 1 := by
        have h1 := hadj.natCard_quotient_edgeSetoid_add_one; omega
      obtain ⟨hclQ, hunbalQ⟩ :=
        isUnbalancedSplit_and_cliqueNum_of_natCard_eq_one
          (G.contractEdge s(φ.symm (.inl 0), φ.symm (.inr 0))) hcardQ
      have hGcl2 : G.cliqueNum = 2 := by
        rw [cliqueNum_congr φ]
        have htop2 : starGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
          { toEquiv :=
              { toFun := fun | .inl _ => 0 | .inr _ => 1
                invFun := fun | 0 => .inl 0 | 1 => .inr 0
                left_inv := fun x ↦ by fin_cases x <;> rfl
                right_inv := fun i ↦ by fin_cases i <;> rfl }
            map_rel_iff' := fun {x y} ↦ by fin_cases x <;> fin_cases y <;> decide }
        rw [cliqueNum_congr htop2, cliqueNum_top, Nat.card_fin]
      exact ⟨s(φ.symm (.inl 0), φ.symm (.inr 0)), G.mem_edgeSet.mpr hadj,
        by rw [hclQ, hGcl2], hunbalQ⟩
    · have hcl3 : 3 ≤ G.cliqueNum := by omega
      obtain ⟨K, S, hKS, hK, hS⟩ := hunbal.exists_isSplitPartition_cliqueNum_sub_one
      obtain ⟨u, huK, v, hvK, huv_ne⟩ :=
        (Set.one_lt_ncard (Set.toFinite K)).mp (by omega : 1 < K.ncard)
      have hadj : G.Adj u v := hKS.isClique huK hvK huv_ne
      obtain ⟨hK'S', hK'_card, hS'_card⟩ :=
        isSplitPartition_contractEdge_clique hKS huK hvK huv_ne
      have hcl_ge : G.cliqueNum ≤ (G.contractEdge s(u, v)).cliqueNum + 1 :=
        cliqueNum_le_cliqueNum_contractEdge_add_one G s(u, v)
      have hind_le : (G.contractEdge s(u, v)).indepNum ≤ G.indepNum :=
        indepNum_contractEdge_le G s(u, v)
      have hind_ge : G.indepNum ≤ (G.contractEdge s(u, v)).indepNum := by
        rw [← hS, ← hS'_card]
        exact ncard_le_indepNum_of_isIndepSet hK'S'.isIndepSet
      have hind_eq : (G.contractEdge s(u, v)).indepNum = G.indepNum :=
        le_antisymm hind_le hind_ge
      have hH_cl : (G.contractEdge s(u, v)).cliqueNum + 1 = G.cliqueNum := by
        rcases isSplitPartition_trichotomy hK'S' with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hi⟩ <;> omega
      have hcard_V := hadj.natCard_quotient_edgeSetoid_add_one
      have hsum_G : K.ncard + S.ncard = Nat.card V := by
        rw [← Set.ncard_union_eq hKS.disjoint (Set.toFinite K) (Set.toFinite S),
          hKS.union_eq_univ, Set.ncard_univ]
      refine ⟨s(u, v), G.mem_edgeSet.mpr hadj, hH_cl,
        isUnbalancedSplit_iff_natCard_add_one_eq.mpr ⟨⟨_, _, hK'S'⟩, by omega⟩⟩
  · by_contra hnot_unbal
    have hbal : G.IsBalancedSplit := by
      rw [isUnbalancedSplit_iff] at hnot_unbal
      push Not at hnot_unbal
      exact hnot_unbal hsplit
    rcases isBalancedSplit_contractEdge_or_cliqueNum_eq hbal he with hbal' | hcl_eq
    · exact hunbal.not_isBalancedSplit hbal'
    · omega

/-- Integer-difference formulation of `isUnbalancedSplit_iff_exists_contractEdge`, matching the
subtracted clique-number identity `ω(G/e) = ω(G) - 1`. -/
theorem isUnbalancedSplit_iff_exists_contractEdge_int {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hsplit : G.IsSplit)
    (hnoStar : ∀ n ≥ 2, IsEmpty (G ≃g starGraph n)) :
    G.IsUnbalancedSplit ↔
      ∃ e ∈ G.edgeSet,
        ((G.contractEdge e).cliqueNum : ℤ) = (G.cliqueNum : ℤ) - 1 ∧
          (G.contractEdge e).IsUnbalancedSplit := by
  rw [isUnbalancedSplit_iff_exists_contractEdge hconn hsplit hnoStar]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  omega

/-- Single-vertex counterexample showing `[Nontrivial V]` is required in
`isUnbalancedSplit_iff_exists_contractEdge`: `(⊤ : SimpleGraph (Fin 1))` ($K_1$) is connected,
split, unbalanced split, and not isomorphic to `starGraph n` for any `n ≥ 2`, yet has empty edge
set. -/
theorem counterexample_unbalancedSplit_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).IsSplit ∧
      (⊤ : SimpleGraph (Fin 1)).IsUnbalancedSplit ∧
      (∀ n ≥ 2, IsEmpty ((⊤ : SimpleGraph (Fin 1)) ≃g starGraph n)) ∧
      ¬ ∃ e ∈ (⊤ : SimpleGraph (Fin 1)).edgeSet,
        ((⊤ : SimpleGraph (Fin 1)).contractEdge e).cliqueNum + 1 =
          (⊤ : SimpleGraph (Fin 1)).cliqueNum ∧
        ((⊤ : SimpleGraph (Fin 1)).contractEdge e).IsUnbalancedSplit := by
  refine ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ .refl u⟩, isSplit_top,
    (isUnbalancedSplit_and_cliqueNum_of_natCard_eq_one
      (⊤ : SimpleGraph (Fin 1)) (by simp)).2, ?_, ?_⟩
  · intro n hn
    refine ⟨fun φ ↦ ?_⟩
    have hcard := Nat.card_congr φ.toEquiv
    rw [Nat.card_fin, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hcard
    omega
  · rintro ⟨e, he, _⟩
    induction e with | h u v =>
    have hadj := (⊤ : SimpleGraph (Fin 1)).mem_edgeSet.mp he
    exact hadj.ne (Subsingleton.elim u v)

end UnbalancedSplitCharacterisation

/-! ### 4. Pseudo-Split and Nordhaus–Gaddum Characterizations -/

section PseudoSplitAndNordhausGaddum

/-- A finite simple graph `G` is pseudo-split (`(2K₂, C₄)`-free) if and only if its vertex set
admits a pseudo-split partition `(A, B, C)` into a clique `A`, an independent set `B`, and a set
`C` that is either empty or induces `cycleGraph 5`, with `A` complete to `C` and `B`
anti-complete to `C`. -/
theorem pseudoSplit_partition_characterisation {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsPseudoSplit ↔ ∃ A B C : Set V, G.IsPseudoSplitPartition A B C :=
  isPseudoSplit_iff_exists_isPseudoSplitPartition

/-- A finite connected simple graph `G` not belonging to `IsFigureOneGraph` is pseudo-split if and
only if either every single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is split, or `G`
admits a pseudo-split partition `(A, B, C)` whose core `C` induces `cycleGraph 5`. -/
theorem pseudoSplit_contraction_or_c5_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnotFig1 : ¬ IsFigureOneGraph G) :
    G.IsPseudoSplit ↔
      (∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit) ∨
        ∃ A B C : Set V,
          G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) := by
  refine ⟨fun hPS ↦ ?_, ?_⟩
  · obtain ⟨A, B, C, hABC⟩ := pseudoSplit_partition_characterisation.mp hPS
    rcases hABC.eq_empty_or_nonempty_iso with rfl | hC5
    · exact .inl
        ((isSplit_iff_forall_contractEdge_isSplit hconn hnotFig1).mp
          (hABC.isSplit_of_eq_empty rfl))
    · exact .inr ⟨A, B, C, hABC, hC5⟩
  · rintro (hall | ⟨A, B, C, hABC, _⟩)
    · exact ((isSplit_iff_forall_contractEdge_isSplit hconn hnotFig1).mpr hall).isPseudoSplit
    · exact hABC.isPseudoSplit

/-- A finite simple graph `G` is Nordhaus–Gaddum extremal (`G.IsNordhausGaddum`) if and only if `G`
is pseudo-split and not balanced split. -/
theorem nordhausGaddum_iff_pseudoSplit_and_not_balancedSplit {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsNordhausGaddum ↔ G.IsPseudoSplit ∧ ¬ G.IsBalancedSplit :=
  isNordhausGaddum_iff_isPseudoSplit_and_not_isBalancedSplit

/-- A finite simple graph `G` is Nordhaus–Gaddum extremal (`G.IsNordhausGaddum`) if and only if
either `G` is unbalanced split or `G` admits a pseudo-split partition `(A, B, C)` whose core `C`
induces `cycleGraph 5`. -/
theorem nordhausGaddum_iff_unbalancedSplit_or_c5_partition {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsNordhausGaddum ↔
      G.IsUnbalancedSplit ∨
        ∃ A B C : Set V,
          G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) :=
  isNordhausGaddum_iff_isUnbalancedSplit_or_exists_isPseudoSplitPartition

/-- On a finite nontrivial vertex type `V`, a connected simple graph `G` not isomorphic to
`starGraph n` for any `n ≥ 2` is Nordhaus–Gaddum extremal (`G.IsNordhausGaddum`) if and only if
either there exists an edge `e ∈ G.edgeSet` such that
`(G.contractEdge e).cliqueNum + 1 = G.cliqueNum` and `(G.contractEdge e).IsUnbalancedSplit`, or `G`
admits a pseudo-split partition `(A, B, C)` whose core `C` induces `cycleGraph 5`. -/
theorem nordhausGaddum_contraction_or_c5_partition {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hnoStar : ∀ n ≥ 2, IsEmpty (G ≃g starGraph n)) :
    G.IsNordhausGaddum ↔
      (∃ e ∈ G.edgeSet,
        (G.contractEdge e).cliqueNum + 1 = G.cliqueNum ∧
          (G.contractEdge e).IsUnbalancedSplit) ∨
        ∃ A B C : Set V,
          G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) := by
  refine ⟨fun hNG ↦ ?_, ?_⟩
  · rcases nordhausGaddum_iff_unbalancedSplit_or_c5_partition.mp hNG with hunbal | hC5
    · exact .inl
        ((isUnbalancedSplit_iff_exists_contractEdge hconn hunbal.isSplit hnoStar).mp hunbal)
    · exact .inr hC5
  · rintro (⟨e, he, hcl, hunbal⟩ | ⟨A, B, C, hABC, hC5⟩)
    · exact (isUnbalancedSplit_of_contractEdge he hcl hunbal).isNordhausGaddum
    · exact hABC.isNordhausGaddum_of_iso_cycleGraph_five hC5

/-- Integer-difference formulation of `nordhausGaddum_contraction_or_c5_partition`, matching the
subtracted clique-number identity `ω(G/e) = ω(G) - 1`. -/
theorem nordhausGaddum_contraction_or_c5_partition_int {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hnoStar : ∀ n ≥ 2, IsEmpty (G ≃g starGraph n)) :
    G.IsNordhausGaddum ↔
      (∃ e ∈ G.edgeSet,
        ((G.contractEdge e).cliqueNum : ℤ) = (G.cliqueNum : ℤ) - 1 ∧
          (G.contractEdge e).IsUnbalancedSplit) ∨
        ∃ A B C : Set V,
          G.IsPseudoSplitPartition A B C ∧ Nonempty (G.induce C ≃g cycleGraph 5) := by
  rw [nordhausGaddum_contraction_or_c5_partition hconn hnoStar]
  refine or_congr (exists_congr fun e ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_) Iff.rfl
  omega

/-- Single-vertex counterexample showing `[Nontrivial V]` is required in
`nordhausGaddum_contraction_or_c5_partition`: `(⊤ : SimpleGraph (Fin 1))` ($K_1$) is connected,
Nordhaus–Gaddum extremal, and not isomorphic to `starGraph n` for any `n ≥ 2`, yet has neither an
edge nor an induced `cycleGraph 5`. -/
theorem counterexample_nordhausGaddum_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).IsNordhausGaddum ∧
      (∀ n ≥ 2, IsEmpty ((⊤ : SimpleGraph (Fin 1)) ≃g starGraph n)) ∧
      ¬ ((∃ e ∈ (⊤ : SimpleGraph (Fin 1)).edgeSet,
            ((⊤ : SimpleGraph (Fin 1)).contractEdge e).cliqueNum + 1 =
              (⊤ : SimpleGraph (Fin 1)).cliqueNum ∧
            ((⊤ : SimpleGraph (Fin 1)).contractEdge e).IsUnbalancedSplit) ∨
          ∃ A B C : Set (Fin 1),
            (⊤ : SimpleGraph (Fin 1)).IsPseudoSplitPartition A B C ∧
              Nonempty (((⊤ : SimpleGraph (Fin 1)).induce C) ≃g cycleGraph 5)) := by
  obtain ⟨hconn, _, _, hnoStar, hnoEdge⟩ := counterexample_unbalancedSplit_top_fin_one
  refine ⟨hconn, isNordhausGaddum_top_fin_one, hnoStar, ?_⟩
  rintro (hedge | ⟨_, _, C, _, ⟨φ⟩⟩)
  · exact hnoEdge hedge
  · have hle : C.ncard ≤ 1 := by
      have hsub := Set.ncard_le_ncard (Set.subset_univ C) (Set.toFinite Set.univ)
      simpa using hsub
    have heq : C.ncard = 5 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv, Nat.card_fin]
    omega

end PseudoSplitAndNordhausGaddum

end Papers.arxiv_2107_10660
