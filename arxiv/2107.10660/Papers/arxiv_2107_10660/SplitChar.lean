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

public import Papers.arxiv_2107_10660.Contraction

/-!
# $2K_2$ Characterization and Edge-Contraction Characterization of Split Graphs

Formalization of the $2K_2$ edge-contraction characterization, the Földes–Hammer forbidden
induced-subgraph characterization, and the single-edge contraction characterization of split graphs
from Hany Ibrahim's `arXiv:2107.10660v2`.

## Main declarations

- **Claims for the $2K_2$ characterization**:
  `Papers.arxiv_2107_10660.claim1_2k2`,
  `Papers.arxiv_2107_10660.claim2_2k2`,
  `Papers.arxiv_2107_10660.claim3_2k2`,
  `Papers.arxiv_2107_10660.claim4_2k2`,
  `Papers.arxiv_2107_10660.claim5_2k2`,
  `Papers.arxiv_2107_10660.claim6_2k2`,
  `Papers.arxiv_2107_10660.claim7_2k2`,
  `Papers.arxiv_2107_10660.claim8_2k2`,
  `Papers.arxiv_2107_10660.claim9_2k2`,
  `Papers.arxiv_2107_10660.claim10_2k2`,
  `Papers.arxiv_2107_10660.claim11_2k2`,
  `Papers.arxiv_2107_10660.claim12_2k2`,
  `Papers.arxiv_2107_10660.claim13_2k2`.
- **Main $2K_2$ contraction characterization**:
  `Papers.arxiv_2107_10660.twoK2_contraction_characterisation`.
- **Földes–Hammer and split-graph edge-contraction characterizations**:
  `Papers.arxiv_2107_10660.foldesHammer_characterisation`,
  `Papers.arxiv_2107_10660.IsSplit.contractEdge`,
  `Papers.arxiv_2107_10660.isSplit_iff_forall_contractEdge_isSplit`.

## Source correspondence

- Claims 8.1–8.13 in the proof of Lemma 8 (`splitGraphs.tex:284-354`):
  `claim1_2k2` through `claim13_2k2`.
- Lemma 8 (`splitGraphs.tex:276-358`): `twoK2_contraction_characterisation`.
- Theorem 1 (`splitGraphs.tex:48-50`): `foldesHammer_characterisation`.
- Theorem 9 (`splitGraphs.tex:376-390`): `IsSplit.contractEdge`,
  `isSplit_iff_forall_contractEdge_isSplit`.

## Formalization notes

- In Claim 8.8 of Lemma 8 (`splitGraphs.tex:314-322`), when $N_C(u) \cap N_C(v) = \emptyset$, the
  proof only checks a third vertex $w \notin C$ with $|N_C(w)| \in \{3, 4\}$, omitting
  $|N_C(w)| = 2$ (which produces an induced $C_4$ if $N_C(w) \in \{N_C(u), N_C(v)\}$, an induced
  $C_5$ if $|N_C(w) \cap N_C(u)| = 1$, or a $2K_2$-preserving contraction when $w$ has two adjacent
  neighbors in $C$). Claims 8.8–8.13 also rely on the running context of Lemma 8 (connectedness,
  $u \neq v$, non-adjacency of $u$ and $v$, and in Claims 8.8, 8.11, 8.12 that degree-$2$ vertices
  outside $C$ are not adjacent to two adjacent vertices in $C$); `claim8_2k2` through `claim13_2k2`
  make these local hypotheses explicit.
- In Theorem 9 (`splitGraphs.tex:376-390`), the backward implication cites Lemma 8 without
  addressing the $C_6$ case; contracting any edge of $C_6$ produces $C_5$
  (`contractEdge_cycleGraph_iso`), which is not split.
-/

public section

namespace Papers.arxiv_2107_10660

open SimpleGraph

/-! ### 1. Structural and Embedding Helpers for $2K_2$ -/

section Helpers

private lemma iso_induce_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) : Nonempty (H ≃g G.induce (Set.range f)) :=
  ⟨{ toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := f.map_adj_iff }⟩

private lemma embedding_contractEdge_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) {e : Sym2 V}
    (iso : G.induce (Set.range f) ≃g (G.contractEdge e).induce (contractProj e '' Set.range f)) :
    Nonempty (H ↪g G.contractEdge e) := by
  obtain ⟨isoRange⟩ := iso_induce_range f
  exact ⟨(Embedding.induce (contractProj e '' Set.range f)).comp
    (iso.toEmbedding.comp isoRange.toEmbedding)⟩

private lemma iso_symm_of_embedding_surj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ↪g G) (hsurj : Function.Surjective e) : Nonempty (G ≃g H) :=
  ⟨({ toEquiv := Equiv.ofBijective e ⟨e.injective, hsurj⟩,
      map_rel_iff' := e.map_adj_iff } : H ≃g G).symm⟩

private lemma exists_contractEdge_c4_of_c4_and_twoK2 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : Nonempty (twoK2Graph ↪g G))
    (hC4 : Nonempty (cycleGraph 4 ↪g G)) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨f⟩ := h2K2
  rcases cycleFour_contraction_characterisation hconn hC4 with
    ⟨l, _, ⟨e⟩⟩ | h | h | hcon
  · exact ((isEmpty_twoK2Graph_completeBipartite_fin_two l).false (e.toEmbedding.comp f)).elim
  · obtain ⟨e⟩ := h
    exact (isEmpty_twoK2Graph_wheelFourGraph.false (e.toEmbedding.comp f)).elim
  · obtain ⟨e⟩ := h
    exact (isEmpty_twoK2Graph_twoJoinCycleFourGraph.false (e.toEmbedding.comp f)).elim
  · exact hcon

private lemma exists_c4_contract_of_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : Nonempty (twoK2Graph ↪g G))
    {x u y v : V} (hnexy : x ≠ y) (hneuv : u ≠ v)
    (hxu : G.Adj x u) (huy : G.Adj u y) (hyv : G.Adj y v) (hvx : G.Adj v x)
    (hnxy : ¬ G.Adj x y) (hnuv : ¬ G.Adj u v) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) :=
  exists_contractEdge_c4_of_c4_and_twoK2 hconn h2K2
    ⟨cycleFourEmbeddingOfEdges hnexy hneuv hxu huy hyv hvx hnxy hnuv⟩

private lemma exists_c4_contract_of_five {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃)
    (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) :=
  exists_contractEdge_embedding_cycleGraph_four_of_cycleGraph_five
    ⟨cycleFiveEmbeddingOfEdges h01 h12 h23 h34 h40 h02 h03 h13 h14 h24⟩

private def pathFiveEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄) :
    pathGraph 5 ↪g G :=
  let fn : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hrel : ∀ i j : Fin 5, G.Adj (fn i) (fn j) ↔ (pathGraph 5).Adj i j := by
    intro i j
    suffices hlt : ∀ a b : Fin 5, a < b → (G.Adj (fn a) (fn b) ↔ (pathGraph 5).Adj a b) by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [G.adj_comm, (pathGraph 5).adj_comm]; exact hlt j i h
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first
      | exact absurd hab (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := (by decide : ∀ i j : Fin 5,
        (∀ k : Fin 5, (pathGraph 5).Adj i k ↔ (pathGraph 5).Adj j k) → i = j) x y fun z ↦ by
      rw [← hrel x z, ← hrel y z, hxy]
    map_rel_iff' := hrel _ _ }

private lemma ncard_range_twoK2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G) :
    (Set.range f).ncard = 4 := by
  rw [Set.ncard_range_of_injective f.injective, Nat.card_sum, Nat.card_fin]

private lemma fin2_ne_add_one (i : Fin 2) : i ≠ i + 1 := by fin_cases i <;> decide

private lemma fin2_eq_or_eq_add_one (i k : Fin 2) : k = i ∨ k = i + 1 := by
  fin_cases i <;> fin_cases k <;> decide

private lemma twoK2_adj_inl {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G) (i : Fin 2) :
    G.Adj (f (.inl i)) (f (.inl (i + 1))) :=
  f.map_adj_iff.mpr (twoK2Graph_adj_inl.mpr (fin2_ne_add_one i))

private lemma twoK2_adj_inr {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G) (j : Fin 2) :
    G.Adj (f (.inr j)) (f (.inr (j + 1))) :=
  f.map_adj_iff.mpr (twoK2Graph_adj_inr.mpr (fin2_ne_add_one j))

private lemma twoK2_not_adj_inl_inr {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (i j : Fin 2) : ¬ G.Adj (f (.inl i)) (f (.inr j)) :=
  mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr i j)

private lemma twoK2_not_adj_inr_inl {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (j i : Fin 2) : ¬ G.Adj (f (.inr j)) (f (.inl i)) :=
  mt f.map_adj_iff.mp (not_twoK2Graph_adj_inr_inl j i)

private lemma twoK2_inl_ne_inr {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (i j : Fin 2) : f (.inl i) ≠ f (.inr j) :=
  f.injective.ne (by simp)

private lemma twoK2_pair_inl_eq {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (i : Fin 2) : ({f (.inl i), f (.inl (i + 1))} : Set V) = {f (.inl 0), f (.inl 1)} := by
  fin_cases i
  · rfl
  · exact Set.pair_comm (f (.inl 1)) (f (.inl 0))

private lemma twoK2_pair_inr_eq {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (j : Fin 2) : ({f (.inr j), f (.inr (j + 1))} : Set V) = {f (.inr 0), f (.inr 1)} := by
  fin_cases j
  · rfl
  · exact Set.pair_comm (f (.inr 1)) (f (.inr 0))

private lemma eq_of_notMem_range_of_ncard_eq_one {V : Type*} {S : Set V}
    (hcard : Sᶜ.ncard = 1) {v : V} (hv : v ∉ S) {z : V} (hz : z ∉ S) : z = v := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
  have hzw : z ∈ Sᶜ := hz
  have hvw : v ∈ Sᶜ := hv
  rw [hw, Set.mem_singleton_iff] at hzw hvw
  exact hzw.trans hvw.symm

private lemma twoK2_pair_of_ncard_eq_two {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    {S : Set V} (hS : S ⊆ Set.range f) (hcard : S.ncard = 2)
    (hne_inl : S ≠ {f (.inl 0), f (.inl 1)}) (hne_inr : S ≠ {f (.inr 0), f (.inr 1)}) :
    ∃ i j : Fin 2, S = {f (.inl i), f (.inr j)} := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard
  obtain ⟨x, rfl⟩ := hS (Set.mem_insert a {b})
  obtain ⟨y, rfl⟩ := hS (Set.mem_insert_of_mem (f x) rfl)
  have hxy : x ≠ y := fun h ↦ hab (congrArg f h)
  rcases x with i | j <;> rcases y with i' | j'
  · have hi : i' = i + 1 := (fin2_eq_or_eq_add_one i i').resolve_left
      fun h ↦ hxy (congrArg Sum.inl h.symm)
    subst hi; exact absurd (twoK2_pair_inl_eq f i) hne_inl
  · exact ⟨i, j', rfl⟩
  · exact ⟨i', j, Set.pair_comm _ _⟩
  · have hj : j' = j + 1 := (fin2_eq_or_eq_add_one j j').resolve_left
      fun h ↦ hxy (congrArg Sum.inr h.symm)
    subst hj; exact absurd (twoK2_pair_inr_eq f j) hne_inr

private lemma twoK2_sdiff_ncard_eq_one {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    {S : Set V} (hS : S ⊆ Set.range f) (hcard : S.ncard = 3) :
    (Set.range f \ S).ncard = 1 := by
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hS (Set.finite_range f)
  have h4 := ncard_range_twoK2 f
  omega

private lemma twoK2_or_mem_of_ncard_eq_three {V : Type*} {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) {v a b : V} (ha : a ∈ Set.range f) (hb : b ∈ Set.range f)
    (hab : a ≠ b) (hN : (G.neighborSet v ∩ Set.range f).ncard = 3) :
    G.Adj v a ∨ G.Adj v b := by
  by_contra hneither
  push Not at hneither
  have hsub : ({a, b} : Set V) ⊆ Set.range f \ (G.neighborSet v ∩ Set.range f) := by
    rintro z (rfl | rfl)
    · exact ⟨ha, fun h ↦ hneither.1 h.1⟩
    · exact ⟨hb, fun h ↦ hneither.2 h.1⟩
  have hle2 : 2 ≤ (Set.range f \ (G.neighborSet v ∩ Set.range f)).ncard := by
    have h2 := Set.ncard_pair hab
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hadd := Set.ncard_sdiff_add_ncard_of_subset
    (s := G.neighborSet v ∩ Set.range f) (t := Set.range f)
    Set.inter_subset_right (Set.finite_range f)
  have h4 := ncard_range_twoK2 f
  omega

private lemma twoK2_decomp_of_ncard_eq_three {V : Type*} {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) {S : Set V} (hS : S ⊆ Set.range f) (hcard : S.ncard = 3) :
    ∃ a b c d : V, a ∉ S ∧ S = {b, c, d} ∧ Set.range f = {a, b, c, d} ∧
      G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d := by
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp (twoK2_sdiff_ncard_eq_one f hS hcard)
  have hw_mem : w ∈ Set.range f \ S := hw_eq ▸ Set.mem_singleton w
  obtain ⟨x, rfl⟩ := hw_mem.1
  have hmem_S_of : ∀ {z : V}, z ∈ Set.range f → z ≠ f x → z ∈ S := fun hz hne ↦ by
    by_contra hnot
    exact hne (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hz, hnot⟩))
  have hS_eq_of : ∀ {b c d : V}, b ∈ Set.range f → c ∈ Set.range f → d ∈ Set.range f →
      b ≠ f x → c ≠ f x → d ≠ f x → b ≠ c → b ≠ d → c ≠ d →
      (∀ z ∈ Set.range f, z = f x ∨ z = b ∨ z = c ∨ z = d) →
      S = {b, c, d} ∧ Set.range f = {f x, b, c, d} := by
    intro b c d hb hc hd hbx hcx hdx hbc hbd hcd hcov
    have hSub : ({b, c, d} : Set V) ⊆ S := by
      rintro z (rfl | rfl | rfl)
      exacts [hmem_S_of hb hbx, hmem_S_of hc hcx, hmem_S_of hd hdx]
    have h3 : ({b, c, d} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by rintro (rfl | rfl) <;> contradiction) (Set.toFinite _),
        Set.ncard_pair hcd]
    have hSe : S = {b, c, d} :=
      (Set.eq_of_subset_of_ncard_le hSub (by rw [hcard, h3]) ((Set.finite_range f).subset hS)).symm
    refine ⟨hSe, Set.Subset.antisymm (fun z hz ↦ ?_) ?_⟩
    · rcases hcov z hz with rfl | rfl | rfl | rfl
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))]
    · rintro z (rfl | rfl | rfl | rfl) <;> first | exact ⟨x, rfl⟩ | assumption
  rcases x with i | j
  · refine ⟨f (.inl i), f (.inl (i + 1)), f (.inr 0), f (.inr 1), hw_mem.2, ?_⟩
    have h_eq := hS_eq_of ⟨.inl (i + 1), rfl⟩ ⟨.inr 0, rfl⟩ ⟨.inr 1, rfl⟩
      ((twoK2_adj_inl f i).ne') (twoK2_inl_ne_inr f i 0).symm (twoK2_inl_ne_inr f i 1).symm
      (twoK2_inl_ne_inr f (i + 1) 0) (twoK2_inl_ne_inr f (i + 1) 1) (twoK2_adj_inr f 0).ne
      (by rintro _ ⟨a | b, rfl⟩
          · rcases fin2_eq_or_eq_add_one i a with rfl | rfl <;> simp
          · fin_cases b <;> simp)
    exact ⟨h_eq.1, h_eq.2, twoK2_adj_inl f i, twoK2_adj_inr f 0,
      twoK2_not_adj_inl_inr f i 0, twoK2_not_adj_inl_inr f i 1,
      twoK2_not_adj_inl_inr f (i + 1) 0, twoK2_not_adj_inl_inr f (i + 1) 1⟩
  · refine ⟨f (.inr j), f (.inr (j + 1)), f (.inl 0), f (.inl 1), hw_mem.2, ?_⟩
    have h_eq := hS_eq_of ⟨.inr (j + 1), rfl⟩ ⟨.inl 0, rfl⟩ ⟨.inl 1, rfl⟩
      ((twoK2_adj_inr f j).ne') (twoK2_inl_ne_inr f 0 j) (twoK2_inl_ne_inr f 1 j)
      (twoK2_inl_ne_inr f 0 (j + 1)).symm (twoK2_inl_ne_inr f 1 (j + 1)).symm
      (twoK2_adj_inl f 0).ne
      (by rintro _ ⟨a | b, rfl⟩
          · fin_cases a <;> simp
          · rcases fin2_eq_or_eq_add_one j b with rfl | rfl <;> simp)
    exact ⟨h_eq.1, h_eq.2, twoK2_adj_inr f j, twoK2_adj_inl f 0,
      twoK2_not_adj_inr_inl f j 0, twoK2_not_adj_inr_inl f j 1,
      twoK2_not_adj_inr_inl f (j + 1) 0, twoK2_not_adj_inr_inl f (j + 1) 1⟩

private lemma twoK2_not_adj_add_one_inl {V : Type*} {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) {u : V} {i j : Fin 2}
    (huN : G.neighborSet u ∩ Set.range f = {f (.inl i), f (.inr j)}) :
    ¬ G.Adj u (f (.inl (i + 1))) := fun h ↦ by
  rcases (huN ▸ ⟨h, ⟨.inl (i + 1), rfl⟩⟩ :
      f (.inl (i + 1)) ∈ ({f (.inl i), f (.inr j)} : Set V)) with h1 | h2
  · exact fin2_ne_add_one i (Sum.inl.inj (f.injective h1)).symm
  · exact twoK2_inl_ne_inr f (i + 1) j h2

private lemma twoK2_not_adj_add_one_inr {V : Type*} {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) {u : V} {i j : Fin 2}
    (huN : G.neighborSet u ∩ Set.range f = {f (.inl i), f (.inr j)}) :
    ¬ G.Adj u (f (.inr (j + 1))) := fun h ↦ by
  rcases (huN ▸ ⟨h, ⟨.inr (j + 1), rfl⟩⟩ :
      f (.inr (j + 1)) ∈ ({f (.inl i), f (.inr j)} : Set V)) with h1 | h2
  · exact twoK2_inl_ne_inr f i (j + 1) h1.symm
  · exact fin2_ne_add_one j (Sum.inr.inj (f.injective h2)).symm

private lemma ne_of_adj_of_not_adj_both {V : Type*} {G : SimpleGraph V} {b c d : V}
    (hcd : G.Adj c d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) : b ≠ c ∧ b ≠ d :=
  ⟨fun h ↦ hbd (h ▸ hcd), fun h ↦ hbc (h ▸ hcd.symm)⟩

private lemma twoK2_adj_of_ncard_eq_four {V : Type*} {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) {v : V} (hN : (G.neighborSet v ∩ Set.range f).ncard = 4)
    {x : V} (hx : x ∈ Set.range f) : G.Adj v x := by
  have heq : G.neighborSet v ∩ Set.range f = Set.range f :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [hN, ncard_range_twoK2 f]) (Set.finite_range f)
  exact (heq.symm ▸ hx).1

end Helpers

/-! ### 2. $2K_2$ Contraction Characterization -/

section TwoK2Characterisation

/-- For `f : twoK2Graph ↪g G`, if two adjacent vertices lie outside `Set.range f`, then contracting
the edge between them preserves an induced `twoK2Graph`. -/
theorem claim1_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hadj : G.Adj u v) :
    ∃ e ∈ G.edgeSet, Nonempty (twoK2Graph ↪g G.contractEdge e) :=
  ⟨s(u, v), G.mem_edgeSet.mpr hadj,
    embedding_contractEdge_of_iso f (contractionIsoOfNotMem hu hv)⟩

/-- For `f : twoK2Graph ↪g G`, if `G` is connected and `Set.range f` is not a dominating set of `G`,
then some single-edge contraction of `G` contains an induced `twoK2Graph`. -/
theorem claim2_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) (hndom : ¬ G.IsDominatingSet (Set.range f)) :
    ∃ e ∈ G.edgeSet, Nonempty (twoK2Graph ↪g G.contractEdge e) := by
  obtain ⟨e, he, ⟨iso⟩⟩ :=
    exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty (C := Set.range f)
      hconn ⟨f (.inl 0), .inl 0, rfl⟩ hndom
  exact ⟨e, he, embedding_contractEdge_of_iso f iso⟩

/-- For `f : twoK2Graph ↪g G`, if a vertex `v ∉ Set.range f` has `1` neighbor in `Set.range f` or is
adjacent to exactly the two endpoints of one edge of `twoK2Graph`, then some single-edge contraction
of `G` contains an induced `twoK2Graph`. -/
theorem claim3_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    {v : V} (hv : v ∉ Set.range f)
    (hN : (G.neighborSet v ∩ Set.range f).ncard = 1 ∨
      G.neighborSet v ∩ Set.range f = {f (.inl 0), f (.inl 1)} ∨
      G.neighborSet v ∩ Set.range f = {f (.inr 0), f (.inr 1)}) :
    ∃ e ∈ G.edgeSet, Nonempty (twoK2Graph ↪g G.contractEdge e) := by
  let C : Set V := Set.range f
  rcases hN with h1 | h_inl | h_inr
  · obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp h1
    have hu_mem : u ∈ G.neighborSet v ∩ C := hu_eq ▸ Set.mem_singleton u
    have hsub : (G.neighborSet v ∩ C) \ {u} ⊆ G.neighborSet u ∩ C := by
      rw [hu_eq, Set.sdiff_self]; exact Set.empty_subset _
    exact ⟨s(u, v), G.mem_edgeSet.mpr hu_mem.1.symm,
      embedding_contractEdge_of_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩
  · have hmem0 : f (.inl 0) ∈ G.neighborSet v ∩ C :=
      h_inl ▸ Set.mem_insert (f (.inl 0)) {f (.inl 1)}
    have hadj01 : G.Adj (f (.inl 0)) (f (.inl 1)) := twoK2_adj_inl f 0
    have hsub : (G.neighborSet v ∩ C) \ {f (.inl 0)} ⊆ G.neighborSet (f (.inl 0)) ∩ C := by
      intro w ⟨hw, hwne⟩; rw [h_inl] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl hwne
      · exact ⟨hadj01, ⟨.inl 1, rfl⟩⟩
    exact ⟨s(f (.inl 0), v), G.mem_edgeSet.mpr hmem0.1.symm,
      embedding_contractEdge_of_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩
  · have hmem0 : f (.inr 0) ∈ G.neighborSet v ∩ C :=
      h_inr ▸ Set.mem_insert (f (.inr 0)) {f (.inr 1)}
    have hadj01 : G.Adj (f (.inr 0)) (f (.inr 1)) := twoK2_adj_inr f 0
    have hsub : (G.neighborSet v ∩ C) \ {f (.inr 0)} ⊆ G.neighborSet (f (.inr 0)) ∩ C := by
      intro w ⟨hw, hwne⟩; rw [h_inr] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl hwne
      · exact ⟨hadj01, ⟨.inr 1, rfl⟩⟩
    exact ⟨s(f (.inr 0), v), G.mem_edgeSet.mpr hmem0.1.symm,
      embedding_contractEdge_of_iso f (contractionIsoOfSubsetNeighbors hv hsub)⟩

/-- For `f : twoK2Graph ↪g G`, if `Set.range f = Set.univ`, then `G` is isomorphic to
`twoK2Graph`. -/
theorem claim4_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (huniv : Set.range f = Set.univ) : Nonempty (G ≃g twoK2Graph) :=
  iso_symm_of_embedding_surj f fun x ↦ Set.mem_range.mp (huniv ▸ Set.mem_univ x)

/-- For `f : twoK2Graph ↪g G`, if `(Set.range f)ᶜ` has cardinality `1` and its unique vertex `v` is
adjacent in `Set.range f` to exactly one vertex from each edge of `twoK2Graph`, then `G` is
isomorphic to `pathGraph 5` ($P_5$). -/
theorem claim5_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hcard : (Set.range f)ᶜ.ncard = 1) {v : V} (hv : v ∉ Set.range f)
    (hN : ∃ x ∈ ({f (.inl 0), f (.inl 1)} : Set V), ∃ y ∈ ({f (.inr 0), f (.inr 1)} : Set V),
      G.neighborSet v ∩ Set.range f = {x, y}) :
    Nonempty (G ≃g pathGraph 5) := by
  obtain ⟨x, hx, y, hy, hN_eq⟩ := hN
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, x = f (.inl i) := by rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, y = f (.inr j) := by rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
  have hvi : G.Adj v (f (.inl i)) := (hN_eq ▸ Set.mem_insert (f (.inl i)) {f (.inr j)}).1
  have hvj : G.Adj v (f (.inr j)) := (hN_eq ▸ Set.mem_insert_of_mem (f (.inl i)) rfl).1
  have hn_vi1 := twoK2_not_adj_add_one_inl f hN_eq
  have hn_vj1 := twoK2_not_adj_add_one_inr f hN_eq
  let emb : pathGraph 5 ↪g G :=
    pathFiveEmbeddingOfEdges (twoK2_adj_inl f i).symm hvi.symm hvj (twoK2_adj_inr f j)
      (fun h ↦ hn_vi1 h.symm) (twoK2_not_adj_inl_inr f (i + 1) j)
      (twoK2_not_adj_inl_inr f (i + 1) (j + 1)) (twoK2_not_adj_inl_inr f i j)
      (twoK2_not_adj_inl_inr f i (j + 1)) hn_vj1
  refine iso_symm_of_embedding_surj emb fun z ↦ ?_
  classical
  by_cases hz : z ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hz
    rcases k with a | b
    · rcases fin2_eq_or_eq_add_one i a with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rcases fin2_eq_or_eq_add_one j b with rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  · exact ⟨2, (eq_of_notMem_range_of_ncard_eq_one hcard hv hz).symm⟩

/-- For `f : twoK2Graph ↪g G`, if `(Set.range f)ᶜ` has cardinality `1` and its unique vertex `v`
has `3` neighbors in `Set.range f`, then `G` is isomorphic to `hammerGraph`. -/
theorem claim6_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hcard : (Set.range f)ᶜ.ncard = 1) {v : V} (hv : v ∉ Set.range f)
    (hN : (G.neighborSet v ∩ Set.range f).ncard = 3) :
    Nonempty (G ≃g hammerGraph) := by
  obtain ⟨a, b, c, d, ha_not, hN_eq, hC_eq, hab, hcd, hac, had, hbc, hbd⟩ :=
    twoK2_decomp_of_ncard_eq_three f Set.inter_subset_right hN
  have ha_C : a ∈ Set.range f := by rw [hC_eq]; exact Set.mem_insert a {b, c, d}
  have hnav : ¬ G.Adj a v := fun h ↦ ha_not ⟨h.symm, ha_C⟩
  have hvb : G.Adj v b := (hN_eq ▸ Set.mem_insert b {c, d}).1
  have hvc : G.Adj v c := (hN_eq ▸ Set.mem_insert_of_mem b (Set.mem_insert c {d})).1
  have hvd : G.Adj v d := (hN_eq ▸ Set.mem_insert_of_mem b (Set.mem_insert_of_mem c rfl)).1
  let emb : hammerGraph ↪g G :=
    hammerEmbeddingOfEdges (v₀ := a) (v₁ := b) (v₂ := v) (v₃ := c) (v₄ := d)
      hab hvb.symm hvc hcd hvd hnav hac had hbc hbd
  refine iso_symm_of_embedding_surj emb fun z ↦ ?_
  classical
  by_cases hz : z ∈ Set.range f
  · rw [hC_eq] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  · exact ⟨2, (eq_of_notMem_range_of_ncard_eq_one hcard hv hz).symm⟩

/-- For `f : twoK2Graph ↪g G`, if `(Set.range f)ᶜ` has cardinality `1` and its unique vertex `v`
has `4` neighbors in `Set.range f`, then `G` is isomorphic to `butterflyGraph`. -/
theorem claim7_2k2 {V : Type*} {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hcard : (Set.range f)ᶜ.ncard = 1) {v : V} (hv : v ∉ Set.range f)
    (hN : (G.neighborSet v ∩ Set.range f).ncard = 4) :
    Nonempty (G ≃g butterflyGraph) := by
  have hadj := fun {x} hx ↦ twoK2_adj_of_ncard_eq_four f hN (x := x) hx
  let emb : butterflyGraph ↪g G :=
    butterflyEmbeddingOfEdges
      (v₀ := f (.inl 0)) (v₁ := f (.inl 1)) (v₂ := v) (v₃ := f (.inr 0)) (v₄ := f (.inr 1))
      (twoK2_adj_inl f 0) (hadj ⟨.inl 1, rfl⟩).symm (hadj ⟨.inl 0, rfl⟩).symm
      (hadj ⟨.inr 0, rfl⟩) (twoK2_adj_inr f 0) (hadj ⟨.inr 1, rfl⟩)
      (twoK2_not_adj_inl_inr f 0 0) (twoK2_not_adj_inl_inr f 0 1)
      (twoK2_not_adj_inl_inr f 1 0) (twoK2_not_adj_inl_inr f 1 1)
  refine iso_symm_of_embedding_surj emb fun z ↦ ?_
  classical
  by_cases hz : z ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hz
    rcases k with a | b <;> [fin_cases a; fin_cases b] <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  · exact ⟨2, (eq_of_notMem_range_of_ncard_eq_one hcard hv hz).symm⟩

private lemma claim8_disjoint_case {V : Type*} [Finite V] {G : SimpleGraph V}
    (f : twoK2Graph ↪g G) (hconn : G.Connected) (hindep : G.IsIndepSet (Set.range f)ᶜ)
    (hno3 : ∀ w, w ∉ Set.range f →
      (G.neighborSet w ∩ Set.range f).ncard ≠ 1 ∧
      G.neighborSet w ∩ Set.range f ≠ {f (.inl 0), f (.inl 1)} ∧
      G.neighborSet w ∩ Set.range f ≠ {f (.inr 0), f (.inr 1)})
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hne : u ≠ v)
    {i₁ j₁ : Fin 2}
    (huN : G.neighborSet u ∩ Set.range f = {f (.inl i₁), f (.inr j₁)})
    (hvN : G.neighborSet v ∩ Set.range f = {f (.inl (i₁ + 1)), f (.inr (j₁ + 1))}) :
    Nonempty (G ≃g cycleGraph 6) ∨
      ∃ e ∈ G.edgeSet,
        Nonempty (twoK2Graph ↪g G.contractEdge e) ∨
          Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  let x := f (.inl i₁); let x' := f (.inl (i₁ + 1))
  let y := f (.inr j₁); let y' := f (.inr (j₁ + 1))
  have hnuv : ¬ G.Adj u v := hindep hu hv hne
  have hux : G.Adj u x := (huN ▸ Set.mem_insert x {y}).1
  have huy : G.Adj u y := (huN ▸ Set.mem_insert_of_mem x rfl).1
  have hvx' : G.Adj v x' := (hvN ▸ Set.mem_insert x' {y'}).1
  have hvy' : G.Adj v y' := (hvN ▸ Set.mem_insert_of_mem x' rfl).1
  have hnux' := twoK2_not_adj_add_one_inl f huN
  have hnuy' := twoK2_not_adj_add_one_inr f huN
  have hnvx : ¬ G.Adj v x := by simpa [add_assoc] using twoK2_not_adj_add_one_inl f hvN
  have hnvy : ¬ G.Adj v y := by simpa [add_assoc] using twoK2_not_adj_add_one_inr f hvN
  have h2K2 : Nonempty (twoK2Graph ↪g G) := ⟨f⟩
  classical
  by_cases hexw : ∃ w, w ∉ Set.range f ∧ w ≠ u ∧ w ≠ v
  · obtain ⟨w, hw, hwu, hwv⟩ := hexw
    by_cases hdom : G.IsDominatingSet (Set.range f)
    · have hnuw : ¬ G.Adj u w := hindep hu hw hwu.symm
      have hnvw : ¬ G.Adj v w := hindep hv hw hwv.symm
      obtain ⟨c, hc, hwc⟩ := (G.isDominatingSet_iff (Set.range f)).mp hdom w hw
      have hpos : 0 < (G.neighborSet w ∩ Set.range f).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hwc, hc⟩
      have hle : (G.neighborSet w ∩ Set.range f).ncard ≤ 4 :=
        ncard_range_twoK2 f ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.finite_range f)
      obtain ⟨hne1, hne_inl, hne_inr⟩ := hno3 w hw
      have h234 : (G.neighborSet w ∩ Set.range f).ncard = 2 ∨
          (G.neighborSet w ∩ Set.range f).ncard = 3 ∨
          (G.neighborSet w ∩ Set.range f).ncard = 4 := by omega
      rcases h234 with hw2 | hw3 | hw4
      · obtain ⟨i₃, j₃, hwN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hw2
          hne_inl hne_inr
        rcases fin2_eq_or_eq_add_one i₁ i₃ with hi | hi <;>
          rcases fin2_eq_or_eq_add_one j₁ j₃ with hj | hj <;> rw [hi, hj] at hwN
        · have hwx : G.Adj w x := (hwN ▸ Set.mem_insert x {y}).1
          have hwy : G.Adj w y := (hwN ▸ Set.mem_insert_of_mem x rfl).1
          obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
            (twoK2_inl_ne_inr f i₁ j₁) hwu.symm hux.symm huy hwy.symm hwx
            (twoK2_not_adj_inl_inr f i₁ j₁) hnuw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
        · have hwx : G.Adj w x := (hwN ▸ Set.mem_insert x {y'}).1
          have hwy' : G.Adj w y' := (hwN ▸ Set.mem_insert_of_mem x rfl).1
          have hnwx' := twoK2_not_adj_add_one_inl f hwN
          obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_five (twoK2_adj_inl f i₁) hvx'.symm
            hvy' hwy'.symm hwx (fun h ↦ hnvx h.symm) (twoK2_not_adj_inl_inr f i₁ (j₁ + 1))
            (twoK2_not_adj_inl_inr f (i₁ + 1) (j₁ + 1)) (fun h ↦ hnwx' h.symm) hnvw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
        · have hwx' : G.Adj w x' := (hwN ▸ Set.mem_insert x' {y}).1
          have hwy : G.Adj w y := (hwN ▸ Set.mem_insert_of_mem x' rfl).1
          have hnwy' := twoK2_not_adj_add_one_inr f hwN
          obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_five (twoK2_adj_inr f j₁) hvy'.symm
            hvx' hwx'.symm hwy (fun h ↦ hnvy h.symm) (twoK2_not_adj_inr_inl f j₁ (i₁ + 1))
            (twoK2_not_adj_inr_inl f (j₁ + 1) (i₁ + 1)) (fun h ↦ hnwy' h.symm) hnvw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
        · have hwx' : G.Adj w x' := (hwN ▸ Set.mem_insert x' {y'}).1
          have hwy' : G.Adj w y' := (hwN ▸ Set.mem_insert_of_mem x' rfl).1
          obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
            (twoK2_inl_ne_inr f (i₁ + 1) (j₁ + 1)) hwv.symm hvx'.symm hvy' hwy'.symm hwx'
            (twoK2_not_adj_inl_inr f (i₁ + 1) (j₁ + 1)) hnvw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
      · have hpair_or : (G.Adj w x ∧ G.Adj w y) ∨ (G.Adj w x' ∧ G.Adj w y') := by
          by_contra hneither
          push Not at hneither
          obtain ⟨z₁, hz₁_mem, hz₁_not⟩ : ∃ z₁ ∈ ({x, y} : Set V), ¬ G.Adj w z₁ := by
            by_cases hwx : G.Adj w x
            · exact ⟨y, Or.inr rfl, hneither.1 hwx⟩
            · exact ⟨x, Or.inl rfl, hwx⟩
          obtain ⟨z₂, hz₂_mem, hz₂_not⟩ : ∃ z₂ ∈ ({x', y'} : Set V), ¬ G.Adj w z₂ := by
            by_cases hwx' : G.Adj w x'
            · exact ⟨y', Or.inr rfl, hneither.2 hwx'⟩
            · exact ⟨x', Or.inl rfl, hwx'⟩
          have hz₁_C : z₁ ∈ Set.range f := by rcases hz₁_mem with rfl | rfl <;> exact ⟨_, rfl⟩
          have hz₂_C : z₂ ∈ Set.range f := by rcases hz₂_mem with rfl | rfl <;> exact ⟨_, rfl⟩
          have hz₁₂ : z₁ ≠ z₂ := by
            rcases hz₁_mem with rfl | rfl <;> rcases hz₂_mem with rfl | rfl
            · exact (twoK2_adj_inl f i₁).ne
            · exact twoK2_inl_ne_inr f i₁ (j₁ + 1)
            · exact (twoK2_inl_ne_inr f (i₁ + 1) j₁).symm
            · exact (twoK2_adj_inr f j₁).ne
          rcases twoK2_or_mem_of_ncard_eq_three f hz₁_C hz₂_C hz₁₂ hw3 with h1 | h2
          exacts [hz₁_not h1, hz₂_not h2]
        rcases hpair_or with ⟨hwx, hwy⟩ | ⟨hwx', hwy'⟩
        · obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
            (twoK2_inl_ne_inr f i₁ j₁) hwu.symm hux.symm huy hwy.symm hwx
            (twoK2_not_adj_inl_inr f i₁ j₁) hnuw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
        · obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
            (twoK2_inl_ne_inr f (i₁ + 1) (j₁ + 1)) hwv.symm hvx'.symm hvy' hwy'.symm hwx'
            (twoK2_not_adj_inl_inr f (i₁ + 1) (j₁ + 1)) hnvw
          exact Or.inr ⟨e, he, Or.inr hc4⟩
      · have hwx : G.Adj w x := twoK2_adj_of_ncard_eq_four f hw4 ⟨.inl i₁, rfl⟩
        have hwy : G.Adj w y := twoK2_adj_of_ncard_eq_four f hw4 ⟨.inr j₁, rfl⟩
        obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
          (twoK2_inl_ne_inr f i₁ j₁) hwu.symm hux.symm huy hwy.symm hwx
          (twoK2_not_adj_inl_inr f i₁ j₁) hnuw
        exact Or.inr ⟨e, he, Or.inr hc4⟩
    · obtain ⟨e, he, h2⟩ := claim2_2k2 f hconn hdom
      exact Or.inr ⟨e, he, Or.inl h2⟩
  · push Not at hexw
    let emb : cycleGraph 6 ↪g G :=
      cycleSixEmbeddingOfEdges
        (v₀ := x) (v₁ := x') (v₂ := v) (v₃ := y') (v₄ := y) (v₅ := u)
        (twoK2_adj_inl f i₁) hvx'.symm hvy' (twoK2_adj_inr f j₁).symm huy.symm hux
        (fun h ↦ hnvx h.symm) (twoK2_not_adj_inl_inr f i₁ (j₁ + 1))
        (twoK2_not_adj_inl_inr f i₁ j₁) (twoK2_not_adj_inl_inr f (i₁ + 1) (j₁ + 1))
        (twoK2_not_adj_inl_inr f (i₁ + 1) j₁) (fun h ↦ hnux' h.symm)
        hnvy (fun h ↦ hnuv h.symm) (fun h ↦ hnuy' h.symm)
    refine Or.inl (iso_symm_of_embedding_surj emb fun z ↦ ?_)
    by_cases hz : z ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hz
      rcases k with a | b
      · rcases fin2_eq_or_eq_add_one i₁ a with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rcases fin2_eq_or_eq_add_one j₁ b with rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨3, rfl⟩
    · by_cases hzu : z = u
      · exact ⟨5, hzu.symm⟩
      · exact ⟨2, (hexw z hz hzu).symm⟩

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if `(Set.range f)ᶜ` is an
independent set, no outside vertex has `1` neighbor in `Set.range f` or is adjacent to the two
endpoints of one edge of `twoK2Graph`, and two distinct vertices `u, v ∉ Set.range f` each have `2`
neighbors in `Set.range f`, then either `G` is isomorphic to `cycleGraph 6` or some single-edge
contraction of `G` contains an induced `twoK2Graph` or `cycleGraph 4`. -/
theorem claim8_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) (hindep : G.IsIndepSet (Set.range f)ᶜ)
    (hno3 : ∀ w, w ∉ Set.range f →
      (G.neighborSet w ∩ Set.range f).ncard ≠ 1 ∧
      G.neighborSet w ∩ Set.range f ≠ {f (.inl 0), f (.inl 1)} ∧
      G.neighborSet w ∩ Set.range f ≠ {f (.inr 0), f (.inr 1)})
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hne : u ≠ v)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 2)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 2) :
    Nonempty (G ≃g cycleGraph 6) ∨
      ∃ e ∈ G.edgeSet,
        Nonempty (twoK2Graph ↪g G.contractEdge e) ∨
          Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  have hnuv : ¬ G.Adj u v := hindep hu hv hne
  obtain ⟨i₁, j₁, huN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hu_card
    (hno3 u hu).2.1 (hno3 u hu).2.2
  obtain ⟨i₂, j₂, hvN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hv_card
    (hno3 v hv).2.1 (hno3 v hv).2.2
  let x := f (.inl i₁); let x' := f (.inl (i₁ + 1))
  let y := f (.inr j₁); let y' := f (.inr (j₁ + 1))
  have hux : G.Adj u x := (huN ▸ Set.mem_insert x {y}).1
  have huy : G.Adj u y := (huN ▸ Set.mem_insert_of_mem x rfl).1
  have hnux' := twoK2_not_adj_add_one_inl f huN
  have hnuy' := twoK2_not_adj_add_one_inr f huN
  have h2K2 : Nonempty (twoK2Graph ↪g G) := ⟨f⟩
  rcases fin2_eq_or_eq_add_one i₁ i₂ with hi | hi <;>
    rcases fin2_eq_or_eq_add_one j₁ j₂ with hj | hj <;> rw [hi, hj] at hvN
  · have hvx : G.Adj v x := (hvN ▸ Set.mem_insert x {y}).1
    have hvy : G.Adj v y := (hvN ▸ Set.mem_insert_of_mem x rfl).1
    obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_pair hconn h2K2
      (twoK2_inl_ne_inr f i₁ j₁) hne hux.symm huy hvy.symm hvx
      (twoK2_not_adj_inl_inr f i₁ j₁) hnuv
    exact Or.inr ⟨e, he, Or.inr hc4⟩
  · have hvx : G.Adj v x := (hvN ▸ Set.mem_insert x {y'}).1
    have hvy' : G.Adj v y' := (hvN ▸ Set.mem_insert_of_mem x rfl).1
    have hnvy : ¬ G.Adj v y := by simpa [add_assoc] using twoK2_not_adj_add_one_inr f hvN
    obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_five hux.symm huy (twoK2_adj_inr f j₁) hvy'.symm
      hvx (twoK2_not_adj_inl_inr f i₁ j₁) (twoK2_not_adj_inl_inr f i₁ (j₁ + 1))
      hnuy' hnuv (fun h ↦ hnvy h.symm)
    exact Or.inr ⟨e, he, Or.inr hc4⟩
  · have hvx' : G.Adj v x' := (hvN ▸ Set.mem_insert x' {y}).1
    have hvy : G.Adj v y := (hvN ▸ Set.mem_insert_of_mem x' rfl).1
    have hnvx : ¬ G.Adj v x := by simpa [add_assoc] using twoK2_not_adj_add_one_inl f hvN
    obtain ⟨e, he, hc4⟩ := exists_c4_contract_of_five huy.symm hux (twoK2_adj_inl f i₁) hvx'.symm
      hvy (twoK2_not_adj_inr_inl f j₁ i₁) (twoK2_not_adj_inr_inl f j₁ (i₁ + 1))
      hnux' hnuv (fun h ↦ hnvx h.symm)
    exact Or.inr ⟨e, he, Or.inr hc4⟩
  · exact claim8_disjoint_case f hconn hindep hno3 hu hv hne huN hvN

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if two distinct nonadjacent vertices
`u, v ∉ Set.range f` each have `3` neighbors in `Set.range f`, then some single-edge contraction of
`G` contains an induced `cycleGraph 4`. -/
theorem claim9_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) {u v : V} (_hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 3)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 3) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨a, b, c, d, ha_not, huN, hC_eq, hab, hcd, hac, had, hbc, hbd⟩ :=
    twoK2_decomp_of_ncard_eq_three f Set.inter_subset_right hu_card
  have ha_C : a ∈ Set.range f := by rw [hC_eq]; exact Set.mem_insert a {b, c, d}
  have hb_C : b ∈ Set.range f := by
    rw [hC_eq]; exact Set.mem_insert_of_mem a (Set.mem_insert b {c, d})
  have hc_C : c ∈ Set.range f := by
    rw [hC_eq]; exact Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_insert c {d}))
  have hd_C : d ∈ Set.range f := by
    rw [hC_eq]
    exact Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_insert_of_mem c rfl))
  have hub : G.Adj u b := (huN ▸ Set.mem_insert b {c, d}).1
  have huc : G.Adj u c := (huN ▸ Set.mem_insert_of_mem b (Set.mem_insert c {d})).1
  have hud : G.Adj u d := (huN ▸ Set.mem_insert_of_mem b (Set.mem_insert_of_mem c rfl)).1
  have hnua : ¬ G.Adj u a := fun h ↦ ha_not ⟨h, ha_C⟩
  have ⟨hbc_ne, hbd_ne⟩ := ne_of_adj_of_not_adj_both hcd hbc hbd
  have h2K2 : Nonempty (twoK2Graph ↪g G) := ⟨f⟩
  classical
  by_cases hbv : G.Adj v b
  · rcases twoK2_or_mem_of_ncard_eq_three f hc_C hd_C hcd.ne hv_card with hcv | hdv
    · exact exists_c4_contract_of_pair hconn h2K2 hbc_ne hne hub.symm huc hcv.symm hbv hbc hnadj
    · exact exists_c4_contract_of_pair hconn h2K2 hbd_ne hne hub.symm hud hdv.symm hbv hbd hnadj
  · obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp
      (twoK2_sdiff_ncard_eq_one f Set.inter_subset_right hv_card)
    have hwb : w = b :=
      (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hb_C, fun h ↦ hbv h.1⟩)).symm
    have hmem_v_of : ∀ {z : V}, z ∈ Set.range f → z ≠ b → G.Adj v z := fun hz hzb ↦ by
      by_contra hnot
      exact hzb (hwb ▸ Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hz, fun h ↦ hnot h.1⟩))
    exact exists_c4_contract_of_five (hmem_v_of hc_C hbc_ne.symm).symm (hmem_v_of ha_C hab.ne)
      hab hub.symm huc (fun h ↦ hac h.symm) (fun h ↦ hbc h.symm) hbv
      (fun h ↦ hnadj h.symm) (fun h ↦ hnua h.symm)

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if two distinct nonadjacent vertices
`u, v ∉ Set.range f` each have `4` neighbors in `Set.range f`, then some single-edge contraction of
`G` contains an induced `cycleGraph 4`. -/
theorem claim10_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) {u v : V} (_hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 4)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 4) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) :=
  exists_c4_contract_of_pair hconn ⟨f⟩ (twoK2_inl_ne_inr f 0 0) hne
    (twoK2_adj_of_ncard_eq_four f hu_card ⟨.inl 0, rfl⟩).symm
    (twoK2_adj_of_ncard_eq_four f hu_card ⟨.inr 0, rfl⟩)
    (twoK2_adj_of_ncard_eq_four f hv_card ⟨.inr 0, rfl⟩).symm
    (twoK2_adj_of_ncard_eq_four f hv_card ⟨.inl 0, rfl⟩)
    (twoK2_not_adj_inl_inr f 0 0) hnadj

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if two nonadjacent vertices
`u, v ∉ Set.range f` satisfy `(G.neighborSet u ∩ Set.range f).ncard = 2`,
`(G.neighborSet v ∩ Set.range f).ncard = 3`, and `u` is not adjacent to two adjacent vertices in
`Set.range f`, then some single-edge contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim11_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) {u v : V} (_hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hnadj : ¬ G.Adj u v)
    (hu_ne_inl : G.neighborSet u ∩ Set.range f ≠ {f (.inl 0), f (.inl 1)})
    (hu_ne_inr : G.neighborSet u ∩ Set.range f ≠ {f (.inr 0), f (.inr 1)})
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 2)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 3) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  have hne : u ≠ v := fun h ↦ by rw [h, hv_card] at hu_card; omega
  obtain ⟨i, j, huN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hu_card
    hu_ne_inl hu_ne_inr
  let x := f (.inl i); let x' := f (.inl (i + 1))
  let y := f (.inr j); let y' := f (.inr (j + 1))
  have hux : G.Adj u x := (huN ▸ Set.mem_insert x {y}).1
  have huy : G.Adj u y := (huN ▸ Set.mem_insert_of_mem x rfl).1
  have hnux' := twoK2_not_adj_add_one_inl f huN
  have hnuy' := twoK2_not_adj_add_one_inr f huN
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp
    (twoK2_sdiff_ncard_eq_one f Set.inter_subset_right hv_card)
  have hmem_v_of : ∀ {z : V}, z ∈ Set.range f → z ≠ w → G.Adj v z := fun hz hzw ↦ by
    by_contra hnot
    exact hzw (Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hz, fun h ↦ hnot h.1⟩))
  classical
  by_cases hxw : x = w
  · have hnvx : ¬ G.Adj v x := fun h ↦
      (hw_eq ▸ Set.mem_singleton w : w ∈ Set.range f \ (G.neighborSet v ∩ Set.range f)).2
        (hxw ▸ ⟨h, ⟨.inl i, rfl⟩⟩)
    have hvx' : G.Adj v x' := hmem_v_of ⟨.inl (i + 1), rfl⟩ (hxw ▸ (twoK2_adj_inl f i).ne')
    have hvy : G.Adj v y := hmem_v_of ⟨.inr j, rfl⟩ (hxw ▸ (twoK2_inl_ne_inr f i j).symm)
    exact exists_c4_contract_of_five huy.symm hux (twoK2_adj_inl f i) hvx'.symm hvy
      (twoK2_not_adj_inr_inl f j i) (twoK2_not_adj_inr_inl f j (i + 1))
      hnux' hnadj (fun h ↦ hnvx h.symm)
  · have hvx : G.Adj v x := hmem_v_of ⟨.inl i, rfl⟩ hxw
    by_cases hyw : y = w
    · have hnvy : ¬ G.Adj v y := fun h ↦
        (hw_eq ▸ Set.mem_singleton w : w ∈ Set.range f \ (G.neighborSet v ∩ Set.range f)).2
          (hyw ▸ ⟨h, ⟨.inr j, rfl⟩⟩)
      have hvy' : G.Adj v y' := hmem_v_of ⟨.inr (j + 1), rfl⟩ (hyw ▸ (twoK2_adj_inr f j).ne')
      exact exists_c4_contract_of_five hux.symm huy (twoK2_adj_inr f j) hvy'.symm hvx
        (twoK2_not_adj_inl_inr f i j) (twoK2_not_adj_inl_inr f i (j + 1))
        hnuy' hnadj (fun h ↦ hnvy h.symm)
    · have hvy : G.Adj v y := hmem_v_of ⟨.inr j, rfl⟩ hyw
      exact exists_c4_contract_of_pair hconn ⟨f⟩ (twoK2_inl_ne_inr f i j) hne
        hux.symm huy hvy.symm hvx (twoK2_not_adj_inl_inr f i j) hnadj

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if two nonadjacent vertices
`u, v ∉ Set.range f` satisfy `(G.neighborSet u ∩ Set.range f).ncard = 2`,
`(G.neighborSet v ∩ Set.range f).ncard = 4`, and `u` is not adjacent to two adjacent vertices in
`Set.range f`, then some single-edge contraction of `G` contains an induced `cycleGraph 4`. -/
theorem claim12_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) {u v : V} (_hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hnadj : ¬ G.Adj u v)
    (hu_ne_inl : G.neighborSet u ∩ Set.range f ≠ {f (.inl 0), f (.inl 1)})
    (hu_ne_inr : G.neighborSet u ∩ Set.range f ≠ {f (.inr 0), f (.inr 1)})
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 2)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 4) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  have hne : u ≠ v := fun h ↦ by rw [h, hv_card] at hu_card; omega
  obtain ⟨i, j, huN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hu_card
    hu_ne_inl hu_ne_inr
  have hux : G.Adj u (f (.inl i)) := (huN ▸ Set.mem_insert _ _).1
  have huy : G.Adj u (f (.inr j)) := (huN ▸ Set.mem_insert_of_mem _ rfl).1
  exact exists_c4_contract_of_pair hconn ⟨f⟩ (twoK2_inl_ne_inr f i j) hne
    hux.symm huy (twoK2_adj_of_ncard_eq_four f hv_card ⟨.inr j, rfl⟩).symm
    (twoK2_adj_of_ncard_eq_four f hv_card ⟨.inl i, rfl⟩)
    (twoK2_not_adj_inl_inr f i j) hnadj

/-- For `f : twoK2Graph ↪g G` on a finite connected graph `G`, if two nonadjacent vertices
`u, v ∉ Set.range f` satisfy `(G.neighborSet u ∩ Set.range f).ncard = 3` and
`(G.neighborSet v ∩ Set.range f).ncard = 4`, then some single-edge contraction of `G` contains an
induced `cycleGraph 4`. -/
theorem claim13_2k2 {V : Type*} [Finite V] {G : SimpleGraph V} (f : twoK2Graph ↪g G)
    (hconn : G.Connected) {u v : V} (_hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hnadj : ¬ G.Adj u v)
    (hu_card : (G.neighborSet u ∩ Set.range f).ncard = 3)
    (hv_card : (G.neighborSet v ∩ Set.range f).ncard = 4) :
    ∃ e ∈ G.edgeSet, Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  have hne : u ≠ v := fun h ↦ by rw [h, hv_card] at hu_card; omega
  obtain ⟨a, b, c, d, _, huN, hC_eq, _, hcd, _, _, hbc, hbd⟩ :=
    twoK2_decomp_of_ncard_eq_three f Set.inter_subset_right hu_card
  have hb_C : b ∈ Set.range f := by
    rw [hC_eq]; exact Set.mem_insert_of_mem a (Set.mem_insert b {c, d})
  have hc_C : c ∈ Set.range f := by
    rw [hC_eq]; exact Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_insert c {d}))
  have hub : G.Adj u b := (huN ▸ Set.mem_insert b {c, d}).1
  have huc : G.Adj u c := (huN ▸ Set.mem_insert_of_mem b (Set.mem_insert c {d})).1
  have ⟨hbc_ne, _⟩ := ne_of_adj_of_not_adj_both hcd hbc hbd
  exact exists_c4_contract_of_pair hconn ⟨f⟩ hbc_ne hne hub.symm huc
    (twoK2_adj_of_ncard_eq_four f hv_card hc_C).symm
    (twoK2_adj_of_ncard_eq_four f hv_card hb_C) hbc hnadj

/-- Let `G` be a finite connected simple graph containing an induced `twoK2Graph`. Then `G` is
isomorphic to `twoK2Graph`, `pathGraph 5` ($P_5$), `hammerGraph`, `butterflyGraph`, or
`cycleGraph 6` ($C_6$), or there exists an edge `e ∈ G.edgeSet` such that `G.contractEdge e`
contains an induced `twoK2Graph` or `cycleGraph 4`. -/
theorem twoK2_contraction_characterisation {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2K2 : Nonempty (twoK2Graph ↪g G)) :
    Nonempty (G ≃g twoK2Graph) ∨ Nonempty (G ≃g pathGraph 5) ∨
      Nonempty (G ≃g hammerGraph) ∨ Nonempty (G ≃g butterflyGraph) ∨
      Nonempty (G ≃g cycleGraph 6) ∨
      ∃ e ∈ G.edgeSet,
        Nonempty (twoK2Graph ↪g G.contractEdge e) ∨
          Nonempty (cycleGraph 4 ↪g G.contractEdge e) := by
  obtain ⟨f⟩ := h2K2
  by_cases hindep : G.IsIndepSet (Set.range f)ᶜ
  · by_cases hdom : G.IsDominatingSet (Set.range f)
    · by_cases hex3 : ∃ v, v ∉ Set.range f ∧
          ((G.neighborSet v ∩ Set.range f).ncard = 1 ∨
            G.neighborSet v ∩ Set.range f = {f (.inl 0), f (.inl 1)} ∨
            G.neighborSet v ∩ Set.range f = {f (.inr 0), f (.inr 1)})
      · obtain ⟨v, hv, hv3⟩ := hex3
        obtain ⟨e, he, hcon⟩ := claim3_2k2 f hv hv3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inl hcon⟩))))
      · push Not at hex3
        have hdeg : ∀ v, v ∉ Set.range f →
            (G.neighborSet v ∩ Set.range f).ncard = 2 ∨
            (G.neighborSet v ∩ Set.range f).ncard = 3 ∨
            (G.neighborSet v ∩ Set.range f).ncard = 4 := by
          intro v hv
          obtain ⟨c, hc, hvc⟩ := (G.isDominatingSet_iff (Set.range f)).mp hdom v hv
          have hpos : 0 < (G.neighborSet v ∩ Set.range f).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hvc, hc⟩
          have hle : (G.neighborSet v ∩ Set.range f).ncard ≤ 4 :=
            ncard_range_twoK2 f ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.finite_range f)
          have hne1 := (hex3 v hv).1
          omega
        by_cases hc0 : (Set.range f)ᶜ.ncard = 0
        · have huniv : Set.range f = Set.univ := by
            rw [← Set.compl_empty, ← (Set.ncard_eq_zero (Set.toFinite (Set.range f)ᶜ)).mp hc0,
              compl_compl]
          exact Or.inl (claim4_2k2 f huniv)
        · by_cases hc1 : (Set.range f)ᶜ.ncard = 1
          · obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hc1
            have hv : v ∉ Set.range f := by
              change v ∈ (Set.range f)ᶜ; rw [hv_eq]; exact Set.mem_singleton v
            rcases hdeg v hv with hv2 | hv3 | hv4
            · obtain ⟨i, j, hvN⟩ := twoK2_pair_of_ncard_eq_two f Set.inter_subset_right hv2
                (hex3 v hv).2.1 (hex3 v hv).2.2
              refine Or.inr (Or.inl (claim5_2k2 f hc1 hv
                ⟨f (.inl i), ?_, f (.inr j), ?_, hvN⟩))
              · fin_cases i <;> simp
              · fin_cases j <;> simp
            · exact Or.inr (Or.inr (Or.inl (claim6_2k2 f hc1 hv hv3)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (claim7_2k2 f hc1 hv hv4))))
          · have hge2 : 2 ≤ Nat.card ((Set.range f)ᶜ : Set V) := by
              rw [Nat.card_coe_set_eq]; omega
            let eCc := (Finite.equivFin ((Set.range f)ᶜ : Set V)).symm
            let u := eCc ⟨0, by omega⟩; let v := eCc ⟨1, by omega⟩
            have huv : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr
              (eCc.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)))
            have hnuv : ¬ G.Adj u.1 v.1 := hindep u.2 v.2 huv
            rcases hdeg u.1 u.2 with hu2 | hu3 | hu4 <;>
              rcases hdeg v.1 v.2 with hv2 | hv3 | hv4
            · rcases claim8_2k2 f hconn hindep hex3 u.2 v.2 huv hu2 hv2 with hC6 | ⟨e, he, hcon⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim11_2k2 f hconn u.2 v.2 hnuv
                (hex3 u.1 u.2).2.1 (hex3 u.1 u.2).2.2 hu2 hv3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim12_2k2 f hconn u.2 v.2 hnuv
                (hex3 u.1 u.2).2.1 (hex3 u.1 u.2).2.2 hu2 hv4
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim11_2k2 f hconn v.2 u.2 (fun h ↦ hnuv h.symm)
                (hex3 v.1 v.2).2.1 (hex3 v.1 v.2).2.2 hv2 hu3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim9_2k2 f hconn u.2 v.2 huv hnuv hu3 hv3
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim13_2k2 f hconn u.2 v.2 hnuv hu3 hv4
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim12_2k2 f hconn v.2 u.2 (fun h ↦ hnuv h.symm)
                (hex3 v.1 v.2).2.1 (hex3 v.1 v.2).2.2 hv2 hu4
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim13_2k2 f hconn v.2 u.2 (fun h ↦ hnuv h.symm) hv3 hu4
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
            · obtain ⟨e, he, hcon⟩ := claim10_2k2 f hconn u.2 v.2 huv hnuv hu4 hv4
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inr hcon⟩))))
    · obtain ⟨e, he, hcon⟩ := claim2_2k2 f hconn hdom
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inl hcon⟩))))
  · rw [IsIndepSet, Set.Pairwise] at hindep; push Not at hindep
    obtain ⟨u, hu, v, hv, _, hadj⟩ := hindep
    obtain ⟨e, he, hcon⟩ := claim1_2k2 f hu hv hadj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, Or.inl hcon⟩))))

end TwoK2Characterisation

/-! ### 3. Split-Graph Characterizations -/

section SplitCharacterisation

/-- **Földes–Hammer characterization**: on a finite vertex type `V`, a simple graph `G` is split if
and only if it contains no induced `twoK2Graph`, `cycleGraph 5`, or `cycleGraph 4`. -/
theorem foldesHammer_characterisation {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsSplit ↔
      IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) := by
  rw [isSplit_iff_isEmpty_twoK2_c4_c5]
  exact and_congr_right fun _ ↦ and_comm

/-- Contracting any edge `e ∈ G.edgeSet` of a split graph `G` yields a split graph. -/
theorem IsSplit.contractEdge {V : Type*} {G : SimpleGraph V} (hG : G.IsSplit)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (G.contractEdge e).IsSplit := by
  obtain ⟨K, I, hKI⟩ := (isSplit_iff).mp hG
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  let π := contractProj s(u, v)
  have hnot_both_I : ¬ (u ∈ I ∧ v ∈ I) := fun ⟨huI, hvI⟩ ↦
    hKI.isIndepSet huI hvI hadj.ne hadj
  have hcontract_pair : ∀ {a b : V}, a ∈ K → b ∈ I → (G.contractEdge s(a, b)).IsSplit := by
    intro a b haK hbI
    let πab := contractProj s(a, b)
    let K' : Set (Quotient (edgeSetoid s(a, b))) := πab '' K
    let I' : Set (Quotient (edgeSetoid s(a, b))) := πab '' (I \ {b})
    refine (isSplit_iff).mpr ⟨K', I', (isSplitPartition_iff).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hxK, rfl⟩ ⟨y, ⟨hyI, hyb⟩, hxy⟩
      rcases contractProj_eq_iff.mp hxy with rfl | hpair
      · exact Set.disjoint_left.mp hKI.disjoint hxK hyI
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨hyb_eq, rfl⟩
        · exact Set.disjoint_left.mp hKI.disjoint hxK hbI
        · exact hyb (Set.mem_singleton_iff.mpr hyb_eq)
    · ext c
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      by_cases hzK : z ∈ K
      · exact Or.inl ⟨z, hzK, rfl⟩
      · by_cases hzb : z = b
        · subst hzb
          exact Or.inl ⟨a, haK, contractProj_eq_iff.mpr (Or.inr rfl)⟩
        · exact Or.inr ⟨z, ⟨(hKI.mem_or_mem z).resolve_left hzK, hzb⟩, rfl⟩
    · rintro _ ⟨x, hxK, rfl⟩ _ ⟨y, hyK, rfl⟩ hne
      have hxy_ne : x ≠ y := fun h ↦ hne (congrArg πab h)
      exact contractEdge_adj_iff.mpr ⟨hne, x, y, hKI.isClique hxK hyK hxy_ne, rfl, rfl⟩
    · rintro _ ⟨x, ⟨hxI, hxne⟩, rfl⟩ _ ⟨y, ⟨hyI, hyne⟩, rfl⟩ hne hc_adj
      obtain ⟨_, x', y', hx'y', hx', hy'⟩ := contractEdge_adj_iff.mp hc_adj
      have hmem_I : ∀ {z w : V}, w ∈ I \ {b} → πab z = πab w → z ∈ I := fun hw hzw ↦ by
        rcases contractProj_eq_iff.mp hzw with rfl | hpair
        · exact hw.1
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, hwb⟩ | ⟨rfl, _⟩
          · exact False.elim (hw.2 (Set.mem_singleton_iff.mpr hwb))
          · exact hbI
      exact hKI.isIndepSet (hmem_I ⟨hxI, hxne⟩ hx') (hmem_I ⟨hyI, hyne⟩ hy') hx'y'.ne hx'y'
  rcases hKI.mem_or_mem u with huK | huI <;> rcases hKI.mem_or_mem v with hvK | hvI
  · refine (isSplit_iff).mpr ⟨π '' K, π '' I, (isSplitPartition_iff).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyI, hxy⟩
      rcases contractProj_eq_iff.mp hxy with rfl | hpair
      · exact Set.disjoint_left.mp hKI.disjoint hxK hyI
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Set.disjoint_left.mp hKI.disjoint huK hyI
        · exact Set.disjoint_left.mp hKI.disjoint hvK hyI
    · ext c
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      rcases hKI.mem_or_mem z with hzK | hzI
      · exact Or.inl ⟨z, hzK, rfl⟩
      · exact Or.inr ⟨z, hzI, rfl⟩
    · rintro _ ⟨x, hxK, rfl⟩ _ ⟨y, hyK, rfl⟩ hne
      have hxy_ne : x ≠ y := fun h ↦ hne (congrArg π h)
      exact contractEdge_adj_iff.mpr ⟨hne, x, y, hKI.isClique hxK hyK hxy_ne, rfl, rfl⟩
    · rintro _ ⟨x, hxI, rfl⟩ _ ⟨y, hyI, rfl⟩ hne hc_adj
      obtain ⟨_, x', y', hx'y', hx', hy'⟩ := contractEdge_adj_iff.mp hc_adj
      have hmem_I : ∀ {z w : V}, w ∈ I → π z = π w → z ∈ I := fun hw hzw ↦ by
        rcases contractProj_eq_iff.mp hzw with rfl | hpair
        · exact hw
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, hwv⟩ | ⟨rfl, hwu⟩
          · exact False.elim (Set.disjoint_left.mp hKI.disjoint hvK (hwv ▸ hw))
          · exact False.elim (Set.disjoint_left.mp hKI.disjoint huK (hwu ▸ hw))
      exact hKI.isIndepSet (hmem_I hxI hx') (hmem_I hyI hy') hx'y'.ne hx'y'
  · exact hcontract_pair huK hvI
  · rw [Sym2.eq_swap]; exact hcontract_pair hvK huI
  · exact absurd ⟨huI, hvI⟩ hnot_both_I

/-- A finite connected simple graph `G` satisfying `¬ IsFigureOneGraph G` is split if and only if
every single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is split. -/
theorem isSplit_iff_forall_contractEdge_isSplit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnotFig1 : ¬ IsFigureOneGraph G) :
    G.IsSplit ↔ ∀ e ∈ G.edgeSet, (G.contractEdge e).IsSplit := by
  refine ⟨fun hG e he ↦ IsSplit.contractEdge hG he, fun hsplit ↦ ?_⟩
  by_contra hnsplit
  rw [foldesHammer_characterisation] at hnsplit
  simp only [not_and, not_isEmpty_iff] at hnsplit
  by_cases h2K2 : Nonempty (twoK2Graph ↪g G)
  · rcases twoK2_contraction_characterisation hconn h2K2 with
      h | h | h | h | h | ⟨e, he, h2 | hc4⟩
    · exact hnotFig1 ((isFigureOneGraph_iff G).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact hnotFig1 ((isFigureOneGraph_iff G).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact hnotFig1 ((isFigureOneGraph_iff G).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact hnotFig1 ((isFigureOneGraph_iff G).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · obtain ⟨φ⟩ := h
      have hadj : G.Adj (φ.symm 0) (φ.symm 1) := φ.symm.map_adj_iff.mpr (by decide)
      have he : s(φ.symm 0, φ.symm 1) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
      obtain ⟨isoC5⟩ := contractEdge_cycleGraph_iso (n := 6) (by decide) ⟨φ⟩ he
      exact not_isSplit_cycleGraph_five ((Iso.isSplit_iff isoC5).mp (hsplit _ he))
    · obtain ⟨emb⟩ := h2
      exact (hsplit e he).isEmpty_twoK2Graph_embedding.false emb
    · obtain ⟨emb⟩ := hc4
      exact (hsplit e he).isEmpty_cycleGraph_four_embedding.false emb
  · have hnot_c5_c4 := hnsplit (not_nonempty_iff.mp h2K2)
    by_cases hC5 : Nonempty (cycleGraph 5 ↪g G)
    · obtain ⟨e, he, ⟨emb⟩⟩ := exists_contractEdge_embedding_cycleGraph_four_of_cycleGraph_five hC5
      exact (hsplit e he).isEmpty_cycleGraph_four_embedding.false emb
    · have hC4 : Nonempty (cycleGraph 4 ↪g G) := hnot_c5_c4 (not_nonempty_iff.mp hC5)
      rcases cycleFour_contraction_characterisation hconn hC4 with h | h | h | ⟨e, he, ⟨emb⟩⟩
      · exact hnotFig1 ((isFigureOneGraph_iff G).mpr (Or.inl h))
      · exact hnotFig1 ((isFigureOneGraph_iff G).mpr (Or.inr (Or.inl h)))
      · exact hnotFig1 ((isFigureOneGraph_iff G).mpr (Or.inr (Or.inr (Or.inl h))))
      · exact (hsplit e he).isEmpty_cycleGraph_four_embedding.false emb

end SplitCharacterisation

end Papers.arxiv_2107_10660
