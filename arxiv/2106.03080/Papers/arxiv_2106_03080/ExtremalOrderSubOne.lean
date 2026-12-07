module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Jannesari, "On minimal doubly
   resolving sets in graphs", arXiv:2106.03080 (arXiv:2106.03080v2),
   https://arxiv.org/abs/2106.03080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03080.ExtremalUniversal

/-!
# Characterization of Graphs of Order $n$ with Doubly Metric Dimension $n - 1$

This module formalizes the complete classification of finite connected simple graphs $G$ of order
$n \ge 3$ whose doubly metric dimension attains the extremal upper bound $\psi(G) = n - 1$, from
Mohsen Jannesari, *On doubly resolving sets in graphs* (`arXiv:2106.03080v2`), building on
`ExtremalUniversal` and the canonical `PaperLib` carriers `SimpleGraph.DoublyResolves`,
`SimpleGraph.IsDoublyResolvingSet`, and `SimpleGraph.doublyMetricDim`:

1. **Full extremal characterization (``)**: a finite connected graph $G$ on
   $n \ge 3$ vertices satisfies $\psi(G) = n - 1$ if and only if $G$ is isomorphic to $K_n$,
   $K_{1, n - 1}$, $K_{2, n - 2}$, or $K_2 \vee \overline{K_{n - 2}}$
   (`doublyMetricDim_eq_card_sub_one_iff`).
2. **Concrete non-vacuity and separation witnesses**: explicit evaluations on $K_5$, $K_{1, 4}$,
   $K_{2, 3}$, and $K_2 \vee \overline{K_3}$ witnessing all four extremal families on $n = 5$
   vertices, separation of $\Delta(K_{2, 3}) = 3 < 4$ and absence of a universal vertex in
   $K_{2, 3}$, and negative diameter-$2$ witnesses on $K_{3, 3}$ ($n = 6$, $\psi = 4 \neq 5$) and
   $C_5$ ($n = 5$, $\psi = 2 \neq 4$).

## Source correspondence

* `` (`main.tex`, lines 319--344):
  `doublyMetricDim_eq_card_sub_one_iff`.
* Concrete extremal and separation witnesses:
  `doublyMetricDim_completeGraph_fin_five`, `doublyMetricDim_completeBipartiteGraph_one_four`,
  `doublyMetricDim_completeBipartiteGraph_two_three`,
  `doublyMetricDim_join_completeGraph_two_compl_three`,
  `not_exists_isUniversal_completeBipartiteGraph_two_three`,
  `maxDegree_completeBipartiteGraph_two_three`,
  `doublyMetricDim_completeBipartiteGraph_three_three`,
  `doublyMetricDim_completeBipartiteGraph_three_three_ne_card_sub_one`,
  `doublyMetricDim_cycleGraph_five`, `doublyMetricDim_cycleGraph_five_ne_card_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Full Characterization of Graphs with Doubly Metric Dimension $n - 1$ -/

section ExtremalCharacterization

variable {V : Type*}

private lemma ne_of_mem_compl_pair {a b w : V} (hw : w ∈ (({a, b} : Set V)ᶜ)) :
    w ≠ a ∧ w ≠ b :=
  ⟨fun h ↦ hw (Or.inl h), fun h ↦ hw (Or.inr (Set.mem_singleton_iff.mpr h))⟩

private lemma adj_and_not_adj_of_common_neighbor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdist_le : ∀ u v : V, G.dist u v ≤ 2)
    (hψ : G.doublyMetricDim = Fintype.card V - 1)
    {x y a c : V} (hx3 : 3 ≤ G.degree x) (hyx : y ≠ x) (hynadj : ¬ G.Adj x y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxc : G.Adj x c) (hca : c ≠ a) :
    G.Adj y c ∧ ¬ G.Adj a c := by
  classical
  have hsub_ac : ({a, c} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa using ‹_›
  have hpos_b : 0 < (G.neighborFinset x \ {a, c}).card := by
    rw [Finset.card_sdiff_of_subset hsub_ac, G.card_neighborFinset_eq_degree x,
      Finset.card_pair hca.symm]
    omega
  obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hpos_b
  rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hb_mem
  rcases hb_mem with ⟨hxb, hba, hbc⟩
  have hba' : b ≠ a := hba
  have hbc' : b ≠ c := hbc
  have hax : a ≠ x := hxa.ne.symm
  have hbx : b ≠ x := hxb.ne.symm
  have hcx : c ≠ x := hxc.ne.symm
  have hay : y ≠ a := fun h ↦ hynadj (h ▸ hxa)
  have hcy : y ≠ c := fun h ↦ hynadj (h ▸ hxc)
  let W : Set V := ({a, x} : Set V)ᶜ
  have hbW : b ∈ W := by simp [W, hba', hbx]
  have hcW : c ∈ W := by simp [W, hca, hcx]
  have hyW : y ∈ W := by simp [W, hay, hyx]
  have hdxy : G.dist x y = 2 := by
    have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hyx.symm
    have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hynadj (dist_eq_one_iff_adj.mp h1)
    have hle2 := hdist_le x y
    omega
  have hax_res : ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ a x := by
    refine ⟨y, hyW, b, hbW, ?_⟩
    have hdab_pos : 0 < G.dist a b := hconn.pos_dist_of_ne hba'.symm
    rw [doublyResolves_iff_sub_ne_verts hconn, hdxy, dist_eq_one_iff_adj.mpr hya.symm,
      dist_eq_one_iff_adj.mpr hxb]
    omega
  have hx_res : ∀ w ∈ W, ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ x w := by
    intro w hwW
    have hwx : w ≠ x := (ne_of_mem_compl_pair hwW).2
    by_cases hwc : w = c
    · subst hwc
      have hdcb_pos : 0 < G.dist w b := hconn.pos_dist_of_ne hbc'.symm
      refine ⟨w, hwW, b, hbW, ?_⟩
      rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_self, dist_eq_one_iff_adj.mpr hxc,
        dist_eq_one_iff_adj.mpr hxb]
      omega
    · have hdwc_pos : 0 < G.dist w c := hconn.pos_dist_of_ne hwc
      have hdwx_pos : 0 < G.dist x w := hconn.pos_dist_of_ne hwx.symm
      refine ⟨w, hwW, c, hcW, ?_⟩
      rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_self, dist_eq_one_iff_adj.mpr hxc]
      omega
  have ha_fail : ∃ w ∈ W, ¬ ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ a w := by
    by_contra hall
    push Not at hall
    exact not_isDoublyResolvingSet_compl_pair hax hψ
      (isDoublyResolvingSet_compl_pair_of_cases hax_res hall hx_res)
  obtain ⟨w, hwW, hw_not⟩ := ha_fail
  have hwa : w ≠ a := (ne_of_mem_compl_pair hwW).1
  have hnot_wy : ¬ G.DoublyResolves w y a w := fun hd ↦ hw_not ⟨w, hwW, y, hyW, hd⟩
  rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self,
    dist_eq_one_iff_adj.mpr hya.symm] at hnot_wy
  have hdaw_pos : 0 < G.dist a w := hconn.pos_dist_of_ne hwa.symm
  have hdwy_zero : G.dist w y = 0 := by omega
  have hwy_eq : w = y := hconn.dist_eq_zero_iff.mp hdwy_zero
  subst hwy_eq
  have hnot_yc : ¬ G.DoublyResolves w c a w := fun hd ↦ hw_not ⟨w, hwW, c, hcW, hd⟩
  rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self,
    dist_eq_one_iff_adj.mpr hya.symm] at hnot_yc
  have hdyc_pos : 0 < G.dist w c := hconn.pos_dist_of_ne hcy
  have hdac_pos : 0 < G.dist a c := hconn.pos_dist_of_ne hca.symm
  have hdyc_le : G.dist w c ≤ 2 := hdist_le w c
  have hdac_le : G.dist a c ≤ 2 := hdist_le a c
  have hdyc1 : G.dist w c = 1 := by omega
  have hdac2 : G.dist a c = 2 := by omega
  exact ⟨dist_eq_one_iff_adj.mp hdyc1,
    fun hac ↦ by rw [dist_eq_one_iff_adj.mpr hac] at hdac2; omega⟩

private lemma neighborSet_eq_and_indep_of_not_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdist_le : ∀ u v : V, G.dist u v ≤ 2)
    (hψ : G.doublyMetricDim = Fintype.card V - 1)
    {x y : V} (hx_max : G.degree x = G.maxDegree) (hx3 : 3 ≤ G.degree x)
    (hyx : y ≠ x) (hynadj : ¬ G.Adj x y) :
    G.neighborSet y = G.neighborSet x ∧
      ∀ ⦃u v : V⦄, u ∈ G.neighborSet x → v ∈ G.neighborSet x → ¬ G.Adj u v := by
  have hdxy : G.dist x y = 2 := by
    have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hyx.symm
    have hne1 : G.dist x y ≠ 1 := fun h1 ↦ hynadj (dist_eq_one_iff_adj.mp h1)
    have hle2 := hdist_le x y
    omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  rw [hdxy] at hp
  obtain ⟨a₀, hxa₀, hya₀⟩ : ∃ a₀ : V, G.Adj x a₀ ∧ G.Adj y a₀ := by
    cases p with
    | nil => simp at hp
    | @cons _ a₀ _ h1 q =>
      cases q with
      | nil => simp at hp
      | @cons _ _ _ h2 r =>
        cases r with
        | nil => exact ⟨a₀, h1, h2.symm⟩
        | cons _ _ => simp at hp
  have hsub : G.neighborSet x ⊆ G.neighborSet y := by
    intro c hxc
    by_cases hca₀ : c = a₀
    · subst hca₀; exact hya₀
    · exact (adj_and_not_adj_of_common_neighbor hconn hdist_le hψ hx3 hyx hynadj hxa₀ hya₀ hxc
        hca₀).1
  have hnb_eq : G.neighborSet x = G.neighborSet y := by
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [G.ncard_neighborSet y, G.ncard_neighborSet x, hx_max]
    exact G.degree_le_maxDegree y
  refine ⟨hnb_eq.symm, ?_⟩
  intro u v hu hv
  by_cases huv : u = v
  · subst huv; exact G.loopless.irrefl u
  · have hyu : u ∈ G.neighborSet y := hnb_eq ▸ hu
    exact (adj_and_not_adj_of_common_neighbor hconn hdist_le hψ hx3 hyx hynadj hu hyu hv
      (Ne.symm huv)).2

private lemma iso_completeBipartiteGraph_two_of_three_le_maxDegree_le_sub_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hΔ_ge3 : 3 ≤ G.maxDegree) (hΔ_le : G.maxDegree ≤ Fintype.card V - 2)
    (hψ : G.doublyMetricDim = Fintype.card V - 1) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2))) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdist_le := dist_le_two_of_doublyMetricDim_eq_card_sub_one hconn hn hψ
  obtain ⟨x, hx_deg_eq⟩ := G.exists_maximal_degree_vertex
  have hx_max : G.degree x = G.maxDegree := hx_deg_eq.symm
  have hx3 : 3 ≤ G.degree x := hx_max ▸ hΔ_ge3
  have hpos_out : 0 < ((insert x (G.neighborFinset x))ᶜ).card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree x, hx_max]
    omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos_out
  rw [Finset.mem_compl, Finset.mem_insert, G.mem_neighborFinset, not_or] at hy₀
  obtain ⟨_, hN_indep⟩ := neighborSet_eq_and_indep_of_not_adj hconn hdist_le hψ hx_max hx3
    hy₀.1 hy₀.2
  let S : Set V := (G.neighborSet x)ᶜ
  have hSc_eq : (Sᶜ : Set V) = G.neighborSet x := compl_compl (G.neighborSet x)
  have hN_of_mem_S : ∀ z ∈ S, G.neighborSet z = G.neighborSet x := by
    intro z hzS
    by_cases hzx : z = x
    · subst hzx; rfl
    · exact (neighborSet_eq_and_indep_of_not_adj hconn hdist_le hψ hx_max hx3 hzx hzS).1
  have hSc_card : (Sᶜ : Set V).ncard = G.maxDegree := by
    rw [hSc_eq, G.ncard_neighborSet x, hx_max]
  have hsum_card : S.ncard + (Sᶜ : Set V).ncard = Fintype.card V := by
    have h := Set.ncard_add_ncard_compl S
    rwa [Nat.card_eq_fintype_card] at h
  have hS_ge2 : 2 ≤ S.ncard := by omega
  have hS_indep : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v :=
    fun u v hu hv huv ↦ hv ((hN_of_mem_S u hu) ▸ (huv : v ∈ G.neighborSet u))
  have hSc_indep : ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → ¬ G.Adj u v :=
    fun _ _ hu hv ↦ hN_indep (not_not.mp hu) (not_not.mp hv)
  have hcross : ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → G.Adj u v := by
    intro u v hu hv
    have hvN : v ∈ G.neighborSet u := (hN_of_mem_S u hu).symm ▸ not_not.mp hv
    exact hvN
  let e_rs : G ≃g completeBipartiteGraph (Fin S.ncard) (Fin (Sᶜ : Set V).ncard) :=
    isoCompleteBipartiteGraphFinOfBipartition S rfl rfl hS_indep hSc_indep hcross
  have hS_eq2 : S.ncard = 2 := by
    by_contra hne2
    have hS_ge3 : 3 ≤ S.ncard := by omega
    have hSc_ge3 : 3 ≤ (Sᶜ : Set V).ncard := by omega
    have hψ_rs : G.doublyMetricDim = S.ncard + (Sᶜ : Set V).ncard - 2 := by
      rcases le_total S.ncard (Sᶜ : Set V).ncard with hle | hle
      · rw [e_rs.doublyMetricDim_eq,
          doublyMetricDim_completeBipartiteGraph_fin (by omega) hle (by omega)]
        split_ifs <;> omega
      · rw [Iso.doublyMetricDim_eq
            (e_rs.trans (completeBipartiteGraphComm (Fin S.ncard) (Fin (Sᶜ : Set V).ncard))),
          doublyMetricDim_completeBipartiteGraph_fin (by omega) hle (by omega)]
        split_ifs <;> omega
    omega
  have hSc_eq_sub : (Sᶜ : Set V).ncard = Fintype.card V - 2 := by omega
  exact ⟨isoCompleteBipartiteGraphFinOfBipartition S hS_eq2 hSc_eq_sub hS_indep hSc_indep hcross⟩

/-- Complete characterization of finite connected graphs of order `n ≥ 3` with doubly metric
dimension `n - 1`: `G.doublyMetricDim = Fintype.card V - 1` holds if and only if `G` is
isomorphic to $K_n$, $K_{1, n - 1}$, $K_{2, n - 2}$, or $K_2 \vee \overline{K_{n - 2}}$. -/
theorem doublyMetricDim_eq_card_sub_one_iff [Fintype V]
    {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.doublyMetricDim = Fintype.card V - 1 ↔
      Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2))) ∨
        Nonempty (G ≃g (completeGraph (Fin 2)).join (completeGraph (Fin (Fintype.card V - 2)))ᶜ) :=
  by
  classical
  refine ⟨fun hψ ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hΔ_ge2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_connected hconn hn
    have hΔ_lt : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
    by_cases hΔ2 : G.maxDegree = 2
    · rcases nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two hconn hΔ2.le with hp | hc
      · obtain ⟨ep⟩ := hp
        have h2 : G.doublyMetricDim = 2 := by
          rw [ep.doublyMetricDim_eq, doublyMetricDim_pathGraph_eq_two (by omega)]
        have hn3 : Fintype.card V = 3 := by omega
        have hn3_sub : Fintype.card V - 1 = 2 := by omega
        have ep3 : G ≃g pathGraph 3 := hn3 ▸ ep
        exact Or.inr (Or.inl ⟨(ep3.trans pathGraphThreeIsoCompleteBipartite).trans
          (completeBipartiteGraphCongr (Equiv.refl _) (finCongr hn3_sub.symm))⟩)
      · obtain ⟨ec⟩ := hc
        have hcyc := ec.doublyMetricDim_eq.trans (doublyMetricDim_cycleGraph_eq hn)
        rw [hψ] at hcyc
        split_ifs at hcyc with hodd
        · have hn3 : Fintype.card V = 3 := by omega
          have ec3 : G ≃g cycleGraph 3 := hn3 ▸ ec
          exact Or.inl ⟨hn3 ▸ ec3.trans cycleGraphThreeIsoCompleteGraph⟩
        · have hn4 : Fintype.card V = 4 := by omega
          have hn4_sub : Fintype.card V - 2 = 2 := by omega
          have ec4 : G ≃g cycleGraph 4 := hn4 ▸ ec
          exact Or.inr (Or.inr (Or.inl ⟨(ec4.trans cycleGraphFourIsoCompleteBipartite).trans
            (completeBipartiteGraphCongr (Equiv.refl _) (finCongr hn4_sub.symm))⟩))
    · by_cases hΔ_top : G.maxDegree = Fintype.card V - 1
      · rcases iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one hn hΔ_top hψ with
          h1 | h2 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h4))
      · exact Or.inr (Or.inr (Or.inl
          (iso_completeBipartiteGraph_two_of_three_le_maxDegree_le_sub_two hconn hn
            (by omega) (by omega) hψ)))
  · rcases h with h1 | h2 | h3 | h4
    · obtain ⟨e⟩ := h1
      rw [e.doublyMetricDim_eq, doublyMetricDim_completeGraph_fin (by omega)]
      omega
    · obtain ⟨e⟩ := h2
      rw [e.doublyMetricDim_eq, doublyMetricDim_completeBipartiteGraph_one_fin hn]
    · obtain ⟨e⟩ := h3
      rw [e.doublyMetricDim_eq, doublyMetricDim_completeBipartiteGraph_two_fin hn]
    · obtain ⟨e⟩ := h4
      rw [e.doublyMetricDim_eq,
        doublyMetricDim_join_completeGraph_two_compl_fin (by omega)]
      omega

end ExtremalCharacterization

/-! ### 2. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive extremal witness on $K_5$: $\psi(K_5) = 4 = 5 - 1$. -/
theorem doublyMetricDim_completeGraph_fin_five :
    (completeGraph (Fin 5)).doublyMetricDim = 4 := by
  rw [doublyMetricDim_completeGraph_fin (by decide)]
  decide

/-- Positive extremal witness on the star $K_{1, 4}$: $\psi(K_{1, 4}) = 4 = 5 - 1$. -/
theorem doublyMetricDim_completeBipartiteGraph_one_four :
    (completeBipartiteGraph (Fin 1) (Fin 4)).doublyMetricDim = 4 :=
  doublyMetricDim_completeBipartiteGraph_one_fin (n := 5) (by decide)

/-- Positive extremal witness on $K_{2, 3}$: $\psi(K_{2, 3}) = 4 = 5 - 1$. -/
theorem doublyMetricDim_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).doublyMetricDim = 4 :=
  doublyMetricDim_completeBipartiteGraph_two_fin (n := 5) (by decide)

/-- Positive extremal witness on the split join $K_2 \vee \overline{K_3}$:
$\psi(K_2 \vee \overline{K_3}) = 4 = 5 - 1$. -/
theorem doublyMetricDim_join_completeGraph_two_compl_three :
    ((completeGraph (Fin 2)).join (completeGraph (Fin 3))ᶜ).doublyMetricDim = 4 :=
  doublyMetricDim_join_completeGraph_two_compl_fin (n := 3) (by decide)

/-- No vertex of `completeBipartiteGraph (Fin 2) (Fin 3)` is universal, separating the general
extremal characterization from the universal-vertex case. -/
theorem not_exists_isUniversal_completeBipartiteGraph_two_three :
    ¬ ∃ v, (completeBipartiteGraph (Fin 2) (Fin 3)).IsUniversal v := by
  rintro ⟨x | y, hv⟩
  · have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl x) (.inl (x + 1)) :=
      hv (by simp)
    simp at hadj
  · have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr y) (.inr (y + 1)) :=
      hv (by simp)
    simp at hadj

/-- Separation witness on $K_{2, 3}$: $\Delta(K_{2, 3}) = 3 < 4 = 5 - 1$. -/
theorem maxDegree_completeBipartiteGraph_two_three
    (inst : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj) :
    @SimpleGraph.maxDegree _ (completeBipartiteGraph (Fin 2) (Fin 3)) _ inst = 3 := by
  have hdeg_inl : ∀ x : Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 3)).degree (.inl x) = 3 := by
    intro x
    rw [← ncard_neighborSet]
    have hnb : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inl x) =
        Set.range Sum.inr := by
      ext (x' | y') <;> simp
    rw [hnb, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hdeg_inr : ∀ y : Fin 3,
      (completeBipartiteGraph (Fin 2) (Fin 3)).degree (.inr y) = 2 := by
    intro y
    rw [← ncard_neighborSet]
    have hnb : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inr y) =
        Set.range Sum.inl := by
      ext (x' | y') <;> simp
    rw [hnb, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
    rcases v with x | y
    · exact (hdeg_inl x).le
    · exact (hdeg_inr y).trans_le (by omega)
  · exact (hdeg_inl 0).symm.trans_le
      ((completeBipartiteGraph (Fin 2) (Fin 3)).degree_le_maxDegree (.inl 0))

/-- Negative extremal witness on $K_{3, 3}$ ($n = 6$, diameter $2$): $\psi(K_{3, 3}) = 4$. -/
theorem doublyMetricDim_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).doublyMetricDim = 4 := by
  rw [doublyMetricDim_completeBipartiteGraph_fin (by decide) (le_refl 3) (by decide)]
  decide

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` does not attain `Fintype.card - 1`, witnessing that
diameter `2` alone is insufficient for extremality. -/
theorem doublyMetricDim_completeBipartiteGraph_three_three_ne_card_sub_one :
    (completeBipartiteGraph (Fin 3) (Fin 3)).doublyMetricDim ≠
      Fintype.card (Fin 3 ⊕ Fin 3) - 1 := by
  rw [doublyMetricDim_completeBipartiteGraph_three_three]
  decide

/-- Negative extremal witness on the $5$-cycle $C_5$ ($n = 5$, diameter $2$): $\psi(C_5) = 2$. -/
theorem doublyMetricDim_cycleGraph_five :
    (cycleGraph 5).doublyMetricDim = 2 :=
  doublyMetricDim_cycleGraph_of_odd (by decide) (by decide)

/-- `cycleGraph 5` has doubly metric dimension `2 ≠ 5 - 1`. -/
theorem doublyMetricDim_cycleGraph_five_ne_card_sub_one :
    (cycleGraph 5).doublyMetricDim ≠ Fintype.card (Fin 5) - 1 := by
  rw [doublyMetricDim_cycleGraph_five]
  decide

end Witnesses

end Papers.arxiv_2106_03080
