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

public import Papers.arxiv_2106_03080.Families

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Extremal Graphs with Maximum Degree $n - 1$ and Doubly Metric Dimension $n - 1$

This module formalizes the diameter and degree bounds, degree-at-most-two graph classification,
and the universal-vertex extremal classification ($\Delta(G) = \psi(G) = n - 1$) from Mohsen
Jannesari, *On doubly resolving sets in graphs* (`arXiv:2106.03080v2`), using the canonical
`PaperLib` carriers `SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`, and
`SimpleGraph.doublyMetricDim`:

1. **Diameter, maximum-degree, and pair-complement helpers**:
   `diam_le_two_of_doublyMetricDim_eq_card_sub_one`,
   `dist_le_two_of_doublyMetricDim_eq_card_sub_one`, `two_le_maxDegree_of_connected`,
   `connected_of_maxDegree_eq_card_sub_one`, `not_isDoublyResolvingSet_compl_pair`, and
   `isDoublyResolvingSet_compl_pair_of_cases`.
2. **Graph isomorphism constructors and degree-at-most-two classification**:
   `isoCompleteBipartiteGraphFinOfBipartition`,
   `nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two`,
   `pathGraphThreeIsoCompleteBipartite` ($P_3 \simeq K_{1, 2}$),
   `cycleGraphThreeIsoCompleteGraph` ($C_3 \simeq K_3$), and
   `cycleGraphFourIsoCompleteBipartite` ($C_4 \simeq K_{2, 2}$).
3. **Universal-vertex extremal classification (``)**:
   a finite graph $G$ on $n \ge 3$ vertices satisfies $\Delta(G) = n - 1$ and $\psi(G) = n - 1$
   if and only if $G$ is isomorphic to $K_n$, $K_{1, n - 1}$, or
   $K_2 \vee \overline{K_{n - 2}}$ (`iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one`,
   `doublyMetricDim_and_maxDegree_eq_card_sub_one_iff`).

## Source correspondence

* `` (`main.tex`, lines 274--317):
  `connected_of_maxDegree_eq_card_sub_one`,
  `iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one`,
  `doublyMetricDim_and_maxDegree_eq_card_sub_one_iff`.
* `` preliminaries (lines 319--333):
  `diam_le_two_of_doublyMetricDim_eq_card_sub_one`,
  `dist_le_two_of_doublyMetricDim_eq_card_sub_one`,
  `two_le_maxDegree_of_connected`, `nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two`,
  `pathGraphThreeIsoCompleteBipartite`, `cycleGraphThreeIsoCompleteGraph`,
  `cycleGraphFourIsoCompleteBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Diameter, Maximum Degree, and Pair-Complement Helpers -/

section UniversalAndBounds

variable {V : Type*}

/-- Any finite connected graph `G` on at least `3` vertices whose doubly metric dimension attains
`Fintype.card V - 1` has diameter at most `2`. -/
theorem diam_le_two_of_doublyMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hψ : G.doublyMetricDim = Fintype.card V - 1) : G.diam ≤ 2 := by
  have hle := doublyMetricDim_le_card_sub_diam_add_one hconn
  omega

/-- In any finite connected graph `G` on at least `3` vertices with
`G.doublyMetricDim = Fintype.card V - 1`, all pairwise distances are at most `2`. -/
theorem dist_le_two_of_doublyMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hψ : G.doublyMetricDim = Fintype.card V - 1) (u v : V) : G.dist u v ≤ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  exact (dist_le_diam hediam).trans (diam_le_two_of_doublyMetricDim_eq_card_sub_one hconn hn hψ)

/-- Every finite connected graph on at least `3` vertices has maximum degree at least `2`. -/
theorem two_le_maxDegree_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) : 2 ≤ G.maxDegree := by
  obtain ⟨z, hz⟩ := hconn.exists_two_le_degree_of_three_le_card hn
  exact hz.trans (G.degree_le_maxDegree z)

private lemma connected_of_isUniversal {G : SimpleGraph V} {x : V} (hx : G.IsUniversal x) :
    G.Connected := by
  classical
  exact G.connected_iff_exists_forall_reachable.mpr
    ⟨x, fun v ↦ if hxv : x = v then hxv ▸ Reachable.refl x else (hx hxv).reachable⟩

/-- Any finite graph on at least `1` vertex with `G.maxDegree = Fintype.card V - 1` possesses a
universal vertex and is therefore connected. -/
theorem connected_of_maxDegree_eq_card_sub_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 1) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  have hx_univ : G.IsUniversal x := (G.degree_eq_card_sub_one x).mp (hx.symm.trans hΔ)
  exact connected_of_isUniversal hx_univ

private lemma dist_eq_two_of_isUniversal_of_not_adj {G : SimpleGraph V} {x u v : V}
    (hx : G.IsUniversal x) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : G.dist u v = 2 := by
  have hconn : G.Connected := connected_of_isUniversal hx
  have hux : x ≠ u := by rintro rfl; exact hnadj (hx huv)
  have hvx : x ≠ v := by rintro rfl; exact hnadj (hx huv.symm).symm
  apply le_antisymm
  · exact G.dist_le (Walk.cons (hx hux).symm (Walk.cons (hx hvx) .nil))
  · have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
    have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hnadj (dist_eq_one_iff_adj.mp h1)
    omega

private lemma doublyResolves_universal_of_ne {G : SimpleGraph V} {x w u : V}
    (hx : G.IsUniversal x) (hwx : w ≠ x) (hux : u ≠ x) (hwu : w ≠ u) :
    G.DoublyResolves u w x w := by
  have hconn : G.Connected := connected_of_isUniversal hx
  have hpos : 0 < G.dist w u := hconn.pos_dist_of_ne hwu
  have hdxu : G.dist x u = 1 := dist_eq_one_iff_adj.mpr (hx hux.symm)
  have hdxw : G.dist x w = 1 := dist_eq_one_iff_adj.mpr (hx hwx.symm)
  rw [doublyResolves_iff_sub_ne_verts hconn, hdxu, hdxw, G.dist_self]
  omega

private lemma ncard_compl_eq [Fintype V] (S : Set V) :
    (Sᶜ : Set V).ncard = Fintype.card V - S.ncard := by
  have h := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at h
  omega

private lemma ne_of_mem_compl_pair {a b w : V} (hw : w ∈ (({a, b} : Set V)ᶜ)) :
    w ≠ a ∧ w ≠ b :=
  ⟨fun h ↦ hw (Or.inl h), fun h ↦ hw (Or.inr (Set.mem_singleton_iff.mpr h))⟩

/-- In a finite graph `G` with `G.doublyMetricDim = Fintype.card V - 1`, deleting any pair of
distinct vertices `{a, b}` leaves a set that cannot doubly resolve `G`. -/
theorem not_isDoublyResolvingSet_compl_pair [Fintype V] {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hψ : G.doublyMetricDim = Fintype.card V - 1) :
    ¬ G.IsDoublyResolvingSet (({a, b} : Set V)ᶜ) := by
  classical
  intro hW
  have hle := doublyMetricDim_le_ncard hW
  have hcard : (({a, b} : Set V)ᶜ).ncard = Fintype.card V - 2 := by
    rw [ncard_compl_eq, Set.ncard_pair hab]
  have h2 : 2 ≤ Fintype.card V := by
    calc
      2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  omega

/-- To show that `({a, b} : Set V)ᶜ` is a doubly resolving set for `G`, it suffices to check that
pairs in `({a, b} : Set V)ᶜ` doubly resolve `{a, b}`, `{a, w}`, and `{b, w}` for all
`w ∈ ({a, b} : Set V)ᶜ`. -/
theorem isDoublyResolvingSet_compl_pair_of_cases {G : SimpleGraph V} {a b : V}
    (hab_res : ∃ z₁ ∈ (({a, b} : Set V)ᶜ), ∃ z₂ ∈ (({a, b} : Set V)ᶜ),
      G.DoublyResolves z₁ z₂ a b)
    (ha_res : ∀ w ∈ (({a, b} : Set V)ᶜ),
      ∃ z₁ ∈ (({a, b} : Set V)ᶜ), ∃ z₂ ∈ (({a, b} : Set V)ᶜ), G.DoublyResolves z₁ z₂ a w)
    (hb_res : ∀ w ∈ (({a, b} : Set V)ᶜ),
      ∃ z₁ ∈ (({a, b} : Set V)ᶜ), ∃ z₂ ∈ (({a, b} : Set V)ᶜ), G.DoublyResolves z₁ z₂ b w) :
    G.IsDoublyResolvingSet (({a, b} : Set V)ᶜ) := by
  rw [isDoublyResolvingSet_iff_notMem]
  intro u v huv hnotMem
  have mem_pair_of_not_compl : ∀ {z : V}, z ∉ (({a, b} : Set V)ᶜ) → z = a ∨ z = b := by
    intro z hz
    rcases not_not.mp hz with rfl | hzb
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.mp hzb)
  rcases hnotMem with hu | hv
  · rcases mem_pair_of_not_compl hu with rfl | rfl
    · by_cases hvb : v = b
      · subst hvb; exact hab_res
      · exact ha_res v (by simp [huv.symm, hvb])
    · by_cases hva : v = a
      · subst hva
        obtain ⟨z₁, hz₁, z₂, hz₂, hr⟩ := hab_res
        exact ⟨z₁, hz₁, z₂, hz₂, (G.doublyResolves_comm_right _ _ _ _).mp hr⟩
      · exact hb_res v (by simp [hva, huv.symm])
  · rcases mem_pair_of_not_compl hv with rfl | rfl
    · by_cases hub : u = b
      · subst hub
        obtain ⟨z₁, hz₁, z₂, hz₂, hr⟩ := hab_res
        exact ⟨z₁, hz₁, z₂, hz₂, (G.doublyResolves_comm_right _ _ _ _).mp hr⟩
      · obtain ⟨z₁, hz₁, z₂, hz₂, hr⟩ := ha_res u (by simp [huv, hub])
        exact ⟨z₁, hz₁, z₂, hz₂, (G.doublyResolves_comm_right _ _ _ _).mp hr⟩
    · by_cases hua : u = a
      · subst hua; exact hab_res
      · obtain ⟨z₁, hz₁, z₂, hz₂, hr⟩ := hb_res u (by simp [hua, huv])
        exact ⟨z₁, hz₁, z₂, hz₂, (G.doublyResolves_comm_right _ _ _ _).mp hr⟩

end UniversalAndBounds

/-! ### 2. Graph Isomorphism Constructors and Degree-at-Most-Two Classification -/

section IsoConstructors

variable {V : Type*}

private noncomputable def isoCompleteGraphFinOfForallAdj [Fintype V] {G : SimpleGraph V}
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → G.Adj u v) :
    G ≃g completeGraph (Fin (Fintype.card V)) where
  toEquiv := Fintype.equivFin V
  map_rel_iff' := by
    intro u v
    change (completeGraph (Fin (Fintype.card V))).Adj (Fintype.equivFin V u)
      (Fintype.equivFin V v) ↔ G.Adj u v
    rw [top_adj, (Fintype.equivFin V).injective.ne_iff]
    exact ⟨fun hne ↦ hadj hne, Adj.ne⟩

/-- Constructs an isomorphism `G ≃g completeBipartiteGraph (Fin r) (Fin s)` from an independent
vertex subset `S : Set V` of cardinality `r` whose complement `Sᶜ` is independent of cardinality
`s` and completely joined to `S`. -/
noncomputable def isoCompleteBipartiteGraphFinOfBipartition [Fintype V] {G : SimpleGraph V}
    (S : Set V) {r s : ℕ} (hr : S.ncard = r) (hs : (Sᶜ : Set V).ncard = s)
    (hS_indep : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v)
    (hSc_indep : ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → ¬ G.Adj u v)
    (hcross : ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → G.Adj u v) :
    G ≃g completeBipartiteGraph (Fin r) (Fin s) := by
  classical
  have hcardS : Fintype.card S = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hr]
  have hcardSc : Fintype.card (Sᶜ : Set V) = s := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs]
  let e₁ : G ≃g completeBipartiteGraph S (Sᶜ : Set V) :=
    { toEquiv := (Equiv.Set.sumCompl S).symm
      map_rel_iff' := by
        intro u v
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [Equiv.Set.sumCompl_symm_apply_of_mem hu,
            Equiv.Set.sumCompl_symm_apply_of_mem hv, hS_indep hu hv]
        · simp [Equiv.Set.sumCompl_symm_apply_of_mem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv, hcross hu hv]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_mem hv, (hcross hv hu).symm]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv, hSc_indep hu hv] }
  exact e₁.trans (completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hcardS)
    (Fintype.equivFinOfCardEq hcardSc))

private noncomputable def isoJoinCompleteGraphComplFinOfSplit [Fintype V] {G : SimpleGraph V}
    (S : Set V) {r s : ℕ} (hr : S.ncard = r) (hs : (Sᶜ : Set V).ncard = s)
    (hS_clique : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → G.Adj u v)
    (hSc_indep : ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → ¬ G.Adj u v)
    (hcross : ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → G.Adj u v) :
    G ≃g (completeGraph (Fin r)).join (completeGraph (Fin s))ᶜ := by
  classical
  have hcardS : Fintype.card S = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hr]
  have hcardSc : Fintype.card (Sᶜ : Set V) = s := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs]
  let eS : S ≃ Fin r := Fintype.equivFinOfCardEq hcardS
  let eSc : (Sᶜ : Set V) ≃ Fin s := Fintype.equivFinOfCardEq hcardSc
  let e₁ : G ≃g (completeGraph S).join (completeGraph (Sᶜ : Set V))ᶜ :=
    { toEquiv := (Equiv.Set.sumCompl S).symm
      map_rel_iff' := by
        intro u v
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [Equiv.Set.sumCompl_symm_apply_of_mem hu,
            Equiv.Set.sumCompl_symm_apply_of_mem hv, join_adj_inl, top_adj, ne_eq, Subtype.ext_iff]
          exact ⟨fun hne ↦ hS_clique hu hv hne, Adj.ne⟩
        · simp [Equiv.Set.sumCompl_symm_apply_of_mem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv, hcross hu hv]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_mem hv, (hcross hv hu).symm]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv, hSc_indep hu hv] }
  let isoL : completeGraph S ≃g completeGraph (Fin r) :=
    { toEquiv := eS, map_rel_iff' := by simp [eS.injective.ne_iff] }
  let isoR : (completeGraph (Sᶜ : Set V))ᶜ ≃g (completeGraph (Fin s))ᶜ :=
    { toEquiv := eSc, map_rel_iff' := by simp }
  exact e₁.trans (Iso.joinCongr isoL isoR)

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma nonempty_iso_cycleGraph_of_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hsupp : ∀ x : V, x ∈ c.support := by
    intro x
    by_contra hx
    obtain ⟨d, -, ha, hb⟩ := ((hconn.preconnected u x).some).exists_boundary_dart
      {y | y ∈ c.support} (Walk.start_mem_support c) hx
    set a := d.toProd.1
    set b := d.toProd.2
    have hab : G.Adj a b := d.adj
    have hcyc_nb : (c.toSubgraph.neighborSet a).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two ha
    have hbnot : b ∉ c.toSubgraph.neighborSet a := fun hba ↦
      hb (c.mem_verts_toSubgraph.mp (c.toSubgraph.neighborSet_subset_verts a hba))
    have hsub := c.toSubgraph.neighborSet_subset a
    have hle := Set.ncard_le_ncard (Set.insert_subset hab hsub) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hbnot ((G.neighborSet a).toFinite.subset hsub), hcyc_nb,
      G.ncard_neighborSet a] at hle
    have := hdeg a
    omega
  have hham : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hsupp⟩
  have hlen : c.length = Fintype.card V := hham.length_eq
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  let f : Fin c.length → V := fun i ↦ c.getVert i.1
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hc.getVert_injOn'
      (by rw [Set.mem_ofPred_eq]; have := i.isLt; omega)
      (by rw [Set.mem_ofPred_eq]; have := j.isLt; omega) hij)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hlen]⟩
  let e : Fin c.length ≃ V := Equiv.ofBijective f hf_bij
  have hadj_fwd : ∀ i j : Fin c.length, (cycleGraph c.length).Adj i j → G.Adj (e i) (e j) := by
    have key : ∀ {i j : Fin c.length}, (j - i).1 = 1 → G.Adj (e i) (e j) := by
      intro i j h
      change G.Adj (c.getVert i.1) (c.getVert j.1)
      rcases Nat.lt_or_ge j.1 i.1 with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        have hi : i.1 = c.length - 1 := by omega
        have hj : j.1 = 0 := by omega
        rw [hi, hj, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · have hsub : (j - i).1 = j.1 - i.1 := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hij)
        have hj_eq : j.1 = i.1 + 1 := by omega
        rw [hj_eq]
        exact c.adj_getVert_succ i.isLt
    intro i j hij
    exact (cycleGraph_adj'.mp hij).elim (fun h ↦ (key h).symm) key
  have hiso_len : cycleGraph c.length ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        refine ⟨fun hadjG ↦ ?_, hadj_fwd i j⟩
        have hsub : e '' (cycleGraph c.length).neighborSet i ⊆ G.neighborSet (e i) := by
          rintro _ ⟨k, hk, rfl⟩
          exact hadj_fwd i k hk
        have hncard_cyc : (e '' (cycleGraph c.length).neighborSet i).ncard = 2 := by
          rw [Set.ncard_image_of_injective _ e.injective, SimpleGraph.ncard_neighborSet]
          exact cycleGraph_degree_eq_two hlen3 i
        have hncard_G : (G.neighborSet (e i)).ncard ≤ 2 := by
          rw [G.ncard_neighborSet]
          exact hdeg (e i)
        have heq_nb : e '' (cycleGraph c.length).neighborSet i = G.neighborSet (e i) :=
          Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
        have hmem : e j ∈ e '' (cycleGraph c.length).neighborSet i :=
          heq_nb.symm ▸ (hadjG : e j ∈ G.neighborSet (e i))
        rcases hmem with ⟨k, hk, hkj⟩
        exact e.injective hkj ▸ hk }
  exact ⟨hlen ▸ hiso_len.symm⟩

/-- Every finite connected simple graph of maximum degree at most `2` is isomorphic either to the
path graph `pathGraph (Fintype.card V)` or to the cycle graph `cycleGraph (Fintype.card V)`. -/
theorem nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
      Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl (IsTree.nonempty_iso_pathGraph_of_degree_le_two ⟨hconn, hacyc⟩ hdeg)
  · obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
    exact Or.inr (nonempty_iso_cycleGraph_of_degree_le_two hconn hdeg hc)

/-- Explicit graph isomorphism $P_3 \simeq K_{1, 2}$ between `pathGraph 3` and
`completeBipartiteGraph (Fin 1) (Fin 2)`. -/
noncomputable def pathGraphThreeIsoCompleteBipartite :
    pathGraph 3 ≃g completeBipartiteGraph (Fin 1) (Fin 2) :=
  isoCompleteBipartiteGraphFinOfBipartition ({(1 : Fin 3)} : Set (Fin 3))
    (Set.ncard_singleton _)
    (by rw [ncard_compl_eq, Set.ncard_singleton, Fintype.card_fin])
    (by
      rintro u v rfl rfl
      exact (pathGraph 3).loopless.irrefl _)
    (by
      intro u v hu hv
      rw [Set.mem_singleton_iff] at hu hv
      rw [pathGraph_adj]
      omega)
    (by
      rintro u v rfl hv
      rw [Set.mem_singleton_iff] at hv
      rw [pathGraph_adj]
      have hv_lt : v.1 < 3 := v.isLt
      have hv_ne : v.1 ≠ 1 := fun h ↦ hv (Fin.ext h)
      change 1 + 1 = v.1 ∨ v.1 + 1 = 1
      omega)

/-- Explicit graph isomorphism $C_3 \simeq K_3$ between `cycleGraph 3` and
`completeGraph (Fin 3)`. -/
def cycleGraphThreeIsoCompleteGraph : cycleGraph 3 ≃g completeGraph (Fin 3) :=
  cycleGraph_three_eq_top ▸ Iso.refl

/-- Explicit graph isomorphism $C_4 \simeq K_{2, 2}$ between `cycleGraph 4` and
`completeBipartiteGraph (Fin 2) (Fin 2)`. -/
noncomputable def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
  isoCompleteBipartiteGraphFinOfBipartition ({(0 : Fin 4), (2 : Fin 4)} : Set (Fin 4))
    (Set.ncard_pair (by decide))
    (by rw [ncard_compl_eq, Set.ncard_pair (by decide), Fintype.card_fin])
    (by
      intro u v hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide)
    (by
      intro u v hu hv
      fin_cases u <;> fin_cases v <;>
        first
        | exact absurd (Or.inl rfl) hu
        | exact absurd (Or.inr rfl) hu
        | exact absurd (Or.inl rfl) hv
        | exact absurd (Or.inr rfl) hv
        | decide)
    (by
      rintro u v (rfl | rfl) hv
      · fin_cases v <;>
          first
          | exact absurd (Or.inl rfl) hv
          | exact absurd (Or.inr rfl) hv
          | decide
      · fin_cases v <;>
          first
          | exact absurd (Or.inl rfl) hv
          | exact absurd (Or.inr rfl) hv
          | decide)

end IsoConstructors

/-! ### 3. Graphs with Maximum Degree $n - 1$ and Doubly Metric Dimension $n - 1$ -/

section MaxDegreeCardSubOne

variable {V : Type*}

private lemma exists_max_indep_compl_singleton [Fintype V] {G : SimpleGraph V} {x : V}
    (hn : 3 ≤ Fintype.card V) :
    ∃ I : Set V,
      x ∉ I ∧
      (∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ G.Adj u v) ∧
      1 ≤ I.ncard ∧
      I.ncard ≤ Fintype.card V - 1 ∧
      (I.ncard = 1 → ∀ ⦃u v : V⦄, u ≠ v → u ≠ x → v ≠ x → G.Adj u v) ∧
      (∀ ⦃y : V⦄, y ≠ x → y ∉ I → ∃ a ∈ I, G.Adj y a) := by
  classical
  let 𝒜 : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ x ∉ S ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  have hpos : 0 < (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
  have hv₀x : v₀ ≠ x := Finset.ne_of_mem_erase hv₀
  have hv₀_mem : ({v₀} : Finset V) ∈ 𝒜 := by
    simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨hv₀x.symm, ?_⟩
    rintro u rfl v rfl
    exact G.loopless.irrefl _
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image 𝒜 Finset.card ⟨{v₀}, hv₀_mem⟩
  simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hI₀_mem
  rcases hI₀_mem with ⟨hxI₀, hI₀_indep⟩
  refine ⟨(I₀ : Set V), hxI₀, fun u v hu hv ↦ hI₀_indep u hu v hv, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    simpa using hI₀_max {v₀} hv₀_mem
  · rw [Set.ncard_coe_finset]
    have hsub : I₀ ⊆ Finset.univ.erase x := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun hzx ↦ hxI₀ (hzx ▸ hz), Finset.mem_univ z⟩
    calc
      I₀.card ≤ (Finset.univ.erase x).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  · intro hcard1 u v huv hux hvx
    rw [Set.ncard_coe_finset] at hcard1
    by_contra hnadj
    have hpair_mem : ({u, v} : Finset V) ∈ 𝒜 := by
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨by push Not; exact ⟨hux.symm, hvx.symm⟩, ?_⟩
      rintro a (rfl | rfl) b (rfl | rfl)
      · exact G.loopless.irrefl _
      · exact hnadj
      · exact fun hba ↦ hnadj hba.symm
      · exact G.loopless.irrefl _
    have hle := hI₀_max {u, v} hpair_mem
    rw [Finset.card_pair huv, hcard1] at hle
    omega
  · intro y hyx hyI
    by_contra hnot
    push Not at hnot
    have hins_mem : insert y I₀ ∈ 𝒜 := by
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨by push Not; exact ⟨hyx.symm, hxI₀⟩, ?_⟩
      rintro u (rfl | hu) v (rfl | hv)
      · exact G.loopless.irrefl _
      · exact hnot v hv
      · exact fun huv ↦ hnot u hu huv.symm
      · exact hI₀_indep u hu v hv
    have hle := hI₀_max (insert y I₀) hins_mem
    have hyI₀ : y ∉ I₀ := hyI
    rw [Finset.card_insert_of_notMem hyI₀] at hle
    omega

private lemma adj_all_of_notMem_max_indep [Fintype V] {G : SimpleGraph V} {x : V}
    (hx : G.IsUniversal x) (hψ : G.doublyMetricDim = Fintype.card V - 1)
    {I : Set V} (hxI : x ∉ I) (hI_indep : ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ G.Adj u v)
    (hmax : ∀ ⦃y : V⦄, y ≠ x → y ∉ I → ∃ a ∈ I, G.Adj y a)
    {y : V} (hyx : y ≠ x) (hyI : y ∉ I) :
    ∀ b ∈ I, G.Adj y b := by
  have hconn : G.Connected := connected_of_isUniversal hx
  obtain ⟨a, haI, hya⟩ := hmax hyx hyI
  intro b hbI
  by_contra hnadj_yb
  have hab : a ≠ b := fun h ↦ hnadj_yb (h ▸ hya)
  have hax : a ≠ x := fun h ↦ hxI (h ▸ haI)
  have hbx : b ≠ x := fun h ↦ hxI (h ▸ hbI)
  have hay : a ≠ y := fun h ↦ hyI (h ▸ haI)
  have hby : b ≠ y := fun h ↦ hyI (h ▸ hbI)
  let W : Set V := ({x, y} : Set V)ᶜ
  have haW : a ∈ W := by simp [W, hax, hay]
  have hbW : b ∈ W := by simp [W, hbx, hby]
  have hnotW : ¬ G.IsDoublyResolvingSet W := not_isDoublyResolvingSet_compl_pair hyx.symm hψ
  have hxy_res : ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ x y := by
    refine ⟨a, haW, b, hbW, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hconn, dist_eq_one_iff_adj.mpr hya,
      dist_eq_one_iff_adj.mpr (hx hax.symm),
      dist_eq_two_of_isUniversal_of_not_adj hx hby.symm hnadj_yb,
      dist_eq_one_iff_adj.mpr (hx hbx.symm)]
    omega
  have hx_res : ∀ v ∈ W, ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ x v := by
    intro v hvW
    have hvx : v ≠ x := (ne_of_mem_compl_pair hvW).1
    by_cases hva : v = a
    · subst hva
      exact ⟨b, hbW, v, hvW, doublyResolves_universal_of_ne hx hax hbx hab⟩
    · exact ⟨a, haW, v, hvW, doublyResolves_universal_of_ne hx hvx hax hva⟩
  have hy_fail : ∃ w ∈ W, ¬ ∃ z₁ ∈ W, ∃ z₂ ∈ W, G.DoublyResolves z₁ z₂ y w := by
    by_contra hall
    push Not at hall
    exact hnotW (isDoublyResolvingSet_compl_pair_of_cases hxy_res hx_res hall)
  obtain ⟨w, hwW, hw_not⟩ := hy_fail
  have hwy : w ≠ y := (ne_of_mem_compl_pair hwW).2
  have hnot_wa : ¬ G.DoublyResolves w a y w := fun hd ↦ hw_not ⟨w, hwW, a, haW, hd⟩
  rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self,
    dist_eq_one_iff_adj.mpr hya] at hnot_wa
  have hdyw_pos : 0 < G.dist y w := hconn.pos_dist_of_ne hwy.symm
  have hdwa_zero : G.dist w a = 0 := by omega
  have hwa_eq : w = a := hconn.dist_eq_zero_iff.mp hdwa_zero
  subst hwa_eq
  have hnot_ab : ¬ G.DoublyResolves w b y w := fun hd ↦ hw_not ⟨w, hwW, b, hbW, hd⟩
  rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self, dist_eq_one_iff_adj.mpr hya,
    dist_eq_two_of_isUniversal_of_not_adj hx hab (hI_indep haI hbI),
    dist_eq_two_of_isUniversal_of_not_adj hx hby.symm hnadj_yb] at hnot_ab
  omega

private lemma eq_of_notMem_max_indep [Fintype V] {G : SimpleGraph V} {x : V}
    (hx : G.IsUniversal x) (hψ : G.doublyMetricDim = Fintype.card V - 1)
    {I : Set V} (hxI : x ∉ I) (hI_indep : ∀ ⦃u v : V⦄, u ∈ I → v ∈ I → ¬ G.Adj u v)
    (hI2 : 2 ≤ I.ncard)
    (hadj_out : ∀ ⦃z : V⦄, z ≠ x → z ∉ I → ∀ b ∈ I, G.Adj z b)
    {y y' : V} (hyx : y ≠ x) (hyI : y ∉ I) (hy'x : y' ≠ x) (hy'I : y' ∉ I) :
    y = y' := by
  by_contra hyy'
  have hconn : G.Connected := connected_of_isUniversal hx
  obtain ⟨a, b, haI, hbI, hab⟩ :=
    (Set.one_lt_ncard_iff (Set.toFinite I)).mp (by omega : 1 < I.ncard)
  have hax : a ≠ x := fun h ↦ hxI (h ▸ haI)
  have hbx : b ≠ x := fun h ↦ hxI (h ▸ hbI)
  have hay : y ≠ a := fun h ↦ hyI (h ▸ haI)
  have hay' : y' ≠ a := fun h ↦ hy'I (h ▸ haI)
  have hby : b ≠ y := fun h ↦ hyI (h ▸ hbI)
  let W : Set V := ({a, x} : Set V)ᶜ
  have hbW : b ∈ W := by simp [W, hab.symm, hbx]
  have hyW : y ∈ W := by simp [W, hay, hyx]
  have hy'W : y' ∈ W := by simp [W, hay', hy'x]
  refine not_isDoublyResolvingSet_compl_pair hax hψ
    (isDoublyResolvingSet_compl_pair_of_cases ?_ ?_ ?_)
  · refine ⟨b, hbW, y, hyW, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hconn, dist_eq_one_iff_adj.mpr (hx hbx.symm),
      dist_eq_two_of_isUniversal_of_not_adj hx hab (hI_indep haI hbI),
      dist_eq_one_iff_adj.mpr (hx hyx.symm),
      dist_eq_one_iff_adj.mpr (hadj_out hyx hyI a haI).symm]
    omega
  · intro w hwW
    obtain ⟨hwa, hwx⟩ := ne_of_mem_compl_pair hwW
    by_cases hwI : w ∈ I
    · refine ⟨w, hwW, y, hyW, ?_⟩
      rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_self,
        dist_eq_two_of_isUniversal_of_not_adj hx hwa.symm (hI_indep haI hwI),
        dist_eq_one_iff_adj.mpr (hadj_out hyx hyI w hwI).symm,
        dist_eq_one_iff_adj.mpr (hadj_out hyx hyI a haI).symm]
      omega
    · have hwa_adj : G.Adj a w := (hadj_out hwx hwI a haI).symm
      by_cases hwy : w = y
      · subst hwy
        have hy'a_adj : G.Adj a y' := (hadj_out hy'x hy'I a haI).symm
        have hpos : 0 < G.dist w y' := hconn.pos_dist_of_ne hyy'
        refine ⟨w, hwW, y', hy'W, ?_⟩
        rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_self, dist_eq_one_iff_adj.mpr hwa_adj,
          dist_eq_one_iff_adj.mpr hy'a_adj]
        omega
      · have hya_adj : G.Adj a y := (hadj_out hyx hyI a haI).symm
        have hpos : 0 < G.dist w y := hconn.pos_dist_of_ne hwy
        refine ⟨w, hwW, y, hyW, ?_⟩
        rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_self, dist_eq_one_iff_adj.mpr hwa_adj,
          dist_eq_one_iff_adj.mpr hya_adj]
        omega
  · intro w hwW
    have hwx : w ≠ x := (ne_of_mem_compl_pair hwW).2
    by_cases hwb : w = b
    · subst hwb
      exact ⟨y, hyW, w, hwW, doublyResolves_universal_of_ne hx hbx hyx hby⟩
    · exact ⟨b, hbW, w, hwW, doublyResolves_universal_of_ne hx hwx hbx hwb⟩

/-- If a finite graph `G` on `n ≥ 3` vertices has maximum degree `n - 1` and doubly metric
dimension `n - 1`, then `G` is isomorphic to $K_n$, $K_{1, n - 1}$, or
$K_2 \vee \overline{K_{n - 2}}$. -/
theorem iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 1)
    (hψ : G.doublyMetricDim = Fintype.card V - 1) :
    Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) ∨
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) ∨
      Nonempty (G ≃g (completeGraph (Fin 2)).join (completeGraph (Fin (Fintype.card V - 2)))ᶜ) :=
  by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_deg⟩ := G.exists_maximal_degree_vertex
  have hx : G.IsUniversal x := (G.degree_eq_card_sub_one x).mp (hx_deg.symm.trans hΔ)
  obtain ⟨I, hxI, hI_indep, hI_ge1, hI_le, hI_one, hI_max⟩ := exists_max_indep_compl_singleton
    (G := G) (x := x) hn
  by_cases h1 : I.ncard = 1
  · refine Or.inl ⟨isoCompleteGraphFinOfForallAdj ?_⟩
    intro u v huv
    by_cases hux : u = x
    · subst hux; exact hx huv
    · by_cases hvx : v = x
      · subst hvx; exact (hx huv.symm).symm
      · exact hI_one h1 huv hux hvx
  · by_cases htop : I.ncard = Fintype.card V - 1
    · have hI_eq : I = ({x} : Set V)ᶜ := by
        apply Set.eq_of_subset_of_ncard_le
        · intro z hzI hzx
          rw [Set.mem_singleton_iff] at hzx
          exact hxI (hzx ▸ hzI)
        · have hcompl_card : (({x} : Set V)ᶜ).ncard = Fintype.card V - 1 := by
            rw [ncard_compl_eq, Set.ncard_singleton]
          omega
        · exact Set.toFinite _
      refine Or.inr (Or.inl ⟨isoCompleteBipartiteGraphFinOfBipartition ({x} : Set V)
        (Set.ncard_singleton x) ?_ ?_ ?_ ?_⟩)
      · rw [← hI_eq, htop]
      · rintro u v rfl rfl
        exact G.loopless.irrefl _
      · intro u v hu hv
        exact hI_indep (hI_eq.symm ▸ hu) (hI_eq.symm ▸ hv)
      · rintro u v rfl hv
        exact hx fun hxv ↦ hv (Set.mem_singleton_iff.mpr hxv.symm)
    · have hI2 : 2 ≤ I.ncard := by omega
      have hI_le2 : I.ncard ≤ Fintype.card V - 2 := by omega
      have hadj_out : ∀ ⦃z : V⦄, z ≠ x → z ∉ I → ∀ b ∈ I, G.Adj z b :=
        fun _ hzx hzI ↦ adj_all_of_notMem_max_indep hx hψ hxI hI_indep hI_max hzx hzI
      have hex_y : ∃ y : V, y ≠ x ∧ y ∉ I := by
        by_contra hnone
        push Not at hnone
        have hsub : (({x} : Set V)ᶜ) ⊆ I := fun z hz ↦ hnone z hz
        have hcompl_card : (({x} : Set V)ᶜ).ncard = Fintype.card V - 1 := by
          rw [ncard_compl_eq, Set.ncard_singleton]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      obtain ⟨y, hyx, hyI⟩ := hex_y
      have huniq : ∀ z : V, z ≠ x → z ∉ I → z = y :=
        fun z hzx hzI ↦ eq_of_notMem_max_indep hx hψ hxI hI_indep hI2 hadj_out hzx hzI hyx hyI
      have hSc_eq : (({x, y} : Set V)ᶜ) = I := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun ⟨hzx, hzy⟩ ↦ ?_, fun hzI ↦
          ⟨fun hzx ↦ hxI (hzx ▸ hzI), fun hzy ↦ hyI (hzy ▸ hzI)⟩⟩
        by_contra hzI
        exact hzy (huniq z hzx hzI)
      have hS_card : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hyx.symm
      have hSc_card : (({x, y} : Set V)ᶜ).ncard = Fintype.card V - 2 := by
        rw [ncard_compl_eq, hS_card]
      refine Or.inr (Or.inr ⟨isoJoinCompleteGraphComplFinOfSplit ({x, y} : Set V)
        hS_card hSc_card ?_ ?_ ?_⟩)
      · rintro u v (rfl | rfl) (rfl | rfl) huv
        · exact (huv rfl).elim
        · exact hx huv
        · exact (hx huv.symm).symm
        · exact (huv rfl).elim
      · intro u v hu hv
        exact hI_indep (hSc_eq ▸ hu) (hSc_eq ▸ hv)
      · rintro u v (rfl | rfl) hv
        · exact hx fun hxv ↦ hv (Or.inl hxv.symm)
        · exact hadj_out hyx hyI v (hSc_eq ▸ hv)

private lemma maxDegree_completeBipartiteGraph_one_fin {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).maxDegree = n - 1 := by
  have hcard : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have huniv : (completeBipartiteGraph (Fin 1) (Fin (n - 1))).IsUniversal (.inl 0) := by
    rintro (x | y) hne
    · exfalso
      exact hne (congrArg Sum.inl (Subsingleton.elim 0 x))
    · simp
  have hdeg : (completeBipartiteGraph (Fin 1) (Fin (n - 1))).degree (.inl 0) = n - 1 := by
    have h := ((completeBipartiteGraph (Fin 1) (Fin (n - 1))).degree_eq_card_sub_one
      (.inl 0)).mpr huniv
    rwa [hcard] at h
  apply le_antisymm
  · have hlt := (completeBipartiteGraph (Fin 1) (Fin (n - 1))).maxDegree_lt_card_verts
    omega
  · exact hdeg.symm.trans_le
      ((completeBipartiteGraph (Fin 1) (Fin (n - 1))).degree_le_maxDegree (.inl 0))

private lemma maxDegree_join_completeGraph_two_compl_fin {m : ℕ} :
    ((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).maxDegree = m + 1 := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = m + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have huniv : ((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).IsUniversal (.inl 0) := by
    rintro (x | y) hne
    · simp only [join_adj_inl, top_adj]
      exact fun h0x ↦ hne (congrArg Sum.inl h0x)
    · exact join_adj_inl_inr 0 y
  have hdeg : ((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).degree (.inl 0) = m + 1 := by
    have h := (((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).degree_eq_card_sub_one
      (.inl 0)).mpr huniv
    omega
  apply le_antisymm
  · have hlt := ((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).maxDegree_lt_card_verts
    omega
  · rw [← hdeg]
    exact ((completeGraph (Fin 2)).join (completeGraph (Fin m))ᶜ).degree_le_maxDegree (.inl 0)

/-- Equivalence form of the maximum-degree extremal characterization: on a finite vertex type `V`
with `3 ≤ Fintype.card V`, `G` satisfies both `G.maxDegree = Fintype.card V - 1` and
`G.doublyMetricDim = Fintype.card V - 1` if and only if `G` is isomorphic to $K_n$,
$K_{1, n - 1}$, or $K_2 \vee \overline{K_{n - 2}}$. -/
theorem doublyMetricDim_and_maxDegree_eq_card_sub_one_iff [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    (G.maxDegree = Fintype.card V - 1 ∧ G.doublyMetricDim = Fintype.card V - 1) ↔
      Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) ∨
        Nonempty (G ≃g (completeGraph (Fin 2)).join (completeGraph (Fin (Fintype.card V - 2)))ᶜ) :=
  by
  classical
  refine ⟨fun ⟨hΔ, hψ⟩ ↦ iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one hn hΔ hψ,
    fun h ↦ ?_⟩
  rcases h with h1 | h2 | h3
  · obtain ⟨e⟩ := h1
    refine ⟨?_, ?_⟩
    · rw [e.maxDegree_eq]
      change (⊤ : SimpleGraph (Fin (Fintype.card V))).maxDegree = Fintype.card V - 1
      rw [maxDegree_top, Fintype.card_fin]
    · rw [e.doublyMetricDim_eq, doublyMetricDim_completeGraph_fin (by omega)]
      omega
  · obtain ⟨e⟩ := h2
    refine ⟨?_, ?_⟩
    · rw [e.maxDegree_eq, maxDegree_completeBipartiteGraph_one_fin (by omega)]
    · rw [e.doublyMetricDim_eq, doublyMetricDim_completeBipartiteGraph_one_fin hn]
  · obtain ⟨e⟩ := h3
    refine ⟨?_, ?_⟩
    · rw [e.maxDegree_eq, maxDegree_join_completeGraph_two_compl_fin]
      omega
    · rw [e.doublyMetricDim_eq,
        doublyMetricDim_join_completeGraph_two_compl_fin (by omega)]
      omega

end MaxDegreeCardSubOne

end Papers.arxiv_2106_03080
