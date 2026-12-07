module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2110_08751.PetalBookGraphs
public import Papers.arxiv_2110_08751.SpectralGap

import Papers.arxiv_2110_08751.MinDegreeThree
import Papers.arxiv_2110_08751.MinDegreeTwo
import Papers.arxiv_2110_08751.NeighborhoodLaplacian
import Papers.arxiv_2110_08751.UpperBound

/-!
# Minimum-Degree `d = 1` Sub-Extremality (`Section 3.2.3`, Theorem 29)

This module formalizes Section 3.2.3 (``, Theorem 29, lines 981–1095) of Jürgen
Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1*
(`arXiv:2110.08751v5`), proving that every finite connected simple graph `G` on `|V| ≥ 3` vertices
with minimum degree `G.minDegree = 1` that is not isomorphic to `pathGraph 4` (`P₄`, the `1`-book
graph) satisfies `normLapGapFromOne G < 1 / 2`:

1. **Leaf-neighbor structure and twin exclusion**: assuming `normLapGapFromOne G = 1 / 2` on a
   connected graph `G` on `N ≥ 3` vertices with a degree-`1` vertex `u` and unique neighbor `v`,
   every neighbor `w ∈ N(v) \ {u}` has degree at least `2` (so `4 ≤ N`), and testing `Pi.single u 1`
   in the variational inequality yields `G.degree v ∈ {2, 3, 4}`.
2. **Exclusion of `deg v = 4` via `Ĝ = G \ {u}`**: extending a gap-achieving eigenfunction of `Ĝ`
   by an arbitrary real value at `u` rules out `f(v) ≠ 0` and forces `ε(Ĝ) = 1 / 2` when
   `f(v) = 0`; strong induction together with the `d ≥ 3` and `d = 2` cases forces `Ĝ` to be the
   `3`-book graph (`8` vertices) with `v` at a hub, which is refuted directly via a variational test
   function on `G`.
3. **Exclusion of `deg v ∈ {2, 3}` via `G̃ = G \ {u, v}`**:
   - when `ε(G̃) ≤ 1 / 2`, choosing `f(v) = 0` and `f(u) = - ∑_{w ∈ N(v) \ {u}} f(w)` forces every
     gap-achieving eigenfunction of `G̃` to vanish on `N(v) \ {u}` and forces `ε(G̃) = 1 / 2`,
     contradicted by extending a nowhere-zero `3 / 2`-eigenfunction from a petal or bipartite book
     component of `G̃`;
   - when `ε(G̃) > 1 / 2` and `deg v = 2`, connectedness of `G̃` and the upper bound `ε ≤ 1 / 2` for
     order `≥ 3` force `G̃ ≃g K₂` and hence `G ≃g pathGraph 4`;
   - when `ε(G̃) > 1 / 2` and `deg v = 3`, every connected component of `G̃` has `2` vertices (since
     each vertex of `G̃` has positive degree by twin exclusion), yielding either the `4`-vertex paw
     graph or the `6`-vertex tree with two `P₂` branches, both refuted by explicit variational test
     functions.

## Main declarations

- `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one`: strict
  inequality `normLapGapFromOne G < 1 / 2` for any finite connected simple graph `G` on
  `3 ≤ Fintype.card V` vertices with `G.minDegree = 1` and `¬ Nonempty (G ≃g pathGraph 4)`.

## Implementation notes

- To perform strong induction on the vertex count `N = Fintype.card V` without universe-polymorphic
  quantification over `Type*`, we reindex `G : SimpleGraph V` along `Fintype.equivFin V` onto
  `Fin (Fintype.card V)` (`Type 0`) and run `Nat.strong_induction_on` on `SimpleGraph (Fin N)`.
- In both the `Ĝ = G \ {u}` and `G̃ = G \ {u, v}` eigenfunction arguments (lines 1004 and 1035–1039
  of `Gap1.tex`), keeping the signed eigenvalue factor `μ ∈ {-ε, ε}`
  (`G.rwNormLap f₀ = (1 - μ) • f₀` with `|μ| = ε`) avoids separate sign case splits.
- In Case 3 of `deg v = 3` (line 1092 of `Gap1.tex`), twin exclusion `deg_G w ≥ 2` for
  `w ∈ N_G(v) \ {u}` already rules out single-vertex components of `G̃`, leaving only `P₂`
  components (`1` component on `4` vertices or `2` components on `6` vertices).

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`), Section 3.2.3
(``, Theorem 29, lines 981–1095):
`Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Reindexing, Induced-Subgraph Degrees, Leaf Removal, and Twin Exclusion -/
section StructuralHelpers
private def reindexGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  G.comap e.symm
private instance instDecidableRelReindexGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (reindexGraph e G).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
private def reindexIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g reindexGraph e G where
  toEquiv := e
  map_rel_iff' := by simp [reindexGraph]
private lemma iso_degree_eq' {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : G.degree v = H.degree (e v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)
private lemma iso_minDegree_eq' {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.minDegree = H.minDegree := by
  rcases isEmpty_or_nonempty V with _ | hne
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [minDegree_of_subsingleton, minDegree_of_subsingleton]
  · have : Nonempty W := ⟨e hne.some⟩
    refine le_antisymm
      (le_minDegree_of_forall_le_degree _ _ fun w ↦ by
        rw [← e.apply_symm_apply w, ← iso_degree_eq' e (e.symm w)]
        exact G.minDegree_le_degree (e.symm w))
      (le_minDegree_of_forall_le_degree _ _ fun v ↦ by
        rw [iso_degree_eq' e v]
        exact H.minDegree_le_degree (e v))
private lemma normLapGapFromOne_eq_one_of_connected_card_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hconn : H.Connected) (hcard : Fintype.card W = 2) :
    (normLapGapFromOne H) = 1 := by
  let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hadj_ne : ∀ {x y : W}, x ≠ y → H.Adj x y := fun {x y} hxy ↦ by
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact absurd rfl hxy
    | @cons _ z _ hadj _ =>
      have hzx : (e z : ℕ) ≠ (e x : ℕ) := fun h ↦ hadj.ne.symm (e.injective (Fin.ext h))
      have hyx : (e y : ℕ) ≠ (e x : ℕ) := fun h ↦ hxy.symm (e.injective (Fin.ext h))
      have hlt_x := (e x).isLt
      have hlt_y := (e y).isLt
      have hlt_z := (e z).isLt
      have hzy : e z = e y := Fin.ext (by omega)
      exact e.injective hzy ▸ hadj
  let iso : H ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        exact ⟨hadj_ne, fun h ↦ h.ne⟩ }
  rw [(Iso.normLapGapFromOne_eq iso), normLapGapFromOne_top_fin_two]
private lemma neighborFinset_eq_singleton_of_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hdu : G.degree u = 1) (hadj : G.Adj u v) :
    G.neighborFinset u = {v} := by
  let _ := Classical.decEq V
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rwa [G.card_neighborFinset_eq_degree])
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
  rw [hz, Finset.mem_singleton] at hv
  exact hv ▸ hz
private lemma map_val_neighborFinset_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    [DecidableRel (G.induce {x : V | P x}).Adj] (w : {x : V | P x}) :
    ((G.induce {x : V | P x}).neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (G.neighborFinset w.1).filter P := by
  ext z
  simp only [Finset.mem_map, mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
    Function.Embedding.coeFn_mk, Finset.mem_filter]
  exact ⟨fun ⟨⟨y, hy⟩, hadj, hyz⟩ ↦ ⟨hyz ▸ hadj, hyz ▸ hy⟩,
    fun ⟨hadj, hzP⟩ ↦ ⟨⟨z, hzP⟩, hadj, rfl⟩⟩
private lemma connected_induce_ne_of_leaf {N : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : Fin N}
    (huv : u ≠ v) (hnu : G.neighborFinset u = {v}) :
    (G.induce {x : Fin N | x ≠ u}).Connected := by
  have : Nonempty {x : Fin N | x ≠ u} := ⟨⟨v, huv.symm⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hG.preconnected a.1 b.1
  obtain ⟨q, hq⟩ := p.toPath
  have hu_not : u ∉ q.support := fun hu_mem ↦ by
    obtain ⟨k, hk, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_mem
    have hk0 : k ≠ 0 := fun h0 ↦ by
      have h0_eq : q.getVert 0 = u := h0 ▸ hk
      rw [Walk.getVert_zero] at h0_eq
      exact a.2 h0_eq
    have hkl : k ≠ q.length := fun hl ↦ by
      have hl_eq : q.getVert q.length = u := hl ▸ hk
      rw [Walk.getVert_length] at hl_eq
      exact b.2 hl_eq
    have hadj_prev : G.Adj u (q.getVert (k - 1)) := by
      have h := q.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hk] at h
      exact h.symm
    have hadj_next : G.Adj u (q.getVert (k + 1)) := by
      have h := q.adj_getVert_succ (i := k) (by omega)
      rwa [hk] at h
    have hprev_v : q.getVert (k - 1) = v :=
      Finset.mem_singleton.mp (hnu ▸ (G.mem_neighborFinset u _).mpr hadj_prev)
    have hnext_v : q.getVert (k + 1) = v :=
      Finset.mem_singleton.mp (hnu ▸ (G.mem_neighborFinset u _).mpr hadj_next)
    have hinj := hq.getVert_injOn (by simp; omega) (by simp; omega) (hprev_v.trans hnext_v.symm)
    omega
  exact ⟨q.induce {x : Fin N | x ≠ u} fun x hx hxu ↦ hu_not (hxu ▸ hx)⟩
private lemma connected_induce_supp {W : Type*} {K : SimpleGraph W} (c : K.ConnectedComponent) :
    (K.induce c.supp).Connected := by
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  have hxy : K.Reachable x.1 y.1 := ConnectedComponent.exact
    (((c.mem_supp_iff x.1).mp x.2).trans ((c.mem_supp_iff y.1).mp y.2).symm)
  obtain ⟨p⟩ := hxy
  have hmem_walk : ∀ {a b : W} (r : K.Walk a b), a ∈ c.supp → ∀ z ∈ r.support, z ∈ c.supp := by
    intro a b r ha z hz
    induction r with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | @cons a₁ b₁ _ hadj r' ih =>
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact ih ((c.mem_supp_congr_adj hadj).mp ha) hz'
  exact ⟨p.induce c.supp (hmem_walk p x.2)⟩
private lemma leaf_setup {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ N) (hd : G.minDegree = 1)
    (hgap : (normLapGapFromOne G) = 1 / 2) :
    ∃ u v : Fin N, u ≠ v ∧ G.Adj u v ∧ G.degree u = 1 ∧ G.neighborFinset u = {v} ∧
      4 ≤ N ∧ (G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4) ∧
      (∀ w ∈ G.neighborFinset v \ {u}, 2 ≤ G.degree w) := by
  have hN_card : 3 ≤ Fintype.card (Fin N) := by simpa using hN
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu_min⟩ := G.exists_minimal_degree_vertex
  have hdu : G.degree u = 1 := hu_min.symm.trans hd
  have hv_pos : 0 < #(G.neighborFinset u) := by rw [G.card_neighborFinset_eq_degree, hdu]; decide
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hv_pos
  have huv_adj : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
  have hnu : G.neighborFinset u = {v} := neighborFinset_eq_singleton_of_deg_one hdu huv_adj
  have htwin : ∀ w ∈ G.neighborFinset v \ {u}, 2 ≤ G.degree w := by
    intro w hw
    obtain ⟨hwv_mem, hwu_not⟩ := Finset.mem_sdiff.mp hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwv_mem
    have huw : u ≠ w := (Finset.notMem_singleton.mp hwu_not).symm
    have hmin_w : 1 ≤ G.degree w := hd ▸ G.minDegree_le_degree w
    by_contra! hlt2
    have hdw1 : G.degree w = 1 := by omega
    have hnw : G.neighborFinset w = {v} := neighborFinset_eq_singleton_of_deg_one hdw1 hvw.symm
    have hne := (Connected.symmDiff_neighborFinset_nonempty_of_normLapGapFromOne_ge_half hG)
      hN_card hgap.symm.le huw
    rw [hnu, hnw, symmDiff_self] at hne
    exact Finset.not_nonempty_empty hne
  have hdv_ge2 : 2 ≤ G.degree v := by
    by_contra! hdv1
    have hmin_v : 1 ≤ G.degree v := hd ▸ G.minDegree_le_degree v
    have hdv_eq1 : G.degree v = 1 := by omega
    have hnv : G.neighborFinset v = {u} :=
      neighborFinset_eq_singleton_of_deg_one hdv_eq1 huv_adj.symm
    obtain ⟨z, hzu, hzv⟩ : ∃ z : Fin N, z ≠ u ∧ z ≠ v := by
      have hcard_lt : #({u, v} : Finset (Fin N)) < #(Finset.univ : Finset (Fin N)) := by
        have := Finset.card_insert_le u ({v} : Finset (Fin N))
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this ⊢
        omega
      obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
      exact ⟨z, hz_not.1, hz_not.2⟩
    obtain ⟨p⟩ := hG.preconnected u z
    have hstay : ∀ {x y : Fin N} (r : G.Walk x y),
        (x = u ∨ x = v) → y ≠ u → y ≠ v → False := by
      intro x y r hx hyu hyv
      induction r with
      | nil => rcases hx with hxu | hxv <;> [exact hyu hxu; exact hyv hxv]
      | @cons a b _ hadj _ ih =>
        rcases hx with hau | hav
        · have hm : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr (hau ▸ hadj)
          exact ih (Or.inr (Finset.mem_singleton.mp (hnu ▸ hm))) hyu hyv
        · have hm : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr (hav ▸ hadj)
          exact ih (Or.inl (Finset.mem_singleton.mp (hnv ▸ hm))) hyu hyv
    exact hstay p (Or.inl rfl) hzu hzv
  have hdv_le4 : G.degree v ≤ 4 := by
    have hle := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN_card hgap
      (Pi.single u 1)
    rw [(normLapGapDen_single_one G) u, (normLapGapNum_single_one G) u, hdu, hnu,
      Finset.sum_singleton, Nat.cast_one, mul_one] at hle
    by_contra! hdv5
    have h5 : (5 : ℝ) ≤ G.degree v := by exact_mod_cast hdv5
    have hinv : (G.degree v : ℝ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
    linarith
  have hN4 : 4 ≤ N := by
    by_contra! hlt4
    have hu_in : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv_adj.symm
    have hpos_sdiff : 0 < #(G.neighborFinset v \ {u}) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu_in),
        Finset.card_singleton, G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hpos_sdiff
    have hdw2 := htwin w hw_mem
    have hwu : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw_mem).2
    have hwv : w ≠ v := ((G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw_mem).1).ne.symm
    have hcard_uvw : #({u, v, w} : Finset (Fin N)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_adj.ne, hwu.symm]),
        Finset.card_pair hwv.symm]
    have huniv : ({u, v, w} : Finset (Fin N)) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_univ, Fintype.card_fin, hcard_uvw]
      omega
    have hsub : G.neighborFinset w ⊆ {v} := fun x hx ↦ by
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      have hxu : x ≠ u := fun h ↦ by
        have hm : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr (h ▸ hwx.symm)
        exact hwv (Finset.mem_singleton.mp (hnu ▸ hm))
      have hx_mem : x ∈ ({u, v, w} : Finset (Fin N)) := huniv.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem ⊢
      rcases hx_mem with h1 | h2 | h3
      · exact absurd h1 hxu
      · exact h2
      · exact absurd h3 hwx.ne.symm
    have hdw_le1 : G.degree w ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  exact ⟨u, v, huv_adj.ne, huv_adj, hdu, hnu, hN4, by omega, htwin⟩
end StructuralHelpers
/-! ### 2. Eliminating `deg v = 4` (`Gap1.tex` lines 993–1028) -/
section NotDegreeFour
private lemma degree_pathGraph_four_le_two (i : Fin 4) : (pathGraph 4).degree i ≤ 2 := by
  have hsub : (pathGraph 4).neighborFinset i ⊆
      Finset.univ.filter fun j : Fin 4 ↦ j.val + 1 = i.val ∨ i.val + 1 = j.val := by
    intro j hj
    simp only [mem_neighborFinset, pathGraph_adj] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩
  rw [← card_neighborFinset_eq_degree]
  fin_cases i <;> exact (Finset.card_le_card hsub).trans (by decide)
private lemma not_degree_four_leaf_neighbor
    (hd2 : ∀ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → 3 ≤ n → H.minDegree = 2 → (normLapGapFromOne H) = 1 / 2 →
        (IsPetalGraph H) ∨ (IsBipartiteBookGraph H))
    {N : ℕ} (ih : ∀ m < N, ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → 3 ≤ m → H.minDegree = 1 → ¬ Nonempty (H ≃g pathGraph 4) →
        (normLapGapFromOne H) < 1 / 2)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 4 ≤ N) (hgap : (normLapGapFromOne G) = 1 / 2)
    {u v : Fin N} (huv : u ≠ v) (huv_adj : G.Adj u v) (hdu : G.degree u = 1)
    (hnu : G.neighborFinset u = {v}) (hdv : G.degree v = 4) :
    False := by
  have hN_card : 3 ≤ Fintype.card (Fin N) := by simp; omega
  let S : Set (Fin N) := {x : Fin N | x ≠ u}
  set G_hat : SimpleGraph S := G.induce S
  have hconn_hat : G_hat.Connected := connected_induce_ne_of_leaf hG huv hnu
  have hcard_S : Fintype.card S = N - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (by intro x; simp [S]),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  let v_hat : S := ⟨v, huv.symm⟩
  let embS : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  have hnb_map : ∀ w : S,
      (G_hat.neighborFinset w).map embS = (G.neighborFinset w.1).filter (· ≠ u) :=
    fun w ↦ map_val_neighborFinset_induce G (· ≠ u) w
  have hu_in_nv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv_adj.symm
  have hu_not_in_nw : ∀ w : Fin N, w ≠ v → u ∉ G.neighborFinset w := fun w hwv hmem ↦ by
    have hm : w ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hmem).symm
    exact hwv (Finset.mem_singleton.mp (hnu ▸ hm))
  have hdeg_v_hat : G_hat.degree v_hat = 3 := by
    rw [← G_hat.card_neighborFinset_eq_degree, ← Finset.card_map embS, hnb_map v_hat]
    have hfeq : (G.neighborFinset v).filter (· ≠ u) = (G.neighborFinset v).erase u := by
      ext z; simp [and_comm]
    rw [hfeq, Finset.card_erase_of_mem hu_in_nv, G.card_neighborFinset_eq_degree, hdv]
  have hdeg_other_hat : ∀ w : S, w.1 ≠ v → G_hat.degree w = G.degree w.1 := fun w hwv ↦ by
    rw [← G_hat.card_neighborFinset_eq_degree, ← Finset.card_map embS, hnb_map w]
    have hfeq : (G.neighborFinset w.1).filter (· ≠ u) = G.neighborFinset w.1 := by
      ext z
      simp only [Finset.mem_filter, ne_eq, and_iff_left_iff_imp]
      exact fun hz hzu ↦ hu_not_in_nw w.1 hwv (hzu ▸ hz)
    rw [hfeq, G.card_neighborFinset_eq_degree]
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hdeg_G_pos : ∀ z : Fin N, 0 < G.degree z := fun z ↦ by
    obtain ⟨y, hy⟩ := exists_ne z
    obtain ⟨p⟩ := hG.preconnected z y
    cases p with
    | nil => exact absurd rfl hy
    | cons hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
  have hdeg_hat_pos : ∀ w : S, 0 < G_hat.degree w := fun w ↦ by
    by_cases hwv : w.1 = v
    · have hw_eq : w = v_hat := Subtype.ext hwv
      rw [hw_eq, hdeg_v_hat]; decide
    · rw [hdeg_other_hat w hwv]; exact hdeg_G_pos w.1
  have : Nonempty S := ⟨v_hat⟩
  obtain ⟨f₀, μ, hf₀, hμ_abs, _, heig⟩ := exists_eigenfunction_normLapGapFromOne hdeg_hat_pos
  have hμ_sq : μ ^ 2 = (normLapGapFromOne G_hat) ^ 2 := by rw [← sq_abs μ, hμ_abs]
  let W : Finset (Fin N) := (Finset.univ.erase u).erase v
  let g₀ : Fin N → ℝ := fun z ↦ if hz : z ≠ u then f₀ ⟨z, hz⟩ else 0
  have hg₀_eq : ∀ w : S, g₀ w.1 = f₀ w := fun w ↦ by
    have hw : w.1 ≠ u := w.2
    simp only [g₀, ne_eq, hw, not_false_eq_true, ↓reduceDIte]
  let R' : ℝ := ∑ w ∈ W, (G.degree w : ℝ) * g₀ w ^ 2
  have hpoly : ∀ t : ℝ,
      0 ≤ (3 / 2 : ℝ) * μ * f₀ v_hat * t + (9 / 4 : ℝ) * μ ^ 2 * f₀ v_hat ^ 2 +
        (μ ^ 2 - 1 / 4) * R' := by
    intro t
    let ft : Fin N → ℝ := fun z ↦ if z = u then t else g₀ z
    have hft_u : ft u = t := by simp [ft]
    have hft_ne : ∀ w : S, ft w.1 = f₀ w := fun w ↦ by
      have hw : w.1 ≠ u := w.2
      simp only [ft, hw, ↓reduceIte, hg₀_eq w]
    have hft_v : ft v = f₀ v_hat := hft_ne v_hat
    have hle := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN_card hgap ft
    have hpart_univ : ∀ h : Fin N → ℝ,
        ∑ z : Fin N, h z = h u + (h v + ∑ w ∈ W, h w) := fun h ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hden_eq : (normLapGapDen G) ft = t ^ 2 + 4 * f₀ v_hat ^ 2 + R' := by
      rw [(normLapGapDen_apply G), hpart_univ, hdu, hdv, hft_u, hft_v]
      have hW_eq : ∑ w ∈ W, (G.degree w : ℝ) * ft w ^ 2 = R' := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [ft, hwu]
      rw [hW_eq]; push_cast; ring
    have hsum_nv : ∑ x ∈ G.neighborFinset v, ft x = t + 3 * μ * f₀ v_hat := by
      rw [← Finset.add_sum_erase _ _ hu_in_nv, hft_u]
      have herase : (G.neighborFinset v).erase u = (G_hat.neighborFinset v_hat).map embS := by
        rw [hnb_map v_hat]
        ext z
        simp [v_hat, and_comm]
      rw [herase, Finset.sum_map]
      have hmap_sum : ∑ x ∈ G_hat.neighborFinset v_hat, ft (embS x) =
          ∑ x ∈ G_hat.neighborFinset v_hat, f₀ x :=
        Finset.sum_congr rfl fun x _ ↦ hft_ne x
      rw [hmap_sum, heig v_hat, hdeg_v_hat]; push_cast; ring
    have hnum_eq : (normLapGapNum G) ft =
        f₀ v_hat ^ 2 + (1 / 4 : ℝ) * (t + 3 * μ * f₀ v_hat) ^ 2 + μ ^ 2 * R' := by
      rw [(normLapGapNum_apply G), hpart_univ]
      have hterm_u : (G.degree u : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset u, ft x) ^ 2 = f₀ v_hat ^ 2 := by
        rw [hdu, hnu, Finset.sum_singleton, hft_v]; norm_num
      have hterm_v : (G.degree v : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset v, ft x) ^ 2 =
          (1 / 4 : ℝ) * (t + 3 * μ * f₀ v_hat) ^ 2 := by
        rw [hdv, hsum_nv]; norm_num
      have hterm_W : ∑ w ∈ W, (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, ft x) ^ 2 =
          μ ^ 2 * R' := by
        dsimp [R']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        let w_hat : S := ⟨w, hwu⟩
        have hnw_eq : G.neighborFinset w = (G_hat.neighborFinset w_hat).map embS := by
          rw [hnb_map w_hat]
          ext z
          simp only [w_hat, Finset.mem_filter, ne_eq, iff_self_and]
          exact fun hz hzu ↦ hu_not_in_nw w hwv (hzu ▸ hz)
        have hsum_w : ∑ x ∈ G.neighborFinset w, ft x = μ * (G.degree w : ℝ) * g₀ w := by
          rw [hnw_eq, Finset.sum_map]
          have hs : ∑ x ∈ G_hat.neighborFinset w_hat, ft (embS x) =
              ∑ x ∈ G_hat.neighborFinset w_hat, f₀ x :=
            Finset.sum_congr rfl fun x _ ↦ hft_ne x
          rw [hs, heig w_hat, hdeg_other_hat w_hat hwv, ← hg₀_eq w_hat]
        have hd_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg_G_pos w)
        rw [hsum_w]
        field_simp [hd_pos.ne']
      rw [hterm_u, hterm_v, hterm_W]; ring
    rw [hden_eq, hnum_eq] at hle
    linarith
  by_cases hfv : f₀ v_hat = 0
  · have hR'_pos : 0 < R' := by
      obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hf₀
      rw [Pi.zero_apply] at hw₀
      have hw₀v : w₀.1 ≠ v := fun h ↦ hw₀ (by
        have hw_eq : w₀ = v_hat := Subtype.ext h
        rw [hw_eq, hfv])
      have hw₀W : w₀.1 ∈ W :=
        Finset.mem_erase.mpr ⟨hw₀v, Finset.mem_erase.mpr ⟨w₀.2, Finset.mem_univ w₀.1⟩⟩
      refine Finset.sum_pos' (fun w _ ↦ by positivity) ⟨w₀.1, hw₀W, ?_⟩
      rw [hg₀_eq w₀]
      exact mul_pos (Nat.cast_pos.mpr (hdeg_G_pos w₀.1)) (sq_pos_of_ne_zero hw₀)
    have h0 := hpoly 0
    rw [hfv] at h0
    have hμ_ge : 1 / 4 ≤ μ ^ 2 := by nlinarith
    have hcard_S3 : 3 ≤ Fintype.card S := by omega
    have hgap_hat_le := (Connected.normLapGapFromOne_le_half hconn_hat) hcard_S3
    have hgap_hat_eq : (normLapGapFromOne G_hat) = 1 / 2 := by
      have hnn := (normLapGapFromOne_nonneg G_hat)
      rw [hμ_sq] at hμ_ge
      nlinarith
    let eS : S ≃ Fin (N - 1) := Fintype.equivFinOfCardEq hcard_S
    let H : SimpleGraph (Fin (N - 1)) := reindexGraph eS G_hat
    let isoH : G_hat ≃g H := reindexIso eS G_hat
    have hconn_H : H.Connected := isoH.connected_iff.mp hconn_hat
    have hgap_H : (normLapGapFromOne H) = 1 / 2 := (Iso.normLapGapFromOne_eq isoH).symm.trans
      hgap_hat_eq
    have hNm1_3 : 3 ≤ N - 1 := by omega
    have hmin_H_ge1 : 1 ≤ H.minDegree := by
      rw [← iso_minDegree_eq' isoH]
      exact le_minDegree_of_forall_le_degree _ 1 fun w ↦ hdeg_hat_pos w
    have hmin_H_le2 : H.minDegree ≤ 2 := by
      by_contra! hmin3
      have hlt := (Connected.normLapGapFromOne_lt_half_of_three_le_minDegree hconn_H)
        (by simp; omega) hmin3
      linarith
    have hmin_H_ne1 : H.minDegree ≠ 1 := fun hmin1 ↦ by
      by_cases hHP4 : Nonempty (H ≃g pathGraph 4)
      · obtain ⟨eP4⟩ := hHP4
        let isoP4 : G_hat ≃g pathGraph 4 := isoH.trans eP4
        have hd3 := iso_degree_eq' isoP4 v_hat
        rw [hdeg_v_hat] at hd3
        have hle2 := degree_pathGraph_four_le_two (isoP4 v_hat)
        omega
      · have hlt := ih (N - 1) (by omega) H hconn_H hNm1_3 hmin1 hHP4
        linarith
    have hmin_H2 : H.minDegree = 2 := by omega
    have hopt_hat : (IsPetalGraph G_hat) ∨ (IsBipartiteBookGraph G_hat) := by
      rcases hd2 H hconn_H hNm1_3 hmin_H2 hgap_H with hp | hb
      · exact Or.inl ((Iso.isPetalGraph_iff isoH).mpr hp)
      · exact Or.inr ((Iso.isBipartiteBookGraph_iff isoH).mpr hb)
    have hbook_hat : (IsBipartiteBookGraph G_hat) := by
      rcases hopt_hat with ⟨m, _, ⟨ep⟩⟩ | hb
      · exfalso
        have hd3 := iso_degree_eq' ep v_hat
        rw [hdeg_v_hat] at hd3
        rcases hqv : ep v_hat with u' | p'
        · rw [hqv, degree_friendshipGraph_inl] at hd3; omega
        · rw [hqv, degree_friendshipGraph_inr] at hd3; omega
      · exact hb
    obtain ⟨m, hm, ⟨eb⟩⟩ := hbook_hat
    have hd_eb := iso_degree_eq' eb v_hat
    rw [hdeg_v_hat] at hd_eb
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 2, eb v_hat = .inl b₀ := by
      rcases hq : eb v_hat with b₀ | p₀
      · exact ⟨b₀, rfl⟩
      · rw [hq, degree_bipartiteBookGraph_inr] at hd_eb; omega
    rw [hb₀, degree_bipartiteBookGraph_inl] at hd_eb
    subst hd_eb
    let B3 := Fin 2 ⊕ (Fin 3 × Fin 2)
    let gB : B3 → ℝ
      | .inl b => if b = b₀ then 2 else -2
      | .inr (_, b) => if b = b₀ then 1 else -1
    let g : Fin N → ℝ := fun z ↦ if hz : z ≠ u then gB (eb ⟨z, hz⟩) else -2
    have hgu : g u = -2 := by simp [g]
    have hgv : g v = 2 := by
      have hv_eq : g v = gB (eb v_hat) := by simp [g, huv.symm, v_hat]
      rw [hv_eq, hb₀]
      simp [gB]
    have hg_ne : ∀ w : S, g w.1 = gB (eb w) := fun w ↦ by
      have hw : w.1 ≠ u := w.2
      simp [g, hw]
    have hle_g := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN_card
      hgap g
    have hden_g : (normLapGapDen G) g = 44 := by
      rw [(normLapGapDen_apply G), ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu, hgu]
      have herase_bij : ∑ z ∈ Finset.univ.erase u, (G.degree z : ℝ) * g z ^ 2 =
          ∑ w : S, (G.degree w.1 : ℝ) * g w.1 ^ 2 := by
        refine Finset.sum_bij (fun z hz ↦ ⟨z, (Finset.mem_erase.mp hz).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [herase_bij, ← Finset.add_sum_erase _ _ (Finset.mem_univ v_hat), hdv, hgv]
      have hrest_eb : ∑ w ∈ Finset.univ.erase v_hat, (G.degree w.1 : ℝ) * g w.1 ^ 2 =
          ∑ q ∈ Finset.univ.erase (.inl b₀), ((bipartiteBookGraph 3).degree q : ℝ) * gB q ^ 2 := by
        refine Finset.sum_bij (fun w _ ↦ eb w)
          (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1
            (eb.injective (h.trans hb₀.symm)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ eb.injective h)
          (fun q hq ↦ ⟨eb.symm q, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1
            (by rw [← eb.apply_symm_apply q, h, hb₀]), Finset.mem_univ _⟩,
            eb.apply_symm_apply q⟩)
          (fun w hw ↦ by
            have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
            rw [← hdeg_other_hat w hwv, iso_degree_eq' eb w, hg_ne w])
      rw [hrest_eb]
      have htot_B3 : ∑ q : B3, ((bipartiteBookGraph 3).degree q : ℝ) * gB q ^ 2 = 36 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
        fin_cases b₀ <;>
          simp [gB, degree_bipartiteBookGraph_inl, degree_bipartiteBookGraph_inr] <;> norm_num
      have hb₀_term : ((bipartiteBookGraph 3).degree (.inl b₀ : B3) : ℝ) * gB (.inl b₀) ^ 2 =
          12 := by
        simp [gB, degree_bipartiteBookGraph_inl]; norm_num
      have h36 := Finset.add_sum_erase Finset.univ
        (fun q : B3 ↦ ((bipartiteBookGraph 3).degree q : ℝ) * gB q ^ 2)
        (Finset.mem_univ (.inl b₀))
      rw [htot_B3, hb₀_term] at h36
      push_cast
      linarith
    have hsum_eb : ∀ w : S, ∑ x ∈ G_hat.neighborFinset w, g x.1 =
        ∑ q ∈ (bipartiteBookGraph 3).neighborFinset (eb w), gB q := fun w ↦ by
      refine Finset.sum_bij (fun x _ ↦ eb x)
        (fun x hx ↦ ((bipartiteBookGraph 3).mem_neighborFinset _ _).mpr
          (eb.map_adj_iff.mpr ((G_hat.mem_neighborFinset _ _).mp hx)))
        (fun _ _ _ _ h ↦ eb.injective h)
        (fun q hq ↦ ⟨eb.symm q, (G_hat.mem_neighborFinset _ _).mpr
          (eb.map_adj_iff.mp (by simpa using
            ((bipartiteBookGraph 3).mem_neighborFinset _ _).mp hq)),
          eb.apply_symm_apply q⟩)
        (fun x _ ↦ hg_ne x)
    have hnum_g : (normLapGapNum G) g = 41 / 4 := by
      rw [(normLapGapNum_apply G), ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu, hnu,
        Finset.sum_singleton, hgv]
      have herase_bij : ∑ z ∈ Finset.univ.erase u,
            (G.degree z : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset z, g x) ^ 2 =
          ∑ w : S, (G.degree w.1 : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w.1, g x) ^ 2 := by
        refine Finset.sum_bij (fun z hz ↦ ⟨z, (Finset.mem_erase.mp hz).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [herase_bij, ← Finset.add_sum_erase _ _ (Finset.mem_univ v_hat), hdv]
      have hsum_inl : ∀ b : Fin 2,
          ∑ y ∈ (bipartiteBookGraph 3).neighborFinset (.inl b), gB y =
            if b = b₀ then 3 else -3 := fun b ↦ by
        rw [neighborFinset_bipartiteBookGraph_inl, Finset.sum_map]
        have heval : ∀ i : Fin 3,
            gB ((⟨fun i : Fin 3 ↦ Sum.inr (i, b),
              fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩ : Fin 3 ↪ B3) i) =
                if b = b₀ then 1 else -1 := fun _ ↦ rfl
        simp_rw [heval]
        split_ifs <;> norm_num
      have hsum_gv : ∑ x ∈ G.neighborFinset v_hat.1, g x = 1 := by
        change ∑ x ∈ G.neighborFinset v, g x = 1
        rw [← Finset.add_sum_erase _ _ hu_in_nv, hgu]
        have herase : (G.neighborFinset v).erase u = (G_hat.neighborFinset v_hat).map embS := by
          rw [hnb_map v_hat]; ext z; simp [v_hat, and_comm]
        rw [herase, Finset.sum_map]
        have hs : ∑ x ∈ G_hat.neighborFinset v_hat, g (embS x) = 3 := by
          change ∑ x ∈ G_hat.neighborFinset v_hat, g x.1 = 3
          rw [hsum_eb v_hat, hb₀, hsum_inl]
          simp
        linarith
      rw [hsum_gv]
      have hrest_eb : ∑ w ∈ Finset.univ.erase v_hat,
            (G.degree w.1 : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w.1, g x) ^ 2 =
          ∑ q ∈ Finset.univ.erase (.inl b₀),
            ((bipartiteBookGraph 3).degree q : ℝ)⁻¹ *
              (∑ y ∈ (bipartiteBookGraph 3).neighborFinset q, gB y) ^ 2 := by
        refine Finset.sum_bij (fun w _ ↦ eb w)
          (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1
            (eb.injective (h.trans hb₀.symm)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ eb.injective h)
          (fun q hq ↦ ⟨eb.symm q, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1
            (by rw [← eb.apply_symm_apply q, h, hb₀]), Finset.mem_univ _⟩,
            eb.apply_symm_apply q⟩)
          (fun w hw ↦ by
            have hwv : w.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
            have hnw_eq : G.neighborFinset w.1 = (G_hat.neighborFinset w).map embS := by
              rw [hnb_map w]
              ext z
              simp only [Finset.mem_filter, ne_eq, iff_self_and]
              exact fun hz hzu ↦ hu_not_in_nw w.1 hwv (hzu ▸ hz)
            rw [← hdeg_other_hat w hwv, iso_degree_eq' eb w, hnw_eq, Finset.sum_map]
            change ((bipartiteBookGraph 3).degree (eb w) : ℝ)⁻¹ *
              (∑ x ∈ G_hat.neighborFinset w, g x.1) ^ 2 = _
            rw [hsum_eb w])
      rw [hrest_eb]
      have hsum_inr : ∀ (i : Fin 3) (b : Fin 2),
          ∑ y ∈ (bipartiteBookGraph 3).neighborFinset (.inr (i, b)), gB y =
            if b = b₀ then 1 else -1 := fun i b ↦ by
        rw [neighborFinset_bipartiteBookGraph_inr, Finset.sum_pair (by simp)]
        fin_cases b <;> fin_cases b₀ <;> simp [gB] <;> norm_num
      have htot_num : ∑ q : B3,
            ((bipartiteBookGraph 3).degree q : ℝ)⁻¹ *
              (∑ y ∈ (bipartiteBookGraph 3).neighborFinset q, gB y) ^ 2 = 9 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type]
        simp_rw [degree_bipartiteBookGraph_inl, degree_bipartiteBookGraph_inr, hsum_inl, hsum_inr]
        fin_cases b₀ <;> simp <;> norm_num
      have hb₀_num : ((bipartiteBookGraph 3).degree (.inl b₀ : B3) : ℝ)⁻¹ *
            (∑ y ∈ (bipartiteBookGraph 3).neighborFinset (.inl b₀), gB y) ^ 2 = 3 := by
        rw [degree_bipartiteBookGraph_inl, hsum_inl]
        simp; norm_num
      have h9 := Finset.add_sum_erase Finset.univ
        (fun q : B3 ↦ ((bipartiteBookGraph 3).degree q : ℝ)⁻¹ *
          (∑ y ∈ (bipartiteBookGraph 3).neighborFinset q, gB y) ^ 2)
        (Finset.mem_univ (.inl b₀))
      rw [htot_num, hb₀_num] at h9
      push_cast
      linarith
    rw [hden_g, hnum_g] at hle_g
    linarith
  · have hμ0 : μ = 0 := by
      by_contra hμ_ne
      set c : ℝ := (3 / 2 : ℝ) * μ * f₀ v_hat
      set B : ℝ := (9 / 4 : ℝ) * μ ^ 2 * f₀ v_hat ^ 2 + (μ ^ 2 - 1 / 4) * R'
      have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hμ_ne) hfv
      have ht := hpoly (-(B + 1) / c)
      have heq_t : (3 / 2 : ℝ) * μ * f₀ v_hat * (-(B + 1) / c) +
          (9 / 4 : ℝ) * μ ^ 2 * f₀ v_hat ^ 2 + (μ ^ 2 - 1 / 4) * R' =
            c * (-(B + 1) / c) + B := by dsimp [c, B]; ring
      rw [heq_t, mul_div_cancel₀ _ hc0] at ht
      linarith
    have h0 := hpoly 0
    rw [hμ0] at h0
    have hR'_nonneg : 0 ≤ R' := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hR'_zero : R' = 0 := by linarith
    have hall_W_zero : ∀ w ∈ W, g₀ w = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := W)
        (f := fun w ↦ (G.degree w : ℝ) * g₀ w ^ 2) (fun _ _ ↦ by positivity)).mp hR'_zero
      intro w hw
      have hw0 := hzero w hw
      have hd_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg_G_pos w)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hw0).resolve_left hd_pos.ne')
    have hnv_pos : 0 < #(G_hat.neighborFinset v_hat) := by
      rw [G_hat.card_neighborFinset_eq_degree, hdeg_v_hat]; decide
    obtain ⟨w_hat, hw_hat_mem⟩ := Finset.card_pos.mp hnv_pos
    have hvw_hat : G_hat.Adj v_hat w_hat := (G_hat.mem_neighborFinset _ _).mp hw_hat_mem
    have hv_in_w : v_hat ∈ G_hat.neighborFinset w_hat :=
      (G_hat.mem_neighborFinset _ _).mpr hvw_hat.symm
    have hsum_w := heig w_hat
    rw [hμ0, zero_mul, zero_mul, ← Finset.add_sum_erase _ _ hv_in_w] at hsum_w
    have herase_zero : ∑ x ∈ (G_hat.neighborFinset w_hat).erase v_hat, f₀ x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxv : x.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hxW : x.1 ∈ W :=
        Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
      rw [← hg₀_eq x, hall_W_zero x.1 hxW]
    rw [herase_zero, add_zero] at hsum_w
    exact hfv hsum_w
end NotDegreeFour
/-! ### 3. Eliminating `deg v ∈ {2, 3}` via `G̃ = G \ {u, v}` (`Gap1.tex` lines 1029–1094) -/
section NotDegreeTwoOrThree

private lemma rwNormLap_three_halves_sum_neighborFinset {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ y : W, 0 < H.degree y)
    {h : W → ℝ} (heig : H.rwNormLap h = (3 / 2 : ℝ) • h) (y : W) :
    ∑ x ∈ H.neighborFinset y, h x = (-1 / 2 : ℝ) * (H.degree y : ℝ) * h y := by
  have hy := congr_fun heig y
  rw [H.rwNormLap_apply_of_degree_pos h (hdeg y), Pi.smul_apply, smul_eq_mul] at hy
  have hpos : (0 : ℝ) < H.degree y := Nat.cast_pos.mpr (hdeg y)
  have h1 : (H.degree y : ℝ)⁻¹ * ∑ x ∈ H.neighborFinset y, h x = (-1 / 2 : ℝ) * h y := by linarith
  calc ∑ x ∈ H.neighborFinset y, h x
      = (H.degree y : ℝ) * ((H.degree y : ℝ)⁻¹ * ∑ x ∈ H.neighborFinset y, h x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ = (H.degree y : ℝ) * ((-1 / 2 : ℝ) * h y) := by rw [h1]
    _ = (-1 / 2 : ℝ) * (H.degree y : ℝ) * h y := by ring

private lemma not_degree_two_or_three_leaf_neighbor
    (hd2 : ∀ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → 3 ≤ n → H.minDegree = 2 → (normLapGapFromOne H) = 1 / 2 →
        (IsPetalGraph H) ∨ (IsBipartiteBookGraph H))
    {N : ℕ} (ih : ∀ m < N, ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → 3 ≤ m → H.minDegree = 1 → ¬ Nonempty (H ≃g pathGraph 4) →
        (normLapGapFromOne H) < 1 / 2)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 4 ≤ N) (hP4 : ¬ Nonempty (G ≃g pathGraph 4))
    (hgap : (normLapGapFromOne G) = 1 / 2)
    {u v : Fin N} (huv : u ≠ v) (huv_adj : G.Adj u v) (hdu : G.degree u = 1)
    (hnu : G.neighborFinset u = {v}) (hdv : G.degree v = 2 ∨ G.degree v = 3)
    (htwin : ∀ w ∈ G.neighborFinset v \ {u}, 2 ≤ G.degree w) :
    False := by
  have hN_card : 3 ≤ Fintype.card (Fin N) := by simp; omega
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_G_pos : ∀ z : Fin N, 0 < G.degree z := fun z ↦ by
    obtain ⟨y, hy⟩ := exists_ne z
    obtain ⟨p⟩ := hG.preconnected z y
    cases p with
    | nil => exact absurd rfl hy
    | cons hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
  have hu_in_nv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv_adj.symm
  have hu_not_in_nw : ∀ w : Fin N, w ≠ v → u ∉ G.neighborFinset w := fun w hwv hmem ↦ by
    have hm : w ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hmem).symm
    exact hwv (Finset.mem_singleton.mp (hnu ▸ hm))
  set Nv' : Finset (Fin N) := G.neighborFinset v \ {u}
  have hNv'_card : #Nv' = G.degree v - 1 := by
    dsimp [Nv']
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu_in_nv),
      Finset.card_singleton, G.card_neighborFinset_eq_degree]
  have hNv'_mem_S : ∀ w ∈ Nv', w ≠ u ∧ w ≠ v := fun w hw ↦
    ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw).2,
      ((G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw).1).ne.symm⟩
  let S_tilde : Set (Fin N) := {x : Fin N | x ≠ u ∧ x ≠ v}
  set G_tilde : SimpleGraph S_tilde := G.induce S_tilde
  let embT : S_tilde ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard_T : Fintype.card S_tilde = N - 2 := by
    rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)
      (by intro x; simp [S_tilde, and_comm]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hnb_map_T : ∀ w : S_tilde,
      (G_tilde.neighborFinset w).map embT = (G.neighborFinset w.1).erase v := fun w ↦ by
    rw [map_val_neighborFinset_induce G (fun x ↦ x ≠ u ∧ x ≠ v) w]
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hz, _, hzv⟩ ↦ ⟨hzv, hz⟩,
      fun ⟨hzv, hz⟩ ↦ ⟨hz, fun (hzu : z = u) ↦ hu_not_in_nw w.1 w.2.2 (hzu ▸ hz), hzv⟩⟩
  have hdeg_T_nv : ∀ w : S_tilde, w.1 ∈ Nv' → G_tilde.degree w = G.degree w.1 - 1 :=
    fun w hw ↦ by
      have hvw : v ∈ G.neighborFinset w.1 :=
        (G.mem_neighborFinset w.1 v).mpr
          ((G.mem_neighborFinset v w.1).mp (Finset.mem_sdiff.mp hw).1).symm
      rw [← G_tilde.card_neighborFinset_eq_degree, ← Finset.card_map embT, hnb_map_T w,
        Finset.card_erase_of_mem hvw, G.card_neighborFinset_eq_degree]
  have hdeg_T_rest : ∀ w : S_tilde, w.1 ∉ Nv' → G_tilde.degree w = G.degree w.1 :=
    fun w hw ↦ by
      have hvnw : v ∉ G.neighborFinset w.1 := fun hv_in ↦
        hw (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w.1).mpr
          ((G.mem_neighborFinset w.1 v).mp hv_in).symm, Finset.notMem_singleton.mpr w.2.1⟩)
      rw [← G_tilde.card_neighborFinset_eq_degree, ← Finset.card_map embT, hnb_map_T w,
        Finset.erase_eq_of_notMem hvnw, G.card_neighborFinset_eq_degree]
  have hdeg_T_pos : ∀ w : S_tilde, 0 < G_tilde.degree w := fun w ↦ by
    by_cases hw : w.1 ∈ Nv'
    · rw [hdeg_T_nv w hw]; have := htwin w.1 hw; omega
    · rw [hdeg_T_rest w hw]; exact hdeg_G_pos w.1
  have hNv'_pos : 0 < #Nv' := by omega
  obtain ⟨w_init, hw_init⟩ := Finset.card_pos.mp hNv'_pos
  have : Nonempty S_tilde := ⟨⟨w_init, hNv'_mem_S w_init hw_init⟩⟩
  have hcomp_card_ge2 : ∀ c : G_tilde.ConnectedComponent, 2 ≤ Fintype.card c.supp := fun c ↦ by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hx_pos : 0 < #(G_tilde.neighborFinset x) := by
      rw [G_tilde.card_neighborFinset_eq_degree]; exact hdeg_T_pos x
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hx_pos
    have hxy_adj : G_tilde.Adj x y := (G_tilde.mem_neighborFinset x y).mp hy_mem
    have hy : y ∈ c.supp := (c.mem_supp_congr_adj hxy_adj).mp hx
    have hne : (⟨x, hx⟩ : c.supp) ≠ ⟨y, hy⟩ := fun h ↦ hxy_adj.ne (congrArg Subtype.val h)
    have : Nontrivial c.supp := ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩⟩
    exact Fintype.one_lt_card
  have hcomp_meets_Nv' : ∀ c : G_tilde.ConnectedComponent,
      ∃ w ∈ Nv', ∃ hw : w ≠ u ∧ w ≠ v, (⟨w, hw⟩ : S_tilde) ∈ c.supp := fun c ↦ by
    obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
    let S_hat : Set (Fin N) := {x : Fin N | x ≠ u}
    set G_hat : SimpleGraph S_hat := G.induce S_hat
    have hconn_hat : G_hat.Connected := connected_induce_ne_of_leaf hG huv hnu
    obtain ⟨r⟩ := hconn_hat.preconnected ⟨x₀.1, x₀.2.1⟩ ⟨v, huv.symm⟩
    have hwalk : ∀ {a b : S_hat} (p : G_hat.Walk a b),
        b = ⟨v, huv.symm⟩ → ∀ ha : a.1 ≠ v, (⟨a.1, a.2, ha⟩ : S_tilde) ∈ c.supp →
        ∃ w ∈ Nv', ∃ hw : w ≠ u ∧ w ≠ v, (⟨w, hw⟩ : S_tilde) ∈ c.supp := by
      intro a b p hb_eq ha ha_mem
      induction p with
      | nil => exact absurd (congrArg Subtype.val hb_eq) ha
      | @cons a b _ hadj _ ih =>
        by_cases hbv : b.1 = v
        · have hva : G.Adj v a.1 := hbv ▸ hadj.symm
          have ha_Nv' : a.1 ∈ Nv' := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset v a.1).mpr hva, Finset.notMem_singleton.mpr a.2⟩
          exact ⟨a.1, ha_Nv', ⟨a.2, ha⟩, ha_mem⟩
        · have hadj_T : G_tilde.Adj ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hbv⟩ := hadj
          exact ih hb_eq hbv ((c.mem_supp_congr_adj hadj_T).mp ha_mem)
    exact hwalk r rfl x₀.2.2 hx₀
  by_cases hgap_T_le : (normLapGapFromOne G_tilde) ≤ 1 / 2
  · let W_all : Finset (Fin N) := (Finset.univ.erase u).erase v
    let Rest : Finset (Fin N) := W_all \ Nv'
    have hNv'_sub_W : Nv' ⊆ W_all := fun w hw ↦ by
      obtain ⟨hwu, hwv⟩ := hNv'_mem_S w hw
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
    have hW_union : W_all = Nv' ∪ Rest := (Finset.union_sdiff_of_subset hNv'_sub_W).symm
    have hW_disj : Disjoint Nv' Rest := Finset.disjoint_sdiff
    have hvanish_and_eq : ∀ (f₀ : S_tilde → ℝ) (μ : ℝ),
        μ ^ 2 ≤ 1 / 4 →
        (∀ w : S_tilde, ∑ x ∈ G_tilde.neighborFinset w, f₀ x = μ * (G_tilde.degree w : ℝ) * f₀ w) →
        (∀ w (hw : w ∈ Nv'), f₀ ⟨w, hNv'_mem_S w hw⟩ = 0) ∧ (f₀ ≠ 0 → μ ^ 2 = 1 / 4) := by
      intro f₀ μ hμ_le heig_T
      let g₀ : Fin N → ℝ := fun z ↦ if hz : z ≠ u ∧ z ≠ v then f₀ ⟨z, hz⟩ else 0
      have hg₀_eq : ∀ w : S_tilde, g₀ w.1 = f₀ w := fun w ↦ by
        have hw1 : w.1 ≠ u := w.2.1
        have hw2 : w.1 ≠ v := w.2.2
        simp only [g₀, ne_eq, hw1, hw2, not_false_eq_true, and_self, ↓reduceDIte]
      let s_nv : ℝ := ∑ w ∈ Nv', g₀ w
      let f : Fin N → ℝ := fun z ↦ if z = u then -s_nv else if z = v then 0 else g₀ z
      have hfu : f u = -s_nv := by simp [f]
      have hfv : f v = 0 := by simp [f, huv.symm]
      have hf_T : ∀ w : S_tilde, f w.1 = f₀ w := fun w ↦ by
        have hw1 : w.1 ≠ u := w.2.1
        have hw2 : w.1 ≠ v := w.2.2
        simp only [f, hw1, hw2, ↓reduceIte, hg₀_eq w]
      have hle_f := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN_card
        hgap f
      have hpart_univ : ∀ h : Fin N → ℝ,
          ∑ z : Fin N, h z = h u + (h v + (∑ w ∈ Nv', h w + ∑ w ∈ Rest, h w)) := fun h ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        change h u + (h v + ∑ w ∈ W_all, h w) = _
        rw [hW_union, Finset.sum_union hW_disj]
      have hden_f : (normLapGapDen G) f =
          s_nv ^ 2 + ∑ w ∈ Nv', (G.degree w : ℝ) * g₀ w ^ 2 +
            ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 := by
        rw [(normLapGapDen_apply G), hpart_univ, hdu, hfu, hfv]
        have hs1 : ∑ w ∈ Nv', (G.degree w : ℝ) * f w ^ 2 =
            ∑ w ∈ Nv', (G.degree w : ℝ) * g₀ w ^ 2 := Finset.sum_congr rfl fun w hw ↦ by
          obtain ⟨hwu, hwv⟩ := hNv'_mem_S w hw
          simp [f, hwu, hwv]
        have hs2 : ∑ w ∈ Rest, (G.degree w : ℝ) * f w ^ 2 =
            ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 := Finset.sum_congr rfl fun w hw ↦ by
          have hwW := (Finset.mem_sdiff.mp hw).1
          have hwv : w ≠ v := (Finset.mem_erase.mp hwW).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).1
          simp [f, hwu, hwv]
        rw [hs1, hs2]; push_cast; ring
      have hnum_f : (normLapGapNum G) f =
          ∑ w ∈ Nv', (G.degree w : ℝ)⁻¹ * (μ * ((G.degree w : ℝ) - 1) * g₀ w) ^ 2 +
            μ ^ 2 * ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 := by
        rw [(normLapGapNum_apply G), hpart_univ]
        have htu : (G.degree u : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset u, f x) ^ 2 = 0 := by
          rw [hnu, Finset.sum_singleton, hfv]; ring
        have htv : (G.degree v : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset v, f x) ^ 2 = 0 := by
          have hnv_eq : G.neighborFinset v = insert u Nv' := by
            ext z; simp only [Nv', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun hz ↦ by by_cases hzu : z = u <;> [exact Or.inl hzu; exact Or.inr ⟨hz, hzu⟩],
              fun h ↦ h.elim (fun hzu ↦ hzu ▸ hu_in_nv) And.left⟩
          have hu_not_Nv' : u ∉ Nv' :=
            fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
          rw [hnv_eq, Finset.sum_insert hu_not_Nv', hfu]
          have hsum_nv' : ∑ x ∈ Nv', f x = s_nv := Finset.sum_congr rfl fun w hw ↦ by
            obtain ⟨hwu, hwv⟩ := hNv'_mem_S w hw
            simp [f, hwu, hwv]
          rw [hsum_nv']; ring
        have htNv' : ∑ w ∈ Nv', (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, f x) ^ 2 =
            ∑ w ∈ Nv', (G.degree w : ℝ)⁻¹ * (μ * ((G.degree w : ℝ) - 1) * g₀ w) ^ 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          let wT : S_tilde := ⟨w, hNv'_mem_S w hw⟩
          have hvw_in : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr
            ((G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw).1).symm
          have hsum_w : ∑ x ∈ G.neighborFinset w, f x =
              μ * ((G.degree w : ℝ) - 1) * g₀ w := by
            rw [← Finset.add_sum_erase _ _ hvw_in, hfv, zero_add, ← hnb_map_T wT, Finset.sum_map]
            have hs : ∑ x ∈ G_tilde.neighborFinset wT, f (embT x) =
                ∑ x ∈ G_tilde.neighborFinset wT, f₀ x :=
              Finset.sum_congr rfl fun x _ ↦ hf_T x
            have hdw2 := htwin w hw
            have hdw_ge1 : 1 ≤ G.degree w := by omega
            have hdw1 : (G_tilde.degree wT : ℝ) = (G.degree w : ℝ) - 1 := by
              rw [hdeg_T_nv wT hw, Nat.cast_sub hdw_ge1, Nat.cast_one]
            rw [hs, heig_T wT, hdw1, ← hg₀_eq wT]
          rw [hsum_w]
        have htRest : ∑ w ∈ Rest, (G.degree w : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset w, f x) ^ 2 =
            μ ^ 2 * ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          obtain ⟨hwW, hwnNv'⟩ := Finset.mem_sdiff.mp hw
          have hwv : w ≠ v := (Finset.mem_erase.mp hwW).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).1
          let wT : S_tilde := ⟨w, hwu, hwv⟩
          have hvnw : v ∉ G.neighborFinset w := fun hv_in ↦
            hwnNv' (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr
              ((G.mem_neighborFinset w v).mp hv_in).symm, Finset.notMem_singleton.mpr hwu⟩)
          have hnw_eq : G.neighborFinset w = (G_tilde.neighborFinset wT).map embT := by
            rw [hnb_map_T wT, Finset.erase_eq_of_notMem hvnw]
          have hsum_w : ∑ x ∈ G.neighborFinset w, f x = μ * (G.degree w : ℝ) * g₀ w := by
            rw [hnw_eq, Finset.sum_map]
            have hs : ∑ x ∈ G_tilde.neighborFinset wT, f (embT x) =
                ∑ x ∈ G_tilde.neighborFinset wT, f₀ x :=
              Finset.sum_congr rfl fun x _ ↦ hf_T x
            rw [hs, heig_T wT, hdeg_T_rest wT hwnNv', ← hg₀_eq wT]
          have hd_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (hdeg_G_pos w)
          rw [hsum_w]
          field_simp [hd_pos.ne']
        rw [htu, htv, htNv', htRest]; ring
      rw [hden_f, hnum_f] at hle_f
      have hterm_Nv'_pos : ∀ w ∈ Nv',
          ((2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ))) * g₀ w ^ 2 ≤
            (1 / 4 : ℝ) * ((G.degree w : ℝ) * g₀ w ^ 2) -
              (G.degree w : ℝ)⁻¹ * (μ * ((G.degree w : ℝ) - 1) * g₀ w) ^ 2 := fun w hw ↦ by
        have hd_ge2 : (2 : ℝ) ≤ G.degree w := by exact_mod_cast htwin w hw
        have hd_pos : (0 : ℝ) < G.degree w := by linarith
        have hμ_bound : μ ^ 2 * ((G.degree w : ℝ) - 1) ^ 2 * g₀ w ^ 2 ≤
            (1 / 4 : ℝ) * ((G.degree w : ℝ) - 1) ^ 2 * g₀ w ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)) (sq_nonneg _)
        have hdiv := mul_le_mul_of_nonneg_left hμ_bound (inv_nonneg.mpr hd_pos.le)
        have hid : (1 / 4 : ℝ) * ((G.degree w : ℝ) * g₀ w ^ 2) -
            (G.degree w : ℝ)⁻¹ * ((1 / 4 : ℝ) * ((G.degree w : ℝ) - 1) ^ 2 * g₀ w ^ 2) =
              ((2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ))) * g₀ w ^ 2 := by
          field_simp [hd_pos.ne']; ring
        have hrew : (G.degree w : ℝ)⁻¹ * (μ * ((G.degree w : ℝ) - 1) * g₀ w) ^ 2 =
            (G.degree w : ℝ)⁻¹ * (μ ^ 2 * ((G.degree w : ℝ) - 1) ^ 2 * g₀ w ^ 2) := by ring
        linarith
      have hsum_diff : ∑ w ∈ Nv',
          (((2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ))) * g₀ w ^ 2) ≤
            ∑ w ∈ Nv', ((1 / 4 : ℝ) * ((G.degree w : ℝ) * g₀ w ^ 2) -
              (G.degree w : ℝ)⁻¹ * (μ * ((G.degree w : ℝ) - 1) * g₀ w) ^ 2) :=
        Finset.sum_le_sum hterm_Nv'_pos
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_diff
      have hrest_nn : 0 ≤ (1 / 4 - μ ^ 2) * ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hsq_nn : 0 ≤ (1 / 4 : ℝ) * s_nv ^ 2 := by positivity
      have hNv'_sum_zero : ∑ w ∈ Nv',
          (((2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ))) * g₀ w ^ 2) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun w hw ↦ by
          have hd_ge2 : (2 : ℝ) ≤ G.degree w := by exact_mod_cast htwin w hw
          exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      have hNv'_each_zero : ∀ w (hw : w ∈ Nv'), f₀ ⟨w, hNv'_mem_S w hw⟩ = 0 := by
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Nv')
          (f := fun w ↦ ((2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ))) * g₀ w ^ 2)
          (fun w hw ↦ by
            have hd_ge2 : (2 : ℝ) ≤ G.degree w := by exact_mod_cast htwin w hw
            exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _))).mp
          hNv'_sum_zero
        intro w hw
        have hw0 := hz w hw
        have hd_ge2 : (2 : ℝ) ≤ G.degree w := by exact_mod_cast htwin w hw
        have hcoef_pos : 0 < (2 * (G.degree w : ℝ) - 1) / (4 * (G.degree w : ℝ)) :=
          div_pos (by linarith) (by linarith)
        have hg0 : g₀ w = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hw0).resolve_left hcoef_pos.ne')
        rwa [hg₀_eq ⟨w, hNv'_mem_S w hw⟩] at hg0
      refine ⟨hNv'_each_zero, fun hf₀_ne ↦ ?_⟩
      obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hf₀_ne
      rw [Pi.zero_apply] at hw₀
      have hw₀_not_Nv' : w₀.1 ∉ Nv' := fun hm ↦ hw₀ (by
        have heq : w₀ = ⟨w₀.1, hNv'_mem_S w₀.1 hm⟩ := rfl
        rw [heq]; exact hNv'_each_zero w₀.1 hm)
      have hw₀_Rest : w₀.1 ∈ Rest := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨w₀.2.2, Finset.mem_erase.mpr ⟨w₀.2.1, Finset.mem_univ w₀.1⟩⟩,
          hw₀_not_Nv'⟩
      have hRest_pos : 0 < ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨w₀.1, hw₀_Rest, by
          rw [hg₀_eq w₀]
          exact mul_pos (Nat.cast_pos.mpr (hdeg_G_pos w₀.1)) (sq_pos_of_ne_zero hw₀)⟩
      have hprod_le : (1 / 4 - μ ^ 2) * ∑ w ∈ Rest, (G.degree w : ℝ) * g₀ w ^ 2 ≤ 0 := by linarith
      nlinarith
    obtain ⟨f₀, μ₀, hf₀, hμ₀_abs, _, heig₀⟩ := exists_eigenfunction_normLapGapFromOne hdeg_T_pos
    have hμ₀_sq : μ₀ ^ 2 = (normLapGapFromOne G_tilde) ^ 2 := by rw [← sq_abs μ₀, hμ₀_abs]
    have hμ₀_le : μ₀ ^ 2 ≤ 1 / 4 := by
      rw [hμ₀_sq]
      have hnn := (normLapGapFromOne_nonneg G_tilde)
      nlinarith
    have hμ₀_eq : μ₀ ^ 2 = 1 / 4 := (hvanish_and_eq f₀ μ₀ hμ₀_le heig₀).2 hf₀
    have hgap_T_eq : (normLapGapFromOne G_tilde) = 1 / 2 := by
      have hnn := (normLapGapFromOne_nonneg G_tilde)
      rw [hμ₀_sq] at hμ₀_eq
      nlinarith
    have hinf_c := (normLapGapFromOne_eq_inf'_connectedComponent G_tilde)
    rw [hgap_T_eq] at hinf_c
    obtain ⟨c, _, hc_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun c : G_tilde.ConnectedComponent ↦ normLapGapFromOne (G_tilde.induce c.supp))
    have hgap_c : normLapGapFromOne (G_tilde.induce c.supp) = 1 / 2 := hc_eq.symm.trans hinf_c.symm
    set H_c : SimpleGraph c.supp := G_tilde.induce c.supp
    have hconn_c : H_c.Connected := connected_induce_supp c
    have hcard_c_ge2 : 2 ≤ Fintype.card c.supp := hcomp_card_ge2 c
    have hcard_c_ne2 : Fintype.card c.supp ≠ 2 := fun hc2 ↦ by
      have h1 := normLapGapFromOne_eq_one_of_connected_card_two hconn_c hc2
      change (normLapGapFromOne H_c) = 1 at h1
      linarith
    have hcard_c_ge3 : 3 ≤ Fintype.card c.supp := by omega
    have hcard_c_lt : Fintype.card c.supp < N := by
      have hle_T : Fintype.card c.supp ≤ Fintype.card S_tilde := Fintype.card_subtype_le _
      omega
    let mc : ℕ := Fintype.card c.supp
    let ec : c.supp ≃ Fin mc := Fintype.equivFin c.supp
    let Kc : SimpleGraph (Fin mc) := reindexGraph ec H_c
    let isoKc : H_c ≃g Kc := reindexIso ec H_c
    have hconn_Kc : Kc.Connected := isoKc.connected_iff.mp hconn_c
    have hgap_Kc : (normLapGapFromOne Kc) = 1 / 2 := (Iso.normLapGapFromOne_eq isoKc).symm.trans
      hgap_c
    let embC : c.supp ↪ S_tilde := ⟨Subtype.val, Subtype.val_injective⟩
    have hnb_map_c : ∀ y : c.supp,
        (H_c.neighborFinset y).map embC = G_tilde.neighborFinset y.1 := fun y ↦ by
      have hmap := map_val_neighborFinset_induce G_tilde (· ∈ c.supp) y
      have hfil : (G_tilde.neighborFinset y.1).filter (· ∈ c.supp) = G_tilde.neighborFinset y.1 :=
        Finset.filter_true_of_mem fun z hz ↦
          (c.mem_supp_congr_adj ((G_tilde.mem_neighborFinset y.1 z).mp hz)).mp y.2
      exact hmap.trans hfil
    have hdeg_Hc : ∀ y : c.supp, H_c.degree y = G_tilde.degree y.1 := fun y ↦ by
      rw [← H_c.card_neighborFinset_eq_degree, ← Finset.card_map embC, hnb_map_c y,
        G_tilde.card_neighborFinset_eq_degree]
    have hdeg_Hc_pos : ∀ y : c.supp, 0 < H_c.degree y := fun y ↦
      hdeg_Hc y ▸ hdeg_T_pos y.1
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    have hmin_Kc_ge1 : 1 ≤ Kc.minDegree := by
      rw [← iso_minDegree_eq' isoKc]
      exact le_minDegree_of_forall_le_degree _ 1 fun y ↦ hdeg_Hc_pos y
    have hmin_Kc_le2 : Kc.minDegree ≤ 2 := by
      by_contra! hmin3
      have hlt := (Connected.normLapGapFromOne_lt_half_of_three_le_minDegree hconn_Kc)
        (by simp; omega) hmin3
      linarith
    have hopt_Hc : (IsPetalGraph H_c) ∨ (IsBipartiteBookGraph H_c) := by
      rcases (show Kc.minDegree = 1 ∨ Kc.minDegree = 2 by omega) with hm1 | hm2
      · by_cases hKP4 : Nonempty (Kc ≃g pathGraph 4)
        · obtain ⟨eP4⟩ := hKP4
          exact Or.inr ((Iso.isBipartiteBookGraph_iff (isoKc.trans eP4)).mpr
            isBipartiteBookGraph_pathGraph_four)
        · exfalso
          have hlt := ih mc hcard_c_lt Kc hconn_Kc hcard_c_ge3 hm1 hKP4
          linarith
      · rcases hd2 Kc hconn_Kc hcard_c_ge3 hm2 hgap_Kc with hp | hb
        · exact Or.inl ((Iso.isPetalGraph_iff isoKc).mpr hp)
        · exact Or.inr ((Iso.isBipartiteBookGraph_iff isoKc).mpr hb)
    have hex_nz : ∃ hc_fn : c.supp → ℝ, (∀ y : c.supp, hc_fn y ≠ 0) ∧
        H_c.rwNormLap hc_fn = (3 / 2 : ℝ) • hc_fn :=
      hopt_Hc.elim IsPetalGraph.exists_nowhere_zero_rwNormLap_three_halves
        IsBipartiteBookGraph.exists_nowhere_zero_rwNormLap_three_halves
    obtain ⟨hc_fn, hnz, heig_hc⟩ := hex_nz
    let fc : S_tilde → ℝ := fun w ↦ if hw : w ∈ c.supp then hc_fn ⟨w, hw⟩ else 0
    have heig_fc : ∀ w : S_tilde,
        ∑ x ∈ G_tilde.neighborFinset w, fc x = (-1 / 2 : ℝ) * (G_tilde.degree w : ℝ) * fc w := by
      intro w
      by_cases hw : w ∈ c.supp
      · let wy : c.supp := ⟨w, hw⟩
        have hfc_w : fc w = hc_fn wy := by simp [fc, hw, wy]
        rw [← hnb_map_c wy, Finset.sum_map]
        have hs : ∑ x ∈ H_c.neighborFinset wy, fc (embC x) =
            ∑ x ∈ H_c.neighborFinset wy, hc_fn x :=
          Finset.sum_congr rfl fun x _ ↦ by
            have hx : x.1 ∈ c.supp := x.2
            simp [fc, embC, hx]
        rw [hs, rwNormLap_three_halves_sum_neighborFinset hdeg_Hc_pos heig_hc wy,
          hdeg_Hc wy, ← hfc_w]
      · have hfc_w : fc w = 0 := by simp [fc, hw]
        rw [hfc_w, mul_zero]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxc : x ∉ c.supp := fun h_in ↦
          hw ((c.mem_supp_congr_adj ((G_tilde.mem_neighborFinset w x).mp hx)).mpr h_in)
        simp [fc, hxc]
    have hvan_fc := (hvanish_and_eq fc (-1 / 2) (by norm_num) heig_fc).1
    obtain ⟨w₁, hw₁_Nv', hw₁_S, hw₁_c⟩ := hcomp_meets_Nv' c
    have hzero_w₁ := hvan_fc w₁ hw₁_Nv'
    have hfc_w₁ : fc ⟨w₁, hw₁_S⟩ = hc_fn ⟨⟨w₁, hw₁_S⟩, hw₁_c⟩ := by simp [fc, hw₁_c]
    exact hnz ⟨⟨w₁, hw₁_S⟩, hw₁_c⟩ (hfc_w₁ ▸ hzero_w₁)
  · push Not at hgap_T_le
    have hcomp_card_eq2 : ∀ c : G_tilde.ConnectedComponent, Fintype.card c.supp = 2 := fun c ↦ by
      have hge2 := hcomp_card_ge2 c
      have hinf_c := (normLapGapFromOne_eq_inf'_connectedComponent G_tilde)
      have hle_c : (normLapGapFromOne G_tilde) ≤ normLapGapFromOne (G_tilde.induce c.supp) := by
        rw [hinf_c]; exact Finset.inf'_le _ (Finset.mem_univ c)
      have hgt_c : 1 / 2 < normLapGapFromOne (G_tilde.induce c.supp) := hgap_T_le.trans_le hle_c
      have hlt3 : Fintype.card c.supp < 3 := by
        by_contra! hge3
        linarith [Connected.normLapGapFromOne_le_half (connected_induce_supp c) hge3]
      omega
    rcases hdv with hdv2 | hdv3
    · have hNv'1 : #Nv' = 1 := by omega
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hNv'1
      have hw₀_Nv' : w₀ ∈ Nv' := hw₀_eq ▸ Finset.mem_singleton_self w₀
      let w₀T : S_tilde := ⟨w₀, hNv'_mem_S w₀ hw₀_Nv'⟩
      let c₀ : G_tilde.ConnectedComponent := G_tilde.connectedComponentMk w₀T
      have hsub_comp : Subsingleton G_tilde.ConnectedComponent := ⟨fun c₁ c₂ ↦ by
        obtain ⟨x₁, hx₁_Nv', hx₁_S, hx₁_c⟩ := hcomp_meets_Nv' c₁
        obtain ⟨x₂, hx₂_Nv', hx₂_S, hx₂_c⟩ := hcomp_meets_Nv' c₂
        have hx₁_eq : x₁ = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hx₁_Nv')
        have hx₂_eq : x₂ = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hx₂_Nv')
        have hT₁ : (⟨x₁, hx₁_S⟩ : S_tilde) = w₀T := Subtype.ext hx₁_eq
        have hT₂ : (⟨x₂, hx₂_S⟩ : S_tilde) = w₀T := Subtype.ext hx₂_eq
        have hc1 : c₁ = c₀ := ((c₁.mem_supp_iff w₀T).mp (hT₁ ▸ hx₁_c)).symm
        have hc2 : c₂ = c₀ := ((c₂.mem_supp_iff w₀T).mp (hT₂ ▸ hx₂_c)).symm
        exact hc1.trans hc2.symm⟩
      have hcard_c₀ : Fintype.card c₀.supp = 2 := hcomp_card_eq2 c₀
      have hS_eq_c₀ : ∀ y : S_tilde, y ∈ c₀.supp := fun y ↦
        (c₀.mem_supp_iff y).mpr (Subsingleton.elim _ _)
      have hcard_T2 : Fintype.card S_tilde = 2 := by
        rw [← hcard_c₀]
        exact Fintype.card_congr
          { toFun := fun y ↦ ⟨y, hS_eq_c₀ y⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hN4_eq : N = 4 := by omega
      have hdeg_T_le1 : ∀ y : S_tilde, G_tilde.degree y ≤ 1 := fun y ↦ by
        have hlt := G_tilde.degree_lt_card_verts y
        omega
      have hdeg_all_le2 : ∀ x : Fin N, G.degree x ≤ 2 := fun x ↦ by
        by_cases hxu : x = u
        · rw [hxu, hdu]; decide
        · by_cases hxv : x = v
          · rw [hxv, hdv2]
          · let xT : S_tilde := ⟨x, hxu, hxv⟩
            have hdT := hdeg_T_le1 xT
            by_cases hx_Nv' : x ∈ Nv'
            · have h1 : G_tilde.degree xT = G.degree x - 1 := hdeg_T_nv xT hx_Nv'
              have h2 : 1 ≤ G.degree x := hdeg_G_pos x
              omega
            · have h1 : G_tilde.degree xT = G.degree x := hdeg_T_rest xT hx_Nv'
              omega
      obtain ⟨eP⟩ := (Connected.nonempty_iso_pathGraph_of_forall_degree_le_two hG) hdeg_all_le2
        ⟨u, hdu⟩
      rw [Fintype.card_fin] at eP
      subst hN4_eq
      exact hP4 ⟨eP⟩
    · have hNv'2 : #Nv' = 2 := by omega
      obtain ⟨w₁, w₂, hw₁₂, hNv'_pair⟩ := Finset.card_eq_two.mp hNv'2
      have hw₁_Nv' : w₁ ∈ Nv' := hNv'_pair ▸ Finset.mem_insert_self w₁ {w₂}
      have hw₂_Nv' : w₂ ∈ Nv' := hNv'_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
      let w₁T : S_tilde := ⟨w₁, hNv'_mem_S w₁ hw₁_Nv'⟩
      let w₂T : S_tilde := ⟨w₂, hNv'_mem_S w₂ hw₂_Nv'⟩
      let c₁ : G_tilde.ConnectedComponent := G_tilde.connectedComponentMk w₁T
      let c₂ : G_tilde.ConnectedComponent := G_tilde.connectedComponentMk w₂T
      have hcomp_c1_or_c2 : ∀ c : G_tilde.ConnectedComponent, c = c₁ ∨ c = c₂ := fun c ↦ by
        obtain ⟨x, hx_Nv', hx_S, hx_c⟩ := hcomp_meets_Nv' c
        rcases Finset.mem_insert.mp (hNv'_pair ▸ hx_Nv') with hx1 | hx2'
        · have hT : (⟨x, hx_S⟩ : S_tilde) = w₁T := Subtype.ext hx1
          exact Or.inl ((c.mem_supp_iff w₁T).mp (hT ▸ hx_c)).symm
        · have hx2 : x = w₂ := Finset.mem_singleton.mp hx2'
          have hT : (⟨x, hx_S⟩ : S_tilde) = w₂T := Subtype.ext hx2
          exact Or.inr ((c.mem_supp_iff w₂T).mp (hT ▸ hx_c)).symm
      have hnv_eq : G.neighborFinset v = {u, w₁, w₂} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · have hz_Nv' : z ∈ Nv' := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzu⟩
            rw [hNv'_pair, Finset.mem_insert, Finset.mem_singleton] at hz_Nv'
            exact Or.inr hz_Nv'
        · rintro (rfl | rfl | rfl)
          · exact hu_in_nv
          · exact (Finset.mem_sdiff.mp hw₁_Nv').1
          · exact (Finset.mem_sdiff.mp hw₂_Nv').1
      by_cases hc_eq : c₁ = c₂
      · have hall_c₁ : ∀ y : S_tilde, y ∈ c₁.supp := fun y ↦ by
          rcases hcomp_c1_or_c2 (G_tilde.connectedComponentMk y) with h1 | h2
          · exact (c₁.mem_supp_iff y).mpr h1
          · exact (c₁.mem_supp_iff y).mpr (h2.trans hc_eq.symm)
        have hcard_T2 : Fintype.card S_tilde = 2 := by
          rw [← hcomp_card_eq2 c₁]
          exact Fintype.card_congr
            { toFun := fun y ↦ ⟨y, hall_c₁ y⟩
              invFun := Subtype.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hN4_eq : N = 4 := by omega
        have hw₁₂T_ne : w₁T ≠ w₂T := fun h ↦ hw₁₂ (congrArg Subtype.val h)
        have huniv_T : ({w₁T, w₂T} : Finset S_tilde) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hcard_T2, Finset.card_pair hw₁₂T_ne])
        have hadj_12_T : G_tilde.Adj w₁T w₂T := by
          have hpos1 : 0 < #(G_tilde.neighborFinset w₁T) := by
            rw [G_tilde.card_neighborFinset_eq_degree]; exact hdeg_T_pos w₁T
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos1
          have hadj_y : G_tilde.Adj w₁T y := (G_tilde.mem_neighborFinset _ _).mp hy
          have hy_mem : y ∈ ({w₁T, w₂T} : Finset S_tilde) := huniv_T.symm ▸ Finset.mem_univ y
          rcases Finset.mem_insert.mp hy_mem with hy1 | hy2
          · exact absurd hy1 hadj_y.ne.symm
          · exact Finset.mem_singleton.mp hy2 ▸ hadj_y
        have hdeg_T_le1 : ∀ y : S_tilde, G_tilde.degree y ≤ 1 := fun y ↦ by
          have := G_tilde.degree_lt_card_verts y; omega
        have hdw₁ : G.degree w₁ = 2 := by
          have h1 : G_tilde.degree w₁T = G.degree w₁ - 1 := hdeg_T_nv w₁T hw₁_Nv'
          have h2 := hdeg_T_pos w₁T
          have h3 := hdeg_T_le1 w₁T
          have h4 := htwin w₁ hw₁_Nv'
          omega
        have hdw₂ : G.degree w₂ = 2 := by
          have h1 : G_tilde.degree w₂T = G.degree w₂ - 1 := hdeg_T_nv w₂T hw₂_Nv'
          have h2 := hdeg_T_pos w₂T
          have h3 := hdeg_T_le1 w₂T
          have h4 := htwin w₂ hw₂_Nv'
          omega
        have hnw₁ : G.neighborFinset w₁ = {v, w₂} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
          · rcases Finset.mem_insert.mp hz with hzv | hz2
            · exact hzv ▸ (G.mem_neighborFinset w₁ v).mpr
                ((G.mem_neighborFinset v w₁).mp (Finset.mem_sdiff.mp hw₁_Nv').1).symm
            · exact Finset.mem_singleton.mp hz2 ▸ (G.mem_neighborFinset w₁ w₂).mpr hadj_12_T
          · rw [G.card_neighborFinset_eq_degree, hdw₁, Finset.card_pair w₂T.2.2.symm]
        have hnw₂ : G.neighborFinset w₂ = {v, w₁} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
          · rcases Finset.mem_insert.mp hz with hzv | hz1
            · exact hzv ▸ (G.mem_neighborFinset w₂ v).mpr
                ((G.mem_neighborFinset v w₂).mp (Finset.mem_sdiff.mp hw₂_Nv').1).symm
            · exact Finset.mem_singleton.mp hz1 ▸ (G.mem_neighborFinset w₂ w₁).mpr hadj_12_T.symm
          · rw [G.card_neighborFinset_eq_degree, hdw₂, Finset.card_pair w₁T.2.2.symm]
        have hw₁u : w₁ ≠ u := w₁T.2.1
        have hw₂u : w₂ ≠ u := w₂T.2.1
        have hw₁v : w₁ ≠ v := w₁T.2.2
        have hw₂v : w₂ ≠ v := w₂T.2.2
        have huniv_4 : ({u, v, w₁, w₂} : Finset (Fin N)) = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          have hpair : #({v, w₁, w₂} : Finset (Fin N)) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hw₁v.symm, hw₂v.symm]),
              Finset.card_pair hw₁₂]
          have h4 : #({u, v, w₁, w₂} : Finset (Fin N)) = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, hw₁u.symm, hw₂u.symm]), hpair]
          rw [Finset.card_univ, Fintype.card_fin, h4]
          omega
        let fpaw : Fin N → ℝ := fun x ↦ if x = u then -2 else if x = v then 0 else 1
        have hle_paw := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG)
          hN_card hgap fpaw
        have hfpaw_u : fpaw u = -2 := by simp [fpaw]
        have hfpaw_v : fpaw v = 0 := by simp [fpaw, huv.symm]
        have hfpaw_w₁ : fpaw w₁ = 1 := by simp [fpaw, hw₁u, hw₁v]
        have hfpaw_w₂ : fpaw w₂ = 1 := by simp [fpaw, hw₂u, hw₂v]
        have hden_paw : (normLapGapDen G) fpaw = 8 := by
          rw [(normLapGapDen_apply G), ← huniv_4,
            Finset.sum_insert (by simp [huv, hw₁u.symm, hw₂u.symm]),
            Finset.sum_insert (by simp [hw₁v.symm, hw₂v.symm]),
            Finset.sum_pair hw₁₂, hdu, hdv3, hdw₁, hdw₂, hfpaw_u, hfpaw_v, hfpaw_w₁, hfpaw_w₂]
          norm_num
        have hnum_paw : (normLapGapNum G) fpaw = 1 := by
          rw [(normLapGapNum_apply G), ← huniv_4,
            Finset.sum_insert (by simp [huv, hw₁u.symm, hw₂u.symm]),
            Finset.sum_insert (by simp [hw₁v.symm, hw₂v.symm]),
            Finset.sum_pair hw₁₂, hdu, hnu, hdv3, hnv_eq, hdw₁, hnw₁, hdw₂, hnw₂,
            Finset.sum_singleton, Finset.sum_insert (by simp [hw₁u.symm, hw₂u.symm]),
            Finset.sum_pair hw₁₂, Finset.sum_pair hw₂v.symm, Finset.sum_pair hw₁v.symm,
            hfpaw_u, hfpaw_v, hfpaw_w₁, hfpaw_w₂]
          norm_num
        rw [hden_paw, hnum_paw] at hle_paw
        linarith
      · have hdisj_c12 : Disjoint c₁.supp c₂.supp :=
          Set.disjoint_left.mpr fun y hy1 hy2 ↦ hc_eq (((c₁.mem_supp_iff y).mp hy1).symm.trans
            ((c₂.mem_supp_iff y).mp hy2))
        have hex_partner : ∀ (wt : S_tilde) (ct : G_tilde.ConnectedComponent),
            ct = G_tilde.connectedComponentMk wt → wt.1 ∈ Nv' →
            (∀ y ∈ ct.supp, y.1 ∈ Nv' → y = wt) →
            ∃ zt : S_tilde, zt ∈ ct.supp ∧ zt ≠ wt ∧ zt.1 ∉ Nv' ∧
              G_tilde.Adj wt zt ∧ G.degree wt.1 = 2 ∧ G.degree zt.1 = 1 ∧
              G.neighborFinset wt.1 = {v, zt.1} ∧ G.neighborFinset zt.1 = {wt.1} := by
          intro wt ct hct_def hwt_Nv' huniq_Nv'
          have hwt_c : wt ∈ ct.supp := (ct.mem_supp_iff wt).mpr hct_def.symm
          have hpos_wt : 0 < #(G_tilde.neighborFinset wt) := by
            rw [G_tilde.card_neighborFinset_eq_degree]; exact hdeg_T_pos wt
          obtain ⟨zt, hzt_nb⟩ := Finset.card_pos.mp hpos_wt
          have hadj_wz : G_tilde.Adj wt zt := (G_tilde.mem_neighborFinset _ _).mp hzt_nb
          have hzt_c : zt ∈ ct.supp := (ct.mem_supp_congr_adj hadj_wz).mp hwt_c
          have hzt_ne : zt ≠ wt := hadj_wz.ne.symm
          have hzt_not_Nv' : zt.1 ∉ Nv' := fun hm ↦ hzt_ne (huniq_Nv' zt hzt_c hm)
          have hcard2 := hcomp_card_eq2 ct
          have hpair_ct : ({⟨wt, hwt_c⟩, ⟨zt, hzt_c⟩} : Finset ct.supp) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hcard2, Finset.card_pair
                (fun h ↦ hzt_ne.symm (congrArg Subtype.val h))])
          have hdeg_wt_T : G_tilde.degree wt = 1 := by
            refine le_antisymm ?_ (hdeg_T_pos wt)
            rw [← G_tilde.card_neighborFinset_eq_degree]
            refine (Finset.card_le_card fun y hy ↦ ?_).trans (Finset.card_singleton zt).le
            have hadj_y := (G_tilde.mem_neighborFinset _ _).mp hy
            have hy_mem : (⟨y, (ct.mem_supp_congr_adj hadj_y).mp hwt_c⟩ : ct.supp) ∈
                ({⟨wt, hwt_c⟩, ⟨zt, hzt_c⟩} : Finset ct.supp) := hpair_ct.symm ▸ Finset.mem_univ _
            rcases Finset.mem_insert.mp hy_mem with hyw | hyz
            · exact absurd (congrArg Subtype.val hyw) hadj_y.ne.symm
            · exact Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp hyz))
          have hdeg_zt_T : G_tilde.degree zt = 1 := by
            refine le_antisymm ?_ (hdeg_T_pos zt)
            rw [← G_tilde.card_neighborFinset_eq_degree]
            refine (Finset.card_le_card fun y hy ↦ ?_).trans (Finset.card_singleton wt).le
            have hadj_y := (G_tilde.mem_neighborFinset _ _).mp hy
            have hy_mem : (⟨y, (ct.mem_supp_congr_adj hadj_y).mp hzt_c⟩ : ct.supp) ∈
                ({⟨wt, hwt_c⟩, ⟨zt, hzt_c⟩} : Finset ct.supp) := hpair_ct.symm ▸ Finset.mem_univ _
            rcases Finset.mem_insert.mp hy_mem with hyw | hyz
            · exact Finset.mem_singleton.mpr (congrArg Subtype.val hyw)
            · exact absurd (congrArg Subtype.val (Finset.mem_singleton.mp hyz)) hadj_y.ne.symm
          have hdeg_wt_G : G.degree wt.1 = 2 := by
            have := hdeg_T_nv wt hwt_Nv'; have := htwin wt.1 hwt_Nv'; omega
          have hdeg_zt_G : G.degree zt.1 = 1 := by
            rw [← hdeg_T_rest zt hzt_not_Nv', hdeg_zt_T]
          have hn_zt : G.neighborFinset zt.1 = {wt.1} :=
            neighborFinset_eq_singleton_of_deg_one hdeg_zt_G hadj_wz.symm
          have hn_wt : G.neighborFinset wt.1 = {v, zt.1} := by
            refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
            · rcases Finset.mem_insert.mp hy with hyv | hyz
              · exact hyv ▸ (G.mem_neighborFinset wt.1 v).mpr
                  ((G.mem_neighborFinset v wt.1).mp (Finset.mem_sdiff.mp hwt_Nv').1).symm
              · exact Finset.mem_singleton.mp hyz ▸ (G.mem_neighborFinset wt.1 zt.1).mpr hadj_wz
            · rw [G.card_neighborFinset_eq_degree, hdeg_wt_G, Finset.card_pair zt.2.2.symm]
          exact ⟨zt, hzt_c, hzt_ne, hzt_not_Nv', hadj_wz, hdeg_wt_G, hdeg_zt_G, hn_wt, hn_zt⟩
        have huniq₁ : ∀ y ∈ c₁.supp, y.1 ∈ Nv' → y = w₁T := fun y hy_c hy_Nv' ↦ by
          rcases Finset.mem_insert.mp (hNv'_pair ▸ hy_Nv') with hy1 | hy2'
          · exact Subtype.ext hy1
          · exfalso
            have hy_eq2 : y = w₂T := Subtype.ext (Finset.mem_singleton.mp hy2')
            exact Set.disjoint_left.mp hdisj_c12 (hy_eq2 ▸ hy_c) ((c₂.mem_supp_iff w₂T).mpr rfl)
        have huniq₂ : ∀ y ∈ c₂.supp, y.1 ∈ Nv' → y = w₂T := fun y hy_c hy_Nv' ↦ by
          rcases Finset.mem_insert.mp (hNv'_pair ▸ hy_Nv') with hy1 | hy2'
          · exfalso
            have hy_eq1 : y = w₁T := Subtype.ext hy1
            exact Set.disjoint_left.mp hdisj_c12 ((c₁.mem_supp_iff w₁T).mpr rfl) (hy_eq1 ▸ hy_c)
          · exact Subtype.ext (Finset.mem_singleton.mp hy2')
        obtain ⟨z₁, hz₁_c, hz₁_ne_w₁, hz₁_not_Nv', _, hdw₁, hdz₁, hnw₁, hnz₁⟩ :=
          hex_partner w₁T c₁ rfl hw₁_Nv' huniq₁
        obtain ⟨z₂, hz₂_c, hz₂_ne_w₂, hz₂_not_Nv', _, hdw₂, hdz₂, hnw₂, hnz₂⟩ :=
          hex_partner w₂T c₂ rfl hw₂_Nv' huniq₂
        have hz₁₂_ne : z₁.1 ≠ z₂.1 := fun h ↦
          Set.disjoint_left.mp hdisj_c12 hz₁_c (Subtype.ext h.symm ▸ hz₂_c)
        have hz₁_ne_w₁_val : z₁.1 ≠ w₁ := fun h ↦ hz₁_ne_w₁ (Subtype.ext h)
        have hz₂_ne_w₂_val : z₂.1 ≠ w₂ := fun h ↦ hz₂_ne_w₂ (Subtype.ext h)
        have hz₁_ne_w₂_val : z₁.1 ≠ w₂ := fun h ↦ hz₁_not_Nv' (h ▸ hw₂_Nv')
        have hz₂_ne_w₁_val : z₂.1 ≠ w₁ := fun h ↦ hz₂_not_Nv' (h ▸ hw₁_Nv')
        have hw₁u : w₁ ≠ u := w₁T.2.1; have hw₂u : w₂ ≠ u := w₂T.2.1
        have hw₁v : w₁ ≠ v := w₁T.2.2; have hw₂v : w₂ ≠ v := w₂T.2.2
        have hz₁u : z₁.1 ≠ u := z₁.2.1; have hz₂u : z₂.1 ≠ u := z₂.2.1
        have hz₁v : z₁.1 ≠ v := z₁.2.2; have hz₂v : z₂.1 ≠ v := z₂.2.2
        let f6 : Fin N → ℝ := fun x ↦
          if x = v then -1 else if x = z₁.1 ∨ x = z₂.1 then 1 else 0
        have hle_6 := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN_card
          hgap f6
        let V6 : Finset (Fin N) := {u, v, w₁, w₂, z₁.1, z₂.1}
        have hV6_univ : V6 = Finset.univ := by
          refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
          by_cases hxu : x = u
          · simp [V6, hxu]
          · by_cases hxv : x = v
            · simp [V6, hxv]
            · let xT : S_tilde := ⟨x, hxu, hxv⟩
              rcases hcomp_c1_or_c2 (G_tilde.connectedComponentMk xT) with hx1 | hx2
              · have hx_c₁ : xT ∈ c₁.supp := (c₁.mem_supp_iff xT).mpr hx1
                have hw₁_c₁ : w₁T ∈ c₁.supp := (c₁.mem_supp_iff w₁T).mpr rfl
                have hpair1 : ({⟨w₁T, hw₁_c₁⟩, ⟨z₁, hz₁_c⟩} : Finset c₁.supp) = Finset.univ :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                    (by rw [Finset.card_univ, hcomp_card_eq2 c₁, Finset.card_pair
                      (fun h ↦ hz₁_ne_w₁.symm (congrArg Subtype.val h))])
                have hm : (⟨xT, hx_c₁⟩ : c₁.supp) ∈
                    ({⟨w₁T, hw₁_c₁⟩, ⟨z₁, hz₁_c⟩} : Finset c₁.supp) :=
                  hpair1.symm ▸ Finset.mem_univ _
                rcases Finset.mem_insert.mp hm with h_w | h_z
                · have hxw : x = w₁ := congrArg (fun q : c₁.supp ↦ q.1.1) h_w
                  simp [V6, hxw]
                · have hxz : x = z₁.1 :=
                    congrArg (fun q : c₁.supp ↦ q.1.1) (Finset.mem_singleton.mp h_z)
                  simp [V6, hxz]
              · have hx_c₂ : xT ∈ c₂.supp := (c₂.mem_supp_iff xT).mpr hx2
                have hw₂_c₂ : w₂T ∈ c₂.supp := (c₂.mem_supp_iff w₂T).mpr rfl
                have hpair2 : ({⟨w₂T, hw₂_c₂⟩, ⟨z₂, hz₂_c⟩} : Finset c₂.supp) = Finset.univ :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                    (by rw [Finset.card_univ, hcomp_card_eq2 c₂, Finset.card_pair
                      (fun h ↦ hz₂_ne_w₂.symm (congrArg Subtype.val h))])
                have hm : (⟨xT, hx_c₂⟩ : c₂.supp) ∈
                    ({⟨w₂T, hw₂_c₂⟩, ⟨z₂, hz₂_c⟩} : Finset c₂.supp) :=
                  hpair2.symm ▸ Finset.mem_univ _
                rcases Finset.mem_insert.mp hm with h_w | h_z
                · have hxw : x = w₂ := congrArg (fun q : c₂.supp ↦ q.1.1) h_w
                  simp [V6, hxw]
                · have hxz : x = z₂.1 :=
                    congrArg (fun q : c₂.supp ↦ q.1.1) (Finset.mem_singleton.mp h_z)
                  simp [V6, hxz]
        have hu_notin : u ∉ ({v, w₁, w₂, z₁.1, z₂.1} : Finset (Fin N)) := by
          simp [huv, hw₁u.symm, hw₂u.symm, hz₁u.symm, hz₂u.symm]
        have hv_notin : v ∉ ({w₁, w₂, z₁.1, z₂.1} : Finset (Fin N)) := by
          simp [hw₁v.symm, hw₂v.symm, hz₁v.symm, hz₂v.symm]
        have hw₁_notin : w₁ ∉ ({w₂, z₁.1, z₂.1} : Finset (Fin N)) := by
          simp [hw₁₂, hz₁_ne_w₁_val.symm, hz₂_ne_w₁_val.symm]
        have hw₂_notin : w₂ ∉ ({z₁.1, z₂.1} : Finset (Fin N)) := by
          simp [hz₁_ne_w₂_val.symm, hz₂_ne_w₂_val.symm]
        have hf6_u : f6 u = 0 := by simp [f6, huv, hz₁u.symm, hz₂u.symm]
        have hf6_v : f6 v = -1 := by simp [f6]
        have hf6_w₁ : f6 w₁ = 0 := by simp [f6, hw₁v, hz₁_ne_w₁_val.symm, hz₂_ne_w₁_val.symm]
        have hf6_w₂ : f6 w₂ = 0 := by simp [f6, hw₂v, hz₁_ne_w₂_val.symm, hz₂_ne_w₂_val.symm]
        have hf6_z₁ : f6 z₁.1 = 1 := by simp [f6, hz₁v]
        have hf6_z₂ : f6 z₂.1 = 1 := by simp [f6, hz₂v]
        have hden_6 : (normLapGapDen G) f6 = 5 := by
          rw [(normLapGapDen_apply G), ← hV6_univ]
          dsimp [V6]
          rw [Finset.sum_insert hu_notin, Finset.sum_insert hv_notin, Finset.sum_insert hw₁_notin,
            Finset.sum_insert hw₂_notin, Finset.sum_pair hz₁₂_ne, hdv3, hdz₁, hdz₂,
            hf6_u, hf6_v, hf6_w₁, hf6_w₂, hf6_z₁, hf6_z₂]
          norm_num
        have hnum_6 : (normLapGapNum G) f6 = 1 := by
          rw [(normLapGapNum_apply G), ← hV6_univ]
          dsimp [V6]
          rw [Finset.sum_insert hu_notin, Finset.sum_insert hv_notin, Finset.sum_insert hw₁_notin,
            Finset.sum_insert hw₂_notin, Finset.sum_pair hz₁₂_ne, hdu, hnu, hnv_eq, hnw₁, hnw₂,
            hnz₁, hnz₂, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
            Finset.sum_insert (by simp [hw₁u.symm, hw₂u.symm]), Finset.sum_pair hw₁₂,
            Finset.sum_pair hz₁v.symm, Finset.sum_pair hz₂v.symm,
            hf6_u, hf6_v, hf6_w₁, hf6_w₂, hf6_z₁, hf6_z₂]
          norm_num
        rw [hden_6, hnum_6] at hle_6
        linarith

end NotDegreeTwoOrThree

/-! ### 4. Strong Induction on `Fin N` and Arbitrary-Type Reduction -/

section MainReduction

private lemma normLapGapFromOne_lt_half_fin_of_minDegree_eq_one
    (hd2 : ∀ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → 3 ≤ n → H.minDegree = 2 → (normLapGapFromOne H) = 1 / 2 →
        (IsPetalGraph H) ∨ (IsBipartiteBookGraph H))
    (N : ℕ) :
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.Connected → 3 ≤ N → G.minDegree = 1 → ¬ Nonempty (G ≃g pathGraph 4) →
        (normLapGapFromOne G) < 1 / 2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ hG hN hd hP4
    rcases lt_or_eq_of_le ((Connected.normLapGapFromOne_le_half hG) (by simpa using hN)) with hlt
      | hgap
    · exact hlt
    · exfalso
      obtain ⟨u, v, huv, huv_adj, hdu, hnu, hN4, hdv_cases, htwin⟩ := leaf_setup hG hN hd hgap
      rcases hdv_cases with hdv2 | hdv3 | hdv4
      · exact not_degree_two_or_three_leaf_neighbor hd2 ih hG hN4 hP4 hgap
          huv huv_adj hdu hnu (Or.inl hdv2) htwin
      · exact not_degree_two_or_three_leaf_neighbor hd2 ih hG hN4 hP4 hgap
          huv huv_adj hdu hnu (Or.inr hdv3) htwin
      · exact not_degree_four_leaf_neighbor hd2 ih hG hN4 hgap huv huv_adj hdu hnu hdv4
/-- Every finite connected simple graph `G` on `3 ≤ Fintype.card V` vertices with minimum degree
`G.minDegree = 1` that is not isomorphic to `pathGraph 4` satisfies
`normLapGapFromOne G < 1 / 2`. -/
theorem Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 1)
    (hP4 : ¬ Nonempty (G ≃g pathGraph 4)) :
    normLapGapFromOne G < 1 / 2 := by
  let N : ℕ := Fintype.card V
  let e : V ≃ Fin N := Fintype.equivFin V
  let G' : SimpleGraph (Fin N) := reindexGraph e G
  let iso : G ≃g G' := reindexIso e G
  rw [Iso.normLapGapFromOne_eq iso]
  exact normLapGapFromOne_lt_half_fin_of_minDegree_eq_one
    (fun {_} _ _ hH hn hd2 hε ↦
      Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two
        hH (by simpa using hn) hd2 hε)
    N G' (iso.connected_iff.mp hG) hN
    ((iso_minDegree_eq' iso).symm.trans hd) (fun ⟨eP4⟩ ↦ hP4 ⟨iso.trans eP4⟩)

end MainReduction

end Papers.arxiv_2110_08751
