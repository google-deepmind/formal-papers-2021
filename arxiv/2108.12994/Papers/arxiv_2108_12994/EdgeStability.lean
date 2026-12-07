module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2108_12994.Defs
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.NordhausGaddum

/-!
# Chromatic Edge Stability Equality and Nordhaus–Gaddum Bounds

Formalization of Section 4 (`\label{sec:more}`) of Saieed Akbari, Arash Beikmohammadi, Sandi
Klavžar, and Nazanin Movarraei, *On the Chromatic Vertex Stability Number of Graphs*
(`arXiv:2108.12994v2`):

1. **Equality of chromatic vertex and edge stability for large chromatic number**: whenever
   `χ(G) > Δ(G) / 2 + 1` (stated both in cleared-denominator `ℕ∞` form and verbatim `ℝ` quotient
   form), `chromaticVertexStability G = chromaticEdgeStability G`, together with concrete witnesses
   at `vs = es = 1` and `vs = es = 2`.
2. **Sharpness at the threshold `χ(G) = Δ(G) / 2 + 1`**: for every even `k ≥ 2`, the wedge graph
   `evenHalfDeltaWedgeGraph k` formed by two copies of `K_{k/2 + 1}` sharing a single common vertex
   satisfies `Δ(G) = k`, `χ(G) = k / 2 + 1 = Δ(G) / 2 + 1`, `vs_χ(G) = 1`, and `es_χ(G) = 2`.
3. **Nordhaus–Gaddum upper bound for `chromaticVertexStability`**: for every finite simple graph
   `G` that is neither edgeless (`G ≠ ⊥`) nor complete (`G ≠ ⊤`),
   `chromaticVertexStability G + chromaticVertexStability Gᶜ ≤ Fintype.card V + 1`, proved via the
   real color-class bound `vs_χ(G) ≤ n(G) / χ(G)` and the classical Nordhaus–Gaddum sum and product
   inequalities, alongside concrete witnesses on `pathGraph 4` and `cycleGraph 5`.

## Main declarations

- **Vertex-versus-edge chromatic stability equality and witnesses**:
  `chromaticVertexStability_eq_chromaticEdgeStability_of_lt`,
  `chromaticVertexStability_eq_chromaticEdgeStability`,
  `edgeStability_witness_deleteEdge_top_fin_four`,
  `edgeStability_witness_sum_deleteEdge_top_fin_four`.
- **Threshold sharpness construction (`χ(G) = Δ(G) / 2 + 1`)**:
  `evenHalfDeltaWedgeGraph`, `evenHalfDeltaWedgeGraph_def`,
  `instDecidableRelEvenHalfDeltaWedgeGraphAdj`,
  `evenHalfDeltaWedgeGraph_adj_inl_inl`,
  `evenHalfDeltaWedgeGraph_adj_inl_inr`,
  `evenHalfDeltaWedgeGraph_adj_inr_inl`,
  `evenHalfDeltaWedgeGraph_adj_inr_inr`,
  `evenHalfDeltaWedgeCliqueEmb`, `evenHalfDeltaWedgeCliqueEmb_def`,
  `evenHalfDeltaWedgeCliqueEmb_zero`, `evenHalfDeltaWedgeCliqueEmb_succ`,
  `range_evenHalfDeltaWedgeCliqueEmb_inter`,
  `range_evenHalfDeltaWedgeCliqueEmb_union`,
  `evenHalfDeltaWedgeGraph_ne_bot`,
  `maxDegree_evenHalfDeltaWedgeGraph`,
  `chromaticNumber_evenHalfDeltaWedgeGraph`,
  `chromaticNumber_real_evenHalfDeltaWedgeGraph`,
  `chromaticVertexStability_evenHalfDeltaWedgeGraph`,
  `chromaticEdgeStability_evenHalfDeltaWedgeGraph`,
  `evenHalfDeltaWedgeGraph_invariants`.
- **Nordhaus–Gaddum bound for `chromaticVertexStability` and witnesses**:
  `chromaticVertexStability_real_le_card_div_chromaticNumber`,
  `chromaticVertexStability_add_compl_le_card_add_one`,
  `nordhaus_gaddum_vs_witness_pathGraph_four`,
  `nordhaus_gaddum_vs_witness_cycleGraph_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 4
(`\label{sec:more}`, lines 328–360):
- Theorem 4.1 (`\label{theorem:chromatic_vertex_stability_index}`, lines 335–345):
  `chromaticVertexStability_eq_chromaticEdgeStability_of_lt`,
  `chromaticVertexStability_eq_chromaticEdgeStability`.
- Sharpness remark for Theorem 4.1 (`main.tex` line 347):
  `evenHalfDeltaWedgeGraph`, `evenHalfDeltaWedgeCliqueEmb`,
  `maxDegree_evenHalfDeltaWedgeGraph`,
  `chromaticNumber_evenHalfDeltaWedgeGraph`,
  `chromaticNumber_real_evenHalfDeltaWedgeGraph`,
  `chromaticVertexStability_evenHalfDeltaWedgeGraph`,
  `chromaticEdgeStability_evenHalfDeltaWedgeGraph`,
  `evenHalfDeltaWedgeGraph_invariants`.
- Proposition 4.2 (`\label{lemma:vs_upperbound2}`, lines 351–359):
  `chromaticVertexStability_real_le_card_div_chromaticNumber`,
  `chromaticVertexStability_add_compl_le_card_add_one`.
-/


public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph


section EdgeStabilityEquality

variable {V : Type*}

private lemma chromaticNumber_eq_toNat_of_finite [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ) := by
  have := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  exact (ENat.natCast_toNat_eq_self.mpr hne).symm

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h
    have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma two_le_toNat_chromaticNumber_of_ne_bot [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) : 2 ≤ G.chromaticNumber.toNat := by
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr (edgeSet_eq_empty.not.mpr hG)
  induction e using Sym2.ind with
  | _ u v =>
    have hle : (2 : ℕ∞) ≤ (G.chromaticNumber.toNat : ℕ) :=
      chromaticNumber_eq_toNat_of_finite G ▸ two_le_chromaticNumber_of_adj (G.mem_edgeSet.mp he)
    exact_mod_cast hle

private lemma ne_bot_of_two_le_toNat_chromaticNumber [Finite V] {G : SimpleGraph V}
    (hc : 2 ≤ G.chromaticNumber.toNat) : G ≠ ⊥ := by
  rintro rfl
  have h1 : (⊥ : SimpleGraph V).chromaticNumber ≤ (1 : ℕ) :=
    Colorable.chromaticNumber_le ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h⟩
  rw [chromaticNumber_eq_toNat_of_finite (⊥ : SimpleGraph V)] at h1
  have hnat : (⊥ : SimpleGraph V).chromaticNumber.toNat ≤ 1 := by exact_mod_cast h1
  omega

private lemma nonempty_of_two_le_toNat_chromaticNumber {G : SimpleGraph V}
    (hc : 2 ≤ G.chromaticNumber.toNat) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  rw [chromaticNumber_eq_zero_of_isEmpty] at hc
  simp at hc

private lemma maxDegree_mono_of_le [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) :
    G.maxDegree ≤ H.maxDegree := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hdeg : G.degree v ≤ H.degree v := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (mem_neighborFinset H v w).mpr (hle ((mem_neighborFinset G v w).mp hw))
    exact hv ▸ hdeg.trans (H.degree_le_maxDegree v)

private lemma exists_unique_neighbor_in_colorClass [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} {c : ℕ}
    (hc : 2 ≤ c) (hdeg : G.maxDegree + 2 < 2 * c)
    (hnot_erase : ¬ (G.induce (((S.erase u : Finset V) : Set V)ᶜ)).Colorable (c - 1))
    (col : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (c - 1))) :
    ∃ (i : Fin (c - 1)) (w₀ : ↥((S : Set V)ᶜ)),
      G.Adj u w₀.1 ∧ col w₀ = i ∧
        ∀ w : ↥((S : Set V)ᶜ), G.Adj u w.1 → col w = i → w = w₀ := by
  let U : Finset ↥((S : Set V)ᶜ) := Finset.univ.filter fun w ↦ G.Adj u w.1
  have hinj : Set.InjOn (Subtype.val : ↥((S : Set V)ᶜ) → V) (U : Set ↥((S : Set V)ᶜ)) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  have himg : ∀ w ∈ U, w.1 ∈ G.neighborFinset u := fun w hw ↦
    (mem_neighborFinset G u w.1).mpr (Finset.mem_filter.mp hw).2
  have hU_le : U.card ≤ G.maxDegree :=
    (Finset.card_le_card_of_injOn _ himg hinj).trans
      ((card_neighborFinset_eq_degree G u).trans_le (G.degree_le_maxDegree u))
  have hmem_compl {x : V} (hx_erase : x ∉ ((S.erase u : Finset V) : Set V)) (hxu : x ≠ u) :
      x ∉ (S : Set V) := fun hxS ↦
    hx_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu, hxS⟩))
  have hnonempty : ∀ i : Fin (c - 1), (U.filter fun w ↦ col w = i).Nonempty := fun i ↦ by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnot_erase ⟨Coloring.mk
      (fun x ↦ if hx : x.1 = u then i else col ⟨x.1, hmem_compl x.2 hx⟩) fun {a b} hab ↦ ?_⟩
    have hab' : G.Adj a.1 b.1 := hab
    by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
    · exact absurd (ha.trans hb.symm) hab'.ne
    · simp only [ha, hb, ↓reduceDIte]
      intro hEq
      let b' : ↥((S : Set V)ᶜ) := ⟨b.1, hmem_compl b.2 hb⟩
      have hb' : b' ∈ U.filter fun w ↦ col w = i :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ hab'⟩, hEq.symm⟩
      rw [hemp] at hb'
      exact Finset.notMem_empty b' hb'
    · simp only [ha, hb, ↓reduceDIte]
      intro hEq
      let a' : ↥((S : Set V)ᶜ) := ⟨a.1, hmem_compl a.2 ha⟩
      have ha' : a' ∈ U.filter fun w ↦ col w = i :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hab'.symm⟩, hEq⟩
      rw [hemp] at ha'
      exact Finset.notMem_empty a' ha'
    · simp only [ha, hb, ↓reduceDIte]
      exact col.valid hab'
  have hex_lt : ∃ i : Fin (c - 1), (U.filter fun w ↦ col w = i).card < 2 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : Fin (c - 1), (U.filter fun w ↦ col w = i).card = U.card :=
      (Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    have hge : 2 * (c - 1) ≤ U.card := by
      calc 2 * (c - 1)
          = ∑ _i : Fin (c - 1), 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin (c - 1), (U.filter fun w ↦ col w = i).card :=
            Finset.sum_le_sum fun i _ ↦ hall i
        _ = U.card := hsum
    omega
  obtain ⟨i, hi_lt⟩ := hex_lt
  have hi_pos : 1 ≤ (U.filter fun w ↦ col w = i).card := Finset.one_le_card.mpr (hnonempty i)
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp (by omega : (U.filter fun w ↦ col w = i).card = 1)
  have hw₀_mem : w₀ ∈ U.filter fun w ↦ col w = i := hw₀_eq ▸ Finset.mem_singleton_self w₀
  obtain ⟨hw₀_U, hw₀_col⟩ := Finset.mem_filter.mp hw₀_mem
  refine ⟨i, w₀, (Finset.mem_filter.mp hw₀_U).2, hw₀_col, fun w hadj hcol ↦ ?_⟩
  have hw_mem : w ∈ U.filter fun z ↦ col z = i :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hcol⟩
  exact Finset.mem_singleton.mp (hw₀_eq ▸ hw_mem)

private lemma colorable_induce_compl_erase_deleteEdge [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {u : V} {c : ℕ}
    (col : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (c - 1)))
    (i : Fin (c - 1)) (w₀ : ↥((S : Set V)ᶜ))
    (huniq : ∀ w : ↥((S : Set V)ᶜ), G.Adj u w.1 → col w = i → w = w₀) :
    ((G.deleteEdges ({s(u, w₀.1)} : Set (Sym2 V))).induce
      (((S.erase u : Finset V) : Set V)ᶜ)).Colorable (c - 1) := by
  have hmem_compl {x : V} (hx_erase : x ∉ ((S.erase u : Finset V) : Set V)) (hxu : x ≠ u) :
      x ∉ (S : Set V) := fun hxS ↦
    hx_erase (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu, hxS⟩))
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x.1 = u then i else col ⟨x.1, hmem_compl x.2 hx⟩) fun {a b} hab ↦ ?_⟩
  have hab' : (G.deleteEdges ({s(u, w₀.1)} : Set (Sym2 V))).Adj a.1 b.1 := hab
  obtain ⟨habG, hne_edge⟩ := deleteEdges_adj.mp hab'
  rw [Set.mem_singleton_iff] at hne_edge
  rcases a with ⟨a₁, ha_mem⟩
  rcases b with ⟨b₁, hb_mem⟩
  dsimp only at habG hne_edge ⊢
  by_cases ha : a₁ = u <;> by_cases hb : b₁ = u
  · exact absurd (ha.trans hb.symm) habG.ne
  · simp only [ha, hb, ↓reduceDIte]
    intro hEq
    have hb_val : b₁ = w₀.1 :=
      congrArg Subtype.val (huniq ⟨b₁, hmem_compl hb_mem hb⟩ (ha ▸ habG) hEq.symm)
    exact hne_edge (by rw [ha, hb_val])
  · simp only [ha, hb, ↓reduceDIte]
    intro hEq
    have ha_val : a₁ = w₀.1 :=
      congrArg Subtype.val (huniq ⟨a₁, hmem_compl ha_mem ha⟩ (hb ▸ habG.symm) hEq)
    exact hne_edge (by rw [hb, ha_val, Sym2.eq_swap])
  · simp only [ha, hb, ↓reduceDIte]
    exact col.valid habG

private lemma chromaticEdgeStability_le_of_maxDegree_lt [Fintype V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      chromaticVertexStability G = m →
      G.maxDegree + 2 < 2 * G.chromaticNumber.toNat →
      chromaticEdgeStability G ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ hvs hdeg
    classical
    set c := G.chromaticNumber.toNat
    have hc : 2 ≤ c := by omega
    have hchi : G.chromaticNumber = (c : ℕ) := chromaticNumber_eq_toNat_of_finite G
    have : Nonempty V := nonempty_of_two_le_toNat_chromaticNumber hc
    have hG_ne_bot : G ≠ ⊥ := ne_bot_of_two_le_toNat_chromaticNumber hc
    have hm_pos : 1 ≤ m := hvs ▸ chromaticVertexStability_pos G
    obtain ⟨S, hScard, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
    rw [hvs] at hScard
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨col⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (c - 1) :=
      colorable_of_chromaticNumber_add_one_eq ((isChromaticVertexStabilizing_iff.mp hS).trans hchi)
    have herase_card : (S.erase u).card = m - 1 := by
      rw [Finset.card_erase_of_mem hu, hScard]
    have hnot_erase : ¬ (G.induce (((S.erase u : Finset V) : Set V)ᶜ)).Colorable (c - 1) :=
      not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi (by omega)
        (by rw [herase_card, hvs]; omega)
    obtain ⟨i, w₀, _, _, huniq⟩ :=
      exists_unique_neighbor_in_colorClass hc hdeg hnot_erase col
    let e : Sym2 V := s(u, w₀.1)
    let G' : SimpleGraph V := G.deleteEdges ({e} : Set (Sym2 V))
    have hcol_erase : (G'.induce (((S.erase u : Finset V) : Set V)ᶜ)).Colorable (c - 1) :=
      colorable_induce_compl_erase_deleteEdge col i w₀ huniq
    by_cases hm1 : m = 1
    · have herase_empty : S.erase u = ∅ := Finset.card_eq_zero.mp (by omega)
      let φ : G' →g G'.induce (((S.erase u : Finset V) : Set V)ᶜ) :=
        { toFun := fun v ↦ ⟨v, by simp [herase_empty]⟩
          map_rel' := id }
      have hG'_col :
          (G.deleteEdges (({e} : Finset (Sym2 V)) : Set (Sym2 V))).Colorable (c - 1) := by
        rw [Finset.coe_singleton]
        exact hcol_erase.of_hom φ
      have hes_le := chromaticEdgeStability_le_card_of_colorable hchi hc hG'_col
      simpa [hm1] using hes_le
    · have hm2 : 2 ≤ m := by omega
      have hvs_le_es : m ≤ chromaticEdgeStability G :=
        hvs ▸ chromaticVertexStability_le_chromaticEdgeStability hG_ne_bot
      have hG'_not_col : ¬ G'.Colorable (c - 1) := fun hG'_col ↦ by
        have hcol_fin :
            (G.deleteEdges (({e} : Finset (Sym2 V)) : Set (Sym2 V))).Colorable (c - 1) := by
          rw [Finset.coe_singleton]; exact hG'_col
        have hes_le1 : chromaticEdgeStability G ≤ 1 := by
          simpa using chromaticEdgeStability_le_card_of_colorable hchi hc hcol_fin
        omega
      have hG'_chi : G'.chromaticNumber = (c : ℕ) := by
        refine le_antisymm
          (hchi ▸ chromaticNumber_mono_of_hom (Hom.ofLE (G.deleteEdges_le {e}))) ?_
        by_contra hlt_c
        push Not at hlt_c
        cases hc' : G'.chromaticNumber with
        | top => rw [hc'] at hlt_c; exact absurd hlt_c (not_lt_of_ge le_top)
        | coe r =>
          have hrc : r < c := by exact_mod_cast (hc' ▸ hlt_c : (r : ℕ∞) < (c : ℕ))
          exact hG'_not_col
            (((chromaticNumber_le_iff_colorable (n := r)).mp hc'.le).mono (by omega))
      have hG'_toNat : G'.chromaticNumber.toNat = c := by
        rw [hG'_chi]; rfl
      have hG'_deg : G'.maxDegree + 2 < 2 * G'.chromaticNumber.toNat := by
        have hle := maxDegree_mono_of_le (G := G') (H := G) (G.deleteEdges_le {e})
        omega
      have hG'_vs_le : chromaticVertexStability G' ≤ m - 1 := by
        rw [← herase_card]
        exact chromaticVertexStability_le_card_of_colorable hG'_chi (by omega) hcol_erase
      have hG'_es_le : chromaticEdgeStability G' ≤ chromaticVertexStability G' :=
        ih (chromaticVertexStability G') (by omega) G' rfl hG'_deg
      have hG'_ne_bot : G' ≠ ⊥ :=
        ne_bot_of_two_le_toNat_chromaticNumber (by omega : 2 ≤ G'.chromaticNumber.toNat)
      obtain ⟨F', hF'_card, hF'⟩ := exists_finset_isChromaticEdgeStabilizing_card_eq hG'_ne_bot
      have hdel_col : (G'.deleteEdges (F' : Set (Sym2 V))).Colorable (c - 1) :=
        colorable_of_chromaticNumber_add_one_eq
          ((isChromaticEdgeStabilizing_iff.mp hF').2.trans hG'_chi)
      have hdel_eq : G'.deleteEdges (F' : Set (Sym2 V)) =
          G.deleteEdges ((insert e F' : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rw [Finset.coe_insert, ← Set.singleton_union, ← deleteEdges_deleteEdges]
      rw [hdel_eq] at hdel_col
      calc chromaticEdgeStability G
          ≤ (insert e F').card := chromaticEdgeStability_le_card_of_colorable hchi hc hdel_col
        _ ≤ F'.card + 1 := Finset.card_insert_le e F'
        _ = chromaticEdgeStability G' + 1 := by rw [hF'_card]
        _ ≤ m := by omega

/-- Cleared-denominator `ℕ∞` form of the vertex-edge chromatic stability equality: for every
finite simple graph `G` satisfying `(G.maxDegree + 2 : ℕ∞) < 2 * G.chromaticNumber`,
`chromaticVertexStability G = chromaticEdgeStability G`. -/
theorem chromaticVertexStability_eq_chromaticEdgeStability_of_lt [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : (G.maxDegree + 2 : ℕ∞) < 2 * G.chromaticNumber) :
    chromaticVertexStability G = chromaticEdgeStability G := by
  rw [chromaticNumber_eq_toNat_of_finite G] at hchi
  have hdeg : G.maxDegree + 2 < 2 * G.chromaticNumber.toNat := by
    have h' : ((G.maxDegree + 2 : ℕ) : ℕ∞) < ((2 * G.chromaticNumber.toNat : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hchi
    exact_mod_cast h'
  have hc : 2 ≤ G.chromaticNumber.toNat := by omega
  exact le_antisymm
    (chromaticVertexStability_le_chromaticEdgeStability (ne_bot_of_two_le_toNat_chromaticNumber hc))
    (chromaticEdgeStability_le_of_maxDegree_lt (chromaticVertexStability G) G rfl hdeg)

/-- If a finite simple graph `G` satisfies
`(G.maxDegree : ℝ) / 2 + 1 < (G.chromaticNumber.toNat : ℝ)`, then its chromatic vertex stability
number and chromatic edge stability number coincide:
`chromaticVertexStability G = chromaticEdgeStability G`. -/
theorem chromaticVertexStability_eq_chromaticEdgeStability [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : (G.maxDegree : ℝ) / 2 + 1 < (G.chromaticNumber.toNat : ℝ)) :
    chromaticVertexStability G = chromaticEdgeStability G := by
  have hmul : (2 : ℝ) * ((G.maxDegree : ℝ) / 2 + 1) < 2 * (G.chromaticNumber.toNat : ℝ) :=
    mul_lt_mul_of_pos_left hchi (by norm_num)
  rw [mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_one] at hmul
  have hreal : ((G.maxDegree + 2 : ℕ) : ℝ) < ((2 * G.chromaticNumber.toNat : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmul
  have hnat : G.maxDegree + 2 < 2 * G.chromaticNumber.toNat := Nat.cast_lt.mp hreal
  refine chromaticVertexStability_eq_chromaticEdgeStability_of_lt ?_
  rw [chromaticNumber_eq_toNat_of_finite G]
  exact_mod_cast hnat

private lemma diamond_fin_four_maxDegree_and_chromaticNumber :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).maxDegree = 3 ∧
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).chromaticNumber = 3 := by
  set D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  have hdeg2 : D.degree 2 = 3 := by decide
  have hmax : D.maxDegree = 3 := le_antisymm
    (D.maxDegree_le_of_forall_degree_le 3 fun v ↦
      Nat.lt_succ_iff.mp ((D.degree_lt_card_verts v).trans_eq (Fintype.card_fin 4)))
    (hdeg2.symm.le.trans (D.degree_le_maxDegree 2))
  have hcl : D.IsNClique 3 ({0, 2, 3} : Finset (Fin 4)) := by
    refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
    fin_cases x <;> fin_cases y <;> simp_all [D, deleteEdges_adj]
  have hcol3 : D.Colorable 3 :=
    ⟨Coloring.mk (fun v : Fin 4 ↦ match v with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2)
      fun {u v} huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [D, deleteEdges_adj]⟩
  have hchi_ge : (3 : ℕ∞) ≤ D.chromaticNumber := by
    simpa [hcl.2] using hcl.1.card_le_chromaticNumber
  exact ⟨hmax, le_antisymm hcol3.chromaticNumber_le hchi_ge⟩

/-- Concrete non-degenerate witness (`vs_χ = es_χ = 1`) in the regime `χ(G) > Δ(G) / 2 + 1`:
the diamond graph `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}` has `Δ = 3`, `χ = 3`, and
`chromaticVertexStability = chromaticEdgeStability = 1`. -/
theorem edgeStability_witness_deleteEdge_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).maxDegree = 3 ∧
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).chromaticNumber = 3 ∧
      (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).maxDegree : ℝ) / 2 + 1 <
        (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).chromaticNumber.toNat : ℝ) ∧
      chromaticVertexStability ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) = 1 ∧
      chromaticEdgeStability ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) = 1 := by
  set D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  obtain ⟨hmax, hchi⟩ := diamond_fin_four_maxDegree_and_chromaticNumber
  have htoNat : D.chromaticNumber.toNat = 3 := by rw [hchi]; rfl
  have hlt : (D.maxDegree : ℝ) / 2 + 1 < (D.chromaticNumber.toNat : ℝ) := by
    rw [hmax, htoNat]; push_cast
    rw [div_add_one (by norm_num : (2 : ℝ) ≠ 0), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by decide : 3 + 2 < 3 * 2)
  have hcol2 : (D.induce ((({2} : Finset (Fin 4)) : Set (Fin 4))ᶜ)).Colorable (3 - 1) :=
    ⟨Coloring.mk (fun x ↦ if x.1 = 3 then 1 else 0) fun {a b} hab ↦ by
      have habD : D.Adj a.1 b.1 := hab
      have ha2 : a.1 ≠ 2 := fun h ↦ a.2 (by simp [h])
      have hb2 : b.1 ≠ 2 := fun h ↦ b.2 (by simp [h])
      rcases a with ⟨x, _⟩; rcases b with ⟨y, _⟩
      fin_cases x <;> fin_cases y <;> simp_all [D, deleteEdges_adj]⟩
  have hvs : chromaticVertexStability D = 1 := le_antisymm
    (by simpa using chromaticVertexStability_le_card_of_colorable (k := 3) hchi (by omega) hcol2)
    (chromaticVertexStability_pos D)
  have hes : chromaticEdgeStability D = 1 :=
    (chromaticVertexStability_eq_chromaticEdgeStability hlt).symm.trans hvs
  exact ⟨hmax, hchi, hlt, hvs, hes⟩

/-- Concrete non-degenerate witness (`vs_χ = es_χ = 2`) in the regime `χ(G) > Δ(G) / 2 + 1`:
the disjoint sum of two copies of `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}` has `Δ = 3`,
`χ = 3`, and `chromaticVertexStability = chromaticEdgeStability = 2`. -/
theorem edgeStability_witness_sum_deleteEdge_top_fin_four :
    (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})).maxDegree = 3 ∧
      (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})).chromaticNumber = 3 ∧
      ((((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
          ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})).maxDegree : ℝ) / 2 + 1 <
        ((((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
            ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})).chromaticNumber.toNat : ℝ) ∧
      chromaticVertexStability (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})) = 2 ∧
      chromaticEdgeStability (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) ⊕g
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})) = 2 := by
  set D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  set G : SimpleGraph (Fin 4 ⊕ Fin 4) := D ⊕g D
  obtain ⟨_, hD_chi⟩ := diamond_fin_four_maxDegree_and_chromaticNumber
  have hmax : G.maxDegree = 3 := by decide
  have hchi : G.chromaticNumber = 3 := by rw [chromaticNumber_sum, hD_chi, max_self]
  have htoNat : G.chromaticNumber.toNat = 3 := by rw [hchi]; rfl
  have hlt : (G.maxDegree : ℝ) / 2 + 1 < (G.chromaticNumber.toNat : ℝ) := by
    rw [hmax, htoNat]; push_cast
    rw [div_add_one (by norm_num : (2 : ℝ) ≠ 0), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by decide : 3 + 2 < 3 * 2)
  let S₀ : Finset (Fin 4 ⊕ Fin 4) := {.inl 2, .inr 2}
  have hS₀_card : S₀.card = 2 := by decide
  have hcol2 : (G.induce ((S₀ : Set (Fin 4 ⊕ Fin 4))ᶜ)).Colorable (3 - 1) :=
    ⟨Coloring.mk (fun x ↦ match x.1 with | .inl 3 => 1 | .inr 3 => 1 | _ => 0) fun {a b} hab ↦ by
      have habG : G.Adj a.1 b.1 := hab
      have haS : a.1 ∉ S₀ := a.2
      have hbS : b.1 ∉ S₀ := b.2
      rcases a with ⟨u | u, _⟩ <;> rcases b with ⟨v | v, _⟩
      · rw [sum_adj_inl] at habG
        fin_cases u <;> fin_cases v <;> simp_all [S₀, D, deleteEdges_adj]
      · exact absurd habG (not_adj_sum_inl_inr u v)
      · exact absurd habG.symm (not_adj_sum_inl_inr v u)
      · rw [sum_adj_inr] at habG
        fin_cases u <;> fin_cases v <;> simp_all [S₀, D, deleteEdges_adj]⟩
  have hvs_le : chromaticVertexStability G ≤ 2 :=
    hS₀_card ▸ chromaticVertexStability_le_card_of_colorable (k := 3) hchi (by omega) hcol2
  have hvs_ge : 2 ≤ chromaticVertexStability G := by
    rw [le_chromaticVertexStability_iff]
    intro S hS
    by_contra hlt2
    have hD_not2 : ¬ D.Colorable 2 := fun h2 ↦ by
      have hle : (3 : ℕ∞) ≤ 2 := hD_chi ▸ h2.chromaticNumber_le
      exact absurd hle (by decide)
    have hS_col : (G.induce ((S : Set (Fin 4 ⊕ Fin 4))ᶜ)).Colorable (3 - 1) :=
      colorable_of_chromaticNumber_add_one_eq ((isChromaticVertexStabilizing_iff.mp hS).trans hchi)
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0] at hS_col
      exact hD_not2 (hS_col.of_hom
        { toFun := fun v ↦ ⟨.inl v, by simp⟩, map_rel' := (sum_adj_inl (H := D)).mpr })
    · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      rcases z with u | u
      · exact hD_not2 (hS_col.of_hom
          { toFun := fun v ↦ ⟨.inr v, by simp⟩, map_rel' := (sum_adj_inr (G := D)).mpr })
      · exact hD_not2 (hS_col.of_hom
          { toFun := fun v ↦ ⟨.inl v, by simp⟩, map_rel' := (sum_adj_inl (H := D)).mpr })
  have hvs : chromaticVertexStability G = 2 := le_antisymm hvs_le hvs_ge
  have hes : chromaticEdgeStability G = 2 :=
    (chromaticVertexStability_eq_chromaticEdgeStability hlt).symm.trans hvs
  exact ⟨hmax, hchi, hlt, hvs, hes⟩

end EdgeStabilityEquality

/-! ### 2. Sharpness of the `Δ(G) / 2 + 1` Threshold -/

section ThresholdSharpness

/-- Wedge of two copies of `K_{k/2 + 1}` sharing a single common apex vertex `.inl ()`, modeled on
`Unit ⊕ (Bool × Fin (k / 2))`: the apex `.inl ()` is adjacent to every non-apex vertex
`.inr (b, i)`, and two non-apex vertices `.inr x` and `.inr y` are adjacent iff they lie in the
same lobe (`x.1 = y.1`) and are distinct (`x.2 ≠ y.2`). -/
@[expose]
def evenHalfDeltaWedgeGraph (k : ℕ) : SimpleGraph (Unit ⊕ (Bool × Fin (k / 2))) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl _ => exact h
    | inr x => exact h.2 rfl⟩

/-- Definitional expansion of adjacency in `evenHalfDeltaWedgeGraph`. -/
lemma evenHalfDeltaWedgeGraph_def (k : ℕ) (u v : Unit ⊕ (Bool × Fin (k / 2))) :
    (evenHalfDeltaWedgeGraph k).Adj u v =
      match u, v with
      | .inl _, .inl _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

/-- Decidable adjacency on `evenHalfDeltaWedgeGraph k`. -/
instance instDecidableRelEvenHalfDeltaWedgeGraphAdj (k : ℕ) :
    DecidableRel (evenHalfDeltaWedgeGraph k).Adj
  | .inl _, .inl _ => isFalse not_false
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr x, .inr y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

/-- The shared apex vertex is not adjacent to itself in `evenHalfDeltaWedgeGraph k`. -/
theorem evenHalfDeltaWedgeGraph_adj_inl_inl (k : ℕ) (u v : Unit) :
    ¬ (evenHalfDeltaWedgeGraph k).Adj (.inl u) (.inl v) := by exact not_false

@[simp]
theorem evenHalfDeltaWedgeGraph_adj_inl_inr (k : ℕ) (u : Unit) (x : Bool × Fin (k / 2)) :
    (evenHalfDeltaWedgeGraph k).Adj (.inl u) (.inr x) := by exact trivial

@[simp]
theorem evenHalfDeltaWedgeGraph_adj_inr_inl (k : ℕ) (x : Bool × Fin (k / 2)) (u : Unit) :
    (evenHalfDeltaWedgeGraph k).Adj (.inr x) (.inl u) := by exact trivial

@[simp, grind =]
theorem evenHalfDeltaWedgeGraph_adj_inr_inr (k : ℕ) (x y : Bool × Fin (k / 2)) :
    (evenHalfDeltaWedgeGraph k).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

/-- Graph embedding of the complete graph `completeGraph (Fin (k / 2 + 1))` onto lobe `b : Bool` of
`evenHalfDeltaWedgeGraph k`, mapping `0` to the shared apex `.inl ()` and `j.succ` to
`.inr (b, j)`. -/
def evenHalfDeltaWedgeCliqueEmb (k : ℕ) (b : Bool) :
    completeGraph (Fin (k / 2 + 1)) ↪g evenHalfDeltaWedgeGraph k where
  toFun := Fin.cases (.inl ()) (fun j ↦ .inr (b, j))
  inj' a c h := by
    revert h
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · intro _; rfl
    · intro hEq; simp at hEq
    · intro hEq; simp at hEq
    · intro hEq
      have hij : i = j := (Prod.mk.inj (Sum.inr.inj hEq)).2
      exact congrArg Fin.succ hij
  map_rel_iff' {a c} := by
    change (evenHalfDeltaWedgeGraph k).Adj
        (Fin.cases (.inl ()) (fun j ↦ .inr (b, j)) a)
        (Fin.cases (.inl ()) (fun j ↦ .inr (b, j)) c) ↔ a ≠ c
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp
    · simp [(Fin.succ_ne_zero j).symm]
    · simp [Fin.succ_ne_zero i]
    · simp [Fin.succ_inj]

/-- Definitional expansion of the underlying map of `evenHalfDeltaWedgeCliqueEmb`. -/
lemma evenHalfDeltaWedgeCliqueEmb_def (k : ℕ) (b : Bool) :
    (evenHalfDeltaWedgeCliqueEmb k b :
      Fin (k / 2 + 1) → Unit ⊕ (Bool × Fin (k / 2))) =
      Fin.cases (.inl ()) (fun j ↦ .inr (b, j)) := by rfl

@[simp, grind =]
theorem evenHalfDeltaWedgeCliqueEmb_zero (k : ℕ) (b : Bool) :
    evenHalfDeltaWedgeCliqueEmb k b 0 = .inl () := by rfl

@[simp, grind =]
theorem evenHalfDeltaWedgeCliqueEmb_succ (k : ℕ) (b : Bool) (j : Fin (k / 2)) :
    evenHalfDeltaWedgeCliqueEmb k b j.succ = .inr (b, j) := by rfl

/-- The two induced `K_{k/2 + 1}` lobes of `evenHalfDeltaWedgeGraph k` share only the single common
apex vertex `.inl ()`. -/
theorem range_evenHalfDeltaWedgeCliqueEmb_inter (k : ℕ) :
    Set.range (evenHalfDeltaWedgeCliqueEmb k false) ∩
        Set.range (evenHalfDeltaWedgeCliqueEmb k true) = {.inl ()} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
  rintro ⟨⟨a, rfl⟩, ⟨c, hc⟩⟩
  revert hc
  refine Fin.cases (fun _ ↦ rfl) (fun i ↦ ?_) a
  refine Fin.cases (fun h ↦ by simp at h) (fun j h ↦ by simp at h) c

/-- The two induced `K_{k/2 + 1}` lobes cover all vertices of `evenHalfDeltaWedgeGraph k`. -/
theorem range_evenHalfDeltaWedgeCliqueEmb_union (k : ℕ) :
    Set.range (evenHalfDeltaWedgeCliqueEmb k false) ∪
        Set.range (evenHalfDeltaWedgeCliqueEmb k true) = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  rcases z with ⟨⟩ | ⟨b, j⟩
  · exact Or.inl ⟨0, rfl⟩
  · cases b
    · exact Or.inl ⟨j.succ, rfl⟩
    · exact Or.inr ⟨j.succ, rfl⟩

/-- For `k ≥ 2`, `evenHalfDeltaWedgeGraph k` has at least one edge
(`evenHalfDeltaWedgeGraph k ≠ ⊥`). -/
theorem evenHalfDeltaWedgeGraph_ne_bot {k : ℕ} (hk : 2 ≤ k) :
    evenHalfDeltaWedgeGraph k ≠ ⊥ := by
  intro hbot
  have hadj : (evenHalfDeltaWedgeGraph k).Adj (.inl ()) (.inr (false, ⟨0, by omega⟩)) := trivial
  rw [hbot] at hadj
  exact hadj

/-- For every even natural number `k`, `evenHalfDeltaWedgeGraph k` has maximum degree `k`, attained
at the shared apex vertex `.inl ()`. -/
theorem maxDegree_evenHalfDeltaWedgeGraph {k : ℕ} (heven : Even k) :
    (evenHalfDeltaWedgeGraph k).maxDegree = k := by
  obtain ⟨r, rfl⟩ := heven
  have hdiv : (r + r) / 2 = r := by omega
  have hdeg_apex : (evenHalfDeltaWedgeGraph (r + r)).degree (.inl ()) = r + r := by
    rw [← card_neighborFinset_eq_degree]
    have hbij : ((evenHalfDeltaWedgeGraph (r + r)).neighborFinset (.inl ())).card =
        (Finset.univ : Finset (Bool × Fin ((r + r) / 2))).card :=
      Finset.card_bij
        (fun z hz ↦ match z, hz with
          | .inr p, _ => p
          | .inl u, hz => False.elim ((mem_neighborFinset _ _ _).mp hz))
        (fun z hz ↦ by
          rcases z with u | p
          · exact False.elim ((mem_neighborFinset _ _ _).mp hz)
          · exact Finset.mem_univ p)
        (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
          rcases z₁ with u₁ | p₁
          · exact False.elim ((mem_neighborFinset _ _ _).mp hz₁)
          · rcases z₂ with u₂ | p₂
            · exact False.elim ((mem_neighborFinset _ _ _).mp hz₂)
            · exact congrArg Sum.inr hEq)
        (fun p _ ↦ ⟨.inr p, (mem_neighborFinset _ _ _).mpr trivial, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hdiv]
    omega
  refine le_antisymm
    ((evenHalfDeltaWedgeGraph (r + r)).maxDegree_le_of_forall_degree_le (r + r) fun z ↦ ?_)
    (hdeg_apex.symm.le.trans ((evenHalfDeltaWedgeGraph (r + r)).degree_le_maxDegree (.inl ())))
  rcases z with ⟨⟩ | ⟨b, i⟩
  · exact hdeg_apex.le
  · rw [← card_neighborFinset_eq_degree]
    let lobe : Finset (Unit ⊕ (Bool × Fin ((r + r) / 2))) :=
      insert (.inl ())
        ((Finset.univ.erase i).map
          ⟨fun j ↦ .inr (b, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩)
    have hsub : (evenHalfDeltaWedgeGraph (r + r)).neighborFinset (.inr (b, i)) ⊆ lobe := by
      intro w hw
      have hadj := (mem_neighborFinset _ _ _).mp hw
      rcases w with ⟨⟩ | ⟨b', j⟩
      · exact Finset.mem_insert_self _ _
      · rw [evenHalfDeltaWedgeGraph_adj_inr_inr] at hadj
        rcases hadj with ⟨rfl, hij⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, rfl⟩)
    calc ((evenHalfDeltaWedgeGraph (r + r)).neighborFinset (.inr (b, i))).card
        ≤ lobe.card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.univ : Finset (Fin ((r + r) / 2))).erase i).card := by
          simp [lobe, Nat.add_comm]
      _ = r := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            hdiv]
          have hi := i.isLt; omega
      _ ≤ r + r := Nat.le_add_right r r

/-- For every `k : ℕ`, `evenHalfDeltaWedgeGraph k` has chromatic number `k / 2 + 1`. -/
theorem chromaticNumber_evenHalfDeltaWedgeGraph (k : ℕ) :
    (evenHalfDeltaWedgeGraph k).chromaticNumber = (k / 2 + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hcol : (evenHalfDeltaWedgeGraph k).Colorable (k / 2 + 1) :=
      ⟨Coloring.mk (fun z ↦ match z with | .inl _ => 0 | .inr (_, j) => j.succ) fun {u v} huv ↦ by
        rcases u with ⟨⟩ | ⟨b₁, i⟩ <;> rcases v with ⟨⟩ | ⟨b₂, j⟩
        · exact False.elim huv
        · exact (Fin.succ_ne_zero j).symm
        · exact Fin.succ_ne_zero i
        · exact (Fin.succ_inj.not).mpr huv.2⟩
    exact hcol.chromaticNumber_le
  · calc ((k / 2 + 1 : ℕ) : ℕ∞)
        = (completeGraph (Fin (k / 2 + 1))).chromaticNumber := by
          rw [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin]
      _ ≤ (evenHalfDeltaWedgeGraph k).chromaticNumber :=
          chromaticNumber_mono_of_hom (evenHalfDeltaWedgeCliqueEmb k false).toHom

/-- For every even `k : ℕ`, `evenHalfDeltaWedgeGraph k` sits precisely on the threshold
`(χ(G) : ℝ) = Δ(G) / 2 + 1`. -/
theorem chromaticNumber_real_evenHalfDeltaWedgeGraph {k : ℕ} (heven : Even k) :
    ((evenHalfDeltaWedgeGraph k).chromaticNumber.toNat : ℝ) =
      ((evenHalfDeltaWedgeGraph k).maxDegree : ℝ) / 2 + 1 := by
  rw [chromaticNumber_evenHalfDeltaWedgeGraph k, maxDegree_evenHalfDeltaWedgeGraph heven]
  obtain ⟨r, rfl⟩ := heven
  have hdiv : (r + r) / 2 = r := by omega
  have htoNat : ((((r + r) / 2 + 1 : ℕ) : ℕ∞)).toNat = r + 1 := by
    rw [hdiv]; rfl
  rw [htoNat]
  push_cast
  rw [← two_mul (r : ℝ), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Deleting the shared apex `.inl ()` decouples `evenHalfDeltaWedgeGraph k` into two
vertex-disjoint cliques of size `k / 2`, so
`chromaticVertexStability (evenHalfDeltaWedgeGraph k) = 1`. -/
theorem chromaticVertexStability_evenHalfDeltaWedgeGraph (k : ℕ) :
    chromaticVertexStability (evenHalfDeltaWedgeGraph k) = 1 := by
  have : Nonempty (Unit ⊕ (Bool × Fin (k / 2))) := ⟨.inl ()⟩
  refine le_antisymm ?_ (chromaticVertexStability_pos (evenHalfDeltaWedgeGraph k))
  let S : Finset (Unit ⊕ (Bool × Fin (k / 2))) := {.inl ()}
  have hcol :
      ((evenHalfDeltaWedgeGraph k).induce ((S : Set _)ᶜ)).Colorable ((k / 2 + 1) - 1) :=
    ⟨Coloring.mk
      (fun x ↦ match h : x.1 with
        | .inr (_, j) => j
        | .inl () => False.elim (x.2 (by simp [S, h])))
      fun {a b} hab ↦ by
        have habG : (evenHalfDeltaWedgeGraph k).Adj a.1 b.1 := hab
        rcases a with ⟨⟨⟩ | ⟨b₁, i⟩, ha⟩
        · exact False.elim (ha (by simp [S]))
        · rcases b with ⟨⟨⟩ | ⟨b₂, j⟩, hb⟩
          · exact False.elim (hb (by simp [S]))
          · exact habG.2⟩
  simpa [S] using chromaticVertexStability_le_card_of_colorable
    (chromaticNumber_evenHalfDeltaWedgeGraph k) (by omega) hcol

/-- For `k ≥ 2`, `evenHalfDeltaWedgeGraph k` consists of two edge-disjoint copies of `K_{k/2 + 1}`,
so lowering its chromatic number requires deleting at least one edge from each lobe and
`chromaticEdgeStability (evenHalfDeltaWedgeGraph k) = 2`. -/
theorem chromaticEdgeStability_evenHalfDeltaWedgeGraph {k : ℕ} (hk : 2 ≤ k) :
    chromaticEdgeStability (evenHalfDeltaWedgeGraph k) = 2 := by
  set G := evenHalfDeltaWedgeGraph k
  have hchi := chromaticNumber_evenHalfDeltaWedgeGraph k
  have hne_bot := evenHalfDeltaWedgeGraph_ne_bot hk
  let i₀ : Fin (k / 2) := ⟨0, by omega⟩
  let e₀ : Sym2 (Unit ⊕ (Bool × Fin (k / 2))) := s(.inl (), .inr (false, i₀))
  let e₁ : Sym2 (Unit ⊕ (Bool × Fin (k / 2))) := s(.inl (), .inr (true, i₀))
  let F₀ : Finset (Sym2 (Unit ⊕ (Bool × Fin (k / 2)))) := {e₀, e₁}
  have hcol : (G.deleteEdges (F₀ : Set _)).Colorable ((k / 2 + 1) - 1) :=
    ⟨Coloring.mk (fun z ↦ match z with | .inl _ => i₀ | .inr (_, j) => j) fun {u v} huv ↦ by
      obtain ⟨huvG, hnotF⟩ := deleteEdges_adj.mp huv
      rcases u with ⟨⟩ | ⟨b₁, i⟩ <;> rcases v with ⟨⟩ | ⟨b₂, j⟩
      · exact False.elim huvG
      · intro hEq
        subst hEq
        cases b₂
        · exact hnotF (by simp [F₀, e₀])
        · exact hnotF (by simp [F₀, e₁])
      · intro hEq
        subst hEq
        cases b₁
        · exact hnotF (by simp [F₀, e₀, Sym2.eq_swap])
        · exact hnotF (by simp [F₀, e₁, Sym2.eq_swap])
      · exact huvG.2⟩
  have hes_le : chromaticEdgeStability G ≤ 2 :=
    (chromaticEdgeStability_le_card_of_colorable hchi (by omega) hcol).trans (Finset.card_le_two)
  refine le_antisymm hes_le ?_
  rw [le_chromaticEdgeStability_iff hne_bot]
  intro F hF
  by_contra hlt2
  have hF_pos : 1 ≤ F.card := by
    have hmem : F.card ∈ {n : ℕ | ∃ D : Finset _, D.card = n ∧
        IsChromaticEdgeStabilizing G (D : Set _)} := ⟨F, rfl, hF⟩
    have := chromaticEdgeStability_pos hne_bot
    rw [chromaticEdgeStability_eq_sInf_finset] at this
    exact this.trans (Nat.sInf_le hmem)
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by omega : F.card = 1)
  have hdel_col : (G.deleteEdges ({e} : Set _)).Colorable ((k / 2 + 1) - 1) := by
    have hEq := (isChromaticEdgeStabilizing_iff.mp hF).2.trans hchi
    rw [Finset.coe_singleton] at hEq
    cases hc : (G.deleteEdges ({e} : Set _)).chromaticNumber with
    | top => rw [hc] at hEq; exact absurd hEq (ENat.top_ne_natCast _)
    | coe r =>
      rw [hc] at hEq
      have hr : r + 1 = k / 2 + 1 := by exact_mod_cast hEq
      exact ((chromaticNumber_le_iff_colorable (n := r)).mp hc.le).mono (by omega)
  have hnot_both : ¬ ((∃ a c : Fin (k / 2 + 1), a ≠ c ∧
        s(evenHalfDeltaWedgeCliqueEmb k false a, evenHalfDeltaWedgeCliqueEmb k false c) = e) ∧
      (∃ a' c' : Fin (k / 2 + 1), a' ≠ c' ∧
        s(evenHalfDeltaWedgeCliqueEmb k true a', evenHalfDeltaWedgeCliqueEmb k true c') = e)) := by
    rintro ⟨⟨a, c, hac, he₁⟩, ⟨a', c', _, he₂⟩⟩
    have hmem_inter : ∀ z ∈ ({evenHalfDeltaWedgeCliqueEmb k false a,
          evenHalfDeltaWedgeCliqueEmb k false c} : Set _),
        z ∈ Set.range (evenHalfDeltaWedgeCliqueEmb k false) ∩
          Set.range (evenHalfDeltaWedgeCliqueEmb k true) := by
      intro z hz
      have hsym_mem : z ∈ e := by
        rw [← he₁, Sym2.mem_iff]
        exact hz
      have htrue_mem : z ∈ Set.range (evenHalfDeltaWedgeCliqueEmb k true) := by
        rw [← he₂, Sym2.mem_iff] at hsym_mem
        exact hsym_mem.elim (fun h ↦ ⟨a', h.symm⟩) (fun h ↦ ⟨c', h.symm⟩)
      exact ⟨hz.elim (fun h ↦ ⟨a, h.symm⟩) (fun h ↦ ⟨c, h.symm⟩), htrue_mem⟩
    have ha_inl : evenHalfDeltaWedgeCliqueEmb k false a = .inl () := by
      have hm := hmem_inter _ (Set.mem_insert _ _)
      rwa [range_evenHalfDeltaWedgeCliqueEmb_inter, Set.mem_singleton_iff] at hm
    have hc_inl : evenHalfDeltaWedgeCliqueEmb k false c = .inl () := by
      have hm := hmem_inter _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rwa [range_evenHalfDeltaWedgeCliqueEmb_inter, Set.mem_singleton_iff] at hm
    exact hac ((evenHalfDeltaWedgeCliqueEmb k false).injective (ha_inl.trans hc_inl.symm))
  have hlobe_hom (b : Bool)
      (hmiss : ¬ ∃ a c : Fin (k / 2 + 1), a ≠ c ∧
        s(evenHalfDeltaWedgeCliqueEmb k b a, evenHalfDeltaWedgeCliqueEmb k b c) = e) :
      completeGraph (Fin (k / 2 + 1)) →g G.deleteEdges ({e} : Set _) :=
    { toFun := evenHalfDeltaWedgeCliqueEmb k b
      map_rel' := fun {a c} hac ↦ deleteEdges_adj.mpr
        ⟨(evenHalfDeltaWedgeCliqueEmb k b).map_rel_iff.mpr hac,
          fun hmem ↦ hmiss ⟨a, c, hac, Set.mem_singleton_iff.mp hmem⟩⟩ }
  have hK_col : (completeGraph (Fin (k / 2 + 1))).Colorable ((k / 2 + 1) - 1) := by
    by_cases hfalse : ∃ a c : Fin (k / 2 + 1), a ≠ c ∧
        s(evenHalfDeltaWedgeCliqueEmb k false a, evenHalfDeltaWedgeCliqueEmb k false c) = e
    · exact hdel_col.of_hom (hlobe_hom true fun htrue ↦ hnot_both ⟨hfalse, htrue⟩)
    · exact hdel_col.of_hom (hlobe_hom false hfalse)
  have hle : ((k / 2 + 1 : ℕ) : ℕ∞) ≤ ((k / 2 + 1 - 1 : ℕ) : ℕ∞) := by
    simpa [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin] using
      hK_col.chromaticNumber_le
  have hnat : k / 2 + 1 ≤ k / 2 + 1 - 1 := by exact_mod_cast hle
  omega

/-- Combined sharpness package for `evenHalfDeltaWedgeGraph k` (`Even k`, `2 ≤ k`): at equality
`χ(G) = Δ(G) / 2 + 1`, `vs_χ(G) = 1 < 2 = es_χ(G)`, showing the strict inequality
`χ(G) > Δ(G) / 2 + 1` cannot be weakened to `≥`. -/
theorem evenHalfDeltaWedgeGraph_invariants {k : ℕ} (heven : Even k) (hk : 2 ≤ k) :
    evenHalfDeltaWedgeGraph k ≠ ⊥ ∧
      (evenHalfDeltaWedgeGraph k).maxDegree = k ∧
      (evenHalfDeltaWedgeGraph k).chromaticNumber = (k / 2 + 1 : ℕ) ∧
      ((evenHalfDeltaWedgeGraph k).chromaticNumber.toNat : ℝ) =
        ((evenHalfDeltaWedgeGraph k).maxDegree : ℝ) / 2 + 1 ∧
      chromaticVertexStability (evenHalfDeltaWedgeGraph k) = 1 ∧
      chromaticEdgeStability (evenHalfDeltaWedgeGraph k) = 2 :=
  ⟨evenHalfDeltaWedgeGraph_ne_bot hk, maxDegree_evenHalfDeltaWedgeGraph heven,
    chromaticNumber_evenHalfDeltaWedgeGraph k, chromaticNumber_real_evenHalfDeltaWedgeGraph heven,
    chromaticVertexStability_evenHalfDeltaWedgeGraph k,
    chromaticEdgeStability_evenHalfDeltaWedgeGraph hk⟩

end ThresholdSharpness

/-! ### 3. Nordhaus–Gaddum Upper Bound for `chromaticVertexStability` -/

section NordhausGaddumVertexStability

variable {V : Type*}

/-- Real quotient form of the smallest-color-class bound on a finite non-edgeless graph `G`:
`(chromaticVertexStability G : ℝ) ≤ (Fintype.card V : ℝ) / (G.chromaticNumber.toNat : ℝ)`. -/
theorem chromaticVertexStability_real_le_card_div_chromaticNumber [Fintype V]
    {G : SimpleGraph V} (hbot : G ≠ ⊥) :
    (chromaticVertexStability G : ℝ) ≤ (Fintype.card V : ℝ) / (G.chromaticNumber.toNat : ℝ) := by
  have hc_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2)
      (two_le_toNat_chromaticNumber_of_ne_bot hbot)
  rw [le_div_iff₀ hc_pos]
  exact_mod_cast chromaticVertexStability_mul_toNat_chromaticNumber_le_card G

/-- Nordhaus–Gaddum upper bound for the chromatic vertex stability number: if `G` is a finite
simple graph that is neither edgeless (`G ≠ ⊥`) nor complete (`G ≠ ⊤`), then
`chromaticVertexStability G + chromaticVertexStability Gᶜ ≤ Fintype.card V + 1`. -/
theorem chromaticVertexStability_add_compl_le_card_add_one [Fintype V]
    {G : SimpleGraph V} (hbot : G ≠ ⊥) (htop : G ≠ ⊤) :
    chromaticVertexStability G + chromaticVertexStability Gᶜ ≤ Fintype.card V + 1 := by
  have hcompl_bot : Gᶜ ≠ ⊥ := fun hc ↦ htop (by rw [← compl_compl G, hc, compl_bot])
  set a := G.chromaticNumber.toNat
  set b := Gᶜ.chromaticNumber.toNat
  set n := Fintype.card V
  have ha_pos : 0 < a := Nat.lt_of_lt_of_le (by omega : 0 < 2)
    (two_le_toNat_chromaticNumber_of_ne_bot hbot)
  have hb_pos : 0 < b := Nat.lt_of_lt_of_le (by omega : 0 < 2)
    (two_le_toNat_chromaticNumber_of_ne_bot hcompl_bot)
  have hvsG : chromaticVertexStability G * a ≤ n :=
    chromaticVertexStability_mul_toNat_chromaticNumber_le_card G
  have hvsGc : chromaticVertexStability Gᶜ * b ≤ n :=
    chromaticVertexStability_mul_toNat_chromaticNumber_le_card Gᶜ
  have hsum : a + b ≤ n + 1 :=
    G.toNat_chromaticNumber_add_toNat_chromaticNumber_compl_le_card_add_one
  have hprod : n ≤ a * b := G.card_le_toNat_chromaticNumber_mul_toNat_chromaticNumber_compl
  have hmul : (chromaticVertexStability G + chromaticVertexStability Gᶜ) * (a * b) ≤
      (n + 1) * (a * b) :=
    calc (chromaticVertexStability G + chromaticVertexStability Gᶜ) * (a * b)
        = (chromaticVertexStability G * a) * b + (chromaticVertexStability Gᶜ * b) * a := by
          rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_right_comm (chromaticVertexStability Gᶜ) a b]
      _ ≤ n * b + n * a := Nat.add_le_add (Nat.mul_le_mul_right b hvsG)
          (Nat.mul_le_mul_right a hvsGc)
      _ = n * (a + b) := by rw [Nat.mul_add, Nat.add_comm (n * b) (n * a)]
      _ ≤ n * (n + 1) := Nat.mul_le_mul_left n hsum
      _ = (n + 1) * n := Nat.mul_comm n (n + 1)
      _ ≤ (n + 1) * (a * b) := Nat.mul_le_mul_left (n + 1) hprod
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos ha_pos hb_pos)

/-- Concrete intended-domain Nordhaus–Gaddum witness on `pathGraph 4`: `P₄` is neither edgeless nor
complete and satisfies
`chromaticVertexStability (pathGraph 4) + chromaticVertexStability (pathGraph 4)ᶜ ≤ 5`. -/
theorem nordhaus_gaddum_vs_witness_pathGraph_four :
    pathGraph 4 ≠ ⊥ ∧ pathGraph 4 ≠ ⊤ ∧
      chromaticVertexStability (pathGraph 4) + chromaticVertexStability (pathGraph 4)ᶜ ≤ 5 := by
  have hbot : pathGraph 4 ≠ ⊥ := fun h ↦ by
    have hadj : (pathGraph 4).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have htop : pathGraph 4 ≠ ⊤ := fun h ↦
    (by decide : ¬ (pathGraph 4).Adj 0 2) (by rw [h]; decide)
  refine ⟨hbot, htop, ?_⟩
  simpa [Fintype.card_fin] using chromaticVertexStability_add_compl_le_card_add_one hbot htop

/-- Concrete intended-domain Nordhaus–Gaddum witness on the self-complementary `5`-cycle
`cycleGraph 5`: `C₅` is neither edgeless nor complete and satisfies
`chromaticVertexStability (cycleGraph 5) + chromaticVertexStability (cycleGraph 5)ᶜ = 2`. -/
theorem nordhaus_gaddum_vs_witness_cycleGraph_five :
    cycleGraph 5 ≠ ⊥ ∧ cycleGraph 5 ≠ ⊤ ∧
      chromaticVertexStability (cycleGraph 5) + chromaticVertexStability (cycleGraph 5)ᶜ = 2 := by
  have hbot : cycleGraph 5 ≠ ⊥ := fun h ↦ by
    have hadj : (cycleGraph 5).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have htop : cycleGraph 5 ≠ ⊤ := fun h ↦
    (by decide : ¬ (cycleGraph 5).Adj 0 2) (by rw [h]; decide)
  have hvs5 : chromaticVertexStability (cycleGraph 5) = 1 :=
    chromaticVertexStability_cycleGraph_odd (by decide) (by omega)
  have hvs5c : chromaticVertexStability (cycleGraph 5)ᶜ = 1 :=
    (chromaticVertexStability_congr cycleGraphFiveComplIso).trans hvs5
  exact ⟨hbot, htop, by rw [hvs5, hvs5c]⟩

end NordhausGaddumVertexStability

end Papers.arxiv_2108_12994
