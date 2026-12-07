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

public import Papers.arxiv_2108_12994.StabilizingClaims

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Papers.arxiv_2108_12994.BrooksStability

/-!
# Unique Internal Edge, Alternating Path Recoloring, and Clique Cycle-Shift

Formalization of the internal-edge minimality reduction, the alternating-path recoloring branch,
and the clique cycle-shift branch in the proof of $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ for
graphs satisfying $\chi(G) = \Delta(G) \ge 3$ from Section 2 of Saieed Akbari, Arash
Beikmohammadi, Sandi Klavžar, and Nazanin Movarraei, *On the Chromatic Vertex Stability Number of
Graphs* (`arXiv:2108.12994v2`).

## Main declarations

- **Internal-edge minimization and uniqueness**:
  `exists_min_internal_edges_stabilizing`,
  `unique_internal_edge_of_min_internal_edges`.
- **Alternating path recoloring (non-`2`-regular component $P$)**:
  `false_of_not_isRegularOfDegree_two_alternatingComponentSet`.
- **Alternating cycle shift against a clique reinserted component ($H_u \cong K_{\Delta(G)}$)**:
  `false_of_isRegularOfDegree_two_of_iso_completeGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 2
(`main.tex` lines 149–150, 171–177, 221–235):
- Minimum-internal-edge choice of $S$ (`main.tex` lines 149–150):
  `exists_min_internal_edges_stabilizing`.
- `\label{claim:S1}` (`main.tex` lines 171–177):
  `unique_internal_edge_of_min_internal_edges`.
- Case 1, $P$ is a path (`main.tex` lines 221–223):
  `false_of_not_isRegularOfDegree_two_alternatingComponentSet`.
- Subcase 2.1, $P$ is a cycle and $H_u \cong K_{\Delta(G)}$ (`main.tex` lines 231–235):
  `false_of_isRegularOfDegree_two_of_iso_completeGraph`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

/-! ### 1. Internal-Edge Minimality and Unique Internal Edge -/

section UniqueInternalEdge

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h; have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma degree_induce_le {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {A : Set U} [Fintype A] [DecidableRel (H.induce A).Adj] (x : A) :
    (H.induce A).degree x ≤ H.degree x.1 := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset H x.1 w.1).mpr ((mem_neighborFinset (H.induce A) x w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma isChromaticVertexStabilizing_of_card_eq_of_colorable {U : Type*} [Finite U]
    {H : SimpleGraph U} {S : Finset U} {k : ℕ} (hchi : H.chromaticNumber = k) (hk : 1 ≤ k)
    (hcard : S.card = chromaticVertexStability H)
    (hcol : (H.induce ((S : Set U)ᶜ)).Colorable (k - 1)) :
    IsChromaticVertexStabilizing H (S : Set U) := by
  classical
  have : Nonempty U := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hk0 : k = 0 := by exact_mod_cast hchi.symm.trans chromaticNumber_eq_zero_of_isEmpty
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hcard ▸ chromaticVertexStability_pos H)
  rw [isChromaticVertexStabilizing_iff, hchi]
  have hle := hcol.chromaticNumber_le
  cases hc : (H.induce ((S : Set U)ᶜ)).chromaticNumber with
  | top =>
    rw [hc] at hle; exact absurd hle (fun h ↦ ENat.natCast_ne_top (k - 1) (top_unique h))
  | coe m =>
    have hm_le : m ≤ k - 1 := by exact_mod_cast (hc ▸ hle : (m : ℕ∞) ≤ (k - 1 : ℕ))
    have hnot_lt : ¬ (m + 1 ≤ k - 1) := fun hmk ↦ by
      obtain ⟨cm⟩ : (H.induce ((S : Set U)ᶜ)).Colorable m :=
        (chromaticNumber_le_iff_colorable (n := m)).mp hc.le
      let S₀ : Finset U := S.erase w
      have hmem_compl : ∀ z : ↥((S₀ : Set U)ᶜ), z.1 ≠ w → z.1 ∈ ((S : Set U)ᶜ) :=
        fun z hzw hzS ↦ z.2 (Finset.mem_erase.mpr ⟨hzw, hzS⟩)
      have hcol₀ : (H.induce ((S₀ : Set U)ᶜ)).Colorable (m + 1) :=
        ⟨Coloring.mk (fun z ↦ if hzw : z.1 = w then Fin.last m
            else (cm ⟨z.1, hmem_compl z hzw⟩).castSucc) fun {a b} hab ↦ by
          have hab' : H.Adj a.1 b.1 := hab
          by_cases haw : a.1 = w <;> by_cases hbw : b.1 = w
          · exact absurd (haw.trans hbw.symm) hab'.ne
          · simp only [haw, hbw, ↓reduceDIte]; exact (Fin.castSucc_lt_last _).ne'
          · simp only [haw, hbw, ↓reduceDIte]; exact (Fin.castSucc_lt_last _).ne
          · simp only [haw, hbw, ↓reduceDIte]; exact (Fin.castSucc_injective m).ne (cm.valid hab')⟩
      exact not_colorable_induce_compl_of_card_lt_chromaticVertexStability hchi hk
        (hcard ▸ Finset.card_erase_lt_of_mem hw) (hcol₀.mono hmk)
    exact_mod_cast (by omega : m + 1 = k)

private lemma ncard_internal_edges_insert_le_one {U : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {I : Finset U} {u : U}
    (hI : H.IsIndepSet (I : Set U)) (hchi : H.chromaticNumber = H.maxDegree)
    (hcard : (insert u I).card = chromaticVertexStability H)
    (hstab : IsChromaticVertexStabilizing H ((insert u I : Finset U) : Set U)) :
    {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ insert u I}.ncard ≤ 1 := by
  let S' : Finset U := insert u I
  have hsub : {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ S'} ⊆
      (fun y ↦ s(u, y)) '' (H.neighborSet u ∩ (S' : Set U)) := by
    intro e ⟨he, hall⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := H.mem_edgeSet.mp he
      have ha : a ∈ S' := hall a (Sym2.mem_iff.mpr (Or.inl rfl))
      have hb : b ∈ S' := hall b (Sym2.mem_iff.mpr (Or.inr rfl))
      rcases Finset.mem_insert.mp ha with rfl | haI
      · exact ⟨b, ⟨hab, hb⟩, rfl⟩
      · rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact ⟨a, ⟨hab.symm, ha⟩, Sym2.eq_swap⟩
        · exact (hI haI hbI hab.ne hab).elim
  calc {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ S'}.ncard
      ≤ ((fun y ↦ s(u, y)) '' (H.neighborSet u ∩ (S' : Set U))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (H.neighborSet u ∩ (S' : Set U)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ 1 := ncard_neighborSet_inter_le_one_of_card_eq_chromaticVertexStability hchi hcard hstab
        (Finset.mem_insert_self u I)

/-- Every nonempty finite simple graph `G` admits a minimum chromatic-vertex-stabilizing `Finset`
`S` minimizing the internal edge count `{e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard`. -/
theorem exists_min_internal_edges_stabilizing {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = chromaticVertexStability G ∧
      IsChromaticVertexStabilizing G (S : Set V) ∧
      ∀ T : Finset V, T.card = chromaticVertexStability G →
        IsChromaticVertexStabilizing G (T : Set V) →
        {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard ≤ {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ T}.ncard := by
  obtain ⟨S₀, hS₀card, hS₀⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
  let M : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = chromaticVertexStability G ∧
    IsChromaticVertexStabilizing G (S : Set V) ∧ {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard = m}
  obtain ⟨S, hScard, hS, hSm⟩ := Nat.sInf_mem (show M.Nonempty from ⟨_, S₀, hS₀card, hS₀, rfl⟩)
  exact ⟨S, hScard, hS, fun T hTcard hT ↦ hSm ▸ Nat.sInf_le ⟨T, hTcard, hT, rfl⟩⟩

/-- Under the induction hypothesis on `chromaticVertexStability` (within universe `u`) and
minimality of internal edges in `S`, any edge `s(u, v)` with `u, v ∈ S` is the unique edge of `G`
contained in `S`. -/
theorem unique_internal_edge_of_min_internal_edges.{u} {V : Type u}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V}
    (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hminE : ∀ T : Finset V, T.card = chromaticVertexStability G →
      IsChromaticVertexStabilizing G (T : Set V) →
      {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard ≤ {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ T}.ncard)
    (hih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.chromaticNumber = H.maxDegree →
      chromaticVertexStability H < chromaticVertexStability G →
      chromaticVertexStability H = indepChromaticVertexStability H)
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v) := by
  classical
  have hSge2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
  have hΔ2 : 2 ≤ G.maxDegree := by
    exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj huv : (2 : ℕ∞) ≤ (G.maxDegree : ℕ))
  obtain ⟨cS⟩ : (G.induce ((S : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq (isChromaticVertexStabilizing_iff.mp hS |>.trans hchi)
  let U : Set V := ({u}ᶜ : Set V)
  let H : SimpleGraph ↥U := G.induce U
  have : Nonempty ↥U := ⟨⟨v, huv.ne.symm⟩⟩
  have hHchi : H.chromaticNumber = G.maxDegree := by
    change (G.induce ({u}ᶜ : Set V)).chromaticNumber = G.maxDegree
    rw [← Finset.coe_singleton u]
    exact chromaticNumber_induce_compl_eq_of_card_lt_chromaticVertexStability hchi (by omega)
      (by rw [Finset.card_singleton]; omega)
  have hHmax_le : H.maxDegree ≤ G.maxDegree :=
    H.maxDegree_le_of_forall_degree_le G.maxDegree
      fun x ↦ (degree_induce_le x).trans (G.degree_le_maxDegree x.1)
  have hHmax_ge : G.maxDegree ≤ H.maxDegree + 1 := by
    have hcol := (isSubgraphDegenerate_maxDegree H).colorable_of_finite
    exact_mod_cast (hHchi ▸ hcol.chromaticNumber_le : (G.maxDegree : ℕ∞) ≤ _)
  let Su : Finset ↥U := Finset.univ.filter fun z : ↥U ↦ z.1 ∈ S
  have hSu_card : Su.card = S.card - 1 := by
    have hmap : Su.map ⟨Subtype.val, Subtype.val_injective⟩ = S.erase u := Finset.ext fun w ↦ by
      simp only [Su, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      exact ⟨fun ⟨z, hzS, hzw⟩ ↦ ⟨hzw ▸ z.2, hzw ▸ hzS⟩,
        fun ⟨hwu, hwS⟩ ↦ ⟨⟨w, hwu⟩, hwS, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, Finset.card_erase_of_mem hu]
  have hSu_col : (H.induce ((Su : Set ↥U)ᶜ)).Colorable (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun z ↦ cS ⟨z.1.1, fun hzS ↦ z.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ z.1, hzS⟩)⟩) fun hab ↦ cS.valid hab⟩
  have hHvs_le : chromaticVertexStability H ≤ S.card - 1 :=
    hSu_card ▸ chromaticVertexStability_le_card_of_colorable hHchi (by omega) hSu_col
  have hH_eq_ivs : chromaticVertexStability H = indepChromaticVertexStability H := by
    by_cases hEq : H.maxDegree = G.maxDegree
    · exact hih H (hHchi.trans (congrArg Nat.cast hEq.symm)) (by omega)
    · have hbrooks : H.chromaticNumber = H.maxDegree + 1 := by
        rw [hHchi]; exact_mod_cast (by omega : G.maxDegree = H.maxDegree + 1)
      exact chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one
        hbrooks
  obtain ⟨T, hTcard, hT⟩ := exists_finset_isIndepChromaticVertexStabilizing_card_eq H
  obtain ⟨cT⟩ : (H.induce ((T : Set ↥U)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_of_chromaticNumber_add_one_eq
      (isChromaticVertexStabilizing_iff.mp hT.isChromaticVertexStabilizing |>.trans hHchi)
  let I : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have huI : u ∉ I := fun hm ↦ let ⟨z, _, hzu⟩ := Finset.mem_map.mp hm; z.2 hzu
  have hI_indep : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact hT.isIndepSet hx hy (fun hxy ↦ hab (congrArg Subtype.val hxy)) hadj
  let S' : Finset V := insert u I
  have hS'_le : S'.card ≤ chromaticVertexStability G := by
    rw [Finset.card_insert_of_notMem huI, Finset.card_map, hTcard, ← hH_eq_ivs]; omega
  have hS'_col : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    ⟨Coloring.mk (fun x ↦ cT ⟨⟨x.1, fun hxu ↦ x.2 (Finset.mem_insert.mpr (Or.inl hxu))⟩,
        fun hxT ↦ x.2 (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hxT))⟩)
      fun hab ↦ cT.valid hab⟩
  have hS'_card : S'.card = chromaticVertexStability G :=
    le_antisymm hS'_le (chromaticVertexStability_le_card_of_colorable hchi (by omega) hS'_col)
  have hS'_stab : IsChromaticVertexStabilizing G (S' : Set V) :=
    isChromaticVertexStabilizing_of_card_eq_of_colorable hchi (by omega) hS'_card hS'_col
  have hES_le1 : {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard ≤ 1 :=
    (hminE S' hS'_card hS'_stab).trans
      (ncard_internal_edges_insert_le_one hI_indep hchi hS'_card hS'_stab)
  intro a ha b hb hab
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hES_le1
    ⟨G.mem_edgeSet.mpr hab, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ ha) (· ▸ hb)⟩
    ⟨G.mem_edgeSet.mpr huv, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv)⟩

end UniqueInternalEdge

/-! ### 2. Alternating Path Recoloring and Clique Cycle-Shift -/

section AlternatingComponentCases

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk {U : Type*} {H : SimpleGraph U} {T : Set U} {a b : U}
    (p : H.Walk a b) (ha : a ∈ T) (hb : b ∉ T) : ∃ x ∈ T, ∃ y ∉ T, H.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y _ hadj _ ih =>
    by_cases hy : y ∈ T
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hadj⟩

private lemma isAcyclic_of_connected_of_degree_le_two_of_not_isRegularOfDegree_two
    {W : Type*} [Fintype W] {P : SimpleGraph W} [DecidableRel P.Adj]
    (hconn : P.Connected) (hdeg : ∀ z : W, P.degree z ≤ 2)
    (hnot_reg : ¬ P.IsRegularOfDegree 2) : P.IsAcyclic := by
  classical
  rw [← isSubgraphDegenerate_one_iff_isAcyclic, isSubgraphDegenerate_iff_forall_induce]
  intro T ⟨t₀, ht₀⟩
  by_cases hT : T = Finset.univ
  · have hlt : ∃ z : W, P.degree z < 2 := by
      by_contra hall; push Not at hall
      exact hnot_reg fun z ↦ le_antisymm (hdeg z) (hall z)
    obtain ⟨z, hz⟩ := hlt
    exact ⟨⟨z, hT ▸ Finset.mem_univ z⟩,
      (degree_induce_le ⟨z, hT ▸ Finset.mem_univ z⟩).trans (by dsimp only; omega)⟩
  · obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hT⟩))
    obtain ⟨p⟩ := hconn t₀ w
    obtain ⟨x, hxT, y, hyT, hxy⟩ := exists_adj_mem_notMem_of_walk (T := (T : Set W)) p ht₀ hw
    have hle : (P.induce (T : Set W)).degree ⟨x, hxT⟩ ≤ ((P.neighborFinset x).erase y).card := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hzy ↦ hyT (hzy ▸ z.2),
          (mem_neighborFinset P x z.1).mpr
            ((mem_neighborFinset (P.induce (T : Set W)) ⟨x, hxT⟩ z).mp hz)⟩))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    have hy_nbr : y ∈ P.neighborFinset x := (mem_neighborFinset P x y).mpr hxy
    have herase := Finset.card_erase_lt_of_mem hy_nbr
    have hdeg_x := hdeg x
    rw [← card_neighborFinset_eq_degree] at hdeg_x
    exact ⟨⟨x, hxT⟩, by omega⟩

private lemma isIndepSet_of_subset_of_notMem {G : SimpleGraph V} {S A : Finset V} {u v : V}
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v)) (hsub : A ⊆ S)
    (hnot : u ∉ A ∨ v ∉ A) : G.IsIndepSet (A : Set V) := by
  intro a ha b hb _ hab
  rcases Sym2.eq_iff.mp (huniq a (hsub ha) b (hsub hb) hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot.elim (· ha) (· hb)
  · exact hnot.elim (· hb) (· ha)

private lemma color_and_isIndepSet_of_subset_alternating {G : SimpleGraph V} {S B : Finset V}
    {k : ℕ} (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin k)) (i₀ : Fin k) {u : V}
    (hBP : ∀ b ∈ B, b ∈ alternatingComponentSet G (S : Set V) c' i₀ u ∧ b ∉ S) :
    (∀ b ∈ B, ∃ hbS : b ∈ (S : Set V)ᶜ, c' ⟨b, hbS⟩ = i₀) ∧ G.IsIndepSet (B : Set V) := by
  have hcol : ∀ b ∈ B, ∃ hbS : b ∈ (S : Set V)ᶜ, c' ⟨b, hbS⟩ = i₀ := fun b hb ↦
    ⟨(hBP b hb).2, color_eq_of_mem_alternatingUnionSet_of_notMem
      (alternatingComponentSet_subset G (S : Set V) c' i₀ u (hBP b hb).1) (hBP b hb).2⟩
  refine ⟨hcol, fun a ha b hb _ hab ↦ ?_⟩
  obtain ⟨haS, hca⟩ := hcol a ha; obtain ⟨hbS, hcb⟩ := hcol b hb
  exact c'.valid (show (G.induce ((S : Set V)ᶜ)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hab)
    (hca.trans hcb.symm)

private lemma card_edgeFinset_induce_eq_sum_cross {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q : Set V} [Fintype ↥Q] [DecidableRel (G.induce Q).Adj]
    {A B : Finset V} (hpart : ∀ x : V, x ∈ Q ↔ x ∈ A ∨ x ∈ B) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    #(G.induce Q).edgeFinset = ∑ a ∈ A, #(B.filter (G.Adj a)) := by
  classical
  have hbij : #((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) = #(G.induce Q).edgeFinset := by
    refine Finset.card_bij (fun p hp ↦ s(⟨p.1, (hpart p.1).mpr (Or.inl
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)⟩,
      ⟨p.2, (hpart p.2).mpr (Or.inr (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)⟩))
      (fun p hp ↦ (G.induce Q).mem_edgeFinset.mpr
        ((G.induce Q).mem_edgeSet.mpr (Finset.mem_filter.mp hp).2))
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun e he ↦ ?_)
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have h1' : p₁.1 = p₂.2 := congrArg Subtype.val h1
        exact (Finset.disjoint_left.mp hdisj
          (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
          (h1'.symm ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2)).elim
    · induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x.1 y.1 := (G.induce Q).mem_edgeSet.mp ((G.induce Q).mem_edgeFinset.mp he)
        rcases (hpart x.1).mp x.2 with hxA | hxB <;> rcases (hpart y.1).mp y.2 with hyA | hyB
        · exact (hA hxA hyA hxy.ne hxy).elim
        · exact ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyB⟩, hxy⟩, rfl⟩
        · exact ⟨(y.1, x.1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hyA, hxB⟩, hxy.symm⟩, Sym2.eq_swap⟩
        · exact (hB hxB hyB hxy.ne hxy).elim
  rw [← hbij, Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

private lemma card_filter_adj_le_ncard_color [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S B : Finset V} {k : ℕ}
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin k)) (i₀ : Fin k)
    (hB : ∀ b ∈ B, ∃ hbS : b ∈ (S : Set V)ᶜ, c' ⟨b, hbS⟩ = i₀) (a : V) :
    #(B.filter (G.Adj a)) ≤ {z : ↥((S : Set V)ᶜ) | G.Adj a z.1 ∧ c' z = i₀}.ncard := by
  let T : Set ↥((S : Set V)ᶜ) := {z : ↥((S : Set V)ᶜ) | G.Adj a z.1 ∧ c' z = i₀}
  rw [← Set.ncard_coe_finset]
  have hsub : ((B.filter (G.Adj a) : Finset V) : Set V) ⊆ Subtype.val '' T := fun b hb ↦ by
    obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb
    obtain ⟨hbS, hcb⟩ := hB b hbB
    exact ⟨⟨b, hbS⟩, ⟨hab, hcb⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_image_of_injective T Subtype.val_injective).le

private lemma colorable_swap_alternating [DecidableEq V] {G : SimpleGraph V} {S A B : Finset V}
    {k : ℕ} (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin k)) (i₀ : Fin k)
    (hA_indep : G.IsIndepSet (A : Set V))
    (hclosed : ∀ a ∈ A, ∀ z : ↥((S : Set V)ᶜ), c' z = i₀ → G.Adj a z.1 → z.1 ∈ B) :
    (G.induce ((((S \ A) ∪ B : Finset V) : Set V)ᶜ)).Colorable k := by
  refine ⟨Coloring.mk (fun z ↦ if hzS : z.1 ∈ S then i₀ else c' ⟨z.1, hzS⟩) fun {x y} hxy ↦ ?_⟩
  have hxyG : G.Adj x.1 y.1 := hxy
  have hmemA : ∀ z : ↥((((S \ A) ∪ B : Finset V) : Set V)ᶜ), z.1 ∈ S → z.1 ∈ A := fun z hzS ↦ by
    by_contra hzA; exact z.2 (Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨hzS, hzA⟩))
  have hnotB : ∀ z : ↥((((S \ A) ∪ B : Finset V) : Set V)ᶜ), z.1 ∉ B := fun z hzB ↦
    z.2 (Finset.mem_union_right (S \ A) hzB)
  by_cases hxS : x.1 ∈ S <;> by_cases hyS : y.1 ∈ S
  · exact absurd hxyG (hA_indep (hmemA x hxS) (hmemA y hyS) hxyG.ne)
  · simp only [hxS, hyS, ↓reduceDIte]
    exact fun hEq ↦ hnotB y (hclosed x.1 (hmemA x hxS) ⟨y.1, hyS⟩ hEq.symm hxyG)
  · simp only [hxS, hyS, ↓reduceDIte]
    exact fun hEq ↦ hnotB x (hclosed y.1 (hmemA y hyS) ⟨x.1, hxS⟩ hEq hxyG.symm)
  · simp only [hxS, hyS, ↓reduceDIte]; exact c'.valid hxy

/-- If the alternating component `P` of `G[S ∪ C'_{i₀}]` containing `u` is not `2`-regular,
recoloring the `u`-component of `P - uv` produces an independent chromatic-vertex-stabilizing set
of size at most `S.card`, contradicting `hno_indep`. -/
theorem false_of_not_isRegularOfDegree_two_alternatingComponentSet
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : 3 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hS : IsChromaticVertexStabilizing G (S : Set V))
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    (hmin : ∀ (c'' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
      (j : Fin (G.maxDegree - 1)),
      {z : ↥((S : Set V)ᶜ) | c' z = i₀}.ncard ≤ {z : ↥((S : Set V)ᶜ) | c'' z = j}.ncard)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).Adj]
    (hnot_reg :
      ¬ (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).IsRegularOfDegree 2) :
    False := by
  classical
  let Pset := alternatingComponentSet G (S : Set V) c' i₀ u
  let P := G.induce Pset
  let u₀ : ↥Pset := ⟨u, self_mem_alternatingComponentSet hu⟩
  let v₀ : ↥Pset := ⟨v, mem_alternatingComponentSet_of_adj u₀.2
    (subset_alternatingUnionSet G (S : Set V) c' i₀ hv) huv⟩
  have hPacyc : P.IsAcyclic := isAcyclic_of_connected_of_degree_le_two_of_not_isRegularOfDegree_two
    (connected_induce_alternatingComponentSet c' i₀ hu)
    (degree_induce_alternatingComponentSet_le_two hdeg hchi hScard hS c' i₀ hmin hu hv huv huniq)
    hnot_reg
  let P' := P.deleteEdges {s(u₀, v₀)}
  have hnot_reach : ¬ P'.Reachable u₀ v₀ :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hPacyc) (show P.Adj u₀ v₀ from huv))
  let Q : Set V := {x : V | ∃ hx : x ∈ Pset, P'.Reachable u₀ ⟨x, hx⟩}
  have huQ : u ∈ Q := ⟨u₀.2, Reachable.refl u₀⟩
  have hv_notQ : v ∉ Q := fun ⟨_, hr⟩ ↦ hnot_reach hr
  have hQ_step : ∀ {x y : V} (hxQ : x ∈ Q) (hyU : y ∈ alternatingUnionSet G (S : Set V) c' i₀)
      (hxy : G.Adj x y), s(x, y) ≠ s(u, v) → y ∈ Q := fun {x y} ⟨hxP, hrx⟩ hyU hxy hne ↦ by
    have hyP : y ∈ Pset := mem_alternatingComponentSet_of_adj hxP hyU hxy
    have hne_sub : s((⟨x, hxP⟩ : ↥Pset), ⟨y, hyP⟩) ≠ s(u₀, v₀) := fun hEq ↦ hne <| by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (fun a b ↦ s(a, b)) (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · exact (congrArg₂ (fun a b ↦ s(a, b)) (congrArg Subtype.val h1)
          (congrArg Subtype.val h2)).trans Sym2.eq_swap
    exact ⟨hyP, hrx.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr
      hne_sub⟩))⟩
  let A : Finset V := S.filter (· ∈ Q)
  let B : Finset V := Finset.univ.filter fun x : V ↦ x ∈ Q ∧ x ∉ S
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, huQ⟩
  have hA_sub : A ⊆ S := Finset.filter_subset _ S
  have hA_indep : G.IsIndepSet (A : Set V) :=
    isIndepSet_of_subset_of_notMem huniq hA_sub (Or.inr fun h ↦ hv_notQ (Finset.mem_filter.mp h).2)
  obtain ⟨hB_color, hB_indep⟩ := color_and_isIndepSet_of_subset_alternating (B := B) c' i₀ (u := u)
    fun b hb ↦ by
      obtain ⟨⟨hbP, _⟩, hbS⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨hbP, hbS⟩
  have hQ_conn : (G.induce Q).Connected := by
    have hwalk : ∀ {a b : ↥Pset} (q : P'.Walk a b) (ha : a.1 ∈ Q) (hb : b.1 ∈ Q),
        (G.induce Q).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q; induction q with
      | nil => intro _ _; exact Reachable.refl _
      | @cons a₁ a₂ _ hadj _ ih =>
        intro ⟨_, hra₁⟩ hb
        have ha₂Q : a₂.1 ∈ Q := ⟨a₂.2, hra₁.trans (Adj.reachable hadj)⟩
        exact (Adj.reachable (show (G.induce Q).Adj ⟨a₁.1, _⟩ ⟨a₂.1, ha₂Q⟩ from
          (deleteEdges_adj.mp hadj).1)).trans (ih ha₂Q hb)
    have : Nonempty ↥Q := ⟨⟨u, huQ⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨_, ⟨px⟩⟩ := x.2; obtain ⟨_, ⟨py⟩⟩ := y.2
    exact (hwalk px huQ x.2).symm.trans (hwalk py huQ y.2)
  have hQ_part : ∀ x : V, x ∈ Q ↔ x ∈ A ∨ x ∈ B := fun x ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxS : x ∈ S <;> tauto
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).1
  have hQ_card : Fintype.card ↥Q = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint hdisjAB, ← Set.toFinset_card]
    congr 1; ext x; simp [hQ_part x]
  have htree_le : A.card + B.card ≤ #(G.induce Q).edgeFinset + 1 := by
    have h := hQ_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, hQ_card, Nat.card_eq_fintype_card, ← Set.toFinset_card] at h
    simpa only [← coe_edgeFinset, Finset.toFinset_coe] using h
  have hsum_le : #(G.induce Q).edgeFinset ≤ 1 + 2 * (A.card - 1) := by
    rw [card_edgeFinset_induce_eq_sum_cross hQ_part hdisjAB hA_indep hB_indep,
      ← Finset.add_sum_erase A (fun a ↦ #(B.filter (G.Adj a))) huA]
    have hu_le : #(B.filter (G.Adj u)) ≤ 1 :=
      (card_filter_adj_le_ncard_color c' i₀ hB_color u).trans_eq
        (ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hu hv huv i₀)
    have her_le : ∑ a ∈ A.erase u, #(B.filter (G.Adj a)) ≤ 2 * (A.card - 1) := by
      calc ∑ a ∈ A.erase u, #(B.filter (G.Adj a))
          ≤ ∑ _a ∈ A.erase u, 2 := Finset.sum_le_sum fun a ha ↦
            (card_filter_adj_le_ncard_color c' i₀ hB_color a).trans
              (ncard_neighbor_color_le_two_of_card_eq_chromaticVertexStability hchi hScard c'
                (hA_sub (Finset.mem_of_mem_erase ha)) i₀)
        _ = 2 * (A.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem huA, Nat.mul_comm]
    exact Nat.add_le_add hu_le her_le
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
  let S' : Finset V := (S \ A) ∪ B
  have hS'_le : S'.card ≤ chromaticVertexStability G := by
    dsimp only [S']
    have hsdiff := Finset.card_sdiff_add_card_eq_card hA_sub
    have hunion := Finset.card_union_le (S \ A) B
    omega
  have hSA_indep : G.IsIndepSet ((S \ A : Finset V) : Set V) :=
    isIndepSet_of_subset_of_notMem huniq Finset.sdiff_subset
      (Or.inl fun h ↦ (Finset.mem_sdiff.mp h).2 huA)
  have hne_uv : ∀ {x y : V}, y ∉ S → s(x, y) ≠ s(u, v) := fun {x y} hyS hEq ↦ by
    rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_iff.mpr (Or.inr rfl)) with h1 | h2
    · exact hyS (h1 ▸ hu)
    · exact hyS (h2 ▸ hv)
  have hno_cross : ∀ b ∈ B, ∀ s ∈ S \ A, ¬ G.Adj b s := fun b hb s hs hbs ↦ by
    obtain ⟨hbQ, hbS⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨hsS, hsA⟩ := Finset.mem_sdiff.mp hs
    exact hsA (Finset.mem_filter.mpr ⟨hsS, hQ_step hbQ
      (subset_alternatingUnionSet G (S : Set V) c' i₀ hsS) hbs
      (Sym2.eq_swap.trans_ne (hne_uv hbS))⟩)
  have hS'_indep : G.IsIndepSet (S' : Set V) := fun x hx y hy hxy hab ↦ by
    rcases Finset.mem_union.mp hx with hxSA | hxB <;>
      rcases Finset.mem_union.mp hy with hySA | hyB
    · exact hSA_indep hxSA hySA hxy hab
    · exact hno_cross y hyB x hxSA hab.symm
    · exact hno_cross x hxB y hySA hab
    · exact hB_indep hxB hyB hxy hab
  have hS'_col : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_swap_alternating c' i₀ hA_indep fun a ha z hz haz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, hQ_step (Finset.mem_filter.mp ha).2
        (mem_alternatingUnionSet_of_color_eq hz) haz (hne_uv z.2), z.2⟩
  have hS'_card : S'.card = chromaticVertexStability G :=
    le_antisymm hS'_le ((chromaticVertexStability_le_indepChromaticVertexStability G).trans
      (indepChromaticVertexStability_le_card_of_colorable hchi (by omega) hS'_indep hS'_col))
  exact hno_indep S' hS'_card
    ((isIndepChromaticVertexStabilizing_iff_colorable hchi (by omega) hS'_indep).mpr hS'_col)

/-- If the alternating component `P` is `2`-regular and the reinserted component $H_u$ is
isomorphic to $K_{\Delta(G)}$, shifting along `P` yields a minimum stabilizing set `S'` with
unique internal edge `s(u, x*)` whose endpoints share a common neighbor in $H_u$, contradicting
neighborhood disjointness. -/
theorem false_of_isRegularOfDegree_two_of_iso_completeGraph
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : 3 ≤ G.maxDegree) (hchi : G.chromaticNumber = G.maxDegree)
    (hScard : S.card = chromaticVertexStability G)
    (hno_indep : ∀ T : Finset V, T.card = chromaticVertexStability G →
      ¬ IsIndepChromaticVertexStabilizing G (T : Set V))
    (c' : (G.induce ((S : Set V)ᶜ)).Coloring (Fin (G.maxDegree - 1)))
    (i₀ : Fin (G.maxDegree - 1))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → s(a, b) = s(u, v))
    [Fintype ↥(alternatingComponentSet G (S : Set V) c' i₀ u)]
    [DecidableRel (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).Adj]
    (hreg : (G.induce (alternatingComponentSet G (S : Set V) c' i₀ u)).IsRegularOfDegree 2)
    (hiso : Nonempty (G.induce (reinsertComponentSet G (S : Set V) u) ≃g
      completeGraph (Fin G.maxDegree))) :
    False := by
  classical
  let Pset := alternatingComponentSet G (S : Set V) c' i₀ u
  let P := G.induce Pset
  have huP : u ∈ Pset := self_mem_alternatingComponentSet hu
  have hvP : v ∈ Pset := mem_alternatingComponentSet_of_adj huP
    (subset_alternatingUnionSet G (S : Set V) c' i₀ hv) huv
  let A₀ : Finset V := S.filter (· ∈ Pset)
  let A : Finset V := A₀.erase u
  let B : Finset V := Finset.univ.filter fun x : V ↦ x ∈ Pset ∧ x ∉ S
  have huA₀ : u ∈ A₀ := Finset.mem_filter.mpr ⟨hu, huP⟩
  have hvA : v ∈ A := Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_filter.mpr ⟨hv, hvP⟩⟩
  obtain ⟨hB_color, hB_indep⟩ := color_and_isIndepSet_of_subset_alternating c' i₀ (u := u)
    fun b hb ↦ (Finset.mem_filter.mp hb).2
  have hcard_B_adj : ∀ a ∈ Pset,
      #(B.filter (G.Adj a)) = {z : ↥((S : Set V)ᶜ) | G.Adj a z.1 ∧ c' z = i₀}.ncard :=
    fun a haP ↦ by
      let T : Set ↥((S : Set V)ᶜ) := {z : ↥((S : Set V)ᶜ) | G.Adj a z.1 ∧ c' z = i₀}
      have hEq_set : ((B.filter (G.Adj a) : Finset V) : Set V) = Subtype.val '' T := by
        ext b
        simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
          T, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hbP, hbS⟩, hab⟩ ↦ ⟨⟨b, hbS⟩, ⟨hab,
            color_eq_of_mem_alternatingUnionSet_of_notMem
              (alternatingComponentSet_subset G (S : Set V) c' i₀ u hbP) hbS⟩, rfl⟩,
          fun ⟨z, ⟨haz, hcz⟩, hzb⟩ ↦ hzb ▸ ⟨⟨mem_alternatingComponentSet_of_adj haP
            (mem_alternatingUnionSet_of_color_eq hcz) haz, z.2⟩, haz⟩⟩
      rw [← Set.ncard_coe_finset, hEq_set, Set.ncard_image_of_injective T Subtype.val_injective]
  have hsum_B : #((A₀ ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) = 2 * B.card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hcol_b : ∀ b ∈ B, ∑ a ∈ A₀, (if G.Adj a b then 1 else 0) = 2 := fun b hb ↦ by
      obtain ⟨hbP, _⟩ := (Finset.mem_filter.mp hb).2
      rw [← Finset.card_filter]
      have hbij : #(A₀.filter (fun a ↦ G.Adj a b)) = #(P.neighborFinset ⟨b, hbP⟩) :=
        Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2⟩)
          (fun a ha ↦ (mem_neighborFinset P _ _).mpr (Finset.mem_filter.mp ha).2.symm)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun z hz ↦ by
            have hbz : G.Adj b z.1 := (mem_neighborFinset P ⟨b, hbP⟩ z).mp hz
            have hzS : z.1 ∈ S := by
              by_contra hnotS
              exact hB_indep hb (Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2, hnotS⟩)
                hbz.ne hbz
            exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzS, z.2⟩, hbz.symm⟩, rfl⟩)
      rw [hbij, card_neighborFinset_eq_degree, hreg ⟨b, hbP⟩]
    rw [Finset.sum_congr rfl hcol_b, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_A : #((A₀ ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) = 2 * A.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp only [← Finset.card_filter]
    rw [← Finset.add_sum_erase A₀ (fun a ↦ #(B.filter (G.Adj a))) huA₀]
    change #(B.filter (G.Adj u)) + ∑ a ∈ A, #(B.filter (G.Adj a)) = 2 * A.card
    rw [← Finset.add_sum_erase A (fun a ↦ #(B.filter (G.Adj a))) hvA]
    have hu1 : #(B.filter (G.Adj u)) = 1 :=
      (hcard_B_adj u huP).trans (ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hu hv huv i₀)
    have hv1 : #(B.filter (G.Adj v)) = 1 :=
      (hcard_B_adj v hvP).trans
        (ncard_neighbor_color_eq_one_of_adj_mem hchi hScard c' hv hu huv.symm i₀)
    have her2 : ∀ a ∈ A.erase v, #(B.filter (G.Adj a)) = 2 := fun a ha ↦ by
      obtain ⟨hav, haA⟩ := Finset.mem_erase.mp ha
      obtain ⟨hau, haA₀⟩ := Finset.mem_erase.mp haA
      obtain ⟨haS, haP⟩ := Finset.mem_filter.mp haA₀
      have hbij : #(B.filter (G.Adj a)) = #(P.neighborFinset ⟨a, haP⟩) :=
        Finset.card_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1⟩)
          (fun b hb ↦ (mem_neighborFinset P _ _).mpr (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun z hz ↦ by
            have haz : G.Adj a z.1 := (mem_neighborFinset P ⟨a, haP⟩ z).mp hz
            have hzS : z.1 ∉ S := fun hz_in ↦ by
              rcases Sym2.eq_iff.mp (huniq a haS z.1 hz_in haz) with ⟨h1, -⟩ | ⟨h1, -⟩
              · exact hau h1
              · exact hav h1
            exact ⟨z.1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2, hzS⟩, haz⟩, rfl⟩)
      rw [hbij, card_neighborFinset_eq_degree, hreg ⟨a, haP⟩]
    rw [hu1, hv1, Finset.sum_congr rfl her2, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hvA]
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v, hvA⟩
    omega
  have hBA_card : B.card = A.card := by omega
  obtain ⟨xstar, ⟨huxstar, hcxstar⟩, hxstar_uniq⟩ :=
    existsUnique_adj_color_eq_of_adj_mem hchi hScard c' hu hv huv i₀
  have hxstarB : xstar.1 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨mem_alternatingComponentSet_of_adj huP (mem_alternatingUnionSet_of_color_eq hcxstar) huxstar,
      xstar.2⟩⟩
  let S' : Finset V := (S \ A) ∪ B
  have hA_sub : A ⊆ S := (Finset.erase_subset u A₀).trans (Finset.filter_subset _ S)
  have hdisj_SAB : Disjoint (S \ A) B := Finset.disjoint_left.mpr fun x hxSA hxB ↦
    (Finset.mem_filter.mp hxB).2.2 (Finset.mem_sdiff.mp hxSA).1
  have hS'_card : S'.card = chromaticVertexStability G := by
    rw [Finset.card_union_of_disjoint hdisj_SAB, hBA_card,
      Finset.card_sdiff_add_card_eq_card hA_sub, hScard]
  have hA_indep : G.IsIndepSet (A : Set V) :=
    isIndepSet_of_subset_of_notMem huniq hA_sub (Or.inl (Finset.notMem_erase u A₀))
  have hS'_col : (G.induce ((S' : Set V)ᶜ)).Colorable (G.maxDegree - 1) :=
    colorable_swap_alternating c' i₀ hA_indep fun a ha z hz haz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, mem_alternatingComponentSet_of_adj
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
        (mem_alternatingUnionSet_of_color_eq hz) haz, z.2⟩
  have hS'_stab : IsChromaticVertexStabilizing G (S' : Set V) :=
    isChromaticVertexStabilizing_of_card_eq_of_colorable hchi (by omega) hS'_card hS'_col
  have huS' : u ∈ S' := Finset.mem_union_left B
    (Finset.mem_sdiff.mpr ⟨hu, Finset.notMem_erase u A₀⟩)
  have hxstarS' : xstar.1 ∈ S' := Finset.mem_union_right (S \ A) hxstarB
  have hSA_indep : G.IsIndepSet ((S \ A : Finset V) : Set V) :=
    isIndepSet_of_subset_of_notMem huniq Finset.sdiff_subset
      (Or.inr fun h ↦ (Finset.mem_sdiff.mp h).2 hvA)
  have hcross_eq : ∀ a ∈ S \ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = xstar.1 := fun a ha b hb hab ↦ by
    obtain ⟨haS, ha_notA⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbP, hbS⟩ := (Finset.mem_filter.mp hb).2
    have haP : a ∈ Pset := mem_alternatingComponentSet_of_adj hbP
      (subset_alternatingUnionSet G (S : Set V) c' i₀ haS) hab.symm
    have hau : a = u := by
      by_contra hne; exact ha_notA (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haS, haP⟩⟩)
    obtain ⟨_, hcb⟩ := hB_color b hb
    exact ⟨hau, congrArg Subtype.val (hxstar_uniq ⟨b, hbS⟩ ⟨hau ▸ hab, hcb⟩)⟩
  have hS'_uniq : ∀ a ∈ S', ∀ b ∈ S', G.Adj a b → s(a, b) = s(u, xstar.1) :=
    fun a ha b hb hab ↦ by
      rcases Finset.mem_union.mp ha with haSA | haB <;>
        rcases Finset.mem_union.mp hb with hbSA | hbB
      · exact (hSA_indep haSA hbSA hab.ne hab).elim
      · obtain ⟨rfl, rfl⟩ := hcross_eq a haSA b hbB hab; rfl
      · obtain ⟨rfl, rfl⟩ := hcross_eq b hbSA a haB hab.symm; exact Sym2.eq_swap
      · exact (hB_indep haB hbB hab.ne hab).elim
  have hdisj_ux : Disjoint (G.neighborSet u) (G.neighborSet xstar.1) :=
    disjoint_neighborSet_of_adj_mem hdeg hchi hS'_card hS'_stab hno_indep huS' hxstarS' huxstar
      hS'_uniq
  obtain ⟨e⟩ := hiso
  let uH : ↥(reinsertComponentSet G (S : Set V) u) := ⟨u, self_mem_reinsertComponentSet⟩
  let xH : ↥(reinsertComponentSet G (S : Set V) u) :=
    ⟨xstar.1, adj_compl_mem_reinsertComponentSet xstar.2 huxstar⟩
  have hcard_lt : #({e uH, e xH} : Finset (Fin G.maxDegree)) <
      #(Finset.univ : Finset (Fin G.maxDegree)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_insert_le _ _).trans_lt (by rw [Finset.card_singleton]; omega)
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨hku, hkx⟩ := not_or.mp (Finset.mem_insert.not.mp hk_not)
  have hkx' : k ≠ e xH := Finset.mem_singleton.not.mp hkx
  let wH := e.symm k
  have huw : G.Adj u wH.1 := show (G.induce _).Adj uH wH from
    e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact Ne.symm hku)
  have hxw : G.Adj xstar.1 wH.1 := show (G.induce _).Adj xH wH from
    e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact Ne.symm hkx')
  exact Set.disjoint_left.mp hdisj_ux huw hxw

end AlternatingComponentCases

end Papers.arxiv_2108_12994
