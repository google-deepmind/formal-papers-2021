module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2111_07845.ZeroForcing

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cycle Edge Deletion, Spanning Trees, and Pendant-Path Zero Forcing Reductions

Formalizes the cycle-edge deletion lemma, its spanning-tree consequence, the lower bound
$Z(G) \ge 2$ on non-acyclic finite graphs, and the single- and double-pendant-path zero forcing
reductions from Sections 4.1 and 4.2 of Bousquet, Deschamps, Parreau, and Pelayo (*Metric
dimension on sparse graphs and its applications to zero forcing sets*, `arXiv:2111.07845v2`).

## Main declarations

- **Cycle edge deletion and spanning trees**:
  `Papers.arxiv_2111_07845.exists_mem_cycle_zeroForcingNumber_deleteEdges_le`,
  `Papers.arxiv_2111_07845.exists_spanningTree_zeroForcingNumber_le`,
  `Papers.arxiv_2111_07845.two_le_zeroForcingNumber_of_not_isAcyclic`.
- **Pendant-path forcing sequences and edge-deletion reductions**:
  `Papers.arxiv_2111_07845.exists_pendantPath_forcingSeq`,
  `exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_pendantPath`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_adj_le_of_two_pendantPaths`.

## Source correspondence

Corresponds to `main.tex`:

- `` (Section 4.1):
  `Papers.arxiv_2111_07845.exists_mem_cycle_zeroForcingNumber_deleteEdges_le`.
- Proof of `` (Section 4.1, inductive spanning-tree step):
  `Papers.arxiv_2111_07845.exists_spanningTree_zeroForcingNumber_le`.
- `` (Section 4.2):
  `Papers.arxiv_2111_07845.exists_pendantPath_forcingSeq`,
  `exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_pendantPath`.
- Proof of `` (Section 4.2, Case 2 non-acyclic bound and Case 5 Bullet 3):
  `Papers.arxiv_2111_07845.two_le_zeroForcingNumber_of_not_isAcyclic`,
  `Papers.arxiv_2111_07845.zeroForcingNumber_deleteEdges_adj_le_of_two_pendantPaths`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Cycle Edge Deletion, Spanning Trees, and Non-Acyclic Lower Bound -/

section CycleEdgeDeletion

variable {V : Type*}

private lemma exists_mem_cycle_edges_vertex {G : SimpleGraph V} (γ : SimpleCycle G) :
    ∃ v : V, ∃ e ∈ γ.edges, v ∈ e := by
  have hpos : 0 < γ.edges.card := by
    have := γ.three_le_length; rw [SimpleCycle.length_def] at this; omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  exact ⟨e₀.out.1, e₀, he₀, Sym2.out_fst_mem e₀⟩

private lemma exists_two_incident_cycle_edges {G : SimpleGraph V}
    (γ : SimpleCycle G) {u : V} (hu : ∃ e ∈ γ.edges, u ∈ e) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ u ≠ w₁ ∧ u ≠ w₂ ∧ s(u, w₁) ∈ γ.edges ∧ s(u, w₂) ∈ γ.edges := by
  classical
  have hcard : (γ.edges.filter fun e ↦ u ∈ e).card = 2 := γ.card_edges_incident_of_mem hu
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (hcard ▸ Nat.one_lt_two)
  rw [Finset.mem_filter] at he₁ he₂
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp he₁.2
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp he₂.2
  have huw₁ : u ≠ w₁ := fun h ↦ γ.not_isDiag_of_mem_edges he₁.1 (Sym2.mk_isDiag_iff.mpr h)
  have huw₂ : u ≠ w₂ := fun h ↦ γ.not_isDiag_of_mem_edges he₂.1 (Sym2.mk_isDiag_iff.mpr h)
  exact ⟨w₁, w₂, fun h ↦ hne (congrArg (fun x ↦ s(u, x)) h), huw₁, huw₂, he₁.1, he₂.1⟩

private lemma exists_incident_cycle_edge_deleteEdges_le_of_not_both {G : SimpleGraph V}
    (γ : SimpleCycle G) {u : V} (hu : ∃ e ∈ γ.edges, u ∈ e)
    {B : Set V} {L : List (V × V)} (hL : G.IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    (hBcard : B.ncard ≤ G.zeroForcingNumber)
    (hside : (∀ w, s(u, w) ∈ γ.edges → (w, u) ∉ L) ∨
      (∀ w, s(u, w) ∈ γ.edges → (u, w) ∉ L)) :
    ∃ e ∈ γ.edges, u ∈ e ∧ (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber := by
  obtain ⟨w₁, w₂, hwne, _, _, he₁, he₂⟩ := exists_two_incident_cycle_edges γ hu
  have hpick : ((u, w₁) ∉ L ∧ (w₁, u) ∉ L) ∨ ((u, w₂) ∉ L ∧ (w₂, u) ∉ L) := by
    rcases hside with h_in | h_out
    · exact (em ((u, w₁) ∈ L)).elim
        (fun h1 ↦ Or.inr ⟨fun h2 ↦ hwne (isForcingSeq_snd_eq_of_mem hL h1 h2), h_in w₂ he₂⟩)
        (fun h1 ↦ Or.inl ⟨h1, h_in w₁ he₁⟩)
    · exact (em ((w₁, u) ∈ L)).elim
        (fun h1 ↦ Or.inr ⟨h_out w₂ he₂, fun h2 ↦ hwne (isForcingSeq_fst_eq_of_mem hL h1 h2)⟩)
        (fun h1 ↦ Or.inl ⟨h_out w₁ he₁, h1⟩)
  rcases hpick with ⟨hu₁, hw₁⟩ | ⟨hu₂, hw₂⟩
  · exact ⟨s(u, w₁), he₁, Sym2.mem_mk_left u w₁,
      ((G.deleteEdges {s(u, w₁)}).zeroForcingNumber_le_of_isZeroForcingSet
        (isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq hL huniv hu₁ hw₁)).trans hBcard⟩
  · exact ⟨s(u, w₂), he₂, Sym2.mem_mk_left u w₂,
      ((G.deleteEdges {s(u, w₂)}).zeroForcingNumber_le_of_isZeroForcingSet
        (isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq hL huniv hu₂ hw₂)).trans hBcard⟩

/-- **Cycle edge deletion**: for any simple cycle `γ` of a finite simple graph `G`, there exists
an edge `e ∈ γ.edges` such that `(G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber`. -/
theorem exists_mem_cycle_zeroForcingNumber_deleteEdges_le [Finite V]
    {G : SimpleGraph V} (γ : SimpleCycle G) :
    ∃ e ∈ γ.edges, (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L, hL, _, hdisj, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  let S : Set V := {v : V | ∃ e ∈ γ.edges, v ∈ e}
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ S := exists_mem_cycle_edges_vertex γ
  by_cases hSB : (S ∩ B).Nonempty
  · obtain ⟨w, hwS, hwB⟩ := hSB
    obtain ⟨e, he, _, hle⟩ := exists_incident_cycle_edge_deleteEdges_le_of_not_both γ hwS hL
      huniv hBcard.le (Or.inl fun x _ hmem ↦ Set.disjoint_left.mp hdisj hwB
        (List.mem_map.mpr ⟨(x, w), hmem, rfl⟩))
    exact ⟨e, he, hle⟩
  · have hdisjSB : ∀ v ∈ S, v ∉ B := fun v hvS hvB ↦ hSB ⟨v, hvS, hvB⟩
    let I : Finset (Fin L.length) := Finset.univ.filter fun i ↦ L[i].2 ∈ S
    have hIne : I.Nonempty := by
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp
        ((huniv ▸ Set.mem_univ v₀).resolve_left (hdisjSB v₀ hv₀))
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only [Fin.getElem_fin]; rw [hi_eq, hp_eq]; exact hv₀⟩⟩
    obtain ⟨i₀, hi₀, himin⟩ := I.exists_min_image Fin.val hIne
    have hi₀S : L[i₀].2 ∈ S := (Finset.mem_filter.mp hi₀).2
    have hno_in : ∀ x, s(L[i₀].2, x) ∈ γ.edges → (x, L[i₀].2) ∉ L := fun x hx_edge hxL ↦ by
      have hxS : x ∈ S := ⟨s(L[i₀].2, x), hx_edge, Sym2.mem_mk_right _ _⟩
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hxL
      have hki := isForcingSeq_idx_eq_of_snd_eq hL hk i₀.2 (by simp [hk_eq])
      have hfk := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL ⟨k, hk⟩)
      have hx_pref : x ∈ forcingPrefix B L k := by simpa [hk_eq] using hfk.1
      obtain ⟨j, hjlt, hjlt_k, hj_eq⟩ :=
        exists_lt_getElem_snd_of_mem_forcingPrefix hx_pref (hdisjSB x hxS)
      have hjge : i₀.1 ≤ j := himin ⟨j, hjlt⟩ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only [Fin.getElem_fin]; rw [hj_eq]; exact hxS⟩)
      omega
    obtain ⟨e, he, _, hle⟩ := exists_incident_cycle_edge_deleteEdges_le_of_not_both γ hi₀S hL
      huniv hBcard.le (Or.inl hno_in)
    exact ⟨e, he, hle⟩

/-- **Spanning-tree zero forcing reduction**: every finite connected simple graph `G` admits a
spanning tree `T ≤ G` such that `T.zeroForcingNumber ≤ G.zeroForcingNumber`. -/
theorem exists_spanningTree_zeroForcingNumber_le [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.zeroForcingNumber ≤ G.zeroForcingNumber := by
  have hrec : ∀ (n : ℕ) (H : SimpleGraph V), H.Connected → H.edgeSet.ncard = n →
      ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ T.zeroForcingNumber ≤ H.zeroForcingNumber := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hH hcard
      by_cases hAcyc : H.IsAcyclic
      · exact ⟨H, le_rfl, ⟨hH, hAcyc⟩, le_rfl⟩
      · obtain ⟨_, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hAcyc
        obtain ⟨e, he, hZ⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le
          (SimpleCycle.ofWalk c hc)
        have hec : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he
        have hnb : ¬H.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc hec
        have hConn' : (H.deleteEdges {e}).Connected :=
          hH.preconnected.connected_deleteEdges_of_not_isBridge hnb
        have hss : (H.deleteEdges {e}).edgeSet ⊂ H.edgeSet := by
          rw [edgeSet_deleteEdges]
          exact Set.sdiff_singleton_ssubset.mpr (c.edges_subset_edgeSet hec)
        obtain ⟨T, hTH', hTtree, hTZ⟩ := ih _
          (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) (H.deleteEdges {e}) hConn' rfl
        exact ⟨T, hTH'.trans (deleteEdges_le {e}), hTtree, hTZ.trans hZ⟩
  exact hrec G.edgeSet.ncard G hG rfl

/-- Every finite non-acyclic simple graph has zero forcing number at least `2`. -/
theorem two_le_zeroForcingNumber_of_not_isAcyclic [Finite V] {G : SimpleGraph V}
    (h : ¬G.IsAcyclic) : 2 ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨_, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  let γ := SimpleCycle.ofWalk c hc
  let S : Set V := {v : V | ∃ e ∈ γ.edges, v ∈ e}
  obtain ⟨v₀, hv₀⟩ := exists_mem_cycle_edges_vertex γ
  have : Nonempty V := ⟨v₀⟩
  by_contra hlt
  have hZ1 : G.zeroForcingNumber = 1 := by have := G.one_le_zeroForcingNumber; omega
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨w₀, rfl⟩ := Set.ncard_eq_one.mp (hBcard.trans hZ1)
  have hinv : ∀ n : ℕ, ∃ a ∈ (G.zeroForcingStep)^[n] {w₀},
      (∀ x ∈ (G.zeroForcingStep)^[n] {w₀}, x ≠ a →
        ∀ y, G.Adj x y → y ∈ (G.zeroForcingStep)^[n] {w₀}) ∧
      ((G.zeroForcingStep)^[n] {w₀} ∩ S ⊆ {a}) := by
    intro n
    induction n with
    | zero =>
      exact ⟨w₀, Set.mem_singleton w₀, fun x hx hne ↦ absurd (Set.mem_singleton_iff.mp hx) hne,
        Set.inter_subset_left⟩
    | succ n ih =>
      set Bn := (G.zeroForcingStep)^[n] {w₀}
      obtain ⟨a, haB, hclosed, hsubS⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases hforce : ∃ y, G.ZeroForces Bn a y
      · obtain ⟨y, hy⟩ := hforce
        have ha_notS : a ∉ S := fun haS ↦ by
          obtain ⟨w₁, w₂, hwne, haw₁, haw₂, he₁, he₂⟩ := exists_two_incident_cycle_edges γ haS
          have hw₁B : w₁ ∉ Bn := fun hm ↦ haw₁ (Set.mem_singleton_iff.mp (hsubS ⟨hm,
            ⟨s(a, w₁), he₁, Sym2.mem_mk_right a w₁⟩⟩)).symm
          have hw₂B : w₂ ∉ Bn := fun hm ↦ haw₂ (Set.mem_singleton_iff.mp (hsubS ⟨hm,
            ⟨s(a, w₂), he₂, Sym2.mem_mk_right a w₂⟩⟩)).symm
          exact hwne ((hy.2.2.2 w₁ (γ.edges_subset_edgeSet he₁) hw₁B).trans
            (hy.2.2.2 w₂ (γ.edges_subset_edgeSet he₂) hw₂B).symm)
        have hstep : G.zeroForcingStep Bn = insert y Bn := by
          ext z; simp only [mem_zeroForcingStep, Set.mem_insert_iff]
          refine ⟨fun hz ↦ hz.elim Or.inr fun ⟨x, hx⟩ ↦ ?_, fun hz ↦
            hz.elim (fun hzy ↦ Or.inr ⟨a, hzy ▸ hy⟩) Or.inl⟩
          by_cases hxa : x = a
          · exact Or.inl (hy.unique_target (hxa ▸ hx)).symm
          · exact absurd (hclosed x hx.1 hxa z hx.2.2.1) hx.2.1
        rw [hstep]
        refine ⟨y, Set.mem_insert y Bn, fun x hx hxy z hxz ↦ ?_, fun z ⟨hzB, hzS⟩ ↦ ?_⟩
        · have hxB : x ∈ Bn := (Set.mem_insert_iff.mp hx).resolve_left hxy
          by_cases hxa : x = a
          · exact (em (z ∈ Bn)).elim (Set.mem_insert_of_mem y) fun hznot ↦
              Set.mem_insert_iff.mpr (Or.inl (hy.2.2.2 z (hxa ▸ hxz) hznot))
          · exact Set.mem_insert_of_mem y (hclosed x hxB hxa z hxz)
        · rcases Set.mem_insert_iff.mp hzB with rfl | hzBn
          · exact Set.mem_singleton z
          · exact absurd (Set.mem_singleton_iff.mp (hsubS ⟨hzBn, hzS⟩) ▸ hzS) ha_notS
      · have hstep : G.zeroForcingStep Bn = Bn := by
          refine Set.Subset.antisymm (fun z hz ↦ hz.elim id fun ⟨x, hx⟩ ↦ ?_)
            (G.subset_zeroForcingStep Bn)
          by_cases hxa : x = a
          · exact absurd ⟨z, hxa ▸ hx⟩ hforce
          · exact absurd (hclosed x hx.1 hxa z hx.2.2.1) hx.2.1
        rw [hstep]; exact ⟨a, haB, hclosed, hsubS⟩
  obtain ⟨a, _, _, hsubS⟩ := hinv (Nat.card V)
  rw [G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure, (isZeroForcingSet_iff _ _).mp hB,
    Set.univ_inter] at hsubS
  obtain ⟨w₁, w₂, hwne, _, _, he₁, he₂⟩ := exists_two_incident_cycle_edges γ hv₀
  have hw₁a : w₁ = a := Set.mem_singleton_iff.mp (hsubS ⟨s(v₀, w₁), he₁, Sym2.mem_mk_right _ _⟩)
  have hw₂a : w₂ = a := Set.mem_singleton_iff.mp (hsubS ⟨s(v₀, w₂), he₂, Sym2.mem_mk_right _ _⟩)
  exact hwne (hw₁a.trans hw₂a.symm)

end CycleEdgeDeletion

/-! ### 2. Pendant-Path Forcing Sequences and Single/Double Pendant Reductions -/

section PendantPathReductions

variable {V : Type*}

private lemma pred_end_ne_of_isPath {G : SimpleGraph V} {l u : V} {q : G.Walk l u}
    (hq : q.IsPath) (hne : l ≠ u) : q.getVert (q.length - 1) ≠ u := fun heq ↦ by
  have hpos : 0 < q.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (by simpa [h0] using q.getVert_length)
  have hinj := hq.getVert_injOn (by simp) (by simp) (heq.trans q.getVert_length.symm)
  omega

private lemma adj_end_pred_of_ne {G : SimpleGraph V} {l u : V} (q : G.Walk l u) (hne : l ≠ u) :
    G.Adj u (q.getVert (q.length - 1)) := by
  have hpos : 0 < q.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (by simpa [h0] using q.getVert_length)
  have h := (q.adj_getVert_succ (Nat.sub_lt hpos Nat.one_pos)).symm
  rwa [Nat.sub_add_cancel hpos, q.getVert_length] at h

private lemma adj_pendantPath_mem {G : SimpleGraph V} [G.LocallyFinite] {l u : V}
    {q : G.Walk l u} (hq : q.IsPath) (hdeg_l : G.degree l = 1)
    (hdeg_q : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) {k : ℕ} (hk : k < q.length) {w : V}
    (hadj : G.Adj (q.getVert k) w) :
    (k = 0 ∧ w = q.getVert 1) ∨
      (0 < k ∧ (w = q.getVert (k - 1) ∨ w = q.getVert (k + 1))) := by
  classical
  cases k with
  | zero =>
    obtain ⟨_, _, ha_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_l
    exact Or.inl ⟨rfl, (ha_uniq w (by simpa [Walk.getVert_zero] using hadj)).trans
      (ha_uniq (q.getVert 1) (by simpa using q.adj_getVert_succ hk)).symm⟩
  | succ k =>
    right; refine ⟨Nat.succ_pos k, ?_⟩
    have hkne : q.getVert (k + 1) ≠ u := fun heq ↦ by
      have hinj := hq.getVert_injOn (by simp [hk.le]) (by simp) (heq.trans q.getVert_length.symm)
      omega
    have hdeg2 := hdeg_q (q.getVert (k + 1)) (q.getVert_mem_support (k + 1)) hkne
    have ha₁ : G.Adj (q.getVert (k + 1)) (q.getVert k) := (q.adj_getVert_succ (by omega)).symm
    have ha₂ : G.Adj (q.getVert (k + 1)) (q.getVert (k + 2)) := q.adj_getVert_succ hk
    have hne₁₂ : q.getVert k ≠ q.getVert (k + 2) := fun heq ↦ by
      have hinj := hq.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    by_contra hnot
    rcases not_or.mp hnot with ⟨hw₁, hw₂⟩
    simp only [Nat.add_sub_cancel] at hw₁
    have hsub : ({w, q.getVert k, q.getVert (k + 2)} : Finset V) ⊆
        G.neighborFinset (q.getVert (k + 1)) := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({w, q.getVert k, q.getVert (k + 2)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw₁, hw₂]), Finset.card_pair hne₁₂]
    have hle := Finset.card_le_card hsub
    rw [hcard3, card_neighborFinset_eq_degree] at hle; omega

private lemma adj_pendantPath_mem_support {G : SimpleGraph V} [G.LocallyFinite] {l u : V}
    {q : G.Walk l u} (hq : q.IsPath) (hdeg_l : G.degree l = 1)
    (hdeg_q : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) {x w : V}
    (hx : x ∈ q.support) (hxne : x ≠ u) (hadj : G.Adj x w) : w ∈ q.support := by
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  subst hk_eq
  have hklt : k < q.length := lt_of_le_of_ne hk_le fun heq ↦ hxne (heq ▸ q.getVert_length)
  rcases adj_pendantPath_mem hq hdeg_l hdeg_q hklt hadj with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;>
    exact q.getVert_mem_support _

private lemma notMem_cycle_of_pendantPath {G : SimpleGraph V} [G.LocallyFinite]
    (γ : SimpleCycle G) {l u : V} {q : G.Walk l u} (hq : q.IsPath)
    (hdeg_l : G.degree l = 1) (hdeg_q : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) :
    ∀ x ∈ q.support, x ≠ u → ∀ e ∈ γ.edges, x ∉ e := by
  classical
  intro x hx hxne e he hxe
  obtain ⟨k₀, hk₀_eq, hk₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  subst hk₀_eq
  let I : Finset ℕ := (Finset.range (q.length + 1)).filter fun k ↦
    q.getVert k ≠ u ∧ ∃ e ∈ γ.edges, q.getVert k ∈ e
  obtain ⟨k, hkI, hkmin⟩ := I.exists_min_image id ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le), hxne, e, he, hxe⟩⟩
  have hk_range : k < q.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hkI).1
  obtain ⟨hkne, he_ex⟩ := (Finset.mem_filter.mp hkI).2
  have hklt : k < q.length :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp hk_range) fun heq ↦ hkne (heq ▸ q.getVert_length)
  obtain ⟨w₁, w₂, hwne, _, _, he₁, he₂⟩ := exists_two_incident_cycle_edges γ he_ex
  rcases adj_pendantPath_mem hq hdeg_l hdeg_q hklt (γ.edges_subset_edgeSet he₁) with
    ⟨hk0, hw₁_eq⟩ | ⟨_, hw₁_cases⟩
  · subst hk0
    rcases adj_pendantPath_mem hq hdeg_l hdeg_q hklt (γ.edges_subset_edgeSet he₂) with
      ⟨_, hw₂_eq⟩ | ⟨hkpos, _⟩
    · exact hwne (hw₁_eq.trans hw₂_eq.symm)
    · omega
  · rcases adj_pendantPath_mem hq hdeg_l hdeg_q hklt (γ.edges_subset_edgeSet he₂) with
      ⟨hk0, _⟩ | ⟨_, hw₂_cases⟩
    · omega
    · have hpred_cycle : ∃ e' ∈ γ.edges, q.getVert (k - 1) ∈ e' := by
        rcases hw₁_cases with rfl | rfl
        · exact ⟨s(q.getVert k, q.getVert (k - 1)), he₁, Sym2.mem_mk_right _ _⟩
        · rcases hw₂_cases with rfl | rfl
          · exact ⟨s(q.getVert k, q.getVert (k - 1)), he₂, Sym2.mem_mk_right _ _⟩
          · exact absurd rfl hwne
      have hpred_ne : q.getVert (k - 1) ≠ u := fun heq ↦ by
        have hinj := hq.getVert_injOn (by simp; omega) (by simp) (heq.trans q.getVert_length.symm)
        omega
      have hge : k ≤ k - 1 := hkmin (k - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hpred_ne, hpred_cycle⟩)
      omega

/-- Along a pendant path `q : G.Walk l u` from a degree-`1` leaf `l ≠ u` whose vertices outside
`{u}` have degree at most `2`, any set `Z'` containing `l` and omitting `u` admits a forcing
sequence `L_q` that colors `q.support` and ends by forcing `u` from `q.getVert (q.length - 1)`. -/
theorem exists_pendantPath_forcingSeq {G : SimpleGraph V} [G.LocallyFinite]
    {l u : V} {q : G.Walk l u} (hq : q.IsPath) (hne : l ≠ u) (hdeg_l : G.degree l = 1)
    (hdeg_q : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) {Z' : Set V}
    (hlZ : l ∈ Z') (huZ : u ∉ Z') :
    ∃ L_q : List (V × V), G.IsForcingSeq Z' L_q ∧
      Z' ∪ {v | v ∈ L_q.map Prod.snd} = Z' ∪ {v | v ∈ q.support} ∧
      (q.getVert (q.length - 1), u) ∈ L_q := by
  have hrec : ∀ k ≤ q.length, ∃ L_k : List (V × V),
      G.IsForcingSeq Z' L_k ∧
      Z' ∪ {v | v ∈ L_k.map Prod.snd} = Z' ∪ {v | ∃ j, q.getVert j = v ∧ j ≤ k} ∧
      (k = q.length → (q.getVert (q.length - 1), u) ∈ L_k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], G.isForcingSeq_nil Z', ?_, fun h0 ↦
        absurd (by simpa [h0.symm] using q.getVert_length) hne⟩
      ext v
      simp only [List.map_nil, Set.mem_union, Set.mem_ofPred_eq, Nat.le_zero,
        exists_eq_right, Walk.getVert_zero]
      exact ⟨fun hv ↦ hv.elim Or.inl fun h ↦ absurd h List.not_mem_nil,
        fun hv ↦ hv.elim Or.inl fun h ↦ Or.inl (h ▸ hlZ)⟩
    | succ k ih =>
      have hklt : k < q.length := hk
      obtain ⟨L_k, hL_k, hcov_k, _⟩ := ih hklt.le
      set a := q.getVert k
      set b := q.getVert (k + 1)
      set C_k := Z' ∪ {v | v ∈ L_k.map Prod.snd}
      have hcov_mem : ∀ v, v ∈ C_k ↔ v ∈ Z' ∨ ∃ j, q.getVert j = v ∧ j ≤ k :=
        fun v ↦ Set.ext_iff.mp hcov_k v
      by_cases hbC : b ∈ C_k
      · refine ⟨L_k, hL_k, ?_, fun hlen ↦ ?_⟩
        · ext v
          change v ∈ C_k ↔ v ∈ Z' ∨ ∃ j, q.getVert j = v ∧ j ≤ k + 1
          rw [hcov_mem]
          refine ⟨fun hv ↦ hv.imp_right fun ⟨j, hjeq, hj⟩ ↦ ⟨j, hjeq, hj.trans (Nat.le_succ k)⟩,
            fun hv ↦ hv.elim Or.inl fun ⟨j, hjeq, hj⟩ ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
          · exact hjeq ▸ (hcov_mem b).mp hbC
          · exact Or.inr ⟨j, hjeq, Nat.lt_succ_iff.mp hjlt⟩
        · exfalso
          have hbu : b = u := by simp [b, hlen]
          rcases (hcov_mem b).mp hbC with huZ' | ⟨j, hjeq, hj⟩
          · exact huZ (hbu ▸ huZ')
          · have hinj := hq.getVert_injOn (by simp; omega) (by simp)
              ((hjeq.trans hbu).trans q.getVert_length.symm)
            omega
      · have haC : a ∈ C_k := (hcov_mem a).mpr (Or.inr ⟨k, rfl, le_rfl⟩)
        have hstep : G.IsForcingSeq C_k [(a, b)] := by
          rw [isForcingSeq_iff]
          intro ⟨i, hi⟩
          obtain rfl : i = 0 := by simpa using hi
          dsimp; rw [forcingPrefix_zero, zeroForces_iff]
          refine ⟨haC, hbC, q.adj_getVert_succ hklt, fun w haw hwC ↦ ?_⟩
          rcases adj_pendantPath_mem hq hdeg_l hdeg_q hklt haw with ⟨hk0, hweq⟩ | ⟨_, hweq | hweq⟩
          · simp [hk0, hweq, b]
          · exact absurd ((hcov_mem w).mpr (Or.inr ⟨k - 1, hweq.symm, Nat.sub_le k 1⟩)) hwC
          · exact hweq
        refine ⟨L_k ++ [(a, b)], isForcingSeq_append hL_k hstep, ?_, fun hlen ↦ ?_⟩
        · ext v
          simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
            Set.mem_union, Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with hv | hv | rfl
            · exact Or.inl hv
            · exact ((hcov_mem v).mp (Or.inr hv)).imp_right
                fun ⟨j, hjeq, hj⟩ ↦ ⟨j, hjeq, hj.trans (Nat.le_succ k)⟩
            · exact Or.inr ⟨k + 1, rfl, le_rfl⟩
          · rcases h with hv | ⟨j, rfl, hj⟩
            · exact Or.inl hv
            · rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
              · exact Or.inr (Or.inr rfl)
              · exact ((hcov_mem _).mpr
                  (Or.inr ⟨j, rfl, Nat.lt_succ_iff.mp hjlt⟩)).imp_right Or.inl
        · simp only [List.mem_append, List.mem_singleton]; right
          have hbu : b = u := by simp [b, hlen]
          have hka : k = q.length - 1 := by omega
          simp [a, hbu, hka]
  obtain ⟨L_q, hLq, hcov, hlast⟩ := hrec q.length le_rfl
  refine ⟨L_q, hLq, ?_, hlast rfl⟩
  rw [hcov]; ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, Walk.mem_support_iff_exists_getVert]

private lemma exists_first_forced_into_closed {G : SimpleGraph V} {R Z : Set V} {u r₀ : V}
    {L : List (V × V)} (hL : G.IsForcingSeq Z L)
    (huniv : Z ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    (hdisjR : ∀ x ∈ R, x ∉ Z) (hr₀ : r₀ ∈ R)
    (hclosed : ∀ x ∈ R, ∀ w, G.Adj x w → w ∈ R ∨ w = u) :
    ∃ j₀ : Fin L.length, L[j₀].1 = u ∧ L[j₀].2 ∈ R ∧
      ∀ x ∈ R, x ∉ forcingPrefix Z L j₀.1 := by
  classical
  let I : Finset (Fin L.length) := Finset.univ.filter fun i ↦ L[i].2 ∈ R
  have hIne : I.Nonempty := by
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := List.mem_map.mp
      ((huniv ▸ Set.mem_univ r₀).resolve_left (hdisjR r₀ hr₀))
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp₀
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only [Fin.getElem_fin]; rw [hi_eq, hp₀_eq]; exact hr₀⟩⟩
  obtain ⟨j₀, hj₀, hjmin⟩ := I.exists_min_image Fin.val hIne
  have hj₀R : L[j₀].2 ∈ R := (Finset.mem_filter.mp hj₀).2
  have hnot_pref : ∀ x ∈ R, x ∉ forcingPrefix Z L j₀.1 := fun x hxR hxP ↦ by
    obtain ⟨r, hrlt, hr_lt_j, hr_eq⟩ :=
      exists_lt_getElem_snd_of_mem_forcingPrefix hxP (hdisjR x hxR)
    have hrge : j₀.1 ≤ r := hjmin ⟨r, hrlt⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only [Fin.getElem_fin]; rw [hr_eq]; exact hxR⟩)
    omega
  have hfj₀ := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL j₀)
  have hfst_u : L[j₀].1 = u :=
    (hclosed L[j₀].2 hj₀R L[j₀].1 hfj₀.2.2.1.symm).resolve_left fun hm ↦ hnot_pref _ hm hfj₀.1
  exact ⟨j₀, hfst_u, hj₀R, hnot_pref⟩

/-- **Incident cycle-edge deletion from a pendant path**: given a simple cycle `γ` of `G`, a vertex
`u` on `γ`, and a walk `p : G.Walk l u` from a degree-`1` vertex `l ≠ u` whose vertices outside
`{u}` all have degree at most `2`, there exists an edge `e ∈ γ.edges` incident to `u` such that
`(G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber`. -/
theorem exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_pendantPath
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (γ : SimpleCycle G) {u l : V}
    (hu : ∃ e ∈ γ.edges, u ∈ e) (p : G.Walk l u) (hne : l ≠ u) (hdeg_l : G.degree l = 1)
    (hdeg_p : ∀ x ∈ p.support, x ≠ u → G.degree x ≤ 2) :
    ∃ e ∈ γ.edges, u ∈ e ∧ (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber := by
  classical
  let q : G.Walk l u := p.toPath.val
  have hq : q.IsPath := p.toPath.isPath
  have hdeg_q : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2 :=
    fun x hx hxne ↦ hdeg_p x (p.support_toPath_subset_support hx) hxne
  have hnot_cyc : ∀ x ∈ q.support, x ≠ u → ∀ e ∈ γ.edges, x ∉ e :=
    notMem_cycle_of_pendantPath γ hq hdeg_l hdeg_q
  obtain ⟨Z, hZ, hZcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  by_cases huZ : u ∈ Z
  · obtain ⟨L, hL, _, hdisj, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
    exact exists_incident_cycle_edge_deleteEdges_le_of_not_both γ hu hL huniv hZcard.le
      (Or.inl fun w _ hmem ↦ Set.disjoint_left.mp hdisj huZ (List.mem_map.mpr ⟨(w, u), hmem, rfl⟩))
  · by_cases hPZ : ∃ x ∈ q.support, x ≠ u ∧ x ∈ Z
    · obtain ⟨x, hx_supp, _, hxZ⟩ := hPZ
      set Z' : Set V := insert l (Z \ {x})
      have hZ'card : Z'.ncard ≤ G.zeroForcingNumber := by
        have h1 : Z'.ncard ≤ (Z \ {x}).ncard + 1 := Set.ncard_insert_le l (Z \ {x})
        have h2 := Set.ncard_sdiff_singleton_add_one hxZ (Set.toFinite Z); omega
      have huZ' : u ∉ Z' := by rintro (rfl | ⟨hu_mem, _⟩); exacts [hne rfl, huZ hu_mem]
      obtain ⟨L_q, hL_q, hcov_q, hlast_q⟩ :=
        exists_pendantPath_forcingSeq hq hne hdeg_l hdeg_q (Set.mem_insert l _) huZ'
      have hZf_mid : G.IsZeroForcingSet (Z' ∪ {v | v ∈ L_q.map Prod.snd}) :=
        hZ.mono fun z hz ↦ hcov_q ▸
          if hzx : z = x then Or.inr (hzx ▸ hx_supp) else Or.inl (Or.inr ⟨hz, hzx⟩)
      obtain ⟨L_r, hL_r, _, _, huniv_r, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZf_mid
      have hL : G.IsForcingSeq Z' (L_q ++ L_r) := isForcingSeq_append hL_q hL_r
      have huniv : Z' ∪ {v | v ∈ (L_q ++ L_r).map Prod.snd} = Set.univ := by
        rw [show Z' ∪ {v | v ∈ (L_q ++ L_r).map Prod.snd} =
          (Z' ∪ {v | v ∈ L_q.map Prod.snd}) ∪ {v | v ∈ L_r.map Prod.snd} by
          ext v; simp [or_assoc], huniv_r]
      exact exists_incident_cycle_edge_deleteEdges_le_of_not_both γ hu hL huniv hZ'card
        (Or.inl fun w hw hwL ↦ hnot_cyc _ (q.getVert_mem_support _) (pred_end_ne_of_isPath hq hne)
          s(u, w) hw (isForcingSeq_fst_eq_of_mem hL (List.mem_append_left L_r hlast_q) hwL ▸
            Sym2.mem_mk_right u w))
    · obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
      obtain ⟨j₀, hfst_u, ⟨hj₀_supp, hj₀_ne⟩, _⟩ := exists_first_forced_into_closed
        (R := {x | x ∈ q.support ∧ x ≠ u}) hL huniv
        (fun x ⟨hx, hne_x⟩ hxZ ↦ hPZ ⟨x, hx, hne_x, hxZ⟩) ⟨q.start_mem_support, hne⟩
        fun x ⟨hx, hne_x⟩ w hxw ↦ (em (w = u)).symm.imp_left fun hwu ↦
          ⟨adj_pendantPath_mem_support hq hdeg_l hdeg_q hx hne_x hxw, hwu⟩
      exact exists_incident_cycle_edge_deleteEdges_le_of_not_both γ hu hL huniv hZcard.le
        (Or.inr fun w hw hwL ↦ by
          have hpair₀ : L[j₀] = (u, L[j₀].2) := Prod.ext hfst_u rfl
          have hmem₀ : (u, L[j₀].2) ∈ L := hpair₀ ▸ List.getElem_mem j₀.2
          exact hnot_cyc _ hj₀_supp hj₀_ne s(u, w) hw
            (isForcingSeq_snd_eq_of_mem hL hmem₀ hwL ▸ Sym2.mem_mk_right u w))

private lemma eq_start_of_mem_pendantPath_of_degree_eq_one {G : SimpleGraph V} [G.LocallyFinite]
    {l u : V} {q : G.Walk l u} (hq : q.IsPath) {z : V} (hz : z ∈ q.support) (hzne : z ≠ u)
    (hdeg : G.degree z = 1) : z = l := by
  obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hj_lt : j < q.length := lt_of_le_of_ne hj_le fun heq ↦ hzne (heq ▸ q.getVert_length)
  cases j with
  | zero => exact Walk.getVert_zero q
  | succ m =>
    obtain ⟨_, _, ha_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have ha₁ : G.Adj (q.getVert (m + 1)) (q.getVert m) := (q.adj_getVert_succ (by omega)).symm
    have ha₂ : G.Adj (q.getVert (m + 1)) (q.getVert (m + 2)) := q.adj_getVert_succ hj_lt
    have heq : q.getVert m = q.getVert (m + 2) := (ha_uniq _ ha₁).trans (ha_uniq _ ha₂).symm
    have hinj := hq.getVert_injOn (by simp; omega) (by simp; omega) heq
    omega

private lemma end_mem_pendantPath_of_notMem {G : SimpleGraph V} [G.LocallyFinite]
    {l u : V} {q : G.Walk l u} (hq : q.IsPath) (hdeg_l : G.degree l = 1)
    (hp : ∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) :
    ∀ {a b : V} (r : G.Walk a b), a ∈ q.support → u ∉ r.support → b ∈ q.support
  | _, _, .nil, ha, _ => ha
  | _, _, .cons hadj r, ha, hu =>
    end_mem_pendantPath_of_notMem hq hdeg_l hp r
      (adj_pendantPath_mem_support hq hdeg_l hp ha
        (fun h ↦ hu (h ▸ Walk.start_mem_support _)) hadj)
      (fun h ↦ hu (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h))

private lemma pendantPath_disjoint_of_notMem {G : SimpleGraph V} [G.LocallyFinite]
    {l₁ u : V} {q₁ : G.Walk l₁ u} (hq₁ : q₁.IsPath) (hdeg₁ : G.degree l₁ = 1)
    (hp₁ : ∀ x ∈ q₁.support, x ≠ u → G.degree x ≤ 2) :
    ∀ {a v : V} (r : G.Walk a v), u ∉ r.support → v ∉ q₁.support →
      ∀ x ∈ q₁.support, x ∈ r.support → False
  | _, _, .nil, _, hv, _, hx₁, hx₂ =>
    hv ((List.mem_singleton.mp (Walk.support_nil ▸ hx₂)) ▸ hx₁)
  | _, _, .cons hadj r, hu, hv, x, hx₁, hx₂ => by
    rw [Walk.support_cons, List.mem_cons] at hx₂
    have hu' : u ∉ r.support := fun h ↦ hu (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)
    rcases hx₂ with rfl | hxr
    · exact hv (end_mem_pendantPath_of_notMem hq₁ hdeg₁ hp₁ (.cons hadj r) hx₁ hu)
    · exact pendantPath_disjoint_of_notMem hq₁ hdeg₁ hp₁ r hu' hv x hx₁ hxr

private lemma start_mem_pendantPath_of_isPath {G : SimpleGraph V} [G.LocallyFinite]
    {l₁ u : V} {q₁ : G.Walk l₁ u} (hq₁ : q₁.IsPath) (hdeg₁ : G.degree l₁ = 1)
    (hp₁ : ∀ x ∈ q₁.support, x ≠ u → G.degree x ≤ 2) :
    ∀ {a : V} (r : G.Walk a u), r.IsPath →
      ∀ x ∈ q₁.support, x ∈ r.support → x ≠ u → a ∈ q₁.support ∧ a ≠ u
  | _, .nil, _, _, _, hx₂, hne => absurd (List.mem_singleton.mp (Walk.support_nil ▸ hx₂)) hne
  | a, .cons hadj r, hr, x, hx₁, hx₂, hne => by
    obtain ⟨hr', ha_not⟩ := (Walk.cons_isPath_iff hadj r).mp hr
    have ha_ne : a ≠ u := fun h ↦ ha_not (h ▸ r.end_mem_support)
    rw [Walk.support_cons, List.mem_cons] at hx₂
    rcases hx₂ with rfl | hxr
    · exact ⟨hx₁, ha_ne⟩
    · obtain ⟨hb_mem, hb_ne⟩ :=
        start_mem_pendantPath_of_isPath hq₁ hdeg₁ hp₁ r hr' x hx₁ hxr hne
      exact ⟨adj_pendantPath_mem_support hq₁ hdeg₁ hp₁ hb_mem hb_ne hadj.symm, ha_ne⟩

private lemma eq_end_of_mem_two_pendantPaths {G : SimpleGraph V} [G.LocallyFinite]
    {l₁ l₂ u : V} {q₁ : G.Walk l₁ u} {q₂ : G.Walk l₂ u} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hdeg₁ : G.degree l₁ = 1) (hdeg₂ : G.degree l₂ = 1)
    (hp₁ : ∀ x ∈ q₁.support, x ≠ u → G.degree x ≤ 2) (hne_l : l₁ ≠ l₂)
    {x : V} (hx₁ : x ∈ q₁.support) (hx₂ : x ∈ q₂.support) : x = u := by
  by_contra hne
  obtain ⟨hl₂_mem, hl₂_ne⟩ :=
    start_mem_pendantPath_of_isPath hq₁ hdeg₁ hp₁ q₂ hq₂ x hx₁ hx₂ hne
  exact hne_l (eq_start_of_mem_pendantPath_of_degree_eq_one hq₁ hl₂_mem hl₂_ne hdeg₂).symm

private lemma three_le_degree_of_two_pendantPaths {G : SimpleGraph V} [G.LocallyFinite]
    {l₁ l₂ v u : V} {q₁ : G.Walk l₁ v} {q₂ : G.Walk l₂ v} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hne₁ : l₁ ≠ v) (hne₂ : l₂ ≠ v) (hdeg₁ : G.degree l₁ = 1) (hdeg₂ : G.degree l₂ = 1)
    (hp₁ : ∀ x ∈ q₁.support, x ≠ v → G.degree x ≤ 2) (hne_l : l₁ ≠ l₂)
    (hvu : G.Adj v u) (hu₁ : u ∉ q₁.support) (hu₂ : u ∉ q₂.support) :
    3 ≤ G.degree v := by
  classical
  set b₁ := q₁.getVert (q₁.length - 1)
  set b₂ := q₂.getVert (q₂.length - 1)
  have hb₁_adj : G.Adj v b₁ := adj_end_pred_of_ne q₁ hne₁
  have hb₂_adj : G.Adj v b₂ := adj_end_pred_of_ne q₂ hne₂
  have hb₁₂ : b₁ ≠ b₂ := fun heq ↦ pred_end_ne_of_isPath hq₁ hne₁
    (eq_end_of_mem_two_pendantPaths hq₁ hq₂ hdeg₁ hdeg₂ hp₁ hne_l (q₁.getVert_mem_support _)
      (by change b₁ ∈ q₂.support; rw [heq]; exact q₂.getVert_mem_support _))
  have hub₁ : u ≠ b₁ := fun heq ↦ hu₁ (heq ▸ q₁.getVert_mem_support _)
  have hub₂ : u ≠ b₂ := fun heq ↦ hu₂ (heq ▸ q₂.getVert_mem_support _)
  have hsub : ({u, b₁, b₂} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({u, b₁, b₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hub₁, hub₂]), Finset.card_pair hb₁₂]
  have hle := Finset.card_le_card hsub
  rwa [hcard, card_neighborFinset_eq_degree] at hle

private lemma exists_mem_two_pendantPaths_of_isZeroForcingSet [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {l₁ l₂ u : V} {q₁ : G.Walk l₁ u} {q₂ : G.Walk l₂ u}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hne₁ : l₁ ≠ u) (hne₂ : l₂ ≠ u)
    (hdeg₁ : G.degree l₁ = 1) (hdeg₂ : G.degree l₂ = 1)
    (hp₁ : ∀ x ∈ q₁.support, x ≠ u → G.degree x ≤ 2)
    (hp₂ : ∀ x ∈ q₂.support, x ≠ u → G.degree x ≤ 2) (hne_l : l₁ ≠ l₂)
    {Z : Set V} (hZ : G.IsZeroForcingSet Z) :
    ∃ l : V, ∃ q : G.Walk l u, q.IsPath ∧ l ≠ u ∧ G.degree l = 1 ∧
      (∀ x ∈ q.support, x ≠ u → G.degree x ≤ 2) ∧ ∃ x ∈ q.support, x ≠ u ∧ x ∈ Z := by
  classical
  by_cases h₁ : ∃ x ∈ q₁.support, x ≠ u ∧ x ∈ Z
  · exact ⟨l₁, q₁, hq₁, hne₁, hdeg₁, hp₁, h₁⟩
  by_cases h₂ : ∃ x ∈ q₂.support, x ≠ u ∧ x ∈ Z
  · exact ⟨l₂, q₂, hq₂, hne₂, hdeg₂, hp₂, h₂⟩
  exfalso
  let R : Set V := {x | (x ∈ q₁.support ∨ x ∈ q₂.support) ∧ x ≠ u}
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
  obtain ⟨j₀, hfst_eq, _, hnot_pref⟩ := exists_first_forced_into_closed (R := R) hL huniv
    (fun x ⟨hx, hne⟩ hxZ ↦ hx.elim (fun hm ↦ h₁ ⟨x, hm, hne, hxZ⟩) (fun hm ↦ h₂ ⟨x, hm, hne, hxZ⟩))
    ⟨Or.inl q₁.start_mem_support, hne₁⟩ fun x ⟨hx, hne⟩ w hxw ↦
      (em (w = u)).symm.imp_left fun hwu ↦
        ⟨hx.imp (fun hm ↦ adj_pendantPath_mem_support hq₁ hdeg₁ hp₁ hm hne hxw)
          (fun hm ↦ adj_pendantPath_mem_support hq₂ hdeg₂ hp₂ hm hne hxw), hwu⟩
  have hfj₀ := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL j₀)
  set a₁ := q₁.getVert (q₁.length - 1)
  set a₂ := q₂.getVert (q₂.length - 1)
  have ha₁R : a₁ ∈ R := ⟨Or.inl (q₁.getVert_mem_support _), pred_end_ne_of_isPath hq₁ hne₁⟩
  have ha₂R : a₂ ∈ R := ⟨Or.inr (q₂.getVert_mem_support _), pred_end_ne_of_isPath hq₂ hne₂⟩
  have ha₁_eq : a₁ = L[j₀].2 :=
    hfj₀.2.2.2 a₁ (hfst_eq ▸ adj_end_pred_of_ne q₁ hne₁) (hnot_pref a₁ ha₁R)
  have ha₂_eq : a₂ = L[j₀].2 :=
    hfj₀.2.2.2 a₂ (hfst_eq ▸ adj_end_pred_of_ne q₂ hne₂) (hnot_pref a₂ ha₂R)
  exact ha₁R.2 (eq_end_of_mem_two_pendantPaths hq₁ hq₂ hdeg₁ hdeg₂ hp₁ hne_l
    (q₁.getVert_mem_support _) (by rw [ha₁_eq.trans ha₂_eq.symm]; exact q₂.getVert_mem_support _))

private lemma exists_swap_leaf_subset [Finite V] {S Z : Set V} {u l x : V}
    (hne : l ≠ u) (hlS : l ∈ S) (hxS : x ∈ S) (hxZ : x ∈ Z) :
    ∃ Z' : Set V, Z'.ncard ≤ Z.ncard ∧ (∀ z ∉ S, z ∈ Z' ↔ z ∈ Z) ∧
      (u ∈ Z' ∨ l ∈ Z') ∧ (u ∈ Z' → ∀ z ∈ S, z ∈ Z → z ∈ Z') := by
  classical
  by_cases huZ : u ∈ Z
  · exact ⟨Z, le_rfl, fun _ _ ↦ Iff.rfl, Or.inl huZ, fun _ _ _ hz ↦ hz⟩
  · refine ⟨insert l (Z \ {x}), ?_, fun z hz ↦ ?_, Or.inr (Set.mem_insert l _), fun hu' ↦ ?_⟩
    · have := Set.ncard_insert_le l (Z \ {x})
      have := Set.ncard_sdiff_singleton_add_one hxZ (Set.toFinite Z); omega
    · simp [show z ≠ l from fun h ↦ hz (h ▸ hlS), show z ≠ x from fun h ↦ hz (h ▸ hxS)]
    · rcases Set.mem_insert_iff.mp hu' with rfl | ⟨hu_mem, _⟩
      · exact absurd rfl hne
      · exact absurd hu_mem huZ

private lemma exists_pendantPath_run_avoid {G : SimpleGraph V} [G.LocallyFinite]
    {l w other : V} {q : G.Walk l w} (hq : q.IsPath) (hne : l ≠ w) (hdeg_l : G.degree l = 1)
    (hdeg_q : ∀ x ∈ q.support, x ≠ w → G.degree x ≤ 2) (hother : other ∉ q.support)
    {B : Set V} (hBw : w ∈ B ∨ l ∈ B) :
    ∃ L_q : List (V × V), G.IsForcingSeq B L_q ∧
      w ∈ B ∪ {y | y ∈ L_q.map Prod.snd} ∧
      {y | y ∈ L_q.map Prod.snd} ⊆ {y | y ∈ q.support} ∧
      (w ∉ B → {y | y ∈ q.support} ⊆ B ∪ {y | y ∈ L_q.map Prod.snd}) ∧
      (w, other) ∉ L_q ∧ (other, w) ∉ L_q := by
  by_cases hw : w ∈ B
  · exact ⟨[], G.isForcingSeq_nil B, Or.inl hw, by simp, fun hnot ↦ absurd hw hnot, by simp⟩
  · obtain ⟨L_q, hLq, hcov, hlast⟩ :=
      exists_pendantPath_forcingSeq hq hne hdeg_l hdeg_q (hBw.resolve_left hw) hw
    have hsub : {y | y ∈ L_q.map Prod.snd} ⊆ {y | y ∈ q.support} := fun y hy ↦ by
      have hy_notB : y ∉ B := Set.disjoint_right.mp hLq.disjoint_targets hy
      exact ((Set.ext_iff.mp hcov y).mp (Or.inr hy)).resolve_left hy_notB
    refine ⟨L_q, hLq, hcov ▸ Or.inr q.end_mem_support, hsub, fun _ y hy ↦ hcov ▸ Or.inr hy,
      fun hwo ↦ hother (hsub (List.mem_map.mpr ⟨(w, other), hwo, rfl⟩)), fun how ↦ ?_⟩
    exact hother (isForcingSeq_fst_eq_of_mem hLq hlast how ▸ q.getVert_mem_support _)

/-- **Adjacent double-pendant edge deletion**: if `u` and `v` are adjacent in a finite locally
finite graph `G` with `3 ≤ G.degree u`, `u` has two pendant walks `p_u₁, p_u₂` from distinct
degree-`1` leaves `l_u₁ ≠ l_u₂`, and `v` has two pendant walks `p_v₁, p_v₂` from distinct
degree-`1` leaves `l_v₁ ≠ l_v₂`, then
`(G.deleteEdges {s(u, v)}).zeroForcingNumber ≤ G.zeroForcingNumber`. -/
theorem zeroForcingNumber_deleteEdges_adj_le_of_two_pendantPaths [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {u v l_u₁ l_u₂ l_v₁ l_v₂ : V}
    (huv : G.Adj u v) (hdeg_u : 3 ≤ G.degree u)
    (p_u₁ : G.Walk l_u₁ u) (hne_u₁ : l_u₁ ≠ u) (hdeg_lu₁ : G.degree l_u₁ = 1)
    (hp_u₁ : ∀ x ∈ p_u₁.support, x ≠ u → G.degree x ≤ 2)
    (p_u₂ : G.Walk l_u₂ u) (hne_u₂ : l_u₂ ≠ u) (hdeg_lu₂ : G.degree l_u₂ = 1)
    (hp_u₂ : ∀ x ∈ p_u₂.support, x ≠ u → G.degree x ≤ 2) (hne_lu : l_u₁ ≠ l_u₂)
    (p_v₁ : G.Walk l_v₁ v) (hne_v₁ : l_v₁ ≠ v) (hdeg_lv₁ : G.degree l_v₁ = 1)
    (hp_v₁ : ∀ x ∈ p_v₁.support, x ≠ v → G.degree x ≤ 2)
    (p_v₂ : G.Walk l_v₂ v) (hne_v₂ : l_v₂ ≠ v) (hdeg_lv₂ : G.degree l_v₂ = 1)
    (hp_v₂ : ∀ x ∈ p_v₂.support, x ≠ v → G.degree x ≤ 2) (hne_lv : l_v₁ ≠ l_v₂) :
    (G.deleteEdges {s(u, v)}).zeroForcingNumber ≤ G.zeroForcingNumber := by
  classical
  have hu_not_v₁ : u ∉ p_v₁.toPath.val.support := fun hu ↦
    not_lt_of_ge (hp_v₁ u (p_v₁.support_toPath_subset_support hu) huv.ne) hdeg_u
  have hu_not_v₂ : u ∉ p_v₂.toPath.val.support := fun hu ↦
    not_lt_of_ge (hp_v₂ u (p_v₂.support_toPath_subset_support hu) huv.ne) hdeg_u
  have hdeg_v : 3 ≤ G.degree v := three_le_degree_of_two_pendantPaths
    p_v₁.toPath.isPath p_v₂.toPath.isPath hne_v₁ hne_v₂ hdeg_lv₁ hdeg_lv₂
    (fun x hx ↦ hp_v₁ x (p_v₁.support_toPath_subset_support hx)) hne_lv huv.symm
    hu_not_v₁ hu_not_v₂
  obtain ⟨Z, hZ, hZcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨l_u, q_u, hq_u, hne_u, hdeg_lu, hp_u, x_u, hxu_supp, _, hxu_Z⟩ :=
    exists_mem_two_pendantPaths_of_isZeroForcingSet p_u₁.toPath.isPath p_u₂.toPath.isPath
      hne_u₁ hne_u₂ hdeg_lu₁ hdeg_lu₂
      (fun x hx ↦ hp_u₁ x (p_u₁.support_toPath_subset_support hx))
      (fun x hx ↦ hp_u₂ x (p_u₂.support_toPath_subset_support hx)) hne_lu hZ
  obtain ⟨l_v, q_v, hq_v, hne_v, hdeg_lv, hp_v, x_v, hxv_supp, _, hxv_Z⟩ :=
    exists_mem_two_pendantPaths_of_isZeroForcingSet p_v₁.toPath.isPath p_v₂.toPath.isPath
      hne_v₁ hne_v₂ hdeg_lv₁ hdeg_lv₂
      (fun x hx ↦ hp_v₁ x (p_v₁.support_toPath_subset_support hx))
      (fun x hx ↦ hp_v₂ x (p_v₂.support_toPath_subset_support hx)) hne_lv hZ
  have hu_qv : u ∉ q_v.support := fun hu ↦ not_lt_of_ge (hp_v u hu huv.ne) hdeg_u
  have hv_qu : v ∉ q_u.support := fun hv ↦ not_lt_of_ge (hp_u v hv huv.ne.symm) hdeg_v
  have hdisj : ∀ z, z ∈ q_u.support → z ∈ q_v.support → False :=
    pendantPath_disjoint_of_notMem hq_u hdeg_lu hp_u q_v hu_qv hv_qu
  obtain ⟨Z₁, hZ₁_card, hZ₁_out, hu_Z₁, hu_keep⟩ :=
    exists_swap_leaf_subset (S := {z | z ∈ q_u.support}) hne_u q_u.start_mem_support hxu_supp hxu_Z
  have hxv_Z₁ : x_v ∈ Z₁ := (hZ₁_out x_v (fun h ↦ hdisj x_v h hxv_supp)).mpr hxv_Z
  obtain ⟨Z₂, hZ₂_card, hZ₂_out, hv_Z₂, hv_keep⟩ :=
    exists_swap_leaf_subset (S := {z | z ∈ q_v.support}) hne_v q_v.start_mem_support hxv_supp hxv_Z₁
  have hu_Z₂ : u ∈ Z₂ ∨ l_u ∈ Z₂ := by
    rwa [hZ₂_out u (fun h ↦ hdisj u q_u.end_mem_support h),
      hZ₂_out l_u (fun h ↦ hdisj l_u q_u.start_mem_support h)]
  obtain ⟨L_u, hLu, hu_C₁, hLu_sub, hLu_cov, huv_Lu, hvu_Lu⟩ :=
    exists_pendantPath_run_avoid hq_u hne_u hdeg_lu hp_u hv_qu hu_Z₂
  set C₁ := Z₂ ∪ {y | y ∈ L_u.map Prod.snd}
  have hC₁_out : ∀ z ∉ q_u.support, z ∈ C₁ ↔ z ∈ Z₂ := fun z hz ↦
    ⟨fun h ↦ h.resolve_right fun hm ↦ hz (hLu_sub hm), Or.inl⟩
  have hv_C₁ : v ∈ C₁ ∨ l_v ∈ C₁ := by
    rwa [hC₁_out v hv_qu, hC₁_out l_v (fun h ↦ hdisj l_v h q_v.start_mem_support)]
  obtain ⟨L_v, hLv, hv_C₂, _, hLv_cov, hvu_Lv, huv_Lv⟩ :=
    exists_pendantPath_run_avoid hq_v hne_v hdeg_lv hp_v hu_qv hv_C₁
  set C₂ := C₁ ∪ {y | y ∈ L_v.map Prod.snd}
  have hZ_sub : Z ⊆ C₂ := fun z hz ↦ by
    by_cases hzv : z ∈ q_v.support
    · have hzu : z ∉ q_u.support := fun h ↦ hdisj z h hzv
      exact (em (v ∈ C₁)).elim
        (fun hvC₁ ↦ Or.inl (Or.inl
          (hv_keep ((hC₁_out v hv_qu).mp hvC₁) z hzv ((hZ₁_out z hzu).mpr hz))))
        (fun hvC₁ ↦ hLv_cov hvC₁ hzv)
    · refine Or.inl ?_
      by_cases hzu : z ∈ q_u.support
      · exact (em (u ∈ Z₂)).elim
          (fun huZ₂ ↦ Or.inl ((hZ₂_out z hzv).mpr
            (hu_keep ((hZ₂_out u (fun h ↦ hdisj u q_u.end_mem_support h)).mp huZ₂) z hzu hz)))
          (fun huZ₂ ↦ hLu_cov huZ₂ hzu)
      · exact Or.inl ((hZ₂_out z hzv).mpr ((hZ₁_out z hzu).mpr hz))
  obtain ⟨L_r, hLr, _, hdisj_r, huniv_r, _⟩ :=
    exists_isForcingSeq_of_isZeroForcingSet (hZ.mono hZ_sub)
  have hL : G.IsForcingSeq Z₂ ((L_u ++ L_v) ++ L_r) :=
    isForcingSeq_append (isForcingSeq_append hLu hLv) (by
      rwa [show Z₂ ∪ {v | v ∈ (L_u ++ L_v).map Prod.snd} = C₂ by
        ext x; simp [C₂, C₁, or_assoc]])
  have huniv : Z₂ ∪ {w | w ∈ ((L_u ++ L_v) ++ L_r).map Prod.snd} = Set.univ := by
    rw [show Z₂ ∪ {w | w ∈ ((L_u ++ L_v) ++ L_r).map Prod.snd} =
        C₂ ∪ {w | w ∈ L_r.map Prod.snd} by ext x; simp [C₂, C₁, or_assoc], huniv_r]
  have huv_not : (u, v) ∉ (L_u ++ L_v) ++ L_r := by
    simp only [List.mem_append, not_or]
    exact ⟨⟨huv_Lu, huv_Lv⟩, fun h ↦ Set.disjoint_left.mp hdisj_r hv_C₂
      (List.mem_map.mpr ⟨(u, v), h, rfl⟩)⟩
  have hvu_not : (v, u) ∉ (L_u ++ L_v) ++ L_r := by
    simp only [List.mem_append, not_or]
    exact ⟨⟨hvu_Lu, hvu_Lv⟩, fun h ↦ Set.disjoint_left.mp hdisj_r (Or.inl hu_C₁)
      (List.mem_map.mpr ⟨(v, u), h, rfl⟩)⟩
  exact ((G.deleteEdges {s(u, v)}).zeroForcingNumber_le_of_isZeroForcingSet
    (isZeroForcingSet_deleteEdges_of_not_mem_forcingSeq hL huniv huv_not hvu_not)).trans
    (hZ₂_card.trans (hZ₁_card.trans hZcard.le))

end PendantPathReductions

end Papers.arxiv_2111_07845
