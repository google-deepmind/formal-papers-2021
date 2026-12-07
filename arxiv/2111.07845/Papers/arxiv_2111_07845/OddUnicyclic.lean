module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2111_07845.OddUnicyclicCases

import Papers.arxiv_2111_07845.CycleEdgeDeletion
import Papers.arxiv_2111_07845.LowerBoundEdge
import Papers.arxiv_2111_07845.TreeZeroForcing
import Papers.arxiv_2111_07845.ZeroForcingCycles

/-!
# Metric Dimension and Zero Forcing Number on Odd Unicyclic Graphs

Formalizes Cases 4 and 5 and the main inequality $\dim(G) \le Z(G)$ on every finite odd unicyclic
graph `G` (``), together with a concrete non-degenerate 5-vertex odd unicyclic
witness, from Section 4.2 of Bousquet, Deschamps, Parreau, and Pelayo, *Metric dimension on sparse
graphs and its applications to zero forcing sets* (`arXiv:2111.07845v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2111_07845.isOddUnicyclic_case4_no_adj_rootedTreeBranches`,
  `Papers.arxiv_2111_07845.isOddUnicyclic_case5_adj_rootedTreeBranches`: mixed rooted-tree and
  rooted-path branch cases via cycle-edge deletion and strict tree inequality.
* `Papers.arxiv_2111_07845.isOddUnicyclic_metricDim_le_zeroForcingNumber`: every finite odd
  unicyclic graph `G` satisfies `G.metricDim ≤ G.zeroForcingNumber`.
* `Papers.arxiv_2111_07845.oddUnicyclicBullGraph`,
  `Papers.arxiv_2111_07845.isOddUnicyclic_oddUnicyclicBullGraph`,
  `Papers.arxiv_2111_07845.oddUnicyclicBullGraph_metricDim_le_zeroForcingNumber`: concrete
  non-degenerate 5-vertex odd unicyclic bull graph witness.

## Source correspondence

Corresponds to `main.tex`:

* `` (`main.tex` lines 870–915, including Cases 4 and 5 on lines 898–915):
  `Papers.arxiv_2111_07845.isOddUnicyclic_case4_no_adj_rootedTreeBranches`,
  `Papers.arxiv_2111_07845.isOddUnicyclic_case5_adj_rootedTreeBranches`,
  `Papers.arxiv_2111_07845.isOddUnicyclic_metricDim_le_zeroForcingNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Mixed Rooted-Tree and Rooted-Path Configurations and Main Inequality -/

section CasesFourAndFive

variable {V : Type*} [Fintype V]

private lemma metricDim_le_of_deleteEdges_violation {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    [DecidableRel (G.deleteEdges {e}).Adj]
    (hZ : (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber)
    {u₀ : V} (hu₀ : u₀ ∈ cycleVerts γ)
    (htree_u₀ : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u₀)
    {z : V} (hz_viol : IsInteriorDegTwoVertex (G.deleteEdges {e}) z ∨
      (IsMajorVertex (G.deleteEdges {e}) z ∧ terminalDegree (G.deleteEdges {e}) z ≤ 1)) :
    G.metricDim ≤ G.zeroForcingNumber := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  have hle_del := metricDim_le_metricDim_deleteEdges_add_one hG.isUnicyclic.1 γ hdisj he
  have hT' : (G.deleteEdges {e}).IsTree := hG.isUnicyclic.deleteEdge_isTree_of_mem he
  obtain ⟨r₀, -, hr₀_maj⟩ :=
    exists_major_in_deleteEdges_of_isRootedTreeBranch hG.isUnicyclic γ he hu₀ htree_u₀
  have hnp : ¬ IsPathGraph (G.deleteEdges {e}) := fun hp ↦ by
    have hle2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT'.isAcyclic).mp hp).2 r₀
    have := hr₀_maj.three_le_degree; omega
  have hne_eq :
      (G.deleteEdges {e}).metricDim ≠ (G.deleteEdges {e}).zeroForcingNumber := fun heq ↦ by
    obtain ⟨hno_int, hmaj2⟩ :=
      (isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph hT' hnp).mp heq
    rcases hz_viol with hz2 | ⟨hzm, hter1⟩
    · exact hno_int z hz2
    · have := hmaj2 z hzm; omega
  have hle_tree := isTree_metricDim_le_zeroForcingNumber hT'
  omega

private lemma mem_bridgeReachSet_of_branch_walk_avoid {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    {u r n z : V} (hu : u ∈ cycleVerts γ) (hz : z ∈ cycleVerts γ) (huz : u ≠ z)
    (hr : r ∈ cycleBranchSet hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u)
    (q_un : (G.deleteEdges {e}).Walk u n) (hz_not_q : z ∉ q_un.support) :
    r ∈ (G.deleteEdges {e}).bridgeReachSet n z := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG γ
  obtain ⟨q_ru⟩ := (mem_cycleBranchSet_iff_reachable hG.1 γ hdisj hu).mp hr
  have hle_e : G.deleteEdges (γ.edges : Set (Sym2 V)) ≤ G.deleteEdges {e} :=
    deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))
  set w_full := q_un.reverse.append (q_ru.mapLe hle_e).reverse
  refine mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨w_full, fun hed ↦ ?_⟩)
  have hz_s := w_full.mem_support_of_mem_edges hed (Sym2.mem_mk_right n z)
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
    Walk.support_reverse, List.mem_reverse, Walk.support_mapLe_eq_support] at hz_s
  refine hz_s.elim hz_not_q fun hzm ↦ huz ?_
  have hz_br : z ∈ cycleBranchSet hG.1 γ hdisj u :=
    (mem_cycleBranchSet_iff_reachable hG.1 γ hdisj hu).mpr
      ((Walk.reachable_of_mem_support q_ru.start_mem_support hzm).symm.trans
        ((mem_cycleBranchSet_iff_reachable hG.1 γ hdisj hu).mp hr))
  exact (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG.1 γ hdisj hz_br hz).symm

private lemma violation_of_between_rootedTreeBranches {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    (hZ : (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber)
    {v_e : Fin γ.length → V} (hv_inj : Function.Injective v_e)
    (hv_range : Set.range v_e = cycleVerts γ)
    (hdist' : ∀ i j : Fin γ.length, i ≤ j →
      (G.deleteEdges {e}).dist (v_e i) (v_e j) = j.1 - i.1)
    {i₁ j i₂ : Fin γ.length} (hi₁j : i₁.1 < j.1) (hji₂ : j.1 < i₂.1)
    (ht₁ : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) (v_e i₁))
    (ht₂ : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) (v_e i₂))
    (hp_j : IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) (v_e j)) :
    G.metricDim ≤ G.zeroForcingNumber := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  set T' := G.deleteEdges {e}
  have hT' : T'.IsTree := hG.isUnicyclic.deleteEdge_isTree_of_mem he
  have hmem_c : ∀ k : Fin γ.length, v_e k ∈ cycleVerts γ := fun k ↦ hv_range ▸ Set.mem_range_self k
  have hlt_i₂ := i₂.isLt
  let idx₁ : Fin γ.length := ⟨j.1 - 1, by omega⟩
  let idx₂ : Fin γ.length := ⟨j.1 + 1, by omega⟩
  have ha₁ : T'.Adj (v_e j) (v_e idx₁) := dist_eq_one_iff_adj.mp (by
    rw [SimpleGraph.dist_comm, hdist' idx₁ j (Fin.le_def.mpr (by dsimp [idx₁]; omega))]
    dsimp [idx₁]; omega)
  have ha₂ : T'.Adj (v_e j) (v_e idx₂) := dist_eq_one_iff_adj.mp (by
    rw [hdist' j idx₂ (Fin.le_def.mpr (by dsimp [idx₂]; omega))]; dsimp [idx₂]; omega)
  obtain ⟨r₁, hr₁_br, hr₁_maj⟩ :=
    exists_major_in_deleteEdges_of_isRootedTreeBranch hG.isUnicyclic γ he (hmem_c i₁) ht₁
  obtain ⟨r₂, hr₂_br, hr₂_maj⟩ :=
    exists_major_in_deleteEdges_of_isRootedTreeBranch hG.isUnicyclic γ he (hmem_c i₂) ht₂
  have hz_not₁ : v_e j ∉ (hT'.uniquePath (v_e i₁) (v_e idx₁)).support := fun hzs ↦ by
    have hd := hT'.dist_add_dist_eq_of_mem_uniquePath_support hzs
    rw [hdist' i₁ j (Fin.le_def.mpr hi₁j.le), SimpleGraph.dist_comm (u := v_e j),
      hdist' idx₁ j (Fin.le_def.mpr (by dsimp [idx₁]; omega)),
      hdist' i₁ idx₁ (Fin.le_def.mpr (by dsimp [idx₁]; omega))] at hd
    dsimp [idx₁] at hd; omega
  have hz_not₂ : v_e j ∉ (hT'.uniquePath (v_e i₂) (v_e idx₂)).support := fun hzs ↦ by
    have hd := hT'.dist_add_dist_eq_of_mem_uniquePath_support hzs
    rw [SimpleGraph.dist_comm (u := v_e i₂) (v := v_e j), hdist' j i₂ (Fin.le_def.mpr hji₂.le),
      hdist' j idx₂ (Fin.le_def.mpr (by dsimp [idx₂]; omega)),
      SimpleGraph.dist_comm (u := v_e i₂) (v := v_e idx₂),
      hdist' idx₂ i₂ (Fin.le_def.mpr (by dsimp [idx₂]; omega))] at hd
    dsimp [idx₂] at hd; omega
  have hdeg_le3 : T'.degree (v_e j) ≤ 3 := by
    have hleG : T'.degree (v_e j) ≤ G.degree (v_e j) := by
      rw [← ncard_neighborSet, ← ncard_neighborSet]
      exact Set.ncard_le_ncard (fun _ h ↦ (deleteEdges_adj.mp h).1) (Set.toFinite _)
    exact hleG.trans ((isRootedPathBranch_iff_degree hG.isUnicyclic γ hdisj (hmem_c j)).mp hp_j).1
  exact metricDim_le_of_deleteEdges_violation hG γ he hZ (hmem_c i₁) ht₁
    (violation_of_two_major_neighbors_and_deg_le_three hT' hdeg_le3
      (hv_inj.ne (Fin.ne_of_val_ne (by dsimp [idx₁, idx₂]; omega))) ha₁ ha₂
      ⟨r₁, mem_bridgeReachSet_of_branch_walk_avoid hG.isUnicyclic γ he (hmem_c i₁) (hmem_c j)
        (hv_inj.ne (Fin.ne_of_val_ne hi₁j.ne)) hr₁_br _ hz_not₁, hr₁_maj⟩
      ⟨r₂, mem_bridgeReachSet_of_branch_walk_avoid hG.isUnicyclic γ he (hmem_c i₂) (hmem_c j)
        (hv_inj.ne (Fin.ne_of_val_ne hji₂.ne')) hr₂_br _ hz_not₂, hr₂_maj⟩)

private lemma exists_terminal_in_branch_bridgeReachSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    [instDel : DecidableRel (G.deleteEdges {e}).Adj] {u b : V} (hu : u ∈ cycleVerts γ)
    (hb : b ∈ cycleBranchSet hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u)
    (hbu : b ≠ u) (hadj_ub : G.Adj u b)
    (hno_maj : ∀ r ∈ (G.deleteEdges {e}).bridgeReachSet b u,
      ¬ IsMajorVertex (G.deleteEdges {e}) r) :
    ∃ l ∈ (G.deleteEdges {e}).bridgeReachSet b u, IsTerminalOf G l u := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG γ
  let T' := G.deleteEdges {e}
  have hT' : T'.IsTree := hG.deleteEdge_isTree_of_mem he
  have hadj_bu : T'.Adj b u := deleteEdges_adj.mpr ⟨hadj_ub.symm, fun hm ↦
    adj_notMem_cycle_edges_of_mem_cycleBranchSet hG.1 γ hdisj hb
      (self_mem_cycleBranchSet hG.1 γ hdisj hu) hadj_ub.symm
      ((Set.mem_singleton_iff.mp hm) ▸ he)⟩
  have hbr : T'.IsBridge s(b, u) := isAcyclic_iff_forall_adj_isBridge.mp hT'.isAcyclic hadj_bu
  have hsub_br : ∀ y ∈ T'.bridgeReachSet b u,
      y ∈ cycleBranchSet hG.1 γ hdisj u ∧ y ≠ u := fun y hy ↦ by
    refine ⟨by_contra fun hynot ↦ ?_, fun hyu ↦ hbr.notMem_bridgeReachSet (hyu ▸ hy)⟩
    obtain ⟨q⟩ := mem_bridgeReachSet.mp hy
    have hb_root : cycleRoot hG.1 γ hdisj b = u :=
      (mem_cycleBranchSet_iff hG.1 γ hdisj u b).mp hb
    have hy_root_ne : cycleRoot hG.1 γ hdisj y ≠ u :=
      mt (mem_cycleBranchSet_iff hG.1 γ hdisj u y).mpr hynot
    have hu_in := mem_support_cycleRoot_of_ne_branch hG.1 γ hdisj
      (hb_root.trans_ne hy_root_ne.symm) ((q.mapLe (deleteEdges_le _)).mapLe (deleteEdges_le _))
    rw [hb_root, Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support] at hu_in
    exact isBridge_iff.mp hbr (q.takeUntil u hu_in).reachable
  obtain ⟨l, hlB, hlmax⟩ := (Finset.univ.filter (· ∈ T'.bridgeReachSet b u)).exists_max_image
    (T'.dist u) ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, T'.self_mem_bridgeReachSet b u⟩⟩
  have hl_br : l ∈ T'.bridgeReachSet b u := (Finset.mem_filter.mp hlB).2
  have hlu : l ≠ u := (hsub_br l hl_br).2
  have hlen_l := hT'.uniquePath_length_eq_dist l u
  set p := hT'.uniquePath l u
  have hp : p.IsPath := hT'.uniquePath_isPath l u
  have hp_in_br : ∀ y ∈ p.support, y ≠ u → y ∈ T'.bridgeReachSet b u := fun y hyp hyu ↦ by
    set q_ly := p.takeUntil y hyp
    have hu_not : u ∉ q_ly.support := fun huq ↦ by
      have hq_eq := hT'.uniquePath_eq_of_isPath (hp.takeUntil hyp)
      have huq' : u ∈ (hT'.uniquePath l y).support := hq_eq ▸ huq
      have hd1 := hT'.dist_add_dist_eq_of_mem_uniquePath_support huq'
      have hd2 := hT'.dist_add_dist_eq_of_mem_uniquePath_support hyp
      have hpos := hT'.connected.pos_dist_of_ne hyu.symm; omega
    exact Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hl_br
      (fun hed ↦ hu_not (q_ly.mem_support_of_mem_edges hed (Sym2.mem_mk_right b u)))
      q_ly.end_mem_support
  have hl_deg1 : G.degree l = 1 := by
    rw [← degree_deleteEdges_eq_of_mem_branch_ne hG γ he (hsub_br l hl_br).1 hlu]
    change T'.degree l = 1
    rw [← card_neighborFinset_eq_degree]
    have heq_nb : T'.neighborFinset l = {p.snd} := by
      ext z; rw [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hadj ↦ by_contra fun hne_snd ↦ ?_,
        fun h ↦ h ▸ p.adj_snd (Walk.not_nil_of_ne hlu)⟩
      have hz_not_p : z ∉ p.support := fun hzs ↦
        hne_snd (hT'.isAcyclic.eq_snd_of_adj_start hp hadj hzs)
      have hzu : z ≠ u := fun h ↦ hz_not_p (h ▸ p.end_mem_support)
      have he_ne : s(l, z) ≠ s(b, u) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact hzu h; exact hlu h]
      have hz_br : z ∈ T'.bridgeReachSet b u := (hadj.mem_bridgeReachSet_iff he_ne).mp hl_br
      have hle_max := hlmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_br⟩)
      have hpz : (Walk.cons hadj.symm p).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp, hz_not_p⟩
      have hlen_z : T'.dist z u = p.length + 1 := by
        rw [← hT'.uniquePath_length_eq_dist z u, ← hT'.uniquePath_eq_of_isPath hpz,
          Walk.length_cons]
      rw [SimpleGraph.dist_comm (u := u) (v := z),
        SimpleGraph.dist_comm (u := u) (v := l)] at hle_max
      omega
    rw [heq_nb, Finset.card_singleton]
  have hu_deg3 : 3 ≤ G.degree u := by
    have hdeg := degree_root_eq_ncard_neighborSet_add_two hG.1 γ hdisj hu
    have hb_nb : (⟨b, hb⟩ : cycleBranchSet hG.1 γ hdisj u) ∈
        (cycleBranchGraph hG.1 γ hdisj u).neighborSet
          ⟨u, self_mem_cycleBranchSet hG.1 γ hdisj hu⟩ :=
      (cycleBranchGraph_adj hG.1 γ hdisj ⟨u, _⟩ ⟨b, hb⟩).mpr hadj_ub
    have hpos : 0 < ((cycleBranchGraph hG.1 γ hdisj u).neighborSet
        ⟨u, self_mem_cycleBranchSet hG.1 γ hdisj hu⟩).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨b, hb⟩, hb_nb⟩
    omega
  refine ⟨l, hl_br, (isTerminalOf_iff_exists_degTwo_path hG.1).mpr
    ⟨hl_deg1, hu_deg3, p.mapLe (deleteEdges_le {e}), hp.mapLe _, fun y hyp hy_l hy_u ↦ ?_⟩⟩
  rw [Walk.support_mapLe_eq_support] at hyp
  have hy_br := hp_in_br y hyp hy_u
  have hle2 : G.degree y ≤ 2 := by
    rw [← @degree_deleteEdges_eq_of_mem_branch_ne _ _ _ _ hG γ _ he instDel _ _
      (hsub_br y hy_br).1 hy_u]
    have hm := (@isMajorVertex_iff _ _ _ instDel y).not.mp (hno_maj y hy_br)
    omega
  obtain ⟨q₁, q₂, _, _, hp_eq⟩ := (hp.mapLe (deleteEdges_le {e})).mem_support_iff_exists_append.mp
    (by simpa using hyp)
  have ha1 : G.Adj y q₁.penultimate := (q₁.adj_penultimate (Walk.not_nil_of_ne hy_l.symm)).symm
  have ha2 : G.Adj y q₂.snd := q₂.adj_snd (Walk.not_nil_of_ne hy_u)
  have hne12 : q₁.penultimate ≠ q₂.snd := fun heq ↦
    (hp_eq ▸ hp.mapLe (deleteEdges_le {e})).ne_of_mem_support_of_append ha1.ne.symm
      (q₁.getVert_mem_support _) (heq ▸ q₂.getVert_mem_support 1) rfl
  have hge2 : 2 ≤ G.degree y := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card fun t ht ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [mem_neighborFinset]
    rcases ht with rfl | rfl <;> assumption
  omega

private lemma metricDim_le_of_delete_adj_cycleEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u v w : V}
    (he_uv : s(u, v) ∈ γ.edges)
    (hu_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hv_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) v)
    (hw : w ∈ cycleVerts γ)
    (hw_B : IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) w)
    (hZ : (G.deleteEdges {s(u, v)}).zeroForcingNumber ≤ G.zeroForcingNumber) :
    G.metricDim ≤ G.zeroForcingNumber := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨v_e, hv_inj, hv_range, _, _, hdist', he_eq⟩ :=
    deleteEdges_singleton_cycle_dist_eq hdisj he_uv
  have hm3 := γ.three_le_length
  let i₀ : Fin γ.length := ⟨0, by omega⟩
  let im : Fin γ.length := ⟨γ.length - 1, by omega⟩
  obtain ⟨jw, rfl⟩ := hv_range ▸ hw
  have h0_A : IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj (v_e i₀) := by
    rcases Sym2.eq_iff.mp he_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
  have hm_A : IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj (v_e im) := by
    rcases Sym2.eq_iff.mp he_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
  have hjw_ne0 : jw ≠ i₀ :=
    fun h ↦ ((isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj _).mp h0_A) (h ▸ hw_B)
  have hjw_nem : jw ≠ im :=
    fun h ↦ ((isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj _).mp hm_A) (h ▸ hw_B)
  have hlt_jw := jw.isLt
  exact violation_of_between_rootedTreeBranches hG γ he_uv hZ hv_inj hv_range hdist'
    (by have := Fin.val_ne_of_ne hjw_ne0; dsimp [i₀] at this ⊢; omega)
    (by have := Fin.val_ne_of_ne hjw_nem; dsimp [im] at this ⊢; omega)
    h0_A hm_A hw_B

private lemma case5_adj_rootedTreeBranches_of_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u v w : V}
    (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (hw : w ∈ cycleVerts γ)
    (he_uv : s(u, v) ∈ γ.edges)
    (hu_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hv_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) v)
    (hw_B : IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) w)
    (hℓ_u : terminalDegree G u ≤ 1) : G.metricDim ≤ G.zeroForcingNumber := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨e, he, hZ, he_spec⟩ : ∃ e ∈ γ.edges,
      (G.deleteEdges {e}).zeroForcingNumber ≤ G.zeroForcingNumber ∧
        (terminalDegree G u = 0 ∨ u ∈ e) := by
    by_cases h0 : terminalDegree G u = 0
    · obtain ⟨e, he, hZ⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le γ
      exact ⟨e, he, hZ, Or.inl h0⟩
    · obtain ⟨e, he, hue, hZ⟩ :=
        exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_cycleBranchTermDeg hG γ hu
          (by rw [cycleBranchTermDeg_eq_terminalDegree hG.isUnicyclic.1 γ hdisj hu]; omega)
      exact ⟨e, he, hZ, Or.inr hue⟩
  by_cases he_eq_uv : e = s(u, v)
  · subst he_eq_uv; exact metricDim_le_of_delete_adj_cycleEdge hG γ he hu_A hv_A hw hw_B hZ
  · set T' := G.deleteEdges {e}
    have hT' : T'.IsTree := hG.isUnicyclic.deleteEdge_isTree_of_mem he
    have hadj_uv_G : G.Adj u v := γ.edges_subset_edgeSet he_uv
    have hadj_uv : T'.Adj u v := deleteEdges_adj.mpr ⟨hadj_uv_G, Ne.symm he_eq_uv⟩
    obtain ⟨r_v, hr_v, hr_v_maj⟩ :=
      exists_major_in_deleteEdges_of_isRootedTreeBranch hG.isUnicyclic γ he hv hv_A
    have hmaj_v : ∃ r ∈ T'.bridgeReachSet v u, IsMajorVertex T' r :=
      ⟨r_v, mem_bridgeReachSet_of_branch_walk_avoid hG.isUnicyclic γ he hv hu hadj_uv_G.ne.symm
        hr_v .nil (by simp [hadj_uv_G.ne]), hr_v_maj⟩
    obtain ⟨b₀, hb₀, hb₀u, hadj_ub₀⟩ :=
      exists_adj_mem_cycleBranchSet_of_not_isTrivialCycleBranch hG.isUnicyclic.1 γ hdisj hu
        (hu_A.not_isTrivialCycleBranch hG.isUnicyclic.1 γ hdisj)
    have hadj_ub₀_T' : T'.Adj u b₀ := deleteEdges_adj.mpr ⟨hadj_ub₀, fun hm ↦
      adj_notMem_cycle_edges_of_mem_cycleBranchSet hG.isUnicyclic.1 γ hdisj
        (self_mem_cycleBranchSet hG.isUnicyclic.1 γ hdisj hu) hb₀ hadj_ub₀
        ((Set.mem_singleton_iff.mp hm) ▸ he)⟩
    have hvb₀ : v ≠ b₀ := by
      rintro rfl
      exact hb₀u (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj hb₀ hv)
    have hsub2 : ({v, b₀} : Finset V) ⊆ T'.neighborFinset u := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hge2 : 2 ≤ T'.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pair hvb₀).symm.trans_le (Finset.card_le_card hsub2)
    by_cases hdeg2 : T'.degree u = 2
    · have heq_nb : T'.neighborFinset u = {v, b₀} :=
        (Finset.eq_of_subset_of_card_le hsub2
          (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hvb₀])).symm
      have hmaj_b₀ : ∃ r ∈ T'.bridgeReachSet b₀ u, IsMajorVertex T' r := by
        by_contra hno; push Not at hno
        obtain ⟨l, _, hl_term⟩ :=
          exists_terminal_in_branch_bridgeReachSet hG.isUnicyclic γ he hu hb₀ hb₀u hadj_ub₀ hno
        rcases he_spec with h0 | hue
        · rw [terminalDegree_def] at h0
          have hpos_t : 0 < ({l : V | IsTerminalOf G l u}).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨l, hl_term⟩
          omega
        · have hdegG_le3 : G.degree u ≤ 3 := by
            have hdeg_del : G.degree u - 1 ≤ T'.degree u :=
              degree_deleteEdges_singleton_ge_sub_one (G := G) e u
            omega
          rcases (isRootedTreeBranch_iff_degree hG.isUnicyclic γ hdisj hu).mp hu_A with
            hu4 | ⟨r_u, hr_u, hr_uu, hr_u3⟩
          · omega
          · have hdeg_ru : T'.degree r_u = G.degree r_u :=
              degree_deleteEdges_eq_of_mem_branch_ne hG.isUnicyclic γ he hr_u hr_uu
            have hr_u_maj : IsMajorVertex T' r_u := isMajorVertex_iff.mpr (hdeg_ru.symm ▸ hr_u3)
            rcases hT'.connected.preconnected.mem_bridgeReachSet_or_swap b₀ u r_u with hin | _
            · exact hno r_u hin hr_u_maj
            · obtain ⟨q_ru⟩ :=
                (mem_cycleBranchSet_iff_reachable hG.isUnicyclic.1 γ hdisj hu).mp hr_u
              have hle_e : G.deleteEdges (γ.edges : Set (Sym2 V)) ≤ T' :=
                deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))
              set p_ru := (q_ru.mapLe hle_e).toPath
              set pen := p_ru.1.penultimate
              have hn_p : ¬ p_ru.1.Nil := Walk.not_nil_of_ne hr_uu
              have hadj_upen : T'.Adj u pen := (p_ru.1.adj_penultimate hn_p).symm
              have hpen_mem : pen ∈ ({v, b₀} : Finset V) :=
                heq_nb ▸ (mem_neighborFinset T' u pen).mpr hadj_upen
              have hm_pen : pen ∈ p_ru.1.support :=
                Walk.getVert_mem_support p_ru.1 (p_ru.1.length - 1)
              have hpen_in_Vu : pen ∈ cycleBranchSet hG.isUnicyclic.1 γ hdisj u := by
                have hs := (q_ru.mapLe hle_e).support_toPath_subset_support hm_pen
                rw [Walk.support_mapLe_eq_support] at hs
                exact (mem_cycleBranchSet_iff_reachable hG.isUnicyclic.1 γ hdisj hu).mpr
                  (Walk.reachable_of_mem_support hs q_ru.end_mem_support)
              have hpen_eq : pen = b₀ := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hpen_mem
                exact hpen_mem.resolve_left fun hpv ↦ hadj_uv_G.ne.symm
                  (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj
                    (hpv ▸ hpen_in_Vu) hv)
              have hu_not_tk := Walk.endpoint_notMem_support_takeUntil p_ru.2 hm_pen hadj_upen.ne
              have hr_in_b₀ : r_u ∈ T'.bridgeReachSet b₀ u := by
                rw [← hpen_eq]
                exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
                  ⟨(p_ru.1.takeUntil pen hm_pen).reverse, fun hed ↦ hu_not_tk
                    ((p_ru.1.takeUntil pen hm_pen).mem_support_of_mem_edges
                      (by simpa [Walk.edges_reverse] using hed) (Sym2.mem_mk_right pen u))⟩)
              exact hno r_u hr_in_b₀ hr_u_maj
      exact metricDim_le_of_deleteEdges_violation hG γ he hZ hu hu_A
        (violation_of_two_major_neighbors_and_deg_le_three hT' (by omega) hvb₀ hadj_uv
          hadj_ub₀_T' hmaj_v hmaj_b₀)
    · refine metricDim_le_of_deleteEdges_violation hG γ he hZ hu hu_A (Or.inr
        ⟨isMajorVertex_iff.mpr (show 3 ≤ T'.degree u by omega),
          terminalDegree_le_one_of_at_most_one_nonmajor hT' u fun w₁ w₂ hw₁ hw₂ hno₁ hno₂ ↦ ?_⟩)
      by_contra hw₁₂
      have hw₁v : w₁ ≠ v := fun h ↦ by obtain ⟨r, hr, hm⟩ := h ▸ hmaj_v; exact hno₁ r hr hm
      have hw₂v : w₂ ≠ v := fun h ↦ by obtain ⟨r, hr, hm⟩ := h ▸ hmaj_v; exact hno₂ r hr hm
      have hcard_inc : (γ.edges.filter fun ed ↦ u ∈ ed).card = 2 :=
        γ.card_edges_incident_of_mem ((mem_cycleVerts_iff γ u).mp hu)
      rcases he_spec with h0 | hue
      · have h_cyc : ∀ {x : V}, T'.Adj u x → (∀ r ∈ T'.bridgeReachSet x u, ¬ IsMajorVertex T' r) →
            s(u, x) ∈ γ.edges := fun {x} hx hno ↦ by
          rcases adj_root_cycle_or_branch hG.isUnicyclic.1 γ hdisj hu (deleteEdges_adj.mp hx).1
            with hcyc | ⟨hx_br, hxu⟩
          · exact hcyc
          · obtain ⟨l, -, hl_term⟩ := exists_terminal_in_branch_bridgeReachSet hG.isUnicyclic γ he
              hu hx_br hxu (deleteEdges_adj.mp hx).1 hno
            rw [terminalDegree_def] at h0
            have hpos_t : 0 < ({l : V | IsTerminalOf G l u}).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨l, hl_term⟩
            omega
        have hsub3 : ({s(u, v), s(u, w₁), s(u, w₂)} : Finset (Sym2 V)) ⊆
            γ.edges.filter (fun ed ↦ u ∈ ed) := fun ed hed ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hed; rw [Finset.mem_filter]
          rcases hed with rfl | rfl | rfl
          · exact ⟨he_uv, Sym2.mem_mk_left u v⟩
          · exact ⟨h_cyc hw₁ hno₁, Sym2.mem_mk_left u w₁⟩
          · exact ⟨h_cyc hw₂ hno₂, Sym2.mem_mk_left u w₂⟩
        have hne_sv₁ : s(u, v) ≠ s(u, w₁) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨-, hw⟩ | ⟨-, hvu⟩
          · exact hw₁v hw.symm
          · exact hadj_uv.ne hvu.symm
        have hne_sv₂ : s(u, v) ≠ s(u, w₂) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨-, hw⟩ | ⟨-, hvu⟩
          · exact hw₂v hw.symm
          · exact hadj_uv.ne hvu.symm
        have hne_s₁₂ : s(u, w₁) ≠ s(u, w₂) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨-, hw⟩ | ⟨-, hwu⟩
          · exact hw₁₂ hw
          · exact hw₁.ne hwu.symm
        have hle := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem (by simp [hne_sv₁, hne_sv₂]),
          Finset.card_pair hne_s₁₂, hcard_inc] at hle; omega
      · have h_br : ∀ {x : V}, T'.Adj u x → x ≠ v →
            x ∈ cycleBranchSet hG.isUnicyclic.1 γ hdisj u ∧ x ≠ u := fun {x} hx hxv ↦ by
          rcases adj_root_cycle_or_branch hG.isUnicyclic.1 γ hdisj hu (deleteEdges_adj.mp hx).1
            with hcyc | hbr_x
          · exfalso
            have hsub3 : ({s(u, v), e, s(u, x)} : Finset (Sym2 V)) ⊆
                γ.edges.filter (fun ed ↦ u ∈ ed) := fun ed hed ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hed; rw [Finset.mem_filter]
              rcases hed with rfl | rfl | rfl
              · exact ⟨he_uv, Sym2.mem_mk_left u v⟩
              · exact ⟨he, hue⟩
              · exact ⟨hcyc, Sym2.mem_mk_left u x⟩
            have hne_sve : s(u, v) ≠ e := Ne.symm he_eq_uv
            have hne_svx : s(u, v) ≠ s(u, x) := fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨-, hvx⟩ | ⟨-, hvu⟩
              · exact hxv hvx.symm
              · exact hadj_uv.ne hvu.symm
            have hne_ex : e ≠ s(u, x) := fun h ↦ (deleteEdges_adj.mp hx).2 (h.symm ▸ rfl)
            have hle := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hne_sve, hne_svx]),
              Finset.card_pair hne_ex, hcard_inc] at hle; omega
          · exact hbr_x
        obtain ⟨hb₁, hb₁u⟩ := h_br hw₁ hw₁v
        obtain ⟨hb₂, hb₂u⟩ := h_br hw₂ hw₂v
        obtain ⟨l₁, hl₁_br, hl₁_t⟩ := exists_terminal_in_branch_bridgeReachSet hG.isUnicyclic γ he
          hu hb₁ hb₁u (deleteEdges_adj.mp hw₁).1 hno₁
        obtain ⟨l₂, hl₂_br, hl₂_t⟩ := exists_terminal_in_branch_bridgeReachSet hG.isUnicyclic γ he
          hu hb₂ hb₂u (deleteEdges_adj.mp hw₂).1 hno₂
        have hl₁₂ : l₁ ≠ l₂ := fun heq ↦ by
          subst heq
          obtain ⟨q₁⟩ := mem_bridgeReachSet.mp hl₁_br
          obtain ⟨q₂⟩ := mem_bridgeReachSet.mp hl₂_br
          set w_12 : T'.Walk w₁ w₂ :=
            Walk.append (q₁.mapLe (deleteEdges_le _)) (q₂.mapLe (deleteEdges_le _)).reverse
          have hu_not_12 : u ∉ w_12.toPath.1.support := fun hus ↦ by
            have hus' := w_12.support_toPath_subset_support hus
            rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
              Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support] at hus'
            rcases hus' with hu1 | hu2
            · exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT'.isAcyclic hw₁.symm)
                (q₁.takeUntil u hu1).reachable
            · exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT'.isAcyclic hw₂.symm)
                (q₂.takeUntil u hu2).reachable
          set two_step : T'.Walk w₁ w₂ := Walk.cons hw₁.symm (Walk.cons hw₂ .nil)
          have hpeq : w_12.toPath.1 = two_step :=
            (hT'.uniquePath_eq_of_isPath w_12.toPath.2).trans
              (hT'.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff _ _).mpr
                ⟨(Walk.cons_isPath_iff _ _).mpr ⟨.nil, by simp [hw₂.ne]⟩,
                  by simp [hw₁.ne.symm, hw₁₂]⟩)).symm
          exact hu_not_12 (hpeq ▸ by simp [two_step])
        have h2_ter : 2 ≤ terminalDegree G u := by
          rw [terminalDegree_def]
          exact (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨l₁, hl₁_t, l₂, hl₂_t, hl₁₂⟩
        omega

/-- On an odd unicyclic graph `G` with cycle `γ`, if two cycle-adjacent vertices
`u, v ∈ cycleVerts γ` (`s(u, v) ∈ γ.edges`) have rooted-tree branches and some `w ∈ cycleVerts γ`
has a rooted-path branch, then `G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_case5_adj_rootedTreeBranches {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u v w : V}
    (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (hw : w ∈ cycleVerts γ)
    (he_uv : s(u, v) ∈ γ.edges)
    (hu_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hv_A : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) v)
    (hw_B : IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) w) :
    G.metricDim ≤ G.zeroForcingNumber := by
  by_cases hℓ_u : terminalDegree G u ≤ 1
  · exact case5_adj_rootedTreeBranches_of_le_one hG γ hu hv hw he_uv hu_A hv_A hw_B hℓ_u
  · by_cases hℓ_v : terminalDegree G v ≤ 1
    · exact case5_adj_rootedTreeBranches_of_le_one hG γ hv hu hw (Sym2.eq_swap ▸ he_uv)
        hv_A hu_A hw_B hℓ_v
    · obtain ⟨lu₁, hlu₁, lu₂, hlu₂, hne_lu⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
        (show 1 < ({l : V | IsTerminalOf G l u}).ncard by rw [← terminalDegree_def]; omega)
      obtain ⟨lv₁, hlv₁, lv₂, hlv₂, hne_lv⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
        (show 1 < ({l : V | IsTerminalOf G l v}).ncard by rw [← terminalDegree_def]; omega)
      have hp_deg : ∀ {a b : V} (h : IsTerminalOf G a b),
          ∀ x ∈ (terminalPath hG.isUnicyclic.1 h).support, x ≠ b → G.degree x ≤ 2 :=
        fun {a b} h x hx hxb ↦ by
          by_cases hxa : x = a
          · subst hxa; rw [h.degree_eq_one]; omega
          · rw [(terminalPath_spec hG.isUnicyclic.1 h).2 x hx hxa hxb]
      have hZ := zeroForcingNumber_deleteEdges_adj_le_of_two_pendantPaths
        (γ.edges_subset_edgeSet he_uv) hlu₁.isMajorVertex.three_le_degree
        (terminalPath hG.isUnicyclic.1 hlu₁) (terminalPath_ne hlu₁) hlu₁.degree_eq_one
        (hp_deg hlu₁) (terminalPath hG.isUnicyclic.1 hlu₂) (terminalPath_ne hlu₂)
        hlu₂.degree_eq_one (hp_deg hlu₂) hne_lu
        (terminalPath hG.isUnicyclic.1 hlv₁) (terminalPath_ne hlv₁) hlv₁.degree_eq_one
        (hp_deg hlv₁) (terminalPath hG.isUnicyclic.1 hlv₂) (terminalPath_ne hlv₂)
        hlv₂.degree_eq_one (hp_deg hlv₂) hne_lv
      exact metricDim_le_of_delete_adj_cycleEdge hG γ he_uv hu_A hv_A hw hw_B hZ

/-- On an odd unicyclic graph `G` with cycle `γ`, if at least two cycle vertices have rooted-tree
branches and no two cycle-adjacent vertices both have rooted-tree branches, then
`G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_case4_no_adj_rootedTreeBranches {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    (htwo_A : ∃ u₁ ∈ cycleVerts γ, ∃ u₂ ∈ cycleVerts γ, u₁ ≠ u₂ ∧
      IsRootedTreeBranch hG.isUnicyclic.1 γ
        (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u₁ ∧
      IsRootedTreeBranch hG.isUnicyclic.1 γ
        (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u₂)
    (hno_adj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, s(u, v) ∈ γ.edges →
      ¬ (IsRootedTreeBranch hG.isUnicyclic.1 γ
          (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u ∧
        IsRootedTreeBranch hG.isUnicyclic.1 γ
          (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) v)) :
    G.metricDim ≤ G.zeroForcingNumber := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨e, he, hZ⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le γ
  obtain ⟨v_e, hv_inj, hv_range, _, _, hdist', _⟩ :=
    deleteEdges_singleton_cycle_dist_eq hdisj he
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂, ht₁, ht₂⟩ := htwo_A
  obtain ⟨a, rfl⟩ := hv_range ▸ hu₁; obtain ⟨b, rfl⟩ := hv_range ▸ hu₂
  have hab_ne : a ≠ b := fun h ↦ hu₁₂ (congrArg v_e h)
  have hstep_edge : ∀ (k : Fin γ.length) (hk1 : k.1 + 1 < γ.length),
      s(v_e k, v_e ⟨k.1 + 1, hk1⟩) ∈ γ.edges := fun k hk1 ↦ by
    let kn : Fin γ.length := ⟨k.1 + 1, hk1⟩
    have hadj_T' : (G.deleteEdges {e}).Adj (v_e k) (v_e kn) := dist_eq_one_iff_adj.mp (by
      rw [hdist' k kn (Fin.le_def.mpr (by dsimp [kn]; omega))]; dsimp [kn]; omega)
    have hadj_G : G.Adj (v_e k) (v_e kn) := (deleteEdges_adj.mp hadj_T').1
    by_contra hnot_c
    exact hdisj (v_e k) (hv_range ▸ Set.mem_range_self k) (v_e kn)
      (hv_range ▸ Set.mem_range_self kn) (hv_inj.ne (Fin.ne_of_val_ne (by dsimp [kn]; omega)))
      (Adj.reachable (deleteEdges_adj.mpr ⟨hadj_G, Finset.mem_coe.not.mpr hnot_c⟩))
  have h_ord : ∀ (i₁ i₂ : Fin γ.length), i₁.1 < i₂.1 →
      IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj (v_e i₁) →
      IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj (v_e i₂) →
      G.metricDim ≤ G.zeroForcingNumber := fun i₁ i₂ hlt hti₁ hti₂ ↦ by
    have hlt_i₂ := i₂.isLt
    let j : Fin γ.length := ⟨i₁.1 + 1, by omega⟩
    have hed := hstep_edge i₁ (by omega)
    have hnot_tree_j : ¬ IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj (v_e j) := fun htj ↦
      hno_adj (v_e i₁) (hv_range ▸ Set.mem_range_self i₁) (v_e j)
        (hv_range ▸ Set.mem_range_self j) hed ⟨hti₁, htj⟩
    have hj_lt_i₂ : j.1 < i₂.1 := by
      by_contra hge
      have heq_ji₂ : j = i₂ := Fin.ext (by dsimp [j] at *; omega)
      exact hnot_tree_j (heq_ji₂ ▸ hti₂)
    exact violation_of_between_rootedTreeBranches hG γ he hZ hv_inj hv_range hdist'
      (by dsimp [j]; omega) hj_lt_i₂ hti₁ hti₂
      (not_not.mp ((isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj _).not.mp hnot_tree_j))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · exact h_ord a b hlt ht₁ ht₂
  · exact h_ord b a hgt ht₂ ht₁

/-- Every finite odd unicyclic graph `G` satisfies `G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_metricDim_le_zeroForcingNumber {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) : G.metricDim ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨γ, -⟩ := hG.existsUnique_simpleCycle
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  by_cases h1 : ∀ u ∈ cycleVerts γ, IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj u
  · exact isOddUnicyclic_case1_forall_isRootedTreeBranch hG γ h1
  · by_cases h2 : ∀ u ∈ cycleVerts γ, IsRootedPathBranch hG.isUnicyclic.1 γ hdisj u
    · exact isOddUnicyclic_case2_forall_isRootedPathBranch hG γ h2
    · push Not at h1 h2
      obtain ⟨w, hw, hw_not_tree⟩ := h1
      have hw_B : IsRootedPathBranch hG.isUnicyclic.1 γ hdisj w :=
        not_not.mp ((isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj w).not.mp hw_not_tree)
      obtain ⟨u₁, hu₁, hu₁_not_path⟩ := h2
      have hu₁_A : IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj u₁ :=
        (isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj u₁).mpr hu₁_not_path
      by_cases h3 : ∀ u₂ ∈ cycleVerts γ, u₂ ≠ u₁ → IsRootedPathBranch hG.isUnicyclic.1 γ hdisj u₂
      · exact isOddUnicyclic_case3_unique_isRootedTreeBranch hG γ hu₁ hu₁_A h3
      · push Not at h3
        obtain ⟨u₂, hu₂, hu₂_ne, hu₂_not_path⟩ := h3
        have hu₂_A : IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj u₂ :=
          (isRootedTreeBranch_iff hG.isUnicyclic.1 γ hdisj u₂).mpr hu₂_not_path
        by_cases hadj_A : ∃ u ∈ cycleVerts γ, ∃ v ∈ cycleVerts γ, s(u, v) ∈ γ.edges ∧
            IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj u ∧
            IsRootedTreeBranch hG.isUnicyclic.1 γ hdisj v
        · obtain ⟨u, hu, v, hv, he_uv, hu_A, hv_A⟩ := hadj_A
          exact isOddUnicyclic_case5_adj_rootedTreeBranches hG γ hu hv hw he_uv hu_A hv_A hw_B
        · push Not at hadj_A
          exact isOddUnicyclic_case4_no_adj_rootedTreeBranches hG γ
            ⟨u₁, hu₁, u₂, hu₂, hu₂_ne.symm, hu₁_A, hu₂_A⟩
            fun u hu v hv he_uv ⟨huA, hvA⟩ ↦ hadj_A u hu v hv he_uv huA hvA

end CasesFourAndFive

/-! ### 2. Concrete Non-Degenerate Odd Unicyclic Witness -/

section Witnesses

/-- The 5-vertex bull graph obtained from `cycleGraph 3` by attaching two pendant leaves to vertex
`0` (so `T_0` is a rooted tree branch with terminal degree `2`, while `T_1` and `T_2` are trivial
rooted-path branches). -/
abbrev oddUnicyclicBullGraph :
    SimpleGraph (Fin 3 ⊕ Σ i : Fin 3, Fin (if i = 0 then 2 else 0)) :=
  (cycleGraph 3).attachPendants (fun i : Fin 3 ↦ if i = 0 then 2 else 0)

/-- `oddUnicyclicBullGraph` is an odd unicyclic graph. -/
theorem isOddUnicyclic_oddUnicyclicBullGraph : IsOddUnicyclic oddUnicyclicBullGraph := by
  have huni : oddUnicyclicBullGraph.IsUnicyclic :=
    (isUnicyclic_attachPendants_iff (cycleGraph 3) _).mpr cycleGraph_three_isUnicyclic
  refine isOddUnicyclic_iff.mpr ⟨huni, huni.odd_length_of_not_isBipartite fun ⟨f, hf⟩ ↦ ?_⟩
  have h01 : oddUnicyclicBullGraph.Adj (Sum.inl 0) (Sum.inl 1) := by decide
  have h12 : oddUnicyclicBullGraph.Adj (Sum.inl 1) (Sum.inl 2) := by decide
  have h02 : oddUnicyclicBullGraph.Adj (Sum.inl 0) (Sum.inl 2) := by decide
  have n01 := Fin.val_ne_of_ne (hf h01)
  have n12 := Fin.val_ne_of_ne (hf h12)
  have n02 := Fin.val_ne_of_ne (hf h02)
  have := (f (Sum.inl 0)).isLt; have := (f (Sum.inl 1)).isLt; have := (f (Sum.inl 2)).isLt
  omega

/-- Instantiation of `isOddUnicyclic_metricDim_le_zeroForcingNumber` on `oddUnicyclicBullGraph`. -/
theorem oddUnicyclicBullGraph_metricDim_le_zeroForcingNumber :
    oddUnicyclicBullGraph.metricDim ≤ oddUnicyclicBullGraph.zeroForcingNumber :=
  isOddUnicyclic_metricDim_le_zeroForcingNumber isOddUnicyclic_oddUnicyclicBullGraph

end Witnesses

end Papers.arxiv_2111_07845
