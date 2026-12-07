module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2111_07845.OddUnicyclicBranches

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.Elementary
import Papers.arxiv_2111_07845.LowerBoundEdge
import Papers.arxiv_2111_07845.TreeZeroForcing
import Papers.arxiv_2111_07845.ZeroForcingCycles

/-!
# Odd Unicyclic Rooted-Tree Metric Preservation, Cases 1–3, and Tree Equality Violations

Formalizes the rooted-tree cycle-edge deletion bound (``), Cases 1–3 of the odd
unicyclic zero-forcing theorem (``), and the bridge-reachability criteria for
interior degree-2 vertices and low-terminal-degree major vertices in trees from Section 4.2 of
Bousquet, Deschamps, Parreau, and Pelayo, *Metric dimension on sparse graphs and its applications
to zero forcing sets* (`arXiv:2111.07845v2`, `main.tex`).

## Main declarations

* `isOddUnicyclic_metricDim_le_deleteEdges_of_forall_isRootedTreeBranch`: if every cycle branch
  `T_u` is a rooted tree, then `G.metricDim ≤ (G.deleteEdges {e}).metricDim` for all `e ∈ γ.edges`.
* `isOddUnicyclic_case1_forall_isRootedTreeBranch`,
  `isOddUnicyclic_case2_forall_isRootedPathBranch`,
  `isOddUnicyclic_case3_unique_isRootedTreeBranch`: Cases 1–3 of the odd unicyclic theorem.
* `isInteriorDegTwoVertex_of_forall_adj_major`,
  `terminalDegree_le_one_of_at_most_one_nonmajor`,
  `violation_of_two_major_neighbors_and_deg_le_three`: tree equality-violation criteria used in
  Cases 4 and 5.

## Source correspondence

* `` (`main.tex` lines 843–866):
  `isOddUnicyclic_metricDim_le_deleteEdges_of_forall_isRootedTreeBranch`.
* Proof of ``, Cases 1–3 and tree-violation setup (`main.tex` lines 877–900):
  `isOddUnicyclic_case1_forall_isRootedTreeBranch`,
  `isOddUnicyclic_case2_forall_isRootedPathBranch`,
  `isOddUnicyclic_case3_unique_isRootedTreeBranch`,
  `violation_of_two_major_neighbors_and_deg_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Metric Dimension Preservation When Every Cycle Branch Is a Rooted Tree -/

section AllRootedTrees

variable {V : Type*} [Fintype V]

private lemma exists_mem_generator_in_rootedTreeBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges)
    {S : Set V} (hS : (G.deleteEdges {e}).IsMetricGenerator S) {u : V} (hu : u ∈ cycleVerts γ)
    (htree_u : IsRootedTreeBranch hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u) :
    ∃ α ∈ S, α ∈ cycleBranchSet hG.1 γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) u := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG γ
  set T' := G.deleteEdges {e}
  have hT' : T'.IsTree := hG.deleteEdge_isTree_of_mem he
  obtain ⟨r, c₁, hc₁_br, c₂, hc₂_br, hc₁₂, hadj₁, hadj₂, hno_u₁, hno_u₂⟩ :
      ∃ r, ∃ c₁ ∈ cycleBranchSet hG.1 γ hdisj u, ∃ c₂ ∈ cycleBranchSet hG.1 γ hdisj u,
        c₁ ≠ c₂ ∧ T'.Adj r c₁ ∧ T'.Adj r c₂ ∧
          (∀ p : T'.Walk c₁ u, r ∈ p.support) ∧ (∀ p : T'.Walk c₂ u, r ∈ p.support) := by
    rcases (isRootedTreeBranch_iff_degree hG γ hdisj hu).mp htree_u with hu4 | ⟨w, hw, hwu, hw3⟩
    · have hdeg := degree_root_eq_ncard_neighborSet_add_two hG.1 γ hdisj hu
      obtain ⟨⟨c₁, hc₁⟩, ha₁, ⟨c₂, hc₂⟩, ha₂, hne12⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (show 1 < ((cycleBranchGraph hG.1 γ hdisj u
          ).neighborSet ⟨u, self_mem_cycleBranchSet hG.1 γ hdisj hu⟩).ncard by omega)
      have ha₁' : G.Adj u c₁ :=
        (cycleBranchGraph_adj hG.1 γ hdisj ⟨u, _⟩ ⟨c₁, hc₁⟩).mp ha₁
      have ha₂' : G.Adj u c₂ :=
        (cycleBranchGraph_adj hG.1 γ hdisj ⟨u, _⟩ ⟨c₂, hc₂⟩).mp ha₂
      have hadj_T' : ∀ {c : V}, c ∈ cycleBranchSet hG.1 γ hdisj u → G.Adj u c → T'.Adj u c :=
        fun {c} hc hadj ↦ deleteEdges_adj.mpr ⟨hadj, fun hm ↦
          adj_notMem_cycle_edges_of_mem_cycleBranchSet hG.1 γ hdisj
            (self_mem_cycleBranchSet hG.1 γ hdisj hu) hc hadj
            ((Set.mem_singleton_iff.mp hm) ▸ he)⟩
      exact ⟨u, c₁, hc₁, c₂, hc₂, fun h ↦ hne12 (Subtype.ext h), hadj_T' hc₁ ha₁',
        hadj_T' hc₂ ha₂', fun p ↦ p.end_mem_support, fun p ↦ p.end_mem_support⟩
    · have hw_deg : 3 ≤ T'.degree w :=
        (degree_deleteEdges_eq_of_mem_branch_ne hG γ he hw hwu).symm ▸ hw3
      set p_wu := hT'.uniquePath w u
      set par := p_wu.snd
      have hp_mem : par ∈ T'.neighborFinset w :=
        (mem_neighborFinset T' w par).mpr (p_wu.adj_snd (Walk.not_nil_of_ne hwu))
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp_mem)
      rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hs
      obtain ⟨c₁, c₂, ha₁, ha₂, hc₁₂⟩ :=
        Finset.one_lt_card_iff.mp (show 1 < (T'.neighborFinset w \ {par}).card by omega)
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at ha₁ ha₂
      have hmust : ∀ {c : V}, T'.Adj w c → c ≠ par → ∀ q : T'.Walk c u, w ∈ q.support :=
        fun {c} hadj hne q ↦ by
          have hc_not : c ∉ p_wu.support := fun hcs ↦
            hne (hT'.isAcyclic.eq_snd_of_adj_start (hT'.uniquePath_isPath w u) hadj hcs)
          have huniq : q.toPath.1 = Walk.cons hadj.symm p_wu :=
            (hT'.uniquePath_eq_of_isPath q.toPath.2).trans
              (hT'.uniquePath_eq_of_isPath
                ((Walk.cons_isPath_iff _ _).mpr ⟨hT'.uniquePath_isPath w u, hc_not⟩)).symm
          exact q.support_toPath_subset_support
            (huniq ▸ Walk.support_subset_support_cons _ _ p_wu.start_mem_support)
      exact ⟨w, c₁,
        adj_mem_cycleBranchSet_of_ne hG.1 γ hdisj hu hw hwu (deleteEdges_adj.mp ha₁.1).1,
        c₂, adj_mem_cycleBranchSet_of_ne hG.1 γ hdisj hu hw hwu (deleteEdges_adj.mp ha₂.1).1,
        hc₁₂, ha₁.1, ha₂.1, hmust ha₁.1 ha₁.2, hmust ha₂.1 ha₂.2⟩
  have hc₁_ne : c₁ ∈ ({r}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hadj₁.ne.symm
  have hc₂_ne : c₂ ∈ ({r}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hadj₂.ne.symm
  set comp₁ := (T'.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨c₁, hc₁_ne⟩
  set comp₂ := (T'.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨c₂, hc₂_ne⟩
  have hcomp_ne : comp₁ ≠ comp₂ := fun heq ↦ by
    obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
    set qT' : T'.Walk c₁ c₂ := q.map (Embedding.induce _).toHom
    have hr_not : r ∉ qT'.toPath.1.support := fun hrm ↦ by
      have hrm' : r ∈ (q.map (Embedding.induce _).toHom).support :=
        qT'.support_toPath_subset_support hrm
      rw [Walk.support_map, List.mem_map] at hrm'
      obtain ⟨⟨z, hz⟩, -, hzr⟩ := hrm'; exact hz (by simpa using hzr)
    set two_step : T'.Walk c₁ c₂ := Walk.cons hadj₁.symm (Walk.cons hadj₂ .nil)
    have hpeq : qT'.toPath.1 = two_step :=
      (hT'.uniquePath_eq_of_isPath qT'.toPath.2).trans
        (hT'.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff _ _).mpr
          ⟨(Walk.cons_isPath_iff _ _).mpr ⟨.nil, by simp [hadj₂.ne]⟩,
            by simp [hadj₁.ne.symm, hc₁₂]⟩)).symm
    exact hr_not (hpeq ▸ by simp [two_step])
  have hcomp_in_br : ∀ (c : V) (hc_ne : c ∈ ({r}ᶜ : Set V)),
      c ∈ cycleBranchSet hG.1 γ hdisj u → (∀ p : T'.Walk c u, r ∈ p.support) →
      ∀ z : ({r}ᶜ : Set V),
        z ∈ ((T'.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨c, hc_ne⟩).supp →
        z.1 ∈ cycleBranchSet hG.1 γ hdisj u := fun c hc_ne hc_br hmust z hz_supp ↦ by
    by_contra hz_not
    obtain ⟨q⟩ := ConnectedComponent.eq.mp
      ((((T'.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨c, hc_ne⟩).mem_supp_iff z).mp
        hz_supp).symm
    set qT' : T'.Walk c z.1 := q.map (Embedding.induce _).toHom
    have hc_root : cycleRoot hG.1 γ hdisj c = u :=
      (mem_cycleBranchSet_iff hG.1 γ hdisj u c).mp hc_br
    have hz_root : cycleRoot hG.1 γ hdisj z.1 ≠ u :=
      mt (mem_cycleBranchSet_iff hG.1 γ hdisj u z.1).mpr hz_not
    have hu_in_q : u ∈ qT'.support := by
      have hmem := mem_support_cycleRoot_of_ne_branch hG.1 γ hdisj
        (hc_root.trans_ne hz_root.symm) (qT'.mapLe (deleteEdges_le {e}))
      rwa [hc_root, Walk.support_mapLe_eq_support] at hmem
    have hr_in : r ∈ (q.map (Embedding.induce _).toHom).support :=
      Walk.support_takeUntil_subset_support qT' hu_in_q (hmust (qT'.takeUntil u hu_in_q))
    rw [Walk.support_map, List.mem_map] at hr_in
    obtain ⟨⟨y, hy⟩, -, hyr⟩ := hr_in; exact hy hyr
  by_contra hdisj_all; push Not at hdisj_all
  have hd₁ : Disjoint comp₁.supp (Subtype.val ⁻¹' S) := Set.disjoint_left.mpr fun z hz hsS ↦
    hdisj_all z.1 hsS (hcomp_in_br c₁ hc₁_ne hc₁_br hno_u₁ z hz)
  have hd₂ : Disjoint comp₂.supp (Subtype.val ⁻¹' S) := Set.disjoint_left.mpr fun z hz hsS ↦
    hdisj_all z.1 hsS (hcomp_in_br c₂ hc₂_ne hc₂_br hno_u₂ z hz)
  exact hcomp_ne (connectedComponent_induce_compl_eq_of_disjoint hT'.connected r hS hd₁ hd₂)

/-- On an odd unicyclic graph `G` with cycle `γ`, if every branch `T_u` (`u ∈ cycleVerts γ`) is a
rooted tree, then `G.metricDim ≤ (G.deleteEdges {e}).metricDim` for every `e ∈ γ.edges`. -/
theorem isOddUnicyclic_metricDim_le_deleteEdges_of_forall_isRootedTreeBranch {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    (htree : ∀ u ∈ cycleVerts γ, IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    {e : Sym2 V} (he : e ∈ γ.edges) :
    G.metricDim ≤ (G.deleteEdges {e}).metricDim := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  set T' := G.deleteEdges {e}
  have hT' : T'.IsTree := hG.isUnicyclic.deleteEdge_isTree_of_mem he
  obtain ⟨S, hScard, hSgen⟩ := T'.exists_finset_card_eq_metricDim
  rw [← hScard]
  refine metricDim_le_of_isMetricGenerator (S := S)
    ((hG.isUnicyclic.1.isMetricGenerator_iff_dist _).mpr ?_)
  intro x y hxy
  set ux := cycleRoot hG.isUnicyclic.1 γ hdisj x
  set uy := cycleRoot hG.isUnicyclic.1 γ hdisj y
  have hux : ux ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x
  have huy : uy ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj y
  have hrx := reachable_deleteEdges_cycleRoot hG.isUnicyclic.1 γ hdisj x
  have hry := reachable_deleteEdges_cycleRoot hG.isUnicyclic.1 γ hdisj y
  by_cases hsame : ux = uy
  · have hry' : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable y ux := hsame ▸ hry
    obtain ⟨α, hαS, hne_T'⟩ := (hT'.connected.isMetricGenerator_iff_dist (S : Set V)).mp hSgen hxy
    refine ⟨α, hαS, ?_⟩
    set uα := cycleRoot hG.isUnicyclic.1 γ hdisj α
    have huα : uα ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj α
    have hrα := reachable_deleteEdges_cycleRoot hG.isUnicyclic.1 γ hdisj α
    by_cases hαu : uα = ux
    · have hrα' : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable α ux := hαu ▸ hrα
      rw [← dist_deleteEdges_singleton_eq_of_reachable hdisj he hux hrα' hrx,
        ← dist_deleteEdges_singleton_eq_of_reachable hdisj he hux hrα' hry']
      exact hne_T'
    · have hle_G' : G.deleteEdges (γ.edges : Set (Sym2 V)) ≤ T' :=
        deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))
      have hd1_T' := dist_eq_add_of_le_of_not_reachable hdisj hle_G' (deleteEdges_le _)
        huα hux hαu hrα hrx (hT'.connected uα ux)
      have hd2_T' := dist_eq_add_of_le_of_not_reachable hdisj hle_G' (deleteEdges_le _)
        huα hux hαu hrα hry' (hT'.connected uα ux)
      have hd1_G := dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj huα hux hαu hrα hrx
      have hd2_G := dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj huα hux hαu hrα hry'
      intro heq_G; apply hne_T'; omega
  · obtain ⟨α, hαS, hα_br⟩ :=
      exists_mem_generator_in_rootedTreeBranch hG.isUnicyclic γ he hSgen hux (htree ux hux)
    obtain ⟨β, hβS, hβ_br⟩ :=
      exists_mem_generator_in_rootedTreeBranch hG.isUnicyclic γ he hSgen huy (htree uy huy)
    by_contra hnot; push Not at hnot
    have hα_eq := hnot α hαS; have hβ_eq := hnot β hβS
    have hrα := (mem_cycleBranchSet_iff_reachable hG.isUnicyclic.1 γ hdisj hux).mp hα_br
    have hrβ := (mem_cycleBranchSet_iff_reachable hG.isUnicyclic.1 γ hdisj huy).mp hβ_br
    have htri₁ : G.dist α x ≤ G.dist α ux + G.dist ux x := hG.isUnicyclic.1.dist_triangle
    have htri₂ : G.dist β y ≤ G.dist β uy + G.dist uy y := hG.isUnicyclic.1.dist_triangle
    have hd_αy := dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj hux huy hsame hrα hry
    have hd_βx := dist_eq_add_of_not_reachable_deleteEdges_cycle hdisj huy hux (Ne.symm hsame)
      hrβ hrx
    have hpos : 0 < G.dist ux uy := hG.isUnicyclic.1.pos_dist_of_ne hsame
    have hcomm : G.dist uy ux = G.dist ux uy := SimpleGraph.dist_comm
    omega

end AllRootedTrees

/-! ### 2. Cases 1–3: All Rooted Trees, All Rooted Paths, and Unique Rooted Tree -/

section CasesOneToThree

variable {V : Type*} [Fintype V]

private lemma exists_mem_cycleVerts_dist_eq_half {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u : V} (hu : u ∈ cycleVerts γ) :
    ∃ v ∈ cycleVerts γ, G.dist u v = γ.length / 2 := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨f, _, hf_range, _, hdist⟩ := exists_isometric_cycle_indexing_of_disjoint γ hdisj
  obtain ⟨i, rfl⟩ := hf_range ▸ hu
  have hm3 := γ.three_le_length
  have hodd := Nat.odd_iff.mp (hG.odd_length γ)
  let d : Fin γ.length := ⟨γ.length / 2, by omega⟩
  refine ⟨f (i + d), hf_range ▸ Set.mem_range_self _, ?_⟩
  rw [cycDist_eq_dist hdist, ← cycDist_shift i (i + d) i, sub_self, add_sub_cancel_left,
    cycDist_eq_of_le (Fin.zero_le d)]
  dsimp [d]; omega

private lemma eq_of_dist_antipodal_eq_of_isRootedPathBranch {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    {α β x y : V} (hα : α ∈ cycleVerts γ) (hβ : β ∈ cycleVerts γ)
    (hαβ : G.dist α β = γ.length / 2)
    (hx_path : IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ)
      (cycleRoot hG.isUnicyclic.1 γ
        (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) x))
    (hdα : G.dist α x = G.dist α y) (hdβ : G.dist β x = G.dist β y) : x = y := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨f, _, hf_range, _, hdist⟩ := exists_isometric_cycle_indexing_of_disjoint γ hdisj
  obtain ⟨ia, rfl⟩ := hf_range ▸ hα; obtain ⟨ib, rfl⟩ := hf_range ▸ hβ
  have hm3 := γ.three_le_length
  have hodd := Nat.odd_iff.mp (hG.odd_length γ)
  have hab_cyc : cycDist γ.length ia ib = γ.length / 2 :=
    (cycDist_eq_dist hdist ia ib).symm.trans hαβ
  have hdxα := dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x hα
  have hdxβ := dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x hβ
  have hdyα := dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj y hα
  have hdyβ := dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj y hβ
  set ux := cycleRoot hG.isUnicyclic.1 γ hdisj x
  set uy := cycleRoot hG.isUnicyclic.1 γ hdisj y
  have hux : ux ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x
  have huy : uy ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj y
  obtain ⟨ix, hix⟩ := hf_range ▸ hux; obtain ⟨iy, hiy⟩ := hf_range ▸ huy
  have hsx := cycDist_sum_of_dist_eq_half hm3 hab_cyc ix
  have hsy := cycDist_sum_of_dist_eq_half hm3 hab_cyc iy
  rw [← cycDist_eq_dist hdist, ← cycDist_eq_dist hdist, hix, hodd] at hsx
  rw [← cycDist_eq_dist hdist, ← cycDist_eq_dist hdist, hiy, hodd] at hsy
  rw [SimpleGraph.dist_comm (u := f ia) (v := x),
    SimpleGraph.dist_comm (u := f ia) (v := y)] at hdα
  rw [SimpleGraph.dist_comm (u := f ib) (v := x),
    SimpleGraph.dist_comm (u := f ib) (v := y)] at hdβ
  have h_eqs : G.dist x ux = G.dist y uy ∧
      G.dist ux (f ia) = G.dist uy (f ia) ∧ G.dist ux (f ib) = G.dist uy (f ib) := by omega
  have hab_ne : f ia ≠ f ib := fun heq ↦ by simp [heq] at hαβ; omega
  have hux_eq_uy : ux = uy := by_contra fun hne ↦
    (isUnicyclic_resolves_cycleVerts_of_odd_length hG.isUnicyclic (hG.odd_length γ) hα hβ hab_ne
      hux huy hne).elim
      (fun h ↦ h (by
        rw [SimpleGraph.dist_comm (u := f ia), h_eqs.2.1, SimpleGraph.dist_comm (u := uy)]))
      (fun h ↦ h (by
        rw [SimpleGraph.dist_comm (u := f ib), h_eqs.2.2, SimpleGraph.dist_comm (u := uy)]))
  exact eq_of_dist_root_eq_of_isRootedPathBranch hG.isUnicyclic.1 γ hdisj hux hx_path
    (mem_cycleBranchSet_cycleRoot hG.isUnicyclic.1 γ hdisj x)
    (hux_eq_uy.symm ▸ mem_cycleBranchSet_cycleRoot hG.isUnicyclic.1 γ hdisj y)
    (by rw [SimpleGraph.dist_comm (u := ux), h_eqs.1, hux_eq_uy, SimpleGraph.dist_comm (u := y)])

/-- On an odd unicyclic graph `G` with cycle `γ` whose cycle branches `T_u` (`u ∈ cycleVerts γ`)
are all rooted trees, `G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_case1_forall_isRootedTreeBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    (htree : ∀ u ∈ cycleVerts γ, IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u) :
    G.metricDim ≤ G.zeroForcingNumber := by
  obtain ⟨e, he, hZ⟩ := exists_mem_cycle_zeroForcingNumber_deleteEdges_le γ
  exact (isOddUnicyclic_metricDim_le_deleteEdges_of_forall_isRootedTreeBranch hG γ htree he).trans
    ((isTree_metricDim_le_zeroForcingNumber (hG.isUnicyclic.deleteEdge_isTree_of_mem he)).trans hZ)

/-- On an odd unicyclic graph `G` with cycle `γ` whose cycle branches `T_u` (`u ∈ cycleVerts γ`)
are all rooted paths, `G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_case2_forall_isRootedPathBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle)
    (hpath : ∀ u ∈ cycleVerts γ, IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u) :
    G.metricDim ≤ G.zeroForcingNumber := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  obtain ⟨α, hα⟩ := cycleVerts_nonempty γ
  obtain ⟨β, hβ, hαβ⟩ := exists_mem_cycleVerts_dist_eq_half hG γ hα
  have hgen : G.IsMetricGenerator (({α, β} : Finset V) : Set V) := by
    rw [hG.isUnicyclic.1.isMetricGenerator_iff_dist]
    intro x y hxy; by_contra hnot; push Not at hnot
    exact hxy (eq_of_dist_antipodal_eq_of_isRootedPathBranch hG γ hα hβ hαβ
      (hpath _ (cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x))
      (hnot α (by simp)) (hnot β (by simp)))
  exact (metricDim_le_of_isMetricGenerator (S := {α, β}) hgen).trans
    (Finset.card_le_two.trans (two_le_zeroForcingNumber_of_not_isAcyclic
      hG.isUnicyclic.not_isAcyclic))

private lemma case3_not_eq_dist_mixed {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u v α x y : V}
    (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : G.dist u v = γ.length / 2)
    (hα : α ∈ cycleBranchSet hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hy : y ∈ cycleBranchSet hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hx : x ∉ cycleBranchSet hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hdα : G.dist α x = G.dist α y) (hdv : G.dist v x = G.dist v y) : False := by
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  set w := cycleRoot hG.isUnicyclic.1 γ hdisj x
  have hw : w ∈ cycleVerts γ := cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x
  have hwu : w ≠ u := mt (mem_cycleBranchSet_iff hG.isUnicyclic.1 γ hdisj u x).mpr hx
  have hy_root : cycleRoot hG.isUnicyclic.1 γ hdisj y = u :=
    (mem_cycleBranchSet_iff hG.isUnicyclic.1 γ hdisj u y).mp hy
  have htri_αy : G.dist α y ≤ G.dist α u + G.dist u y := hG.isUnicyclic.1.dist_triangle
  have hd_αx := dist_eq_add_of_mem_cycleBranchSet_of_notMem hG.isUnicyclic.1 γ hdisj hu hα hx
  have hd_yv : G.dist v y = G.dist u y + G.dist u v := by
    rw [SimpleGraph.dist_comm (u := v) (v := y),
      dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj y hv, hy_root,
      SimpleGraph.dist_comm (u := y) (v := u)]
  have hd_xv : G.dist v x = G.dist x w + G.dist w v := by
    rw [SimpleGraph.dist_comm (u := v) (v := x)]
    exact dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x hv
  have hd_xu : G.dist u x = G.dist x w + G.dist w u := by
    rw [SimpleGraph.dist_comm (u := u) (v := x)]
    exact dist_eq_add_cycleRoot_of_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x hu
  have hpos_wu : 0 < G.dist w u := hG.isUnicyclic.1.pos_dist_of_ne hwu
  obtain ⟨f, _, hf_range, _, hdist⟩ := exists_isometric_cycle_indexing_of_disjoint γ hdisj
  obtain ⟨iw, hiw⟩ := hf_range ▸ hw; obtain ⟨iv, hiv⟩ := hf_range ▸ hv
  have hle_half : G.dist w v ≤ γ.length / 2 := by
    rw [← hiw, ← hiv, cycDist_eq_dist hdist]; exact cycDist_le_half iw iv
  omega

private lemma case3_metricDim_le_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u : V} (hu : u ∈ cycleVerts γ)
    (htree_u : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hpath_other : ∀ w ∈ cycleVerts γ, w ≠ u → IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) w) :
    G.metricDim ≤ (cycleBranchGraph hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u).metricDim + 1 := by
  classical
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  set H := cycleBranchGraph hG.isUnicyclic.1 γ hdisj u
  obtain ⟨S₀, hS₀_card, hS₀_gen⟩ := H.exists_finset_card_eq_metricDim
  obtain ⟨a₀, b₀, hab₀⟩ := htree_u.nontrivial_cycleBranchSet hG.isUnicyclic.1 γ hdisj hu
  obtain ⟨α', hα'S₀, -⟩ := hS₀_gen hab₀
  obtain ⟨v, hv, huv⟩ := exists_mem_cycleVerts_dist_eq_half hG γ hu
  let emb : cycleBranchSet hG.isUnicyclic.1 γ hdisj u ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set S : Finset V := insert v (S₀.map emb)
  refine (metricDim_le_of_isMetricGenerator (S := S) ?_).trans
    ((Finset.card_insert_le _ _).trans (by rw [Finset.card_map, hS₀_card]))
  rw [hG.isUnicyclic.1.isMetricGenerator_iff_dist]
  intro x y hxy; by_contra hnot; push Not at hnot
  have hdv : G.dist v x = G.dist v y := hnot v (Finset.mem_insert_self _ _)
  have hd_S₀ : ∀ s ∈ S₀, G.dist s.1 x = G.dist s.1 y := fun s hs ↦
    hnot s.1 (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨s, hs, rfl⟩))
  by_cases hxu : x ∈ cycleBranchSet hG.isUnicyclic.1 γ hdisj u <;>
    by_cases hyu : y ∈ cycleBranchSet hG.isUnicyclic.1 γ hdisj u
  · obtain ⟨s, hs, hne_H⟩ := ((connected_cycleBranchGraph hG.isUnicyclic.1 γ hdisj hu
      |>.isMetricGenerator_iff_dist (S₀ : Set _)).mp hS₀_gen)
      (show (⟨x, hxu⟩ : cycleBranchSet hG.isUnicyclic.1 γ hdisj u) ≠ ⟨y, hyu⟩ from
        Subtype.coe_ne_coe.mp hxy)
    rw [dist_cycleBranchGraph_eq hG.isUnicyclic.1 γ hdisj hu,
      dist_cycleBranchGraph_eq hG.isUnicyclic.1 γ hdisj hu] at hne_H
    exact hne_H (hd_S₀ s hs)
  · exact case3_not_eq_dist_mixed hG γ hu hv huv α'.2 hxu hyu (hd_S₀ α' hα'S₀).symm hdv.symm
  · exact case3_not_eq_dist_mixed hG γ hu hv huv α'.2 hyu hxu (hd_S₀ α' hα'S₀) hdv
  · have hd_αx := dist_eq_add_of_mem_cycleBranchSet_of_notMem hG.isUnicyclic.1 γ hdisj hu α'.2 hxu
    have hd_αy := dist_eq_add_of_mem_cycleBranchSet_of_notMem hG.isUnicyclic.1 γ hdisj hu α'.2 hyu
    have hdu : G.dist u x = G.dist u y := by have := hd_S₀ α' hα'S₀; omega
    have hrx_ne : cycleRoot hG.isUnicyclic.1 γ hdisj x ≠ u :=
      mt (mem_cycleBranchSet_iff hG.isUnicyclic.1 γ hdisj u x).mpr hxu
    exact hxy (eq_of_dist_antipodal_eq_of_isRootedPathBranch hG γ hu hv huv
      (hpath_other _ (cycleRoot_mem_cycleVerts hG.isUnicyclic.1 γ hdisj x) hrx_ne) hdu hdv)

omit [Fintype V] in
private lemma isZeroForcingSet_induce_of_cut [Finite V] {G : SimpleGraph V} {A : Set V} {u : V}
    (hcut : ∀ a ∈ A, a ≠ u → ∀ b, G.Adj a b → b ∈ A)
    {Z C : Set V} {L : List (V × V)} (hL : G.IsForcingSeq Z L)
    (huniv : Z ∪ {w | w ∈ L.map Prod.snd} = Set.univ) (hZC : Z ⊆ C)
    (hu_or : u ∈ C ∨ ∀ x, (x, u) ∈ L → x ∈ A) :
    (G.induce A).IsZeroForcingSet (Subtype.val ⁻¹' C) := by
  set C' : Set A := Subtype.val ⁻¹' C
  have hpref : ∀ k ≤ L.length,
      Subtype.val ⁻¹' (forcingPrefix Z L k) ⊆ (G.induce A).zeroForcingClosure C' := by
    intro k hk; induction k with
    | zero =>
      intro z hz; rw [Set.mem_preimage, forcingPrefix_zero] at hz
      exact (G.induce A).subset_zeroForcingClosure C' (hZC hz)
    | succ k ih =>
      have hklt : k < L.length := hk
      have hprev := ih hklt.le
      intro z hz; rw [Set.mem_preimage] at hz
      rcases (mem_forcingPrefix _ _ _ _).mp hz with hzZ | hzL
      · exact hprev (Or.inl hzZ)
      · rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
          List.mem_append, List.mem_singleton] at hzL
        rcases hzL with hpre | heq_z
        · exact hprev (Or.inr hpre)
        · by_cases hz_cl : z ∈ (G.induce A).zeroForcingClosure C'
          · exact hz_cl
          · have hfk := (zeroForces_iff _ _ _ _).mp ((isForcingSeq_iff _ _ _).mp hL ⟨k, hklt⟩)
            have hxA : L[k].1 ∈ A := by
              by_cases hzu : z.1 = u
              · rcases hu_or with huC | hallA
                · have hzC' : z ∈ C' := by change z.1 ∈ C; exact hzu ▸ huC
                  exact (hz_cl ((G.induce A).subset_zeroForcingClosure C' hzC')).elim
                · have hp : L[k] = (L[k].1, u) := Prod.ext rfl (heq_z.symm.trans hzu)
                  exact hallA L[k].1 (hp ▸ List.getElem_mem hklt)
              · exact hcut z.1 z.2 hzu L[k].1 (heq_z ▸ hfk.2.2.1).symm
            rw [← (G.induce A).zeroForcingStep_zeroForcingClosure C']
            refine Or.inr ⟨⟨L[k].1, hxA⟩, hprev hfk.1, hz_cl, heq_z ▸ hfk.2.2.1,
              fun w haw hw_not ↦ Subtype.ext ?_⟩
            exact (hfk.2.2.2 w.1 haw fun hwP ↦ hw_not (hprev hwP)).trans heq_z.symm
  rw [isZeroForcingSet_iff]
  have htop := hpref L.length le_rfl
  rw [forcingPrefix_of_length_le Z L le_rfl, huniv, Set.preimage_univ] at htop
  exact Set.eq_univ_of_univ_subset htop

omit [Fintype V] in
private lemma map_induce_walk_eq {G : SimpleGraph V} {W : Set V} :
    ∀ {a b : V} (q : G.Walk a b) (hsub : ∀ x ∈ q.support, x ∈ W),
      (q.induce W hsub).map (Embedding.induce W).toHom = q
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q', hsub => by simp [Walk.induce, map_induce_walk_eq q']

private lemma case3_zeroForcingNumber_ge_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u : V} (hu : u ∈ cycleVerts γ) :
    (cycleBranchGraph hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u).zeroForcingNumber + 1 ≤
      G.zeroForcingNumber := by
  classical
  rw [cycleBranchGraph_def]
  set hdisj := isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ
  set V_u := cycleBranchSet hG.isUnicyclic.1 γ hdisj u
  set W_u : Set V := V_uᶜ ∪ {u}
  have hcutV : ∀ a ∈ V_u, a ≠ u → ∀ b, G.Adj a b → b ∈ V_u := fun a ha hau _ hab ↦
    adj_mem_cycleBranchSet_of_ne hG.isUnicyclic.1 γ hdisj hu ha hau hab
  have hcutW : ∀ a ∈ W_u, a ≠ u → ∀ b, G.Adj a b → b ∈ W_u := fun a ha hau b hab ↦
    (em (b = u)).elim Or.inr fun hbu ↦ Or.inl fun hbV ↦
      ha.resolve_right hau (hcutV b hbV hbu a hab.symm)
  have h2W : 2 ≤ (G.induce W_u).zeroForcingNumber :=
    two_le_zeroForcingNumber_of_not_isAcyclic fun hacyc ↦ by
      obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      have hsub : ∀ x ∈ c.support, x ∈ W_u := fun x hx ↦
        (em (x ∈ V_u)).elim (fun hxV ↦ Or.inr
          (eq_of_mem_cycleBranchSet_of_mem_cycleVerts hG.isUnicyclic.1 _ hdisj hxV
            ((mem_cycleVerts_ofWalk_iff c hc x).mpr hx))) Or.inl
      let cW := c.induce W_u hsub
      have hmap : cW.map (Embedding.induce W_u).toHom = c := map_induce_walk_eq c hsub
      have hcW : cW.IsCycle := by
        rw [Walk.isCycle_def, Walk.isTrail_def]
        have hed : (cW.map (Embedding.induce W_u).toHom).edges =
            cW.edges.map (Sym2.map Subtype.val) := Walk.edges_map _ cW
        have hsp : (cW.map (Embedding.induce W_u).toHom).support.tail =
            cW.support.tail.map Subtype.val := by
          rw [Walk.support_map, List.map_tail]; rfl
        rw [hmap] at hed hsp
        refine ⟨(hed ▸ hc.isTrail.edges_nodup).of_map _, ?_,
          (hsp ▸ hc.support_nodup).of_map _⟩
        rintro hnil; exact hc.ne_nil (hmap ▸ by simp [hnil])
      exact hacyc cW hcW
  obtain ⟨Z, hZ, hZ_card⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L, hL, _, hdisj_L, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
  have hsplit : Z.ncard = (Z ∩ V_u).ncard + (Z \ V_u).ncard := by
    rw [← Set.ncard_union_eq disjoint_inf_sdiff (Set.toFinite _) (Set.toFinite _),
      Set.inter_union_sdiff]
  have hcard_pre : ∀ (S C : Set V), (Subtype.val ⁻¹' C : Set S).ncard = (C ∩ S).ncard :=
    fun S C ↦ by
      rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ S)))]
      congr 1; ext x; exact ⟨fun ⟨⟨y, hy⟩, hyC, hxy⟩ ↦ hxy ▸ ⟨hyC, hy⟩,
        fun ⟨hxC, hxS⟩ ↦ ⟨⟨x, hxS⟩, hxC, rfl⟩⟩
  by_cases hallV : ∀ x, (x, u) ∈ L → x ∈ V_u
  · have hZV := (G.induce V_u).zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_induce_of_cut hcutV hL huniv .rfl (Or.inr hallV))
    have hZW := (G.induce W_u).zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_induce_of_cut hcutW hL huniv (Set.subset_insert u Z)
        (Or.inl (Set.mem_insert u Z)))
    rw [hcard_pre] at hZV hZW
    have hsub_W : insert u Z ∩ W_u ⊆ insert u (Z \ V_u) := fun z ⟨h1, h2⟩ ↦
      h1.elim Or.inl fun hz ↦
        (em (z = u)).elim Or.inl fun hzu ↦ Or.inr ⟨hz, h2.resolve_right hzu⟩
    have hle_W : (insert u Z ∩ W_u).ncard ≤ (Z \ V_u).ncard + 1 :=
      (Set.ncard_le_ncard hsub_W (Set.toFinite _)).trans (Set.ncard_insert_le u (Z \ V_u))
    omega
  · push Not at hallV
    obtain ⟨x₀, hx₀L, hx₀_notV⟩ := hallV
    have hu_notZ : u ∉ Z := fun huZ ↦
      Set.disjoint_left.mp hdisj_L huZ (List.mem_map.mpr ⟨(x₀, u), hx₀L, rfl⟩)
    have hallW : ∀ x, (x, u) ∈ L → x ∈ W_u := fun x hxL ↦
      Or.inl (isForcingSeq_fst_eq_of_mem hL hxL hx₀L ▸ hx₀_notV)
    have hZV := (G.induce V_u).zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_induce_of_cut hcutV hL huniv (Set.subset_insert u Z)
        (Or.inl (Set.mem_insert u Z)))
    have hZW := (G.induce W_u).zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_induce_of_cut hcutW hL huniv .rfl (Or.inr hallW))
    rw [hcard_pre] at hZV hZW
    have hsub_V : insert u Z ∩ V_u ⊆ insert u (Z ∩ V_u) :=
      fun z ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hz ↦ Or.inr ⟨hz, h2⟩
    have hle_V : (insert u Z ∩ V_u).ncard ≤ (Z ∩ V_u).ncard + 1 :=
      (Set.ncard_le_ncard hsub_V (Set.toFinite _)).trans (Set.ncard_insert_le u (Z ∩ V_u))
    have hsub_W : Z ∩ W_u ⊆ Z \ V_u :=
      fun z ⟨hzZ, h2⟩ ↦ ⟨hzZ, h2.resolve_right fun hzu ↦ hu_notZ (hzu ▸ hzZ)⟩
    have hle_W : (Z ∩ W_u).ncard ≤ (Z \ V_u).ncard :=
      Set.ncard_le_ncard hsub_W (Set.toFinite _)
    omega

/-- On an odd unicyclic graph `G` with cycle `γ` in which `u ∈ cycleVerts γ` has a rooted-tree
branch `T_u` and every other cycle branch `T_w` (`w ≠ u`) is a rooted path,
`G.metricDim ≤ G.zeroForcingNumber`. -/
theorem isOddUnicyclic_case3_unique_isRootedTreeBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsOddUnicyclic G) (γ : G.SimpleCycle) {u : V} (hu : u ∈ cycleVerts γ)
    (htree_u : IsRootedTreeBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) u)
    (hpath_other : ∀ w ∈ cycleVerts γ, w ≠ u → IsRootedPathBranch hG.isUnicyclic.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) w) :
    G.metricDim ≤ G.zeroForcingNumber := by
  have h1 := case3_metricDim_le_add_one hG γ hu htree_u hpath_other
  have h2 := isTree_metricDim_le_zeroForcingNumber (isTree_cycleBranchGraph hG.isUnicyclic γ
    (isUnicyclic_deleteEdges_cycle_not_reachable hG.isUnicyclic γ) hu)
  have h3 := case3_zeroForcingNumber_ge_add_one hG γ hu
  omega

end CasesOneToThree

/-! ### 3. Bridge-Reachability Criteria for Violating Tree Equality -/

section TreeEqualityViolation

variable {V : Type*} [Fintype V]

/-- On a finite tree `T`, a degree-2 vertex `z` all of whose neighbors `w` contain a major vertex
of `T` in `T.bridgeReachSet w z` is an interior degree-2 vertex. -/
theorem isInteriorDegTwoVertex_of_forall_adj_major {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {z : V} (hdeg2 : T.degree z = 2)
    (hall : ∀ w, T.Adj z w → ∃ r ∈ T.bridgeReachSet w z, IsMajorVertex T r) :
    IsInteriorDegTwoVertex T z := by
  refine isInteriorDegTwoVertex_iff.mpr ⟨hdeg2, fun hext ↦ ?_⟩
  classical
  obtain ⟨_, l, m, hlm, p₀, hp₀, hzs₀, _⟩ := isExteriorDegTwoVertex_iff.mp hext
  set p := terminalPath hT.connected hlm
  obtain ⟨hp, hdeg_p⟩ := terminalPath_spec hT.connected hlm
  have hp_eq : p₀ = p :=
    (hT.uniquePath_eq_of_isPath hp₀).trans (hT.uniquePath_eq_of_isPath hp).symm
  have hzs : z ∈ p.support := hp_eq ▸ hzs₀
  have hzl : z ≠ l := by rintro rfl; have := hlm.degree_eq_one; omega
  have hzm : z ≠ m := by rintro rfl; have := hlm.isMajorVertex.three_le_degree; omega
  set q₁ := p.takeUntil z hzs
  have hq₁_path : q₁.IsPath := hp.takeUntil hzs
  have hm_not_q₁ : m ∉ q₁.support := Walk.endpoint_notMem_support_takeUntil hp hzs hzm.symm
  set w := q₁.penultimate
  have hadj_zw : T.Adj z w := (q₁.adj_penultimate (Walk.not_nil_of_ne hzl.symm)).symm
  have hbr : T.IsBridge s(w, z) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj_zw.symm
  have hwm : w ∈ q₁.support := q₁.getVert_mem_support _
  have hz_not_qw : z ∉ (q₁.takeUntil w hwm).support :=
    Walk.endpoint_notMem_support_takeUntil hq₁_path hwm hadj_zw.ne
  have hl_br : l ∈ T.bridgeReachSet w z :=
    mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨(q₁.takeUntil w hwm).reverse, fun hed ↦ hz_not_qw
        ((q₁.takeUntil w hwm).mem_support_of_mem_edges (by simpa [Walk.edges_reverse] using hed)
          (Sym2.mem_mk_right w z))⟩)
  obtain ⟨r, hr_br, hr_maj⟩ := hall w hadj_zw
  obtain ⟨q_del⟩ := reachable_deleteEdges_of_mem_bridgeReachSet hl_br hr_br
  let q := (q_del.mapLe (deleteEdges_le _)).toPath
  have hdeg_q₁ : ∀ y ∈ q₁.support, y ≠ l → y ≠ z → T.degree y = 2 := fun y hy hyl _ ↦
    hdeg_p y (Walk.support_takeUntil_subset_support p hzs hy) hyl fun hym ↦ hm_not_q₁ (hym ▸ hy)
  rcases path_prefix_or_passes_end_of_degTwo_path hq₁_path hlm.degree_eq_one hdeg_q₁ q.2 with
    ⟨_, hreq⟩ | ⟨_, hzin, _⟩
  · have hr_supp : r ∈ q₁.support := hreq ▸ q₁.getVert_mem_support _
    have hrz : r ≠ z := fun h ↦ hbr.notMem_bridgeReachSet (h ▸ hr_br)
    have hle2 : T.degree r ≤ 2 := by
      by_cases hrl : r = l
      · subst hrl; rw [hlm.degree_eq_one]; omega
      · rw [hdeg_q₁ r hr_supp hrl hrz]
    have := hr_maj.three_le_degree; omega
  · exact hbr.notMem_bridgeReachSet
      (hbr.mem_bridgeReachSet_of_mem_support_of_isPath q.2 hl_br hr_br hzin)

/-- On a finite tree `T`, if at most one neighbor `w` of `z` lacks a major vertex of `T` in
`T.bridgeReachSet w z`, then `terminalDegree T z ≤ 1`. -/
theorem terminalDegree_le_one_of_at_most_one_nonmajor {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (z : V)
    (huniq : ∀ w₁ w₂, T.Adj z w₁ → T.Adj z w₂ →
      (∀ r ∈ T.bridgeReachSet w₁ z, ¬ IsMajorVertex T r) →
      (∀ r ∈ T.bridgeReachSet w₂ z, ¬ IsMajorVertex T r) → w₁ = w₂) :
    terminalDegree T z ≤ 1 := by
  rw [terminalDegree_def]
  refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {l₁ l₂} hl₁ hl₂ ↦ ?_
  set p₁ := terminalPath hT.connected hl₁; set p₂ := terminalPath hT.connected hl₂
  obtain ⟨hp₁, hdeg₁⟩ := terminalPath_spec hT.connected hl₁
  obtain ⟨hp₂, _⟩ := terminalPath_spec hT.connected hl₂
  have hno_maj : ∀ {l : V} (hl : IsTerminalOf T l z) {r : V},
      r ∈ T.bridgeReachSet (terminalPath hT.connected hl).penultimate z → ¬ IsMajorVertex T r := by
    intro l hl r hr hrm
    rw [← terminalBranch_eq_bridgeReachSet hT.connected hl] at hr
    obtain ⟨_, hdeg⟩ := terminalPath_spec hT.connected hl
    by_cases hrl : r = l
    · subst hrl; have := hl.degree_eq_one; have := hrm.three_le_degree; omega
    · have := hdeg r hr.1 hrl hr.2; have := hrm.three_le_degree; omega
  have hpen_eq := huniq p₁.penultimate p₂.penultimate
    (p₁.adj_penultimate (Walk.not_nil_of_ne (terminalPath_ne hl₁))).symm
    (p₂.adj_penultimate (Walk.not_nil_of_ne (terminalPath_ne hl₂))).symm
    (fun _ hr ↦ hno_maj hl₁ hr) (fun _ hr ↦ hno_maj hl₂ hr)
  exact eq_terminal_of_penultimate_eq hp₁ hp₂ hl₁.degree_eq_one hl₂.degree_eq_one
    (terminalPath_ne hl₁) (terminalPath_ne hl₂) hdeg₁ hpen_eq

/-- On a finite tree `T`, if `T.degree z ≤ 3` and `z` has two distinct neighbors `n₁ ≠ n₂` whose
bridge reachability sets `T.bridgeReachSet nᵢ z` each contain a major vertex of `T`, then `z` is
either an interior degree-2 vertex or a major vertex of terminal degree at most `1`. -/
theorem violation_of_two_major_neighbors_and_deg_le_three {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {z n₁ n₂ : V} (hdeg_le3 : T.degree z ≤ 3)
    (hn₁₂ : n₁ ≠ n₂) (ha₁ : T.Adj z n₁) (ha₂ : T.Adj z n₂)
    (hm₁ : ∃ r ∈ T.bridgeReachSet n₁ z, IsMajorVertex T r)
    (hm₂ : ∃ r ∈ T.bridgeReachSet n₂ z, IsMajorVertex T r) :
    IsInteriorDegTwoVertex T z ∨ (IsMajorVertex T z ∧ terminalDegree T z ≤ 1) := by
  classical
  have hsub2 : ({n₁, n₂} : Finset V) ⊆ T.neighborFinset z := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hge2 : 2 ≤ T.degree z := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pair hn₁₂).symm.trans_le (Finset.card_le_card hsub2)
  by_cases hdeg2 : T.degree z = 2
  · left
    have heq_nb : T.neighborFinset z = {n₁, n₂} :=
      (Finset.eq_of_subset_of_card_le hsub2
        (by rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hn₁₂])).symm
    refine isInteriorDegTwoVertex_of_forall_adj_major hT hdeg2 fun w hadj ↦ ?_
    have hw : w ∈ ({n₁, n₂} : Finset V) := heq_nb ▸ (mem_neighborFinset T z w).mpr hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · right
    have hdeg3 : T.degree z = 3 := by omega
    refine ⟨isMajorVertex_iff.mpr (by omega),
      terminalDegree_le_one_of_at_most_one_nonmajor hT z fun w₁ w₂ hw₁ hw₂ hno₁ hno₂ ↦ ?_⟩
    have hcard1 : (T.neighborFinset z \ {n₁, n₂}).card = 1 := by
      have hs := Finset.card_sdiff_add_card_eq_card hsub2
      rw [Finset.card_pair hn₁₂, card_neighborFinset_eq_degree, hdeg3] at hs; omega
    have hmem_sd : ∀ {w : V}, T.Adj z w → (∀ r ∈ T.bridgeReachSet w z, ¬ IsMajorVertex T r) →
        w ∈ T.neighborFinset z \ {n₁, n₂} := fun {w} hw hno ↦ by
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw, fun h ↦ by obtain ⟨r, hr, hm⟩ := h ▸ hm₁; exact hno r hr hm,
        fun h ↦ by obtain ⟨r, hr, hm⟩ := h ▸ hm₂; exact hno r hr hm⟩
    exact Finset.card_le_one.mp hcard1.le w₁ (hmem_sd hw₁ hno₁) w₂ (hmem_sd hw₂ hno₂)

end TreeEqualityViolation

end Papers.arxiv_2111_07845
