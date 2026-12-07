module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.PiecewisePseudoDim
public import Papers.arxiv_2111_11207.TreePartition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Parameter-Space Partitions and Multi-Instance Refinements for Tree Search

Formalization of the full parameter-space piecewise-constant decompositions in Section 3 and
Appendix B of Balcan, Prasad, Sandholm, and Vitercik, *Improved Sample Complexity Bounds for
Branch-and-Cut* (`arXiv:2111.11207v2`), under standard Lean axioms.

## Main declarations

- `exists_multiNodeScore_interval_partition`: for fixed action parameters $\mu \in \mathbb{R}^d$,
  $[0, 1]$ is partitioned into at most $k^{5 \Delta}$ nonempty convex intervals on each of which
  the tree built by Algorithm 2 is constant as $\lambda$ varies.
- `exists_depth_multiAction_partition`: simultaneous depth-by-depth box partition of $[0, 1]^d$
  across $N \ge 1$ problem instances for the fathom-suppressed engine $\mathcal{A}'$, yielding at
  most $N^{d j} k^{d j (j - 1) / 2} b^{d j}$ boxes at depth $j \le \Delta$.
- `exists_multiInstance_multiAction_partition`: simultaneous common refinement across $N \ge 1$
  problem instances partitioning $[0, 1]^{d + 1}$ into at most
  $N^{d \Delta + 1} k^{d \Delta (9 + \Delta)} b^{d \Delta}$ coordinate boxes on which Algorithm 2
  is simultaneously constant on all $N$ instances.
- `exists_multiAction_box_partition` and `exists_singleAction_rect_partition` (Lemma 3.3):
  full $[0, 1]^{d + 1}$ (respectively $[0, 1]^2$) partition into at most
  $k^{d \Delta (9 + \Delta)} b^{d \Delta}$ boxes (respectively $k^{\Delta (9 + \Delta)} b^\Delta$
  rectangles) on which Algorithm 2 (respectively Algorithm 1) is constant.
- `exists_nontrivial_treePartition_witness`: concrete non-degenerate witness on $[0, 1]^2$
  extending `exists_nontrivial_treeSearch_witness` where both $\mu$ and $\lambda$ alter the
  terminated search tree.

## Source correspondence

- `arxiv.tex`, Section 3, Lemma 3.3 (lines 154–164):
  `exists_multiNodeScore_interval_partition`, `exists_singleAction_rect_partition`.
- `arxiv.tex`, Appendix B (lines 410–424):
  `exists_depth_multiAction_partition`, `exists_multiInstance_multiAction_partition`,
  `exists_multiAction_box_partition`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2111_11207

open Function ProbabilityTheory Set
open scoped BigOperators

/-! ### 1. Auxiliary Tree Bounds and Fathom-Suppressed Helpers -/

section TreeHelpers

variable {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
  (engine : MultiActionSearchEngine Q A d)
  (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
  (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
  (lam : ℝ) (mu : Fin d → ℝ)

private lemma nodes_mono_multi (Δ : ℕ) (T₀ : PartialTree Q) {m n : ℕ} (hmn : m ≤ n) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] T₀).nodes ⊆
      ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] T₀).nodes := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nodes_subset_multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ _)

private lemma nodesLe_zero_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    nodesLe (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) 0 =
      {TreePath.rootOnly root} := by
  let _ := Classical.decEq (TreePath Q)
  ext u
  simp only [mem_nodesLe_iff, Finset.mem_singleton, Nat.le_zero]
  constructor
  · rintro ⟨hu, hdep⟩
    exact TreePath.ext (eq_root_of_mem_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ hu)
      (List.length_eq_zero_iff.mp hdep)
  · rintro rfl
    exact ⟨iterate_nodes_subset_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ 0 (by simp),
      by simp⟩

private lemma card_level_runMultiTreeSearch_le (root : Q) (Δ k j : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) :
    (let _ := Classical.propDecidable
     ((runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes.filter
       fun u ↦ u.depth = j).card) ≤ k ^ j := by
  let _ := Classical.propDecidable
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  rw [← hn]
  induction j with
  | zero =>
    have hsub : (((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
        (PartialTree.singleton root)).nodes.filter fun u ↦ u.depth = 0) ⊆
        {TreePath.rootOnly root} := by
      intro u hu; rw [Finset.mem_filter] at hu
      have hu' : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes := hn ▸ hu.1
      exact Finset.mem_singleton.mpr
        (TreePath.ext (eq_root_of_mem_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ hu')
          (List.length_eq_zero_iff.mp hu.2))
    simpa using Finset.card_le_card hsub
  | succ j ih =>
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
    let _ := Classical.decEq (TreePath Q)
    let P := T.nodes.filter fun u ↦ u.depth = j
    have hsub : T.nodes.filter (fun v ↦ v.depth = j + 1) ⊆ P.biUnion T.childrenOf := by
      intro v hv; rw [Finset.mem_filter] at hv
      have hpos : 0 < v.depth := hv.2.symm ▸ Nat.succ_pos j
      obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos hpos
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr
        ⟨T.prefix_closed hv.1 (TreePath.isPrefix_snoc_self u q), Nat.succ.inj (hud.trans hv.2)⟩,
        PartialTree.snoc_mem_childrenOf_iff.mpr hv.1⟩
    have hch_le : ∀ u : TreePath Q, (T.childrenOf u).card ≤ k := by
      intro u; by_cases hu : u ∈ T.nodes
      · by_cases hleaf : T.isLeaf u
        · rw [hleaf.2]; simp
        · obtain ⟨m, hum, hA, _, _, _, _, hch⟩ :=
            exists_expand_step_of_not_isLeaf_runMultiTreeSearch
              engine n₁ n₂ a₁ a₂ lam mu root Δ (hn ▸ hu) (hn ▸ hleaf)
          rw [hn]
          set Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
            (PartialTree.singleton root)
          set a := fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
            (engine.actions i Tm u) (hA i) (mu i)
          rw [hch]
          exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans (hk Tm u a hum))
      · have hemp : T.childrenOf u = ∅ := by
          ext v; simp only [PartialTree.mem_childrenOf_iff, Finset.notMem_empty, iff_false,
            not_and, not_exists]
          rintro hv q rfl; exact hu (T.prefix_closed hv (TreePath.isPrefix_snoc_self u q))
        rw [hemp]; simp
    calc (T.nodes.filter fun v ↦ v.depth = j + 1).card
        ≤ (P.biUnion T.childrenOf).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ P, (T.childrenOf u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ P, k := Finset.sum_le_sum fun u _ ↦ hch_le u
      _ = P.card * k := by simp
      _ ≤ k ^ j * k := Nat.mul_le_mul_right k ih
      _ = k ^ (j + 1) := (pow_succ k j).symm

private lemma selectLinearMax_eq_of_multiTreeSearchStep_eq_fathomNode
    {Δ : ℕ} {T : PartialTree Q} {u : TreePath Q}
    (hu : u ∈ T.unfathomedLeaves) (hU : T.unfathomedLeaves.Nonempty)
    (heq : multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T.fathomNode u) :
    selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam = u := by
  have hu_mem : u ∈ (T.fathomNode u).fathomed :=
    PartialTree.mem_fathomed_fathomNode_iff.mpr (Or.inl ⟨T.unfathomedLeaves_subset_nodes hu, rfl⟩)
  have hu_not : u ∉ T.fathomed := (PartialTree.mem_unfathomedLeaves_iff.mp hu).2
  rw [← heq, multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)] at hu_mem
  dsimp only at hu_mem
  split_ifs at hu_mem
  · exact ((PartialTree.mem_fathomed_fathomNode_iff.mp hu_mem).resolve_right hu_not).2.symm
  · exact ((PartialTree.mem_fathomed_fathomNode_iff.mp hu_mem).resolve_right hu_not).2.symm
  · rw [PartialTree.fathomed_expandNode] at hu_mem; exact False.elim (hu_not hu_mem)
  · exact ((PartialTree.mem_fathomed_fathomNode_iff.mp hu_mem).resolve_right hu_not).2.symm

omit [LinearOrder Q] in
private lemma selectLinearMax_action_eq_pathWise
    (heng : IsPathWiseMultiEngine engine)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    {T : PartialTree Q} {u : TreePath Q} (huL : u ∈ T.leaves)
    (hAT : ∀ i : Fin d, (engine.actions i T u).Nonempty)
    (hAP : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty) (i : Fin d) :
    selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hAT i) (mu i) =
      selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
        (engine.actions i u.toPartialTree u) (hAP i) (mu i) := by
  have hact := (heng.1 i).eq_of_mem_leaves huL
  have hs₁ : a₁ i T u = a₁ i u.toPartialTree u := funext fun a ↦ (ha₁ i).eq_of_mem_leaves huL a
  have hs₂ : a₂ i T u = a₂ i u.toPartialTree u := funext fun a ↦ (ha₂ i).eq_of_mem_leaves huL a
  congr 1

private lemma childrenOf_runMultiTreeSearch_suppress_eq
    (heng : IsPathWiseMultiEngine engine)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu : u ∈ (runMultiTreeSearch (suppressMultiFathom engine)
      n₁ n₂ a₁ a₂ lam mu root Δ).nodes)
    (hdepth : u.depth < Δ) :
    let _ := Classical.decEq (TreePath Q)
    let T' := runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ
    T'.childrenOf u =
      if hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty then
        let act : Fin d → A := fun i ↦ selectLinearMax (a₁ i u.toPartialTree u)
          (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu i)
        ((engine.children u.toPartialTree u act).map u.snoc).toFinset
      else ∅ := by
  let _ := Classical.decEq (TreePath Q)
  set T' := runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ
  dsimp only
  have hch_path : ∀ {Tm : PartialTree Q} (hum_L : u ∈ Tm.leaves)
      (hA_Tm : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm u).Nonempty)
      (hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty),
      (suppressMultiFathom engine).children Tm u (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
        ((suppressMultiFathom engine).actions i Tm u) (hA_Tm i) (mu i)) =
      engine.children u.toPartialTree u (fun i ↦ selectLinearMax (a₁ i u.toPartialTree u)
        (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu i)) := by
    intro Tm hum_L hA_Tm hA
    have hact_eq : (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
        ((suppressMultiFathom engine).actions i Tm u) (hA_Tm i) (mu i)) =
        (fun i ↦ selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
        (engine.actions i u.toPartialTree u) (hA i) (mu i)) := funext fun i ↦
      selectLinearMax_action_eq_pathWise engine a₁ a₂ mu heng ha₁ ha₂ hum_L hA_Tm hA i
    rw [suppressMultiFathom_children, hact_eq]
    exact heng.2.eq_of_mem_leaves hum_L _
  by_cases hleaf : T'.isLeaf u
  · rw [hleaf.2]
    by_cases hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty
    · rw [dite_eq_left_of_eq_true (h := eq_true hA)]
      have huF : u ∈ T'.fathomed := by
        rw [fathomed_eq_leaves_runMultiTreeSearch]; exact PartialTree.mem_leaves_iff.mpr hleaf
      obtain ⟨m, hum, hm_fath⟩ := exists_fathom_step_of_mem_fathomed_runMultiTreeSearch
        (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ huF
      set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
        n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
      have hU : Tm.unfathomedLeaves.Nonempty := ⟨u, hum⟩
      have huSel_eq := selectLinearMax_eq_of_multiTreeSearchStep_eq_fathomNode
        (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu hum hU hm_fath
      have hA_Tm : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm u).Nonempty :=
        fun i ↦ by rw [suppressMultiFathom_actions, (heng.1 i).eq_of_mem_leaves hum_L]; exact hA i
      have hch_eq := hch_path hum_L hA_Tm hA
      by_cases hcs_empty : engine.children u.toPartialTree u (fun i ↦ selectLinearMax
          (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
          (engine.actions i u.toPartialTree u) (hA i) (mu i)) = []
      · simp [hcs_empty]
      · exfalso
        have hu_notF : u ∉ Tm.fathomed := (PartialTree.mem_unfathomedLeaves_iff.mp hum).2
        have hstep := hm_fath
        rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)] at hstep
        dsimp only at hstep; rw [huSel_eq] at hstep
        have hc1 : (decide (u.depth = Δ) || (suppressMultiFathom engine).fathom Tm u none) =
            false := by simp [hdepth.ne]
        rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hc1)),
          dite_eq_left_of_eq_true (h := eq_true hA_Tm)] at hstep
        let actTm : Fin d → A := fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
          ((suppressMultiFathom engine).actions i Tm u) (hA_Tm i) (mu i)
        have hc2 : ((suppressMultiFathom engine).fathom Tm u (some actTm) ||
            ((suppressMultiFathom engine).children Tm u actTm).isEmpty) = false := by
          rw [suppressMultiFathom_fathom, Bool.false_or, hch_eq, List.isEmpty_eq_false_iff]
          exact hcs_empty
        rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hc2))] at hstep
        have hfath_u : u ∈ (Tm.fathomNode u).fathomed :=
          PartialTree.mem_fathomed_fathomNode_iff.mpr (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩)
        rw [← hstep, PartialTree.fathomed_expandNode] at hfath_u
        exact hu_notF hfath_u
    · rw [dite_eq_right_of_eq_false (h := eq_false hA)]
  · obtain ⟨m, hum, hA_Tm, _, _, _, _, hch⟩ :=
      exists_expand_step_of_not_isLeaf_runMultiTreeSearch
        (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ hu hleaf
    set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
      n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
    have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
    have hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty := fun i ↦ by
      rw [← (heng.1 i).eq_of_mem_leaves hum_L]; exact hA_Tm i
    rw [dite_eq_left_of_eq_true (h := eq_true hA), hch, hch_path hum_L hA_Tm hA]

private lemma card_unfathomedLeaves_iterate_multi_le_one (root : Q) (Δ : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ 1) (m : ℕ) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
      (PartialTree.singleton root)).unfathomedLeaves.card ≤ 1 := by
  let _ := Classical.decEq (TreePath Q)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, hu, hA, _, _, _, hcs_ne, h⟩
    · rw [h]; exact ih
    · rw [h]
      exact (Finset.card_le_card fun v hv ↦
        (PartialTree.mem_unfathomedLeaves_fathomNode_iff.mp hv).1).trans ih
    · rw [h]
      set a : Fin d → A := fun i ↦
        selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
      set cs := engine.children T u a
      have hsub : (T.expandNode u cs).unfathomedLeaves ⊆ (cs.map u.snoc).toFinset := by
        intro v hv
        rw [PartialTree.mem_unfathomedLeaves_iff, PartialTree.mem_leaves_iff,
          PartialTree.isLeaf_iff_forall_not_snoc_mem, PartialTree.fathomed_expandNode] at hv
        rcases PartialTree.mem_nodes_expandNode_iff.mp hv.1.1 with hvT | ⟨_, c, hc, rfl⟩
        · have hv_leaf : v ∈ T.leaves := PartialTree.mem_leaves_iff.mpr
            (PartialTree.isLeaf_iff_forall_not_snoc_mem.mpr
              ⟨hvT, fun q hmem ↦ hv.1.2 q (T.nodes_subset_expandNode u cs hmem)⟩)
          have hvu : v = u := Finset.card_le_one.mp ih v
            (PartialTree.mem_unfathomedLeaves_iff.mpr ⟨hv_leaf, hv.2⟩) u hu
          subst hvu
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil cs hcs_ne
          exact False.elim (hv.1.2 c₀ (PartialTree.mem_nodes_expandNode_iff.mpr
            (Or.inr ⟨T.unfathomedLeaves_subset_nodes hu, c₀, hc₀, rfl⟩)))
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact (Finset.card_le_card hsub).trans
        ((List.toFinset_card_le _).trans ((List.length_map _).le.trans (hk T u a hu)))

end TreeHelpers

/-! ### 2. Pairwise Node-Score Interval Partition of `[0, 1]` -/

section NodeScorePartition

private lemma card_strict_pairs_le_choose {α : Type*} [LinearOrder α] (S : Finset α) :
    (let _ := Classical.propDecidable; ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card) ≤
      S.card.choose 2 := by
  let _ := Classical.decEq α
  let _ := Classical.propDecidable
  let P := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let f : α × α → Finset α := fun p ↦ {p.1, p.2}
  have hinj : Set.InjOn f (P : Set (α × α)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hab₁ : a₁ < b₁ := (Finset.mem_filter.mp h₁).2
    have hab₂ : a₂ < b₂ := (Finset.mem_filter.mp h₂).2
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := by
      have hm : a₁ ∈ f (a₁, b₁) := by simp [f]
      rwa [heq] at hm
    have ha₂ : a₂ ∈ ({a₁, b₁} : Finset α) := by
      have hm : a₂ ∈ f (a₂, b₂) := by simp [f]
      rwa [← heq] at hm
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) := by
      have hm : b₁ ∈ f (a₁, b₁) := by simp [f]
      rwa [heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ hb₁
    have ha : a₁ = a₂ := by
      rcases ha₁ with rfl | rfl
      · rfl
      · rcases ha₂ with h | rfl
        · exact h.symm
        · exact False.elim ((hab₁.trans hab₂).false)
    subst ha
    rcases hb₁ with h | rfl
    · exact False.elim (hab₁.ne' h)
    · rfl
  have hsub : P.image f ⊆ S.powersetCard 2 := by
    intro T hT
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Finset.card_pair hp.2.ne⟩
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact hp.1.1; exact hp.1.2]
  calc P.card = (P.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

private lemma geom_sum_range_mul_sub_one (k n : ℕ) (hk1 : 1 ≤ k) :
    (k - 1) * ∑ j ∈ Finset.range n, k ^ j + 1 = k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
    calc k ^ n + (k - 1) * k ^ n = (1 + (k - 1)) * k ^ n := by ring
      _ = k * k ^ n := by rw [Nat.add_sub_cancel' hk1]

private lemma one_add_choose_two_le_pow {m k Δ : ℕ} (hk2 : 2 ≤ k)
    (hm : m ≤ ∑ j ∈ Finset.range (Δ + 1), k ^ j) :
    1 + m.choose 2 ≤ k ^ (5 * Δ) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hm
    have hc : m.choose 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> rfl
    simp [hc]
  · have hk1 : 1 ≤ k := by omega
    have hsum_mul := geom_sum_range_mul_sub_one k (Δ + 1) hk1
    set Ssum := ∑ j ∈ Finset.range (Δ + 1), k ^ j
    have hm_le : m ≤ 2 * k ^ Δ := by
      have hk_le : k ≤ 2 * (k - 1) := by omega
      have h1 : k * Ssum ≤ 2 * (k - 1) * Ssum := Nat.mul_le_mul_right Ssum hk_le
      have h2 : 2 * (k - 1) * Ssum ≤ 2 * k ^ (Δ + 1) := by
        rw [mul_assoc]; have := Nat.le_add_right ((k - 1) * Ssum) 1; rw [hsum_mul] at this
        omega
      have h3 : k * Ssum ≤ k * (2 * k ^ Δ) := by
        calc k * Ssum ≤ 2 * (k - 1) * Ssum := h1
          _ ≤ 2 * k ^ (Δ + 1) := h2
          _ = k * (2 * k ^ Δ) := by rw [pow_succ']; ring
      exact hm.trans (Nat.le_of_mul_le_mul_left h3 (by omega))
    have hch : m.choose 2 ≤ 2 * k ^ (2 * Δ) := by
      calc m.choose 2 ≤ (2 * k ^ Δ).choose 2 := Nat.choose_le_choose 2 hm_le
        _ = (2 * k ^ Δ) * (2 * k ^ Δ - 1) / 2 := Nat.choose_two_right _
        _ ≤ (2 * k ^ Δ) * (2 * k ^ Δ) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = 2 * k ^ (2 * Δ) := by
            rw [show (2 * k ^ Δ) * (2 * k ^ Δ) = 2 * (2 * (k ^ Δ * k ^ Δ)) by ring,
              Nat.mul_div_right _ (by decide), ← pow_add, ← two_mul]
    have hk_pow : 1 ≤ k ^ (2 * Δ) := Nat.one_le_pow (2 * Δ) k hk1
    have h4_le : 4 ≤ k ^ 2 := by nlinarith
    have hpow_le : k ^ (2 * Δ + 2) ≤ k ^ (5 * Δ) := Nat.pow_le_pow_right hk1 (by omega)
    calc 1 + m.choose 2 ≤ 1 + 2 * k ^ (2 * Δ) := Nat.add_le_add_left hch 1
      _ ≤ k ^ (2 * Δ) + 2 * k ^ (2 * Δ) := Nat.add_le_add_right hk_pow _
      _ ≤ 4 * k ^ (2 * Δ) := by omega
      _ ≤ k ^ 2 * k ^ (2 * Δ) := Nat.mul_le_mul_right _ h4_le
      _ = k ^ (2 * Δ + 2) := by rw [← pow_add, add_comm 2 (2 * Δ)]
      _ ≤ k ^ (5 * Δ) := hpow_le

private theorem exists_convex_partition_selectLinearMax_of_finset
    {Q : Type*} [LinearOrder Q] (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (S : Finset (TreePath Q)) :
    ∃ (s : ℕ) (J : Fin s → Set ℝ),
      s ≤ 1 + S.card.choose 2 ∧
      (∀ c, Convex ℝ (J c)) ∧
      (∀ c, (J c).Nonempty) ∧
      Pairwise (Disjoint on J) ∧
      (⋃ c, J c) = Set.Icc (0 : ℝ) 1 ∧
      ∀ c, ∀ lam₁ ∈ J c, ∀ lam₂ ∈ J c,
        ∀ (T : PartialTree Q) (hU : T.unfathomedLeaves.Nonempty),
          T.unfathomedLeaves ⊆ S →
            selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₁ =
              selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₂ := by
  classical
  let score : ℝ → TreePath Q → ℝ := fun lam u ↦
    lam * n₁ u.toPartialTree u + (1 - lam) * n₂ u.toPartialTree u
  let P := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  let I : Set ℝ := Set.Icc 0 1
  have hI : Convex ℝ I := convex_Icc 0 1
  have hI_ne : I.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hconv_le : ∀ u₁ u₂ : TreePath Q, Convex ℝ {lam : ℝ | score lam u₂ ≤ score lam u₁} := by
    intro u₁ u₂ x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_eq_mul, score] at hx₁ hx₂ ⊢
    have h1 : 1 - (a * x₁ + b * x₂) = a * (1 - x₁) + b * (1 - x₂) := by linarith
    have hl := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    rw [h1]; linarith
  have hconv_lt : ∀ u₁ u₂ : TreePath Q, Convex ℝ {lam : ℝ | score lam u₁ < score lam u₂} := by
    intro u₁ u₂ x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, smul_eq_mul, score] at hx₁ hx₂ ⊢
    have h1 : 1 - (a * x₁ + b * x₂) = a * (1 - x₁) + b * (1 - x₂) := by linarith
    have hl : a * (x₁ * n₁ u₁.toPartialTree u₁ + (1 - x₁) * n₂ u₁.toPartialTree u₁) +
        b * (x₂ * n₁ u₁.toPartialTree u₁ + (1 - x₂) * n₂ u₁.toPartialTree u₁) <
        a * (x₁ * n₁ u₂.toPartialTree u₂ + (1 - x₁) * n₂ u₂.toPartialTree u₂) +
        b * (x₂ * n₁ u₂.toPartialTree u₂ + (1 - x₂) * n₂ u₂.toPartialTree u₂) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hx₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx₁ ha_pos)
          (mul_le_mul_of_nonneg_left hx₂.le hb)
    rw [h1]; linarith
  have hper : ∀ ℓ : Fin P.card,
      ∃ (rℓ : ℕ) (Qℓ : Fin rℓ → Set ℝ),
        rℓ ≤ 2 ∧ (∀ j, Convex ℝ (Qℓ j)) ∧ (∀ j, (Qℓ j).Nonempty) ∧
        Pairwise (Disjoint on Qℓ) ∧ I ⊆ ⋃ j, Qℓ j ∧
        ∀ j, (∀ lam ∈ Qℓ j, score lam (eP ℓ).1.2 ≤ score lam (eP ℓ).1.1) ∨
          (∀ lam ∈ Qℓ j, score lam (eP ℓ).1.1 < score lam (eP ℓ).1.2) := by
    intro ℓ
    set u₁ := (eP ℓ).1.1
    set u₂ := (eP ℓ).1.2
    let A : Set ℝ := I ∩ {lam : ℝ | score lam u₂ ≤ score lam u₁}
    let B : Set ℝ := I ∩ {lam : ℝ | score lam u₁ < score lam u₂}
    have hA_conv : Convex ℝ A := hI.inter (hconv_le u₁ u₂)
    have hB_conv : Convex ℝ B := hI.inter (hconv_lt u₁ u₂)
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hxA hxB ↦
      not_le_of_gt (Set.mem_ofPred_eq.mp hxB.2) (Set.mem_ofPred_eq.mp hxA.2)
    have hI_cov : I ⊆ A ∪ B := fun x hxI ↦ by
      rcases le_or_gt (score x u₂) (score x u₁) with h | h
      · exact Or.inl ⟨hxI, h⟩
      · exact Or.inr ⟨hxI, h⟩
    by_cases hA_ne : A.Nonempty
    · by_cases hB_ne : B.Nonempty
      · refine ⟨2, fun j ↦ if j = 0 then A else B, le_rfl,
          fun j ↦ by fin_cases j <;> simpa using ‹_›,
          fun j ↦ by fin_cases j <;> simpa using ‹_›,
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact False.elim (hij rfl)
            · exact hAB_disj
            · exact hAB_disj.symm
            · exact False.elim (hij rfl),
          fun x hx ↦ ?_, fun j ↦ ?_⟩
        · rcases hI_cov hx with h | h
          · exact Set.mem_iUnion.mpr ⟨0, by simp [h]⟩
          · exact Set.mem_iUnion.mpr ⟨1, by simp [h]⟩
        · fin_cases j
          · exact Or.inl fun _ h ↦ h.2
          · exact Or.inr fun _ h ↦ h.2
      · have hIA : I ⊆ A := fun x hx ↦ (hI_cov hx).resolve_right fun hxB ↦ hB_ne ⟨x, hxB⟩
        refine ⟨1, fun _ ↦ A, by omega, fun _ ↦ hA_conv, fun _ ↦ hA_ne,
          fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
          hIA.trans (Set.subset_iUnion (fun _ : Fin 1 ↦ A) 0), fun _ ↦ Or.inl fun _ h ↦ h.2⟩
    · have hIB : I ⊆ B := fun x hx ↦ (hI_cov hx).resolve_left fun hxA ↦ hA_ne ⟨x, hxA⟩
      obtain ⟨x₀, hx₀⟩ := hI_ne
      refine ⟨1, fun _ ↦ B, by omega, fun _ ↦ hB_conv, fun _ ↦ ⟨x₀, hIB hx₀⟩,
        fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
        hIB.trans (Set.subset_iUnion (fun _ : Fin 1 ↦ B) 0), fun _ ↦ Or.inr fun _ h ↦ h.2⟩
  choose r Qℓ hrl hQc hQn hQd hQcov hQinv using hper
  obtain ⟨s, J, hs_le, hJc, hJn, hJd, hJeq, hJref⟩ :=
    exists_convex_partition_of_family hI (by decide : 1 ≤ 2) r hrl Qℓ hQc hQn hQd hQcov
  have hs_bound : s ≤ 1 + S.card.choose 2 := by
    have hp : P.card ≤ S.card.choose 2 := by
      convert card_strict_pairs_le_choose S
    omega
  refine ⟨s, J, hs_bound, hJc, hJn, hJd, hJeq.symm, fun c lam₁ h1 lam₂ h2 T hU hUS ↦ ?_⟩
  set v₁ := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₁
  set v₂ := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₂
  have hv₁_mem : v₁ ∈ T.unfathomedLeaves := selectLinearMax_mem _ _ _ hU lam₁
  have hv₂_mem : v₂ ∈ T.unfathomedLeaves := selectLinearMax_mem _ _ _ hU lam₂
  have hscore_eq : ∀ u ∈ T.unfathomedLeaves, ∀ lam : ℝ,
      lam * n₁ T u + (1 - lam) * n₂ T u = score lam u := fun u hu lam ↦ by
    have huL := T.unfathomedLeaves_subset_leaves hu
    rw [hn₁.eq_of_mem_leaves huL, hn₂.eq_of_mem_leaves huL]
  have hnot_lt : ∀ (la lb : ℝ), la ∈ J c → lb ∈ J c → ∀ u₁ u₂ : TreePath Q,
      u₁ ∈ T.unfathomedLeaves → u₂ ∈ T.unfathomedLeaves → u₁ < u₂ →
      selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU la = u₁ →
      selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lb = u₂ → False := by
    intro la lb hla hlb u₁ u₂ hu₁ hu₂ hlt hu1 hu2
    have hp_mem : (u₁, u₂) ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hUS hu₁, hUS hu₂⟩, hlt⟩
    let ℓ := eP.symm ⟨(u₁, u₂), hp_mem⟩
    obtain ⟨j, hj⟩ := hJref c ℓ
    have he1 : (eP ℓ).1.1 = u₁ :=
      congr_arg Prod.fst (congr_arg Subtype.val (eP.apply_symm_apply _))
    have he2 : (eP ℓ).1.2 = u₂ :=
      congr_arg Prod.snd (congr_arg Subtype.val (eP.apply_symm_apply _))
    have h12_a : score la u₂ ≤ score la u₁ := by
      rw [← hscore_eq _ hu₁ la, ← hscore_eq _ hu₂ la, ← hu1]
      exact le_selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU la hu₂
    have h12_b : score lb u₂ ≤ score lb u₁ := by
      rcases hQinv ℓ j with hle | hgt'
      · simpa only [he1, he2] using hle lb (hj hlb)
      · exact False.elim
          ((not_le_of_gt (by simpa only [he1, he2] using hgt' la (hj hla))) h12_a)
    have h21_b : score lb u₁ ≤ score lb u₂ := by
      rw [← hscore_eq _ hu₁ lb, ← hscore_eq _ hu₂ lb, ← hu2]
      exact le_selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lb hu₁
    have heq_b : lb * n₁ T u₁ + (1 - lb) * n₂ T u₁ =
        lb * n₁ T u₂ + (1 - lb) * n₂ T u₂ := by
      rw [hscore_eq _ hu₁ lb, hscore_eq _ hu₂ lb]
      exact le_antisymm h21_b h12_b
    have hle_ba := selectLinearMax_le_of_eq (n₁ T) (n₂ T) T.unfathomedLeaves hU lb hu₁
      (hu2.symm ▸ heq_b)
    rw [hu2] at hle_ba
    exact hlt.not_ge hle_ba
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot_lt lam₁ lam₂ h1 h2 v₁ v₂ hv₁_mem hv₂_mem hlt rfl rfl
  · exact hnot_lt lam₂ lam₁ h2 h1 v₂ v₁ hv₂_mem hv₁_mem hgt rfl rfl

private theorem runMultiTreeSearch_const_on_box_interval
    {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (root : Q) (Δ k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (Rbox : Set (Fin d → ℝ)) (S : Finset (TreePath Q))
    (hS_nodes : ∀ mu ∈ Rbox,
      (runMultiTreeSearch (suppressMultiFathom engine)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) a₁ a₂ 0 mu root Δ).nodes = S)
    (hAct : ∀ u ∈ S, u.depth < Δ →
      ∀ i : Fin d, (hA : (engine.actions i u.toPartialTree u).Nonempty) →
        ∃ act : A, ∀ mu ∈ Rbox,
          selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
            (engine.actions i u.toPartialTree u) hA (mu i) = act) :
    ∃ (s : ℕ) (J : Fin s → Set ℝ),
      s ≤ k ^ (5 * Δ) ∧
      (∀ c, Convex ℝ (J c)) ∧
      (∀ c, (J c).Nonempty) ∧
      Pairwise (Disjoint on J) ∧
      (⋃ c, J c) = Set.Icc (0 : ℝ) 1 ∧
      ∀ c, ∀ lam₁ ∈ J c, ∀ lam₂ ∈ J c, ∀ mu₁ ∈ Rbox, ∀ mu₂ ∈ Rbox,
        runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ =
          runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ := by
  classical
  have hstep_inv : ∀ (Jsel : Set ℝ),
      (∀ lam₁ ∈ Jsel, ∀ lam₂ ∈ Jsel, ∀ (T : PartialTree Q) (hU : T.unfathomedLeaves.Nonempty),
        T.unfathomedLeaves ⊆ S → (k = 1 → T.unfathomedLeaves.card ≤ 1) →
          selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₁ =
            selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam₂) →
      ∀ lam₁ ∈ Jsel, ∀ lam₂ ∈ Jsel, ∀ mu₁ ∈ Rbox, ∀ mu₂ ∈ Rbox,
        runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ =
          runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ := by
    intro Jsel hsel lam₁ h1 lam₂ h2 mu₁ hm1 mu₂ hm2
    let iter₁ : ℕ → PartialTree Q := fun m ↦
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₁ mu₁ Δ)^[m] (PartialTree.singleton root)
    let iter₂ : ℕ → PartialTree Q := fun m ↦
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₂ mu₂ Δ)^[m] (PartialTree.singleton root)
    have hiter_eq : ∀ m : ℕ, iter₁ m = iter₂ m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [iter₁, iter₂] at ih ⊢
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        set Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₂ mu₂ Δ)^[m]
          (PartialTree.singleton root)
        rw [multiTreeSearchStep_def, multiTreeSearchStep_def]
        by_cases hU : Tm.unfathomedLeaves.Nonempty
        · rw [dite_eq_left_of_eq_true (h := eq_true hU),
            dite_eq_left_of_eq_true (h := eq_true hU)]
          have hTm_sub : Tm.unfathomedLeaves ⊆ S := fun v hv ↦ by
            have hv2 := iterate_nodes_subset_runMultiTreeSearch
              engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ m (Tm.unfathomedLeaves_subset_nodes hv)
            have hv3 := mem_nodes_suppressMultiFathom_of_mem_nodes
              engine heng n₁ n₂ (fun _ _ ↦ 0) (fun _ _ ↦ 0) a₁ a₂ ha₁ ha₂ lam₂ 0 mu₂ root Δ hv2
            rwa [hS_nodes mu₂ hm2] at hv3
          have hcard1 : k = 1 → Tm.unfathomedLeaves.card ≤ 1 := fun hk1' ↦
            card_unfathomedLeaves_iterate_multi_le_one engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ
              (fun T u a hu ↦ hk1' ▸ hk T u a hu) m
          have hu_eq := hsel lam₁ h1 lam₂ h2 Tm hU hTm_sub hcard1
          dsimp only; rw [hu_eq]
          set u := selectLinearMax (n₁ Tm) (n₂ Tm) Tm.unfathomedLeaves hU lam₂
          by_cases h1c : (u.depth = Δ || engine.fathom Tm u none) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true h1c),
              ite_eq_left_of_eq_true (h := eq_true h1c)]
          · rw [ite_eq_right_of_eq_false (h := eq_false h1c),
              ite_eq_right_of_eq_false (h := eq_false h1c)]
            have hdep_ne : u.depth ≠ Δ := fun hdeq ↦ h1c (by simp [hdeq])
            have hdep_le : u.depth ≤ Δ := depth_le_of_mem_runMultiTreeSearch
              engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ u
              (iterate_nodes_subset_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ m
                (Tm.unfathomedLeaves_subset_nodes (selectLinearMax_mem _ _ _ hU lam₂)))
            have hdep_lt : u.depth < Δ := lt_of_le_of_ne hdep_le hdep_ne
            have huS : u ∈ S := hTm_sub (selectLinearMax_mem _ _ _ hU lam₂)
            have huL : u ∈ Tm.leaves :=
              Tm.unfathomedLeaves_subset_leaves (selectLinearMax_mem _ _ _ hU lam₂)
            by_cases hA : ∀ i : Fin d, (engine.actions i Tm u).Nonempty
            · rw [dite_eq_left_of_eq_true (h := eq_true hA),
                dite_eq_left_of_eq_true (h := eq_true hA)]
              have hA_path : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty :=
                fun i ↦ by rw [← (heng.1 i).eq_of_mem_leaves huL]; exact hA i
              have hact_eq : (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
                  (engine.actions i Tm u) (hA i) (mu₁ i)) =
                  (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
                  (engine.actions i Tm u) (hA i) (mu₂ i)) := funext fun i ↦ by
                obtain ⟨act, hact⟩ := hAct u huS hdep_lt i (hA_path i)
                rw [selectLinearMax_action_eq_pathWise engine a₁ a₂ mu₁
                    heng ha₁ ha₂ huL hA hA_path,
                  selectLinearMax_action_eq_pathWise engine a₁ a₂ mu₂
                    heng ha₁ ha₂ huL hA hA_path,
                  hact mu₁ hm1, hact mu₂ hm2]
              rw [hact_eq]
            · rw [dite_eq_right_of_eq_false (h := eq_false hA),
                dite_eq_right_of_eq_false (h := eq_false hA)]
        · rw [dite_eq_right_of_eq_false (h := eq_false hU),
            dite_eq_right_of_eq_false (h := eq_false hU)]
    obtain ⟨m, hm⟩ := exists_unfathomedLeaves_eq_empty_multi
      engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ
    have hm2 : (iter₂ m).unfathomedLeaves = ∅ := by rw [← hiter_eq m]; exact hm
    rw [runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
        engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ m hm,
      runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
        engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ m hm2]
    exact hiter_eq m
  rcases Rbox.eq_empty_or_nonempty with rfl | ⟨mu₀, hmu₀⟩
  · refine ⟨1, fun _ ↦ Set.Icc (0 : ℝ) 1, Nat.one_le_pow (5 * Δ) k hk1,
      fun _ ↦ convex_Icc 0 1, fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
      Set.iUnion_const (Set.Icc (0 : ℝ) 1),
      fun _ _ _ _ _ _ h ↦ False.elim h⟩
  · rcases eq_or_lt_of_le hk1 with rfl | hk2
    · refine ⟨1, fun _ ↦ Set.Icc (0 : ℝ) 1, by simp, fun _ ↦ convex_Icc 0 1,
        fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩,
        fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
        Set.iUnion_const (Set.Icc (0 : ℝ) 1),
        fun _ ↦ hstep_inv (Set.Icc 0 1) fun lam₁ _ lam₂ _ T hU _ hcard ↦
          Finset.card_le_one.mp (hcard rfl) _ (selectLinearMax_mem _ _ _ hU lam₁) _
            (selectLinearMax_mem _ _ _ hU lam₂)⟩
    · obtain ⟨s, J, hs_le, hJc, hJn, hJd, hJeq, hJsel⟩ :=
        exists_convex_partition_selectLinearMax_of_finset n₁ n₂ hn₁ hn₂ S
      have hS_card : S.card ≤ ∑ j ∈ Finset.range (Δ + 1), k ^ j := by
        rw [← hS_nodes mu₀ hmu₀]
        exact card_nodes_runMultiTreeSearch_le (suppressMultiFathom engine)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) a₁ a₂ 0 mu₀ root Δ k (fun T u a hu ↦ hk T u a hu)
      refine ⟨s, J, hs_le.trans (one_add_choose_two_le_pow hk2 hS_card),
        hJc, hJn, hJd, hJeq, fun c ↦
          hstep_inv (J c) fun lam₁ h1 lam₂ h2 T hU hUS _ ↦ hJsel c lam₁ h1 lam₂ h2 T hU hUS⟩

/-- **Node-score interval partition**: for fixed action parameters `mu : Fin d → ℝ` and branching
bound `k ≥ 1`, `[0, 1]` is partitioned into `s ≤ k ^ (5 * Δ)` pairwise disjoint nonempty convex
intervals on each of which the tree built by `runMultiTreeSearch` is constant as `lam` varies. -/
theorem exists_multiNodeScore_interval_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (mu : Fin d → ℝ) (root : Q) (Δ k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) :
    ∃ (s : ℕ) (J : Fin s → Set ℝ),
      s ≤ k ^ (5 * Δ) ∧
      (∀ c, Convex ℝ (J c)) ∧
      (∀ c, (J c).Nonempty) ∧
      Pairwise (Disjoint on J) ∧
      (⋃ c, J c) = Set.Icc (0 : ℝ) 1 ∧
      ∀ c, ∀ lam₁ ∈ J c, ∀ lam₂ ∈ J c,
        runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu root Δ =
          runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu root Δ := by
  let S := (runMultiTreeSearch (suppressMultiFathom engine)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) a₁ a₂ 0 mu root Δ).nodes
  obtain ⟨s, J, hs_le, hJc, hJn, hJd, hJeq, hconst⟩ :=
    runMultiTreeSearch_const_on_box_interval engine heng n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      root Δ k hk1 hk {mu} S (fun mu' hmu' ↦ (Set.mem_singleton_iff.mp hmu') ▸ rfl)
      (fun u _ _ i hA ↦ ⟨_, fun mu' hmu' ↦ by rw [Set.mem_singleton_iff.mp hmu']⟩)
  exact ⟨s, J, hs_le, hJc, hJn, hJd, hJeq, fun c lam₁ h1 lam₂ h2 ↦
    hconst c lam₁ h1 lam₂ h2 mu rfl mu rfl⟩

end NodeScorePartition

/-! ### 3. Multi-Instance Depth Refinement and Full `[0, 1]^{d + 1}` Box Partitions -/

section FullPartitions

/-- **Multi-instance depth-by-depth box partition**: across `N ≥ 1` instances `roots : Fin N → Q`,
`[0, 1]^d` is partitioned at every depth `j ≤ Δ` into at most
`N ^ (d * j) * k ^ (d * j * (j - 1) / 2) * b ^ (d * j)` pairwise disjoint coordinate boxes on each
of which the depth-`≤ j` trees built by $\mathcal{A}'$ and all selected actions at depth `< j` are
simultaneously constant across all `N` instances. -/
theorem exists_depth_multiAction_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d N : ℕ} (hN : 1 ≤ N)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam : ℝ) (roots : Fin N → Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    ∀ j : ℕ, j ≤ Δ →
      ∃ (t : ℕ) (R : Fin t → Fin d → Set ℝ) (S : Fin t → Fin N → Finset (TreePath Q)),
        t ≤ N ^ (d * j) * k ^ (d * j * (j - 1) / 2) * b ^ (d * j) ∧
        (∀ idx r, Convex ℝ (R idx r)) ∧
        (∀ idx r, (R idx r).Nonempty) ∧
        (∀ idx r, R idx r ⊆ Set.Icc (0 : ℝ) 1) ∧
        Pairwise (fun i₁ i₂ ↦ Disjoint (Set.pi Set.univ (R i₁)) (Set.pi Set.univ (R i₂))) ∧
        (⋃ idx, Set.pi Set.univ (R idx)) =
          Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ∧
        (∀ idx x, ∀ mu ∈ Set.pi Set.univ (R idx),
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu (roots x) Δ) j = S idx x) ∧
        (∀ idx x u, u ∈ S idx x → u.depth < j →
          ∀ i : Fin d, (hA : (engine.actions i u.toPartialTree u).Nonempty) →
            ∃ act : A, ∀ mu ∈ Set.pi Set.univ (R idx),
              selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
                (engine.actions i u.toPartialTree u) hA (mu i) = act) := by
  classical
  intro j hj
  induction j with
  | zero =>
    refine ⟨1, fun _ _ ↦ Set.Icc (0 : ℝ) 1, fun _ x ↦ {TreePath.rootOnly (roots x)},
      by simp, fun _ _ ↦ convex_Icc 0 1, fun _ _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩,
      fun _ _ ↦ Subset.rfl, fun i₁ i₂ hne ↦ absurd (Fin.ext (by omega)) hne,
      Set.iUnion_const _, fun _ x mu _ ↦ ?_,
      fun _ _ u _ hdep ↦ False.elim (Nat.not_lt_zero _ hdep)⟩
    exact nodesLe_zero_runMultiTreeSearch
      (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu (roots x) Δ
  | succ j ih =>
    obtain ⟨t, R, S, ht_le, hR_conv, hR_ne, hR_sub, hR_disj, hR_eq, hS_eq, hAct⟩ :=
      ih (Nat.le_of_succ_le hj)
    have hsplit : ∀ idx : Fin t,
        ∃ (m : Fin d → ℕ) (P : ∀ r : Fin d, Fin (m r) → Set ℝ)
          (S_next : (∀ r : Fin d, Fin (m r)) → Fin N → Finset (TreePath Q)),
          (∀ r, m r ≤ N * k ^ j * b) ∧
          (∀ r c, Convex ℝ (P r c)) ∧
          (∀ r c, (P r c).Nonempty) ∧
          (∀ r, Pairwise (Disjoint on P r)) ∧
          (∀ r, R idx r = ⋃ c, P r c) ∧
          (∀ (c : ∀ r, Fin (m r)) x (mu : Fin d → ℝ),
            (∀ r, mu r ∈ P r (c r)) →
            nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
              n₁ n₂ a₁ a₂ lam mu (roots x) Δ) (j + 1) = S_next c x) ∧
          (∀ (c : ∀ r, Fin (m r)) x u, u ∈ S_next c x → u.depth < j + 1 →
            ∀ i : Fin d, (hA : (engine.actions i u.toPartialTree u).Nonempty) →
              ∃ act : A, ∀ mu : Fin d → ℝ, (∀ r, mu r ∈ P r (c r)) →
                selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
                  (engine.actions i u.toPartialTree u) hA (mu i) = act) := by
      intro idx
      let U : Fin N → Finset (TreePath Q) := fun x ↦ (S idx x).filter fun u ↦ u.depth = j
      let pairs : Finset (Fin N × TreePath Q) :=
        Finset.univ.biUnion fun x : Fin N ↦ (U x).image fun u ↦ (x, u)
      have hU_card : ∀ x : Fin N, (U x).card ≤ k ^ j := fun x ↦ by
        obtain ⟨mu₀, hmu₀⟩ : (Set.pi Set.univ (R idx)).Nonempty :=
          ⟨fun r ↦ (hR_ne idx r).some, fun r _ ↦ (hR_ne idx r).some_mem⟩
        have hS0 := (hS_eq idx x mu₀ hmu₀).symm
        let T₀ := runMultiTreeSearch (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam mu₀ (roots x) Δ
        have hU_eq : U x = T₀.nodes.filter fun u ↦ u.depth = j := by
          ext u
          rw [Finset.mem_filter, Finset.mem_filter, hS0, mem_nodesLe_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩⟩
        rw [hU_eq]
        convert card_level_runMultiTreeSearch_le (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam mu₀ (roots x) Δ k j (fun T u a hu ↦ hk T u a hu)
      have hpairs_card : pairs.card ≤ N * k ^ j := by
        calc pairs.card
            ≤ ∑ x : Fin N, ((U x).image fun u ↦ (x, u)).card := Finset.card_biUnion_le
          _ ≤ ∑ x : Fin N, (U x).card := Finset.sum_le_sum fun x _ ↦ Finset.card_image_le
          _ ≤ ∑ _x : Fin N, k ^ j := Finset.sum_le_sum fun x _ ↦ hU_card x
          _ = N * k ^ j := by simp
      have hcoord : ∀ r : Fin d, ∃ (mr : ℕ) (Pr : Fin mr → Set ℝ),
          mr ≤ N * k ^ j * b ∧ (∀ c, Convex ℝ (Pr c)) ∧ (∀ c, (Pr c).Nonempty) ∧
          Pairwise (Disjoint on Pr) ∧ R idx r = ⋃ c, Pr c ∧
          ∀ c (x : Fin N) (u : TreePath Q), u ∈ U x →
            (hA : (engine.actions r u.toPartialTree u).Nonempty) →
            ∃ act : A, ∀ μ ∈ Pr c,
              selectLinearMax (a₁ r u.toPartialTree u) (a₂ r u.toPartialTree u)
                (engine.actions r u.toPartialTree u) hA μ = act := by
        intro r
        let eP : Fin pairs.card ≃ pairs := (Fintype.equivFinOfCardEq (by simp)).symm
        have hper : ∀ ℓ : Fin pairs.card,
            ∃ (sℓ : ℕ) (Qℓ : Fin sℓ → Set ℝ),
              sℓ ≤ b ∧ (∀ jℓ, Convex ℝ (Qℓ jℓ)) ∧ (∀ jℓ, (Qℓ jℓ).Nonempty) ∧
              Pairwise (Disjoint on Qℓ) ∧ R idx r = ⋃ jℓ, Qℓ jℓ ∧
              (∀ jℓ, ((hA : (engine.actions r (eP ℓ).1.2.toPartialTree (eP ℓ).1.2).Nonempty) →
                ∃ act : A, ∀ μ ∈ Qℓ jℓ,
                  selectLinearMax (a₁ r (eP ℓ).1.2.toPartialTree (eP ℓ).1.2)
                    (a₂ r (eP ℓ).1.2.toPartialTree (eP ℓ).1.2)
                    (engine.actions r (eP ℓ).1.2.toPartialTree (eP ℓ).1.2) hA μ = act)) := by
          intro ℓ; let u := (eP ℓ).1.2
          by_cases hA : (engine.actions r u.toPartialTree u).Nonempty
          · obtain ⟨sℓ, Qℓ, hs_le, hQ_conv, hQ_ne, hQ_disj, hQ_eq, hQ_const⟩ :=
              exists_convex_partition_selectLinearMax
                (a₁ r u.toPartialTree u) (a₂ r u.toPartialTree u)
                (engine.actions r u.toPartialTree u) hA (hR_conv idx r)
            refine ⟨sℓ, Qℓ, hs_le.trans (hb r u.toPartialTree u (by simp)), hQ_conv, hQ_ne,
              hQ_disj, hQ_eq, fun jℓ _ ↦ ?_⟩
            obtain ⟨act, _, hact_spec⟩ := hQ_const jℓ; exact ⟨act, hact_spec⟩
          · refine ⟨1, fun _ ↦ R idx r, hb1, fun _ ↦ hR_conv idx r, fun _ ↦ hR_ne idx r,
              fun i₁ i₂ hne ↦ absurd (Fin.ext (by omega)) hne,
              (Set.iUnion_const (ι := Fin 1) (R idx r)).symm, fun _ hA' ↦ absurd hA' hA⟩
        choose sℓ Qℓ hs_le hQ_conv hQ_ne hQ_disj hQ_eq hQ_const using hper
        obtain ⟨mr, Pr, hm_le, hP_conv, hP_ne, hP_disj, hP_eq, hP_ref⟩ :=
          exists_convex_partition_of_family (hR_conv idx r) hb1 sℓ hs_le Qℓ hQ_conv hQ_ne
            hQ_disj (fun ℓ ↦ (hQ_eq ℓ).subset)
        have hmr_bound : mr ≤ N * k ^ j * b := by
          have hnk : 1 ≤ N * k ^ j := Nat.mul_pos hN (Nat.one_le_pow j k hk1)
          calc mr ≤ 1 + pairs.card * (b - 1) := hm_le
            _ ≤ 1 + (N * k ^ j) * (b - 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hpairs_card) 1
            _ ≤ N * k ^ j + N * k ^ j * (b - 1) := Nat.add_le_add_right hnk _
            _ = N * k ^ j * b := by rw [← mul_one_add, Nat.add_sub_cancel' hb1]
        refine ⟨mr, Pr, hmr_bound, hP_conv, hP_ne, hP_disj, hP_eq, fun c x u hu hA ↦ ?_⟩
        have hxu_mem : (x, u) ∈ pairs := Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        let ℓ := eP.symm ⟨(x, u), hxu_mem⟩
        obtain ⟨jℓ, hjℓ⟩ := hP_ref c ℓ
        obtain ⟨act, hact⟩ := hQ_const ℓ jℓ (by simpa [ℓ] using hA)
        exact ⟨act, fun μ hμ ↦ by simpa [ℓ] using hact μ (hjℓ hμ)⟩
      choose m P hm_le hP_conv hP_ne hP_disj hP_eq hP_act using hcoord
      let rep : (∀ r : Fin d, Fin (m r)) → Fin d → ℝ := fun c r ↦ (hP_ne r (c r)).some
      let S_next : (∀ r : Fin d, Fin (m r)) → Fin N → Finset (TreePath Q) := fun c x ↦
        nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam (rep c) (roots x) Δ) (j + 1)
      have hconst_c : ∀ (c : ∀ r : Fin d, Fin (m r)) (x : Fin N) (mu₁ mu₂ : Fin d → ℝ),
          (∀ r, mu₁ r ∈ P r (c r)) → (∀ r, mu₂ r ∈ P r (c r)) →
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu₁ (roots x) Δ) (j + 1) =
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu₂ (roots x) Δ) (j + 1) := by
        intro c x mu₁ mu₂ hmu₁ hmu₂
        have hj1 := hS_eq idx x mu₁ fun r _ ↦ by
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu₁ r⟩
        have hj2 := hS_eq idx x mu₂ fun r _ ↦ by
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu₂ r⟩
        set T₁ := runMultiTreeSearch (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam mu₁ (roots x) Δ
        set T₂ := runMultiTreeSearch (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam mu₂ (roots x) Δ
        have hch_eq : ∀ u ∈ U x, T₁.childrenOf u = T₂.childrenOf u := by
          intro u huU
          have hu_dep : u.depth = j := (Finset.mem_filter.mp huU).2
          have hu_1 : u ∈ T₁.nodes := by
            have hmem := (Finset.mem_filter.mp huU).1
            rw [← hj1, mem_nodesLe_iff] at hmem; exact hmem.1
          have hu_2 : u ∈ T₂.nodes := by
            have hmem := (Finset.mem_filter.mp huU).1
            rw [← hj2, mem_nodesLe_iff] at hmem; exact hmem.1
          rw [childrenOf_runMultiTreeSearch_suppress_eq engine n₁ n₂ a₁ a₂ lam mu₁ heng ha₁ ha₂
              (roots x) Δ hu_1 (by omega),
            childrenOf_runMultiTreeSearch_suppress_eq engine n₁ n₂ a₁ a₂ lam mu₂ heng ha₁ ha₂
              (roots x) Δ hu_2 (by omega)]
          by_cases hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty
          · rw [dite_eq_left_of_eq_true (h := eq_true hA),
              dite_eq_left_of_eq_true (h := eq_true hA)]
            have hact_eq : (fun i : Fin d ↦ selectLinearMax (a₁ i u.toPartialTree u)
                (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu₁ i)) =
                (fun i : Fin d ↦ selectLinearMax (a₁ i u.toPartialTree u)
                  (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u)
                  (hA i) (mu₂ i)) := by
              funext i; obtain ⟨act, hact⟩ := hP_act i (c i) x u huU (hA i)
              exact (hact (mu₁ i) (hmu₁ i)).trans (hact (mu₂ i) (hmu₂ i)).symm
            rw [hact_eq]
          · rw [dite_eq_right_of_eq_false (h := eq_false hA),
              dite_eq_right_of_eq_false (h := eq_false hA)]
        have hstep_sub : ∀ (Ta Tb : PartialTree Q),
            nodesLe Ta j = S idx x → nodesLe Tb j = S idx x →
            (∀ u ∈ U x, Ta.childrenOf u = Tb.childrenOf u) →
            nodesLe Ta (j + 1) ⊆ nodesLe Tb (j + 1) := by
          intro Ta Tb hTa hTb hch w hw
          simp only [mem_nodesLe_iff] at hw ⊢
          rcases Nat.lt_or_eq_of_le hw.2 with hlt | heq
          · have hwj : w ∈ nodesLe Ta j := mem_nodesLe_iff.mpr ⟨hw.1, Nat.lt_succ_iff.mp hlt⟩
            rw [hTa, ← hTb, mem_nodesLe_iff] at hwj; exact ⟨hwj.1, hw.2⟩
          · obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos (by omega : 0 < w.depth)
            have hu_mem : u ∈ Ta.nodes := Ta.prefix_closed hw.1 (TreePath.isPrefix_snoc_self u q)
            have hu_U : u ∈ U x := Finset.mem_filter.mpr ⟨by
              rw [← hTa, mem_nodesLe_iff]; exact ⟨hu_mem, by omega⟩, Nat.succ.inj (hud.trans heq)⟩
            have hw_ch : u.snoc q ∈ Ta.childrenOf u :=
              PartialTree.snoc_mem_childrenOf_iff.mpr hw.1
            rw [hch u hu_U, PartialTree.snoc_mem_childrenOf_iff] at hw_ch
            exact ⟨hw_ch, heq.le⟩
        exact Finset.Subset.antisymm (hstep_sub T₁ T₂ hj1 hj2 hch_eq)
          (hstep_sub T₂ T₁ hj2 hj1 fun u huU ↦ (hch_eq u huU).symm)
      refine ⟨m, P, S_next, hm_le, hP_conv, hP_ne, hP_disj, hP_eq,
        fun c x mu hmu ↦ hconst_c c x mu (rep c) hmu (fun r ↦ (hP_ne r (c r)).some_mem),
        fun c x u huS hud i hA ↦ ?_⟩
      have hrep_R : rep c ∈ Set.pi Set.univ (R idx) := fun r _ ↦ by
        rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, (hP_ne r (c r)).some_mem⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hud) with hlt | heq
      · have hu_Sidx : u ∈ S idx x := by
          rw [← hS_eq idx x (rep c) hrep_R, mem_nodesLe_iff]
          simp only [S_next, mem_nodesLe_iff] at huS; exact ⟨huS.1, Nat.le_of_lt hlt⟩
        obtain ⟨act, hact⟩ := hAct idx x u hu_Sidx hlt i hA
        exact ⟨act, fun mu hmu ↦ hact mu fun r _ ↦ by
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu r⟩⟩
      · have hu_U : u ∈ U x := Finset.mem_filter.mpr ⟨by
          rw [← hS_eq idx x (rep c) hrep_R, mem_nodesLe_iff]
          simp only [S_next, mem_nodesLe_iff] at huS; exact ⟨huS.1, heq.le⟩, heq⟩
        obtain ⟨act, hact⟩ := hP_act i (c i) x u hu_U hA
        exact ⟨act, fun mu hmu ↦ hact (mu i) (hmu i)⟩
    choose m P S_next hm_le hP_conv hP_ne hP_disj hP_eq hP_nodes hP_act using hsplit
    let Cell := Σ idx : Fin t, ∀ r : Fin d, Fin (m idx r)
    have hcell_card : Fintype.card Cell ≤
        N ^ (d * (j + 1)) * k ^ (d * (j + 1) * ((j + 1) - 1) / 2) * b ^ (d * (j + 1)) := by
      rw [Fintype.card_sigma]
      have hsub_le : ∀ idx : Fin t, Fintype.card (∀ r : Fin d, Fin (m idx r)) ≤
          (N * k ^ j * b) ^ d := fun idx ↦ by
        rw [Fintype.card_pi]; simp only [Fintype.card_fin]
        exact (Finset.prod_le_prod fun r _ ↦ hm_le idx r).trans (by simp)
      have hexp : d * j * (j - 1) / 2 + d * j = d * (j + 1) * j / 2 := by
        rcases eq_or_ne j 0 with rfl | hj_ne
        · simp
        · have h1 : d * (j + 1) * j = d * j * (j - 1) + 2 * (d * j) := by
            cases j with
            | zero => exact False.elim (hj_ne rfl)
            | succ j' => simp only [Nat.add_sub_cancel]; ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      calc ∑ idx : Fin t, Fintype.card (∀ r : Fin d, Fin (m idx r))
          ≤ ∑ _idx : Fin t, (N * k ^ j * b) ^ d := Finset.sum_le_sum fun idx _ ↦ hsub_le idx
        _ = t * (N * k ^ j * b) ^ d := by simp
        _ ≤ (N ^ (d * j) * k ^ (d * j * (j - 1) / 2) * b ^ (d * j)) * (N * k ^ j * b) ^ d :=
            Nat.mul_le_mul_right _ ht_le
        _ = (N ^ (d * j) * N ^ d) * (k ^ (d * j * (j - 1) / 2) * k ^ (d * j)) *
              (b ^ (d * j) * b ^ d) := by
            rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm j d]; ring
        _ = N ^ (d * (j + 1)) * k ^ (d * (j + 1) * j / 2) * b ^ (d * (j + 1)) := by
            rw [← pow_add, ← pow_add, ← pow_add, hexp, Nat.mul_add, Nat.mul_one]
    let eC : Fin (Fintype.card Cell) ≃ Cell := (Fintype.equivFin Cell).symm
    have hP_sub_R : ∀ q r, P (eC q).1 r ((eC q).2 r) ⊆ R (eC q).1 r := fun q r z hz ↦ by
      rw [hP_eq (eC q).1 r]; exact Set.mem_iUnion.mpr ⟨(eC q).2 r, hz⟩
    refine ⟨Fintype.card Cell, fun q r ↦ P (eC q).1 r ((eC q).2 r),
      fun q ↦ S_next (eC q).1 (eC q).2, hcell_card,
      fun q r ↦ hP_conv (eC q).1 r ((eC q).2 r), fun q r ↦ hP_ne (eC q).1 r ((eC q).2 r),
      fun q r ↦ (hP_sub_R q r).trans (hR_sub (eC q).1 r),
      fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun mu hmu₁ hmu₂ ↦ ?_,
      Subset.antisymm (Set.iUnion_subset fun q mu hmu r _ ↦
        (hP_sub_R q r).trans (hR_sub (eC q).1 r) (hmu r (Set.mem_univ _))) (fun mu hmu ↦ ?_),
      fun q x mu hmu ↦ hP_nodes (eC q).1 (eC q).2 x mu fun r ↦ hmu r (Set.mem_univ _),
      fun q x u hu hud i hA ↦ ?_⟩
    · have he_ne : eC q₁ ≠ eC q₂ := fun h ↦ hne (eC.injective h)
      have hm₁ : ∀ r, mu r ∈ P (eC q₁).1 r ((eC q₁).2 r) := fun r ↦ hmu₁ r trivial
      have hm₂ : ∀ r, mu r ∈ P (eC q₂).1 r ((eC q₂).2 r) := fun r ↦ hmu₂ r trivial
      rcases h1 : eC q₁ with ⟨i₁, c₁⟩
      rcases h2 : eC q₂ with ⟨i₂, c₂⟩
      rw [h1] at hm₁; rw [h2] at hm₂
      rcases ne_or_eq i₁ i₂ with hi_ne | rfl
      · have hp₁ : mu ∈ Set.pi Set.univ (R i₁) := fun r _ ↦
          (hP_eq i₁ r).symm ▸ Set.mem_iUnion.mpr ⟨c₁ r, hm₁ r⟩
        have hp₂ : mu ∈ Set.pi Set.univ (R i₂) := fun r _ ↦
          (hP_eq i₂ r).symm ▸ Set.mem_iUnion.mpr ⟨c₂ r, hm₂ r⟩
        exact Set.disjoint_left.mp (hR_disj hi_ne) hp₁ hp₂
      · have hc_ne : c₁ ≠ c₂ := fun hc ↦ he_ne (by rw [h1, h2, hc])
        obtain ⟨r, hr_ne⟩ := Function.ne_iff.mp hc_ne
        exact Set.disjoint_left.mp (hP_disj i₁ r hr_ne) (hm₁ r) (hm₂ r)
    · obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hR_eq.symm ▸ hmu)
      have hc_ex : ∀ r : Fin d, ∃ c : Fin (m idx r), mu r ∈ P idx r c := fun r ↦ by
        have hr := hidx r (Set.mem_univ _); rw [hP_eq idx r] at hr; exact Set.mem_iUnion.mp hr
      choose c hc using hc_ex
      let q := eC.symm ⟨idx, c⟩
      refine Set.mem_iUnion.mpr ⟨q, fun r _ ↦ ?_⟩
      dsimp only; rw [eC.apply_symm_apply]; exact hc r
    · obtain ⟨act, hact⟩ := hP_act (eC q).1 (eC q).2 x u hu hud i hA
      exact ⟨act, fun mu hmu ↦ hact mu fun r ↦ hmu r (Set.mem_univ _)⟩

/-- **Multi-instance simultaneous box partition**: for `1 ≤ d`, `1 ≤ N`, `1 ≤ k`, `1 ≤ b`, and
`N` problem instances `roots : Fin N → Q`, `[0, 1]^{d + 1}` is partitioned into at most
`N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)` pairwise disjoint coordinate boxes on each
of which `runMultiTreeSearch` is simultaneously constant across all `N` instances. -/
theorem exists_multiInstance_multiAction_partition
    {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (roots : Fin N → Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    ∃ (T : ℕ) (R : Fin T → Fin (d + 1) → Set ℝ),
      T ≤ N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) ∧
      (∀ t r, Convex ℝ (R t r)) ∧
      (∀ t r, (R t r).Nonempty) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (Set.pi Set.univ (R t₁)) (Set.pi Set.univ (R t₂))) ∧
      (⋃ t, Set.pi Set.univ (R t)) =
        Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1) ∧
      ∀ t, ∀ θ₁ ∈ Set.pi Set.univ (R t), ∀ θ₂ ∈ Set.pi Set.univ (R t),
        ∀ x : Fin N,
          runMultiTreeSearch engine n₁ n₂ a₁ a₂ (θ₁ (Fin.last d)) (fun i ↦ θ₁ i.castSucc)
            (roots x) Δ =
          runMultiTreeSearch engine n₁ n₂ a₁ a₂ (θ₂ (Fin.last d)) (fun i ↦ θ₂ i.castSucc)
            (roots x) Δ := by
  classical
  let n₀ : PartialTree Q → TreePath Q → ℝ := fun _ _ ↦ 0
  obtain ⟨T₁, R₁, S, hT₁_le, hR₁_conv, hR₁_ne, hR₁_sub, hR₁_disj, hR₁_eq, hS_eq, hAct⟩ :=
    exists_depth_multiAction_partition hN engine heng n₀ n₀ a₁ a₂ ha₁ ha₂ 0 roots Δ k b
      hk1 hb1 hk hb Δ le_rfl
  have hk5_pos : 1 ≤ k ^ (5 * Δ) := Nat.one_le_pow (5 * Δ) k hk1
  have hper_box : ∀ idx : Fin T₁,
      ∃ (s : ℕ) (J : Fin s → Set ℝ),
        s ≤ N * k ^ (5 * Δ) ∧ (∀ c, Convex ℝ (J c)) ∧ (∀ c, (J c).Nonempty) ∧
        Pairwise (Disjoint on J) ∧ (⋃ c, J c) = Set.Icc (0 : ℝ) 1 ∧
        ∀ c, ∀ lam₁ ∈ J c, ∀ lam₂ ∈ J c,
          ∀ mu₁ ∈ Set.pi Set.univ (R₁ idx), ∀ mu₂ ∈ Set.pi Set.univ (R₁ idx),
            ∀ x : Fin N,
              runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ (roots x) Δ =
                runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ (roots x) Δ := by
    intro idx
    have hinst : ∀ x : Fin N,
        ∃ (sx : ℕ) (Jx : Fin sx → Set ℝ),
          sx ≤ k ^ (5 * Δ) ∧ (∀ j, Convex ℝ (Jx j)) ∧ (∀ j, (Jx j).Nonempty) ∧
          Pairwise (Disjoint on Jx) ∧ (⋃ j, Jx j) = Set.Icc (0 : ℝ) 1 ∧
          ∀ j, ∀ lam₁ ∈ Jx j, ∀ lam₂ ∈ Jx j,
            ∀ mu₁ ∈ Set.pi Set.univ (R₁ idx), ∀ mu₂ ∈ Set.pi Set.univ (R₁ idx),
              runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ (roots x) Δ =
                runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ (roots x) Δ := fun x ↦ by
      refine runMultiTreeSearch_const_on_box_interval engine heng n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
        (roots x) Δ k hk1 hk (Set.pi Set.univ (R₁ idx)) (S idx x)
        (fun mu hmu ↦ ?_) (fun u hu hud i hA ↦ hAct idx x u hu hud i hA)
      have h1 := hS_eq idx x mu hmu
      ext u; rw [← h1, mem_nodesLe_iff]
      exact ⟨fun hu ↦ ⟨hu, depth_le_of_mem_runMultiTreeSearch _ _ _ _ _ _ _ _ _ _ hu⟩,
        fun hu ↦ hu.1⟩
    choose sx Jx hsx_le hJx_conv hJx_ne hJx_disj hJx_eq hJx_const using hinst
    obtain ⟨s, J, hs_le, hJc, hJn, hJd, hJeq, hJref⟩ :=
      exists_convex_partition_of_family (convex_Icc (0 : ℝ) 1) hk5_pos sx hsx_le
        Jx hJx_conv hJx_ne hJx_disj fun x ↦ (hJx_eq x).symm.subset
    have hs_bound : s ≤ N * k ^ (5 * Δ) := by
      calc s ≤ 1 + N * (k ^ (5 * Δ) - 1) := hs_le
        _ ≤ N + N * (k ^ (5 * Δ) - 1) := Nat.add_le_add_right hN _
        _ = N * k ^ (5 * Δ) := by rw [← mul_one_add, Nat.add_sub_cancel' hk5_pos]
    refine ⟨s, J, hs_bound, hJc, hJn, hJd, hJeq.symm,
      fun c lam₁ h1 lam₂ h2 mu₁ hm1 mu₂ hm2 x ↦ ?_⟩
    obtain ⟨j, hj⟩ := hJref c x
    exact hJx_const x j lam₁ (hj h1) lam₂ (hj h2) mu₁ hm1 mu₂ hm2
  choose s J hs_le hJ_conv hJ_ne hJ_disj hJ_eq hJ_const using hper_box
  let Cell := Σ idx : Fin T₁, Fin (s idx)
  have hcell_card : Fintype.card Cell ≤
      N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) := by
    rw [Fintype.card_sigma]
    have hexp : d * Δ * (Δ - 1) / 2 + 5 * Δ ≤ d * Δ * (9 + Δ) := by
      have hdiv : d * Δ * (Δ - 1) / 2 ≤ d * Δ * Δ :=
        (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have h5 : 5 * Δ ≤ d * Δ * 9 := by nlinarith
      calc d * Δ * (Δ - 1) / 2 + 5 * Δ ≤ d * Δ * Δ + d * Δ * 9 := Nat.add_le_add hdiv h5
        _ = d * Δ * (9 + Δ) := by ring
    calc ∑ idx : Fin T₁, Fintype.card (Fin (s idx))
        = ∑ idx : Fin T₁, s idx := by simp
      _ ≤ ∑ _idx : Fin T₁, (N * k ^ (5 * Δ)) := Finset.sum_le_sum fun idx _ ↦ hs_le idx
      _ = T₁ * (N * k ^ (5 * Δ)) := by simp
      _ ≤ (N ^ (d * Δ) * k ^ (d * Δ * (Δ - 1) / 2) * b ^ (d * Δ)) * (N * k ^ (5 * Δ)) :=
          Nat.mul_le_mul_right _ hT₁_le
      _ = (N ^ (d * Δ) * N) * (k ^ (d * Δ * (Δ - 1) / 2) * k ^ (5 * Δ)) * b ^ (d * Δ) := by ring
      _ = N ^ (d * Δ + 1) * k ^ (d * Δ * (Δ - 1) / 2 + 5 * Δ) * b ^ (d * Δ) := by
          rw [pow_succ, ← pow_add]
      _ ≤ N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk1 hexp))
  let eC : Fin (Fintype.card Cell) ≃ Cell := (Fintype.equivFin Cell).symm
  let R : Fin (Fintype.card Cell) → Fin (d + 1) → Set ℝ := fun t r ↦
    Fin.lastCases (J (eC t).1 (eC t).2) (fun i ↦ R₁ (eC t).1 i) r
  have hR_sub_Icc : ∀ t r, R t r ⊆ Set.Icc (0 : ℝ) 1 := fun t r ↦ by
    dsimp only [R]; induction r using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact (Set.subset_iUnion (J (eC t).1) (eC t).2).trans_eq (hJ_eq (eC t).1)
    | cast i => simp only [Fin.lastCases_castSucc]; exact hR₁_sub (eC t).1 i
  refine ⟨Fintype.card Cell, R, hcell_card, fun t r ↦ ?_, fun t r ↦ ?_,
    fun t₁ t₂ hne ↦ Set.disjoint_left.mpr fun θ hθ₁ hθ₂ ↦ ?_,
    Subset.antisymm (Set.iUnion_subset fun t θ hθ r _ ↦ hR_sub_Icc t r (hθ r trivial))
      (fun θ hθ ↦ ?_),
    fun t θ₁ h₁ θ₂ h₂ x ↦ ?_⟩
  · dsimp only [R]; induction r using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact hJ_conv (eC t).1 (eC t).2
    | cast i => simp only [Fin.lastCases_castSucc]; exact hR₁_conv (eC t).1 i
  · dsimp only [R]; induction r using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact hJ_ne (eC t).1 (eC t).2
    | cast i => simp only [Fin.lastCases_castSucc]; exact hR₁_ne (eC t).1 i
  · have he_ne : eC t₁ ≠ eC t₂ := fun h ↦ hne (eC.injective h)
    have hm₁ : (fun i : Fin d ↦ θ i.castSucc) ∈ Set.pi Set.univ (R₁ (eC t₁).1) :=
      fun i _ ↦ by simpa [R] using hθ₁ i.castSucc trivial
    have hm₂ : (fun i : Fin d ↦ θ i.castSucc) ∈ Set.pi Set.univ (R₁ (eC t₂).1) :=
      fun i _ ↦ by simpa [R] using hθ₂ i.castSucc trivial
    have hl₁ : θ (Fin.last d) ∈ J (eC t₁).1 (eC t₁).2 := by
      simpa [R] using hθ₁ (Fin.last d) trivial
    have hl₂ : θ (Fin.last d) ∈ J (eC t₂).1 (eC t₂).2 := by
      simpa [R] using hθ₂ (Fin.last d) trivial
    rcases h1 : eC t₁ with ⟨i₁, c₁⟩
    rcases h2 : eC t₂ with ⟨i₂, c₂⟩
    rw [h1] at hm₁ hl₁; rw [h2] at hm₂ hl₂
    rcases ne_or_eq i₁ i₂ with hi_ne | rfl
    · exact Set.disjoint_left.mp (hR₁_disj hi_ne) hm₁ hm₂
    · have hc_ne : c₁ ≠ c₂ := fun hc ↦ he_ne (by rw [h1, h2, hc])
      exact Set.disjoint_left.mp (hJ_disj i₁ hc_ne) hl₁ hl₂
  · have hθ_mu : (fun i : Fin d ↦ θ i.castSucc) ∈
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      fun i _ ↦ hθ i.castSucc (Set.mem_univ _)
    have hθ_lam : θ (Fin.last d) ∈ Set.Icc (0 : ℝ) 1 := hθ (Fin.last d) (Set.mem_univ _)
    obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hR₁_eq.symm ▸ hθ_mu)
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp ((hJ_eq idx).symm ▸ hθ_lam)
    let t := eC.symm ⟨idx, c⟩
    refine Set.mem_iUnion.mpr ⟨t, fun r _ ↦ ?_⟩
    dsimp only [R]; rw [eC.apply_symm_apply]
    induction r using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact hc
    | cast i => simp only [Fin.lastCases_castSucc]; exact hidx i (Set.mem_univ _)
  · have hl₁ : θ₁ (Fin.last d) ∈ J (eC t).1 (eC t).2 := by
      simpa [R] using h₁ (Fin.last d) (Set.mem_univ _)
    have hl₂ : θ₂ (Fin.last d) ∈ J (eC t).1 (eC t).2 := by
      simpa [R] using h₂ (Fin.last d) (Set.mem_univ _)
    have hm₁ : (fun i : Fin d ↦ θ₁ i.castSucc) ∈ Set.pi Set.univ (R₁ (eC t).1) :=
      fun i _ ↦ by simpa [R] using h₁ i.castSucc (Set.mem_univ _)
    have hm₂ : (fun i : Fin d ↦ θ₂ i.castSucc) ∈ Set.pi Set.univ (R₁ (eC t).1) :=
      fun i _ ↦ by simpa [R] using h₂ i.castSucc (Set.mem_univ _)
    exact hJ_const (eC t).1 (eC t).2 _ hl₁ _ hl₂ _ hm₁ _ hm₂ x

/-- **Multi-action parameter-space box partition (Appendix B)**: for `1 ≤ d`, `1 ≤ k`, `1 ≤ b`,
`[0, 1]^{d + 1}` is partitioned into `T ≤ k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)` pairwise disjoint
coordinate boxes on each of which the tree built by `runMultiTreeSearch` is constant. -/
theorem exists_multiAction_box_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (hd : 1 ≤ d)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (root : Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    ∃ (T : ℕ) (R : Fin T → Fin (d + 1) → Set ℝ),
      T ≤ k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) ∧
      (∀ t r, Convex ℝ (R t r)) ∧
      (∀ t r, (R t r).Nonempty) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (Set.pi Set.univ (R t₁)) (Set.pi Set.univ (R t₂))) ∧
      (⋃ t, Set.pi Set.univ (R t)) =
        Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1) ∧
      ∀ t, ∀ θ₁ ∈ Set.pi Set.univ (R t), ∀ θ₂ ∈ Set.pi Set.univ (R t),
        runMultiTreeSearch engine n₁ n₂ a₁ a₂ (θ₁ (Fin.last d)) (fun i ↦ θ₁ i.castSucc)
          root Δ =
        runMultiTreeSearch engine n₁ n₂ a₁ a₂ (θ₂ (Fin.last d)) (fun i ↦ θ₂ i.castSucc)
          root Δ := by
  obtain ⟨T, R, hT, hRc, hRn, hRdisj, hReq, hconst⟩ :=
    exists_multiInstance_multiAction_partition hd le_rfl engine heng n₁ n₂ hn₁ hn₂
      a₁ a₂ ha₁ ha₂ (fun _ : Fin 1 ↦ root) Δ k b hk1 hb1 hk hb
  exact ⟨T, R, by simpa using hT, hRc, hRn, hRdisj, hReq,
    fun t θ₁ h₁ θ₂ h₂ ↦ hconst t θ₁ h₁ θ₂ h₂ 0⟩

/-- **Lemma 3.3**: for any path-wise single-action engine and path-wise
action and node scoring rules with branching bound `k ≥ 1` and action-set bound `b ≥ 1`,
`[0, 1]^2` is partitioned into `T ≤ k ^ (Δ * (9 + Δ)) * b ^ Δ` pairwise disjoint rectangles
`I t ×ˢ J t` on each of which the tree built by `runTreeSearch` is constant. -/
theorem exists_singleAction_rect_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (root : Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    ∃ (T : ℕ) (I J : Fin T → Set ℝ),
      T ≤ k ^ (Δ * (9 + Δ)) * b ^ Δ ∧
      (∀ t, Convex ℝ (I t)) ∧
      (∀ t, Convex ℝ (J t)) ∧
      (∀ t, (I t).Nonempty) ∧
      (∀ t, (J t).Nonempty) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (I t₁ ×ˢ J t₁) (I t₂ ×ˢ J t₂)) ∧
      (⋃ t, I t ×ˢ J t) = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      ∀ t, ∀ mu₁ ∈ I t, ∀ mu₂ ∈ I t, ∀ lam₁ ∈ J t, ∀ lam₂ ∈ J t,
        runTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ =
          runTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ := by
  obtain ⟨T, R, hT, hRc, hRn, hRdisj, hReq, hconst⟩ :=
    exists_multiAction_box_partition (d := 1) le_rfl (toMultiAction engine)
      (isPathWiseMultiEngine_toMultiAction_iff.mpr heng) n₁ n₂ hn₁ hn₂
      (fun _ ↦ a₁) (fun _ ↦ a₂) (fun _ ↦ ha₁) (fun _ ↦ ha₂) root Δ k b hk1 hb1
      (fun T u a hu ↦ hk T u (a 0) hu) (fun _ T u hu ↦ hb T u hu)
  refine ⟨T, fun t ↦ R t 0, fun t ↦ R t (Fin.last 1), by simpa using hT,
    fun t ↦ hRc t 0, fun t ↦ hRc t (Fin.last 1), fun t ↦ hRn t 0, fun t ↦ hRn t (Fin.last 1),
    fun t₁ t₂ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_,
    Subset.antisymm (Set.iUnion_subset fun t p hp ↦ ?_) (fun p hp ↦ ?_),
    fun t mu₁ hm1 mu₂ hm2 lam₁ hl1 lam₂ hl2 ↦ ?_⟩
  · let θ : Fin 2 → ℝ := fun r ↦ if r = 0 then p.1 else p.2
    have hθ₁ : θ ∈ Set.pi Set.univ (R t₁) := fun r _ ↦ by
      fin_cases r <;> [exact hp₁.1; exact hp₁.2]
    have hθ₂ : θ ∈ Set.pi Set.univ (R t₂) := fun r _ ↦ by
      fin_cases r <;> [exact hp₂.1; exact hp₂.2]
    exact Set.disjoint_left.mp (hRdisj hne) hθ₁ hθ₂
  · let θ : Fin 2 → ℝ := fun r ↦ if r = 0 then p.1 else p.2
    have hθ : θ ∈ Set.pi Set.univ (R t) := fun r _ ↦ by
      fin_cases r <;> [exact hp.1; exact hp.2]
    have hθ_Icc : θ ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
      hReq ▸ Set.mem_iUnion.mpr ⟨t, hθ⟩
    exact ⟨hθ_Icc 0 trivial, hθ_Icc (Fin.last 1) trivial⟩
  · let θ : Fin 2 → ℝ := fun r ↦ if r = 0 then p.1 else p.2
    have hθ : θ ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := fun r _ ↦ by
      fin_cases r <;> [exact hp.1; exact hp.2]
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hReq.symm ▸ hθ)
    exact Set.mem_iUnion.mpr ⟨t, ⟨ht 0 (Set.mem_univ _), ht (Fin.last 1) (Set.mem_univ _)⟩⟩
  · let θ₁ : Fin 2 → ℝ := fun r ↦ if r = 0 then mu₁ else lam₁
    let θ₂ : Fin 2 → ℝ := fun r ↦ if r = 0 then mu₂ else lam₂
    have hθ₁ : θ₁ ∈ Set.pi Set.univ (R t) := fun r _ ↦ by
      fin_cases r <;> [exact hm1; exact hl1]
    have hθ₂ : θ₂ ∈ Set.pi Set.univ (R t) := fun r _ ↦ by
      fin_cases r <;> [exact hm2; exact hl2]
    have heq := hconst t θ₁ hθ₁ θ₂ hθ₂
    have hmu1 : (fun i : Fin 1 ↦ θ₁ i.castSucc) = (fun _ ↦ mu₁) :=
      funext fun i ↦ by fin_cases i; rfl
    have hmu2 : (fun i : Fin 1 ↦ θ₂ i.castSucc) = (fun _ ↦ mu₂) :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hmu1, hmu2] at heq
    rw [runTreeSearch_eq_runMultiTreeSearch, runTreeSearch_eq_runMultiTreeSearch]
    exact heq

end FullPartitions

/-! ### 4. Non-Degenerate Intended-Domain Partition Witness -/

section Witness

/-- Concrete non-degenerate witness on `[0, 1]^2` extending `exists_nontrivial_treeSearch_witness`
at depth `Δ = 2`, branching `k = 2`, and `b = 2` actions, admitting a valid rectangle partition
while producing distinct terminated search trees as both `mu` and `lam` vary. -/
theorem exists_nontrivial_treePartition_witness :
    ∃ (engine : TreeSearchEngine ℕ ℕ) (n₁ n₂ : PartialTree ℕ → TreePath ℕ → ℝ)
      (a₁ a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ),
      IsPathWiseEngine engine ∧ IsPathWiseLeafFn n₁ ∧ IsPathWiseLeafFn n₂ ∧
      IsPathWiseActionFn a₁ ∧ IsPathWiseActionFn a₂ ∧
      (∀ T u, (engine.actions T u).card ≤ 2) ∧
      (∀ T u a, (engine.children T u a).length ≤ 2) ∧
      (∃ (T : ℕ) (I J : Fin T → Set ℝ),
        T ≤ 2 ^ (2 * (9 + 2)) * 2 ^ 2 ∧
        (∀ t, Convex ℝ (I t)) ∧ (∀ t, Convex ℝ (J t)) ∧
        (∀ t, (I t).Nonempty) ∧ (∀ t, (J t).Nonempty) ∧
        Pairwise (fun t₁ t₂ ↦ Disjoint (I t₁ ×ˢ J t₁) (I t₂ ×ˢ J t₂)) ∧
        (⋃ t, I t ×ˢ J t) = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        ∀ t, ∀ mu₁ ∈ I t, ∀ mu₂ ∈ I t, ∀ lam₁ ∈ J t, ∀ lam₂ ∈ J t,
          runTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ 0 2 =
            runTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ 0 2) ∧
      runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2 ≠
        runTreeSearch engine n₁ n₂ a₁ a₂ 0 0 0 2 ∧
      runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2 ≠
        runTreeSearch engine n₁ n₂ a₁ a₂ 1 1 0 2 := by
  let engine : TreeSearchEngine ℕ ℕ :=
    { actions := fun _ _ ↦ {0, 1}
      children := fun _ u act ↦
        if act = 0 then [2 * u.depth + 1, 2 * u.depth + 2]
        else [2 * u.depth + 3, 2 * u.depth + 4]
      fathom := fun T _ _ ↦ decide (5 ≤ T.nodes.card) }
  let n₁ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ u ↦ if u.steps = [1] then 1 else 0
  let n₂ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ u ↦ if u.steps = [2] then 1 else 0
  let a₁ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 0 else 1
  let a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 1 else 0
  have heng : IsPathWiseEngine engine := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hn₁ : IsPathWiseLeafFn n₁ := fun _ _ _ ↦ rfl
  have hn₂ : IsPathWiseLeafFn n₂ := fun _ _ _ ↦ rfl
  have ha₁ : IsPathWiseActionFn a₁ := fun _ _ _ _ ↦ rfl
  have ha₂ : IsPathWiseActionFn a₂ := fun _ _ _ _ ↦ rfl
  have hb : ∀ T u, (engine.actions T u).card ≤ 2 := fun _ _ ↦ Finset.card_le_two
  have hk : ∀ T u a, (engine.children T u a).length ≤ 2 := fun _ u act ↦ by
    dsimp only [engine]; split_ifs <;> simp
  have hpart := exists_singleAction_rect_partition engine heng n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
    0 2 2 2 (by decide) (by decide) (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)
  have hact0 : ∀ T u (hA : (engine.actions T u).Nonempty),
      selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA 0 = 0 := fun T u hA ↦ by
    refine (selectLinearMax_eq_iff _ _ _ hA 0 (by simp [engine])).mpr ⟨fun a ha ↦ ?_,
      fun a ha _ ↦ ?_⟩ <;> dsimp only [engine] at ha <;> fin_cases ha <;> norm_num [a₁, a₂]
  have hstep1 : ∀ lam : ℝ,
      treeSearchStep engine n₁ n₂ a₁ a₂ lam 0 2 (PartialTree.singleton 0) =
        (PartialTree.singleton 0).expandNode (TreePath.rootOnly 0) [1, 2] := fun lam ↦ by
    have hU : (PartialTree.singleton 0).unfathomedLeaves.Nonempty :=
      ⟨TreePath.rootOnly 0, by simp⟩
    have hu_eq : selectLinearMax (n₁ (PartialTree.singleton 0)) (n₂ (PartialTree.singleton 0))
        (PartialTree.singleton 0).unfathomedLeaves hU lam = TreePath.rootOnly 0 :=
      Finset.mem_singleton.mp
        (PartialTree.unfathomedLeaves_singleton 0 ▸ selectLinearMax_mem _ _ _ hU lam)
    have hA0 : (engine.actions (PartialTree.singleton 0) (TreePath.rootOnly 0)).Nonempty :=
      ⟨0, by simp [engine]⟩
    rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)]
    dsimp only; rw [hu_eq]
    have h1 : (decide ((TreePath.rootOnly 0).depth = 2) ||
        engine.fathom (PartialTree.singleton 0) (TreePath.rootOnly 0) none) = false := by
      simp [engine]
    rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
      dite_eq_left_of_eq_true (h := eq_true hA0)]
    rw [hact0 _ _ hA0]
    have h2 : (engine.fathom (PartialTree.singleton 0) (TreePath.rootOnly 0) (some 0) ||
        (engine.children (PartialTree.singleton 0) (TreePath.rootOnly 0) 0).isEmpty) =
        false := by simp [engine]
    rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h2))]; rfl
  let T₁ := (PartialTree.singleton 0).expandNode (TreePath.rootOnly 0) [1, 2]
  have hT₁_nodes : T₁.nodes = {⟨0, []⟩, ⟨0, [1]⟩, ⟨0, [2]⟩} := by
    ext v; simp [T₁, PartialTree.mem_nodes_expandNode_iff, TreePath.snoc_def, TreePath.rootOnly_def]
  have hT₁_card : T₁.nodes.card = 3 := by
    rw [hT₁_nodes, Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]),
      Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]), Finset.card_singleton]
  have hT₁_unf : T₁.unfathomedLeaves = {⟨0, [1]⟩, ⟨0, [2]⟩} := by
    ext v; rw [PartialTree.mem_unfathomedLeaves_iff, PartialTree.mem_leaves_iff,
      PartialTree.isLeaf_iff_forall_not_snoc_mem]
    simp only [hT₁_nodes, T₁, PartialTree.fathomed_expandNode, PartialTree.singleton_fathomed,
      Finset.notMem_empty, not_false_eq_true, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact False.elim (hnot 1 (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> refine ⟨by simp, fun q ↦ by simp [TreePath.snoc_def]⟩
  have hstep_T₁ : ∀ (lam : ℝ) (uSel : TreePath ℕ), uSel ∈ ({⟨0, [1]⟩, ⟨0, [2]⟩} : Finset _) →
      (∀ u ∈ T₁.unfathomedLeaves, lam * n₁ T₁ u + (1 - lam) * n₂ T₁ u ≤
        lam * n₁ T₁ uSel + (1 - lam) * n₂ T₁ uSel) →
      (∀ u ∈ T₁.unfathomedLeaves, lam * n₁ T₁ u + (1 - lam) * n₂ T₁ u =
        lam * n₁ T₁ uSel + (1 - lam) * n₂ T₁ uSel → uSel ≤ u) →
      treeSearchStep engine n₁ n₂ a₁ a₂ lam 0 2 T₁ = T₁.expandNode uSel [3, 4] := by
    intro lam uSel huSel_mem hmax htie
    have hU : T₁.unfathomedLeaves.Nonempty := ⟨uSel, hT₁_unf ▸ huSel_mem⟩
    have hu_eq : selectLinearMax (n₁ T₁) (n₂ T₁) T₁.unfathomedLeaves hU lam = uSel :=
      (selectLinearMax_eq_iff _ _ _ hU lam (hT₁_unf ▸ huSel_mem)).mpr ⟨hmax, htie⟩
    have hA : (engine.actions T₁ uSel).Nonempty := ⟨0, by simp [engine]⟩
    have hdep1 : uSel.depth = 1 := by
      rcases Finset.mem_insert.mp huSel_mem with rfl | h2
      · rfl
      · rw [Finset.mem_singleton.mp h2]; rfl
    rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)]
    dsimp only; rw [hu_eq]
    have h1 : (decide (uSel.depth = 2) || engine.fathom T₁ uSel none) = false := by
      simp [engine, hT₁_card, hdep1]
    rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
      dite_eq_left_of_eq_true (h := eq_true hA)]
    rw [hact0 _ _ hA]
    have h2 : (engine.fathom T₁ uSel (some 0) ||
        (engine.children T₁ uSel 0).isEmpty) = false := by
      simp [engine, hT₁_card]
    rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h2))]
    simp [engine, hdep1]
  have hmem_10 :
      (⟨0, [1, 3]⟩ : TreePath ℕ) ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2).nodes := by
    refine iterate_nodes_subset_runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2 2 ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1 1]
    have hs := hstep_T₁ 1 ⟨0, [1]⟩ (by simp)
      (fun u hu ↦ by simp only [hT₁_unf, Finset.mem_insert, Finset.mem_singleton] at hu
                     rcases hu with rfl | rfl <;> norm_num [n₁, n₂])
      (fun u hu heq ↦ by
        simp only [hT₁_unf, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact le_rfl
        · norm_num [n₁, n₂] at heq)
    change (⟨0, [1, 3]⟩ : TreePath ℕ) ∈ (treeSearchStep engine n₁ n₂ a₁ a₂ 1 0 2 T₁).nodes
    rw [hs, PartialTree.mem_nodes_expandNode_iff]
    exact Or.inr ⟨by simp [hT₁_nodes], 3, by simp, rfl⟩
  have hnot_00 :
      (⟨0, [1, 3]⟩ : TreePath ℕ) ∉ (runTreeSearch engine n₁ n₂ a₁ a₂ 0 0 0 2).nodes := by
    let iter := fun n ↦ (treeSearchStep engine n₁ n₂ a₁ a₂ 0 0 2)^[n] (PartialTree.singleton 0)
    have hstep2 : iter 2 = T₁.expandNode ⟨0, [2]⟩ [3, 4] := by
      change treeSearchStep engine n₁ n₂ a₁ a₂ 0 0 2 (iter 1) = _
      have hi1 : iter 1 = T₁ := by simpa [iter] using hstep1 0
      rw [hi1]
      exact hstep_T₁ 0 ⟨0, [2]⟩ (by simp)
        (fun u hu ↦ by simp only [hT₁_unf, Finset.mem_insert, Finset.mem_singleton] at hu
                       rcases hu with rfl | rfl <;> norm_num [n₁, n₂])
        (fun u hu heq ↦ by
          simp only [hT₁_unf, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · norm_num [n₁, n₂] at heq
          · exact le_rfl)
    have hT₂_nodes : (iter 2).nodes =
        {⟨0, []⟩, ⟨0, [1]⟩, ⟨0, [2]⟩, ⟨0, [2, 3]⟩, ⟨0, [2, 4]⟩} := by
      rw [hstep2]; ext v; simp [PartialTree.mem_nodes_expandNode_iff, hT₁_nodes]; tauto
    have hT₂_card : (iter 2).nodes.card = 5 := by
      rw [hT₂_nodes, Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]),
        Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]),
        Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]),
        Finset.card_insert_of_notMem (by simp [TreePath.ext_iff]), Finset.card_singleton]
    have hstab : ∀ m : ℕ, (iter (2 + m)).nodes = (iter 2).nodes := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        dsimp only [iter] at ih ⊢
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        set Tm := (treeSearchStep engine n₁ n₂ a₁ a₂ 0 0 2)^[2 + m] (PartialTree.singleton 0)
        have hcard5 : 5 ≤ Tm.nodes.card := by rw [ih, hT₂_card]
        rw [treeSearchStep_def]
        by_cases hU : Tm.unfathomedLeaves.Nonempty
        · rw [dite_eq_left_of_eq_true (h := eq_true hU)]; dsimp only
          have h1 : (decide ((selectLinearMax (n₁ Tm) (n₂ Tm)
              Tm.unfathomedLeaves hU 0).depth = 2) ||
              engine.fathom Tm (selectLinearMax (n₁ Tm) (n₂ Tm)
                Tm.unfathomedLeaves hU 0) none) = true := by simp [engine, hcard5]
          rw [ite_eq_left_of_eq_true (h := eq_true h1), PartialTree.nodes_fathomNode]
          exact ih
        · rw [dite_eq_right_of_eq_false (h := eq_false hU)]; exact ih
    obtain ⟨n, hn⟩ := exists_iterate_eq_runTreeSearch engine n₁ n₂ a₁ a₂ 0 0 0 2
    rw [← hn]
    have hsub : (iter n).nodes ⊆ (iter 2).nodes := by
      rcases le_total n 2 with hle | hge
      · dsimp only [iter]; simp_rw [iterate_treeSearchStep_eq_multiTreeSearchStep]
        exact nodes_mono_multi (toMultiAction engine) n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂)
          0 (fun _ ↦ 0) 2 _ hle
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge; rw [hstab m]
    intro hmem; have hmem2 := hsub hmem; rw [hT₂_nodes] at hmem2; simp [TreePath.ext_iff] at hmem2
  have hmem_10_1 :
      (⟨0, [1]⟩ : TreePath ℕ) ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2).nodes := by
    refine iterate_nodes_subset_runTreeSearch engine n₁ n₂ a₁ a₂ 1 0 0 2 1 ?_
    rw [Function.iterate_one, hstep1 1]
    simp [PartialTree.mem_nodes_expandNode_iff, TreePath.snoc_def, TreePath.rootOnly_def]
  have hnot_11 : (⟨0, [1]⟩ : TreePath ℕ) ∉ (runTreeSearch engine n₁ n₂ a₁ a₂ 1 1 0 2).nodes := by
    have hiter_not : ∀ n : ℕ, (⟨0, [1]⟩ : TreePath ℕ) ∉
        ((treeSearchStep engine n₁ n₂ a₁ a₂ 1 1 2)^[n] (PartialTree.singleton 0)).nodes := by
      intro n; induction n with
      | zero => simp [TreePath.rootOnly_def]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set T := (treeSearchStep engine n₁ n₂ a₁ a₂ 1 1 2)^[n] (PartialTree.singleton 0)
        rcases treeSearchStep_cases engine n₁ n₂ a₁ a₂ 1 1 2 T with
          ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, _, hA, _, _, _, _, h⟩
        · rw [h]; exact ih
        · rw [h, PartialTree.nodes_fathomNode]; exact ih
        · rw [h, PartialTree.mem_nodes_expandNode_iff]
          rintro (hmem | ⟨_, c, hc, hsnoc⟩)
          · exact ih hmem
          · have ha_eq : selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA 1 = 1 := by
              refine (selectLinearMax_eq_iff _ _ _ hA 1 (by simp [engine])).mpr ⟨fun x hx ↦ ?_,
                fun x hx heq ↦ ?_⟩ <;> dsimp only [engine] at hx <;> fin_cases hx <;>
                norm_num [a₁, a₂] at *
            have hc' : c = 2 * u.depth + 3 ∨ c = 2 * u.depth + 4 := by
              simpa [engine, ha_eq] using hc
            have hsteps : u.steps ++ [c] = [1] := congr_arg TreePath.steps hsnoc.symm
            have hlen := congr_arg List.length hsteps
            simp only [List.length_append, List.length_singleton] at hlen
            have hus : u.steps = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
            rw [hus, List.nil_append, List.cons.injEq] at hsteps
            rcases hc' with rfl | rfl <;> omega
    obtain ⟨n, hn⟩ := exists_iterate_eq_runTreeSearch engine n₁ n₂ a₁ a₂ 1 1 0 2
    rw [← hn]; exact hiter_not n
  refine ⟨engine, n₁, n₂, a₁, a₂, heng, hn₁, hn₂, ha₁, ha₂, hb, hk, hpart, ?_, ?_⟩
  · intro heq; exact hnot_00 (heq ▸ hmem_10)
  · intro heq; exact hnot_11 (heq ▸ hmem_10_1)

end Witness

end Papers.arxiv_2111_11207
