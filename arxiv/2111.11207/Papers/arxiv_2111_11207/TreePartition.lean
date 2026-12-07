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
public import Papers.arxiv_2111_11207.TreeSearch

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Parameter Space Partitions for Path-Wise Tree Search

Formalization of Section 3 and Appendices A–B of Balcan, Prasad, Sandholm, and Vitercik,
*Improved Sample Complexity Bounds for Branch-and-Cut* (`arXiv:2111.11207v2`), under standard
Lean axioms.

## Main declarations

- `mem_nodes_suppressMultiFathom_of_mem_nodes`, `pathSubtree_eq_suppressMultiFathom`,
  `mem_nodes_suppressFathom_of_mem_nodes`, `pathSubtree_eq_suppressFathom` (Lemma 3.1): every
  root-to-node path in the tree built by Algorithm 1 (or Algorithm 2) is a rooted subtree of
  the tree built by the fathom-suppressed engine $\mathcal{A}'$, regardless of the node-selection
  policy.
- `runMultiTreeSearch_suppressMultiFathom_indep_nodeScore`: the search tree built by
  $\mathcal{A}'$ is completely independent of the node-selection scoring rule.
- `exists_suppressMultiFathom_box_partition` (Appendix B, Lemma B.1) and
  `exists_suppressFathom_interval_partition` (Lemma 3.2): for depth limit
  $\Delta \ge 1$, branching factor $\le k$, and action count $\le b$, the action parameter space
  $[0, 1]^d$ (respectively $[0, 1]$) is partitioned into at most
  $k^{d \Delta (\Delta - 1) / 2} b^{d \Delta}$ boxes (respectively
  $k^{\Delta (\Delta - 1) / 2} b^\Delta$ intervals) on which the tree built by $\mathcal{A}'$ is
  constant. (Full `[0, 1]^{d + 1}` and `[0, 1]^2` partitions for Algorithm 2 and Algorithm 1,
  including Lemma 3.3, continue in `FullTreePartition.lean`.)

## Source correspondence

- `arxiv.tex`, Section 3, Lemma 3.1 (lines 129–144):
  `mem_nodes_suppressFathom_of_mem_nodes`, `pathSubtree_eq_suppressFathom`.
- `arxiv.tex`, Section 3 & Appendix A, Lemma 3.2 (lines 148–150, 373–377):
  `exists_suppressFathom_interval_partition`.
- `arxiv.tex`, Appendix B, Lemma B.1 (lines 410–418):
  `exists_suppressMultiFathom_box_partition`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2111_11207

open Function ProbabilityTheory Set
open scoped BigOperators

/-! ### 1. Multi-Action Step Characterization and Fathom-Leaf Equivalence -/

section MultiStepHelpers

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

private lemma fathomed_subset_leaves_iterate_multi (root : Q) (Δ n : ℕ) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).fathomed ⊆
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).leaves := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u, hu, h⟩ | ⟨u, hu, _, _, _, _, _, h⟩
    · rw [h]; exact ih
    · rw [h, PartialTree.leaves_fathomNode]
      intro v hv
      rcases PartialTree.mem_fathomed_fathomNode_iff.mp hv with ⟨_, rfl⟩ | hvF
      · exact T.unfathomedLeaves_subset_leaves hu
      · exact ih hvF
    · rw [h, PartialTree.fathomed_expandNode]
      intro v hv
      have hvL : v ∈ T.leaves := ih hv
      have hne : v ≠ u := fun hvu ↦
        (PartialTree.mem_unfathomedLeaves_iff.mp hu).2 (hvu ▸ hv)
      rw [PartialTree.mem_leaves_iff, PartialTree.isLeaf_def,
        PartialTree.childrenOf_expandNode_of_ne hne]
      exact ⟨T.nodes_subset_expandNode _ _ (T.leaves_subset hvL),
        (PartialTree.mem_leaves_iff.mp hvL).2⟩

/-- At termination of `runMultiTreeSearch`, `fathomed` coincides with `leaves`. -/
theorem fathomed_eq_leaves_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).fathomed =
      (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).leaves := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  refine Finset.Subset.antisymm (hn ▸ fathomed_subset_leaves_iterate_multi
    engine n₁ n₂ a₁ a₂ lam mu root Δ n) (fun u hu ↦ ?_)
  by_contra hnot
  have hu_unf : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).unfathomedLeaves :=
    PartialTree.mem_unfathomedLeaves_iff.mpr ⟨hu, hnot⟩
  rw [unfathomedLeaves_runMultiTreeSearch_eq_empty] at hu_unf
  exact Finset.notMem_empty u hu_unf

/-- Any fathomed node in `runMultiTreeSearch` was fathomed at a unique iteration step. -/
theorem exists_fathom_step_of_mem_fathomed_runMultiTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).fathomed) :
    ∃ m : ℕ,
      let Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      u ∈ Tm.unfathomedLeaves ∧
        multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ Tm = Tm.fathomNode u := by
  obtain ⟨N, hN⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  suffices h : ∀ M : ℕ, u ∈ ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M]
      (PartialTree.singleton root)).fathomed →
      ∃ m : ℕ,
        let Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
          (PartialTree.singleton root)
        u ∈ Tm.unfathomedLeaves ∧
          multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ Tm = Tm.fathomNode u from
    h N (hN.symm ▸ hu)
  intro M hM; induction M with
  | zero => simp at hM
  | succ M ih =>
    by_cases huM : u ∈ ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M]
        (PartialTree.singleton root)).fathomed
    · exact ih huM
    · rw [Function.iterate_succ_apply'] at hM
      set TM := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M]
        (PartialTree.singleton root)
      rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ TM with
        ⟨_, h⟩ | ⟨u₀, hu₀, h⟩ | ⟨u₀, _, _, _, _, _, _, h⟩
      · rw [h] at hM; exact False.elim (huM hM)
      · rw [h, PartialTree.mem_fathomed_fathomNode_iff] at hM
        rcases hM with ⟨_, rfl⟩ | huF
        · exact ⟨M, hu₀, h⟩
        · exact False.elim (huM huF)
      · rw [h, PartialTree.fathomed_expandNode] at hM; exact False.elim (huM hM)

/-- Any non-leaf node in `runMultiTreeSearch` was expanded at a unique iteration step. -/
theorem exists_expand_step_of_not_isLeaf_runMultiTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu_mem : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes)
    (hu_nleaf : ¬ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).isLeaf u) :
    ∃ m : ℕ,
      let Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      ∃ (_hu : u ∈ Tm.unfathomedLeaves) (hA : ∀ i : Fin d, (engine.actions i Tm u).Nonempty),
        let a : Fin d → A := fun i ↦
          selectLinearMax (a₁ i Tm u) (a₂ i Tm u) (engine.actions i Tm u) (hA i) (mu i)
        u.depth ≠ Δ ∧ engine.fathom Tm u none = false ∧
        engine.fathom Tm u (some a) = false ∧ engine.children Tm u a ≠ [] ∧
        (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).childrenOf u =
          (let _ := Classical.decEq (TreePath Q)
           ((engine.children Tm u a).map u.snoc).toFinset) := by
  let _ := Classical.decEq (TreePath Q)
  have hne_ch : (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).childrenOf u ≠ ∅ :=
    fun h ↦ hu_nleaf ⟨hu_mem, h⟩
  obtain ⟨v, hv_ch⟩ := Finset.nonempty_iff_ne_empty.mpr hne_ch
  obtain ⟨hv_nodes, q, rfl⟩ := PartialTree.mem_childrenOf_iff.mp hv_ch
  obtain ⟨N, hN⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  let iter : ℕ → PartialTree Q := fun k ↦
    (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[k] (PartialTree.singleton root)
  have hstep_ex : ∀ k : ℕ, u.snoc q ∈ (iter k).nodes →
      ∃ m < k, u.snoc q ∉ (iter m).nodes ∧ u.snoc q ∈ (iter (m + 1)).nodes := by
    intro k hk; induction k with
    | zero =>
      simp only [iter, Function.iterate_zero_apply, PartialTree.singleton_nodes,
        Finset.mem_singleton] at hk
      have hd := congr_arg TreePath.depth hk; simp at hd
    | succ k ih =>
      by_cases hk' : u.snoc q ∈ (iter k).nodes
      · obtain ⟨m, hm, h1, h2⟩ := ih hk'; exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
      · exact ⟨k, Nat.lt_succ_self k, hk', hk⟩
  obtain ⟨m, hmN, hm_not, hm_mem⟩ := hstep_ex N (by dsimp only [iter]; rw [hN]; exact hv_nodes)
  have hm_succ : iter (m + 1) = multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ (iter m) :=
    Function.iterate_succ_apply' _ m _
  rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ (iter m) with
    ⟨_, h⟩ | ⟨u₀, _, h⟩ | ⟨u₀, hu₀, hA, h1, h2, h3, h4, h⟩
  · exact False.elim (hm_not (by rwa [hm_succ, h] at hm_mem))
  · exact False.elim (hm_not (by rwa [hm_succ, h, PartialTree.nodes_fathomNode] at hm_mem))
  · have hu₀_eq : u = u₀ := by
      set a₀ : Fin d → A := fun i ↦
        selectLinearMax (a₁ i (iter m) u₀) (a₂ i (iter m) u₀)
          (engine.actions i (iter m) u₀) (hA i) (mu i)
      have hm_mem' : u.snoc q ∈ ((iter m).expandNode u₀ (engine.children (iter m) u₀ a₀)).nodes :=
        by rwa [hm_succ, h] at hm_mem
      rcases PartialTree.mem_nodes_expandNode_iff.mp hm_mem' with hprev | ⟨_, c, _, hsnoc⟩
      · exact False.elim (hm_not hprev)
      · exact (TreePath.snoc_inj_iff.mp hsnoc).1
    subst hu₀_eq
    set a : Fin d → A := fun i ↦
      selectLinearMax (a₁ i (iter m) u) (a₂ i (iter m) u)
        (engine.actions i (iter m) u) (hA i) (mu i)
    have hch_m1 : (iter (m + 1)).childrenOf u =
        ((engine.children (iter m) u a).map u.snoc).toFinset := by
      rw [hm_succ, h]; exact PartialTree.childrenOf_expandNode_of_isLeaf
        (PartialTree.mem_leaves_iff.mp ((iter m).unfathomedLeaves_subset_leaves hu₀)) _
    have hch_stab : ∀ k : ℕ, m + 1 ≤ k → (iter k).childrenOf u = (iter (m + 1)).childrenOf u := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk with heq | hlt
        · rw [heq]
        · have hk' : m + 1 ≤ k := Nat.lt_succ_iff.mp hlt
          have hsub : (iter (m + 1)).nodes ⊆ (iter k).nodes :=
            nodes_mono_multi engine n₁ n₂ a₁ a₂ lam mu Δ _ hk'
          have hnot_leaf_k : u ∉ (iter k).unfathomedLeaves := fun hu_k ↦
            (PartialTree.isLeaf_iff_forall_not_snoc_mem.mp
              (PartialTree.mem_leaves_iff.mp ((iter k).unfathomedLeaves_subset_leaves hu_k))).2
              q (hsub hm_mem)
          dsimp only [iter]; rw [Function.iterate_succ_apply']
          rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ (iter k) with
            ⟨_, hk_eq⟩ | ⟨u₁, _, hk_eq⟩ | ⟨u₁, hu₁, _, _, _, _, _, hk_eq⟩
          · rw [hk_eq]; exact ih hk'
          · rw [hk_eq, show ((iter k).fathomNode u₁).childrenOf u = (iter k).childrenOf u from
              by ext w; simp [PartialTree.mem_childrenOf_iff]]; exact ih hk'
          · rw [hk_eq, PartialTree.childrenOf_expandNode_of_ne
              (fun (heq : u = u₁) ↦ hnot_leaf_k (heq ▸ hu₁))]; exact ih hk'
    refine ⟨m, hu₀, hA, h1, h2, h3, h4, ?_⟩
    rw [← hN]; exact (hch_stab N hmN).trans hch_m1

end MultiStepHelpers

/-- Two terminated multi-action search trees with the same root and node set are equal. -/
theorem runMultiTreeSearch_eq_of_nodes_eq {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d₁ d₂ : ℕ} (e₁ : MultiActionSearchEngine Q A d₁) (e₂ : MultiActionSearchEngine Q A d₂)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d₁ → PartialTree Q → TreePath Q → A → ℝ)
    (a₁' a₂' : Fin d₂ → PartialTree Q → TreePath Q → A → ℝ)
    (lam lam' : ℝ) (mu : Fin d₁ → ℝ) (mu' : Fin d₂ → ℝ) (root : Q) (Δ : ℕ)
    (hnodes : (runMultiTreeSearch e₁ n₁ n₂ a₁ a₂ lam mu root Δ).nodes =
      (runMultiTreeSearch e₂ n₁' n₂' a₁' a₂' lam' mu' root Δ).nodes) :
    runMultiTreeSearch e₁ n₁ n₂ a₁ a₂ lam mu root Δ =
      runMultiTreeSearch e₂ n₁' n₂' a₁' a₂' lam' mu' root Δ := by
  set T₁ := runMultiTreeSearch e₁ n₁ n₂ a₁ a₂ lam mu root Δ
  set T₂ := runMultiTreeSearch e₂ n₁' n₂' a₁' a₂' lam' mu' root Δ
  have hleaves : T₁.leaves = T₂.leaves := by
    ext u
    simp only [PartialTree.mem_leaves_iff, PartialTree.isLeaf_iff_forall_not_snoc_mem, hnodes]
  have hfath : T₁.fathomed = T₂.fathomed := by
    rw [fathomed_eq_leaves_runMultiTreeSearch, fathomed_eq_leaves_runMultiTreeSearch, hleaves]
  exact PartialTree.ext (by simp [T₁, T₂]) hnodes hfath

/-! ### 2. Rooted Subtree Property (Lemma 3.1) and Node-Selection Invariance -/

section LemmaRooted

private lemma pathWise_selectLinearMax_eq {Q A : Type*} [LinearOrder A]
    {actFn : PartialTree Q → TreePath Q → Finset A}
    {s₁ s₂ : PartialTree Q → TreePath Q → A → ℝ}
    (hact : IsPathWiseLeafFn actFn) (hs₁ : IsPathWiseActionFn s₁) (hs₂ : IsPathWiseActionFn s₂)
    {T₁ T₂ : PartialTree Q} {u : TreePath Q}
    (hu₁ : u ∈ T₁.leaves) (hu₂ : u ∈ T₂.leaves)
    (hA₁ : (actFn T₁ u).Nonempty) (hA₂ : (actFn T₂ u).Nonempty) (μ : ℝ) :
    selectLinearMax (s₁ T₁ u) (s₂ T₁ u) (actFn T₁ u) hA₁ μ =
      selectLinearMax (s₁ T₂ u) (s₂ T₂ u) (actFn T₂ u) hA₂ μ := by
  have hact_eq : actFn T₁ u = actFn T₂ u := hact.eq_on_leaves hu₁ hu₂
  have hs₁_eq : s₁ T₁ u = s₁ T₂ u := funext fun a ↦ hs₁.eq_on_leaves hu₁ hu₂ a
  have hs₂_eq : s₂ T₁ u = s₂ T₂ u := funext fun a ↦ hs₂.eq_on_leaves hu₁ hu₂ a
  congr 1

/-- **Lemma 3.1 (Multi-Action Rooted Subtree Property)**: for any path-wise multi-action engine
and path-wise action scores, every node path in the tree built by Algorithm 2 is present in the
tree built by the fathom-suppressed engine $\mathcal{A}'$, regardless of the node-selection
scoring rule. -/
theorem mem_nodes_suppressMultiFathom_of_mem_nodes {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam lam' : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ) {v : TreePath Q}
    (hv : v ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) :
    v ∈ (runMultiTreeSearch (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ).nodes := by
  let _ := Classical.decEq (TreePath Q)
  set T := runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  set T' := runMultiTreeSearch (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ
  suffices h : ∀ k : ℕ, ∀ w ∈ T.nodes, w.depth = k → w ∈ T'.nodes from
    h v.depth v hv rfl
  intro k; induction k with
  | zero =>
    intro w hw hwd
    have hw_eq : w = TreePath.rootOnly root := TreePath.ext
      (eq_root_of_mem_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ hw)
      (List.length_eq_zero_iff.mp hwd)
    rw [hw_eq]
    exact iterate_nodes_subset_runMultiTreeSearch
      (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ 0
      (by simp)
  | succ k ih =>
    intro w hw hwd
    obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos (by omega : 0 < w.depth)
    have hu_mem : u ∈ T.nodes := T.prefix_closed hw (TreePath.isPrefix_snoc_self u q)
    have hu_mem' : u ∈ T'.nodes := ih u hu_mem (Nat.succ.inj (hud.trans hwd))
    have hu_nleaf : ¬ T.isLeaf u := fun huL ↦
      (PartialTree.isLeaf_iff_forall_not_snoc_mem.mp huL).2 q hw
    obtain ⟨m, hum, hA, hdepth_ne, _, _, hcs_ne, hch_eq⟩ :=
      exists_expand_step_of_not_isLeaf_runMultiTreeSearch
        engine n₁ n₂ a₁ a₂ lam mu root Δ hu_mem hu_nleaf
    set Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
    set a : Fin d → A := fun i ↦
      selectLinearMax (a₁ i Tm u) (a₂ i Tm u) (engine.actions i Tm u) (hA i) (mu i)
    have hq_mem : q ∈ engine.children Tm u a := by
      have h1 : u.snoc q ∈ T.childrenOf u := PartialTree.snoc_mem_childrenOf_iff.mpr hw
      rw [hch_eq, List.mem_toFinset, List.mem_map] at h1
      obtain ⟨q', hq', hsnoc⟩ := h1
      exact (TreePath.snoc_inj_iff.mp hsnoc).2 ▸ hq'
    have hu_nleaf' : ¬ T'.isLeaf u := by
      intro huL'
      have huF' : u ∈ T'.fathomed := by
        rw [fathomed_eq_leaves_runMultiTreeSearch]
        exact PartialTree.mem_leaves_iff.mpr huL'
      obtain ⟨m', hum', hm'_fath⟩ := exists_fathom_step_of_mem_fathomed_runMultiTreeSearch
        (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ huF'
      set Tm' := (multiTreeSearchStep (suppressMultiFathom engine)
        n₁' n₂' a₁ a₂ lam' mu Δ)^[m'] (PartialTree.singleton root)
      have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
      have hum'_L : u ∈ Tm'.leaves := Tm'.unfathomedLeaves_subset_leaves hum'
      have hA' : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm' u).Nonempty := fun i ↦ by
        rw [suppressMultiFathom_actions, (heng.1 i).eq_on_leaves hum'_L hum_L]
        exact hA i
      set a' : Fin d → A := fun i ↦
        selectLinearMax (a₁ i Tm' u) (a₂ i Tm' u)
          ((suppressMultiFathom engine).actions i Tm' u) (hA' i) (mu i)
      have ha_eq : a' = a := funext fun i ↦
        pathWise_selectLinearMax_eq (heng.1 i) (ha₁ i) (ha₂ i) hum'_L hum_L (hA' i) (hA i) (mu i)
      have hcs_eq : (suppressMultiFathom engine).children Tm' u a' = engine.children Tm u a := by
        rw [suppressMultiFathom_children, ha_eq]
        exact heng.2.eq_on_leaves hum'_L hum_L a
      rcases multiTreeSearchStep_cases (suppressMultiFathom engine)
        n₁' n₂' a₁ a₂ lam' mu Δ Tm' with
        ⟨hemp, _⟩ | ⟨u₀, hu₀, hstep⟩ | ⟨u₀, hu₀, hA0, _, _, _, _, hstep⟩
      · rw [hemp] at hum'; exact Finset.notMem_empty u hum'
      · have hu₀_eq : u₀ = u := by
          have hmem_f : u ∈ (Tm'.fathomNode u₀).fathomed := by
            rw [← hstep, hm'_fath]
            exact PartialTree.mem_fathomed_fathomNode_iff.mpr
              (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩)
          rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, rfl⟩ | huF_prev
          · rfl
          · exact False.elim ((PartialTree.mem_unfathomedLeaves_iff.mp hum').2 huF_prev)
        have hU : Tm'.unfathomedLeaves.Nonempty := ⟨u, hum'⟩
        set uSel := selectLinearMax (n₁' Tm') (n₂' Tm') Tm'.unfathomedLeaves hU lam'
        have hm'_def : (if (decide (uSel.depth = Δ) ||
              (suppressMultiFathom engine).fathom Tm' uSel none) = true then
            Tm'.fathomNode uSel
          else if hA0 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm' uSel).Nonempty then
            let act := fun i ↦ selectLinearMax (a₁ i Tm' uSel) (a₂ i Tm' uSel)
              ((suppressMultiFathom engine).actions i Tm' uSel) (hA0 i) (mu i)
            if ((suppressMultiFathom engine).fathom Tm' uSel (some act) ||
                ((suppressMultiFathom engine).children Tm' uSel act).isEmpty) = true then
              Tm'.fathomNode uSel
            else Tm'.expandNode uSel ((suppressMultiFathom engine).children Tm' uSel act)
          else Tm'.fathomNode uSel) = Tm'.fathomNode u := by
          have hmf := hm'_fath
          rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)] at hmf
          exact hmf
        have huSel_eq : uSel = u := by
          by_contra hne
          by_cases h1 : (decide (uSel.depth = Δ) ||
              (suppressMultiFathom engine).fathom Tm' uSel none) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true h1)] at hm'_def
            have hmem_f : u ∈ (Tm'.fathomNode uSel).fathomed := by
              rw [hm'_def]
              exact PartialTree.mem_fathomed_fathomNode_iff.mpr
                (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩)
            rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
            · exact hne h.symm
            · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2 huF_prev
          · rw [ite_eq_right_of_eq_false (h := eq_false h1)] at hm'_def
            by_cases h2 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm' uSel).Nonempty
            · rw [dite_eq_left_of_eq_true (h := eq_true h2)] at hm'_def
              dsimp only at hm'_def
              set actSel := fun i ↦ selectLinearMax (a₁ i Tm' uSel) (a₂ i Tm' uSel)
                ((suppressMultiFathom engine).actions i Tm' uSel) (h2 i) (mu i)
              by_cases h3 : ((suppressMultiFathom engine).fathom Tm' uSel (some actSel) ||
                  ((suppressMultiFathom engine).children Tm' uSel actSel).isEmpty) = true
              · rw [ite_eq_left_of_eq_true (h := eq_true h3)] at hm'_def
                have hmem_f : u ∈ (Tm'.fathomNode uSel).fathomed := by
                  rw [hm'_def]
                  exact PartialTree.mem_fathomed_fathomNode_iff.mpr
                    (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩)
                rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
                · exact hne h.symm
                · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2 huF_prev
              · rw [ite_eq_right_of_eq_false (h := eq_false h3)] at hm'_def
                have hnot_f : u ∉ (Tm'.expandNode uSel
                    ((suppressMultiFathom engine).children Tm' uSel actSel)).fathomed := by
                  rw [PartialTree.fathomed_expandNode]
                  exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2
                rw [hm'_def] at hnot_f
                exact hnot_f (PartialTree.mem_fathomed_fathomNode_iff.mpr
                  (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩))
            · rw [dite_eq_right_of_eq_false (h := eq_false h2)] at hm'_def
              have hmem_f : u ∈ (Tm'.fathomNode uSel).fathomed := by
                rw [hm'_def]
                exact PartialTree.mem_fathomed_fathomNode_iff.mpr
                  (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩)
              rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
              · exact hne h.symm
              · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2 huF_prev
        have hstep_u : (if (decide (u.depth = Δ) ||
              (suppressMultiFathom engine).fathom Tm' u none) = true then
            Tm'.fathomNode u
          else if hA0 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm' u).Nonempty then
            let act := fun i ↦ selectLinearMax (a₁ i Tm' u) (a₂ i Tm' u)
              ((suppressMultiFathom engine).actions i Tm' u) (hA0 i) (mu i)
            if ((suppressMultiFathom engine).fathom Tm' u (some act) ||
                ((suppressMultiFathom engine).children Tm' u act).isEmpty) = true then
              Tm'.fathomNode u
            else Tm'.expandNode u ((suppressMultiFathom engine).children Tm' u act)
          else Tm'.fathomNode u) = Tm'.fathomNode u := by
          simpa [huSel_eq] using hm'_def
        have hcond1 : (decide (u.depth = Δ) ||
            (suppressMultiFathom engine).fathom Tm' u none) = false := by
          simp [hdepth_ne]
        rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hcond1)),
          dite_eq_left_of_eq_true (h := eq_true hA')] at hstep_u
        have hcond2 : ((suppressMultiFathom engine).fathom Tm' u (some a') ||
            ((suppressMultiFathom engine).children Tm' u a').isEmpty) = false := by
          rw [suppressMultiFathom_fathom, Bool.false_or, hcs_eq, List.isEmpty_eq_false_iff]
          simpa [Tm] using hcs_ne
        rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hcond2))] at hstep_u
        have hnot_f :
            u ∉ (Tm'.expandNode u ((suppressMultiFathom engine).children Tm' u a')).fathomed := by
          rw [PartialTree.fathomed_expandNode]
          exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2
        rw [hstep_u] at hnot_f
        exact hnot_f (PartialTree.mem_fathomed_fathomNode_iff.mpr
          (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩))
      · set act₀ := fun i ↦ selectLinearMax (a₁ i Tm' u₀) (a₂ i Tm' u₀)
          ((suppressMultiFathom engine).actions i Tm' u₀) (hA0 i) (mu i)
        have hnot_f :
            u ∉ (Tm'.expandNode u₀ ((suppressMultiFathom engine).children Tm' u₀ act₀)).fathomed :=
          by
            rw [PartialTree.fathomed_expandNode]
            exact (PartialTree.mem_unfathomedLeaves_iff.mp hum').2
        rw [← hstep, hm'_fath] at hnot_f
        exact hnot_f (PartialTree.mem_fathomed_fathomNode_iff.mpr
          (Or.inl ⟨Tm'.leaves_subset hum'_L, rfl⟩))
    obtain ⟨m', hum', hA', _, _, _, _, hch_eq'⟩ :=
      exists_expand_step_of_not_isLeaf_runMultiTreeSearch
        (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ hu_mem' hu_nleaf'
    set Tm' := (multiTreeSearchStep (suppressMultiFathom engine)
      n₁' n₂' a₁ a₂ lam' mu Δ)^[m'] (PartialTree.singleton root)
    have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
    have hum'_L : u ∈ Tm'.leaves := Tm'.unfathomedLeaves_subset_leaves hum'
    set a' : Fin d → A := fun i ↦
      selectLinearMax (a₁ i Tm' u) (a₂ i Tm' u)
        ((suppressMultiFathom engine).actions i Tm' u) (hA' i) (mu i)
    have ha_eq : a' = a := funext fun i ↦
      pathWise_selectLinearMax_eq (heng.1 i) (ha₁ i) (ha₂ i) hum'_L hum_L (hA' i) (hA i) (mu i)
    have hcs_eq : (suppressMultiFathom engine).children Tm' u a' = engine.children Tm u a := by
      rw [suppressMultiFathom_children, ha_eq]
      exact heng.2.eq_on_leaves hum'_L hum_L a
    have hmem_ch' : u.snoc q ∈ T'.childrenOf u := by
      rw [hch_eq', hcs_eq, List.mem_toFinset, List.mem_map]
      exact ⟨q, hq_mem, rfl⟩
    exact (PartialTree.mem_childrenOf_iff.mp hmem_ch').1

/-- **Lemma 3.1 (Path Subtree Equality)**: for every node `v` in the tree built by Algorithm 2,
the root-to-`v` path subtree coincides with that in the tree built by $\mathcal{A}'$. -/
theorem pathSubtree_eq_suppressMultiFathom {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam lam' : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ) {v : TreePath Q}
    (hv : v ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) :
    (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).pathSubtree v =
      (runMultiTreeSearch (suppressMultiFathom engine)
        n₁' n₂' a₁ a₂ lam' mu root Δ).pathSubtree v := by
  have hv' := mem_nodes_suppressMultiFathom_of_mem_nodes
    engine heng n₁ n₂ n₁' n₂' a₁ a₂ ha₁ ha₂ lam lam' mu root Δ hv
  rw [PartialTree.pathSubtree_eq_toPartialTree hv, PartialTree.pathSubtree_eq_toPartialTree hv']

/-- **Lemma 3.1 (Single-Action Algorithm 1 Specialization)**: every node path in the tree built
by Algorithm 1 belongs to the tree built by the fathom-suppressed single-action engine
$\mathcal{A}'$, regardless of the node-selection scoring rule. -/
theorem mem_nodes_suppressFathom_of_mem_nodes {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (lam lam' mu : ℝ) (root : Q) (Δ : ℕ) {v : TreePath Q}
    (hv : v ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) :
    v ∈ (runTreeSearch (suppressFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ).nodes := by
  rw [runTreeSearch_eq_runMultiTreeSearch, ← suppressMultiFathom_toMultiAction]
  rw [runTreeSearch_eq_runMultiTreeSearch] at hv
  exact mem_nodes_suppressMultiFathom_of_mem_nodes
    (toMultiAction engine) (isPathWiseMultiEngine_toMultiAction_iff.mpr heng)
    n₁ n₂ n₁' n₂' (fun _ ↦ a₁) (fun _ ↦ a₂) (fun _ ↦ ha₁) (fun _ ↦ ha₂)
    lam lam' (fun _ ↦ mu) root Δ hv

/-- **Lemma 3.1 (Single-Action Path Subtree Equality)**: for every node `v` in the tree built
by Algorithm 1, the root-to-`v` path subtree coincides with that in the tree built by
`suppressFathom engine`. -/
theorem pathSubtree_eq_suppressFathom {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (lam lam' mu : ℝ) (root : Q) (Δ : ℕ) {v : TreePath Q}
    (hv : v ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) :
    (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).pathSubtree v =
      (runTreeSearch (suppressFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ).pathSubtree v := by
  have hv' := mem_nodes_suppressFathom_of_mem_nodes
    engine heng n₁ n₂ n₁' n₂' a₁ a₂ ha₁ ha₂ lam lam' mu root Δ hv
  rw [PartialTree.pathSubtree_eq_toPartialTree hv, PartialTree.pathSubtree_eq_toPartialTree hv']

/-- **Node-Selection Invariance of $\mathcal{A}'$**: the tree built by the fathom-suppressed
multi-action engine `suppressMultiFathom engine` does not depend on the node-selection scoring
rules `n₁, n₂` or parameter `lam`. -/
theorem runMultiTreeSearch_suppressMultiFathom_indep_nodeScore
    {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam lam' : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ) :
    runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ =
      runMultiTreeSearch (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ := by
  have heng' : IsPathWiseMultiEngine (suppressMultiFathom engine) :=
    isPathWiseMultiEngine_suppressMultiFathom heng
  have hsub₁ : (runMultiTreeSearch (suppressMultiFathom engine)
      n₁ n₂ a₁ a₂ lam mu root Δ).nodes ⊆
      (runMultiTreeSearch (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu root Δ).nodes :=
    fun _ hv ↦ mem_nodes_suppressMultiFathom_of_mem_nodes
      (suppressMultiFathom engine) heng' n₁ n₂ n₁' n₂' a₁ a₂ ha₁ ha₂ lam lam' mu root Δ hv
  have hsub₂ : (runMultiTreeSearch (suppressMultiFathom engine)
      n₁' n₂' a₁ a₂ lam' mu root Δ).nodes ⊆
      (runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ).nodes :=
    fun _ hv ↦ mem_nodes_suppressMultiFathom_of_mem_nodes
      (suppressMultiFathom engine) heng' n₁' n₂' n₁ n₂ a₁ a₂ ha₁ ha₂ lam' lam mu root Δ hv
  exact runMultiTreeSearch_eq_of_nodes_eq (suppressMultiFathom engine) (suppressMultiFathom engine)
    n₁ n₂ n₁' n₂' a₁ a₂ a₁ a₂ lam lam' mu mu root Δ (Finset.Subset.antisymm hsub₁ hsub₂)

end LemmaRooted

/-! ### 3. Per-Coordinate Convex Partitions for $\mathcal{A}'$ (Lemma B.1 and Lemma 3.2) -/

section LemmaAprim

/-- Nodes of `T` of depth at most `j`. -/
noncomputable def nodesLe {Q : Type*} (T : PartialTree Q) (j : ℕ) : Finset (TreePath Q) :=
  let _ := Classical.propDecidable
  T.nodes.filter fun u ↦ u.depth ≤ j

lemma nodesLe_def {Q : Type*} (T : PartialTree Q) (j : ℕ) :
    nodesLe T j =
      let _ := Classical.propDecidable
      T.nodes.filter fun u ↦ u.depth ≤ j := by rw [nodesLe]

@[grind =] theorem mem_nodesLe_iff {Q : Type*} {T : PartialTree Q} {j : ℕ}
    {u : TreePath Q} : u ∈ nodesLe T j ↔ u ∈ T.nodes ∧ u.depth ≤ j := by
  let _ := Classical.propDecidable
  rw [nodesLe_def, Finset.mem_filter]

private lemma nodesLe_zero_runMultiTreeSearch {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ) :
    nodesLe (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) 0 = {TreePath.rootOnly root} := by
  let _ := Classical.decEq (TreePath Q)
  ext u
  simp only [mem_nodesLe_iff, Finset.mem_singleton, Nat.le_zero]
  constructor
  · rintro ⟨hu, hdep⟩
    exact TreePath.ext (eq_root_of_mem_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ hu)
      (List.length_eq_zero_iff.mp hdep)
  · rintro rfl
    refine ⟨?_, by simp⟩
    exact iterate_nodes_subset_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ 0 (by simp)

private lemma mem_childrenOf_of_snoc_mem {Q : Type*} {T : PartialTree Q} {u : TreePath Q} {q : Q}
    (hq : u.snoc q ∈ T.nodes) : u.snoc q ∈ T.childrenOf u :=
  PartialTree.snoc_mem_childrenOf_iff.mpr hq

private lemma childrenOf_runMultiTreeSearch_suppress_eq {Q A : Type*}
    [LinearOrder Q] [LinearOrder A] {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ) {u : TreePath Q}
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
  by_cases hleaf : T'.isLeaf u
  · have hch_empty : T'.childrenOf u = ∅ := hleaf.2
    rw [hch_empty]
    by_cases hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty
    · rw [dite_eq_left_of_eq_true (h := eq_true hA)]
      have huF : u ∈ T'.fathomed := by
        rw [fathomed_eq_leaves_runMultiTreeSearch]
        exact PartialTree.mem_leaves_iff.mpr hleaf
      obtain ⟨m, hum, hm_fath⟩ := exists_fathom_step_of_mem_fathomed_runMultiTreeSearch
        (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ huF
      set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
        n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
      have hU : Tm.unfathomedLeaves.Nonempty := ⟨u, hum⟩
      set uSel := selectLinearMax (n₁ Tm) (n₂ Tm) Tm.unfathomedLeaves hU lam
      have hm_def : (if (decide (uSel.depth = Δ) ||
            (suppressMultiFathom engine).fathom Tm uSel none) = true then
          Tm.fathomNode uSel
        else if hA0 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm uSel).Nonempty then
          let act := fun i ↦ selectLinearMax (a₁ i Tm uSel) (a₂ i Tm uSel)
            ((suppressMultiFathom engine).actions i Tm uSel) (hA0 i) (mu i)
          if ((suppressMultiFathom engine).fathom Tm uSel (some act) ||
              ((suppressMultiFathom engine).children Tm uSel act).isEmpty) = true then
            Tm.fathomNode uSel
          else Tm.expandNode uSel ((suppressMultiFathom engine).children Tm uSel act)
        else Tm.fathomNode uSel) = Tm.fathomNode u := by
        have hmf := hm_fath
        rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)] at hmf
        exact hmf
      have huSel_eq : uSel = u := by
        by_contra hne
        by_cases h1 : (decide (uSel.depth = Δ) ||
            (suppressMultiFathom engine).fathom Tm uSel none) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true h1)] at hm_def
          have hmem_f : u ∈ (Tm.fathomNode uSel).fathomed := by
            rw [hm_def]
            exact PartialTree.mem_fathomed_fathomNode_iff.mpr
              (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩)
          rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
          · exact hne h.symm
          · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum).2 huF_prev
        · rw [ite_eq_right_of_eq_false (h := eq_false h1)] at hm_def
          by_cases h2 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm uSel).Nonempty
          · rw [dite_eq_left_of_eq_true (h := eq_true h2)] at hm_def
            dsimp only at hm_def
            set actSel := fun i ↦ selectLinearMax (a₁ i Tm uSel) (a₂ i Tm uSel)
              ((suppressMultiFathom engine).actions i Tm uSel) (h2 i) (mu i)
            by_cases h3 : ((suppressMultiFathom engine).fathom Tm uSel (some actSel) ||
                ((suppressMultiFathom engine).children Tm uSel actSel).isEmpty) = true
            · rw [ite_eq_left_of_eq_true (h := eq_true h3)] at hm_def
              have hmem_f : u ∈ (Tm.fathomNode uSel).fathomed := by
                rw [hm_def]
                exact PartialTree.mem_fathomed_fathomNode_iff.mpr
                  (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩)
              rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
              · exact hne h.symm
              · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum).2 huF_prev
            · rw [ite_eq_right_of_eq_false (h := eq_false h3)] at hm_def
              have hnot_f : u ∉ (Tm.expandNode uSel
                  ((suppressMultiFathom engine).children Tm uSel actSel)).fathomed := by
                rw [PartialTree.fathomed_expandNode]
                exact (PartialTree.mem_unfathomedLeaves_iff.mp hum).2
              rw [hm_def] at hnot_f
              exact hnot_f (PartialTree.mem_fathomed_fathomNode_iff.mpr
                (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩))
          · rw [dite_eq_right_of_eq_false (h := eq_false h2)] at hm_def
            have hmem_f : u ∈ (Tm.fathomNode uSel).fathomed := by
              rw [hm_def]
              exact PartialTree.mem_fathomed_fathomNode_iff.mpr
                (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩)
            rcases PartialTree.mem_fathomed_fathomNode_iff.mp hmem_f with ⟨_, h⟩ | huF_prev
            · exact hne h.symm
            · exact (PartialTree.mem_unfathomedLeaves_iff.mp hum).2 huF_prev
      have hA_Tm : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm u).Nonempty := fun i ↦ by
        rw [suppressMultiFathom_actions, (heng.1 i).eq_of_mem_leaves hum_L]
        exact hA i
      have hstep_u : (if (decide (u.depth = Δ) ||
            (suppressMultiFathom engine).fathom Tm u none) = true then
          Tm.fathomNode u
        else if hA0 : ∀ i : Fin d, ((suppressMultiFathom engine).actions i Tm u).Nonempty then
          let act := fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
            ((suppressMultiFathom engine).actions i Tm u) (hA0 i) (mu i)
          if ((suppressMultiFathom engine).fathom Tm u (some act) ||
              ((suppressMultiFathom engine).children Tm u act).isEmpty) = true then
            Tm.fathomNode u
          else Tm.expandNode u ((suppressMultiFathom engine).children Tm u act)
        else Tm.fathomNode u) = Tm.fathomNode u := by
        simpa [huSel_eq] using hm_def
      have hcond1 : (decide (u.depth = Δ) ||
          (suppressMultiFathom engine).fathom Tm u none) = false := by
        simp [hdepth.ne]
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hcond1)),
        dite_eq_left_of_eq_true (h := eq_true hA_Tm)] at hstep_u
      dsimp only at hstep_u
      set actTm : Fin d → A := fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
        ((suppressMultiFathom engine).actions i Tm u) (hA_Tm i) (mu i)
      set actPath : Fin d → A := fun i ↦ selectLinearMax (a₁ i u.toPartialTree u)
        (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu i)
      have hact_eq : actTm = actPath := funext fun i ↦ by
        have h1 : (suppressMultiFathom engine).actions i Tm u =
            engine.actions i u.toPartialTree u := by
          rw [suppressMultiFathom_actions, (heng.1 i).eq_of_mem_leaves hum_L]
        have hs₁ : a₁ i Tm u = a₁ i u.toPartialTree u :=
          funext fun a ↦ (ha₁ i).eq_of_mem_leaves hum_L a
        have hs₂ : a₂ i Tm u = a₂ i u.toPartialTree u :=
          funext fun a ↦ (ha₂ i).eq_of_mem_leaves hum_L a
        dsimp only [actTm, actPath]
        congr 1
      have hch_eq : (suppressMultiFathom engine).children Tm u actTm =
          engine.children u.toPartialTree u actPath := by
        rw [suppressMultiFathom_children, hact_eq]
        exact heng.2.eq_of_mem_leaves hum_L actPath
      by_cases hcs_empty : (engine.children u.toPartialTree u actPath) = []
      · simp [hcs_empty]
      · have hcond2 : ((suppressMultiFathom engine).fathom Tm u (some actTm) ||
            ((suppressMultiFathom engine).children Tm u actTm).isEmpty) = false := by
          rw [suppressMultiFathom_fathom, Bool.false_or, hch_eq, List.isEmpty_eq_false_iff]
          exact hcs_empty
        rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hcond2))] at hstep_u
        have hnot_f : u ∉ (Tm.expandNode u
            ((suppressMultiFathom engine).children Tm u actTm)).fathomed := by
          rw [PartialTree.fathomed_expandNode]
          exact (PartialTree.mem_unfathomedLeaves_iff.mp hum).2
        rw [hstep_u] at hnot_f
        exact False.elim (hnot_f (PartialTree.mem_fathomed_fathomNode_iff.mpr
          (Or.inl ⟨Tm.leaves_subset hum_L, rfl⟩)))
    · rw [dite_eq_right_of_eq_false (h := eq_false hA)]
  · obtain ⟨m, hum, hA_Tm, _, _, _, _, hch⟩ :=
      exists_expand_step_of_not_isLeaf_runMultiTreeSearch
        (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ hu hleaf
    set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
      n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
    have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
    have hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty := fun i ↦ by
      rw [← (heng.1 i).eq_of_mem_leaves hum_L]
      exact hA_Tm i
    rw [dite_eq_left_of_eq_true (h := eq_true hA), hch]
    set actTm : Fin d → A := fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
      ((suppressMultiFathom engine).actions i Tm u) (hA_Tm i) (mu i)
    set actPath : Fin d → A := fun i ↦ selectLinearMax (a₁ i u.toPartialTree u)
      (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu i)
    have hact_eq : actTm = actPath := funext fun i ↦ by
      have h1 : (suppressMultiFathom engine).actions i Tm u = engine.actions i u.toPartialTree u :=
        by rw [suppressMultiFathom_actions, (heng.1 i).eq_of_mem_leaves hum_L]
      have hs₁ : a₁ i Tm u = a₁ i u.toPartialTree u :=
        funext fun a ↦ (ha₁ i).eq_of_mem_leaves hum_L a
      have hs₂ : a₂ i Tm u = a₂ i u.toPartialTree u :=
        funext fun a ↦ (ha₂ i).eq_of_mem_leaves hum_L a
      dsimp only [actTm, actPath]
      congr 1
    have hch_eq : (suppressMultiFathom engine).children Tm u actTm =
        engine.children u.toPartialTree u actPath := by
      rw [suppressMultiFathom_children, hact_eq]
      exact heng.2.eq_of_mem_leaves hum_L actPath
    rw [hch_eq]

private lemma card_level_runMultiTreeSearch_le {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ k j : ℕ)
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
      intro u hu
      rw [Finset.mem_filter] at hu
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
      intro v hv
      rw [Finset.mem_filter] at hv
      have hpos : 0 < v.depth := hv.2.symm ▸ Nat.succ_pos j
      obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos hpos
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr
        ⟨T.prefix_closed hv.1 (TreePath.isPrefix_snoc_self u q), Nat.succ.inj (hud.trans hv.2)⟩,
        PartialTree.snoc_mem_childrenOf_iff.mpr hv.1⟩
    have hch_le : ∀ u : TreePath Q, (T.childrenOf u).card ≤ k := by
      intro u
      by_cases hu : u ∈ T.nodes
      · by_cases hleaf : T.isLeaf u
        · rw [hleaf.2]; simp
        · have hu' : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes :=
            hn ▸ hu
          have hleaf' : ¬ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).isLeaf u :=
            hn ▸ hleaf
          obtain ⟨m, hum, hA, _, _, _, _, hch⟩ :=
            exists_expand_step_of_not_isLeaf_runMultiTreeSearch
              engine n₁ n₂ a₁ a₂ lam mu root Δ hu' hleaf'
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
          rintro hv q rfl
          exact hu (T.prefix_closed hv (TreePath.isPrefix_snoc_self u q))
        rw [hemp]; simp
    calc (T.nodes.filter fun v ↦ v.depth = j + 1).card
        ≤ (P.biUnion T.childrenOf).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ P, (T.childrenOf u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ P, k := Finset.sum_le_sum fun u _ ↦ hch_le u
      _ = P.card * k := by simp
      _ ≤ k ^ j * k := Nat.mul_le_mul_right k ih
      _ = k ^ (j + 1) := (pow_succ k j).symm

/-- Depth-by-depth inductive box partition of `[0, 1]^d` for the fathom-suppressed multi-action
engine $\mathcal{A}'$: on each cell, both the depth-`≤ j` subtree and all selected action tuples
at depth `< j` are constant. -/
private theorem exists_suppressMultiFathom_depth_partition
    {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (lam : ℝ) (root : Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    ∀ j : ℕ, j ≤ Δ →
      ∃ (t : ℕ) (R : Fin t → Fin d → Set ℝ) (S : Fin t → Finset (TreePath Q)),
        t ≤ k ^ (d * j * (j - 1) / 2) * b ^ (d * j) ∧
        (∀ idx r, Convex ℝ (R idx r)) ∧
        (∀ idx r, (R idx r).Nonempty) ∧
        (∀ idx r, R idx r ⊆ Set.Icc (0 : ℝ) 1) ∧
        Pairwise (fun i₁ i₂ ↦ Disjoint (Set.pi Set.univ (R i₁)) (Set.pi Set.univ (R i₂))) ∧
        (⋃ idx, Set.pi Set.univ (R idx)) =
          Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ∧
        (∀ idx, ∀ mu ∈ Set.pi Set.univ (R idx),
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu root Δ) j = S idx) ∧
        (∀ idx u, u ∈ S idx → u.depth < j →
          ∀ i : Fin d, (hA : (engine.actions i u.toPartialTree u).Nonempty) →
            ∃ act : A, ∀ mu ∈ Set.pi Set.univ (R idx),
              selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
                (engine.actions i u.toPartialTree u) hA (mu i) = act) := by
  classical
  intro j hj
  induction j with
  | zero =>
    refine ⟨1, fun _ _ ↦ Set.Icc (0 : ℝ) 1, fun _ ↦ {TreePath.rootOnly root},
      by simp, fun _ _ ↦ convex_Icc 0 1, fun _ _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩,
      fun _ _ ↦ Subset.rfl, fun i₁ i₂ hne ↦ absurd (Fin.ext (by omega)) hne,
      Set.iUnion_const _, fun _ mu _ ↦ ?_,
      fun _ u _ hdep ↦ False.elim (Nat.not_lt_zero _ hdep)⟩
    exact nodesLe_zero_runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu root Δ
  | succ j ih =>
    obtain ⟨t, R, S, ht_le, hR_conv, hR_ne, hR_sub, hR_disj, hR_eq, hS_eq, hAct⟩ :=
      ih (Nat.le_of_succ_le hj)
    have hsplit : ∀ idx : Fin t,
        ∃ (m : Fin d → ℕ) (P : ∀ r : Fin d, Fin (m r) → Set ℝ)
          (S_next : (∀ r : Fin d, Fin (m r)) → Finset (TreePath Q)),
          (∀ r, m r ≤ k ^ j * b) ∧
          (∀ r c, Convex ℝ (P r c)) ∧
          (∀ r c, (P r c).Nonempty) ∧
          (∀ r, Pairwise (Disjoint on P r)) ∧
          (∀ r, R idx r = ⋃ c, P r c) ∧
          (∀ (c : ∀ r, Fin (m r)) (mu : Fin d → ℝ),
            (∀ r, mu r ∈ P r (c r)) →
            nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
              n₁ n₂ a₁ a₂ lam mu root Δ) (j + 1) = S_next c) ∧
          (∀ (c : ∀ r, Fin (m r)) u, u ∈ S_next c → u.depth < j + 1 →
            ∀ i : Fin d, (hA : (engine.actions i u.toPartialTree u).Nonempty) →
              ∃ act : A, ∀ mu : Fin d → ℝ, (∀ r, mu r ∈ P r (c r)) →
                selectLinearMax (a₁ i u.toPartialTree u) (a₂ i u.toPartialTree u)
                  (engine.actions i u.toPartialTree u) hA (mu i) = act) := by
      intro idx
      let U : Finset (TreePath Q) := S idx |>.filter fun u ↦ u.depth = j
      have hU_card : U.card ≤ k ^ j := by
        obtain ⟨mu₀, hmu₀⟩ : (Set.pi Set.univ (R idx)).Nonempty :=
          ⟨fun r ↦ (hR_ne idx r).some, fun r _ ↦ (hR_ne idx r).some_mem⟩
        have hS0 := (hS_eq idx mu₀ hmu₀).symm
        let T₀ := runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₀ root Δ
        have hU_eq : U = T₀.nodes.filter fun u ↦ u.depth = j := by
          ext u
          rw [Finset.mem_filter, Finset.mem_filter, hS0, mem_nodesLe_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩⟩
        rw [hU_eq]
        convert card_level_runMultiTreeSearch_le (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam mu₀ root Δ k j (fun T u a hu ↦ hk T u a hu)
      have hcoord : ∀ r : Fin d, ∃ (mr : ℕ) (Pr : Fin mr → Set ℝ),
          mr ≤ k ^ j * b ∧ (∀ c, Convex ℝ (Pr c)) ∧ (∀ c, (Pr c).Nonempty) ∧
          Pairwise (Disjoint on Pr) ∧ R idx r = ⋃ c, Pr c ∧
          ∀ c (u : TreePath Q), u ∈ U →
            (hA : (engine.actions r u.toPartialTree u).Nonempty) →
            ∃ act : A, ∀ μ ∈ Pr c,
              selectLinearMax (a₁ r u.toPartialTree u) (a₂ r u.toPartialTree u)
                (engine.actions r u.toPartialTree u) hA μ = act := by
        intro r
        let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
        have hper : ∀ ℓ : Fin U.card,
            ∃ (sℓ : ℕ) (Qℓ : Fin sℓ → Set ℝ),
              sℓ ≤ b ∧ (∀ jℓ, Convex ℝ (Qℓ jℓ)) ∧ (∀ jℓ, (Qℓ jℓ).Nonempty) ∧
              Pairwise (Disjoint on Qℓ) ∧ R idx r = ⋃ jℓ, Qℓ jℓ ∧
              (∀ jℓ, ((hA : (engine.actions r (eU ℓ).1.toPartialTree (eU ℓ).1).Nonempty) →
                ∃ act : A, ∀ μ ∈ Qℓ jℓ,
                  selectLinearMax (a₁ r (eU ℓ).1.toPartialTree (eU ℓ).1)
                    (a₂ r (eU ℓ).1.toPartialTree (eU ℓ).1)
                    (engine.actions r (eU ℓ).1.toPartialTree (eU ℓ).1) hA μ = act)) := by
          intro ℓ
          let u := (eU ℓ).1
          by_cases hA : (engine.actions r u.toPartialTree u).Nonempty
          · obtain ⟨sℓ, Qℓ, hs_le, hQ_conv, hQ_ne, hQ_disj, hQ_eq, hQ_const⟩ :=
              exists_convex_partition_selectLinearMax
                (a₁ r u.toPartialTree u) (a₂ r u.toPartialTree u)
                (engine.actions r u.toPartialTree u) hA (hR_conv idx r)
            have hcard_b : sℓ ≤ b := by
              obtain ⟨mu₀, hmu₀⟩ : (Set.pi Set.univ (R idx)).Nonempty :=
                ⟨fun r' ↦ (hR_ne idx r').some, fun r' _ ↦ (hR_ne idx r').some_mem⟩
              let T₀ := runMultiTreeSearch (suppressMultiFathom engine)
                n₁ n₂ a₁ a₂ lam mu₀ root Δ
              have hu_mem : u ∈ T₀.nodes := by
                have huS : u ∈ S idx := (Finset.mem_filter.mp (eU ℓ).2).1
                rw [← hS_eq idx mu₀ hmu₀, mem_nodesLe_iff] at huS
                exact huS.1
              have hle_b : (engine.actions r u.toPartialTree u).card ≤ b := by
                by_cases hleaf : T₀.isLeaf u
                · have huF : u ∈ T₀.fathomed := by
                    rw [fathomed_eq_leaves_runMultiTreeSearch]
                    exact PartialTree.mem_leaves_iff.mpr hleaf
                  obtain ⟨m, hum, _⟩ := exists_fathom_step_of_mem_fathomed_runMultiTreeSearch
                    (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₀ root Δ huF
                  set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
                    n₁ n₂ a₁ a₂ lam mu₀ Δ)^[m] (PartialTree.singleton root)
                  have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
                  rw [← (heng.1 r).eq_of_mem_leaves hum_L]
                  exact hb r Tm u hum
                · obtain ⟨m, hum, _, _, _, _, _, _⟩ :=
                    exists_expand_step_of_not_isLeaf_runMultiTreeSearch
                      (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₀ root Δ hu_mem hleaf
                  set Tm := (multiTreeSearchStep (suppressMultiFathom engine)
                    n₁ n₂ a₁ a₂ lam mu₀ Δ)^[m] (PartialTree.singleton root)
                  have hum_L : u ∈ Tm.leaves := Tm.unfathomedLeaves_subset_leaves hum
                  rw [← (heng.1 r).eq_of_mem_leaves hum_L]
                  exact hb r Tm u hum
              exact hs_le.trans hle_b
            refine ⟨sℓ, Qℓ, hcard_b, hQ_conv, hQ_ne, hQ_disj, hQ_eq, fun jℓ _ ↦ ?_⟩
            obtain ⟨act, _, hact_spec⟩ := hQ_const jℓ
            exact ⟨act, hact_spec⟩
          · refine ⟨1, fun _ ↦ R idx r, hb1, fun _ ↦ hR_conv idx r, fun _ ↦ hR_ne idx r,
              fun i₁ i₂ hne ↦ absurd (Fin.ext (by omega)) hne,
              (Set.iUnion_const (ι := Fin 1) (R idx r)).symm, fun _ hA' ↦ absurd hA' hA⟩
        choose sℓ Qℓ hs_le hQ_conv hQ_ne hQ_disj hQ_eq hQ_const using hper
        obtain ⟨mr, Pr, hm_le, hP_conv, hP_ne, hP_disj, hP_eq, hP_ref⟩ :=
          exists_convex_partition_of_family (hR_conv idx r) hb1 sℓ hs_le Qℓ hQ_conv hQ_ne
            hQ_disj (fun ℓ ↦ (hQ_eq ℓ).subset)
        have hmr_bound : mr ≤ k ^ j * b := by
          have hk_pow : 1 ≤ k ^ j := Nat.one_le_pow j k hk1
          calc mr ≤ 1 + U.card * (b - 1) := hm_le
            _ ≤ 1 + k ^ j * (b - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hU_card) 1
            _ ≤ k ^ j + k ^ j * (b - 1) := Nat.add_le_add_right hk_pow _
            _ = k ^ j * b := by
              rw [← mul_one_add, Nat.add_sub_cancel' hb1]
        refine ⟨mr, Pr, hmr_bound, hP_conv, hP_ne, hP_disj, hP_eq, fun c u hu hA ↦ ?_⟩
        let ℓ := eU.symm ⟨u, hu⟩
        obtain ⟨jℓ, hjℓ⟩ := hP_ref c ℓ
        obtain ⟨act, hact⟩ := hQ_const ℓ jℓ (by simpa [ℓ] using hA)
        exact ⟨act, fun μ hμ ↦ by simpa [ℓ] using hact μ (hjℓ hμ)⟩
      choose m P hm_le hP_conv hP_ne hP_disj hP_eq hP_act using hcoord
      let rep : (∀ r : Fin d, Fin (m r)) → Fin d → ℝ := fun c r ↦ (hP_ne r (c r)).some
      let S_next : (∀ r : Fin d, Fin (m r)) → Finset (TreePath Q) := fun c ↦
        nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
          n₁ n₂ a₁ a₂ lam (rep c) root Δ) (j + 1)
      have hconst_c : ∀ (c : ∀ r : Fin d, Fin (m r)) (mu₁ mu₂ : Fin d → ℝ),
          (∀ r, mu₁ r ∈ P r (c r)) → (∀ r, mu₂ r ∈ P r (c r)) →
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu₁ root Δ) (j + 1) =
          nodesLe (runMultiTreeSearch (suppressMultiFathom engine)
            n₁ n₂ a₁ a₂ lam mu₂ root Δ) (j + 1) := by
        intro c mu₁ mu₂ hmu₁ hmu₂
        have hmu₁_R : mu₁ ∈ Set.pi Set.univ (R idx) := fun r _ ↦ by
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu₁ r⟩
        have hmu₂_R : mu₂ ∈ Set.pi Set.univ (R idx) := fun r _ ↦ by
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu₂ r⟩
        have hj1 := hS_eq idx mu₁ hmu₁_R
        have hj2 := hS_eq idx mu₂ hmu₂_R
        set T₁ := runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₁ root Δ
        set T₂ := runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₂ root Δ
        have hch_eq : ∀ u ∈ U, T₁.childrenOf u = T₂.childrenOf u := by
          intro u huU
          have hu_dep : u.depth = j := (Finset.mem_filter.mp huU).2
          have hu_lt : u.depth < Δ := by omega
          have hu_1 : u ∈ T₁.nodes := by
            have hmem := (Finset.mem_filter.mp huU).1
            rw [← hj1, mem_nodesLe_iff] at hmem
            exact hmem.1
          have hu_2 : u ∈ T₂.nodes := by
            have hmem := (Finset.mem_filter.mp huU).1
            rw [← hj2, mem_nodesLe_iff] at hmem
            exact hmem.1
          rw [childrenOf_runMultiTreeSearch_suppress_eq engine heng n₁ n₂ a₁ a₂ ha₁ ha₂ lam
              mu₁ root Δ hu_1 hu_lt,
            childrenOf_runMultiTreeSearch_suppress_eq engine heng n₁ n₂ a₁ a₂ ha₁ ha₂ lam
              mu₂ root Δ hu_2 hu_lt]
          by_cases hA : ∀ i : Fin d, (engine.actions i u.toPartialTree u).Nonempty
          · rw [dite_eq_left_of_eq_true (h := eq_true hA),
              dite_eq_left_of_eq_true (h := eq_true hA)]
            have hact_eq : (fun i : Fin d ↦ selectLinearMax (a₁ i u.toPartialTree u)
                (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu₁ i)) =
                (fun i : Fin d ↦ selectLinearMax (a₁ i u.toPartialTree u)
                (a₂ i u.toPartialTree u) (engine.actions i u.toPartialTree u) (hA i) (mu₂ i)) := by
              funext i
              obtain ⟨act, hact⟩ := hP_act i (c i) u huU (hA i)
              exact (hact (mu₁ i) (hmu₁ i)).trans (hact (mu₂ i) (hmu₂ i)).symm
            rw [hact_eq]
          · rw [dite_eq_right_of_eq_false (h := eq_false hA),
              dite_eq_right_of_eq_false (h := eq_false hA)]
        have hstep_sub : ∀ (Ta Tb : PartialTree Q),
            nodesLe Ta j = S idx → nodesLe Tb j = S idx →
            (∀ u ∈ U, Ta.childrenOf u = Tb.childrenOf u) →
            nodesLe Ta (j + 1) ⊆ nodesLe Tb (j + 1) := by
          intro Ta Tb hTa hTb hch w hw
          simp only [mem_nodesLe_iff] at hw ⊢
          rcases Nat.lt_or_eq_of_le hw.2 with hlt | heq
          · have hwj : w ∈ nodesLe Ta j := mem_nodesLe_iff.mpr ⟨hw.1, Nat.lt_succ_iff.mp hlt⟩
            rw [hTa, ← hTb, mem_nodesLe_iff] at hwj
            exact ⟨hwj.1, hw.2⟩
          · obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos (by omega : 0 < w.depth)
            have hu_mem : u ∈ Ta.nodes := Ta.prefix_closed hw.1 (TreePath.isPrefix_snoc_self u q)
            have hu_dep : u.depth = j := Nat.succ.inj (hud.trans heq)
            have hu_U : u ∈ U := by
              refine Finset.mem_filter.mpr ⟨?_, hu_dep⟩
              rw [← hTa, mem_nodesLe_iff]; exact ⟨hu_mem, by omega⟩
            have hw_ch : u.snoc q ∈ Ta.childrenOf u := PartialTree.snoc_mem_childrenOf_iff.mpr hw.1
            rw [hch u hu_U, PartialTree.snoc_mem_childrenOf_iff] at hw_ch
            exact ⟨hw_ch, heq.le⟩
        exact Finset.Subset.antisymm (hstep_sub T₁ T₂ hj1 hj2 hch_eq)
          (hstep_sub T₂ T₁ hj2 hj1 fun u huU ↦ (hch_eq u huU).symm)
      refine ⟨m, P, S_next, hm_le, hP_conv, hP_ne, hP_disj, hP_eq, ?_, ?_⟩
      · intro c mu hmu
        exact hconst_c c mu (rep c) hmu (fun r ↦ (hP_ne r (c r)).some_mem)
      · intro c u huS hud i hA
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hud) with hlt | heq
        · have hu_Sidx : u ∈ S idx := by
            have hrep_R : rep c ∈ Set.pi Set.univ (R idx) := fun r _ ↦ by
              rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, (hP_ne r (c r)).some_mem⟩
            rw [← hS_eq idx (rep c) hrep_R, mem_nodesLe_iff]
            simp only [S_next, mem_nodesLe_iff] at huS
            exact ⟨huS.1, Nat.le_of_lt hlt⟩
          obtain ⟨act, hact⟩ := hAct idx u hu_Sidx hlt i hA
          refine ⟨act, fun mu hmu ↦ hact mu fun r _ ↦ ?_⟩
          rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, hmu r⟩
        · have hu_U : u ∈ U := by
            have hrep_R : rep c ∈ Set.pi Set.univ (R idx) := fun r _ ↦ by
              rw [hP_eq r]; exact Set.mem_iUnion.mpr ⟨c r, (hP_ne r (c r)).some_mem⟩
            refine Finset.mem_filter.mpr ⟨?_, heq⟩
            rw [← hS_eq idx (rep c) hrep_R, mem_nodesLe_iff]
            simp only [S_next, mem_nodesLe_iff] at huS
            exact ⟨huS.1, heq.le⟩
          obtain ⟨act, hact⟩ := hP_act i (c i) u hu_U hA
          exact ⟨act, fun mu hmu ↦ hact (mu i) (hmu i)⟩
    choose m P S_next hm_le hP_conv hP_ne hP_disj hP_eq hP_nodes hP_act using hsplit
    let Cell := Σ idx : Fin t, ∀ r : Fin d, Fin (m idx r)
    have hcell_card : Fintype.card Cell ≤
        k ^ (d * (j + 1) * ((j + 1) - 1) / 2) * b ^ (d * (j + 1)) := by
      rw [Fintype.card_sigma]
      have hsub_le : ∀ idx : Fin t, Fintype.card (∀ r : Fin d, Fin (m idx r)) ≤
          (k ^ j * b) ^ d := fun idx ↦ by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        calc ∏ r : Fin d, m idx r
            ≤ ∏ _r : Fin d, (k ^ j * b) := Finset.prod_le_prod fun r _ ↦ hm_le idx r
          _ = (k ^ j * b) ^ d := by simp
      have hexp : d * j * (j - 1) / 2 + d * j = d * (j + 1) * j / 2 := by
        rcases eq_or_ne j 0 with rfl | hj_ne
        · simp
        · have h1 : d * (j + 1) * j = d * j * (j - 1) + 2 * (d * j) := by
            cases j with
            | zero => exact False.elim (hj_ne rfl)
            | succ j' => simp only [Nat.add_sub_cancel]; ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      calc ∑ idx : Fin t, Fintype.card (∀ r : Fin d, Fin (m idx r))
          ≤ ∑ _idx : Fin t, (k ^ j * b) ^ d := Finset.sum_le_sum fun idx _ ↦ hsub_le idx
        _ = t * (k ^ j * b) ^ d := by simp
        _ ≤ (k ^ (d * j * (j - 1) / 2) * b ^ (d * j)) * (k ^ j * b) ^ d :=
            Nat.mul_le_mul_right _ ht_le
        _ = (k ^ (d * j * (j - 1) / 2) * k ^ (d * j)) * (b ^ (d * j) * b ^ d) := by
            rw [mul_pow, ← pow_mul]
            have : j * d = d * j := Nat.mul_comm j d
            rw [this]; ring
        _ = k ^ (d * (j + 1) * j / 2) * b ^ (d * (j + 1)) := by
            rw [← pow_add, ← pow_add, hexp, Nat.mul_add, Nat.mul_one]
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
      fun q mu hmu ↦ hP_nodes (eC q).1 (eC q).2 mu fun r ↦ hmu r (Set.mem_univ _),
      fun q u hu hud i hA ↦ ?_⟩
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
        have hr := hidx r (Set.mem_univ _)
        rw [hP_eq idx r] at hr
        exact Set.mem_iUnion.mp hr
      choose c hc using hc_ex
      let q := eC.symm ⟨idx, c⟩
      have hq : eC q = ⟨idx, c⟩ := eC.apply_symm_apply _
      refine Set.mem_iUnion.mpr ⟨q, fun r _ ↦ ?_⟩
      dsimp only
      rw [hq]
      exact hc r
    · obtain ⟨act, hact⟩ := hP_act (eC q).1 (eC q).2 u hu hud i hA
      exact ⟨act, fun mu hmu ↦ hact mu fun r ↦ hmu r (Set.mem_univ _)⟩

/-- **Appendix B, Lemma B.1**: for any path-wise multi-action engine and
path-wise action scores with `Δ ≥ 1`, branching at most `k ≥ 1`, and action sets of size at most
`b ≥ 1`, `[0, 1]^d` is partitioned into `T ≤ k ^ (d * Δ * (Δ - 1) / 2) * b ^ (d * Δ)` pairwise
disjoint coordinate boxes on each of which the tree built by $\mathcal{A}'$ is constant
(independent of the node-selection scoring rule). -/
theorem exists_suppressMultiFathom_box_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (root : Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    ∃ (T : ℕ) (R : Fin T → Fin d → Set ℝ),
      T ≤ k ^ (d * Δ * (Δ - 1) / 2) * b ^ (d * Δ) ∧
      (∀ t r, Convex ℝ (R t r)) ∧
      (∀ t r, (R t r).Nonempty) ∧
      (∀ t r, R t r ⊆ Set.Icc (0 : ℝ) 1) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (Set.pi Set.univ (R t₁)) (Set.pi Set.univ (R t₂))) ∧
      (⋃ t, Set.pi Set.univ (R t)) = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ∧
      ∀ (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ) (lam lam' : ℝ),
        ∀ t, ∀ mu₁ ∈ Set.pi Set.univ (R t), ∀ mu₂ ∈ Set.pi Set.univ (R t),
          runMultiTreeSearch (suppressMultiFathom engine) n₁ n₂ a₁ a₂ lam mu₁ root Δ =
            runMultiTreeSearch (suppressMultiFathom engine) n₁' n₂' a₁ a₂ lam' mu₂ root Δ := by
  let n₀ : PartialTree Q → TreePath Q → ℝ := fun _ _ ↦ 0
  obtain ⟨T, R, S, hT_le, hR_conv, hR_ne, hR_sub, hR_disj, hR_eq, hS_eq, _⟩ :=
    exists_suppressMultiFathom_depth_partition engine heng n₀ n₀ a₁ a₂ ha₁ ha₂ 0 root Δ k b
      hk1 hb1 hk hb Δ le_rfl
  refine ⟨T, R, hT_le, hR_conv, hR_ne, hR_sub, hR_disj, hR_eq,
    fun n₁ n₂ n₁' n₂' lam lam' t mu₁ h₁ mu₂ h₂ ↦ ?_⟩
  rw [runMultiTreeSearch_suppressMultiFathom_indep_nodeScore
      engine heng n₁ n₂ n₀ n₀ a₁ a₂ ha₁ ha₂ lam 0 mu₁ root Δ,
    runMultiTreeSearch_suppressMultiFathom_indep_nodeScore
      engine heng n₁' n₂' n₀ n₀ a₁ a₂ ha₁ ha₂ lam' 0 mu₂ root Δ]
  refine runMultiTreeSearch_eq_of_nodes_eq (suppressMultiFathom engine) (suppressMultiFathom engine)
    n₀ n₀ n₀ n₀ a₁ a₂ a₁ a₂ 0 0 mu₁ mu₂ root Δ ?_
  have h1 := hS_eq t mu₁ h₁
  have h2 := hS_eq t mu₂ h₂
  ext u
  have hmem₁ : ∀ {v}, v ∈ (runMultiTreeSearch (suppressMultiFathom engine)
      n₀ n₀ a₁ a₂ 0 mu₁ root Δ).nodes ↔ v ∈ S t := fun {v} ↦ by
    rw [← h1, mem_nodesLe_iff]
    exact ⟨fun hv ↦ ⟨hv, depth_le_of_mem_runMultiTreeSearch _ _ _ _ _ _ _ _ _ _ hv⟩, fun hv ↦ hv.1⟩
  have hmem₂ : ∀ {v}, v ∈ (runMultiTreeSearch (suppressMultiFathom engine)
      n₀ n₀ a₁ a₂ 0 mu₂ root Δ).nodes ↔ v ∈ S t := fun {v} ↦ by
    rw [← h2, mem_nodesLe_iff]
    exact ⟨fun hv ↦ ⟨hv, depth_le_of_mem_runMultiTreeSearch _ _ _ _ _ _ _ _ _ _ hv⟩, fun hv ↦ hv.1⟩
  exact hmem₁.trans hmem₂.symm

/-- **Lemma 3.2**: for any path-wise single-action engine and path-wise
action scores with branching factor `≤ k` (`k ≥ 1`) and action count `≤ b` (`b ≥ 1`), `[0, 1]` is
partitioned into `T ≤ k ^ (Δ * (Δ - 1) / 2) * b ^ Δ` pairwise disjoint nonempty convex subintervals
on each of which the tree built by $\mathcal{A}'$ is constant, regardless of the node-selection
scoring rule. -/
theorem exists_suppressFathom_interval_partition {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (root : Q) (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    ∃ (T : ℕ) (I : Fin T → Set ℝ),
      T ≤ k ^ (Δ * (Δ - 1) / 2) * b ^ Δ ∧
      (∀ t, Convex ℝ (I t)) ∧
      (∀ t, (I t).Nonempty) ∧
      Pairwise (Disjoint on I) ∧
      (⋃ t, I t) = Set.Icc (0 : ℝ) 1 ∧
      ∀ (n₁ n₂ n₁' n₂' : PartialTree Q → TreePath Q → ℝ) (lam lam' : ℝ),
        ∀ t, ∀ mu₁ ∈ I t, ∀ mu₂ ∈ I t,
          runTreeSearch (suppressFathom engine) n₁ n₂ a₁ a₂ lam mu₁ root Δ =
            runTreeSearch (suppressFathom engine) n₁' n₂' a₁ a₂ lam' mu₂ root Δ := by
  obtain ⟨T, R, hT_le, hR_conv, hR_ne, hR_sub, hR_disj, hR_eq, hconst⟩ :=
    exists_suppressMultiFathom_box_partition (toMultiAction engine)
      (isPathWiseMultiEngine_toMultiAction_iff.mpr heng)
      (fun _ ↦ a₁) (fun _ ↦ a₂) (fun _ ↦ ha₁) (fun _ ↦ ha₂) root Δ k b hk1 hb1
      (fun T u a hu ↦ hk T u (a 0) hu) (fun _ T u hu ↦ hb T u hu)
  refine ⟨T, fun t ↦ R t 0, by simpa using hT_le, fun t ↦ hR_conv t 0, fun t ↦ hR_ne t 0,
    fun t₁ t₂ hne ↦ Set.disjoint_left.mpr fun μ h₁ h₂ ↦ ?_,
    Subset.antisymm (Set.iUnion_subset fun t ↦ hR_sub t 0) (fun μ hμ ↦ ?_),
    fun n₁ n₂ n₁' n₂' lam lam' t mu₁ h₁ mu₂ h₂ ↦ ?_⟩
  · have hp₁ : (fun _ : Fin 1 ↦ μ) ∈ Set.pi Set.univ (R t₁) := fun r _ ↦ by fin_cases r; exact h₁
    have hp₂ : (fun _ : Fin 1 ↦ μ) ∈ Set.pi Set.univ (R t₂) := fun r _ ↦ by fin_cases r; exact h₂
    exact Set.disjoint_left.mp (hR_disj hne) hp₁ hp₂
  · have hpi : (fun _ : Fin 1 ↦ μ) ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) :=
      fun _ _ ↦ hμ
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hR_eq.symm ▸ hpi)
    exact Set.mem_iUnion.mpr ⟨t, ht 0 (Set.mem_univ _)⟩
  · rw [runTreeSearch_eq_runMultiTreeSearch, runTreeSearch_eq_runMultiTreeSearch,
      ← suppressMultiFathom_toMultiAction]
    exact hconst n₁ n₂ n₁' n₂' lam lam' t (fun _ ↦ mu₁) (fun r _ ↦ by fin_cases r; exact h₁)
      (fun _ ↦ mu₂) (fun r _ ↦ by fin_cases r; exact h₂)

end LemmaAprim

end Papers.arxiv_2111_11207
