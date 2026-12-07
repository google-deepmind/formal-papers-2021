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

public import PaperLib.Probability.EmpiricalProcess.ConvexPartition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Infix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Tree Search with Path-Wise Scoring Rules

Formalization of the general tree search model with path-wise scoring rules from Balcan,
Prasad, Sandholm, and Vitercik, *Improved Sample Complexity Bounds for Branch-and-Cut*
(`arXiv:2111.11207v2`), under standard Lean axioms.

## Main declarations

- `TreePath`: rooted path `⟨root, steps⟩` in a search tree, equipped with `rootOnly`, `depth`,
  `toList`, `snoc`, `IsPrefix`, `prefixes`, `toPartialTree`, and lexicographic `LinearOrder`.
- `PartialTree`: finite prefix-closed partial search tree with `singleton`, `childrenOf`,
  `isLeaf`, `leaves`, `unfathomedLeaves`, `pathSubtree`, `fathomNode`, `expandNode`, and
  depth-truncation `truncate`.
- `IsPathWiseLeafFn`, `IsPathWiseActionFn`, `TreeSearchEngine`, `IsPathWiseEngine`,
  `combNodeScore`, `combActionScore`, `suppressFathom`: path-wise functions and single-action
  tree search engines.
- `MultiActionSearchEngine`, `IsPathWiseMultiEngine`, `suppressMultiFathom`, `toMultiAction`,
  `multiTreeSearchStep`, `runMultiTreeSearch`: multi-action tree search with $d$ simultaneous
  action types, unconditional termination (`multiTreeSearchStep_runMultiTreeSearch_eq`), depth
  bound (`depth_le_of_mem_runMultiTreeSearch`), and node-count bound
  (`card_nodes_runMultiTreeSearch_le`).
- `treeSearchStep`, `runTreeSearch`: single-action tree search linked to `d = 1` multi-action
  search via `treeSearchStep_eq_multiTreeSearchStep` and `runTreeSearch_eq_runMultiTreeSearch`,
  with fixed-point (`treeSearchStep_runTreeSearch_eq`), depth (`depth_le_of_mem_runTreeSearch`),
  and node-count (`card_nodes_runTreeSearch_le`) guarantees.
- `exists_nontrivial_treeSearch_witness`: non-degenerate witness at depth `Δ = 2`, branching
  `k = 2`, and `b = 2` actions producing distinct search trees for `mu = 0` vs `mu = 1`.

## Source correspondence

- `arxiv.tex` Section 2.1: `TreePath`,
  `PartialTree`, `TreeSearchEngine`, `combNodeScore`, `combActionScore`.
- Algorithm 1: `treeSearchStep`, `runTreeSearch`,
  `treeSearchStep_runTreeSearch_eq`, `depth_le_of_mem_runTreeSearch`,
  `card_nodes_runTreeSearch_le`.
- Definition 2.1 (Path-wise functions): `IsPathWiseLeafFn`, `IsPathWiseActionFn`,
  `IsPathWiseEngine`.
- Section 3: `suppressFathom` ($\mathcal{A}'$).
- Appendix B, Algorithm 2: `MultiActionSearchEngine`,
  `IsPathWiseMultiEngine`, `suppressMultiFathom`, `toMultiAction`, `multiTreeSearchStep`,
  `runMultiTreeSearch`, `multiTreeSearchStep_runMultiTreeSearch_eq`,
  `depth_le_of_mem_runMultiTreeSearch`, `card_nodes_runMultiTreeSearch_le`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2111_11207

open Function ProbabilityTheory Set
open scoped BigOperators

/-! ### 1. Rooted Tree Paths -/

/-- A rooted path in a search tree, specified by its root state and list of descendant states. -/
@[ext] structure TreePath (Q : Type*) where
  /-- Root state of the path. -/ root : Q
  /-- Descendant states along the path. -/ steps : List Q
  deriving DecidableEq

namespace TreePath
section Basic
variable {Q : Type*}

/-- The trivial path consisting solely of the root state `q`. -/
@[expose] def rootOnly (q : Q) : TreePath Q := ⟨q, []⟩
lemma rootOnly_def (q : Q) : rootOnly q = ⟨q, []⟩ := by rw [rootOnly]
@[simp, grind =] theorem rootOnly_root (q : Q) : (rootOnly q).root = q := by rw [rootOnly_def]
@[simp, grind =] theorem rootOnly_steps (q : Q) : (rootOnly q).steps = [] := by rw [rootOnly_def]
/-- The depth (number of edges from the root) of a rooted path. -/
@[expose] def depth (u : TreePath Q) : ℕ := u.steps.length
lemma depth_def (u : TreePath Q) : u.depth = u.steps.length := rfl
@[simp, grind =] theorem depth_rootOnly (q : Q) : (rootOnly q).depth = 0 := by
  rw [depth_def, rootOnly_steps]; rfl
/-- The full node sequence `u.root :: u.steps` of a rooted path. -/
@[expose] def toList (u : TreePath Q) : List Q := u.root :: u.steps
lemma toList_def (u : TreePath Q) : u.toList = u.root :: u.steps := rfl
theorem toList_injective : Function.Injective (toList (Q := Q)) := by
  intro u v h; simp only [toList_def, List.cons.injEq] at h; exact TreePath.ext h.1 h.2
/-- Appends one child state `q` to the end of a rooted path `u`. -/
@[expose] def snoc (u : TreePath Q) (q : Q) : TreePath Q := ⟨u.root, u.steps ++ [q]⟩
lemma snoc_def (u : TreePath Q) (q : Q) : u.snoc q = ⟨u.root, u.steps ++ [q]⟩ := rfl
@[simp, grind =] theorem snoc_root (u : TreePath Q) (q : Q) : (u.snoc q).root = u.root := by
  rw [snoc_def]
@[simp, grind =] theorem snoc_steps (u : TreePath Q) (q : Q) :
    (u.snoc q).steps = u.steps ++ [q] := by rw [snoc_def]
@[simp, grind =] theorem depth_snoc (u : TreePath Q) (q : Q) : (u.snoc q).depth = u.depth + 1 := by
  simp [depth_def, snoc_def]
@[grind =] theorem snoc_inj_iff {u₁ u₂ : TreePath Q} {q₁ q₂ : Q} :
    u₁.snoc q₁ = u₂.snoc q₂ ↔ u₁ = u₂ ∧ q₁ = q₂ := by
  constructor
  · intro h; obtain ⟨hr, hs⟩ := TreePath.mk.inj h
    have hlen : u₁.steps.length = u₂.steps.length := Nat.succ.inj
      (by simpa only [List.length_append, List.length_singleton] using congr_arg List.length hs)
    rcases List.append_inj hs hlen with ⟨hs', hq⟩
    exact ⟨TreePath.ext hr hs', List.singleton_inj.mp hq⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem snoc_ne_self (u : TreePath Q) (q : Q) : u.snoc q ≠ u := by
  intro h; have hd : (u.snoc q).depth = u.depth := congr_arg depth h; simp at hd
/-- `u.IsPrefix v` holds when `u` is a rooted prefix of `v`. -/
@[expose] def IsPrefix (u v : TreePath Q) : Prop := u.root = v.root ∧ u.steps <+: v.steps
lemma isPrefix_def (u v : TreePath Q) :
    u.IsPrefix v ↔ u.root = v.root ∧ u.steps <+: v.steps := Iff.rfl
@[simp, grind =] theorem rootOnly_isPrefix_iff (q : Q) (v : TreePath Q) :
    (rootOnly q).IsPrefix v ↔ q = v.root := by simp [isPrefix_def]
@[refl, simp] theorem isPrefix_refl (u : TreePath Q) : u.IsPrefix u := ⟨rfl, List.prefix_refl _⟩
theorem isPrefix_trans {u v w : TreePath Q} (huv : u.IsPrefix v) (hvw : v.IsPrefix w) :
    u.IsPrefix w := ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩
theorem isPrefix_antisymm {u v : TreePath Q} (huv : u.IsPrefix v) (hvu : v.IsPrefix u) : u = v :=
  TreePath.ext huv.1 (huv.2.eq_of_length (le_antisymm huv.2.length_le hvu.2.length_le))
theorem depth_le_of_isPrefix {u v : TreePath Q} (h : u.IsPrefix v) :
    u.depth ≤ v.depth := h.2.length_le
theorem eq_of_isPrefix_of_depth_eq {u v : TreePath Q} (h : u.IsPrefix v) (hd : u.depth = v.depth) :
    u = v := TreePath.ext h.1 (h.2.eq_of_length hd)
theorem isPrefix_snoc_self (u : TreePath Q) (q : Q) :
    u.IsPrefix (u.snoc q) := ⟨rfl, List.prefix_append _ _⟩

theorem isPrefix_snoc_iff {u v : TreePath Q} {q : Q} :
    u.IsPrefix (v.snoc q) ↔ u.IsPrefix v ∨ u = v.snoc q := by
  rw [isPrefix_def, snoc_root, snoc_steps]
  constructor
  · rintro ⟨hr, t, ht⟩
    rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
    · rw [List.append_nil] at ht; exact Or.inr (TreePath.ext hr ht)
    · rw [List.concat_eq_append, ← List.append_assoc] at ht
      have hlen : (u.steps ++ t').length = v.steps.length := Nat.succ.inj
        (by simpa only [List.length_append, List.length_singleton] using congr_arg List.length ht)
      rcases List.append_inj ht hlen with ⟨hpref, _⟩
      exact Or.inl ⟨hr, ⟨t', hpref⟩⟩
  · rintro (⟨hr, h⟩ | rfl)
    · exact ⟨hr, h.trans (List.prefix_append _ _)⟩
    · exact ⟨rfl, List.prefix_refl _⟩

theorem eq_snoc_of_depth_pos {v : TreePath Q} (hv : 0 < v.depth) :
    ∃ u : TreePath Q, ∃ q : Q, v = u.snoc q ∧ u.depth + 1 = v.depth := by
  have hne : v.steps ≠ [] := List.ne_nil_of_length_pos hv
  let u : TreePath Q := ⟨v.root, v.steps.dropLast⟩
  refine ⟨u, v.steps.getLast hne, TreePath.ext rfl (List.dropLast_append_getLast hne).symm, ?_⟩
  dsimp only [u, depth]; rw [List.length_dropLast]
  exact Nat.sub_add_cancel hv

/-- The finite set of all rooted prefixes of `u`. -/
noncomputable def prefixes (u : TreePath Q) : Finset (TreePath Q) :=
  let _ := Classical.decEq (TreePath Q); (u.steps.inits.map fun s ↦ ⟨u.root, s⟩).toFinset
lemma prefixes_def (u : TreePath Q) : u.prefixes =
    let _ := Classical.decEq (TreePath Q); (u.steps.inits.map fun s ↦ ⟨u.root, s⟩).toFinset := by
  rw [prefixes]
@[simp, grind =] theorem mem_prefixes_iff {u v : TreePath Q} : v ∈ u.prefixes ↔ v.IsPrefix u := by
  let _ := Classical.decEq (TreePath Q); rw [prefixes_def, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩; rw [List.mem_inits] at hs; exact ⟨rfl, hs⟩
  · rintro ⟨hr, hs⟩; refine ⟨v.steps, ?_, TreePath.ext hr.symm rfl⟩; rw [List.mem_inits]; exact hs
theorem self_mem_prefixes (u : TreePath Q) : u ∈ u.prefixes :=
  mem_prefixes_iff.mpr (isPrefix_refl u)
theorem rootOnly_mem_prefixes (u : TreePath Q) : rootOnly u.root ∈ u.prefixes :=
  mem_prefixes_iff.mpr ((rootOnly_isPrefix_iff u.root u).mpr rfl)

end Basic

/-- Lexicographic linear order on `TreePath Q` induced by `toList`. -/
noncomputable instance instLinearOrderTreePath {Q : Type*} [LinearOrder Q] :
    LinearOrder (TreePath Q) :=
  let inst := LinearOrder.lift' TreePath.toList TreePath.toList_injective
  { inst with
    toDecidableEq := inferInstance
    compare := fun a b ↦ @compareOfLessAndEq (TreePath Q) a b inst.toLT (inst.toDecidableLT a b)
      inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

end TreePath

/-! ### 2. Partial Search Trees -/

/-- A finite prefix-closed partial search tree with a subset of fathomed nodes. -/
@[ext] structure PartialTree (Q : Type*) where
  /-- Root state of the partial search tree. -/ root : Q
  /-- Finite prefix-closed set of node paths. -/ nodes : Finset (TreePath Q)
  /-- Fathomed leaf paths in `nodes`. -/ fathomed : Finset (TreePath Q)
  root_mem : TreePath.rootOnly root ∈ nodes
  prefix_closed : ∀ {u v : TreePath Q}, v ∈ nodes → u.IsPrefix v → u ∈ nodes
  fathomed_subset : fathomed ⊆ nodes

namespace PartialTree

variable {Q : Type*}

/-- The initial partial tree containing only the unfathomed root `q`. -/
def singleton (q : Q) : PartialTree Q where
  root := q; nodes := {TreePath.rootOnly q}; fathomed := ∅
  root_mem := Finset.mem_singleton_self _
  prefix_closed := by
    intro u v hv huv; rw [Finset.mem_singleton] at hv; subst hv
    exact Finset.mem_singleton.mpr
      (TreePath.isPrefix_antisymm huv ((TreePath.rootOnly_isPrefix_iff q u).mpr huv.1.symm))
  fathomed_subset := Finset.empty_subset _
@[simp, grind =] theorem singleton_root (q : Q) : (singleton q).root = q := by rw [singleton]
@[simp, grind =] theorem singleton_nodes (q : Q) :
    (singleton q).nodes = {TreePath.rootOnly q} := by rw [singleton]
@[simp, grind =] theorem singleton_fathomed (q : Q) : (singleton q).fathomed = ∅ := by
  rw [singleton]

/-- The immediate children of `u` present in the partial tree `T`. -/
noncomputable def childrenOf (T : PartialTree Q) (u : TreePath Q) : Finset (TreePath Q) :=
  let _ := Classical.propDecidable; T.nodes.filter fun v ↦ ∃ q, v = u.snoc q
lemma childrenOf_def (T : PartialTree Q) (u : TreePath Q) : T.childrenOf u =
    let _ := Classical.propDecidable; T.nodes.filter fun v ↦ ∃ q, v = u.snoc q := by
  rw [childrenOf]
@[grind =] theorem mem_childrenOf_iff {T : PartialTree Q} {u v : TreePath Q} :
    v ∈ T.childrenOf u ↔ v ∈ T.nodes ∧ ∃ q, v = u.snoc q := by
  let _ := Classical.propDecidable; rw [childrenOf_def, Finset.mem_filter]
theorem snoc_mem_childrenOf_iff {T : PartialTree Q} {u : TreePath Q} {q : Q} :
    u.snoc q ∈ T.childrenOf u ↔ u.snoc q ∈ T.nodes := by simp [mem_childrenOf_iff]

/-- `T.isLeaf u` holds when `u ∈ T.nodes` and `u` has no children in `T`. -/
@[expose] def isLeaf (T : PartialTree Q) (u : TreePath Q) : Prop :=
  u ∈ T.nodes ∧ T.childrenOf u = ∅
lemma isLeaf_def (T : PartialTree Q) (u : TreePath Q) :
    T.isLeaf u ↔ u ∈ T.nodes ∧ T.childrenOf u = ∅ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem isLeaf_iff_forall_not_snoc_mem {T : PartialTree Q} {u : TreePath Q} :
    T.isLeaf u ↔ u ∈ T.nodes ∧ ∀ q : Q, u.snoc q ∉ T.nodes := by
  rw [isLeaf_def, Finset.eq_empty_iff_forall_notMem]
  refine and_congr_right fun _ ↦
    ⟨fun h q hmem ↦ h (u.snoc q) (by simp [mem_childrenOf_iff, hmem]), ?_⟩
  intro h v hv; rw [mem_childrenOf_iff] at hv; rcases hv with ⟨hvT, q, rfl⟩; exact h q hvT

theorem eq_of_isLeaf_of_isPrefix {T : PartialTree Q} {u v : TreePath Q}
    (hu : T.isLeaf u) (hv : v ∈ T.nodes) (huv : u.IsPrefix v) : v = u := by
  rcases huv.2 with ⟨t, ht⟩; rcases t with - | ⟨q, rest⟩
  · rw [List.append_nil] at ht; exact TreePath.ext huv.1.symm ht.symm
  · have hsnoc : (u.snoc q).IsPrefix v := ⟨huv.1, ⟨rest, by simpa [List.append_assoc] using ht⟩⟩
    exact False.elim ((isLeaf_iff_forall_not_snoc_mem.mp hu).2 q (T.prefix_closed hv hsnoc))

/-- The finite set of all leaf paths in `T`. -/
noncomputable def leaves (T : PartialTree Q) : Finset (TreePath Q) :=
  let _ := Classical.propDecidable; T.nodes.filter fun u ↦ T.childrenOf u = ∅
lemma leaves_def (T : PartialTree Q) : T.leaves =
    let _ := Classical.propDecidable; T.nodes.filter fun u ↦ T.childrenOf u = ∅ := by rw [leaves]
@[simp, grind =] theorem mem_leaves_iff {T : PartialTree Q} {u : TreePath Q} :
    u ∈ T.leaves ↔ T.isLeaf u := by
  let _ := Classical.propDecidable; rw [leaves_def, Finset.mem_filter, isLeaf_def]
theorem leaves_subset (T : PartialTree Q) : T.leaves ⊆ T.nodes :=
  fun _ hu ↦ ((mem_leaves_iff (T := T)).mp hu).1

/-- The finite set of unfathomed leaves in `T`. -/
noncomputable def unfathomedLeaves (T : PartialTree Q) : Finset (TreePath Q) :=
  let _ := Classical.decEq (TreePath Q); T.leaves \ T.fathomed
lemma unfathomedLeaves_def (T : PartialTree Q) : T.unfathomedLeaves =
    let _ := Classical.decEq (TreePath Q); T.leaves \ T.fathomed := by rw [unfathomedLeaves]
@[grind =] theorem mem_unfathomedLeaves_iff {T : PartialTree Q} {u : TreePath Q} :
    u ∈ T.unfathomedLeaves ↔ u ∈ T.leaves ∧ u ∉ T.fathomed := by
  let _ := Classical.decEq (TreePath Q); rw [unfathomedLeaves_def, Finset.mem_sdiff]
theorem unfathomedLeaves_subset_leaves (T : PartialTree Q) : T.unfathomedLeaves ⊆ T.leaves :=
  fun _ hu ↦ (mem_unfathomedLeaves_iff.mp hu).1
theorem unfathomedLeaves_subset_nodes (T : PartialTree Q) : T.unfathomedLeaves ⊆ T.nodes :=
  T.unfathomedLeaves_subset_leaves.trans T.leaves_subset

@[simp, grind =] theorem unfathomedLeaves_singleton (q : Q) :
    (singleton q).unfathomedLeaves = {TreePath.rootOnly q} := by
  ext v
  rw [mem_unfathomedLeaves_iff, mem_leaves_iff, isLeaf_iff_forall_not_snoc_mem,
    singleton_fathomed, singleton_nodes, Finset.mem_singleton]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true, and_iff_left_iff_imp]
  rintro rfl q' hq'; rw [Finset.mem_singleton] at hq'
  have hd := congr_arg TreePath.depth hq'; simp at hd

end PartialTree

namespace TreePath

/-- Converts a path `u` into the linear subtree of all its prefixes, with every strict prefix
fathomed so `u` is its unique unfathomed leaf. -/
noncomputable def toPartialTree {Q : Type*} (u : TreePath Q) : PartialTree Q :=
  let _ := Classical.decEq (TreePath Q)
  { root := u.root, nodes := u.prefixes, fathomed := u.prefixes.erase u
    root_mem := u.rootOnly_mem_prefixes
    prefix_closed := fun hv huv ↦
      TreePath.mem_prefixes_iff.mpr (TreePath.isPrefix_trans huv (TreePath.mem_prefixes_iff.mp hv))
    fathomed_subset := Finset.erase_subset u u.prefixes }
private lemma toPartialTree_def {Q : Type*} (u : TreePath Q) :
    u.toPartialTree =
      let _ := Classical.decEq (TreePath Q)
      { root := u.root, nodes := u.prefixes, fathomed := u.prefixes.erase u
        root_mem := u.rootOnly_mem_prefixes
        prefix_closed := fun hv huv ↦ TreePath.mem_prefixes_iff.mpr
          (TreePath.isPrefix_trans huv (TreePath.mem_prefixes_iff.mp hv))
        fathomed_subset := Finset.erase_subset u u.prefixes } := rfl
@[simp, grind =] theorem toPartialTree_root {Q : Type*} (u : TreePath Q) :
    u.toPartialTree.root = u.root := by rw [toPartialTree_def]
@[simp, grind =] theorem toPartialTree_nodes {Q : Type*} (u : TreePath Q) :
    u.toPartialTree.nodes = u.prefixes := by rw [toPartialTree_def]
@[grind =]
theorem mem_toPartialTree_fathomed_iff {Q : Type*} {u v : TreePath Q} :
    v ∈ u.toPartialTree.fathomed ↔ v.IsPrefix u ∧ v ≠ u := by
  let _ := Classical.decEq (TreePath Q); rw [TreePath.toPartialTree_def]
  simp [Finset.mem_erase, and_comm]

end TreePath

namespace PartialTree

variable {Q : Type*}

@[simp, grind =] theorem unfathomedLeaves_toPartialTree (u : TreePath Q) :
    u.toPartialTree.unfathomedLeaves = {u} := by
  ext v
  rw [mem_unfathomedLeaves_iff, mem_leaves_iff, isLeaf_iff_forall_not_snoc_mem,
    TreePath.toPartialTree_nodes, TreePath.mem_prefixes_iff,
    TreePath.mem_toPartialTree_fathomed_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hv, _⟩, hnot⟩; by_contra hne; exact hnot ⟨hv, hne⟩
  · rintro rfl; refine ⟨⟨TreePath.isPrefix_refl _, fun q hmem ↦ ?_⟩, fun h ↦ h.2 rfl⟩
    have hd := TreePath.depth_le_of_isPrefix (TreePath.mem_prefixes_iff.mp hmem); simp at hd

theorem mem_unfathomedLeaves_toPartialTree_iff {u v : TreePath Q} :
    v ∈ u.toPartialTree.unfathomedLeaves ↔ v = u := by
  rw [unfathomedLeaves_toPartialTree, Finset.mem_singleton]

/-- The path subtree from the root of `T` to `u`, equal to `u.toPartialTree` when `u ∈ T.nodes`. -/
noncomputable def pathSubtree (T : PartialTree Q) (u : TreePath Q) : PartialTree Q :=
  let _ := Classical.propDecidable; if u ∈ T.nodes then u.toPartialTree else singleton T.root
lemma pathSubtree_def (T : PartialTree Q) (u : TreePath Q) :
    T.pathSubtree u =
      let _ := Classical.propDecidable
      if u ∈ T.nodes then u.toPartialTree else singleton T.root := by rw [pathSubtree]
@[simp, grind =] theorem pathSubtree_eq_toPartialTree {T : PartialTree Q} {u : TreePath Q}
    (hu : u ∈ T.nodes) : T.pathSubtree u = u.toPartialTree := by
  let _ := Classical.propDecidable; simp [pathSubtree_def, hu]
theorem pathSubtree_nodes_subset {T : PartialTree Q} {u : TreePath Q}
    (hu : u ∈ T.nodes) : (T.pathSubtree u).nodes ⊆ T.nodes := by
  rw [pathSubtree_eq_toPartialTree hu, TreePath.toPartialTree_nodes]
  exact fun v hv ↦ T.prefix_closed hu (TreePath.mem_prefixes_iff.mp hv)

/-- Marks `u` as fathomed in `T`. -/
noncomputable def fathomNode (T : PartialTree Q) (u : TreePath Q) : PartialTree Q :=
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  { root := T.root, nodes := T.nodes
    fathomed := if u ∈ T.nodes then insert u T.fathomed else T.fathomed
    root_mem := T.root_mem, prefix_closed := T.prefix_closed
    fathomed_subset := by
      split_ifs with hu
      · exact Finset.insert_subset hu T.fathomed_subset
      · exact T.fathomed_subset }
private lemma fathomNode_def (T : PartialTree Q) (u : TreePath Q) :
    T.fathomNode u =
      let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
      { root := T.root, nodes := T.nodes
        fathomed := if u ∈ T.nodes then insert u T.fathomed else T.fathomed
        root_mem := T.root_mem, prefix_closed := T.prefix_closed
        fathomed_subset := (T.fathomNode u).fathomed_subset } := rfl
@[simp, grind =] theorem root_fathomNode (T : PartialTree Q) (u : TreePath Q) :
    (T.fathomNode u).root = T.root := by rw [fathomNode_def]
@[simp, grind =] theorem nodes_fathomNode (T : PartialTree Q) (u : TreePath Q) :
    (T.fathomNode u).nodes = T.nodes := by rw [fathomNode_def]
@[grind =] theorem mem_fathomed_fathomNode_iff {T : PartialTree Q} {u v : TreePath Q} :
    v ∈ (T.fathomNode u).fathomed ↔ (u ∈ T.nodes ∧ v = u) ∨ v ∈ T.fathomed := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  rw [fathomNode_def]; dsimp only; split_ifs with hu <;> simp [hu]
theorem card_fathomed_fathomNode_of_notMem {T : PartialTree Q} {u : TreePath Q}
    (huL : u ∈ T.nodes) (huF : u ∉ T.fathomed) :
    (T.fathomNode u).fathomed.card = T.fathomed.card + 1 := by
  let _ := Classical.decEq (TreePath Q)
  have hsub : insert u T.fathomed ⊆ (T.fathomNode u).fathomed := fun v hv ↦
    mem_fathomed_fathomNode_iff.mpr ((Finset.mem_insert.mp hv).imp (fun h ↦ ⟨huL, h⟩) id)
  have hsup : (T.fathomNode u).fathomed ⊆ insert u T.fathomed := fun v hv ↦
    Finset.mem_insert.mpr ((mem_fathomed_fathomNode_iff.mp hv).imp (fun h ↦ h.2) id)
  rw [Finset.Subset.antisymm hsup hsub, Finset.card_insert_of_notMem huF]
@[simp, grind =] theorem leaves_fathomNode (T : PartialTree Q) (u : TreePath Q) :
    (T.fathomNode u).leaves = T.leaves := by
  ext v; simp [mem_leaves_iff, isLeaf_def, childrenOf_def]
theorem mem_unfathomedLeaves_fathomNode_iff {T : PartialTree Q}
    {u v : TreePath Q} :
    v ∈ (T.fathomNode u).unfathomedLeaves ↔ v ∈ T.unfathomedLeaves ∧ v ≠ u := by
  rw [mem_unfathomedLeaves_iff, leaves_fathomNode, mem_fathomed_fathomNode_iff,
    mem_unfathomedLeaves_iff]
  constructor
  · rintro ⟨hvL, hnot⟩
    refine ⟨⟨hvL, fun hvF ↦ hnot (Or.inr hvF)⟩, fun h ↦ ?_⟩
    subst h; exact hnot (Or.inl ⟨T.leaves_subset hvL, rfl⟩)
  · rintro ⟨⟨hvL, hvF⟩, hne⟩; exact ⟨hvL, fun h ↦ h.elim (fun h' ↦ hne h'.2) hvF⟩

/-- Adds all children `u.snoc c` for `c ∈ cs` to `T` when `u ∈ T.nodes`. -/
noncomputable def expandNode (T : PartialTree Q) (u : TreePath Q) (cs : List Q) :
    PartialTree Q :=
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  { root := T.root, fathomed := T.fathomed
    nodes := if u ∈ T.nodes then T.nodes ∪ (cs.map u.snoc).toFinset else T.nodes
    root_mem := by split_ifs <;> [exact Finset.mem_union_left _ T.root_mem; exact T.root_mem]
    prefix_closed := by
      intro w v hv hwv; split_ifs at hv ⊢ with hu
      · rcases Finset.mem_union.mp hv with hvT | hvc
        · exact Finset.mem_union_left _ (T.prefix_closed hvT hwv)
        · rw [List.mem_toFinset, List.mem_map] at hvc; obtain ⟨c, hc, rfl⟩ := hvc
          rcases TreePath.isPrefix_snoc_iff.mp hwv with hwu | rfl
          · exact Finset.mem_union_left _ (T.prefix_closed hu hwu)
          · exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
      · exact T.prefix_closed hv hwv
    fathomed_subset := by
      split_ifs
      · exact T.fathomed_subset.trans Finset.subset_union_left
      · exact T.fathomed_subset }
@[simp, grind =] theorem root_expandNode (T : PartialTree Q) (u : TreePath Q) (cs : List Q) :
    (T.expandNode u cs).root = T.root := by rw [expandNode]
@[simp, grind =] theorem fathomed_expandNode (T : PartialTree Q) (u : TreePath Q) (cs : List Q) :
    (T.expandNode u cs).fathomed = T.fathomed := by rw [expandNode]
theorem nodes_expandNode (T : PartialTree Q) (u : TreePath Q) (cs : List Q) :
    (T.expandNode u cs).nodes =
      let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
      if u ∈ T.nodes then T.nodes ∪ (cs.map u.snoc).toFinset else T.nodes := by rw [expandNode]
@[grind =] theorem mem_nodes_expandNode_iff {T : PartialTree Q} {u : TreePath Q}
    {cs : List Q} {v : TreePath Q} : v ∈ (T.expandNode u cs).nodes ↔
      v ∈ T.nodes ∨ (u ∈ T.nodes ∧ ∃ c ∈ cs, v = u.snoc c) := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  rw [nodes_expandNode]; split_ifs with hu
  · rw [Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨c, hc, hq⟩ ↦ Or.inr ⟨hu, c, hc, hq.symm⟩,
      fun h ↦ h.elim Or.inl fun ⟨_, c, hc, hq⟩ ↦ Or.inr ⟨c, hc, hq.symm⟩⟩
  · exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ False.elim (hu h'.1)⟩
theorem nodes_subset_expandNode (T : PartialTree Q) (u : TreePath Q) (cs : List Q) :
    T.nodes ⊆ (T.expandNode u cs).nodes :=
  fun _ hv ↦ (mem_nodes_expandNode_iff (T := T) (u := u)).mpr (Or.inl hv)
theorem depth_le_of_expandNode {T : PartialTree Q} {u : TreePath Q} {cs : List Q} {Δ : ℕ}
    (hT : ∀ v ∈ T.nodes, v.depth ≤ Δ) (hu : u.depth + 1 ≤ Δ) :
    ∀ v ∈ (T.expandNode u cs).nodes, v.depth ≤ Δ := by
  intro v hv; rcases mem_nodes_expandNode_iff.mp hv with hvT | ⟨_, c, _, rfl⟩
  · exact hT v hvT
  · simpa using hu
theorem childrenOf_expandNode_of_ne {T : PartialTree Q} {u w : TreePath Q}
    (hne : w ≠ u) (cs : List Q) : (T.expandNode u cs).childrenOf w = T.childrenOf w := by
  ext v; simp only [mem_childrenOf_iff, mem_nodes_expandNode_iff]
  constructor
  · rintro ⟨hv | ⟨_, c, _, rfl⟩, q, hq⟩
    · exact ⟨hv, q, hq⟩
    · exact False.elim (hne (TreePath.snoc_inj_iff.mp hq.symm).1)
  · rintro ⟨hv, q, hq⟩; exact ⟨Or.inl hv, q, hq⟩
theorem childrenOf_expandNode_of_isLeaf {T : PartialTree Q} {u : TreePath Q}
    (hu : T.isLeaf u) (cs : List Q) :
    (T.expandNode u cs).childrenOf u =
      let _ := Classical.decEq (TreePath Q)
      (cs.map u.snoc).toFinset := by
  let _ := Classical.decEq (TreePath Q)
  ext v; rw [mem_childrenOf_iff, mem_nodes_expandNode_iff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hv | ⟨_, c, hc, rfl⟩, q, hq⟩
    · exact False.elim ((isLeaf_iff_forall_not_snoc_mem.mp hu).2 q (hq ▸ hv))
    · exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨Or.inr ⟨hu.1, c, hc, rfl⟩, c, rfl⟩

/-- Restricts `T` to nodes of depth at most `d`. -/
noncomputable def truncate (T : PartialTree Q) (d : ℕ) : PartialTree Q :=
  let _ := Classical.propDecidable
  { root := T.root
    nodes := T.nodes.filter fun u ↦ u.depth ≤ d
    fathomed := T.fathomed.filter fun u ↦ u.depth ≤ d
    root_mem := Finset.mem_filter.mpr ⟨T.root_mem, by simp⟩
    prefix_closed := fun hv huv ↦ Finset.mem_filter.mpr
      ⟨T.prefix_closed (Finset.mem_filter.mp hv).1 huv,
        (TreePath.depth_le_of_isPrefix huv).trans (Finset.mem_filter.mp hv).2⟩
    fathomed_subset := Finset.filter_subset_filter _ T.fathomed_subset }
private lemma truncate_def (T : PartialTree Q) (d : ℕ) :
    T.truncate d =
      let _ := Classical.propDecidable
      { root := T.root, nodes := T.nodes.filter fun u ↦ u.depth ≤ d
        fathomed := T.fathomed.filter fun u ↦ u.depth ≤ d
        root_mem := Finset.mem_filter.mpr ⟨T.root_mem, by simp⟩
        prefix_closed := (T.truncate d).prefix_closed
        fathomed_subset := (T.truncate d).fathomed_subset } := rfl
@[simp, grind =] theorem root_truncate (T : PartialTree Q) (d : ℕ) :
    (T.truncate d).root = T.root := by rw [truncate_def]
@[grind =] theorem mem_nodes_truncate_iff {T : PartialTree Q} {d : ℕ} {u : TreePath Q} :
    u ∈ (T.truncate d).nodes ↔ u ∈ T.nodes ∧ u.depth ≤ d := by
  let _ := Classical.propDecidable; rw [truncate_def]; exact Finset.mem_filter
@[grind =] theorem mem_fathomed_truncate_iff {T : PartialTree Q} {d : ℕ} {u : TreePath Q} :
    u ∈ (T.truncate d).fathomed ↔ u ∈ T.fathomed ∧ u.depth ≤ d := by
  let _ := Classical.propDecidable; rw [truncate_def]; exact Finset.mem_filter

end PartialTree

/-! ### 3. Path-Wise Functions, Search Engines, and Linear Score Combinations -/

/-- A function on tree-path pairs is path-wise if its value at any leaf `u` of `T` depends
only on the path subtree `T.pathSubtree u`. -/
@[expose] def IsPathWiseLeafFn {Q α : Type*} (f : PartialTree Q → TreePath Q → α) : Prop :=
  ∀ T u, u ∈ T.leaves → f T u = f (T.pathSubtree u) u
lemma isPathWiseLeafFn_def {Q α : Type*} (f : PartialTree Q → TreePath Q → α) :
    IsPathWiseLeafFn f ↔ ∀ T u, u ∈ T.leaves → f T u = f (T.pathSubtree u) u := Iff.rfl

/-- A function on tree-path-action triples is path-wise if for every action `a`, its value at
any leaf `u` of `T` depends only on `T.pathSubtree u`. -/
@[expose] def IsPathWiseActionFn {Q A α : Type*} (g : PartialTree Q → TreePath Q → A → α) : Prop :=
  ∀ T u a, u ∈ T.leaves → g T u a = g (T.pathSubtree u) u a
lemma isPathWiseActionFn_def {Q A α : Type*} (g : PartialTree Q → TreePath Q → A → α) :
    IsPathWiseActionFn g ↔ ∀ T u a, u ∈ T.leaves → g T u a = g (T.pathSubtree u) u a :=
  ⟨fun h T u a hu ↦ h T u a hu, fun h T u a hu ↦ h T u a hu⟩

theorem IsPathWiseLeafFn.eq_of_mem_leaves {Q α : Type*} {f : PartialTree Q → TreePath Q → α}
    (hf : IsPathWiseLeafFn f) {T : PartialTree Q} {u : TreePath Q} (hu : u ∈ T.leaves) :
    f T u = f u.toPartialTree u := by
  rw [hf T u hu, PartialTree.pathSubtree_eq_toPartialTree (T.leaves_subset hu)]
theorem IsPathWiseLeafFn.eq_on_leaves {Q α : Type*} {f : PartialTree Q → TreePath Q → α}
    (hf : IsPathWiseLeafFn f) {T₁ T₂ : PartialTree Q} {u : TreePath Q}
    (hu₁ : u ∈ T₁.leaves) (hu₂ : u ∈ T₂.leaves) : f T₁ u = f T₂ u :=
  (hf.eq_of_mem_leaves hu₁).trans (hf.eq_of_mem_leaves hu₂).symm
theorem IsPathWiseActionFn.eq_of_mem_leaves {Q A α : Type*}
    {g : PartialTree Q → TreePath Q → A → α} (hg : IsPathWiseActionFn g)
    {T : PartialTree Q} {u : TreePath Q} (hu : u ∈ T.leaves) (a : A) :
    g T u a = g u.toPartialTree u a := by
  rw [hg T u a hu, PartialTree.pathSubtree_eq_toPartialTree (T.leaves_subset hu)]
theorem IsPathWiseActionFn.eq_on_leaves {Q A α : Type*}
    {g : PartialTree Q → TreePath Q → A → α} (hg : IsPathWiseActionFn g)
    {T₁ T₂ : PartialTree Q} {u : TreePath Q}
    (hu₁ : u ∈ T₁.leaves) (hu₂ : u ∈ T₂.leaves) (a : A) : g T₁ u a = g T₂ u a :=
  (hg.eq_of_mem_leaves hu₁ a).trans (hg.eq_of_mem_leaves hu₂ a).symm

/-- Single-action tree search engine specifying available actions, child expansion, and
fathoming checks. -/
@[ext] structure TreeSearchEngine (Q A : Type*) where
  /-- Available actions at `(T, u)`. -/ actions : PartialTree Q → TreePath Q → Finset A
  /-- Child states under `a`. -/ children : PartialTree Q → TreePath Q → A → List Q
  /-- Fathoming check. -/ fathom : PartialTree Q → TreePath Q → Option A → Bool

/-- A tree search engine is path-wise when both `actions` and `children` are path-wise. -/
@[expose] def IsPathWiseEngine {Q A : Type*} (engine : TreeSearchEngine Q A) : Prop :=
  IsPathWiseLeafFn engine.actions ∧ IsPathWiseActionFn engine.children
lemma isPathWiseEngine_def {Q A : Type*} (engine : TreeSearchEngine Q A) :
    IsPathWiseEngine engine ↔
      IsPathWiseLeafFn engine.actions ∧ IsPathWiseActionFn engine.children :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Convex-combination node-selection score `λ * n₁(T, u) + (1 - λ) * n₂(T, u)`. -/
def combNodeScore {Q : Type*} (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (lam : ℝ) (T : PartialTree Q) (u : TreePath Q) : ℝ := lam * n₁ T u + (1 - lam) * n₂ T u
lemma combNodeScore_def {Q : Type*} (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (lam : ℝ) (T : PartialTree Q) (u : TreePath Q) :
    combNodeScore n₁ n₂ lam T u = lam * n₁ T u + (1 - lam) * n₂ T u := by
  cases T; cases u; rw [combNodeScore]
@[simp, grind =] theorem combNodeScore_apply {Q : Type*} (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (lam : ℝ) (T : PartialTree Q) (u : TreePath Q) :
    combNodeScore n₁ n₂ lam T u = lam * n₁ T u + (1 - lam) * n₂ T u := by rw [combNodeScore_def]

/-- Convex-combination action-selection score `μ * a₁(T, u, act) + (1 - μ) * a₂(T, u, act)`. -/
def combActionScore {Q A : Type*} (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (mu : ℝ)
    (T : PartialTree Q) (u : TreePath Q) (act : A) : ℝ := mu * a₁ T u act + (1 - mu) * a₂ T u act
lemma combActionScore_def {Q A : Type*} (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (mu : ℝ)
    (T : PartialTree Q) (u : TreePath Q) (act : A) :
    combActionScore a₁ a₂ mu T u act = mu * a₁ T u act + (1 - mu) * a₂ T u act := by
  cases T; cases u; rw [combActionScore]
@[simp, grind =] theorem combActionScore_apply {Q A : Type*}
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (mu : ℝ) (T : PartialTree Q) (u : TreePath Q)
    (act : A) : combActionScore a₁ a₂ mu T u act = mu * a₁ T u act + (1 - mu) * a₂ T u act := by
  rw [combActionScore_def]

theorem IsPathWiseLeafFn.combNodeScore {Q : Type*} {n₁ n₂ : PartialTree Q → TreePath Q → ℝ}
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂) (lam : ℝ) :
    IsPathWiseLeafFn (combNodeScore n₁ n₂ lam) := fun T u hu ↦ by
  simp only [combNodeScore_apply, hn₁ T u hu, hn₂ T u hu]
theorem IsPathWiseActionFn.combActionScore {Q A : Type*}
    {a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ}
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) (mu : ℝ) :
    IsPathWiseActionFn (combActionScore a₁ a₂ mu) := fun T u act hu ↦ by
  simp only [combActionScore_apply, ha₁ T u act hu, ha₂ T u act hu]

/-- Auxiliary search engine obtained by suppressing all external `fathom` checks. -/
@[expose] def suppressFathom {Q A : Type*} (engine : TreeSearchEngine Q A) :
    TreeSearchEngine Q A where
  actions := engine.actions; children := engine.children; fathom := fun _ _ _ ↦ false
lemma suppressFathom_def {Q A : Type*} (engine : TreeSearchEngine Q A) :
    suppressFathom engine = ⟨engine.actions, engine.children, fun _ _ _ ↦ false⟩ := rfl
@[simp, grind =] theorem suppressFathom_actions {Q A : Type*} (engine : TreeSearchEngine Q A) :
    (suppressFathom engine).actions = engine.actions := by rw [suppressFathom_def]
@[simp, grind =] theorem suppressFathom_children {Q A : Type*} (engine : TreeSearchEngine Q A) :
    (suppressFathom engine).children = engine.children := by rw [suppressFathom_def]
@[simp, grind =] theorem suppressFathom_fathom {Q A : Type*} (engine : TreeSearchEngine Q A) :
    (suppressFathom engine).fathom = fun _ _ _ ↦ false := by rw [suppressFathom_def]
theorem isPathWiseEngine_suppressFathom {Q A : Type*} {engine : TreeSearchEngine Q A}
    (h : IsPathWiseEngine engine) : IsPathWiseEngine (suppressFathom engine) := h

/-! ### 4. Multi-Action Tree Search Engine and Termination / Size Bounds -/

/-- Multi-action tree search engine with `d` simultaneous action types at each node. -/
@[ext] structure MultiActionSearchEngine (Q A : Type*) (d : ℕ) where
  /-- Available actions of type `i`. -/ actions : Fin d → PartialTree Q → TreePath Q → Finset A
  /-- Child states under `a`. -/ children : PartialTree Q → TreePath Q → (Fin d → A) → List Q
  /-- Fathoming check. -/ fathom : PartialTree Q → TreePath Q → Option (Fin d → A) → Bool

/-- A multi-action engine is path-wise when every `actions i` and `children` are path-wise. -/
@[expose] def IsPathWiseMultiEngine {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) : Prop :=
  (∀ i : Fin d, IsPathWiseLeafFn (engine.actions i)) ∧ IsPathWiseActionFn engine.children
lemma isPathWiseMultiEngine_def {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) : IsPathWiseMultiEngine engine ↔
      (∀ i : Fin d, IsPathWiseLeafFn (engine.actions i)) ∧
        IsPathWiseActionFn engine.children :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Suppresses all external `fathom` checks on a multi-action tree search engine. -/
@[expose] def suppressMultiFathom {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) : MultiActionSearchEngine Q A d where
  actions := engine.actions; children := engine.children; fathom := fun _ _ _ ↦ false
lemma suppressMultiFathom_def {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) :
    suppressMultiFathom engine = ⟨engine.actions, engine.children, fun _ _ _ ↦ false⟩ := rfl
@[simp, grind =] theorem suppressMultiFathom_actions {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) :
    (suppressMultiFathom engine).actions = engine.actions := by rw [suppressMultiFathom_def]
@[simp, grind =] theorem suppressMultiFathom_children {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) :
    (suppressMultiFathom engine).children = engine.children := by rw [suppressMultiFathom_def]
@[simp, grind =] theorem suppressMultiFathom_fathom {Q A : Type*} {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) :
    (suppressMultiFathom engine).fathom = fun _ _ _ ↦ false := by rw [suppressMultiFathom_def]
theorem isPathWiseMultiEngine_suppressMultiFathom {Q A : Type*} {d : ℕ}
    {engine : MultiActionSearchEngine Q A d} (h : IsPathWiseMultiEngine engine) :
    IsPathWiseMultiEngine (suppressMultiFathom engine) := h

/-- Embeds a single-action `TreeSearchEngine` as a `d = 1` `MultiActionSearchEngine`. -/
@[expose] def toMultiAction {Q A : Type*} (engine : TreeSearchEngine Q A) :
    MultiActionSearchEngine Q A 1 where
  actions := fun _ ↦ engine.actions; children := fun T u a ↦ engine.children T u (a 0)
  fathom := fun T u oa ↦ engine.fathom T u (oa.map fun a ↦ a 0)
lemma toMultiAction_def {Q A : Type*} (engine : TreeSearchEngine Q A) :
    toMultiAction engine =
      ⟨fun _ ↦ engine.actions, fun T u a ↦ engine.children T u (a 0),
        fun T u oa ↦ engine.fathom T u (oa.map fun a ↦ a 0)⟩ := rfl
@[simp, grind =] theorem toMultiAction_actions {Q A : Type*} (engine : TreeSearchEngine Q A)
    (i : Fin 1) : (toMultiAction engine).actions i = engine.actions := by rw [toMultiAction_def]
@[simp, grind =] theorem toMultiAction_children {Q A : Type*} (engine : TreeSearchEngine Q A)
    (T : PartialTree Q) (u : TreePath Q) (a : Fin 1 → A) :
    (toMultiAction engine).children T u a = engine.children T u (a 0) := by rw [toMultiAction_def]
@[simp, grind =] theorem toMultiAction_fathom {Q A : Type*} (engine : TreeSearchEngine Q A)
    (T : PartialTree Q) (u : TreePath Q) (oa : Option (Fin 1 → A)) :
    (toMultiAction engine).fathom T u oa = engine.fathom T u (oa.map fun a ↦ a 0) := by
  rw [toMultiAction_def]
theorem suppressMultiFathom_toMultiAction {Q A : Type*} (engine : TreeSearchEngine Q A) :
    suppressMultiFathom (toMultiAction engine) = toMultiAction (suppressFathom engine) := by
  ext <;> simp [suppressMultiFathom_def, toMultiAction_def engine, suppressFathom_def engine]
theorem isPathWiseMultiEngine_toMultiAction_iff {Q A : Type*} {engine : TreeSearchEngine Q A} :
    IsPathWiseMultiEngine (toMultiAction engine) ↔ IsPathWiseEngine engine := by
  rw [isPathWiseMultiEngine_def, isPathWiseEngine_def]
  exact and_congr ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    ⟨fun h T u a hu ↦ h T u (fun _ ↦ a) hu, fun h T u a hu ↦ h T u (a 0) hu⟩

section MultiSearch

variable {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
  (engine : MultiActionSearchEngine Q A d)
  (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
  (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
  (lam : ℝ) (mu : Fin d → ℝ)

/-- One iteration of multi-action tree search with depth limit `Δ`. -/
noncomputable def multiTreeSearchStep (Δ : ℕ) (T : PartialTree Q) : PartialTree Q :=
  if hU : T.unfathomedLeaves.Nonempty then
    let u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
    if u.depth = Δ || engine.fathom T u none then T.fathomNode u
    else if hA : ∀ i : Fin d, (engine.actions i T u).Nonempty then
      let a : Fin d → A := fun i ↦
        selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
      if engine.fathom T u (some a) || (engine.children T u a).isEmpty then T.fathomNode u
      else T.expandNode u (engine.children T u a)
    else T.fathomNode u
  else T

lemma multiTreeSearchStep_def (Δ : ℕ) (T : PartialTree Q) :
    multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T =
      if hU : T.unfathomedLeaves.Nonempty then
        let u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
        if u.depth = Δ || engine.fathom T u none then T.fathomNode u
        else if hA : ∀ i : Fin d, (engine.actions i T u).Nonempty then
          let a : Fin d → A := fun i ↦
            selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
          if engine.fathom T u (some a) || (engine.children T u a).isEmpty then T.fathomNode u
          else T.expandNode u (engine.children T u a)
        else T.fathomNode u
      else T := by rw [multiTreeSearchStep]

@[simp, grind =] theorem multiTreeSearchStep_of_unfathomedLeaves_eq_empty (Δ : ℕ)
    {T : PartialTree Q} (hT : T.unfathomedLeaves = ∅) :
    multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T := by
  have hnot : ¬ T.unfathomedLeaves.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hT
  simp [multiTreeSearchStep_def, hnot]

theorem multiTreeSearchStep_cases (Δ : ℕ) (T : PartialTree Q) :
    (T.unfathomedLeaves = ∅ ∧ multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T) ∨
      (∃ u ∈ T.unfathomedLeaves,
        multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T.fathomNode u) ∨
      (∃ u ∈ T.unfathomedLeaves, ∃ hA : ∀ i : Fin d, (engine.actions i T u).Nonempty,
        let a : Fin d → A := fun i ↦
          selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
        u.depth ≠ Δ ∧ engine.fathom T u none = false ∧
        engine.fathom T u (some a) = false ∧ engine.children T u a ≠ [] ∧
        multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T =
          T.expandNode u (engine.children T u a)) := by
  rw [multiTreeSearchStep_def]
  by_cases hU : T.unfathomedLeaves.Nonempty
  · rw [dite_eq_left_of_eq_true (h := eq_true hU)]
    set u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
    have hu : u ∈ T.unfathomedLeaves := selectLinearMax_mem _ _ _ hU lam
    by_cases h1 : (u.depth = Δ || engine.fathom T u none) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true h1)]; exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · rw [ite_eq_right_of_eq_false (h := eq_false h1)]
      have h1' : u.depth ≠ Δ ∧ engine.fathom T u none = false := by
        simpa [Bool.or_eq_true] using h1
      by_cases hA : ∀ i : Fin d, (engine.actions i T u).Nonempty
      · rw [dite_eq_left_of_eq_true (h := eq_true hA)]
        set a : Fin d → A := fun i ↦
          selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
        by_cases h2 : (engine.fathom T u (some a) || (engine.children T u a).isEmpty) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true h2)]; exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
        · rw [ite_eq_right_of_eq_false (h := eq_false h2)]
          have h2' : engine.fathom T u (some a) = false ∧ engine.children T u a ≠ [] := by
            simpa [Bool.or_eq_true, List.isEmpty_iff] using h2
          exact Or.inr (Or.inr ⟨u, hu, hA, h1'.1, h1'.2, h2'.1, h2'.2, rfl⟩)
      · rw [dite_eq_right_of_eq_false (h := eq_false hA)]; exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
  · rw [dite_eq_right_of_eq_false (h := eq_false hU)]
    exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hU, rfl⟩

theorem root_multiTreeSearchStep (Δ : ℕ) (T : PartialTree Q) :
    (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T).root = T.root := by
  rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
    ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, _, _, _, _, _, _, h⟩ <;> rw [h] <;> simp

theorem nodes_subset_multiTreeSearchStep (Δ : ℕ) (T : PartialTree Q) :
    T.nodes ⊆ (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T).nodes := by
  rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
    ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, _, _, _, _, _, _, h⟩
  · rw [h]
  · rw [h, PartialTree.nodes_fathomNode]
  · rw [h]; exact T.nodes_subset_expandNode _ _

theorem fathomed_subset_multiTreeSearchStep (Δ : ℕ) (T : PartialTree Q) :
    T.fathomed ⊆ (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T).fathomed := by
  rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
    ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, _, _, _, _, _, _, h⟩
  · rw [h]
  · rw [h]; exact fun _ hv ↦ PartialTree.mem_fathomed_fathomNode_iff.mpr (Or.inr hv)
  · rw [h, PartialTree.fathomed_expandNode]

private theorem nodes_monotone_iterate_multi (Δ : ℕ) (T₀ : PartialTree Q) {m n : ℕ} (hmn : m ≤ n) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] T₀).nodes ⊆
      ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] T₀).nodes := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nodes_subset_multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ _)

private theorem depth_le_iterate_multi (root : Q) (Δ n : ℕ) :
    ∀ u ∈ ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).nodes, u.depth ≤ Δ := by
  induction n with
  | zero =>
    intro u hu; simp only [Function.iterate_zero_apply, PartialTree.singleton_nodes,
      Finset.mem_singleton] at hu; subst hu; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, hu, _, hne, _, _, _, h⟩
    · rw [h]; exact ih
    · rw [h, PartialTree.nodes_fathomNode]; exact ih
    · rw [h]; exact PartialTree.depth_le_of_expandNode ih
        (Nat.lt_of_le_of_ne (ih u (T.unfathomedLeaves_subset_nodes hu)) hne)

private theorem root_eq_iterate_multi (root : Q) (Δ n : ℕ) :
    ∀ u ∈ ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).nodes, u.root = root := by
  induction n with
  | zero =>
    intro u hu; simp only [Function.iterate_zero_apply, PartialTree.singleton_nodes,
      Finset.mem_singleton] at hu; subst hu; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, hu, _, _, _, _, _, h⟩
    · rw [h]; exact ih
    · rw [h, PartialTree.nodes_fathomNode]; exact ih
    · rw [h]; intro v hv
      rcases PartialTree.mem_nodes_expandNode_iff.mp hv with hvT | ⟨_, c, _, rfl⟩
      · exact ih v hvT
      · exact ih u (T.unfathomedLeaves_subset_nodes hu)

private lemma potential_lt_of_unfathomedLeaves_nonempty (Δ : ℕ) {T : PartialTree Q}
    (hU : T.unfathomedLeaves.Nonempty) :
    T.nodes.card + T.fathomed.card + 1 ≤
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T).nodes.card +
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T).fathomed.card := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
    ⟨hemp, _⟩ | ⟨u, hu, h⟩ | ⟨u, hu, hA, _, _, _, hcs, h⟩
  · exact False.elim (hU.ne_empty hemp)
  · rw [h, PartialTree.nodes_fathomNode]
    obtain ⟨huL, huF⟩ := PartialTree.mem_unfathomedLeaves_iff.mp hu
    rw [PartialTree.card_fathomed_fathomNode_of_notMem (T.leaves_subset huL) huF]
    exact Nat.le_refl _
  · rw [h, PartialTree.fathomed_expandNode]
    obtain ⟨huL, _⟩ := PartialTree.mem_unfathomedLeaves_iff.mp hu
    set a : Fin d → A := fun i ↦
      selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
    let c := (engine.children T u a).head hcs
    have hnot : u.snoc c ∉ T.nodes :=
      (PartialTree.isLeaf_iff_forall_not_snoc_mem.mp (PartialTree.mem_leaves_iff.mp huL)).2 c
    have hmem : u.snoc c ∈ (T.expandNode u (engine.children T u a)).nodes :=
      PartialTree.mem_nodes_expandNode_iff.mpr
        (Or.inr ⟨T.leaves_subset huL, c, List.head_mem hcs, rfl⟩)
    have hcard : T.nodes.card + 1 ≤ (T.expandNode u (engine.children T u a)).nodes.card :=
      Finset.card_lt_card
        (Finset.ssubset_iff_of_subset (T.nodes_subset_expandNode _ _) |>.mpr ⟨u.snoc c, hmem, hnot⟩)
    calc T.nodes.card + T.fathomed.card + 1
        = (T.nodes.card + 1) + T.fathomed.card := Nat.add_right_comm _ _ _
      _ ≤ (T.expandNode u (engine.children T u a)).nodes.card + T.fathomed.card :=
        Nat.add_le_add_right hcard T.fathomed.card

private lemma exists_finset_nodes_depth_eq_multi (root : Q) (Δ : ℕ) :
    ∀ d₀ : ℕ, ∃ S : Finset (TreePath Q), ∀ n : ℕ,
      ∀ v ∈ ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
        (PartialTree.singleton root)).nodes, v.depth = d₀ → v ∈ S := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  let iter : ℕ → PartialTree Q := fun n ↦
    (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
  intro d₀; induction d₀ with
  | zero =>
    refine ⟨{TreePath.rootOnly root}, fun n v hv hvd ↦ Finset.mem_singleton.mpr
      (TreePath.ext (root_eq_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n v hv)
        (List.length_eq_zero_iff.mp hvd))⟩
  | succ d₀ ih =>
    obtain ⟨S, hS⟩ := ih
    let childSet : TreePath Q → Finset (TreePath Q) := fun u ↦
      if h : ∃ n : ℕ, ∃ cs : List Q, u ∈ (iter n).unfathomedLeaves ∧ cs ≠ [] ∧
          iter (n + 1) = (iter n).expandNode u cs then
        ((Classical.choose (Classical.choose_spec h)).map u.snoc).toFinset
      else ∅
    refine ⟨S.biUnion childSet, fun n v hv hvd ↦ ?_⟩
    induction n generalizing v with
    | zero =>
      simp only [Function.iterate_zero_apply, PartialTree.singleton_nodes,
        Finset.mem_singleton] at hv
      subst hv; simp at hvd
    | succ n ihn =>
      change v ∈ (iter (n + 1)).nodes at hv
      have hsucc : iter (n + 1) = multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ (iter n) :=
        Function.iterate_succ_apply' _ n _
      rw [hsucc] at hv
      rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ (iter n) with
        ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, hu, hA, _, _, _, hcs, h⟩
      · rw [h] at hv; exact ihn v hv hvd
      · rw [h, PartialTree.nodes_fathomNode] at hv; exact ihn v hv hvd
      · rw [h] at hv
        rcases PartialTree.mem_nodes_expandNode_iff.mp hv with hvT | ⟨hu_mem, c, hc, rfl⟩
        · exact ihn v hvT hvd
        · set a : Fin d → A := fun i ↦
            selectLinearMax (a₁ i (iter n) u) (a₂ i (iter n) u)
              (engine.actions i (iter n) u) (hA i) (mu i)
          have hex : ∃ m : ℕ, ∃ cs : List Q, u ∈ (iter m).unfathomedLeaves ∧ cs ≠ [] ∧
              iter (m + 1) = (iter m).expandNode u cs :=
            ⟨n, engine.children (iter n) u a, hu, hcs, hsucc.trans h⟩
          refine Finset.mem_biUnion.mpr ⟨u, hS n u hu_mem (by simpa using hvd), ?_⟩
          dsimp only [childSet]; rw [dite_eq_left_of_eq_true (h := eq_true hex)]
          let m := Classical.choose hex
          let cs' := Classical.choose (Classical.choose_spec hex)
          obtain ⟨hum, hcs', hm_eq⟩ := Classical.choose_spec (Classical.choose_spec hex)
          have hmn : m = n := by
            rcases lt_trichotomy m n with hlt | hEq | hgt
            · have hmem_m : u.snoc (cs'.head hcs') ∈ (iter (m + 1)).nodes := by
                rw [hm_eq]; exact PartialTree.mem_nodes_expandNode_iff.mpr
                  (Or.inr ⟨(iter m).unfathomedLeaves_subset_nodes hum, _, List.head_mem hcs', rfl⟩)
              exact False.elim ((PartialTree.isLeaf_iff_forall_not_snoc_mem.mp
                (PartialTree.mem_leaves_iff.mp ((iter n).unfathomedLeaves_subset_leaves hu))).2
                (cs'.head hcs') (nodes_monotone_iterate_multi engine n₁ n₂ a₁ a₂ lam mu Δ
                  (PartialTree.singleton root) (Nat.succ_le_of_lt hlt) hmem_m))
            · exact hEq
            · have hmem_n : u.snoc ((engine.children (iter n) u a).head hcs) ∈
                  (iter (n + 1)).nodes := by
                rw [hsucc, h]; exact PartialTree.mem_nodes_expandNode_iff.mpr
                  (Or.inr ⟨hu_mem, _, List.head_mem hcs, rfl⟩)
              exact False.elim ((PartialTree.isLeaf_iff_forall_not_snoc_mem.mp
                (PartialTree.mem_leaves_iff.mp ((iter m).unfathomedLeaves_subset_leaves hum))).2
                ((engine.children (iter n) u a).head hcs)
                (nodes_monotone_iterate_multi engine n₁ n₂ a₁ a₂ lam mu Δ
                  (PartialTree.singleton root) (Nat.succ_le_of_lt hgt) hmem_n))
          have hch_eq : (cs'.map u.snoc).toFinset =
              ((engine.children (iter n) u a).map u.snoc).toFinset := by
            have hm_eq' : iter (n + 1) = (iter n).expandNode u cs' := hmn ▸ hm_eq
            have h1 := PartialTree.childrenOf_expandNode_of_isLeaf
              (PartialTree.mem_leaves_iff.mp ((iter n).unfathomedLeaves_subset_leaves hu)) cs'
            have h2 := PartialTree.childrenOf_expandNode_of_isLeaf
              (PartialTree.mem_leaves_iff.mp ((iter n).unfathomedLeaves_subset_leaves hu))
              (engine.children (iter n) u a)
            rw [← hm_eq', hsucc, h, h2] at h1; exact h1.symm
          rw [hch_eq, List.mem_toFinset, List.mem_map]; exact ⟨c, hc, rfl⟩

/-- Unconditional termination of multi-action tree search: some finite iteration reaches a tree
with no unfathomed leaves. -/
theorem exists_unfathomedLeaves_eq_empty_multi (root : Q) (Δ : ℕ) :
    ∃ n : ℕ, ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).unfathomedLeaves = ∅ := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  let iter : ℕ → PartialTree Q := fun n ↦
    (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
  have hlevel := exists_finset_nodes_depth_eq_multi engine n₁ n₂ a₁ a₂ lam mu root Δ
  let V : Finset (TreePath Q) :=
    (Finset.range (Δ + 1)).biUnion fun d₀ ↦ Classical.choose (hlevel d₀)
  have hsubV : ∀ n : ℕ, (iter n).nodes ⊆ V := fun n u hu ↦ Finset.mem_biUnion.mpr
    ⟨u.depth, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (depth_le_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n u hu)),
      Classical.choose_spec (hlevel u.depth) n u hu rfl⟩
  by_contra hne; push Not at hne
  have hpot : ∀ n : ℕ, n + 1 ≤ (iter n).nodes.card + (iter n).fathomed.card := by
    intro n; induction n with
    | zero => simp [iter]
    | succ n ih =>
      dsimp only [iter]; rw [Function.iterate_succ_apply']
      exact (Nat.succ_le_succ ih).trans (potential_lt_of_unfathomedLeaves_nonempty
        engine n₁ n₂ a₁ a₂ lam mu Δ (T := iter n) (hne n))
  have hle2V : (iter (2 * V.card)).nodes.card + (iter (2 * V.card)).fathomed.card ≤ 2 * V.card := by
    have h1 := Finset.card_le_card (hsubV (2 * V.card))
    have h2 := Finset.card_le_card ((iter (2 * V.card)).fathomed_subset.trans (hsubV (2 * V.card)))
    linarith
  linarith [hpot (2 * V.card)]

/-- Executes multi-action tree search from `root` up to depth limit `Δ`. -/
noncomputable def runMultiTreeSearch (root : Q) (Δ : ℕ) : PartialTree Q :=
  let _ := Classical.decPred fun n ↦
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).unfathomedLeaves = ∅
  (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[Nat.find
    (exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ)]
    (PartialTree.singleton root)

lemma runMultiTreeSearch_def (root : Q) (Δ : ℕ) :
    runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ =
      let _ := Classical.decPred fun n ↦
        ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
          (PartialTree.singleton root)).unfathomedLeaves = ∅
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[Nat.find
        (exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ)]
        (PartialTree.singleton root) := by rw [runMultiTreeSearch]

private lemma iterate_eq_of_unfathomedLeaves_eq_empty (Δ : ℕ) {T₀ : PartialTree Q} {m n : ℕ}
    (hm : ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] T₀).unfathomedLeaves = ∅)
    (hmn : m ≤ n) :
    (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] T₀ =
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] T₀ := by
  induction hmn with
  | refl => rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply', ih,
      multiTreeSearchStep_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ hm]

theorem runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty (root : Q) (Δ n : ℕ)
    (hn : ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).unfathomedLeaves = ∅) :
    runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ =
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root) := by
  let _ := Classical.decPred fun m ↦
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
      (PartialTree.singleton root)).unfathomedLeaves = ∅
  rw [runMultiTreeSearch_def]
  set m := Nat.find (exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ)
  have hm := Nat.find_spec (exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ)
  rcases le_total m n with hmn | hnm
  · exact (iterate_eq_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ hm hmn).symm
  · exact iterate_eq_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ hn hnm

theorem exists_iterate_eq_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    ∃ n : ℕ, (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root) = runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ := by
  obtain ⟨n, hn⟩ := exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ
  exact ⟨n, (runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
    engine n₁ n₂ a₁ a₂ lam mu root Δ n hn).symm⟩

@[simp, grind =] theorem unfathomedLeaves_runMultiTreeSearch_eq_empty (root : Q) (Δ : ℕ) :
    (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).unfathomedLeaves = ∅ := by
  obtain ⟨n, hn⟩ := exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ
  rwa [runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
    engine n₁ n₂ a₁ a₂ lam mu root Δ n hn]

theorem multiTreeSearchStep_runMultiTreeSearch_eq (root : Q) (Δ : ℕ) :
    multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ
      (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) =
      runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ :=
  multiTreeSearchStep_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ
    (unfathomedLeaves_runMultiTreeSearch_eq_empty engine n₁ n₂ a₁ a₂ lam mu root Δ)

@[simp, grind =] theorem root_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).root = root := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  suffices h : ∀ m : ℕ, ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
      (PartialTree.singleton root)).root = root from hn ▸ h n
  intro m; induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', root_multiTreeSearchStep, ih]

theorem eq_root_of_mem_runMultiTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu : u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) : u.root = root := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  exact root_eq_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n u (hn.symm ▸ hu)

theorem iterate_nodes_subset_runMultiTreeSearch (root : Q) (Δ n : ℕ) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).nodes ⊆
      (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes := by
  obtain ⟨m, hm⟩ := exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam mu root Δ
  rw [runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
    engine n₁ n₂ a₁ a₂ lam mu root Δ m hm]
  rcases le_total n m with hnm | hmn
  · exact nodes_monotone_iterate_multi engine n₁ n₂ a₁ a₂ lam mu Δ _ hnm
  · rw [iterate_eq_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ hm hmn]

theorem depth_le_of_mem_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    ∀ u ∈ (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes, u.depth ≤ Δ := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  exact hn ▸ depth_le_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n

private lemma card_childrenOf_iterate_multi_le (root : Q) (Δ k : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) (n : ℕ) :
    ∀ u : TreePath Q, (((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).childrenOf u).card ≤ k := by
  induction n with
  | zero =>
    intro u
    have hemp : (PartialTree.singleton root).childrenOf u = ∅ := by
      ext v; simp only [PartialTree.mem_childrenOf_iff, PartialTree.singleton_nodes,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_exists]
      rintro rfl q hq; have hd := congr_arg TreePath.depth hq; simp at hd
    simp [hemp]
  | succ n ih =>
    intro u; rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u₀, _, h⟩ | ⟨u₀, hu₀, hA, _, _, _, _, h⟩
    · rw [h]; exact ih u
    · rw [h]
      have hch : (T.fathomNode u₀).childrenOf u = T.childrenOf u := by
        ext v; simp [PartialTree.mem_childrenOf_iff]
      rw [hch]; exact ih u
    · rw [h]
      rcases eq_or_ne u u₀ with rfl | hne
      · let _ := Classical.decEq (TreePath Q)
        set a : Fin d → A := fun i ↦
          selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
        rw [PartialTree.childrenOf_expandNode_of_isLeaf
          (PartialTree.mem_leaves_iff.mp (T.unfathomedLeaves_subset_leaves hu₀))]
        exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans (hk T u a hu₀))
      · rw [PartialTree.childrenOf_expandNode_of_ne hne]; exact ih u

private lemma card_level_iterate_multi_le (root : Q) (Δ k n : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) (j : ℕ) :
    (let _ := Classical.propDecidable
     (((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
       (PartialTree.singleton root)).nodes.filter fun u ↦ u.depth = j).card) ≤ k ^ j := by
  let _ := Classical.decEq (TreePath Q); let _ := Classical.propDecidable
  set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
  induction j with
  | zero =>
    have hsub : T.nodes.filter (fun u ↦ u.depth = 0) ⊆ {TreePath.rootOnly root} := by
      intro u hu; rw [Finset.mem_filter] at hu
      exact Finset.mem_singleton.mpr (TreePath.ext
        (root_eq_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n u hu.1)
        (List.length_eq_zero_iff.mp hu.2))
    simpa using Finset.card_le_card hsub
  | succ j ih =>
    let P := T.nodes.filter fun u ↦ u.depth = j
    have hsub : T.nodes.filter (fun v ↦ v.depth = j + 1) ⊆ P.biUnion T.childrenOf := by
      intro v hv; rw [Finset.mem_filter] at hv
      have hpos : 0 < v.depth := hv.2.symm ▸ Nat.succ_pos j
      obtain ⟨u, q, rfl, hud⟩ := TreePath.eq_snoc_of_depth_pos hpos
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr
        ⟨T.prefix_closed hv.1 (TreePath.isPrefix_snoc_self u q), Nat.succ.inj (hud.trans hv.2)⟩,
        PartialTree.snoc_mem_childrenOf_iff.mpr hv.1⟩
    calc (T.nodes.filter fun v ↦ v.depth = j + 1).card
        ≤ (P.biUnion T.childrenOf).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ P, (T.childrenOf u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ P, k := Finset.sum_le_sum fun u _ ↦
          card_childrenOf_iterate_multi_le engine n₁ n₂ a₁ a₂ lam mu root Δ k hk n u
      _ = P.card * k := by simp
      _ ≤ k ^ j * k := Nat.mul_le_mul_right k ih
      _ = k ^ (j + 1) := (pow_succ k j).symm

/-- Node-count bound for multi-action tree search when every node expansion produces at most
`k` children. -/
theorem card_nodes_runMultiTreeSearch_le (root : Q) (Δ k : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) :
    (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes.card ≤
      ∑ j ∈ Finset.range (Δ + 1), k ^ j := by
  let _ := Classical.propDecidable
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ; rw [← hn]
  set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)
  have hmaps : ∀ u ∈ T.nodes, u.depth ∈ Finset.range (Δ + 1) := fun u hu ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (depth_le_iterate_multi engine n₁ n₂ a₁ a₂ lam mu root Δ n u hu))
  have hbi : T.nodes =
      (Finset.range (Δ + 1)).biUnion (fun j ↦ T.nodes.filter fun u ↦ u.depth = j) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hu ↦ ⟨u.depth, hmaps u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
  calc T.nodes.card
      = ((Finset.range (Δ + 1)).biUnion fun j ↦ T.nodes.filter fun u ↦ u.depth = j).card :=
        congr_arg Finset.card hbi
    _ ≤ ∑ j ∈ Finset.range (Δ + 1), (T.nodes.filter fun u ↦ u.depth = j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (Δ + 1), k ^ j := Finset.sum_le_sum fun j _ ↦
        card_level_iterate_multi_le engine n₁ n₂ a₁ a₂ lam mu root Δ k n hk j

end MultiSearch

/-! ### 5. Single-Action Tree Search and Bridge to Multi-Action Search -/

section SingleSearch

variable {Q A : Type*} [LinearOrder Q] [LinearOrder A]
  (engine : TreeSearchEngine Q A)
  (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
  (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
  (lam mu : ℝ)

/-- One iteration of single-action tree search with depth limit `Δ`. -/
noncomputable def treeSearchStep (Δ : ℕ) (T : PartialTree Q) : PartialTree Q :=
  if hU : T.unfathomedLeaves.Nonempty then
    let u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
    if u.depth = Δ || engine.fathom T u none then T.fathomNode u
    else if hA : (engine.actions T u).Nonempty then
      let a := selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA mu
      if engine.fathom T u (some a) || (engine.children T u a).isEmpty then T.fathomNode u
      else T.expandNode u (engine.children T u a)
    else T.fathomNode u
  else T

lemma treeSearchStep_def (Δ : ℕ) (T : PartialTree Q) :
    treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T =
      if hU : T.unfathomedLeaves.Nonempty then
        let u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
        if u.depth = Δ || engine.fathom T u none then T.fathomNode u
        else if hA : (engine.actions T u).Nonempty then
          let a := selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA mu
          if engine.fathom T u (some a) || (engine.children T u a).isEmpty then T.fathomNode u
          else T.expandNode u (engine.children T u a)
        else T.fathomNode u
      else T := by rw [treeSearchStep]

@[simp, grind =] theorem treeSearchStep_of_unfathomedLeaves_eq_empty (Δ : ℕ) {T : PartialTree Q}
    (hT : T.unfathomedLeaves = ∅) : treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T := by
  have hnot : ¬ T.unfathomedLeaves.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hT
  simp [treeSearchStep_def, hnot]

theorem treeSearchStep_eq_multiTreeSearchStep (Δ : ℕ) (T : PartialTree Q) :
    treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T =
      multiTreeSearchStep (toMultiAction engine) n₁ n₂
        (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) Δ T := by
  rw [treeSearchStep_def, multiTreeSearchStep_def]
  by_cases hU : T.unfathomedLeaves.Nonempty
  · rw [dite_eq_left_of_eq_true (h := eq_true hU), dite_eq_left_of_eq_true (h := eq_true hU)]
    set u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
    dsimp only
    have hf0 : (toMultiAction engine).fathom T u none = engine.fathom T u none := rfl
    rw [hf0]
    by_cases h1 : (u.depth = Δ || engine.fathom T u none) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true h1), ite_eq_left_of_eq_true (h := eq_true h1)]
    · rw [ite_eq_right_of_eq_false (h := eq_false h1),
        ite_eq_right_of_eq_false (h := eq_false h1)]
      by_cases hA : (engine.actions T u).Nonempty
      · have hA' : ∀ i : Fin 1, ((toMultiAction engine).actions i T u).Nonempty := fun _ ↦ hA
        rw [dite_eq_left_of_eq_true (h := eq_true hA), dite_eq_left_of_eq_true (h := eq_true hA')]
        rfl
      · have hA' : ¬ ∀ i : Fin 1, ((toMultiAction engine).actions i T u).Nonempty :=
          fun h ↦ hA (h 0)
        rw [dite_eq_right_of_eq_false (h := eq_false hA),
          dite_eq_right_of_eq_false (h := eq_false hA')]
  · rw [dite_eq_right_of_eq_false (h := eq_false hU),
      dite_eq_right_of_eq_false (h := eq_false hU)]

theorem iterate_treeSearchStep_eq_multiTreeSearchStep (Δ n : ℕ) (T : PartialTree Q) :
    (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] T =
      (multiTreeSearchStep (toMultiAction engine) n₁ n₂
        (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) Δ)^[n] T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      treeSearchStep_eq_multiTreeSearchStep (T := (multiTreeSearchStep (toMultiAction engine) n₁ n₂
        (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) Δ)^[n] T)]

theorem treeSearchStep_cases (Δ : ℕ) (T : PartialTree Q) :
    (T.unfathomedLeaves = ∅ ∧ treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T) ∨
      (∃ u ∈ T.unfathomedLeaves,
        treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T = T.fathomNode u) ∨
      (∃ u ∈ T.unfathomedLeaves, ∃ hA : (engine.actions T u).Nonempty,
        let a := selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA mu
        u.depth ≠ Δ ∧ engine.fathom T u none = false ∧
        engine.fathom T u (some a) = false ∧ engine.children T u a ≠ [] ∧
        treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ T =
          T.expandNode u (engine.children T u a)) := by
  rw [treeSearchStep_eq_multiTreeSearchStep]
  rcases multiTreeSearchStep_cases (toMultiAction engine) n₁ n₂
    (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) Δ T with
    ⟨hemp, h⟩ | ⟨u, hu, h⟩ | ⟨u, hu, hA, h1, h2, h3, h4, h⟩
  · exact Or.inl ⟨hemp, h⟩
  · exact Or.inr (Or.inl ⟨u, hu, h⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hA 0, h1, h2, h3, h4, h⟩)

/-- Executes single-action tree search from `root` up to depth limit `Δ`. -/
noncomputable def runTreeSearch (root : Q) (Δ : ℕ) : PartialTree Q :=
  runMultiTreeSearch (toMultiAction engine) n₁ n₂
    (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ
lemma runTreeSearch_def (root : Q) (Δ : ℕ) :
    runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ =
      runMultiTreeSearch (toMultiAction engine) n₁ n₂
        (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ := by rw [runTreeSearch]
theorem runTreeSearch_eq_runMultiTreeSearch (root : Q) (Δ : ℕ) :
    runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ =
      runMultiTreeSearch (toMultiAction engine) n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu)
        root Δ := by rw [runTreeSearch_def]

theorem runTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty (root : Q) (Δ n : ℕ)
    (hn : ((treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root)).unfathomedLeaves = ∅) :
    runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ =
      (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root) := by
  rw [runTreeSearch_def, iterate_treeSearchStep_eq_multiTreeSearchStep]
  rw [iterate_treeSearchStep_eq_multiTreeSearchStep] at hn
  exact runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ n hn

theorem exists_iterate_eq_runTreeSearch (root : Q) (Δ : ℕ) :
    ∃ n : ℕ, (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n]
      (PartialTree.singleton root) = runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_runMultiTreeSearch (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ
  exact ⟨n, (iterate_treeSearchStep_eq_multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ n _).trans
    hn⟩

@[simp, grind =] theorem unfathomedLeaves_runTreeSearch_eq_empty (root : Q) (Δ : ℕ) :
    (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).unfathomedLeaves = ∅ :=
  unfathomedLeaves_runMultiTreeSearch_eq_empty (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ

/-- Fixed-point characterization of `runTreeSearch`: once terminated, `treeSearchStep` leaves
the partial tree unchanged. -/
theorem treeSearchStep_runTreeSearch_eq (root : Q) (Δ : ℕ) :
    treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) =
      runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ :=
  treeSearchStep_of_unfathomedLeaves_eq_empty engine n₁ n₂ a₁ a₂ lam mu Δ
    (unfathomedLeaves_runTreeSearch_eq_empty engine n₁ n₂ a₁ a₂ lam mu root Δ)

@[simp, grind =] theorem root_runTreeSearch (root : Q) (Δ : ℕ) :
    (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).root = root :=
  root_runMultiTreeSearch (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ

theorem eq_root_of_mem_runTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu : u ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes) : u.root = root :=
  eq_root_of_mem_runMultiTreeSearch (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ hu

theorem iterate_nodes_subset_runTreeSearch (root : Q) (Δ n : ℕ) :
    ((treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[n] (PartialTree.singleton root)).nodes ⊆
      (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes := by
  rw [iterate_treeSearchStep_eq_multiTreeSearchStep, runTreeSearch_def]
  exact iterate_nodes_subset_runMultiTreeSearch (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ n

/-- Depth bound: every node in `runTreeSearch ...` has depth at most `Δ`. -/
theorem depth_le_of_mem_runTreeSearch (root : Q) (Δ : ℕ) :
    ∀ u ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes, u.depth ≤ Δ :=
  depth_le_of_mem_runMultiTreeSearch (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ

/-- Node-count bound: if every node expansion adds at most `k` children, then the final tree
contains at most `∑ j ∈ Finset.range (Δ + 1), k ^ j` nodes. -/
theorem card_nodes_runTreeSearch_le (root : Q) (Δ k : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k) :
    (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes.card ≤
      ∑ j ∈ Finset.range (Δ + 1), k ^ j :=
  card_nodes_runMultiTreeSearch_le (toMultiAction engine)
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) root Δ k (fun T u a hu ↦ hk T u (a 0) hu)

theorem exists_fathom_step_of_mem_fathomed_runTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu : u ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).fathomed) :
    ∃ m : ℕ,
      let Tm := (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      u ∈ Tm.unfathomedLeaves ∧
        treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ Tm = Tm.fathomNode u := by
  obtain ⟨N, hN⟩ := exists_iterate_eq_runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  suffices h : ∀ M : ℕ, u ∈ ((treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M]
      (PartialTree.singleton root)).fathomed →
      ∃ m : ℕ,
        let Tm := (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
        u ∈ Tm.unfathomedLeaves ∧
          treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ Tm = Tm.fathomNode u from
    h N (hN.symm ▸ hu)
  intro M hM; induction M with
  | zero => simp at hM
  | succ M ih =>
    by_cases huM : u ∈ ((treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M]
        (PartialTree.singleton root)).fathomed
    · exact ih huM
    · rw [Function.iterate_succ_apply'] at hM
      set TM := (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[M] (PartialTree.singleton root)
      rcases treeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ TM with
        ⟨_, h⟩ | ⟨u₀, hu₀, h⟩ | ⟨u₀, _, _, _, _, _, _, h⟩
      · rw [h] at hM; exact False.elim (huM hM)
      · rw [h, PartialTree.mem_fathomed_fathomNode_iff] at hM
        rcases hM with ⟨_, rfl⟩ | huF
        · exact ⟨M, hu₀, h⟩
        · exact False.elim (huM huF)
      · rw [h, PartialTree.fathomed_expandNode] at hM; exact False.elim (huM hM)

theorem exists_expand_step_of_not_isLeaf_runTreeSearch (root : Q) (Δ : ℕ) {u : TreePath Q}
    (hu_mem : u ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).nodes)
    (hu_nleaf : ¬ (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).isLeaf u) :
    ∃ m : ℕ,
      let Tm := (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
      ∃ (_hu : u ∈ Tm.unfathomedLeaves) (hA : (engine.actions Tm u).Nonempty),
        let a := selectLinearMax (a₁ Tm u) (a₂ Tm u) (engine.actions Tm u) hA mu
        u.depth ≠ Δ ∧ engine.fathom Tm u none = false ∧
        engine.fathom Tm u (some a) = false ∧ engine.children Tm u a ≠ [] ∧
        (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).childrenOf u =
          (let _ := Classical.decEq (TreePath Q)
           ((engine.children Tm u a).map u.snoc).toFinset) := by
  let _ := Classical.decEq (TreePath Q)
  have hne_ch : (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ).childrenOf u ≠ ∅ :=
    fun h ↦ hu_nleaf ⟨hu_mem, h⟩
  obtain ⟨v, hv_ch⟩ := Finset.nonempty_iff_ne_empty.mpr hne_ch
  obtain ⟨hv_nodes, q, rfl⟩ := PartialTree.mem_childrenOf_iff.mp hv_ch
  obtain ⟨N, hN⟩ := exists_iterate_eq_runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ
  let iter : ℕ → PartialTree Q := fun k ↦
    (treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[k] (PartialTree.singleton root)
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
  have hm_succ : iter (m + 1) = treeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ (iter m) :=
    Function.iterate_succ_apply' _ m _
  rcases treeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ (iter m) with
    ⟨_, h⟩ | ⟨u₀, _, h⟩ | ⟨u₀, hu₀, hA, h1, h2, h3, h4, h⟩
  · exact False.elim (hm_not (by rwa [hm_succ, h] at hm_mem))
  · exact False.elim (hm_not (by rwa [hm_succ, h, PartialTree.nodes_fathomNode] at hm_mem))
  · have hu₀_eq : u = u₀ := by
      have hm_mem' : u.snoc q ∈ ((iter m).expandNode u₀ (engine.children (iter m) u₀
          (selectLinearMax (a₁ (iter m) u₀) (a₂ (iter m) u₀)
            (engine.actions (iter m) u₀) hA mu))).nodes := by rwa [hm_succ, h] at hm_mem
      rcases PartialTree.mem_nodes_expandNode_iff.mp hm_mem' with hprev | ⟨_, c, _, hsnoc⟩
      · exact False.elim (hm_not hprev)
      · exact (TreePath.snoc_inj_iff.mp hsnoc).1
    subst hu₀_eq
    set a := selectLinearMax (a₁ (iter m) u) (a₂ (iter m) u) (engine.actions (iter m) u) hA mu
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
          have hsub : (iter (m + 1)).nodes ⊆ (iter k).nodes := by
            dsimp only [iter]; rw [iterate_treeSearchStep_eq_multiTreeSearchStep,
              iterate_treeSearchStep_eq_multiTreeSearchStep]
            exact nodes_monotone_iterate_multi (toMultiAction engine) n₁ n₂
              (fun _ ↦ a₁) (fun _ ↦ a₂) lam (fun _ ↦ mu) Δ _ hk'
          have hnot_leaf_k : u ∉ (iter k).unfathomedLeaves := fun hu_k ↦
            (PartialTree.isLeaf_iff_forall_not_snoc_mem.mp
              (PartialTree.mem_leaves_iff.mp ((iter k).unfathomedLeaves_subset_leaves hu_k))).2
              q (hsub hm_mem)
          dsimp only [iter]; rw [Function.iterate_succ_apply']
          rcases treeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ (iter k) with
            ⟨_, hk_eq⟩ | ⟨u₁, _, hk_eq⟩ | ⟨u₁, hu₁, _, _, _, _, _, hk_eq⟩
          · rw [hk_eq]; exact ih hk'
          · rw [hk_eq, show ((iter k).fathomNode u₁).childrenOf u = (iter k).childrenOf u from
              by ext w; simp [PartialTree.mem_childrenOf_iff]]; exact ih hk'
          · rw [hk_eq, PartialTree.childrenOf_expandNode_of_ne
              (fun (heq : u = u₁) ↦ hnot_leaf_k (heq ▸ hu₁))]; exact ih hk'
    refine ⟨m, hu₀, hA, h1, h2, h3, h4, ?_⟩
    rw [← hN]; exact (hch_stab N hmN).trans hch_m1

end SingleSearch

/-! ### 6. Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate path-wise tree search witness at depth `Δ = 2` with `b = 2` actions and
`k = 2` children per expansion, producing distinct search trees for `mu = 0` vs `mu = 1`. -/
theorem exists_nontrivial_treeSearch_witness :
    ∃ (engine : TreeSearchEngine ℕ ℕ) (n₁ n₂ : PartialTree ℕ → TreePath ℕ → ℝ)
      (a₁ a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ),
      IsPathWiseEngine engine ∧ IsPathWiseLeafFn n₁ ∧ IsPathWiseLeafFn n₂ ∧
      IsPathWiseActionFn a₁ ∧ IsPathWiseActionFn a₂ ∧
      (∀ T u, (engine.actions T u).card ≤ 2) ∧
      (∀ T u a, (engine.children T u a).length ≤ 2) ∧
      (∀ lam : ℝ, runTreeSearch engine n₁ n₂ a₁ a₂ lam 0 0 2 ≠
        runTreeSearch engine n₁ n₂ a₁ a₂ lam 1 0 2) := by
  let engine : TreeSearchEngine ℕ ℕ :=
    { actions := fun _ _ ↦ {0, 1}
      children := fun _ u act ↦
        if act = 0 then [2 * u.depth + 1, 2 * u.depth + 2] else [2 * u.depth + 3, 2 * u.depth + 4]
      fathom := fun _ _ _ ↦ false }
  let n₁ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ u ↦ -(u.depth : ℝ)
  let n₂ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ u ↦ (u.depth : ℝ)
  let a₁ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 0 else 1
  let a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 1 else 0
  refine ⟨engine, n₁, n₂, a₁, a₂, ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ Finset.card_le_two, fun _ u act ↦ by dsimp only [engine]; split_ifs <;> simp,
    fun lam heq ↦ ?_⟩
  have h0_mem : (⟨0, [1]⟩ : TreePath ℕ) ∈ (runTreeSearch engine n₁ n₂ a₁ a₂ lam 0 0 2).nodes := by
    refine iterate_nodes_subset_runTreeSearch engine n₁ n₂ a₁ a₂ lam 0 0 2 1 ?_
    rw [Function.iterate_one]
    have hU : (PartialTree.singleton 0).unfathomedLeaves.Nonempty := ⟨TreePath.rootOnly 0, by simp⟩
    have hu_eq : selectLinearMax (n₁ (PartialTree.singleton 0)) (n₂ (PartialTree.singleton 0))
        (PartialTree.singleton 0).unfathomedLeaves hU lam = TreePath.rootOnly 0 :=
      Finset.mem_singleton.mp
        (PartialTree.unfathomedLeaves_singleton 0 ▸ selectLinearMax_mem _ _ _ hU lam)
    have hA0 : (engine.actions (PartialTree.singleton 0) (TreePath.rootOnly 0)).Nonempty :=
      ⟨0, by simp [engine]⟩
    let a₀ := selectLinearMax (a₁ (PartialTree.singleton 0) (TreePath.rootOnly 0))
      (a₂ (PartialTree.singleton 0) (TreePath.rootOnly 0))
      (engine.actions (PartialTree.singleton 0) (TreePath.rootOnly 0)) hA0 0
    have ha0_eq : a₀ = 0 := by
      refine (selectLinearMax_eq_iff _ _ _ hA0 0 (by simp [engine])).mpr ⟨fun a ha ↦ ?_,
        fun a ha hle ↦ ?_⟩ <;> dsimp only [engine] at ha <;> fin_cases ha <;> norm_num [a₁, a₂] at *
    have hstep' : treeSearchStep engine n₁ n₂ a₁ a₂ lam 0 2 (PartialTree.singleton 0) =
        (PartialTree.singleton 0).expandNode (TreePath.rootOnly 0)
          (engine.children (PartialTree.singleton 0) (TreePath.rootOnly 0) a₀) := by
      rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)]; dsimp only; rw [hu_eq]
      have h1 : (decide ((TreePath.rootOnly 0).depth = 2) ||
          engine.fathom (PartialTree.singleton 0) (TreePath.rootOnly 0) none) = false := rfl
      have h2 : (engine.fathom (PartialTree.singleton 0) (TreePath.rootOnly 0) (some a₀) ||
          (engine.children (PartialTree.singleton 0) (TreePath.rootOnly 0) a₀).isEmpty) =
          false := by rw [ha0_eq]; rfl
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
        dite_eq_left_of_eq_true (h := eq_true hA0),
        ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h2))]
    rw [hstep', ha0_eq, PartialTree.mem_nodes_expandNode_iff]
    exact Or.inr ⟨(PartialTree.singleton 0).root_mem, 1, by simp [engine], rfl⟩
  have h1_not_mem : ∀ n : ℕ, (⟨0, [1]⟩ : TreePath ℕ) ∉
      ((treeSearchStep engine n₁ n₂ a₁ a₂ lam 1 2)^[n] (PartialTree.singleton 0)).nodes := by
    intro n; induction n with
    | zero => simp [TreePath.rootOnly]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set T := (treeSearchStep engine n₁ n₂ a₁ a₂ lam 1 2)^[n] (PartialTree.singleton 0)
      rcases treeSearchStep_cases engine n₁ n₂ a₁ a₂ lam 1 2 T with
        ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, _, hA, _, _, _, _, h⟩
      · rw [h]; exact ih
      · rw [h, PartialTree.nodes_fathomNode]; exact ih
      · rw [h, PartialTree.mem_nodes_expandNode_iff]; rintro (hmem | ⟨_, c, hc, hsnoc⟩)
        · exact ih hmem
        · have ha_eq : selectLinearMax (a₁ T u) (a₂ T u) (engine.actions T u) hA 1 = 1 := by
            refine (selectLinearMax_eq_iff _ _ _ hA 1 (by simp [engine])).mpr
              ⟨fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩ <;>
              dsimp only [engine] at hx <;> fin_cases hx <;> norm_num [a₁, a₂] at *
          have hc' : c = 2 * u.depth + 3 ∨ c = 2 * u.depth + 4 := by simpa [engine, ha_eq] using hc
          have hsteps : u.steps ++ [c] = [1] := congr_arg TreePath.steps hsnoc.symm
          have hlen := congr_arg List.length hsteps
          simp only [List.length_append, List.length_singleton] at hlen
          have hus : u.steps = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
          rw [hus, List.nil_append, List.cons.injEq] at hsteps; rcases hc' with rfl | rfl <;> omega
  obtain ⟨n, hn⟩ := exists_iterate_eq_runTreeSearch engine n₁ n₂ a₁ a₂ lam 1 0 2
  rw [heq, ← hn] at h0_mem; exact h1_not_mem n h0_mem

end Papers.arxiv_2111_11207
