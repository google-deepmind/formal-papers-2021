module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Lappo, Noah A. Rosenberg, "A lattice
   structure for ancestral configurations arising from the relationship between gene trees and
   species trees", arXiv:2111.10456 (v3), https://arxiv.org/abs/2111.10456, DOI:
   https://doi.org/10.1016/j.dam.2023.09.033. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10456.SteelFormula

/-!
# Small-Tree Enumerations and Concrete Examples ($3 \le n \le 8$)

This module formalizes the concrete small-tree examples from Sections 4, 5, and 6 of Egor Lappo
(Alimpiev) and Noah A. Rosenberg, *A lattice structure for ancestral configurations arising from
the relationship between gene trees and species trees* (`arXiv:2111.10456v3`), under standard Lean
axioms:
1. **Figures 3 and 4**: 5-leaf bounds (`fig3_minConfig`, `fig3_maxConfig`), grading
   (`fig3_numConfigs`, `fig3_grading`), histories (`fig3_labeledHistories_eq`), maximal chains
   (`fig3ExpectedChains`, `fig3_expectedHistories_chains`, `fig3_maximalChains_eq`), and 8-leaf
   grading (`fig4Tree`, `fig4_numConfigs`, `fig4_grading`).
2. **Unlabeled topologies and Tables 1–2**: `UnlabeledTreeShape`, `UnlabeledTreeShape.cmp`,
   `SameUnlabeledTopology`, `unlabeledCanonical`,
   `sameUnlabeledTopology_iff_unlabeledCanonical_eq`, `fastNumConfigs`, `fastNumHistories`,
   `table1Trees` ($3 \le n \le 7$), and `table2Trees` ($n = 8$).

## Main declarations

- `Papers.arxiv_2111_10456.fig3Tree`, `Papers.arxiv_2111_10456.fig3_minConfig`,
  `Papers.arxiv_2111_10456.fig3_maxConfig`, `Papers.arxiv_2111_10456.fig3_grading`,
  `Papers.arxiv_2111_10456.fig3ExpectedChains`,
  `Papers.arxiv_2111_10456.fig3_maximalChains_eq`, `Papers.arxiv_2111_10456.fig4Tree`,
  `Papers.arxiv_2111_10456.fig4_grading`
- `Papers.arxiv_2111_10456.UnlabeledTreeShape`,
  `Papers.arxiv_2111_10456.SameUnlabeledTopology`,
  `Papers.arxiv_2111_10456.unlabeledCanonical`,
  `Papers.arxiv_2111_10456.sameUnlabeledTopology_iff_unlabeledCanonical_eq`,
  `Papers.arxiv_2111_10456.SameUnlabeledTopology.numMatchingAncestralConfigs_eq`,
  `Papers.arxiv_2111_10456.SameUnlabeledTopology.numLabeledHistories_eq`
- `Papers.arxiv_2111_10456.table1Trees`,
  `Papers.arxiv_2111_10456.table1Trees_unlabeled_nodup`,
  `Papers.arxiv_2111_10456.table1Trees_leaf_cards`, `Papers.arxiv_2111_10456.table1_counts`,
  `Papers.arxiv_2111_10456.existsUnique_table1Trees_sameUnlabeledTopology`,
  `Papers.arxiv_2111_10456.table2Trees`,
  `Papers.arxiv_2111_10456.table2Trees_unlabeled_nodup`,
  `Papers.arxiv_2111_10456.table2Trees_leaf_cards`, `Papers.arxiv_2111_10456.table2_counts`,
  `Papers.arxiv_2111_10456.existsUnique_table2Trees_sameUnlabeledTopology`

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{sec:diagrams}`, lines 176–185), Figure 3, & Figure 4: `fig3Tree`,
    `fig3_minConfig`, `fig3_maxConfig`, `fig3_numConfigs`,
    `fig3_grading`, `fig4Tree`, `fig4_numConfigs`, `fig4_grading`.
  - Section 5 (`\label{sec:chains}`, line 232): `fig3ExpectedHistories`,
    `fig3_labeledHistories_eq`, `fig3_numLabeledHistories`, `fig3ExpectedChains`,
    `fig3_expectedHistories_chains`, `map_val_maximalChainOfLabeledHistory_configs`,
    `fig3_maximalChains_eq`.
  - Section 6 (`\label{sec:examples}`, lines 259–366), Table 1,
    & Table 2: `UnlabeledTreeShape`, `SameUnlabeledTopology`,
    `unlabeledCanonical`, `sameUnlabeledTopology_iff_unlabeledCanonical_eq`, `fastNumConfigs`,
    `fastNumHistories`, `SameUnlabeledTopology.numBranches_eq`,
    `SameUnlabeledTopology.fastNumConfigs_eq`, `SameUnlabeledTopology.fastNumHistories_eq`,
    `SameUnlabeledTopology.numMatchingAncestralConfigs_eq`,
    `SameUnlabeledTopology.numLabeledHistories_eq`, `table1Trees`, `table1Trees_unlabeled_nodup`,
    `table1Trees_leaf_cards`, `table1_counts`, `existsUnique_table1Trees_sameUnlabeledTopology`,
    `table2Trees`, `table2Trees_unlabeled_nodup`, `table2Trees_leaf_cards`, `table2_counts`,
    `existsUnique_table2Trees_sameUnlabeledTopology`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2111_10456

/-! ### 1. Figures 3 and 4: Concrete 5- and 8-Leaf Trees -/

/-- Node $f = (0, 1)$ of the 5-leaf tree $S = (((0, 1)_f, 2)_g, (3, 4)_h)$. -/
def fig3NodeF : BinaryTreeShape ℕ := .branch (.leaf 0) (.leaf 1)
/-- Node $g = ((0, 1)_f, 2)$ of the 5-leaf tree `fig3Tree`. -/
def fig3NodeG : BinaryTreeShape ℕ := .branch fig3NodeF (.leaf 2)
/-- Node $h = (3, 4)$ of the 5-leaf tree `fig3Tree`. -/
def fig3NodeH : BinaryTreeShape ℕ := .branch (.leaf 3) (.leaf 4)
/-- The 5-leaf tree $S = (((0, 1)_f, 2)_g, (3, 4)_h)$. -/
def fig3Tree : BinaryTreeShape ℕ := .branch fig3NodeG fig3NodeH

theorem isLeafLabeledTree_fig3Tree : IsLeafLabeledTree fig3Tree := by decide
theorem isBranch_fig3Tree : IsBranch fig3Tree := by decide
/-- Minimal root ancestral configuration of `fig3Tree`, consisting of all 5 leaf lineages. -/
theorem fig3_minConfig :
    minConfig fig3Tree = {.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4} := by decide
/-- Maximal root ancestral configuration of `fig3Tree`, consisting of `{fig3NodeG, fig3NodeH}`. -/
theorem fig3_maxConfig : maxConfig fig3Tree = {fig3NodeG, fig3NodeH} := by decide

/-- The 5-leaf tree `fig3Tree` has $c(S) = 6$ root ancestral configurations. -/
theorem fig3_numConfigs : numMatchingAncestralConfigs fig3Tree = 6 := by
  rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals isLeafLabeledTree_fig3Tree
    isBranch_fig3Tree]; decide
/-- Lineage-count grading of `fig3Tree`: $c_2 = 1$, $c_3 = 2$, $c_4 = 2$, $c_5 = 1$. -/
theorem fig3_grading :
    numConfigsOfCard fig3Tree 2 = 1 ∧ numConfigsOfCard fig3Tree 3 = 2 ∧
      numConfigsOfCard fig3Tree 4 = 2 ∧ numConfigsOfCard fig3Tree 5 = 1 := by
  simp only [numConfigsOfCard_eq_card_filter_coalescenceIdeals isLeafLabeledTree_fig3Tree
    isBranch_fig3Tree]; decide

/-- The 3 labeled histories `[f, g, h]`, `[f, h, g]`, and `[h, f, g]` of `fig3Tree`. -/
def fig3ExpectedHistories : Finset (List (BinaryTreeShape ℕ)) :=
  {[fig3NodeF, fig3NodeG, fig3NodeH], [fig3NodeF, fig3NodeH, fig3NodeG],
   [fig3NodeH, fig3NodeF, fig3NodeG]}
theorem fig3_labeledHistories_eq : labeledHistories fig3Tree = fig3ExpectedHistories := by decide
/-- The 5-leaf tree `fig3Tree` has $h(S) = 3$ labeled histories. -/
theorem fig3_numLabeledHistories : numLabeledHistories fig3Tree = 3 := by decide

/-- The 3 maximal lineage-configuration chains of `fig3Tree`, ordered according to `[f, g, h]`,
`[f, h, g]`, and `[h, f, g]`. -/
def fig3ExpectedChains : List (List (Finset (BinaryTreeShape ℕ))) :=
  [ [ {.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4}, {fig3NodeF, .leaf 2, .leaf 3, .leaf 4},
      {fig3NodeG, .leaf 3, .leaf 4}, {fig3NodeG, fig3NodeH} ],
    [ {.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4}, {fig3NodeF, .leaf 2, .leaf 3, .leaf 4},
      {fig3NodeF, .leaf 2, fig3NodeH}, {fig3NodeG, fig3NodeH} ],
    [ {.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4}, {.leaf 0, .leaf 1, .leaf 2, fig3NodeH},
      {fig3NodeF, .leaf 2, fig3NodeH}, {fig3NodeG, fig3NodeH} ] ]

/-- Mapping `(fun L ↦ (prefixIdeals L).map (configOfCoalescences fig3Tree))` over the 3 histories
in `fig3ExpectedHistories` yields the exact 3 configuration chains in `fig3ExpectedChains`. -/
theorem fig3_expectedHistories_chains :
    fig3ExpectedHistories.image (fun L ↦ (prefixIdeals L).map (configOfCoalescences fig3Tree)) =
      fig3ExpectedChains.toFinset ∧
    [[fig3NodeF, fig3NodeG, fig3NodeH], [fig3NodeF, fig3NodeH, fig3NodeG],
     [fig3NodeH, fig3NodeF, fig3NodeG]].map
      (fun L ↦ (prefixIdeals L).map (configOfCoalescences fig3Tree)) =
      fig3ExpectedChains := by decide

/-- Underlying lineage-set sequence of `maximalChainOfLabeledHistory` equals the sequence of
`configOfCoalescences S` along `prefixIdeals H.val`. -/
theorem map_val_maximalChainOfLabeledHistory_configs {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S) (H : LabeledHistory S) :
    (maximalChainOfLabeledHistory hS hB H).configs.map RootConfig.val =
      (prefixIdeals H.val).map (configOfCoalescences S) := by
  simp only [maximalChainOfLabeledHistory_configs, List.map_map]
  exact List.map_congr_left fun I hI ↦
    rootConfigOfIdeal_val hS hB (isCoalescenceIdeal_of_mem_prefixIdeals H.property hI)

/-- Via `maximalChainEquivLabeledHistory` and `maximalChainOfLabeledHistory`, the maximal chains
of `fig3Tree` have exact underlying configuration sequences `fig3ExpectedChains`. -/
theorem fig3_maximalChains_eq :
    {cs | ∃ c : MaximalChain fig3Tree, c.configs.map RootConfig.val = cs} =
      (fig3ExpectedChains.toFinset : Set (List (Finset (BinaryTreeShape ℕ)))) := by
  ext cs; rw [Finset.mem_coe, ← fig3_expectedHistories_chains.1, ← fig3_labeledHistories_eq,
    Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨H, rfl⟩ := (maximalChainEquivLabeledHistory isLeafLabeledTree_fig3Tree
      isBranch_fig3Tree).symm.surjective c
    exact ⟨H.val, mem_labeledHistories_iff.mpr H.property,
      (map_val_maximalChainOfLabeledHistory_configs isLeafLabeledTree_fig3Tree
        isBranch_fig3Tree H).symm⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨(maximalChainEquivLabeledHistory isLeafLabeledTree_fig3Tree isBranch_fig3Tree).symm
      ⟨L, mem_labeledHistories_iff.mp hL⟩, map_val_maximalChainOfLabeledHistory_configs
      isLeafLabeledTree_fig3Tree isBranch_fig3Tree ⟨L, mem_labeledHistories_iff.mp hL⟩⟩

/-- The 8-leaf balanced tree $S = (((0, 1), (2, 3)), ((4, 5), (6, 7)))$. -/
def fig4Tree : BinaryTreeShape ℕ :=
  .branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3)))
    (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 6) (.leaf 7)))
theorem isLeafLabeledTree_fig4Tree : IsLeafLabeledTree fig4Tree := by decide
theorem isBranch_fig4Tree : IsBranch fig4Tree := by decide
/-- The 8-leaf balanced tree `fig4Tree` has $c(S) = 25$ root ancestral configurations. -/
theorem fig4_numConfigs : numMatchingAncestralConfigs fig4Tree = 25 := by
  rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals isLeafLabeledTree_fig4Tree
    isBranch_fig4Tree]; decide
/-- Lineage-count grading of `fig4Tree`: the subsets of $C(S)$ with 8, 7, 6, 5, 4, 3, and 2
elements have sizes 1, 4, 6, 6, 5, 2, and 1, respectively. -/
theorem fig4_grading :
    [8, 7, 6, 5, 4, 3, 2].map (numConfigsOfCard fig4Tree) = [1, 4, 6, 6, 5, 2, 1] := by
  simp only [List.map,
    numConfigsOfCard_eq_card_filter_coalescenceIdeals isLeafLabeledTree_fig4Tree
      isBranch_fig4Tree]; decide

/-! ### 2. Unlabeled Topologies and Section 6: Tables 1 and 2 -/

/-- Unlabeled rooted planar binary tree shapes. -/
inductive UnlabeledTreeShape : Type
  | leaf : UnlabeledTreeShape
  | branch : UnlabeledTreeShape → UnlabeledTreeShape → UnlabeledTreeShape
  deriving DecidableEq, Repr

/-- Total recursive comparison on `UnlabeledTreeShape` ordering `.leaf` before `.branch` and
comparing left children lexicographically before right children. -/
def UnlabeledTreeShape.cmp : UnlabeledTreeShape → UnlabeledTreeShape → Ordering
  | .leaf, .leaf => .eq
  | .leaf, .branch _ _ => .lt
  | .branch _ _, .leaf => .gt
  | .branch l₁ r₁, .branch l₂ r₂ => match cmp l₁ l₂ with | .eq => cmp r₁ r₂ | o => o

/-- Total `Ord` instance on `UnlabeledTreeShape` induced by `UnlabeledTreeShape.cmp`. -/
instance instOrdUnlabeledTreeShape : Ord UnlabeledTreeShape := ⟨UnlabeledTreeShape.cmp⟩

@[simp] theorem UnlabeledTreeShape.cmp_self (u : UnlabeledTreeShape) : u.cmp u = .eq := by
  induction u with | leaf => rfl | branch l r ihl ihr => simp [cmp, ihl, ihr]

theorem UnlabeledTreeShape.cmp_eq_eq_iff {u v : UnlabeledTreeShape} : u.cmp v = .eq ↔ u = v := by
  refine ⟨?_, fun h ↦ h ▸ u.cmp_self⟩; induction u generalizing v with
  | leaf => cases v <;> simp [cmp]
  | branch l₁ r₁ ihl ihr =>
    cases v with | leaf => simp [cmp] | branch l₂ r₂ =>
    simp only [cmp, branch.injEq]; cases h : l₁.cmp l₂
    · simp
    · exact fun hr ↦ ⟨ihl h, ihr hr⟩
    · simp

theorem UnlabeledTreeShape.cmp_swap (u v : UnlabeledTreeShape) : (u.cmp v).swap = v.cmp u := by
  induction u generalizing v with
  | leaf => cases v <;> rfl
  | branch l₁ r₁ ihl ihr =>
    cases v with | leaf => rfl | branch l₂ r₂ =>
    simp only [cmp, ← ihl l₂, ← ihr r₂]; cases l₁.cmp l₂ <;> rfl

theorem UnlabeledTreeShape.cmp_lt_trans {u v w : UnlabeledTreeShape}
    (huv : u.cmp v = .lt) (hvw : v.cmp w = .lt) : u.cmp w = .lt := by
  induction u generalizing v w with
  | leaf => cases w with | leaf => cases v <;> simp [cmp] at hvw | branch _ _ => rfl
  | branch l₁ r₁ ihl ihr =>
    cases v with | leaf => simp [cmp] at huv | branch l₂ r₂ =>
    cases w with | leaf => simp [cmp] at hvw | branch l₃ r₃ =>
    simp only [cmp] at huv hvw ⊢; cases h₁₂ : l₁.cmp l₂ <;> simp only [h₁₂] at huv
    · cases h₂₃ : l₂.cmp l₃ <;> simp only [h₂₃] at hvw
      · simp [ihl h₁₂ h₂₃]
      · rw [cmp_eq_eq_iff.mp h₂₃] at h₁₂; simp [h₁₂]
      · cases hvw
    · rw [cmp_eq_eq_iff.mp h₁₂]; cases h₂₃ : l₂.cmp l₃ <;> simp only [h₂₃] at hvw ⊢
      · exact ihr huv hvw
      · cases hvw
    · cases huv

/-- Symmetric nonplanar unlabeled equivalence between rooted binary trees, forgetting leaf labels
and allowing arbitrary left/right child swaps at internal vertices. -/
inductive SameUnlabeledTopology {β : Type*} {γ : Type*} :
    BinaryTreeShape β → BinaryTreeShape γ → Prop
  | leaf (a : β) (b : γ) : SameUnlabeledTopology (.leaf a) (.leaf b)
  | branch {l₁ r₁ : BinaryTreeShape β} {l₂ r₂ : BinaryTreeShape γ} :
      SameUnlabeledTopology l₁ l₂ → SameUnlabeledTopology r₁ r₂ →
      SameUnlabeledTopology (.branch l₁ r₁) (.branch l₂ r₂)
  | branch_swap {l₁ r₁ : BinaryTreeShape β} {l₂ r₂ : BinaryTreeShape γ} :
      SameUnlabeledTopology l₁ r₂ → SameUnlabeledTopology r₁ l₂ →
      SameUnlabeledTopology (.branch l₁ r₁) (.branch l₂ r₂)

theorem SameUnlabeledTopology.refl {β : Type*} (S : BinaryTreeShape β) :
    SameUnlabeledTopology S S := by
  induction S with | leaf a => exact .leaf a a | branch _ _ ihl ihr => exact .branch ihl ihr

theorem SameUnlabeledTopology.symm {β γ : Type*} {S : BinaryTreeShape β} {T : BinaryTreeShape γ}
    (h : SameUnlabeledTopology S T) : SameUnlabeledTopology T S := by
  induction h with
  | leaf a b => exact .leaf b a | branch _ _ ihl ihr => exact .branch ihl ihr
  | branch_swap _ _ ih1 ih2 => exact .branch_swap ih2 ih1

theorem SameUnlabeledTopology.trans {β γ δ : Type*} {S : BinaryTreeShape β}
    {T : BinaryTreeShape γ} {U : BinaryTreeShape δ} (h₁ : SameUnlabeledTopology S T)
    (h₂ : SameUnlabeledTopology T U) : SameUnlabeledTopology S U := by
  induction h₁ generalizing U with
  | leaf a _ => cases h₂; exact .leaf a _
  | branch _ _ ihl ihr =>
    cases h₂ with
    | branch hl' hr' => exact .branch (ihl hl') (ihr hr')
    | branch_swap hl' hr' => exact .branch_swap (ihl hl') (ihr hr')
  | branch_swap _ _ ih1 ih2 =>
    cases h₂ with
    | branch hl' hr' => exact .branch_swap (ih1 hr') (ih2 hl')
    | branch_swap hl' hr' => exact .branch (ih1 hr') (ih2 hl')

/-- Combine two unlabeled tree shapes in canonical order by placing the `cmp`-smaller-or-equal
child on the left. -/
def symmUnlabeledBranch (u v : UnlabeledTreeShape) : UnlabeledTreeShape :=
  if u.cmp v == .gt then .branch v u else .branch u v

lemma symmUnlabeledBranch_def (u v : UnlabeledTreeShape) :
    symmUnlabeledBranch u v = if u.cmp v == .gt then .branch v u else .branch u v := rfl

theorem symmUnlabeledBranch_comm (u v : UnlabeledTreeShape) :
    symmUnlabeledBranch u v = symmUnlabeledBranch v u := by
  rw [symmUnlabeledBranch_def, symmUnlabeledBranch_def]; have hswap := (u.cmp_swap v).symm
  cases h : u.cmp v
  · simp [h, hswap]
  · rw [UnlabeledTreeShape.cmp_eq_eq_iff.mp h]; simp
  · simp [h, hswap]

/-- Canonical unlabeled rooted binary tree shape of a `BinaryTreeShape β`, forgetting leaf labels
and recursively sorting children at every branch. -/
def unlabeledCanonical {β : Type*} : BinaryTreeShape β → UnlabeledTreeShape
  | .leaf _ => .leaf
  | .branch l r => symmUnlabeledBranch (unlabeledCanonical l) (unlabeledCanonical r)

@[simp] theorem unlabeledCanonical_leaf {β : Type*} (a : β) :
    unlabeledCanonical (.leaf a) = .leaf := rfl
@[simp] theorem unlabeledCanonical_branch {β : Type*} (l r : BinaryTreeShape β) :
    unlabeledCanonical (.branch l r) =
      symmUnlabeledBranch (unlabeledCanonical l) (unlabeledCanonical r) := rfl

private def UnlabeledTreeShape.toBinaryTreeShape : UnlabeledTreeShape → BinaryTreeShape Unit
  | .leaf => .leaf () | .branch l r => .branch l.toBinaryTreeShape r.toBinaryTreeShape

private theorem sameUnlabeledTopology_toBinaryTreeShape {β : Type*} (S : BinaryTreeShape β) :
    SameUnlabeledTopology S (unlabeledCanonical S).toBinaryTreeShape := by
  induction S with
  | leaf a => exact .leaf a ()
  | branch l r ihl ihr =>
    simp only [unlabeledCanonical_branch, symmUnlabeledBranch]; split_ifs
    · exact .branch_swap ihl ihr
    · exact .branch ihl ihr

/-- Two rooted binary trees have the same unlabeled nonplanar topology if and only if their sorted
canonical shapes `unlabeledCanonical` coincide. -/
theorem sameUnlabeledTopology_iff_unlabeledCanonical_eq {β γ : Type*}
    {S : BinaryTreeShape β} {T : BinaryTreeShape γ} :
    SameUnlabeledTopology S T ↔ unlabeledCanonical S = unlabeledCanonical T := by
  refine ⟨fun h ↦ ?_, fun heq ↦ (heq ▸ sameUnlabeledTopology_toBinaryTreeShape S).trans
    (sameUnlabeledTopology_toBinaryTreeShape T).symm⟩
  induction h with
  | leaf _ _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp [ih1, ih2, symmUnlabeledBranch_comm]

section FastEval
variable {β : Type*}

/-- Fast recursive evaluator for $c(S)$ via $c(\mathrm{branch}\ l\ r) = (c(l) + 1)(c(r) + 1)$ with
$c(\mathrm{leaf}\ a) = 0$. -/
def fastNumConfigs : BinaryTreeShape β → ℕ
  | .leaf _ => 0 | .branch l r => (fastNumConfigs l + 1) * (fastNumConfigs r + 1)

@[simp] theorem fastNumConfigs_leaf (a : β) : fastNumConfigs (.leaf a) = 0 := rfl
@[simp] theorem fastNumConfigs_branch (l r : BinaryTreeShape β) :
    fastNumConfigs (.branch l r) = (fastNumConfigs l + 1) * (fastNumConfigs r + 1) := rfl

/-- Fast recursive evaluator for $h(S)$ via the branching recurrence. -/
def fastNumHistories : BinaryTreeShape β → ℕ
  | .leaf _ => 1
  | .branch l r =>
    (l.numBranches + r.numBranches).choose l.numBranches * fastNumHistories l * fastNumHistories r

@[simp] theorem fastNumHistories_leaf (a : β) : fastNumHistories (.leaf a) = 1 := rfl
@[simp] theorem fastNumHistories_branch (l r : BinaryTreeShape β) :
    fastNumHistories (.branch l r) =
      (l.numBranches + r.numBranches).choose l.numBranches *
        fastNumHistories l * fastNumHistories r := rfl
end FastEval

section FastEvalEquiv
variable {α : Type*} [DecidableEq α]

theorem numMatchingAncestralConfigs_eq_fastNumConfigs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) : numMatchingAncestralConfigs S = fastNumConfigs S := by
  induction S with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp hS with ⟨hl, hr, _⟩
    rw [numMatchingAncestralConfigs_branch hS, fastNumConfigs_branch, ihl hl, ihr hr]

theorem numLabeledHistories_eq_fastNumHistories {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) : numLabeledHistories S = fastNumHistories S := by
  induction S with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp hS with ⟨hl, hr, _⟩
    rw [numLabeledHistories_branch hS, fastNumHistories_branch, ihl hl, ihr hr]
end FastEvalEquiv

section TopologyInvariance
/-- Trees with the same unlabeled topology have the same number of internal branches. -/
theorem SameUnlabeledTopology.numBranches_eq {β γ : Type*} {S : BinaryTreeShape β}
    {T : BinaryTreeShape γ} (h : SameUnlabeledTopology S T) : S.numBranches = T.numBranches := by
  induction h with
  | leaf _ _ => rfl
  | branch _ _ ihl ihr => simp only [BinaryTreeShape.numBranches_branch, ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp only [BinaryTreeShape.numBranches_branch, ih1, ih2]; omega
/-- Trees with the same unlabeled topology have equal fast ancestral-configuration counts. -/
theorem SameUnlabeledTopology.fastNumConfigs_eq {β γ : Type*} {S : BinaryTreeShape β}
    {T : BinaryTreeShape γ} (h : SameUnlabeledTopology S T) :
    fastNumConfigs S = fastNumConfigs T := by
  induction h with
  | leaf _ _ => rfl
  | branch _ _ ihl ihr => simp only [fastNumConfigs_branch, ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp only [fastNumConfigs_branch, ih1, ih2, mul_comm]
/-- Trees with the same unlabeled topology have equal fast labeled-history counts. -/
theorem SameUnlabeledTopology.fastNumHistories_eq {β γ : Type*} {S : BinaryTreeShape β}
    {T : BinaryTreeShape γ} (h : SameUnlabeledTopology S T) :
    fastNumHistories S = fastNumHistories T := by
  induction h with
  | leaf _ _ => rfl
  | branch hl hr ihl ihr =>
    simp only [fastNumHistories_branch, hl.numBranches_eq, hr.numBranches_eq, ihl, ihr]
  | branch_swap h1 h2 ih1 ih2 =>
    simp only [fastNumHistories_branch, h1.numBranches_eq, h2.numBranches_eq, ih1, ih2]
    rw [add_comm, Nat.choose_symm_add]; ring
/-- The ancestral configuration count $c(S)$ depends only on the unlabeled topology of `S`. -/
theorem SameUnlabeledTopology.numMatchingAncestralConfigs_eq {β γ : Type*}
    [DecidableEq β] [DecidableEq γ] {S : BinaryTreeShape β} {T : BinaryTreeShape γ}
    (hS : IsLeafLabeledTree S) (hT : IsLeafLabeledTree T) (h : SameUnlabeledTopology S T) :
    numMatchingAncestralConfigs S = numMatchingAncestralConfigs T := by
  rw [numMatchingAncestralConfigs_eq_fastNumConfigs hS,
    numMatchingAncestralConfigs_eq_fastNumConfigs hT, h.fastNumConfigs_eq]
/-- The labeled history count $h(S)$ depends only on the unlabeled topology of `S`. -/
theorem SameUnlabeledTopology.numLabeledHistories_eq {β γ : Type*}
    [DecidableEq β] [DecidableEq γ] {S : BinaryTreeShape β} {T : BinaryTreeShape γ}
    (hS : IsLeafLabeledTree S) (hT : IsLeafLabeledTree T) (h : SameUnlabeledTopology S T) :
    numLabeledHistories S = numLabeledHistories T := by
  rw [numLabeledHistories_eq_fastNumHistories hS,
    numLabeledHistories_eq_fastNumHistories hT, h.fastNumHistories_eq]
end TopologyInvariance

private def enumUnlabeledAux : ℕ → ℕ → List UnlabeledTreeShape
  | _, 0 => [] | 0, _ + 1 => [] | _ + 1, 1 => [.leaf]
  | f + 1, n + 2 =>
    ((List.range (n + 1)).flatMap fun k ↦
      (enumUnlabeledAux f (k + 1)).flatMap fun l ↦
        (enumUnlabeledAux f (n + 1 - k)).map fun r ↦ symmUnlabeledBranch l r).eraseDups
private def enumUnlabeled (n : ℕ) : List UnlabeledTreeShape := enumUnlabeledAux n n
private theorem unlabeledCanonical_mem_enumUnlabeledAux {β : Type*} (S : BinaryTreeShape β)
    (fuel : ℕ) (hfuel : S.numBranches + 1 ≤ fuel) :
    unlabeledCanonical S ∈ enumUnlabeledAux fuel (S.numBranches + 1) := by
  induction S generalizing fuel with
  | leaf a => cases fuel <;> [simp at hfuel; simp [enumUnlabeledAux]]
  | branch l r ihl ihr =>
    cases fuel with | zero => simp at hfuel | succ f =>
      rw [BinaryTreeShape.numBranches_branch] at hfuel
      rw [BinaryTreeShape.numBranches_branch, unlabeledCanonical_branch,
        show l.numBranches + r.numBranches + 1 + 1 = (l.numBranches + r.numBranches) + 2 by omega,
        enumUnlabeledAux, List.mem_eraseDups, List.mem_flatMap]
      refine ⟨l.numBranches, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨_, ihl f (by omega), List.mem_map.mpr ⟨_, ?_, rfl⟩⟩⟩
      rw [show l.numBranches + r.numBranches + 1 - l.numBranches = r.numBranches + 1 by omega]
      exact ihr f (by omega)
private theorem unlabeledCanonical_mem_enumUnlabeled {β : Type*} (S : BinaryTreeShape β) :
    unlabeledCanonical S ∈ enumUnlabeled (S.numBranches + 1) :=
  unlabeledCanonical_mem_enumUnlabeledAux S (S.numBranches + 1) le_rfl

/-- Shift all leaf labels of a `BinaryTreeShape ℕ` by `offset`. -/
def shiftLabels (offset : ℕ) : BinaryTreeShape ℕ → BinaryTreeShape ℕ
  | .leaf a => .leaf (a + offset)
  | .branch l r => .branch (shiftLabels offset l) (shiftLabels offset r)

@[simp] theorem shiftLabels_leaf (offset a : ℕ) :
    shiftLabels offset (.leaf a) = .leaf (a + offset) := rfl
@[simp] theorem shiftLabels_branch (offset : ℕ) (l r : BinaryTreeShape ℕ) :
    shiftLabels offset (.branch l r) =
      .branch (shiftLabels offset l) (shiftLabels offset r) := rfl

/-- Join two leaf-labeled trees `l` and `r` at a new root, shifting the labels of `r` by
`l.numBranches + 1` so that leaf labels remain disjoint. -/
def joinDisjointTrees (l r : BinaryTreeShape ℕ) : BinaryTreeShape ℕ :=
  .branch l (shiftLabels (l.numBranches + 1) r)
lemma joinDisjointTrees_def (l r : BinaryTreeShape ℕ) :
    joinDisjointTrees l r = .branch l (shiftLabels (l.numBranches + 1) r) := rfl

/-- Single-leaf tree ($n = 1$). -/
def tree1_1 : BinaryTreeShape ℕ := .leaf 0
/-- Cherry tree ($n = 2$). -/
def tree2_1 : BinaryTreeShape ℕ := joinDisjointTrees tree1_1 tree1_1
/-- Topology $3_1$: the unique $3$-leaf caterpillar tree. -/
def tree3_1 : BinaryTreeShape ℕ := joinDisjointTrees tree2_1 tree1_1
/-- Topology $4_1$: the $4$-leaf caterpillar tree. -/
def tree4_1 : BinaryTreeShape ℕ := joinDisjointTrees tree3_1 tree1_1
/-- Topology $4_2$: the $4$-leaf balanced tree (two cherries). -/
def tree4_2 : BinaryTreeShape ℕ := joinDisjointTrees tree2_1 tree2_1
/-- Topology $5_1$: the $5$-leaf caterpillar tree. -/
def tree5_1 : BinaryTreeShape ℕ := joinDisjointTrees tree4_1 tree1_1
/-- Topology $5_2$: $5$-leaf tree with root split $(4_2, 1_1)$. -/
def tree5_2 : BinaryTreeShape ℕ := joinDisjointTrees tree4_2 tree1_1
/-- Topology $5_3$: $5$-leaf tree with root split $(3_1, 2_1)$. -/
def tree5_3 : BinaryTreeShape ℕ := joinDisjointTrees tree3_1 tree2_1
/-- Topology $6_1$: the $6$-leaf caterpillar tree. -/
def tree6_1 : BinaryTreeShape ℕ := joinDisjointTrees tree5_1 tree1_1
/-- Topology $6_2$: $6$-leaf tree with root split $(5_2, 1_1)$. -/
def tree6_2 : BinaryTreeShape ℕ := joinDisjointTrees tree5_2 tree1_1
/-- Topology $6_3$: $6$-leaf tree with root split $(5_3, 1_1)$. -/
def tree6_3 : BinaryTreeShape ℕ := joinDisjointTrees tree5_3 tree1_1
/-- Topology $6_4$: $6$-leaf tree with root split $(4_1, 2_1)$. -/
def tree6_4 : BinaryTreeShape ℕ := joinDisjointTrees tree4_1 tree2_1
/-- Topology $6_5$: $6$-leaf tree with root split $(4_2, 2_1)$. -/
def tree6_5 : BinaryTreeShape ℕ := joinDisjointTrees tree4_2 tree2_1
/-- Topology $6_6$: $6$-leaf tree with root split $(3_1, 3_1)$. -/
def tree6_6 : BinaryTreeShape ℕ := joinDisjointTrees tree3_1 tree3_1
/-- Topology $7_1$: the $7$-leaf caterpillar tree. -/
def tree7_1 : BinaryTreeShape ℕ := joinDisjointTrees tree6_1 tree1_1
/-- Topology $7_2$: $7$-leaf tree with root split $(6_2, 1_1)$. -/
def tree7_2 : BinaryTreeShape ℕ := joinDisjointTrees tree6_2 tree1_1
/-- Topology $7_3$: $7$-leaf tree with root split $(6_3, 1_1)$. -/
def tree7_3 : BinaryTreeShape ℕ := joinDisjointTrees tree6_3 tree1_1
/-- Topology $7_4$: $7$-leaf tree with root split $(6_4, 1_1)$. -/
def tree7_4 : BinaryTreeShape ℕ := joinDisjointTrees tree6_4 tree1_1
/-- Topology $7_5$: $7$-leaf tree with root split $(6_5, 1_1)$. -/
def tree7_5 : BinaryTreeShape ℕ := joinDisjointTrees tree6_5 tree1_1
/-- Topology $7_6$: $7$-leaf tree with root split $(6_6, 1_1)$. -/
def tree7_6 : BinaryTreeShape ℕ := joinDisjointTrees tree6_6 tree1_1
/-- Topology $7_7$: $7$-leaf tree with root split $(5_1, 2_1)$. -/
def tree7_7 : BinaryTreeShape ℕ := joinDisjointTrees tree5_1 tree2_1
/-- Topology $7_8$: $7$-leaf tree with root split $(5_2, 2_1)$. -/
def tree7_8 : BinaryTreeShape ℕ := joinDisjointTrees tree5_2 tree2_1
/-- Topology $7_9$: $7$-leaf tree with root split $(5_3, 2_1)$. -/
def tree7_9 : BinaryTreeShape ℕ := joinDisjointTrees tree5_3 tree2_1
/-- Topology $7_{10}$: $7$-leaf tree with root split $(4_1, 3_1)$. -/
def tree7_10 : BinaryTreeShape ℕ := joinDisjointTrees tree4_1 tree3_1
/-- Topology $7_{11}$: $7$-leaf tree with root split $(4_2, 3_1)$. -/
def tree7_11 : BinaryTreeShape ℕ := joinDisjointTrees tree4_2 tree3_1

/-- All 23 representative unlabeled topologies of size $3 \le n \le 7$. -/
def table1Trees : List (BinaryTreeShape ℕ) :=
  [ tree3_1, tree4_1, tree4_2, tree5_1, tree5_2, tree5_3, tree6_1, tree6_2, tree6_3, tree6_4,
    tree6_5, tree6_6, tree7_1, tree7_2, tree7_3, tree7_4, tree7_5, tree7_6, tree7_7, tree7_8,
    tree7_9, tree7_10, tree7_11 ]

theorem isLeafLabeledTree_table1Trees : ∀ S ∈ table1Trees, IsLeafLabeledTree S := by decide
/-- Pairwise distinctness of the 23 canonical unlabeled tree topologies in `table1Trees`. -/
theorem table1Trees_unlabeled_nodup : (table1Trees.map unlabeledCanonical).Nodup := by decide
/-- Pairwise non-isomorphism under `SameUnlabeledTopology` of all 23 trees in `table1Trees`. -/
theorem table1Trees_pairwise_noniso :
    table1Trees.Pairwise (fun S T ↦ ¬ SameUnlabeledTopology S T) := by
  simpa only [List.Nodup, List.pairwise_map, ← ne_eq,
    ← sameUnlabeledTopology_iff_unlabeledCanonical_eq.not] using table1Trees_unlabeled_nodup
/-- Leaf cardinalities of `table1Trees`, matching Wedderburn–Etherington counts 1, 2, 3, 6, 11. -/
theorem table1Trees_leaf_cards :
    table1Trees.map (fun S ↦ (leafFinset S).card) =
      [3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by decide
/-- Verification of every pair $(c(S), h(S))$ for all 23 topologies of size $3 \le n \le 7$. -/
theorem table1_counts :
    table1Trees.map (fun S ↦ (numMatchingAncestralConfigs S, numLabeledHistories S)) =
      [ (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (6, 3), (5, 1), (6, 2), (7, 3), (8, 4), (10, 8),
        (9, 6), (6, 1), (7, 2), (8, 3), (9, 4), (11, 8), (10, 6), (10, 5), (12, 10), (14, 15),
        (12, 10), (15, 20) ] := by
  rw [List.map_congr_left fun S hS ↦ congrArg₂ Prod.mk
    (numMatchingAncestralConfigs_eq_fastNumConfigs (isLeafLabeledTree_table1Trees S hS))
    (numLabeledHistories_eq_fastNumHistories (isLeafLabeledTree_table1Trees S hS))]; decide

private theorem existsUnique_of_mem_map_canonical {α : Type*} {L : List (BinaryTreeShape ℕ)}
    (hnd : (L.map unlabeledCanonical).Nodup) {S : BinaryTreeShape α}
    (hmem : unlabeledCanonical S ∈ L.map unlabeledCanonical) :
    ∃! T, T ∈ L ∧ SameUnlabeledTopology S T := by
  rcases List.mem_map.mp hmem with ⟨T, hT, hTeq⟩
  refine ⟨T, ⟨hT, sameUnlabeledTopology_iff_unlabeledCanonical_eq.mpr hTeq.symm⟩, ?_⟩
  rintro T' ⟨hT', hST'⟩
  have heqc : unlabeledCanonical T' = unlabeledCanonical T :=
    (sameUnlabeledTopology_iff_unlabeledCanonical_eq.mp hST').symm.trans hTeq.symm
  clear hTeq hST' hmem; induction L with
  | nil => cases hT
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hT' with rfl | h1 <;> rcases List.mem_cons.mp hT with rfl | h2
    exacts [rfl, absurd ⟨T, h2, heqc.symm⟩ hnd.1, absurd ⟨T', h1, heqc⟩ hnd.1, ih hnd.2 h2 h1]

private theorem mem_table1_of_mem_enumUnlabeled :
    ∀ u ∈ enumUnlabeled 3 ++ enumUnlabeled 4 ++ enumUnlabeled 5 ++
        enumUnlabeled 6 ++ enumUnlabeled 7,
      u ∈ table1Trees.map unlabeledCanonical := by decide

/-- Every uniquely leaf-labeled binary tree with $3 \le n \le 7$ leaves has the same unlabeled
topology as a unique representative in `table1Trees`. -/
theorem existsUnique_table1Trees_sameUnlabeledTopology {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (h3 : 3 ≤ (leafFinset S).card) (h7 : (leafFinset S).card ≤ 7) :
    ∃! T, T ∈ table1Trees ∧ SameUnlabeledTopology S T := by
  have hcard : (leafFinset S).card = S.numBranches + 1 :=
    card_leafFinset_eq_numBranches_add_one hS
  have h0 := unlabeledCanonical_mem_enumUnlabeled S
  have hmem_enum : unlabeledCanonical S ∈ enumUnlabeled 3 ++ enumUnlabeled 4 ++
      enumUnlabeled 5 ++ enumUnlabeled 6 ++ enumUnlabeled 7 := by
    rcases (by omega : S.numBranches + 1 = 3 ∨ S.numBranches + 1 = 4 ∨
      S.numBranches + 1 = 5 ∨ S.numBranches + 1 = 6 ∨ S.numBranches + 1 = 7) with
      h | h | h | h | h <;> rw [h] at h0 <;> simp [h0]
  exact existsUnique_of_mem_map_canonical table1Trees_unlabeled_nodup
    (mem_table1_of_mem_enumUnlabeled _ hmem_enum)

/-- Topology $8_1$: the $8$-leaf caterpillar tree. -/
def tree8_1 : BinaryTreeShape ℕ := joinDisjointTrees tree7_1 tree1_1
/-- Topology $8_2$: $8$-leaf tree with root split $(7_2, 1_1)$. -/
def tree8_2 : BinaryTreeShape ℕ := joinDisjointTrees tree7_2 tree1_1
/-- Topology $8_3$: $8$-leaf tree with root split $(7_3, 1_1)$. -/
def tree8_3 : BinaryTreeShape ℕ := joinDisjointTrees tree7_3 tree1_1
/-- Topology $8_4$: $8$-leaf tree with root split $(7_4, 1_1)$. -/
def tree8_4 : BinaryTreeShape ℕ := joinDisjointTrees tree7_4 tree1_1
/-- Topology $8_5$: $8$-leaf tree with root split $(7_5, 1_1)$. -/
def tree8_5 : BinaryTreeShape ℕ := joinDisjointTrees tree7_5 tree1_1
/-- Topology $8_6$: $8$-leaf tree with root split $(7_6, 1_1)$. -/
def tree8_6 : BinaryTreeShape ℕ := joinDisjointTrees tree7_6 tree1_1
/-- Topology $8_7$: $8$-leaf tree with root split $(7_7, 1_1)$. -/
def tree8_7 : BinaryTreeShape ℕ := joinDisjointTrees tree7_7 tree1_1
/-- Topology $8_8$: $8$-leaf tree with root split $(7_8, 1_1)$. -/
def tree8_8 : BinaryTreeShape ℕ := joinDisjointTrees tree7_8 tree1_1
/-- Topology $8_9$: $8$-leaf tree with root split $(7_9, 1_1)$. -/
def tree8_9 : BinaryTreeShape ℕ := joinDisjointTrees tree7_9 tree1_1
/-- Topology $8_{10}$: $8$-leaf tree with root split $(7_{10}, 1_1)$. -/
def tree8_10 : BinaryTreeShape ℕ := joinDisjointTrees tree7_10 tree1_1
/-- Topology $8_{11}$: $8$-leaf tree with root split $(7_{11}, 1_1)$. -/
def tree8_11 : BinaryTreeShape ℕ := joinDisjointTrees tree7_11 tree1_1
/-- Topology $8_{12}$: $8$-leaf tree with root split $(6_1, 2_1)$. -/
def tree8_12 : BinaryTreeShape ℕ := joinDisjointTrees tree6_1 tree2_1
/-- Topology $8_{13}$: $8$-leaf tree with root split $(6_2, 2_1)$. -/
def tree8_13 : BinaryTreeShape ℕ := joinDisjointTrees tree6_2 tree2_1
/-- Topology $8_{14}$: $8$-leaf tree with root split $(6_3, 2_1)$. -/
def tree8_14 : BinaryTreeShape ℕ := joinDisjointTrees tree6_3 tree2_1
/-- Topology $8_{15}$: $8$-leaf tree with root split $(6_4, 2_1)$. -/
def tree8_15 : BinaryTreeShape ℕ := joinDisjointTrees tree6_4 tree2_1
/-- Topology $8_{16}$: $8$-leaf tree with root split $(6_5, 2_1)$. -/
def tree8_16 : BinaryTreeShape ℕ := joinDisjointTrees tree6_5 tree2_1
/-- Topology $8_{17}$: $8$-leaf tree with root split $(6_6, 2_1)$. -/
def tree8_17 : BinaryTreeShape ℕ := joinDisjointTrees tree6_6 tree2_1
/-- Topology $8_{18}$: $8$-leaf tree with root split $(5_1, 3_1)$. -/
def tree8_18 : BinaryTreeShape ℕ := joinDisjointTrees tree5_1 tree3_1
/-- Topology $8_{19}$: $8$-leaf tree with root split $(5_2, 3_1)$. -/
def tree8_19 : BinaryTreeShape ℕ := joinDisjointTrees tree5_2 tree3_1
/-- Topology $8_{20}$: $8$-leaf tree with root split $(5_3, 3_1)$. -/
def tree8_20 : BinaryTreeShape ℕ := joinDisjointTrees tree5_3 tree3_1
/-- Topology $8_{21}$: $8$-leaf tree with root split $(4_1, 4_1)$. -/
def tree8_21 : BinaryTreeShape ℕ := joinDisjointTrees tree4_1 tree4_1
/-- Topology $8_{22}$: $8$-leaf tree with root split $(4_2, 4_1)$. -/
def tree8_22 : BinaryTreeShape ℕ := joinDisjointTrees tree4_2 tree4_1
/-- Topology $8_{23}$: the $8$-leaf balanced tree with root split $(4_2, 4_2)$. -/
def tree8_23 : BinaryTreeShape ℕ := joinDisjointTrees tree4_2 tree4_2

/-- All 23 representative unlabeled topologies of size $n = 8$. -/
def table2Trees : List (BinaryTreeShape ℕ) :=
  [ tree8_1, tree8_2, tree8_3, tree8_4, tree8_5, tree8_6, tree8_7, tree8_8, tree8_9, tree8_10,
    tree8_11, tree8_12, tree8_13, tree8_14, tree8_15, tree8_16, tree8_17, tree8_18, tree8_19,
    tree8_20, tree8_21, tree8_22, tree8_23 ]

theorem isLeafLabeledTree_table2Trees : ∀ S ∈ table2Trees, IsLeafLabeledTree S := by decide
/-- Pairwise distinctness of the 23 canonical unlabeled tree topologies in `table2Trees`. -/
theorem table2Trees_unlabeled_nodup : (table2Trees.map unlabeledCanonical).Nodup := by decide
/-- Pairwise non-isomorphism under `SameUnlabeledTopology` of all 23 trees in `table2Trees`. -/
theorem table2Trees_pairwise_noniso :
    table2Trees.Pairwise (fun S T ↦ ¬ SameUnlabeledTopology S T) := by
  simpa only [List.Nodup, List.pairwise_map, ← ne_eq,
    ← sameUnlabeledTopology_iff_unlabeledCanonical_eq.not] using table2Trees_unlabeled_nodup
/-- Every tree in `table2Trees` has $8$ leaves, matching Wedderburn–Etherington count 23. -/
theorem table2Trees_leaf_cards :
    table2Trees.map (fun S ↦ (leafFinset S).card) = List.replicate 23 8 := by decide
/-- Verification of every pair $(c(S), h(S))$ for all 23 topologies of size $n = 8$. -/
theorem table2_counts :
    table2Trees.map (fun S ↦ (numMatchingAncestralConfigs S, numLabeledHistories S)) =
      [ (7, 1), (8, 2), (9, 3), (10, 4), (12, 8), (11, 6), (11, 5), (13, 10), (15, 15), (13, 10),
        (16, 20), (12, 6), (14, 12), (16, 18), (18, 24), (22, 48), (20, 36), (15, 15), (18, 30),
        (21, 45), (16, 20), (20, 40), (25, 80) ] := by
  rw [List.map_congr_left fun S hS ↦ congrArg₂ Prod.mk
    (numMatchingAncestralConfigs_eq_fastNumConfigs (isLeafLabeledTree_table2Trees S hS))
    (numLabeledHistories_eq_fastNumHistories (isLeafLabeledTree_table2Trees S hS))]; decide

private theorem mem_table2_of_mem_enumUnlabeled :
    ∀ u ∈ enumUnlabeled 8, u ∈ table2Trees.map unlabeledCanonical := by decide

/-- Every uniquely leaf-labeled binary tree with $8$ leaves has the same unlabeled topology as a
unique representative in `table2Trees`. -/
theorem existsUnique_table2Trees_sameUnlabeledTopology {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (h8 : (leafFinset S).card = 8) :
    ∃! T, T ∈ table2Trees ∧ SameUnlabeledTopology S T := by
  have hcard : S.numBranches + 1 = 8 := by
    rw [← card_leafFinset_eq_numBranches_add_one hS, h8]
  exact existsUnique_of_mem_map_canonical table2Trees_unlabeled_nodup
    (mem_table2_of_mem_enumUnlabeled _ (hcard ▸ unlabeledCanonical_mem_enumUnlabeled S))

end Papers.arxiv_2111_10456
