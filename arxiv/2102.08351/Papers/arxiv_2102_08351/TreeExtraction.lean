module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongeun Kim, Sven Leyffer, Prasanna
   Balaprakash, "Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and
   Heuristics", arXiv:2102.08351 (v2), https://arxiv.org/abs/2102.08351. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08351.TreeDefiningCuts

import Mathlib.Tactic.Linarith

/-!
# Expression-Tree Extraction and Active Subtree Structure

Proves structural properties of binary assignments satisfying the improved tree-defining system
`(7a)--(7b)` together with `(18a)--(18b)` (`arXiv:2102.08351v2`, Sections 1.1, 2.3, 2.4.1, and 3.1):

- **Active node set (`isActiveNode`, `activeNodeSet`)**: characterizes nodes `n ∈ N.nodes` assigned
  a unique operator/operand (`existsUnique_op_of_active`, `assignedOp`), and proves that
  `∑_{(n, o) ∈ Y} y_n^o = (activeNodeSet N P y).card` (`sum_validPairs_eq_card_activeNodeSet`).
- **Connected rooted tree structure**: every active node `n > 1` has an active nonterminal parent
  `n / 2` (`parent_active_of_improvedTree`), the root node `1` is necessarily active
  (`root_active_of_improvedTree`), and active nonterminals activate their children strictly
  according to operator arity (`active_children_of_improvedTree`).
- **Canonical symbolic expression extraction (`extractSymExpr`)**: recovers the unique `SymExpr d`
  subtree rooted at every active node (`extractSymExpr_eq_binary`, `extractSymExpr_eq_unary`,
  `extractSymExpr_eq_var`, `extractSymExpr_eq_cst`).

## Main declarations

- `Papers.«arxiv-2102.08351».isActiveNode`, `Papers.«arxiv-2102.08351».activeNodeSet`,
  `Papers.«arxiv-2102.08351».existsUnique_op_of_active`,
  `Papers.«arxiv-2102.08351».assignedOp`,
  `Papers.«arxiv-2102.08351».sum_validPairs_eq_card_activeNodeSet`.
- `Papers.«arxiv-2102.08351».parent_active_of_improvedTree`,
  `Papers.«arxiv-2102.08351».root_active_of_improvedTree`,
  `Papers.«arxiv-2102.08351».active_children_of_improvedTree`.
- `Papers.«arxiv-2102.08351».extractSymExpr`,
  `Papers.«arxiv-2102.08351».extractSymExpr_eq_binary`,
  `Papers.«arxiv-2102.08351».extractSymExpr_eq_unary`,
  `Papers.«arxiv-2102.08351».extractSymExpr_eq_var`,
  `Papers.«arxiv-2102.08351».extractSymExpr_eq_cst`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.3 (line 569): $\sum_{(n,o) \in \mathcal{Y}} y_n^o$ active node count.
- Section 2.4.1 (`\label{sec:treedef}`, `(7a)--(7b)`): valid rooted expression-tree structure.
- Section 3.1 (`\label{sec:heur-basic}`, lines 1227--1228): $\mathcal{N}_{\mathrm{active}}(\bar{y})$
  and $o(n, \bar{y})$.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

section TreeExtraction

variable {d : ℕ}

/-- A node `n ∈ N.nodes` is active under a binary assignment `y` if `opSum y n (opSet P) = 1`. -/
def isActiveNode (y : AssignMap d) (P : Finset (ExprOp d)) (n : ℕ) : Prop :=
  opSum y n (ExprOp.opSet P) = 1

lemma isActiveNode_def (y : AssignMap d) (P : Finset (ExprOp d)) (n : ℕ) :
    isActiveNode y P n = (opSum y n (ExprOp.opSet P) = 1) := rfl

lemma isActiveNode_iff {y : AssignMap d} {P : Finset (ExprOp d)} {n : ℕ} :
    isActiveNode y P n ↔ opSum y n (ExprOp.opSet P) = 1 := Iff.rfl

/-- Finite set $\mathcal{N}_{\mathrm{active}}(y) = \{n \in \mathcal{N} \mid \mathrm{isActiveNode}\,
y\, P\, n\}$ of active nodes under `y` (Section 3.1, line 1227). -/
noncomputable def activeNodeSet (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) : Finset ℕ := by
  classical
  exact N.nodes.filter (fun n ↦ isActiveNode y P n)

@[simp] lemma mem_activeNodeSet {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    {n : ℕ} :
    n ∈ activeNodeSet N P y ↔ n ∈ N.nodes ∧ isActiveNode y P n := by
  classical
  simp [activeNodeSet]

/-- Under `IsValidBinaryY` and `SatisfiesAtMostOneOp`, at any node `n ∈ N.nodes`,
if `isActiveNode y P n` holds there is a unique `(o ∈ opSet P)` with `y n o = 1`. -/
theorem existsUnique_op_of_active {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) {n : ℕ} (hn : n ∈ N.nodes)
    (hact : isActiveNode y P n) :
    ∃! o ∈ ExprOp.opSet P, y n o = 1 := by
  classical
  have hex : ∃ o ∈ ExprOp.opSet P, y n o ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : opSum y n (ExprOp.opSet P) = 0 := Finset.sum_eq_zero hall
    rw [isActiveNode, h0] at hact
    norm_num at hact
  obtain ⟨o₀, ho₀_mem, ho₀_ne⟩ := hex
  have ho₀_one : y n o₀ = 1 := (hy.isBinary n o₀).eq_one_of_ne_zero ho₀_ne
  refine ⟨o₀, ⟨ho₀_mem, ho₀_one⟩, fun o ⟨ho_mem, ho_one⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hle : y n o₀ + y n o ≤ opSum y n (ExprOp.opSet P) := by
    have hsub : ({o₀, o} : Finset (ExprOp d)) ⊆ ExprOp.opSet P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_le : ∑ x ∈ ({o₀, o} : Finset (ExprOp d)), y n x ≤ opSum y n (ExprOp.opSet P) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hy.isValidRelaxY.nonneg n x
    simpa [Finset.sum_pair (Ne.symm hne)] using hsum_le
  have := h1 n hn
  linarith

/-- Under `IsValidBinaryY` and `SatisfiesAtMostOneOp`, if node `n ∈ N.nodes` is not active
then `y n o = 0` for every `o ∈ opSet P`. -/
lemma op_eq_zero_of_not_active {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) {n : ℕ} (hn : n ∈ N.nodes)
    (hnot : ¬ isActiveNode y P n) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P) :
    y n o = 0 := by
  by_contra hne
  have h1o : y n o = 1 := (hy.isBinary n o).eq_one_of_ne_zero hne
  have hge : 1 ≤ opSum y n (ExprOp.opSet P) := by
    simpa [opSum_def, h1o] using
      Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho
  exact hnot (le_antisymm (h1 n hn) hge)

/-- Operator/operand $o(n, y) \in \mathcal{O}$ assigned to an active node `n` under `y`
(Section 3.1, line 1228; defaults to `.cst` outside active nodes). -/
noncomputable def assignedOp (P : Finset (ExprOp d)) (y : AssignMap d) (n : ℕ) : ExprOp d := by
  classical
  exact if h : ∃ o ∈ ExprOp.opSet P, y n o = 1 then Classical.choose h else .cst

lemma assignedOp_spec {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) (hact : isActiveNode y P n) :
    assignedOp P y n ∈ ExprOp.opSet P ∧ y n (assignedOp P y n) = 1 := by
  classical
  obtain ⟨o, ⟨ho, hyno⟩, _⟩ := existsUnique_op_of_active hy h1 hn hact
  have hex : ∃ o' ∈ ExprOp.opSet P, y n o' = 1 := ⟨o, ho, hyno⟩
  rw [assignedOp, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

lemma assignedOp_eq_of_eq_one {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P) (hyno : y n o = 1) :
    assignedOp P y n = o := by
  have hge : 1 ≤ opSum y n (ExprOp.opSet P) := by
    simpa [opSum_def, hyno] using
      Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho
  have hact : isActiveNode y P n := le_antisymm (h1 n hn) hge
  have huniq := existsUnique_op_of_active hy h1 hn hact
  exact huniq.unique (assignedOp_spec hy h1 hn hact) ⟨ho, hyno⟩

/-- On any binary assignment satisfying `(18a)`, the sparsity regularizer sum
`∑ p ∈ N.validPairs P, y p.1 p.2` equals `((activeNodeSet N P y).card : ℝ)`. -/
theorem sum_validPairs_eq_card_activeNodeSet {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) :
    ∑ p ∈ N.validPairs P, y p.1 p.2 = ((activeNodeSet N P y).card : ℝ) := by
  classical
  rw [sum_validPairs_eq_sum_opSum hy.2]
  have hterm : ∀ n ∈ N.nodes, opSum y n (ExprOp.opSet P) =
      if n ∈ activeNodeSet N P y then 1 else 0 := by
    intro n hn
    by_cases hact : isActiveNode y P n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_activeNodeSet.mpr ⟨hn, hact⟩) h]
      exact isActiveNode_iff.mp hact
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (mem_activeNodeSet.mp h).2 hact]
      exact Finset.sum_eq_zero fun o ho ↦ op_eq_zero_of_not_active hy h1 hn hact ho
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hfilt : N.nodes.filter (fun n ↦ n ∈ activeNodeSet N P y) = activeNodeSet N P y := by
    ext n; simp [mem_activeNodeSet]
  rw [hfilt]

/-- Under `IsValidBinaryY` and `SatisfiesImprovedTree`, every active node `n > 1` in `N.nodes`
has an active nonterminal parent `n / 2`. -/
theorem parent_active_of_improvedTree {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (himp : SatisfiesImprovedTree N P y) {n : ℕ} (hn : n ∈ N.nodes)
    (hn1 : 1 < n) (hact : isActiveNode y P n) :
    n / 2 ∈ N.nonterminals ∧ isActiveNode y P (n / 2) := by
  have hp_nodes : n / 2 ∈ N.nodes := N.parent_mem n hn hn1
  have hp_nt : n / 2 ∈ N.nonterminals := by
    rw [FullHeapTree.mem_nonterminals]
    refine ⟨hp_nodes, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rwa [show 2 * (n / 2) = n by omega]
    · have h2n1 : 2 * (n / 2) + 1 = n := by omega
      exact (N.full_children (n / 2) hp_nodes).mpr (h2n1.symm ▸ hn)
  have hsum_le1 : opSum y (n / 2) (ExprOp.opSet P) ≤ 1 := himp.1 (n / 2) hp_nodes
  refine ⟨hp_nt, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h7b := himp.2.2.2 (n / 2) hp_nt
    rw [show 2 * (n / 2) = n by omega] at h7b
    rw [isActiveNode] at hact ⊢
    have hB_le : opSum y (n / 2) (ExprOp.binSet P) ≤ opSum y (n / 2) (ExprOp.opSet P) := by
      rw [opSum_bin_add_un_leaf]
      exact le_add_of_nonneg_right (opSum_nonneg_of_relax hy.isValidRelaxY _ _)
    linarith
  · have h7a := himp.2.2.1 (n / 2) hp_nt
    rw [show 2 * (n / 2) + 1 = n by omega] at h7a
    rw [isActiveNode] at hact ⊢
    have hBU_le : opSum y (n / 2) (ExprOp.binSet P ∪ ExprOp.unSet P) ≤
        opSum y (n / 2) (ExprOp.opSet P) := by
      rw [opSum_bin_un_add_leaf]
      exact le_add_of_nonneg_right (opSum_nonneg_of_relax hy.isValidRelaxY _ _)
    linarith

/-- Under `IsValidBinaryY` and `SatisfiesImprovedTree`, the root node `1` is necessarily active!
This proves that `(7a)--(7b)` forces a single connected rooted expression tree with zero orphan
subtrees. -/
theorem root_active_of_improvedTree {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (himp : SatisfiesImprovedTree N P y) :
    isActiveNode y P 1 := by
  have hex_act : ∃ n ∈ N.nodes, isActiveNode y P n := by
    by_contra hnone
    push Not at hnone
    have hbin_sum : ∀ n ∈ N.nodes, opSum y n (ExprOp.opSet P) = 0 := by
      intro n hn
      by_contra hne0
      have hex_o : ∃ o ∈ ExprOp.opSet P, y n o ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (Finset.sum_eq_zero hall)
      obtain ⟨o, ho_mem, ho_ne⟩ := hex_o
      have ho_one : y n o = 1 := (hy.isBinary n o).eq_one_of_ne_zero ho_ne
      have hge : 1 ≤ opSum y n (ExprOp.opSet P) := by
        simpa [opSum_def, ho_one] using
          Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho_mem
      exact hnone n hn (le_antisymm (himp.1 n hn) hge)
    have hzero : ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hle : y n (.var j) ≤ opSum y n (ExprOp.opSet P) :=
        Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x)
          (ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var j)))
      have h0 := hy.isValidRelaxY.nonneg n (.var j)
      linarith [hbin_sum n hn]
    have h1 := himp.2.1
    rw [satisfiesAtLeastOneVar_def, hzero] at h1
    norm_num at h1
  obtain ⟨n, hn, hact⟩ := hex_act
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn_pos := N.pos_mem n hn
    rcases eq_or_lt_of_le hn_pos with rfl | hn1
    · exact hact
    · exact ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
        (N.parent_mem n hn hn1) (parent_active_of_improvedTree hy himp hn hn1 hact).2

/-- Recursive extraction of a symbolic expression tree `SymExpr d` rooted at `n` from an
assignment `(y, c)` on `(N, P)`. Uses classical choice over `{o ∈ opSet P | y n o = 1}`
guarded by `n ∈ N.nodes` and bounded recursion on `(N.nodes.sup id + 1) - n`. -/
noncomputable def extractSymExpr (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) (c : ℕ → ℝ) (n : ℕ) : SymExpr d := by
  classical
  exact if h : n ∈ N.nodes ∧ ∃ o ∈ ExprOp.opSet P, y n o = 1 then
    let o := Classical.choose h.2
    if hnt : n ∈ N.nonterminals then
      if o.isBinary then
        SymExpr.binary o
          (extractSymExpr N P y c (2 * n))
          (extractSymExpr N P y c (2 * n + 1))
      else if o.isUnary then
        SymExpr.unary o (extractSymExpr N P y c (2 * n + 1))
      else match o with
        | .var j => SymExpr.var j
        | _ => SymExpr.cst (c n)
    else
      match o with
      | .var j => SymExpr.var j
      | _ => SymExpr.cst (c n)
  else SymExpr.cst (c n)
termination_by (N.nodes.sup id + 1) - n
decreasing_by
  all_goals
    have hn_pos : 1 ≤ n := N.pos_mem n h.1
    have hchildren := FullHeapTree.child_mem_of_nonterminal hnt
    have hsup1 : 2 * n + 1 ≤ N.nodes.sup id := Finset.le_sup (f := id) hchildren.2
    omega

/-- Under `IsValidBinaryY` and `SatisfiesImprovedTree`, every active node's children are active if
and only if the assigned operator requires them (`(7a)` and `(7b)`). -/
lemma active_children_of_improvedTree {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (himp : SatisfiesImprovedTree N P y) {n : ℕ}
    (hnt : n ∈ N.nonterminals) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P) (hyno : y n o = 1) :
    (o.isBinary = true → isActiveNode y P (2 * n) ∧ isActiveNode y P (2 * n + 1)) ∧
      (o.isUnary = true → ¬ isActiveNode y P (2 * n) ∧ isActiveNode y P (2 * n + 1)) ∧
      (o.isLeaf = true → ¬ isActiveNode y P (2 * n) ∧ ¬ isActiveNode y P (2 * n + 1)) := by
  have hn : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
  have hsum_le : opSum y n (ExprOp.opSet P) ≤ 1 := himp.1 n hn
  have hsum_ge : 1 ≤ opSum y n (ExprOp.opSet P) := by
    simpa [opSum_def, hyno] using
      Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho
  have hact_n : isActiveNode y P n := le_antisymm hsum_le hsum_ge
  have huniq := existsUnique_op_of_active hy himp.1 hn hact_n
  have hy_other : ∀ o' ∈ ExprOp.opSet P, o' ≠ o → y n o' = 0 := by
    intro o' ho' hne
    by_contra h0
    have h1o' : y n o' = 1 := (hy.isBinary n o').eq_one_of_ne_zero h0
    exact hne (huniq.unique ⟨ho', h1o'⟩ ⟨ho, hyno⟩)
  have h7a := himp.2.2.1 n hnt
  have h7b := himp.2.2.2 n hnt
  have hzero_sub : ∀ S ⊆ ExprOp.opSet P, o ∉ S → opSum y n S = 0 := fun S hS hoS ↦
    Finset.sum_eq_zero fun x hx ↦ hy_other x (hS hx) (fun heq ↦ hoS (heq ▸ hx))
  have hone_sub : ∀ S ⊆ ExprOp.opSet P, o ∈ S → opSum y n S = 1 := fun S hS hoS ↦ by
    rw [opSum_def, Finset.sum_eq_single o]
    · exact hyno
    · intro x hx hne; exact hy_other x (hS hx) hne
    · intro h; exact absurd hoS h
  have hBU_sub : ExprOp.binSet P ∪ ExprOp.unSet P ⊆ ExprOp.opSet P :=
    Finset.subset_union_left
  have hB_sub : ExprOp.binSet P ⊆ ExprOp.opSet P :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  refine ⟨fun hb ↦ ?_, fun hu ↦ ?_, fun hl ↦ ?_⟩
  · have hoP : o ∈ P := by
      rcases ExprOp.mem_opSet_iff.mp ho with ⟨hp, _⟩ | hl
      · exact hp
      · exfalso
        rw [ExprOp.isLeaf_eq_false_of_isBinary hb] at hl
        exact Bool.false_ne_true hl
    have hoB : o ∈ ExprOp.binSet P := ExprOp.mem_binSet.mpr ⟨hoP, hb⟩
    have hoBU : o ∈ ExprOp.binSet P ∪ ExprOp.unSet P := Finset.mem_union_left _ hoB
    exact ⟨by rw [isActiveNode, ← h7b]; exact hone_sub _ hB_sub hoB,
      by rw [isActiveNode, ← h7a]; exact hone_sub _ hBU_sub hoBU⟩
  · have hoP : o ∈ P := by
      rcases ExprOp.mem_opSet_iff.mp ho with ⟨hp, _⟩ | hl
      · exact hp
      · exfalso
        rw [ExprOp.isLeaf_eq_false_of_isUnary hu] at hl
        exact Bool.false_ne_true hl
    have hoU : o ∈ ExprOp.unSet P := ExprOp.mem_unSet.mpr ⟨hoP, hu⟩
    have hoBU : o ∈ ExprOp.binSet P ∪ ExprOp.unSet P := Finset.mem_union_right _ hoU
    have hnoB : o ∉ ExprOp.binSet P := fun h ↦
      ExprOp.not_isBinary_and_isUnary (ExprOp.mem_binSet.mp h).2 hu
    refine ⟨?_, by rw [isActiveNode, ← h7a]; exact hone_sub _ hBU_sub hoBU⟩
    rw [isActiveNode, ← h7b, hzero_sub _ hB_sub hnoB]
    norm_num
  · have hnoB : o ∉ ExprOp.binSet P := fun h ↦ by
      have hb := (ExprOp.mem_binSet.mp h).2
      rw [ExprOp.isBinary_eq_false_of_isLeaf hl] at hb
      exact Bool.false_ne_true hb
    have hnoBU : o ∉ ExprOp.binSet P ∪ ExprOp.unSet P := by
      rw [Finset.mem_union, not_or]
      refine ⟨hnoB, fun h ↦ ?_⟩
      have hu := (ExprOp.mem_unSet.mp h).2
      rw [ExprOp.isUnary_eq_false_of_isLeaf hl] at hu
      exact Bool.false_ne_true hu
    refine ⟨?_, ?_⟩
    · rw [isActiveNode, ← h7b, hzero_sub _ hB_sub hnoB]; norm_num
    · rw [isActiveNode, ← h7a, hzero_sub _ hBU_sub hnoBU]; norm_num

private lemma extractSymExpr_choose_eq {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P) (hyno : y n o = 1) :
    ∀ h : n ∈ N.nodes ∧ ∃ o' ∈ ExprOp.opSet P, y n o' = 1,
      @Classical.choose _ _ h.2 = o := by
  intro h
  have hsum_le : opSum y n (ExprOp.opSet P) ≤ 1 := h1 n hn
  have hsum_ge : 1 ≤ opSum y n (ExprOp.opSet P) := by
    simpa [opSum_def, hyno] using
      Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) ho
  have hact : isActiveNode y P n := le_antisymm hsum_le hsum_ge
  have huniq := existsUnique_op_of_active hy h1 hn hact
  have hspec := Classical.choose_spec h.2
  exact huniq.unique hspec ⟨ho, hyno⟩

lemma extractSymExpr_eq_binary {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (c : ℕ → ℝ) {n : ℕ} (hnt : n ∈ N.nonterminals) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P)
    (hyno : y n o = 1) (hb : o.isBinary = true) :
    extractSymExpr N P y c n =
      SymExpr.binary o (extractSymExpr N P y c (2 * n)) (extractSymExpr N P y c (2 * n + 1)) := by
  classical
  have hn : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
  have hcond : n ∈ N.nodes ∧ ∃ o' ∈ ExprOp.opSet P, y n o' = 1 := ⟨hn, o, ho, hyno⟩
  rw [extractSymExpr, dite_eq_left_of_eq_true (eq_true hcond)]
  rw [dite_eq_left_of_eq_true (eq_true hnt)]
  have ho_eq : Classical.choose hcond.2 = o :=
    extractSymExpr_choose_eq hy h1 hn ho hyno hcond
  simp [ho_eq, hb]

lemma extractSymExpr_eq_unary {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (c : ℕ → ℝ) {n : ℕ} (hnt : n ∈ N.nonterminals) {o : ExprOp d} (ho : o ∈ ExprOp.opSet P)
    (hyno : y n o = 1) (hu : o.isUnary = true) :
    extractSymExpr N P y c n = SymExpr.unary o (extractSymExpr N P y c (2 * n + 1)) := by
  classical
  have hn : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
  have hcond : n ∈ N.nodes ∧ ∃ o' ∈ ExprOp.opSet P, y n o' = 1 := ⟨hn, o, ho, hyno⟩
  rw [extractSymExpr, dite_eq_left_of_eq_true (eq_true hcond)]
  rw [dite_eq_left_of_eq_true (eq_true hnt)]
  have ho_eq : Classical.choose hcond.2 = o :=
    extractSymExpr_choose_eq hy h1 hn ho hyno hcond
  have hnotB : o.isBinary = false := ExprOp.isBinary_eq_false_of_isUnary hu
  simp [ho_eq, hnotB, hu]

lemma extractSymExpr_eq_var {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (c : ℕ → ℝ) {n : ℕ} (hn : n ∈ N.nodes) (j : Fin d)
    (ho : ExprOp.var j ∈ ExprOp.opSet P) (hyno : y n (ExprOp.var j) = 1) :
    extractSymExpr N P y c n = SymExpr.var j := by
  classical
  have hcond : n ∈ N.nodes ∧ ∃ o' ∈ ExprOp.opSet P, y n o' = 1 := ⟨hn, .var j, ho, hyno⟩
  rw [extractSymExpr, dite_eq_left_of_eq_true (eq_true hcond)]
  have ho_eq : Classical.choose hcond.2 = ExprOp.var j :=
    extractSymExpr_choose_eq hy h1 hn ho hyno hcond
  by_cases hnt : n ∈ N.nonterminals <;>
    simp [hnt, ho_eq, ExprOp.isBinary_var, ExprOp.isUnary_var]

lemma extractSymExpr_eq_cst {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (c : ℕ → ℝ) {n : ℕ} (hn : n ∈ N.nodes)
    (ho : ExprOp.cst ∈ ExprOp.opSet P) (hyno : y n ExprOp.cst = 1) :
    extractSymExpr N P y c n = SymExpr.cst (c n) := by
  classical
  have hcond : n ∈ N.nodes ∧ ∃ o' ∈ ExprOp.opSet P, y n o' = 1 := ⟨hn, .cst, ho, hyno⟩
  rw [extractSymExpr, dite_eq_left_of_eq_true (eq_true hcond)]
  have ho_eq : Classical.choose hcond.2 = ExprOp.cst :=
    extractSymExpr_choose_eq hy h1 hn ho hyno hcond
  by_cases hnt : n ∈ N.nonterminals <;>
    simp [hnt, ho_eq, ExprOp.isBinary_cst, ExprOp.isUnary_cst]

end TreeExtraction

end Papers.arxiv_2102_08351
