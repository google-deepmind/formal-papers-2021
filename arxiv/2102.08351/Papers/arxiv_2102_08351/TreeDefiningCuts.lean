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

public import PaperLib.Optimization.BigM.MultiChoiceMerge
public import Papers.arxiv_2102_08351.TreesAndOperators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tree-Defining Constraints and Lemma 2.1 (`lem:grammer`)

Formalizes Section 2.4.1 (`\label{sec:treedef}`) and Appendix A.1 (`\label{sec:cozad-treeconstr}`)
of `arXiv:2102.08351v2`:

- **Assignment variable sets**: binary `IsValidBinaryY`, continuous relaxation `IsValidRelaxY`,
  node assignment sums `opSum` over $\mathcal{O}$, $\mathcal{B}$, $\mathcal{U}$,
  $\mathcal{B} \cup \mathcal{U}$, and $\mathcal{L}$, and zero extension `ZeroOutsideY` outside
  $\mathcal{Y}$.
- **Tree-defining constraints**: Cozad--Sahinidis (2018) system `(18a)--(18f)`
  (`SatisfiesCozadTree`) vs. the improved system `(7a)--(7b)` together with `(18a)--(18b)`
  (`SatisfiesImprovedTree`), proving **Lemma 2.1 (`lem:grammer`)**:
  every improved binary (and continuous-relaxation) point is Cozad-feasible
  (`improvedTree_subset_cozadTree`, `improvedTree_binary_subset_cozadTree`), and the inclusion is
  strict whenever $d \ge 1$ and $\mathcal{N}$ has depth at least $1$ ($1 \in \mathcal{N} \setminus
  \mathcal{T}$, `improvedTree_ssubset_cozadTree`), with Figure 2(b) literal erratum
  `fig2_literal_violates_cozad18e` and repaired witness `fig2_repaired_tree_witness`.

## Main declarations

- `Papers.«arxiv-2102.08351».AssignMap`, `Papers.«arxiv-2102.08351».opSum`,
  `Papers.«arxiv-2102.08351».ZeroOutsideY`, `Papers.«arxiv-2102.08351».IsValidBinaryY`,
  `Papers.«arxiv-2102.08351».IsValidRelaxY`,
  `Papers.«arxiv-2102.08351».sum_validPairs_eq_sum_opSum`.
- `Papers.«arxiv-2102.08351».SatisfiesAtMostOneOp`,
  `Papers.«arxiv-2102.08351».SatisfiesAtLeastOneVar`,
  `Papers.«arxiv-2102.08351».SatisfiesImprovedTree`,
  `Papers.«arxiv-2102.08351».SatisfiesCozadTree`.
- `Papers.«arxiv-2102.08351».improvedTree_subset_cozadTree`,
  `Papers.«arxiv-2102.08351».improvedTree_binary_subset_cozadTree`,
  `Papers.«arxiv-2102.08351».improvedTree_ssubset_cozadTree`,
  `Papers.«arxiv-2102.08351».improvedTree_eq_cozadTree_of_no_nonterminals`,
  `Papers.«arxiv-2102.08351».fig2_literal_violates_cozad18e`,
  `Papers.«arxiv-2102.08351».fig2_repaired_tree_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.3 (`\label{constr:main:y}`), Section 2.4.1 (`\label{sec:treedef}`, `(7a)--(7b)`,
  `\label{fig:proof-grammar}`, `\label{lem:grammer}`).
- Appendix A.1 (`\label{sec:cozad-treeconstr}`, `(18a)--(18f)`).

## Formalization notes

- In the proof of Lemma 2.1 (`\label{lem:grammer}`, line 697) and Figure 2(b)
  (`\label{fig:proof-grammar2}`), the separating assignment $y_1^{x_1} = y_2^{x_2} = y_7^{x_3} = 1$
  violates Cozad--Sahinidis constraint `(18e)` (`\label{cozad:grammar5}`) at $n = 1$
  (`fig2_literal_violates_cozad18e`). Moving $x_2$ to node $4$ (`fig2_repaired_tree_witness`) or
  activating only node $2$ (`improvedTree_ssubset_cozadTree`) repairs the separation whenever
  $d \ge 1$ and $1 \notin \mathcal{T}$ (while for $\mathcal{N} = \{1\}$ the two binary sets
  coincide, `improvedTree_eq_cozadTree_of_no_nonterminals`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

section AssignmentMaps

variable {d : ℕ}

/-- Assignment indicator family `y : ℕ → ExprOp d → ℝ`, implicitly representing `(n, o) ↦ y^o_n`.
To match the index domain $\mathcal{Y}$, admissible assignments vanish outside `N.validPairs P`. -/
abbrev AssignMap (d : ℕ) := ℕ → ExprOp d → ℝ

/-- Sum of `y n o` over an operator/operand subset `S : Finset (ExprOp d)`. -/
def opSum (y : AssignMap d) (n : ℕ) (S : Finset (ExprOp d)) : ℝ :=
  ∑ o ∈ S, y n o

@[simp] lemma opSum_def (y : AssignMap d) (n : ℕ) (S : Finset (ExprOp d)) :
    opSum y n S = ∑ o ∈ S, y n o := rfl

/-- Zero-extension convention outside $\mathcal{Y} = N.\mathrm{validPairs}\, P$: any `(n, o) ∉ Y`
has `y n o = 0`. -/
def ZeroOutsideY (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  ∀ n o, (n, o) ∉ N.validPairs P → y n o = 0

lemma zeroOutsideY_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    ZeroOutsideY N P y ↔ ∀ n o, (n, o) ∉ N.validPairs P → y n o = 0 := Iff.rfl

/-- Binary variable restriction `y ∈ {0, 1}^{|Y|}` (`constr:main:y`), using `Optimization.IsBinary`
on `Y` and vanishing outside `Y`. -/
def IsValidBinaryY (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  (∀ p ∈ N.validPairs P, Optimization.IsBinary (y p.1 p.2)) ∧ ZeroOutsideY N P y

lemma isValidBinaryY_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    IsValidBinaryY N P y ↔
      (∀ p ∈ N.validPairs P, Optimization.IsBinary (y p.1 p.2)) ∧ ZeroOutsideY N P y := Iff.rfl

/-- Continuous relaxation restriction `y ∈ [0, 1]^{|Y|}` vanishing outside `Y`. -/
def IsValidRelaxY (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  (∀ p ∈ N.validPairs P, 0 ≤ y p.1 p.2 ∧ y p.1 p.2 ≤ 1) ∧ ZeroOutsideY N P y

lemma isValidRelaxY_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    IsValidRelaxY N P y ↔
      (∀ p ∈ N.validPairs P, 0 ≤ y p.1 p.2 ∧ y p.1 p.2 ≤ 1) ∧ ZeroOutsideY N P y := Iff.rfl

lemma IsValidBinaryY.isValidRelaxY {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) : IsValidRelaxY N P y :=
  ⟨fun p hp ↦ (hy.1 p hp).mem_Icc, hy.2⟩

lemma IsValidRelaxY.nonneg {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidRelaxY N P y) (n : ℕ) (o : ExprOp d) : 0 ≤ y n o := by
  by_cases h : (n, o) ∈ N.validPairs P
  · exact (hy.1 (n, o) h).1
  · rw [hy.2 n o h]

lemma IsValidBinaryY.isBinary {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (n : ℕ) (o : ExprOp d) : Optimization.IsBinary (y n o) := by
  by_cases h : (n, o) ∈ N.validPairs P
  · exact hy.1 (n, o) h
  · rw [hy.2 n o h]; exact Optimization.isBinary_zero

lemma opSum_union_disjoint {y : AssignMap d} {n : ℕ} {S₁ S₂ : Finset (ExprOp d)}
    (hdisj : Disjoint S₁ S₂) :
    opSum y n (S₁ ∪ S₂) = opSum y n S₁ + opSum y n S₂ :=
  Finset.sum_union hdisj

/-- Partition identity: `opSum y n (opSet P) = opSum y n (binSet P) + opSum y n (unSet P) +
opSum y n (leafSet d)`. -/
lemma opSum_opSet_eq (y : AssignMap d) (n : ℕ) (P : Finset (ExprOp d)) :
    opSum y n (ExprOp.opSet P) =
      opSum y n (ExprOp.binSet P) + opSum y n (ExprOp.unSet P) + opSum y n (ExprOp.leafSet d) := by
  rw [ExprOp.opSet_def, opSum_union_disjoint (ExprOp.disjoint_bin_un_leaf P),
    opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P)]

lemma opSum_bin_un_add_leaf (y : AssignMap d) (n : ℕ) (P : Finset (ExprOp d)) :
    opSum y n (ExprOp.opSet P) =
      opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + opSum y n (ExprOp.leafSet d) := by
  rw [ExprOp.opSet_def, opSum_union_disjoint (ExprOp.disjoint_bin_un_leaf P)]

lemma opSum_bin_add_un_leaf (y : AssignMap d) (n : ℕ) (P : Finset (ExprOp d)) :
    opSum y n (ExprOp.opSet P) =
      opSum y n (ExprOp.binSet P) + opSum y n (ExprOp.unSet P ∪ ExprOp.leafSet d) := by
  have hdisj : Disjoint (ExprOp.binSet P) (ExprOp.unSet P ∪ ExprOp.leafSet d) :=
    Finset.disjoint_union_right.mpr
      ⟨ExprOp.disjoint_binSet_unSet P, ExprOp.disjoint_binSet_leafSet P⟩
  rw [ExprOp.opSet_def, Finset.union_assoc, opSum_union_disjoint hdisj]

lemma opSum_nonneg_of_relax {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidRelaxY N P y) (n : ℕ) (S : Finset (ExprOp d)) :
    0 ≤ opSum y n S :=
  Finset.sum_nonneg fun o _ ↦ hy.nonneg n o

/-- Under `ZeroOutsideY N P y`, summing `y p.1 p.2` over `(n, o) ∈ N.validPairs P` coincides with
`∑ n ∈ N.nodes, opSum y n (ExprOp.opSet P)`. -/
lemma sum_validPairs_eq_sum_opSum {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hzero : ZeroOutsideY N P y) :
    ∑ p ∈ N.validPairs P, y p.1 p.2 = ∑ n ∈ N.nodes, opSum y n (ExprOp.opSet P) := by
  have hdisj_prod : Disjoint (N.nonterminals ×ˢ ExprOp.opSet P)
      (N.terminals ×ˢ ExprOp.leafSet d) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp N.terminals_disjoint_nonterminals
      (Finset.mem_product.mp hp2).1 (Finset.mem_product.mp hp1).1
  rw [FullHeapTree.validPairs_def, Finset.sum_union hdisj_prod, Finset.sum_product,
    Finset.sum_product, ← N.terminals_union_nonterminals,
    Finset.sum_union N.terminals_disjoint_nonterminals, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hbu0 : opSum y t (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ hzero t o fun hmem ↦ by
      rcases FullHeapTree.mem_validPairs.mp hmem with ⟨hnt, _⟩ | ⟨_, hl⟩
      · exact Finset.disjoint_left.mp N.terminals_disjoint_nonterminals ht hnt
      · exact Finset.disjoint_left.mp (ExprOp.disjoint_bin_un_leaf P) ho hl
  rw [opSum_bin_un_add_leaf, hbu0, zero_add, opSum_def]

end AssignmentMaps

/-! ### Tree-defining constraints and Lemma 2.1 (`lem:grammer`) -/

section TreeDefining

variable {d : ℕ}

/-- Cozad--Sahinidis (2018) constraint `(18a)`: at most one operator/operand is assigned to each
node `n ∈ N`. -/
def SatisfiesAtMostOneOp (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  ∀ n ∈ N.nodes, opSum y n (ExprOp.opSet P) ≤ 1

lemma satisfiesAtMostOneOp_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    SatisfiesAtMostOneOp N P y ↔ ∀ n ∈ N.nodes, opSum y n (ExprOp.opSet P) ≤ 1 := Iff.rfl

/-- Cozad--Sahinidis (2018) constraint `(18b)`: at least one independent variable `x_j` is
assigned somewhere in the expression tree. -/
def SatisfiesAtLeastOneVar (N : FullHeapTree) (y : AssignMap d) : Prop :=
  1 ≤ ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j)

lemma satisfiesAtLeastOneVar_def (N : FullHeapTree) (y : AssignMap d) :
    SatisfiesAtLeastOneVar N y = (1 ≤ ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j)) := rfl

lemma satisfiesAtLeastOneVar_iff {N : FullHeapTree} {y : AssignMap d} :
    SatisfiesAtLeastOneVar N y ↔ 1 ≤ ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j) := Iff.rfl

/-- Improved tree-defining constraints `(7a)--(7b)` together with `(18a)--(18b)` from Section
2.4.1 (`sec:treedef`):
- `(7a)`: `opSum y n (B ∪ U) = opSum y (2*n+1) O` for `n ∉ T`;
- `(7b)`: `opSum y n B = opSum y (2*n) O` for `n ∉ T`. -/
def SatisfiesImprovedTree (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  SatisfiesAtMostOneOp N P y ∧
  SatisfiesAtLeastOneVar N y ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) = opSum y (2 * n + 1) (ExprOp.opSet P)) ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.binSet P) = opSum y (2 * n) (ExprOp.opSet P))

lemma satisfiesImprovedTree_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    SatisfiesImprovedTree N P y ↔
      SatisfiesAtMostOneOp N P y ∧
      SatisfiesAtLeastOneVar N y ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) = opSum y (2 * n + 1) (ExprOp.opSet P)) ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.binSet P) = opSum y (2 * n) (ExprOp.opSet P)) := Iff.rfl

/-- Cozad--Sahinidis (2018) tree-defining constraints `(18a)--(18f)` from Appendix A.1
(`sec:cozad-treeconstr`). -/
def SatisfiesCozadTree (N : FullHeapTree) (P : Finset (ExprOp d)) (y : AssignMap d) : Prop :=
  SatisfiesAtMostOneOp N P y ∧
  SatisfiesAtLeastOneVar N y ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) ≤ opSum y (2 * n + 1) (ExprOp.opSet P)) ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.binSet P) ≤ opSum y (2 * n) (ExprOp.opSet P)) ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.unSet P ∪ ExprOp.leafSet d) ≤ 1 - opSum y (2 * n) (ExprOp.opSet P)) ∧
  (∀ n ∈ N.nonterminals,
    opSum y n (ExprOp.leafSet d) ≤ 1 - opSum y (2 * n + 1) (ExprOp.opSet P))

lemma satisfiesCozadTree_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d} :
    SatisfiesCozadTree N P y ↔
      SatisfiesAtMostOneOp N P y ∧
      SatisfiesAtLeastOneVar N y ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) ≤ opSum y (2 * n + 1) (ExprOp.opSet P)) ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.binSet P) ≤ opSum y (2 * n) (ExprOp.opSet P)) ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.unSet P ∪ ExprOp.leafSet d) ≤ 1 - opSum y (2 * n) (ExprOp.opSet P)) ∧
      (∀ n ∈ N.nonterminals,
        opSum y n (ExprOp.leafSet d) ≤ 1 - opSum y (2 * n + 1) (ExprOp.opSet P)) := Iff.rfl

/-- Forward inclusion in **Lemma 2.1 (`lem:grammer`)**: any relaxation (hence in particular any
binary) assignment satisfying `SatisfiesImprovedTree` satisfies `SatisfiesCozadTree`. -/
theorem improvedTree_subset_cozadTree (N : FullHeapTree) (P : Finset (ExprOp d)) :
    {y : AssignMap d | SatisfiesImprovedTree N P y} ⊆
      {y : AssignMap d | SatisfiesCozadTree N P y} := by
  rintro y ⟨h1, h2, h7a, h7b⟩
  refine ⟨h1, h2, fun n hn ↦ (h7a n hn).le, fun n hn ↦ (h7b n hn).le, ?_, ?_⟩
  · intro n hn
    have hn_nodes : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hn).1
    have hsum1 := h1 n hn_nodes
    rw [opSum_bin_add_un_leaf] at hsum1
    rw [← h7b n hn]
    linarith
  · intro n hn
    have hn_nodes : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hn).1
    have hsum1 := h1 n hn_nodes
    rw [opSum_bin_un_add_leaf] at hsum1
    rw [← h7a n hn]
    linarith

/-- Binary version of the forward inclusion in **Lemma 2.1 (`lem:grammer`)**. -/
theorem improvedTree_binary_subset_cozadTree (N : FullHeapTree) (P : Finset (ExprOp d)) :
    {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y} ⊆
      {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesCozadTree N P y} :=
  fun _ ⟨hy, h⟩ ↦ ⟨hy, improvedTree_subset_cozadTree N P h⟩

/-- Literal assignment stated in the proof of Lemma 2.1 and drawn in **Figure 2(b)**
(`fig:proof-grammar`): $y_1^{x_1} = y_2^{x_2} = y_7^{x_3} = 1$ and $0$ elsewhere. -/
noncomputable def fig2LiteralY (d : ℕ) (hd : 3 ≤ d) : AssignMap d := by
  classical
  exact fun n o ↦
    if (n = 1 ∧ o = ExprOp.var ⟨0, by omega⟩) ∨
       (n = 2 ∧ o = ExprOp.var ⟨1, by omega⟩) ∨
       (n = 7 ∧ o = ExprOp.var ⟨2, by omega⟩)
    then 1 else 0

/-- **Source erratum in Figure 2(b) / proof of Lemma 2.1**: the paper's literal assignment
`y₁^{x₁} = y₂^{x₂} = y₇^{x₃} = 1` violates Cozad's constraint `(18e)` (`cozad:grammar5`) at
`n = 1` (`1 = ∑_{o ∈ U ∪ L} y₁^o ≤ 1 - ∑_{o ∈ O} y₂^o = 0` is false!), as well as violating
`SatisfiesImprovedTree`. -/
theorem fig2_literal_violates_cozad18e (P : Finset (ExprOp 3)) :
    let N := FullHeapTree.completeTree 2
    let y := fig2LiteralY 3 (le_rfl)
    IsValidBinaryY N P y ∧ ¬ SatisfiesCozadTree N P y ∧ ¬ SatisfiesImprovedTree N P y := by
  classical
  intro N y
  have hy_val : ∀ n o, y n o =
      if (n = 1 ∧ o = ExprOp.var 0) ∨ (n = 2 ∧ o = ExprOp.var 1) ∨ (n = 7 ∧ o = ExprOp.var 2)
      then 1 else 0 := fun n o ↦ by
    simp only [y, fig2LiteralY]
    rfl
  have h1_in_N : 1 ∈ N.nodes := N.one_mem
  have h2_in_N : 2 ∈ N.nodes := FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
  have h7_in_N : 7 ∈ N.nodes := FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
  have h1_nt : 1 ∈ N.nonterminals :=
    FullHeapTree.mem_nonterminals.mpr ⟨h1_in_N, h2_in_N⟩
  have hbin : IsValidBinaryY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · rw [hy_val]; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · rw [hy_val]
      split_ifs with h
      · exfalso
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨h1_nt,
            ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 0))⟩))
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨by
            rw [FullHeapTree.mem_nonterminals]
            exact ⟨h2_in_N, FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩⟩,
            ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 1))⟩))
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inr ⟨by
            rw [FullHeapTree.mem_terminals]
            exact ⟨h7_in_N, fun h ↦ by
              have := (FullHeapTree.mem_completeTree_nodes.mp h).2; norm_num at this⟩,
            ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 2)⟩))
      · rfl
  have hsum_BU_1 : opSum y 1 (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 := by
    rw [opSum_def]
    exact Finset.sum_eq_zero fun o ho ↦ by
      simp only [Finset.mem_union, ExprOp.mem_binSet, ExprOp.mem_unSet] at ho
      rw [hy_val]
      split_ifs with h
      · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          rcases ho with ⟨_, hbu⟩ | ⟨_, hbu⟩ <;>
          simp only [ExprOp.isBinary_var, ExprOp.isUnary_var, Bool.false_eq_true] at hbu
      · rfl
  have hsum_UL_1 : 1 ≤ opSum y 1 (ExprOp.unSet P ∪ ExprOp.leafSet 3) := by
    have hx0 : ExprOp.var 0 ∈ ExprOp.unSet P ∪ ExprOp.leafSet 3 :=
      Finset.mem_union_right _ (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0))
    have hle := Finset.single_le_sum (fun x _ ↦ hbin.isValidRelaxY.nonneg 1 x) hx0
    have hy10 : y 1 (ExprOp.var 0) = 1 := by simp [hy_val]
    simpa [opSum_def, hy10] using hle
  have hsum_O_2 : 1 ≤ opSum y 2 (ExprOp.opSet P) := by
    have hx1 : ExprOp.var 1 ∈ ExprOp.opSet P :=
      ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 1))
    have hle := Finset.single_le_sum (fun x _ ↦ hbin.isValidRelaxY.nonneg 2 x) hx1
    have hy21 : y 2 (ExprOp.var 1) = 1 := by simp [hy_val]
    simpa [opSum_def, hy21] using hle
  refine ⟨hbin, fun hcoz ↦ ?_, fun himp ↦ ?_⟩
  · have h18e := hcoz.2.2.2.2.1 1 h1_nt
    linarith
  · have h7b := himp.2.2.2 1 h1_nt
    have hsum_B_1 : opSum y 1 (ExprOp.binSet P) = 0 :=
      Finset.sum_eq_zero fun o ho ↦ by
        have hb := (ExprOp.mem_binSet.mp ho).2
        rw [hy_val]; split_ifs with h
        · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [ExprOp.isBinary_var, Bool.false_eq_true] at hb
        · rfl
    linarith

/-- Repaired **Figure 2(b)** / **Lemma 2.1** separating witness on `N = completeTree 2`:
moving the orphan operand `x₂` to node `4` (`y₁^{x₁} = y₄^{x₂} = y₇^{x₃} = 1`, zero elsewhere)
is binary, satisfies all Cozad--Sahinidis constraints `(18a)--(18f)`, and violates both `(7a)`
and `(7b)`. -/
noncomputable def fig2RepairedY (d : ℕ) (hd : 3 ≤ d) : AssignMap d := by
  classical
  exact fun n o ↦
    if (n = 1 ∧ o = ExprOp.var ⟨0, by omega⟩) ∨
       (n = 4 ∧ o = ExprOp.var ⟨1, by omega⟩) ∨
       (n = 7 ∧ o = ExprOp.var ⟨2, by omega⟩)
    then 1 else 0

/-- Verification that `fig2RepairedY` separates `SatisfiesCozadTree` from
`SatisfiesImprovedTree` on `completeTree 2`. -/
theorem fig2_repaired_tree_witness (P : Finset (ExprOp 3)) :
    let N := FullHeapTree.completeTree 2
    let y := fig2RepairedY 3 (le_rfl)
    IsValidBinaryY N P y ∧ SatisfiesCozadTree N P y ∧ ¬ SatisfiesImprovedTree N P y := by
  classical
  intro N y
  have hy_val : ∀ n o, y n o =
      if (n = 1 ∧ o = ExprOp.var 0) ∨ (n = 4 ∧ o = ExprOp.var 1) ∨ (n = 7 ∧ o = ExprOp.var 2)
      then 1 else 0 := fun n o ↦ by
    simp only [y, fig2RepairedY]
    rfl
  have h1_in_N : 1 ∈ N.nodes := N.one_mem
  have h2_in_N : 2 ∈ N.nodes := FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
  have h4_in_N : 4 ∈ N.nodes := FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
  have h7_in_N : 7 ∈ N.nodes := FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
  have h1_nt : 1 ∈ N.nonterminals :=
    FullHeapTree.mem_nonterminals.mpr ⟨h1_in_N, h2_in_N⟩
  have h2_nt : 2 ∈ N.nonterminals :=
    FullHeapTree.mem_nonterminals.mpr ⟨h2_in_N, h4_in_N⟩
  have hbin : IsValidBinaryY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · rw [hy_val]; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · rw [hy_val]
      split_ifs with h
      · exfalso
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨h1_nt,
            ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 0))⟩))
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inr ⟨by
            rw [FullHeapTree.mem_terminals]
            exact ⟨h4_in_N, fun h ↦ by
              have := (FullHeapTree.mem_completeTree_nodes.mp h).2; norm_num at this⟩,
            ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 1)⟩))
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inr ⟨by
            rw [FullHeapTree.mem_terminals]
            exact ⟨h7_in_N, fun h ↦ by
              have := (FullHeapTree.mem_completeTree_nodes.mp h).2; norm_num at this⟩,
            ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 2)⟩))
      · rfl
  have hy_op_zero : ∀ n o, (o.isBinary = true ∨ o.isUnary = true) → y n o = 0 := by
    intro n o ho
    rw [hy_val]
    split_ifs with h
    · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [ExprOp.isBinary_var, ExprOp.isUnary_var, Bool.false_eq_true, or_self] at ho
    · rfl
  have hsum_BU_zero : ∀ n, opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 := by
    intro n
    rw [opSum]
    exact Finset.sum_eq_zero fun o ho ↦ by
      simp only [Finset.mem_union, ExprOp.mem_binSet, ExprOp.mem_unSet] at ho
      rcases ho with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact hy_op_zero n o (Or.inl hb)
      · exact hy_op_zero n o (Or.inr hu)
  have hsum_B_zero : ∀ n, opSum y n (ExprOp.binSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ hy_op_zero n o (Or.inl (ExprOp.mem_binSet.mp ho).2)
  have hsum_U_zero : ∀ n, opSum y n (ExprOp.unSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ hy_op_zero n o (Or.inr (ExprOp.mem_unSet.mp ho).2)
  have hsum_O_eq : ∀ n, opSum y n (ExprOp.opSet P) =
      if n = 1 ∨ n = 4 ∨ n = 7 then 1 else 0 := by
    intro n
    rw [opSum_opSet_eq, hsum_B_zero n, hsum_U_zero n, zero_add, zero_add, opSum]
    by_cases h1 : n = 1
    · subst h1
      rw [Finset.sum_eq_single (ExprOp.var 0)]
      · simp [hy_val]
      · intro o _ ho; rw [hy_val]; split_ifs with h
        · rcases h with ⟨_, h0⟩ | ⟨h14, _⟩ | ⟨h17, _⟩
          · exact absurd h0 ho
          · omega
          · omega
        · rfl
      · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)) h
    · by_cases h4 : n = 4
      · subst h4
        rw [Finset.sum_eq_single (ExprOp.var 1)]
        · simp [hy_val]
        · intro o _ ho; rw [hy_val]; split_ifs with h
          · rcases h with ⟨h41, _⟩ | ⟨_, h1⟩ | ⟨h47, _⟩
            · omega
            · exact absurd h1 ho
            · omega
          · rfl
        · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 1)) h
      · by_cases h7 : n = 7
        · subst h7
          rw [Finset.sum_eq_single (ExprOp.var 2)]
          · simp [hy_val]
          · intro o _ ho; rw [hy_val]; split_ifs with h
            · rcases h with ⟨h71, _⟩ | ⟨h74, _⟩ | ⟨_, h2⟩
              · omega
              · omega
              · exact absurd h2 ho
            · rfl
          · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 2)) h
        · simp only [h1, h4, h7, or_self, ↓reduceIte]
          exact Finset.sum_eq_zero fun o _ ↦ by
            rw [hy_val]; split_ifs with h
            · rcases h with ⟨hn1, _⟩ | ⟨hn4, _⟩ | ⟨hn7, _⟩ <;> contradiction
            · rfl
  refine ⟨hbin, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n _
    rw [hsum_O_eq n]
    split_ifs <;> norm_num
  · rw [SatisfiesAtLeastOneVar]
    have h1_pos : (1 : ℝ) ≤ ∑ j : Fin 3, y 1 (.var j) := by
      have hterm : y 1 (.var 0) ≤ ∑ j : Fin 3, y 1 (.var j) :=
        Finset.single_le_sum (fun j _ ↦ hbin.isValidRelaxY.nonneg 1 (.var j)) (Finset.mem_univ 0)
      have hy10 : y 1 (.var 0) = 1 := by simp [hy_val]
      linarith
    have hsum_ge : ∑ j : Fin 3, y 1 (.var j) ≤ ∑ n ∈ N.nodes, ∑ j : Fin 3, y n (.var j) :=
      Finset.single_le_sum
        (fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hbin.isValidRelaxY.nonneg n (.var j))
        h1_in_N
    linarith
  · intro n _
    rw [hsum_BU_zero n, hsum_O_eq (2 * n + 1)]
    split_ifs <;> norm_num
  · intro n _
    rw [hsum_B_zero n, hsum_O_eq (2 * n)]
    split_ifs <;> norm_num
  · intro n hn
    have hnt := (FullHeapTree.mem_nonterminals.mp hn).1
    have hpos : 1 ≤ n := N.pos_mem n hnt
    rw [opSum_union_disjoint (ExprOp.disjoint_unSet_leafSet P), hsum_U_zero n, zero_add]
    have hleaf_eq : opSum y n (ExprOp.leafSet 3) = opSum y n (ExprOp.opSet P) := by
      rw [opSum_opSet_eq, hsum_B_zero, hsum_U_zero, zero_add, zero_add]
    rw [hleaf_eq, hsum_O_eq n, hsum_O_eq (2 * n)]
    split_ifs with hL hR <;> norm_num
    rcases hL with hn1 | hn4 | hn7 <;> rcases hR with hR1 | hR4 | hR7 <;> omega
  · intro n hn
    have hpos : 1 ≤ n := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
    rw [hsum_O_eq (2 * n + 1)]
    have hleaf_eq : opSum y n (ExprOp.leafSet 3) = opSum y n (ExprOp.opSet P) := by
      rw [opSum_opSet_eq, hsum_B_zero, hsum_U_zero, zero_add, zero_add]
    rw [hleaf_eq, hsum_O_eq n]
    split_ifs with hR hL <;> norm_num
    rcases hL with hn1 | hn4 | hn7 <;> rcases hR with hR1 | hR4 | hR7 <;> omega
  · intro himp
    have h7b := himp.2.2.2 2 h2_nt
    rw [hsum_B_zero 2, hsum_O_eq 4] at h7b
    norm_num at h7b

/-- General **Lemma 2.1 (`lem:grammer`)** strictness: whenever `1 ≤ d` and `1 ∈ N.nonterminals`
(i.e. `N` has depth at least `1`), the binary feasible set of `SatisfiesImprovedTree` is a strict
subset of `SatisfiesCozadTree`: activating `x₀` at node `2` with all other entries `0` satisfies
all Cozad--Sahinidis inequalities `(18a)--(18f)` while violating `(7b)` at root `1`. -/
theorem improvedTree_ssubset_cozadTree {N : FullHeapTree} {P : Finset (ExprOp d)}
    (hd : 1 ≤ d) (hn1 : 1 ∈ N.nonterminals) :
    {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y} ⊂
      {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesCozadTree N P y} := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr ⟨improvedTree_binary_subset_cozadTree N P, fun heq ↦ ?_⟩
  let x0 : ExprOp d := ExprOp.var ⟨0, hd⟩
  have h2_nodes : 2 ∈ N.nodes := (FullHeapTree.mem_nonterminals_iff_children.mp hn1).2.1
  let y : AssignMap d := fun n o ↦ if n = 2 ∧ o = x0 then 1 else 0
  have hy_bin : IsValidBinaryY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · dsimp only [y]
      split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · dsimp only [y]
      split_ifs with h
      · exfalso
        rcases h with ⟨rfl, rfl⟩
        by_cases h2t : 2 ∈ N.terminals
        · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inr ⟨h2t,
            ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var _)⟩))
        · have h2nt : 2 ∈ N.nonterminals := by
            rw [FullHeapTree.mem_nonterminals]; rw [FullHeapTree.mem_terminals] at h2t
            tauto
          exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨h2nt,
            ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var _))⟩))
      · rfl
  have hsumB : ∀ n, opSum y n (ExprOp.binSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ by
      dsimp only [y]; split_ifs with h
      · have hb := (ExprOp.mem_binSet.mp ho).2
        rw [h.2] at hb
        simp only [x0, ExprOp.isBinary_var, Bool.false_eq_true] at hb
      · rfl
  have hsumU : ∀ n, opSum y n (ExprOp.unSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ by
      dsimp only [y]; split_ifs with h
      · have hu := (ExprOp.mem_unSet.mp ho).2
        rw [h.2] at hu
        simp only [x0, ExprOp.isUnary_var, Bool.false_eq_true] at hu
      · rfl
  have hsumO : ∀ n, opSum y n (ExprOp.opSet P) = if n = 2 then 1 else 0 := by
    intro n
    rw [opSum_opSet_eq, hsumB n, hsumU n, zero_add, zero_add, opSum]
    by_cases hn : n = 2
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single x0]
      · simp [y]
      · intro o _ ho; simp [y, ho]
      · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var _)) h
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun o _ ↦ by simp [y, hn]
  have hcoz : SatisfiesCozadTree N P y := by
    refine ⟨fun n _ ↦ ?_, ?_, fun n _ ↦ ?_, fun n _ ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rw [hsumO n]; split_ifs <;> norm_num
    · rw [SatisfiesAtLeastOneVar]
      have hsum2 : 1 ≤ ∑ j : Fin d, y 2 (.var j) := by
        have hle : y 2 x0 ≤ ∑ j : Fin d, y 2 (.var j) :=
          Finset.single_le_sum (fun j _ ↦ hy_bin.isValidRelaxY.nonneg 2 (.var j))
            (Finset.mem_univ (⟨0, hd⟩ : Fin d))
        have hy2 : y 2 x0 = 1 := by simp [y]
        linarith
      have hle : ∑ j : Fin d, y 2 (.var j) ≤ ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j) :=
        Finset.single_le_sum
          (fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hy_bin.isValidRelaxY.nonneg n (.var j))
          h2_nodes
      linarith
    · rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hsumB, hsumU, zero_add, hsumO]
      split_ifs <;> norm_num
    · rw [hsumB, hsumO]; split_ifs <;> norm_num
    · have hleaf :
          opSum y n (ExprOp.unSet P ∪ ExprOp.leafSet d) = opSum y n (ExprOp.opSet P) := by
        rw [opSum_bin_add_un_leaf, hsumB, zero_add]
      rw [hleaf, hsumO n, hsumO (2 * n)]
      have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
      split_ifs with h1 h2 <;> norm_num
      omega
    · have hleaf : opSum y n (ExprOp.leafSet d) = opSum y n (ExprOp.opSet P) := by
        rw [opSum_opSet_eq, hsumB, hsumU, zero_add, zero_add]
      rw [hleaf, hsumO n, hsumO (2 * n + 1)]
      have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
      split_ifs with h1 h2 <;> norm_num
      omega
  have himp : y ∈ {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y} := by
    rw [heq]; exact ⟨hy_bin, hcoz⟩
  have h7b := himp.2.2.2.2 1 hn1
  rw [hsumB 1, hsumO 2] at h7b
  norm_num at h7b

/-- Sharpness of `1 ∈ N.nonterminals` in **Lemma 2.1**: when `N.nonterminals = ∅` (e.g.
`N = completeTree 0`), `SatisfiesImprovedTree` and `SatisfiesCozadTree` are identical. -/
theorem improvedTree_eq_cozadTree_of_no_nonterminals {N : FullHeapTree} (P : Finset (ExprOp d))
    (hno : N.nonterminals = ∅) :
    {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y} =
      {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesCozadTree N P y} := by
  ext y
  simp [satisfiesImprovedTree_iff, satisfiesCozadTree_iff, hno]

end TreeDefining

end Papers.arxiv_2102_08351
