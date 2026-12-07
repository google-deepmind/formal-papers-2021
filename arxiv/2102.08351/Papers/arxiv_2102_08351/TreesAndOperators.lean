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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Tree.Basic

import Mathlib.Tactic.Linarith

/-!
# Expression Trees, Operators, and Heap-Indexed Full Binary Trees

Foundational data structures and evaluation semantics for mixed-integer nonlinear programming
(MINLP) formulations of symbolic regression (`arXiv:2102.08351v2`, Sections 1.1, 2.2, 2.3, and 3.1):

- **Operators and operands (`ExprOp`)**: binary arithmetic operators `+`, `-`, `*`, `/`, unary
  operators `sqrt`, `exp`, `log`, `sq`, and leaf operands `var j` ($j \in \mathrm{Fin}\,d$) and
  `cst` (symbolic constant placeholder), together with the canonical partition into binary
  operators `isBinary`, unary operators `isUnary`, and operands `isLeaf`.
- **1-based heap-indexed full binary trees (`FullHeapTree`)**: finite node set
  $\mathcal{N} \subseteq \mathbb{N}$ rooted at $1 \in \mathcal{N}$ closed under parents
  (`parent n = n / 2`) and sibling pairs (`2 * n ∈ N ↔ 2 * n + 1 ∈ N`), terminal nodes
  $\mathcal{T} = \{n \in \mathcal{N} \mid 2n \notin \mathcal{N}\}$, nonterminal nodes
  $\mathcal{N} \setminus \mathcal{T}$, and perfect subtree root nodes
  $\mathcal{N}_{\mathrm{perfect}}$.
- **Canonical assignment pair space $\mathcal{Y}$**: valid `(n, o)` pairs (`validPairs`) where
  nonterminal nodes take any operator/operand in $\mathcal{O}$ and terminal nodes take only
  operands in $\mathcal{L}$.
- **Symbolic expression trees (`SymExpr`) and combinatorial depth growth**: recursive expression
  trees with node counts, exact real semantics `eval`, domain validity `domainValid`, and the
  Section 1.2 expression-tree counting lower bound $(B \cdot d)^{2^D} / B$
  (`PerfectBinVarTree`, `UpToDepthBinVarTree`, `card_perfectBinVarTree`,
  `lt_card_upToDepthBinVarTree`).

## Main declarations

- `Papers.«arxiv-2102.08351».ExprOp`, `ExprOp.isBinary`, `ExprOp.isUnary`, `ExprOp.isLeaf`,
  `ExprOp.isOperator`, `ExprOp.opSet`, `ExprOp.binSet`, `ExprOp.unSet`, `ExprOp.leafSet`.
- `Papers.«arxiv-2102.08351».FullHeapTree`, `FullHeapTree.terminals`, `FullHeapTree.nonterminals`,
  `FullHeapTree.isPerfectAt`, `FullHeapTree.perfectRoots`, `FullHeapTree.validPairs`,
  `FullHeapTree.completeTree`, `Papers.«arxiv-2102.08351».not_full_children_1234`.
- `Papers.«arxiv-2102.08351».SymExpr`, `SymExpr.eval`, `SymExpr.toBinaryTree`, `SymExpr.nodeCount`,
  `SymExpr.domainValid`.
- `Papers.«arxiv-2102.08351».PerfectBinVarTree`, `Papers.«arxiv-2102.08351».UpToDepthBinVarTree`,
  `Papers.«arxiv-2102.08351».exprTree_recurrence_lower_bound`,
  `Papers.«arxiv-2102.08351».card_perfectBinVarTree`,
  `Papers.«arxiv-2102.08351».lt_card_upToDepthBinVarTree`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.1 (`\label{Fig:Expr}`): expression trees and node count complexity.
- Section 1.2 (Footnote 2, lines 480--481): expression-tree counting bound $(B \cdot d)^{2^D} / B$.
- Section 2.2--2.3 (lines 519--563): $\mathcal{P}$, $\mathcal{B}$, $\mathcal{U}$, $\mathcal{L}$,
  $\mathcal{O}$, full binary tree $\mathcal{N}$ (including non-example $\{1, 2, 3, 4\}$), terminals
  $\mathcal{T}$, and $\mathcal{Y}$.
- Section 2.4.3 (line 836): $\mathcal{N}_{\mathrm{perfect}}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08351

/-! ### Symbolic expression operators and operands -/

/-- Operators and operands appearing in symbolic regression expression trees for `d` independent
variables: binary operators (`add`, `sub`, `mul`, `div`), unary operators (`sqrt`, `exp`, `log`,
`sq`), independent variables (`var j`), and symbolic constant (`cst`). -/
inductive ExprOp (d : ℕ) : Type
  | add : ExprOp d
  | sub : ExprOp d
  | mul : ExprOp d
  | div : ExprOp d
  | sqrt : ExprOp d
  | exp : ExprOp d
  | log : ExprOp d
  | sq : ExprOp d
  | var : Fin d → ExprOp d
  | cst : ExprOp d
  deriving DecidableEq, Repr

namespace ExprOp

variable {d : ℕ}

instance : Fintype (ExprOp d) where
  elems :=
    Finset.univ.image var ∪ {.add, .sub, .mul, .div, .sqrt, .exp, .log, .sq, .cst}
  complete o := by
    cases o <;> simp

/-- Predicate identifying binary arithmetic operators $\mathcal{B} \subseteq \{+, -, *, /\}$. -/
def isBinary : ExprOp d → Bool
  | .add | .sub | .mul | .div => true
  | _ => false

/-- Predicate identifying unary operators
$\mathcal{U} \subseteq \{\sqrt{\cdot}, \exp, \log, (\cdot)^2\}$. -/
def isUnary : ExprOp d → Bool
  | .sqrt | .exp | .log | .sq => true
  | _ => false

/-- Predicate identifying leaf operands $\mathcal{L} = \{x_1, \dots, x_d, \mathrm{cst}\}$. -/
def isLeaf : ExprOp d → Bool
  | .var _ | .cst => true
  | _ => false

/-- Predicate identifying operators $\mathcal{B} \cup \mathcal{U}$. -/
def isOperator (o : ExprOp d) : Bool := o.isBinary || o.isUnary

@[simp] lemma isBinary_add : (ExprOp.add : ExprOp d).isBinary = true := rfl
@[simp] lemma isBinary_sub : (ExprOp.sub : ExprOp d).isBinary = true := rfl
@[simp] lemma isBinary_mul : (ExprOp.mul : ExprOp d).isBinary = true := rfl
@[simp] lemma isBinary_div : (ExprOp.div : ExprOp d).isBinary = true := rfl
@[simp] lemma isBinary_sqrt : (ExprOp.sqrt : ExprOp d).isBinary = false := rfl
@[simp] lemma isBinary_exp : (ExprOp.exp : ExprOp d).isBinary = false := rfl
@[simp] lemma isBinary_log : (ExprOp.log : ExprOp d).isBinary = false := rfl
@[simp] lemma isBinary_sq : (ExprOp.sq : ExprOp d).isBinary = false := rfl
@[simp] lemma isUnary_add : (ExprOp.add : ExprOp d).isUnary = false := rfl
@[simp] lemma isUnary_sub : (ExprOp.sub : ExprOp d).isUnary = false := rfl
@[simp] lemma isUnary_mul : (ExprOp.mul : ExprOp d).isUnary = false := rfl
@[simp] lemma isUnary_div : (ExprOp.div : ExprOp d).isUnary = false := rfl
@[simp] lemma isUnary_sqrt : (ExprOp.sqrt : ExprOp d).isUnary = true := rfl
@[simp] lemma isUnary_exp : (ExprOp.exp : ExprOp d).isUnary = true := rfl
@[simp] lemma isUnary_log : (ExprOp.log : ExprOp d).isUnary = true := rfl
@[simp] lemma isUnary_sq : (ExprOp.sq : ExprOp d).isUnary = true := rfl
@[simp] lemma isLeaf_add : (ExprOp.add : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_sub : (ExprOp.sub : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_mul : (ExprOp.mul : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_div : (ExprOp.div : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_sqrt : (ExprOp.sqrt : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_exp : (ExprOp.exp : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_log : (ExprOp.log : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_sq : (ExprOp.sq : ExprOp d).isLeaf = false := rfl
@[simp] lemma isLeaf_var (j : Fin d) : (ExprOp.var j).isLeaf = true := rfl
@[simp] lemma isLeaf_cst : (ExprOp.cst : ExprOp d).isLeaf = true := rfl

@[simp] lemma isBinary_var (j : Fin d) : (ExprOp.var j).isBinary = false := rfl
@[simp] lemma isBinary_cst : (ExprOp.cst : ExprOp d).isBinary = false := rfl
@[simp] lemma isUnary_var (j : Fin d) : (ExprOp.var j).isUnary = false := rfl
@[simp] lemma isUnary_cst : (ExprOp.cst : ExprOp d).isUnary = false := rfl

lemma isLeaf_iff {o : ExprOp d} :
    o.isLeaf = true ↔ (∃ j : Fin d, o = .var j) ∨ o = .cst := by
  cases o with
  | var j => simp
  | cst => simp
  | _ => simp

lemma isUnary_eq_false_of_isBinary {o : ExprOp d} (hb : o.isBinary = true) :
    o.isUnary = false := by
  cases o <;> simp [isBinary, isUnary] at hb ⊢

lemma isLeaf_eq_false_of_isBinary {o : ExprOp d} (hb : o.isBinary = true) :
    o.isLeaf = false := by
  cases o <;> simp [isBinary, isLeaf] at hb ⊢

lemma isBinary_eq_false_of_isUnary {o : ExprOp d} (hu : o.isUnary = true) :
    o.isBinary = false := by
  cases o <;> simp [isBinary, isUnary] at hu ⊢

lemma isLeaf_eq_false_of_isUnary {o : ExprOp d} (hu : o.isUnary = true) :
    o.isLeaf = false := by
  cases o <;> simp [isUnary, isLeaf] at hu ⊢

lemma isBinary_eq_false_of_isLeaf {o : ExprOp d} (hl : o.isLeaf = true) :
    o.isBinary = false := by
  cases o <;> simp [isBinary, isLeaf] at hl ⊢

lemma isUnary_eq_false_of_isLeaf {o : ExprOp d} (hl : o.isLeaf = true) :
    o.isUnary = false := by
  cases o <;> simp [isUnary, isLeaf] at hl ⊢

lemma not_isBinary_and_isUnary {o : ExprOp d} (hb : o.isBinary = true) (hu : o.isUnary = true) :
    False := by
  rw [isUnary_eq_false_of_isBinary hb] at hu
  exact Bool.false_ne_true hu

/-- Partition identity: every element of `ExprOp d` is uniquely binary, unary, or a leaf operand. -/
theorem trichotomy (o : ExprOp d) :
    (o.isBinary ∧ ¬ o.isUnary ∧ ¬ o.isLeaf) ∨
      (¬ o.isBinary ∧ o.isUnary ∧ ¬ o.isLeaf) ∨
      (¬ o.isBinary ∧ ¬ o.isUnary ∧ o.isLeaf) := by
  cases o <;> simp [isBinary, isUnary, isLeaf]

/-- Given an allowed operator subset `P : Finset (ExprOp d)` containing only binary/unary
operators, the set of allowed binary operators `B = P ∩ {+, -, *, /}`. -/
def binSet (P : Finset (ExprOp d)) : Finset (ExprOp d) := P.filter (fun o ↦ o.isBinary)

/-- Given an allowed operator subset `P : Finset (ExprOp d)`, the set of allowed unary operators
`U = P ∩ {sqrt, exp, log, sq}`. -/
def unSet (P : Finset (ExprOp d)) : Finset (ExprOp d) := P.filter (fun o ↦ o.isUnary)

/-- The set of leaf operands `L = {var 0, ..., var (d-1), cst}`. -/
def leafSet (d : ℕ) : Finset (ExprOp d) := Finset.univ.filter (fun o ↦ o.isLeaf)

/-- Full operator-and-operand alphabet `O = B ∪ U ∪ L` associated to `P`. -/
def opSet (P : Finset (ExprOp d)) : Finset (ExprOp d) := binSet P ∪ unSet P ∪ leafSet d

lemma opSet_def (P : Finset (ExprOp d)) :
    opSet P = binSet P ∪ unSet P ∪ leafSet d := rfl

@[simp, grind =] lemma mem_binSet {P : Finset (ExprOp d)} {o : ExprOp d} :
    o ∈ binSet P ↔ o ∈ P ∧ o.isBinary = true := Finset.mem_filter

@[simp, grind =] lemma mem_unSet {P : Finset (ExprOp d)} {o : ExprOp d} :
    o ∈ unSet P ↔ o ∈ P ∧ o.isUnary = true := Finset.mem_filter

@[simp, grind =] lemma mem_leafSet {o : ExprOp d} :
    o ∈ leafSet d ↔ o.isLeaf = true := by simp [leafSet]

lemma leafSet_eq_insert (d : ℕ) :
    leafSet d = insert (ExprOp.cst : ExprOp d) (Finset.univ.image ExprOp.var) := by
  ext o
  simp [mem_leafSet, isLeaf_iff]
  tauto

lemma card_leafSet (d : ℕ) : (leafSet d).card = d + 1 := by
  rw [leafSet_eq_insert, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ ExprOp.var.inj h),
    Finset.card_univ, Fintype.card_fin]

lemma mem_opSet_iff {P : Finset (ExprOp d)} {o : ExprOp d} :
    o ∈ opSet P ↔ (o ∈ P ∧ (o.isBinary = true ∨ o.isUnary = true)) ∨ o.isLeaf = true := by
  simp only [opSet, Finset.mem_union, mem_binSet, mem_unSet, mem_leafSet]
  tauto

lemma disjoint_binSet_unSet (P : Finset (ExprOp d)) : Disjoint (binSet P) (unSet P) := by
  rw [Finset.disjoint_left]
  intro o hoB hoU
  rw [mem_binSet] at hoB
  rw [mem_unSet] at hoU
  cases o <;> simp [isBinary, isUnary] at hoB hoU

lemma disjoint_binSet_leafSet (P : Finset (ExprOp d)) : Disjoint (binSet P) (leafSet d) := by
  rw [Finset.disjoint_left]
  intro o hoB hoL
  rw [mem_binSet] at hoB
  rw [mem_leafSet] at hoL
  cases o <;> simp [isBinary, isLeaf] at hoB hoL

lemma disjoint_unSet_leafSet (P : Finset (ExprOp d)) : Disjoint (unSet P) (leafSet d) := by
  rw [Finset.disjoint_left]
  intro o hoU hoL
  rw [mem_unSet] at hoU
  rw [mem_leafSet] at hoL
  cases o <;> simp [isUnary, isLeaf] at hoU hoL

lemma disjoint_bin_un_leaf (P : Finset (ExprOp d)) :
    Disjoint (binSet P ∪ unSet P) (leafSet d) :=
  Finset.disjoint_union_left.mpr ⟨disjoint_binSet_leafSet P, disjoint_unSet_leafSet P⟩

/-- Standard inverse unary operator pairs `O_pair = {(exp, log), (sq, sqrt)}`. -/
def isInverseUnaryPair : ExprOp d → ExprOp d → Prop
  | .exp, .log => True
  | .log, .exp => True
  | .sq, .sqrt => True
  | .sqrt, .sq => True
  | _, _ => False

lemma isInverseUnaryPair_imp_isUnary {o o' : ExprOp d} (h : isInverseUnaryPair o o') :
    o.isUnary = true ∧ o'.isUnary = true := by
  cases o <;> cases o' <;> simp [isInverseUnaryPair] at h ⊢

end ExprOp

/-! ### 1-based heap-indexed full binary trees -/

/-- A finite 1-based heap-indexed full binary tree node set $\mathcal{N} \subseteq \mathbb{Z}_{++}$
containing root `1`, closed under parents (`n / 2 ∈ N` for `n > 1`), and satisfying the full
binary tree condition (`2 * n ∈ N ↔ 2 * n + 1 ∈ N`). -/
@[ext]
structure FullHeapTree where
  /-- Set of 1-based node indices $\mathcal{N}$. -/
  nodes : Finset ℕ
  /-- Every node index is positive ($n \ge 1$). -/
  pos_mem : ∀ n ∈ nodes, 1 ≤ n
  /-- The root node $1$ belongs to $\mathcal{N}$. -/
  one_mem : 1 ∈ nodes
  /-- Parent closure: if $n \in \mathcal{N}$ and $n > 1$, then $n / 2 \in \mathcal{N}$. -/
  parent_mem : ∀ n ∈ nodes, 1 < n → n / 2 ∈ nodes
  /-- Full binary tree property: each node has either both children $2n, 2n+1$ or neither. -/
  full_children : ∀ n ∈ nodes, 2 * n ∈ nodes ↔ 2 * n + 1 ∈ nodes

namespace FullHeapTree

/-- Terminal nodes
$\mathcal{T} = \{n \in \mathcal{N} \mid \{2n, 2n+1\} \cap \mathcal{N} = \emptyset\}$. -/
def terminals (N : FullHeapTree) : Finset ℕ :=
  N.nodes.filter (fun n ↦ 2 * n ∉ N.nodes)

/-- Nonterminal nodes $\mathcal{N} \setminus \mathcal{T}$. -/
def nonterminals (N : FullHeapTree) : Finset ℕ :=
  N.nodes.filter (fun n ↦ 2 * n ∈ N.nodes)

@[simp, grind =] lemma mem_terminals {N : FullHeapTree} {n : ℕ} :
    n ∈ N.terminals ↔ n ∈ N.nodes ∧ 2 * n ∉ N.nodes := Finset.mem_filter

@[simp, grind =] lemma mem_nonterminals {N : FullHeapTree} {n : ℕ} :
    n ∈ N.nonterminals ↔ n ∈ N.nodes ∧ 2 * n ∈ N.nodes := Finset.mem_filter

lemma mem_nonterminals_iff_children {N : FullHeapTree} {n : ℕ} :
    n ∈ N.nonterminals ↔ n ∈ N.nodes ∧ 2 * n ∈ N.nodes ∧ 2 * n + 1 ∈ N.nodes := by
  rw [mem_nonterminals]
  constructor
  · rintro ⟨hn, h2n⟩
    exact ⟨hn, h2n, (N.full_children n hn).mp h2n⟩
  · rintro ⟨hn, h2n, _⟩
    exact ⟨hn, h2n⟩

lemma terminals_disjoint_nonterminals (N : FullHeapTree) :
    Disjoint N.terminals N.nonterminals := by
  rw [Finset.disjoint_left]
  intro n ht hnt
  rw [mem_terminals] at ht
  rw [mem_nonterminals] at hnt
  exact ht.2 hnt.2

lemma terminals_union_nonterminals (N : FullHeapTree) :
    N.terminals ∪ N.nonterminals = N.nodes := by
  ext n
  simp only [Finset.mem_union, mem_terminals, mem_nonterminals]
  tauto

lemma child_mem_of_nonterminal {N : FullHeapTree} {n : ℕ} (hn : n ∈ N.nonterminals) :
    2 * n ∈ N.nodes ∧ 2 * n + 1 ∈ N.nodes :=
  (mem_nonterminals_iff_children.mp hn).2

lemma n_lt_left_child {N : FullHeapTree} {n : ℕ} (hn : n ∈ N.nodes) : n < 2 * n := by
  have := N.pos_mem n hn
  omega

/-- The subtree rooted at `n` inside `N` is a *perfect binary tree* (`isPerfectAt n`) if
either `n` is a terminal or its left and right subtrees are perfect of equal height.
Equivalently, we compute recursively using a bound on the maximum node index. -/
def subtreeHeightAt (N : FullHeapTree) (n : ℕ) : ℕ :=
  if h : n ∈ N.nodes ∧ 2 * n ∈ N.nodes then
    max (N.subtreeHeightAt (2 * n)) (N.subtreeHeightAt (2 * n + 1)) + 1
  else 0
termination_by (N.nodes.sup id + 1) - n
decreasing_by
  all_goals
    have hn_pos : 1 ≤ n := N.pos_mem n h.1
    have hsup1 : 2 * n + 1 ≤ N.nodes.sup id :=
      Finset.le_sup (f := id) ((N.full_children n h.1).mp h.2)
    omega

lemma subtreeHeightAt_eq_zero_of_not {N : FullHeapTree} {n : ℕ}
    (h : ¬ (n ∈ N.nodes ∧ 2 * n ∈ N.nodes)) : N.subtreeHeightAt n = 0 := by
  rw [subtreeHeightAt, dite_eq_right_of_eq_false (eq_false h)]

lemma subtreeHeightAt_eq_of_mem {N : FullHeapTree} {n : ℕ}
    (h : n ∈ N.nodes ∧ 2 * n ∈ N.nodes) :
    N.subtreeHeightAt n =
      max (N.subtreeHeightAt (2 * n)) (N.subtreeHeightAt (2 * n + 1)) + 1 := by
  rw [subtreeHeightAt, dite_eq_left_of_eq_true (eq_true h)]

/-- Predicate asserting that the subtree of `N` rooted at `n` is a perfect binary tree (all
nonterminal nodes in the subtree have two children and all terminal leaves lie at the same
relative depth). -/
def isPerfectAt (N : FullHeapTree) (n : ℕ) : Prop :=
  if h : n ∈ N.nodes ∧ 2 * n ∈ N.nodes then
    N.isPerfectAt (2 * n) ∧ N.isPerfectAt (2 * n + 1) ∧
      N.subtreeHeightAt (2 * n) = N.subtreeHeightAt (2 * n + 1)
  else n ∈ N.nodes
termination_by (N.nodes.sup id + 1) - n
decreasing_by
  all_goals
    have hn_pos : 1 ≤ n := N.pos_mem n h.1
    have hsup1 : 2 * n + 1 ≤ N.nodes.sup id :=
      Finset.le_sup (f := id) ((N.full_children n h.1).mp h.2)
    omega

lemma isPerfectAt_iff_of_mem {N : FullHeapTree} {n : ℕ}
    (h : n ∈ N.nodes ∧ 2 * n ∈ N.nodes) :
    N.isPerfectAt n ↔
      N.isPerfectAt (2 * n) ∧ N.isPerfectAt (2 * n + 1) ∧
        N.subtreeHeightAt (2 * n) = N.subtreeHeightAt (2 * n + 1) := by
  rw [isPerfectAt, dite_eq_left_of_eq_true (eq_true h)]

lemma isPerfectAt_iff_of_not {N : FullHeapTree} {n : ℕ}
    (h : ¬ (n ∈ N.nodes ∧ 2 * n ∈ N.nodes)) :
    N.isPerfectAt n ↔ n ∈ N.nodes := by
  rw [isPerfectAt, dite_eq_right_of_eq_false (eq_false h)]

/-- Set of nodes $\mathcal{N}_{\mathrm{perfect}}$ whose rooted subtree in $\mathcal{N}$ is a
perfect binary tree (used in symmetry-breaking constraints, Section 2.4.4). -/
noncomputable def perfectRoots (N : FullHeapTree) : Finset ℕ := by
  classical
  exact N.nodes.filter (fun n ↦ N.isPerfectAt n)

lemma mem_perfectRoots {N : FullHeapTree} {n : ℕ} :
    n ∈ N.perfectRoots ↔ n ∈ N.nodes ∧ N.isPerfectAt n := by
  classical
  simp [perfectRoots]

/-- If `n ∈ N.perfectRoots` and `n ∉ N.terminals` (so `n` has children `2 * n` and `2 * n + 1`),
then `2 * n` and `2 * n + 1` also belong to `N.perfectRoots` and have equal subtree heights. -/
lemma perfectRoots_children {N : FullHeapTree} {n : ℕ}
    (hp : n ∈ N.perfectRoots) (hnt : n ∈ N.nonterminals) :
    2 * n ∈ N.perfectRoots ∧ 2 * n + 1 ∈ N.perfectRoots := by
  rw [mem_perfectRoots] at hp
  rw [mem_nonterminals] at hnt
  have hdef := (isPerfectAt_iff_of_mem hnt).mp hp.2
  rcases hdef with ⟨hl, hr, _⟩
  have h2n1 : 2 * n + 1 ∈ N.nodes := (N.full_children n hp.1).mp hnt.2
  exact ⟨mem_perfectRoots.mpr ⟨hnt.2, hl⟩, mem_perfectRoots.mpr ⟨h2n1, hr⟩⟩

/-- Canonical complete (perfect) binary tree of depth `D` with nodes `{1, ..., 2^(D+1) - 1}`. -/
def completeTree (D : ℕ) : FullHeapTree where
  nodes := Finset.Ico 1 (2 ^ (D + 1))
  pos_mem n hn := (Finset.mem_Ico.mp hn).1
  one_mem := by
    rw [Finset.mem_Ico]
    exact ⟨le_rfl, Nat.one_lt_two_pow (Nat.succ_ne_zero D)⟩
  parent_mem n hn hn1 := by
    rw [Finset.mem_Ico] at hn ⊢
    exact ⟨by omega, by omega⟩
  full_children n hn := by
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Ico, Finset.mem_Ico]
    have hk : (2 ^ (D + 1) : ℕ) = 2 * 2 ^ D := by rw [pow_succ']
    rw [hk] at hn ⊢
    omega

@[simp, grind =] lemma mem_completeTree_nodes {D n : ℕ} :
    n ∈ (completeTree D).nodes ↔ 1 ≤ n ∧ n < 2 ^ (D + 1) := by
  simp [completeTree, Finset.mem_Ico]

/-- Pair space $\mathcal{Y} = \{(n, o) \mid n \notin \mathcal{T}, o \in \mathcal{O}\} \cup
\{(n, o) \mid n \in \mathcal{T}, o \in \mathcal{L}\}$ of admissible `(node, operator/operand)`
assignments. -/
def validPairs {d : ℕ} (N : FullHeapTree) (P : Finset (ExprOp d)) : Finset (ℕ × ExprOp d) :=
  (N.nonterminals ×ˢ ExprOp.opSet P) ∪ (N.terminals ×ˢ ExprOp.leafSet d)

lemma validPairs_def {d : ℕ} (N : FullHeapTree) (P : Finset (ExprOp d)) :
    N.validPairs P = (N.nonterminals ×ˢ ExprOp.opSet P) ∪ (N.terminals ×ˢ ExprOp.leafSet d) := rfl

lemma mem_validPairs {d : ℕ} {N : FullHeapTree} {P : Finset (ExprOp d)} {p : ℕ × ExprOp d} :
    p ∈ N.validPairs P ↔
      (p.1 ∈ N.nonterminals ∧ p.2 ∈ ExprOp.opSet P) ∨
      (p.1 ∈ N.terminals ∧ p.2 ∈ ExprOp.leafSet d) := by
  simp [validPairs]

lemma fst_mem_of_mem_validPairs {d : ℕ} {N : FullHeapTree} {P : Finset (ExprOp d)}
    {p : ℕ × ExprOp d} (hp : p ∈ N.validPairs P) : p.1 ∈ N.nodes := by
  rw [mem_validPairs] at hp
  rcases hp with ⟨h, _⟩ | ⟨h, _⟩
  · exact (mem_nonterminals.mp h).1
  · exact (mem_terminals.mp h).1

end FullHeapTree

/-! ### Explicit symbolic expression trees and semantics -/

/-- Recursive symbolic expression tree with operators `ExprOp d` and real constant values. -/
inductive SymExpr (d : ℕ) : Type
  | var : Fin d → SymExpr d
  | cst : ℝ → SymExpr d
  | unary : ExprOp d → SymExpr d → SymExpr d
  | binary : ExprOp d → SymExpr d → SymExpr d → SymExpr d

namespace SymExpr

variable {d : ℕ}

/-- Real-valued evaluation of a symbolic expression tree at input vector `x : Fin d → ℝ`
(using Mathlib's real operations for `/`, `Real.sqrt`, `Real.exp`, `Real.log`). -/
noncomputable def eval (x : Fin d → ℝ) : SymExpr d → ℝ
  | .var j => x j
  | .cst c => c
  | .unary .sqrt e => Real.sqrt (eval x e)
  | .unary .exp e => Real.exp (eval x e)
  | .unary .log e => Real.log (eval x e)
  | .unary .sq e => (eval x e) ^ 2
  | .unary _ e => eval x e
  | .binary .add l r => eval x l + eval x r
  | .binary .sub l r => eval x l - eval x r
  | .binary .mul l r => eval x l * eval x r
  | .binary .div l r => eval x l / eval x r
  | .binary _ l _ => eval x l

@[simp] lemma eval_var (x : Fin d → ℝ) (j : Fin d) : eval x (.var j) = x j := rfl
@[simp] lemma eval_cst (x : Fin d → ℝ) (c : ℝ) : eval x (.cst c) = c := rfl
@[simp] lemma eval_sqrt (x : Fin d → ℝ) (e : SymExpr d) :
    eval x (.unary .sqrt e) = Real.sqrt (eval x e) := rfl
@[simp] lemma eval_exp (x : Fin d → ℝ) (e : SymExpr d) :
    eval x (.unary .exp e) = Real.exp (eval x e) := rfl
@[simp] lemma eval_log (x : Fin d → ℝ) (e : SymExpr d) :
    eval x (.unary .log e) = Real.log (eval x e) := rfl
@[simp] lemma eval_sq (x : Fin d → ℝ) (e : SymExpr d) :
    eval x (.unary .sq e) = (eval x e) ^ 2 := rfl
@[simp] lemma eval_add (x : Fin d → ℝ) (l r : SymExpr d) :
    eval x (.binary .add l r) = eval x l + eval x r := rfl
@[simp] lemma eval_sub (x : Fin d → ℝ) (l r : SymExpr d) :
    eval x (.binary .sub l r) = eval x l - eval x r := rfl
@[simp] lemma eval_mul (x : Fin d → ℝ) (l r : SymExpr d) :
    eval x (.binary .mul l r) = eval x l * eval x r := rfl
@[simp] lemma eval_div (x : Fin d → ℝ) (l r : SymExpr d) :
    eval x (.binary .div l r) = eval x l / eval x r := rfl

/-- Number of nodes in a `SymExpr d` expression tree (complexity metric, Section 1.1). -/
def nodeCount : SymExpr d → ℕ
  | .var _ => 1
  | .cst _ => 1
  | .unary _ e => 1 + e.nodeCount
  | .binary _ l r => 1 + l.nodeCount + r.nodeCount

/-- Underlying Mathlib `BinaryTree (ExprOp d)` skeleton (forgetting constant scalars). -/
def toBinaryTree : SymExpr d → BinaryTree (ExprOp d)
  | .var j => .node (.var j) .nil .nil
  | .cst _ => .node .cst .nil .nil
  | .unary o e => .node o .nil e.toBinaryTree
  | .binary o l r => .node o l.toBinaryTree r.toBinaryTree

/-- Domain-validity predicate on data point `x : Fin d → ℝ` with threshold `ε > 0` matching
the MINLP domain constraints (20n), (20o), (20r), (20w):
- for `/`, both numerator² and denominator² are at least `ε` (`ε ≤ eval l ^ 2 ∧ ε ≤ eval r ^ 2`);
- for `sqrt` and `log`, the argument is at least `ε` (`ε ≤ eval e`). -/
def domainValid (ε : ℝ) (x : Fin d → ℝ) : SymExpr d → Prop
  | .var _ => True
  | .cst _ => True
  | .unary o e =>
      (match o with
       | .sqrt => ε ≤ eval x e
       | .log => ε ≤ eval x e
       | _ => True) ∧ domainValid ε x e
  | .binary o l r =>
      (match o with
       | .div => ε ≤ (eval x l) ^ 2 ∧ ε ≤ (eval x r) ^ 2
       | _ => True) ∧ domainValid ε x l ∧ domainValid ε x r

@[simp] lemma domainValid_var (ε : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    domainValid ε x (.var j) ↔ True := Iff.rfl
@[simp] lemma domainValid_cst (ε : ℝ) (x : Fin d → ℝ) (c : ℝ) :
    domainValid ε x (.cst c) ↔ True := Iff.rfl
@[simp] lemma domainValid_sqrt (ε : ℝ) (x : Fin d → ℝ) (e : SymExpr d) :
    domainValid ε x (.unary .sqrt e) ↔ ε ≤ eval x e ∧ domainValid ε x e := Iff.rfl
@[simp] lemma domainValid_exp (ε : ℝ) (x : Fin d → ℝ) (e : SymExpr d) :
    domainValid ε x (.unary .exp e) ↔ True ∧ domainValid ε x e := Iff.rfl
@[simp] lemma domainValid_log (ε : ℝ) (x : Fin d → ℝ) (e : SymExpr d) :
    domainValid ε x (.unary .log e) ↔ ε ≤ eval x e ∧ domainValid ε x e := Iff.rfl
@[simp] lemma domainValid_sq (ε : ℝ) (x : Fin d → ℝ) (e : SymExpr d) :
    domainValid ε x (.unary .sq e) ↔ True ∧ domainValid ε x e := Iff.rfl
@[simp] lemma domainValid_add (ε : ℝ) (x : Fin d → ℝ) (l r : SymExpr d) :
    domainValid ε x (.binary .add l r) ↔ True ∧ domainValid ε x l ∧ domainValid ε x r := Iff.rfl
@[simp] lemma domainValid_sub (ε : ℝ) (x : Fin d → ℝ) (l r : SymExpr d) :
    domainValid ε x (.binary .sub l r) ↔ True ∧ domainValid ε x l ∧ domainValid ε x r := Iff.rfl
@[simp] lemma domainValid_mul (ε : ℝ) (x : Fin d → ℝ) (l r : SymExpr d) :
    domainValid ε x (.binary .mul l r) ↔ True ∧ domainValid ε x l ∧ domainValid ε x r := Iff.rfl
@[simp] lemma domainValid_div (ε : ℝ) (x : Fin d → ℝ) (l r : SymExpr d) :
    domainValid ε x (.binary .div l r) ↔
      (ε ≤ (eval x l) ^ 2 ∧ ε ≤ (eval x r) ^ 2) ∧
        domainValid ε x l ∧ domainValid ε x r := Iff.rfl

end SymExpr

/-! ### Section 2.2 non-full tree example and Section 1.2 expression-tree counting bound -/

/-- Section 2.2 (line 535) non-example: $\mathcal{N} = \{1, 2, 3, 4\}$ violates the full binary
tree condition at node `2`, since left child `4 ∈ {1, 2, 3, 4}` while right child
`5 ∉ {1, 2, 3, 4}`. -/
theorem not_full_children_1234 :
    ¬ (∀ n ∈ ({1, 2, 3, 4} : Finset ℕ),
        2 * n ∈ ({1, 2, 3, 4} : Finset ℕ) ↔ 2 * n + 1 ∈ ({1, 2, 3, 4} : Finset ℕ)) := by
  decide

/-- Perfect depth-`D` expression trees built solely from `B` binary operators (`Fin B`) at
internal nodes and `d` independent variables (`Fin d`) at depth-`D` leaves (Section 1.2,
Footnote 2). -/
def PerfectBinVarTree (B d : ℕ) : ℕ → Type
  | 0 => Fin d
  | δ + 1 => Fin B × PerfectBinVarTree B d δ × PerfectBinVarTree B d δ

/-- Expression trees of depth at most `D` built from `B` binary operators (`Fin B`) and `d`
independent variables (`Fin d`), allowing variable leaves at any depth `≤ D` (Section 1.2,
Footnote 2). -/
def UpToDepthBinVarTree (B d : ℕ) : ℕ → Type
  | 0 => Fin d
  | δ + 1 => Fin d ⊕ (Fin B × UpToDepthBinVarTree B d δ × UpToDepthBinVarTree B d δ)

instance instFintypePerfectBinVarTree (B d : ℕ) : ∀ D : ℕ, Fintype (PerfectBinVarTree B d D)
  | 0 => inferInstanceAs (Fintype (Fin d))
  | δ + 1 =>
      let _ := instFintypePerfectBinVarTree B d δ
      inferInstanceAs (Fintype (Fin B × PerfectBinVarTree B d δ × PerfectBinVarTree B d δ))

instance instFintypeUpToDepthBinVarTree (B d : ℕ) : ∀ D : ℕ, Fintype (UpToDepthBinVarTree B d D)
  | 0 => inferInstanceAs (Fintype (Fin d))
  | δ + 1 =>
      let _ := instFintypeUpToDepthBinVarTree B d δ
      inferInstanceAs
        (Fintype (Fin d ⊕ (Fin B × UpToDepthBinVarTree B d δ × UpToDepthBinVarTree B d δ)))

/-- Embedding of `UpToDepthBinVarTree B d D` into `SymExpr d` given `ops : Fin B → ExprOp d`. -/
def UpToDepthBinVarTree.toSymExpr {B d : ℕ} (ops : Fin B → ExprOp d) :
    ∀ {D : ℕ}, UpToDepthBinVarTree B d D → SymExpr d
  | 0, j => .var j
  | _ + 1, Sum.inl j => .var j
  | _ + 1, Sum.inr (b, l, r) =>
      .binary (ops b) (toSymExpr ops l) (toSymExpr ops r)

lemma UpToDepthBinVarTree.toSymExpr_injective {B d : ℕ} {ops : Fin B → ExprOp d}
    (hops : Function.Injective ops) :
    ∀ {D : ℕ}, Function.Injective (@UpToDepthBinVarTree.toSymExpr B d ops D)
  | 0, j₁, j₂, h => SymExpr.var.inj h
  | _ + 1, Sum.inl j₁, Sum.inl j₂, h => congrArg Sum.inl (SymExpr.var.inj h)
  | _ + 1, Sum.inl _, Sum.inr _, h => nomatch h
  | _ + 1, Sum.inr _, Sum.inl _, h => nomatch h
  | δ + 1, Sum.inr (b₁, l₁, r₁), Sum.inr (b₂, l₂, r₂), h => by
      injection h with hb hl hr
      have ih := @toSymExpr_injective B d ops hops δ
      rw [hops hb, ih hl, ih hr]

/-- **Section 1.2, Footnote 2 recurrence bound**: for any sequence `T : ℕ → ℕ` satisfying
`d ≤ T 0` and `B * (T δ) ^ 2 ≤ T (δ + 1)`, `(B * d) ^ (2 ^ D) ≤ B * T D` for all `D : ℕ`,
hence `((B : ℝ) * d) ^ (2 ^ D) / B ≤ T D` (and `(B * d) ^ (2 ^ D) / B ≤ T D` in `ℕ`) whenever
`0 < B`. -/
theorem exprTree_recurrence_lower_bound {B d : ℕ} {T : ℕ → ℕ}
    (hB : 0 < B) (h0 : d ≤ T 0) (hstep : ∀ δ : ℕ, B * (T δ) ^ 2 ≤ T (δ + 1)) (D : ℕ) :
    (B * d) ^ (2 ^ D) ≤ B * T D ∧
      (B * d) ^ (2 ^ D) / B ≤ T D ∧
      ((B : ℝ) * (d : ℝ)) ^ (2 ^ D) / (B : ℝ) ≤ (T D : ℝ) := by
  have hmul : (B * d) ^ (2 ^ D) ≤ B * T D := by
    induction D with
    | zero =>
      simp only [pow_zero, pow_one]
      exact Nat.mul_le_mul_left B h0
    | succ δ ih =>
      rw [pow_succ, pow_mul]
      calc ((B * d) ^ (2 ^ δ)) ^ 2
          ≤ (B * T δ) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = B * (B * (T δ) ^ 2) := by ring
        _ ≤ B * T (δ + 1) := Nat.mul_le_mul_left B (hstep δ)
  have hreal : ((B : ℝ) * (d : ℝ)) ^ (2 ^ D) / (B : ℝ) ≤ (T D : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    rw [div_le_iff₀ hB_pos]
    have hcast : (((B * d) ^ (2 ^ D) : ℕ) : ℝ) ≤ ((B * T D : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    push_cast at hcast
    linarith
  exact ⟨hmul, Nat.div_le_of_le_mul hmul, hreal⟩

/-- Exact cardinality of `PerfectBinVarTree B d D`: equals `(B * d) ^ (2 ^ D) / B` when `0 < B`. -/
theorem card_perfectBinVarTree {B d : ℕ} (hB : 0 < B) (D : ℕ) :
    Fintype.card (PerfectBinVarTree B d D) * B = (B * d) ^ (2 ^ D) ∧
      Fintype.card (PerfectBinVarTree B d D) = (B * d) ^ (2 ^ D) / B := by
  have hmul : Fintype.card (PerfectBinVarTree B d D) * B = (B * d) ^ (2 ^ D) := by
    induction D with
    | zero =>
      change Fintype.card (Fin d) * B = (B * d) ^ (2 ^ 0)
      rw [Fintype.card_fin, pow_zero, pow_one, mul_comm]
    | succ δ ih =>
      change Fintype.card (Fin B × PerfectBinVarTree B d δ × PerfectBinVarTree B d δ) * B =
        (B * d) ^ (2 ^ (δ + 1))
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_mul]
      calc B * (Fintype.card (PerfectBinVarTree B d δ) *
              Fintype.card (PerfectBinVarTree B d δ)) * B
          = (Fintype.card (PerfectBinVarTree B d δ) * B) ^ 2 := by ring
        _ = ((B * d) ^ (2 ^ δ)) ^ 2 := by rw [ih]
  exact ⟨hmul, (Nat.div_eq_of_eq_mul_left hB hmul.symm).symm⟩

/-- **Section 1.2 strict expression-tree lower bound (line 480)**: for `0 < B`, `0 < d`, and
`1 ≤ D`, the number of binary-operator/variable expression trees of depth at most `D` is strictly
greater than `(B * d) ^ (2 ^ D) / B`. -/
theorem lt_card_upToDepthBinVarTree {B d D : ℕ} (hB : 0 < B) (hd : 0 < d) (hD : 1 ≤ D) :
    (B * d) ^ (2 ^ D) / B < Fintype.card (UpToDepthBinVarTree B d D) := by
  have hge : ∀ δ : ℕ,
      Fintype.card (PerfectBinVarTree B d δ) ≤ Fintype.card (UpToDepthBinVarTree B d δ) := by
    intro δ
    induction δ with
    | zero =>
      change Fintype.card (Fin d) ≤ Fintype.card (Fin d)
      exact le_rfl
    | succ k ih =>
      change Fintype.card (Fin B × PerfectBinVarTree B d k × PerfectBinVarTree B d k) ≤
        Fintype.card (Fin d ⊕ (Fin B × UpToDepthBinVarTree B d k × UpToDepthBinVarTree B d k))
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hmul_le : Fintype.card (PerfectBinVarTree B d k) *
          Fintype.card (PerfectBinVarTree B d k) ≤
          Fintype.card (UpToDepthBinVarTree B d k) *
          Fintype.card (UpToDepthBinVarTree B d k) := Nat.mul_le_mul ih ih
      have := Nat.mul_le_mul_left B hmul_le
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [← (card_perfectBinVarTree hB (k + 1)).2]
  change Fintype.card (Fin B × PerfectBinVarTree B d k × PerfectBinVarTree B d k) <
    Fintype.card (Fin d ⊕ (Fin B × UpToDepthBinVarTree B d k × UpToDepthBinVarTree B d k))
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hmul_le : Fintype.card (PerfectBinVarTree B d k) *
      Fintype.card (PerfectBinVarTree B d k) ≤
      Fintype.card (UpToDepthBinVarTree B d k) *
      Fintype.card (UpToDepthBinVarTree B d k) := Nat.mul_le_mul (hge k) (hge k)
  have := Nat.mul_le_mul_left B hmul_le
  omega

end Papers.arxiv_2102_08351
