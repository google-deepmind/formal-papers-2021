module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2106_14782.UnaryBinaryHex

import Mathlib.Tactic.LinearCombination

/-!
# Marked Ordered Trees and Their Generating Series

Formalization of the marked-ordered-tree structure, Figure 1–2 decompositions, unary-binary
bijection, and generating series from Section 4 ("Marked ordered trees") of Helmut Prodinger,
*"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean axioms:
1. Marked ordered trees `MarkedOrderedTree` (ordered trees where each node's rightmost outgoing
   edge may be marked provided it does not lead to a leaf), node and leaf statistics, and the
   four-way Figure 2 symbolic decomposition `MarkedOrderedTree.figure2_cases`.
2. Explicit structural bijection `markedOrderedTreeEquivUnaryBinary` between `MarkedOrderedTree`
   and uncoloured unary-binary trees `UnaryBinaryTree (Fin 1)` shifting node counts by `1`, finite
   level sets `markedTreesOfNumNodesEq`, and Figure 1 verification (`markedTreeCount 4 = 10`).
3. Generating series `markedTreeSeries R` ($A(z)$), symbolic functional equation
   $A = z + \frac{z}{1 - A} z + \frac{z}{1 - A} 2(A - z)$, and closed-form square-root identity
   $2 A(z) = 1 - z - \sqrt{1 - 6z + 5z^2}$.

## Main declarations

* `Papers.arxiv_2106_14782.RawMarkedOrderedTree`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree.figure2_cases`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree.unaryMarked`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree.consLeft`.
* `Papers.arxiv_2106_14782.markedOrderedTreeEquivUnaryBinary`,
  `Papers.arxiv_2106_14782.markedTreesOfNumNodesEq`,
  `Papers.arxiv_2106_14782.markedTreeCount`,
  `Papers.arxiv_2106_14782.markedTreeCount_values`.
* `Papers.arxiv_2106_14782.markedTreeSeries`,
  `Papers.arxiv_2106_14782.markedTreeSeries_eq`,
  `Papers.arxiv_2106_14782.two_mul_markedTreeSeries_eq_sub_posSqrt`.

## Source correspondence

Anchored to Section 4 of `main.tex` (lines 636–785):
* Marked ordered trees and Figure 1 (`10` trees of size `4`, lines 638–724):
  `MarkedOrderedTree`, `markedTreeCount_values`.
* Symbolic equation in Figure 2 and generating series $A(z)$ (lines 726–785):
  `MarkedOrderedTree.figure2_cases`, `markedTreeSeries_eq`,
  `two_mul_markedTreeSeries_eq_sub_posSqrt`.

## Formalization Notes

None in Section 4 (note the minor `z^3 + 3z^3` print slip for `3z^3` in the illustrative
expansion on line 783; `markedTreeCount_values` verifies `[z^3] A(z) = 3`).
-/

public section

namespace Papers.arxiv_2106_14782

open Finset PowerSeries

/-! ### Marked ordered trees -/

/-- Underlying syntax tree for ordered trees with an optional mark on each node's rightmost
outgoing edge, prior to enforcing that marked edges do not lead to leaves. -/
inductive RawMarkedOrderedTree : Type
  | node (children : List RawMarkedOrderedTree) (rightmostMarked : Bool) : RawMarkedOrderedTree

mutual
/-- Structural equality decision procedure on `RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.decEq : (a b : RawMarkedOrderedTree) → Decidable (a = b)
  | .node cs₁ m₁, .node cs₂ m₂ =>
    match RawMarkedOrderedTree.decEqList cs₁ cs₂, (inferInstance : Decidable (m₁ = m₂)) with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse (fun h ↦ by injection h with hc _; exact h₁ hc)
    | _, isFalse h₂ => isFalse (fun h ↦ by injection h with _ hm; exact h₂ hm)

/-- Structural equality decision procedure on `List RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.decEqList : (a b : List RawMarkedOrderedTree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | x :: xs, y :: ys =>
    match RawMarkedOrderedTree.decEq x y, RawMarkedOrderedTree.decEqList xs ys with
    | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
    | isFalse hx, _ => isFalse (fun h ↦ by injection h with h₁ _; exact hx h₁)
    | _, isFalse hxs => isFalse (fun h ↦ by injection h with _ h₂; exact hxs h₂)
end

/-- Decidable equality on `RawMarkedOrderedTree`. -/
instance RawMarkedOrderedTree.instDecidableEq : DecidableEq RawMarkedOrderedTree :=
  RawMarkedOrderedTree.decEq

/-- Children of the root of a `RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.children : RawMarkedOrderedTree → List RawMarkedOrderedTree
  | .node cs _ => cs

/-- Flag indicating whether the rightmost outgoing root edge is marked. -/
def RawMarkedOrderedTree.rightmostMarked : RawMarkedOrderedTree → Bool
  | .node _ m => m

@[simp] theorem RawMarkedOrderedTree.children_node (cs : List RawMarkedOrderedTree) (m : Bool) :
    (RawMarkedOrderedTree.node cs m).children = cs := by rfl

@[simp] theorem RawMarkedOrderedTree.rightmostMarked_node (cs : List RawMarkedOrderedTree)
    (m : Bool) : (RawMarkedOrderedTree.node cs m).rightmostMarked = m := by rfl

mutual
/-- Number of nodes in a `RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.numNodes : RawMarkedOrderedTree → ℕ
  | .node cs _ => RawMarkedOrderedTree.numNodesList cs + 1

/-- Total number of nodes across a list of `RawMarkedOrderedTree`s. -/
def RawMarkedOrderedTree.numNodesList : List RawMarkedOrderedTree → ℕ
  | [] => 0
  | t :: ts => t.numNodes + RawMarkedOrderedTree.numNodesList ts
end

@[simp] theorem RawMarkedOrderedTree.numNodes_node (cs : List RawMarkedOrderedTree) (m : Bool) :
    (RawMarkedOrderedTree.node cs m).numNodes = RawMarkedOrderedTree.numNodesList cs + 1 := by
  rw [RawMarkedOrderedTree.numNodes]

@[simp] theorem RawMarkedOrderedTree.numNodesList_nil :
    RawMarkedOrderedTree.numNodesList [] = 0 := by rw [RawMarkedOrderedTree.numNodesList]

@[simp] theorem RawMarkedOrderedTree.numNodesList_cons (t : RawMarkedOrderedTree)
    (ts : List RawMarkedOrderedTree) :
    RawMarkedOrderedTree.numNodesList (t :: ts) =
      t.numNodes + RawMarkedOrderedTree.numNodesList ts := by
  rw [RawMarkedOrderedTree.numNodesList]

@[simp] theorem RawMarkedOrderedTree.numNodesList_append (xs ys : List RawMarkedOrderedTree) :
    RawMarkedOrderedTree.numNodesList (xs ++ ys) =
      RawMarkedOrderedTree.numNodesList xs + RawMarkedOrderedTree.numNodesList ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

@[simp] theorem RawMarkedOrderedTree.numNodes_pos (t : RawMarkedOrderedTree) :
    0 < t.numNodes := by cases t; simp

mutual
/-- Number of leaves (endnodes with no children) in a `RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.numLeaves : RawMarkedOrderedTree → ℕ
  | .node [] _ => 1
  | .node (c :: cs) _ => c.numLeaves + RawMarkedOrderedTree.numLeavesList cs

/-- Total number of leaves across a list of `RawMarkedOrderedTree`s. -/
def RawMarkedOrderedTree.numLeavesList : List RawMarkedOrderedTree → ℕ
  | [] => 0
  | t :: ts => t.numLeaves + RawMarkedOrderedTree.numLeavesList ts
end

@[simp] theorem RawMarkedOrderedTree.numLeaves_nil (m : Bool) :
    (RawMarkedOrderedTree.node [] m).numLeaves = 1 := by rw [RawMarkedOrderedTree.numLeaves]

@[simp] theorem RawMarkedOrderedTree.numLeaves_cons (c : RawMarkedOrderedTree)
    (cs : List RawMarkedOrderedTree) (m : Bool) :
    (RawMarkedOrderedTree.node (c :: cs) m).numLeaves =
      c.numLeaves + RawMarkedOrderedTree.numLeavesList cs := by
  rw [RawMarkedOrderedTree.numLeaves]

@[simp] theorem RawMarkedOrderedTree.numLeavesList_nil :
    RawMarkedOrderedTree.numLeavesList [] = 0 := by rw [RawMarkedOrderedTree.numLeavesList]

@[simp] theorem RawMarkedOrderedTree.numLeavesList_cons (t : RawMarkedOrderedTree)
    (ts : List RawMarkedOrderedTree) :
    RawMarkedOrderedTree.numLeavesList (t :: ts) =
      t.numLeaves + RawMarkedOrderedTree.numLeavesList ts := by
  rw [RawMarkedOrderedTree.numLeavesList]

@[simp] theorem RawMarkedOrderedTree.numLeavesList_append (xs ys : List RawMarkedOrderedTree) :
    RawMarkedOrderedTree.numLeavesList (xs ++ ys) =
      RawMarkedOrderedTree.numLeavesList xs + RawMarkedOrderedTree.numLeavesList ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- Every `RawMarkedOrderedTree` has at least one leaf. -/
theorem RawMarkedOrderedTree.numLeaves_pos (t : RawMarkedOrderedTree) : 0 < t.numLeaves := by
  suffices ∀ n (t : RawMarkedOrderedTree), t.numNodes = n → 0 < t.numLeaves from
    this t.numNodes t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨_ | ⟨c, cs⟩, m⟩ rfl
    · simp
    · have hpos := ih c.numNodes (by simp) c rfl
      simp; omega

mutual
/-- Boolean well-formedness check on `RawMarkedOrderedTree`. -/
def RawMarkedOrderedTree.wfBool : RawMarkedOrderedTree → Bool
  | .node [] m => !m
  | .node (c :: cs) m =>
    RawMarkedOrderedTree.wfBoolList (c :: cs) &&
      (!m || decide ((c :: cs).getLast (List.cons_ne_nil c cs) ≠ .node [] false))

/-- Boolean well-formedness check across a list of `RawMarkedOrderedTree`s. -/
def RawMarkedOrderedTree.wfBoolList : List RawMarkedOrderedTree → Bool
  | [] => true
  | t :: ts => t.wfBool && RawMarkedOrderedTree.wfBoolList ts
end

/-- Well-formedness of a `RawMarkedOrderedTree`: every child is well-formed, and a marked
rightmost edge only occurs when `children` is non-empty and its last child is not a leaf. -/
def RawMarkedOrderedTree.IsWellFormed (t : RawMarkedOrderedTree) : Prop :=
  t.wfBool = true

/-- Decidability of `RawMarkedOrderedTree.IsWellFormed`. -/
instance RawMarkedOrderedTree.instDecidableIsWellFormed (t : RawMarkedOrderedTree) :
    Decidable t.IsWellFormed :=
  inferInstanceAs (Decidable (t.wfBool = true))

private lemma append_singleton_inj_mot {α : Type*} {xs₁ xs₂ : List α} {y₁ y₂ : α}
    (h : xs₁ ++ [y₁] = xs₂ ++ [y₂]) : xs₁ = xs₂ ∧ y₁ = y₂ := by
  have hlen : xs₁.length = xs₂.length := by
    have h1 := congrArg List.length h
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton] at h1
    omega
  obtain ⟨hxs, hy⟩ := List.append_inj h hlen
  exact ⟨hxs, by simpa using hy⟩

private lemma wfBoolList_eq_true_iff {cs : List RawMarkedOrderedTree} :
    RawMarkedOrderedTree.wfBoolList cs = true ↔ ∀ c ∈ cs, c.IsWellFormed := by
  induction cs with
  | nil => simp [RawMarkedOrderedTree.wfBoolList]
  | cons c cs ih =>
    rw [RawMarkedOrderedTree.wfBoolList, Bool.and_eq_true, ih]
    simp [RawMarkedOrderedTree.IsWellFormed]

@[simp, grind =] theorem RawMarkedOrderedTree.isWellFormed_node
    (cs : List RawMarkedOrderedTree) (m : Bool) :
    (RawMarkedOrderedTree.node cs m).IsWellFormed ↔
      (∀ c ∈ cs, c.IsWellFormed) ∧
        (m = true → ∃ init last, cs = init ++ [last] ∧ last ≠ .node [] false) := by
  cases cs with
  | nil =>
    rw [RawMarkedOrderedTree.IsWellFormed, RawMarkedOrderedTree.wfBool]
    cases m <;> simp
  | cons c cs =>
    rw [RawMarkedOrderedTree.IsWellFormed, RawMarkedOrderedTree.wfBool, Bool.and_eq_true,
      wfBoolList_eq_true_iff]
    refine and_congr_right' ?_
    cases m with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, true_imp_iff]
      constructor
      · intro hne
        exact ⟨(c :: cs).dropLast, (c :: cs).getLast (List.cons_ne_nil c cs),
          (List.dropLast_append_getLast (List.cons_ne_nil c cs)).symm, hne⟩
      · rintro ⟨init, last, heq, hne⟩
        have h1 : (c :: cs).dropLast ++ [(c :: cs).getLast (List.cons_ne_nil c cs)] = c :: cs :=
          List.dropLast_append_getLast (List.cons_ne_nil c cs)
        obtain ⟨_, hlast⟩ := append_singleton_inj_mot (h1.trans heq)
        rwa [hlast]

/-- Marked ordered trees (Section 4): rooted ordered trees in which each node's rightmost outgoing
edge may be marked (`true`) or unmarked (`false`), provided a marked edge never leads to a leaf. -/
@[ext]
structure MarkedOrderedTree : Type where
  /-- Underlying raw syntax tree. -/
  raw : RawMarkedOrderedTree
  /-- Proof that marked rightmost edges only lead to non-leaf children. -/
  isWellFormed : raw.IsWellFormed
  deriving DecidableEq

/-- Number of nodes in a `MarkedOrderedTree` (`≥ 1`). -/
def MarkedOrderedTree.numNodes (t : MarkedOrderedTree) : ℕ := t.raw.numNodes

/-- Definitional expansion of `MarkedOrderedTree.numNodes`. -/
theorem MarkedOrderedTree.numNodes_def (t : MarkedOrderedTree) :
    t.numNodes = t.raw.numNodes := by rfl

/-- Number of leaves (endnodes) in a `MarkedOrderedTree` (`≥ 1`). -/
def MarkedOrderedTree.numLeaves (t : MarkedOrderedTree) : ℕ := t.raw.numLeaves

/-- Definitional expansion of `MarkedOrderedTree.numLeaves`. -/
theorem MarkedOrderedTree.numLeaves_def (t : MarkedOrderedTree) :
    t.numLeaves = t.raw.numLeaves := by rfl

@[simp] theorem MarkedOrderedTree.numNodes_pos (t : MarkedOrderedTree) : 0 < t.numNodes :=
  t.raw.numNodes_pos

@[simp] theorem MarkedOrderedTree.numLeaves_pos (t : MarkedOrderedTree) : 0 < t.numLeaves :=
  t.raw.numLeaves_pos

/-- Root-mark flag of a `MarkedOrderedTree`. -/
def MarkedOrderedTree.rightmostMarked (t : MarkedOrderedTree) : Bool := t.raw.rightmostMarked

/-- Definitional expansion of `MarkedOrderedTree.rightmostMarked`. -/
theorem MarkedOrderedTree.rightmostMarked_def (t : MarkedOrderedTree) :
    t.rightmostMarked = t.raw.rightmostMarked := by rfl

/-- Ordered list of root subtrees of a `MarkedOrderedTree`. -/
def MarkedOrderedTree.children (t : MarkedOrderedTree) : List MarkedOrderedTree :=
  match t.raw, t.isWellFormed with
  | .node cs m, hwf =>
    have hcs := ((RawMarkedOrderedTree.isWellFormed_node cs m).mp hwf).1
    cs.attach.map fun ⟨c, hc⟩ ↦ ⟨c, hcs c hc⟩

@[simp] theorem MarkedOrderedTree.map_raw_children (t : MarkedOrderedTree) :
    t.children.map MarkedOrderedTree.raw = t.raw.children := by
  rcases t with ⟨⟨cs, m⟩, hwf⟩; simp [MarkedOrderedTree.children]

/-- Single-node marked ordered tree $\circ$ (Figure 2, first summand: `1` node, `1` leaf). -/
@[expose] def MarkedOrderedTree.corolla : MarkedOrderedTree :=
  ⟨.node [] false, by simp⟩

@[simp, grind =] theorem MarkedOrderedTree.numNodes_corolla :
    MarkedOrderedTree.corolla.numNodes = 1 := by
  simp [MarkedOrderedTree.numNodes, MarkedOrderedTree.corolla]

@[simp, grind =] theorem MarkedOrderedTree.numLeaves_corolla :
    MarkedOrderedTree.corolla.numLeaves = 1 := by
  simp [MarkedOrderedTree.numLeaves, MarkedOrderedTree.corolla]

@[simp] theorem MarkedOrderedTree.children_corolla :
    MarkedOrderedTree.corolla.children = [] := by
  simp [MarkedOrderedTree.children, MarkedOrderedTree.corolla]

@[simp] theorem MarkedOrderedTree.eq_corolla_iff_raw {t : MarkedOrderedTree} :
    t = .corolla ↔ t.raw = .node [] false :=
  MarkedOrderedTree.ext_iff

@[simp] theorem MarkedOrderedTree.children_eq_nil_iff {t : MarkedOrderedTree} :
    t.children = [] ↔ t = .corolla := by
  rcases t with ⟨⟨_ | ⟨c, cs⟩, false | true⟩, hwf⟩
  · simp [MarkedOrderedTree.children, MarkedOrderedTree.corolla]
  · have h := (RawMarkedOrderedTree.isWellFormed_node [] true).mp hwf; simp at h
  · simp [MarkedOrderedTree.children, MarkedOrderedTree.corolla]
  · simp [MarkedOrderedTree.children, MarkedOrderedTree.corolla]

@[simp] theorem MarkedOrderedTree.numNodes_eq_one_iff {t : MarkedOrderedTree} :
    t.numNodes = 1 ↔ t = .corolla := by
  rcases t with ⟨⟨_ | ⟨c, cs⟩, false | true⟩, hwf⟩
  · simp [MarkedOrderedTree.numNodes, MarkedOrderedTree.corolla]
  · have h := (RawMarkedOrderedTree.isWellFormed_node [] true).mp hwf; simp at h
  · have hc := c.numNodes_pos
    simp only [MarkedOrderedTree.numNodes, RawMarkedOrderedTree.numNodes_node,
      RawMarkedOrderedTree.numNodesList_cons, MarkedOrderedTree.corolla,
      MarkedOrderedTree.ext_iff, RawMarkedOrderedTree.node.injEq, reduceCtorEq, and_true, iff_false]
    omega
  · have hc := c.numNodes_pos
    simp only [MarkedOrderedTree.numNodes, RawMarkedOrderedTree.numNodes_node,
      RawMarkedOrderedTree.numNodesList_cons, MarkedOrderedTree.corolla,
      MarkedOrderedTree.ext_iff, RawMarkedOrderedTree.node.injEq, reduceCtorEq, false_and,
      iff_false]
    omega

/-- Figure 2 constructor (second summand): root with `leftChildren` and an unmarked leaf rightmost
child $\circ$. -/
def MarkedOrderedTree.mkLeafRight (leftChildren : List MarkedOrderedTree) : MarkedOrderedTree :=
  ⟨.node (leftChildren.map MarkedOrderedTree.raw ++ [.node [] false]) false, by
    rw [RawMarkedOrderedTree.isWellFormed_node]
    refine ⟨?_, by simp⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc; exact t.isWellFormed
    · rw [List.mem_singleton.mp hc]; simp⟩

/-- Figure 2 constructor (third summand): root with `leftChildren` and an unmarked non-leaf
rightmost child `rightChild ≠ corolla`. -/
def MarkedOrderedTree.mkNonleafRightUnmarked (leftChildren : List MarkedOrderedTree)
    (rightChild : MarkedOrderedTree) (_hr : rightChild ≠ .corolla) : MarkedOrderedTree :=
  ⟨.node (leftChildren.map MarkedOrderedTree.raw ++ [rightChild.raw]) false, by
    rw [RawMarkedOrderedTree.isWellFormed_node]
    refine ⟨?_, by simp⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc; exact t.isWellFormed
    · rw [List.mem_singleton.mp hc]; exact rightChild.isWellFormed⟩

/-- Figure 2 constructor (fourth summand): root with `leftChildren` and a marked non-leaf rightmost
child `rightChild ≠ corolla`. -/
def MarkedOrderedTree.mkNonleafRightMarked (leftChildren : List MarkedOrderedTree)
    (rightChild : MarkedOrderedTree) (hr : rightChild ≠ .corolla) : MarkedOrderedTree :=
  ⟨.node (leftChildren.map MarkedOrderedTree.raw ++ [rightChild.raw]) true, by
    rw [RawMarkedOrderedTree.isWellFormed_node]
    refine ⟨?_, fun _ ↦ ⟨leftChildren.map MarkedOrderedTree.raw, rightChild.raw, rfl, ?_⟩⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc; exact t.isWellFormed
      · rw [List.mem_singleton.mp hc]; exact rightChild.isWellFormed
    · exact fun hraw ↦ hr (MarkedOrderedTree.ext hraw)⟩

/-- Figure 2 partition of `MarkedOrderedTree`: every marked ordered tree is either `corolla`,
`mkLeafRight lefts`, `mkNonleafRightUnmarked lefts r hr`, or `mkNonleafRightMarked lefts r hr`. -/
theorem MarkedOrderedTree.figure2_cases (t : MarkedOrderedTree) :
    t = .corolla ∨
      (∃ lefts, t = .mkLeafRight lefts) ∨
      (∃ lefts r, ∃ hr : r ≠ .corolla, t = .mkNonleafRightUnmarked lefts r hr) ∨
      (∃ lefts r, ∃ hr : r ≠ .corolla, t = .mkNonleafRightMarked lefts r hr) := by
  rcases t with ⟨⟨cs, m⟩, hwf⟩
  have hwf' := (RawMarkedOrderedTree.isWellFormed_node cs m).mp hwf
  rcases cs.eq_nil_or_concat with rfl | ⟨init, last, hcat⟩
  · cases m with
    | false => exact Or.inl rfl
    | true => simp at hwf'
  · rw [List.concat_eq_append] at hcat; subst hcat
    let lefts : List MarkedOrderedTree :=
      init.attach.map fun ⟨c, hc⟩ ↦ ⟨c, hwf'.1 c (List.mem_append_left _ hc)⟩
    have hmap : lefts.map MarkedOrderedTree.raw = init := by simp [lefts]
    let r : MarkedOrderedTree := ⟨last, hwf'.1 last (by simp)⟩
    cases m with
    | false =>
      by_cases hr : r = .corolla
      · have hlast : last = .node [] false := MarkedOrderedTree.ext_iff.mp hr
        refine Or.inr (Or.inl ⟨lefts, MarkedOrderedTree.ext ?_⟩)
        simp [MarkedOrderedTree.mkLeafRight, hmap, hlast]
      · refine Or.inr (Or.inr (Or.inl ⟨lefts, r, hr, MarkedOrderedTree.ext ?_⟩))
        simp [MarkedOrderedTree.mkNonleafRightUnmarked, hmap, r]
    | true =>
      obtain ⟨init', last', heq, hne⟩ := hwf'.2 rfl
      obtain ⟨_, rfl⟩ := append_singleton_inj_mot heq
      have hr : r ≠ .corolla := fun h ↦ hne (MarkedOrderedTree.ext_iff.mp h)
      refine Or.inr (Or.inr (Or.inr ⟨lefts, r, hr, MarkedOrderedTree.ext ?_⟩))
      simp [MarkedOrderedTree.mkNonleafRightMarked, hmap, r]

/-! ### Bijection with uncoloured unary-binary trees (`a = 1`) and generating series -/

private lemma isWellFormed_tail_node {first second : RawMarkedOrderedTree}
    {rest : List RawMarkedOrderedTree} {m : Bool}
    (hwf : (RawMarkedOrderedTree.node (first :: second :: rest) m).IsWellFormed) :
    (RawMarkedOrderedTree.node (second :: rest) m).IsWellFormed := by
  have hwf' := (RawMarkedOrderedTree.isWellFormed_node _ m).mp hwf
  rw [RawMarkedOrderedTree.isWellFormed_node]
  refine ⟨fun c hc ↦ hwf'.1 c (List.mem_cons_of_mem first hc), fun hm ↦ ?_⟩
  obtain ⟨_ | ⟨x, xs⟩, last, heq, hne⟩ := hwf'.2 hm
  · simp at heq
  · simp only [List.cons_append, List.cons.injEq] at heq
    exact ⟨xs, last, heq.2, hne⟩

private lemma single_marked_ne_leaf {first : RawMarkedOrderedTree}
    (hwf : (RawMarkedOrderedTree.node [first] true).IsWellFormed) :
    first ≠ .node [] false := by
  obtain ⟨init, last, heq, hne⟩ :=
    ((RawMarkedOrderedTree.isWellFormed_node [first] true).mp hwf).2 rfl
  have heq' : ([] : List RawMarkedOrderedTree) ++ [first] = init ++ [last] := heq
  rwa [(append_singleton_inj_mot heq').2]

private def markedToUBAux :
    (raw : RawMarkedOrderedTree) → raw.IsWellFormed →
      {u : UnaryBinaryTree (Fin 1) //
        (u = .nil ↔ raw = .node [] false) ∧ u.numNodes + 1 = raw.numNodes}
  | .node [] false, _ => ⟨.nil, by simp, by simp⟩
  | .node [] true, hwf =>
    False.elim (by have h := (RawMarkedOrderedTree.isWellFormed_node [] true).mp hwf; simp at h)
  | .node [first] true, hwf =>
    have hf_wf := ((RawMarkedOrderedTree.isWellFormed_node [first] true).mp hwf).1 first (by simp)
    let res := markedToUBAux first hf_wf
    ⟨.unary 0 res.1 (fun h ↦ single_marked_ne_leaf hwf (res.2.1.mp h)), by simp, by
      have := res.2.2; simp [UnaryBinaryTree.numNodes_unary]; omega⟩
  | .node [first] false, hwf =>
    have hf_wf := ((RawMarkedOrderedTree.isWellFormed_node [first] false).mp hwf).1 first (by simp)
    let res := markedToUBAux first hf_wf
    ⟨.bin res.1 .nil, by simp, by
      have := res.2.2; simp [UnaryBinaryTree.numNodes_bin]; omega⟩
  | .node (first :: second :: rest) m, hwf =>
    have hf_wf := ((RawMarkedOrderedTree.isWellFormed_node _ m).mp hwf).1 first (by simp)
    let res₁ := markedToUBAux first hf_wf
    let res₂ := markedToUBAux (.node (second :: rest) m) (isWellFormed_tail_node hwf)
    ⟨.bin res₁.1 res₂.1, by simp, by
      have h1 := res₁.2.2; have h2 := res₂.2.2
      rw [UnaryBinaryTree.numNodes_bin]; simp at h2 ⊢; omega⟩
  termination_by raw => raw.numNodes
  decreasing_by all_goals simp_wf

private def markedToUB (t : MarkedOrderedTree) : UnaryBinaryTree (Fin 1) :=
  (markedToUBAux t.raw t.isWellFormed).1

private lemma markedToUB_eq_nil_iff {t : MarkedOrderedTree} :
    markedToUB t = .nil ↔ t = .corolla := by
  simpa [markedToUB, MarkedOrderedTree.corolla, MarkedOrderedTree.ext_iff] using
    (markedToUBAux t.raw t.isWellFormed).2.1

private lemma markedToUB_nil (hwf : (RawMarkedOrderedTree.node [] false).IsWellFormed) :
    markedToUB ⟨.node [] false, hwf⟩ = .nil := by
  dsimp only [markedToUB]; rw [markedToUBAux]

private lemma markedToUB_single_true (first : RawMarkedOrderedTree)
    (hwf : (RawMarkedOrderedTree.node [first] true).IsWellFormed) :
    markedToUB ⟨.node [first] true, hwf⟩ =
      .unary 0
        (markedToUB ⟨first, ((RawMarkedOrderedTree.isWellFormed_node _ _).mp hwf).1 _ (by simp)⟩)
        (fun h ↦ single_marked_ne_leaf hwf
          (MarkedOrderedTree.eq_corolla_iff_raw.mp (markedToUB_eq_nil_iff.mp h))) := by
  ext; dsimp only [markedToUB]; rw [markedToUBAux]

private lemma markedToUB_single_false (first : RawMarkedOrderedTree)
    (hwf : (RawMarkedOrderedTree.node [first] false).IsWellFormed) :
    markedToUB ⟨.node [first] false, hwf⟩ =
      .bin
        (markedToUB ⟨first, ((RawMarkedOrderedTree.isWellFormed_node _ _).mp hwf).1 _ (by simp)⟩)
        .nil := by
  dsimp only [markedToUB]; rw [markedToUBAux]

private lemma markedToUB_cons_cons (first second : RawMarkedOrderedTree)
    (rest : List RawMarkedOrderedTree) (m : Bool)
    (hwf : (RawMarkedOrderedTree.node (first :: second :: rest) m).IsWellFormed) :
    markedToUB ⟨.node (first :: second :: rest) m, hwf⟩ =
      .bin
        (markedToUB ⟨first, ((RawMarkedOrderedTree.isWellFormed_node _ _).mp hwf).1 _ (by simp)⟩)
        (markedToUB ⟨.node (second :: rest) m, isWellFormed_tail_node hwf⟩) := by
  dsimp only [markedToUB]; rw [markedToUBAux]

/-- Attach a marked root edge above a single non-leaf subtree `c ≠ corolla`. -/
def MarkedOrderedTree.unaryMarked (c : MarkedOrderedTree) (hc : c ≠ .corolla) :
    MarkedOrderedTree :=
  ⟨.node [c.raw] true, by
    rw [RawMarkedOrderedTree.isWellFormed_node]
    exact ⟨by simpa using c.isWellFormed,
      fun _ ↦ ⟨[], c.raw, rfl, fun hraw ↦ hc (MarkedOrderedTree.ext hraw)⟩⟩⟩

@[simp] theorem MarkedOrderedTree.raw_unaryMarked (c : MarkedOrderedTree) (hc : c ≠ .corolla) :
    (MarkedOrderedTree.unaryMarked c hc).raw = .node [c.raw] true := by rfl

@[simp] theorem MarkedOrderedTree.numLeaves_unaryMarked (c : MarkedOrderedTree)
    (hc : c ≠ .corolla) : (MarkedOrderedTree.unaryMarked c hc).numLeaves = c.numLeaves := by
  simp [MarkedOrderedTree.unaryMarked, MarkedOrderedTree.numLeaves]

/-- Prepend `l` as the leftmost child of the root of `r` (preserving `r`'s rightmost-edge mark
when `r ≠ corolla`, and unmarked when `r = corolla`). -/
def MarkedOrderedTree.consLeft (l r : MarkedOrderedTree) : MarkedOrderedTree :=
  match r.raw, r.isWellFormed with
  | .node [] _, _ =>
    ⟨.node [l.raw] false, by
      rw [RawMarkedOrderedTree.isWellFormed_node]; exact ⟨by simpa using l.isWellFormed, by simp⟩⟩
  | .node (second :: rest) m, hr_wf =>
    ⟨.node (l.raw :: second :: rest) m, by
      have hr' := (RawMarkedOrderedTree.isWellFormed_node (second :: rest) m).mp hr_wf
      rw [RawMarkedOrderedTree.isWellFormed_node]
      refine ⟨fun x hx ↦ ?_, fun hm ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact l.isWellFormed
        · exact hr'.1 x hx
      · obtain ⟨init, last, heq, hne⟩ := hr'.2 hm
        exact ⟨l.raw :: init, last, by simp [heq], hne⟩⟩

@[simp] theorem MarkedOrderedTree.raw_consLeft_corolla (l : MarkedOrderedTree) :
    (MarkedOrderedTree.consLeft l .corolla).raw = .node [l.raw] false := by rfl

theorem MarkedOrderedTree.raw_consLeft_of_ne_corolla (l : MarkedOrderedTree)
    {r : MarkedOrderedTree} (hr : r ≠ .corolla) :
    ∃ second rest,
      r.raw = .node (second :: rest) r.rightmostMarked ∧
      (MarkedOrderedTree.consLeft l r).raw =
        .node (l.raw :: second :: rest) r.rightmostMarked := by
  rcases r with ⟨⟨_ | ⟨second, rest⟩, m⟩, hwf⟩
  · have hm : m = false := by
      have h := (RawMarkedOrderedTree.isWellFormed_node [] m).mp hwf
      cases m <;> simp at h ⊢
    subst hm; exact absurd rfl hr
  · exact ⟨second, rest, rfl, rfl⟩

@[simp] theorem MarkedOrderedTree.numLeaves_consLeft (l r : MarkedOrderedTree) :
    (MarkedOrderedTree.consLeft l r).numLeaves =
      if r = .corolla then l.numLeaves else l.numLeaves + r.numLeaves := by
  rcases r with ⟨⟨_ | ⟨second, rest⟩, m⟩, hwf⟩
  · have hm : m = false := by
      have h := (RawMarkedOrderedTree.isWellFormed_node [] m).mp hwf
      cases m <;> simp at h ⊢
    subst hm; simp [MarkedOrderedTree.consLeft, MarkedOrderedTree.numLeaves]
  · have hne : (⟨.node (second :: rest) m, hwf⟩ : MarkedOrderedTree) ≠ .corolla := by
      simp [MarkedOrderedTree.corolla]
    simp [hne, MarkedOrderedTree.consLeft, MarkedOrderedTree.numLeaves]

private def ubToMarkedAux (u : UnaryBinaryTree (Fin 1)) :
    {t : MarkedOrderedTree // t = .corolla ↔ u = .nil} :=
  UnaryBinaryTree.recOn' u
    ⟨.corolla, by simp⟩
    (fun _ _ hne ih ↦
      ⟨.unaryMarked ih.1 (fun h ↦ hne (ih.2.mp h)), by simp [MarkedOrderedTree.unaryMarked]⟩)
    (fun _ _ ihl ihr ↦
      ⟨.consLeft ihl.1 ihr.1, by
        rcases ihr with ⟨⟨⟨cs, m⟩, _⟩, _⟩; cases cs <;> simp [MarkedOrderedTree.consLeft]⟩)

private def ubToMarked (u : UnaryBinaryTree (Fin 1)) : MarkedOrderedTree :=
  (ubToMarkedAux u).1

private lemma ubToMarked_eq_corolla_iff {u : UnaryBinaryTree (Fin 1)} :
    ubToMarked u = .corolla ↔ u = .nil := (ubToMarkedAux u).2

private lemma ubToMarked_nil : ubToMarked .nil = .corolla := by simp [ubToMarked, ubToMarkedAux]

private lemma ubToMarked_unary (c : Fin 1) (child : UnaryBinaryTree (Fin 1)) (hne : child ≠ .nil) :
    ubToMarked (.unary c child hne) =
      .unaryMarked (ubToMarked child) (fun h ↦ hne (ubToMarked_eq_corolla_iff.mp h)) := by
  simp [ubToMarked, ubToMarkedAux]

private lemma ubToMarked_bin (l r : UnaryBinaryTree (Fin 1)) :
    ubToMarked (.bin l r) = .consLeft (ubToMarked l) (ubToMarked r) := by
  simp [ubToMarked, ubToMarkedAux]

private lemma ubToMarked_markedToUB (t : MarkedOrderedTree) :
    ubToMarked (markedToUB t) = t := by
  suffices ∀ n (raw : RawMarkedOrderedTree) (hwf : raw.IsWellFormed),
      raw.numNodes = n → ubToMarked (markedToUB ⟨raw, hwf⟩) = ⟨raw, hwf⟩ from
    this t.raw.numNodes t.raw t.isWellFormed rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨cs, m⟩ hwf rfl
    have hwf' := (RawMarkedOrderedTree.isWellFormed_node cs m).mp hwf
    match cs, m with
    | [], false => rw [markedToUB_nil, ubToMarked_nil]; rfl
    | [], true => simp at hwf'
    | [first], true =>
      have ih₁ := ih _ (by simp) first (hwf'.1 first (by simp)) rfl
      rw [markedToUB_single_true, ubToMarked_unary]; ext; simp [MarkedOrderedTree.unaryMarked, ih₁]
    | [first], false =>
      have ih₁ := ih _ (by simp) first (hwf'.1 first (by simp)) rfl
      rw [markedToUB_single_false, ubToMarked_bin, ubToMarked_nil]
      ext; simp [MarkedOrderedTree.consLeft, MarkedOrderedTree.corolla, ih₁]
    | first :: second :: rest, m =>
      have ih₁ := ih _ (by simp) first (hwf'.1 first (by simp)) rfl
      have ih₂ := ih _ (by have := first.numNodes_pos; simp)
        (.node (second :: rest) m) (isWellFormed_tail_node hwf) rfl
      rw [markedToUB_cons_cons, ubToMarked_bin, ih₁, ih₂]; ext; simp [MarkedOrderedTree.consLeft]

private lemma markedToUB_ubToMarked (u : UnaryBinaryTree (Fin 1)) :
    markedToUB (ubToMarked u) = u := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => rw [ubToMarked_nil]; exact markedToUB_nil _
  | unary c child hne ih =>
    obtain rfl := Fin.eq_zero c
    rw [ubToMarked_unary]; dsimp [MarkedOrderedTree.unaryMarked]; rw [markedToUB_single_true]
    ext; exact congrArg (RawUnaryBinaryTree.unary 0) (congrArg UnaryBinaryTree.raw ih)
  | bin l r ihl ihr =>
    rw [ubToMarked_bin]
    generalize htr : ubToMarked r = tr
    have htr_iff : tr = .corolla ↔ r = .nil := by rw [← htr]; exact ubToMarked_eq_corolla_iff
    have ihr' : markedToUB tr = r := by rw [← htr]; exact ihr
    rcases tr with ⟨⟨_ | ⟨second, rest⟩, m_r⟩, hwf_r⟩
    · have hm_r : m_r = false := by
        have h := (RawMarkedOrderedTree.isWellFormed_node [] m_r).mp hwf_r
        cases m_r <;> simp at h ⊢
      subst hm_r
      obtain rfl := htr_iff.mp rfl
      dsimp [MarkedOrderedTree.consLeft]; rw [markedToUB_single_false]
      exact congrArg (fun x ↦ UnaryBinaryTree.bin x .nil) ihl
    · dsimp [MarkedOrderedTree.consLeft]; rw [markedToUB_cons_cons]
      exact congrArg₂ UnaryBinaryTree.bin ihl ihr'

/-- Explicit structural bijection between marked ordered trees $\mathscr{A}$ and uncoloured
unary-binary trees $\mathscr{M} = \mathrm{UnaryBinaryTree}(\mathrm{Fin}\,1)$, shifting node counts
by `1` (`(markedOrderedTreeEquivUnaryBinary t).numNodes + 1 = t.numNodes`). -/
def markedOrderedTreeEquivUnaryBinary : MarkedOrderedTree ≃ UnaryBinaryTree (Fin 1) where
  toFun := markedToUB
  invFun := ubToMarked
  left_inv := ubToMarked_markedToUB
  right_inv := markedToUB_ubToMarked

@[simp] theorem markedOrderedTreeEquivUnaryBinary_corolla :
    markedOrderedTreeEquivUnaryBinary .corolla = .nil := markedToUB_nil _

@[simp] theorem markedOrderedTreeEquivUnaryBinary_symm_nil :
    markedOrderedTreeEquivUnaryBinary.symm .nil = .corolla := ubToMarked_nil

/-- `markedOrderedTreeEquivUnaryBinary.symm u` is the 1-node `.corolla` iff `u = .nil`. -/
theorem markedOrderedTreeEquivUnaryBinary_symm_eq_corolla_iff
    {u : UnaryBinaryTree (Fin 1)} :
    markedOrderedTreeEquivUnaryBinary.symm u = .corolla ↔ u = .nil :=
  ubToMarked_eq_corolla_iff

@[simp] theorem markedOrderedTreeEquivUnaryBinary_symm_unary (c : Fin 1)
    (child : UnaryBinaryTree (Fin 1)) (hne : child ≠ .nil) :
    markedOrderedTreeEquivUnaryBinary.symm (.unary c child hne) =
      .unaryMarked (markedOrderedTreeEquivUnaryBinary.symm child)
        (fun h ↦ hne (markedOrderedTreeEquivUnaryBinary_symm_eq_corolla_iff.mp h)) :=
  ubToMarked_unary c child hne

@[simp] theorem markedOrderedTreeEquivUnaryBinary_symm_bin
    (l r : UnaryBinaryTree (Fin 1)) :
    markedOrderedTreeEquivUnaryBinary.symm (.bin l r) =
      .consLeft (markedOrderedTreeEquivUnaryBinary.symm l)
        (markedOrderedTreeEquivUnaryBinary.symm r) :=
  ubToMarked_bin l r

@[simp, grind =] theorem numNodes_markedOrderedTreeEquivUnaryBinary (t : MarkedOrderedTree) :
    (markedOrderedTreeEquivUnaryBinary t).numNodes + 1 = t.numNodes :=
  (markedToUBAux t.raw t.isWellFormed).2.2

@[simp] theorem numNodes_markedOrderedTreeEquivUnaryBinary_symm (u : UnaryBinaryTree (Fin 1)) :
    (markedOrderedTreeEquivUnaryBinary.symm u).numNodes = u.numNodes + 1 := by
  have h := numNodes_markedOrderedTreeEquivUnaryBinary (markedOrderedTreeEquivUnaryBinary.symm u)
  simpa using h.symm

/-- Finset of marked ordered trees with `n` nodes. -/
def markedTreesOfNumNodesEq : ℕ → Finset MarkedOrderedTree
  | 0 => ∅
  | n + 1 => (ubTreesOfNumNodesEq 1 n).map markedOrderedTreeEquivUnaryBinary.symm.toEmbedding

/-- Definitional equation for `markedTreesOfNumNodesEq (n + 1)`. -/
theorem markedTreesOfNumNodesEq_succ (n : ℕ) :
    markedTreesOfNumNodesEq (n + 1) =
      (ubTreesOfNumNodesEq 1 n).map markedOrderedTreeEquivUnaryBinary.symm.toEmbedding := by rfl

@[simp, grind =] theorem mem_markedTreesOfNumNodesEq {n : ℕ} {t : MarkedOrderedTree} :
    t ∈ markedTreesOfNumNodesEq n ↔ t.numNodes = n := by
  cases n with
  | zero => have := t.numNodes_pos; simp [markedTreesOfNumNodesEq]; omega
  | succ n =>
    simp only [markedTreesOfNumNodesEq, Finset.mem_map_equiv, Equiv.symm_symm,
      mem_ubTreesOfNumNodesEq]
    have := numNodes_markedOrderedTreeEquivUnaryBinary t; omega

@[simp] theorem markedTreesOfNumNodesEq_zero : markedTreesOfNumNodesEq 0 = ∅ := by rfl

@[simp] theorem markedTreesOfNumNodesEq_one : markedTreesOfNumNodesEq 1 = {.corolla} := by
  ext t; simp

/-- Number of marked ordered trees with `n` nodes. -/
def markedTreeCount (n : ℕ) : ℕ := #(markedTreesOfNumNodesEq n)

/-- Definitional expansion of `markedTreeCount`. -/
theorem markedTreeCount_def (n : ℕ) : markedTreeCount n = #(markedTreesOfNumNodesEq n) := by rfl

@[simp] theorem markedTreeCount_zero : markedTreeCount 0 = 0 := by simp [markedTreeCount_def]

@[simp] theorem markedTreeCount_succ (n : ℕ) :
    markedTreeCount (n + 1) = unaryBinaryCount 1 n := by
  simp [markedTreeCount_def, markedTreesOfNumNodesEq, unaryBinaryCount_def]

/-- Verification of initial counts and Figure 1 (`10` marked ordered trees with `4` nodes):
`markedTreeCount 0 = 0`, `1, 1, 3, 10, 36` for `n = 1, 2, 3, 4, 5`. -/
theorem markedTreeCount_values :
    markedTreeCount 0 = 0 ∧ markedTreeCount 1 = 1 ∧ markedTreeCount 2 = 1 ∧
      markedTreeCount 3 = 3 ∧ markedTreeCount 4 = 10 ∧ markedTreeCount 5 = 36 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := unaryBinaryCount_one_values
  exact ⟨markedTreeCount_zero, by simp [h0], by simp [h1],
    by simp [h2], by simp [h3], by simp [h4]⟩

/-- Generating series $A(z) = \sum_{n \ge 0} \mathrm{markedTreeCount}(n)\, z^n$ in `R⟦X⟧`
of marked ordered trees (Section 4). -/
noncomputable def markedTreeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (markedTreeCount n : R)

/-- Definitional expansion of `markedTreeSeries`. -/
theorem markedTreeSeries_def (R : Type*) [CommRing R] :
    markedTreeSeries R = PowerSeries.mk fun n ↦ (markedTreeCount n : R) := by rfl

@[simp, grind =] theorem coeff_markedTreeSeries {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (markedTreeSeries R) = (markedTreeCount n : R) := by
  rw [markedTreeSeries_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_markedTreeSeries (R : Type*) [CommRing R] :
    constantCoeff (markedTreeSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_markedTreeSeries,
    markedTreeCount_zero, Nat.cast_zero]

/-- `markedTreeSeries R` shifts `unaryBinarySeries R 1` by `X`: `A(z) = z * M(z)`. -/
theorem markedTreeSeries_eq_X_mul_unaryBinarySeries (R : Type*) [CommRing R] :
    markedTreeSeries R = X * unaryBinarySeries R 1 := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- Substitution identity `markedTreeSeries R = X * (1 + unaryBinaryParam R 1)`
(`A(z) = z (1 + v)`). -/
theorem markedTreeSeries_eq_X_mul_one_add_param (R : Type*) [CommRing R] :
    markedTreeSeries R = X * (1 + unaryBinaryParam R 1) := by
  rw [one_add_unaryBinaryParam, markedTreeSeries_eq_X_mul_unaryBinarySeries]

/-- `1 - markedTreeSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_markedTreeSeries (R : Type*) [CommRing R] :
    IsUnit (1 - markedTreeSeries R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Quadratic relation `A = X + X * (A - X) + A ^ 2` for `A = markedTreeSeries R`. -/
theorem markedTreeSeries_quad_eq (R : Type*) [CommRing R] :
    markedTreeSeries R = X + X * (markedTreeSeries R - X) + markedTreeSeries R ^ 2 := by
  rw [markedTreeSeries_eq_X_mul_unaryBinarySeries]
  have heq := unaryBinarySeries_eq R 1
  push_cast at heq
  linear_combination X * heq

/-- Symbolic functional equation for `markedTreeSeries R` (Section 4, Figure 2):
`A = X + (X / (1 - A)) * X + (X / (1 - A)) * (2 * (A - X))`. -/
theorem markedTreeSeries_eq (R : Type*) [CommRing R] :
    markedTreeSeries R =
      X + X * Ring.inverse (1 - markedTreeSeries R) * X +
        X * Ring.inverse (1 - markedTreeSeries R) * (2 * (markedTreeSeries R - X)) := by
  set A := markedTreeSeries R
  have hunit : IsUnit (1 - A) := isUnit_one_sub_markedTreeSeries R
  have hquad : A - (X + X * (A - X) + A ^ 2) = 0 := sub_eq_zero.mpr (markedTreeSeries_quad_eq R)
  have hmul : A * (1 - A) = X * (1 - A) + X * X + X * (2 * (A - X)) := by
    linear_combination hquad
  calc
    A = A * ((1 - A) * Ring.inverse (1 - A)) := by
      rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (A * (1 - A)) * Ring.inverse (1 - A) := by ring
    _ = (X * (1 - A) + X * X + X * (2 * (A - X))) * Ring.inverse (1 - A) := by rw [hmul]
    _ = X * ((1 - A) * Ring.inverse (1 - A)) + X * Ring.inverse (1 - A) * X +
          X * Ring.inverse (1 - A) * (2 * (A - X)) := by ring
    _ = X + X * Ring.inverse (1 - A) * X +
          X * Ring.inverse (1 - A) * (2 * (A - X)) := by
      rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Closed-form square-root formula for `markedTreeSeries R` (Section 4):
`2 * A(X) = 1 - X - posSqrt (1 - 6 * X + 5 * X ^ 2)`. -/
theorem two_mul_markedTreeSeries_eq_sub_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * markedTreeSeries R = 1 - X - posSqrt (1 - 6 * X + 5 * X ^ 2) := by
  rw [markedTreeSeries_eq_X_mul_unaryBinarySeries]
  have h := two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt R 1
  have hdisc : unaryBinaryDiscriminant R 1 = 1 - 6 * X + 5 * X ^ 2 := by
    rw [unaryBinaryDiscriminant_def]; push_cast; ring
  rw [hdisc] at h
  linear_combination h

end Papers.arxiv_2106_14782
