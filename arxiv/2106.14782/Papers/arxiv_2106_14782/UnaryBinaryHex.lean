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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Papers.arxiv_2106_14782.BinaryHortonStrahler

import Mathlib.Tactic.LinearCombination

/-!
# Weighted Unary-Binary Trees and Hex-Trees

Formalization of the first half of Section 3 ("Unary-binary trees and Hex-trees") of Helmut
Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
structures"* (`arXiv:2106.14782`), under standard Lean axioms:
1. Weighted unary-binary trees `UnaryBinaryTree α` (with unary edges coloured by `α` wrapping
   non-empty subtrees, matching $\mathscr{N} = \square + a \cdot \mathrm{unary}(\mathscr{N}
   \setminus \{\square\}) + \mathrm{bin}(\mathscr{N}, \mathscr{N})$), internal node count
   `UnaryBinaryTree.numNodes`, finite level sets `ubTreesOfNumNodesEq a n`, and the `a = 0`
   equivalence `unaryBinaryTreeZeroEquiv : UnaryBinaryTree (Fin 0) ≃ BinaryTree Unit`.
2. Counting sequence `unaryBinaryCount a n`, formal power series `unaryBinarySeries R a`,
   quadratic functional equation $N = 1 + a z (N - 1) + z N^2$, discriminant square-root closed
   form $2 z N(z) = 1 - a z - \sqrt{1 - 2(a+2)z + a(a+4)z^2}$, substitution parameter
   `unaryBinaryParam R a` solving $z = u / (1 + (a+2)u + u^2)$ with $N(z) = 1 + u$ and Lagrange
   characterization, plus OEIS A002212 values $1, 1, 3, 10, 36$ at $a = 1$.
3. Hex-trees `HexTree` (empty, single root, left/middle/right unary successor on non-empty
   Hex-trees, or two non-empty successors), explicit size-preserving bijection
   `hexTreeEquivUnaryBinary : HexTree ≃ UnaryBinaryTree (Fin 1)`, generating series
   `hexTreeSeries R`, functional equation $H(z) = 1 + z(H(z)-1)^2 + z + 3z(H(z)-1)$, closed form
   via $\sqrt{(1 - z)(1 - 5z)}$, and equality `hexTreeSeries R = unaryBinarySeries R 1`.

## Main declarations

* `Papers.arxiv_2106_14782.RawUnaryBinaryTree`,
  `Papers.arxiv_2106_14782.UnaryBinaryTree`,
  `Papers.arxiv_2106_14782.UnaryBinaryTree.numNodes`,
  `Papers.arxiv_2106_14782.unaryBinaryTreeZeroEquiv`,
  `Papers.arxiv_2106_14782.ubTreesOfNumNodesEq`.
* `Papers.arxiv_2106_14782.unaryBinaryCount`,
  `Papers.arxiv_2106_14782.unaryBinarySeries`,
  `Papers.arxiv_2106_14782.unaryBinarySeries_eq`,
  `Papers.arxiv_2106_14782.two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt`,
  `Papers.arxiv_2106_14782.unaryBinaryParam`,
  `Papers.arxiv_2106_14782.unaryBinaryParam_eq_lagrangeSeries`,
  `Papers.arxiv_2106_14782.X_eq_unaryBinaryParam_mul_inv`.
* `Papers.arxiv_2106_14782.NonemptyHexTree`,
  `Papers.arxiv_2106_14782.HexTree`,
  `Papers.arxiv_2106_14782.hexTreeEquivUnaryBinary`,
  `Papers.arxiv_2106_14782.hexTreeSeries`,
  `Papers.arxiv_2106_14782.hexTreeSeries_eq`,
  `Papers.arxiv_2106_14782.hexTreeSeries_eq_unaryBinarySeries_one`.

## Source correspondence

Anchored to Section 3 of `main.tex` (lines 272–496):
* Symbolic equation and quadratic solution for $\mathscr{M}$ and $\mathscr{N}$ (lines 273–336):
  `UnaryBinaryTree`, `unaryBinarySeries_eq`, `two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt`,
  `unaryBinaryParam`, `X_eq_unaryBinaryParam_mul_inv`, `one_add_unaryBinaryParam`.
* Symbolic equation, generating series $H(z)$, and bijection $\mathscr{H} \cong \mathscr{M}$ for
  Hex-trees (lines 398–495):
  `HexTree`, `hexTreeEquivUnaryBinary`, `hexTreeSeries_eq`,
  `two_mul_X_mul_hexTreeSeries_eq_sub_posSqrt`, `hexTreeSeries_eq_unaryBinarySeries_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14782

open BinaryTree Finset PowerSeries

/-! ### Weighted unary-binary trees -/

/-- Underlying syntax tree for unary-binary trees with unary edge colours in `α`, prior to
imposing the non-empty unary-successor condition $\mathscr{N} \setminus \{\square\}$. -/
inductive RawUnaryBinaryTree (α : Type*) : Type _
  | nil : RawUnaryBinaryTree α
  | unary (c : α) (child : RawUnaryBinaryTree α) : RawUnaryBinaryTree α
  | bin (left right : RawUnaryBinaryTree α) : RawUnaryBinaryTree α
  deriving DecidableEq

/-- Well-formedness predicate matching the symbolic specification
$\mathscr{N} = \square + a \cdot \mathrm{unary}(\mathscr{N} \setminus \{\square\}) +
\mathrm{bin}(\mathscr{N}, \mathscr{N})$: every unary node wraps a non-empty child. -/
def RawUnaryBinaryTree.IsWellFormed {α : Type*} : RawUnaryBinaryTree α → Prop
  | .nil => True
  | .unary _ child => child ≠ .nil ∧ child.IsWellFormed
  | .bin l r => l.IsWellFormed ∧ r.IsWellFormed

@[simp] theorem RawUnaryBinaryTree.isWellFormed_nil {α : Type*} :
    (RawUnaryBinaryTree.nil : RawUnaryBinaryTree α).IsWellFormed := by
  rw [RawUnaryBinaryTree.IsWellFormed]; trivial

@[simp, grind =] theorem RawUnaryBinaryTree.isWellFormed_unary {α : Type*} (c : α)
    (child : RawUnaryBinaryTree α) :
    (RawUnaryBinaryTree.unary c child).IsWellFormed ↔ child ≠ .nil ∧ child.IsWellFormed := by
  rw [RawUnaryBinaryTree.IsWellFormed]

@[simp, grind =] theorem RawUnaryBinaryTree.isWellFormed_bin {α : Type*}
    (l r : RawUnaryBinaryTree α) :
    (RawUnaryBinaryTree.bin l r).IsWellFormed ↔ l.IsWellFormed ∧ r.IsWellFormed := by
  rw [RawUnaryBinaryTree.IsWellFormed]

/-- Decidability of `RawUnaryBinaryTree.IsWellFormed`. -/
instance RawUnaryBinaryTree.instDecidableIsWellFormed {α : Type*} :
    (t : RawUnaryBinaryTree α) → Decidable t.IsWellFormed
  | .nil => decidable_of_iff True (by simp)
  | .unary c child =>
    let _ := instDecidableIsWellFormed child
    let _ : Decidable (child = .nil) :=
      match child with
      | .nil => isTrue rfl
      | .unary _ _ => isFalse (by simp)
      | .bin _ _ => isFalse (by simp)
    decidable_of_iff (child ≠ .nil ∧ child.IsWellFormed)
      (RawUnaryBinaryTree.isWellFormed_unary c child).symm
  | .bin l r =>
    let _ := instDecidableIsWellFormed l
    let _ := instDecidableIsWellFormed r
    decidable_of_iff (l.IsWellFormed ∧ r.IsWellFormed)
      (RawUnaryBinaryTree.isWellFormed_bin l r).symm

/-- Number of internal nodes in a `RawUnaryBinaryTree`. -/
def RawUnaryBinaryTree.numNodes {α : Type*} : RawUnaryBinaryTree α → ℕ
  | .nil => 0
  | .unary _ child => child.numNodes + 1
  | .bin l r => l.numNodes + r.numNodes + 1

@[simp] theorem RawUnaryBinaryTree.numNodes_nil {α : Type*} :
    (RawUnaryBinaryTree.nil : RawUnaryBinaryTree α).numNodes = 0 := by
  rw [RawUnaryBinaryTree.numNodes]

@[simp] theorem RawUnaryBinaryTree.numNodes_unary {α : Type*} (c : α)
    (child : RawUnaryBinaryTree α) :
    (RawUnaryBinaryTree.unary c child).numNodes = child.numNodes + 1 := by
  rw [RawUnaryBinaryTree.numNodes]

@[simp] theorem RawUnaryBinaryTree.numNodes_bin {α : Type*} (l r : RawUnaryBinaryTree α) :
    (RawUnaryBinaryTree.bin l r).numNodes = l.numNodes + r.numNodes + 1 := by
  rw [RawUnaryBinaryTree.numNodes]

@[simp] theorem RawUnaryBinaryTree.numNodes_eq_zero_iff {α : Type*} {t : RawUnaryBinaryTree α} :
    t.numNodes = 0 ↔ t = .nil := by
  cases t <;> simp

/-- Weighted unary-binary trees with unary edge colours in `α`, satisfying the symbolic equation
$\mathscr{N} = \square + \alpha \times (\mathscr{N} \setminus \{\square\}) +
\mathscr{N} \times \mathscr{N}$. -/
@[ext]
structure UnaryBinaryTree (α : Type*) : Type _ where
  /-- Underlying raw syntax tree. -/
  raw : RawUnaryBinaryTree α
  /-- Proof that every unary node wraps a non-empty subtree. -/
  isWellFormed : raw.IsWellFormed
  deriving DecidableEq

/-- The empty unary-binary tree $\square$. -/
@[expose] def UnaryBinaryTree.nil {α : Type*} : UnaryBinaryTree α :=
  ⟨.nil, RawUnaryBinaryTree.isWellFormed_nil⟩

/-- Unary constructor attaching a unary root of colour `c` above a non-empty tree `t`. -/
@[expose] def UnaryBinaryTree.unary {α : Type*} (c : α) (t : UnaryBinaryTree α)
    (ht : t ≠ UnaryBinaryTree.nil) : UnaryBinaryTree α :=
  ⟨.unary c t.raw, (RawUnaryBinaryTree.isWellFormed_unary c t.raw).mpr
    ⟨fun h ↦ ht (UnaryBinaryTree.ext h), t.isWellFormed⟩⟩

/-- Binary constructor attaching a binary root above subtrees `l` and `r`. -/
@[expose] def UnaryBinaryTree.bin {α : Type*} (l r : UnaryBinaryTree α) : UnaryBinaryTree α :=
  ⟨.bin l.raw r.raw,
    (RawUnaryBinaryTree.isWellFormed_bin l.raw r.raw).mpr ⟨l.isWellFormed, r.isWellFormed⟩⟩

/-- Number of internal nodes in a weighted unary-binary tree. -/
def UnaryBinaryTree.numNodes {α : Type*} (t : UnaryBinaryTree α) : ℕ := t.raw.numNodes

@[simp, grind =] theorem UnaryBinaryTree.numNodes_nil {α : Type*} :
    (UnaryBinaryTree.nil : UnaryBinaryTree α).numNodes = 0 := by
  simp [UnaryBinaryTree.numNodes, UnaryBinaryTree.nil]

@[simp, grind =] theorem UnaryBinaryTree.numNodes_unary {α : Type*} (c : α)
    (t : UnaryBinaryTree α) (ht : t ≠ .nil) :
    (UnaryBinaryTree.unary c t ht).numNodes = t.numNodes + 1 := by
  simp [UnaryBinaryTree.numNodes, UnaryBinaryTree.unary]

@[simp, grind =] theorem UnaryBinaryTree.numNodes_bin {α : Type*} (l r : UnaryBinaryTree α) :
    (UnaryBinaryTree.bin l r).numNodes = l.numNodes + r.numNodes + 1 := by
  simp [UnaryBinaryTree.numNodes, UnaryBinaryTree.bin]

@[simp, grind =] theorem UnaryBinaryTree.numNodes_eq_zero_iff {α : Type*}
    {t : UnaryBinaryTree α} : t.numNodes = 0 ↔ t = .nil := by
  rcases t with ⟨t, ht⟩
  simp [UnaryBinaryTree.numNodes, UnaryBinaryTree.nil, UnaryBinaryTree.ext_iff]

@[simp] theorem UnaryBinaryTree.unary_ne_nil {α : Type*} (c : α) (t : UnaryBinaryTree α)
    (ht : t ≠ .nil) : UnaryBinaryTree.unary c t ht ≠ .nil := by
  intro h; have hv := congrArg UnaryBinaryTree.raw h; nomatch hv

@[simp] theorem UnaryBinaryTree.bin_ne_nil {α : Type*} (l r : UnaryBinaryTree α) :
    UnaryBinaryTree.bin l r ≠ .nil := by
  intro h; have hv := congrArg UnaryBinaryTree.raw h; nomatch hv

@[simp] theorem UnaryBinaryTree.unary_ne_bin {α : Type*} (c : α) (t : UnaryBinaryTree α)
    (ht : t ≠ .nil) (l r : UnaryBinaryTree α) :
    UnaryBinaryTree.unary c t ht ≠ UnaryBinaryTree.bin l r := by
  intro h; have hv := congrArg UnaryBinaryTree.raw h; nomatch hv

/-- Injectivity of `UnaryBinaryTree.unary`. -/
theorem UnaryBinaryTree.unary_inj {α : Type*} {c₁ c₂ : α} {t₁ t₂ : UnaryBinaryTree α}
    {h₁ : t₁ ≠ .nil} {h₂ : t₂ ≠ .nil}
    (heq : UnaryBinaryTree.unary c₁ t₁ h₁ = UnaryBinaryTree.unary c₂ t₂ h₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  have hv := congrArg UnaryBinaryTree.raw heq
  injection hv with hc ht
  exact ⟨hc, UnaryBinaryTree.ext ht⟩

/-- Injectivity of `UnaryBinaryTree.bin`. -/
theorem UnaryBinaryTree.bin_inj {α : Type*} {l₁ r₁ l₂ r₂ : UnaryBinaryTree α}
    (heq : UnaryBinaryTree.bin l₁ r₁ = UnaryBinaryTree.bin l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hv := congrArg UnaryBinaryTree.raw heq
  injection hv with hl hr
  exact ⟨UnaryBinaryTree.ext hl, UnaryBinaryTree.ext hr⟩

private def rawUBRec {α : Type*} {motive : UnaryBinaryTree α → Sort*}
    (hnil : motive .nil)
    (hunary : ∀ (c : α) (child : UnaryBinaryTree α) (hne : child ≠ .nil),
      motive child → motive (.unary c child hne))
    (hbin : ∀ (l r : UnaryBinaryTree α), motive l → motive r → motive (.bin l r)) :
    (raw : RawUnaryBinaryTree α) → (hwf : raw.IsWellFormed) → motive ⟨raw, hwf⟩
  | .nil, _ => hnil
  | .unary c child, hwf =>
    have hpair := (RawUnaryBinaryTree.isWellFormed_unary c child).mp hwf
    have hne : (⟨child, hpair.2⟩ : UnaryBinaryTree α) ≠ .nil :=
      fun h ↦ hpair.1 (congrArg UnaryBinaryTree.raw h)
    hunary c ⟨child, hpair.2⟩ hne (rawUBRec hnil hunary hbin child hpair.2)
  | .bin l r, hwf =>
    have hpair := (RawUnaryBinaryTree.isWellFormed_bin l r).mp hwf
    hbin ⟨l, hpair.1⟩ ⟨r, hpair.2⟩
      (rawUBRec hnil hunary hbin l hpair.1)
      (rawUBRec hnil hunary hbin r hpair.2)

/-- Structural induction and recursion principle on `UnaryBinaryTree α`. -/
@[elab_as_elim]
def UnaryBinaryTree.recOn' {α : Type*} {motive : UnaryBinaryTree α → Sort*}
    (t : UnaryBinaryTree α)
    (nil : motive .nil)
    (unary : ∀ (c : α) (child : UnaryBinaryTree α) (hne : child ≠ .nil),
      motive child → motive (.unary c child hne))
    (bin : ∀ (l r : UnaryBinaryTree α), motive l → motive r → motive (.bin l r)) :
    motive t :=
  rawUBRec nil unary bin t.raw t.isWellFormed

@[simp] theorem UnaryBinaryTree.recOn'_nil {α : Type*} {motive : UnaryBinaryTree α → Sort*}
    (hnil : motive .nil)
    (hunary : ∀ (c : α) (child : UnaryBinaryTree α) (hne : child ≠ .nil),
      motive child → motive (.unary c child hne))
    (hbin : ∀ (l r : UnaryBinaryTree α), motive l → motive r → motive (.bin l r)) :
    UnaryBinaryTree.recOn' .nil hnil hunary hbin = hnil := by
  unfold UnaryBinaryTree.recOn' rawUBRec; rfl

@[simp] theorem UnaryBinaryTree.recOn'_unary {α : Type*} {motive : UnaryBinaryTree α → Sort*}
    (c : α) (t : UnaryBinaryTree α) (ht : t ≠ .nil) (hnil : motive .nil)
    (hunary : ∀ (c : α) (child : UnaryBinaryTree α) (hne : child ≠ .nil),
      motive child → motive (.unary c child hne))
    (hbin : ∀ (l r : UnaryBinaryTree α), motive l → motive r → motive (.bin l r)) :
    UnaryBinaryTree.recOn' (.unary c t ht) hnil hunary hbin =
      hunary c t ht (UnaryBinaryTree.recOn' t hnil hunary hbin) := by
  unfold UnaryBinaryTree.recOn'; dsimp [UnaryBinaryTree.unary, rawUBRec]

@[simp] theorem UnaryBinaryTree.recOn'_bin {α : Type*} {motive : UnaryBinaryTree α → Sort*}
    (l r : UnaryBinaryTree α) (hnil : motive .nil)
    (hunary : ∀ (c : α) (child : UnaryBinaryTree α) (hne : child ≠ .nil),
      motive child → motive (.unary c child hne))
    (hbin : ∀ (l r : UnaryBinaryTree α), motive l → motive r → motive (.bin l r)) :
    UnaryBinaryTree.recOn' (.bin l r) hnil hunary hbin =
      hbin l r (UnaryBinaryTree.recOn' l hnil hunary hbin)
        (UnaryBinaryTree.recOn' r hnil hunary hbin) := by
  unfold UnaryBinaryTree.recOn'; dsimp [UnaryBinaryTree.bin, rawUBRec]

/-! ### Binary specialization `a = 0` -/

private def ubZeroToBinary : UnaryBinaryTree (Fin 0) → BinaryTree Unit :=
  fun t ↦ UnaryBinaryTree.recOn' t .nil (fun c _ _ _ ↦ c.elim0) (fun _ _ l r ↦ l △ r)

private def binaryToUbZero : BinaryTree Unit → UnaryBinaryTree (Fin 0)
  | .nil => .nil
  | .node _ l r => .bin (binaryToUbZero l) (binaryToUbZero r)

/-- At `a = 0` (`Fin 0` unary colours), `UnaryBinaryTree (Fin 0)` is canonically isomorphic to
planar binary trees `BinaryTree Unit`. -/
def unaryBinaryTreeZeroEquiv : UnaryBinaryTree (Fin 0) ≃ BinaryTree Unit where
  toFun := ubZeroToBinary
  invFun := binaryToUbZero
  left_inv t := by
    induction t using UnaryBinaryTree.recOn' with
    | nil => rfl
    | unary c => exact c.elim0
    | bin l r ihl ihr => exact congrArg₂ UnaryBinaryTree.bin ihl ihr
  right_inv t := by
    induction t using BinaryTree.unitRecOn with
    | base => rfl
    | ind l r ihl ihr => exact congrArg₂ (fun a b ↦ a △ b) ihl ihr

@[simp] theorem numNodes_unaryBinaryTreeZeroEquiv (t : UnaryBinaryTree (Fin 0)) :
    (unaryBinaryTreeZeroEquiv t).numNodes = t.numNodes := by
  induction t using UnaryBinaryTree.recOn' with
  | nil => rfl
  | unary c => exact c.elim0
  | bin l r ihl ihr =>
    change (unaryBinaryTreeZeroEquiv l △ unaryBinaryTreeZeroEquiv r).numNodes = _
    simp [BinaryTree.numNodes, ihl, ihr]

/-! ### Finite enumeration and generating series of weighted unary-binary trees -/

private def rawUnaryEmb (a : ℕ) :
    Fin a × RawUnaryBinaryTree (Fin a) ↪ RawUnaryBinaryTree (Fin a) where
  toFun x := .unary x.1 x.2
  inj' := fun ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h ↦ by injection h with hc ht; exact Prod.ext hc ht

private def rawBinEmb (a : ℕ) :
    RawUnaryBinaryTree (Fin a) × RawUnaryBinaryTree (Fin a) ↪ RawUnaryBinaryTree (Fin a) where
  toFun x := .bin x.1 x.2
  inj' := fun ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h ↦ by injection h with hl hr; exact Prod.ext hl hr

private def rawTreesOfNumNodesEq (a : ℕ) : ℕ → Finset (RawUnaryBinaryTree (Fin a))
  | 0 => {.nil}
  | n + 1 =>
    ((Finset.univ : Finset (Fin a)) ×ˢ rawTreesOfNumNodesEq a n).map (rawUnaryEmb a) ∪
      ((Finset.antidiagonal n).attach.biUnion fun ⟨ij, hij⟩ ↦
        have : ij.1 < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
        have : ij.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
        rawTreesOfNumNodesEq a ij.1 ×ˢ rawTreesOfNumNodesEq a ij.2).map (rawBinEmb a)
  termination_by n => n

private lemma mem_rawTreesOfNumNodesEq {a n : ℕ} {t : RawUnaryBinaryTree (Fin a)} :
    t ∈ rawTreesOfNumNodesEq a n ↔ t.numNodes = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      cases t <;> simp [rawTreesOfNumNodesEq]
    | succ n =>
      rw [rawTreesOfNumNodesEq, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      cases t with
      | nil => simp [rawUnaryEmb, rawBinEmb]
      | unary c child =>
        simp only [rawUnaryEmb, rawBinEmb, Finset.mem_product, Finset.mem_univ, true_and,
          RawUnaryBinaryTree.numNodes_unary, Nat.add_right_cancel_iff, reduceCtorEq, and_false,
          exists_false, or_false]
        constructor
        · rintro ⟨⟨c', child'⟩, hmem, heq⟩
          injection heq with _ hch; subst hch
          exact (ih n (Nat.lt_succ_self n)).mp hmem
        · intro hnum
          exact ⟨(c, child), (ih n (Nat.lt_succ_self n)).mpr hnum, rfl⟩
      | bin l r =>
        simp only [rawUnaryEmb, rawBinEmb, Finset.mem_biUnion, Finset.mem_attach,
          Finset.mem_product, RawUnaryBinaryTree.numNodes_bin, Nat.add_right_cancel_iff,
          reduceCtorEq, and_false, exists_false, false_or, true_and, Subtype.exists,
          Finset.mem_antidiagonal]
        constructor
        · rintro ⟨⟨l', r'⟩, ⟨⟨i, j⟩, hij, hl', hr'⟩, heq⟩
          injection heq with hl hr; subst hl; subst hr
          have hi : i < n + 1 := by omega
          have hj : j < n + 1 := by omega
          rw [(ih i hi).mp hl', (ih j hj).mp hr']
          exact hij
        · intro hnum
          have hl : l.numNodes < n + 1 := by omega
          have hr : r.numNodes < n + 1 := by omega
          exact ⟨(l, r), ⟨(l.numNodes, r.numNodes), hnum,
            (ih l.numNodes hl).mpr rfl, (ih r.numNodes hr).mpr rfl⟩, rfl⟩

/-- Finset of `a`-weighted unary-binary trees with `n` internal nodes. -/
def ubTreesOfNumNodesEq (a n : ℕ) : Finset (UnaryBinaryTree (Fin a)) :=
  ((rawTreesOfNumNodesEq a n).filter RawUnaryBinaryTree.IsWellFormed).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg UnaryBinaryTree.raw h)⟩

@[simp, grind =] theorem mem_ubTreesOfNumNodesEq {a n : ℕ} {t : UnaryBinaryTree (Fin a)} :
    t ∈ ubTreesOfNumNodesEq a n ↔ t.numNodes = n := by
  simp only [ubTreesOfNumNodesEq, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨raw, hmem⟩, heq⟩
    have hraw : raw = t.raw := congrArg UnaryBinaryTree.raw heq
    rw [UnaryBinaryTree.numNodes, ← hraw]
    exact mem_rawTreesOfNumNodesEq.mp (Finset.mem_filter.mp hmem).1
  · intro hn
    have hmem : t.raw ∈ (rawTreesOfNumNodesEq a n).filter RawUnaryBinaryTree.IsWellFormed :=
      Finset.mem_filter.mpr ⟨mem_rawTreesOfNumNodesEq.mpr hn, t.isWellFormed⟩
    exact ⟨⟨t.raw, hmem⟩, UnaryBinaryTree.ext rfl⟩

@[simp] theorem ubTreesOfNumNodesEq_zero (a : ℕ) :
    ubTreesOfNumNodesEq a 0 = {.nil} := by
  ext t; simp

/-- Number of `a`-weighted unary-binary trees with `n` internal nodes. -/
def unaryBinaryCount (a n : ℕ) : ℕ := #(ubTreesOfNumNodesEq a n)

/-- Definitional expansion of `unaryBinaryCount`. -/
theorem unaryBinaryCount_def (a n : ℕ) :
    unaryBinaryCount a n = #(ubTreesOfNumNodesEq a n) := by rfl

@[simp] theorem unaryBinaryCount_zero (a : ℕ) : unaryBinaryCount a 0 = 1 := by
  simp [unaryBinaryCount_def]

private def ubBinEmb (a : ℕ) :
    UnaryBinaryTree (Fin a) × UnaryBinaryTree (Fin a) ↪ UnaryBinaryTree (Fin a) where
  toFun x := .bin x.1 x.2
  inj' := fun _ _ h ↦
    Prod.ext (UnaryBinaryTree.bin_inj h).1 (UnaryBinaryTree.bin_inj h).2

private lemma ubBinEmb_apply {a : ℕ} (x : UnaryBinaryTree (Fin a) × UnaryBinaryTree (Fin a)) :
    ubBinEmb a x = .bin x.1 x.2 := rfl

private lemma sub_ne_nil_of_mem {a n : ℕ} (hn : n ≠ 0) (x : ubTreesOfNumNodesEq a n) :
    x.1 ≠ UnaryBinaryTree.nil := by
  intro hnil
  have hm := mem_ubTreesOfNumNodesEq.mp x.2
  rw [hnil, UnaryBinaryTree.numNodes_nil] at hm
  exact hn hm.symm

private def ubUnaryEmb {a n : ℕ} (hn : n ≠ 0) :
    Fin a × (ubTreesOfNumNodesEq a n) ↪ UnaryBinaryTree (Fin a) where
  toFun x := .unary x.1 x.2.1 (sub_ne_nil_of_mem hn x.2)
  inj' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    obtain ⟨hc, ht⟩ := UnaryBinaryTree.unary_inj h
    exact Prod.ext hc (Subtype.ext ht)

private lemma ubUnaryEmb_apply {a n : ℕ} (hn : n ≠ 0) (x : Fin a × (ubTreesOfNumNodesEq a n)) :
    ubUnaryEmb hn x = .unary x.1 x.2.1 (sub_ne_nil_of_mem hn x.2) := rfl

/-- Structural decomposition of `ubTreesOfNumNodesEq a (n + 1)` into unary-rooted trees (for
`n ≥ 1`) and binary-rooted trees. -/
theorem unaryBinaryCount_succ (a n : ℕ) :
    unaryBinaryCount a (n + 1) =
      (if n = 0 then 0 else a * unaryBinaryCount a n) +
        ∑ ij ∈ Finset.antidiagonal n, unaryBinaryCount a ij.1 * unaryBinaryCount a ij.2 := by
  classical
  let binSet : Finset (UnaryBinaryTree (Fin a)) :=
    ((Finset.antidiagonal n).biUnion fun ij ↦
      ubTreesOfNumNodesEq a ij.1 ×ˢ ubTreesOfNumNodesEq a ij.2).map (ubBinEmb a)
  have hbin_card : #binSet =
      ∑ ij ∈ Finset.antidiagonal n, unaryBinaryCount a ij.1 * unaryBinaryCount a ij.2 := by
    rw [Finset.card_map, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Finset.card_product, unaryBinaryCount_def, unaryBinaryCount_def]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      rw [Function.onFun_apply, Finset.disjoint_left]
      rintro ⟨l, r⟩ h₁ h₂
      simp only [Finset.mem_product, mem_ubTreesOfNumNodesEq] at h₁ h₂
      exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, zero_add]
    rw [unaryBinaryCount_def, ← hbin_card]; congr 1
    ext t
    simp only [mem_ubTreesOfNumNodesEq, binSet, Finset.mem_map, Finset.mem_biUnion,
      Finset.mem_antidiagonal, Finset.mem_product, ubBinEmb_apply]
    constructor
    · intro ht
      induction t using UnaryBinaryTree.recOn' with
      | nil => simp at ht
      | unary c child hne _ =>
        simp only [UnaryBinaryTree.numNodes_unary, Nat.add_eq_right,
          UnaryBinaryTree.numNodes_eq_zero_iff] at ht
        exact absurd ht hne
      | bin l r _ _ =>
        simp only [UnaryBinaryTree.numNodes_bin, Nat.add_eq_right] at ht
        obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp ht
        exact ⟨(l, r), ⟨(0, 0), rfl, hl, hr⟩, rfl⟩
    · rintro ⟨⟨l, r⟩, ⟨⟨i, j⟩, hij, hl, hr⟩, rfl⟩
      simp [hl, hr, hij]
  · simp only [hn0, ↓reduceIte]
    let unarySet : Finset (UnaryBinaryTree (Fin a)) :=
      ((Finset.univ : Finset (Fin a)) ×ˢ (ubTreesOfNumNodesEq a n).attach).map (ubUnaryEmb hn0)
    have hunary_card : #unarySet = a * unaryBinaryCount a n := by
      rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Finset.card_attach, unaryBinaryCount_def]
    have hdisj : Disjoint unarySet binSet := by
      rw [Finset.disjoint_left]
      rintro t ht₁ ht₂
      simp only [unarySet, binSet, Finset.mem_map] at ht₁ ht₂
      rcases ht₁ with ⟨x, _, hx⟩; rcases ht₂ with ⟨y, _, hy⟩
      rw [ubUnaryEmb_apply] at hx; rw [ubBinEmb_apply] at hy
      exact UnaryBinaryTree.unary_ne_bin _ _ _ _ _ (hx.trans hy.symm)
    have hunion : ubTreesOfNumNodesEq a (n + 1) = unarySet ∪ binSet := by
      ext t
      simp only [mem_ubTreesOfNumNodesEq, Finset.mem_union, unarySet, binSet,
        Finset.mem_map, Finset.mem_product, Finset.mem_univ, Finset.mem_attach, true_and,
        Finset.mem_biUnion, Finset.mem_antidiagonal, ubUnaryEmb_apply, ubBinEmb_apply]
      constructor
      · intro ht
        induction t using UnaryBinaryTree.recOn' with
        | nil => simp at ht
        | unary c child hne _ =>
          simp only [UnaryBinaryTree.numNodes_unary, Nat.add_right_cancel_iff] at ht
          have hmem : child ∈ ubTreesOfNumNodesEq a n := mem_ubTreesOfNumNodesEq.mpr ht
          exact Or.inl ⟨(c, ⟨child, hmem⟩), rfl⟩
        | bin l r _ _ =>
          simp only [UnaryBinaryTree.numNodes_bin, Nat.add_right_cancel_iff] at ht
          exact Or.inr ⟨(l, r), ⟨(l.numNodes, r.numNodes), ht, rfl, rfl⟩, rfl⟩
      · rintro (⟨⟨c, ⟨child, hmem⟩⟩, rfl⟩ | ⟨⟨l, r⟩, ⟨⟨i, j⟩, hij, hl, hr⟩, rfl⟩)
        · simp [mem_ubTreesOfNumNodesEq.mp hmem]
        · simp [hl, hr, hij]
    rw [unaryBinaryCount_def, hunion, Finset.card_union_of_disjoint hdisj, hunary_card, hbin_card]

/-- At `a = 0`, `unaryBinaryCount 0 n` equals the Catalan number `catalan n`. -/
theorem unaryBinaryCount_zero_left (n : ℕ) : unaryBinaryCount 0 n = catalan n := by
  rw [unaryBinaryCount_def, ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  refine Finset.card_bij (fun t _ ↦ unaryBinaryTreeZeroEquiv t)
    (fun t ht ↦ BinaryTree.mem_treesOfNumNodesEq.mpr
      ((numNodes_unaryBinaryTreeZeroEquiv t).trans (mem_ubTreesOfNumNodesEq.mp ht)))
    (fun _ _ _ _ h ↦ unaryBinaryTreeZeroEquiv.injective h)
    fun b hb ↦ ⟨unaryBinaryTreeZeroEquiv.symm b, mem_ubTreesOfNumNodesEq.mpr ?_,
      unaryBinaryTreeZeroEquiv.apply_symm_apply b⟩
  have h1 := numNodes_unaryBinaryTreeZeroEquiv (unaryBinaryTreeZeroEquiv.symm b)
  rw [unaryBinaryTreeZeroEquiv.apply_symm_apply] at h1
  exact h1.symm.trans (BinaryTree.mem_treesOfNumNodesEq.mp hb)

/-- Every `unaryBinaryCount a n` is strictly positive. -/
theorem unaryBinaryCount_pos (a n : ℕ) : 0 < unaryBinaryCount a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [unaryBinaryCount_succ]
    have h0 : (0, n) ∈ Finset.antidiagonal n := by simp
    have hpos : 0 < unaryBinaryCount a 0 * unaryBinaryCount a n := by simp [ih]
    have hle := Finset.single_le_sum
      (f := fun ij : ℕ × ℕ ↦ unaryBinaryCount a ij.1 * unaryBinaryCount a ij.2)
      (fun _ _ ↦ Nat.zero_le _) h0
    exact Nat.add_pos_right _ (lt_of_lt_of_le hpos hle)

/-- Small OEIS A002212 values for `a = 1` (`1, 1, 3, 10, 36`). -/
theorem unaryBinaryCount_one_values :
    unaryBinaryCount 1 0 = 1 ∧ unaryBinaryCount 1 1 = 1 ∧ unaryBinaryCount 1 2 = 3 ∧
      unaryBinaryCount 1 3 = 10 ∧ unaryBinaryCount 1 4 = 36 := by
  have h0 : unaryBinaryCount 1 0 = 1 := unaryBinaryCount_zero 1
  have h1 : unaryBinaryCount 1 1 = 1 := by
    rw [unaryBinaryCount_succ]; simp [h0]
  have h2 : unaryBinaryCount 1 2 = 3 := by
    rw [unaryBinaryCount_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, h0, h1]
  have h3 : unaryBinaryCount 1 3 = 10 := by
    rw [unaryBinaryCount_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, h0, h1, h2]
  have h4 : unaryBinaryCount 1 4 = 36 := by
    rw [unaryBinaryCount_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Generating series $N_a(z) = \sum_{n \ge 0} \mathrm{unaryBinaryCount}(a, n)\, z^n$ in
`R⟦X⟧` of `a`-weighted unary-binary trees. -/
noncomputable def unaryBinarySeries (R : Type*) [CommSemiring R] (a : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (unaryBinaryCount a n : R)

/-- Definitional expansion of `unaryBinarySeries`. -/
theorem unaryBinarySeries_def (R : Type*) [CommSemiring R] (a : ℕ) :
    unaryBinarySeries R a = PowerSeries.mk fun n ↦ (unaryBinaryCount a n : R) := by rfl

@[simp, grind =] theorem coeff_unaryBinarySeries {R : Type*} [CommSemiring R] (a n : ℕ) :
    coeff n (unaryBinarySeries R a) = (unaryBinaryCount a n : R) := by
  rw [unaryBinarySeries_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_unaryBinarySeries (R : Type*) [CommSemiring R] (a : ℕ) :
    constantCoeff (unaryBinarySeries R a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_unaryBinarySeries, unaryBinaryCount_zero, Nat.cast_one]

/-- Base-change functoriality of `unaryBinarySeries`. -/
theorem map_unaryBinarySeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a : ℕ) : (unaryBinarySeries R a).map φ = unaryBinarySeries S a := by
  ext n; simp

/-- At `a = 0`, `unaryBinarySeries R 0` equals `catalanSeries` over `R`. -/
theorem unaryBinarySeries_zero (R : Type*) [CommSemiring R] :
    unaryBinarySeries R 0 = catalanSeries.map (Nat.castRingHom R) := by
  ext n; simp [unaryBinaryCount_zero_left]

/-- Quadratic functional equation for `unaryBinarySeries R a`:
`N = 1 + a * X * (N - 1) + X * N ^ 2`. -/
theorem unaryBinarySeries_eq (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinarySeries R a =
      1 + (a : R⟦X⟧) * X * (unaryBinarySeries R a - 1) + X * unaryBinarySeries R a ^ 2 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hlin : (a : R⟦X⟧) * X * (unaryBinarySeries R a - 1) =
        X * (C (a : R) * (unaryBinarySeries R a - 1)) := by
      rw [show (a : R⟦X⟧) = C (a : R) from rfl]; ring
    have h1 : coeff (n + 1) (1 : R⟦X⟧) = 0 := by simp [coeff_one]
    rw [map_add, map_add, h1, zero_add, hlin, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul,
      map_sub, coeff_one, sq, coeff_mul, coeff_unaryBinarySeries, unaryBinaryCount_succ]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]

/-- Discriminant series $1 - 2(a+2)X + a(a+4)X^2$ of `unaryBinarySeries R a`. -/
noncomputable def unaryBinaryDiscriminant (R : Type*) [CommRing R] (a : ℕ) : R⟦X⟧ :=
  1 - 2 * ((a + 2 : ℕ) : R⟦X⟧) * X + ((a * (a + 4) : ℕ) : R⟦X⟧) * X ^ 2

/-- Definitional expansion of `unaryBinaryDiscriminant`. -/
theorem unaryBinaryDiscriminant_def (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryDiscriminant R a =
      1 - 2 * ((a + 2 : ℕ) : R⟦X⟧) * X + ((a * (a + 4) : ℕ) : R⟦X⟧) * X ^ 2 := by rfl

/-- Factorization `unaryBinaryDiscriminant R a = (1 - (a + 4) * X) * (1 - a * X)`. -/
theorem unaryBinaryDiscriminant_eq_mul (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryDiscriminant R a =
      (1 - ((a + 4 : ℕ) : R⟦X⟧) * X) * (1 - (a : R⟦X⟧) * X) := by
  rw [unaryBinaryDiscriminant_def]; push_cast; ring

@[simp] theorem constantCoeff_unaryBinaryDiscriminant (R : Type*) [CommRing R] (a : ℕ) :
    constantCoeff (unaryBinaryDiscriminant R a) = 1 := by
  rw [unaryBinaryDiscriminant_eq_mul]; simp

/-- Algebraic squaring identity `(1 - a * X - 2 * X * N) ^ 2 = unaryBinaryDiscriminant R a`. -/
theorem sq_one_sub_mul_X_sub_two_mul_X_mul_unaryBinarySeries (R : Type*) [CommRing R] (a : ℕ) :
    (1 - (a : R⟦X⟧) * X - 2 * X * unaryBinarySeries R a) ^ 2 = unaryBinaryDiscriminant R a := by
  have heq : unaryBinarySeries R a -
      (1 + (a : R⟦X⟧) * X * (unaryBinarySeries R a - 1) + X * unaryBinarySeries R a ^ 2) = 0 :=
    sub_eq_zero.mpr (unaryBinarySeries_eq R a)
  rw [unaryBinaryDiscriminant_def]; push_cast
  linear_combination -4 * X * heq

/-- Square-root identity `1 - a * X - 2 * X * N = posSqrt (unaryBinaryDiscriminant R a)` over any
commutative ring with invertible `2`. -/
theorem one_sub_mul_X_sub_two_mul_X_mul_unaryBinarySeries_eq_posSqrt
    (R : Type*) [CommRing R] [Invertible (2 : R)] (a : ℕ) :
    1 - (a : R⟦X⟧) * X - 2 * X * unaryBinarySeries R a =
      posSqrt (unaryBinaryDiscriminant R a) := by
  refine eq_posSqrt_of_sq_eq ?_ (sq_one_sub_mul_X_sub_two_mul_X_mul_unaryBinarySeries R a)
  simp

/-- Closed-form quadratic solution for `unaryBinarySeries R a`:
`2 * X * N(X) = 1 - a * X - posSqrt (1 - 2 * (a + 2) * X + a * (a + 4) * X ^ 2)`. -/
theorem two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt
    (R : Type*) [CommRing R] [Invertible (2 : R)] (a : ℕ) :
    2 * X * unaryBinarySeries R a =
      1 - (a : R⟦X⟧) * X - posSqrt (unaryBinaryDiscriminant R a) := by
  linear_combination -(one_sub_mul_X_sub_two_mul_X_mul_unaryBinarySeries_eq_posSqrt R a)

/-! ### Canonical substitution `z = u / (1 + (a + 2) u + u ^ 2)` -/

/-- Canonical substitution series `u = N_a(z) - 1` solving `z = u / (1 + (a + 2) u + u ^ 2)` and
`N_a(z) = 1 + u`. -/
noncomputable def unaryBinaryParam (R : Type*) [CommRing R] (a : ℕ) : R⟦X⟧ :=
  unaryBinarySeries R a - 1

/-- Definitional expansion of `unaryBinaryParam`. -/
theorem unaryBinaryParam_def (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryParam R a = unaryBinarySeries R a - 1 := by rfl

@[simp, grind =] theorem constantCoeff_unaryBinaryParam (R : Type*) [CommRing R] (a : ℕ) :
    constantCoeff (unaryBinaryParam R a) = 0 := by
  simp [unaryBinaryParam_def]

/-- `1 + unaryBinaryParam R a` recovers `unaryBinarySeries R a` (`N(z) = 1 + u`). -/
@[simp] theorem one_add_unaryBinaryParam (R : Type*) [CommRing R] (a : ℕ) :
    1 + unaryBinaryParam R a = unaryBinarySeries R a := by
  rw [unaryBinaryParam_def]; ring

/-- At `a = 0`, `unaryBinaryParam R 0` coincides with `binaryRegParam R`. -/
theorem unaryBinaryParam_zero (R : Type*) [CommRing R] :
    unaryBinaryParam R 0 = binaryRegParam R := by
  rw [unaryBinaryParam_def, unaryBinarySeries_zero, binaryRegParam_eq_catalanSeries_sub_one]

/-- Fixed-point equation `u = X * (1 + (a + 2) * u + u ^ 2)` for `u = unaryBinaryParam R a`. -/
theorem unaryBinaryParam_eq_X_mul_quad (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryParam R a =
      X * (1 + ((a + 2 : ℕ) : R⟦X⟧) * unaryBinaryParam R a + unaryBinaryParam R a ^ 2) := by
  have heq := unaryBinarySeries_eq R a
  rw [← one_add_unaryBinaryParam R a] at heq
  push_cast
  linear_combination heq

/-- `1 + (a + 2) * u + u ^ 2` is a unit in `R⟦X⟧` for `u = unaryBinaryParam R a`. -/
theorem isUnit_quad_unaryBinaryParam (R : Type*) [CommRing R] (a : ℕ) :
    IsUnit (1 + ((a + 2 : ℕ) : R⟦X⟧) * unaryBinaryParam R a + unaryBinaryParam R a ^ 2) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Canonical substitution identity `X = u * Ring.inverse (1 + (a + 2) * u + u ^ 2)` for
`u = unaryBinaryParam R a`. -/
theorem X_eq_unaryBinaryParam_mul_inv (R : Type*) [CommRing R] (a : ℕ) :
    (X : R⟦X⟧) = unaryBinaryParam R a *
      Ring.inverse (1 + ((a + 2 : ℕ) : R⟦X⟧) * unaryBinaryParam R a +
        unaryBinaryParam R a ^ 2) := by
  have hunit := isUnit_quad_unaryBinaryParam R a
  set Q := 1 + ((a + 2 : ℕ) : R⟦X⟧) * unaryBinaryParam R a + unaryBinaryParam R a ^ 2
  calc
    (X : R⟦X⟧) = X * (Q * Ring.inverse Q) := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (X * Q) * Ring.inverse Q := by ring
    _ = unaryBinaryParam R a * Ring.inverse Q := by rw [← unaryBinaryParam_eq_X_mul_quad R a]

/-- Lagrange kernel `φ_a(X) = 1 + (a + 2) * X + X ^ 2` associated with `unaryBinaryParam R a`. -/
noncomputable def unaryBinaryLagrangeKernel (R : Type*) [CommRing R] (a : ℕ) : R⟦X⟧ :=
  1 + ((a + 2 : ℕ) : R⟦X⟧) * X + X ^ 2

/-- Definitional expansion of `unaryBinaryLagrangeKernel`. -/
theorem unaryBinaryLagrangeKernel_def (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryLagrangeKernel R a = 1 + ((a + 2 : ℕ) : R⟦X⟧) * X + X ^ 2 := by rfl

@[simp] theorem constantCoeff_unaryBinaryLagrangeKernel (R : Type*) [CommRing R] (a : ℕ) :
    constantCoeff (unaryBinaryLagrangeKernel R a) = 1 := by
  simp [unaryBinaryLagrangeKernel_def]

private lemma subst_unaryBinaryLagrangeKernel {R : Type*} [CommRing R] (a : ℕ) {u : R⟦X⟧}
    (hs : HasSubst u) :
    (unaryBinaryLagrangeKernel R a).subst u = 1 + ((a + 2 : ℕ) : R⟦X⟧) * u + u ^ 2 := by
  rw [unaryBinaryLagrangeKernel_def, ← coe_substAlgHom hs, map_add, map_add, map_one, map_mul,
    map_natCast, map_pow, coe_substAlgHom, subst_X hs]

/-- `unaryBinaryParam R a` is the canonical `lagrangeSeries` of `1 + (a + 2) * X + X ^ 2`. -/
theorem unaryBinaryParam_eq_lagrangeSeries (R : Type*) [CommRing R] (a : ℕ) :
    unaryBinaryParam R a =
      lagrangeSeries (unaryBinaryLagrangeKernel R a)
        (by rw [constantCoeff_unaryBinaryLagrangeKernel]; exact isUnit_one) := by
  refine (eq_lagrangeSeries_iff _ _).mpr ⟨constantCoeff_unaryBinaryParam R a, ?_⟩
  rw [subst_unaryBinaryLagrangeKernel a
    (.of_constantCoeff_zero' (constantCoeff_unaryBinaryParam R a))]
  exact unaryBinaryParam_eq_X_mul_quad R a

/-- Uniqueness of the weighted unary-binary substitution parameter: any `u : R⟦X⟧` with
`constantCoeff u = 0` solving `u = X * (1 + (a + 2) * u + u ^ 2)` equals `unaryBinaryParam R a`. -/
theorem eq_unaryBinaryParam_of_eq_X_mul_quad {R : Type*} [CommRing R] {a : ℕ} {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0)
    (hu : u = X * (1 + ((a + 2 : ℕ) : R⟦X⟧) * u + u ^ 2)) :
    u = unaryBinaryParam R a := by
  rw [unaryBinaryParam_eq_lagrangeSeries]
  refine (eq_lagrangeSeries_iff _ _).mpr ⟨hu0, ?_⟩
  rw [subst_unaryBinaryLagrangeKernel a (.of_constantCoeff_zero' hu0)]
  exact hu

/-! ### Hex-trees and their bijection with uncoloured unary-binary trees (`a = 1`) -/

/-- Non-empty Hex-trees (Kim–Stanley): a root is either a leaf-root (`corolla`), has a single
left/middle/right non-empty Hex-tree successor, or has two non-empty Hex-tree successors. -/
inductive NonemptyHexTree : Type
  | corolla : NonemptyHexTree
  | leftUnary (child : NonemptyHexTree) : NonemptyHexTree
  | middleUnary (child : NonemptyHexTree) : NonemptyHexTree
  | rightUnary (child : NonemptyHexTree) : NonemptyHexTree
  | binary (left right : NonemptyHexTree) : NonemptyHexTree
  deriving DecidableEq

/-- The family $\mathscr{H}$ of Hex-trees, consisting of the empty tree `none` ($\square$) and
non-empty Hex-trees `some t`. -/
abbrev HexTree : Type := Option NonemptyHexTree

/-- Number of nodes in a non-empty Hex-tree. -/
def NonemptyHexTree.numNodes : NonemptyHexTree → ℕ
  | .corolla => 1
  | .leftUnary child => child.numNodes + 1
  | .middleUnary child => child.numNodes + 1
  | .rightUnary child => child.numNodes + 1
  | .binary l r => l.numNodes + r.numNodes + 1

@[simp] theorem NonemptyHexTree.numNodes_pos (t : NonemptyHexTree) : 0 < t.numNodes := by
  cases t <;> simp [NonemptyHexTree.numNodes]

/-- Number of nodes in a `HexTree`. -/
def HexTree.numNodes : HexTree → ℕ
  | none => 0
  | some t => t.numNodes

@[simp] theorem HexTree.numNodes_none : HexTree.numNodes none = 0 := by rfl
@[simp] theorem HexTree.numNodes_some (t : NonemptyHexTree) :
    HexTree.numNodes (some t) = t.numNodes := by rfl

private def nonemptyHexToRawUB : NonemptyHexTree → RawUnaryBinaryTree (Fin 1)
  | .corolla => .bin .nil .nil
  | .leftUnary t => .bin (nonemptyHexToRawUB t) .nil
  | .middleUnary t => .unary 0 (nonemptyHexToRawUB t)
  | .rightUnary t => .bin .nil (nonemptyHexToRawUB t)
  | .binary l r => .bin (nonemptyHexToRawUB l) (nonemptyHexToRawUB r)

private lemma nonemptyHexToRawUB_ne_nil (t : NonemptyHexTree) :
    nonemptyHexToRawUB t ≠ .nil := by
  cases t <;> simp [nonemptyHexToRawUB]

private lemma nonemptyHexToRawUB_wf (t : NonemptyHexTree) :
    (nonemptyHexToRawUB t).IsWellFormed := by
  induction t with
  | corolla => simp [nonemptyHexToRawUB]
  | leftUnary child ih => simp [nonemptyHexToRawUB, ih]
  | middleUnary child ih => simp [nonemptyHexToRawUB, nonemptyHexToRawUB_ne_nil, ih]
  | rightUnary child ih => simp [nonemptyHexToRawUB, ih]
  | binary l r ihl ihr => simp [nonemptyHexToRawUB, ihl, ihr]

private lemma numNodes_nonemptyHexToRawUB (t : NonemptyHexTree) :
    (nonemptyHexToRawUB t).numNodes = t.numNodes := by
  induction t <;> simp [nonemptyHexToRawUB, NonemptyHexTree.numNodes, *]

private def rawUBToHex : RawUnaryBinaryTree (Fin 1) → HexTree
  | .nil => none
  | .unary _ child =>
    match rawUBToHex child with
    | none => none
    | some u => some (.middleUnary u)
  | .bin l r =>
    match rawUBToHex l, rawUBToHex r with
    | none, none => some .corolla
    | some u, none => some (.leftUnary u)
    | none, some v => some (.rightUnary v)
    | some u, some v => some (.binary u v)

private lemma rawUBToHex_nonemptyHexToRawUB (t : NonemptyHexTree) :
    rawUBToHex (nonemptyHexToRawUB t) = some t := by
  induction t with
  | corolla => rfl
  | leftUnary child ih => simp [nonemptyHexToRawUB, rawUBToHex, ih]
  | middleUnary child ih => simp [nonemptyHexToRawUB, rawUBToHex, ih]
  | rightUnary child ih => simp [nonemptyHexToRawUB, rawUBToHex, ih]
  | binary l r ihl ihr => simp [nonemptyHexToRawUB, rawUBToHex, ihl, ihr]

private lemma rawUBToHex_eq_none_iff {t : RawUnaryBinaryTree (Fin 1)} (hwf : t.IsWellFormed) :
    rawUBToHex t = none ↔ t = .nil := by
  induction t with
  | nil => simp [rawUBToHex]
  | unary c child ih =>
    simp only [reduceCtorEq, iff_false]
    intro h
    dsimp [rawUBToHex] at h
    cases hch : rawUBToHex child with
    | none => exact hwf.1 ((ih hwf.2).mp hch)
    | some u => rw [hch] at h; simp at h
  | bin l r _ _ =>
    simp only [reduceCtorEq, iff_false]
    intro h
    dsimp [rawUBToHex] at h
    cases h₁ : rawUBToHex l <;> cases h₂ : rawUBToHex r <;> rw [h₁, h₂] at h <;> simp at h

private lemma hexToRawUB_rawUBToHex (t : RawUnaryBinaryTree (Fin 1)) (hwf : t.IsWellFormed) :
    (match rawUBToHex t with
      | none => .nil
      | some h => nonemptyHexToRawUB h) = t := by
  induction t with
  | nil => rfl
  | unary c child ih =>
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    have hpair := (RawUnaryBinaryTree.isWellFormed_unary 0 child).mp hwf
    dsimp [rawUBToHex]
    cases hres : rawUBToHex child with
    | none =>
      exact False.elim (hpair.1 ((rawUBToHex_eq_none_iff hpair.2).mp hres))
    | some u =>
      have hih := ih hpair.2
      rw [hres] at hih; dsimp at hih
      dsimp [nonemptyHexToRawUB]
      rw [hih]
  | bin l r ihl ihr =>
    have hpair := (RawUnaryBinaryTree.isWellFormed_bin l r).mp hwf
    have hl := ihl hpair.1
    have hr := ihr hpair.2
    dsimp [rawUBToHex]
    cases h₁ : rawUBToHex l <;> cases h₂ : rawUBToHex r <;>
      rw [h₁] at hl <;> rw [h₂] at hr <;> dsimp at hl hr <;>
      dsimp [nonemptyHexToRawUB] <;> exact congrArg₂ RawUnaryBinaryTree.bin hl hr

/-- Explicit size-preserving bijection between Hex-trees $\mathscr{H}$ and uncoloured unary-binary
trees $\mathscr{M} = \mathrm{UnaryBinaryTree}(\mathrm{Fin}\,1)$ (Section 3 of the source paper). -/
def hexTreeEquivUnaryBinary : HexTree ≃ UnaryBinaryTree (Fin 1) where
  toFun
    | none => .nil
    | some t => ⟨nonemptyHexToRawUB t, nonemptyHexToRawUB_wf t⟩
  invFun t := rawUBToHex t.raw
  left_inv
    | none => rfl
    | some t => rawUBToHex_nonemptyHexToRawUB t
  right_inv t := by
    rcases t with ⟨raw, hwf⟩
    have h := hexToRawUB_rawUBToHex raw hwf
    dsimp
    cases hres : rawUBToHex raw with
    | none =>
      rw [hres] at h; dsimp at h ⊢
      exact UnaryBinaryTree.ext h
    | some u =>
      rw [hres] at h; dsimp at h ⊢
      exact UnaryBinaryTree.ext h

@[simp] theorem hexTreeEquivUnaryBinary_none :
    hexTreeEquivUnaryBinary none = .nil := by rfl

/-- `hexTreeEquivUnaryBinary` preserves the node count `numNodes`. -/
@[simp] theorem numNodes_hexTreeEquivUnaryBinary (h : HexTree) :
    (hexTreeEquivUnaryBinary h).numNodes = HexTree.numNodes h := by
  cases h with
  | none => rfl
  | some t => exact numNodes_nonemptyHexToRawUB t

/-- Finset of Hex-trees with `n` nodes. -/
def hexTreesOfNumNodesEq (n : ℕ) : Finset HexTree :=
  (ubTreesOfNumNodesEq 1 n).map hexTreeEquivUnaryBinary.symm.toEmbedding

@[simp] theorem mem_hexTreesOfNumNodesEq {n : ℕ} {h : HexTree} :
    h ∈ hexTreesOfNumNodesEq n ↔ HexTree.numNodes h = n := by
  simp only [hexTreesOfNumNodesEq, Finset.mem_map_equiv, Equiv.symm_symm, mem_ubTreesOfNumNodesEq,
    numNodes_hexTreeEquivUnaryBinary]

/-- Number of Hex-trees with `n` nodes. -/
def hexTreeCount (n : ℕ) : ℕ := #(hexTreesOfNumNodesEq n)

/-- Every `hexTreeCount n` equals `unaryBinaryCount 1 n` (OEIS A002212). -/
@[simp] theorem hexTreeCount_eq_unaryBinaryCount_one (n : ℕ) :
    hexTreeCount n = unaryBinaryCount 1 n := by
  simp [hexTreeCount, hexTreesOfNumNodesEq, unaryBinaryCount_def]

/-- Formal power series $H(z) = \sum_{n \ge 0} \mathrm{hexTreeCount}(n)\, z^n$ in `R⟦X⟧`
of Hex-trees. -/
noncomputable def hexTreeSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (hexTreeCount n : R)

/-- `hexTreeSeries R` equals `unaryBinarySeries R 1`. -/
theorem hexTreeSeries_eq_unaryBinarySeries_one (R : Type*) [CommSemiring R] :
    hexTreeSeries R = unaryBinarySeries R 1 := by
  ext n; simp [hexTreeSeries]

/-- Symbolic functional equation for Hex-trees:
`H(z) = 1 + z * (H(z) - 1) ^ 2 + z + 3 * z * (H(z) - 1)`. -/
theorem hexTreeSeries_eq (R : Type*) [CommRing R] :
    hexTreeSeries R =
      1 + X * (hexTreeSeries R - 1) ^ 2 + X + 3 * X * (hexTreeSeries R - 1) := by
  rw [hexTreeSeries_eq_unaryBinarySeries_one]
  have heq := unaryBinarySeries_eq R 1
  push_cast at heq
  linear_combination heq

/-- Closed-form square-root formula for `hexTreeSeries R`:
`2 * X * H(X) = 1 - X - posSqrt ((1 - X) * (1 - 5 * X))`. -/
theorem two_mul_X_mul_hexTreeSeries_eq_sub_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * X * hexTreeSeries R = 1 - X - posSqrt ((1 - X) * (1 - 5 * X)) := by
  rw [hexTreeSeries_eq_unaryBinarySeries_one]
  have h := two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt R 1
  have hdisc : unaryBinaryDiscriminant R 1 = (1 - X) * (1 - 5 * X) := by
    rw [unaryBinaryDiscriminant_eq_mul]; push_cast; ring
  rw [hdisc] at h
  simpa using h

end Papers.arxiv_2106_14782

