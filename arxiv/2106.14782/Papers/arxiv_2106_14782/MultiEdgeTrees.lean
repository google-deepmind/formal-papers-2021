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

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2106_14782.UnaryBinaryHex

import Mathlib.Tactic.LinearCombination

/-!
# Multi-Edge Plane Trees and the Unary-Binary Rotation Bijection

Formalization of ordered planar multi-edge trees, their generating series, and the rotation plus
vertical unary-chain bijection with uncoloured unary-binary trees from Section 6 ("A bijection
between multi-edge trees and 3-coloured Motzkin paths", lines 929–940 and 1404–1809) of Helmut
Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_14782.MultiEdgeTree`,
  `Papers.arxiv_2106_14782.MultiEdgeTree.totalEdges`,
  `Papers.arxiv_2106_14782.MultiEdgeTree.skeletonEdges`,
  `Papers.arxiv_2106_14782.unaryChain`,
  `Papers.arxiv_2106_14782.multiEdgeTreeEquivUnaryBinary`,
  `Papers.arxiv_2106_14782.multiEdgeTreeEquivUnaryBinaryOfSize`.
* `Papers.arxiv_2106_14782.multiEdgeTreesOfEdgesEq`,
  `Papers.arxiv_2106_14782.multiEdgeTreeCount`,
  `Papers.arxiv_2106_14782.multiEdgeTreeSeries`,
  `Papers.arxiv_2106_14782.multiEdgeTreeSeries_eq_inverse`,
  `Papers.arxiv_2106_14782.two_mul_X_mul_multiEdgeTreeSeries_eq_sub_posSqrt`.

## Source correspondence

Anchored to Section 6 of `main.tex`:
* Multi-edge trees and generating series $F(z)$ (lines 929–940): `MultiEdgeTree`,
  `multiEdgeTreeSeries_eq_inverse`, `two_mul_X_mul_multiEdgeTreeSeries_eq_sub_posSqrt`.
* Rotation + vertical unary chains bijection and Table 2 (lines 1404–1809): `unaryChain`,
  `multiEdgeTreeEquivUnaryBinary`, `multiEdgeTreeEquivUnaryBinaryOfSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14782

open BinaryTree Finset PowerSeries

/-! ### Multi-edge plane trees -/

/-- Ordered planar trees whose edges carry positive integer multiplicities (`ℕ+`). -/
inductive MultiEdgeTree : Type
  | node (children : List (ℕ+ × MultiEdgeTree)) : MultiEdgeTree

/-- Extract the ordered list of `(multiplicity, subtree)` children at the root. -/
@[expose] def MultiEdgeTree.children : MultiEdgeTree → List (ℕ+ × MultiEdgeTree)
  | .node cs => cs

@[simp] theorem MultiEdgeTree.children_node (cs : List (ℕ+ × MultiEdgeTree)) :
    (MultiEdgeTree.node cs).children = cs := by rfl

@[simp] theorem MultiEdgeTree.node_children (t : MultiEdgeTree) :
    MultiEdgeTree.node t.children = t := by cases t; rfl

/-- Injectivity of `MultiEdgeTree.node`. -/
theorem MultiEdgeTree.node_inj {cs₁ cs₂ : List (ℕ+ × MultiEdgeTree)}
    (h : MultiEdgeTree.node cs₁ = MultiEdgeTree.node cs₂) : cs₁ = cs₂ := by injection h

/-- Structural recursion principle decomposing a `MultiEdgeTree` at its first root-edge `(m, t)`
and the remaining sibling multi-edge tree `.node rest`. -/
@[elab_as_elim]
def MultiEdgeTree.consRec {motive : MultiEdgeTree → Sort*}
    (nil : motive (.node []))
    (cons : ∀ (m : ℕ+) (t : MultiEdgeTree) (rest : List (ℕ+ × MultiEdgeTree)),
      motive t → motive (.node rest) → motive (.node ((m, t) :: rest))) :
    (t : MultiEdgeTree) → motive t
  | .node cs => go cs
where
  go : (cs : List (ℕ+ × MultiEdgeTree)) → motive (.node cs)
    | [] => nil
    | (m, t) :: rest => cons m t rest (consRec nil cons t) (go rest)

/-- Decidable equality on `MultiEdgeTree`. -/
instance MultiEdgeTree.instDecidableEq : DecidableEq MultiEdgeTree := by
  intro a b
  induction a using MultiEdgeTree.consRec generalizing b with
  | nil =>
    rcases b with ⟨_ | ⟨⟨m₂, t₂⟩, rest₂⟩⟩
    · exact isTrue rfl
    · exact isFalse (by simp)
  | cons m₁ t₁ rest₁ iht ihrest =>
    rcases b with ⟨_ | ⟨⟨m₂, t₂⟩, rest₂⟩⟩
    · exact isFalse (by simp)
    · let _ : Decidable (t₁ = t₂) := iht t₂
      let _ : Decidable (MultiEdgeTree.node rest₁ = MultiEdgeTree.node rest₂) :=
        ihrest (.node rest₂)
      refine decidable_of_iff (m₁ = m₂ ∧ t₁ = t₂ ∧
        MultiEdgeTree.node rest₁ = MultiEdgeTree.node rest₂) ?_
      constructor
      · rintro ⟨rfl, rfl, hrest⟩
        rw [MultiEdgeTree.node_inj hrest]
      · intro h
        injection h with hcs
        injection hcs with hhead htail
        injection hhead with hm ht
        exact ⟨hm, ht, congrArg MultiEdgeTree.node htail⟩

/-- Total number of edges in a `MultiEdgeTree`, counting positive integer multiplicities. -/
@[expose] def MultiEdgeTree.totalEdges : MultiEdgeTree → ℕ
  | .node cs => go cs
where
  /-- Auxiliary edge-count accumulator across a list of multiplicity-tagged child subtrees. -/
  go : List (ℕ+ × MultiEdgeTree) → ℕ
    | [] => 0
    | (m, t) :: rest => m.1 + t.totalEdges + go rest

@[simp, grind =] theorem MultiEdgeTree.totalEdges_nil :
    (MultiEdgeTree.node []).totalEdges = 0 := by rfl

@[simp, grind =] theorem MultiEdgeTree.totalEdges_cons (m : ℕ+) (t : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    (MultiEdgeTree.node ((m, t) :: rest)).totalEdges =
      m.1 + t.totalEdges + (MultiEdgeTree.node rest).totalEdges := by rfl

@[simp, grind =] theorem MultiEdgeTree.totalEdges_eq_zero_iff {t : MultiEdgeTree} :
    t.totalEdges = 0 ↔ t = .node [] := by
  rcases t with ⟨_ | ⟨⟨m, sub⟩, rest⟩⟩
  · simp
  · constructor
    · intro h
      rw [totalEdges_cons] at h
      have hm : 0 < m.1 := m.2
      omega
    · intro h; nomatch h

/-- Number of underlying skeleton edges in a `MultiEdgeTree` when multiplicities are ignored. -/
def MultiEdgeTree.skeletonEdges : MultiEdgeTree → ℕ
  | .node cs => go cs
where
  go : List (ℕ+ × MultiEdgeTree) → ℕ
    | [] => 0
    | (_, t) :: rest => 1 + t.skeletonEdges + go rest

@[simp, grind =] theorem MultiEdgeTree.skeletonEdges_nil :
    (MultiEdgeTree.node []).skeletonEdges = 0 := by rfl

@[simp, grind =] theorem MultiEdgeTree.skeletonEdges_cons (m : ℕ+) (t : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    (MultiEdgeTree.node ((m, t) :: rest)).skeletonEdges =
      1 + t.skeletonEdges + (MultiEdgeTree.node rest).skeletonEdges := by rfl

/-- Ignoring multiplicities never increases the edge count (`skeletonEdges ≤ totalEdges`). -/
theorem MultiEdgeTree.skeletonEdges_le_totalEdges (t : MultiEdgeTree) :
    t.skeletonEdges ≤ t.totalEdges := by
  induction t using MultiEdgeTree.consRec with
  | nil => simp
  | cons m sub rest ihs ihr =>
    simp only [skeletonEdges_cons, totalEdges_cons]
    have hm : 1 ≤ m.1 := m.2
    omega

@[simp, grind =] theorem MultiEdgeTree.skeletonEdges_eq_zero_iff {t : MultiEdgeTree} :
    t.skeletonEdges = 0 ↔ t = .node [] := by
  rcases t with ⟨_ | ⟨⟨m, sub⟩, rest⟩⟩ <;> simp

/-! ### Rotation + vertical unary-chain bijection with `UnaryBinaryTree (Fin 1)` -/

private def rawUnaryChain : ℕ → RawUnaryBinaryTree (Fin 1) → RawUnaryBinaryTree (Fin 1)
  | 0, u => u
  | k + 1, u => .unary 0 (rawUnaryChain k u)

private lemma rawUnaryChain_ne_nil (k : ℕ) {u : RawUnaryBinaryTree (Fin 1)} (hu : u ≠ .nil) :
    rawUnaryChain k u ≠ .nil := by
  cases k <;> simp [rawUnaryChain, hu]

private lemma rawUnaryChain_wf (k : ℕ) {u : RawUnaryBinaryTree (Fin 1)} (hu : u ≠ .nil)
    (hwf : u.IsWellFormed) : (rawUnaryChain k u).IsWellFormed := by
  induction k with
  | zero => exact hwf
  | succ k ih =>
    exact (RawUnaryBinaryTree.isWellFormed_unary 0 (rawUnaryChain k u)).mpr
      ⟨rawUnaryChain_ne_nil k hu, ih⟩

/-- Wrap a non-empty uncoloured unary-binary tree `u` in a vertical chain of `k` unary nodes. -/
def unaryChain (k : ℕ) (u : UnaryBinaryTree (Fin 1)) (hu : u ≠ .nil) :
    UnaryBinaryTree (Fin 1) :=
  ⟨rawUnaryChain k u.raw,
    rawUnaryChain_wf k (fun h ↦ hu (UnaryBinaryTree.ext h)) u.isWellFormed⟩

@[simp] theorem unaryChain_ne_nil (k : ℕ) (u : UnaryBinaryTree (Fin 1)) (hu : u ≠ .nil) :
    unaryChain k u hu ≠ .nil := by
  intro h
  exact rawUnaryChain_ne_nil k (fun hr ↦ hu (UnaryBinaryTree.ext hr))
    (congrArg UnaryBinaryTree.raw h)

@[simp, grind =] theorem unaryChain_zero (u : UnaryBinaryTree (Fin 1)) (hu : u ≠ .nil) :
    unaryChain 0 u hu = u :=
  UnaryBinaryTree.ext rfl

@[simp, grind =] theorem unaryChain_succ (k : ℕ) (u : UnaryBinaryTree (Fin 1)) (hu : u ≠ .nil) :
    unaryChain (k + 1) u hu = .unary 0 (unaryChain k u hu) (unaryChain_ne_nil k u hu) :=
  UnaryBinaryTree.ext rfl

@[simp, grind =] theorem numNodes_unaryChain (k : ℕ) (u : UnaryBinaryTree (Fin 1))
    (hu : u ≠ .nil) : (unaryChain k u hu).numNodes = u.numNodes + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.add_assoc]

private def multiEdgeToUB : MultiEdgeTree → UnaryBinaryTree (Fin 1)
  | .node cs => go cs
where
  go : List (ℕ+ × MultiEdgeTree) → UnaryBinaryTree (Fin 1)
    | [] => .nil
    | (m, t) :: rest =>
      unaryChain (m.1 - 1) (.bin (multiEdgeToUB t) (go rest)) (UnaryBinaryTree.bin_ne_nil _ _)

private lemma multiEdgeToUB_nil : multiEdgeToUB (.node []) = .nil := rfl

private lemma multiEdgeToUB_cons (m : ℕ+) (t : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    multiEdgeToUB (.node ((m, t) :: rest)) =
      unaryChain (m.1 - 1) (.bin (multiEdgeToUB t) (multiEdgeToUB (.node rest)))
        (UnaryBinaryTree.bin_ne_nil _ _) := rfl

private def bumpRootEdge : MultiEdgeTree → MultiEdgeTree
  | .node [] => .node []
  | .node ((m, t) :: rest) => .node ((m + 1, t) :: rest)

private def ubToMultiEdge (u : UnaryBinaryTree (Fin 1)) : MultiEdgeTree :=
  UnaryBinaryTree.recOn' u (.node [])
    (fun _ _ _ ih ↦ bumpRootEdge ih)
    (fun _ _ ihl ihr ↦ .node ((1, ihl) :: ihr.children))

private lemma ubToMultiEdge_nil : ubToMultiEdge .nil = .node [] := by
  simp [ubToMultiEdge]

private lemma ubToMultiEdge_unary (c : Fin 1) (child : UnaryBinaryTree (Fin 1))
    (hne : child ≠ .nil) :
    ubToMultiEdge (.unary c child hne) = bumpRootEdge (ubToMultiEdge child) := by
  simp [ubToMultiEdge]

private lemma ubToMultiEdge_bin (l r : UnaryBinaryTree (Fin 1)) :
    ubToMultiEdge (.bin l r) = .node ((1, ubToMultiEdge l) :: (ubToMultiEdge r).children) := by
  simp [ubToMultiEdge]

private lemma ubToMultiEdge_eq_nil_iff (u : UnaryBinaryTree (Fin 1)) :
    ubToMultiEdge u = .node [] ↔ u = .nil := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => simp [ubToMultiEdge_nil]
  | unary c child hne ih =>
    rw [ubToMultiEdge_unary]
    simp only [UnaryBinaryTree.unary_ne_nil, iff_false]
    have hne' : ubToMultiEdge child ≠ .node [] := mt ih.mp hne
    rcases hch : ubToMultiEdge child with ⟨_ | ⟨⟨m, sub⟩, rest⟩⟩
    · exact absurd hch hne'
    · simp [bumpRootEdge]
  | bin l r _ _ =>
    simp [ubToMultiEdge_bin]

private lemma ubToMultiEdge_unaryChain_bin (k : ℕ) (l r : UnaryBinaryTree (Fin 1)) :
    ubToMultiEdge (unaryChain k (.bin l r) (UnaryBinaryTree.bin_ne_nil l r)) =
      .node (((⟨k + 1, Nat.succ_pos k⟩ : ℕ+), ubToMultiEdge l) :: (ubToMultiEdge r).children) := by
  induction k with
  | zero => simp [ubToMultiEdge_bin]
  | succ k ih =>
    rw [unaryChain_succ, ubToMultiEdge_unary, ih]
    rfl

private lemma ubToMultiEdge_multiEdgeToUB (t : MultiEdgeTree) :
    ubToMultiEdge (multiEdgeToUB t) = t := by
  induction t using MultiEdgeTree.consRec with
  | nil => exact ubToMultiEdge_nil
  | cons m sub rest ihs ihr =>
    rw [multiEdgeToUB_cons, ubToMultiEdge_unaryChain_bin, ihs, ihr, MultiEdgeTree.children_node]
    have hm : (⟨m.1 - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m := by
      ext; exact Nat.sub_add_cancel m.2
    rw [hm]

private lemma ub_unary_congr {α : Type*} (c : α) {t₁ t₂ : UnaryBinaryTree α}
    {h₁ : t₁ ≠ .nil} {h₂ : t₂ ≠ .nil} (ht : t₁ = t₂) :
    UnaryBinaryTree.unary c t₁ h₁ = UnaryBinaryTree.unary c t₂ h₂ := by
  subst ht; rfl

private lemma multiEdgeToUB_ubToMultiEdge (u : UnaryBinaryTree (Fin 1)) :
    multiEdgeToUB (ubToMultiEdge u) = u := by
  induction u using UnaryBinaryTree.recOn' with
  | nil => rw [ubToMultiEdge_nil, multiEdgeToUB_nil]
  | unary c child hne ih =>
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have hne' : ubToMultiEdge child ≠ .node [] := mt (ubToMultiEdge_eq_nil_iff child).mp hne
    rcases hch : ubToMultiEdge child with ⟨_ | ⟨⟨m, sub⟩, rest⟩⟩
    · exact absurd hch hne'
    · rw [ubToMultiEdge_unary, hch, bumpRootEdge, multiEdgeToUB_cons]
      rw [hch, multiEdgeToUB_cons] at ih
      have hm : (m + 1).1 - 1 = (m.1 - 1) + 1 := by
        change (m.1 + 1) - 1 = (m.1 - 1) + 1
        have := m.2; omega
      rw [hm, unaryChain_succ]
      exact ub_unary_congr 0 ih
  | bin l r ihl ihr =>
    rw [ubToMultiEdge_bin, multiEdgeToUB_cons, show (1 : ℕ+).1 - 1 = 0 from rfl,
      unaryChain_zero, MultiEdgeTree.node_children, ihl, ihr]

/-- Explicit size-preserving bijection between multi-edge plane trees and uncoloured unary-binary
trees `UnaryBinaryTree (Fin 1)` via the rotation correspondence and vertical unary chains. -/
def multiEdgeTreeEquivUnaryBinary : MultiEdgeTree ≃ UnaryBinaryTree (Fin 1) where
  toFun := multiEdgeToUB
  invFun := ubToMultiEdge
  left_inv := ubToMultiEdge_multiEdgeToUB
  right_inv := multiEdgeToUB_ubToMultiEdge

@[simp] theorem multiEdgeTreeEquivUnaryBinary_nil :
    multiEdgeTreeEquivUnaryBinary (.node []) = .nil := by rfl

@[simp] theorem multiEdgeTreeEquivUnaryBinary_cons (m : ℕ+) (t : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    multiEdgeTreeEquivUnaryBinary (.node ((m, t) :: rest)) =
      unaryChain (m.1 - 1)
        (.bin (multiEdgeTreeEquivUnaryBinary t) (multiEdgeTreeEquivUnaryBinary (.node rest)))
        (UnaryBinaryTree.bin_ne_nil _ _) := by rfl

/-- `multiEdgeTreeEquivUnaryBinary` sends `totalEdges` to `numNodes`. -/
@[simp, grind =] theorem numNodes_multiEdgeTreeEquivUnaryBinary (t : MultiEdgeTree) :
    (multiEdgeTreeEquivUnaryBinary t).numNodes = t.totalEdges := by
  induction t using MultiEdgeTree.consRec with
  | nil => simp
  | cons m sub rest ihs ihr =>
    rw [multiEdgeTreeEquivUnaryBinary_cons, numNodes_unaryChain, UnaryBinaryTree.numNodes_bin,
      ihs, ihr, MultiEdgeTree.totalEdges_cons]
    have hm : 1 ≤ m.1 := m.2
    omega

/-- Size-restricted bijection between multi-edge trees with `N` total edges and uncoloured
unary-binary trees with `N` internal nodes. -/
def multiEdgeTreeEquivUnaryBinaryOfSize (N : ℕ) :
    {t : MultiEdgeTree // t.totalEdges = N} ≃ {u : UnaryBinaryTree (Fin 1) // u.numNodes = N} :=
  multiEdgeTreeEquivUnaryBinary.subtypeEquiv fun _ ↦ by simp

/-! ### Finite enumeration and generating series of multi-edge trees -/

/-- Finset of multi-edge plane trees with `N` total edges (counting multiplicities). -/
def multiEdgeTreesOfEdgesEq (N : ℕ) : Finset MultiEdgeTree :=
  (ubTreesOfNumNodesEq 1 N).map multiEdgeTreeEquivUnaryBinary.symm.toEmbedding

@[simp, grind =] theorem mem_multiEdgeTreesOfEdgesEq {N : ℕ} {t : MultiEdgeTree} :
    t ∈ multiEdgeTreesOfEdgesEq N ↔ t.totalEdges = N := by
  simp [multiEdgeTreesOfEdgesEq]

instance instFintypeMultiEdgeTreeOfSize (N : ℕ) :
    Fintype {t : MultiEdgeTree // t.totalEdges = N} :=
  Fintype.ofFinset (multiEdgeTreesOfEdgesEq N) (p := {t : MultiEdgeTree | t.totalEdges = N})
    fun _ ↦ mem_multiEdgeTreesOfEdgesEq

/-- Number of multi-edge plane trees with `N` total edges (counting multiplicities). -/
def multiEdgeTreeCount (N : ℕ) : ℕ := #(multiEdgeTreesOfEdgesEq N)

/-- Definitional expansion of `multiEdgeTreeCount`. -/
theorem multiEdgeTreeCount_def (N : ℕ) :
    multiEdgeTreeCount N = #(multiEdgeTreesOfEdgesEq N) := by rfl

/-- `multiEdgeTreeCount N` coincides with `unaryBinaryCount 1 N` (OEIS A002212). -/
@[simp, grind =] theorem multiEdgeTreeCount_eq_unaryBinaryCount_one (N : ℕ) :
    multiEdgeTreeCount N = unaryBinaryCount 1 N := by
  simp [multiEdgeTreeCount_def, multiEdgeTreesOfEdgesEq, unaryBinaryCount_def]

/-- Base case: there is `1` multi-edge plane tree with `0` total edges. -/
theorem multiEdgeTreeCount_zero : multiEdgeTreeCount 0 = 1 := by simp

/-- There are `10` multi-edge plane trees with `3` total edges. -/
theorem multiEdgeTreeCount_three : multiEdgeTreeCount 3 = 10 := by
  rw [multiEdgeTreeCount_eq_unaryBinaryCount_one]
  exact unaryBinaryCount_one_values.2.2.2.1

/-- Generating series $F(z) = \sum_{N \ge 0} \mathrm{multiEdgeTreeCount}(N)\, z^N$ in `R⟦X⟧`. -/
noncomputable def multiEdgeTreeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ (multiEdgeTreeCount N : R)

/-- Definitional expansion of `multiEdgeTreeSeries`. -/
theorem multiEdgeTreeSeries_def (R : Type*) [CommRing R] :
    multiEdgeTreeSeries R = PowerSeries.mk fun N ↦ (multiEdgeTreeCount N : R) := by rfl

@[simp, grind =] theorem coeff_multiEdgeTreeSeries {R : Type*} [CommRing R] (N : ℕ) :
    coeff N (multiEdgeTreeSeries R) = (multiEdgeTreeCount N : R) := by
  rw [multiEdgeTreeSeries_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_multiEdgeTreeSeries (R : Type*) [CommRing R] :
    constantCoeff (multiEdgeTreeSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_multiEdgeTreeSeries, multiEdgeTreeCount_zero,
    Nat.cast_one]

/-- `multiEdgeTreeSeries R` equals `unaryBinarySeries R 1`. -/
theorem multiEdgeTreeSeries_eq_unaryBinarySeries_one (R : Type*) [CommRing R] :
    multiEdgeTreeSeries R = unaryBinarySeries R 1 := by
  ext N; simp

/-- Quadratic functional equation for `multiEdgeTreeSeries R`:
`F(X) = 1 + X * (F(X) - 1) + X * F(X) ^ 2`. -/
theorem multiEdgeTreeSeries_eq_quad (R : Type*) [CommRing R] :
    multiEdgeTreeSeries R =
      1 + X * (multiEdgeTreeSeries R - 1) + X * multiEdgeTreeSeries R ^ 2 := by
  have h := unaryBinarySeries_eq R 1
  rw [← multiEdgeTreeSeries_eq_unaryBinarySeries_one] at h
  simpa using h

/-- Geometric-series functional equation for `multiEdgeTreeSeries R`:
`F(X) = (1 - X * (1 - X)⁻¹ * F(X))⁻¹`. -/
theorem multiEdgeTreeSeries_eq_inverse (R : Type*) [CommRing R] :
    multiEdgeTreeSeries R =
      Ring.inverse (1 - X * Ring.inverse (1 - X) * multiEdgeTreeSeries R) := by
  set F := multiEdgeTreeSeries R
  set I := Ring.inverse (1 - X : R⟦X⟧)
  set U := 1 - X * I * F
  have h1X : IsUnit (1 - X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  have h1X_mul : (1 - X : R⟦X⟧) * I = 1 := Ring.mul_inverse_cancel _ h1X
  have hI_mul : I * (1 - X : R⟦X⟧) = 1 := Ring.inverse_mul_cancel _ h1X
  have hU : IsUnit U := isUnit_iff_constantCoeff.mpr (by simp [U])
  have hFU_sub : (1 - X : R⟦X⟧) * (F * U - 1) = 0 := by
    have hcalc : (1 - X : R⟦X⟧) * (F * U - 1) =
        (F - (1 + X * (F - 1) + X * F ^ 2)) - X * F ^ 2 * ((1 - X) * I - 1) := by
      dsimp [U]; ring
    rw [hcalc, sub_eq_zero.mpr (multiEdgeTreeSeries_eq_quad R), sub_eq_zero.mpr h1X_mul]
    ring
  have hFU : F * U = 1 := by
    refine sub_eq_zero.mp ?_
    calc
      F * U - 1 = (I * (1 - X)) * (F * U - 1) := by rw [hI_mul, one_mul]
      _ = I * ((1 - X) * (F * U - 1)) := by ring
      _ = 0 := by rw [hFU_sub, mul_zero]
  calc
    F = F * (U * Ring.inverse U) := by rw [Ring.mul_inverse_cancel _ hU, mul_one]
    _ = (F * U) * Ring.inverse U := by ring
    _ = Ring.inverse U := by rw [hFU, one_mul]

/-- Closed-form square-root formula for `multiEdgeTreeSeries R`:
`2 * X * F(X) = 1 - X - posSqrt (1 - 6 * X + 5 * X ^ 2)`. -/
theorem two_mul_X_mul_multiEdgeTreeSeries_eq_sub_posSqrt
    (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * X * multiEdgeTreeSeries R = 1 - X - posSqrt (1 - 6 * X + 5 * X ^ 2) := by
  rw [multiEdgeTreeSeries_eq_unaryBinarySeries_one]
  have h := two_mul_X_mul_unaryBinarySeries_eq_sub_posSqrt R 1
  have hdisc : unaryBinaryDiscriminant R 1 = 1 - 6 * X + 5 * X ^ 2 := by
    rw [unaryBinaryDiscriminant_def]; push_cast; ring
  rw [hdisc] at h
  simpa using h

end Papers.arxiv_2106_14782
