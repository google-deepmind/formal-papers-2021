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

public import Papers.arxiv_2106_14782.MarkedTreeLeaves

import Mathlib.Tactic.LinearCombination

/-!
# Height Statistic and Bounded-Height Generating Series for Marked Ordered Trees

Formalization of the combinatorial height statistic and exact rational-in-$v$ generating functions
from the second half of Section 5 (*Parameters of marked ordered trees — The height*,
`main.tex:867–885`) of Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered
trees, and related structures"* (`arXiv:2106.14782v2`, text revision August 16, 2021), under
standard Lean axioms:
1. Node-chain height `MarkedOrderedTree.nodeHeight` (following de Bruijn–Knuth–Rice `main.tex:869`,
   counting nodes along a longest root-to-leaf path so `corolla` has height `1`), together with
   recursive laws across `unaryMarked` and `consLeft`.
2. Bounded-height and tail counts `markedHeightLeCount`, `markedHeightGtCount`, and total height
   `markedTotalHeight` (including the Figure 1 check `markedTotalHeight_four` $= 33$).
3. Bounded-height generating series `markedHeightBoundSeries R h` ($p_h(z)$), establishing both
   `main.tex:872` recurrences (`markedHeightBoundSeries_succ_eq_inv` and repaired symbolic
   decomposition `markedHeightBoundSeries_succ_eq_symbolic`), refuting the middle print slip
   `2 z^2 (p_h - z)` in `markedHeightBoundSeries_three_ne_typo_rhs` (Erratum 4a), and proving the
   closed-form solution `markedHeightBoundSeries_succ_eq_closed` (`main.tex:876`).
4. Height-tail generating series `markedHeightTailSeries R h` ($q_h(z) = A(z) - p_h(z)$) and its
   closed form `markedHeightTailSeries_succ_eq_closed` (`main.tex:883`).

## Main declarations

* `Papers.arxiv_2106_14782.RawMarkedOrderedTree.nodeHeight`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree.nodeHeight`,
  `Papers.arxiv_2106_14782.MarkedOrderedTree.nodeHeight_consLeft`.
* `Papers.arxiv_2106_14782.markedHeightLeCount`,
  `Papers.arxiv_2106_14782.markedHeightGtCount`,
  `Papers.arxiv_2106_14782.markedTotalHeight`,
  `Papers.arxiv_2106_14782.markedTotalHeight_four`,
  `Papers.arxiv_2106_14782.markedTotalHeight_eq_add_sum_gt`.
* `Papers.arxiv_2106_14782.markedHeightBoundSeries`,
  `Papers.arxiv_2106_14782.markedHeightBoundSeries_succ_eq_inv`,
  `Papers.arxiv_2106_14782.markedHeightBoundSeries_succ_eq_symbolic`,
  `Papers.arxiv_2106_14782.markedHeightBoundSeries_three_ne_typo_rhs`,
  `Papers.arxiv_2106_14782.markedHeightBoundSeries_succ_eq_closed`.
* `Papers.arxiv_2106_14782.markedHeightTailSeries`,
  `Papers.arxiv_2106_14782.markedHeightTailSeries_succ_eq_closed`.

## Source correspondence

Anchored to Section 5 (*The height*, lines 867–885) of `main.tex`:
* Node-chain height and bounded-height symbolic recurrence (lines 869–873):
  `MarkedOrderedTree.nodeHeight`, `markedHeightBoundSeries_succ_eq_inv`,
  `markedHeightBoundSeries_succ_eq_symbolic`, `markedHeightBoundSeries_three_ne_typo_rhs`.
* Closed-form solution for $p_h(z)$ (lines 874–878):
  `markedHeightBoundSeries_succ_eq_closed`.
* Tail generating series $A(z) - p_h(z)$ for height $> h$ (lines 879–884):
  `markedHeightTailSeries_succ_eq_closed`.

## Formalization Notes

In `main.tex:872`, the middle step writes $\frac{2z^2(p_h - z)}{1 - p_h}$ (with an extra factor of
$z$) before simplifying on the same line to $-z + \frac{2z - z^2}{1 - p_h}$ (which corresponds to
$\frac{2z(p_h - z)}{1 - p_h}$). We prove both the author's simplified recurrence
`markedHeightBoundSeries_succ_eq_inv` and the repaired middle decomposition
`markedHeightBoundSeries_succ_eq_symbolic`, and formally refute the middle `2z^2` expression at
$h = 2$ in `markedHeightBoundSeries_three_ne_typo_rhs` (see `README.md#formalization-notes`
Erratum 4).
-/

public section

namespace Papers.arxiv_2106_14782

open Finset PowerSeries

/-! ### Node-chain height on `RawMarkedOrderedTree` and `MarkedOrderedTree` -/

mutual
/-- Length in nodes of a longest root-to-leaf chain in a `RawMarkedOrderedTree`
(`main.tex:869`; single-node trees have `nodeHeight = 1`). -/
def RawMarkedOrderedTree.nodeHeight : RawMarkedOrderedTree → ℕ
  | .node cs _ => RawMarkedOrderedTree.nodeHeightList cs + 1

/-- Maximum `nodeHeight` across a list of `RawMarkedOrderedTree`s (`0` on `[]`). -/
def RawMarkedOrderedTree.nodeHeightList : List RawMarkedOrderedTree → ℕ
  | [] => 0
  | t :: ts => max t.nodeHeight (RawMarkedOrderedTree.nodeHeightList ts)
end

@[simp]
theorem RawMarkedOrderedTree.nodeHeight_node (cs : List RawMarkedOrderedTree) (m : Bool) :
    (RawMarkedOrderedTree.node cs m).nodeHeight = RawMarkedOrderedTree.nodeHeightList cs + 1 := by
  rw [RawMarkedOrderedTree.nodeHeight]

@[simp]
theorem RawMarkedOrderedTree.nodeHeightList_nil :
    RawMarkedOrderedTree.nodeHeightList [] = 0 := by
  rw [RawMarkedOrderedTree.nodeHeightList]

@[simp]
theorem RawMarkedOrderedTree.nodeHeightList_cons (t : RawMarkedOrderedTree)
    (ts : List RawMarkedOrderedTree) :
    RawMarkedOrderedTree.nodeHeightList (t :: ts) =
      max t.nodeHeight (RawMarkedOrderedTree.nodeHeightList ts) := by
  rw [RawMarkedOrderedTree.nodeHeightList]

@[simp]
theorem RawMarkedOrderedTree.one_le_nodeHeight (t : RawMarkedOrderedTree) :
    1 ≤ t.nodeHeight := by
  cases t; simp

private lemma rawNumNodes_lt_list_add_one {x : RawMarkedOrderedTree}
    {xs : List RawMarkedOrderedTree} (hx : x ∈ xs) :
    x.numNodes < RawMarkedOrderedTree.numNodesList xs + 1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hlt := ih hx'
      simp only [RawMarkedOrderedTree.numNodesList_cons]
      omega

/-- Every `RawMarkedOrderedTree` has `nodeHeight ≤ numNodes`. -/
theorem RawMarkedOrderedTree.nodeHeight_le_numNodes (t : RawMarkedOrderedTree) :
    t.nodeHeight ≤ t.numNodes := by
  suffices ∀ n (t : RawMarkedOrderedTree), t.numNodes = n → t.nodeHeight ≤ t.numNodes from
    this t.numNodes t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨cs, m⟩ rfl
    suffices hlist : ∀ xs : List RawMarkedOrderedTree,
        (∀ x ∈ xs, x.numNodes < RawMarkedOrderedTree.numNodesList cs + 1) →
        RawMarkedOrderedTree.nodeHeightList xs ≤ RawMarkedOrderedTree.numNodesList xs by
      have hle := hlist cs fun _ hx ↦ rawNumNodes_lt_list_add_one hx
      simpa only [RawMarkedOrderedTree.nodeHeight_node, RawMarkedOrderedTree.numNodes_node] using
        Nat.add_le_add_right hle 1
    intro xs hlt
    induction xs with
    | nil => simp
    | cons x xs ihx =>
      have hx_lt : x.numNodes < (RawMarkedOrderedTree.node cs m).numNodes := by
        rw [RawMarkedOrderedTree.numNodes_node]
        exact hlt x (List.mem_cons_self ..)
      have hx_le : x.nodeHeight ≤ x.numNodes := ih x.numNodes hx_lt x rfl
      have hxs_le : RawMarkedOrderedTree.nodeHeightList xs ≤
          RawMarkedOrderedTree.numNodesList xs :=
        ihx fun y hy ↦ hlt y (List.mem_cons_of_mem x hy)
      simp only [RawMarkedOrderedTree.nodeHeightList_cons, RawMarkedOrderedTree.numNodesList_cons]
      omega

/-- Height of a marked ordered tree (`main.tex:869`), defined as the number of nodes on a longest
chain from the root to a leaf (`corolla` has height `1`). -/
def MarkedOrderedTree.nodeHeight (t : MarkedOrderedTree) : ℕ :=
  t.raw.nodeHeight

/-- Definitional expansion of `MarkedOrderedTree.nodeHeight`. -/
theorem MarkedOrderedTree.nodeHeight_def (t : MarkedOrderedTree) :
    t.nodeHeight = t.raw.nodeHeight := by rfl

@[simp]
theorem MarkedOrderedTree.one_le_nodeHeight (t : MarkedOrderedTree) :
    1 ≤ t.nodeHeight :=
  t.raw.one_le_nodeHeight

@[simp]
theorem MarkedOrderedTree.nodeHeight_pos (t : MarkedOrderedTree) :
    0 < t.nodeHeight :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one t.one_le_nodeHeight

/-- Every marked ordered tree has `nodeHeight ≤ numNodes`. -/
theorem MarkedOrderedTree.nodeHeight_le_numNodes (t : MarkedOrderedTree) :
    t.nodeHeight ≤ t.numNodes := by
  rw [MarkedOrderedTree.nodeHeight_def, MarkedOrderedTree.numNodes_def]
  exact t.raw.nodeHeight_le_numNodes

@[simp, grind =]
theorem MarkedOrderedTree.nodeHeight_corolla :
    MarkedOrderedTree.corolla.nodeHeight = 1 := by
  rw [MarkedOrderedTree.nodeHeight_def, MarkedOrderedTree.eq_corolla_iff_raw.mp rfl]
  simp

@[simp]
theorem MarkedOrderedTree.nodeHeight_unaryMarked (c : MarkedOrderedTree) (hc : c ≠ .corolla) :
    (MarkedOrderedTree.unaryMarked c hc).nodeHeight = c.nodeHeight + 1 := by
  rw [MarkedOrderedTree.nodeHeight_def, MarkedOrderedTree.raw_unaryMarked]
  simp [MarkedOrderedTree.nodeHeight_def]

/-- Prepending `l` as the leftmost root child of `r` gives height
`max (l.nodeHeight + 1) r.nodeHeight` uniformly for all `l r : MarkedOrderedTree`. -/
@[simp]
theorem MarkedOrderedTree.nodeHeight_consLeft (l r : MarkedOrderedTree) :
    (MarkedOrderedTree.consLeft l r).nodeHeight = max (l.nodeHeight + 1) r.nodeHeight := by
  by_cases hr : r = .corolla
  · subst hr
    have hl := l.one_le_nodeHeight
    rw [MarkedOrderedTree.nodeHeight_def, MarkedOrderedTree.raw_consLeft_corolla,
      MarkedOrderedTree.nodeHeight_corolla]
    simp only [RawMarkedOrderedTree.nodeHeight_node, RawMarkedOrderedTree.nodeHeightList_cons,
      RawMarkedOrderedTree.nodeHeightList_nil, ← MarkedOrderedTree.nodeHeight_def]
    omega
  · obtain ⟨second, rest, hr_raw, hcons_raw⟩ := MarkedOrderedTree.raw_consLeft_of_ne_corolla l hr
    rw [MarkedOrderedTree.nodeHeight_def (MarkedOrderedTree.consLeft l r), hcons_raw,
      MarkedOrderedTree.nodeHeight_def r, hr_raw]
    simp only [RawMarkedOrderedTree.nodeHeight_node, RawMarkedOrderedTree.nodeHeightList_cons,
      ← MarkedOrderedTree.nodeHeight_def]
    omega

/-! ### Bounded-height, tail, and total-height counts -/

/-- Number of marked ordered trees with `n` nodes and height `≤ h`. -/
def markedHeightLeCount (h n : ℕ) : ℕ :=
  #{t ∈ markedTreesOfNumNodesEq n | t.nodeHeight ≤ h}

/-- Definitional expansion of `markedHeightLeCount`. -/
theorem markedHeightLeCount_def (h n : ℕ) :
    markedHeightLeCount h n = #{t ∈ markedTreesOfNumNodesEq n | t.nodeHeight ≤ h} := by rfl

/-- Number of marked ordered trees with `n` nodes and height `> h`. -/
def markedHeightGtCount (h n : ℕ) : ℕ :=
  #{t ∈ markedTreesOfNumNodesEq n | h < t.nodeHeight}

/-- Definitional expansion of `markedHeightGtCount`. -/
theorem markedHeightGtCount_def (h n : ℕ) :
    markedHeightGtCount h n = #{t ∈ markedTreesOfNumNodesEq n | h < t.nodeHeight} := by rfl

/-- Partition of `markedTreeCount n` into trees of height `≤ h` and trees of height `> h`. -/
theorem markedHeightLeCount_add_markedHeightGtCount (h n : ℕ) :
    markedHeightLeCount h n + markedHeightGtCount h n = markedTreeCount n := by
  rw [markedHeightLeCount_def, markedHeightGtCount_def, markedTreeCount_def,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hle : t.nodeHeight ≤ h
  · have hnot : ¬ h < t.nodeHeight := by omega
    simp [hle, hnot]
  · have hlt : h < t.nodeHeight := by omega
    simp [hle, hlt]

@[simp]
theorem markedHeightLeCount_zero_left (n : ℕ) : markedHeightLeCount 0 n = 0 := by
  rw [markedHeightLeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _; have := t.one_le_nodeHeight; omega

@[simp]
theorem markedHeightLeCount_zero_right (h : ℕ) : markedHeightLeCount h 0 = 0 := by
  simp [markedHeightLeCount_def]

@[simp]
theorem markedHeightGtCount_zero_left (n : ℕ) : markedHeightGtCount 0 n = markedTreeCount n := by
  have h := markedHeightLeCount_add_markedHeightGtCount 0 n
  simpa using h

@[simp]
theorem markedHeightGtCount_zero_right (h : ℕ) : markedHeightGtCount h 0 = 0 := by
  simp [markedHeightGtCount_def]

/-- No marked ordered tree of size `n` has height strictly exceeding `h` when `n ≤ h`. -/
theorem markedHeightGtCount_eq_zero_of_le {h n : ℕ} (hn : n ≤ h) :
    markedHeightGtCount h n = 0 := by
  rw [markedHeightGtCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  have hnum : t.numNodes = n := mem_markedTreesOfNumNodesEq.mp ht
  have hle := t.nodeHeight_le_numNodes
  omega

@[simp]
theorem markedHeightLeCount_succ_one (h : ℕ) : markedHeightLeCount (h + 1) 1 = 1 := by
  rw [markedHeightLeCount_def, markedTreesOfNumNodesEq_one, Finset.filter_singleton]
  simp

@[simp]
theorem markedHeightLeCount_one_succ_succ (m : ℕ) : markedHeightLeCount 1 (m + 2) = 0 := by
  rw [markedHeightLeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  have hnum : t.numNodes = m + 2 := mem_markedTreesOfNumNodesEq.mp ht
  intro hle
  have h1 : t.nodeHeight = 1 := le_antisymm hle t.one_le_nodeHeight
  rcases t with ⟨⟨_ | ⟨c, cs⟩, m_b⟩, hwf⟩
  · simp [MarkedOrderedTree.numNodes_def] at hnum
  · have hc := c.one_le_nodeHeight
    simp [MarkedOrderedTree.nodeHeight_def] at h1
    omega

/-- Combinatorial recurrence for `markedHeightLeCount (h + 1) (m + 2)` via
`sum_ubTreesOfNumNodesEq_one_succ`. -/
theorem markedHeightLeCount_succ_succ_succ (h m : ℕ) :
    markedHeightLeCount (h + 1) (m + 2) =
      (if m = 0 then 0 else markedHeightLeCount h (m + 1)) +
        ∑ ij ∈ Finset.antidiagonal m,
          markedHeightLeCount h (ij.1 + 1) * markedHeightLeCount (h + 1) (ij.2 + 1) := by
  have hcount_succ : ∀ r k : ℕ, markedHeightLeCount r (k + 1) =
      ∑ u ∈ ubTreesOfNumNodesEq 1 k,
        if (markedOrderedTreeEquivUnaryBinary.symm u).nodeHeight ≤ r then 1 else 0 := by
    intro r k
    rw [markedHeightLeCount_def, Finset.card_filter, markedTreesOfNumNodesEq_succ, Finset.sum_map]
    rfl
  rw [hcount_succ (h + 1) (m + 1), sum_ubTreesOfNumNodesEq_one_succ]
  congr 1
  · split_ifs with hm
    · rfl
    · rw [hcount_succ h m, ← Finset.sum_attach (s := ubTreesOfNumNodesEq 1 m)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hcount_succ h ij.1, hcount_succ (h + 1) ij.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [markedOrderedTreeEquivUnaryBinary_symm_bin, MarkedOrderedTree.nodeHeight_consLeft,
      Nat.max_le, Nat.add_le_add_iff_right]
    by_cases hl : (markedOrderedTreeEquivUnaryBinary.symm l).nodeHeight ≤ h <;>
      by_cases hr : (markedOrderedTreeEquivUnaryBinary.symm r).nodeHeight ≤ h + 1 <;>
      simp [hl, hr]

/-- Total height summed across all marked ordered trees of size `n`. -/
def markedTotalHeight (n : ℕ) : ℕ :=
  ∑ t ∈ markedTreesOfNumNodesEq n, t.nodeHeight

/-- Definitional expansion of `markedTotalHeight`. -/
theorem markedTotalHeight_def (n : ℕ) :
    markedTotalHeight n = ∑ t ∈ markedTreesOfNumNodesEq n, t.nodeHeight := by rfl

@[simp]
theorem markedTotalHeight_zero : markedTotalHeight 0 = 0 := by
  simp [markedTotalHeight_def]

@[simp]
theorem markedTotalHeight_one : markedTotalHeight 1 = 1 := by
  simp [markedTotalHeight_def]

/-- Tail-sum identity expressing `markedTotalHeight n` via `markedHeightGtCount`:
$$\sum_{t \in \mathscr{A}_n} \mathrm{nodeHeight}(t) =
  \mathrm{markedTreeCount}(n) + \sum_{h = 1}^{n} \mathrm{markedHeightGtCount}(h, n).$$ -/
theorem markedTotalHeight_eq_add_sum_gt (n : ℕ) :
    markedTotalHeight n =
      markedTreeCount n + ∑ h ∈ Finset.Icc 1 n, markedHeightGtCount h n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [markedTotalHeight_def, markedTreeCount_def]
    have hsum_swap : ∑ h ∈ Finset.Icc 1 n, markedHeightGtCount h n =
        ∑ t ∈ markedTreesOfNumNodesEq n,
          ∑ h ∈ Finset.Icc 1 n, if h < t.nodeHeight then 1 else 0 := by
      simp only [markedHeightGtCount_def, Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_swap, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hle : t.nodeHeight ≤ n :=
      t.nodeHeight_le_numNodes.trans (mem_markedTreesOfNumNodesEq.mp ht).le
    have h1 : 1 ≤ t.nodeHeight := t.one_le_nodeHeight
    have hfilt : (∑ h ∈ Finset.Icc 1 n, if h < t.nodeHeight then 1 else 0) =
        #(Finset.Icc 1 (t.nodeHeight - 1)) := by
      rw [← Finset.card_filter]
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega

/-! ### Generating series $p_h(z)$ and $q_h(z)$ (`main.tex:870–884`) -/

/-- Bounded-height generating series
$p_h(z) = \sum_{n \ge 0} \mathrm{markedHeightLeCount}(h, n)\, z^n$ in `R⟦X⟧` (`main.tex:870`). -/
noncomputable def markedHeightBoundSeries (R : Type*) [CommRing R] (h : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (markedHeightLeCount h n : R)

/-- Definitional expansion of `markedHeightBoundSeries`. -/
theorem markedHeightBoundSeries_def (R : Type*) [CommRing R] (h : ℕ) :
    markedHeightBoundSeries R h = PowerSeries.mk fun n ↦ (markedHeightLeCount h n : R) := by rfl

@[simp, grind =]
theorem coeff_markedHeightBoundSeries {R : Type*} [CommRing R] (h n : ℕ) :
    coeff n (markedHeightBoundSeries R h) = (markedHeightLeCount h n : R) := by
  rw [markedHeightBoundSeries_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_markedHeightBoundSeries (R : Type*) [CommRing R] (h : ℕ) :
    constantCoeff (markedHeightBoundSeries R h) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_markedHeightBoundSeries,
    markedHeightLeCount_zero_right, Nat.cast_zero]

@[simp]
theorem markedHeightBoundSeries_zero (R : Type*) [CommRing R] :
    markedHeightBoundSeries R 0 = 0 := by
  ext n; simp

/-- Initial condition $p_1(z) = z$ (`main.tex:872`). -/
@[simp]
theorem markedHeightBoundSeries_one (R : Type*) [CommRing R] :
    markedHeightBoundSeries R 1 = X := by
  ext (_ | _ | m)
  · simp
  · simp
  · simp [coeff_X]

/-- `1 - markedHeightBoundSeries R h` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_markedHeightBoundSeries (R : Type*) [CommRing R] (h : ℕ) :
    IsUnit (1 - markedHeightBoundSeries R h) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Polynomial relation `(1 - p_h) * p_{h+1} = X + X * p_h - X ^ 2` for `h ≥ 1`. -/
theorem one_sub_mul_markedHeightBoundSeries_succ (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    (1 - markedHeightBoundSeries R h) * markedHeightBoundSeries R (h + 1) =
      X + X * markedHeightBoundSeries R h - X ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hp_mul : ∀ a b : ℕ, ∀ m : ℕ,
      coeff (m + 2) (markedHeightBoundSeries R a * markedHeightBoundSeries R b) =
        ∑ ij ∈ Finset.antidiagonal m,
          (markedHeightLeCount a (ij.1 + 1) : R) * (markedHeightLeCount b (ij.2 + 1) : R) := by
    intro a b m
    rw [coeff_mul]
    have h0 : ((0, m + 2) : ℕ × ℕ) ∈ Finset.antidiagonal (m + 2) := by simp
    have hlast : ((m + 2, 0) : ℕ × ℕ) ∈ (Finset.antidiagonal (m + 2)).erase (0, m + 2) := by simp
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hlast]
    have hz1 : coeff 0 (markedHeightBoundSeries R a) *
        coeff (m + 2) (markedHeightBoundSeries R b) = 0 := by simp
    have hz2 : coeff (m + 2) (markedHeightBoundSeries R a) *
        coeff 0 (markedHeightBoundSeries R b) = 0 := by simp
    rw [hz1, hz2, zero_add, zero_add]
    refine Finset.sum_bij (fun ij _ ↦ (ij.1 - 1, ij.2 - 1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij ⊢
      omega
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at h1 h2 heq
      ext <;> omega
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      refine ⟨(i + 1, j + 1), ?_, by simp⟩
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq]
      omega
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij
      have hi : i - 1 + 1 = i := by omega
      have hj : j - 1 + 1 = j := by omega
      rw [hi, hj, coeff_markedHeightBoundSeries, coeff_markedHeightBoundSeries]
  ext (_ | _ | m)
  · simp [sq]
  · rw [sub_mul, one_mul, map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, sq, coeff_X]
  · rw [sub_mul, one_mul, map_sub, hp_mul (k + 1) (k + 2) m, map_sub, map_add,
      coeff_succ_X_mul, coeff_markedHeightBoundSeries,
      show coeff (m + 2) (X : R⟦X⟧) = 0 by simp [coeff_X],
      show coeff (m + 2) ((X : R⟦X⟧) ^ 2) = if m = 0 then 1 else 0 by
        rcases m with _ | m'
        · simp [sq]
        · simp [sq, coeff_X]]
    rw [coeff_markedHeightBoundSeries, markedHeightLeCount_succ_succ_succ (k + 1) m]
    push_cast
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [hm0]

/-- Simplified recurrence for $p_{h+1}(z)$ (`main.tex:872`, rightmost formula):
$$p_{h+1} = -z + \frac{2z - z^2}{1 - p_h}\qquad (h \ge 1).$$ -/
theorem markedHeightBoundSeries_succ_eq_inv (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    markedHeightBoundSeries R (h + 1) =
      -X + (2 * X - X ^ 2) * Ring.inverse (1 - markedHeightBoundSeries R h) := by
  set p := markedHeightBoundSeries R h
  set q := markedHeightBoundSeries R (h + 1)
  have hunit := isUnit_one_sub_markedHeightBoundSeries R h
  have hrel := one_sub_mul_markedHeightBoundSeries_succ R hh
  have hmul : (1 - p) * q = (-X) * (1 - p) + (2 * X - X ^ 2) := by
    linear_combination hrel
  calc q
    _ = (Ring.inverse (1 - p) * (1 - p)) * q := by
        rw [Ring.inverse_mul_cancel _ hunit, one_mul]
    _ = Ring.inverse (1 - p) * ((1 - p) * q) := by ring
    _ = Ring.inverse (1 - p) * ((-X) * (1 - p) + (2 * X - X ^ 2)) := by rw [hmul]
    _ = (-X) * ((1 - p) * Ring.inverse (1 - p)) + (2 * X - X ^ 2) * Ring.inverse (1 - p) := by
        ring
    _ = -X + (2 * X - X ^ 2) * Ring.inverse (1 - p) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Repaired Figure 2 symbolic decomposition for $p_{h+1}(z)$ (`main.tex:872`, middle expression
with $2z(p_h - z)$ in place of the print slip $2z^2(p_h - z)$):
$$p_{h+1} = z + \frac{z^2}{1 - p_h} + \frac{2z(p_h - z)}{1 - p_h}\qquad (h \ge 1).$$ -/
theorem markedHeightBoundSeries_succ_eq_symbolic (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    markedHeightBoundSeries R (h + 1) =
      X + X ^ 2 * Ring.inverse (1 - markedHeightBoundSeries R h) +
        2 * X * (markedHeightBoundSeries R h - X) *
          Ring.inverse (1 - markedHeightBoundSeries R h) := by
  set p := markedHeightBoundSeries R h
  have hunit := isUnit_one_sub_markedHeightBoundSeries R h
  rw [markedHeightBoundSeries_succ_eq_inv R hh]
  have hid : (2 * X - X ^ 2) * Ring.inverse (1 - p) =
      2 * X * ((1 - p) * Ring.inverse (1 - p)) + X ^ 2 * Ring.inverse (1 - p) +
        2 * X * (p - X) * Ring.inverse (1 - p) := by ring
  rw [hid, Ring.mul_inverse_cancel _ hunit, mul_one]
  ring

/-- Formal refutation of the middle print slip
$z + \frac{z^2}{1 - p_h} + \frac{2z^2(p_h - z)}{1 - p_h}$ at `main.tex:872` (Erratum 4) for
$h = 2$ over any characteristic-zero commutative ring. -/
theorem markedHeightBoundSeries_three_ne_typo_rhs (R : Type*) [CommRing R] [CharZero R] :
    markedHeightBoundSeries R 3 ≠
      X + X ^ 2 * Ring.inverse (1 - markedHeightBoundSeries R 2) +
        2 * X ^ 2 * (markedHeightBoundSeries R 2 - X) *
          Ring.inverse (1 - markedHeightBoundSeries R 2) := by
  intro hbad
  set p2 := markedHeightBoundSeries R 2
  set p3 := markedHeightBoundSeries R 3
  have hunit2 := isUnit_one_sub_markedHeightBoundSeries R 2
  have hrel1 := one_sub_mul_markedHeightBoundSeries_succ R (le_refl 1)
  rw [markedHeightBoundSeries_one] at hrel1
  have hp2_1 : coeff 1 p2 = 1 := by simp [p2]
  have hp2_2 : coeff 2 p2 = 1 := by
    have hc := congrArg (coeff 2) hrel1
    have hmul2 : coeff 2 ((1 - (X : R⟦X⟧)) * p2) = coeff 2 p2 - coeff 1 p2 := by
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    have hrhs2 : coeff 2 ((X : R⟦X⟧) + X * X - X ^ 2) = 0 := by
      rw [← sq, add_sub_cancel_right]; simp [coeff_X]
    rw [hmul2, hp2_1, hrhs2] at hc
    linear_combination hc
  have hrel2 := one_sub_mul_markedHeightBoundSeries_succ R (by decide : 1 ≤ 2)
  have hmul_bad : (1 - p2) * p3 = X * (1 - p2) + X ^ 2 + 2 * X ^ 2 * (p2 - X) := by
    calc (1 - p2) * p3
      _ = (1 - p2) * (X + X ^ 2 * Ring.inverse (1 - p2) +
            2 * X ^ 2 * (p2 - X) * Ring.inverse (1 - p2)) := by rw [hbad]
      _ = X * (1 - p2) + X ^ 2 * ((1 - p2) * Ring.inverse (1 - p2)) +
            2 * X ^ 2 * (p2 - X) * ((1 - p2) * Ring.inverse (1 - p2)) := by ring
      _ = X * (1 - p2) + X ^ 2 + 2 * X ^ 2 * (p2 - X) := by
          rw [Ring.mul_inverse_cancel _ hunit2, mul_one, mul_one]
  have heq := hrel2.symm.trans hmul_bad
  have hc3 := congrArg (coeff 3) heq
  have hlhs3 : coeff 3 (X + X * p2 - X ^ 2) = 1 := by
    rw [map_sub, map_add, coeff_succ_X_mul, hp2_2]
    simp [sq, coeff_X]
  have hrhs3 : coeff 3 (X * (1 - p2) + X ^ 2 + 2 * X ^ 2 * (p2 - X)) = -1 := by
    have hlin : X * (1 - p2) + X ^ 2 + 2 * X ^ 2 * (p2 - X) =
        X - X * p2 + X ^ 2 + X * (X * (2 * (p2 - X))) := by ring
    rw [hlin, map_add, map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      hp2_2]
    simp [sq, coeff_X, hp2_1]
  rw [hlhs3, hrhs3] at hc3
  have h20 : (2 : R) = 0 := by linear_combination hc3
  exact two_ne_zero h20

/-! ### Closed-form rational-in-$v$ formulas (`main.tex:876, 883`) -/

/-- Numerator series $z(1 + v)\bigl((1 + 2v)^m - v^{m+1}(v + 2)^m\bigr)$ of $p_{m+1}(z)$
(`main.tex:876`, with $m = h - 1$). -/
noncomputable def markedHeightNum (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  X * (1 + unaryBinaryParam R 1) *
    ((1 + 2 * unaryBinaryParam R 1) ^ m -
      unaryBinaryParam R 1 ^ (m + 1) * (unaryBinaryParam R 1 + 2) ^ m)

/-- Definitional expansion of `markedHeightNum`. -/
theorem markedHeightNum_def (R : Type*) [CommRing R] (m : ℕ) :
    markedHeightNum R m =
      X * (1 + unaryBinaryParam R 1) *
        ((1 + 2 * unaryBinaryParam R 1) ^ m -
          unaryBinaryParam R 1 ^ (m + 1) * (unaryBinaryParam R 1 + 2) ^ m) := by rfl

/-- Denominator series $(1 + 2v)^m - v^{m+2}(v + 2)^m$ of $p_{m+1}(z)$ and $q_{m+1}(z)$
(`main.tex:876, 883`, with $m = h - 1$). -/
noncomputable def markedHeightDen (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  (1 + 2 * unaryBinaryParam R 1) ^ m -
    unaryBinaryParam R 1 ^ (m + 2) * (unaryBinaryParam R 1 + 2) ^ m

/-- Definitional expansion of `markedHeightDen`. -/
theorem markedHeightDen_def (R : Type*) [CommRing R] (m : ℕ) :
    markedHeightDen R m =
      (1 + 2 * unaryBinaryParam R 1) ^ m -
        unaryBinaryParam R 1 ^ (m + 2) * (unaryBinaryParam R 1 + 2) ^ m := by rfl

@[simp]
theorem constantCoeff_markedHeightDen (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (markedHeightDen R m) = 1 := by
  rw [markedHeightDen_def]; simp

/-- `markedHeightDen R m` is a unit in `R⟦X⟧` for all `m : ℕ`. -/
theorem isUnit_markedHeightDen (R : Type*) [CommRing R] (m : ℕ) :
    IsUnit (markedHeightDen R m) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Closed-form solution for $p_{m+1}(z)$ in terms of $v = \mathrm{unaryBinaryParam}\,R\,1$
(`main.tex:876`, for $h = m + 1 \ge 1$):
$$p_{m+1}(z) = z(1 + v)\frac{(1 + 2v)^m - v^{m+1}(v + 2)^m}{(1 + 2v)^m - v^{m+2}(v + 2)^m}.$$ -/
theorem markedHeightBoundSeries_succ_eq_closed (R : Type*) [CommRing R] (m : ℕ) :
    markedHeightBoundSeries R (m + 1) =
      markedHeightNum R m * Ring.inverse (markedHeightDen R m) := by
  set v := unaryBinaryParam R 1
  have hv_eq : v - X * (1 + 3 * v + v ^ 2) = 0 := by
    have h := unaryBinaryParam_eq_X_mul_quad R 1
    push_cast at h
    linear_combination h
  induction m with
  | zero =>
    have hunit0 : IsUnit (1 - v ^ 2 * 1) := by
      simpa only [markedHeightDen_def, pow_zero, zero_add] using isUnit_markedHeightDen R 0
    rw [markedHeightBoundSeries_one, markedHeightNum_def, markedHeightDen_def]
    simp only [pow_zero, zero_add, pow_one]
    have hnum0 : X * (1 + v) * (1 - v * 1) = X * (1 - v ^ 2 * 1) := by ring
    rw [hnum0, mul_assoc, Ring.mul_inverse_cancel _ hunit0, mul_one]
  | succ m ih =>
    have hrel := one_sub_mul_markedHeightBoundSeries_succ R (Nat.succ_le_succ (Nat.zero_le m))
    have hunit_m := isUnit_markedHeightDen R m
    have hunit_m1 := isUnit_markedHeightDen R (m + 1)
    have hmul_Dm : (markedHeightDen R m - markedHeightNum R m) *
        markedHeightBoundSeries R (m + 2) =
        X * (markedHeightDen R m + markedHeightNum R m) - X ^ 2 * markedHeightDen R m := by
      have hcancel : markedHeightDen R m *
          (markedHeightNum R m * Ring.inverse (markedHeightDen R m)) = markedHeightNum R m := by
        calc markedHeightDen R m *
              (markedHeightNum R m * Ring.inverse (markedHeightDen R m))
          _ = markedHeightNum R m *
                (markedHeightDen R m * Ring.inverse (markedHeightDen R m)) := by ring
          _ = markedHeightNum R m := by rw [Ring.mul_inverse_cancel _ hunit_m, mul_one]
      calc (markedHeightDen R m - markedHeightNum R m) * markedHeightBoundSeries R (m + 2)
        _ = markedHeightDen R m * ((1 - markedHeightBoundSeries R (m + 1)) *
              markedHeightBoundSeries R (m + 2)) := by
            rw [ih]
            linear_combination markedHeightBoundSeries R (m + 2) * hcancel
        _ = markedHeightDen R m * (X + X * markedHeightBoundSeries R (m + 1) - X ^ 2) := by
            rw [hrel]
        _ = X * (markedHeightDen R m + markedHeightNum R m) - X ^ 2 * markedHeightDen R m := by
            rw [ih]
            linear_combination X * hcancel
    have hden_step : (1 + 3 * v + v ^ 2) * (markedHeightDen R m - markedHeightNum R m) =
        markedHeightDen R (m + 1) := by
      rw [markedHeightDen_def, markedHeightNum_def, markedHeightDen_def]
      simp only [pow_succ']
      linear_combination
        ((1 + v) * ((1 + 2 * v) ^ m - v ^ (m + 1) * (v + 2) ^ m)) * hv_eq
    have hnum_step : (1 + 3 * v + v ^ 2) *
        (X * (markedHeightDen R m + markedHeightNum R m) - X ^ 2 * markedHeightDen R m) =
        markedHeightNum R (m + 1) := by
      rw [markedHeightDen_def, markedHeightNum_def, markedHeightNum_def]
      simp only [pow_succ']
      linear_combination
        (-X * v * (1 + 2 * v) ^ m + X * v ^ (m + 1) * (v + 2) ^ m) * hv_eq
    have hstep : markedHeightDen R (m + 1) * markedHeightBoundSeries R (m + 2) =
        markedHeightNum R (m + 1) := by
      calc markedHeightDen R (m + 1) * markedHeightBoundSeries R (m + 2)
        _ = (1 + 3 * v + v ^ 2) *
              ((markedHeightDen R m - markedHeightNum R m) *
                markedHeightBoundSeries R (m + 2)) := by
            rw [← hden_step, mul_assoc]
        _ = (1 + 3 * v + v ^ 2) *
              (X * (markedHeightDen R m + markedHeightNum R m) - X ^ 2 * markedHeightDen R m) := by
            rw [hmul_Dm]
        _ = markedHeightNum R (m + 1) := hnum_step
    calc markedHeightBoundSeries R (m + 2)
      _ = (Ring.inverse (markedHeightDen R (m + 1)) * markedHeightDen R (m + 1)) *
            markedHeightBoundSeries R (m + 2) := by
          rw [Ring.inverse_mul_cancel _ hunit_m1, one_mul]
      _ = Ring.inverse (markedHeightDen R (m + 1)) *
            (markedHeightDen R (m + 1) * markedHeightBoundSeries R (m + 2)) := by ring
      _ = markedHeightNum R (m + 1) * Ring.inverse (markedHeightDen R (m + 1)) := by
          rw [hstep, mul_comm]

/-- Generating series $q_h(z) = \sum_{n \ge 0} \mathrm{markedHeightGtCount}(h, n)\, z^n$ in `R⟦X⟧`
of marked ordered trees of height $> h$ (`main.tex:880`). -/
noncomputable def markedHeightTailSeries (R : Type*) [CommRing R] (h : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (markedHeightGtCount h n : R)

/-- Definitional expansion of `markedHeightTailSeries`. -/
theorem markedHeightTailSeries_def (R : Type*) [CommRing R] (h : ℕ) :
    markedHeightTailSeries R h = PowerSeries.mk fun n ↦ (markedHeightGtCount h n : R) := by rfl

@[simp, grind =]
theorem coeff_markedHeightTailSeries {R : Type*} [CommRing R] (h n : ℕ) :
    coeff n (markedHeightTailSeries R h) = (markedHeightGtCount h n : R) := by
  rw [markedHeightTailSeries_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_markedHeightTailSeries (R : Type*) [CommRing R] (h : ℕ) :
    constantCoeff (markedHeightTailSeries R h) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_markedHeightTailSeries,
    markedHeightGtCount_zero_right, Nat.cast_zero]

/-- Decomposition $p_h(z) + q_h(z) = A(z)$ (`main.tex:880`). -/
theorem markedHeightBoundSeries_add_tailSeries (R : Type*) [CommRing R] (h : ℕ) :
    markedHeightBoundSeries R h + markedHeightTailSeries R h = markedTreeSeries R := by
  ext n
  rw [map_add, coeff_markedHeightBoundSeries, coeff_markedHeightTailSeries, coeff_markedTreeSeries,
    ← Nat.cast_add, markedHeightLeCount_add_markedHeightGtCount]

/-- Difference form $q_h(z) = A(z) - p_h(z)$ (`main.tex:880`). -/
theorem markedHeightTailSeries_eq_sub (R : Type*) [CommRing R] (h : ℕ) :
    markedHeightTailSeries R h = markedTreeSeries R - markedHeightBoundSeries R h :=
  eq_sub_of_add_eq' (markedHeightBoundSeries_add_tailSeries R h)

@[simp]
theorem markedHeightTailSeries_zero (R : Type*) [CommRing R] :
    markedHeightTailSeries R 0 = markedTreeSeries R := by
  rw [markedHeightTailSeries_eq_sub, markedHeightBoundSeries_zero, sub_zero]

/-- Closed-form expression for the height-tail generating series $q_{m+1}(z)$ (`main.tex:883`, for
$h = m + 1 \ge 1$):
$$q_{m+1}(z) = z(1 - v^2)\frac{v^{m+1}(v + 2)^m}{(1 + 2v)^m - v^{m+2}(v + 2)^m}.$$ -/
theorem markedHeightTailSeries_succ_eq_closed (R : Type*) [CommRing R] (m : ℕ) :
    markedHeightTailSeries R (m + 1) =
      X * (1 - unaryBinaryParam R 1 ^ 2) * unaryBinaryParam R 1 ^ (m + 1) *
        (unaryBinaryParam R 1 + 2) ^ m * Ring.inverse (markedHeightDen R m) := by
  set v := unaryBinaryParam R 1
  have hunit := isUnit_markedHeightDen R m
  rw [markedHeightTailSeries_eq_sub, markedTreeSeries_eq_X_mul_one_add_param,
    markedHeightBoundSeries_succ_eq_closed]
  calc X * (1 + v) - markedHeightNum R m * Ring.inverse (markedHeightDen R m)
    _ = X * (1 + v) * (markedHeightDen R m * Ring.inverse (markedHeightDen R m)) -
          markedHeightNum R m * Ring.inverse (markedHeightDen R m) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (X * (1 + v) * markedHeightDen R m - markedHeightNum R m) *
          Ring.inverse (markedHeightDen R m) := by ring
    _ = X * (1 - v ^ 2) * v ^ (m + 1) * (v + 2) ^ m * Ring.inverse (markedHeightDen R m) := by
        rw [markedHeightDen_def, markedHeightNum_def]; ring

/-- Exact verification of `markedTotalHeight 4 = 33` across the `10` marked ordered trees of size
`4` depicted in Figure 1 (`1` tree of height `2`, `5` trees of height `3`, `4` trees of height
`4`). -/
theorem markedTotalHeight_four : markedTotalHeight 4 = 33 := by
  rw [markedTotalHeight_eq_add_sum_gt]
  have hA4 : markedTreeCount 4 = 10 := markedTreeCount_values.2.2.2.2.1
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h2_2 : markedHeightLeCount 2 2 = 1 := by
    rw [show 2 = 1 + 1 from rfl, markedHeightLeCount_succ_succ_succ 1 0, ha0]
    simp
  have h2_3 : markedHeightLeCount 2 3 = 1 := by
    rw [markedHeightLeCount_succ_succ_succ 1 1, ha1]
    simp [h2_2]
  have hle2 : markedHeightLeCount 2 4 = 1 := by
    rw [markedHeightLeCount_succ_succ_succ 1 2, ha2]
    simp [h2_2, h2_3]
  have h3_2 : markedHeightLeCount 3 2 = 1 := by
    rw [markedHeightLeCount_succ_succ_succ 2 0, ha0]
    simp
  have h3_3 : markedHeightLeCount 3 3 = 3 := by
    rw [show 3 = 2 + 1 from rfl, markedHeightLeCount_succ_succ_succ 2 1, ha1]
    simp [h2_2, h3_2]
  have hle3 : markedHeightLeCount 3 4 = 6 := by
    rw [markedHeightLeCount_succ_succ_succ 2 2, ha2]
    simp [h2_2, h2_3, h3_2, h3_3]
  have hle1 : markedHeightLeCount 1 4 = 0 := markedHeightLeCount_one_succ_succ 2
  have hgt1 : markedHeightGtCount 1 4 = 10 := by
    have := markedHeightLeCount_add_markedHeightGtCount 1 4; omega
  have hgt2 : markedHeightGtCount 2 4 = 9 := by
    have := markedHeightLeCount_add_markedHeightGtCount 2 4; omega
  have hgt3 : markedHeightGtCount 3 4 = 4 := by
    have := markedHeightLeCount_add_markedHeightGtCount 3 4; omega
  have hgt4 : markedHeightGtCount 4 4 = 0 := markedHeightGtCount_eq_zero_of_le (le_refl 4)
  have hicc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hA4, hicc]
  simp [hgt1, hgt2, hgt3, hgt4]

end Papers.arxiv_2106_14782
