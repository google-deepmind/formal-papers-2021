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

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Binary Trees and Horton–Strahler Numbers

Formalization of Section 2 ("Binary trees and Horton-Strahler numbers") of Helmut Prodinger,
*"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782`), under standard Lean axioms using `BinaryTree Unit` and `R⟦X⟧`:
1. `hortonStrahler`, `2 ^ hortonStrahler t ≤ t.numNodes + 1`, root-grafting characterization,
   and the 6-node Section 2 example tree (`sectionTwoExampleTree`).
2. `binaryRegCount` and `binaryRegSeries R p`, Catalan sum law, recurrence
   `R_{p+1}(z) = z R_p(z)^2 + 2 z R_{p+1}(z) ∑_{j ≤ p} R_j(z)`, and Catalan truncation.
3. Unit criteria (`1 + u`, `1 - u ^ k`), telescoping identity, `binaryRegParam`,
   uniqueness for the recurrence, and `binaryRegSeries_eq_explicit`.

## Main declarations

* `Papers.arxiv_2106_14782.hortonStrahler`,
  `Papers.arxiv_2106_14782.hortonStrahler_nil`,
  `Papers.arxiv_2106_14782.hortonStrahler_node`,
  `Papers.arxiv_2106_14782.hortonStrahler_eq_zero_iff`,
  `Papers.arxiv_2106_14782.two_pow_hortonStrahler_le_numNodes_add_one`,
  `Papers.arxiv_2106_14782.hortonStrahler_node_eq_succ_iff`,
  `Papers.arxiv_2106_14782.sectionTwoExampleTree`.
* `Papers.arxiv_2106_14782.binaryRegCount`,
  `Papers.arxiv_2106_14782.binaryRegCount_zero_left`,
  `Papers.arxiv_2106_14782.binaryRegCount_eq_zero_of_lt`,
  `Papers.arxiv_2106_14782.sum_binaryRegCount_eq_catalan_of_lt`,
  `Papers.arxiv_2106_14782.sum_binaryRegCount_eq_catalan`,
  `Papers.arxiv_2106_14782.binaryRegCount_succ_succ`.
* `Papers.arxiv_2106_14782.binaryRegSeries`,
  `Papers.arxiv_2106_14782.binaryRegSeries_zero`,
  `Papers.arxiv_2106_14782.binaryRegSeries_succ`,
  `Papers.arxiv_2106_14782.coeff_sum_range_binaryRegSeries_eq_catalan`,
  `Papers.arxiv_2106_14782.trunc_sum_range_binaryRegSeries_eq_catalanSeries`.
* `Papers.arxiv_2106_14782.isUnit_one_add_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2106_14782.isUnit_one_sub_pow_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2106_14782.isUnit_one_add_pow_of_constantCoeff_eq_zero`,
  `Papers.arxiv_2106_14782.sum_range_pow_two_mul_inv_one_sub_pow_two_succ`,
  `Papers.arxiv_2106_14782.binaryRegParam`,
  `Papers.arxiv_2106_14782.eq_binaryRegParam_of_eq_X_mul_one_add_sq`,
  `Papers.arxiv_2106_14782.hortonStrahler_rec_unique_of_eq_mul_inv`,
  `Papers.arxiv_2106_14782.hortonStrahler_rec_unique`,
  `Papers.arxiv_2106_14782.binaryRegSeries_eq_explicit`,
  `Papers.arxiv_2106_14782.binaryRegSeries_eq_of_eq_X_mul_one_add_sq`.

## Source correspondence

Anchored to Section 2 of `main.tex` (lines 104–271):
* Recursive $\mathsf{reg}$ (lines 139–146) & 6-node tree (lines 150–181):
  `hortonStrahler`, `sectionTwoExampleTree`.
* Partition of $\mathscr{R}_p$ and recurrence (lines 184–221):
  `binaryRegCount_succ_succ`, `binaryRegSeries_zero`, `binaryRegSeries_succ`.
* Telescoping identity (lines 236–247):
  `sum_range_pow_two_mul_inv_one_sub_pow_two_succ`.
* Substitution $z = u / (1 + u)^2$ & closed form (lines 226–234, 248–270):
  `binaryRegParam`, `hortonStrahler_rec_unique`, `binaryRegSeries_eq_explicit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14782

open BinaryTree Finset PowerSeries

/-! ### Horton–Strahler register function -/

/-- The Horton–Strahler register function `hortonStrahler t` of a planar binary tree
`t : BinaryTree Unit`: leaves `.nil` have value `0`, and `l △ r` has value
`hortonStrahler l + 1` when `hortonStrahler l = hortonStrahler r`, or
`max (hortonStrahler l) (hortonStrahler r)` otherwise. -/
def hortonStrahler : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r =>
    if hortonStrahler l = hortonStrahler r then hortonStrahler l + 1
    else max (hortonStrahler l) (hortonStrahler r)

@[simp, grind =] theorem hortonStrahler_nil : hortonStrahler .nil = 0 := by rfl
@[simp, grind =] theorem hortonStrahler_node (l r : BinaryTree Unit) :
    hortonStrahler (l △ r) =
      if hortonStrahler l = hortonStrahler r then hortonStrahler l + 1
      else max (hortonStrahler l) (hortonStrahler r) := by rfl
/-- The single-internal-node binary tree `.nil △ .nil` has Horton–Strahler number `1`. -/
@[grind =] theorem hortonStrahler_corolla : hortonStrahler (.nil △ .nil) = 1 := by
  simp

/-- Equal child register values increment by `1` at the parent node. -/
theorem hortonStrahler_node_of_eq {l r : BinaryTree Unit}
    (h : hortonStrahler l = hortonStrahler r) :
    hortonStrahler (l △ r) = hortonStrahler l + 1 := by simp [h]

/-- Distinct child register values take their maximum at the parent node. -/
theorem hortonStrahler_node_of_ne {l r : BinaryTree Unit}
    (h : hortonStrahler l ≠ hortonStrahler r) :
    hortonStrahler (l △ r) = max (hortonStrahler l) (hortonStrahler r) := by simp [h]

@[simp, grind =]
theorem hortonStrahler_eq_zero_iff {t : BinaryTree Unit} :
    hortonStrahler t = 0 ↔ t = .nil := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r _ _ =>
    simp only [hortonStrahler_node, reduceCtorEq, iff_false]
    intro h
    split_ifs at h with heq; omega

@[simp, grind =]
theorem hortonStrahler_pos_iff {t : BinaryTree Unit} : 0 < hortonStrahler t ↔ t ≠ .nil := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hortonStrahler_eq_zero_iff]

/-- Every binary tree `t` satisfies `2 ^ hortonStrahler t ≤ t.numNodes + 1`. -/
theorem two_pow_hortonStrahler_le_numNodes_add_one (t : BinaryTree Unit) :
    2 ^ hortonStrahler t ≤ t.numNodes + 1 := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    rw [hortonStrahler_node, numNodes]
    split_ifs with heq
    · rw [pow_succ, mul_two]; have hrl : 2 ^ hortonStrahler r ≤ r.numNodes + 1 := ihr
      rw [← heq] at hrl; omega
    · have hmax : 2 ^ max (hortonStrahler l) (hortonStrahler r) =
          max (2 ^ hortonStrahler l) (2 ^ hortonStrahler r) := by
        rcases le_total (hortonStrahler l) (hortonStrahler r) with h | h
        · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by omega) h)]
        · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by omega) h)]
      rw [hmax, max_le_iff]; exact ⟨by omega, by omega⟩

/-- The Horton–Strahler number never exceeds the number of internal nodes. -/
theorem hortonStrahler_le_numNodes (t : BinaryTree Unit) : hortonStrahler t ≤ t.numNodes := by
  have h1 : hortonStrahler t < 2 ^ hortonStrahler t := Nat.lt_two_pow_self
  have h2 := two_pow_hortonStrahler_le_numNodes_add_one t
  omega

/-- Root-grafting decomposition of trees of Horton–Strahler number `p + 1`. -/
theorem hortonStrahler_node_eq_succ_iff {l r : BinaryTree Unit} {p : ℕ} :
    hortonStrahler (l △ r) = p + 1 ↔
      (hortonStrahler l = p ∧ hortonStrahler r = p) ∨
        (hortonStrahler l = p + 1 ∧ hortonStrahler r < p + 1) ∨
        (hortonStrahler l < p + 1 ∧ hortonStrahler r = p + 1) := by
  rw [hortonStrahler_node]; split_ifs with heq <;> omega

/-- The concrete 6-internal-node binary tree depicted in Section 2 of the source paper, having
Horton–Strahler number `2`. -/
def sectionTwoExampleTree : BinaryTree Unit :=
  (.nil △ (.nil △ .nil)) △ ((.nil △ .nil) △ (.nil △ .nil))

/-- Definitional expansion of `sectionTwoExampleTree`. -/
theorem sectionTwoExampleTree_def :
    sectionTwoExampleTree = (.nil △ (.nil △ .nil)) △ ((.nil △ .nil) △ (.nil △ .nil)) := by rfl

/-- The Section 2 example tree has `6` internal nodes. -/
theorem numNodes_sectionTwoExampleTree : sectionTwoExampleTree.numNodes = 6 := by
  rw [sectionTwoExampleTree_def]; rfl

/-- The Section 2 example tree has `7` leaves. -/
theorem numLeaves_sectionTwoExampleTree : sectionTwoExampleTree.numLeaves = 7 := by
  rw [sectionTwoExampleTree_def]; rfl

/-- The Section 2 example tree has Horton–Strahler number `2`. -/
theorem hortonStrahler_sectionTwoExampleTree : hortonStrahler sectionTwoExampleTree = 2 := by
  rw [sectionTwoExampleTree_def]; simp

/-! ### Exact enumeration by internal nodes and Horton–Strahler number -/

/-- Number of planar binary trees with `n` internal nodes and Horton–Strahler number `p`. -/
def binaryRegCount (n p : ℕ) : ℕ := #{t ∈ treesOfNumNodesEq n | hortonStrahler t = p}

/-- Definitional expansion of `binaryRegCount`. -/
theorem binaryRegCount_def (n p : ℕ) :
    binaryRegCount n p = #{t ∈ treesOfNumNodesEq n | hortonStrahler t = p} := by rfl

@[simp] theorem binaryRegCount_zero_zero : binaryRegCount 0 0 = 1 := by
  rw [binaryRegCount_def, treesOfNumNodesEq_zero, Finset.filter_true_of_mem (by simp),
    Finset.card_singleton]
@[simp] theorem binaryRegCount_zero_succ (p : ℕ) : binaryRegCount 0 (p + 1) = 0 := by
  simp [binaryRegCount_def]
/-- Evaluation of `binaryRegCount 0 p` for all `p`. -/
theorem binaryRegCount_zero_left (p : ℕ) :
    binaryRegCount 0 p = if p = 0 then 1 else 0 := by cases p <;> simp

@[simp] theorem binaryRegCount_succ_zero (n : ℕ) : binaryRegCount (n + 1) 0 = 0 := by
  rw [binaryRegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h0
  rw [mem_treesOfNumNodesEq] at ht; rw [hortonStrahler_eq_zero_iff] at h0; subst h0; simp at ht

/-- No tree with `n < 2 ^ p - 1` internal nodes can have Horton–Strahler number `p`. -/
theorem binaryRegCount_eq_zero_of_lt {n p : ℕ} (h : n < 2 ^ p - 1) : binaryRegCount n p = 0 := by
  rw [binaryRegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hp; rw [mem_treesOfNumNodesEq] at ht
  have hpow := two_pow_hortonStrahler_le_numNodes_add_one t; rw [ht, hp] at hpow; omega

/-- Summing `binaryRegCount n p` over `p < m` gives `catalan n` whenever `n + 1 < 2 ^ m`. -/
theorem sum_binaryRegCount_eq_catalan_of_lt {n m : ℕ} (h : n + 1 < 2 ^ m) :
    ∑ p ∈ Finset.range m, binaryRegCount n p = catalan n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := hortonStrahler)
    (s := treesOfNumNodesEq n) (t := Finset.range m) fun t ht ↦ by
      rw [Finset.mem_coe, mem_treesOfNumNodesEq] at ht; rw [Finset.mem_coe, Finset.mem_range]
      have hpow := two_pow_hortonStrahler_le_numNodes_add_one t; rw [ht] at hpow
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow h)
  rw [treesOfNumNodesEq_card_eq_catalan] at hfib; simpa [binaryRegCount_def] using hfib.symm

/-- Summing `binaryRegCount n p` over `p < n + 2` gives `catalan n`. -/
theorem sum_binaryRegCount_eq_catalan (n : ℕ) :
    ∑ p ∈ Finset.range (n + 2), binaryRegCount n p = catalan n := by
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact sum_binaryRegCount_eq_catalan_of_lt (by omega)

private def nodeEmb : BinaryTree Unit × BinaryTree Unit ↪ BinaryTree Unit where
  toFun x := x.1 △ x.2
  inj' := fun ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h ↦ by simpa using h

private lemma nodeEmb_apply (x : BinaryTree Unit × BinaryTree Unit) :
    nodeEmb x = x.1 △ x.2 := rfl

private lemma treesOfNumNodesEq_succ_eq_map (n : ℕ) :
    treesOfNumNodesEq (n + 1) =
      ((Finset.antidiagonal n).biUnion fun ij ↦
        treesOfNumNodesEq ij.1 ×ˢ treesOfNumNodesEq ij.2).map nodeEmb := by
  ext t
  simp only [mem_treesOfNumNodesEq, Finset.mem_map, Finset.mem_biUnion,
    Finset.mem_antidiagonal, Finset.mem_product, nodeEmb_apply]
  constructor
  · intro ht
    cases t with
    | nil => simp at ht
    | node u l r =>
      cases u; simp only [numNodes] at ht
      exact ⟨(l, r), ⟨(l.numNodes, r.numNodes), by omega, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨l, r⟩, ⟨⟨i, j⟩, hij, rfl, rfl⟩, rfl⟩
    dsimp only [numNodes] at hij ⊢; omega

private lemma card_filter_antidiag_product (n : ℕ) (Q R : BinaryTree Unit → Prop)
    [DecidablePred Q] [DecidablePred R] :
    #(((Finset.antidiagonal n).biUnion fun ij ↦
        treesOfNumNodesEq ij.1 ×ˢ treesOfNumNodesEq ij.2).filter fun x ↦ Q x.1 ∧ R x.2) =
      ∑ ij ∈ Finset.antidiagonal n,
        #{l ∈ treesOfNumNodesEq ij.1 | Q l} * #{r ∈ treesOfNumNodesEq ij.2 | R r} := by
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.filter_product, Finset.card_product]
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    rw [Function.onFun_apply, Finset.disjoint_left]
    rintro ⟨l, r⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_product, mem_treesOfNumNodesEq] at h₁ h₂
    exact hne (Prod.ext (h₁.1.1.symm.trans h₂.1.1) (h₁.1.2.symm.trans h₂.1.2))

/-- Exact combinatorial recurrence for `binaryRegCount`:
`binaryRegCount (n + 1) (p + 1)` splits into pairs of register `(p, p)` plus twice the pairs of
registers `(p + 1, j)` with `j ≤ p`. -/
theorem binaryRegCount_succ_succ (n p : ℕ) :
    binaryRegCount (n + 1) (p + 1) =
      ∑ ij ∈ Finset.antidiagonal n, binaryRegCount ij.1 p * binaryRegCount ij.2 p +
        2 * ∑ ij ∈ Finset.antidiagonal n,
          binaryRegCount ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), binaryRegCount ij.2 j := by
  classical
  let P : Finset (BinaryTree Unit × BinaryTree Unit) :=
    (Finset.antidiagonal n).biUnion fun ij ↦ treesOfNumNodesEq ij.1 ×ˢ treesOfNumNodesEq ij.2
  let P₁ := P.filter fun x ↦ hortonStrahler x.1 = p ∧ hortonStrahler x.2 = p
  let P₂ := P.filter fun x ↦ hortonStrahler x.1 = p + 1 ∧ hortonStrahler x.2 < p + 1
  let P₃ := P.filter fun x ↦ hortonStrahler x.1 < p + 1 ∧ hortonStrahler x.2 = p + 1
  have hfilter :
      P.filter (fun x ↦ hortonStrahler (x.1 △ x.2) = p + 1) = P₁ ∪ (P₂ ∪ P₃) := by
    ext x
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, hortonStrahler_node_eq_succ_iff]
    tauto
  have hdisj₂₃ : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun x h₂ h₃ ↦ by
    simp only [P₂, P₃, Finset.mem_filter] at h₂ h₃; omega
  have hdisj₁₂₃ : Disjoint P₁ (P₂ ∪ P₃) := Finset.disjoint_left.mpr fun x h₁ h₂₃ ↦ by
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter] at h₁ h₂₃
    rcases h₂₃ with h₂ | h₃ <;> omega
  have hcard : binaryRegCount (n + 1) (p + 1) = P₁.card + P₂.card + P₃.card := by
    rw [binaryRegCount_def, treesOfNumNodesEq_succ_eq_map, Finset.filter_map, Finset.card_map]
    change (P.filter fun x ↦ hortonStrahler (x.1 △ x.2) = p + 1).card = _
    rw [hfilter, Finset.card_union_of_disjoint hdisj₁₂₃, Finset.card_union_of_disjoint hdisj₂₃]
    omega
  have hlt_eq (m : ℕ) : #{t ∈ treesOfNumNodesEq m | hortonStrahler t < p + 1} =
      ∑ j ∈ Finset.range (p + 1), binaryRegCount m j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := hortonStrahler)
      (s := (treesOfNumNodesEq m).filter fun t ↦ hortonStrahler t < p + 1)
      (t := Finset.range (p + 1)) fun t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        rw [Finset.mem_coe, Finset.mem_range]; exact ht.2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [binaryRegCount_def]; congr 1; ext t; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨ht, _⟩, htj⟩ ↦ ⟨ht, htj⟩,
      fun ⟨ht, htj⟩ ↦ ⟨⟨ht, htj ▸ Finset.mem_range.mp hj⟩, htj⟩⟩
  have hP₁ : P₁.card =
      ∑ ij ∈ Finset.antidiagonal n, binaryRegCount ij.1 p * binaryRegCount ij.2 p := by
    simpa [P₁, P, binaryRegCount_def] using
      card_filter_antidiag_product n (fun t ↦ hortonStrahler t = p) (fun t ↦ hortonStrahler t = p)
  have hP₂ : P₂.card = ∑ ij ∈ Finset.antidiagonal n,
      binaryRegCount ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), binaryRegCount ij.2 j := by
    have h2 : P₂.card = ∑ ij ∈ Finset.antidiagonal n,
        #{l ∈ treesOfNumNodesEq ij.1 | hortonStrahler l = p + 1} *
          #{r ∈ treesOfNumNodesEq ij.2 | hortonStrahler r < p + 1} :=
      card_filter_antidiag_product n
        (fun t ↦ hortonStrahler t = p + 1) (fun t ↦ hortonStrahler t < p + 1)
    rw [h2]; refine Finset.sum_congr rfl fun ij _ ↦ by rw [binaryRegCount_def, hlt_eq]
  have hP₃ : P₃.card = ∑ ij ∈ Finset.antidiagonal n,
      binaryRegCount ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), binaryRegCount ij.2 j := by
    have h3 : P₃.card = ∑ ij ∈ Finset.antidiagonal n,
        #{l ∈ treesOfNumNodesEq ij.1 | hortonStrahler l < p + 1} *
          #{r ∈ treesOfNumNodesEq ij.2 | hortonStrahler r = p + 1} :=
      card_filter_antidiag_product n
        (fun t ↦ hortonStrahler t < p + 1) (fun t ↦ hortonStrahler t = p + 1)
    rw [h3]
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun _ hij ↦ by simpa [Nat.add_comm] using hij)
      (fun _ hij ↦ by simpa [Nat.add_comm] using hij) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, hlt_eq, binaryRegCount_def, mul_comm]
  omega

/-- Concrete check: there is a unique 3-internal-node binary tree of Horton–Strahler number `2`. -/
theorem binaryRegCount_three_two : binaryRegCount 3 2 = 1 := by
  have h1 : binaryRegCount 1 1 = 1 := by simp [binaryRegCount_succ_succ]
  have h21 : binaryRegCount 2 1 = 2 := by
    rw [binaryRegCount_succ_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ, h1]
  have h02 : binaryRegCount 0 2 = 0 := binaryRegCount_zero_succ 1
  have h12 : binaryRegCount 1 2 = 0 := binaryRegCount_eq_zero_of_lt (by omega)
  have h22 : binaryRegCount 2 2 = 0 := binaryRegCount_eq_zero_of_lt (by omega)
  rw [binaryRegCount_succ_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, h1, h21, h02, h12, h22]

/-! ### Generating series `R_p(z)` and Catalan truncation -/

/-- Formal power series `R_p(z) = ∑ n, binaryRegCount n p * z ^ n` counting planar binary trees
with Horton–Strahler number `p` by number of internal nodes. -/
noncomputable def binaryRegSeries (R : Type*) [CommSemiring R] (p : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (binaryRegCount n p : R)

/-- Definitional expansion of `binaryRegSeries`. -/
theorem binaryRegSeries_def (R : Type*) [CommSemiring R] (p : ℕ) :
    binaryRegSeries R p = PowerSeries.mk fun n ↦ (binaryRegCount n p : R) := by rfl

@[simp, grind =] theorem coeff_binaryRegSeries {R : Type*} [CommSemiring R] (n p : ℕ) :
    coeff n (binaryRegSeries R p) = (binaryRegCount n p : R) := by
  rw [binaryRegSeries_def, coeff_mk]

@[simp] theorem constantCoeff_binaryRegSeries {R : Type*} [CommSemiring R] (p : ℕ) :
    constantCoeff (binaryRegSeries R p) = if p = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_binaryRegSeries, binaryRegCount_zero_left]
  cases p <;> simp

/-- Base-change functoriality of `binaryRegSeries`. -/
theorem map_binaryRegSeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : ℕ) : (binaryRegSeries R p).map φ = binaryRegSeries S p := by ext n; simp

/-- Base case `R_0(z) = 1`: only the empty leaf tree has Horton–Strahler number `0`. -/
@[simp] theorem binaryRegSeries_zero (R : Type*) [CommSemiring R] : binaryRegSeries R 0 = 1 := by
  ext n; cases n with | zero => simp | succ n => simp [coeff_one]

/-- Every coefficient of `binaryRegSeries R p` below degree `2 ^ p - 1` vanishes. -/
theorem coeff_binaryRegSeries_eq_zero_of_lt {R : Type*} [CommSemiring R] {n p : ℕ}
    (h : n < 2 ^ p - 1) : coeff n (binaryRegSeries R p) = 0 := by
  rw [coeff_binaryRegSeries, binaryRegCount_eq_zero_of_lt h, Nat.cast_zero]

/-- Generating-function recurrence for `binaryRegSeries R (p + 1)`:
`R_{p+1}(z) = z * R_p(z) ^ 2 + 2 * z * R_{p+1}(z) * ∑ j < p + 1, R_j(z)`. -/
theorem binaryRegSeries_succ (R : Type*) [CommSemiring R] (p : ℕ) :
    binaryRegSeries R (p + 1) =
      X * binaryRegSeries R p ^ 2 +
        2 * X * binaryRegSeries R (p + 1) * ∑ j ∈ Finset.range (p + 1), binaryRegSeries R j := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_binaryRegSeries, binaryRegCount_succ_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    have h2 : (2 : R⟦X⟧) * X * binaryRegSeries R (p + 1) *
        ∑ j ∈ Finset.range (p + 1), binaryRegSeries R j =
        X * (2 * (binaryRegSeries R (p + 1) *
          ∑ j ∈ Finset.range (p + 1), binaryRegSeries R j)) := by ring
    rw [h2, coeff_succ_X_mul, coeff_succ_X_mul, show (2 : R⟦X⟧) = C 2 from rfl, coeff_C_mul,
      sq, coeff_mul, coeff_mul]
    simp only [map_sum, coeff_binaryRegSeries]

/-- Below degree `2 ^ (p + 1) - 1`, the coefficients of `∑ j < p + 1, R_j(z)` equal the Catalan
numbers. -/
theorem coeff_sum_range_binaryRegSeries_eq_catalan {R : Type*} [CommSemiring R] {n p : ℕ}
    (h : n + 1 < 2 ^ (p + 1)) :
    coeff n (∑ j ∈ Finset.range (p + 1), binaryRegSeries R j) = (catalan n : R) := by
  rw [map_sum]; simp_rw [coeff_binaryRegSeries]
  rw [← Nat.cast_sum, sum_binaryRegCount_eq_catalan_of_lt h]

/-- Below degree `2 ^ (p + 1) - 1`, `∑ j < p + 1, R_j(z)` agrees coefficientwise with
`catalanSeries`. -/
theorem coeff_sum_range_binaryRegSeries_eq_catalanSeries {R : Type*} [CommSemiring R] {n p : ℕ}
    (h : n + 1 < 2 ^ (p + 1)) :
    coeff n (∑ j ∈ Finset.range (p + 1), binaryRegSeries R j) =
      coeff n (catalanSeries.map (Nat.castRingHom R)) := by
  rw [coeff_sum_range_binaryRegSeries_eq_catalan h, coeff_map, catalanSeries_coeff, eq_natCast]

/-- The `(n + 1)`-truncation of `∑ j < p + 1, R_j(z)` equals that of `catalanSeries` whenever
`n + 1 < 2 ^ (p + 1)`. -/
theorem trunc_sum_range_binaryRegSeries_eq_catalanSeries {R : Type*} [CommSemiring R] {n p : ℕ}
    (h : n + 1 < 2 ^ (p + 1)) :
    trunc (n + 1) (∑ j ∈ Finset.range (p + 1), binaryRegSeries R j) =
      trunc (n + 1) (catalanSeries.map (Nat.castRingHom R)) := by
  ext k; simp only [coeff_trunc]
  split_ifs with hk
  · exact coeff_sum_range_binaryRegSeries_eq_catalanSeries (lt_of_le_of_lt (by omega) h)
  · rfl

/-! ### Units, auxiliary telescoping identity, and explicit solution under `z = u / (1 + u)^2` -/

/-- If `constantCoeff u = 0`, then `1 + u` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_add_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) : IsUnit (1 + u) :=
  isUnit_iff_constantCoeff.mpr (by simp [hu])

/-- If `constantCoeff u = 0` and `0 < k`, then `1 - u ^ k` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_pow_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) {k : ℕ} (hk : 0 < k) : IsUnit (1 - u ^ k) :=
  isUnit_iff_constantCoeff.mpr (by simp [hu, hk.ne'])

/-- If `constantCoeff u = 0` and `0 < k`, then `1 + u ^ k` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_add_pow_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) {k : ℕ} (hk : 0 < k) : IsUnit (1 + u ^ k) :=
  isUnit_iff_constantCoeff.mpr (by simp [hu, hk.ne'])

private lemma ring_inverse_eq_mul_of_mul_eq {A : Type*} [CommRing A] {a b c : A}
    (ha : IsUnit a) (hc : IsUnit c) (h : a * b = c) :
    Ring.inverse a = b * Ring.inverse c := by
  calc
    Ring.inverse a = Ring.inverse a * (c * Ring.inverse c) := by
      rw [Ring.mul_inverse_cancel c hc, mul_one]
    _ = (Ring.inverse a * a) * (b * Ring.inverse c) := by rw [← h]; ring
    _ = b * Ring.inverse c := by rw [Ring.inverse_mul_cancel a ha, one_mul]

/-- Auxiliary telescoping identity (Section 2 of the source paper):
`∑ j ∈ Finset.range p, u ^ (2 ^ j) * Ring.inverse (1 - u ^ (2 ^ (j + 1))) =`
`u * Ring.inverse (1 - u) - u ^ (2 ^ p) * Ring.inverse (1 - u ^ (2 ^ p))`. -/
theorem sum_range_pow_two_mul_inv_one_sub_pow_two_succ {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) (p : ℕ) :
    ∑ j ∈ Finset.range p, u ^ (2 ^ j) * Ring.inverse (1 - u ^ (2 ^ (j + 1))) =
      u * Ring.inverse (1 - u) - u ^ (2 ^ p) * Ring.inverse (1 - u ^ (2 ^ p)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos p)
    have h2 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos (p + 1))
    have hpow : (u ^ (2 ^ p)) ^ 2 = u ^ (2 ^ (p + 1)) := by
      rw [← pow_mul, mul_comm (2 ^ p) 2, ← pow_succ']
    have hinv : Ring.inverse (1 - u ^ (2 ^ p)) =
        (1 + u ^ (2 ^ p)) * Ring.inverse (1 - u ^ (2 ^ (p + 1))) :=
      ring_inverse_eq_mul_of_mul_eq h1 h2 (by rw [← hpow]; ring)
    rw [hinv, ← hpow]; ring

/-- The canonical substitution parameter `u = X * catalanSeries ^ 2` solving `z = u / (1 + u) ^ 2`
for planar binary trees. -/
noncomputable def binaryRegParam (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  X * catalanSeries.map (Nat.castRingHom R) ^ 2

/-- Definitional expansion of `binaryRegParam`. -/
theorem binaryRegParam_def (R : Type*) [CommSemiring R] :
    binaryRegParam R = X * catalanSeries.map (Nat.castRingHom R) ^ 2 := by rfl

@[simp, grind =] theorem constantCoeff_binaryRegParam (R : Type*) [CommSemiring R] :
    constantCoeff (binaryRegParam R) = 0 := by simp [binaryRegParam_def]

/-- `1 + binaryRegParam R` equals the Catalan generating series over `R`. -/
theorem one_add_binaryRegParam (R : Type*) [CommSemiring R] :
    1 + binaryRegParam R = catalanSeries.map (Nat.castRingHom R) := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at h
  rw [binaryRegParam_def, add_comm, mul_comm X]; exact h

/-- `binaryRegParam R` satisfies the quadratic fixed-point equation `u = X * (1 + u) ^ 2`. -/
theorem binaryRegParam_eq_X_mul_one_add_sq (R : Type*) [CommSemiring R] :
    binaryRegParam R = X * (1 + binaryRegParam R) ^ 2 := by
  rw [one_add_binaryRegParam, binaryRegParam_def]

/-- Over a commutative ring `R`, `binaryRegParam R = catalanSeries - 1`. -/
theorem binaryRegParam_eq_catalanSeries_sub_one (R : Type*) [CommRing R] :
    binaryRegParam R = catalanSeries.map (Nat.castRingHom R) - 1 :=
  eq_sub_iff_add_eq'.mpr (one_add_binaryRegParam R)

/-- `1 + binaryRegParam R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_add_binaryRegParam (R : Type*) [CommRing R] :
    IsUnit (1 + binaryRegParam R) :=
  isUnit_one_add_of_constantCoeff_eq_zero (constantCoeff_binaryRegParam R)

/-- The canonical substitution identity `X = u * (Ring.inverse (1 + u)) ^ 2` for
`u = binaryRegParam R`. -/
theorem X_eq_binaryRegParam_mul_inv_one_add_sq (R : Type*) [CommRing R] :
    (X : R⟦X⟧) = binaryRegParam R * Ring.inverse (1 + binaryRegParam R) ^ 2 := by
  have hu := isUnit_one_add_binaryRegParam R
  calc
    (X : R⟦X⟧) = X * ((1 + binaryRegParam R) * Ring.inverse (1 + binaryRegParam R)) ^ 2 := by
      rw [Ring.mul_inverse_cancel _ hu, one_pow, mul_one]
    _ = (X * (1 + binaryRegParam R) ^ 2) * Ring.inverse (1 + binaryRegParam R) ^ 2 := by ring
    _ = binaryRegParam R * Ring.inverse (1 + binaryRegParam R) ^ 2 := by
      rw [← binaryRegParam_eq_X_mul_one_add_sq R]

/-- Uniqueness of the substitution parameter: any `u : R⟦X⟧` with `constantCoeff u = 0` solving
`u = X * (1 + u) ^ 2` equals `binaryRegParam R`. -/
theorem eq_binaryRegParam_of_eq_X_mul_one_add_sq {R : Type*} [CommSemiring R] {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0) (hu : u = X * (1 + u) ^ 2) : u = binaryRegParam R := by
  have h1u : 1 + u = catalanSeries.map (Nat.castRingHom R) := by
    ext n
    induction n using Nat.strong_induction_on with | _ n ih =>
    cases n with
    | zero => simp [hu0]
    | succ n =>
      have hv : coeff (n + 1) (1 + u) = coeff (n + 1) (1 + X * (1 + u) ^ 2) :=
        congrArg (coeff (n + 1)) (by rw [← hu])
      rw [hv, map_add, coeff_one, ite_eq_right n.succ_ne_zero, zero_add, coeff_succ_X_mul, sq,
        coeff_mul, coeff_map, catalanSeries_coeff, eq_natCast,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      have hsublt : n - k < n + 1 := by omega
      rw [ih k hklt, ih (n - k) hsublt, coeff_map, coeff_map, catalanSeries_coeff,
        catalanSeries_coeff, eq_natCast, eq_natCast, Nat.cast_mul]
  rw [hu, h1u, binaryRegParam_def]

/-- Characterization of `binaryRegParam R` via `X = u * Ring.inverse (1 + u) ^ 2`. -/
theorem eq_binaryRegParam_of_X_eq_mul_inv {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0) (hX : (X : R⟦X⟧) = u * Ring.inverse (1 + u) ^ 2) :
    u = binaryRegParam R := by
  have hunit := isUnit_one_add_of_constantCoeff_eq_zero hu0
  refine eq_binaryRegParam_of_eq_X_mul_one_add_sq hu0 ?_
  calc
    u = u * (Ring.inverse (1 + u) * (1 + u)) ^ 2 := by
      rw [Ring.inverse_mul_cancel _ hunit, one_pow, mul_one]
    _ = (u * Ring.inverse (1 + u) ^ 2) * (1 + u) ^ 2 := by ring
    _ = X * (1 + u) ^ 2 := by rw [← hX]

/-- General uniqueness theorem for the Horton–Strahler generating-function recurrence under the
substitution `z = u * Ring.inverse (1 + u) ^ 2` (with `constantCoeff u = 0`). -/
theorem hortonStrahler_rec_unique_of_eq_mul_inv {R : Type*} [CommRing R] {z u : R⟦X⟧}
    (hu : constantCoeff u = 0) (hz : z = u * Ring.inverse (1 + u) ^ 2)
    (rSeq : ℕ → R⟦X⟧) (hr0 : rSeq 0 = 1)
    (hrsucc : ∀ p, rSeq (p + 1) =
      z * rSeq p ^ 2 + 2 * z * rSeq (p + 1) * ∑ j ∈ Finset.range (p + 1), rSeq j)
    (p : ℕ) :
    rSeq p = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1))) := by
  induction p using Nat.strong_induction_on with | _ p ih =>
  cases p with
  | zero =>
    have h2 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (k := 2) (by omega)
    simp only [hr0, pow_zero, Nat.sub_self, mul_one, zero_add, pow_one]
    exact (Ring.mul_inverse_cancel _ h2).symm
  | succ p =>
    have h1u := isUnit_one_add_of_constantCoeff_eq_zero hu
    have h1subu : IsUnit (1 - u) :=
      by simpa using isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (k := 1) (by omega)
    have h1subu2 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (k := 2) (by omega)
    set a : R⟦X⟧ := u ^ (2 ^ (p + 1))
    have ha_sub := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos (p + 1))
    have ha_sq := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos (p + 2))
    have ha2_eq : 1 - a ^ 2 = 1 - u ^ (2 ^ (p + 2)) := by
      dsimp [a]; rw [← pow_mul, mul_comm (2 ^ (p + 1)) 2, ← pow_succ']
    have hzu : z * (1 + u) ^ 2 = u := by
      rw [hz, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ h1u, one_pow, mul_one]
    have hsum_terms : ∀ j ∈ Finset.range (p + 1), (1 + u) * (z * rSeq j) =
        (1 - u) * (u ^ (2 ^ j) * Ring.inverse (1 - u ^ (2 ^ (j + 1)))) := fun j hj ↦ by
      rw [ih j (Finset.mem_range.mp hj)]
      have hpow_j : u * u ^ (2 ^ j - 1) = u ^ (2 ^ j) := by
        rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [show (1 + u) * (z * ((1 - u ^ 2) * u ^ (2 ^ j - 1) *
          Ring.inverse (1 - u ^ (2 ^ (j + 1))))) =
          (z * (1 + u) ^ 2) * (1 - u) * u ^ (2 ^ j - 1) *
            Ring.inverse (1 - u ^ (2 ^ (j + 1))) from by ring, hzu]
      rw [show u * (1 - u) * u ^ (2 ^ j - 1) * Ring.inverse (1 - u ^ (2 ^ (j + 1))) =
          (1 - u) * ((u * u ^ (2 ^ j - 1)) * Ring.inverse (1 - u ^ (2 ^ (j + 1)))) from by ring,
        hpow_j]
    have hsum_eq : (1 + u) * (z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
        (1 - u) * (u * Ring.inverse (1 - u) - a * Ring.inverse (1 - a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl hsum_terms, ← Finset.mul_sum,
        sum_range_pow_two_mul_inv_one_sub_pow_two_succ hu (p + 1)]
    have hD_eq : (1 + u) * (1 - a) * (1 - 2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
        (1 - u) * (1 + a) := by
      have h1 : (1 + u) * (1 - a) * (z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
          u * (1 - a) - (1 - u) * a := by
        rw [mul_right_comm (1 + u) (1 - a), hsum_eq,
          show (1 - u) * (u * Ring.inverse (1 - u) - a * Ring.inverse (1 - a)) * (1 - a) =
            u * (1 - a) * ((1 - u) * Ring.inverse (1 - u)) -
              (1 - u) * a * ((1 - a) * Ring.inverse (1 - a)) from by ring,
          Ring.mul_inverse_cancel _ h1subu, Ring.mul_inverse_cancel _ ha_sub]
        ring
      rw [mul_sub, mul_one, show (1 + u) * (1 - a) * (2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
          2 * ((1 + u) * (1 - a) * (z * ∑ j ∈ Finset.range (p + 1), rSeq j)) from by ring, h1]
      ring
    have hrec_mul : rSeq (p + 1) * (1 - 2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
        z * rSeq p ^ 2 := by
      rw [mul_sub, mul_one, show rSeq (p + 1) * (2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j) =
          2 * z * rSeq (p + 1) * ∑ j ∈ Finset.range (p + 1), rSeq j from by ring]
      exact sub_eq_iff_eq_add.mpr (hrsucc p)
    have hpow_step : u * (u ^ (2 ^ p - 1)) ^ 2 = u ^ (2 ^ (p + 1) - 1) := by
      have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      rw [← pow_mul, ← pow_succ']; congr 1; rw [pow_succ']; omega
    have har : (1 - a) * rSeq p = (1 - u ^ 2) * u ^ (2 ^ p - 1) := by
      rw [ih p (Nat.lt_succ_self p),
        show (1 - a) * ((1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - a)) =
          (1 - u ^ 2) * u ^ (2 ^ p - 1) * ((1 - a) * Ring.inverse (1 - a)) from by ring,
        Ring.mul_inverse_cancel _ ha_sub, mul_one]
    have hmul_eq : rSeq (p + 1) * (1 - u ^ 2) * (1 - u ^ (2 ^ (p + 2))) =
        (1 - u ^ 2) ^ 2 * u ^ (2 ^ (p + 1) - 1) := by
      rw [← ha2_eq, show rSeq (p + 1) * (1 - u ^ 2) * (1 - a ^ 2) =
          (1 + u) * (1 - a) * rSeq (p + 1) * ((1 - u) * (1 + a)) from by ring, ← hD_eq,
        show (1 + u) * (1 - a) * rSeq (p + 1) *
            ((1 + u) * (1 - a) * (1 - 2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j)) =
          (1 + u) ^ 2 * (1 - a) ^ 2 *
            (rSeq (p + 1) * (1 - 2 * z * ∑ j ∈ Finset.range (p + 1), rSeq j)) from by ring,
        hrec_mul, show (1 + u) ^ 2 * (1 - a) ^ 2 * (z * rSeq p ^ 2) =
          (z * (1 + u) ^ 2) * ((1 - a) * rSeq p) ^ 2 from by ring,
        hzu, har, show u * ((1 - u ^ 2) * u ^ (2 ^ p - 1)) ^ 2 =
          (1 - u ^ 2) ^ 2 * (u * (u ^ (2 ^ p - 1)) ^ 2) from by ring, hpow_step]
    have hcancel : rSeq (p + 1) * (1 - u ^ (2 ^ (p + 2))) =
        (1 - u ^ 2) * u ^ (2 ^ (p + 1) - 1) := h1subu2.mul_left_cancel <| by
      rw [← mul_assoc, mul_comm (1 - u ^ 2) (rSeq (p + 1)), hmul_eq]; ring
    rw [← hcancel, mul_assoc, Ring.mul_inverse_cancel _ ha_sq, mul_one]

/-- Uniqueness of solutions to the binary-tree Horton–Strahler generating-function recurrence
whenever `(X : R⟦X⟧) = u * Ring.inverse (1 + u) ^ 2` with `constantCoeff u = 0`. -/
theorem hortonStrahler_rec_unique {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) (hX : (X : R⟦X⟧) = u * Ring.inverse (1 + u) ^ 2)
    (rSeq : ℕ → R⟦X⟧) (hr0 : rSeq 0 = 1)
    (hrsucc : ∀ p, rSeq (p + 1) =
      X * rSeq p ^ 2 + 2 * X * rSeq (p + 1) * ∑ j ∈ Finset.range (p + 1), rSeq j)
    (p : ℕ) :
    rSeq p = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1))) :=
  hortonStrahler_rec_unique_of_eq_mul_inv hu hX rSeq hr0 hrsucc p

/-- Explicit closed-form solution for `binaryRegSeries R p` over any commutative ring `R`,
in terms of `u = binaryRegParam R`:
`R_p(z) = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1)))`. -/
theorem binaryRegSeries_eq_explicit (R : Type*) [CommRing R] (p : ℕ) :
    binaryRegSeries R p =
      (1 - binaryRegParam R ^ 2) * binaryRegParam R ^ (2 ^ p - 1) *
        Ring.inverse (1 - binaryRegParam R ^ (2 ^ (p + 1))) :=
  hortonStrahler_rec_unique (constantCoeff_binaryRegParam R)
    (X_eq_binaryRegParam_mul_inv_one_add_sq R) (binaryRegSeries R)
    (binaryRegSeries_zero R) (binaryRegSeries_succ R) p

/-- Explicit formula for `binaryRegSeries R p` for any parameter `u : R⟦X⟧` satisfying
`constantCoeff u = 0` and `u = X * (1 + u) ^ 2`. -/
theorem binaryRegSeries_eq_of_eq_X_mul_one_add_sq {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0) (hu : u = X * (1 + u) ^ 2) (p : ℕ) :
    binaryRegSeries R p =
      (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1))) := by
  rw [eq_binaryRegParam_of_eq_X_mul_one_add_sq hu0 hu]; exact binaryRegSeries_eq_explicit R p

/-- Explicit formula for `binaryRegSeries R p` for any parameter `u : R⟦X⟧` satisfying
`constantCoeff u = 0` and `(X : R⟦X⟧) = u * Ring.inverse (1 + u) ^ 2`. -/
theorem binaryRegSeries_eq_of_X_eq_mul_inv {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0) (hX : (X : R⟦X⟧) = u * Ring.inverse (1 + u) ^ 2) (p : ℕ) :
    binaryRegSeries R p =
      (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1))) := by
  rw [eq_binaryRegParam_of_X_eq_mul_inv hu0 hX]; exact binaryRegSeries_eq_explicit R p

/-! ### Concrete verification witnesses -/

/-- The Section 2 example tree contributes to `binaryRegCount 6 2`. -/
theorem sectionTwoExampleTree_mem_filter :
    sectionTwoExampleTree ∈
      (treesOfNumNodesEq 6).filter fun t ↦ hortonStrahler t = 2 := by
  simp [numNodes_sectionTwoExampleTree, hortonStrahler_sectionTwoExampleTree]

/-- In particular, `binaryRegCount 6 2` is positive. -/
theorem binaryRegCount_six_two_pos : 0 < binaryRegCount 6 2 := by
  rw [binaryRegCount_def]
  exact Finset.card_pos.mpr ⟨sectionTwoExampleTree, sectionTwoExampleTree_mem_filter⟩

/-- Over `ℤ`, the degree-`3` coefficient of `binaryRegSeries ℤ 2` is `1`. -/
theorem coeff_three_binaryRegSeries_two : coeff 3 (binaryRegSeries ℤ 2) = 1 := by
  simp [binaryRegCount_three_two]

end Papers.arxiv_2106_14782
