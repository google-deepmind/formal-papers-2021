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

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2106_14782.UnaryBinaryHex

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Horton–Strahler Numbers and Trinomial Enumerations for Weighted Unary-Binary Trees

Formalization of the Horton–Strahler register enumerations, generalized trinomial formulas, tail
generating series $S_p(z)$, and total-register dyadic valuation identity from Section 3 of Helmut
Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782`), under standard Lean axioms:
1. Extension of the Horton–Strahler number `ubHortonStrahler` to `UnaryBinaryTree α` via
   $\mathsf{reg}(\mathrm{unary}(t)) = \mathsf{reg}(t)$, level counts `ubRegCount a n p`, generating
   series `ubRegSeries R a p`, recurrence
   $R_p(z) = z R_{p-1}(z)^2 + 2 z R_p(z) \sum_{j < p} R_j(z) + a z R_p(z)$, and explicit closed
   form $R_p(z) = \frac{1 - u^2}{u} \frac{u^{2^p}}{1 - u^{2^{p+1}}}$ under
   $z = u / (1 + (a + 2) u + u^2)$.
2. Generalized trinomial coefficients `genTrinomial` and `genTrinomialInt`, the `a = 2` binomial
   specialization, palindromic symmetry, the exact Lagrange coefficient formula for
   `unaryBinaryCount a n` (`[u^n](1 - u)(1 + u)^2(1 + (a+2)u + u^2)^{n-1}`), and a counterexample
   showing that the literal `[u^{n+1}]` formula in Section 3 evaluates to `-unaryBinaryCount a n`.
3. Tail counts `ubTailCount a n p`, tail series `ubTailSeries R a p` ($S_p(z) = \sum_{j \ge p}
   R_j(z) = \frac{1 - u^2}{u} \frac{u^{2^p}}{1 - u^{2^p}}$), Lagrange coefficient extraction for
   $[z^n] S_p(z)$, and the total Horton–Strahler generating function identity
   $\sum_{p \ge 1} p R_p(z) = \sum_{p \ge 1} S_p(z) = \frac{1 - u^2}{u} \sum_{m \ge 1} v_2(m) u^m$.

## Main declarations

* `Papers.arxiv_2106_14782.ubHortonStrahler`,
  `Papers.arxiv_2106_14782.ubRegCount`,
  `Papers.arxiv_2106_14782.ubRegSeries`,
  `Papers.arxiv_2106_14782.ubRegSeries_succ`,
  `Papers.arxiv_2106_14782.ubRegSeries_eq_explicit`.
* `Papers.arxiv_2106_14782.genTrinomial`,
  `Papers.arxiv_2106_14782.genTrinomialInt`,
  `Papers.arxiv_2106_14782.unaryBinaryCount_eq_genTrinomialInt`,
  `Papers.arxiv_2106_14782.prodingerLine510Formula`,
  `Papers.arxiv_2106_14782.prodingerLine510Formula_eq_neg_unaryBinaryCount`.
* `Papers.arxiv_2106_14782.ubTailCount`,
  `Papers.arxiv_2106_14782.ubTailSeries`,
  `Papers.arxiv_2106_14782.ubTailSeries_eq_explicit`,
  `Papers.arxiv_2106_14782.ubTotalRegister`,
  `Papers.arxiv_2106_14782.ubTotalRegisterSeries`,
  `Papers.arxiv_2106_14782.ubTotalRegisterSeries_eq_dyadic`.

## Source correspondence

Anchored to Section 3 of `main.tex` (lines 337–397, 497–523,
549–555):
* Horton–Strahler numbers on unary-binary trees and $R_p(z)$ (lines 337–397):
  `ubHortonStrahler`, `ubRegSeries_zero`, `ubRegSeries_succ`, `ubRegSeries_eq_explicit`.
* Generalized trinomial coefficients and $[z^n](1 + u)$ (lines 497–512):
  `genTrinomial`, `genTrinomial_two`, `unaryBinaryCount_eq_genTrinomialInt`,
  `prodingerLine510Formula_eq_neg_unaryBinaryCount`.
* Tail generating series $S_p(z)$ and total register dyadic series (lines 513–522, 549–555):
  `ubTailSeries_eq_explicit`, `coeff_ubTailSeries_eq_sum_lagrange`,
  `ubTotalRegisterSeries_eq_dyadic`.

## Formalization Notes

* Section 3, lines 509–511: After substituting $z = u / (1 + (a + 2) u + u^2)$ in
  $\frac{1}{2 \pi i} \oint \frac{dz}{z^{n+1}} (1 + u)$, the differential
  $dz = \frac{1 - u^2}{(1 + (a + 2) u + u^2)^2}\, du$ yields the coefficient of $u^n$ (from
  $du / u^{n+1}$), namely $[u^n](1 - u)(1 + u)^2(1 + (a + 2) u + u^2)^{n-1}$, whereas line 509
  writes $[u^{n+1}]$. Because $(1 - u)(1 + u)^2$ is anti-palindromic of degree $3$ and
  $(1 + (a + 2) u + u^2)^{n-1}$ is palindromic of degree $2n - 2$, the literal four-term expression
  on lines 510–511 equals $-\mathrm{unaryBinaryCount}(a, n) < 0$ for all $a \ge 0$ and $n \ge 1$
  (`prodingerLine510Formula_eq_neg_unaryBinaryCount`, `prodingerLine510Formula_neg`). The sharp
  formula with indices $(n, n - 1, n - 2, n - 3)$ is proved in
  `unaryBinaryCount_eq_genTrinomialInt`.
-/

public section

namespace Papers.arxiv_2106_14782

open BinaryTree Finset PowerSeries

/-! ### Horton–Strahler register numbers on weighted unary-binary trees -/

private def rawUBHortonStrahler {α : Type*} : RawUnaryBinaryTree α → ℕ
  | .nil => 0
  | .unary _ child => rawUBHortonStrahler child
  | .bin l r =>
    if rawUBHortonStrahler l = rawUBHortonStrahler r then rawUBHortonStrahler l + 1
    else max (rawUBHortonStrahler l) (rawUBHortonStrahler r)

/-- Horton–Strahler register number `ubHortonStrahler t` of a weighted unary-binary tree
`t : UnaryBinaryTree α`: `.nil` has value `0`, unary nodes preserve the child's register number,
and binary nodes apply the standard Horton–Strahler rule. -/
def ubHortonStrahler {α : Type*} (t : UnaryBinaryTree α) : ℕ :=
  rawUBHortonStrahler t.raw

@[simp, grind =] theorem ubHortonStrahler_nil {α : Type*} :
    ubHortonStrahler (UnaryBinaryTree.nil : UnaryBinaryTree α) = 0 := by rfl

@[simp, grind =] theorem ubHortonStrahler_unary {α : Type*} (c : α) (t : UnaryBinaryTree α)
    (ht : t ≠ .nil) : ubHortonStrahler (.unary c t ht) = ubHortonStrahler t := by rfl

@[simp, grind =] theorem ubHortonStrahler_bin {α : Type*} (l r : UnaryBinaryTree α) :
    ubHortonStrahler (.bin l r) =
      if ubHortonStrahler l = ubHortonStrahler r then ubHortonStrahler l + 1
      else max (ubHortonStrahler l) (ubHortonStrahler r) := by rfl

@[simp, grind =] theorem ubHortonStrahler_eq_zero_iff {α : Type*} {t : UnaryBinaryTree α} :
    ubHortonStrahler t = 0 ↔ t = .nil := by
  induction t using UnaryBinaryTree.recOn' with
  | nil => simp
  | unary c child hne ih =>
    simp only [ubHortonStrahler_unary, UnaryBinaryTree.unary_ne_nil, iff_false]
    exact fun h ↦ hne (ih.mp h)
  | bin l r _ _ =>
    simp only [ubHortonStrahler_bin, UnaryBinaryTree.bin_ne_nil, iff_false]
    intro h; split_ifs at h; omega

/-- Every weighted unary-binary tree `t` satisfies `2 ^ ubHortonStrahler t ≤ t.numNodes + 1`. -/
theorem two_pow_ubHortonStrahler_le_numNodes_add_one {α : Type*} (t : UnaryBinaryTree α) :
    2 ^ ubHortonStrahler t ≤ t.numNodes + 1 := by
  induction t using UnaryBinaryTree.recOn' with
  | nil => simp
  | unary c child hne ih =>
    rw [ubHortonStrahler_unary, UnaryBinaryTree.numNodes_unary]; omega
  | bin l r ihl ihr =>
    rw [ubHortonStrahler_bin, UnaryBinaryTree.numNodes_bin]
    split_ifs with heq
    · rw [pow_succ, mul_two]
      have hrl : 2 ^ ubHortonStrahler r ≤ r.numNodes + 1 := ihr
      rw [← heq] at hrl; omega
    · have hmax : 2 ^ max (ubHortonStrahler l) (ubHortonStrahler r) =
          max (2 ^ ubHortonStrahler l) (2 ^ ubHortonStrahler r) := by
        rcases le_total (ubHortonStrahler l) (ubHortonStrahler r) with h | h
        · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right (by omega) h)]
        · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right (by omega) h)]
      rw [hmax, max_le_iff]; exact ⟨by omega, by omega⟩

/-- `ubHortonStrahler t` never exceeds `t.numNodes`. -/
theorem ubHortonStrahler_le_numNodes {α : Type*} (t : UnaryBinaryTree α) :
    ubHortonStrahler t ≤ t.numNodes := by
  have h1 : ubHortonStrahler t < 2 ^ ubHortonStrahler t := Nat.lt_two_pow_self
  have h2 := two_pow_ubHortonStrahler_le_numNodes_add_one t
  omega

/-- Binary root-grafting criterion for `ubHortonStrahler (.bin l r) = p + 1`. -/
theorem ubHortonStrahler_bin_eq_succ_iff {α : Type*} {l r : UnaryBinaryTree α} {p : ℕ} :
    ubHortonStrahler (.bin l r) = p + 1 ↔
      (ubHortonStrahler l = p ∧ ubHortonStrahler r = p) ∨
        (ubHortonStrahler l = p + 1 ∧ ubHortonStrahler r < p + 1) ∨
        (ubHortonStrahler l < p + 1 ∧ ubHortonStrahler r = p + 1) := by
  rw [ubHortonStrahler_bin]; split_ifs with heq <;> omega

/-! ### Exact enumeration and generating series $R_p(z)$ -/

/-- Number of `a`-weighted unary-binary trees with `n` internal nodes and Horton–Strahler number
`p`. -/
def ubRegCount (a n p : ℕ) : ℕ :=
  #{t ∈ ubTreesOfNumNodesEq a n | ubHortonStrahler t = p}

/-- Definitional expansion of `ubRegCount`. -/
theorem ubRegCount_def (a n p : ℕ) :
    ubRegCount a n p = #{t ∈ ubTreesOfNumNodesEq a n | ubHortonStrahler t = p} := by rfl

@[simp] theorem ubRegCount_zero_nodes (a p : ℕ) :
    ubRegCount a 0 p = if p = 0 then 1 else 0 := by
  cases p with
  | zero =>
    rw [ubRegCount_def, ubTreesOfNumNodesEq_zero, Finset.filter_true_of_mem (by simp),
      Finset.card_singleton]
    simp
  | succ p =>
    simp [ubRegCount_def]

@[simp] theorem ubRegCount_succ_zero (a n : ℕ) : ubRegCount a (n + 1) 0 = 0 := by
  rw [ubRegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h0
  rw [mem_ubTreesOfNumNodesEq] at ht
  rw [ubHortonStrahler_eq_zero_iff] at h0
  subst h0; simp at ht

/-- `ubRegCount a n p = 0` whenever `n + 1 < 2 ^ p`. -/
theorem ubRegCount_eq_zero_of_lt {a n p : ℕ} (h : n + 1 < 2 ^ p) : ubRegCount a n p = 0 := by
  rw [ubRegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hp
  rw [mem_ubTreesOfNumNodesEq] at ht
  have hpow := two_pow_ubHortonStrahler_le_numNodes_add_one t
  rw [ht, hp] at hpow; omega

/-- Fiberwise sum identity over `p < m` whenever `n + 1 < 2 ^ m`. -/
theorem sum_ubRegCount_eq_unaryBinaryCount_of_lt {a n m : ℕ} (h : n + 1 < 2 ^ m) :
    ∑ p ∈ Finset.range m, ubRegCount a n p = unaryBinaryCount a n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := ubHortonStrahler)
    (s := ubTreesOfNumNodesEq a n) (t := Finset.range m) fun t ht ↦ by
      rw [Finset.mem_coe, mem_ubTreesOfNumNodesEq] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      have hpow := two_pow_ubHortonStrahler_le_numNodes_add_one t
      rw [ht] at hpow
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow h)
  rw [← unaryBinaryCount_def] at hfib
  simpa [ubRegCount_def] using hfib.symm

/-- Summing `ubRegCount a n p` over `p < n + 2` recovers `unaryBinaryCount a n`. -/
theorem sum_ubRegCount_eq_unaryBinaryCount (a n : ℕ) :
    ∑ p ∈ Finset.range (n + 2), ubRegCount a n p = unaryBinaryCount a n := by
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact sum_ubRegCount_eq_unaryBinaryCount_of_lt (by omega)

private def ubBinEmbR (a : ℕ) :
    UnaryBinaryTree (Fin a) × UnaryBinaryTree (Fin a) ↪ UnaryBinaryTree (Fin a) where
  toFun x := .bin x.1 x.2
  inj' := fun _ _ h ↦ Prod.ext (UnaryBinaryTree.bin_inj h).1 (UnaryBinaryTree.bin_inj h).2

private lemma ubBinEmbR_apply {a : ℕ} (x : UnaryBinaryTree (Fin a) × UnaryBinaryTree (Fin a)) :
    ubBinEmbR a x = .bin x.1 x.2 := rfl

private lemma sub_ne_nil_R {a n : ℕ} (hn : n ≠ 0) (x : ubTreesOfNumNodesEq a n) :
    x.1 ≠ UnaryBinaryTree.nil := by
  intro hnil
  have hm := mem_ubTreesOfNumNodesEq.mp x.2
  rw [hnil, UnaryBinaryTree.numNodes_nil] at hm
  exact hn hm.symm

private def ubUnaryEmbR {a n : ℕ} (hn : n ≠ 0) :
    Fin a × (ubTreesOfNumNodesEq a n) ↪ UnaryBinaryTree (Fin a) where
  toFun x := .unary x.1 x.2.1 (sub_ne_nil_R hn x.2)
  inj' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    obtain ⟨hc, ht⟩ := UnaryBinaryTree.unary_inj h
    exact Prod.ext hc (Subtype.ext ht)

private lemma ubUnaryEmbR_apply {a n : ℕ} (hn : n ≠ 0) (x : Fin a × (ubTreesOfNumNodesEq a n)) :
    ubUnaryEmbR hn x = .unary x.1 x.2.1 (sub_ne_nil_R hn x.2) := rfl

private lemma card_filter_ub_antidiag (a n : ℕ) (Q₁ Q₂ : UnaryBinaryTree (Fin a) → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂] :
    #(((Finset.antidiagonal n).biUnion fun ij ↦
        ubTreesOfNumNodesEq a ij.1 ×ˢ ubTreesOfNumNodesEq a ij.2).filter
          fun x ↦ Q₁ x.1 ∧ Q₂ x.2) =
      ∑ ij ∈ Finset.antidiagonal n,
        #{l ∈ ubTreesOfNumNodesEq a ij.1 | Q₁ l} * #{r ∈ ubTreesOfNumNodesEq a ij.2 | Q₂ r} := by
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.filter_product, Finset.card_product]
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    rw [Function.onFun_apply, Finset.disjoint_left]
    rintro ⟨l, r⟩ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_product, mem_ubTreesOfNumNodesEq] at h₁ h₂
    exact hne (Prod.ext (h₁.1.1.symm.trans h₂.1.1) (h₁.1.2.symm.trans h₂.1.2))

/-- Recursive decomposition of `ubRegCount a (n + 1) (p + 1)` into unary-rooted and binary-rooted
trees of Horton–Strahler number `p + 1`. -/
theorem ubRegCount_succ_succ (a n p : ℕ) :
    ubRegCount a (n + 1) (p + 1) =
      a * ubRegCount a n (p + 1) +
        (∑ ij ∈ Finset.antidiagonal n, ubRegCount a ij.1 p * ubRegCount a ij.2 p +
          2 * ∑ ij ∈ Finset.antidiagonal n,
            ubRegCount a ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), ubRegCount a ij.2 j) := by
  classical
  let P : Finset (UnaryBinaryTree (Fin a) × UnaryBinaryTree (Fin a)) :=
    (Finset.antidiagonal n).biUnion fun ij ↦
      ubTreesOfNumNodesEq a ij.1 ×ˢ ubTreesOfNumNodesEq a ij.2
  let P₁ := P.filter fun x ↦ ubHortonStrahler x.1 = p ∧ ubHortonStrahler x.2 = p
  let P₂ := P.filter fun x ↦ ubHortonStrahler x.1 = p + 1 ∧ ubHortonStrahler x.2 < p + 1
  let P₃ := P.filter fun x ↦ ubHortonStrahler x.1 < p + 1 ∧ ubHortonStrahler x.2 = p + 1
  have hfilter : P.filter (fun x ↦ ubHortonStrahler (.bin x.1 x.2) = p + 1) = P₁ ∪ (P₂ ∪ P₃) := by
    ext x
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter, ubHortonStrahler_bin_eq_succ_iff]
    tauto
  have hdisj₂₃ : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun x h₂ h₃ ↦ by
    simp only [P₂, P₃, Finset.mem_filter] at h₂ h₃; omega
  have hdisj₁₂₃ : Disjoint P₁ (P₂ ∪ P₃) := Finset.disjoint_left.mpr fun x h₁ h₂₃ ↦ by
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter] at h₁ h₂₃
    rcases h₂₃ with h₂ | h₃ <;> omega
  have hlt_eq (m : ℕ) : #{t ∈ ubTreesOfNumNodesEq a m | ubHortonStrahler t < p + 1} =
      ∑ j ∈ Finset.range (p + 1), ubRegCount a m j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ubHortonStrahler)
      (s := (ubTreesOfNumNodesEq a m).filter fun t ↦ ubHortonStrahler t < p + 1)
      (t := Finset.range (p + 1)) fun t ht ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        rw [Finset.mem_coe, Finset.mem_range]; exact ht.2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ubRegCount_def]; congr 1; ext t; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨ht, _⟩, htj⟩ ↦ ⟨ht, htj⟩,
      fun ⟨ht, htj⟩ ↦ ⟨⟨ht, htj ▸ Finset.mem_range.mp hj⟩, htj⟩⟩
  have hP₁ : P₁.card =
      ∑ ij ∈ Finset.antidiagonal n, ubRegCount a ij.1 p * ubRegCount a ij.2 p := by
    simpa [P₁, P, ubRegCount_def] using
      card_filter_ub_antidiag a n
        (fun t ↦ ubHortonStrahler t = p) (fun t ↦ ubHortonStrahler t = p)
  have hP₂ : P₂.card = ∑ ij ∈ Finset.antidiagonal n,
      ubRegCount a ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), ubRegCount a ij.2 j := by
    have h2 := card_filter_ub_antidiag a n
      (fun t ↦ ubHortonStrahler t = p + 1) (fun t ↦ ubHortonStrahler t < p + 1)
    dsimp [P₂, P]
    rw [h2]; refine Finset.sum_congr rfl fun ij _ ↦ by rw [ubRegCount_def, hlt_eq]
  have hP₃ : P₃.card = ∑ ij ∈ Finset.antidiagonal n,
      ubRegCount a ij.1 (p + 1) * ∑ j ∈ Finset.range (p + 1), ubRegCount a ij.2 j := by
    have h3 := card_filter_ub_antidiag a n
      (fun t ↦ ubHortonStrahler t < p + 1) (fun t ↦ ubHortonStrahler t = p + 1)
    dsimp [P₃, P]
    rw [h3]
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun _ hij ↦ by simpa [Nat.add_comm] using hij)
      (fun _ hij ↦ by simpa [Nat.add_comm] using hij) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap, hlt_eq, ubRegCount_def, mul_comm]
  let binFiltered := (P.map (ubBinEmbR a)).filter fun t ↦ ubHortonStrahler t = p + 1
  have hbin_card : #binFiltered = P₁.card + P₂.card + P₃.card := by
    dsimp [binFiltered]
    rw [Finset.filter_map, Finset.card_map]
    change (P.filter fun x ↦ ubHortonStrahler (.bin x.1 x.2) = p + 1).card = _
    rw [hfilter, Finset.card_union_of_disjoint hdisj₁₂₃, Finset.card_union_of_disjoint hdisj₂₃]
    omega
  rcases eq_or_ne n 0 with rfl | hn0
  · have hu0 : ubRegCount a 0 (p + 1) = 0 := by simp
    have hset : {t ∈ ubTreesOfNumNodesEq a 1 | ubHortonStrahler t = p + 1} = binFiltered := by
      ext t
      simp only [Finset.mem_filter, mem_ubTreesOfNumNodesEq, binFiltered, P, Finset.mem_map,
        Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, ubBinEmbR_apply]
      constructor
      · rintro ⟨ht, hreg⟩
        induction t using UnaryBinaryTree.recOn' with
        | nil => simp at ht
        | unary c child hne _ =>
          simp only [UnaryBinaryTree.numNodes_unary, Nat.add_eq_right,
            UnaryBinaryTree.numNodes_eq_zero_iff] at ht
          exact absurd ht hne
        | bin l r _ _ =>
          simp only [UnaryBinaryTree.numNodes_bin, Nat.add_eq_right] at ht
          obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp ht
          exact ⟨⟨(l, r), ⟨(0, 0), rfl, hl, hr⟩, rfl⟩, hreg⟩
      · rintro ⟨⟨⟨l, r⟩, ⟨⟨i, j⟩, hij, hl, hr⟩, rfl⟩, hreg⟩
        exact ⟨by simp [hl, hr, hij], hreg⟩
    rw [ubRegCount_def, hset, hbin_card, hu0, mul_zero, zero_add, hP₁, hP₂, hP₃]; omega
  · let U := (((Finset.univ : Finset (Fin a)) ×ˢ
        (ubTreesOfNumNodesEq a n).attach).map (ubUnaryEmbR hn0)).filter
        fun t ↦ ubHortonStrahler t = p + 1
    have hU_card : #U = a * ubRegCount a n (p + 1) := by
      dsimp [U]
      rw [Finset.filter_map, Finset.card_map]
      have hpred : Finset.filter ((fun t ↦ ubHortonStrahler t = p + 1) ∘ ⇑(ubUnaryEmbR hn0))
          ((Finset.univ : Finset (Fin a)) ×ˢ (ubTreesOfNumNodesEq a n).attach) =
          (Finset.univ : Finset (Fin a)) ×ˢ
            ((ubTreesOfNumNodesEq a n).attach.filter
              fun y ↦ ubHortonStrahler y.1 = p + 1) := by
        ext ⟨c, y⟩
        simp [ubUnaryEmbR_apply]
      rw [hpred, Finset.card_product, Finset.card_univ, Fintype.card_fin, ubRegCount_def]
      congr 1
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp ht).2⟩, rfl⟩
    have hdisj : Disjoint U binFiltered := by
      rw [Finset.disjoint_left]
      rintro t ht₁ ht₂
      simp only [U, binFiltered, Finset.mem_filter, Finset.mem_map] at ht₁ ht₂
      rcases ht₁.1 with ⟨x, _, hx⟩; rcases ht₂.1 with ⟨y, _, hy⟩
      rw [ubUnaryEmbR_apply] at hx; rw [ubBinEmbR_apply] at hy
      exact UnaryBinaryTree.unary_ne_bin _ _ _ _ _ (hx.trans hy.symm)
    have hunion : {t ∈ ubTreesOfNumNodesEq a (n + 1) | ubHortonStrahler t = p + 1} =
        U ∪ binFiltered := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, mem_ubTreesOfNumNodesEq, U, binFiltered, P,
        Finset.mem_map, Finset.mem_product, Finset.mem_univ, Finset.mem_attach, true_and,
        Finset.mem_biUnion, Finset.mem_antidiagonal, ubUnaryEmbR_apply, ubBinEmbR_apply]
      constructor
      · rintro ⟨ht, hreg⟩
        induction t using UnaryBinaryTree.recOn' with
        | nil => simp at ht
        | unary c child hne _ =>
          simp only [UnaryBinaryTree.numNodes_unary, Nat.add_right_cancel_iff] at ht
          exact Or.inl ⟨⟨(c, ⟨child, mem_ubTreesOfNumNodesEq.mpr ht⟩), rfl⟩, hreg⟩
        | bin l r _ _ =>
          simp only [UnaryBinaryTree.numNodes_bin, Nat.add_right_cancel_iff] at ht
          exact Or.inr ⟨⟨(l, r), ⟨(l.numNodes, r.numNodes), ht, rfl, rfl⟩, rfl⟩, hreg⟩
      · rintro (⟨⟨⟨c, ⟨child, hmem⟩⟩, rfl⟩, hreg⟩ | ⟨⟨⟨l, r⟩, ⟨⟨i, j⟩, hij, hl, hr⟩, rfl⟩, hreg⟩)
        · exact ⟨by simp [mem_ubTreesOfNumNodesEq.mp hmem], hreg⟩
        · exact ⟨by simp [hl, hr, hij], hreg⟩
    rw [ubRegCount_def, hunion, Finset.card_union_of_disjoint hdisj, hU_card, hbin_card,
      hP₁, hP₂, hP₃]
    omega

/-- Generating series $R_p(z) = \sum_{n \ge 0} \mathrm{ubRegCount}(a, n, p)\, z^n$ in `R⟦X⟧` of
`a`-weighted unary-binary trees with Horton–Strahler number `p`. -/
noncomputable def ubRegSeries (R : Type*) [CommSemiring R] (a p : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ubRegCount a n p : R)

/-- Definitional expansion of `ubRegSeries`. -/
theorem ubRegSeries_def (R : Type*) [CommSemiring R] (a p : ℕ) :
    ubRegSeries R a p = PowerSeries.mk fun n ↦ (ubRegCount a n p : R) := by rfl

@[simp, grind =] theorem coeff_ubRegSeries {R : Type*} [CommSemiring R] (a p n : ℕ) :
    coeff n (ubRegSeries R a p) = (ubRegCount a n p : R) := by
  rw [ubRegSeries_def, coeff_mk]

/-- Base case `R_0(z) = 1`. -/
@[simp] theorem ubRegSeries_zero (R : Type*) [CommSemiring R] (a : ℕ) :
    ubRegSeries R a 0 = 1 := by
  ext n; cases n <;> simp [coeff_one]

@[simp] theorem constantCoeff_ubRegSeries_succ (R : Type*) [CommSemiring R] (a p : ℕ) :
    constantCoeff (ubRegSeries R a (p + 1)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_ubRegSeries]; simp

/-- Generating-function recurrence for `ubRegSeries` (Section 3, line 390):
`R_{p+1}(z) = z R_p(z)^2 + 2 z R_{p+1}(z) ∑_{j ≤ p} R_j(z) + a z R_{p+1}(z)`. -/
theorem ubRegSeries_succ (R : Type*) [CommSemiring R] (a p : ℕ) :
    ubRegSeries R a (p + 1) =
      X * ubRegSeries R a p ^ 2 +
        2 * X * ubRegSeries R a (p + 1) * (∑ j ∈ Finset.range (p + 1), ubRegSeries R a j) +
        (a : R⟦X⟧) * X * ubRegSeries R a (p + 1) := by
  ext n
  cases n with
  | zero =>
    have hlin : (a : R⟦X⟧) * X * ubRegSeries R a (p + 1) =
        X * (C (a : R) * ubRegSeries R a (p + 1)) := by
      rw [show (a : R⟦X⟧) = C (a : R) from rfl]; ring
    have hmid : 2 * X * ubRegSeries R a (p + 1) * (∑ j ∈ Finset.range (p + 1), ubRegSeries R a j) =
        X * (2 * ubRegSeries R a (p + 1) * ∑ j ∈ Finset.range (p + 1), ubRegSeries R a j) := by ring
    rw [map_add, map_add, hmid, hlin]
    simp
  | succ n =>
    have hlin : (a : R⟦X⟧) * X * ubRegSeries R a (p + 1) =
        X * (C (a : R) * ubRegSeries R a (p + 1)) := by
      rw [show (a : R⟦X⟧) = C (a : R) from rfl]; ring
    have hmid : 2 * X * ubRegSeries R a (p + 1) * (∑ j ∈ Finset.range (p + 1), ubRegSeries R a j) =
        X * ((C (2 : R)) * (ubRegSeries R a (p + 1) *
          ∑ j ∈ Finset.range (p + 1), ubRegSeries R a j)) := by
      rw [show (2 : R⟦X⟧) = C (2 : R) from rfl]; ring
    rw [map_add, map_add, hmid, hlin, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_C_mul, coeff_C_mul, sq, coeff_mul, coeff_mul, coeff_ubRegSeries, ubRegCount_succ_succ]
    simp only [coeff_ubRegSeries, map_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_ofNat]
    ring

/-- Explicit closed-form solution for `ubRegSeries R a p` (Section 3, line 394):
under `u = unaryBinaryParam R a` solving `z = u / (1 + (a + 2) u + u ^ 2)`,
`R_p(z) = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ (p + 1)))`. -/
theorem ubRegSeries_eq_explicit (R : Type*) [CommRing R] (a p : ℕ) :
    ubRegSeries R a p =
      (1 - unaryBinaryParam R a ^ 2) * unaryBinaryParam R a ^ (2 ^ p - 1) *
        Ring.inverse (1 - unaryBinaryParam R a ^ (2 ^ (p + 1))) := by
  set u := unaryBinaryParam R a
  have hu0 : constantCoeff u = 0 := constantCoeff_unaryBinaryParam R a
  have h1aX : IsUnit (1 - (a : R⟦X⟧) * X) := by
    refine isUnit_iff_constantCoeff.mpr ?_
    simp
  set z' : R⟦X⟧ := X * Ring.inverse (1 - (a : R⟦X⟧) * X)
  have hz' : z' = u * Ring.inverse (1 + u) ^ 2 := by
    have h1u : IsUnit (1 + u) := isUnit_one_add_of_constantCoeff_eq_zero hu0
    have hquad : u = X * (1 + ((a + 2 : ℕ) : R⟦X⟧) * u + u ^ 2) :=
      unaryBinaryParam_eq_X_mul_quad R a
    have hrel : (1 - (a : R⟦X⟧) * X) * u = X * (1 + u) ^ 2 := by
      push_cast at hquad; linear_combination hquad
    calc
      z' = X * Ring.inverse (1 - (a : R⟦X⟧) * X) * ((1 + u) * Ring.inverse (1 + u)) ^ 2 := by
        rw [Ring.mul_inverse_cancel _ h1u, one_pow, mul_one]
      _ = Ring.inverse (1 - (a : R⟦X⟧) * X) * (X * (1 + u) ^ 2) *
            Ring.inverse (1 + u) ^ 2 := by ring
      _ = Ring.inverse (1 - (a : R⟦X⟧) * X) * ((1 - (a : R⟦X⟧) * X) * u) *
            Ring.inverse (1 + u) ^ 2 := by rw [← hrel]
      _ = (Ring.inverse (1 - (a : R⟦X⟧) * X) * (1 - (a : R⟦X⟧) * X)) * u *
            Ring.inverse (1 + u) ^ 2 := by ring
      _ = u * Ring.inverse (1 + u) ^ 2 := by rw [Ring.inverse_mul_cancel _ h1aX, one_mul]
  refine hortonStrahler_rec_unique_of_eq_mul_inv hu0 hz' (ubRegSeries R a)
    (ubRegSeries_zero R a) (fun q ↦ ?_) p
  have hrec := ubRegSeries_succ R a q
  have hsub : (1 - (a : R⟦X⟧) * X) * ubRegSeries R a (q + 1) =
      X * ubRegSeries R a q ^ 2 +
        2 * X * ubRegSeries R a (q + 1) * ∑ j ∈ Finset.range (q + 1), ubRegSeries R a j := by
    linear_combination hrec
  calc
    ubRegSeries R a (q + 1) =
        Ring.inverse (1 - (a : R⟦X⟧) * X) * ((1 - (a : R⟦X⟧) * X) * ubRegSeries R a (q + 1)) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ h1aX, one_mul]
    _ = Ring.inverse (1 - (a : R⟦X⟧) * X) *
          (X * ubRegSeries R a q ^ 2 +
            2 * X * ubRegSeries R a (q + 1) * ∑ j ∈ Finset.range (q + 1), ubRegSeries R a j) := by
      rw [hsub]
    _ = z' * ubRegSeries R a q ^ 2 +
          2 * z' * ubRegSeries R a (q + 1) * ∑ j ∈ Finset.range (q + 1), ubRegSeries R a j := by
      dsimp [z']; ring

/-- At `a = 0`, `ubRegSeries R 0 p` coincides with `binaryRegSeries R p`. -/
theorem ubRegSeries_zero_left (R : Type*) [CommRing R] (p : ℕ) :
    ubRegSeries R 0 p = binaryRegSeries R p := by
  rw [ubRegSeries_eq_explicit, unaryBinaryParam_zero, binaryRegSeries_eq_explicit]

/-- At `a = 0`, `ubRegCount 0 n p` agrees with `binaryRegCount n p`. -/
theorem ubRegCount_zero_left (n p : ℕ) : ubRegCount 0 n p = binaryRegCount n p := by
  have h := congrArg (coeff n) (ubRegSeries_zero_left ℤ p)
  rw [coeff_ubRegSeries, coeff_binaryRegSeries] at h
  exact Int.ofNat.inj h

/-! ### Generalized trinomial coefficients and Lagrange extraction (lines 497–512) -/

/-- Generalized trinomial coefficient $\binom{n; 1, b, 1}{k} = [X^k](1 + b X + X^2)^n$ in `R`. -/
noncomputable def genTrinomial {R : Type*} [CommSemiring R] (b : R) (n k : ℕ) : R :=
  ((1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2) ^ n).coeff k

/-- Definitional expansion of `genTrinomial`. -/
theorem genTrinomial_def {R : Type*} [CommSemiring R] (b : R) (n k : ℕ) :
    genTrinomial b n k =
      ((1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2) ^ n).coeff k := by rfl

/-- Integer-indexed generalized trinomial coefficient (vanishing for `k < 0`). -/
noncomputable def genTrinomialInt {R : Type*} [CommSemiring R] (b : R) (n : ℕ) (k : ℤ) : R :=
  if k < 0 then 0 else genTrinomial b n k.toNat

@[simp] private lemma genTrinomialInt_natCast {R : Type*} [CommSemiring R] (b : R) (n k : ℕ) :
    genTrinomialInt b n (k : ℤ) = genTrinomial b n k := by
  rw [genTrinomialInt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Int.natCast_nonneg k)),
    Int.toNat_natCast]

@[simp] private lemma genTrinomialInt_of_neg {R : Type*} [CommSemiring R] (b : R) (n : ℕ) {k : ℤ}
    (hk : k < 0) : genTrinomialInt b n k = 0 := by
  rw [genTrinomialInt, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- At `b = 2`, `genTrinomial 2 n k` simplifies to the binomial coefficient `(2 * n).choose k`
(Section 3, line 504). -/
theorem genTrinomial_two {R : Type*} [CommSemiring R] (n k : ℕ) :
    genTrinomial (2 : R) n k = ((2 * n).choose k : R) := by
  rw [genTrinomial_def]
  have hsq : (1 + Polynomial.C (2 : R) * Polynomial.X + Polynomial.X ^ 2) =
      (Polynomial.X + 1) ^ 2 := by
    rw [Polynomial.C_ofNat]; ring
  rw [hsq, ← pow_mul, mul_comm 2 n, Polynomial.coeff_X_add_one_pow]

/-- `genTrinomial b n k = 0` for `k > 2 * n`. -/
theorem genTrinomial_eq_zero_of_gt {R : Type*} [CommSemiring R] (b : R) {n k : ℕ}
    (hk : 2 * n < k) : genTrinomial b n k = 0 := by
  rw [genTrinomial_def]
  have hd : (1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rcases i with _ | _ | _ | i <;> try omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hpow :=
    Polynomial.natDegree_pow_le (p := 1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2) (n := n)
  have hmul : n * (1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2).natDegree ≤ 2 * n := by
    calc
      n * (1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2).natDegree ≤ n * 2 :=
        Nat.mul_le_mul_left n hd
      _ = 2 * n := Nat.mul_comm n 2
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_trans hpow hmul) hk)

/-- Palindromic symmetry $\binom{n; 1, b, 1}{2n - k} = \binom{n; 1, b, 1}{k}$ for `k ≤ 2 * n`. -/
theorem genTrinomial_symm {R : Type*} [CommRing R] (b : R) {n k : ℕ} (hk : k ≤ 2 * n) :
    genTrinomial b n (2 * n - k) = genTrinomial b n k := by
  rw [genTrinomial_def, genTrinomial_def]
  set P : Polynomial R := 1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2
  have hrev : ∀ (m j : ℕ), j ≤ 2 * m → (P ^ m).coeff (2 * m - j) = (P ^ m).coeff j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      simp
    | succ m ih =>
      have hdegM : ∀ i, 2 * m < i → (P ^ m).coeff i = 0 := fun i hi ↦
        genTrinomial_eq_zero_of_gt b hi
      have hexp0 : (P ^ (m + 1)).coeff 0 = (P ^ m).coeff 0 := by
        rw [pow_succ, show P = 1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 from rfl]
        simp [mul_add, Polynomial.coeff_X_pow]
      have hexp1 : (P ^ (m + 1)).coeff 1 = (P ^ m).coeff 1 + b * (P ^ m).coeff 0 := by
        rw [pow_succ, show P = 1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 from rfl]
        simp [mul_add, sq, ← mul_assoc, Polynomial.coeff_mul_X]
        ring
      have hexp2 : ∀ r, (P ^ (m + 1)).coeff (r + 2) =
          (P ^ m).coeff (r + 2) + b * (P ^ m).coeff (r + 1) + (P ^ m).coeff r := by
        intro r
        rw [pow_succ, show P = 1 + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 from rfl]
        simp [mul_add, sq, ← mul_assoc, Polynomial.coeff_mul_X]
        ring
      have hcase0 : (P ^ (m + 1)).coeff (2 * m + 2) = (P ^ (m + 1)).coeff 0 := by
        rw [hexp2 (2 * m), hexp0, hdegM (2 * m + 2) (by omega), hdegM (2 * m + 1) (by omega),
          ← ih 0 (by omega)]
        simp
      have hcase1 : (P ^ (m + 1)).coeff (2 * m + 1) = (P ^ (m + 1)).coeff 1 := by
        rcases m with _ | m'
        · rfl
        · have heq21 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
          have heq20 : 2 * m' + 1 + 1 = 2 * (m' + 1) := by omega
          have ih0 := ih 0 (by omega)
          simp only [Nat.sub_zero] at ih0
          rw [heq21, hexp2 (2 * m' + 1), hexp1, hdegM (2 * m' + 1 + 2) (by omega), heq20,
            ih0, ← ih 1 (by omega)]
          have hsub1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
          rw [hsub1]; ring
      intro j hj
      have hm2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hm2]
      rcases j with _ | _ | r
      · simpa using hcase0
      · simpa using hcase1
      · by_cases htop : r + 2 = 2 * m + 2
        · rw [htop, Nat.sub_self]; exact hcase0.symm
        · by_cases htop1 : r + 2 = 2 * m + 1
          · rw [htop1, show 2 * m + 2 - (2 * m + 1) = 1 from by omega]; exact hcase1.symm
          · have hr : r ≤ 2 * m - 2 := by omega
            have hsub : 2 * m + 2 - (r + 2) = (2 * m - r - 2) + 2 := by omega
            have eq0 : 2 * m - r - 2 + 2 = 2 * m - r := by omega
            have eq1 : 2 * m - r - 2 + 1 = 2 * m - (r + 1) := by omega
            have eq2 : 2 * m - r - 2 = 2 * m - (r + 2) := by omega
            rw [hsub, hexp2 (2 * m - r - 2), hexp2 r, eq0, eq1, eq2,
              ih r (by omega), ih (r + 1) (by omega), ih (r + 2) (by omega)]
            ring
  exact hrev n k hk

private lemma coeff_lagrange_change_of_var (a m : ℕ) (A : Polynomial ℤ) :
    ((m + 1 : ℤ) * (((1 - Polynomial.X ^ 2) * A *
      (1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2) ^ m)).coeff (m + 1)) =
      (Polynomial.derivative A *
        (1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2) ^ (m + 1)).coeff m := by
  set P : Polynomial ℤ := 1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2
  set F : Polynomial ℤ := A * P ^ (m + 1)
  have hP_deriv : Polynomial.derivative P = Polynomial.C (a + 2 : ℤ) + 2 * Polynomial.X := by
    dsimp [P]
    simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X]
  have hP_rel : 1 - Polynomial.X ^ 2 = P - Polynomial.X * Polynomial.derivative P := by
    rw [hP_deriv]; dsimp [P]; ring
  have hXF_deriv : Polynomial.derivative (Polynomial.X * F) =
      F + Polynomial.X * Polynomial.derivative A * P ^ (m + 1) +
        ((m + 1 : ℤ) : Polynomial ℤ) * Polynomial.X * A * P ^ m * Polynomial.derivative P := by
    dsimp [F]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Nat.add_sub_cancel]
    simp only [Polynomial.C_eq_natCast]
    push_cast
    ring
  have hid : Polynomial.C (m + 1 : ℤ) * ((1 - Polynomial.X ^ 2) * A * P ^ m) -
      Polynomial.X * (Polynomial.derivative A * P ^ (m + 1)) =
      Polynomial.C (m + 2 : ℤ) * F - Polynomial.derivative (Polynomial.X * F) := by
    rw [hP_rel, hXF_deriv]
    dsimp [F]
    simp only [Polynomial.C_add, map_natCast, Polynomial.C_1, Polynomial.C_ofNat]
    push_cast
    ring
  have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff (m + 1)) hid
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_derivative] at hc
  have hrhs : (m + 2 : ℤ) * F.coeff (m + 1) -
      F.coeff (m + 1) * ((m + 1 : ℕ) + 1 : ℤ) = 0 := by
    push_cast; ring
  rw [hrhs] at hc
  linarith

/-- Exact polynomial extraction identity (correcting line 509 of Section 3): for every `a, n : ℕ`,
`unaryBinaryCount a (n + 1)` equals the `X ^ (n + 1)` coefficient of
`(1 - X) * (1 + X) ^ 2 * (1 + (a + 2) * X + X ^ 2) ^ n`. -/
theorem unaryBinaryCount_succ_eq_coeff_poly (a n : ℕ) :
    (unaryBinaryCount a (n + 1) : ℤ) =
      (((1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 *
        (1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2) ^ n)).coeff (n + 1) := by
  have hlag := nsmul_coeff_succ_lagrangeSeries (unaryBinaryLagrangeKernel ℤ a)
    (by rw [constantCoeff_unaryBinaryLagrangeKernel]; exact isUnit_one) n
  rw [← unaryBinaryParam_eq_lagrangeSeries ℤ a] at hlag
  have hcoeff_u : coeff (n + 1) (unaryBinaryParam ℤ a) = (unaryBinaryCount a (n + 1) : ℤ) := by
    rw [unaryBinaryParam_def, map_sub, coeff_unaryBinarySeries, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), sub_zero]
  set P : Polynomial ℤ := 1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2
  have hkern : unaryBinaryLagrangeKernel ℤ a = (P : ℤ⟦X⟧) := by
    dsimp [P]
    rw [unaryBinaryLagrangeKernel_def, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp only [eq_intCast]
    push_cast
    rfl
  have hpow_coeff : coeff n (unaryBinaryLagrangeKernel ℤ a ^ (n + 1)) = (P ^ (n + 1)).coeff n := by
    rw [hkern, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [hcoeff_u, hpow_coeff] at hlag
  have hlag' : ((n + 1 : ℤ) * (unaryBinaryCount a (n + 1) : ℤ)) = (P ^ (n + 1)).coeff n := by
    simpa [nsmul_eq_mul] using hlag
  have hcov := coeff_lagrange_change_of_var a n (1 + Polynomial.X)
  have hd1 : Polynomial.derivative (1 + Polynomial.X : Polynomial ℤ) = 1 := by simp
  have hfac : (1 - Polynomial.X ^ 2 : Polynomial ℤ) * (1 + Polynomial.X) =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 := by ring
  rw [hd1, one_mul, hfac] at hcov
  exact mul_left_cancel₀ (by positivity : (n + 1 : ℤ) ≠ 0) (hlag'.trans hcov.symm)

/-- Repaired generalized trinomial formula for `unaryBinaryCount a n` (`n ≥ 1`, repairing lines
509–511 of Section 3):
`unaryBinaryCount a n = C(n-1, n) + C(n-1, n-1) - C(n-1, n-2) - C(n-1, n-3)` where
`C(m, k) = genTrinomialInt (a + 2) m k`. -/
theorem unaryBinaryCount_eq_genTrinomialInt (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (unaryBinaryCount a n : ℤ) =
      genTrinomialInt (a + 2 : ℤ) (n - 1) (n : ℤ) +
        genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) - 1) -
        genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) - 2) -
        genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, unaryBinaryCount_succ_eq_coeff_poly]
  set Q : Polynomial ℤ := (1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2) ^ m
  have hexp : (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 * Q =
      Q + Polynomial.X * Q - Polynomial.X ^ 2 * Q - Polynomial.X ^ 3 * Q := by ring
  rw [hexp]
  rcases m with _ | _ | m
  · have e1 : ((0 + 1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := rfl
    have e2 : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := rfl
    have e3 : ((0 + 1 : ℕ) : ℤ) - 3 = -2 := rfl
    rw [genTrinomialInt_natCast, e1, genTrinomialInt_natCast, e2,
      genTrinomialInt_of_neg _ _ (by omega), e3, genTrinomialInt_of_neg _ _ (by omega)]
    have hq0 : Q = 1 := by dsimp [Q]; simp
    rw [hq0, genTrinomial_def, genTrinomial_def]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · have e1 : ((1 + 1 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) := rfl
    have e2 : ((1 + 1 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) := rfl
    have e3 : ((1 + 1 : ℕ) : ℤ) - 3 = -1 := rfl
    rw [genTrinomialInt_natCast, e1, genTrinomialInt_natCast, e2, genTrinomialInt_natCast, e3,
      genTrinomialInt_of_neg _ _ (by omega)]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_mul]
    have h2 : (Polynomial.X ^ 2 * Q).coeff 2 = Q.coeff 0 := by
      rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    have h3 : (Polynomial.X ^ 3 * Q).coeff 2 = 0 := by
      rw [pow_three, mul_assoc, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul_zero]
    rw [h2, h3, genTrinomial_def, genTrinomial_def, genTrinomial_def]
  · have e0 : ((m + 1 + 1 + 1 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e3 : ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) := by push_cast; ring
    rw [e0, e1, e2, e3, genTrinomialInt_natCast, genTrinomialInt_natCast,
      genTrinomialInt_natCast, genTrinomialInt_natCast]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
    have h1 : (Polynomial.X * Q).coeff (m + 3) = Q.coeff (m + 2) := Polynomial.coeff_X_mul Q (m + 2)
    have h2 : (Polynomial.X ^ 2 * Q).coeff (m + 3) = Q.coeff (m + 1) := by
      rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    have h3 : (Polynomial.X ^ 3 * Q).coeff (m + 3) = Q.coeff m := by
      rw [pow_three, mul_assoc, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul]
    change Q.coeff (m + 3) + (Polynomial.X * Q).coeff (m + 3) -
      (Polynomial.X ^ 2 * Q).coeff (m + 3) - (Polynomial.X ^ 3 * Q).coeff (m + 3) = _
    rw [h1, h2, h3]
    rfl

/-- The literal four-term generalized trinomial expression written on lines 510–511 of Section 3
(arising from `[u^{n+1}]` in place of `[u^n]` on line 509). -/
noncomputable def prodingerLine510Formula (a n : ℕ) : ℤ :=
  genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) + 1) +
    genTrinomialInt (a + 2 : ℤ) (n - 1) (n : ℤ) -
    genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) - 1) -
    genTrinomialInt (a + 2 : ℤ) (n - 1) ((n : ℤ) - 2)

/-- **Errata verification (Section 3, lines 509–511)**: For every `a : ℕ` and every `n ≥ 1`,
`prodingerLine510Formula a n` equals `-(unaryBinaryCount a n : ℤ)` by anti-palindromic symmetry. -/
theorem prodingerLine510Formula_eq_neg_unaryBinaryCount (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    prodingerLine510Formula a n = -(unaryBinaryCount a n : ℤ) := by
  rw [prodingerLine510Formula, unaryBinaryCount_eq_genTrinomialInt a hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  rcases m with _ | _ | m
  · have h00 : genTrinomial (a + 2 : ℤ) 0 0 = 1 := by simp [genTrinomial_def]
    have h01 : genTrinomial (a + 2 : ℤ) 0 1 = 0 := genTrinomial_eq_zero_of_gt _ (by omega)
    have h02 : genTrinomial (a + 2 : ℤ) 0 2 = 0 := genTrinomial_eq_zero_of_gt _ (by omega)
    have p2 : ((0 + 1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) := rfl
    have p0 : ((0 + 1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := rfl
    have pm1 : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := rfl
    have pm2 : ((0 + 1 : ℕ) : ℤ) - 3 = -2 := rfl
    rw [p2, p0, pm1, pm2, genTrinomialInt_natCast, genTrinomialInt_natCast,
      genTrinomialInt_natCast, genTrinomialInt_of_neg _ _ (by omega),
      genTrinomialInt_of_neg _ _ (by omega), h02, h01, h00]
    ring
  · have h10 : genTrinomial (a + 2 : ℤ) 1 0 = 1 := by simp [genTrinomial_def]
    have h12 : genTrinomial (a + 2 : ℤ) 1 2 = 1 := by
      simpa [h10] using genTrinomial_symm (a + 2 : ℤ) (n := 1) (k := 0) (by omega)
    have h13 : genTrinomial (a + 2 : ℤ) 1 3 = 0 := genTrinomial_eq_zero_of_gt _ (by omega)
    have p3 : ((1 + 1 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) := rfl
    have p1 : ((1 + 1 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) := rfl
    have p0 : ((1 + 1 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) := rfl
    have pm1 : ((1 + 1 : ℕ) : ℤ) - 3 = -1 := rfl
    rw [p3, p1, p0, pm1, genTrinomialInt_natCast, genTrinomialInt_natCast,
      genTrinomialInt_natCast, genTrinomialInt_natCast, genTrinomialInt_of_neg _ _ (by omega),
      h13, h12, h10]
    ring
  · have e4 : ((m + 1 + 1 + 1 : ℕ) : ℤ) + 1 = ((m + 4 : ℕ) : ℤ) := by push_cast; ring
    have e3 : ((m + 1 + 1 + 1 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e0 : ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) := by push_cast; ring
    rw [e4, e3, e2, e1, e0, genTrinomialInt_natCast, genTrinomialInt_natCast,
      genTrinomialInt_natCast, genTrinomialInt_natCast, genTrinomialInt_natCast]
    have sym4 : genTrinomial (a + 2 : ℤ) (m + 2) (m + 4) =
        genTrinomial (a + 2 : ℤ) (m + 2) m := by
      have ht : m + 4 = 2 * (m + 2) - m := by omega
      rw [ht, genTrinomial_symm _ (by omega)]
    have sym3 : genTrinomial (a + 2 : ℤ) (m + 2) (m + 3) =
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 1) := by
      have ht : m + 3 = 2 * (m + 2) - (m + 1) := by omega
      rw [ht, genTrinomial_symm _ (by omega)]
    change genTrinomial (a + 2 : ℤ) (m + 2) (m + 4) +
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 3) -
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 2) -
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 1) =
      -(genTrinomial (a + 2 : ℤ) (m + 2) (m + 3) +
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 2) -
        genTrinomial (a + 2 : ℤ) (m + 2) (m + 1) -
        genTrinomial (a + 2 : ℤ) (m + 2) m)
    rw [sym4, sym3]
    ring

/-- **Counterexample corollary**: For every `a : ℕ` and `n ≥ 1`, `prodingerLine510Formula a n < 0`,
so it cannot equal the positive count `unaryBinaryCount a n`. -/
theorem prodingerLine510Formula_neg (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    prodingerLine510Formula a n < 0 := by
  rw [prodingerLine510Formula_eq_neg_unaryBinaryCount a hn]
  exact neg_lt_zero.mpr (Nat.cast_pos.mpr (unaryBinaryCount_pos a n))

/-! ### Tail generating series $S_p(z)$ and total register dyadic series (lines 513–522, 549–555) -/

/-- Number of `a`-weighted unary-binary trees of size `n` with Horton–Strahler number `≥ p`. -/
def ubTailCount (a n p : ℕ) : ℕ :=
  #{t ∈ ubTreesOfNumNodesEq a n | p ≤ ubHortonStrahler t}

/-- Definitional expansion of `ubTailCount`. -/
theorem ubTailCount_def (a n p : ℕ) :
    ubTailCount a n p = #{t ∈ ubTreesOfNumNodesEq a n | p ≤ ubHortonStrahler t} := by rfl

/-- `ubTailCount a n p = 0` whenever `n + 1 < 2 ^ p`. -/
theorem ubTailCount_eq_zero_of_lt {a n p : ℕ} (h : n + 1 < 2 ^ p) : ubTailCount a n p = 0 := by
  rw [ubTailCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hp
  rw [mem_ubTreesOfNumNodesEq] at ht
  have hpow := two_pow_ubHortonStrahler_le_numNodes_add_one t
  have hle : 2 ^ p ≤ 2 ^ ubHortonStrahler t := Nat.pow_le_pow_right (by omega) hp
  rw [ht] at hpow; omega

/-- Fiberwise decomposition `ubTailCount a n p = ∑ j ∈ Finset.Ico p m, ubRegCount a n j` whenever
`n + 1 < 2 ^ m`. -/
theorem ubTailCount_eq_sum_Ico {a n p m : ℕ} (hm : n + 1 < 2 ^ m) :
    ubTailCount a n p = ∑ j ∈ Finset.Ico p m, ubRegCount a n j := by
  rw [ubTailCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := ubHortonStrahler)
    (s := {t ∈ ubTreesOfNumNodesEq a n | p ≤ ubHortonStrahler t})
    (t := Finset.Ico p m) fun t ht ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, mem_ubTreesOfNumNodesEq] at ht
      rw [Finset.mem_coe, Finset.mem_Ico]
      have hpow := two_pow_ubHortonStrahler_le_numNodes_add_one t
      rw [ht.1] at hpow
      exact ⟨ht.2, (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow hm)⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ubRegCount_def]; congr 1; ext t
  simp only [Finset.mem_filter]
  have hjp : p ≤ j := (Finset.mem_Ico.mp hj).1
  exact ⟨fun ⟨⟨ht, _⟩, heq⟩ ↦ ⟨ht, heq⟩, fun ⟨ht, heq⟩ ↦ ⟨⟨ht, heq ▸ hjp⟩, heq⟩⟩

/-- Tail generating series $S_p(z) = \sum_{n \ge 0} \mathrm{ubTailCount}(a, n, p)\, z^n$ of trees
with Horton–Strahler number `≥ p` (Section 3, line 513). -/
noncomputable def ubTailSeries (R : Type*) [CommSemiring R] (a p : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ubTailCount a n p : R)

@[simp] theorem coeff_ubTailSeries {R : Type*} [CommSemiring R] (a p n : ℕ) :
    coeff n (ubTailSeries R a p) = (ubTailCount a n p : R) := by
  rw [ubTailSeries, coeff_mk]

private lemma ring_inverse_eq_mul_of_mul_eq_ub {A : Type*} [CommRing A] {a b c : A}
    (ha : IsUnit a) (hc : IsUnit c) (h : a * b = c) :
    Ring.inverse a = b * Ring.inverse c := by
  calc
    Ring.inverse a = Ring.inverse a * (c * Ring.inverse c) := by
      rw [Ring.mul_inverse_cancel c hc, mul_one]
    _ = (Ring.inverse a * a) * (b * Ring.inverse c) := by rw [← h]; ring
    _ = b * Ring.inverse c := by rw [Ring.inverse_mul_cancel a ha, one_mul]

private lemma sum_Ico_ubRegSeries_explicit {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) {p m : ℕ} (hpm : p ≤ m) :
    ∑ j ∈ Finset.Ico p m,
        (1 - u ^ 2) * u ^ (2 ^ j - 1) * Ring.inverse (1 - u ^ (2 ^ (j + 1))) =
      (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p)) -
        (1 - u ^ 2) * u ^ (2 ^ m - 1) * Ring.inverse (1 - u ^ (2 ^ m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    set q := p + d
    have h1 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos q)
    have h2 := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu (Nat.two_pow_pos (q + 1))
    have hpow : (u ^ (2 ^ q)) ^ 2 = u ^ (2 ^ (q + 1)) := by
      rw [← pow_mul, mul_comm (2 ^ q) 2, ← pow_succ']
    have hinv : Ring.inverse (1 - u ^ (2 ^ q)) =
        (1 + u ^ (2 ^ q)) * Ring.inverse (1 - u ^ (2 ^ (q + 1))) :=
      ring_inverse_eq_mul_of_mul_eq_ub h1 h2 (by rw [← hpow]; ring)
    have hmul : u ^ (2 ^ q - 1) * u ^ (2 ^ q) = u ^ (2 ^ (q + 1) - 1) := by
      have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      rw [← pow_add]; congr 1; rw [pow_succ']; omega
    rw [hinv]
    calc
      (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p)) -
          (1 - u ^ 2) * u ^ (2 ^ q - 1) *
            ((1 + u ^ (2 ^ q)) * Ring.inverse (1 - u ^ (2 ^ (q + 1)))) +
          (1 - u ^ 2) * u ^ (2 ^ q - 1) * Ring.inverse (1 - u ^ (2 ^ (q + 1)))
        = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p)) -
            (1 - u ^ 2) * (u ^ (2 ^ q - 1) * u ^ (2 ^ q)) *
              Ring.inverse (1 - u ^ (2 ^ (q + 1))) := by ring
      _ = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p)) -
            (1 - u ^ 2) * u ^ (2 ^ (q + 1) - 1) * Ring.inverse (1 - u ^ (2 ^ (q + 1))) := by
        rw [hmul]

private lemma coeff_eq_zero_of_dvd_pow_X {R : Type*} [CommRing R] {f : R⟦X⟧} {n k : ℕ}
    (hn : n < k) (hf : X ^ k ∣ f) : coeff n f = 0 := by
  rcases hf with ⟨g, rfl⟩
  rw [coeff_X_pow_mul']
  simp [not_le_of_gt hn]

private lemma X_dvd_of_constantCoeff_zero {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : constantCoeff u = 0) : X ∣ u := by
  rw [X_dvd_iff]; exact hu

/-- Closed-form identity for `ubTailSeries` (Section 3, line 516):
`S_p(z) = (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p))`. -/
theorem ubTailSeries_eq_explicit (R : Type*) [CommRing R] (a p : ℕ) :
    ubTailSeries R a p =
      (1 - unaryBinaryParam R a ^ 2) * unaryBinaryParam R a ^ (2 ^ p - 1) *
        Ring.inverse (1 - unaryBinaryParam R a ^ (2 ^ p)) := by
  set u := unaryBinaryParam R a
  have hu0 : constantCoeff u = 0 := constantCoeff_unaryBinaryParam R a
  ext n
  set m := max p (n + 2)
  have hpm : p ≤ m := le_max_left _ _
  have hnm : n + 1 < 2 ^ m := by
    have h1 : n + 2 ≤ m := le_max_right _ _
    have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [coeff_ubTailSeries, ubTailCount_eq_sum_Ico hnm, Nat.cast_sum]
  have hsum : (∑ j ∈ Finset.Ico p m, (ubRegCount a n j : R)) =
      coeff n (∑ j ∈ Finset.Ico p m, ubRegSeries R a j) := by
    rw [map_sum]; simp
  rw [hsum]
  have hexp : (∑ j ∈ Finset.Ico p m, ubRegSeries R a j) =
      (1 - u ^ 2) * u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p)) -
        (1 - u ^ 2) * u ^ (2 ^ m - 1) * Ring.inverse (1 - u ^ (2 ^ m)) := by
    calc
      (∑ j ∈ Finset.Ico p m, ubRegSeries R a j) =
          ∑ j ∈ Finset.Ico p m,
            (1 - u ^ 2) * u ^ (2 ^ j - 1) * Ring.inverse (1 - u ^ (2 ^ (j + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ ubRegSeries_eq_explicit R a j
      _ = _ := sum_Ico_ubRegSeries_explicit hu0 hpm
  rw [hexp, map_sub]
  have hvan : coeff n ((1 - u ^ 2) * u ^ (2 ^ m - 1) * Ring.inverse (1 - u ^ (2 ^ m))) = 0 := by
    refine coeff_eq_zero_of_dvd_pow_X (k := 2 ^ m - 1) (by omega) ?_
    have hdvd : X ^ (2 ^ m - 1) ∣ u ^ (2 ^ m - 1) :=
      pow_dvd_pow_of_dvd (X_dvd_of_constantCoeff_zero hu0) _
    rcases hdvd with ⟨g, hg⟩
    exact ⟨g * (1 - u ^ 2) * Ring.inverse (1 - u ^ (2 ^ m)), by rw [hg]; ring⟩
  rw [hvan, sub_zero]

/-- Power series $\sum_{m \ge 0,\; d \mid (m + 1)} X^m = X^{d - 1} / (1 - X^d)$ in `R⟦X⟧`. -/
noncomputable def divisorIndicatorSeries (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if d ∣ m + 1 then 1 else 0

private lemma divisorIndicatorSeries_mul_one_sub_pow (R : Type*) [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) :
    divisorIndicatorSeries R d * (1 - X ^ d) = X ^ (d - 1) := by
  ext m
  rw [mul_sub, mul_one, map_sub, divisorIndicatorSeries, coeff_mk, mul_comm _ (X ^ d),
    coeff_X_pow_mul', coeff_X_pow]
  by_cases hdm : d ≤ m
  · have hne : m ≠ d - 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdm h, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      coeff_mk]
    have heq : m + 1 = (m - d + 1) + d := by omega
    by_cases hdvd : d ∣ m - d + 1
    · have hdvd' : d ∣ m + 1 := by rw [heq, Nat.dvd_add_self_right]; exact hdvd
      simp [hdvd, hdvd']
    · have hdvd' : ¬ d ∣ m + 1 := by rw [heq, Nat.dvd_add_self_right]; exact hdvd
      simp [hdvd, hdvd']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdm, sub_zero]
    by_cases heq : m = d - 1
    · subst heq
      have hm1 : d - 1 + 1 = d := by omega
      rw [hm1]; simp
    · have hlt : m + 1 < d := by omega
      have hndvd : ¬ d ∣ m + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hlt
      simp [hndvd, heq]

private lemma subst_divisorIndicatorSeries {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu0 : constantCoeff u = 0) {d : ℕ} (hd : 1 ≤ d) :
    (divisorIndicatorSeries R d).subst u = u ^ (d - 1) * Ring.inverse (1 - u ^ d) := by
  have hs : HasSubst u := .of_constantCoeff_zero' hu0
  have hunit := isUnit_one_sub_pow_of_constantCoeff_eq_zero hu0 (by omega : 0 < d)
  have hid := congrArg (fun f : R⟦X⟧ ↦ f.subst u) (divisorIndicatorSeries_mul_one_sub_pow R hd)
  rw [← coe_substAlgHom hs, map_mul, map_sub, map_one, map_pow, map_pow, coe_substAlgHom,
    subst_X hs] at hid
  calc
    (divisorIndicatorSeries R d).subst u
      = ((divisorIndicatorSeries R d).subst u * (1 - u ^ d)) * Ring.inverse (1 - u ^ d) := by
        rw [mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = u ^ (d - 1) * Ring.inverse (1 - u ^ d) := by rw [hid]

/-- Series expansion $S_p(z) = \frac{1 - u^2}{u} \sum_{k \ge 1} u^{k 2^p}$ (Section 3, line 517)
and contour-substitution extraction $[z^n] S_p(z) = \sum_{k = 1}^{\lfloor (n+1)/2^p \rfloor}
[u^n]((1 - u^2)^2 u^{k 2^p - 1} (1 + (a + 2) u + u^2)^{n - 1})$ (Section 3, line 521). -/
theorem coeff_ubTailSeries_eq_sum_lagrange (a p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (ubTailCount a n p : ℤ) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2 ^ p),
        (((1 - Polynomial.X ^ 2) ^ 2 * Polynomial.X ^ (k * 2 ^ p - 1) *
          (1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2) ^ (n - 1))).coeff n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  set u := unaryBinaryParam ℤ a
  have hu0 : constantCoeff u = 0 := constantCoeff_unaryBinaryParam ℤ a
  have htail : ubTailSeries ℤ a p =
      (1 - u ^ 2) * (u ^ (2 ^ p - 1) * Ring.inverse (1 - u ^ (2 ^ p))) := by
    rw [ubTailSeries_eq_explicit ℤ a p, mul_assoc]
  rw [← subst_divisorIndicatorSeries hu0 (Nat.one_le_two_pow (n := p))] at htail
  have hcoeff := congrArg (coeff (m + 1)) htail
  rw [coeff_ubTailSeries] at hcoeff
  set K := (m + 2) / 2 ^ p
  set gPoly : Polynomial ℤ :=
    (1 - Polynomial.X ^ 2) * ∑ k ∈ Finset.Icc 1 K, Polynomial.X ^ (k * 2 ^ p - 1)
  have hdiff_dvd : X ^ (m + 2) ∣
      ((1 - u ^ 2) * (divisorIndicatorSeries ℤ (2 ^ p)).subst u -
        (gPoly : ℤ⟦X⟧).subst u) := by
    have hs : HasSubst u := .of_constantCoeff_zero' hu0
    have hg_subst : (gPoly : ℤ⟦X⟧).subst u =
        (1 - u ^ 2) * ((∑ k ∈ Finset.Icc 1 K, Polynomial.X ^ (k * 2 ^ p - 1) :
          Polynomial ℤ) : ℤ⟦X⟧).subst u := by
      dsimp [gPoly]
      rw [Polynomial.coe_mul, ← coe_substAlgHom hs, map_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X, map_sub, map_one, map_pow, coe_substAlgHom,
        subst_X hs]
    rw [hg_subst, ← mul_sub, ← coe_substAlgHom hs, ← map_sub, coe_substAlgHom]
    set rem := divisorIndicatorSeries ℤ (2 ^ p) -
      ((∑ k ∈ Finset.Icc 1 K, Polynomial.X ^ (k * 2 ^ p - 1) : Polynomial ℤ) : ℤ⟦X⟧)
    have hrem_dvd : X ^ (m + 2) ∣ rem := by
      rw [X_pow_dvd_iff]
      intro j hj
      dsimp [rem]
      rw [map_sub, divisorIndicatorSeries, coeff_mk, Polynomial.coeff_coe,
        ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      by_cases hdvd : 2 ^ p ∣ j + 1
      · rcases hdvd with ⟨k, hk⟩
        rw [Nat.mul_comm (2 ^ p) k] at hk
        have hkpos : 1 ≤ k := by
          rcases k with _ | k
          · simp at hk
          · omega
        have hkK : k ≤ K :=
          Nat.le_div_iff_mul_le (Nat.two_pow_pos p) |>.mpr (by omega)
        have hmem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hkpos, hkK⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, by rw [Nat.mul_comm]; exact hk⟩ h,
          Finset.sum_eq_single k]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j = k * 2 ^ p - 1) h, sub_self]
        · intro k' hk' hk'ne
          refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
          have hk'pos : 1 ≤ k' * 2 ^ p :=
            Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk').1)
              (Nat.two_pow_pos p)
          have hmul_eq : k' * 2 ^ p = k * 2 ^ p := by omega
          exact hk'ne (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos p) hmul_eq)
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, sub_eq_zero, eq_comm]
        refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr ?_
        intro heq
        have hkpos : 1 ≤ k * 2 ^ p :=
          Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1)
            (Nat.two_pow_pos p)
        exact False.elim (hdvd ⟨k, by rw [Nat.mul_comm]; omega⟩)
    rcases hrem_dvd with ⟨h, hh⟩
    have hsub_pow : X ^ (m + 2) ∣ rem.subst u := by
      rw [hh, ← coe_substAlgHom hs, map_mul, map_pow, coe_substAlgHom, subst_X hs]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_of_constantCoeff_zero hu0) _) _
    exact dvd_mul_of_dvd_right hsub_pow _
  have htrunc_eq : (ubTailCount a (m + 1) p : ℤ) = coeff (m + 1) ((gPoly : ℤ⟦X⟧).subst u) := by
    rw [hcoeff]
    exact sub_eq_zero.mp (coeff_eq_zero_of_dvd_pow_X (Nat.lt_succ_self (m + 1)) hdiff_dvd)
  rw [htrunc_eq]
  have hs : HasSubst u := .of_constantCoeff_zero' hu0
  have hg_sum : (gPoly : ℤ⟦X⟧).subst u =
      ∑ k ∈ Finset.Icc 1 K,
        ((((1 - Polynomial.X ^ 2) * Polynomial.X ^ (k * 2 ^ p - 1) : Polynomial ℤ) :
          ℤ⟦X⟧).subst u) := by
    dsimp [gPoly]
    rw [Finset.mul_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
      ← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  rw [hg_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set r := k * 2 ^ p - 1
  set Qr : Polynomial ℤ := (1 - Polynomial.X ^ 2) * Polynomial.X ^ r
  have hlag := nsmul_coeff_succ_subst_lagrangeSeries (unaryBinaryLagrangeKernel ℤ a)
    (Qr : ℤ⟦X⟧)
    (by rw [constantCoeff_unaryBinaryLagrangeKernel]; exact isUnit_one) m
  rw [← unaryBinaryParam_eq_lagrangeSeries ℤ a] at hlag
  set P : Polynomial ℤ := 1 + Polynomial.C (a + 2 : ℤ) * Polynomial.X + Polynomial.X ^ 2
  have hkern : unaryBinaryLagrangeKernel ℤ a = (P : ℤ⟦X⟧) := by
    dsimp [P]
    rw [unaryBinaryLagrangeKernel_def, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp only [eq_intCast]
    push_cast
    rfl
  have hd_coe : d⁄dX (Qr : ℤ⟦X⟧) = ((Polynomial.derivative Qr : Polynomial ℤ) : ℤ⟦X⟧) :=
    PowerSeries.derivative_coe Qr
  rw [hkern, hd_coe, ← Polynomial.coe_pow, ← Polynomial.coe_mul, Polynomial.coeff_coe] at hlag
  have hlag' : (m + 1 : ℤ) * coeff (m + 1) ((Qr : ℤ⟦X⟧).subst u) =
      (Polynomial.derivative Qr * P ^ (m + 1)).coeff m := by
    simpa [nsmul_eq_mul] using hlag
  have hcov := coeff_lagrange_change_of_var a m Qr
  have hsq : (1 - Polynomial.X ^ 2 : Polynomial ℤ) * Qr =
      (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 2 * Polynomial.X ^ r := by
    dsimp [Qr]; ring
  rw [hsq] at hcov
  exact mul_left_cancel₀ (by positivity : (m + 1 : ℤ) ≠ 0) (hlag'.trans hcov.symm)

/-- Total Horton–Strahler register sum over all `a`-weighted unary-binary trees of size `n`. -/
def ubTotalRegister (a n : ℕ) : ℕ :=
  ∑ t ∈ ubTreesOfNumNodesEq a n, ubHortonStrahler t

/-- `ubTotalRegister a n` equals both $\sum_{p = 1}^{n} p\, \mathrm{ubRegCount}(a, n, p)$ and
$\sum_{p = 1}^{n} \mathrm{ubTailCount}(a, n, p)$ (Section 3, line 551). -/
theorem ubTotalRegister_eq_sums (a n : ℕ) :
    ubTotalRegister a n = ∑ p ∈ Finset.Icc 1 n, p * ubRegCount a n p ∧
      ubTotalRegister a n = ∑ p ∈ Finset.Icc 1 n, ubTailCount a n p := by
  constructor
  · rw [ubTotalRegister]
    have hfib := Finset.sum_fiberwise_of_maps_to (g := ubHortonStrahler)
      (f := ubHortonStrahler) (s := ubTreesOfNumNodesEq a n) (t := Finset.range (n + 1))
      fun t ht ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((ubHortonStrahler_le_numNodes t).trans
          (mem_ubTreesOfNumNodesEq.mp ht).le))
    rw [← hfib]
    have hterm : ∀ p, (∑ x ∈ {x ∈ ubTreesOfNumNodesEq a n | ubHortonStrahler x = p},
        ubHortonStrahler x) = p * ubRegCount a n p := fun p ↦ by
      rw [ubRegCount_def, mul_comm p, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
    simp_rw [hterm]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]; simp
  · rw [ubTotalRegister]
    have hexp : ∀ t ∈ ubTreesOfNumNodesEq a n,
        ubHortonStrahler t = ∑ p ∈ Finset.Icc 1 n, if p ≤ ubHortonStrahler t then 1 else 0 := by
      intro t ht
      have hle : ubHortonStrahler t ≤ n :=
        (ubHortonStrahler_le_numNodes t).trans (mem_ubTreesOfNumNodesEq.mp ht).le
      have hfilter : (Finset.Icc 1 n).filter (fun p ↦ p ≤ ubHortonStrahler t) =
          Finset.Icc 1 (ubHortonStrahler t) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.card_filter, hfilter, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ubTailCount_def, Finset.card_filter]

/-- Generating series $\sum_{n \ge 0} \mathrm{ubTotalRegister}(a, n)\, z^n$ in `R⟦X⟧`. -/
noncomputable def ubTotalRegisterSeries (R : Type*) [CommSemiring R] (a : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ubTotalRegister a n : R)

@[simp] theorem coeff_ubTotalRegisterSeries {R : Type*} [CommSemiring R] (a n : ℕ) :
    coeff n (ubTotalRegisterSeries R a) = (ubTotalRegister a n : R) := by
  rw [ubTotalRegisterSeries, coeff_mk]

/-- Dyadic valuation generating series $\sum_{m \ge 0} v_2(m + 1)\, X^m = \frac{1}{X} \sum_{n \ge 1}
v_2(n)\, X^n$ in `R⟦X⟧`, using the canonical `2`-adic multiplicity `multiplicity 2 (m + 1)`. -/
noncomputable def dyadicValuationSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (multiplicity 2 (m + 1) : R)

/-- Exact total Horton–Strahler dyadic valuation series identity (Section 3, lines 551–554):
$\sum_{p \ge 1} p R_p(z) = \sum_{p \ge 1} S_p(z) = \frac{1 - u^2}{u} \sum_{n \ge 1} v_2(n) u^n$,
i.e. `ubTotalRegisterSeries R a = (1 - u ^ 2) * (dyadicValuationSeries R).subst u` for
`u = unaryBinaryParam R a`. -/
theorem ubTotalRegisterSeries_eq_dyadic (R : Type*) [CommRing R] (a : ℕ) :
    ubTotalRegisterSeries R a =
      (1 - unaryBinaryParam R a ^ 2) * (dyadicValuationSeries R).subst (unaryBinaryParam R a) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set u := unaryBinaryParam R a
  have hu0 : constantCoeff u = 0 := constantCoeff_unaryBinaryParam R a
  have hs : HasSubst u := .of_constantCoeff_zero' hu0
  ext N
  rw [coeff_ubTotalRegisterSeries, (ubTotalRegister_eq_sums a N).2, Nat.cast_sum]
  have hsum : (∑ p ∈ Finset.Icc 1 N, (ubTailCount a N p : R)) =
      coeff N (∑ p ∈ Finset.Icc 1 N, ubTailSeries R a p) := by
    rw [map_sum]; simp
  rw [hsum]
  have htail_sum : (∑ p ∈ Finset.Icc 1 N, ubTailSeries R a p) =
      (1 - u ^ 2) * (∑ p ∈ Finset.Icc 1 N, divisorIndicatorSeries R (2 ^ p)).subst u := by
    rw [← coe_substAlgHom hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coe_substAlgHom, subst_divisorIndicatorSeries hu0 (Nat.one_le_two_pow (n := p)),
      ubTailSeries_eq_explicit R a p, mul_assoc]
  rw [htail_sum]
  set rem := (∑ p ∈ Finset.Icc 1 N, divisorIndicatorSeries R (2 ^ p)) - dyadicValuationSeries R
  have hrem_dvd : X ^ (N + 1) ∣ rem := by
    rw [X_pow_dvd_iff]
    intro m hm
    dsimp [rem]
    rw [map_sub, map_sum, dyadicValuationSeries, coeff_mk]
    have hcnt : (∑ p ∈ Finset.Icc 1 N, coeff m (divisorIndicatorSeries R (2 ^ p))) =
        ((#{p ∈ Finset.Icc 1 N | 2 ^ p ∣ m + 1} : ℕ) : R) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [divisorIndicatorSeries, coeff_mk]
      split_ifs <;> simp
    rw [hcnt, sub_eq_zero]
    congr 1
    have hv_le : multiplicity 2 (m + 1) ≤ N := by
      have hdvd : 2 ^ multiplicity 2 (m + 1) ∣ m + 1 := pow_multiplicity_dvd 2 (m + 1)
      have hle_m1 : 2 ^ multiplicity 2 (m + 1) ≤ m + 1 :=
        Nat.le_of_dvd (Nat.succ_pos m) hdvd
      have hlt : multiplicity 2 (m + 1) < 2 ^ multiplicity 2 (m + 1) := Nat.lt_two_pow_self
      omega
    have hset : {p ∈ Finset.Icc 1 N | 2 ^ p ∣ m + 1} = Finset.Icc 1 (multiplicity 2 (m + 1)) := by
      ext p
      have hdvd_iff : 2 ^ p ∣ m + 1 ↔ p ≤ multiplicity 2 (m + 1) :=
        multiplicity_dvd_iff_le (Nat.succ_ne_zero m)
      simp only [Finset.mem_filter, Finset.mem_Icc, hdvd_iff]
      omega
    rw [hset, Nat.card_Icc]; omega
  have hdiff : X ^ (N + 1) ∣
      ((1 - u ^ 2) * (∑ p ∈ Finset.Icc 1 N, divisorIndicatorSeries R (2 ^ p)).subst u -
        (1 - u ^ 2) * (dyadicValuationSeries R).subst u) := by
    rw [← mul_sub, ← coe_substAlgHom hs, ← map_sub, coe_substAlgHom]
    rcases hrem_dvd with ⟨g, hg⟩
    have hsub : X ^ (N + 1) ∣ rem.subst u := by
      rw [hg, ← coe_substAlgHom hs, map_mul, map_pow, coe_substAlgHom, subst_X hs]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_of_constantCoeff_zero hu0) _) _
    exact dvd_mul_of_dvd_right hsub _
  exact sub_eq_zero.mp (coeff_eq_zero_of_dvd_pow_X (Nat.lt_succ_self N) hdiff)

/-! ### Horton–Strahler numbers of Hex-trees (`a = 1` specialization) -/

/-- Horton–Strahler number of a `HexTree`, induced via `hexTreeEquivUnaryBinary` (Section 1, lines
89–90 & Section 3, line 494). -/
def hexHortonStrahler (h : HexTree) : ℕ :=
  ubHortonStrahler (hexTreeEquivUnaryBinary h)

/-- Definitional expansion of `hexHortonStrahler`. -/
theorem hexHortonStrahler_def (h : HexTree) :
    hexHortonStrahler h = ubHortonStrahler (hexTreeEquivUnaryBinary h) := by rfl

@[simp] theorem hexHortonStrahler_none : hexHortonStrahler none = 0 := by
  simp [hexHortonStrahler_def]

/-- Number of Hex-trees with `n` nodes and Horton–Strahler number `p`. -/
def hexRegCount (n p : ℕ) : ℕ :=
  #{h ∈ hexTreesOfNumNodesEq n | hexHortonStrahler h = p}

/-- `hexRegCount n p` equals `ubRegCount 1 n p`. -/
@[simp] theorem hexRegCount_eq_ubRegCount_one (n p : ℕ) :
    hexRegCount n p = ubRegCount 1 n p := by
  rw [hexRegCount, ubRegCount_def]
  refine Finset.card_bij (fun h _ ↦ hexTreeEquivUnaryBinary h)
    (fun h hh ↦ Finset.mem_filter.mpr
      ⟨mem_ubTreesOfNumNodesEq.mpr ((numNodes_hexTreeEquivUnaryBinary h).trans
        (mem_hexTreesOfNumNodesEq.mp (Finset.mem_filter.mp hh).1)),
        (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ _ _ heq ↦ hexTreeEquivUnaryBinary.injective heq)
    fun u hu ↦ ⟨hexTreeEquivUnaryBinary.symm u, Finset.mem_filter.mpr ⟨?_, ?_⟩,
      hexTreeEquivUnaryBinary.apply_symm_apply u⟩
  · rw [mem_hexTreesOfNumNodesEq, ← numNodes_hexTreeEquivUnaryBinary,
      hexTreeEquivUnaryBinary.apply_symm_apply]
    exact mem_ubTreesOfNumNodesEq.mp (Finset.mem_filter.mp hu).1
  · rw [hexHortonStrahler_def, hexTreeEquivUnaryBinary.apply_symm_apply]
    exact (Finset.mem_filter.mp hu).2

/-- Generating series of Hex-trees with Horton–Strahler number `p`. -/
noncomputable def hexRegSeries (R : Type*) [CommSemiring R] (p : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (hexRegCount n p : R)

/-- Closed-form identity for `hexRegSeries R p` under `u = unaryBinaryParam R 1`. -/
theorem hexRegSeries_eq_explicit (R : Type*) [CommRing R] (p : ℕ) :
    hexRegSeries R p =
      (1 - unaryBinaryParam R 1 ^ 2) * unaryBinaryParam R 1 ^ (2 ^ p - 1) *
        Ring.inverse (1 - unaryBinaryParam R 1 ^ (2 ^ (p + 1))) := by
  have heq : hexRegSeries R p = ubRegSeries R 1 p := by
    ext n; simp [hexRegSeries]
  rw [heq, ubRegSeries_eq_explicit]

end Papers.arxiv_2106_14782

