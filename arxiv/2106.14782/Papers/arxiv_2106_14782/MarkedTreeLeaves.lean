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

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2106_14782.MarkedOrderedTrees
public import Papers.arxiv_2106_14782.UnaryBinaryAsymptotics

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Leaf Distribution and Average Number of Leaves in Marked Ordered Trees

Formalization of the first half of Section 5 (*Parameters of marked ordered trees — The number of
leaves*, lines 840–865, together with the abstract/introduction announcement at line 95) of Helmut
Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related structures"*
(`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean axioms:
1. Structural summation decomposition `sum_ubTreesOfNumNodesEq_one_succ` over uncoloured
   unary-binary trees (`a = 1`).
2. Bivariate leaf-counting polynomials `markedLeafPoly R n` (with Figure 1 verification
   `markedLeafPoly_four` $= 4u + 5u^2 + u^3$) and generating series `markedLeafSeries R`
   satisfying the repaired symbolic equation `markedLeafSeries_eq` (`main.tex:845`), the typo
   refutation `markedLeafSeries_ne_typo_rhs`, and the closed-form square-root formula
   `two_mul_markedLeafSeries_eq_sub_posSqrt` (`main.tex:849`).
3. Total-leaf generating series `markedTotalLeavesSeries R` establishing both closed forms of
   `main.tex:857`:
   $$L(z) = \frac{z}{2} + \frac{z - z^2}{2\sqrt{1 - 6z + 5z^2}} = \frac{z}{1 - v}.$$
4. Repaired asymptotic average leaf count `markedAverageLeaves_isEquivalent`
   ($\mathrm{markedAverageLeaves}(n) \sim \frac{2}{5} n$) and formal refutation
   `not_markedAverageLeaves_isEquivalent_div_ten` of the arithmetic slip $\frac{n}{10}$ printed at
   `main.tex:95, 862` (documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2106_14782.sum_ubTreesOfNumNodesEq_one_succ`,
  `Papers.arxiv_2106_14782.markedLeafCount`,
  `Papers.arxiv_2106_14782.markedLeafPoly`,
  `Papers.arxiv_2106_14782.markedLeafPoly_four`.
* `Papers.arxiv_2106_14782.markedLeafSeries`,
  `Papers.arxiv_2106_14782.markedLeafSeries_eq`,
  `Papers.arxiv_2106_14782.markedLeafSeries_ne_typo_rhs`,
  `Papers.arxiv_2106_14782.two_mul_markedLeafSeries_eq_sub_posSqrt`.
* `Papers.arxiv_2106_14782.markedTotalLeaves`,
  `Papers.arxiv_2106_14782.markedTotalLeavesSeries`,
  `Papers.arxiv_2106_14782.two_mul_markedTotalLeavesSeries_eq`,
  `Papers.arxiv_2106_14782.markedTotalLeavesSeries_eq_X_mul_inv`,
  `Papers.arxiv_2106_14782.markedAverageLeaves`,
  `Papers.arxiv_2106_14782.markedAverageLeaves_isEquivalent`,
  `Papers.arxiv_2106_14782.not_markedAverageLeaves_isEquivalent_div_ten`.

## Source correspondence

Anchored to Section 5 (*The number of leaves*, lines 840–865) of
`main.tex`:
* Bivariate symbolic equation, square-root closed form, and Figure 1 expansion (lines 844–853):
  `markedLeafSeries_eq`, `markedLeafSeries_ne_typo_rhs`,
  `two_mul_markedLeafSeries_eq_sub_posSqrt`, `markedLeafPoly_four`.
* Total-leaf generating function (lines 854–858): `two_mul_markedTotalLeavesSeries_eq`,
  `markedTotalLeavesSeries_eq_X_mul_inv`.
* Average number of leaves (lines 95, 859–864): `markedAverageLeaves_isEquivalent`,
  `not_markedAverageLeaves_isEquivalent_div_ten`.

## Formalization Notes

Two minor slips in `arXiv:2106.14782v2` are corrected and formally refuted here (see
`README.md#formalization-notes` Erratum 3):
1. `main.tex:845` omits the `+` sign inside `zu + 2(F - zu)`, printing `zu2(F - zu)` (refuted by
   `markedLeafSeries_ne_typo_rhs` and repaired by `markedLeafSeries_eq`, matching the author's own
   closed form on line 849).
2. `main.tex:861–862` (and line 95) drops the factors $5^{-1/2}$ and $5^n$ in the numerator of line
   862 and mis-simplifies $\frac{1/\sqrt{5}}{\sqrt{5}/2} = \frac{2}{5}$ to $\frac{1}{10}$, stating
   average leaf count $\sim \frac{n}{10}$ instead of $\frac{2}{5}n$ (refuted by
   `not_markedAverageLeaves_isEquivalent_div_ten` and repaired by
   `markedAverageLeaves_isEquivalent`).
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset PowerSeries Set
open scoped Topology Real Asymptotics

/-! ### Structural decomposition of sums over `ubTreesOfNumNodesEq 1 (m + 1)` -/

private def ubOneBinEmb :
    UnaryBinaryTree (Fin 1) × UnaryBinaryTree (Fin 1) ↪ UnaryBinaryTree (Fin 1) where
  toFun x := .bin x.1 x.2
  inj' := fun _ _ h ↦ Prod.ext (UnaryBinaryTree.bin_inj h).1 (UnaryBinaryTree.bin_inj h).2

@[simp] private lemma ubOneBinEmb_apply
    (x : UnaryBinaryTree (Fin 1) × UnaryBinaryTree (Fin 1)) :
    ubOneBinEmb x = .bin x.1 x.2 := rfl

private def ubOneUnaryEmb {m : ℕ} (hm : m ≠ 0) :
    {t // t ∈ ubTreesOfNumNodesEq 1 m} ↪ UnaryBinaryTree (Fin 1) where
  toFun c := .unary 0 c.1 (fun h0 ↦ hm
    ((mem_ubTreesOfNumNodesEq.mp c.2).symm.trans (by simp [h0])))
  inj' := fun _ _ h ↦ Subtype.ext (UnaryBinaryTree.unary_inj h).2

@[simp] private lemma ubOneUnaryEmb_apply {m : ℕ} (hm : m ≠ 0)
    (c : {t // t ∈ ubTreesOfNumNodesEq 1 m}) :
    ubOneUnaryEmb hm c = .unary 0 c.1 (fun h0 ↦ hm
      ((mem_ubTreesOfNumNodesEq.mp c.2).symm.trans (by simp [h0]))) := rfl

@[simp] private lemma nil_ne_bin (l r : UnaryBinaryTree (Fin 1)) :
    UnaryBinaryTree.nil ≠ .bin l r := (UnaryBinaryTree.bin_ne_nil l r).symm

@[simp] private lemma bin_ne_unary (l r : UnaryBinaryTree (Fin 1)) (c : Fin 1)
    (t : UnaryBinaryTree (Fin 1)) (ht : t ≠ .nil) :
    UnaryBinaryTree.bin l r ≠ .unary c t ht := (UnaryBinaryTree.unary_ne_bin c t ht l r).symm

/-- Structural decomposition of any additive sum over `ubTreesOfNumNodesEq 1 (m + 1)` into unary
trees (for `m ≠ 0`) and binary trees indexed by `Finset.antidiagonal m`. -/
theorem sum_ubTreesOfNumNodesEq_one_succ {M : Type*} [AddCommMonoid M]
    (f : UnaryBinaryTree (Fin 1) → M) (m : ℕ) :
    ∑ u ∈ ubTreesOfNumNodesEq 1 (m + 1), f u =
      (if hm : m = 0 then 0 else
        ∑ c ∈ (ubTreesOfNumNodesEq 1 m).attach,
          f (.unary 0 c.1 (fun h0 ↦ hm
            ((mem_ubTreesOfNumNodesEq.mp c.2).symm.trans (by simp [h0]))))) +
      ∑ ij ∈ Finset.antidiagonal m,
        ∑ l ∈ ubTreesOfNumNodesEq 1 ij.1,
          ∑ r ∈ ubTreesOfNumNodesEq 1 ij.2, f (.bin l r) := by
  let binSet : Finset (UnaryBinaryTree (Fin 1)) :=
    ((Finset.antidiagonal m).biUnion fun ij ↦
      ubTreesOfNumNodesEq 1 ij.1 ×ˢ ubTreesOfNumNodesEq 1 ij.2).map ubOneBinEmb
  have hbin_sum : ∑ u ∈ binSet, f u =
      ∑ ij ∈ Finset.antidiagonal m,
        ∑ l ∈ ubTreesOfNumNodesEq 1 ij.1,
          ∑ r ∈ ubTreesOfNumNodesEq 1 ij.2, f (.bin l r) := by
    rw [Finset.sum_map, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [Finset.sum_product]
      rfl
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      rw [Function.onFun_apply, Finset.disjoint_left]
      intro ⟨l, r⟩ h1 h2
      rw [Finset.mem_product, mem_ubTreesOfNumNodesEq, mem_ubTreesOfNumNodesEq] at h1 h2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceDIte, zero_add]
    rw [← hbin_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    rw [mem_ubTreesOfNumNodesEq]
    induction u using UnaryBinaryTree.recOn' with
    | nil => simp [binSet]
    | unary c child hne _ =>
      rw [UnaryBinaryTree.numNodes_unary]
      have hpos : 0 < child.numNodes :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (UnaryBinaryTree.numNodes_eq_zero_iff.mp h0)
      have hnot : UnaryBinaryTree.unary c child hne ∉ binSet := by
        simp [binSet]
      simp only [hnot, iff_false]; omega
    | bin l r _ _ =>
      simp only [binSet, Finset.mem_map, Finset.mem_biUnion, Finset.mem_antidiagonal,
        Finset.mem_product, mem_ubTreesOfNumNodesEq, ubOneBinEmb_apply, Prod.exists,
        UnaryBinaryTree.numNodes_bin]
      constructor
      · intro h0
        have hl : l.numNodes = 0 := by omega
        have hr : r.numNodes = 0 := by omega
        exact ⟨l, r, ⟨0, 0, rfl, hl, hr⟩, rfl⟩
      · rintro ⟨l', r', ⟨i, j, hij, hl, hr⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := UnaryBinaryTree.bin_inj heq
        omega
  · simp only [hm, ↓reduceDIte]
    rw [← hbin_sum]
    let unarySet : Finset (UnaryBinaryTree (Fin 1)) :=
      (ubTreesOfNumNodesEq 1 m).attach.map (ubOneUnaryEmb hm)
    have hunary_sum : ∑ u ∈ unarySet, f u =
        ∑ c ∈ (ubTreesOfNumNodesEq 1 m).attach,
          f (.unary 0 c.1 (fun h0 ↦ hm
            ((mem_ubTreesOfNumNodesEq.mp c.2).symm.trans (by simp [h0])))) := by
      rw [Finset.sum_map]; rfl
    rw [← hunary_sum, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      rw [mem_ubTreesOfNumNodesEq, Finset.mem_union]
      induction u using UnaryBinaryTree.recOn' with
      | nil => simp [unarySet, binSet]
      | unary c child hne _ =>
        obtain rfl := Fin.eq_zero c
        have hnot_bin : UnaryBinaryTree.unary 0 child hne ∉ binSet := by
          simp [binSet]
        simp only [hnot_bin, or_false, UnaryBinaryTree.numNodes_unary, Nat.add_right_cancel_iff,
          unarySet, Finset.mem_map, Finset.mem_attach, true_and, ubOneUnaryEmb_apply,
          Subtype.exists, mem_ubTreesOfNumNodesEq]
        constructor
        · intro hnum; exact ⟨child, hnum, rfl⟩
        · rintro ⟨child', hnum, heq⟩
          obtain ⟨_, rfl⟩ := UnaryBinaryTree.unary_inj heq
          exact hnum
      | bin l r _ _ =>
        have hnot_un : UnaryBinaryTree.bin l r ∉ unarySet := by
          simp [unarySet]
        simp only [hnot_un, false_or, UnaryBinaryTree.numNodes_bin, Nat.add_right_cancel_iff,
          binSet, Finset.mem_map, Finset.mem_biUnion, Finset.mem_antidiagonal,
          Finset.mem_product, mem_ubTreesOfNumNodesEq, ubOneBinEmb_apply, Prod.exists]
        constructor
        · intro hsum
          exact ⟨l, r, ⟨l.numNodes, r.numNodes, hsum, rfl, rfl⟩, rfl⟩
        · rintro ⟨l', r', ⟨i, j, hij, hl, hr⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := UnaryBinaryTree.bin_inj heq
          omega
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hu1
      obtain ⟨lr, _, hbin⟩ := Finset.mem_map.mp hu2
      rw [ubOneBinEmb_apply, ubOneUnaryEmb_apply] at hbin
      exact bin_ne_unary _ _ _ _ _ hbin

/-! ### Bivariate leaf-counting polynomials and generating series (Section 5, lines 842–853) -/

/-- Number of marked ordered trees with `n` nodes and `k` leaves. -/
def markedLeafCount (n k : ℕ) : ℕ :=
  #{t ∈ markedTreesOfNumNodesEq n | t.numLeaves = k}

/-- Definitional expansion of `markedLeafCount`. -/
theorem markedLeafCount_def (n k : ℕ) :
    markedLeafCount n k = #{t ∈ markedTreesOfNumNodesEq n | t.numLeaves = k} := by rfl

@[simp]
theorem markedLeafCount_zero (k : ℕ) : markedLeafCount 0 k = 0 := by
  simp [markedLeafCount_def]

/-- Leaf-counting polynomial $P_n(u) = \sum_{t \in \mathscr{A}_n} u^{\mathrm{numLeaves}(t)}$ in
`Polynomial R`. -/
noncomputable def markedLeafPoly (R : Type*) [CommSemiring R] (n : ℕ) : Polynomial R :=
  ∑ t ∈ markedTreesOfNumNodesEq n, Polynomial.X ^ t.numLeaves

/-- Definitional expansion of `markedLeafPoly`. -/
theorem markedLeafPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    markedLeafPoly R n = ∑ t ∈ markedTreesOfNumNodesEq n, Polynomial.X ^ t.numLeaves := by rfl

/-- Coefficient `k` of `markedLeafPoly R n` equals `markedLeafCount n k`. -/
theorem coeff_markedLeafPoly (R : Type*) [CommSemiring R] (n k : ℕ) :
    (markedLeafPoly R n).coeff k = (markedLeafCount n k : R) := by
  rw [markedLeafPoly_def, ← Polynomial.lcoeff_apply, map_sum, markedLeafCount_def,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hk : t.numLeaves = k
  · subst hk; simp
  · simp [hk, Ne.symm hk]

@[simp]
theorem markedLeafPoly_zero (R : Type*) [CommSemiring R] : markedLeafPoly R 0 = 0 := by
  simp [markedLeafPoly_def]

@[simp]
theorem markedLeafPoly_one (R : Type*) [CommSemiring R] :
    markedLeafPoly R 1 = Polynomial.X := by
  simp [markedLeafPoly_def]

private lemma eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Evaluating `markedLeafPoly R n` at `u = 1` recovers `markedTreeCount n`. -/
@[simp]
theorem eval_one_markedLeafPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (markedLeafPoly R n).eval 1 = (markedTreeCount n : R) := by
  rw [markedLeafPoly_def, eval_finset_sum_eq]
  simp [markedTreeCount_def]

/-- Subtraction-free polynomial recurrence for `markedLeafPoly R`:
$$P_{m+2}(u) + P_{m+1}(u)\, u = [m \ne 0]\, P_{m+1}(u) + P_{m+1}(u) +
\sum_{i + j = m} P_{i+1}(u)\, P_{j+1}(u).$$ -/
theorem markedLeafPoly_succ_succ (R : Type*) [CommSemiring R] (m : ℕ) :
    markedLeafPoly R (m + 2) + markedLeafPoly R (m + 1) * Polynomial.X =
      (if m = 0 then 0 else markedLeafPoly R (m + 1)) + markedLeafPoly R (m + 1) +
        ∑ ij ∈ Finset.antidiagonal m,
          markedLeafPoly R (ij.1 + 1) * markedLeafPoly R (ij.2 + 1) := by
  have hpoly_succ : ∀ k : ℕ, markedLeafPoly R (k + 1) =
      ∑ u ∈ ubTreesOfNumNodesEq 1 k,
        (Polynomial.X : Polynomial R) ^ (markedOrderedTreeEquivUnaryBinary.symm u).numLeaves := by
    intro k
    rw [markedLeafPoly_def, markedTreesOfNumNodesEq_succ, Finset.sum_map]
    rfl
  rw [hpoly_succ (m + 1), sum_ubTreesOfNumNodesEq_one_succ]
  have hunary_eq :
      (if hm : m = 0 then (0 : Polynomial R) else
        ∑ c ∈ (ubTreesOfNumNodesEq 1 m).attach,
          (Polynomial.X : Polynomial R) ^
            (markedOrderedTreeEquivUnaryBinary.symm
              (.unary 0 c.1 (fun h0 ↦ hm
                ((mem_ubTreesOfNumNodesEq.mp c.2).symm.trans (by simp [h0]))))).numLeaves) =
      if m = 0 then 0 else markedLeafPoly R (m + 1) := by
    split_ifs with hm
    · rfl
    · rw [hpoly_succ m, ← Finset.sum_attach (s := ubTreesOfNumNodesEq 1 m)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp
  rw [hunary_eq]
  have hsplit_anti : ∀ g : ℕ × ℕ → Polynomial R,
      ∑ ij ∈ Finset.antidiagonal m, g ij =
        g (m, 0) + ∑ ij ∈ (Finset.antidiagonal m).filter (fun ij ↦ ij.2 ≠ 0), g ij := by
    intro g
    have hmem : (m, 0) ∈ Finset.antidiagonal m := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨i, j⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq]
    constructor <;> omega
  rw [hsplit_anti, hsplit_anti (fun ij ↦ markedLeafPoly R (ij.1 + 1) * markedLeafPoly R (ij.2 + 1))]
  have hbin_zero :
      (∑ l ∈ ubTreesOfNumNodesEq 1 m, ∑ r ∈ ubTreesOfNumNodesEq 1 0,
        (Polynomial.X : Polynomial R) ^
          (markedOrderedTreeEquivUnaryBinary.symm (.bin l r)).numLeaves) =
      markedLeafPoly R (m + 1) := by
    rw [ubTreesOfNumNodesEq_zero, hpoly_succ m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_singleton, markedOrderedTreeEquivUnaryBinary_symm_bin,
      markedOrderedTreeEquivUnaryBinary_symm_nil, MarkedOrderedTree.numLeaves_consLeft]
    simp only [↓reduceIte]
  have hbin_pos :
      (∑ ij ∈ (Finset.antidiagonal m).filter (fun ij ↦ ij.2 ≠ 0),
        ∑ l ∈ ubTreesOfNumNodesEq 1 ij.1, ∑ r ∈ ubTreesOfNumNodesEq 1 ij.2,
          (Polynomial.X : Polynomial R) ^
            (markedOrderedTreeEquivUnaryBinary.symm (.bin l r)).numLeaves) =
      ∑ ij ∈ (Finset.antidiagonal m).filter (fun ij ↦ ij.2 ≠ 0),
        markedLeafPoly R (ij.1 + 1) * markedLeafPoly R (ij.2 + 1) := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hj_ne : ij.2 ≠ 0 := (Finset.mem_filter.mp hij).2
    rw [hpoly_succ ij.1, hpoly_succ ij.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_ne : r ≠ .nil := fun h0 ↦
      hj_ne ((mem_ubTreesOfNumNodesEq.mp hr).symm.trans (by simp [h0]))
    have hcor : markedOrderedTreeEquivUnaryBinary.symm r ≠ .corolla :=
      mt markedOrderedTreeEquivUnaryBinary_symm_eq_corolla_iff.mp hr_ne
    rw [markedOrderedTreeEquivUnaryBinary_symm_bin, MarkedOrderedTree.numLeaves_consLeft]
    simp only [hcor, ↓reduceIte, pow_add]
  rw [hbin_zero, hbin_pos, markedLeafPoly_one]
  abel

/-- `markedLeafPoly R 2 = X` (`z^2 u` term in `main.tex:850`). -/
theorem markedLeafPoly_two (R : Type*) [CommRing R] :
    markedLeafPoly R 2 = Polynomial.X := by
  have h := markedLeafPoly_succ_succ R 0
  simp only [↓reduceIte, Nat.antidiagonal_zero, Finset.sum_singleton, Nat.zero_add,
    markedLeafPoly_one] at h
  linear_combination h

/-- `markedLeafPoly R 3 = 2 X + X^2` (`(2u + u^2) z^3` term in `main.tex:850`). -/
theorem markedLeafPoly_three (R : Type*) [CommRing R] :
    markedLeafPoly R 3 = 2 * Polynomial.X + Polynomial.X ^ 2 := by
  have h := markedLeafPoly_succ_succ R 1
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [hanti, Finset.sum_pair (by decide), markedLeafPoly_one, markedLeafPoly_two] at h
  linear_combination h

/-- `markedLeafPoly R 4 = 4 X + 5 X^2 + X^3`, matching the 10 trees of Figure 1 (`main.tex:850,
852`). -/
theorem markedLeafPoly_four (R : Type*) [CommRing R] :
    markedLeafPoly R 4 = 4 * Polynomial.X + 5 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have h := markedLeafPoly_succ_succ R 2
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    markedLeafPoly_one, markedLeafPoly_two, markedLeafPoly_three] at h
  linear_combination h

/-- Verification of the Figure 1 leaf counts (`4` trees with `1` leaf, `5` trees with `2` leaves,
`1` tree with `3` leaves; `main.tex:852`). -/
theorem markedLeafCount_four_values :
    markedLeafCount 4 1 = 4 ∧ markedLeafCount 4 2 = 5 ∧ markedLeafCount 4 3 = 1 := by
  have hc1 := coeff_markedLeafPoly ℤ 4 1
  have hc2 := coeff_markedLeafPoly ℤ 4 2
  have hc3 := coeff_markedLeafPoly ℤ 4 3
  rw [markedLeafPoly_four] at hc1 hc2 hc3
  simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X] at hc1 hc2 hc3
  norm_num at hc1 hc2 hc3
  exact ⟨by exact_mod_cast hc1.symm, by exact_mod_cast hc2.symm, by exact_mod_cast hc3.symm⟩

/-- Bivariate leaf generating series $F(z, u) = \sum_{n \ge 0} P_n(u)\, z^n$ in
`(Polynomial R)⟦X⟧`, where `PowerSeries.X` represents $z$ and `Polynomial.X` represents $u$. -/
noncomputable def markedLeafSeries (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk (markedLeafPoly R)

@[simp]
theorem coeff_markedLeafSeries {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (markedLeafSeries R) = markedLeafPoly R n := by
  rw [markedLeafSeries, coeff_mk]

@[simp]
theorem constantCoeff_markedLeafSeries (R : Type*) [CommRing R] :
    constantCoeff (markedLeafSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_markedLeafSeries, markedLeafPoly_zero]

/-- `1 - markedLeafSeries R` is a unit in `(Polynomial R)⟦X⟧`. -/
theorem isUnit_one_sub_markedLeafSeries (R : Type*) [CommRing R] :
    IsUnit (1 - markedLeafSeries R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Quadratic equation $F + z u F = z u + 2 z F - z^2 u + F^2$ for `F = markedLeafSeries R`. -/
theorem markedLeafSeries_quad_eq (R : Type*) [CommRing R] :
    markedLeafSeries R + X * PowerSeries.C Polynomial.X * markedLeafSeries R =
      X * PowerSeries.C Polynomial.X + 2 * X * markedLeafSeries R -
        X ^ 2 * PowerSeries.C Polynomial.X + markedLeafSeries R ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  have hXu : X * PowerSeries.C (Polynomial.X : Polynomial R) =
      PowerSeries.C (Polynomial.X : Polynomial R) * X := mul_comm _ _
  have hX2u : (X : (Polynomial R)⟦X⟧) ^ 2 * PowerSeries.C Polynomial.X =
      PowerSeries.C Polynomial.X * X ^ 2 := mul_comm _ _
  have h2X : (2 : (Polynomial R)⟦X⟧) * X = PowerSeries.C 2 * X := by
    rw [← map_ofNat PowerSeries.C 2]
  rcases n with _ | _ | m
  · simp [sq]
  · have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [map_add, coeff_markedLeafSeries, markedLeafPoly_one, hXu, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_markedLeafSeries, mul_zero,
      map_add, map_sub, map_add, coeff_C_mul, coeff_X,
      h2X, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      constantCoeff_markedLeafSeries, mul_zero,
      hX2u, coeff_C_mul, sq, coeff_succ_X_mul, coeff_X,
      sq, coeff_mul, hanti, Finset.sum_pair (by decide)]
    simp
  · have hX_zero : coeff (m + 2) (X : (Polynomial R)⟦X⟧) = 0 := by rw [coeff_X]; simp
    rw [map_add, coeff_markedLeafSeries, hXu, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_markedLeafSeries, mul_comm Polynomial.X,
      map_add, map_sub, map_add, coeff_C_mul, hX_zero, mul_zero, zero_add,
      h2X, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_markedLeafSeries,
      hX2u, coeff_C_mul]
    have hcoeff_X2 : coeff (m + 2) (X ^ 2 : (Polynomial R)⟦X⟧) = if m = 0 then 1 else 0 := by
      rw [sq, coeff_succ_X_mul, coeff_X]
      rcases m with _ | k <;> simp
    rw [hcoeff_X2]
    have hsq_coeff : coeff (m + 2) (markedLeafSeries R ^ 2) =
        ∑ ij ∈ Finset.antidiagonal m,
          markedLeafPoly R (ij.1 + 1) * markedLeafPoly R (ij.2 + 1) := by
      rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', coeff_markedLeafSeries, markedLeafPoly_zero, zero_mul, add_zero,
        Finset.sum_range_succ, Nat.sub_self, coeff_markedLeafSeries, coeff_markedLeafSeries,
        markedLeafPoly_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i < m + 1 := Finset.mem_range.mp hi
      rw [coeff_markedLeafSeries, coeff_markedLeafSeries,
        show m + 2 - (i + 1) = m - i + 1 by omega]
    rw [hsq_coeff]
    have hrec := markedLeafPoly_succ_succ R m
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, mul_one, zero_add, markedLeafPoly_one] at hrec ⊢
      linear_combination hrec
    · simp only [hm, ↓reduceIte, mul_zero, sub_zero] at hrec ⊢
      linear_combination hrec

/-- Repaired symbolic functional equation for `markedLeafSeries R` (`main.tex:845`):
$$F = z u + \frac{z}{1 - F}\bigl(z u + 2(F - z u)\bigr).$$ -/
theorem markedLeafSeries_eq (R : Type*) [CommRing R] :
    markedLeafSeries R =
      X * PowerSeries.C Polynomial.X +
        X * Ring.inverse (1 - markedLeafSeries R) *
          (X * PowerSeries.C Polynomial.X +
            2 * (markedLeafSeries R - X * PowerSeries.C Polynomial.X)) := by
  set F := markedLeafSeries R
  set u := PowerSeries.C (Polynomial.X : Polynomial R)
  have hunit : IsUnit (1 - F) := isUnit_one_sub_markedLeafSeries R
  have hquad := markedLeafSeries_quad_eq R
  have hmul : F * (1 - F) = X * u * (1 - F) + X * (X * u + 2 * (F - X * u)) := by
    linear_combination hquad
  calc F
    _ = F * ((1 - F) * Ring.inverse (1 - F)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (F * (1 - F)) * Ring.inverse (1 - F) := by ring
    _ = (X * u * (1 - F) + X * (X * u + 2 * (F - X * u))) * Ring.inverse (1 - F) := by rw [hmul]
    _ = X * u * ((1 - F) * Ring.inverse (1 - F)) +
          X * Ring.inverse (1 - F) * (X * u + 2 * (F - X * u)) := by ring
    _ = X * u + X * Ring.inverse (1 - F) * (X * u + 2 * (F - X * u)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Formal refutation of the missing-plus typo `zu2(F - zu)` in `main.tex:845`: the printed
expression vanishes at $[z^2]$, whereas $[z^2] F = u \ne 0$. -/
theorem markedLeafSeries_ne_typo_rhs (R : Type*) [CommRing R] [Nontrivial R] :
    markedLeafSeries R ≠
      X * PowerSeries.C Polynomial.X +
        X * Ring.inverse (1 - markedLeafSeries R) *
          (X * PowerSeries.C Polynomial.X *
            (2 * (markedLeafSeries R - X * PowerSeries.C Polynomial.X))) := by
  intro heq
  set F := markedLeafSeries R
  set u := PowerSeries.C (Polynomial.X : Polynomial R)
  have hc2 := congrArg (coeff 2) heq
  have hlhs : coeff 2 F = Polynomial.X := by
    rw [coeff_markedLeafSeries, markedLeafPoly_two]
  have hdvd : X ^ 2 ∣ (F - X * u) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [F, u]
    · rw [map_sub, coeff_markedLeafSeries, markedLeafPoly_one, mul_comm X u, coeff_C_mul,
        coeff_X]; simp
  obtain ⟨g, hg⟩ := hdvd
  have hrhs_term : X * Ring.inverse (1 - F) * (X * u * (2 * (F - X * u))) =
      X ^ 4 * (Ring.inverse (1 - F) * u * 2 * g) := by
    rw [hg]; ring
  have hrhs0 : coeff 2 (X ^ 4 * (Ring.inverse (1 - F) * u * 2 * g)) = 0 := by
    rw [show X ^ 4 * (Ring.inverse (1 - F) * u * 2 * g) =
        X * (X * (X * (X * (Ring.inverse (1 - F) * u * 2 * g)))) by ring,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    simp
  have hXu2 : coeff 2 (X * u) = 0 := by
    rw [mul_comm, coeff_C_mul, coeff_X]; simp
  rw [hlhs, map_add, hXu2, zero_add, hrhs_term, hrhs0] at hc2
  have hX_ne : (Polynomial.X : Polynomial R) ≠ 0 := Polynomial.X_ne_zero
  exact hX_ne hc2

/-- Closed-form bivariate square-root formula (`main.tex:849`):
$$2 F(z, u) = 1 - 2 z + z u - \sqrt{4 z^2 - 4 z + z^2 u^2 - 2 z u + 1}.$$ -/
theorem two_mul_markedLeafSeries_eq_sub_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    let _ : Invertible (2 : Polynomial R) :=
      ⟨Polynomial.C ⅟(2 : R),
        by rw [← map_ofNat Polynomial.C 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat Polynomial.C 2, ← map_mul, mul_invOf_self, map_one]⟩
    2 * markedLeafSeries R =
      1 - 2 * X + X * PowerSeries.C Polynomial.X -
        posSqrt (4 * X ^ 2 - 4 * X + X ^ 2 * PowerSeries.C Polynomial.X ^ 2 -
          2 * X * PowerSeries.C Polynomial.X + 1) := by
  intro _
  set F := markedLeafSeries R
  set u := PowerSeries.C (Polynomial.X : Polynomial R)
  have hquad := markedLeafSeries_quad_eq R
  have hsq : (1 - 2 * X + X * u - 2 * F) ^ 2 =
      4 * X ^ 2 - 4 * X + X ^ 2 * u ^ 2 - 2 * X * u + 1 := by
    linear_combination -4 * hquad
  have hcc : constantCoeff (1 - 2 * X + X * u - 2 * F) = 1 := by simp [F]
  have hpos := eq_posSqrt_of_sq_eq hcc hsq
  linear_combination -hpos

/-! ### Total and average number of leaves (Section 5, lines 854–864 & Erratum 3) -/

/-- Total number of leaves across all marked ordered trees of size `n`. -/
def markedTotalLeaves (n : ℕ) : ℕ :=
  ∑ t ∈ markedTreesOfNumNodesEq n, t.numLeaves

/-- Definitional expansion of `markedTotalLeaves`. -/
theorem markedTotalLeaves_def (n : ℕ) :
    markedTotalLeaves n = ∑ t ∈ markedTreesOfNumNodesEq n, t.numLeaves := by rfl

@[simp]
theorem markedTotalLeaves_zero : markedTotalLeaves 0 = 0 := by simp [markedTotalLeaves_def]

@[simp]
theorem markedTotalLeaves_one : markedTotalLeaves 1 = 1 := by simp [markedTotalLeaves_def]

/-- Differentiating `markedLeafPoly R n` with respect to `u` and evaluating at `u = 1` gives
`markedTotalLeaves n` (`main.tex:855`). -/
theorem derivative_eval_one_markedLeafPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (markedLeafPoly R n).derivative.eval 1 = (markedTotalLeaves n : R) := by
  rw [markedLeafPoly_def, map_sum, eval_finset_sum_eq, markedTotalLeaves_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

/-- Generating series $L(z) = \sum_{n \ge 0} \mathrm{markedTotalLeaves}(n)\, z^n$ in `R⟦X⟧`. -/
noncomputable def markedTotalLeavesSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (markedTotalLeaves n : R)

@[simp]
theorem coeff_markedTotalLeavesSeries {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (markedTotalLeavesSeries R) = (markedTotalLeaves n : R) := by
  rw [markedTotalLeavesSeries, coeff_mk]

@[simp]
theorem constantCoeff_markedTotalLeavesSeries (R : Type*) [CommRing R] :
    constantCoeff (markedTotalLeavesSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_markedTotalLeavesSeries, markedTotalLeaves_zero,
    Nat.cast_zero]

/-- Linear relation $(1 - z - 2 A(z))\, L(z) = z (1 - z - A(z))$ obtained by differentiating the
quadratic leaf equation at $u = 1$. -/
theorem one_sub_X_sub_two_mul_markedTreeSeries_mul_leaves (R : Type*) [CommRing R] :
    (1 - X - 2 * markedTreeSeries R) * markedTotalLeavesSeries R =
      X * (1 - X - markedTreeSeries R) := by
  have hd_prod : ∀ p q : Polynomial R,
      (p * q).derivative.eval 1 =
        p.derivative.eval 1 * q.eval 1 + p.eval 1 * q.derivative.eval 1 := by
    intro p q
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      mul_comm (p.eval 1)]
  refine PowerSeries.ext fun n ↦ ?_
  have hquad := congrArg (fun S ↦ (coeff n S).derivative.eval 1) (markedLeafSeries_quad_eq R)
  have hXu : X * PowerSeries.C (Polynomial.X : Polynomial R) =
      PowerSeries.C (Polynomial.X : Polynomial R) * X := mul_comm _ _
  have hX2u : (X : (Polynomial R)⟦X⟧) ^ 2 * PowerSeries.C Polynomial.X =
      PowerSeries.C Polynomial.X * X ^ 2 := mul_comm _ _
  have h2X : (2 : (Polynomial R)⟦X⟧) * X = PowerSeries.C 2 * X := by
    rw [← map_ofNat PowerSeries.C 2]
  have hlhs : (coeff n (markedLeafSeries R +
        X * PowerSeries.C Polynomial.X * markedLeafSeries R)).derivative.eval 1 =
      coeff n (markedTotalLeavesSeries R + X * markedTreeSeries R +
        X * markedTotalLeavesSeries R) := by
    rw [map_add, map_add, Polynomial.eval_add, coeff_markedLeafSeries,
      derivative_eval_one_markedLeafPoly, hXu, mul_assoc, coeff_C_mul, hd_prod,
      Polynomial.derivative_X, Polynomial.eval_one, Polynomial.eval_X, one_mul, one_mul]
    rcases n with _ | m
    · simp
    · simp [coeff_succ_X_mul, derivative_eval_one_markedLeafPoly, add_assoc]
  have hsq_deriv : (coeff n (markedLeafSeries R ^ 2)).derivative.eval 1 =
      coeff n (2 * markedTreeSeries R * markedTotalLeavesSeries R) := by
    have h2AL : 2 * markedTreeSeries R * markedTotalLeavesSeries R =
        PowerSeries.C 2 * (markedTreeSeries R * markedTotalLeavesSeries R) := by
      rw [← map_ofNat PowerSeries.C 2, mul_assoc]
    rw [sq, coeff_mul, map_sum, eval_finset_sum_eq, h2AL, coeff_C_mul, coeff_mul,
      Finset.mul_sum]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum_split :
        (∑ k ∈ Finset.range (n + 1),
          ((markedLeafPoly R k).derivative.eval 1 * (markedLeafPoly R (n - k)).eval 1 +
            (markedLeafPoly R k).eval 1 * (markedLeafPoly R (n - k)).derivative.eval 1)) =
        (∑ k ∈ Finset.range (n + 1),
          (markedTotalLeaves k : R) * (markedTreeCount (n - k) : R)) +
        (∑ k ∈ Finset.range (n + 1),
          (markedTreeCount k : R) * (markedTotalLeaves (n - k) : R)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [derivative_eval_one_markedLeafPoly, eval_one_markedLeafPoly,
        eval_one_markedLeafPoly, derivative_eval_one_markedLeafPoly]
    have hcongr1 :
        (∑ i ∈ Finset.range (n + 1),
          (coeff i (markedLeafSeries R) * coeff (n - i) (markedLeafSeries R)).derivative.eval 1) =
        ∑ k ∈ Finset.range (n + 1),
          ((markedLeafPoly R k).derivative.eval 1 * (markedLeafPoly R (n - k)).eval 1 +
            (markedLeafPoly R k).eval 1 * (markedLeafPoly R (n - k)).derivative.eval 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_markedLeafSeries, coeff_markedLeafSeries, hd_prod]
    rw [hcongr1, hsum_split]
    have hrefl := Finset.sum_range_reflect
      (fun k ↦ (markedTotalLeaves k : R) * (markedTreeCount (n - k) : R)) (n + 1)
    have hrefl' :
        (∑ k ∈ Finset.range (n + 1),
          (markedTotalLeaves k : R) * (markedTreeCount (n - k) : R)) =
        ∑ k ∈ Finset.range (n + 1),
          (markedTreeCount k : R) * (markedTotalLeaves (n - k) : R) := by
      rw [← hrefl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]
    rw [hrefl', ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hrhs : (coeff n (X * PowerSeries.C Polynomial.X + 2 * X * markedLeafSeries R -
        X ^ 2 * PowerSeries.C Polynomial.X + markedLeafSeries R ^ 2)).derivative.eval 1 =
      coeff n (X + 2 * X * markedTotalLeavesSeries R - X ^ 2 +
        2 * markedTreeSeries R * markedTotalLeavesSeries R) := by
    have hd_add : ∀ p q : Polynomial R,
        (p + q).derivative.eval 1 = p.derivative.eval 1 + q.derivative.eval 1 :=
      fun p q ↦ by simp
    have hd_sub : ∀ p q : Polynomial R,
        (p - q).derivative.eval 1 = p.derivative.eval 1 - q.derivative.eval 1 :=
      fun p q ↦ by simp
    have hc_split : coeff n (X * PowerSeries.C Polynomial.X + 2 * X * markedLeafSeries R -
        X ^ 2 * PowerSeries.C Polynomial.X + markedLeafSeries R ^ 2) =
        coeff n (X * PowerSeries.C Polynomial.X) + coeff n (2 * X * markedLeafSeries R) -
          coeff n (X ^ 2 * PowerSeries.C Polynomial.X) + coeff n (markedLeafSeries R ^ 2) := by
      simp only [map_add, map_sub]
    rw [hc_split, hd_add, hd_sub, hd_add, hsq_deriv,
      hXu, coeff_C_mul, h2X, mul_assoc, coeff_C_mul, hX2u, coeff_C_mul]
    have h1 : (Polynomial.X * coeff n (X : (Polynomial R)⟦X⟧)).derivative.eval 1 =
        coeff n (X : R⟦X⟧) := by
      rw [coeff_X, coeff_X]; split_ifs <;> simp
    have h2 : ((2 : Polynomial R) * coeff n (X * markedLeafSeries R)).derivative.eval 1 =
        coeff n (2 * X * markedTotalLeavesSeries R) := by
      have h2R : (2 : R⟦X⟧) * X = PowerSeries.C 2 * X := by
        rw [← map_ofNat PowerSeries.C 2]
      rw [h2R, mul_assoc, coeff_C_mul]
      rcases n with _ | m
      · simp
      · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_markedLeafSeries,
          coeff_markedTotalLeavesSeries,
          show (2 : Polynomial R) = Polynomial.C 2 by rw [← map_ofNat Polynomial.C 2],
          Polynomial.derivative_C_mul,
          Polynomial.eval_mul, Polynomial.eval_C, derivative_eval_one_markedLeafPoly]
    have h3 : (Polynomial.X * coeff n (X ^ 2 : (Polynomial R)⟦X⟧)).derivative.eval 1 =
        coeff n (X ^ 2 : R⟦X⟧) := by
      rcases n with _ | _ | m
      · simp [sq]
      · simp [sq]
      · rw [sq, sq, coeff_succ_X_mul, coeff_succ_X_mul, coeff_X, coeff_X]
        split_ifs <;> simp
    rw [h1, h2, h3]
    simp only [map_add, map_sub]
  rw [hlhs, hrhs] at hquad
  have hgoal : coeff n ((1 - X - 2 * markedTreeSeries R) * markedTotalLeavesSeries R -
      X * (1 - X - markedTreeSeries R)) = 0 := by
    have hid : (1 - X - 2 * markedTreeSeries R) * markedTotalLeavesSeries R -
        X * (1 - X - markedTreeSeries R) =
        (markedTotalLeavesSeries R + X * markedTreeSeries R + X * markedTotalLeavesSeries R) -
          (X + 2 * X * markedTotalLeavesSeries R - X ^ 2 +
            2 * markedTreeSeries R * markedTotalLeavesSeries R) := by ring
    rw [hid, map_sub, hquad, sub_self]
  rw [map_sub, sub_eq_zero] at hgoal
  exact hgoal

/-- First closed-form identity of `main.tex:857`:
$$2 L(z) = z + \frac{z - z^2}{\sqrt{1 - 6z + 5z^2}}.$$ -/
theorem two_mul_markedTotalLeavesSeries_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * markedTotalLeavesSeries R =
      X + (X - X ^ 2) * Ring.inverse (posSqrt (1 - 6 * X + 5 * X ^ 2)) := by
  set A := markedTreeSeries R
  set L := markedTotalLeavesSeries R
  set sq := posSqrt (1 - 6 * X + 5 * X ^ 2 : R⟦X⟧)
  have h2A := two_mul_markedTreeSeries_eq_sub_posSqrt R
  have hrel := one_sub_X_sub_two_mul_markedTreeSeries_mul_leaves R
  have h1 : 1 - X - 2 * A = sq := by linear_combination -h2A
  have h2 : 2 * (1 - X - A) = (1 - X) + sq := by linear_combination -h2A
  have hmul : sq * (2 * L) = X * sq + (X - X ^ 2) := by
    calc sq * (2 * L)
      _ = 2 * ((1 - X - 2 * A) * L) := by rw [← h1]; ring
      _ = 2 * (X * (1 - X - A)) := by rw [hrel]
      _ = X * (2 * (1 - X - A)) := by ring
      _ = X * ((1 - X) + sq) := by rw [h2]
      _ = X * sq + (X - X ^ 2) := by ring
  have hunit : IsUnit sq := isUnit_iff_constantCoeff.mpr (by simp [sq])
  calc 2 * L
    _ = (2 * L) * (sq * Ring.inverse sq) := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (sq * (2 * L)) * Ring.inverse sq := by ring
    _ = (X * sq + (X - X ^ 2)) * Ring.inverse sq := by rw [hmul]
    _ = X * (sq * Ring.inverse sq) + (X - X ^ 2) * Ring.inverse sq := by ring
    _ = X + (X - X ^ 2) * Ring.inverse sq := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Second closed-form identity of `main.tex:857`:
$$(1 - v)\, L(z) = z, \qquad L(z) = \frac{z}{1 - v} \quad (v = \mathrm{unaryBinaryParam}\, R\, 1).$$
-/
theorem one_sub_param_mul_markedTotalLeavesSeries (R : Type*) [CommRing R] :
    (1 - unaryBinaryParam R 1) * markedTotalLeavesSeries R = X := by
  set v := unaryBinaryParam R 1
  set L := markedTotalLeavesSeries R
  have hrel := one_sub_X_sub_two_mul_markedTreeSeries_mul_leaves R
  rw [markedTreeSeries_eq_X_mul_one_add_param] at hrel
  have hv_eq : X * (1 + 3 * v + v ^ 2) = v := by
    have h := (unaryBinaryParam_eq_X_mul_quad R 1).symm
    simpa [v, show ((1 + 2 : ℕ) : R⟦X⟧) = 3 by norm_num] using h
  have hcomb : (1 + 3 * v + v ^ 2) *
      ((1 - X - 2 * (X * (1 + v))) * L - X * (1 - X - X * (1 + v))) =
      (1 + v) * ((1 - v) * L - X) := by
    linear_combination -((3 + 2 * v) * L - (2 + v) * X) * hv_eq
  have hprod : (1 + v) * ((1 - v) * L - X) = 0 := by
    rw [← hcomb, sub_eq_zero.mpr hrel, mul_zero]
  have hunit_add : IsUnit (1 + v) :=
    isUnit_iff_constantCoeff.mpr (by simp [v])
  have hzero : (1 - v) * L - X = 0 := by
    calc (1 - v) * L - X
      _ = (Ring.inverse (1 + v) * (1 + v)) * ((1 - v) * L - X) := by
          rw [Ring.inverse_mul_cancel _ hunit_add, one_mul]
      _ = Ring.inverse (1 + v) * ((1 + v) * ((1 - v) * L - X)) := by ring
      _ = 0 := by rw [hprod, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Explicit inverse form $L(z) = z (1 - v)^{-1}$ (`main.tex:857`). -/
theorem markedTotalLeavesSeries_eq_X_mul_inv (R : Type*) [CommRing R] :
    markedTotalLeavesSeries R = X * Ring.inverse (1 - unaryBinaryParam R 1) := by
  have h := one_sub_param_mul_markedTotalLeavesSeries R
  have hunit : IsUnit (1 - unaryBinaryParam R 1) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  calc markedTotalLeavesSeries R
    _ = (Ring.inverse (1 - unaryBinaryParam R 1) * (1 - unaryBinaryParam R 1)) *
          markedTotalLeavesSeries R := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
    _ = Ring.inverse (1 - unaryBinaryParam R 1) *
          ((1 - unaryBinaryParam R 1) * markedTotalLeavesSeries R) := by ring
    _ = X * Ring.inverse (1 - unaryBinaryParam R 1) := by rw [h, mul_comm]

/-- Average number of leaves among all marked ordered trees with `n` nodes. -/
noncomputable def markedAverageLeaves (n : ℕ) : ℝ :=
  (markedTotalLeaves n : ℝ) / (markedTreeCount n : ℝ)

private lemma analyticTotalLeaves_jet (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - analyticUBParam 1 z)⁻¹) 0 / (n.factorial : ℂ) =
      (markedTotalLeaves (n + 1) : ℂ) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  let g : ℂ → ℂ := fun z ↦ (1 - analyticUBParam 1 z)⁻¹
  have hg_diff : DifferentiableOn ℂ g D := by
    refine ((differentiableOn_const 1).sub
      (differentiableOn_analyticUBParam 1)).inv fun z hz h0 ↦ ?_
    have hn := norm_analyticUBParam_lt_one 1 hz
    have h1 : analyticUBParam 1 z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos 1).le
    ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter 1))
  have han_g : AnalyticAt ℂ g 0 := (hg_diff.analyticOnNhd hopen) 0 h0D
  have han_1sub : AnalyticAt ℂ (fun z : ℂ ↦ 1 - analyticUBParam 1 z) 0 :=
    analyticAt_const.sub (analyticAt_zero_analyticUBParam 1)
  have hev : (fun z : ℂ ↦ (1 - analyticUBParam 1 z) * g z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hopen.mem_nhds h0D] with z hz
    have hn := norm_analyticUBParam_lt_one 1 hz
    have hne : 1 - analyticUBParam 1 z ≠ 0 := fun h0 ↦ by
      have h1 : analyticUBParam 1 z = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
    exact mul_inv_cancel₀ hne
  have hprod_jet := analyticJetAtZero_congr hev
  rw [analyticJetAtZero_mul han_1sub han_g, analyticJetAtZero_sub analyticAt_const
    (analyticAt_zero_analyticUBParam 1), analyticJetAtZero_one,
    analyticJetAtZero_analyticUBParam] at hprod_jet
  have hunit : IsUnit (1 - unaryBinaryParam ℂ 1) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hg_eq_inv : analyticJetAtZero g = Ring.inverse (1 - unaryBinaryParam ℂ 1) := by
    calc analyticJetAtZero g
      _ = (Ring.inverse (1 - unaryBinaryParam ℂ 1) * (1 - unaryBinaryParam ℂ 1)) *
            analyticJetAtZero g := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
      _ = Ring.inverse (1 - unaryBinaryParam ℂ 1) *
            ((1 - unaryBinaryParam ℂ 1) * analyticJetAtZero g) := by ring
      _ = Ring.inverse (1 - unaryBinaryParam ℂ 1) := by rw [hprod_jet, mul_one]
  change iteratedDeriv n g 0 / (n.factorial : ℂ) = _
  rw [← coeff_analyticJetAtZero, hg_eq_inv, ← coeff_succ_X_mul,
    ← markedTotalLeavesSeries_eq_X_mul_inv, coeff_markedTotalLeavesSeries]

private lemma markedTotalLeaves_succ_isEquivalent :
    (fun n : ℕ ↦ (markedTotalLeaves (n + 1) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (5 : ℝ) ^ n / (Real.sqrt 5 * Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  set ρ : ℂ := (ubRadius 1 : ℂ)
  let g : ℂ → ℂ := fun z ↦ (1 - analyticUBParam 1 z)⁻¹
  have hg_diff : DifferentiableOn ℂ g D := by
    refine ((differentiableOn_const 1).sub
      (differentiableOn_analyticUBParam 1)).inv fun z hz h0 ↦ ?_
    have hn := norm_analyticUBParam_lt_one 1 hz
    have h1 : analyticUBParam 1 z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
  have hρ_val : ρ = ((1 / 5 : ℝ) : ℂ) := by dsimp [ρ]; rw [ubRadius_def]; push_cast; norm_num
  let pFun : ℂ → ℂ := fun z ↦ (1 - z) ^ (1 / 2 : ℂ)
  have hp_slit_ρ : 1 - ρ ∈ Complex.slitPlane := by
    rw [hρ_val]; refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_); norm_num
  have hp_cont : ContinuousAt pFun ρ :=
    (((differentiableAt_const 1).sub differentiableAt_id).cpow_const hp_slit_ρ).continuousAt
  have hp_ρ_val : pFun ρ = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
    have h1 : 1 - ρ = ((4 / 5 : ℝ) : ℂ) := by rw [hρ_val]; push_cast; norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp [pFun]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt4]
  have hexp : (fun z : ℂ ↦ g z - (1 / 2 : ℂ) -
      ((1 / Real.sqrt 5 : ℝ) : ℂ) * (1 - z / ρ) ^ ((-1 / 2 : ℝ) : ℂ))
      =o[𝓝[D] ρ] fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (-1 / 2 : ℝ) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have htend : Tendsto (fun z : ℂ ↦ ‖pFun z - pFun ρ‖ / 2) (𝓝 ρ) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ ‖pFun z - pFun ρ‖) (𝓝 ρ) (𝓝 0) := by
        simpa using (hp_cont.sub (continuousAt_const (y := pFun ρ))).norm.tendsto
      simpa using h0.div_const 2
    filter_upwards [nhdsWithin_le_nhds (htend.eventually (gt_mem_nhds hε)),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (ubRadius_ne_zero 1)), self_mem_nhdsWithin]
      with z hz hz_ne0 hzD
    have hq_slit : 1 - z / ρ ∈ Complex.slitPlane :=
      one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos 1).le hzD
    have hq_ne0 : 1 - z / ρ ≠ 0 := Complex.slitPlane_ne_zero hq_slit
    have hq_ne : (1 - z / ρ) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      exact hq_ne0 ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have h15 : 1 - ((1 : ℂ) + 4) * z = 1 - z / ρ := by
      rw [hρ_val]; push_cast; field_simp; ring
    have hpq_ne : pFun z + (1 - z / ρ) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have hu0 : analyticUBParam 1 z = 0 := by
        rw [analyticUBParam_def]; simp only [Nat.cast_one, one_mul, h15]
        change (pFun z - (1 - z / ρ) ^ (1 / 2 : ℂ)) /
          (pFun z + (1 - z / ρ) ^ (1 / 2 : ℂ)) = 0
        rw [h0, div_zero]
      have hq_eq := analyticUBParam_quad_eq 1 hzD
      rw [hu0] at hq_eq
      simp [hz_ne0] at hq_eq
    have hg_alg : g z - (1 / 2 : ℂ) -
        ((1 / Real.sqrt 5 : ℝ) : ℂ) * (1 - z / ρ) ^ ((-1 / 2 : ℝ) : ℂ) =
        ((pFun z - pFun ρ) / 2) * (1 - z / ρ) ^ ((-1 / 2 : ℝ) : ℂ) := by
      set q := (1 - z / ρ) ^ (1 / 2 : ℂ)
      have hinv_q : q⁻¹ = (1 - z / ρ) ^ ((-1 / 2 : ℝ) : ℂ) := by
        dsimp [q]; rw [← Complex.cpow_neg]; congr 1; push_cast; ring
      have h1sub : 1 - (pFun z - q) / (pFun z + q) = 2 * q / (pFun z + q) := by
        field_simp [hpq_ne]; ring
      have hg_val : g z = (pFun z + q) / (2 * q) := by
        dsimp [g]; rw [analyticUBParam_def]; simp only [Nat.cast_one, one_mul, h15]
        change (1 - (pFun z - q) / (pFun z + q))⁻¹ = _
        rw [h1sub, inv_div]
      rw [hg_val, ← hinv_q, hp_ρ_val]
      have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hq_ne, h5_ne]; ring
    have hpos : 0 < ‖1 - z / ρ‖ := norm_pos_iff.mpr hq_ne0
    have hnorm_q : ‖(1 - z / ρ) ^ ((-1 / 2 : ℝ) : ℂ)‖ = ‖1 - z / ρ‖ ^ (-1 / 2 : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero hq_ne0, Complex.norm_exp, Complex.mul_re, Complex.log_re,
        Complex.ofReal_re, Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero,
        Real.rpow_def_of_pos hpos]
    rw [hg_alg, norm_mul, norm_div, Complex.norm_ofNat, hnorm_q,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact mul_le_mul_of_nonneg_right hz.le (Real.rpow_nonneg hpos.le _)
  have hα : ∀ k : ℕ, ((1 / 2 : ℝ) : ℂ) ≠ -(k : ℂ) := by
    intro k hk; have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_ne : ((1 / Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have heqC := isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    (a₀ := (1 / 2 : ℂ)) (α := ((1 / 2 : ℝ) : ℂ))
    (ubDeltaAngle_pos 1) (ubDeltaAngle_lt_pi_div_two 1) (one_lt_ubDeltaOuter 1)
    hc_ne (ubRadius_ne_zero 1) hα hg_diff
    (hexp.congr'
      (Eventually.of_forall fun z ↦ by
        rw [show -((1 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring])
      (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [Complex.ofReal_re, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring]))
  have heqR : (fun n : ℕ ↦ ((markedTotalLeaves (n + 1) : ℝ) : ℂ)) ~[atTop]
      fun n : ℕ ↦ (((5 : ℝ) ^ n /
        (Real.sqrt 5 * Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine (heqC.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · change iteratedDeriv n g 0 / (n.factorial : ℂ) = _
      rw [analyticTotalLeaves_jet]; push_cast; rfl
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hG : Complex.Gamma ((1 / 2 : ℝ) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
      have hpow_n : (n : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) =
          ((((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [show ((1 / 2 : ℝ) : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le]
      have hρ_pow : ((ubRadius 1 : ℂ) ^ n)⁻¹ = (((5 : ℝ) ^ n : ℝ) : ℂ) := by
        rw [ubRadius_def]
        push_cast
        rw [show (1 : ℂ) + 4 = 5 by norm_num, inv_pow, inv_inv]
      rw [hG, hpow_n, hρ_pow]
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hn_ne : (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hpi_ne, h5_ne, hn_ne]
  have hlo := heqR.isLittleO
  change (fun n : ℕ ↦ (markedTotalLeaves (n + 1) : ℝ) - _) =o[atTop] _
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro ε hε
  filter_upwards [hlo hε] with n hn
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

/-- Repaired asymptotic average number of leaves in a random marked ordered tree of size `n`
(`main.tex:860–863`, Erratum 3):
$$\mathrm{markedAverageLeaves}(n) \sim \frac{2}{5}\, n.$$ -/
theorem markedAverageLeaves_isEquivalent :
    markedAverageLeaves ~[atTop] fun n : ℕ ↦ (2 / 5 : ℝ) * (n : ℝ) := by
  have hnum := markedTotalLeaves_succ_isEquivalent
  have hden := unaryBinaryCount_isEquivalent 1
  have hdiv_succ : (fun m : ℕ ↦ markedAverageLeaves (m + 1)) ~[atTop]
      fun m : ℕ ↦ (2 / 5 : ℝ) * (m : ℝ) := by
    have hq := hnum.div hden
    refine (hq.congr_left (Eventually.of_forall fun m ↦ ?_)).congr_right ?_
    · unfold markedAverageLeaves; rw [markedTreeCount_succ]; rfl
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have h1 : ((1 : ℝ) + 4) ^ ((m : ℝ) + 1 / 2) = (5 : ℝ) ^ m * Real.sqrt 5 := by
        rw [show (1 : ℝ) + 4 = 5 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast,
          Real.sqrt_eq_rpow]
      have hm_rpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hm_pos, Real.rpow_one]
      have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
      have hm12_ne : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have h5m_ne : (5 : ℝ) ^ m ≠ 0 := by positivity
      simp only [Pi.div_apply, Nat.cast_one]
      rw [h1, hm_rpow]
      field_simp [hpi_ne, h5_ne, hm12_ne, h5m_ne]
      nlinarith [hsq5]
  have hne_succ : ∀ᶠ m : ℕ in atTop, (2 / 5 : ℝ) * (m : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m _
    positivity
  have ht_succ := (Asymptotics.isEquivalent_iff_tendsto_one hne_succ).mp hdiv_succ
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + 1)).mono fun n hn ↦ by omega
  have ht_shift := ht_succ.comp hsub1
  have hrat : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
      rwa [sub_zero] at h
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']
  have hprod := ht_shift.mul hrat
  rw [mul_one] at hprod
  have hne_n : ∀ᶠ n : ℕ in atTop, (2 / 5 : ℝ) * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne_n).mpr (hprod.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnm1 : (n - 1) + 1 = n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    positivity
  simp only [Pi.div_apply, Function.comp_apply, hnm1]
  field_simp [hn_ne, hnm1_ne]

/-- Formal refutation of the arithmetic slip $\mathrm{markedAverageLeaves}(n) \sim \frac{n}{10}$
printed at `main.tex:95, 862` (Erratum 3). -/
theorem not_markedAverageLeaves_isEquivalent_div_ten :
    ¬ (markedAverageLeaves ~[atTop] fun n : ℕ ↦ (n : ℝ) / 10) := by
  intro hbad
  have htrans := markedAverageLeaves_isEquivalent.symm.trans hbad
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 10 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  have hlim1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp htrans
  have hlim4 : Tendsto (fun n : ℕ ↦ ((2 / 5 : ℝ) * (n : ℝ)) / ((n : ℝ) / 10))
      atTop (𝓝 (4 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]; ring
  have heq : (4 : ℝ) = 1 := tendsto_nhds_unique hlim4 hlim1
  norm_num at heq

end Papers.arxiv_2106_14782
