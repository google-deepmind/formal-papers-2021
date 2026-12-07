module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Lappo, Noah A. Rosenberg, "A lattice
   structure for ancestral configurations arising from the relationship between gene trees and
   species trees", arXiv:2111.10456 (v3), https://arxiv.org/abs/2111.10456, DOI:
   https://doi.org/10.1016/j.dam.2023.09.033. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10456.PathInterleaving
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Specific Tree Families, Caterpillar Root-Join Counting, and Non-Associativity

This module formalizes Section 8 of Egor Lappo (Alimpiev) and Noah A.
Rosenberg, *A lattice structure for ancestral configurations arising from the relationship between
gene trees and species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Pseudocaterpillars**: $\mathcal{P}_n$, $(n, p)$-pseudocaterpillars,
   $D(\mathcal{P}_n) \simeq D(\mathcal{C}_{n-2}) \widehat{\square} I \simeq P_{n-2} \square
   P_2$, closed-form counts, and Table 3.
2. **Bicaterpillars and Proposition 8**: $\mathcal{C}_{p,q}$, $\mathcal{C}_{n,n}$,
   $D(\mathcal{C}_{p,q}) \simeq D(\mathcal{C}_p) \widehat{\square} D(\mathcal{C}_q) \simeq P_p
   \square P_q$, Table 4, and both the
   lattice-path proof (`digraphPath_hatBox_caterpillar_card`,
   `numLabeledHistories_branch_shiftCaterpillar`) and structural caterpillar form
   (`numLabeledHistories_branch_caterpillar`) of Proposition 8.
3. **Lodgepoles and modified lodgepoles**:
   $\mathcal{L}_n$ and $\mathcal{M}_n$, iterated $\widehat{\square}$ decompositions,
   double-factorial history counts,
   $h(\mathcal{M}_n) \ne 3 \cdot 2^n - 2$ ($n \ge 1$), and Tables 5–6.
4. **Balanced trees and non-associativity**: $\mathcal{B}_n$, quadratic
   recurrences, Steel's formula, Table 7,
   $D(\mathcal{B}_1) \simeq I$, $D(\mathcal{B}_{n+1}) \simeq D(\mathcal{B}_n) \widehat{\square}
   D(\mathcal{B}_n)$, explicit decompositions of $D(\mathcal{B}_3)$
   and $D(\mathcal{M}_3)$, and non-associativity of $\widehat{\square}$.

## Main declarations

- `Papers.arxiv_2111_10456.pseudocaterpillarTree`,
  `Papers.arxiv_2111_10456.pPseudocaterpillar`, `Papers.arxiv_2111_10456.table3_pcat_counts`
- `Papers.arxiv_2111_10456.bicaterpillarTree`, `Papers.arxiv_2111_10456.symBicaterpillarTree`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_bicaterpillarTree_hatBox_iso`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_bicaterpillarTree_iso`,
  `Papers.arxiv_2111_10456.digraphPath_hatBox_caterpillar_card`,
  `Papers.arxiv_2111_10456.numLabeledHistories_branch_shiftCaterpillar`,
  `Papers.arxiv_2111_10456.numLabeledHistories_branch_caterpillar`
- `Papers.arxiv_2111_10456.lodgepoleTree`, `Papers.arxiv_2111_10456.modLodgepoleTree`,
  `Papers.arxiv_2111_10456.numLabeledHistories_modLodgepoleTree_ne_numConfigs`,
  `Papers.arxiv_2111_10456.table5_lodgepole_counts`,
  `Papers.arxiv_2111_10456.table6_modLodgepole_counts`
- `Papers.arxiv_2111_10456.balancedTree`, `Papers.arxiv_2111_10456.table7_balanced_counts`,
  `Papers.arxiv_2111_10456.steel_formula_balancedTree_div`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_balancedTree_one_iso`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_balancedTree_succ_iso`,
  `Papers.arxiv_2111_10456.not_iso_balancedTree_self_hatBox`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_balancedTree3_iso`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_modLodgepoleTree3_iso`,
  `Papers.arxiv_2111_10456.hatBox_not_associative`,
  `Papers.arxiv_2111_10456.not_iso_balancedTree3_modLodgepoleTree3`

## Source correspondence

- `main.tex`:
  - Section 8.1 (`\label{sec:pcat_ex}`,
    lines 455–509): `pseudocaterpillarTree` .. `table3_pcat_counts`.
  - Section 8.2 (`\label{subsec:bicat_ex}`, Proposition 8 `\label{prop:house_with_caterpillar}`,
    lines
    512–577): `bicaterpillarTree` .. `numLabeledHistories_branch_caterpillar`.
  - Section 8.3 & 8.4 (`\label{subsec:lodg1_ex}`, lines 581–681): `lodgepoleTree` ..
    `table6_modLodgepole_counts`.
  - Section 8.5 (`\label{subsec:bal_ex}`, Eq. 10
    `\label{eq:decomp_balances}`, lines 686–743): `balancedTree` ..
    `not_iso_balancedTree3_modLodgepoleTree3`.

## Formalization Notes

1. **Section 8.4 (`\label{subsec:lodg2_ex}`, `main.tex` line
   638)**: in `arXiv:2111.10456v3`, the root-configuration count for $\mathcal{M}_n$ is printed
   with the labeled-history symbol as $h(\mathcal{M}_n) = 3 \cdot 2^n - 2$ instead of
   $c(\mathcal{M}_n) = 3 \cdot 2^n - 2$ (compare Table 6, line 648). As proved in
   `numMatchingAncestralConfigs_modLodgepoleTree`, `numLabeledHistories_modLodgepoleTree`, and
   `numLabeledHistories_modLodgepoleTree_ne_numConfigs`, $c(\mathcal{M}_n) = 3 \cdot 2^n - 2$
   whereas $h(\mathcal{M}_n) = (2n)!! \ne 3 \cdot 2^n - 2$ for every $n \ge 1$.
2. **Section 8.5, Eq. 10 (`\label{eq:decomp_balances}`, `main.tex`
   lines 721–723)**: in `arXiv:2111.10456v3`, the recursive decomposition for balanced trees is
   printed with index $n$ on both sides as $D(\mathcal{B}_n) = D(\mathcal{B}_n) \widehat{\square}
   D(\mathcal{B}_n)$ instead of $D(\mathcal{B}_n) = D(\mathcal{B}_{n-1}) \widehat{\square}
   D(\mathcal{B}_{n-1})$ for $n \ge 2$. As proved in `not_iso_balancedTree_self_hatBox`,
   $D(\mathcal{B}_n) \not\simeq D(\mathcal{B}_n) \widehat{\square} D(\mathcal{B}_n)$ since
   $(c(\mathcal{B}_n) + 1)^2 > c(\mathcal{B}_n)$; the sharp corrected recurrence is proved in
   `treeDigraphWithMax_balancedTree_succ_iso`.
-/

public section

open Finset Function Relation
open scoped Nat

namespace Papers.arxiv_2111_10456

section SpecificFamilies

/-! ### 1. Pseudocaterpillar Trees -/

/-- Pseudocaterpillar tree $\mathcal{P}_n$ ($n \ge 3$ leaves `0..n-1`) joining
$\mathcal{C}_{n-2}$ and cherry `(n - 2, n - 1)`. -/
@[expose] def pseudocaterpillarTree (n : ℕ) : BinaryTreeShape ℕ :=
  .branch (caterpillarTree (n - 2)) (.branch (.leaf (n - 2)) (.leaf (n - 1)))

lemma pseudocaterpillarTree_def (n : ℕ) : pseudocaterpillarTree n =
    .branch (caterpillarTree (n - 2)) (.branch (.leaf (n - 2)) (.leaf (n - 1))) := rfl

/-- Generalized $(n, p)$-pseudocaterpillar tree (`3 ≤ p ≤ n`) extending seed $\mathcal{P}_p$. -/
@[expose] def pPseudocaterpillar (n p : ℕ) : BinaryTreeShape ℕ :=
  caterpillarLikeFamily (pseudocaterpillarTree p) p (n - p)

lemma pPseudocaterpillar_def (n p : ℕ) :
    pPseudocaterpillar n p = caterpillarLikeFamily (pseudocaterpillarTree p) p (n - p) := rfl

@[simp] theorem pPseudocaterpillar_self (n : ℕ) :
    pPseudocaterpillar n n = pseudocaterpillarTree n := by
  rw [pPseudocaterpillar, Nat.sub_self, caterpillarLikeFamily_zero]
theorem leafFinset_pseudocaterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    leafFinset (pseudocaterpillarTree n) = range n := by
  rw [pseudocaterpillarTree, leafFinset_branch, leafFinset_caterpillarTree (by omega),
    leafFinset_branch, leafFinset_leaf, leafFinset_leaf]
  ext x; simp only [mem_union, mem_range, mem_singleton]; omega
theorem isLeafLabeledTree_pseudocaterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    IsLeafLabeledTree (pseudocaterpillarTree n) := by
  rw [pseudocaterpillarTree, isLeafLabeledTree_branch]
  refine ⟨isLeafLabeledTree_caterpillarTree _, by simp; omega, ?_⟩
  rw [leafFinset_caterpillarTree (by omega), leafFinset_branch, leafFinset_leaf, leafFinset_leaf]
  simp only [disjoint_union_right, disjoint_singleton_right, mem_range]; omega
theorem isLeafLabeledTree_pPseudocaterpillar {n p : ℕ} (hp : 3 ≤ p) :
    IsLeafLabeledTree (pPseudocaterpillar n p) :=
  isLeafLabeledTree_caterpillarLikeFamily (isLeafLabeledTree_pseudocaterpillarTree hp)
    (fun a ha ↦ by rw [leafFinset_pseudocaterpillarTree hp, mem_range] at ha; exact ha) (n - p)
@[simp] theorem numBranches_pseudocaterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    (pseudocaterpillarTree n).numBranches = n - 1 := by simp [pseudocaterpillarTree]; omega

/-- Decomposition $D(\mathcal{P}_n) \simeq D(\mathcal{C}_{n-2}) \widehat{\square} I$. -/
noncomputable def treeDigraphWithMax_pseudocaterpillarTree_iso {n : ℕ} (hn : 3 ≤ n) :
    (treeDigraphWithMax (pseudocaterpillarTree n)).Iso
      ((treeDigraphWithMax (caterpillarTree (n - 2))).hatBox unitGraph) := by
  have ht := isLeafLabeledTree_pseudocaterpillarTree hn; rw [pseudocaterpillarTree] at ht ⊢
  exact (treeDigraphWithMax_branch_iso ht).trans
    ((DigraphWithMax.Iso.refl _).hatBox (treeDigraphWithMax_cherry_iso_unitGraph (by omega)))

/-- Grid-product isomorphism $D(\mathcal{P}_n) \simeq P_{n-2} \square P_2$. -/
noncomputable def treeDigraphWithMax_pseudocaterpillarTree_path_iso {n : ℕ} (hn : 3 ≤ n) :
    (treeDigraphWithMax (pseudocaterpillarTree n)).Iso
      ((pathDigraphWM (n - 2)).boxProd (pathDigraphWM 2)) :=
  (treeDigraphWithMax_pseudocaterpillarTree_iso hn).trans
    (((treeDigraphWithMax_caterpillarTree_iso (n - 2) (by omega)).hat.trans
        ((pathDigraphWM_hat_iso (n - 3)).trans (pathDigraphWM_cast (by omega)))).boxProd
      (emptyGraph_hat_iso_unitGraph.symm.hat.trans
        ((emptyGraph_iso_pathDigraphWM_zero.hat.trans (pathDigraphWM_hat_iso 0)).hat.trans
          (pathDigraphWM_hat_iso 1))))

theorem numMatchingAncestralConfigs_pseudocaterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    numMatchingAncestralConfigs (pseudocaterpillarTree n) = 2 * (n - 2) := by
  have ht := isLeafLabeledTree_pseudocaterpillarTree hn; rw [pseudocaterpillarTree] at ht ⊢
  rw [numMatchingAncestralConfigs_branch ht, numMatchingAncestralConfigs_caterpillarTree,
    numMatchingAncestralConfigs_branch (by simp; omega),
    numMatchingAncestralConfigs_leaf, numMatchingAncestralConfigs_leaf]; omega

theorem numLabeledHistories_pseudocaterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    numLabeledHistories (pseudocaterpillarTree n) = n - 2 := by
  have ht := isLeafLabeledTree_pseudocaterpillarTree hn; rw [pseudocaterpillarTree] at ht ⊢
  rw [numLabeledHistories_branch ht, numLabeledHistories_caterpillarTree,
    numLabeledHistories_branch (by simp; omega), numLabeledHistories_leaf,
    numLabeledHistories_leaf]
  simp only [numBranches_caterpillarTree, BinaryTreeShape.numBranches_branch,
    BinaryTreeShape.numBranches_leaf, mul_one, zero_add]
  rw [show n - 2 - 1 + 1 = n - 2 by omega, ← Nat.choose_symm (by omega : n - 2 - 1 ≤ n - 2),
    show n - 2 - (n - 2 - 1) = 1 by omega, Nat.choose_one_right, Nat.choose_self, mul_one]

theorem numMatchingAncestralConfigs_pPseudocaterpillar {n p : ℕ} (hp : 3 ≤ p) (hpn : p ≤ n) :
    numMatchingAncestralConfigs (pPseudocaterpillar n p) = n + p - 4 := by
  rw [pPseudocaterpillar, numMatchingAncestralConfigs_caterpillarLikeFamily
    (isLeafLabeledTree_pseudocaterpillarTree hp)
    (fun a ha ↦ by rw [leafFinset_pseudocaterpillarTree hp, mem_range] at ha; exact ha),
    numMatchingAncestralConfigs_pseudocaterpillarTree hp]; omega

theorem numLabeledHistories_pPseudocaterpillar {n p : ℕ} (hp : 3 ≤ p) :
    numLabeledHistories (pPseudocaterpillar n p) = p - 2 := by
  rw [pPseudocaterpillar, numLabeledHistories_caterpillarLikeFamily
    (isLeafLabeledTree_pseudocaterpillarTree hp)
    (fun a ha ↦ by rw [leafFinset_pseudocaterpillarTree hp, mem_range] at ha; exact ha),
    numLabeledHistories_pseudocaterpillarTree hp]

private lemma pcat_pair (n : ℕ) (hn : 3 ≤ n) :
    (numMatchingAncestralConfigs (pseudocaterpillarTree n),
     numLabeledHistories (pseudocaterpillarTree n)) = (2 * (n - 2), n - 2) :=
  Prod.ext (numMatchingAncestralConfigs_pseudocaterpillarTree hn)
    (numLabeledHistories_pseudocaterpillarTree hn)

/-- Explicit values of $(c(\mathcal{P}_n), h(\mathcal{P}_n))$ for $n = 3, \dots, 8$. -/
theorem table3_pcat_counts :
    [3, 4, 5, 6, 7, 8].map (fun n ↦
      (numMatchingAncestralConfigs (pseudocaterpillarTree n),
       numLabeledHistories (pseudocaterpillarTree n))) =
    [(2, 1), (4, 2), (6, 3), (8, 4), (10, 5), (12, 6)] := by
  rw [List.map_cons, pcat_pair 3 (by decide), List.map_cons, pcat_pair 4 (by decide),
    List.map_cons, pcat_pair 5 (by decide), List.map_cons, pcat_pair 6 (by decide),
    List.map_cons, pcat_pair 7 (by decide), List.map_cons, pcat_pair 8 (by decide), List.map_nil]

/-! ### 2. Bicaterpillar Trees and Caterpillar Root-Join Counting -/

/-- General bicaterpillar tree $\mathcal{C}_{p,q}$ joining $\mathcal{C}_p$ and shifted
$\mathcal{C}_q$ at the root. -/
@[expose] def bicaterpillarTree (p q : ℕ) : BinaryTreeShape ℕ :=
  .branch (caterpillarTree p) (shiftTreeLabels p (caterpillarTree q))
/-- Symmetric bicaterpillar tree $\mathcal{C}_{n,n}$. -/
@[expose] def symBicaterpillarTree (n : ℕ) : BinaryTreeShape ℕ := bicaterpillarTree n n

theorem leafFinset_bicaterpillarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    leafFinset (bicaterpillarTree p q) = range (p + q) := by
  rw [bicaterpillarTree, leafFinset_branch, leafFinset_caterpillarTree hp,
    shiftTreeLabels_def, leafFinset_mapTreeLabels, leafFinset_caterpillarTree hq]
  ext x; simp only [mem_union, mem_range, mem_image]
  exact ⟨by rintro (hx | ⟨_, _, rfl⟩) <;> omega,
    fun hx ↦ if h : x < p then .inl h else .inr ⟨x - p, by omega, by omega⟩⟩
theorem isLeafLabeledTree_bicaterpillarTree {p q : ℕ} (hp : 1 ≤ p) :
    IsLeafLabeledTree (bicaterpillarTree p q) := by
  rw [bicaterpillarTree, isLeafLabeledTree_branch]
  refine ⟨isLeafLabeledTree_caterpillarTree p,
    isLeafLabeledTree_mapTreeLabels (shiftTreeLabels_arg_injective p)
      (isLeafLabeledTree_caterpillarTree q), ?_⟩
  rw [leafFinset_caterpillarTree hp, shiftTreeLabels_def, leafFinset_mapTreeLabels, disjoint_left]
  intro a ha hm; rw [mem_image] at hm; rcases hm with ⟨_, _, rfl⟩; rw [mem_range] at ha; omega

/-- Hat-product decomposition $D(\mathcal{C}_{p,q}) \simeq D(\mathcal{C}_p) \widehat{\square}
D(\mathcal{C}_q)$. -/
noncomputable def treeDigraphWithMax_bicaterpillarTree_hatBox_iso {p q : ℕ} (hp : 1 ≤ p) :
    (treeDigraphWithMax (bicaterpillarTree p q)).Iso
      ((treeDigraphWithMax (caterpillarTree p)).hatBox
        (treeDigraphWithMax (caterpillarTree q))) := by
  have ht := isLeafLabeledTree_bicaterpillarTree (q := q) hp
  rw [bicaterpillarTree, shiftTreeLabels_def] at ht ⊢
  exact (treeDigraphWithMax_branch_iso ht).trans
    ((DigraphWithMax.Iso.refl _).hatBox
      (treeDigraphWithMax_mapTreeLabels_iso (shiftTreeLabels_arg_injective p)
        (isLeafLabeledTree_caterpillarTree q)))
/-- Grid-product isomorphism $D(\mathcal{C}_{p,q}) \simeq P_p \square P_q$. -/
noncomputable def treeDigraphWithMax_bicaterpillarTree_iso {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (treeDigraphWithMax (bicaterpillarTree p q)).Iso
      ((pathDigraphWM p).boxProd (pathDigraphWM q)) :=
  (treeDigraphWithMax_bicaterpillarTree_hatBox_iso hp).trans
    (DigraphWithMax.Iso.boxProd
      ((treeDigraphWithMax_caterpillarTree_iso p hp).hat.trans
        ((pathDigraphWM_hat_iso (p - 1)).trans (pathDigraphWM_cast (by omega))))
      ((treeDigraphWithMax_caterpillarTree_iso q hq).hat.trans
        ((pathDigraphWM_hat_iso (q - 1)).trans (pathDigraphWM_cast (by omega)))))

theorem numMatchingAncestralConfigs_bicaterpillarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    numMatchingAncestralConfigs (bicaterpillarTree p q) = p * q := by
  have ht := isLeafLabeledTree_bicaterpillarTree (q := q) hp
  rw [bicaterpillarTree, shiftTreeLabels_def] at ht ⊢
  rw [numMatchingAncestralConfigs_branch ht, numMatchingAncestralConfigs_caterpillarTree,
    numMatchingAncestralConfigs_mapTreeLabels (shiftTreeLabels_arg_injective p)
      (isLeafLabeledTree_caterpillarTree q),
    numMatchingAncestralConfigs_caterpillarTree, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]
theorem numMatchingAncestralConfigs_symBicaterpillarTree {n : ℕ} (hn : 1 ≤ n) :
    numMatchingAncestralConfigs (symBicaterpillarTree n) = n ^ 2 := by
  rw [symBicaterpillarTree, numMatchingAncestralConfigs_bicaterpillarTree hn hn, sq]
theorem numLabeledHistories_bicaterpillarTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    numLabeledHistories (bicaterpillarTree p q) = (p + q - 2).choose (q - 1) := by
  have ht := isLeafLabeledTree_bicaterpillarTree (q := q) hp
  rw [bicaterpillarTree, shiftTreeLabels_def] at ht ⊢
  rw [numLabeledHistories_branch ht, numLabeledHistories_caterpillarTree,
    numLabeledHistories_mapTreeLabels (shiftTreeLabels_arg_injective p)
      (isLeafLabeledTree_caterpillarTree q),
    numLabeledHistories_caterpillarTree, numBranches_caterpillarTree, numBranches_mapTreeLabels,
    numBranches_caterpillarTree, mul_one, mul_one,
    show p - 1 + (q - 1) = p + q - 2 by omega, ← Nat.choose_symm (by omega : p - 1 ≤ p + q - 2),
    show p + q - 2 - (p - 1) = q - 1 by omega]
theorem numLabeledHistories_symBicaterpillarTree {n : ℕ} (hn : 1 ≤ n) :
    numLabeledHistories (symBicaterpillarTree n) = (2 * n - 2).choose (n - 1) := by
  rw [symBicaterpillarTree, numLabeledHistories_bicaterpillarTree hn hn, two_mul]
private lemma bicat_pair (n : ℕ) (hn : 1 ≤ n) :
    (numMatchingAncestralConfigs (symBicaterpillarTree n),
     numLabeledHistories (symBicaterpillarTree n)) = (n ^ 2, (2 * n - 2).choose (n - 1)) :=
  Prod.ext (numMatchingAncestralConfigs_symBicaterpillarTree hn)
    (numLabeledHistories_symBicaterpillarTree hn)

/-- Explicit values of $(c(\mathcal{C}_{n,n}), h(\mathcal{C}_{n,n}))$ for $n = 1, \dots, 6$. -/
theorem table4_bicat_counts :
    [1, 2, 3, 4, 5, 6].map (fun n ↦
      (numMatchingAncestralConfigs (symBicaterpillarTree n),
       numLabeledHistories (symBicaterpillarTree n))) =
    [(1, 1), (4, 2), (9, 6), (16, 20), (25, 70), (36, 252)] := by
  rw [List.map_cons, bicat_pair 1 (by decide), List.map_cons, bicat_pair 2 (by decide),
    List.map_cons, bicat_pair 3 (by decide), List.map_cons, bicat_pair 4 (by decide),
    List.map_cons, bicat_pair 5 (by decide), List.map_cons, bicat_pair 6 (by decide),
    List.map_nil]; decide

/-- Lattice-path cardinality formula for maximal directed paths in
$D(S) \widehat{\square} D(\mathcal{C}_p)$ obtained by interleaving paths in $\widehat{D(S)}$ with
$p - 1$ steps along $P_p$. -/
theorem digraphPath_hatBox_caterpillar_card {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) {p : ℕ} (hp : 1 ≤ p) :
    Nat.card (DigraphPath
      ((treeDigraphWithMax S).hatBox (treeDigraphWithMax (caterpillarTree p))).digraph
      (hatBottom S hS, hatBottom (caterpillarTree p) (isLeafLabeledTree_caterpillarTree p))
      (none, none)) =
    (S.numBranches + p - 1).choose (p - 1) *
      Nat.card (DigraphPath (treeDigraphWithMax S).hat.digraph (hatBottom S hS) none) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let hc := isLeafLabeledTree_caterpillarTree (k + 1)
  let ep := (treeDigraphWithMax_caterpillarTree_iso (k + 1) hp).hat.trans
    (pathDigraphWM_hat_iso k)
  let ebox := (DigraphWithMax.Iso.refl (treeDigraphWithMax S).hat).boxProd ep
  have hmax_p : ep.toIso none = Fin.last k := by
    have h := ep.map_max?
    change Option.map ep.toIso (some none) = some (Fin.last k) at h; simpa using h
  have hmin_p : ep.toIso (hatBottom (caterpillarTree (k + 1)) hc) = 0 :=
    isMinimalNode_map ep.toIso (isMinimalNode_treeDigraphWithMax_hat hc)
      (isMinimalNode_pathDigraph k).1
  have hbot_eq : ebox.toIso (hatBottom S hS, hatBottom (caterpillarTree (k + 1)) hc) =
      (hatBottom S hS, 0) := by
    rw [DigraphWithMax.Iso.boxProd_toIso_apply, DigraphWithMax.Iso.refl_toIso_apply, hmin_p]
  have htop_eq : ebox.toIso (none, none) = (none, Fin.last k) := by
    rw [DigraphWithMax.Iso.boxProd_toIso_apply, DigraphWithMax.Iso.refl_toIso_apply, hmax_p]
  have esig := ((DigraphPath.isoCongr ebox.toIso _ _).trans
    (DigraphPath.cast rfl hbot_eq htop_eq)).trans
    (digraphPath_boxProd_pathDigraph_equiv (treeDigraphWithMax S).hat.digraph
      (hatBottom S hS) none k)
  let B := {bs : List Bool // bs.count false = S.numBranches ∧ bs.count true = k}
  have eprod : (Σ q : DigraphPath (treeDigraphWithMax S).hat.digraph (hatBottom S hS) none,
      {bs : List Bool // bs.count false + 1 = q.vertices.length ∧ bs.count true = k}) ≃
      (DigraphPath (treeDigraphWithMax S).hat.digraph (hatBottom S hS) none × B) :=
    ⟨fun ⟨q, ⟨bs, h1, h2⟩⟩ ↦
       (q, ⟨bs, by rw [length_digraphPath_treeDigraphWithMax_hat hS q] at h1; omega, h2⟩),
     fun ⟨q, ⟨bs, h1, h2⟩⟩ ↦
       ⟨q, ⟨bs, by rw [length_digraphPath_treeDigraphWithMax_hat hS q]; omega, h2⟩⟩,
     fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl, fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl⟩
  rw [DigraphWithMax.hatBox_def, Nat.card_congr (esig.trans eprod), Nat.card_prod,
    natCard_boolList_count, Nat.mul_comm,
    show S.numBranches + (k + 1) - 1 = S.numBranches + k by omega]; rfl

/-- Labeled-history count for joining a tree `S` with a label-shifted caterpillar $\mathcal{C}_p$
at the root, proved directly via Hasse-diagram path interleaving without Steel's formula. -/
theorem numLabeledHistories_branch_shiftCaterpillar {S : BinaryTreeShape ℕ}
    (hS : IsLeafLabeledTree S) {k p : ℕ} (hp : 1 ≤ p)
    (ht : IsLeafLabeledTree (.branch S (shiftTreeLabels k (caterpillarTree p)))) :
    numLabeledHistories (.branch S (shiftTreeLabels k (caterpillarTree p))) =
      (S.numBranches + p - 1).choose (p - 1) * numLabeledHistories S := by
  classical
  let R := shiftTreeLabels k (caterpillarTree p)
  have hR := isLeafLabeledTree_mapTreeLabels (shiftTreeLabels_arg_injective k)
    (isLeafLabeledTree_caterpillarTree p)
  have hB : IsBranch (.branch S R) := isBranch_branch S R
  let e_iso := treeDigraphWithMax_branch_iso ht
  have hmax_top : e_iso.toIso (topRootConfig ht hB) = (none, none) := by
    have h := e_iso.map_max?
    rw [treeDigraphWithMax_max?_of_branch ht hB, DigraphWithMax.hatBox_max?,
      Option.map_some, Option.some.injEq] at h; exact h
  have hmin_bot : e_iso.toIso (botRootConfig ht hB) = (hatBottom S hS, hatBottom R hR) :=
    isMinimalNode_map e_iso.toIso (isMinimalNode_treeDigraph_bot ht hB)
      (isMinimalNode_digraphBoxProd (isMinimalNode_treeDigraphWithMax_hat hS)
        (isMinimalNode_treeDigraphWithMax_hat hR)).1
  let e_R := (treeDigraphWithMax_mapTreeLabels_iso (shiftTreeLabels_arg_injective k)
    (isLeafLabeledTree_caterpillarTree p)).hat
  have hmin_R : e_R.toIso (hatBottom R hR) =
      hatBottom (caterpillarTree p) (isLeafLabeledTree_caterpillarTree p) :=
    isMinimalNode_map e_R.toIso (isMinimalNode_treeDigraphWithMax_hat hR)
      (isMinimalNode_treeDigraphWithMax_hat (isLeafLabeledTree_caterpillarTree p)).1
  have hmax_R : e_R.toIso none = none := by
    have h := e_R.map_max?
    change Option.map e_R.toIso (some none) = some none at h; simpa using h
  let e_boxR := ((DigraphWithMax.Iso.refl (treeDigraphWithMax S).hat).boxProd e_R).toIso
  have e_lhs : LabeledHistory (.branch S R) ≃
      DigraphPath ((treeDigraphWithMax S).hatBox (treeDigraphWithMax (caterpillarTree p))).digraph
        (hatBottom S hS, hatBottom (caterpillarTree p) (isLeafLabeledTree_caterpillarTree p))
        (none, none) :=
    (digraphPathEquivLabeledHistory ht hB).symm.trans
      ((maximalDigraphPathEquivDigraphPath ht hB).trans
        ((DigraphPath.isoCongr e_iso.toIso _ _).trans ((DigraphPath.isoCongr e_boxR _ _).trans
          (DigraphPath.cast rfl
            (by rw [hmin_bot, DigraphWithMax.Iso.boxProd_toIso_apply,
              DigraphWithMax.Iso.refl_toIso_apply, hmin_R])
            (by rw [hmax_top, DigraphWithMax.Iso.boxProd_toIso_apply,
              DigraphWithMax.Iso.refl_toIso_apply, hmax_R])))))
  have hcard_eq : ∀ T : BinaryTreeShape ℕ, Nat.card (LabeledHistory T) = numLabeledHistories T :=
    fun T ↦ by rw [Nat.card_congr (LabeledHistory.equivSubtype T), Nat.card_eq_fintype_card,
      Fintype.card_coe, numLabeledHistories_def]
  rw [← hcard_eq (.branch S R), ← hcard_eq S, Nat.card_congr e_lhs,
    Nat.card_congr (digraphPath_treeDigraphWithMax_hat_equiv_labeledHistory hS).symm]
  exact digraphPath_hatBox_caterpillar_card hS hp

/-- Labeled-history count for any uniquely leaf-labeled binary tree `.branch S C` whose right
root-subtree `C` satisfies `IsCaterpillarTree C`. -/
theorem numLabeledHistories_branch_caterpillar {α : Type*} [DecidableEq α]
    {S C : BinaryTreeShape α} (ht : IsLeafLabeledTree (.branch S C))
    (hC : IsCaterpillarTree C) :
    numLabeledHistories (.branch S C) =
      (S.numBranches + (C.numBranches + 1) - 1).choose ((C.numBranches + 1) - 1) *
        numLabeledHistories S := by
  rw [numLabeledHistories_branch ht,
    hC.numLabeledHistories_eq_one (isLeafLabeledTree_branch.mp ht).2.1, mul_one]; congr 1
  rw [show S.numBranches + (C.numBranches + 1) - 1 = S.numBranches + C.numBranches by omega,
    show C.numBranches + 1 - 1 = C.numBranches by omega, Nat.choose_symm_add]

/-! ### 3. Lodgepole and Modified Lodgepole Trees -/

private def iterCherryTree (base : BinaryTreeShape ℕ) (m₀ : ℕ) : ℕ → BinaryTreeShape ℕ
  | 0 => base
  | n + 1 => .branch (iterCherryTree base m₀ n)
      (.branch (.leaf (m₀ + 2 * n)) (.leaf (m₀ + 2 * n + 1)))

private lemma leafFinset_iterCherryTree {base : BinaryTreeShape ℕ} {m₀ : ℕ}
    (hb : leafFinset base = range m₀) (n : ℕ) :
    leafFinset (iterCherryTree base m₀ n) = range (m₀ + 2 * n) := by
  induction n with | zero => simpa [iterCherryTree] using hb | succ n ih =>
    simp only [iterCherryTree, leafFinset_branch, ih, leafFinset_leaf]
    ext x; simp only [mem_union, mem_range, mem_singleton]; omega

private lemma isLeafLabeledTree_iterCherryTree {base : BinaryTreeShape ℕ} {m₀ : ℕ}
    (hT : IsLeafLabeledTree base) (hb : leafFinset base = range m₀) (n : ℕ) :
    IsLeafLabeledTree (iterCherryTree base m₀ n) := by
  induction n with | zero => exact hT | succ n ih =>
    simp only [iterCherryTree, isLeafLabeledTree_branch]; refine ⟨ih, by simp, ?_⟩
    rw [leafFinset_iterCherryTree hb n, leafFinset_branch, leafFinset_leaf, leafFinset_leaf]
    simp only [disjoint_union_right, disjoint_singleton_right, mem_range]; omega

private lemma numBranches_iterCherryTree (base : BinaryTreeShape ℕ) (m₀ n : ℕ) :
    (iterCherryTree base m₀ n).numBranches = base.numBranches + 2 * n := by
  induction n with | zero => simp [iterCherryTree] | succ n ih => simp [iterCherryTree, ih]; omega

private lemma ofTree_iterCherryTree (base : BinaryTreeShape ℕ) (m₀ n : ℕ) :
    HatBoxTerm.ofTree (iterCherryTree base m₀ n) =
      Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .unit) n (HatBoxTerm.ofTree base) := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]; simp only [iterCherryTree]
    rw [HatBoxTerm.ofTree_branch_of_not_cherry (by rintro ⟨_, _, _, h⟩; cases h),
      HatBoxTerm.ofTree_cherry]

private lemma numLabeledHistories_iterCherryTree_succ {base : BinaryTreeShape ℕ} {m₀ : ℕ}
    (hT : IsLeafLabeledTree base) (hb : leafFinset base = range m₀) (n : ℕ) :
    numLabeledHistories (iterCherryTree base m₀ (n + 1)) =
      (base.numBranches + 2 * n + 1) * numLabeledHistories (iterCherryTree base m₀ n) := by
  have ht := isLeafLabeledTree_iterCherryTree hT hb (n + 1)
  have hch : BinaryTreeShape.branch (.leaf (m₀ + 2 * n)) (.leaf (m₀ + 2 * n + 1)) =
      shiftTreeLabels (m₀ + 2 * n) (caterpillarTree 2) := by
    rw [shiftTreeLabels_def, caterpillarTree_add_two, caterpillarTree_one,
      mapTreeLabels_branch, mapTreeLabels_leaf, mapTreeLabels_leaf, Nat.zero_add, Nat.add_comm 1]
  simp only [iterCherryTree] at ht ⊢; rw [hch] at ht ⊢
  rw [numLabeledHistories_branch_shiftCaterpillar (isLeafLabeledTree_iterCherryTree hT hb n)
    (by decide : 1 ≤ 2) ht, numBranches_iterCherryTree]; simp

/-- Lodgepole trees $\mathcal{L}_n$: $\mathcal{L}_0 = 0$ and
$\mathcal{L}_{n+1} = (\mathcal{L}_n, (2n+1, 2n+2))$. -/
@[expose] def lodgepoleTree : ℕ → BinaryTreeShape ℕ
  | 0 => .leaf 0
  | n + 1 => .branch (lodgepoleTree n) (.branch (.leaf (2 * n + 1)) (.leaf (2 * n + 2)))

private lemma lodgepoleTree_eq_iter (n : ℕ) : lodgepoleTree n = iterCherryTree (.leaf 0) 1 n := by
  induction n with | zero => rfl | succ n ih => simp [lodgepoleTree, iterCherryTree, ih]; ring_nf

@[simp] theorem lodgepoleTree_zero : lodgepoleTree 0 = .leaf 0 := rfl
@[simp] theorem lodgepoleTree_succ (n : ℕ) : lodgepoleTree (n + 1) =
    .branch (lodgepoleTree n) (.branch (.leaf (2 * n + 1)) (.leaf (2 * n + 2))) := rfl
theorem leafFinset_lodgepoleTree (n : ℕ) : leafFinset (lodgepoleTree n) = range (2 * n + 1) := by
  rw [lodgepoleTree_eq_iter, leafFinset_iterCherryTree rfl n, Nat.add_comm]
theorem isLeafLabeledTree_lodgepoleTree (n : ℕ) : IsLeafLabeledTree (lodgepoleTree n) := by
  rw [lodgepoleTree_eq_iter]
  exact isLeafLabeledTree_iterCherryTree (isLeafLabeledTree_leaf 0) rfl n
@[simp] theorem numBranches_lodgepoleTree (n : ℕ) : (lodgepoleTree n).numBranches = 2 * n := by
  rw [lodgepoleTree_eq_iter, numBranches_iterCherryTree]; simp
theorem ofTree_lodgepoleTree (n : ℕ) : HatBoxTerm.ofTree (lodgepoleTree n) =
    Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .unit) n .empty := by
  rw [lodgepoleTree_eq_iter, ofTree_iterCherryTree, HatBoxTerm.ofTree_leaf]

/-- Iterated hat-product decomposition $D(\mathcal{L}_n) \simeq ((\emptyset \widehat{\square} I)
\widehat{\square} \dots) \widehat{\square} I$ for $\mathcal{L}_n$. -/
noncomputable def treeDigraphWithMax_lodgepoleTree_iso (n : ℕ) :
    (treeDigraphWithMax (lodgepoleTree n)).Iso
      (Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .unit) n .empty).eval := by
  rw [← ofTree_lodgepoleTree n]
  exact treeDigraphWithMax_iso_ofTree (isLeafLabeledTree_lodgepoleTree n)

theorem numMatchingAncestralConfigs_lodgepoleTree (n : ℕ) :
    numMatchingAncestralConfigs (lodgepoleTree n) = 2 ^ (n + 1) - 2 := by
  induction n with | zero => simp | succ n ih =>
    rw [lodgepoleTree_succ,
      numMatchingAncestralConfigs_branch (isLeafLabeledTree_lodgepoleTree (n + 1)),
      numMatchingAncestralConfigs_branch (by simp), numMatchingAncestralConfigs_leaf,
      numMatchingAncestralConfigs_leaf, ih]
    have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    have : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := by ring
    omega

/-- Multiplicative recurrence $h(\mathcal{L}_{n+1}) = (2n + 1) h(\mathcal{L}_n)$. -/
theorem numLabeledHistories_lodgepoleTree_succ (n : ℕ) :
    numLabeledHistories (lodgepoleTree (n + 1)) =
      (2 * n + 1) * numLabeledHistories (lodgepoleTree n) := by
  simp only [lodgepoleTree_eq_iter]
  rw [numLabeledHistories_iterCherryTree_succ (isLeafLabeledTree_leaf 0) rfl n]; simp

theorem numLabeledHistories_lodgepoleTree (n : ℕ) :
    numLabeledHistories (lodgepoleTree n) = (2 * n - 1)‼ := by
  induction n with | zero => simp | succ n ih =>
    rw [numLabeledHistories_lodgepoleTree_succ, ih]; cases n with | zero => simp | succ k =>
      rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 by omega]

/-- Explicit values of $(c(\mathcal{L}_n), h(\mathcal{L}_n))$ for $n = 1, \dots, 5$. -/
theorem table5_lodgepole_counts :
    [1, 2, 3, 4, 5].map (fun n ↦
      (numMatchingAncestralConfigs (lodgepoleTree n), numLabeledHistories (lodgepoleTree n))) =
    [(2, 1), (6, 3), (14, 15), (30, 105), (62, 945)] := by
  simp only [List.map, numMatchingAncestralConfigs_lodgepoleTree,
    numLabeledHistories_lodgepoleTree]; decide

/-- Modified lodgepole trees $\mathcal{M}_n$: $\mathcal{M}_0 = (0, 1)$ and
$\mathcal{M}_{n+1} = (\mathcal{M}_n, (2n+2, 2n+3))$. -/
@[expose] def modLodgepoleTree : ℕ → BinaryTreeShape ℕ
  | 0 => .branch (.leaf 0) (.leaf 1)
  | n + 1 => .branch (modLodgepoleTree n) (.branch (.leaf (2 * n + 2)) (.leaf (2 * n + 3)))

private lemma modLodgepoleTree_eq_iter (n : ℕ) :
    modLodgepoleTree n = iterCherryTree (.branch (.leaf 0) (.leaf 1)) 2 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [modLodgepoleTree, iterCherryTree, ih]; ring_nf

private lemma leafFinset_cherry01 : leafFinset (.branch (.leaf 0) (.leaf 1)) = range 2 := by
  ext x; simp only [leafFinset_branch, leafFinset_leaf, mem_union, mem_singleton, mem_range]
  omega

@[simp] theorem modLodgepoleTree_zero : modLodgepoleTree 0 = .branch (.leaf 0) (.leaf 1) := rfl
@[simp] theorem modLodgepoleTree_succ (n : ℕ) : modLodgepoleTree (n + 1) =
    .branch (modLodgepoleTree n) (.branch (.leaf (2 * n + 2)) (.leaf (2 * n + 3))) := rfl
theorem leafFinset_modLodgepoleTree (n : ℕ) :
    leafFinset (modLodgepoleTree n) = range (2 * n + 2) := by
  rw [modLodgepoleTree_eq_iter, leafFinset_iterCherryTree leafFinset_cherry01 n, Nat.add_comm]
theorem isLeafLabeledTree_modLodgepoleTree (n : ℕ) : IsLeafLabeledTree (modLodgepoleTree n) := by
  rw [modLodgepoleTree_eq_iter]
  exact isLeafLabeledTree_iterCherryTree (by simp) leafFinset_cherry01 n
@[simp] theorem numBranches_modLodgepoleTree (n : ℕ) :
    (modLodgepoleTree n).numBranches = 2 * n + 1 := by
  rw [modLodgepoleTree_eq_iter, numBranches_iterCherryTree]; simp [Nat.add_comm]
theorem ofTree_modLodgepoleTree (n : ℕ) : HatBoxTerm.ofTree (modLodgepoleTree n) =
    Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .unit) n .unit := by
  rw [modLodgepoleTree_eq_iter, ofTree_iterCherryTree, HatBoxTerm.ofTree_cherry]

/-- Iterated hat-product decomposition $D(\mathcal{M}_n) \simeq ((I \widehat{\square} I)
\widehat{\square} \dots) \widehat{\square} I$ for $\mathcal{M}_n$. -/
noncomputable def treeDigraphWithMax_modLodgepoleTree_iso (n : ℕ) :
    (treeDigraphWithMax (modLodgepoleTree n)).Iso
      (Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .unit) n .unit).eval := by
  rw [← ofTree_modLodgepoleTree n]
  exact treeDigraphWithMax_iso_ofTree (isLeafLabeledTree_modLodgepoleTree n)

theorem numMatchingAncestralConfigs_modLodgepoleTree (n : ℕ) :
    numMatchingAncestralConfigs (modLodgepoleTree n) = 3 * 2 ^ n - 2 := by
  induction n with
  | zero => simp [modLodgepoleTree_zero, numMatchingAncestralConfigs_branch]
  | succ n ih =>
    rw [modLodgepoleTree_succ,
      numMatchingAncestralConfigs_branch (isLeafLabeledTree_modLodgepoleTree (n + 1)),
      numMatchingAncestralConfigs_branch (by simp), numMatchingAncestralConfigs_leaf,
      numMatchingAncestralConfigs_leaf, ih]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega

/-- Multiplicative recurrence $h(\mathcal{M}_{n+1}) = (2n + 2) h(\mathcal{M}_n)$. -/
theorem numLabeledHistories_modLodgepoleTree_succ (n : ℕ) :
    numLabeledHistories (modLodgepoleTree (n + 1)) =
      (2 * n + 2) * numLabeledHistories (modLodgepoleTree n) := by
  simp only [modLodgepoleTree_eq_iter]
  rw [numLabeledHistories_iterCherryTree_succ (by simp) leafFinset_cherry01 n]
  simp only [BinaryTreeShape.numBranches_branch, BinaryTreeShape.numBranches_leaf,
    mul_eq_mul_right_iff]; left; omega

theorem numLabeledHistories_modLodgepoleTree (n : ℕ) :
    numLabeledHistories (modLodgepoleTree n) = (2 * n)‼ := by
  induction n with
  | zero => simp [modLodgepoleTree_zero, numLabeledHistories_branch]
  | succ n ih =>
    rw [numLabeledHistories_modLodgepoleTree_succ, ih, show 2 * (n + 1) = 2 * n + 2 by omega,
      Nat.doubleFactorial_add_two]

/-- For every $n \ge 1$, $h(\mathcal{M}_n) = (2n)!!$ strictly differs from
$c(\mathcal{M}_n) = 3 \cdot 2^n - 2$. -/
theorem numLabeledHistories_modLodgepoleTree_ne_numConfigs {n : ℕ} (hn : 1 ≤ n) :
    numLabeledHistories (modLodgepoleTree n) ≠ 3 * 2 ^ n - 2 := by
  rw [numLabeledHistories_modLodgepoleTree]
  rcases n with _ | _ | k
  · omega
  · decide
  · rw [show 2 * (k + 2) = 2 * k + 2 + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.doubleFactorial_add_two, show (2 * k + 2 + 2) * ((2 * k + 2) * (2 * k)‼) =
        4 * ((k + 2) * (k + 1) * (2 * k)‼) by ring, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- Explicit values of $(c(\mathcal{M}_n), h(\mathcal{M}_n))$ for $n = 1, \dots, 5$. -/
theorem table6_modLodgepole_counts :
    [1, 2, 3, 4, 5].map (fun n ↦
      (numMatchingAncestralConfigs (modLodgepoleTree n),
       numLabeledHistories (modLodgepoleTree n))) =
    [(4, 2), (10, 8), (22, 48), (46, 384), (94, 3840)] := by
  simp only [List.map, numMatchingAncestralConfigs_modLodgepoleTree,
    numLabeledHistories_modLodgepoleTree]; decide

/-! ### 4. Balanced Trees and Non-Associativity -/

/-- Fully balanced binary tree $\mathcal{B}_n$ on $2^n$ leaves (`0..2^n-1`). -/
@[expose] def balancedTree : ℕ → BinaryTreeShape ℕ
  | 0 => .leaf 0
  | n + 1 => .branch (balancedTree n) (shiftTreeLabels (2 ^ n) (balancedTree n))

@[simp] theorem balancedTree_zero : balancedTree 0 = .leaf 0 := rfl
@[simp] theorem balancedTree_succ (n : ℕ) : balancedTree (n + 1) =
    .branch (balancedTree n) (shiftTreeLabels (2 ^ n) (balancedTree n)) := rfl
theorem leafFinset_balancedTree (n : ℕ) : leafFinset (balancedTree n) = range (2 ^ n) := by
  induction n with | zero => rfl | succ n ih =>
    rw [balancedTree_succ, leafFinset_branch, ih, shiftTreeLabels_def, leafFinset_mapTreeLabels,
      ih]
    ext x; simp only [mem_union, mem_range, mem_image, pow_succ, mul_two]
    exact ⟨by rintro (hx | ⟨_, _, rfl⟩) <;> omega,
      fun hx ↦ if h : x < 2 ^ n then .inl h else .inr ⟨x - 2 ^ n, by omega, by omega⟩⟩
theorem isLeafLabeledTree_balancedTree (n : ℕ) : IsLeafLabeledTree (balancedTree n) := by
  induction n with | zero => exact isLeafLabeledTree_leaf 0 | succ n ih =>
    rw [balancedTree_succ, isLeafLabeledTree_branch]
    refine ⟨ih, isLeafLabeledTree_mapTreeLabels (shiftTreeLabels_arg_injective _) ih, ?_⟩
    rw [leafFinset_balancedTree, shiftTreeLabels_def, leafFinset_mapTreeLabels,
      leafFinset_balancedTree, disjoint_left]
    intro a ha hm; rw [mem_image] at hm; rcases hm with ⟨_, _, rfl⟩; rw [mem_range] at ha; omega
@[simp] theorem numBranches_balancedTree (n : ℕ) : (balancedTree n).numBranches = 2 ^ n - 1 := by
  induction n with | zero => rfl | succ n ih =>
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [balancedTree_succ, BinaryTreeShape.numBranches_branch, shiftTreeLabels_def,
      numBranches_mapTreeLabels, ih, pow_succ]; omega

theorem numMatchingAncestralConfigs_balancedTree_one :
    numMatchingAncestralConfigs (balancedTree 1) = 1 := by
  rw [balancedTree_succ, balancedTree_zero, shiftTreeLabels_def, mapTreeLabels_leaf,
    numMatchingAncestralConfigs_branch (by simp)]; simp
theorem numMatchingAncestralConfigs_balancedTree_succ (n : ℕ) :
    numMatchingAncestralConfigs (balancedTree (n + 1)) =
      (1 + numMatchingAncestralConfigs (balancedTree n)) ^ 2 := by
  have ht := isLeafLabeledTree_balancedTree (n + 1)
  rw [balancedTree_succ, shiftTreeLabels_def] at ht ⊢
  rw [numMatchingAncestralConfigs_branch ht,
    numMatchingAncestralConfigs_mapTreeLabels (shiftTreeLabels_arg_injective (2 ^ n))
      (isLeafLabeledTree_balancedTree n)]; ring
theorem numLabeledHistories_balancedTree_succ (n : ℕ) :
    numLabeledHistories (balancedTree (n + 1)) =
      (2 ^ (n + 1) - 2).choose (2 ^ n - 1) * numLabeledHistories (balancedTree n) ^ 2 := by
  have ht := isLeafLabeledTree_balancedTree (n + 1)
  rw [balancedTree_succ, shiftTreeLabels_def] at ht ⊢
  rw [numLabeledHistories_branch ht,
    numLabeledHistories_mapTreeLabels (shiftTreeLabels_arg_injective (2 ^ n))
      (isLeafLabeledTree_balancedTree n), numBranches_mapTreeLabels, numBranches_balancedTree]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show 2 ^ n - 1 + (2 ^ n - 1) = 2 ^ (n + 1) - 2 by rw [pow_succ]; omega]; ring

private lemma internalSubtrees_mapTreeLabels {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (t : BinaryTreeShape β) :
    internalSubtrees (mapTreeLabels f t) = (internalSubtrees t).image (mapTreeLabels f) := by
  induction t with | leaf _ => simp | branch _ _ ihl ihr =>
    simp only [mapTreeLabels_branch, internalSubtrees_branch, ihl, ihr, image_insert, image_union]
private theorem prod_numBranches_internal_shift (k : ℕ) (t : BinaryTreeShape ℕ) :
    ∏ u ∈ internalSubtrees (shiftTreeLabels k t), u.numBranches =
      ∏ u ∈ internalSubtrees t, u.numBranches := by
  rw [shiftTreeLabels_def, internalSubtrees_mapTreeLabels,
    Finset.prod_image fun _ _ _ _ h ↦ mapTreeLabels_injective (shiftTreeLabels_arg_injective k) h]
  exact Finset.prod_congr rfl fun u _ ↦ numBranches_mapTreeLabels _ u

theorem prod_numBranches_nonRootInternalSubtrees_balancedTree {n : ℕ} (hn : 2 ≤ n) :
    ∏ u ∈ nonRootInternalSubtrees (balancedTree n), u.numBranches =
      ∏ k ∈ Icc 1 (n - 2), (2 ^ (n - k) - 1) ^ (2 ^ k) := by
  induction n, hn using Nat.le_induction with
  | base => simp [balancedTree, nonRootInternalSubtrees_branch, internalSubtrees_branch,
      internalSubtrees_leaf]
  | succ m hm ih =>
    have ht := isLeafLabeledTree_balancedTree (m + 1)
    rw [balancedTree_succ, isLeafLabeledTree_branch] at ht
    rw [balancedTree_succ, nonRootInternalSubtrees_branch,
      Finset.prod_union (disjoint_internalSubtrees_of_disjoint_leafFinset ht.2.2),
      prod_numBranches_internal_shift]
    have hmem : balancedTree m ∈ internalSubtrees (balancedTree m) :=
      mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees _, by
        rw [isBranch_def, numBranches_balancedTree]
        exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩
    rw [show internalSubtrees (balancedTree m) =
        insert (balancedTree m) (nonRootInternalSubtrees (balancedTree m)) by
          rw [nonRootInternalSubtrees_eq_erase, Finset.insert_erase hmem],
      Finset.prod_insert (by rw [nonRootInternalSubtrees_eq_erase]; exact notMem_erase _ _),
      ih, numBranches_balancedTree, ← sq, mul_pow, ← Finset.prod_pow]
    have hshift : ∏ x ∈ Icc 1 (m - 2), ((2 ^ (m - x) - 1) ^ 2 ^ x) ^ 2 =
        ∏ j ∈ Icc 2 (m + 1 - 2), (2 ^ (m + 1 - j) - 1) ^ 2 ^ j :=
      Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj ⊢; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun k _ ↦ by
          rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ', show m + 1 - (k + 1) = m - k by omega])
    rw [hshift, show Icc 1 (m + 1 - 2) = insert 1 (Icc 2 (m + 1 - 2)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), show m + 1 - 1 = m by omega, pow_one]

/-- Multiplicative Steel hook-length formula specialized to $\mathcal{B}_n$ ($n \ge 2$). -/
theorem steel_formula_balancedTree_mul {n : ℕ} (hn : 2 ≤ n) :
    numLabeledHistories (balancedTree n) *
        ∏ k ∈ Icc 1 (n - 2), (2 ^ (n - k) - 1) ^ (2 ^ k) = (2 ^ n - 2).factorial := by
  have h := steel_formula_nonRoot_mul (isLeafLabeledTree_balancedTree n)
  rw [prod_numBranches_nonRootInternalSubtrees_balancedTree hn, numBranches_balancedTree,
    show 2 ^ n - 1 - 1 = 2 ^ n - 2 by omega] at h; exact h
/-- Exact division form of Steel's hook-length formula for $\mathcal{B}_n$ ($n \ge 2$). -/
theorem steel_formula_balancedTree_div {n : ℕ} (hn : 2 ≤ n) :
    numLabeledHistories (balancedTree n) =
      (2 ^ n - 2).factorial / ∏ k ∈ Icc 1 (n - 2), (2 ^ (n - k) - 1) ^ (2 ^ k) := by
  rw [← steel_formula_balancedTree_mul hn, Nat.mul_div_cancel]
  exact Finset.prod_pos fun k hk ↦ pow_pos (Nat.sub_pos_of_lt
    (Nat.one_lt_two_pow (Nat.sub_ne_zero_of_lt (by rw [Finset.mem_Icc] at hk; omega)))) _

/-- Explicit values of $(c(\mathcal{B}_n), h(\mathcal{B}_n))$ for $n = 1, \dots, 4$. -/
theorem table7_balanced_counts :
    [1, 2, 3, 4].map (fun n ↦
      (numMatchingAncestralConfigs (balancedTree n), numLabeledHistories (balancedTree n))) =
    [(1, 1), (4, 2), (25, 80), (676, 21964800)] := by
  have hh0 : numLabeledHistories (balancedTree 0) = 1 := by simp
  simp only [List.map, numMatchingAncestralConfigs_balancedTree_one,
    numMatchingAncestralConfigs_balancedTree_succ 1,
    numMatchingAncestralConfigs_balancedTree_succ 2,
    numMatchingAncestralConfigs_balancedTree_succ 3, hh0,
    numLabeledHistories_balancedTree_succ 0, numLabeledHistories_balancedTree_succ 1,
    numLabeledHistories_balancedTree_succ 2, numLabeledHistories_balancedTree_succ 3]; decide

/-- Base isomorphism $D(\mathcal{B}_1) \simeq I$ for $\mathcal{B}_1$. -/
noncomputable def treeDigraphWithMax_balancedTree_one_iso :
    (treeDigraphWithMax (balancedTree 1)).Iso unitGraph :=
  treeDigraphWithMax_cherry_iso_unitGraph (by decide)
/-- Recursive decomposition $D(\mathcal{B}_{n+1}) \simeq D(\mathcal{B}_n) \widehat{\square}
D(\mathcal{B}_n)$. -/
noncomputable def treeDigraphWithMax_balancedTree_succ_iso (n : ℕ) :
    (treeDigraphWithMax (balancedTree (n + 1))).Iso
      ((treeDigraphWithMax (balancedTree n)).hatBox (treeDigraphWithMax (balancedTree n))) := by
  have ht := isLeafLabeledTree_balancedTree (n + 1)
  rw [balancedTree_succ, shiftTreeLabels_def] at ht ⊢
  exact (treeDigraphWithMax_branch_iso ht).trans
    ((DigraphWithMax.Iso.refl _).hatBox
      (treeDigraphWithMax_mapTreeLabels_iso (shiftTreeLabels_arg_injective (2 ^ n))
        (isLeafLabeledTree_balancedTree n)))

/-- Non-isomorphism between $D(\mathcal{B}_n)$ and $D(\mathcal{B}_n) \widehat{\square}
D(\mathcal{B}_n)$, since $(c(\mathcal{B}_n) + 1)^2 > c(\mathcal{B}_n)$. -/
theorem not_iso_balancedTree_self_hatBox (n : ℕ) :
    IsEmpty ((treeDigraph (balancedTree n)).Iso
      ((treeDigraphWithMax (balancedTree n)).hatBox
        (treeDigraphWithMax (balancedTree n))).digraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : Fintype.card (RootConfig (balancedTree n)) =
      numMatchingAncestralConfigs (balancedTree n) := by
    rw [Fintype.card_congr (RootConfig.equivSubtype _), Fintype.card_coe,
      numMatchingAncestralConfigs_def]
  have hcard_eq := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod, Fintype.card_option, hcard] at hcard_eq; nlinarith

/-- Explicit decomposition $D(\mathcal{B}_3) \simeq
(I \widehat{\square} I) \widehat{\square} (I \widehat{\square} I)$. -/
noncomputable def treeDigraphWithMax_balancedTree3_iso :
    (treeDigraphWithMax (balancedTree 3)).Iso
      ((unitGraph.hatBox unitGraph).hatBox (unitGraph.hatBox unitGraph)) := by
  have e2 : (treeDigraphWithMax (balancedTree 2)).Iso (unitGraph.hatBox unitGraph) :=
    (treeDigraphWithMax_balancedTree_succ_iso 1).trans
      (treeDigraphWithMax_balancedTree_one_iso.hatBox treeDigraphWithMax_balancedTree_one_iso)
  exact (treeDigraphWithMax_balancedTree_succ_iso 2).trans (e2.hatBox e2)
/-- Explicit decomposition $D(\mathcal{M}_3) \simeq
((I \widehat{\square} I) \widehat{\square} I) \widehat{\square} I$. -/
noncomputable def treeDigraphWithMax_modLodgepoleTree3_iso :
    (treeDigraphWithMax (modLodgepoleTree 3)).Iso
      (((unitGraph.hatBox unitGraph).hatBox unitGraph).hatBox unitGraph) :=
  treeDigraphWithMax_modLodgepoleTree_iso 3
/-- Non-associativity of $\widehat{\square}$: 25 vs 22 vertices. -/
theorem hatBox_not_associative :
    IsEmpty ((((unitGraph.hatBox unitGraph).hatBox (unitGraph.hatBox unitGraph)).digraph).Iso
      ((((unitGraph.hatBox unitGraph).hatBox unitGraph).hatBox unitGraph).digraph)) := by
  refine ⟨fun e ↦ ?_⟩
  have h := Fintype.card_congr e.toEquiv; simp [Fintype.card_prod, Fintype.card_option] at h
/-- Non-isomorphism $D(\mathcal{B}_3) \not\simeq D(\mathcal{M}_3)$. -/
theorem not_iso_balancedTree3_modLodgepoleTree3 :
    IsEmpty ((treeDigraph (balancedTree 3)).Iso (treeDigraph (modLodgepoleTree 3))) :=
  ⟨fun e ↦ hatBox_not_associative.false
    (treeDigraphWithMax_balancedTree3_iso.toIso.symm.trans
      (e.trans treeDigraphWithMax_modLodgepoleTree3_iso.toIso))⟩

end SpecificFamilies

end Papers.arxiv_2111_10456
