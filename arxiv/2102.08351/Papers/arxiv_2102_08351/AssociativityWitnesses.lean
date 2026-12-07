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

public import Papers.arxiv_2102_08351.RedundancyCuts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Redundancy Sharpness and Figures 3--4 Associativity Witnesses

Formalizes the sharpness boundary of Lemma 2.4 (`lem:redundancy`) and the concrete
associativity witnesses from **Figures 3 and 4** (`fig:redun-new12`, `fig:redun-new34`) of
`arXiv:2102.08351v2`:

- `redundancy_no_binOp_eq_witness`: whenever `ExprOp.binSet P = ∅`, telescoping `(7a)--(7b)`
  with `(18b)` forces `y n .cst = 0` at every node `n ∈ N.nodes`, so `(9c)` holds identically on
  `F_C` and strict tightening `(10b)` fails.
- `rightDeepTree5` & `one_not_mem_perfectRoots_rightDeepTree5`: canonical `5`-node full binary
  tree `{1, 2, 3, 6, 7}` from Section 2.2 with `1 ∉ N.perfectRoots`.
- `fig3_associativity_witness` (`fig:redun-new12`): $A - (B - C)$ vs. $A + (C - B)$.
- `fig4_associativity_witness` (`fig:redun-new34`): $A / (B / C)$ vs. $A * (C / B)$.

## Main declarations

- `Papers.«arxiv-2102.08351».redundancy_no_binOp_eq_witness`.
- `Papers.«arxiv-2102.08351».rightDeepTree5`,
  `Papers.«arxiv-2102.08351».one_not_mem_perfectRoots_rightDeepTree5`.
- `Papers.«arxiv-2102.08351».fig3_associativity_witness`,
  `Papers.«arxiv-2102.08351».fig4_associativity_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.2 (line 535): 5-node full binary tree `{1, 2, 3, 6, 7}`.
- Section 2.4.3 (`\label{sec:redundancy}`): `(9a)--(9b)`, `\label{lem:redundancy}`,
  `\label{fig:redun-new12}`, `\label{fig:redun-new34}`.

## Formalization notes

- Sharpness of Lemma 2.4 (`lem:redundancy`) when `binSet P = ∅`
  (`redundancy_no_binOp_eq_witness`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

section RedundancyWitnesses

variable {d : ℕ}

/-- **Source erratum sharpness theorem for Lemma 2.4**: whenever `binSet P = ∅` (e.g.
`P = {.sqrt, .exp, .log}`), every relaxation point in `F_C` already has `y n .cst = 0` at every
node `n ∈ N.nodes` (by telescoping `(7a)-(7b)` with `(18b)`), so `(9c)` holds automatically on all
of `F_C` and strict relaxation tightening `(10b)` fails. -/
theorem redundancy_no_binOp_eq_witness (N : FullHeapTree) {P : Finset (ExprOp d)}
    (hnoB : ExprOp.binSet P = ∅) :
    {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} =
      {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesCozadRightCstCuts N P y} := by
  have hzero_cst : ∀ y : AssignMap d, IsValidRelaxY N P y → SatisfiesImprovedTree N P y →
      ∀ n ∈ N.nodes, y n .cst = 0 := by
    intro y hy himp n hn
    have htele : ∀ m ∈ N.nodes, opSum y m (ExprOp.opSet P) =
        opSum y m (ExprOp.unSet P) + opSum y m (ExprOp.leafSet d) := fun m _ ↦ by
      rw [opSum_opSet_eq, hnoB, opSum_def, Finset.sum_empty, zero_add]
    have hsum_leaf : ∑ m ∈ N.nodes, opSum y m (ExprOp.leafSet d) ≤ 1 := by
      have htot : (∑ m ∈ N.nodes, opSum y m (ExprOp.leafSet d)) +
          (∑ m ∈ N.nonterminals, opSum y m (ExprOp.unSet P)) =
          ∑ m ∈ N.nodes, opSum y m (ExprOp.opSet P) := by
        have hpart : N.nodes = N.terminals ∪ N.nonterminals := N.terminals_union_nonterminals.symm
        have hdisj : Disjoint N.terminals N.nonterminals := N.terminals_disjoint_nonterminals
        have hnt_sum : ∑ m ∈ N.nonterminals, opSum y m (ExprOp.unSet P) =
            ∑ m ∈ N.nodes, opSum y m (ExprOp.unSet P) := by
          rw [hpart, Finset.sum_union hdisj]
          have hT0 : ∑ m ∈ N.terminals, opSum y m (ExprOp.unSet P) = 0 :=
            Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun o hoU ↦ hy.2 t o fun hmem ↦ by
              rw [FullHeapTree.mem_validPairs] at hmem
              rcases hmem with ⟨hnt, _⟩ | ⟨_, hl⟩
              · exact Finset.disjoint_left.mp hdisj ht hnt
              · have hl' := ExprOp.mem_leafSet.mp hl
                rw [ExprOp.isLeaf_eq_false_of_isUnary (ExprOp.mem_unSet.mp hoU).2] at hl'
                exact Bool.false_ne_true hl'
          linarith
        rw [hnt_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm ↦ (add_comm _ _).trans (htele m hm).symm
      have hchild_sum : ∑ m ∈ N.nonterminals, opSum y m (ExprOp.unSet P) =
          (∑ m ∈ N.nonterminals, opSum y (2 * m) (ExprOp.opSet P)) +
            ∑ m ∈ N.nonterminals, opSum y (2 * m + 1) (ExprOp.opSet P) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have h7a := himp.2.2.1 m hm
        have h7b := himp.2.2.2 m hm
        rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hnoB, opSum_def,
          Finset.sum_empty, zero_add] at h7a
        rw [hnoB, opSum_def, Finset.sum_empty] at h7b
        linarith
      have herase_sub : N.nodes.erase 1 ⊆
          N.nonterminals.image (2 * ·) ∪ N.nonterminals.image (fun m ↦ 2 * m + 1) := by
        intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_erase.mp hk
        have hk_pos : 1 ≤ k := N.pos_mem k hkn
        have hk_gt1 : 1 < k := by omega
        have hp_in : k / 2 ∈ N.nodes := N.parent_mem k hkn hk_gt1
        have hp_nt : k / 2 ∈ N.nonterminals := by
          rw [FullHeapTree.mem_nonterminals]
          refine ⟨hp_in, ?_⟩
          rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
          · have : 2 * (k / 2) = k := by omega
            rwa [this]
          · have hk_odd : 2 * (k / 2) + 1 = k := by omega
            have h2k1 : 2 * (k / 2) + 1 ∈ N.nodes := by rwa [hk_odd]
            exact (N.full_children (k / 2) hp_in).mpr h2k1
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
        · exact Or.inl ⟨k / 2, hp_nt, by omega⟩
        · exact Or.inr ⟨k / 2, hp_nt, by omega⟩
      have hdisj_eo : Disjoint (N.nonterminals.image (2 * ·))
          (N.nonterminals.image (fun m ↦ 2 * m + 1)) := by
        rw [Finset.disjoint_left]
        rintro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨m1, _, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨m2, _, h⟩
        omega
      have heven_eq : ∑ m ∈ N.nonterminals, opSum y (2 * m) (ExprOp.opSet P) =
          ∑ k ∈ N.nonterminals.image (2 * ·), opSum y k (ExprOp.opSet P) := by
        rw [Finset.sum_image]
        intro a _ b _ h; simp only at h; omega
      have hodd_eq : ∑ m ∈ N.nonterminals, opSum y (2 * m + 1) (ExprOp.opSet P) =
          ∑ k ∈ N.nonterminals.image (fun m ↦ 2 * m + 1), opSum y k (ExprOp.opSet P) := by
        rw [Finset.sum_image]
        intro a _ b _ h; simp only at h; omega
      have hkids_ge : ∑ k ∈ N.nodes.erase 1, opSum y k (ExprOp.opSet P) ≤
          (∑ m ∈ N.nonterminals, opSum y (2 * m) (ExprOp.opSet P)) +
            (∑ m ∈ N.nonterminals, opSum y (2 * m + 1) (ExprOp.opSet P)) := by
        rw [heven_eq, hodd_eq, ← Finset.sum_union hdisj_eo]
        exact Finset.sum_le_sum_of_subset_of_nonneg herase_sub
          fun k _ _ ↦ opSum_nonneg_of_relax hy k _
      have hnodes_split : ∑ m ∈ N.nodes, opSum y m (ExprOp.opSet P) =
          opSum y 1 (ExprOp.opSet P) + ∑ k ∈ N.nodes.erase 1, opSum y k (ExprOp.opSet P) :=
        (Finset.add_sum_erase N.nodes (fun m ↦ opSum y m (ExprOp.opSet P)) N.one_mem).symm
      have hle1 : opSum y 1 (ExprOp.opSet P) ≤ 1 := himp.1 1 N.one_mem
      have h_ineq1 : ∑ m ∈ N.nodes, opSum y m (ExprOp.opSet P) ≤
          1 + ∑ k ∈ N.nodes.erase 1, opSum y k (ExprOp.opSet P) := by linarith
      have h_ineq2 : ∑ k ∈ N.nodes.erase 1, opSum y k (ExprOp.opSet P) ≤
          ∑ m ∈ N.nonterminals, opSum y m (ExprOp.unSet P) := by linarith
      linarith
    have hleaf_split : ∀ m, opSum y m (ExprOp.leafSet d) =
        y m .cst + ∑ j : Fin d, y m (.var j) := by
      intro m
      rw [opSum_def, ExprOp.leafSet_eq_insert, Finset.sum_insert (by simp), Finset.sum_image]
      intro a _ b _ h; exact ExprOp.var.inj h
    have hsum_cst : (∑ m ∈ N.nodes, y m .cst) + ∑ m ∈ N.nodes, ∑ j : Fin d, y m (.var j) ≤ 1 := by
      simpa only [hleaf_split, Finset.sum_add_distrib] using hsum_leaf
    have hvar_ge := himp.2.1
    rw [satisfiesAtLeastOneVar_def] at hvar_ge
    have hcst_le0 : ∑ m ∈ N.nodes, y m .cst ≤ 0 := by linarith
    exact le_antisymm
      (le_trans (Finset.single_le_sum (fun m _ ↦ hy.nonneg m .cst) hn) hcst_le0)
      (hy.nonneg n .cst)
  ext y
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hy himp
  constructor
  · exact rightCstCut_imp_cozadRightCstCuts hy himp
  · intro _ n hnt
    have h2n1 : 2 * n + 1 ∈ N.nodes := (FullHeapTree.child_mem_of_nonterminal hnt).2
    rw [hzero_cst y hy himp (2 * n + 1) h2n1]
    exact add_nonneg (hy.nonneg n .add) (hy.nonneg n .mul)

/-- **Second source erratum sharpness theorem for Lemma 2.4**: whenever `P ⊆ {.add, .mul}`,
`unSet P = ∅` and `.sub, .div ∉ P`, so on any relaxation point in `F_C`, `(7a)` already implies
`y (2 * n + 1) .cst ≤ opSum y (2 * n + 1) (opSet P) = opSum y n (binSet P ∪ unSet P) ≤
y n .add + y n .mul`; hence `(9c)` holds automatically on all of `F_C` and strict inclusion
`(10b)` fails even when `N` is arbitrarily deep and `d ≥ 1`. -/
theorem redundancy_add_mul_only_eq_witness (N : FullHeapTree) {P : Finset (ExprOp d)}
    (hP : P ⊆ {.add, .mul}) :
    {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} =
      {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesCozadRightCstCuts N P y} := by
  ext y
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hy himp
  constructor
  · exact rightCstCut_imp_cozadRightCstCuts hy himp
  · intro _ n hnt
    have h7a := himp.2.2.1 n hnt
    have hcst_le : y (2 * n + 1) .cst ≤ opSum y (2 * n + 1) (ExprOp.opSet P) :=
      Finset.single_le_sum (fun o _ ↦ hy.nonneg (2 * n + 1) o)
        (ExprOp.mem_opSet_iff.mpr (Or.inr ExprOp.isLeaf_cst))
    have hsub_am : ExprOp.binSet P ∪ ExprOp.unSet P ⊆ ({.add, .mul} : Finset (ExprOp d)) := by
      intro o ho
      rcases Finset.mem_union.mp ho with hb | hu
      · exact hP (ExprOp.mem_binSet.mp hb).1
      · exact hP (ExprOp.mem_unSet.mp hu).1
    have hbu_le : opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) ≤ y n .add + y n .mul := by
      calc opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P)
          ≤ ∑ o ∈ ({.add, .mul} : Finset (ExprOp d)), y n o :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_am fun o _ _ ↦ hy.nonneg n o
        _ = y n .add + y n .mul := Finset.sum_pair (by simp)
    linarith

/-- Canonical `5`-node full binary tree $\mathcal{N} = \{1, 2, 3, 6, 7\}$ from Section 2.2
(line 535) and **Figures 3 and 4** (`fig:redun-new12`, `fig:redun-new34`): root `1` is not in
$\mathcal{N}_{\mathrm{perfect}}$ because its left child `2` is terminal (`height 0`) while its
right child `3` has children `6, 7` (`height 1`). -/
def rightDeepTree5 : FullHeapTree where
  nodes := {1, 2, 3, 6, 7}
  pos_mem n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> omega
  one_mem := by decide
  parent_mem n hn hn1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> omega
  full_children n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

lemma one_not_mem_perfectRoots_rightDeepTree5 : 1 ∉ rightDeepTree5.perfectRoots := by
  intro hp
  rw [FullHeapTree.mem_perfectRoots] at hp
  have hnt1 : 1 ∈ rightDeepTree5.nodes ∧ 2 * 1 ∈ rightDeepTree5.nodes := ⟨by decide, by decide⟩
  have hdef := (FullHeapTree.isPerfectAt_iff_of_mem hnt1).mp hp.2
  have hh2 : rightDeepTree5.subtreeHeightAt 2 = 0 :=
    FullHeapTree.subtreeHeightAt_eq_zero_of_not (by decide)
  have hh3 : rightDeepTree5.subtreeHeightAt 3 = 1 := by
    have h3nt : 3 ∈ rightDeepTree5.nodes ∧ 2 * 3 ∈ rightDeepTree5.nodes := ⟨by decide, by decide⟩
    rw [FullHeapTree.subtreeHeightAt_eq_of_mem h3nt,
      FullHeapTree.subtreeHeightAt_eq_zero_of_not (by decide),
      FullHeapTree.subtreeHeightAt_eq_zero_of_not (by decide)]
    simp
  simp only [Nat.mul_one, Nat.reduceAdd, hh2, hh3] at hdef
  omega

private lemma mem_nonterminals_rightDeepTree5 {n : ℕ}
    (hn : n ∈ rightDeepTree5.nonterminals) : n = 1 ∨ n = 3 := by
  rw [FullHeapTree.mem_nonterminals] at hn
  rcases hn with ⟨hm, hm2⟩
  simp only [rightDeepTree5, Finset.mem_insert, Finset.mem_singleton] at hm hm2
  omega

private noncomputable def rightDeep5Assign (o1 o2 o3 o6 o7 : ExprOp 3) : AssignMap 3 :=
  fun n o ↦
    if (n = 1 ∧ o = o1) ∨ (n = 2 ∧ o = o2) ∨ (n = 3 ∧ o = o3) ∨
       (n = 6 ∧ o = o6) ∨ (n = 7 ∧ o = o7) then 1 else 0

private lemma rightDeep5Assign_binary {P : Finset (ExprOp 3)}
    {o1 o3 o2 o6 o7 : ExprOp 3} (ho1 : o1 ∈ ExprOp.binSet P) (ho3 : o3 ∈ ExprOp.binSet P)
    (ho2 : o2 ∈ ExprOp.leafSet 3) (ho6 : o6 ∈ ExprOp.leafSet 3)
    (ho7 : o7 ∈ ExprOp.leafSet 3) :
    IsValidBinaryY rightDeepTree5 P (rightDeep5Assign o1 o2 o3 o6 o7) := by
  refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
  · dsimp only [rightDeep5Assign]
    split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
  · dsimp only [rightDeep5Assign]
    split_ifs with h
    · exfalso
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inl ⟨show 1 ∈ rightDeepTree5.nonterminals by decide,
            ExprOp.mem_opSet_iff.mpr (Or.inl ⟨(ExprOp.mem_binSet.mp ho1).1,
              Or.inl (ExprOp.mem_binSet.mp ho1).2⟩)⟩))
      · exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inr ⟨show 2 ∈ rightDeepTree5.terminals by decide, ho2⟩))
      · exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inl ⟨show 3 ∈ rightDeepTree5.nonterminals by decide,
            ExprOp.mem_opSet_iff.mpr (Or.inl ⟨(ExprOp.mem_binSet.mp ho3).1,
              Or.inl (ExprOp.mem_binSet.mp ho3).2⟩)⟩))
      · exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inr ⟨show 6 ∈ rightDeepTree5.terminals by decide, ho6⟩))
      · exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inr ⟨show 7 ∈ rightDeepTree5.terminals by decide, ho7⟩))
    · rfl

private lemma rightDeep5Assign_tree_and_cozad_redun {P : Finset (ExprOp 3)}
    {o1 o3 o2 o6 o7 : ExprOp 3} (ho1 : o1 ∈ ExprOp.binSet P) (ho3 : o3 ∈ ExprOp.binSet P)
    (ho2 : o2 ∈ ExprOp.leafSet 3) (ho6 : o6 ∈ ExprOp.leafSet 3)
    (ho7 : o7 ∈ ExprOp.leafSet 3) (h2var : ∃ j : Fin 3, o2 = .var j)
    (ho2ne : o2 ≠ .cst) (ho6ne : o6 ≠ .cst) (ho7ne : o7 ≠ .cst) :
    let y := rightDeep5Assign o1 o2 o3 o6 o7
    SatisfiesImprovedTree rightDeepTree5 P y ∧
    SatisfiesCozadRedundancy rightDeepTree5 P y := by
  intro y
  have hb1 := (ExprOp.mem_binSet.mp ho1).2
  have hb3 := (ExprOp.mem_binSet.mp ho3).2
  have hl2 := ExprOp.mem_leafSet.mp ho2
  have hl6 := ExprOp.mem_leafSet.mp ho6
  have hl7 := ExprOp.mem_leafSet.mp ho7
  have hcst_zero : ∀ n, y n .cst = 0 := fun n ↦ by
    dsimp only [y, rightDeep5Assign]
    rw [ite_eq_right_iff.mpr]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · rw [← h] at hb1; simp at hb1
    · exact absurd h.symm ho2ne
    · rw [← h] at hb3; simp at hb3
    · exact absurd h.symm ho6ne
    · exact absurd h.symm ho7ne
  have hy_B : ∀ n, opSum y n (ExprOp.binSet P) = if n = 1 ∨ n = 3 then 1 else 0 := fun n ↦ by
    rw [opSum_def]
    by_cases h1 : n = 1
    · subst h1; rw [Finset.sum_eq_single o1]
      · simp [y, rightDeep5Assign]
      · intro o _ hne; dsimp only [y, rightDeep5Assign]; split_ifs with h
        · rcases h with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
            first | exact absurd h' hne | omega
        · rfl
      · intro h; exact absurd ho1 h
    · by_cases h3 : n = 3
      · subst h3; rw [Finset.sum_eq_single o3]
        · simp [y, rightDeep5Assign]
        · intro o _ hne; dsimp only [y, rightDeep5Assign]; split_ifs with h
          · rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
              first | exact absurd h' hne | omega
          · rfl
        · intro h; exact absurd ho3 h
      · simp only [h1, h3, or_self, ↓reduceIte]
        exact Finset.sum_eq_zero fun o ho ↦ by
          have hb := (ExprOp.mem_binSet.mp ho).2
          dsimp only [y, rightDeep5Assign]; split_ifs with h
          · rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd h' h1
            · rw [ExprOp.isBinary_eq_false_of_isLeaf hl2] at hb; exact absurd hb (by decide)
            · exact absurd h' h3
            · rw [ExprOp.isBinary_eq_false_of_isLeaf hl6] at hb; exact absurd hb (by decide)
            · rw [ExprOp.isBinary_eq_false_of_isLeaf hl7] at hb; exact absurd hb (by decide)
          · rfl
  have hy_U : ∀ n, opSum y n (ExprOp.unSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ by
      have hu := (ExprOp.mem_unSet.mp ho).2
      dsimp only [y, rightDeep5Assign]; split_ifs with h
      · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [ExprOp.isUnary_eq_false_of_isBinary hb1] at hu; exact absurd hu (by decide)
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl2] at hu; exact absurd hu (by decide)
        · rw [ExprOp.isUnary_eq_false_of_isBinary hb3] at hu; exact absurd hu (by decide)
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl6] at hu; exact absurd hu (by decide)
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl7] at hu; exact absurd hu (by decide)
      · rfl
  have hy_O : ∀ n, opSum y n (ExprOp.opSet P) =
      if n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 7 then 1 else 0 := fun n ↦ by
    rw [opSum_opSet_eq, hy_B n, hy_U n, opSum_def]
    rcases eq_or_ne n 1 with rfl | h1
    · have hL : ∑ o ∈ ExprOp.leafSet 3, y 1 o = 0 :=
        Finset.sum_eq_zero fun o ho ↦ by
          have hl := ExprOp.mem_leafSet.mp ho
          dsimp only [y, rightDeep5Assign]; split_ifs with h
          · rcases h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
            · rw [ExprOp.isLeaf_eq_false_of_isBinary hb1] at hl; exact absurd hl (by decide)
            · omega
            · omega
            · omega
            · omega
          · rfl
      simp [hL]
    rcases eq_or_ne n 2 with rfl | h2
    · rw [Finset.sum_eq_single o2]
      · simp [y, rightDeep5Assign]
      · intro o _ hne; dsimp only [y, rightDeep5Assign]; split_ifs with h
        · rcases h with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
            first | exact absurd h' hne | omega
        · rfl
      · intro h; exact absurd ho2 h
    rcases eq_or_ne n 3 with rfl | h3
    · have hL : ∑ o ∈ ExprOp.leafSet 3, y 3 o = 0 :=
        Finset.sum_eq_zero fun o ho ↦ by
          have hl := ExprOp.mem_leafSet.mp ho
          dsimp only [y, rightDeep5Assign]; split_ifs with h
          · rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
            · omega
            · omega
            · rw [ExprOp.isLeaf_eq_false_of_isBinary hb3] at hl; exact absurd hl (by decide)
            · omega
            · omega
          · rfl
      simp [hL]
    rcases eq_or_ne n 6 with rfl | h6
    · rw [Finset.sum_eq_single o6]
      · simp [y, rightDeep5Assign]
      · intro o _ hne; dsimp only [y, rightDeep5Assign]; split_ifs with h
        · rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ <;>
            first | exact absurd h' hne | omega
        · rfl
      · intro h; exact absurd ho6 h
    rcases eq_or_ne n 7 with rfl | h7
    · rw [Finset.sum_eq_single o7]
      · simp [y, rightDeep5Assign]
      · intro o _ hne; dsimp only [y, rightDeep5Assign]; split_ifs with h
        · rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ <;>
            first | exact absurd h' hne | omega
        · rfl
      · intro h; exact absurd ho7 h
    · have hL : ∑ o ∈ ExprOp.leafSet 3, y n o = 0 :=
        Finset.sum_eq_zero fun o _ ↦ by dsimp only [y, rightDeep5Assign]; simp [h1, h2, h3, h6, h7]
      simp [h1, h2, h3, h6, h7, hL]
  have hy_nonneg : ∀ n o, 0 ≤ y n o := fun n o ↦ by
    dsimp only [y, rightDeep5Assign]; split_ifs <;> norm_num
  have himp : SatisfiesImprovedTree rightDeepTree5 P y := by
    refine ⟨fun n _ ↦ ?_, ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rw [hy_O]; split_ifs <;> norm_num
    · rw [satisfiesAtLeastOneVar_def]
      obtain ⟨j0, rfl⟩ := h2var
      have h2_ge : (1 : ℝ) ≤ ∑ j : Fin 3, y 2 (.var j) := by
        have := Finset.single_le_sum (fun j _ ↦ hy_nonneg 2 (.var j)) (Finset.mem_univ j0)
        have hy2 : y 2 (.var j0) = 1 := by simp [y, rightDeep5Assign]
        linarith
      have hle := Finset.single_le_sum
        (fun n _ ↦ Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hy_nonneg n (.var j))
        (by decide : 2 ∈ rightDeepTree5.nodes)
      linarith
    · rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hy_B, hy_U, add_zero, hy_O]
      rcases mem_nonterminals_rightDeepTree5 hn with rfl | rfl <;> norm_num
    · rw [hy_B, hy_O]
      rcases mem_nonterminals_rightDeepTree5 hn with rfl | rfl <;> norm_num
  refine ⟨himp, ⟨⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩,
      fun n hn ↦ ?_, fun n hn o o' _ _ hinv ↦ ?_⟩⟩
  · rw [hy_U, hcst_zero, add_zero]; norm_num
  · rw [hcst_zero, zero_add]
    dsimp only [y, rightDeep5Assign]; split_ifs <;> norm_num
  · rw [hcst_zero, zero_add]
    dsimp only [y, rightDeep5Assign]; split_ifs <;> norm_num
  · rw [hcst_zero, hcst_zero]; norm_num
  · have hu := ExprOp.isInverseUnaryPair_imp_isUnary hinv
    have h0 : ∀ m x, x.isUnary = true → y m x = 0 := fun m x hx ↦ by
      dsimp only [y, rightDeep5Assign]; split_ifs with h
      · exfalso
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ExprOp.not_isBinary_and_isUnary hb1 hx
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl2] at hx; exact Bool.false_ne_true hx
        · exact ExprOp.not_isBinary_and_isUnary hb3 hx
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl6] at hx; exact Bool.false_ne_true hx
        · rw [ExprOp.isUnary_eq_false_of_isLeaf hl7] at hx; exact Bool.false_ne_true hx
      · rfl
    rw [h0 n o hu.1, h0 (2 * n + 1) o' hu.2]; norm_num

/-- **Figure 3 (`fig:redun-new12`)** associativity witness on `N = rightDeepTree5`:
`(a)` $A - (B - C)$ (`sub` at `1`, `sub` at `3`) and `(b)` $A + (C - B)$ (`add` at `1`,
`sub` at `3`) evaluate identically (`A - (B - C) = A + (C - B)`), both satisfy improved
tree-defining constraints and Cozad's redundancy cuts `(21a)--(21f)`, while only `(a)` satisfies
`(9a)` (`constr:redun2`). -/
theorem fig3_associativity_witness (P : Finset (ExprOp 3))
    (hadd : .add ∈ P) (hsub : .sub ∈ P) :
    let e_a : SymExpr 3 := .binary .sub (.var 0) (.binary .sub (.var 1) (.var 2))
    let e_b : SymExpr 3 := .binary .add (.var 0) (.binary .sub (.var 2) (.var 1))
    let y_a : AssignMap 3 := fun n o ↦
      if (n = 1 ∧ o = .sub) ∨ (n = 2 ∧ o = .var 0) ∨ (n = 3 ∧ o = .sub) ∨
         (n = 6 ∧ o = .var 1) ∨ (n = 7 ∧ o = .var 2) then 1 else 0
    let y_b : AssignMap 3 := fun n o ↦
      if (n = 1 ∧ o = .add) ∨ (n = 2 ∧ o = .var 0) ∨ (n = 3 ∧ o = .sub) ∨
         (n = 6 ∧ o = .var 2) ∨ (n = 7 ∧ o = .var 1) then 1 else 0
    (∀ x : Fin 3 → ℝ, e_a.eval x = e_b.eval x) ∧
    (IsValidBinaryY rightDeepTree5 P y_a ∧ SatisfiesImprovedTree rightDeepTree5 P y_a ∧
      SatisfiesCozadRedundancy rightDeepTree5 P y_a ∧
      SatisfiesImprovedRedundancy rightDeepTree5 P y_a) ∧
    (IsValidBinaryY rightDeepTree5 P y_b ∧ SatisfiesImprovedTree rightDeepTree5 P y_b ∧
      SatisfiesCozadRedundancy rightDeepTree5 P y_b ∧
      ¬ SatisfiesImprovedRedundancy rightDeepTree5 P y_b) := by
  intro e_a e_b y_a y_b
  have haddB : (.add : ExprOp 3) ∈ ExprOp.binSet P := ExprOp.mem_binSet.mpr ⟨hadd, rfl⟩
  have hsubB : (.sub : ExprOp 3) ∈ ExprOp.binSet P := ExprOp.mem_binSet.mpr ⟨hsub, rfl⟩
  have hl0 : (.var 0 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)
  have hl1 : (.var 1 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 1)
  have hl2 : (.var 2 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 2)
  have ha := rightDeep5Assign_tree_and_cozad_redun hsubB hsubB hl0 hl1 hl2 ⟨0, rfl⟩
    (by decide) (by decide) (by decide)
  have hb := rightDeep5Assign_tree_and_cozad_redun haddB hsubB hl0 hl2 hl1 ⟨0, rfl⟩
    (by decide) (by decide) (by decide)
  refine ⟨fun x ↦ by
    simp only [e_a, e_b, SymExpr.eval_sub, SymExpr.eval_add, SymExpr.eval_var]
    ring, ?_, ?_⟩
  · refine ⟨rightDeep5Assign_binary hsubB hsubB hl0 hl1 hl2, ha.1, ha.2, ?_⟩
    refine ⟨fun n _ _ ↦ ?_, fun n _ _ ↦ ?_, fun n _ ↦ ?_, ha.2.2.1, ha.2.2.2⟩
    · change rightDeep5Assign _ _ _ _ _ n .add + rightDeep5Assign _ _ _ _ _ (2 * n + 1) .sub ≤ 1
      simp [rightDeep5Assign]; split_ifs <;> norm_num
    · change rightDeep5Assign _ _ _ _ _ n .mul + rightDeep5Assign _ _ _ _ _ (2 * n + 1) .div ≤ 1
      simp [rightDeep5Assign]
    · change rightDeep5Assign _ _ _ _ _ (2 * n + 1) .cst ≤
          rightDeep5Assign _ _ _ _ _ n .add + rightDeep5Assign _ _ _ _ _ n .mul
      simp [rightDeep5Assign]
  · refine ⟨rightDeep5Assign_binary haddB hsubB hl0 hl2 hl1, hb.1, hb.2, fun hred ↦ ?_⟩
    have h9a := hred.1 1 (by decide) one_not_mem_perfectRoots_rightDeepTree5
    have hadd1 : y_b 1 .add = 1 := by simp [y_b]
    have hsub3 : y_b 3 .sub = 1 := by simp [y_b]
    linarith

/-- **Figure 4 (`fig:redun-new34`)** associativity witness on `N = rightDeepTree5`:
`(a)` $A / (B / C)$ (`div` at `1`, `div` at `3`) and `(b)` $A * (C / B)$ (`mul` at `1`,
`div` at `3`) evaluate identically, both satisfy improved tree-defining constraints and Cozad's
redundancy cuts `(21a)--(21f)`, while only `(a)` satisfies `(9b)` (`constr:redun3`). -/
theorem fig4_associativity_witness (P : Finset (ExprOp 3))
    (hmul : .mul ∈ P) (hdiv : .div ∈ P) :
    let e_a : SymExpr 3 := .binary .div (.var 0) (.binary .div (.var 1) (.var 2))
    let e_b : SymExpr 3 := .binary .mul (.var 0) (.binary .div (.var 2) (.var 1))
    let y_a : AssignMap 3 := fun n o ↦
      if (n = 1 ∧ o = .div) ∨ (n = 2 ∧ o = .var 0) ∨ (n = 3 ∧ o = .div) ∨
         (n = 6 ∧ o = .var 1) ∨ (n = 7 ∧ o = .var 2) then 1 else 0
    let y_b : AssignMap 3 := fun n o ↦
      if (n = 1 ∧ o = .mul) ∨ (n = 2 ∧ o = .var 0) ∨ (n = 3 ∧ o = .div) ∨
         (n = 6 ∧ o = .var 2) ∨ (n = 7 ∧ o = .var 1) then 1 else 0
    (∀ x : Fin 3 → ℝ, e_a.eval x = e_b.eval x) ∧
    (IsValidBinaryY rightDeepTree5 P y_a ∧ SatisfiesImprovedTree rightDeepTree5 P y_a ∧
      SatisfiesCozadRedundancy rightDeepTree5 P y_a ∧
      SatisfiesImprovedRedundancy rightDeepTree5 P y_a) ∧
    (IsValidBinaryY rightDeepTree5 P y_b ∧ SatisfiesImprovedTree rightDeepTree5 P y_b ∧
      SatisfiesCozadRedundancy rightDeepTree5 P y_b ∧
      ¬ SatisfiesImprovedRedundancy rightDeepTree5 P y_b) := by
  intro e_a e_b y_a y_b
  have hmulB : (.mul : ExprOp 3) ∈ ExprOp.binSet P := ExprOp.mem_binSet.mpr ⟨hmul, rfl⟩
  have hdivB : (.div : ExprOp 3) ∈ ExprOp.binSet P := ExprOp.mem_binSet.mpr ⟨hdiv, rfl⟩
  have hl0 : (.var 0 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)
  have hl1 : (.var 1 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 1)
  have hl2 : (.var 2 : ExprOp 3) ∈ ExprOp.leafSet 3 := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 2)
  have ha := rightDeep5Assign_tree_and_cozad_redun hdivB hdivB hl0 hl1 hl2 ⟨0, rfl⟩
    (by decide) (by decide) (by decide)
  have hb := rightDeep5Assign_tree_and_cozad_redun hmulB hdivB hl0 hl2 hl1 ⟨0, rfl⟩
    (by decide) (by decide) (by decide)
  refine ⟨fun x ↦ by
    simp only [e_a, e_b, SymExpr.eval_div, SymExpr.eval_mul, SymExpr.eval_var,
      div_div_eq_mul_div, mul_div_assoc'], ?_, ?_⟩
  · refine ⟨rightDeep5Assign_binary hdivB hdivB hl0 hl1 hl2, ha.1, ha.2, ?_⟩
    refine ⟨fun n _ _ ↦ ?_, fun n _ _ ↦ ?_, fun n _ ↦ ?_, ha.2.2.1, ha.2.2.2⟩
    · change rightDeep5Assign _ _ _ _ _ n .add + rightDeep5Assign _ _ _ _ _ (2 * n + 1) .sub ≤ 1
      simp [rightDeep5Assign]
    · change rightDeep5Assign _ _ _ _ _ n .mul + rightDeep5Assign _ _ _ _ _ (2 * n + 1) .div ≤ 1
      simp [rightDeep5Assign]; split_ifs <;> norm_num
    · change rightDeep5Assign _ _ _ _ _ (2 * n + 1) .cst ≤
          rightDeep5Assign _ _ _ _ _ n .add + rightDeep5Assign _ _ _ _ _ n .mul
      simp [rightDeep5Assign]
  · refine ⟨rightDeep5Assign_binary hmulB hdivB hl0 hl2 hl1, hb.1, hb.2, fun hred ↦ ?_⟩
    have h9b := hred.2.1 1 (by decide) one_not_mem_perfectRoots_rightDeepTree5
    have hmul1 : y_b 1 .mul = 1 := by simp [y_b]
    have hdiv3 : y_b 3 .div = 1 := by simp [y_b]
    linarith

end RedundancyWitnesses

end Papers.arxiv_2102_08351
