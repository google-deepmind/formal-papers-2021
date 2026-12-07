module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.LocalGraphTopology.PlanarTree
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2107_11706.StarElimination

import Mathlib.Data.Set.Card

/-!
# Cubic Lattice, Complete Binary Tree, and Bounded-Degree Infinite Graphs

This module formalizes the three-dimensional cubic lattice bounds, the infinite complete binary
tree evaluation, and the general bounded-degree existence and well-spaced row upper bound from
Section 3 ("Total difference labeling of infinite graphs") of Benson-Tilsen, Brock, Faunce, Kumar,
Stein, and Zelinsky, *Total Difference Chromatic Numbers of Regular Infinite Graphs*
(`arXiv:2107.11706v3`), under standard Lean axioms:

1. **Infinite cubic lattice $\Omega_{Q_3}$ (`intLatticeGraph 3`)**: The modulus-$7$ well-spaced
   row $13$-total difference vertex labeling `cubicLatticeLabeling` and two-sided bounds
   `totalDiffChromaticNumber_intLatticeGraph_three_bounds`
   ($12 \le \chi_{td}(\Omega_{Q_3}) \le 13$).
2. **Infinite complete binary tree $B$ (`binaryTreeGraph`)**: Recursive $7$-state child-rule
   labeling `binaryTreeLabeling`, radius-$3$ metric-ball star-elimination away from the degree-$2$
   root, and exact evaluation `totalDiffChromaticNumber_binaryTreeGraph` ($\chi_{td}(B) = 7$).
3. **Bounded-degree existence, degree necessity, and well-spaced row bound**: Extended maximum
   degree `emaxDegree`, Cartesian box-product subadditivity `emaxDegree_boxProd_le`, the degree
   upper bound `emaxDegree_le_pred_of_hasTotalDiffLabeling` ($\Delta(G) \le k - 1$ for any graph
   admitting a $k$-total difference labeling), the $\Delta(G)^2$ punctured-$2$-ball cardinality
   bound `finite_and_ncard_puncturedTwoBall_le`, transfinite well-ordering greedy labeling
   `totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one` for arbitrary vertex types, the
   exact finiteness equivalence `totalDiffChromaticNumber_lt_top_iff_emaxDegree_lt_top`, and the
   countable-infinite specialization `totalDiffChromaticNumber_le_of_countable_infinite`
   ($\chi_{td}(G) \le E(\Delta(G)^2 + 1) < \infty$).

## Main declarations

- **Cubic lattice**: `cubicLatticeLabeling`, `cubicLatticeLabeling_def`,
  `isTotalDiffVertexLabeling_cubicLatticeLabeling`,
  `totalDiffChromaticNumber_intLatticeGraph_three_bounds`.
- **Infinite complete binary tree**: `binaryTreeChild`, `binaryTreeState`,
  `binaryTreeLabeling`, `isTotalDiffVertexLabeling_binaryTreeLabeling`,
  `totalDiffChromaticNumber_binaryTreeGraph`.
- **Bounded-degree infinite graphs**: `emaxDegree`, `emaxDegree_eq_coe_maxDegree`,
  `emaxDegree_eq_of_isRegularOfDegree`, `emaxDegree_le_pred_of_hasTotalDiffLabeling`,
  `emaxDegree_boxProd_le`, `finite_and_ncard_puncturedTwoBall_le`,
  `totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one`,
  `totalDiffChromaticNumber_lt_top_of_emaxDegree_lt_top`,
  `totalDiffChromaticNumber_lt_top_iff_emaxDegree_lt_top`,
  `totalDiffChromaticNumber_le_of_countable_infinite`.

## Source correspondence

Corresponds to the second half of Section 3 ("Total difference labeling of infinite graphs",
lines 1086–1131) of `arXiv:2107.11706v3` (`main.tex`):
- Theorem 11 (lines 1086–1090): `cubicLatticeLabeling`,
  `isTotalDiffVertexLabeling_cubicLatticeLabeling`,
  `totalDiffChromaticNumber_intLatticeGraph_three_bounds`.
- Theorem 12 (lines 1094–1113): `binaryTreeChild`, `binaryTreeState`, `binaryTreeLabeling`,
  `isTotalDiffVertexLabeling_binaryTreeLabeling`, `totalDiffChromaticNumber_binaryTreeGraph`.
- Line 1115 (unbounded-degree obstruction and finiteness characterization):
  `emaxDegree_le_pred_of_hasTotalDiffLabeling`,
  `totalDiffChromaticNumber_lt_top_iff_emaxDegree_lt_top`, `emaxDegree_boxProd_le`.
- Theorem 13 (`\label{Infinite labelings exist}`, lines 1117–1129): `emaxDegree`,
  `emaxDegree_eq_coe_maxDegree`, `emaxDegree_eq_of_isRegularOfDegree`,
  `finite_and_ncard_puncturedTwoBall_le`,
  `totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one`,
  `totalDiffChromaticNumber_lt_top_of_emaxDegree_lt_top`,
  `totalDiffChromaticNumber_le_of_countable_infinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Infinite Cubic Lattice $\Omega_{Q_3}$ -/

section CubicLattice

/-- Periodic `13`-total difference vertex labeling of the `3`-dimensional cubic lattice
`SimpleGraph.intLatticeGraph 3`, assigning the minimal `7`-element well-spaced row
`[1, 3, 4, 9, 10, 12, 13]` to `(p 0 + 2 * p 1 + 3 * p 2) % 7`. -/
def cubicLatticeLabeling (p : Fin 3 → ℤ) : ℕ :=
  ![1, 3, 4, 9, 10, 12, 13] ⟨((p 0 + 2 * p 1 + 3 * p 2) % 7).toNat, by omega⟩

/-- Definitional expansion of `cubicLatticeLabeling`. -/
lemma cubicLatticeLabeling_def (p : Fin 3 → ℤ) :
    cubicLatticeLabeling p =
      ![1, 3, 4, 9, 10, 12, 13] ⟨((p 0 + 2 * p 1 + 3 * p 2) % 7).toNat, by omega⟩ := by rfl

private abbrev cubicLin (p : Fin 3 → ℤ) : ℤ :=
  p 0 + 2 * p 1 + 3 * p 2

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma cubicLin_sub_bounds_and_ne_zero {u v : Fin 3 → ℤ}
    (huv : (intLatticeGraph 3).Adj u v) :
    -3 ≤ cubicLin u - cubicLin v ∧ cubicLin u - cubicLin v ≤ 3 ∧
      cubicLin u - cubicLin v ≠ 0 := by
  obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp huv
  rcases fin_three_cases i with rfl | rfl | rfl
  · have h1 : u 1 = v 1 := heq 1 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    rw [Int.abs_eq_natAbs] at habs
    dsimp only [cubicLin]
    omega
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h2 : u 2 = v 2 := heq 2 (by decide)
    rw [Int.abs_eq_natAbs] at habs
    dsimp only [cubicLin]
    omega
  · have h0 : u 0 = v 0 := heq 0 (by decide)
    have h1 : u 1 = v 1 := heq 1 (by decide)
    rw [Int.abs_eq_natAbs] at habs
    dsimp only [cubicLin]
    omega

private lemma cubicLin_eq_of_adj_eq_diff {u v w : Fin 3 → ℤ}
    (hvu : (intLatticeGraph 3).Adj v u) (hvw : (intLatticeGraph 3).Adj v w)
    (heq_diff : cubicLin u - cubicLin v = cubicLin w - cubicLin v) :
    u = w := by
  obtain ⟨i, hi_eq, hi_abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hvu
  obtain ⟨j, hj_eq, hj_abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hvw
  rw [Int.abs_eq_natAbs] at hi_abs hj_abs
  ext k
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    rcases fin_three_cases k with rfl | rfl | rfl <;>
    · dsimp only [cubicLin] at heq_diff
      try have := hi_eq 0 (by decide)
      try have := hi_eq 1 (by decide)
      try have := hi_eq 2 (by decide)
      try have := hj_eq 0 (by decide)
      try have := hj_eq 1 (by decide)
      try have := hj_eq 2 (by decide)
      omega

/-- `cubicLatticeLabeling` is a proper `13`-total difference vertex labeling of
`SimpleGraph.intLatticeGraph 3`. -/
theorem isTotalDiffVertexLabeling_cubicLatticeLabeling :
    IsTotalDiffVertexLabeling (intLatticeGraph 3) 13 cubicLatticeLabeling := by
  let wsrVec : Fin 7 → ℕ := ![1, 3, 4, 9, 10, 12, 13]
  let W : Finset ℕ := {1, 3, 4, 9, 10, 12, 13}
  have hW_wsr : IsWellSpacedFinset W := by decide
  have hW_mem : ∀ s : Fin 7, wsrVec s ∈ W := by decide
  have hW_Icc : ∀ s : Fin 7, wsrVec s ∈ Set.Icc 1 13 := by decide
  have hW_inj : Function.Injective wsrVec := by decide
  have hf_mem : ∀ p : Fin 3 → ℤ, cubicLatticeLabeling p ∈ W := fun _ ↦ hW_mem _
  have hmod_eq : ∀ {x y : Fin 3 → ℤ},
      cubicLatticeLabeling x = cubicLatticeLabeling y → cubicLin x % 7 = cubicLin y % 7 := by
    intro x y hEq
    have hidx : ((cubicLin x % 7).toNat : ℕ) = (cubicLin y % 7).toNat :=
      congrArg Fin.val (hW_inj hEq)
    omega
  have hadj_ne : ∀ ⦃u v : Fin 3 → ℤ⦄, (intLatticeGraph 3).Adj u v →
      cubicLatticeLabeling u ≠ cubicLatticeLabeling v := by
    intro u v huv hEq
    have hmod := hmod_eq hEq
    have hd := cubicLin_sub_bounds_and_ne_zero huv
    omega
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff]
  refine ⟨fun _ ↦ hW_Icc _, hadj_ne, ?_, ?_, ?_⟩
  · rintro ⟨u, v, -, h2⟩
    exact hW_wsr.ne_two_mul (hf_mem u) (hf_mem v) h2
  · rintro ⟨u, v, w, huv, hvw, huw, hEq⟩
    have hmod := hmod_eq hEq
    have hdu := cubicLin_sub_bounds_and_ne_zero huv
    have hdw := cubicLin_sub_bounds_and_ne_zero hvw.symm
    have hdiff_eq : cubicLin u - cubicLin v = cubicLin w - cubicLin v := by omega
    exact huw (cubicLin_eq_of_adj_eq_diff huv.symm hvw hdiff_eq)
  · rintro ⟨u, v, w, huv, -, -, hap⟩
    exact hadj_ne huv (hW_wsr.threeAPFree (hf_mem u) (hf_mem v) (hf_mem w) (by omega))

/-- The total difference chromatic number of the `3`-dimensional cubic lattice graph
`SimpleGraph.intLatticeGraph 3` satisfies `12 ≤ totalDiffChromaticNumber (intLatticeGraph 3)` and
`totalDiffChromaticNumber (intLatticeGraph 3) ≤ 13`. -/
theorem totalDiffChromaticNumber_intLatticeGraph_three_bounds :
    (12 : ℕ∞) ≤ totalDiffChromaticNumber (intLatticeGraph 3) ∧
      totalDiffChromaticNumber (intLatticeGraph 3) ≤ 13 :=
  ⟨twelve_le_totalDiffChromaticNumber_of_isRegularOfDegree_six
      (isRegularOfDegree_intLatticeGraph 3),
    totalDiffChromaticNumber_le_coe_iff.mpr
      (hasTotalDiffLabeling_iff_vertex.mpr
        ⟨cubicLatticeLabeling, isTotalDiffVertexLabeling_cubicLatticeLabeling⟩)⟩

end CubicLattice

/-! ### 2. Infinite Complete Binary Tree $B$ -/

section BinaryTree

/-- Child-pair transition function on `Fin 7` (representing labels `1` through `7`) for the
infinite complete binary tree: `1 ↦ (3, 5)`, `2 ↦ (5, 7)`, `3 ↦ (2, 7)`, `4 ↦ (6, 7)`,
`5 ↦ (4, 7)`, `6 ↦ (1, 2)`, and `7 ↦ (1, 6)`. -/
def binaryTreeChild : Fin 7 → Bool → Fin 7
  | ⟨0, _⟩, false => ⟨2, by decide⟩
  | ⟨0, _⟩, true => ⟨4, by decide⟩
  | ⟨1, _⟩, false => ⟨4, by decide⟩
  | ⟨1, _⟩, true => ⟨6, by decide⟩
  | ⟨2, _⟩, false => ⟨1, by decide⟩
  | ⟨2, _⟩, true => ⟨6, by decide⟩
  | ⟨3, _⟩, false => ⟨5, by decide⟩
  | ⟨3, _⟩, true => ⟨6, by decide⟩
  | ⟨4, _⟩, false => ⟨3, by decide⟩
  | ⟨4, _⟩, true => ⟨6, by decide⟩
  | ⟨5, _⟩, false => ⟨0, by decide⟩
  | ⟨5, _⟩, true => ⟨1, by decide⟩
  | ⟨6, _⟩, false => ⟨0, by decide⟩
  | ⟨6, _⟩, true => ⟨5, by decide⟩

/-- Recursive `Fin 7` state along a binary word in `List Bool`, starting at `0` (label `1`) at the
root `[]` and applying `binaryTreeChild` for each prepended bit. -/
def binaryTreeState : List Bool → Fin 7
  | [] => ⟨0, by decide⟩
  | b :: u => binaryTreeChild (binaryTreeState u) b

@[simp, grind =]
theorem binaryTreeState_nil : binaryTreeState [] = 0 := by rfl

@[simp, grind =]
theorem binaryTreeState_cons (b : Bool) (u : List Bool) :
    binaryTreeState (b :: u) = binaryTreeChild (binaryTreeState u) b := by rfl

/-- `7`-total difference vertex labeling of `SimpleGraph.binaryTreeGraph`, assigning
`(binaryTreeState u).val + 1 ∈ {1, ..., 7}` to each binary word `u : List Bool`. -/
def binaryTreeLabeling (u : List Bool) : ℕ :=
  (binaryTreeState u).val + 1

/-- Definitional expansion of `binaryTreeLabeling`. -/
lemma binaryTreeLabeling_def (u : List Bool) :
    binaryTreeLabeling u = (binaryTreeState u).val + 1 := by rfl

@[simp, grind =]
theorem binaryTreeLabeling_nil : binaryTreeLabeling [] = 1 := by rfl

@[simp, grind =]
theorem binaryTreeLabeling_cons (b : Bool) (u : List Bool) :
    binaryTreeLabeling (b :: u) = (binaryTreeChild (binaryTreeState u) b).val + 1 := by rfl

private lemma binaryTreeChild_edge_valid :
    ∀ (s : Fin 7) (b : Bool),
      (binaryTreeChild s b).val + 1 ≠ s.val + 1 ∧
        (binaryTreeChild s b).val + 1 ≠ 2 * (s.val + 1) ∧
        s.val + 1 ≠ 2 * ((binaryTreeChild s b).val + 1) := by decide

private lemma binaryTreeChild_siblings_dist_ne :
    ∀ (s : Fin 7) (b₁ b₂ : Bool), b₁ ≠ b₂ →
      Nat.dist ((binaryTreeChild s b₁).val + 1) (s.val + 1) ≠
        Nat.dist (s.val + 1) ((binaryTreeChild s b₂).val + 1) := by decide

private lemma binaryTreeChild_grandchild_dist_ne :
    ∀ (s : Fin 7) (b₁ b₂ : Bool),
      Nat.dist ((binaryTreeChild (binaryTreeChild s b₂) b₁).val + 1)
          ((binaryTreeChild s b₂).val + 1) ≠
        Nat.dist ((binaryTreeChild s b₂).val + 1) (s.val + 1) := by decide

/-- `binaryTreeLabeling` is a proper `7`-total difference vertex labeling of
`SimpleGraph.binaryTreeGraph`. -/
theorem isTotalDiffVertexLabeling_binaryTreeLabeling :
    IsTotalDiffVertexLabeling binaryTreeGraph 7 binaryTreeLabeling := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · rw [binaryTreeLabeling_def, Set.mem_Icc]
    have hlt := (binaryTreeState u).isLt
    omega
  · intro u v hadj
    rcases (binaryTreeGraph_adj u v).mp hadj with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact binaryTreeChild_edge_valid (binaryTreeState v) b
    · obtain ⟨h1, h2, h3⟩ := binaryTreeChild_edge_valid (binaryTreeState u) b
      exact ⟨h1.symm, h3, h2⟩
  · intro u v w huv hvw huw
    rcases (binaryTreeGraph_adj u v).mp huv with ⟨b₁, rfl⟩ | ⟨b₁, hvu_eq⟩ <;>
      rcases (binaryTreeGraph_adj v w).mp hvw with ⟨b₂, rfl⟩ | ⟨b₂, hvw_eq⟩
    · exact binaryTreeChild_grandchild_dist_ne (binaryTreeState w) b₁ b₂
    · subst hvw_eq
      exact binaryTreeChild_siblings_dist_ne (binaryTreeState v) b₁ b₂
        (fun hb ↦ huw (congrArg (· :: v) hb))
    · exact False.elim (huw (List.cons.inj hvu_eq).2.symm)
    · subst hvu_eq
      subst hvw_eq
      intro hdist
      have hcomm :
          Nat.dist ((binaryTreeChild (binaryTreeChild (binaryTreeState u) b₁) b₂).val + 1)
              ((binaryTreeChild (binaryTreeState u) b₁).val + 1) =
            Nat.dist ((binaryTreeChild (binaryTreeState u) b₁).val + 1)
              ((binaryTreeState u).val + 1) := by
        rw [Nat.dist_comm, Nat.dist_comm _ ((binaryTreeState u).val + 1)]
        exact hdist.symm
      exact binaryTreeChild_grandchild_dist_ne (binaryTreeState u) b₂ b₁ hcomm

private lemma length_le_add_walk_length_binaryTreeGraph {x y : List Bool}
    (p : binaryTreeGraph.Walk x y) : x.length ≤ y.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hstep : a.length ≤ b.length + 1 := by
      rcases (binaryTreeGraph_adj a b).mp hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp
      · simp only [List.length_cons]
        omega
    rw [Walk.length_cons]
    omega

/-- The total difference chromatic number of the infinite complete binary tree
`SimpleGraph.binaryTreeGraph` is `7`. -/
theorem totalDiffChromaticNumber_binaryTreeGraph :
    totalDiffChromaticNumber binaryTreeGraph = 7 := by
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr
      (hasTotalDiffLabeling_iff_vertex.mpr
        ⟨binaryTreeLabeling, isTotalDiffVertexLabeling_binaryTreeLabeling⟩)
  · refine seven_le_totalDiffChromaticNumber_of_neighbors_three_ball
      (v₀ := [false, false, false, false]) fun u hu ↦ ?_
    have hne_top : binaryTreeGraph.edist [false, false, false, false] u ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hu
    obtain ⟨p, hp⟩ := binaryTreeGraph.exists_walk_of_edist_ne_top hne_top
    have hp_le : p.length ≤ 3 := by
      have hcast : (p.length : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) := hp ▸ hu
      exact Nat.cast_le.mp hcast
    have hlen : 1 ≤ u.length := by
      have hwalk := length_le_add_walk_length_binaryTreeGraph p
      simp only [List.length_cons, List.length_nil] at hwalk
      omega
    cases u with
    | nil => simp at hlen
    | cons b tail =>
      refine ⟨{false :: b :: tail, true :: b :: tail, tail}, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          intro hEq
          have hL := congrArg List.length hEq
          simp only [List.length_cons] at hL
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq,
            Bool.false_eq_true, false_and, false_or]
          intro hEq
          have hL := congrArg List.length hEq
          simp only [List.length_cons] at hL
          omega
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [binaryTreeGraph_adj]
        rcases hw with rfl | rfl | rfl
        · exact Or.inr ⟨false, rfl⟩
        · exact Or.inr ⟨true, rfl⟩
        · exact Or.inl ⟨b, rfl⟩

end BinaryTree

/-! ### 3. Bounded-Degree Infinite Graphs and Well-Spaced Row Bound -/

section BoundedDegreeInfinite

variable {V : Type*}

/-- The extended maximum degree $\Delta(G) \in \mathbb{N}_\infty$ of a simple graph `G` (finite or
infinite), defined as `⨆ v : V, ENat.card (G.neighborSet v)` (`0` when `V` is empty, and `⊤` when
vertex degrees are unbounded or some vertex has infinitely many neighbors). -/
noncomputable def emaxDegree (G : SimpleGraph V) : ℕ∞ :=
  ⨆ v : V, ENat.card (G.neighborSet v)

/-- Definitional expansion of `emaxDegree`. -/
lemma emaxDegree_def (G : SimpleGraph V) :
    emaxDegree G = ⨆ v : V, ENat.card (G.neighborSet v) := by rfl

@[simp, grind =]
theorem emaxDegree_bot : emaxDegree (⊥ : SimpleGraph V) = 0 := by
  rw [emaxDegree_def]
  simp

/-- On any finite simple graph `G`, `emaxDegree G` coincides with `(G.maxDegree : ℕ∞)`. -/
theorem emaxDegree_eq_coe_maxDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    emaxDegree G = (G.maxDegree : ℕ∞) := by
  rw [emaxDegree_def]
  rcases isEmpty_or_nonempty V with hE | hne
  · simp
  · apply le_antisymm
    · refine iSup_le fun v ↦ ?_
      rw [ENat.card_coe_set_eq, ← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
        G.card_neighborFinset_eq_degree]
      exact Nat.cast_le.mpr (G.degree_le_maxDegree v)
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      refine le_trans ?_ (le_iSup (fun u : V ↦ ENat.card (G.neighborSet u)) v)
      rw [ENat.card_coe_set_eq, ← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard,
        G.card_neighborFinset_eq_degree, hv]

/-- Any nonempty locally finite `d`-regular simple graph `G` has `emaxDegree G = (d : ℕ∞)`. -/
theorem emaxDegree_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (h : G.IsRegularOfDegree d) :
    emaxDegree G = (d : ℕ∞) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [emaxDegree_def]
  have hcard : ∀ v : V, ENat.card (G.neighborSet v) = (d : ℕ∞) := fun v ↦ by
    rw [ENat.card_eq_coe_fintype_card, G.card_neighborSet_eq_degree, h v]
  exact le_antisymm (iSup_le fun v ↦ (hcard v).le)
    ((hcard v₀).symm.le.trans (le_iSup (fun v : V ↦ ENat.card (G.neighborSet v)) v₀))

/-- Every simple graph `G` admitting a proper `k`-total difference labeling has extended maximum
degree bounded above by `k - 1`, since the vertex restriction is injective on each neighborhood
`G.neighborSet v` and omits `f v` within `{1, ..., k}`. -/
theorem emaxDegree_le_pred_of_hasTotalDiffLabeling {G : SimpleGraph V} {k : ℕ}
    (h : HasTotalDiffLabeling G k) :
    emaxDegree G ≤ ((k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp h
  obtain ⟨hIcc, hne, -, hns, -⟩ := isTotalDiffVertexLabeling_iff.mp hf
  rw [emaxDegree_def]
  refine iSup_le fun v ↦ ?_
  let S : Finset ℕ := (Finset.Icc 1 k).erase (f v)
  have hfv_mem : f v ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr (Set.mem_Icc.mp (hIcc v))
  have hS_card : S.card ≤ k - 1 := by
    rw [Finset.card_erase_of_mem hfv_mem, Nat.card_Icc]
    omega
  have hinj : Set.InjOn f (G.neighborSet v) := by
    intro u hu w hw hfuw
    by_contra huw
    exact hns (hasLabelSandwich_iff.mpr ⟨u, v, w, hu.symm, hw, huw, hfuw⟩)
  have hsub : f '' G.neighborSet v ⊆ (S : Set ℕ) := by
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨(hne hu).symm, Finset.mem_Icc.mpr (Set.mem_Icc.mp (hIcc u))⟩)
  rw [ENat.card_coe_set_eq, ← hinj.encard_image]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr hS_card

/-- Subadditivity of `emaxDegree` under the Cartesian box product `G □ H`. -/
theorem emaxDegree_boxProd_le {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    emaxDegree (G □ H) ≤ emaxDegree G + emaxDegree H := by
  rw [emaxDegree_def]
  refine iSup_le fun x ↦ ?_
  have hsub : (G □ H).neighborSet x ⊆
      (fun v' ↦ (v', x.2)) '' G.neighborSet x.1 ∪
        (fun w' ↦ (x.1, w')) '' H.neighborSet x.2 := by
    rintro ⟨v', w'⟩ hadj
    rcases (boxProd_adj (G := G) (H := H)).mp hadj with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
    · exact Or.inl ⟨v', hv, rfl⟩
    · exact Or.inr ⟨w', hw, rfl⟩
  calc ENat.card ((G □ H).neighborSet x)
      = ((G □ H).neighborSet x).encard := ENat.card_coe_set_eq _
    _ ≤ ((fun v' ↦ (v', x.2)) '' G.neighborSet x.1 ∪
          (fun w' ↦ (x.1, w')) '' H.neighborSet x.2).encard :=
        Set.encard_le_encard hsub
    _ ≤ ((fun v' ↦ (v', x.2)) '' G.neighborSet x.1).encard +
          ((fun w' ↦ (x.1, w')) '' H.neighborSet x.2).encard :=
        Set.encard_union_le _ _
    _ ≤ (G.neighborSet x.1).encard + (H.neighborSet x.2).encard :=
        add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)
    _ = ENat.card (G.neighborSet x.1) + ENat.card (H.neighborSet x.2) := by
        rw [ENat.card_coe_set_eq, ENat.card_coe_set_eq]
    _ ≤ emaxDegree G + emaxDegree H :=
        add_le_add (le_iSup (fun v : V ↦ ENat.card (G.neighborSet v)) x.1)
          (le_iSup (fun w : W ↦ ENat.card (H.neighborSet w)) x.2)

/-- **Punctured-`2`-ball cardinality bound**: if every vertex of `G` has at most `Δ` neighbors,
then for every `v : V` the set `{u : V | u ≠ v ∧ G.edist v u ≤ 2}` of vertices at distance `1` or
`2` from `v` is finite of cardinality at most `Δ ^ 2`. -/
theorem finite_and_ncard_puncturedTwoBall_le {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v : V, ENat.card (G.neighborSet v) ≤ (Δ : ℕ∞)) (v : V) :
    {u : V | u ≠ v ∧ G.edist v u ≤ 2}.Finite ∧
      {u : V | u ≠ v ∧ G.edist v u ≤ 2}.ncard ≤ Δ ^ 2 := by
  classical
  have hfin : ∀ x : V, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard ≤ Δ := fun x ↦ by
    have hx := hΔ x
    rw [ENat.card_coe_set_eq, Set.encard_le_coe_iff_finite_ncard_le] at hx
    exact hx
  let N : V → Finset V := fun x ↦ (hfin x).1.toFinset
  have hmem_N : ∀ x y : V, y ∈ N x ↔ G.Adj x y := fun x y ↦ (hfin x).1.mem_toFinset
  have hcard_N : ∀ x : V, (N x).card ≤ Δ := fun x ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hfin x).1]
    exact (hfin x).2
  let P₂ : Finset V := N v ∪ (N v).biUnion (fun w ↦ (N w).erase v)
  have hsub : {u : V | u ≠ v ∧ G.edist v u ≤ 2} ⊆ (P₂ : Set V) := by
    rintro u ⟨huv, hed⟩
    have hne_top : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
    have hplen : p.length ≤ 2 := by
      have hcast : (p.length : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hp ▸ hed
      exact Nat.cast_le.mp hcast
    rw [Finset.mem_coe, Finset.mem_union]
    match p with
    | .nil => exact (huv rfl).elim
    | .cons h₁ .nil => exact Or.inl ((hmem_N v u).mpr h₁)
    | .cons (v := w) h₁ (.cons h₂ .nil) =>
      refine Or.inr (Finset.mem_biUnion.mpr ⟨w, (hmem_N v w).mpr h₁, ?_⟩)
      exact Finset.mem_erase.mpr ⟨huv, (hmem_N w u).mpr h₂⟩
    | .cons _ (.cons _ (.cons _ _)) =>
      simp only [Walk.length_cons] at hplen
      omega
  have hB_fin : {u : V | u ≠ v ∧ G.edist v u ≤ 2}.Finite := P₂.finite_toSet.subset hsub
  refine ⟨hB_fin, ?_⟩
  have hP₂_le : P₂.card ≤ Δ ^ 2 := by
    have hbi : ((N v).biUnion (fun w ↦ (N w).erase v)).card ≤ (N v).card * (Δ - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ w ∈ N v, ((N w).erase v).card
          ≤ ∑ _w ∈ N v, (Δ - 1) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hvw : v ∈ N w := (hmem_N w v).mpr ((hmem_N v w).mp hw).symm
            rw [Finset.card_erase_of_mem hvw]
            have hcw := hcard_N w
            omega
        _ = (N v).card * (Δ - 1) := by simp
    have hunion : P₂.card ≤ (N v).card + (N v).card * (Δ - 1) :=
      Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left hbi _)
    have hNv := hcard_N v
    have hmono : (N v).card + (N v).card * (Δ - 1) ≤ Δ + Δ * (Δ - 1) :=
      Nat.add_le_add hNv (Nat.mul_le_mul_right (Δ - 1) hNv)
    have hsq : Δ + Δ * (Δ - 1) = Δ ^ 2 := by
      rcases Δ with _ | d
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    exact hunion.trans (hmono.trans hsq.le)
  exact (Set.ncard_le_ncard hsub P₂.finite_toSet).trans (by simpa using hP₂_le)

/-- **Well-spaced row upper bound for bounded-degree graphs**: every simple graph `G` (finite,
countable, or uncountable) with finite extended maximum degree `emaxDegree G < ⊤` satisfies
`totalDiffChromaticNumber G ≤ (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1) : ℕ∞)`. -/
theorem totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one {G : SimpleGraph V}
    (hΔ : emaxDegree G < ⊤) :
    totalDiffChromaticNumber G ≤
      (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1) : ℕ∞) := by
  classical
  let Δ : ℕ := (emaxDegree G).toNat
  have hdeg : ∀ v : V, ENat.card (G.neighborSet v) ≤ (Δ : ℕ∞) := fun v ↦ by
    have hle : ENat.card (G.neighborSet v) ≤ emaxDegree G :=
      le_iSup (fun u : V ↦ ENat.card (G.neighborSet u)) v
    rwa [← ENat.natCast_toNat hΔ.ne] at hle
  obtain ⟨R, hR_wsr, hR_card, hR_max⟩ :=
    exists_isWellSpacedFinset_card_eq_minWellSpacedMax (Δ ^ 2 + 1)
  have hball := finite_and_ncard_puncturedTwoBall_le hdeg
  let predSet (v : V) : Set V :=
    {u : V | WellOrderingRel u v ∧ u ≠ v ∧ G.edist v u ≤ 2}
  have hsub_pred (v : V) : predSet v ⊆ {u : V | u ≠ v ∧ G.edist v u ≤ 2} :=
    fun _ hu ↦ hu.2
  have hpred_fin (v : V) : (predSet v).Finite :=
    (hball v).1.subset (hsub_pred v)
  let predFinset (v : V) : Finset V := (hpred_fin v).toFinset
  have hpred_card (v : V) : (predFinset v).card ≤ Δ ^ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (hpred_fin v)]
    exact (Set.ncard_le_ncard (hsub_pred v) (hball v).1).trans (hball v).2
  have hpred_rel (v : V) {u : V} (hu : u ∈ predFinset v) : WellOrderingRel u v :=
    ((hpred_fin v).mem_toFinset.mp hu).1
  have hne_sdiff (s : Finset ℕ) (hs : s.card ≤ Δ ^ 2) : (R \ s).Nonempty := by
    have hlt : s.card < R.card := by omega
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hlt.not_ge (Finset.card_le_card hemp)
  let step : ∀ v : V, (∀ u : V, WellOrderingRel u v → ℕ) → ℕ := fun v ih ↦
    let used := (predFinset v).attach.image fun u ↦ ih u.1 (hpred_rel v u.2)
    have hused : used.card ≤ Δ ^ 2 :=
      Finset.card_image_le.trans ((Finset.card_attach (s := predFinset v)).symm ▸ hpred_card v)
    (R \ used).min' (hne_sdiff used hused)
  let f : V → ℕ := WellFounded.fix WellOrderingRel.isWellOrder.wf step
  have hf_mem (v : V) : f v ∈ R \ (predFinset v).image f := by
    have hfix : f v = step v (fun u _ ↦ f u) :=
      WellFounded.fix_eq WellOrderingRel.isWellOrder.wf step v
    let used := (predFinset v).attach.image fun u ↦ f u.1
    have hused : used.card ≤ Δ ^ 2 :=
      Finset.card_image_le.trans ((Finset.card_attach (s := predFinset v)).symm ▸ hpred_card v)
    have himg : used = (predFinset v).image f := by
      ext x
      simp [used]
    have hmem : step v (fun u _ ↦ f u) ∈ R \ used :=
      Finset.min'_mem (R \ used) (hne_sdiff used hused)
    rwa [← hfix, himg] at hmem
  have hf_R (v : V) : f v ∈ R := (Finset.mem_sdiff.mp (hf_mem v)).1
  have hdist1_le_2 : ∀ ⦃u v : V⦄, G.Adj u v → G.edist u v ≤ 2 := fun _ _ huv ↦
    (Walk.cons huv .nil).edist_le.trans (by simp)
  have hdist2_ne : ∀ ⦃u v : V⦄, u ≠ v → G.edist u v ≤ 2 → f u ≠ f v := by
    intro u v huv hed hEq
    rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
    · have hu_mem : u ∈ predFinset v :=
        (hpred_fin v).mem_toFinset.mpr ⟨hlt, huv, G.edist_comm ▸ hed⟩
      exact (Finset.mem_sdiff.mp (hf_mem v)).2 (Finset.mem_image.mpr ⟨u, hu_mem, hEq⟩)
    · exact huv rfl
    · have hv_mem : v ∈ predFinset u :=
        (hpred_fin u).mem_toFinset.mpr ⟨hgt, huv.symm, hed⟩
      exact (Finset.mem_sdiff.mp (hf_mem u)).2 (Finset.mem_image.mpr ⟨v, hv_mem, hEq.symm⟩)
  rw [totalDiffChromaticNumber_le_coe_iff, hasTotalDiffLabeling_iff_vertex]
  refine ⟨f, ?_⟩
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨hR_wsr.one_le (hf_R v), hR_max _ (hf_R v)⟩
  · intro u v huv
    exact hdist2_ne huv.ne (hdist1_le_2 huv)
  · rintro ⟨u, v, -, h2⟩
    exact hR_wsr.ne_two_mul (hf_R u) (hf_R v) h2
  · rintro ⟨u, v, w, huv, hvw, huw, hEq⟩
    exact hdist2_ne huw (Walk.cons huv (.cons hvw .nil)).edist_le hEq
  · rintro ⟨u, v, w, huv, -, -, hap⟩
    have hfuv : f u = f v := hR_wsr.threeAPFree (hf_R u) (hf_R v) (hf_R w) (by omega)
    exact hdist2_ne huv.ne (hdist1_le_2 huv) hfuv

/-- Every simple graph `G` with `emaxDegree G < ⊤` has finite total difference chromatic number
`totalDiffChromaticNumber G < ⊤`. -/
theorem totalDiffChromaticNumber_lt_top_of_emaxDegree_lt_top {G : SimpleGraph V}
    (hΔ : emaxDegree G < ⊤) :
    totalDiffChromaticNumber G < ⊤ :=
  (totalDiffChromaticNumber_le_minWellSpacedMax_sq_add_one hΔ).trans_lt
    (ENat.natCast_lt_top (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1)))

/-- A simple graph `G` has finite total difference chromatic number if and only if its extended
maximum degree `emaxDegree G` is finite. -/
theorem totalDiffChromaticNumber_lt_top_iff_emaxDegree_lt_top {G : SimpleGraph V} :
    totalDiffChromaticNumber G < ⊤ ↔ emaxDegree G < ⊤ := by
  refine ⟨fun hχ ↦ ?_, totalDiffChromaticNumber_lt_top_of_emaxDegree_lt_top⟩
  lift totalDiffChromaticNumber G to ℕ using hχ.ne with k hk
  have htdl : HasTotalDiffLabeling G k := totalDiffChromaticNumber_le_coe_iff.mp hk.symm.le
  exact (emaxDegree_le_pred_of_hasTotalDiffLabeling htdl).trans_lt (ENat.natCast_lt_top (k - 1))

/-- Every countable infinite simple graph `G` with finite maximum degree `emaxDegree G < ⊤` has
finite total difference chromatic number bounded above by
`minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1)`, constructed via an explicit enumeration
`V ≃ ℕ` without invoking `WellOrderingRel` on `V`. -/
theorem totalDiffChromaticNumber_le_of_countable_infinite [Countable V] [Infinite V]
    {G : SimpleGraph V} (hΔ : emaxDegree G < ⊤) :
    totalDiffChromaticNumber G < ⊤ ∧
      totalDiffChromaticNumber G ≤
        (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1) : ℕ∞) := by
  classical
  let Δ : ℕ := (emaxDegree G).toNat
  have hdeg : ∀ v : V, ENat.card (G.neighborSet v) ≤ (Δ : ℕ∞) := fun v ↦ by
    have hle : ENat.card (G.neighborSet v) ≤ emaxDegree G :=
      le_iSup (fun u : V ↦ ENat.card (G.neighborSet u)) v
    rwa [← ENat.natCast_toNat hΔ.ne] at hle
  obtain ⟨R, hR_wsr, hR_card, hR_max⟩ :=
    exists_isWellSpacedFinset_card_eq_minWellSpacedMax (Δ ^ 2 + 1)
  have hball := finite_and_ncard_puncturedTwoBall_le hdeg
  obtain ⟨hDen⟩ := nonempty_denumerable V
  let e : V ≃ ℕ := hDen.eqv
  let predSet (v : V) : Set V :=
    {u : V | e u < e v ∧ u ≠ v ∧ G.edist v u ≤ 2}
  have hsub_pred (v : V) : predSet v ⊆ {u : V | u ≠ v ∧ G.edist v u ≤ 2} :=
    fun _ hu ↦ hu.2
  have hpred_fin (v : V) : (predSet v).Finite :=
    (hball v).1.subset (hsub_pred v)
  let predFinset (v : V) : Finset V := (hpred_fin v).toFinset
  have hpred_card (v : V) : (predFinset v).card ≤ Δ ^ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (hpred_fin v)]
    exact (Set.ncard_le_ncard (hsub_pred v) (hball v).1).trans (hball v).2
  have hpred_rel (v : V) {u : V} (hu : u ∈ predFinset v) : e u < e v :=
    ((hpred_fin v).mem_toFinset.mp hu).1
  have hne_sdiff (s : Finset ℕ) (hs : s.card ≤ Δ ^ 2) : (R \ s).Nonempty := by
    have hlt : s.card < R.card := by omega
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hlt.not_ge (Finset.card_le_card hemp)
  let wf : WellFounded (fun u v : V ↦ e u < e v) := InvImage.wf e Nat.lt_wfRel.wf
  let step : ∀ v : V, (∀ u : V, e u < e v → ℕ) → ℕ := fun v ih ↦
    let used := (predFinset v).attach.image fun u ↦ ih u.1 (hpred_rel v u.2)
    have hused : used.card ≤ Δ ^ 2 :=
      Finset.card_image_le.trans ((Finset.card_attach (s := predFinset v)).symm ▸ hpred_card v)
    (R \ used).min' (hne_sdiff used hused)
  let f : V → ℕ := WellFounded.fix wf step
  have hf_mem (v : V) : f v ∈ R \ (predFinset v).image f := by
    have hfix : f v = step v (fun u _ ↦ f u) := WellFounded.fix_eq wf step v
    let used := (predFinset v).attach.image fun u ↦ f u.1
    have hused : used.card ≤ Δ ^ 2 :=
      Finset.card_image_le.trans ((Finset.card_attach (s := predFinset v)).symm ▸ hpred_card v)
    have himg : used = (predFinset v).image f := by
      ext x
      simp [used]
    have hmem : step v (fun u _ ↦ f u) ∈ R \ used :=
      Finset.min'_mem (R \ used) (hne_sdiff used hused)
    rwa [← hfix, himg] at hmem
  have hf_R (v : V) : f v ∈ R := (Finset.mem_sdiff.mp (hf_mem v)).1
  have hdist1_le_2 : ∀ ⦃u v : V⦄, G.Adj u v → G.edist u v ≤ 2 := fun _ _ huv ↦
    (Walk.cons huv .nil).edist_le.trans (by simp)
  have hdist2_ne : ∀ ⦃u v : V⦄, u ≠ v → G.edist u v ≤ 2 → f u ≠ f v := by
    intro u v huv hed hEq
    rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
    · have hu_mem : u ∈ predFinset v :=
        (hpred_fin v).mem_toFinset.mpr ⟨hlt, huv, G.edist_comm ▸ hed⟩
      exact (Finset.mem_sdiff.mp (hf_mem v)).2 (Finset.mem_image.mpr ⟨u, hu_mem, hEq⟩)
    · exact huv (e.injective heq)
    · have hv_mem : v ∈ predFinset u :=
        (hpred_fin u).mem_toFinset.mpr ⟨hgt, huv.symm, hed⟩
      exact (Finset.mem_sdiff.mp (hf_mem u)).2 (Finset.mem_image.mpr ⟨v, hv_mem, hEq.symm⟩)
  have hle : totalDiffChromaticNumber G ≤
      (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1) : ℕ∞) := by
    rw [totalDiffChromaticNumber_le_coe_iff, hasTotalDiffLabeling_iff_vertex]
    refine ⟨f, ?_⟩
    rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
      hasLabelStaircase_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact ⟨hR_wsr.one_le (hf_R v), hR_max _ (hf_R v)⟩
    · intro u v huv
      exact hdist2_ne huv.ne (hdist1_le_2 huv)
    · rintro ⟨u, v, -, h2⟩
      exact hR_wsr.ne_two_mul (hf_R u) (hf_R v) h2
    · rintro ⟨u, v, w, huv, hvw, huw, hEq⟩
      exact hdist2_ne huw (Walk.cons huv (.cons hvw .nil)).edist_le hEq
    · rintro ⟨u, v, w, huv, -, -, hap⟩
      have hfuv : f u = f v := hR_wsr.threeAPFree (hf_R u) (hf_R v) (hf_R w) (by omega)
      exact hdist2_ne huv.ne (hdist1_le_2 huv) hfuv
  exact ⟨hle.trans_lt
    (ENat.natCast_lt_top (minWellSpacedMax ((emaxDegree G).toNat ^ 2 + 1))), hle⟩

end BoundedDegreeInfinite

end Papers.arxiv_2107_11706
