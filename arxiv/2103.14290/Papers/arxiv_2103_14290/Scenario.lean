module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai, Jiawei
   Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, Chunyu Qi, "A Graph-based
   Conflict-free Cooperation Method for Intelligent Electric Vehicles at Unsignalized
   Intersections", arXiv:2103.14290, https://arxiv.org/abs/2103.14290. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Qing Xu, Mengchi Cai,
Jiawei Wang, Biao Xu, Xiangbin Wu, Jianqiang Wang, Keqiang Li, and Chunyu Qi,
"A Graph-based Conflict-free Cooperation Method for Intelligent Electric Vehicles at
Unsignalized Intersections", arXiv:2103.14290 (v3), https://arxiv.org/abs/2103.14290.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2103_14290.Defs

/-!
# Spanning Arborescences, Conflict-Feasible Passing Trees, and Same-Lane FIFO Bounds

This module proves the existence of a spanning rooted arborescence in every conflict directed
graph (Lemma 1), develops conflict-feasible passing trees and their clique-cover lower bound on
evacuation depth, exhibits an optimal depth-`3` passing tree on the six-vehicle benchmark
scenario, and proves the `12 ^ (N - 12) * 12!` combinatorial passing-order bound under same-lane
FIFO ordering from Chaoyi Chen et al., *"A Graph-based Conflict-free Cooperation Method for
Intelligent Electric Vehicles at Unsignalized Intersections"* (`arXiv:2103.14290v3`).

## Main declarations

* `Papers.arxiv_2103_14290.exists_spanning_isRootedTree_conflictDigraph`
* `Papers.arxiv_2103_14290.treeDepth`, `Papers.arxiv_2103_14290.evacuationDepth`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree.isCliqueCoverable_evacuationDepth`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree.cliqueCoverNumber_le_evacuationDepth`,
  `Papers.arxiv_2103_14290.IsConflictFeasibleTree.toNat_cliqueCoverNumber_le_evacuationDepth`,
  `Papers.arxiv_2103_14290.exists_isConflictFeasibleTree_exampleOneScenario`
* `Papers.arxiv_2103_14290.IsLaneFifoOrder`,
  `Papers.arxiv_2103_14290.multinomial_le_pow_mul_factorial`,
  `Papers.arxiv_2103_14290.card_laneProfile_eq_multinomial`,
  `Papers.arxiv_2103_14290.card_laneFifoOrder_le`,
  `Papers.arxiv_2103_14290.card_laneFifoOrder_eightyFour_le`

## Source correspondence

Corresponds to `arXiv:2103.14290v3` (`root.tex`):
* Section III.A (``, ``, ``,
  lines 192–236): `exists_spanning_isRootedTree_conflictDigraph`, `treeDepth`, `evacuationDepth`,
  `IsConflictFeasibleTree`.
* Section III.B (``, line 274, Fig. 4c ``):
  `IsConflictFeasibleTree.isCliqueCoverable_evacuationDepth`,
  `IsConflictFeasibleTree.cliqueCoverNumber_le_evacuationDepth`,
  `IsConflictFeasibleTree.toNat_cliqueCoverNumber_le_evacuationDepth`,
  `exists_isConflictFeasibleTree_exampleOneScenario`.
* Section IV.B (``, line 366): `IsLaneFifoOrder`,
  `multinomial_le_pow_mul_factorial`, `card_laneProfile_eq_multinomial`,
  `card_laneFifoOrder_le`, `card_laneFifoOrder_eightyFour_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_14290

open Finset Function

/-! ### 1. Spanning Rooted Arborescence of the Conflict Directed Graph -/

section SpanningArborescence

variable {N : ℕ}

private def defaultParent (S : IntersectionScenario N) (x : Fin (N + 1)) : Fin (N + 1) :=
  Fin.cases 0 (fun j ↦
    if h : (laneDivergingSet S j).Nonempty then ((laneDivergingSet S j).max' h).succ else 0) x

private lemma defaultParent_succ_mem_divergingSet (S : IntersectionScenario N) (j : Fin N) :
    defaultParent S j.succ ∈ divergingSet S j := by
  simp only [defaultParent, Fin.cases_succ]; split_ifs with h
  · exact mem_divergingSet_iff.mpr
      (.inl ⟨_, mem_laneDivergingSet_iff.mp (Finset.max'_mem _ h), rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty, ← isLaneLeader_iff_laneDivergingSet_eq_empty] at h
    exact mem_divergingSet_iff.mpr (.inr ⟨h, rfl⟩)

/-- Every conflict directed graph admits a spanning rooted arborescence with root source `0`
contained in its unidirectional subdigraph `unidirDigraph S`. -/
theorem exists_spanning_isRootedTree_conflictDigraph (S : IntersectionScenario N) :
    ∃ T : Digraph (Fin (N + 1)),
      T ≤ unidirDigraph S ∧ T ≤ conflictDigraph S ∧
        T.IsRootedTree ∧ T.IsSource 0 ∧ T.reverse.IsStrictRootedInTree 0 := by
  let D : Digraph (Fin (N + 1)) := ⟨fun u v ↦ u ≠ 0 ∧ defaultParent S u = v⟩
  have hadj : ∀ u v : Fin (N + 1), D.Adj u v ↔ u ≠ 0 ∧ defaultParent S u = v := fun _ _ ↦ .rfl
  have hrank : ∀ u : Fin (N + 1), u ≠ 0 → (defaultParent S u).val < u.val := fun u hu ↦ by
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hu
    exact lt_succ_of_mem_divergingSet (defaultParent_succ_mem_divergingSet S j)
  have hle : D.reverse ≤ unidirDigraph S := by
    intro v u ⟨hu0, hpar⟩; subst hpar
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hu0
    exact ⟨j, rfl, defaultParent_succ_mem_divergingSet S j⟩
  refine ⟨D.reverse, hle, le_sup_of_le_left hle,
    Digraph.isRootedTree_reverse_of_parentMap D 0 (defaultParent S) Fin.val hadj hrank,
    fun _ hu ↦ hu.1 rfl, ?_⟩
  rw [Digraph.reverse_reverse]
  exact Digraph.isStrictRootedInTree_of_parentMap D 0 (defaultParent S) Fin.val hadj hrank

end SpanningArborescence

/-! ### 2. Spanning-Tree Depth, Evacuation Depth, and Conflict-Feasible Passing Trees -/

section SpanningTrees

variable {N : ℕ}

/-- Depth of vertex `x : Fin (N + 1)` from virtual root `0` in `T`. -/
noncomputable def treeDepth (T : Digraph (Fin (N + 1))) (x : Fin (N + 1)) : ℕ :=
  T.reverse.inTreeDepth 0 x

lemma treeDepth_def (T : Digraph (Fin (N + 1))) (x : Fin (N + 1)) :
    treeDepth T x = T.reverse.inTreeDepth 0 x := rfl

/-- Virtual leading vertex `0` has `treeDepth` equal to `0`. -/
@[simp] theorem treeDepth_zero (T : Digraph (Fin (N + 1))) : treeDepth T 0 = 0 :=
  Digraph.inTreeDepth_root T.reverse 0

/-- Overall evacuation depth `d_all` of a spanning digraph `T` across real vehicles `i.succ`. -/
noncomputable def evacuationDepth (T : Digraph (Fin (N + 1))) : ℕ :=
  Finset.univ.sup (fun i : Fin N ↦ treeDepth T i.succ)

lemma evacuationDepth_def (T : Digraph (Fin (N + 1))) :
    evacuationDepth T = Finset.univ.sup (fun i : Fin N ↦ treeDepth T i.succ) := rfl

/-- The depth of every real vehicle `i.succ` is bounded above by `evacuationDepth T`. -/
theorem treeDepth_succ_le_evacuationDepth (T : Digraph (Fin (N + 1))) (i : Fin N) :
    treeDepth T i.succ ≤ evacuationDepth T :=
  Finset.le_sup (f := fun j : Fin N ↦ treeDepth T j.succ) (Finset.mem_univ i)

/-- Conflict-feasible passing tree `T` for scenario `S`: spanning subdigraph of
`conflictDigraph S` whose reverse is a strict rooted in-tree at `0`, with coexisting equal-depth
vehicles and strictly increasing depths along each lane. -/
def IsConflictFeasibleTree (S : IntersectionScenario N) (T : Digraph (Fin (N + 1))) : Prop :=
  T ≤ conflictDigraph S ∧ T.reverse.IsStrictRootedInTree 0 ∧
    (∀ i j : Fin N, treeDepth T i.succ = treeDepth T j.succ → i ≠ j → (coexistGraph S).Adj i j) ∧
    (∀ i j : Fin N, S.lane i = S.lane j → i < j → treeDepth T i.succ < treeDepth T j.succ)

lemma isConflictFeasibleTree_def (S : IntersectionScenario N) (T : Digraph (Fin (N + 1))) :
    IsConflictFeasibleTree S T =
      (T ≤ conflictDigraph S ∧ T.reverse.IsStrictRootedInTree 0 ∧
        (∀ i j : Fin N,
          treeDepth T i.succ = treeDepth T j.succ → i ≠ j → (coexistGraph S).Adj i j) ∧
        (∀ i j : Fin N, S.lane i = S.lane j → i < j → treeDepth T i.succ < treeDepth T j.succ)) :=
  rfl

@[grind =] theorem isConflictFeasibleTree_iff {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} : IsConflictFeasibleTree S T ↔
      T ≤ conflictDigraph S ∧ T.reverse.IsStrictRootedInTree 0 ∧
        (∀ i j : Fin N,
          treeDepth T i.succ = treeDepth T j.succ → i ≠ j → (coexistGraph S).Adj i j) ∧
        (∀ i j : Fin N, S.lane i = S.lane j → i < j → treeDepth T i.succ < treeDepth T j.succ) :=
  .rfl

/-- Every conflict-feasible passing tree is a rooted arborescence (`Digraph.IsRootedTree`). -/
theorem IsConflictFeasibleTree.isRootedTree {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) : T.IsRootedTree := by
  simpa using h.2.1.isRootedTree_reverse

/-- Virtual vertex `0` is the root source of any conflict-feasible passing tree. -/
theorem IsConflictFeasibleTree.isSource_zero {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) : T.IsSource 0 :=
  fun u hu ↦ h.2.1.isSink u hu

/-- In a conflict-feasible passing tree, `treeDepth T x` equals `T.toSimpleGraphInclusive.dist 0 x`.
-/
theorem IsConflictFeasibleTree.treeDepth_eq_dist {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) (x : Fin (N + 1)) :
    treeDepth T x = T.toSimpleGraphInclusive.dist 0 x := by
  rw [treeDepth_def, h.2.1.inTreeDepth_eq_dist, Digraph.toSimpleGraphInclusive_reverse]

/-- Every real vehicle `i.succ` has positive depth (`1 ≤ treeDepth T i.succ`). -/
theorem IsConflictFeasibleTree.pos_treeDepth_succ {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) (i : Fin N) :
    1 ≤ treeDepth T i.succ := by
  have hne0 : treeDepth T i.succ ≠ 0 := fun h0 ↦ by
    have hmem : i.succ ∈ T.reverse.inTreeLevel 0 0 := h0
    rw [Digraph.inTreeLevel_zero h.2.1.isRootedInTree, Set.mem_singleton_iff] at hmem
    exact Fin.succ_ne_zero i hmem
  omega

/-- Every real vehicle's depth in a conflict-feasible passing tree is at most `evacuationDepth T`.
-/
theorem IsConflictFeasibleTree.treeDepth_succ_le_evacuationDepth {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) (i : Fin N) :
    treeDepth T i.succ ≤ evacuationDepth T := by
  rw [h.treeDepth_eq_dist, evacuationDepth_def]
  exact Finset.le_sup_of_le (Finset.mem_univ i) (h.treeDepth_eq_dist i.succ).ge

/-- Depth layers `1, …, evacuationDepth T` partition `coexistGraph S` into `evacuationDepth T`
cliques. -/
theorem IsConflictFeasibleTree.isCliqueCoverable_evacuationDepth {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) :
    (coexistGraph S).IsCliqueCoverable (evacuationDepth T) := by
  rw [SimpleGraph.isCliqueCoverable_iff]
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin N ↦ ⟨treeDepth T i.succ - 1, by
    have := h.pos_treeDepth_succ i; have := h.treeDepth_succ_le_evacuationDepth i; omega⟩) ?_⟩
  intro i j hij heq; rw [SimpleGraph.compl_adj] at hij
  have hval : treeDepth T i.succ - 1 = treeDepth T j.succ - 1 := congrArg Fin.val heq
  have hi := h.pos_treeDepth_succ i; have hj := h.pos_treeDepth_succ j
  exact hij.2 (h.2.2.1 i j (by omega) hij.1)

/-- The `ℕ∞`-valued clique cover number of `coexistGraph S` is at most `evacuationDepth T`. -/
theorem IsConflictFeasibleTree.cliqueCoverNumber_le_evacuationDepth {S : IntersectionScenario N}
    {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) :
    (coexistGraph S).cliqueCoverNumber ≤ evacuationDepth T :=
  SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mpr h.isCliqueCoverable_evacuationDepth

/-- `(coexistGraph S).cliqueCoverNumber.toNat` is bounded above by `evacuationDepth T`. -/
theorem IsConflictFeasibleTree.toNat_cliqueCoverNumber_le_evacuationDepth
    {S : IntersectionScenario N} {T : Digraph (Fin (N + 1))} (h : IsConflictFeasibleTree S T) :
    (coexistGraph S).cliqueCoverNumber.toNat ≤ evacuationDepth T := by
  have hle := h.cliqueCoverNumber_le_evacuationDepth
  rw [← ENat.natCast_toNat (coexistGraph S).cliqueCoverNumber_ne_top_of_finite] at hle
  exact Nat.cast_le.mp hle

/-- Intended-domain non-vacuity witness: `exampleOneScenario` admits a conflict-feasible passing
tree achieving evacuation depth `3`. -/
theorem exists_isConflictFeasibleTree_exampleOneScenario :
    ∃ T : Digraph (Fin 7),
      IsConflictFeasibleTree exampleOneScenario T ∧ evacuationDepth T = 3 := by
  let par : Fin 7 → Fin 7 := fun u ↦
    match u.val with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 1 | 4 => 0 | 5 => 4 | _ => 5
  let rk : Fin 7 → ℕ := fun u ↦
    match u.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 2 | _ => 3
  let D : Digraph (Fin 7) := ⟨fun u v ↦ u ≠ 0 ∧ par u = v⟩
  have hadj : ∀ u v : Fin 7, D.Adj u v ↔ u ≠ 0 ∧ par u = v := fun _ _ ↦ .rfl
  have hrank : ∀ u : Fin 7, u ≠ 0 → rk (par u) < rk u := by decide
  have hstep := Digraph.inTreeDepth_of_parentMap_ne D 0 par rk hadj hrank
  have h0 : D.inTreeDepth 0 0 = 0 := Digraph.inTreeDepth_root D 0
  have h1 : D.inTreeDepth 0 1 = 1 := (hstep 1 (by decide)).trans (congrArg (· + 1) h0)
  have h4 : D.inTreeDepth 0 4 = 1 := (hstep 4 (by decide)).trans (congrArg (· + 1) h0)
  have h3 : D.inTreeDepth 0 3 = 2 := (hstep 3 (by decide)).trans (congrArg (· + 1) h1)
  have h5 : D.inTreeDepth 0 5 = 2 := (hstep 5 (by decide)).trans (congrArg (· + 1) h4)
  have h2 : D.inTreeDepth 0 2 = 3 := (hstep 2 (by decide)).trans (congrArg (· + 1) h3)
  have h6 : D.inTreeDepth 0 6 = 3 := (hstep 6 (by decide)).trans (congrArg (· + 1) h5)
  have hdepth_eq : ∀ u : Fin 7, D.inTreeDepth 0 u = rk u := fun u ↦ by fin_cases u <;> assumption
  have hdiv := divergingSet_exampleOneScenario
  refine ⟨D.reverse, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v u ⟨hu0, hpar⟩; subst hpar; fin_cases u
    · exact (hu0 rfl).elim
    · exact .inl ⟨(0 : Fin 6), rfl, by rw [hdiv.1]; decide⟩
    · exact .inr ⟨(2 : Fin 6), (1 : Fin 6), rfl, rfl, by decide⟩
    · exact .inr ⟨(0 : Fin 6), (2 : Fin 6), rfl, rfl, by decide⟩
    · exact .inl ⟨(3 : Fin 6), rfl, by rw [hdiv.2.2.2.1]; decide⟩
    · exact .inr ⟨(3 : Fin 6), (4 : Fin 6), rfl, rfl, by decide⟩
    · exact .inl ⟨(5 : Fin 6), rfl, by rw [hdiv.2.2.2.2.2]; decide⟩
  · rw [Digraph.reverse_reverse]
    exact Digraph.isStrictRootedInTree_of_parentMap D 0 par rk hadj hrank
  · have hcoex : ∀ i j : Fin 6, rk i.succ = rk j.succ → i ≠ j →
        (coexistGraph exampleOneScenario).Adj i j := by decide
    exact fun i j hd hne ↦ hcoex i j
      (by simpa [treeDepth_def, Digraph.reverse_reverse, hdepth_eq] using hd) hne
  · have hmono : ∀ i j : Fin 6, exampleOneScenario.lane i = exampleOneScenario.lane j →
        i < j → rk i.succ < rk j.succ := by decide
    intro i j hlane hij; change D.inTreeDepth 0 i.succ < D.inTreeDepth 0 j.succ
    rw [hdepth_eq, hdepth_eq]; exact hmono i j hlane hij
  · rw [evacuationDepth_def]
    have hsup : (Finset.univ.sup fun i : Fin 6 ↦ treeDepth D.reverse i.succ) =
        Finset.univ.sup (fun i : Fin 6 ↦ rk i.succ) :=
      Finset.sup_congr rfl fun i _ ↦ by simp [treeDepth_def, Digraph.reverse_reverse, hdepth_eq]
    rw [hsup]; decide

end SpanningTrees

/-! ### 3. Combinatorial Passing-Order Bound under Same-Lane FIFO Ordering -/

section PassingOrderBound

/-- A total passing-order permutation `σ : Equiv.Perm (Fin N)` respects same-lane FIFO ordering if
`S.lane i = S.lane j → i < j → σ i < σ j`. -/
def IsLaneFifoOrder {N : ℕ} (S : IntersectionScenario N) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j : Fin N, S.lane i = S.lane j → i < j → σ i < σ j

lemma isLaneFifoOrder_def {N : ℕ} (S : IntersectionScenario N) (σ : Equiv.Perm (Fin N)) :
    IsLaneFifoOrder S σ = ∀ i j : Fin N, S.lane i = S.lane j → i < j → σ i < σ j := rfl

@[simp, grind =] theorem isLaneFifoOrder_iff {N : ℕ} {S : IntersectionScenario N}
    {σ : Equiv.Perm (Fin N)} :
    IsLaneFifoOrder S σ ↔ ∀ i j : Fin N, S.lane i = S.lane j → i < j → σ i < σ j := .rfl

/-- Decidability of `IsLaneFifoOrder`. -/
instance instDecidableIsLaneFifoOrder {N : ℕ} (S : IntersectionScenario N)
    (σ : Equiv.Perm (Fin N)) : Decidable (IsLaneFifoOrder S σ) :=
  decidable_of_iff' _ isLaneFifoOrder_iff

/-- Arrival-order FIFO (`Equiv.refl (Fin N)`) satisfies `IsLaneFifoOrder`. -/
theorem isLaneFifoOrder_refl {N : ℕ} (S : IntersectionScenario N) :
    IsLaneFifoOrder S (Equiv.refl (Fin N)) := fun _ _ _ hij ↦ hij

/-- General multinomial upper bound: for `[Fintype L]` with `Fintype.card L ≤ N` and `∑ l, n l = N`,
`Nat.multinomial Finset.univ n ≤ (Fintype.card L) ^ (N - Fintype.card L) * (Fintype.card L)!`. -/
theorem multinomial_le_pow_mul_factorial {L : Type*} [Fintype L] {N : ℕ}
    (hLN : Fintype.card L ≤ N) (n : L → ℕ) (hn : ∑ l : L, n l = N) :
    Nat.multinomial Finset.univ n ≤
      (Fintype.card L) ^ (N - Fintype.card L) * (Fintype.card L).factorial := by
  classical
  induction N, hLN using Nat.le_induction generalizing n with
  | base =>
    rw [Nat.sub_self, pow_zero, one_mul]
    have hspec := Nat.multinomial_spec Finset.univ n; rw [hn] at hspec
    exact (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (n i))).trans_eq
      hspec
  | succ k hk ih =>
    have hterm : ∀ l : L, n l * Nat.multinomial Finset.univ n ≤
        (k + 1) * ((Fintype.card L) ^ (k - Fintype.card L) * (Fintype.card L).factorial) := by
      intro l; rcases Nat.eq_zero_or_pos (n l) with h0 | hpos
      · rw [h0, zero_mul]; exact Nat.zero_le _
      · let n' : L → ℕ := Function.update n l (n l - 1)
        have hn'_sum : ∑ x : L, n' x = k := by
          have hup := Finset.sum_update_of_mem (Finset.mem_univ l) n (n l - 1)
          rw [Finset.sdiff_singleton_eq_erase] at hup
          have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ l)
          dsimp only [n']; omega
        have hn'_prod : n l * (∏ x : L, (n' x).factorial) = ∏ x : L, (n x).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ (n' x).factorial) (Finset.mem_univ l),
            ← Finset.mul_prod_erase Finset.univ (fun x ↦ (n x).factorial) (Finset.mem_univ l)]
          have herase : ∏ x ∈ Finset.univ.erase l, (n' x).factorial =
              ∏ x ∈ Finset.univ.erase l, (n x).factorial :=
            Finset.prod_congr rfl fun x hx ↦ by
              simp [n', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [herase, ← mul_assoc]
          simp only [n', Function.update_self, Nat.mul_factorial_pred hpos.ne']
        have hrec : n l * Nat.multinomial Finset.univ n =
            (k + 1) * Nat.multinomial Finset.univ n' := by
          have hprod_pos : 0 < ∏ x : L, (n x).factorial :=
            Finset.prod_pos fun x _ ↦ Nat.factorial_pos (n x)
          refine Nat.mul_left_cancel hprod_pos ?_
          have hspec := Nat.multinomial_spec Finset.univ n
          have hspec' := Nat.multinomial_spec Finset.univ n'
          rw [hn, Nat.factorial_succ] at hspec; rw [hn'_sum] at hspec'
          calc (∏ x : L, (n x).factorial) * (n l * Nat.multinomial Finset.univ n)
              = n l * ((k + 1) * k.factorial) := by rw [← hspec]; ring
            _ = (k + 1) * (n l * ((∏ x : L, (n' x).factorial) * Nat.multinomial Finset.univ n')) :=
                by rw [← hspec']; ring
            _ = (∏ x : L, (n x).factorial) * ((k + 1) * Nat.multinomial Finset.univ n') := by
                rw [← mul_assoc (n l), hn'_prod]; ring
        rw [hrec]; exact Nat.mul_le_mul_left (k + 1) (ih n' hn'_sum)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    calc (k + 1) * Nat.multinomial Finset.univ n
        = ∑ l : L, n l * Nat.multinomial Finset.univ n := by rw [← hn, Finset.sum_mul]
      _ ≤ ∑ _l : L,
            (k + 1) * ((Fintype.card L) ^ (k - Fintype.card L) * (Fintype.card L).factorial) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (k + 1) *
            ((Fintype.card L) ^ (k + 1 - Fintype.card L) * (Fintype.card L).factorial) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.succ_sub hk, pow_succ']
          ring

/-- Injectivity of the lane-rank profile map `σ ↦ fun r ↦ S.lane (σ.symm r)` on same-lane FIFO
passing-order permutations. -/
theorem injOn_laneProfile_of_isLaneFifoOrder {N : ℕ} (S : IntersectionScenario N) :
    Set.InjOn (fun σ : Equiv.Perm (Fin N) ↦ fun r ↦ S.lane (σ.symm r))
      {σ | IsLaneFifoOrder S σ} := by
  intro σ₁ hσ₁ σ₂ hσ₂ hprof
  have hlane : ∀ r : Fin N, S.lane (σ₁.symm r) = S.lane (σ₂.symm r) := congrFun hprof
  have hlt : ∀ {a b : Equiv.Perm (Fin N)}, IsLaneFifoOrder S a → IsLaneFifoOrder S b →
      (∀ r : Fin N, S.lane (a.symm r) = S.lane (b.symm r)) → ∀ i : Fin N, ¬ a i < b i := by
    intro a b ha hb hab i hlt_i
    let S' := Finset.univ.filter (fun r : Fin N ↦ a (b.symm r) < r ∧ S.lane (b.symm r) = S.lane i)
    have hne : S'.Nonempty := ⟨b i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [b.symm_apply_apply], by simp⟩⟩
    let r₀ := S'.min' hne
    obtain ⟨hr₀_lt, hr₀_lane⟩ := (Finset.mem_filter.mp (Finset.min'_mem S' hne)).2
    let r₁ := a (b.symm r₀)
    have hkey : S.lane (b.symm r₁) = S.lane (b.symm r₀) := by
      have h := hab r₁; rw [Equiv.symm_apply_apply] at h; exact h.symm
    have h_not_lt : ¬ b.symm r₁ < b.symm r₀ := fun hij ↦
      not_le_of_gt hr₀_lt (Finset.min'_le S' r₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha _ _ hkey hij, hkey.trans hr₀_lane⟩))
    rcases eq_or_lt_of_le (not_lt.mp h_not_lt) with heq | hgt
    · exact (ne_of_lt hr₀_lt) (b.symm.injective heq.symm)
    · have hb_ord := hb _ _ hkey.symm hgt
      rw [b.apply_symm_apply, b.apply_symm_apply] at hb_ord
      exact not_lt_of_gt hr₀_lt hb_ord
  exact Equiv.ext fun i ↦ le_antisymm
    (not_lt.mp (hlt hσ₂ hσ₁ (fun r ↦ (hlane r).symm) i)) (not_lt.mp (hlt hσ₁ hσ₂ hlane i))

private lemma card_supported_profiles_eq_multinomial {L : Type*} [Fintype L] [DecidableEq L]
    (s : Finset L) (n : L → ℕ) :
    ∀ {U : Type*} [Fintype U] [DecidableEq U], ∑ l ∈ s, n l = Fintype.card U →
      (Finset.univ.filter (fun f : U → L ↦
        (∀ u, f u ∈ s) ∧ ∀ l ∈ s, (Finset.univ.filter (fun u ↦ f u = l)).card = n l)).card =
        Nat.multinomial s n := by
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _ hn; have : IsEmpty U := Fintype.card_eq_zero_iff.mp hn.symm
    rw [Finset.filter_true_of_mem fun _ _ ↦ ⟨fun u ↦ isEmptyElim u,
          fun _ hl ↦ (Finset.notMem_empty _ hl).elim⟩,
      Finset.card_univ, Fintype.card_fun, Fintype.card_eq_zero (α := U), pow_zero,
      Nat.multinomial_empty]
  | @insert a s ha ih =>
    intro U _ _ hn; rw [Finset.sum_insert ha] at hn
    let P := Finset.univ.filter (fun f : U → L ↦
      (∀ u, f u ∈ insert a s) ∧ ∀ l ∈ insert a s, (Finset.univ.filter (fun u ↦ f u = l)).card = n l)
    let fib : (U → L) → Finset U := fun f ↦ Finset.univ.filter (fun u ↦ f u = a)
    have hmaps : ∀ f ∈ P, fib f ∈ (Finset.univ : Finset U).powersetCard (n a) := fun f hf ↦
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2.2 a (Finset.mem_insert_self a s)⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib_card : ∀ T ∈ (Finset.univ : Finset U).powersetCard (n a),
        (P.filter (fun f ↦ fib f = T)).card = Nat.multinomial s n := by
      intro T hT; have hTcard : T.card = n a := (Finset.mem_powersetCard.mp hT).2
      let U' := {u : U // u ∉ T}
      have hU'card : ∑ l ∈ s, n l = Fintype.card U' := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
      refine (Finset.card_bij (fun f _ (x : U') ↦ f x.1) ?_ ?_ ?_).trans (ih hU'card)
      · intro f hf
        obtain ⟨hfP, hfT⟩ := Finset.mem_filter.mp hf
        obtain ⟨hmem, hcnt⟩ := (Finset.mem_filter.mp hfP).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun x ↦ ?_, fun l hl ↦ ?_⟩⟩
        · exact (Finset.mem_insert.mp (hmem x.1)).resolve_left fun hfa ↦
            x.2 ((Finset.ext_iff.mp hfT x.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩))
        · have hla : l ≠ a := fun heq ↦ ha (heq ▸ hl)
          rw [← hcnt l (Finset.mem_insert_of_mem hl)]
          refine Finset.card_bij (fun (x : U') _ ↦ x.1)
            (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
          have hfu : f u = l := (Finset.mem_filter.mp hu).2
          exact ⟨⟨u, fun huT ↦ hla (hfu.symm.trans
            (Finset.mem_filter.mp ((Finset.ext_iff.mp hfT u).mpr huT)).2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩, rfl⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have hf₁T := (Finset.mem_filter.mp hf₁).2; have hf₂T := (Finset.mem_filter.mp hf₂).2
        funext u; by_cases hu : u ∈ T
        · exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hf₁T u).mpr hu)).2.trans
            (Finset.mem_filter.mp ((Finset.ext_iff.mp hf₂T u).mpr hu)).2.symm
        · exact congrFun heq ⟨u, hu⟩
      · intro g hg
        obtain ⟨hg_mem, hg_cnt⟩ := (Finset.mem_filter.mp hg).2
        let f : U → L := fun u ↦ if hu : u ∈ T then a else g ⟨u, hu⟩
        have hfib_f : fib f = T := by
          ext u; simp only [fib, f, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hu
          · simp [hu]
          · exact ⟨fun hga ↦ (ha (hga ▸ hg_mem ⟨u, hu⟩)).elim, fun h ↦ (hu h).elim⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun u ↦ ?_, fun l hl ↦ ?_⟩⟩, hfib_f⟩, funext fun x ↦ by simp [f, x.2]⟩
        · dsimp only [f]; split_ifs with hu
          · exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (hg_mem ⟨u, hu⟩)
        · rcases Finset.mem_insert.mp hl with rfl | hls
          · exact (congrArg Finset.card hfib_f).trans hTcard
          · have hla : l ≠ a := fun heq ↦ ha (heq ▸ hls)
            rw [← hg_cnt l hls]
            have hu_notT : ∀ u ∈ Finset.univ.filter (fun u ↦ f u = l), u ∉ T := by
              intro u hu huT; have hfl : f u = l := (Finset.mem_filter.mp hu).2
              simp only [f, huT, ↓reduceDIte] at hfl; exact hla hfl.symm
            refine Finset.card_bij (fun u hu ↦ ⟨u, hu_notT u hu⟩)
              (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [f, hu_notT u hu] using (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa [f, x.2] using (Finset.mem_filter.mp hx).2⟩,
                Subtype.eta x _⟩)
    rw [hpart, Finset.sum_congr rfl hfib_card, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, Nat.multinomial_insert ha n, hn]

/-- The number of lane-rank profiles `f : Fin N → IntersectionLane` having the same per-lane
vehicle counts as `S` equals `Nat.multinomial`. -/
theorem card_laneProfile_eq_multinomial {N : ℕ} (S : IntersectionScenario N) :
    (Finset.univ.filter (fun f : Fin N → IntersectionLane ↦
      ∀ l, (Finset.univ.filter (fun r ↦ f r = l)).card =
        (Finset.univ.filter (fun i ↦ S.lane i = l)).card)).card =
      Nat.multinomial Finset.univ (fun l ↦ (Finset.univ.filter (fun i ↦ S.lane i = l)).card) := by
  have hsum : ∑ l ∈ (Finset.univ : Finset IntersectionLane),
      (Finset.univ.filter (fun i ↦ S.lane i = l)).card = Fintype.card (Fin N) := by
    simpa using
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ S.lane).trans (by simp)
  simpa using card_supported_profiles_eq_multinomial Finset.univ
    (fun l ↦ (Finset.univ.filter (fun i ↦ S.lane i = l)).card) hsum

/-- For `N ≥ 12` vehicles across `12` lanes, at most `12 ^ (N - 12) * 12!` same-lane FIFO passing
orders exist. -/
theorem card_laneFifoOrder_le {N : ℕ} (S : IntersectionScenario N) (hN : 12 ≤ N) :
    (Finset.univ.filter (IsLaneFifoOrder S)).card ≤ 12 ^ (N - 12) * Nat.factorial 12 := by
  have hinj : (Finset.univ.filter (IsLaneFifoOrder S)).card ≤
      (Finset.univ.filter (fun f : Fin N → IntersectionLane ↦
        ∀ l, (Finset.univ.filter (fun r ↦ f r = l)).card =
          (Finset.univ.filter (fun i ↦ S.lane i = l)).card)).card := by
    refine Finset.card_le_card_of_injOn (fun σ r ↦ S.lane (σ.symm r)) (fun σ _ ↦ ?_)
      (fun _ h₁ _ h₂ hp ↦ injOn_laneProfile_of_isLaneFifoOrder S
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ ?_⟩
    have hmap : Finset.univ.filter (fun r ↦ S.lane (σ.symm r) = l) =
        (Finset.univ.filter (fun i ↦ S.lane i = l)).map σ.toEmbedding := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun h ↦ ⟨σ.symm r, h, σ.apply_symm_apply r⟩,
        fun ⟨i, hi, hir⟩ ↦ hir ▸ (σ.symm_apply_apply i).symm ▸ hi⟩
    rw [hmap, Finset.card_map]
  have hsum : ∑ l : IntersectionLane, (Finset.univ.filter (fun i ↦ S.lane i = l)).card = N := by
    simpa using
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ S.lane).trans (by simp)
  have hbound := multinomial_le_pow_mul_factorial
    (L := IntersectionLane) (by simpa using hN)
    (fun l ↦ (Finset.univ.filter (fun i ↦ S.lane i = l)).card) hsum
  rw [card_laneProfile_eq_multinomial] at hinj
  exact hinj.trans (by simpa [card_intersectionLane] using hbound)

/-- Specialization to `N = 84` vehicles across `12` lanes: at most `12 ^ 72 * 12!` same-lane FIFO
passing-order solutions exist. -/
theorem card_laneFifoOrder_eightyFour_le (S : IntersectionScenario 84) :
    (Finset.univ.filter (IsLaneFifoOrder S)).card ≤ 12 ^ 72 * Nat.factorial 12 :=
  card_laneFifoOrder_le S (by omega)

end PassingOrderBound

end Papers.arxiv_2103_14290
