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

public import PaperLib.Combinatorics.SimpleGraph.MaxMatching
public import Papers.arxiv_2103_14290.Scenario

/-!
# Maximum-Matching Passing-Order Method, Exchange Feasibility, and Global Evacuation Optimality

This module formalizes the coexisting-graph matching analysis, two-pair lane-order exchange theory,
Grundy-monotone spanning-tree realization, global evacuation-depth optimality, and quartic
step-count asymptotics for the maximum-matching passing-order method in Chaoyi Chen et al.,
*"A Graph-based Conflict-free Cooperation Method for Intelligent Electric Vehicles at Unsignalized
Intersections"* (`arXiv:2103.14290v3`, Section III.B).

## Main declarations

* `Papers.arxiv_2103_14290.exampleOneMatchingTwo`,
  `Papers.arxiv_2103_14290.exampleOneMaxMatchingOne`,
  `Papers.arxiv_2103_14290.exampleOneMaxMatchingTwo`,
  `Papers.arxiv_2103_14290.maximal_isMatching_exampleOneMaxMatchingOne`,
  `Papers.arxiv_2103_14290.matchingNumber_coexistGraph_exampleOneScenario`,
  `Papers.arxiv_2103_14290.isMaxMatching_exampleOneMaxMatchingOne`,
  `Papers.arxiv_2103_14290.isMaxMatching_exampleOneMaxMatchingTwo`,
  `Papers.arxiv_2103_14290.exampleOneMaxMatchingOne_ne_exampleOneMaxMatchingTwo`,
  `Papers.arxiv_2103_14290.not_exists_strict_gt_matching_exampleOneScenario`
* `Papers.arxiv_2103_14290.IsFeasibleOrderedPairSeq`,
  `Papers.arxiv_2103_14290.not_isFeasibleOrderedPairSeq_exampleOneScenario`,
  `Papers.arxiv_2103_14290.isFeasibleOrderedPairSeq_exampleOneScenario_swap`,
  `Papers.arxiv_2103_14290.twoLaneInversionScenario`,
  `Papers.arxiv_2103_14290.twoLaneInversionMaxMatching`,
  `Papers.arxiv_2103_14290.theorem_one_simultaneous_lane_counterexample`,
  `Papers.arxiv_2103_14290.isFeasibleOrderedPairSeq_swap_of_not_same_lane_ahead`,
  `Papers.arxiv_2103_14290.exists_feasibleOrderedPairSeq_of_disjoint_adj`
* `Papers.arxiv_2103_14290.isFalseTwinPartition_lane`,
  `Papers.arxiv_2103_14290.exists_isConflictFeasibleTree_of_isCliqueCoverable`,
  `Papers.arxiv_2103_14290.exists_isConflictFeasibleTree_card_sub_of_isMatching`,
  `Papers.arxiv_2103_14290.exists_isConflictFeasibleTree_card_sub_matchingNumber`,
  `Papers.arxiv_2103_14290.mmSpanningTree`,
  `Papers.arxiv_2103_14290.isConflictFeasibleTree_mmSpanningTree`,
  `Papers.arxiv_2103_14290.mm_no_conflict_of_treeDepth_eq`,
  `Papers.arxiv_2103_14290.evacuationDepth_mmSpanningTree`,
  `Papers.arxiv_2103_14290.evacuationDepth_mmSpanningTree_le`,
  `Papers.arxiv_2103_14290.evacuationDepth_mmSpanningTree_of_no_rightTurn`,
  `Papers.arxiv_2103_14290.card_sub_matchingNumber_le_evacuationDepth_of_no_rightTurn`,
  `Papers.arxiv_2103_14290.card_sub_matchingNumber_le_evacuationDepth_of_layer_card_le_two`,
  `Papers.arxiv_2103_14290.evacuationDepth_mmSpanningTree_exampleOneScenario`
* `Papers.arxiv_2103_14290.rightTurnTriangleScenario`,
  `Papers.arxiv_2103_14290.min_evacuationDepth_lt_sub_matchingNumber_rightTurn`,
  `Papers.arxiv_2103_14290.mmStepBound`, `Papers.arxiv_2103_14290.mmStepBound_le`,
  `Papers.arxiv_2103_14290.mmMaxStepBound_isBigO_pow_four`

## Source correspondence

Corresponds to `arXiv:2103.14290v3` (`root.tex`):
* Section III.B (``, Definition 3, Definition 4 ``, Example
  ``, lines 278–293): `SimpleGraph.Subgraph.IsMatching`,
  `SimpleGraph.MaxMatching.IsMaxMatching`, `SimpleGraph.MaxMatching.matchingNumber` on
  `coexistGraph S`; `exampleOneMatchingTwo`, `not_maximal_isMatching_exampleOneMatchingTwo`,
  `exampleOneMaxMatchingOne`, `maximal_isMatching_exampleOneMaxMatchingOne`,
  `exampleOneMaxMatchingTwo`, `matchingNumber_coexistGraph_exampleOneScenario`,
  `not_exists_strict_gt_matching_exampleOneScenario`.
* Section III.B (``, lines 293–304): `IsFeasibleOrderedPairSeq`,
  `not_isFeasibleOrderedPairSeq_exampleOneScenario`,
  `isFeasibleOrderedPairSeq_exampleOneScenario_swap`, `twoLaneInversionScenario`,
  `theorem_one_simultaneous_lane_counterexample`,
  `isFeasibleOrderedPairSeq_swap_of_not_same_lane_ahead`,
  `exists_feasibleOrderedPairSeq_of_disjoint_adj`.
* Section III.B (``, Remark 2, lines 266, 274, 293, 307–321):
  `exists_isConflictFeasibleTree_of_isCliqueCoverable`,
  `exists_isConflictFeasibleTree_card_sub_of_isMatching`, `mmSpanningTree`,
  `isConflictFeasibleTree_mmSpanningTree`, `mm_no_conflict_of_treeDepth_eq`,
  `evacuationDepth_mmSpanningTree`, `evacuationDepth_mmSpanningTree_le`,
  `evacuationDepth_mmSpanningTree_of_no_rightTurn`,
  `card_sub_matchingNumber_le_evacuationDepth_of_no_rightTurn`,
  `card_sub_matchingNumber_le_evacuationDepth_of_layer_card_le_two`,
  `evacuationDepth_mmSpanningTree_exampleOneScenario`, `rightTurnTriangleScenario`,
  `min_evacuationDepth_lt_sub_matchingNumber_rightTurn`, `mmStepBound`, `mmStepBound_le`,
  `mmMaxStepBound_isBigO_pow_four`.

## Formalization Notes

Three statement discrepancies in Section III.B are documented with counterexamples and sharp
formalized formulations:
1. **Strict versus weak inequality in Definition 4 (``, line 288)**: requiring strict
   inequality `|M| > |M'|` against every other matching `M' ≠ M` admits no solution whenever two
   distinct matchings achieve the maximum cardinality, as already occurs in Example 1
   (`exampleOneMaxMatchingOne ≠ exampleOneMaxMatchingTwo`,
   `not_exists_strict_gt_matching_exampleOneScenario`). `SimpleGraph.MaxMatching.IsMaxMatching`
   uses weak inequality `|M'| ≤ |M|`.
2. **Simultaneous two-lane order inversion in Theorem 1 (``, lines 295–302)**: if a
   maximum matching contains `{(i, j), (n, m)}` with `m < j` on one lane and simultaneously `n < i`
   on another lane, swapping `j` and `m` yields `{(i, m), (j, n)}`, which remains unfeasible in
   both orderings `(i, m) → (j, n)` and `(j, n) → (i, m)` (`twoLaneInversionScenario`,
   `theorem_one_simultaneous_lane_counterexample`). The single-pair swap `(i, m) → (j, n)` is
   feasible whenever `¬ (S.lane n = S.lane i ∧ n < i)`
   (`isFeasibleOrderedPairSeq_swap_of_not_same_lane_ahead`), and unconditionally at least one of
   the six ordered coexisting-pair rearrangements is feasible
   (`exists_feasibleOrderedPairSeq_of_disjoint_adj`), since simultaneous inversion on both lanes
   makes the reversed sequence `(n, m) → (i, j)` directly feasible.
3. **Right-turn triangles and clique-cover versus matching optimality (Section III.B, lines 266,
   274, 308)**: when right-turn vehicles are absent, `coexistGraph S` is triangle-free, so the
   minimum evacuation depth equals `N - matchingNumber (coexistGraph S)`
   (`evacuationDepth_mmSpanningTree_of_no_rightTurn`). With right-turn vehicles present, three
   vehicles can pairwise coexist (`K₃`), allowing minimum evacuation depth
   `(coexistGraph S).cliqueCoverNumber.toNat` strictly smaller than
   `N - matchingNumber (coexistGraph S)` (`rightTurnTriangleScenario`,
   `min_evacuationDepth_lt_sub_matchingNumber_rightTurn`). `mmSpanningTree` achieves the exact
   global minimum `(coexistGraph S).cliqueCoverNumber.toNat` on all scenarios.
-/

@[expose] public section

namespace Papers.arxiv_2103_14290

open Asymptotics Finset SimpleGraph SimpleGraph.MaxMatching

/-! ### 1. Coexisting-Graph Matchings on Benchmark Scenario and Strict-Inequality Counterexample -/

section ExampleOneMatchings

/-- Non-maximal size-`2` matching `{(1, 5), (2, 4)}` (`{(2, 6), (3, 5)}` in `1`-based indexing) on
`coexistGraph exampleOneScenario`. -/
def exampleOneMatchingTwo : (coexistGraph exampleOneScenario).Subgraph :=
  (coexistGraph exampleOneScenario).subgraphOfAdj
      (by decide : (coexistGraph exampleOneScenario).Adj 1 5) ⊔
    (coexistGraph exampleOneScenario).subgraphOfAdj
      (by decide : (coexistGraph exampleOneScenario).Adj 2 4)

lemma exampleOneMatchingTwo_def : exampleOneMatchingTwo =
    ((coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 1 5) ⊔
      (coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 2 4)) := rfl

/-- First size-`3` maximum matching `{(0, 3), (1, 5), (2, 4)}` (`{(1, 4), (2, 6), (3, 5)}` in
`1`-based indexing) on `coexistGraph exampleOneScenario`. -/
def exampleOneMaxMatchingOne : (coexistGraph exampleOneScenario).Subgraph :=
  (coexistGraph exampleOneScenario).subgraphOfAdj
      (by decide : (coexistGraph exampleOneScenario).Adj 0 3) ⊔
    exampleOneMatchingTwo

lemma exampleOneMaxMatchingOne_def : exampleOneMaxMatchingOne =
    ((coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 0 3) ⊔
      exampleOneMatchingTwo) := rfl

/-- Second size-`3` maximum matching `{(0, 3), (2, 5), (1, 4)}` (`{(1, 4), (3, 6), (2, 5)}` in
`1`-based indexing) on `coexistGraph exampleOneScenario`. -/
def exampleOneMaxMatchingTwo : (coexistGraph exampleOneScenario).Subgraph :=
  (coexistGraph exampleOneScenario).subgraphOfAdj
      (by decide : (coexistGraph exampleOneScenario).Adj 0 3) ⊔
    ((coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 2 5) ⊔
      (coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 1 4))

lemma exampleOneMaxMatchingTwo_def : exampleOneMaxMatchingTwo =
    ((coexistGraph exampleOneScenario).subgraphOfAdj
        (by decide : (coexistGraph exampleOneScenario).Adj 0 3) ⊔
      ((coexistGraph exampleOneScenario).subgraphOfAdj
          (by decide : (coexistGraph exampleOneScenario).Adj 2 5) ⊔
        (coexistGraph exampleOneScenario).subgraphOfAdj
          (by decide : (coexistGraph exampleOneScenario).Adj 1 4))) := rfl

/-- `exampleOneMatchingTwo` is a valid matching in `coexistGraph exampleOneScenario`. -/
theorem isMatching_exampleOneMatchingTwo : exampleOneMatchingTwo.IsMatching := by
  rw [exampleOneMatchingTwo_def]
  refine (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _) ?_
  rw [SimpleGraph.support_subgraphOfAdj, SimpleGraph.support_subgraphOfAdj]
  refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> exact absurd h (by decide)

/-- Edge set `{s(1, 5), s(2, 4)}` of `exampleOneMatchingTwo`. -/
theorem edgeSet_exampleOneMatchingTwo :
    exampleOneMatchingTwo.edgeSet = {s(1, 5), s(2, 4)} := by
  rw [exampleOneMatchingTwo_def, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
    edgeSet_subgraphOfAdj, Set.singleton_union]

/-- Edge set `{s(0, 3), s(1, 5), s(2, 4)}` of `exampleOneMaxMatchingOne`. -/
theorem edgeSet_exampleOneMaxMatchingOne :
    exampleOneMaxMatchingOne.edgeSet = {s(0, 3), s(1, 5), s(2, 4)} := by
  rw [exampleOneMaxMatchingOne_def, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
    edgeSet_exampleOneMatchingTwo, Set.singleton_union]

/-- Edge set `{s(0, 3), s(2, 5), s(1, 4)}` of `exampleOneMaxMatchingTwo`. -/
theorem edgeSet_exampleOneMaxMatchingTwo :
    exampleOneMaxMatchingTwo.edgeSet = {s(0, 3), s(2, 5), s(1, 4)} := by
  rw [exampleOneMaxMatchingTwo_def, Subgraph.edgeSet_sup, Subgraph.edgeSet_sup,
    edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj,
    Set.singleton_union, Set.singleton_union]

/-- `exampleOneMatchingTwo` contains exactly `2` edges. -/
theorem ncard_edgeSet_exampleOneMatchingTwo : exampleOneMatchingTwo.edgeSet.ncard = 2 := by
  have h2 := two_mul_ncard_edgeSet_eq_ncard_verts isMatching_exampleOneMatchingTwo
  have hverts : exampleOneMatchingTwo.verts = ({1, 5, 2, 4} : Finset (Fin 6)) := by
    ext v; fin_cases v <;> simp [exampleOneMatchingTwo]
  rw [hverts, Set.ncard_coe_finset] at h2
  have hcard : ({1, 5, 2, 4} : Finset (Fin 6)).card = 4 := by decide
  omega

/-- `exampleOneMatchingTwo` is strictly contained in `exampleOneMaxMatchingOne`, witnessing that
`{(1, 5), (2, 4)}` is not maximal because edge `(0, 3)` can be adjoined. -/
theorem exampleOneMatchingTwo_lt_exampleOneMaxMatchingOne :
    exampleOneMatchingTwo < exampleOneMaxMatchingOne := by
  refine lt_of_le_of_ne (by rw [exampleOneMaxMatchingOne_def]; exact le_sup_right) fun heq ↦ ?_
  have hmem : (0 : Fin 6) ∈ exampleOneMaxMatchingOne.verts := by simp [exampleOneMaxMatchingOne]
  rw [← heq] at hmem
  simp [exampleOneMatchingTwo] at hmem

/-- `exampleOneMaxMatchingOne` is a perfect matching of `coexistGraph exampleOneScenario`. -/
theorem isPerfectMatching_exampleOneMaxMatchingOne :
    exampleOneMaxMatchingOne.IsPerfectMatching := by
  have hM : exampleOneMaxMatchingOne.IsMatching := by
    rw [exampleOneMaxMatchingOne_def]
    refine (Subgraph.IsMatching.subgraphOfAdj _).sup isMatching_exampleOneMatchingTwo ?_
    rw [SimpleGraph.support_subgraphOfAdj, isMatching_exampleOneMatchingTwo.support_eq_verts]
    refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases hv1 with rfl | rfl <;> simp [exampleOneMatchingTwo] at hv2
  refine ⟨hM, fun v ↦ ?_⟩
  fin_cases v <;> simp [exampleOneMaxMatchingOne, exampleOneMatchingTwo]

/-- `exampleOneMaxMatchingTwo` is a perfect matching of `coexistGraph exampleOneScenario`. -/
theorem isPerfectMatching_exampleOneMaxMatchingTwo :
    exampleOneMaxMatchingTwo.IsPerfectMatching := by
  have hadj25 : (coexistGraph exampleOneScenario).Adj 2 5 := by decide
  have hadj14 : (coexistGraph exampleOneScenario).Adj 1 4 := by decide
  have h25_14 : ((coexistGraph exampleOneScenario).subgraphOfAdj hadj25 ⊔
      (coexistGraph exampleOneScenario).subgraphOfAdj hadj14).IsMatching := by
    refine (Subgraph.IsMatching.subgraphOfAdj hadj25).sup
      (Subgraph.IsMatching.subgraphOfAdj hadj14) ?_
    rw [SimpleGraph.support_subgraphOfAdj, SimpleGraph.support_subgraphOfAdj]
    refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> exact absurd h (by decide)
  have hM : exampleOneMaxMatchingTwo.IsMatching := by
    rw [exampleOneMaxMatchingTwo_def]
    refine (Subgraph.IsMatching.subgraphOfAdj _).sup h25_14 ?_
    rw [SimpleGraph.support_subgraphOfAdj, h25_14.support_eq_verts]
    refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases hv1 with rfl | rfl <;> simp at hv2
  refine ⟨hM, fun v ↦ ?_⟩
  fin_cases v <;> simp [exampleOneMaxMatchingTwo]

/-- The matching number of `coexistGraph exampleOneScenario` equals `3`. -/
theorem matchingNumber_coexistGraph_exampleOneScenario :
    matchingNumber (coexistGraph exampleOneScenario) = 3 := by
  have h2 := two_mul_matchingNumber_eq_card_of_isPerfectMatching
    isPerfectMatching_exampleOneMaxMatchingOne
  rw [Fintype.card_fin] at h2
  omega

/-- `exampleOneMaxMatchingOne` is a maximum matching of `coexistGraph exampleOneScenario`. -/
theorem isMaxMatching_exampleOneMaxMatchingOne : IsMaxMatching exampleOneMaxMatchingOne :=
  isMaxMatching_of_isPerfectMatching isPerfectMatching_exampleOneMaxMatchingOne

/-- `exampleOneMaxMatchingTwo` is a maximum matching of `coexistGraph exampleOneScenario`. -/
theorem isMaxMatching_exampleOneMaxMatchingTwo : IsMaxMatching exampleOneMaxMatchingTwo :=
  isMaxMatching_of_isPerfectMatching isPerfectMatching_exampleOneMaxMatchingTwo

/-- `exampleOneMatchingTwo` is not an inclusion-maximal matching of
`coexistGraph exampleOneScenario`. -/
theorem not_maximal_isMatching_exampleOneMatchingTwo :
    ¬ Maximal (fun M : (coexistGraph exampleOneScenario).Subgraph ↦ M.IsMatching)
        exampleOneMatchingTwo := by
  intro hmax
  exact exampleOneMatchingTwo_lt_exampleOneMaxMatchingOne.not_ge
    (hmax.2 isMaxMatching_exampleOneMaxMatchingOne.isMatching
      exampleOneMatchingTwo_lt_exampleOneMaxMatchingOne.le)

/-- `exampleOneMaxMatchingOne` is an inclusion-maximal matching of
`coexistGraph exampleOneScenario`. -/
theorem maximal_isMatching_exampleOneMaxMatchingOne :
    Maximal (fun M : (coexistGraph exampleOneScenario).Subgraph ↦ M.IsMatching)
      exampleOneMaxMatchingOne := by
  refine ⟨isMaxMatching_exampleOneMaxMatchingOne.isMatching, fun M hM hle ↦ ⟨fun v _ ↦ ?_, ?_⟩⟩
  · exact isPerfectMatching_exampleOneMaxMatchingOne.2 v
  · intro u v huv
    obtain ⟨w, huw, -⟩ :=
      isPerfectMatching_exampleOneMaxMatchingOne.1 (isPerfectMatching_exampleOneMaxMatchingOne.2 u)
    obtain ⟨w', -, huniq⟩ := hM (hle.1 (isPerfectMatching_exampleOneMaxMatchingOne.2 u))
    have hvw : v = w := (huniq v huv).trans (huniq w (hle.2 huw)).symm
    exact hvw ▸ huw

/-- `exampleOneMaxMatchingOne` has `3` edges. -/
theorem ncard_edgeSet_exampleOneMaxMatchingOne : exampleOneMaxMatchingOne.edgeSet.ncard = 3 :=
  isMaxMatching_exampleOneMaxMatchingOne.ncard_edgeSet_eq_matchingNumber.trans
    matchingNumber_coexistGraph_exampleOneScenario

/-- `exampleOneMaxMatchingTwo` has `3` edges. -/
theorem ncard_edgeSet_exampleOneMaxMatchingTwo : exampleOneMaxMatchingTwo.edgeSet.ncard = 3 :=
  isMaxMatching_exampleOneMaxMatchingTwo.ncard_edgeSet_eq_matchingNumber.trans
    matchingNumber_coexistGraph_exampleOneScenario

/-- The two size-`3` maximum matchings `exampleOneMaxMatchingOne` and `exampleOneMaxMatchingTwo`
are distinct subgraphs. -/
theorem exampleOneMaxMatchingOne_ne_exampleOneMaxMatchingTwo :
    exampleOneMaxMatchingOne ≠ exampleOneMaxMatchingTwo := by
  intro heq
  have hadj : exampleOneMaxMatchingOne.Adj 1 5 := by
    simp [exampleOneMaxMatchingOne, exampleOneMatchingTwo]
  rw [heq] at hadj
  simp [exampleOneMaxMatchingTwo] at hadj

/-- No matching `M` on `coexistGraph exampleOneScenario` has strictly more edges than every other
matching `M' ≠ M`, because two distinct matchings both achieve the maximum edge count `3`. -/
theorem not_exists_strict_gt_matching_exampleOneScenario :
    ¬ ∃ M : (coexistGraph exampleOneScenario).Subgraph,
      M.IsMatching ∧
        ∀ M' : (coexistGraph exampleOneScenario).Subgraph,
          M'.IsMatching → M' ≠ M → M'.edgeSet.ncard < M.edgeSet.ncard := by
  rintro ⟨M, hM, hstrict⟩
  have hle : M.edgeSet.ncard ≤ 3 :=
    (ncard_edgeSet_le_matchingNumber hM).trans_eq matchingNumber_coexistGraph_exampleOneScenario
  by_cases h1 : exampleOneMaxMatchingOne = M
  · have hne : exampleOneMaxMatchingTwo ≠ M :=
      h1 ▸ exampleOneMaxMatchingOne_ne_exampleOneMaxMatchingTwo.symm
    have hlt := hstrict exampleOneMaxMatchingTwo isMaxMatching_exampleOneMaxMatchingTwo.isMatching
      hne
    rw [ncard_edgeSet_exampleOneMaxMatchingTwo] at hlt
    omega
  · have hlt := hstrict exampleOneMaxMatchingOne isMaxMatching_exampleOneMaxMatchingOne.isMatching
      h1
    rw [ncard_edgeSet_exampleOneMaxMatchingOne] at hlt
    omega

end ExampleOneMatchings

/-! ### 2. Ordered Two-Pair Feasibility, Two-Lane Counterexample, and Repaired Exchange Theorems -/

section PairExchange

variable {N : ℕ}

/-- An ordered sequence of two vertex-disjoint vehicle pairs `(i, j) → (n, m)` is conflict-feasible
in scenario `S` if `i` coexists with `j`, `n` coexists with `m`, `{i, j}` is disjoint from
`{n, m}`, and every vehicle in `{i, j}` sharing a lane with a vehicle in `{n, m}` arrives earlier
(`u < v`). -/
def IsFeasibleOrderedPairSeq (S : IntersectionScenario N) (i j n m : Fin N) : Prop :=
  (coexistGraph S).Adj i j ∧ (coexistGraph S).Adj n m ∧
    Disjoint ({i, j} : Finset (Fin N)) {n, m} ∧
    ∀ u ∈ ({i, j} : Finset (Fin N)), ∀ v ∈ ({n, m} : Finset (Fin N)),
      S.lane v = S.lane u → u < v

lemma isFeasibleOrderedPairSeq_def (S : IntersectionScenario N) (i j n m : Fin N) :
    IsFeasibleOrderedPairSeq S i j n m =
      ((coexistGraph S).Adj i j ∧ (coexistGraph S).Adj n m ∧
        Disjoint ({i, j} : Finset (Fin N)) {n, m} ∧
        ∀ u ∈ ({i, j} : Finset (Fin N)), ∀ v ∈ ({n, m} : Finset (Fin N)),
          S.lane v = S.lane u → u < v) := rfl

@[grind =] theorem isFeasibleOrderedPairSeq_iff {S : IntersectionScenario N}
    {i j n m : Fin N} :
    IsFeasibleOrderedPairSeq S i j n m ↔
      (coexistGraph S).Adj i j ∧ (coexistGraph S).Adj n m ∧
        Disjoint ({i, j} : Finset (Fin N)) {n, m} ∧
        ∀ u ∈ ({i, j} : Finset (Fin N)), ∀ v ∈ ({n, m} : Finset (Fin N)),
          S.lane v = S.lane u → u < v := .rfl

/-- Decidability of `IsFeasibleOrderedPairSeq`. -/
instance instDecidableIsFeasibleOrderedPairSeq (S : IntersectionScenario N) (i j n m : Fin N) :
    Decidable (IsFeasibleOrderedPairSeq S i j n m) :=
  decidable_of_iff' _ isFeasibleOrderedPairSeq_iff

/-- Swapping the order within the first coexisting pair `(i, j)` preserves
`IsFeasibleOrderedPairSeq`. -/
theorem IsFeasibleOrderedPairSeq.symm_left {S : IntersectionScenario N} {i j n m : Fin N}
    (h : IsFeasibleOrderedPairSeq S i j n m) : IsFeasibleOrderedPairSeq S j i n m := by
  rcases h with ⟨hij, hnm, hdisj, hord⟩
  refine ⟨hij.symm, hnm, by simpa [Finset.pair_comm i j] using hdisj, fun u hu v hv hlane ↦ ?_⟩
  exact hord u (by simpa [Finset.pair_comm i j] using hu) v hv hlane

/-- Within-pair symmetry in the first coexisting pair `(i, j)`. -/
theorem isFeasibleOrderedPairSeq_comm_left {S : IntersectionScenario N} {i j n m : Fin N} :
    IsFeasibleOrderedPairSeq S i j n m ↔ IsFeasibleOrderedPairSeq S j i n m :=
  ⟨IsFeasibleOrderedPairSeq.symm_left, IsFeasibleOrderedPairSeq.symm_left⟩

/-- Swapping the order within the second coexisting pair `(n, m)` preserves
`IsFeasibleOrderedPairSeq`. -/
theorem IsFeasibleOrderedPairSeq.symm_right {S : IntersectionScenario N} {i j n m : Fin N}
    (h : IsFeasibleOrderedPairSeq S i j n m) : IsFeasibleOrderedPairSeq S i j m n := by
  rcases h with ⟨hij, hnm, hdisj, hord⟩
  refine ⟨hij, hnm.symm, by simpa [Finset.pair_comm n m] using hdisj, fun u hu v hv hlane ↦ ?_⟩
  exact hord u hu v (by simpa [Finset.pair_comm n m] using hv) hlane

/-- Within-pair symmetry in the second coexisting pair `(n, m)`. -/
theorem isFeasibleOrderedPairSeq_comm_right {S : IntersectionScenario N} {i j n m : Fin N} :
    IsFeasibleOrderedPairSeq S i j n m ↔ IsFeasibleOrderedPairSeq S i j m n :=
  ⟨IsFeasibleOrderedPairSeq.symm_right, IsFeasibleOrderedPairSeq.symm_right⟩

/-- In `exampleOneScenario`, the ordered pair sequence `(2, 5) → (1, 4)` (`(3, 6) → (2, 5)` in
`1`-based indexing) is unfeasible because vehicle `4` precedes vehicle `5` on the north middle lane.
-/
theorem not_isFeasibleOrderedPairSeq_exampleOneScenario :
    ¬ IsFeasibleOrderedPairSeq exampleOneScenario 2 5 1 4 := by decide

/-- Exchanging same-lane vehicles `5` and `4` in `exampleOneScenario` repairs `(2, 5) → (1, 4)` to
the feasible sequence `(2, 4) → (1, 5)` (`(3, 5) → (2, 6)` in `1`-based indexing). -/
theorem isFeasibleOrderedPairSeq_exampleOneScenario_swap :
    IsFeasibleOrderedPairSeq exampleOneScenario 2 4 1 5 := by decide

/-- Four-vehicle scenario with two vehicles `{0, 2}` on the east middle lane and two vehicles
`{1, 3}` on the west middle lane, exhibiting simultaneous two-lane order inversion. -/
def twoLaneInversionScenario : IntersectionScenario 4 :=
  ⟨![⟨.east, .middle⟩, ⟨.west, .middle⟩, ⟨.east, .middle⟩, ⟨.west, .middle⟩]⟩

lemma twoLaneInversionScenario_def : twoLaneInversionScenario =
    ⟨![⟨.east, .middle⟩, ⟨.west, .middle⟩, ⟨.east, .middle⟩, ⟨.west, .middle⟩]⟩ := rfl

/-- Perfect (hence maximum) matching `{s(2, 3), s(0, 1)}` on
`coexistGraph twoLaneInversionScenario`. -/
def twoLaneInversionMaxMatching : (coexistGraph twoLaneInversionScenario).Subgraph :=
  (coexistGraph twoLaneInversionScenario).subgraphOfAdj
      (by decide : (coexistGraph twoLaneInversionScenario).Adj 2 3) ⊔
    (coexistGraph twoLaneInversionScenario).subgraphOfAdj
      (by decide : (coexistGraph twoLaneInversionScenario).Adj 0 1)

lemma twoLaneInversionMaxMatching_def : twoLaneInversionMaxMatching =
    ((coexistGraph twoLaneInversionScenario).subgraphOfAdj
        (by decide : (coexistGraph twoLaneInversionScenario).Adj 2 3) ⊔
      (coexistGraph twoLaneInversionScenario).subgraphOfAdj
        (by decide : (coexistGraph twoLaneInversionScenario).Adj 0 1)) := rfl

/-- `twoLaneInversionMaxMatching` is a maximum matching of `coexistGraph twoLaneInversionScenario`.
-/
theorem isMaxMatching_twoLaneInversionMaxMatching :
    IsMaxMatching twoLaneInversionMaxMatching := by
  have hperf : twoLaneInversionMaxMatching.IsPerfectMatching := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [twoLaneInversionMaxMatching_def]
      refine (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _) ?_
      rw [SimpleGraph.support_subgraphOfAdj, SimpleGraph.support_subgraphOfAdj]
      refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> exact absurd h (by decide)
    · fin_cases v <;> simp [twoLaneInversionMaxMatching]
  exact isMaxMatching_of_isPerfectMatching hperf

/-- Edge set `{s(2, 3), s(0, 1)}` of `twoLaneInversionMaxMatching`. -/
theorem edgeSet_twoLaneInversionMaxMatching :
    twoLaneInversionMaxMatching.edgeSet = {s(2, 3), s(0, 1)} := by
  rw [twoLaneInversionMaxMatching_def, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
    edgeSet_subgraphOfAdj, Set.singleton_union]

/-- Counterexample to unconditional single-swap repair when two lanes are inverted simultaneously:
in `twoLaneInversionScenario`, the maximum matching `{s(2, 3), s(0, 1)}` has `m = 1` ahead of
`j = 3` on the west middle lane and `(2, 3) → (0, 1)` unfeasible, yet swapping `j = 3` with `m = 1`
yields pairs `(2, 1)` and `(3, 0)` that remain unfeasible in both orderings `(2, 1) → (3, 0)` and
`(3, 0) → (2, 1)`. -/
theorem theorem_one_simultaneous_lane_counterexample :
    IsMaxMatching twoLaneInversionMaxMatching ∧
      twoLaneInversionMaxMatching.Adj 2 3 ∧
      twoLaneInversionMaxMatching.Adj 0 1 ∧
      (coexistGraph twoLaneInversionScenario).Adj 2 3 ∧
      (coexistGraph twoLaneInversionScenario).Adj 0 1 ∧
      Disjoint ({2, 3} : Finset (Fin 4)) {0, 1} ∧
      twoLaneInversionScenario.lane 1 = twoLaneInversionScenario.lane 3 ∧ (1 : Fin 4) < 3 ∧
      ¬ IsFeasibleOrderedPairSeq twoLaneInversionScenario 2 3 0 1 ∧
      ¬ IsFeasibleOrderedPairSeq twoLaneInversionScenario 2 1 3 0 ∧
      ¬ IsFeasibleOrderedPairSeq twoLaneInversionScenario 3 0 2 1 := by
  refine ⟨isMaxMatching_twoLaneInversionMaxMatching, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩ <;> simp [twoLaneInversionMaxMatching]

/-- Reversing the pair sequence from `(2, 3) → (0, 1)` to `(0, 1) → (2, 3)` restores conflict
feasibility in `twoLaneInversionScenario`. -/
theorem isFeasibleOrderedPairSeq_twoLaneInversionScenario_rev :
    IsFeasibleOrderedPairSeq twoLaneInversionScenario 0 1 2 3 := by decide

/-- Sharp single-swap repair: for any two vertex-disjoint coexisting pairs `(i, j)` and `(n, m)`
with `S.lane m = S.lane j`, `m < j`, and `¬ (S.lane n = S.lane i ∧ n < i)`, exchanging `j` and `m`
produces the conflict-feasible sequence `(i, m) → (j, n)`. -/
theorem isFeasibleOrderedPairSeq_swap_of_not_same_lane_ahead {S : IntersectionScenario N}
    {i j n m : Fin N} (hij : (coexistGraph S).Adj i j) (hnm : (coexistGraph S).Adj n m)
    (hdisj : Disjoint ({i, j} : Finset (Fin N)) {n, m})
    (hlane : S.lane m = S.lane j) (hmj : m < j)
    (hni : ¬ (S.lane n = S.lane i ∧ n < i)) :
    IsFeasibleOrderedPairSeq S i m j n := by
  have htwin : (coexistGraph S).IsFalseTwin m j :=
    isFalseTwin_coexistGraph_of_lane_eq hlane hmj.ne
  obtain ⟨him, hjn⟩ := adj_cross_of_isFalseTwin htwin hij hnm
  have hin : i ≠ n := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i {j})
      (h ▸ Finset.mem_insert_self n {m})
  have hdisj' : Disjoint ({i, m} : Finset (Fin N)) {j, n} := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hij.ne h
    · exact hin h
    · exact hmj.ne h
    · exact hnm.symm.ne h
  refine ⟨him, hjn, hdisj', fun u hu v hv hvu ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd hvu.symm (coexistGraph_adj.mp hij).1
  · exact (lt_or_gt_of_ne hin).resolve_right fun hlt ↦ hni ⟨hvu, hlt⟩
  · exact hmj
  · exact absurd hvu (coexistGraph_adj.mp hnm).1

private lemma feasible_swap_or_rev {S : IntersectionScenario N} {i j n m : Fin N}
    (hij : (coexistGraph S).Adj i j) (hnm : (coexistGraph S).Adj n m)
    (hdisj : Disjoint ({i, j} : Finset (Fin N)) {n, m})
    (hlane : S.lane m = S.lane j) (hmj : m < j) :
    IsFeasibleOrderedPairSeq S i m j n ∨ IsFeasibleOrderedPairSeq S n m i j := by
  by_cases hni : S.lane n = S.lane i ∧ n < i
  · right
    refine ⟨hnm, hij, hdisj.symm, fun u hu v hv hvu ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hni.2
    · exact absurd (hni.1.symm.trans hvu.symm) (coexistGraph_adj.mp hij).1
    · exact absurd (hvu.trans hlane) (coexistGraph_adj.mp hij).1
    · exact hmj
  · exact .inl (isFeasibleOrderedPairSeq_swap_of_not_same_lane_ahead hij hnm hdisj hlane hmj hni)

/-- Unconditional two-pair rearrangement theorem: for any two vertex-disjoint coexisting edges
`(i, j)` and `(n, m)` in `coexistGraph S`, at least one of the six ordered pair rearrangements
`(i, j) → (n, m)`, `(n, m) → (i, j)`, `(i, m) → (j, n)`, `(j, n) → (i, m)`, `(i, n) → (j, m)`, or
`(j, m) → (i, n)` is conflict-feasible. -/
theorem exists_feasibleOrderedPairSeq_of_disjoint_adj {S : IntersectionScenario N}
    {i j n m : Fin N} (hij : (coexistGraph S).Adj i j) (hnm : (coexistGraph S).Adj n m)
    (hdisj : Disjoint ({i, j} : Finset (Fin N)) {n, m}) :
    IsFeasibleOrderedPairSeq S i j n m ∨
      IsFeasibleOrderedPairSeq S n m i j ∨
      IsFeasibleOrderedPairSeq S i m j n ∨
      IsFeasibleOrderedPairSeq S j n i m ∨
      IsFeasibleOrderedPairSeq S i n j m ∨
      IsFeasibleOrderedPairSeq S j m i n := by
  by_cases hfeas : IsFeasibleOrderedPairSeq S i j n m
  · exact .inl hfeas
  · rw [isFeasibleOrderedPairSeq_iff] at hfeas
    push Not at hfeas
    obtain ⟨u, hu, v, hv, hvu, hnot_lt⟩ := hfeas hij hnm hdisj
    have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    have hvu_lt : v < u := lt_of_le_of_ne hnot_lt huv_ne.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
    · have hdisj' : Disjoint ({j, i} : Finset (Fin N)) {m, n} := by
        simpa [Finset.pair_comm i j, Finset.pair_comm n m] using hdisj
      rcases feasible_swap_or_rev hij.symm hnm.symm hdisj' hvu hvu_lt with h1 | h2
      · exact .inr (.inr (.inr (.inl h1)))
      · exact .inr (.inl h2.symm_left.symm_right)
    · have hdisj' : Disjoint ({j, i} : Finset (Fin N)) {n, m} := by
        simpa [Finset.pair_comm i j] using hdisj
      rcases feasible_swap_or_rev hij.symm hnm hdisj' hvu hvu_lt with h1 | h2
      · exact .inr (.inr (.inr (.inr (.inr h1))))
      · exact .inr (.inl h2.symm_right)
    · have hdisj' : Disjoint ({i, j} : Finset (Fin N)) {m, n} := by
        simpa [Finset.pair_comm n m] using hdisj
      rcases feasible_swap_or_rev hij hnm.symm hdisj' hvu hvu_lt with h1 | h2
      · exact .inr (.inr (.inr (.inr (.inl h1))))
      · exact .inr (.inl h2.symm_left)
    · rcases feasible_swap_or_rev hij hnm hdisj hvu hvu_lt with h1 | h2
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inl h2)

end PairExchange

/-! ### 3. Spanning-Tree Realization, Global Evacuation Optimality, and Complexity Bound -/

section GlobalOptimality

variable {N : ℕ}

/-- The incoming lane map `S.lane : Fin N → IntersectionLane` is a false-twin partition of
`coexistGraph S`. -/
theorem isFalseTwinPartition_lane (S : IntersectionScenario N) :
    IsFalseTwinPartition (coexistGraph S) S.lane :=
  fun _ _ hlane hne ↦ isFalseTwin_coexistGraph_of_lane_eq hlane hne

/-- Spanning-tree realization theorem: every `k`-clique-covering of `coexistGraph S` induces a
conflict-feasible passing tree `T : Digraph (Fin (N + 1))` with `evacuationDepth T ≤ k`. -/
theorem exists_isConflictFeasibleTree_of_isCliqueCoverable {S : IntersectionScenario N} {k : ℕ}
    (hk : (coexistGraph S).IsCliqueCoverable k) :
    ∃ T : Digraph (Fin (N + 1)), IsConflictFeasibleTree S T ∧ evacuationDepth T ≤ k := by
  obtain ⟨c, hmono, hgrundy⟩ :=
    (isFalseTwinPartition_lane S).exists_monotone_grundy_compl_coloring hk
  let rk : Fin (N + 1) → ℕ := Fin.cases 0 (fun v ↦ (c v).val + 1)
  have hpred_lt : ∀ {v : Fin N}, (c v).val ≠ 0 →
      (⟨(c v).val - 1, by have := (c v).isLt; omega⟩ : Fin k) < c v := fun {v} h0 ↦ by
    change (c v).val - 1 < (c v).val
    omega
  let parVeh : Fin N → Fin (N + 1) := fun v ↦
    if h0 : (c v).val = 0 then 0 else ((hgrundy v _ (hpred_lt h0)).choose).succ
  let par : Fin (N + 1) → Fin (N + 1) := Fin.cases 0 parVeh
  let D : Digraph (Fin (N + 1)) := ⟨fun x y ↦ x ≠ 0 ∧ par x = y⟩
  have hadj : ∀ x y : Fin (N + 1), D.Adj x y ↔ x ≠ 0 ∧ par x = y := fun _ _ ↦ .rfl
  have hrk_succ : ∀ v : Fin N, rk v.succ = rk (par v.succ) + 1 := by
    intro v
    simp only [rk, par, Fin.cases_succ, parVeh]
    split_ifs with h0
    · simp [h0]
    · have hspec := (hgrundy v _ (hpred_lt h0)).choose_spec.2
      simp only [Fin.cases_succ]
      have hval : (c (hgrundy v _ (hpred_lt h0)).choose).val = (c v).val - 1 :=
        congrArg Fin.val hspec
      omega
  have hrank : ∀ x : Fin (N + 1), x ≠ 0 → rk (par x) < rk x := by
    intro x hx0
    obtain ⟨v, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
    rw [hrk_succ v]
    omega
  have hdepth_aux : ∀ (n : ℕ) (x : Fin (N + 1)), rk x = n → D.inTreeDepth 0 x = n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Digraph.inTreeDepth_root D 0
      · obtain ⟨v, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
        simp only [rk, Fin.cases_succ] at hx
        omega
    | succ m ih =>
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp [rk] at hx
      obtain ⟨v, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
      rw [Digraph.inTreeDepth_of_parentMap_ne D 0 par rk hadj hrank v.succ hx0,
        ih (par v.succ) (by have := hrk_succ v; omega)]
  have hdepth_eq : ∀ x : Fin (N + 1), D.inTreeDepth 0 x = rk x := fun x ↦ hdepth_aux (rk x) x rfl
  refine ⟨D.reverse, isConflictFeasibleTree_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y x ⟨hx0, hpar⟩
    subst hpar
    obtain ⟨v, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
    simp only [par, Fin.cases_succ, parVeh]
    split_ifs with h0
    · rw [conflictDigraph_adj, unidirDigraph_adj]
      refine .inl ⟨v, rfl, mem_divergingSet_iff.mpr (.inr ⟨isLaneLeader_iff.mpr ?_, rfl⟩)⟩
      intro m hmv hlane
      have hlt : (c m).val < (c v).val := hmono hlane hmv
      omega
    · obtain ⟨hcadj, hceq⟩ := (hgrundy v _ (hpred_lt h0)).choose_spec
      set u := (hgrundy v _ (hpred_lt h0)).choose
      rw [conflictDigraph_adj_succ_succ]
      rcases hcadj with ⟨hne, hnadj⟩
      rw [coexistGraph_adj] at hnadj
      by_cases hlane : S.lane u = S.lane v
      · refine .inl ⟨(lt_or_gt_of_ne hne).resolve_right fun hvu ↦ ?_, hlane⟩
        have hlt : c v < c u := hmono hlane.symm hvu
        have hcu_lt : c u < c v := hceq ▸ hpred_lt h0
        exact lt_asymm hlt hcu_lt
      · refine .inr (by_contra fun hncross ↦ hnadj ⟨hlane, hncross⟩)
  · rw [Digraph.reverse_reverse]
    exact Digraph.isStrictRootedInTree_of_parentMap D 0 par rk hadj hrank
  · intro i j htd hne
    rw [treeDepth_def, treeDepth_def, Digraph.reverse_reverse, hdepth_eq, hdepth_eq] at htd
    simp only [rk, Fin.cases_succ] at htd
    have hci : c i = c j := Fin.ext (by omega)
    exact by_contra fun hnadj ↦ c.valid ⟨hne, hnadj⟩ hci
  · intro i j hlane hij
    rw [treeDepth_def, treeDepth_def, Digraph.reverse_reverse, hdepth_eq, hdepth_eq]
    simp only [rk, Fin.cases_succ]
    have hlt : (c i).val < (c j).val := hmono hlane hij
    omega
  · rw [evacuationDepth_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [treeDepth_def, Digraph.reverse_reverse, hdepth_eq]
    simp only [rk, Fin.cases_succ]
    have := (c i).isLt
    omega

/-- Matching-driven spanning-tree theorem: every matching `M` of `coexistGraph S` yields a
conflict-feasible passing tree of evacuation depth at most `N - M.edgeSet.ncard`. -/
theorem exists_isConflictFeasibleTree_card_sub_of_isMatching {S : IntersectionScenario N}
    {M : (coexistGraph S).Subgraph} (hM : M.IsMatching) :
    ∃ T : Digraph (Fin (N + 1)), IsConflictFeasibleTree S T ∧
      evacuationDepth T ≤ N - M.edgeSet.ncard := by
  have hk : (coexistGraph S).IsCliqueCoverable (N - M.edgeSet.ncard) := by
    simpa [Fintype.card_fin] using isCliqueCoverable_card_sub_of_isMatching hM
  exact exists_isConflictFeasibleTree_of_isCliqueCoverable hk

/-- Every maximum matching `M` of `coexistGraph S` yields a conflict-feasible passing tree of
evacuation depth at most `N - matchingNumber (coexistGraph S)`. -/
theorem exists_isConflictFeasibleTree_of_isMaxMatching {S : IntersectionScenario N}
    {M : (coexistGraph S).Subgraph} (hM : IsMaxMatching M) :
    ∃ T : Digraph (Fin (N + 1)), IsConflictFeasibleTree S T ∧
      evacuationDepth T ≤ N - matchingNumber (coexistGraph S) := by
  rw [← hM.ncard_edgeSet_eq_matchingNumber]
  exact exists_isConflictFeasibleTree_card_sub_of_isMatching hM.isMatching

/-- For every scenario `S`, there exists a conflict-feasible passing tree of evacuation depth at
most `N - matchingNumber (coexistGraph S)`. -/
theorem exists_isConflictFeasibleTree_card_sub_matchingNumber (S : IntersectionScenario N) :
    ∃ T : Digraph (Fin (N + 1)), IsConflictFeasibleTree S T ∧
      evacuationDepth T ≤ N - matchingNumber (coexistGraph S) := by
  obtain ⟨M, hM⟩ := exists_isMaxMatching (coexistGraph S)
  exact exists_isConflictFeasibleTree_of_isMaxMatching hM

/-- Globally optimal conflict-feasible passing tree `mmSpanningTree S` realized from an optimal
Grundy-monotone clique covering of `coexistGraph S`. -/
noncomputable def mmSpanningTree (S : IntersectionScenario N) : Digraph (Fin (N + 1)) :=
  (exists_isConflictFeasibleTree_of_isCliqueCoverable
    (coexistGraph S).isCliqueCoverable_toNat_cliqueCoverNumber).choose

lemma mmSpanningTree_def (S : IntersectionScenario N) : mmSpanningTree S =
    (exists_isConflictFeasibleTree_of_isCliqueCoverable
      (coexistGraph S).isCliqueCoverable_toNat_cliqueCoverNumber).choose := rfl

/-- `mmSpanningTree S` is a conflict-feasible passing tree for `S`. -/
theorem isConflictFeasibleTree_mmSpanningTree (S : IntersectionScenario N) :
    IsConflictFeasibleTree S (mmSpanningTree S) :=
  (exists_isConflictFeasibleTree_of_isCliqueCoverable
    (coexistGraph S).isCliqueCoverable_toNat_cliqueCoverNumber).choose_spec.1

/-- Distinct vehicles of equal depth in `mmSpanningTree S` coexist in `coexistGraph S`, occupy
distinct lanes, and have disjoint Euclidean trajectory segments in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mm_no_conflict_of_treeDepth_eq {S : IntersectionScenario N} {i j : Fin N}
    (hne : i ≠ j)
    (hd : treeDepth (mmSpanningTree S) i.succ = treeDepth (mmSpanningTree S) j.succ) :
    (coexistGraph S).Adj i j ∧ S.lane i ≠ S.lane j ∧
      Set.range (laneTrajectory (S.lane i)) ∩ Set.range (laneTrajectory (S.lane j)) = ∅ := by
  have hadj : (coexistGraph S).Adj i j :=
    (isConflictFeasibleTree_iff.mp (isConflictFeasibleTree_mmSpanningTree S)).2.2.1 i j hd hne
  obtain ⟨hlane, hncross⟩ := coexistGraph_adj.mp hadj
  refine ⟨hadj, hlane, Set.not_nonempty_iff_eq_empty.mp fun hint ↦ hncross ?_⟩
  rw [lanesCross_def]; exact ⟨hlane, hint⟩

/-- The evacuation depth of `mmSpanningTree S` equals `(coexistGraph S).cliqueCoverNumber.toNat`. -/
theorem evacuationDepth_mmSpanningTree (S : IntersectionScenario N) :
    evacuationDepth (mmSpanningTree S) = (coexistGraph S).cliqueCoverNumber.toNat :=
  le_antisymm
    (exists_isConflictFeasibleTree_of_isCliqueCoverable
      (coexistGraph S).isCliqueCoverable_toNat_cliqueCoverNumber).choose_spec.2
    (isConflictFeasibleTree_mmSpanningTree S).toNat_cliqueCoverNumber_le_evacuationDepth

/-- Global optimality of `mmSpanningTree S`: its evacuation depth is less than or equal to the
evacuation depth of every conflict-feasible passing tree `T` for `S`. -/
theorem evacuationDepth_mmSpanningTree_le (S : IntersectionScenario N)
    {T : Digraph (Fin (N + 1))} (hT : IsConflictFeasibleTree S T) :
    evacuationDepth (mmSpanningTree S) ≤ evacuationDepth T := by
  rw [evacuationDepth_mmSpanningTree]
  exact hT.toNat_cliqueCoverNumber_le_evacuationDepth

/-- When no arriving vehicle uses a right-turn lane, the optimal evacuation depth achieved by
`mmSpanningTree S` equals `N - matchingNumber (coexistGraph S)`. -/
theorem evacuationDepth_mmSpanningTree_of_no_rightTurn {S : IntersectionScenario N}
    (h : ∀ i : Fin N, (S.lane i).role ≠ .right) :
    evacuationDepth (mmSpanningTree S) = N - matchingNumber (coexistGraph S) := by
  have hcf := coexistGraph_cliqueFree_three_of_no_rightTurn h
  rw [evacuationDepth_mmSpanningTree, toNat_cliqueCoverNumber_eq_card_sub_matchingNumber hcf,
    Fintype.card_fin]

/-- Lower bound for right-turn-free scenarios: every conflict-feasible passing tree `T` satisfies
`N - matchingNumber (coexistGraph S) ≤ evacuationDepth T`. -/
theorem card_sub_matchingNumber_le_evacuationDepth_of_no_rightTurn {S : IntersectionScenario N}
    (h : ∀ i : Fin N, (S.lane i).role ≠ .right) {T : Digraph (Fin (N + 1))}
    (hT : IsConflictFeasibleTree S T) :
    N - matchingNumber (coexistGraph S) ≤ evacuationDepth T := by
  rw [← evacuationDepth_mmSpanningTree_of_no_rightTurn h]
  exact evacuationDepth_mmSpanningTree_le S hT

/-- Layer-width-two matching bound: any conflict-feasible passing tree `T` whose depth layers
each contain at most two vehicles satisfies
`N - matchingNumber (coexistGraph S) ≤ evacuationDepth T`. -/
theorem card_sub_matchingNumber_le_evacuationDepth_of_layer_card_le_two
    {S : IntersectionScenario N} {T : Digraph (Fin (N + 1))}
    (hT : IsConflictFeasibleTree S T)
    (hwidth : ∀ d : ℕ,
      (Finset.univ.filter (fun i : Fin N ↦ treeDepth T i.succ = d)).card ≤ 2) :
    N - matchingNumber (coexistGraph S) ≤ evacuationDepth T := by
  let L : ℕ → Finset (Fin N) := fun d ↦
    Finset.univ.filter (fun i : Fin N ↦ treeDepth T i.succ = d)
  let I : Finset ℕ := Finset.Icc 1 (evacuationDepth T)
  let D2 : Finset ℕ := I.filter (fun d ↦ (L d).card = 2)
  have hsumN : ∑ d ∈ I, (L d).card = N := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin N))) (t := I) (f := fun i : Fin N ↦ treeDepth T i.succ)
      (fun i _ ↦
        Finset.mem_Icc.mpr ⟨hT.pos_treeDepth_succ i, hT.treeDepth_succ_le_evacuationDepth i⟩)
    simpa [L, Finset.card_univ, Fintype.card_fin] using h.symm
  have hsum_le : ∑ d ∈ I, (L d).card ≤ evacuationDepth T + D2.card := by
    calc ∑ d ∈ I, (L d).card
        ≤ ∑ d ∈ I, (1 + if d ∈ D2 then 1 else 0) :=
          Finset.sum_le_sum fun d hd ↦ by
            have h2 : (L d).card ≤ 2 := hwidth d
            by_cases hd2 : d ∈ D2
            · simp [hd2]; omega
            · have hne2 : (L d).card ≠ 2 := fun h ↦ hd2 (Finset.mem_filter.mpr ⟨hd, h⟩)
              simp [hd2]; omega
      _ = (∑ _d ∈ I, 1) + ∑ d ∈ I, (if d ∈ D2 then 1 else 0) := Finset.sum_add_distrib
      _ = I.card + (I.filter (fun d ↦ d ∈ D2)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole]
          simp
      _ = evacuationDepth T + D2.card := by
          have hI : I.card = evacuationDepth T := by simp [I]
          have hfilt : I.filter (fun d ↦ d ∈ D2) = D2 := by
            ext d
            simp [D2]
          rw [hI, hfilt]
  let M : (coexistGraph S).Subgraph :=
    { verts := {u : Fin N | ∃ d ∈ D2, u ∈ L d}
      Adj := fun u v ↦ ∃ d ∈ D2, u ∈ L d ∧ v ∈ L d ∧ u ≠ v
      adj_sub := by
        rintro u v ⟨d, -, hu, hv, huv⟩
        have hdu : treeDepth T u.succ = d := (Finset.mem_filter.mp hu).2
        have hdv : treeDepth T v.succ = d := (Finset.mem_filter.mp hv).2
        exact (isConflictFeasibleTree_iff.mp hT).2.2.1 u v (hdu.trans hdv.symm) huv
      edge_vert := by
        rintro u v ⟨d, hd, hu, -, -⟩
        exact ⟨d, hd, hu⟩
      symm := ⟨fun _ _ ⟨d, hd, hu, hv, huv⟩ ↦ ⟨d, hd, hv, hu, huv.symm⟩⟩ }
  have hM : M.IsMatching := by
    intro u ⟨d, hd, hu⟩
    have hcard_erase : ((L d).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu, (Finset.mem_filter.mp hd).2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hw_mem : w ∈ (L d).erase u := hw_eq ▸ Finset.mem_singleton_self w
    obtain ⟨hw_ne, hwL⟩ := Finset.mem_erase.mp hw_mem
    refine ⟨w, ⟨d, hd, hu, hwL, hw_ne.symm⟩, fun v ⟨d', _, hu', hv', huv⟩ ↦ ?_⟩
    have hdd' : d = d' :=
      ((Finset.mem_filter.mp hu).2).symm.trans (Finset.mem_filter.mp hu').2
    have hv_mem : v ∈ (L d).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, hdd' ▸ hv'⟩
    rw [hw_eq, Finset.mem_singleton] at hv_mem
    exact hv_mem
  have hverts_eq : M.verts = (D2.biUnion L : Set (Fin N)) := by
    ext u
    simp [M]
  have hdisj : (D2 : Set ℕ).PairwiseDisjoint L := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    exact ((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2
  have hverts_ncard : M.verts.ncard = 2 * D2.card := by
    rw [hverts_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    have hsum2 : ∑ d ∈ D2, (L d).card = ∑ _d ∈ D2, 2 :=
      Finset.sum_congr rfl fun d hd ↦ (Finset.mem_filter.mp hd).2
    rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hedge_ncard : M.edgeSet.ncard = D2.card := by
    have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
    omega
  have hle_nu : D2.card ≤ matchingNumber (coexistGraph S) :=
    hedge_ncard ▸ ncard_edgeSet_le_matchingNumber hM
  omega

/-- On `exampleOneScenario`, `mmSpanningTree` achieves optimal evacuation depth `3`. -/
theorem evacuationDepth_mmSpanningTree_exampleOneScenario :
    evacuationDepth (mmSpanningTree exampleOneScenario) = 3 := by
  have hno_right : ∀ i : Fin 6, (exampleOneScenario.lane i).role ≠ .right := by decide
  rw [evacuationDepth_mmSpanningTree_of_no_rightTurn hno_right,
    matchingNumber_coexistGraph_exampleOneScenario]

/-- Three-vehicle scenario with east straight-through, west straight-through, and south right-turn
vehicles, forming a pairwise coexisting `3`-clique. -/
def rightTurnTriangleScenario : IntersectionScenario 3 :=
  ⟨![⟨.east, .middle⟩, ⟨.west, .middle⟩, ⟨.south, .right⟩]⟩

lemma rightTurnTriangleScenario_def : rightTurnTriangleScenario =
    ⟨![⟨.east, .middle⟩, ⟨.west, .middle⟩, ⟨.south, .right⟩]⟩ := rfl

/-- In `rightTurnTriangleScenario`, all three vehicles pairwise coexist (`coexistGraph = ⊤`). -/
theorem coexistGraph_rightTurnTriangleScenario_eq_top :
    coexistGraph rightTurnTriangleScenario = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matching number of `coexistGraph rightTurnTriangleScenario` is `1`. -/
theorem matchingNumber_coexistGraph_rightTurnTriangleScenario :
    matchingNumber (coexistGraph rightTurnTriangleScenario) = 1 := by
  rw [coexistGraph_rightTurnTriangleScenario_eq_top,
    SimpleGraph.MaxMatching.matchingNumber_top_fin_three]

/-- `mmSpanningTree rightTurnTriangleScenario` evacuates all three vehicles simultaneously at depth
`1`. -/
theorem evacuationDepth_mmSpanningTree_rightTurnTriangleScenario :
    evacuationDepth (mmSpanningTree rightTurnTriangleScenario) = 1 := by
  rw [evacuationDepth_mmSpanningTree, coexistGraph_rightTurnTriangleScenario_eq_top,
    SimpleGraph.MaxMatching.cliqueCoverNumber_top_fin_three]
  rfl

/-- Right-turn triangle witness: on `rightTurnTriangleScenario`, `coexistGraph = ⊤` has matching
number `1` (`3 - ν = 2`), whereas `mmSpanningTree` achieves evacuation depth `1 < 3 - ν`. -/
theorem min_evacuationDepth_lt_sub_matchingNumber_rightTurn :
    coexistGraph rightTurnTriangleScenario = ⊤ ∧
      matchingNumber (coexistGraph rightTurnTriangleScenario) = 1 ∧
      3 - matchingNumber (coexistGraph rightTurnTriangleScenario) = 2 ∧
      evacuationDepth (mmSpanningTree rightTurnTriangleScenario) = 1 ∧
      evacuationDepth (mmSpanningTree rightTurnTriangleScenario) <
        3 - matchingNumber (coexistGraph rightTurnTriangleScenario) := by
  refine ⟨coexistGraph_rightTurnTriangleScenario_eq_top,
    matchingNumber_coexistGraph_rightTurnTriangleScenario, ?_,
    evacuationDepth_mmSpanningTree_rightTurnTriangleScenario, ?_⟩ <;>
    simp [matchingNumber_coexistGraph_rightTurnTriangleScenario,
      evacuationDepth_mmSpanningTree_rightTurnTriangleScenario]

/-- Asymptotic step-count expression `|E(coexistGraph S)| * N ^ 2 + N` combining blossom
maximum-matching search (`|E| * |V| ^ 2`) with linear spanning-tree assembly (`|V|`). -/
def mmStepBound (S : IntersectionScenario N) : ℕ :=
  (coexistGraph S).edgeFinset.card * N ^ 2 + N

lemma mmStepBound_def (S : IntersectionScenario N) :
    mmStepBound S = (coexistGraph S).edgeFinset.card * N ^ 2 + N := rfl

/-- Explicit upper bound `mmStepBound S ≤ N * (N - 1) / 2 * N ^ 2 + N` from the complete-graph edge
bound on `Fin N`. -/
theorem mmStepBound_le (S : IntersectionScenario N) :
    mmStepBound S ≤ N * (N - 1) / 2 * N ^ 2 + N := by
  have hedge : (coexistGraph S).edgeFinset.card ≤ N * (N - 1) / 2 := by
    simpa [Fintype.card_fin, Nat.choose_two_right] using
      (coexistGraph S).card_edgeFinset_le_card_choose_two
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (N ^ 2) hedge) N

/-- Worst-case `mmStepBound` over `IntersectionScenario N` grows as `O(N ^ 4)` as `N → ∞`. -/
theorem mmMaxStepBound_isBigO_pow_four :
    (fun N : ℕ ↦
      ((sSup {c : ℕ | ∃ S : IntersectionScenario N, mmStepBound S = c} : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N ^ 4 : ℝ)) := by
  refine IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  let S₀ : IntersectionScenario N := ⟨fun _ ↦ ⟨.east, .middle⟩⟩
  have hne : {c : ℕ | ∃ S : IntersectionScenario N, mmStepBound S = c}.Nonempty :=
    ⟨mmStepBound S₀, S₀, rfl⟩
  have hbound : ∀ c ∈ {c : ℕ | ∃ S : IntersectionScenario N, mmStepBound S = c},
      c ≤ 2 * N ^ 4 := by
    rintro c ⟨S, rfl⟩
    have h1 := mmStepBound_le S
    have h2 : N * (N - 1) / 2 ≤ N ^ 2 := by
      calc N * (N - 1) / 2 ≤ N * (N - 1) := Nat.div_le_self _ 2
        _ ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
        _ = N ^ 2 := (sq N).symm
    have h3 : N * (N - 1) / 2 * N ^ 2 ≤ N ^ 4 := by
      calc N * (N - 1) / 2 * N ^ 2 ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) h2
        _ = N ^ 4 := by ring
    have h4 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
    omega
  have hsup : sSup {c : ℕ | ∃ S : IntersectionScenario N, mmStepBound S = c} ≤ 2 * N ^ 4 :=
    csSup_le hne hbound
  have hcast : ((sSup {c : ℕ | ∃ S : IntersectionScenario N, mmStepBound S = c} : ℕ) : ℝ) ≤
      2 * (N ^ 4 : ℝ) := by
    exact_mod_cast hsup
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hcast

end GlobalOptimality

end Papers.arxiv_2103_14290
