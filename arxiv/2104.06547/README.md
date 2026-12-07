# `arxiv-2104.06547`: 3-Colorability of Graphs with Minimum Degree at Least 6

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicholas Crawford and Sogol Jahanbekam, *"3-colorability of graphs with
minimum degree at least 6"* (`arXiv:2104.06547v1`, 2021-04-13). All project-specific declarations
live inside `namespace Papers.arxiv_2104_06547` and are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *3-colorability of graphs with minimum degree at least 6*
- **Author(s)**: Nicholas Crawford, Sogol Jahanbekam
- **Copyright**: Copyright © 2021 Nicholas Crawford, Sogol Jahanbekam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06547 (`arXiv:2104.06547v1`, 2021-04-13); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Main Results

This formalization covers **every** compiled theorem and corollary of `arXiv:2104.06547v1`
(`main.tex`), constructing explicit uniform multi-stack Turing
machines (`Turing.TM2ComputableAux`) over canonical finite graph encodings
(`SimpleGraph.FinListGraph 3`, `SimpleGraph.FinGraph`, `encodeFinListGraph`, `encodeFinGraph`)
and proving exact semantic correctness, step-count runtime bounds, and Kratochvíl–Tuza
`≤ 2`-list-coloring leaf decidability under **standard Lean axioms**:

- **Theorem 3** (`main.tex:190-192`):
  `Papers.arxiv_2104_06547.theorem_three_list_coloring` constructs a single uniform multi-stack
  Turing machine (`list3SolverAux`) deciding `G.HasListColoring L` for any finite graph `G` and
  `L : V → Finset (Fin 3)` satisfying `HasLowDegreeListTwoCondition G L` in
  `P(n) * 1.3196 ^ (n₃ + 0.5 * n₂)` steps (and `theorem_three_list_coloring_pure_exp` absorbs
  `P(n)` into an absolute constant `list3SolverConst` whenever every vertex list has size at
  least `2`).
- **Theorem 1** (`main.tex:178-180`):
  `Papers.arxiv_2104_06547.theorem_one_list_coloring` and
  `theorem_one_list_coloring_pure_exp` specialize Theorem 3 to every finite graph of minimum
  degree at least `6` (`∀ v, 6 ≤ Nat.card (G.neighborSet v)`).
- **Corollary 2** (`main.tex:184-186`):
  `Papers.arxiv_2104_06547.corollary_two_three_coloring` constructs a single uniform multi-stack
  Turing machine (`minDegGe6SolverAux`) deciding `G.Colorable 3` on graphs of minimum degree at
  least `6` in pure exponential time `C * 1.3196 ^ (n - 0.5 * Δ(G))` by fixing a maximum-degree
  vertex and applying the branching solver.
- **Concrete non-vacuity and separation benchmarks** (`Main.lean`):
  `completeGraph_fin_seven_corollary_two_witness` (`K_7`, non-3-colorable),
  `k333Graph_corollary_two_witness` (`K_{3,3,3}`, 3-colorable),
  `mixedBenchGraph_theorem_three_witness` (`10`-vertex mixed-degree graph of minimum degree `3`
  satisfying `HasLowDegreeListTwoCondition`), and `theorem_three_strictly_extends_theorem_one`.
- **Proof-step repairs** ([Formalization Notes](#formalization-notes)):
  Three internal Section 2 proof discrepancies (`main.tex:304-305`, `312-315`, and `513, 524, 530`)
  are documented with concrete witnesses and repaired without weakening any main theorem in
  [`Errata.lean`](Papers/arxiv_2104_06547/Errata.lean), [`Case3Subcase1.lean`](Papers/arxiv_2104_06547/Case3Subcase1.lean),
  [`Case4.lean`](Papers/arxiv_2104_06547/Case4.lean), [`SolverBranchDrop.lean`](Papers/arxiv_2104_06547/SolverBranchDrop.lean), and
  [`SolverCase4.lean`](Papers/arxiv_2104_06547/SolverCase4.lean).

## Reusable Library Contribution

- [`PaperLib/Computability/Complexity/TwoListColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/TwoListColoring.lean):
  Defines `SimpleGraph.FinListGraph`, canonical disjoint-sum bit encodings
  `SimpleGraph.encodeFinListBits` / `SimpleGraph.encodeFinListGraph`, and proves the
  Kratochvíl–Tuza theorem (`SimpleGraph.decideAtMostTwoListBits`,
  `SimpleGraph.computableInPolyTime_decideAtMostTwoListBits`,
  `SimpleGraph.inP_twoListColorableLanguage`) in deterministic polynomial time via reduction to
  skew-symmetric 2-SAT and Floyd–Warshall transitive closure on multi-stack Turing machines.

## Module Map

- [`Defs.lean`](Papers/arxiv_2104_06547/Defs.lean) — `Fin 3` list-size counts, `scaledListMeasure`, `listExponent`,
  `HasLowDegreeListTwoCondition`, `HasRelaxedLowDegreeCondition`, and induced-subproblem
  `(S, L)` calculus.
- [`Reductions.lean`](Papers/arxiv_2104_06547/Reductions.lean) — color update `colorUpdate`, Rules `R0`–`R4`,
  `subScaledMeasure_add_le_of_killed`, `fixVertexList`, and benchmark graphs (`K_7`, `K_{3,3,3}`,
  `mixedBenchGraph`).
- [`BaseAndCases12.lean`](Papers/arxiv_2104_06547/BaseAndCases12.lean) — `branchingRoot` (`11487 / 10000`), branching
  budget bounds, `IsTwinBridgeVertex`, base/unit rules, `case1_branch`, `case2_branch`.
- [`Case4.lean`](Papers/arxiv_2104_06547/Case4.lean) — twin-bridge pair disjointness and pre-seeding
  (`exists_twinBridge_seed`), bipartite double-counting repair `3 * |Y₂| ≤ |X₂|`,
  `case4_exists_partition`, and `case4_reduction`.
- [`Errata.lean`](Papers/arxiv_2104_06547/Errata.lean) — standard-Lean-axioms disproofs, witnesses, and sharp repairs for
  the three Section 2 proof discrepancies.
- [`Case3Core.lean`](Papers/arxiv_2104_06547/Case3Core.lean) — `0`–`3`-child list-branching budget, `UnitStep` /
  `SafePostRule` / `BranchColorSpec` / `PostBranchRes` contracts, and shared Case 3 helpers.
- [`Case3Subcase1.lean`](Papers/arxiv_2104_06547/Case3Subcase1.lean) — Case 3 Subcase 1 (`case3_subcase1_diff_lists`,
  `case3_subcase1`).
- [`Case3.lean`](Papers/arxiv_2104_06547/Case3.lean) — Case 3 Subcases 2–12 and unified dispatch (`case3_branch`).
- [`Simplifier.lean`](Papers/arxiv_2104_06547/Simplifier.lean) — Church–Rosser confluence of `UnitStep`, computable
  `Fin n` simplifiers `unitCloseFin` and `postSimplifyFin`, and `postSimplifyFin_branchColorSpec_drop`.
- [`SolverDispatch.lean`](Papers/arxiv_2104_06547/SolverDispatch.lean) — deterministic `Fin n` Case 1–3 dispatch
  (`isTwinBridgeBool`, `pickBranchVertex`, `postBranchChildren`).
- [`SolverBranchDrop.lean`](Papers/arxiv_2104_06547/SolverBranchDrop.lean) — Case 2 post-simplification drop and unified
  Case 1–3 potential drop (`postBranchChildren_spec`).
- [`SolverCase4.lean`](Papers/arxiv_2104_06547/SolverCase4.lean) — deterministic Case 4 partition (`twinSeedFin`,
  `case4PartitionFin`) and `decideAtMostTwoListBits` bridge (`decideAtMostTwoListBits_maskGraph_iff`).
- [`SolverMask.lean`](Papers/arxiv_2104_06547/SolverMask.lean) — rank indexing, binary mask decoding (`Case4Cursor`,
  `assignOfMask`), and exact equivalence with `HasSubgraphListColoring`.
- [`SolverDFS.lean`](Papers/arxiv_2104_06547/SolverDFS.lean) — iterative DFS branch-and-bound state machine
  (`SolverState`, `StackBounds`, `solverInit`, `solverStep`), potential `solverPotential`, and
  step bound `⌊250 * branchingRoot ^ m⌋ + 2`.
- [`SolverBitsLayout.lean`](Papers/arxiv_2104_06547/SolverBitsLayout.lean) — fixed-width `(4 * n + 6)^2` bit layout,
  `firstIdx`, and frame-counter correspondence.
- [`SolverBitsCore.lean`](Papers/arxiv_2104_06547/SolverBitsCore.lean) — bit-level unit propagation (`unitCloseBits`) and
  post-simplification (`postSimplifyBits`).
- [`SolverBitsStep.lean`](Papers/arxiv_2104_06547/SolverBitsStep.lean) — bit-level branching, Case 4 partitioning, and
  mask-leaf encoding/decoding.
- [`AlgorithmSimplifierTM2.lean`](Papers/arxiv_2104_06547/AlgorithmSimplifierTM2.lean) — `ComputableInPolyTime` for
  layout operations, `unitCloseBits`, and `postSimplifyBits`.
- [`SolverBitsMachine.lean`](Papers/arxiv_2104_06547/SolverBitsMachine.lean) — full bit-array `solverInitBits` /
  `solverStepBits` simulation (`solverRunBits_rel`), `fixVertexMaxDegBits`, and input validators.
- [`AlgorithmBranchTM2.lean`](Papers/arxiv_2104_06547/AlgorithmBranchTM2.lean) — `ComputableInPolyTime` for bit-level
  branching, Case 4, and mask operations.
- [`AlgorithmStepTM2.lean`](Papers/arxiv_2104_06547/AlgorithmStepTM2.lean) — `ComputableInPolyTime` for `solverInitBits`,
  `solverStepBits`, `fixVertexMaxDegBits`, `checkMinDegGe6Bits`, and `checkLowDegList2Bits`.
- [`TM2Splicing.lean`](Papers/arxiv_2104_06547/TM2Splicing.lean) — multi-stack `FinTM2` splicing helpers and `preCompAux`.
- [`AlgorithmWhileTM2.lean`](Papers/arxiv_2104_06547/AlgorithmWhileTM2.lean) — bounded while-loop machine `whileBitsAux`.
- [`AlgorithmGuardTM2.lean`](Papers/arxiv_2104_06547/AlgorithmGuardTM2.lean) — lazy Boolean-guarded machine
  `guardedBoolAux`.
- [`AlgorithmTM2.lean`](Papers/arxiv_2104_06547/AlgorithmTM2.lean) — uniform machines `list3SolverAux` and
  `minDegGe6SolverAux`, polynomial absorption (`poly_mul_branchingRoot_pow_le`), and specs.
- [`Main.lean`](Papers/arxiv_2104_06547/Main.lean) — equivalence transport across arbitrary finite vertex types, main
  theorems (`theorem_three_list_coloring`, `theorem_one_list_coloring`,
  `corollary_two_three_coloring`), and concrete benchmarks.

## Formalization Notes

This section records three internal proof-step discrepancies encountered in the compiled LaTeX
source `main.tex` (`arXiv:2104.06547v1`, 2021-04-13) of Nicholas Crawford and Sogol Jahanbekam,
*"3-colorability of graphs with minimum degree at least 6"*. Each discrepancy is repairable without
weakening any statement: all three main results of the paper (**Theorem 1**, **Corollary 2**, and
**Theorem 3**) remain true and are proved unconditionally in `Papers/arxiv_2104_06547/` under
standard Lean axioms. All witness theorems and sharp repairs below live in
`Papers.arxiv_2104_06547` ([`Errata.lean`](Papers/arxiv_2104_06547/Errata.lean), [`Case3Subcase1.lean`](Papers/arxiv_2104_06547/Case3Subcase1.lean),
[`Case4.lean`](Papers/arxiv_2104_06547/Case4.lean), [`SolverBranchDrop.lean`](Papers/arxiv_2104_06547/SolverBranchDrop.lean),
[`SolverCase4.lean`](Papers/arxiv_2104_06547/SolverCase4.lean)) under standard Lean axioms.

---

### 1. Case 3 Subcase 1 (`u'₁ ∈ N(v)`): Branching Inequality Exceeds `1` (`main.tex:312-315`)

- **Source location**: `main.tex:312-315` (`arXiv:2104.06547v1`),
  Section 2, Case 3 Subcase 1.
- **Discrepancy**: When `u'₁` (a size-`3` neighbor of `u₁`) is also a neighbor of `v`, and
  `L(u₁) = L(u₂) = {1, 2}`, the text reduces `u'₁` to a size-`1` list in the first two branches
  (`v ← 1` and `v ← 2`) and states the recurrence bound corresponding to
  $(1.3196)^{-4.5} + (1.3196)^{-4.5} + (1.3196)^{-3} \le 1$.
  However, $(1.3196)^{-4.5} + (1.3196)^{-4.5} + (1.3196)^{-3} \approx 1.00935 > 1$.
- **Disproof theorems** (`Errata.lean`):
  - `Papers.arxiv_2104_06547.erratum_one_rpow_gt_one`:
    `(1 : ℝ) < 2 * (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-3 : ℝ)`.
  - `Papers.arxiv_2104_06547.erratum_one_branch_sum_gt_one` and `erratum_one_not_le_one`:
    refutes the `≤ 1` bound in the unsimplified exponent form
    `(-5 + 0.5 * 1, -5 + 0.5 * 1, -5 + 0.5 * 4)`.
- **Sharp repair**:
  - Because `u'₁` reduces to list size `1` in branches `v ← 1` and `v ← 2`, unit propagation forces
    `u'₁`'s color and removes `u'₁` from the surviving subproblem (and updates its neighbors), or
    in the third branch (`v ← 3`) either `u₂` has degree `1` (`u₂` is removed, giving exponent `-3.5`
    rather than `-3`) or an extra neighbor of `u₂` loses a color.
  - Proved repairs (`Errata.lean`): `erratum_one_repair_lt_one`
    (`2 * 1.3196 ^ (-9/2) + 1.3196 ^ (-7/2) < 1`), `erratum_one_repair_asym_lt_one`
    (`1.3196 ^ (-5) + 1.3196 ^ (-9/2) + 1.3196 ^ (-3) < 1`), and
    `erratum_one_subcase_other_lt_one` (for `{c₁, c₂} ≠ {1, 2}` with exponents `(-4, -4.5, -3.5)`).
  - Full algorithmic realization: `case3_subcase1` (`Case3Subcase1.lean`) and
    `case2_postSimplify_drop` / `postBranchChildren_spec` (`SolverBranchDrop.lean`).

---

### 2. Case 3 Subcase 1 (`u'₁ ∉ N(v)`, `deg(u₂) ≥ 2`): Twin-Bridge Obstruction (`main.tex:304-305`)

- **Source location**: `main.tex:304-305` (`arXiv:2104.06547v1`),
  Section 2, Case 3 Subcase 1.
- **Discrepancy**: When `L(u₁) = L(u₂) = {1, 2}`, `deg(u₂) ≥ 2`, and `u'₁ ∉ N(v)`, the text
  writes `G₁ = G₂ = G - {v, u₁, u₂}` and `G₃ = G - {v}` and claims an exponent drop of
  `(n₃ - 6 + 0.5(n₂ + 2), n₃ - 6 + 0.5(n₂ + 3), n₃ - 5 + 0.5(n₂ + 4))`, i.e., integer `2 n₃ + n₂`
  drops `(10, 9, 6)`. However, if `u₂` is a false twin of `u₁` sharing only `{v, u'₁}` as
  neighbors (`N(u₁) = N(u₂) = {v, u'₁}`), then `u'₁` already drops from size `3` to size `2` via
  `u₁`, so `u₂` forces no additional vertex off size `3` or `2`. The resulting measure drops are
  `(9, 9, 6)`, whose `1.3196` branching sum exceeds `1`.
- **Non-vacuous counterexample & disproof theorems** (`Errata.lean`):
  - `Papers.arxiv_2104_06547.twinBridgeCounterGraph` and `twinBridgeCounterList`: explicit
    connected, `L`-colorable `11`-vertex graph (`connected_twinBridgeCounterGraph`,
    `hasListColoring_twinBridgeCounterGraph`) satisfying `HasLowDegreeListTwoCondition` everywhere
    (`twinBridgeCounterGraph_hasLowDegreeCondition`, `twinBridgeCounterGraph_hasRelaxedCondition`)
    and realizing `N(5) = N(6) = {0, 7}` (`twinBridgeCounterGraph_isTwinBridge`).
  - `Papers.arxiv_2104_06547.twinBridgeCounterGraph_branch_drops_9_9_6` and
    `twinBridgeCounterGraph_branch_rpow_gt`: proves exact initial measure `17`, branch drops
    `(9, 9, 6)` (refuting drop `≥ 10` in branch `1`), and strictly greater `1.3196` branching
    sum across `G₁, G₂, G₃`.
- **Sharp repair**:
  - When `u₂` has any neighbor `w ∉ {v, u₁, u₂, u'₁}` with `1 ∈ L(w)`,
    `case3_subcase1_nonTwin_drop_ten` (`Errata.lean`) proves the `(10, 9, 6)` drop.
  - When a twin bridge occurs, it can be resolved either locally in branch `G₃` when `u'₁` has
    high slack (`twinBridgeCounterGraph_r3_repair` via Rule `R3`
    `erase_of_subNeighbors_eq_singleton_high_slack`, yielding drops `(9, 9, 8)`), or globally by
    skipping twin-bridge vertices `IsTwinBridgeVertex` during Case 3 (`isTwinBridgeBool` in
    `SolverDispatch.lean`) and pre-seeding disjoint twin-bridge partner pairs into `X₀ ⊆ A` at the
    start of Case 4 (`exists_twinBridge_seed` in `Case4.lean`, `twinSeedFin` in `SolverCase4.lean`),
    keeping `2 * |X₁| ≤ |Y₁|`.

---

### 3. Case 4: Inverted Bipartite Degree Inequality and Branch Count (`main.tex:513, 524, 530`)

- **Source location**: `main.tex:513, 524, 530` (`arXiv:2104.06547v1`),
  Section 2, Case 4.
- **Discrepancy**: Every vertex in `X₂` has at most `1` neighbor in `Y₂`, and every vertex in
  `Y₂` has at least `3` neighbors in `X₂`, yet line `513` (and line `530`) prints the inverted
  inequality $y_2 \le 3 x_2$ instead of $3 y_2 \le x_2$. Under $y_2 \le 3 x_2$ alone, the
  claimed inequality $2^{y_2} \le 1.3196^{y_2 + 0.5 x_2}$ on line `530` fails. Additionally, line
  `524` writes `2^{x_1 + x_2}` smaller subproblems once before correctly writing `2^{x_1 + y_2}`
  later in the same paragraph.
- **Disproof theorems** (`Errata.lean`):
  - `Papers.arxiv_2104_06547.erratum_three_counterexample`: witnesses `(y₂, x₂) = (4, 3)`
    satisfying `4 ≤ 3 * 3`, violating `3 * 4 ≤ 3`, and satisfying `1.3196 ^ (4 + 0.5 * 3) < 2 ^ 4`.
  - `Papers.arxiv_2104_06547.erratum_three_branch_count_witness`: explicit `K_{1,3}` partition
    (`y₂ = 1, x₂ = 3, x₁ = 0`) showing `2 ^ (x₁ + y₂) < 2 ^ (x₁ + x₂)`.
- **Sharp repair**:
  - Double counting edges between `X₂` and `Y₂` yields `3 * y₂ ≤ x₂`
    (`erratum_three_bipartite_degree_repair` in `Errata.lean`, used in `case4_exists_partition` in
    `Case4.lean`).
  - Combining `3 * y₂ ≤ x₂` with `2 ≤ 1.3196 ^ (5 / 2)` (`two_le_13196_rpow_five_halves`) yields
    `2 ^ y₂ ≤ 1.3196 ^ (y₂ + 0.5 * x₂)` (`erratum_three_repair_bound`), alongside `2 ^ x₁ ≤
    1.3196 ^ (y₁ + 0.5 * x₁)` from `2 * x₁ ≤ y₁` (`case4_first_part_bound`), so the `2 ^ (x₁ + y₂)`
    list-size-`≤ 2` subproblems (`case4_reduction`, `SolverMask.lean`) strictly satisfy the
    branching bound.
