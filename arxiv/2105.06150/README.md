# An Algorithm for Limited Visibility Graph Searching (`arXiv:2105.06150`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, information-graph reduction, shortest-path
searching algorithm, and analytical/example results of *An Algorithm for Limited Visibility Graph
Searching* by Ath. Kehagias and A. C. Papazoglou (`arXiv:2105.06150`).

## Source & Attribution

- **Title**: *An Algorithm for Limited Visibility Graph Searching*
- **Author(s)**: Ath. Kehagias, A. C. Papazoglou
- **Copyright**: Copyright © 2021 Ath. Kehagias, A. C. Papazoglou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06150 (`arXiv:2105.06150v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream libraries without duplicating existing
carriers or algorithms:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.edist` (avoiding disconnected `dist = 0` totalization),
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.induce`, `SimpleGraph.pathGraph`, box product
  `SimpleGraph.boxProd` (`□`), `Matrix`, `ENat` (`ℕ∞`), and `Fintype` / `Nat.card`.
- **TauCeti**: `TauCeti.Digraph` (`Digraph.AdjHom`) and `TauCeti.ArrowWalk` for directed walks
  and shortest-path reductions on the state and information graphs.
- **CslibFrontier**: `Cslib.Algorithms.Dijkstra.ListInstance`,
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra`, `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`,
  and `Cslib.Algorithms.Lean.Dijkstra.sum_rate_dijkstra_le` powering `lvgsAlgorithm` and its
  verified soundness, optimality, and operation-count theorems.
- **PaperLib**: `PaperLib.SimpleGraph.closedNhdFinset` (from
  `PaperLib.Combinatorics.SimpleGraph.ZeroVisibilitySearch`) bridged to `IsLegalMove`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2105_06150` and are exported through
`Papers/arxiv_2105_06150.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Sections 2–3 definitions: `distanceVisibility`, `SearchState`, `starMul`, `starVecMul`, `starPowNat`, modified adjacency matrices, finite/infinite-speed & concurrent dynamics, schedules, and Problems 1–2 (`IsClearable`, `minClearingSteps`, `minClearingMoves`). |
| `StarMul.lean` | Algebraic laws of `*`-multiplication, walk characterization of `reflModAdjMatrix`, speed `s = |V|` vs. `∞` equivalence, exact `|Z| = |V|^K · 2^|V| + 1` cardinalities (`897`, `10241`, `49153`, `20971521`), `K = 1` strict-vs-non-strict equivalence, and formalization-note counterexamples. |
| `InfoGraph.lean` | Invisible connected components (`InvisibleComp`), information state space (`InfoState`), exact bisimulation (`decodeInfoState`), `ArrowWalk` shortest-path reduction (`minClearingSteps_eq_iInf_infoWalk`), and strict state-space compression (`|V_I| ≤ |Z|`, `<` under nonempty visibility). |
| `Algorithm.lean` | LVGS algorithm (`lvgsAlgorithm`) via `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on `lvgsListInstance`, proving soundness (`lvgsAlgorithm_sound`), completeness (`lvgsAlgorithm_isSome_iff`, `lvgsAlgorithm_eq_none_iff`), optimality (`lvgsAlgorithm_optimal`, `lvgsAlgorithm_optimal_strict_one`), and operation-count bound (`lvgsAlgorithm_dijkstra_opCount_le`). |
| `PathsGrids.lean` | Section 4.1 paths (`pathGraph_minClearingMoves`, `pathGraph_minConcurrentClearingMoves`, `pathGraph_lvgsAlgorithm_cost`) and Section 4.3 grids (`gridGraph_edist`, `gridGraph_minClearingMoves_zero`, `gridGraph_two_two_L1_sequential`, `gridGraph_two_two_L1_concurrent_not_clearable`). |
| `Trees.lean` | General 3-branch obstruction (`not_isClearable_of_three_branches`), complete binary trees (`completeBinaryTree`, `cbtDist`, `completeBinaryTree_edist`), `0`-move clearing (`D ≤ L`), Table 3 values for `(D, L) = (3, 2), (3, 1), (4, 1)`, and the `2^16 = 65,536` root blowup for `(D, L) = (4, 3)`. |
| `Examples.lean` | Examples 3.1, 3.2, and 3.3 (`example31_visMatrix_eq`, `example31_table1_clears`, `example31_minClearingMoves`, `example31_infoState_card`, `example32_table2_clears`), plus joint non-vacuity witness `nonvacuity_lvgsAlgorithm_example31`. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2105_06150.*`) |
| :--- | :--- |
| §2–3.1 Graph, distance-`L` visibility (`B`), positions, contamination (`main.tex:228–428`) | `distanceVisibility`, `PositionVec`, `ExtPositionVec`, `ContaminationVec`, `ControlVec`, `visibleSet`, `SearchState`, `SearchState.IsClear`, `clearStates`, `dirtyStates` |
| §3.1 Move legality (`` & Alg. line 923, `main.tex:441, 923`) | `IsLegalMove`, `IsStrictLegalMove`, `isLegalMove_placed_iff_mem_closedNhdFinset` |
| §3.1–3.2 `*`-product & modified adjacency matrix (``, `main.tex:472–495`) | `starMul`, `starVecMul`, `starPowNat`, `literalModAdjMatrix`, `visModAdjMatrix`, `reflModAdjMatrix`, `starMul_assoc`, `starVecMul_starMul` |
| §3.2 Contamination dynamics (``, ``, `main.tex:504–511`) & `s = |V|` equivalence (`main.tex:462–463`) | `evolveDirtySpeed`, `evolveDirtyInf`, `evolveDirtyConcurrent`, `starPowNat_reflModAdjMatrix_succ_eq_one_iff`, `evolveDirtySpeed_eq_evolveDirtyInf`, `isSpeedClearingSchedule_card_iff` |
| §3.2 Problems 1 & 2 (`main.tex:518–534`) | `IsClearingSchedule`, `IsClearable`, `minClearingSteps`, `minClearingMoves`, `minStrictClearingSteps_one_eq_minClearingSteps` |
| §3.2–3.3 State space sizes `|Z| = |V|^K · 2^|V| + 1` (`main.tex:544–547, 832–840`) | `card_searchState`, `card_searchState_fin7` (`897`), `card_searchState_fin10` (`10241`), `card_searchState_fin12` (`49153`), `card_searchState_fin20` (`20971521`) |
| §3.3 Information states & graph `G_I` (`main.tex:565–592, 807–871`) | `InvisibleComp`, `InfoState`, `decodeInfoState`, `infoStep`, `infoDigraph`, `decodeInfoState_infoStep`, `isInfoClearingSchedule_iff_isClearingSchedule`, `minClearingSteps_eq_iInf_infoWalk`, `card_placed_infoState`, `card_infoState_le_card_searchState`, `card_infoState_lt_card_searchState` |
| §3.3 Example 3.1 (``, Table 1, `main.tex:594–667`) & Example 3.3 (``, `main.tex:824–834`) | `example31VisMatrix`, `example31_visMatrix_eq`, `example31_table1_clears`, `example31_minClearingMoves`, `example31_infoState_card` (`36` placed / `37` total) |
| §3.3 Example 3.2 (``, Table 2, `main.tex:707–802`) | `example32Graph`, `example32VisMatrix`, `example32_table2_clears` |
| §3.4 LVGS Algorithm (`main.tex:917–938`) | `lvgsListInstance`, `lvgsAlgorithm`, `lvgsAlgorithm_sound`, `lvgsAlgorithm_isSome_iff`, `lvgsAlgorithm_eq_none_iff`, `lvgsAlgorithm_optimal`, `lvgsAlgorithm_optimal_strict_one`, `lvgsAlgorithm_dijkstra_opCount_le`, `nonvacuity_lvgsAlgorithm_example31` |
| §4.1 Paths (`T_min = max(N - (2L + 1), 0)`, `main.tex:954–975`) | `pathGraph_edist`, `pathGraph_minClearingMoves`, `pathGraph_minConcurrentClearingMoves`, `pathGraph_lvgsAlgorithm_cost` |
| §4.2 Complete binary trees & Table 3 (`main.tex:979–1030`) | `not_isClearable_of_three_branches`, `completeBinaryTree`, `completeBinaryTree_edist`, `completeBinaryTree_minClearingMoves_zero`, `completeBinaryTree3_L2_minClearingMoves` (`2`), `completeBinaryTree3_L1_minClearingMoves` (`8`), `completeBinaryTree4_L1_not_clearable` (`∞`), `completeBinaryTree4_L3_root_invisibleComp_card` (`16` components, `2^16 = 65536`) |
| §4.3 Grids & Table 4 (`main.tex:1032–1077`) | `gridGraph`, `gridGraph_edist`, `gridGraph_minClearingMoves_zero`, `gridGraph_two_two_L1_sequential` (`1`), `gridGraph_two_two_L1_concurrent_not_clearable` (`∞`) |

## Formalization Notes

During formalization of `arXiv:2105.06150` (`main.tex`), we noted
and resolved the following modeling subtleties and typographical discrepancies in the source text:

1. **Modified adjacency matrix `\overline{A}(u)` (``, `main.tex:475–492`)**:
   The prose at `main.tex:475–481` defines `\overline{A}(u)` by removing every vertex in the
   searchers' visibility region (`B_{u_k, y} = 1`), whereas the displayed formula at
   `main.tex:491–492` writes `x ∈ N[u_k]` or `y ∈ N[u_k]`, which agrees with general visibility `B`
   only for distance-`1` visibility (`L = 1`). We formalize both definitions
   (`literalModAdjMatrix` and `visModAdjMatrix`) and prove they differ already on the 3-vertex
   path `P_3` with `L = 0` (`counterexample_literalModAdjMatrix_ne_visModAdjMatrix` in
   `StarMul.lean`).
2. **Self-loops in `\overline{A}(u)` for Eq. `` (``, `main.tex:508–509`)**:
   Because the simple-graph adjacency matrix `A` has zero diagonal (`main.tex:229, 256–263`), a
   loopless `\overline{A}(u)` clears isolated invisible vertices in a single step under
   `d(t) * \overline{A}(u)^{*s}` and depends on walk-length parity rather than reachability. We
   verify this discrepancy on the 3-vertex path `P_3` with `L = 0`
   (`counterexample_loopless_eq0303_clears_isolated_invisible` in `StarMul.lean`). Adding
   self-loops on invisible vertices (`reflModAdjMatrix`, matching the paper's subsequent
   connected-component dynamics in Section 3.3) repairs Eq. `` and yields exact
   equivalence between speed `s = |V|` and infinite speed
   (`evolveDirtySpeed_eq_evolveDirtyInf`, `isSpeedClearingSchedule_card_iff`).
3. **Transition function codomain typo (`main.tex:811–812`)**:
   `main.tex:811–812` writes `F : \widehat{Z}_C × V → \widehat{Z}_C` in place of
   `F : \widehat{Z} × V → \widehat{Z}`; our `infoStep` uses the full information state space
   `InfoState G B K`.
4. **Move legality and initial placement (``, `main.tex:441` vs. LVGS Algorithm, `main.tex:917–938`)**:
   Eq. `` writes `{x_k(t), u_k(t)} ∈ E` (strict edge moves, without covering the
   initial placement from `λ`), whereas the LVGS Algorithm (`main.tex:923`) uses closed
   neighborhoods `j ∈ N[i]` (`IsLegalMove`) and treats initial placement from `init = (λ, [1])`
   implicitly when calling Dijkstra from `u = (λ, [1])` (`main.tex:930–935`). We formalize both
   `IsLegalMove` and `IsStrictLegalMove`, include the initial placement edges explicitly in
   `infoDigraph`, return `none` (`∞`) when no clear state is reachable, and prove that for `K = 1`
   both move conventions yield the exact same optimal clearing length
   (`minStrictClearingSteps_one_eq_minClearingSteps`, `lvgsAlgorithm_optimal_strict_one`).
5. **Step-count vs. move-count convention (Section 3 vs. Section 4)**:
   Problems 1–2 (`main.tex:518–534`) count total control steps `T` including initial placement
   (`minClearingSteps`), whereas Section 4 (`main.tex:954–1077`, paths `max(N - (2L + 1), 0)`,
   Tables 3–4) reports the number of movement steps after initial placement `T - 1`
   (`minClearingMoves`). We formalize both and link them explicitly
   (`minClearingSteps_eq_minClearingMoves_add_one`).
6. **Sequential vs. concurrent movement rules (`main.tex:882–887`, Table 4 `main.tex:1049`)**:
   Section 3 formalizes sequential movement (searcher moves first, then target spreads in
   `G \ Vis(u)`), while footnote `main.tex:882–887` and Table 4 also discuss concurrent movement
   (target may traverse `G \ (Vis(x) ∩ Vis(u))` during a move). We formalize both
   (`evolveDirtyInf` and `evolveDirtyConcurrent`) and prove the exact separation on the `2 × 2`
   grid with `L = 1`: sequential dynamics clear in `1` move (`gridGraph_two_two_L1_sequential`),
   while concurrent dynamics are unclearable (`gridGraph_two_two_L1_concurrent_not_clearable`),
   matching Table 4.
7. **Unbundled figure files and minor typographical notes in Examples 3.2–3.3**:
   The six figure files referenced in `main.tex` (`fig0401*.pdf`, `IGTree*.png`) are not bundled in
   the staged TeX source; for Example 3.2, `example32Graph` is reconstructed directly from the
   verbatim visibility matrix `B` (`main.tex:717–733`) and all seven Table 2 component partitions
   (`main.tex:768–795`). Note also minor typographical slips in `main.tex`: entry `B_{8,4} = 0` vs.
   `B_{4,8} = 1` (`main.tex:723, 727`, faithfully preserved in `example32VisMatrix`), `{11, 2}` for
   `{11, 12}` in Table 2 row 3 (`main.tex:779`), and `|V| · 2^{|V|} = 12 · 2^{12} + 1 = 49,153` in
   Example 3.3 (`main.tex:839`, omitting `+ 1` on the left-hand side; exact formula proved in
   `card_searchState_fin12`).
