# Partisan Combinatorial Game of Edge and Vertex Removal on Graphs (`arXiv:2101.01630`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Wheel graph indexing**: Following the source paper (where deleting the center vertex of $W_n$ yields $C_n$, or $P_n$ after a rim-edge deletion), `SimpleGraph.wheelGraph n` is the `(n + 1)`-vertex wheel consisting of hub `none` adjacent to the `n`-cycle `cycleGraph n`.
- **Dyadic rationals**: Dyadic rational game values $q / 2^j$ ($q \in \mathbb{Z}$, $j \in \mathbb{N}$) are expressed canonically in `SetTheory.Game` as `q • Game.powHalf j`.
- **Benign source typography**: In the source TeX file, `t:Paths` (line 325) writes $P_{m \ge 3}$ where first-player Left wins on $P_m$ hold for all $m \ge 3$; the label `t:FL:Completes` appears twice (Section 3.2 line 432 and Section 3.3 line 635), corresponding to `forbiddenLeaf_completeGraph_leftAlwaysWins` and `mutualFailures_completeGraph_leftAlwaysWins`; and the induction hypothesis in `t:MF:AWofPn` (line 554) prints `n` in place of `k`. None affect the validity of the theorems (`## Formalization Notes` is `None.`).

## Source & Attribution

- **Title**: *Partisan Combinatorial Game of Edge and Vertex Removal on Graphs*
- **Author(s)**: Nathan Shank, Devon Vukovich
- **Copyright**: Copyright © 2021 Nathan Shank, Devon Vukovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01630 (`arXiv:2101.01630`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, corollaries, examples, tables, and theorems in the compiled LaTeX source of Nathan Shank and Devon Vukovich, *"Partisan Combinatorial Game of Edge and Vertex Removal on Graphs"* (`arXiv:2101.01630v1`, submitted 2021-01-05; `Edge_and_Vertex_Removal_Shank_Vukovich_Sept_2020.tex`, zero figures). All proofs are complete with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture axioms.

## Module Structure

### Game-Theoretic Infrastructure (`PaperLib/SetTheory/Game/`)

- `PaperLib/SetTheory/Game/RemoteStar.lean`: All-small pre-games and games (`SetTheory.PGame.IsAllSmall`, `SetTheory.Game.IsAllSmall`), short quotient games (`SetTheory.Game.IsShort`), same-outcome relation (`SameOutcome`), remote-star (`★ = Game.nim m` for sufficiently large `m`) comparisons (`FarStarGT`, `FarStarLT`, `FarStarFuzzy`), additivity and minimality of `up`, and Conway's Fundamental Theorem of Far-Star Equivalence (`FarStarEquiv`, `farStarEquiv_iff_down_lt_sub_lt_up`, `\ref{d:BG:FarStarEquiv}`, `\ref{t:BG:UsefulEquiv}`).
- `PaperLib/SetTheory/Game/AtomicWeight.lean`: Integer atomic weights (`HasIntAtomicWeight`, `atomicWeight`), uniqueness and additivity (`\ref{d:BG:AtomicWeight}`, `\ref{t:BG:AtomicAdd}`), the Far-Star Criterion (`\ref{t:BG:AtomicStar}`), Conway's Two Ahead Rule with sharpness counterexamples (`\ref{t:BG:TwoAhead}`), and the integer-valued Atomic Weight Calculus (`HasIntAtomicWeight.of_ofLists_int`, `\ref{t:BG:AtomicCalc}`).
- Upstream carriers reused: `PaperLib.SetTheory.Game.Infinitesimal` (`Game.powHalf`, `Game.up`, `Game.down`, `Game.ofLists`, `Game.nim`), `PaperLib.Combinatorics.FailedZeroForcing.Products` (`SimpleGraph.wheelGraph`), and Mathlib's `SimpleGraph`, `SetTheory.PGame`, and `SetTheory.Game`.

### Paper Modules (`Papers/arxiv_2101_01630/`)

All paper-specific declarations live inside `namespace Papers.arxiv_2101_01630`:

- `Papers/arxiv_2101_01630.lean`: Top-level entry module exporting all five paper submodules.
- `Papers/arxiv_2101_01630/GraphDeletionGame.lean`: Vertex/edge deletion (`deleteVertex`, `deleteEdge`), legality predicates (`ClassicLeftLegal`, `ClassicRightLegal`, `ForbiddenLeafLeftLegal`, `ForbiddenLeafRightLegal`, `MutualFailuresLeftLegal`, `MutualFailuresRightLegal`), well-founded game constructors (`classicGame`, `forbiddenLeafGame`, `mutualFailuresGame`), bias propositions (`p:Cl:LeftBias`, `p:FL:RightBias`), graph-isomorphism invariance (`≃g`), disjoint-sum decompositions (`⊕g`), option-list criteria, and winning predicates (`LeftAlwaysWins`, `RightAlwaysWins`).
- `Papers/arxiv_2101_01630/GraphIsoLemmas.lean`: Deletion graph isomorphisms, legal-move characterizations, and base evaluations (`P_2..P_5`, `K_1..K_3`) for paths, cycles, wheels, `fan3`, and complete graphs.
- `Papers/arxiv_2101_01630/ClassicVariant.lean`: Section 3.1 Mixed Deletion Game (Classic Variant).
- `Papers/arxiv_2101_01630/ForbiddenLeafVariant.lean`: Section 3.2 Forbidden Leaf Variant.
- `Papers/arxiv_2101_01630/MutualFailuresVariant.lean`: Section 3.3 Mutual Failures Variant.

## Source Correspondence Summary

| Source label | Topic | Lean declaration(s) |
|:--- |:--- |:--- |
| `d:BG:FarStarEquiv`, `t:BG:UsefulEquiv` | Far-star equivalence & criterion | `SetTheory.Game.FarStarEquiv`, `SetTheory.Game.farStarEquiv_iff_down_lt_sub_lt_up` |
| `d:BG:AtomicWeight`, `t:BG:AtomicAdd` | Integer atomic weight & additivity | `SetTheory.Game.HasIntAtomicWeight`, `SetTheory.Game.HasIntAtomicWeight.add`, `SetTheory.Game.atomicWeight_add` |
| `t:BG:TwoAhead`, `t:BG:AtomicStar` | Two Ahead Rule & far-star criterion | `SetTheory.Game.HasIntAtomicWeight.two_le_pos` (etc.), `SetTheory.Game.HasIntAtomicWeight.farStarGT_iff` |
| `t:BG:AtomicCalc` | Atomic Weight Calculus (integer case) | `SetTheory.Game.HasIntAtomicWeight.of_ofLists_int` |
| `d:Cl:BaseRules`, `p:Cl:LeftBias` | Classic rules & Left bias | `classicGame`, `exists_classicLeftLegal_of_classicRightLegal` |
| `c:Cl:NoNegInt` | No negative integer/dyadic paths | `classicGame_neg_powHalf_lt`, `classicGame_pathGraph_ne_neg_int`, `classicGame_pathGraph_ne_neg_dyadic`, `classicGame_pathGraph_add_one_pos` |
| `t:Paths`, `t:Cl:Cycles`, `t:Cl:Wheels`, `t:Cl:Completes` | Classic Left wins (`P_n`, `C_n`, `W_n`, `K_n`) | `classic_pathGraph_leftAlwaysWins` (`5 ≤ n`), `classic_cycleGraph_leftAlwaysWins`, `classic_wheelGraph_leftAlwaysWins` (`3 ≤ n, n ≠ 5`), `classic_completeGraph_leftAlwaysWins` (`3 ≤ n`) |
| `d:FL:FLRules`, `p:FL:RightBias` | Forbidden Leaf rules & Right bias | `forbiddenLeafGame`, `exists_forbiddenLeafRightLegal_of_forbiddenLeafLeftLegal`, `forbiddenLeafGame_lt_powHalf` |
| `c:FL:NoPosInt` | No positive integer/dyadic paths | `forbiddenLeafGame_pathGraph_ne_pos_int`, `forbiddenLeafGame_pathGraph_ne_pos_dyadic`, `forbiddenLeafGame_neg_one_add_lt_zero` |
| `t:FL:Paths`, `t:FL:Cycles`, `t:FL:Completes` (L432) | Forbidden Leaf outcomes (`P_n`, `C_n`, `K_n`) | `forbiddenLeaf_pathGraph_rightAlwaysWins`, `forbiddenLeaf_cycleGraph_rightAlwaysWins` (`8 ≤ n, n ≠ 11`), `forbiddenLeaf_completeGraph_leftAlwaysWins` (`5 ≤ n`) |
| `d:MF:MFRules` | Mutual Failures rules & all-small | `mutualFailuresGame`, `instIsAllSmallMutualFailuresGame`, `instIsShortMutualFailuresGame` |
| `ex:MF:BaseCases`, `table:BaseCases` | Base evaluations `P_2..P_{12}` | `mutualFailures_pathGraph_five_add_star`, `mutualFailuresGame_pathGraph_six_eq_ofLists`, `mutualFailuresGame_pathGraph_seven`, `mutualFailures_pathGraph_table_baseCases` |
| `t:MF:FarStarCompare`, `t:MF:AWofPn` | `P_n > ★` & `AW(P_n) = ⌈n/4⌉ - 1` | `mutualFailures_pathGraph_add_nim_pos`, `mutualFailures_pathGraph_farStarGT`, `mutualFailures_pathGraph_hasIntAtomicWeight`, `mutualFailures_pathGraph_atomicWeight` |
| `t:MF:Paths`, `t:MF:Cycles`, `t:MF:Wheels`, `t:FL:Completes` (L635) | Mutual Failures Left wins (`P_n`, `C_n`, `W_n`, `K_n`) | `mutualFailures_pathGraph_leftAlwaysWins` (`n ≥ 9`), `mutualFailures_cycleGraph_leftAlwaysWins`, `mutualFailures_wheelGraph_leftAlwaysWins` (`n ≥ 10`), `mutualFailures_completeGraph_leftAlwaysWins` (`n ≥ 5`) |
