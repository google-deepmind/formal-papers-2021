# Digraphs with Exactly One Eulerian Tour (`arXiv:2104.10734v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Luz Grisales, Antoine Labelle, Rodrigo Posada, and Stoyan Dimitrov,
*Digraphs with exactly one Eulerian tour* (`arXiv:2104.10734v3`, submitted 2021-04-21), proving
both combinatorial bijections for $|A_n| = \frac{1}{2}(n - 1)! C_n$ (`2 ≤ n`) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Digraphs with exactly one Eulerian tour*
- **Author(s)**: Luz Grisales, Antoine Labelle, Rodrigo Posada, Stoyan Dimitrov
- **Copyright**: Copyright © 2021 Luz Grisales, Antoine Labelle, Rodrigo Posada, Stoyan Dimitrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10734 (`arXiv:2104.10734v3`, 2021-04-21); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Boundary clarifications**: Two minor source-statement discrepancies documented with compiling
  counterexamples in [Formalization Notes](#formalization-notes) are cleanly resolved in the formalized theorems:
  (1) requiring `r ≥ 2` children at root `0` in Rule (2) of the tree-to-digraph map `g`, and
  (2) adding the explicit lower bound `2 ≤ n` in Theorem 1 (`th:main`) and the `B_n^*` bijection.

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2104_10734`)

- [`Papers/arxiv-2104.10734.lean`](Papers/arxiv_2104_10734/) — Root module re-exporting all five
  paper modules.
- [`Section1.lean`](Papers/arxiv_2104_10734/Section1.lean) — Class `A n` of loopless unique-Eulerian-tour digraphs on
  `Fin n` (called *Eulerian digraphs* in Definition 2), small-`n` boundaries (`card_A_zero`,
  `card_A_one`, `two_mul_card_A_one_ne`), explicit `|A_3| = 5` enumeration (`card_A_three`), BEST
  theorem instantiation (`best_theorem`), Corollary 1 (`mem_A_iff_BEST`), simple oriented cycles on
  `Cycle V` (`IsSimpleCycle`, `CycleHasArc`), Lemma 1 (`lemma_1`), and Corollary 2 (`corr_lem1`).
- [`PlaneTreeDefs.lean`](Papers/arxiv_2104_10734/PlaneTreeDefs.lean) — Plane tree classes `U_n` (`UnlabeledPlaneTree`),
  `L_n` (`LabeledPlaneTree`, `card_labeledPlaneTree`), and `L'_n` (`LabeledPlaneTreeWithTwo`),
  the involution `f` (`flipRootSubtrees`, `two_mul_card_labeledPlaneTreeWithTwo`), the map `g`
  (`treeToDigraph`), the literal Rule (2) variant (`treeToDigraphLiteral`,
  `not_isLoopless_treeToDigraphLiteral_twoVertexChain`), and degree/cycle properties.
- [`TreeStraight.lean`](Papers/arxiv_2104_10734/TreeStraight.lean) — Subtree-vertex separation (`subtreeVerts`), unique
  simple directed paths (`existsUnique_isDirectedPathFromTo_treeToDigraph`), spanning
  in-arborescence count `1`, active-subtree cycle characterization (`isDirectedCycle_treeToDigraph_iff`),
  root-cycle disjointness of the `0 → 1` path (`isDirectedPathFromTo_zero_one_disjoint_rootCycle`),
  and `lemma_straight`.
- [`TreeBijection.lean`](Papers/arxiv_2104_10734/TreeBijection.lean) — Canonical cycle traversal (`cycleFrom`),
  cycle-gateway decomposition (`existsUnique_cycleGateway`, `cycleBranch`), recursive `buildSubtree`
  and inverse map `digraphToTree`, `lemma_inverse`, bijection
  `equivLabeledPlaneTreeWithTwoToA : LabeledPlaneTreeWithTwo n ≃ A n`, the Section 2 proof of
  Theorem 1 (`two_mul_card_A_eq_of_trees`, `card_A_eq_div_two_of_trees`,
  `card_A_cast_rat_eq_of_trees`), and the concrete `n = 2` witness (`treeToDigraph_twoVertexChain`).
- [`ParenthesesBijection.lean`](Papers/arxiv_2104_10734/ParenthesesBijection.lean) — Classes `B n` and `BStar n`,
  `card_BStar`, bijection `equivBToA : B n ≃ A n`, `n = 1` disproof `card_BStar_one_ne`,
  forward/backward maps `bStarToDyck` / `dyckToBStar`, bijection
  `equivBStarLabeledDyckWord : BStar n ≃ LabeledDyckWord (Fin n)` for `2 ≤ n`, the Section 3
  proof of Theorem 1 (`two_mul_card_A_eq_of_parentheses`, `card_A_eq_div_two_of_parentheses`,
  `card_A_cast_rat_eq_of_parentheses`), and the `fig:par_example` witness (`parExampleBStar`).

### Supporting `PaperLib` Modules

- [`InArborescence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/InArborescence.lean) — Spanning
  in-arborescences (`Digraph.IsInArborescence`, `Digraph.spanningInArborescenceCount`) and
  `Digraph.forall_spanningInArborescenceCount_eq_one_iff_unique_path`.
- [`BestTheorem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/BestTheorem.lean) — The BEST theorem
  (`Digraph.eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod`) and unique-tour
  characterization `Digraph.hasUniqueEulerianTour_iff`.
- [`PlaneTree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/PlaneTree.lean) — Rooted plane
  trees `Order.RoseTree α`, `PaperLib.Order.RoseTree.preorder`, `PaperLib.Order.RoseTree.shape`,
  `PaperLib.Order.RoseTree.equivShapeProdPreorder`, and Catalan enumeration
  `PaperLib.Order.RoseTree.card_unit_size_succ`.
- [`LabeledDyckWord.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/LabeledDyckWord.lean) —
  Valid labeled Dyck words `LabeledDyckWord α`, nesting dichotomy, and factorial–Catalan
  enumeration `LabeledDyckWord.card_labeledDyckWord`.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2104_10734`) | Module |
| :--- | :--- | :--- |
| Definition of $A_n$ (`L81`), $\|A_3\| = 5$ (`fig:A3`) | `A`, `card_A_three` | `Section1` |
| Theorem `th:BEST` (`L170`) | `best_theorem` | `Section1` |
| Corollary 1 `corr:BEST` (`L176`) | `mem_A_iff_BEST` | `Section1` |
| Lemma 1 `lemma:1` (`L186`) | `lemma_1` | `Section1` |
| Corollary 2 `corr:lem1` (`L249`) | `corr_lem1` | `Section1` |
| $U_n$, $L_n$, $L'_n$ (`L258`) | `UnlabeledPlaneTree`, `LabeledPlaneTree`, `LabeledPlaneTreeWithTwo` | `PlaneTreeDefs` |
| Involution $f$ (`L262`, `L311`) | `flipRootSubtrees`, `two_mul_card_labeledPlaneTreeWithTwo` | `PlaneTreeDefs` |
| Map $g$ (`L313`) | `treeToDigraph` | `PlaneTreeDefs` |
| Lemma `lemma:straight` (`L374`) | `lemma_straight` | `TreeStraight` |
| `build-subtree` & Lemma `lemma:inverse` (`L389`) | `buildSubtree`, `digraphToTree`, `lemma_inverse`, `equivLabeledPlaneTreeWithTwoToA` | `TreeBijection` |
| Theorem 1 `th:main` via Section 2 (`L80`, `L450`) | `two_mul_card_A_eq_of_trees`, `card_A_cast_rat_eq_of_trees` | `TreeBijection` |
| $B_n$, $B_n^*$, Lemma $\|B_n\| = \|A_n\|$ (`L458`) | `B`, `BStar`, `equivBToA`, `card_B_eq_card_A` | `ParenthesesBijection` |
| Theorem `B_n^* ≃` labeled parentheses (`L469`) | `equivBStarLabeledDyckWord` | `ParenthesesBijection` |
| Example `fig:par_example` (`L494`) | `parExampleBStar`, `toList_bStarToDyck_parExampleBStar` | `ParenthesesBijection` |
| Theorem 1 `th:main` via Section 3 (`L467`) | `two_mul_card_A_eq_of_parentheses`, `card_A_cast_rat_eq_of_parentheses` | `ParenthesesBijection` |

## Formalization Notes

Notes on two minor boundary discrepancies identified when formalizing Luz Grisales, Antoine
Labelle, Rodrigo Posada, and Stoyan Dimitrov, *Digraphs with exactly one Eulerian tour*,
`arXiv:2104.10734v3` (`main.tex`, submitted 2021-04-21). Both are
resolved cleanly in the formalized statements, with compiling counterexamples to the unguarded
literal text.

### 1. Missing `r ≥ 2` Condition in Rule (2) of `g : L'_n → A_n`

- **Compiled source location**: `main.tex`, Section 2, Definition of
  `g` (lines 313–320, Rule (2) at line 317) and Lemma `lemma:straight` (lines 374–377).
- **Literal statement**: For a tree `T ∈ L'_n` and a vertex `x` of `T` with `r` children, Rule (2)
  reads *"If $x = 0$, then $(T_{(x,r)}, T_{(x,1)}) \in E(D')$"*, without requiring `r ≥ 2`.
- **Discrepancy**: Whenever the root `0` of `T ∈ L'_n` has a single child (`r = 1`, namely `1 =
  T_{(0,1)}`), literal Rule (2) emits the self-loop `(1, 1)`. This happens for the unique tree in
  `L'_2` (`0 - 1 - 2`) and for four of the five trees in `L'_3`. Consequently, the literal digraph
  is not loopless and does not lie in `A_n`, violating `lemma:straight`.
- **Compiling counterexample**:
  In [`PlaneTreeDefs.lean`](Papers/arxiv_2104_10734/PlaneTreeDefs.lean), `twoVertexChain : LabeledPlaneTreeWithTwo 2`
  constructs the unique tree `0 - 1 - 2` in `L'_2`, `treeToDigraphLiteral` implements the literal
  Rule (2) wording, and
  `not_isLoopless_treeToDigraphLiteral_twoVertexChain : ¬ (treeToDigraphLiteral twoVertexChain.1).IsLoopless`
  proves that the resulting digraph contains the self-loop `(0, 0)` (representing `1 → 1`).
- **Repair**: Rule (2) is gated by `2 ≤ cs.length` at root `x = 0` (`localCycleVertices false 0 cs`
  and `treeToDigraph` in `PlaneTreeDefs.lean`), matching the case split in the proof of
  `lemma:inverse` (`main.tex`, line 404). With this guard, `lemma_straight` (`TreeStraight.lean`)
  and `lemma_inverse` / `equivLabeledPlaneTreeWithTwoToA` (`TreeBijection.lean`) hold for all
  `2 ≤ n`.

### 2. Unstated `n ≥ 2` Assumption in Theorem 1 and the `B_n^*` Bijection

- **Compiled source location**: `main.tex`, Theorem 1 (`th:main`,
  lines 80–83) and Section 3 theorem (`B_n^*` bijection, lines 469–471).
- **Literal statement**: Theorem `th:main` states $|A_n| = \frac{1}{2}(n-1)! C_n$ on `[n]` without
  explicitly stipulating `n ≥ 2`, and the Section 3 theorem states a bijection between `B_n^*` and
  valid labeled parentheses arrangements on `[n]` without stipulating `n ≥ 2` (the assumption
  `n ≥ 2` appears only later inside the proof of `lemma:inverse` at line 404).
- **Discrepancy**: At `n = 1` (`[1] = {1}`), no loopless digraph on `1` vertex has an active vertex
  or an Eulerian tour, so `|A_1| = 0`, whereas `(1/2)(1 - 1)! C_1 = 1/2` (`2 * 0 ≠ 1`). Likewise, on
  simple-with-loops digraphs on `[1]`, no vertex can have outdegree `2`, so `|B_1| = |A_1| = 0`
  and `|B_1^*| = 0`, whereas `1! C_1 = 1` (while allowing parallel self-loops at `n = 1` would
  instead violate `|B_1| = |A_1|` at line 459).
- **Compiling counterexamples**:
  - In [`Section1.lean`](Papers/arxiv_2104_10734/Section1.lean): `instIsEmptyAOne`, `card_A_one : Fintype.card (A 1) = 0`,
    and `two_mul_card_A_one_ne : 2 * Fintype.card (A 1) ≠ (1 - 1).factorial * catalan 1`.
  - In [`ParenthesesBijection.lean`](Papers/arxiv_2104_10734/ParenthesesBijection.lean): `instIsEmptyBOne`,
    `instIsEmptyBStarOne`, `card_BStar_one : Fintype.card (BStar 1) = 0`, and
    `card_BStar_one_ne : Fintype.card (BStar 1) ≠ Fintype.card (LabeledDyckWord (Fin 1))`.
- **Repair**: Both `two_mul_card_A_eq_of_trees` (`TreeBijection.lean`) and
  `two_mul_card_A_eq_of_parentheses` (`ParenthesesBijection.lean`), as well as the equivalences
  `equivLabeledPlaneTreeWithTwoToA` and `equivBStarLabeledDyckWord`, carry the explicit hypothesis
  `hn : 2 ≤ n` (while `equivBToA : B n ≃ A n` holds for all `n : ℕ`).
