# "Pass the Buck" on a Rooted Tree (`arXiv:2101.02572`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenneth Levasseur, *"Pass the Buck" on a Rooted Tree* (`arXiv:2101.02572`), covering all mathematical definitions, Theorems 1 and 2, the parent-array and edge-list direct algorithm (including full soundness against Engel's stochastic abacus and the Pass-the-Buck absorbing Markov chain), and every worked example from Sections 1–4. All declarations in `Papers/arxiv_2101_02572/` reside in `namespace Papers.arxiv_2101_02572` and are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- The paper's four figures (`fig-rooted-complete`, `fig-rooted-random`, `fig-abacus-random-tree`, `fig-larger-tree`) are fully specified mathematically in the source text and Section 4 edge/array listings:
  - Level-3 complete binary tree (`15` vertices, Figure 1): `R = 20`, total chips `48`, root winning probability `20 / 48 = 5 / 12` (`completeBinaryTree3_passTheBuck_exact`).
  - Random rooted tree `𝒯` / `test1` (`8` vertices, Figures 2–3): exact restoration vector `[13, 13, 13, 26, 7, 14, 35, 91]`, total chips `212`, root winning probability `91 / 212` (verified both structurally in `exampleMathcalT_values` / `exampleMathcalT_scaled_subtrees` and algorithmically in `test1_passTheBuck_exact`).
  - Larger `26`-vertex tree `test2` (Figure 4): root restoration number `27,783,522`, total chips deposited into the root `64,663,283 > 64,000,000`, and root winning probability `27,783,522 / 64,663,283` (`test2_passTheBuck_exact`).
- The Mathematica procedures in Section 4 (`root`, `children`, `leafQ`, `descendants`, `treeArray`, `maketreeArray`, `restoration`) are translated into total, verified Lean 4 counterparts (`arrayRoot`, `arrayChildren`, `arrayIsLeaf`, `arrayDescendants`, BFS-based `treeArrayOfEdges`, and structural `OrderedTree` recursion `directRestorationList`) proved exact against `SimpleGraph.abacusRestoration` and `SimpleGraph.passTheBuckWinProb`.

## Source & Attribution

- **Title**: *"Pass the Buck" on a Rooted Tree*
- **Author(s)**: Kenneth Levasseur
- **Copyright**: Copyright © 2021 Kenneth Levasseur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02572 (`arXiv:2101.02572v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical foundations**: Reuses `PaperLib/Combinatorics/ChipFiring/StochasticAbacus.lean` (augmented Laplacian `I + L_G`, Pass-the-Buck absorbing Markov chain `passTheBuckKernel`, path-measure theorem `markovChainLaw_passTheBuck_hittingAfter_eq`, chip-firing dynamics, minimal restoration vector `abacusRestoration`, and Engel's fundamental theorem `passTheBuckWinProb_eq_abacusRestoration`), together with `PaperLib/Combinatorics/SimpleGraph/RootedTree.lean`, `PaperLib/Combinatorics/InternalPartition/TreePartition.lean`, `PaperLib/Combinatorics/LabeledTree/RootedForest.lean`, and `PaperLib/Combinatorics/RecursiveTree/OrderedTree.lean`.

## Module Structure & Source Correspondence

| Module / File | Role & Key Declarations | Source Reference |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_02572.lean` | Root export module importing the paper formalization | — |
| `Papers/arxiv_2101_02572/Defs.lean` | `restorationFun`, `restorationNumber`, `treePeriod`, `passTheBuckWinProb_eq_restorationFun`, `markovChainLaw_passTheBuck_eq_restorationFun`, isomorphism invariance, `disjointGraph`, `rootedJoin`, `isTree_rootedJoin`, `rootedJoinChildSectorsIso` | Section 3 (`x:section:s-direct-computation`, defs & notes, lines 537–553); Sections 1–2 bridges |
| `Papers/arxiv_2101_02572/DirectFormula.lean` | `abacusRestoration_optionTreeOfForest_singleton`, `theorem_one_period_int`, `theorem_one_period`, `theorem_one_period_tree`, `trivial_tree_restoration_and_period`, `abacusRestoration_rootedJoin`, `theorem_two_rootedJoin_root`, `theorem_two_rootedJoin_child`, `theorem_two_tree_root`, `theorem_two_tree_sector`, `exampleTau1_values`, `exampleTau2_values`, `exampleMathcalT_values`, `exampleMathcalT_scaled_subtrees` | Section 3 Theorems 1–2 (`x:men:eq-0`, `x:men:eq-1`, `x:men:eq-2`, lines 554–578) and worked example $\mathcal{T}$ (lines 579–585) |
| `Papers/arxiv_2101_02572/TreeArray.lean` | `toParentMap`, `IsValidParentArray`, `arrayRoot`, `arrayChildren`, `arrayIsLeaf`, `arrayDescendants`, `simpleGraphOfEdges`, `treeArrayOfEdges`, `treeArrayOfEdges_sound`, `toOrderedTree`, `treeRootRestDirect`, `treePeriodDirect`, `treeRestorationDirect`, `directRestorationList`, `test1`/`test2`/`completeBinaryTree3` definitions and checks | Introduction (Figure 1) & Section 4 (`x:fragment:frag-parts-of-tree` through `x:fragment:frag-test2`, lines 593–681) |
| `Papers/arxiv_2101_02572/Implementation.lean` | `mem_arrayChildren_iff_isChild`, `mem_preOrderLabels_toOrderedTree_iff_mem_sector`, `treeRootRestDirect_eq_restorationNumber`, `treePeriodDirect_eq_treePeriod`, `treeRestorationDirect_eq_restorationFun`, `directRestorationList_sound`, `test1_passTheBuck_exact`, `test2_passTheBuck_exact`, `completeBinaryTree3_passTheBuck_exact` | Section 1 (`completeBinaryTree3`), Section 2 (Figures 3–4), Section 4 algorithmic correctness (lines 593–681) |

## Verification

```bash
lake build PaperLib.Combinatorics.ChipFiring.StochasticAbacus
lake exe runLinter --no-build PaperLib.Combinatorics.ChipFiring.StochasticAbacus
lake exe module-system 'Papers.arxiv_2101_02572' PaperLib.Combinatorics.ChipFiring.StochasticAbacus
lake exe axioms --module 'Papers.arxiv_2101_02572'
lake exe axioms --module PaperLib.Combinatorics.ChipFiring.StochasticAbacus
```
