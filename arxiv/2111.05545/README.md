# Defensive Alliances in Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Defensive Alliances in Graphs* by Ajinkya Gaikwad and Soumen Maity
(`arXiv:2111.05545`, *Theoretical Computer Science* 928 (2022), 136–150,
DOI: https://doi.org/10.1016/j.tcs.2022.06.021). Every definition, problem formulation, claim,
lemma, and theorem in the paper is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with the complexity-theoretic hypotheses of Theorems 3–5
(`¬ coNP ⊆ NP/poly` and the Exponential Time Hypothesis `ETH`) appearing explicitly as theorem
binders, and with all cited external complexity and graph-parameter results (Ganian–Klute–Ordyniak
`W[1]`-hardness of unary Multidimensional Relaxed Subset Sum, Dom–Lokshtanov–Saurabh
OR-cross-composition and compression lower bound for Red-Blue Dominating Set parameterized by the
number of terminals, Keil's `NP`-completeness of Dominating Set on circle graphs, and
Courcelle–Olariu's clique-width bound in terms of feedback vertex set number) proved directly in
`PaperLib` under standard Lean axioms.

## Source & Attribution

- **Title**: *Defensive Alliances in Graphs*
- **Author(s)**: Ajinkya Gaikwad, Soumen Maity
- **Copyright**: Copyright © 2022 Ajinkya Gaikwad, Soumen Maity (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05545 (`arXiv:2111.05545v1`); DOI: https://doi.org/10.1016/j.tcs.2022.06.021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - Theorems 3 and 4 take the standard non-collapse hypothesis `¬ coNP encC ⊆ NPPoly encC`
    (paired with positive collapse theorems proving `coNP encC ⊆ NPPoly encC` and polynomial
    hierarchy forms under `PH encC ≠ SigmaP 3 encC`).
  - Theorem 5 takes `Cslib.Complexity.ETH` (and separately the Satisfiability Hypothesis
    `Cslib.Complexity.SH`), paired with the subexponential-time reduction theorem
    `subexpTime_vertexCover_of_defensiveAlliance`.

## Module Overview

All paper-specific declarations reside inside `namespace Papers.arxiv_2111_05545` and are
exported through the umbrella module `Papers/arxiv_2111_05545.lean`:

- `Papers/arxiv_2111_05545/Defs.lean`: Section 1 (Definitions 1–6, Section 1.2 defensive and
  offensive `r`-alliances, the `Defensive Alliance` decision problem and its bipartite and
  circle-graph restrictions, and the `Defensive Alliance^F` problem of Section 5), `NP` membership
  proofs, structural parameter functions, and concrete non-vacuity benchmarks (`c4Graph_two_mem`).
- `Papers/arxiv_2111_05545/W1Gadget.lean` and `Papers/arxiv_2111_05545/W1Hardness.lean`: Section 2
  (`MSS`, `MRSS`, **Theorem 1**, and **Theorem 2**), giving the bipartite gadget graph and the
  polynomial-time FPT reduction `unaryMRSSToBipartiteDA` from unary-encoded `MRSS` parameterized by
  `k + k'` to bipartite `Defensive Alliance` parameterized by the vertex-deletion number into trees
  of height at most `2` (bounded by `3(k + k') + 16`), and deducing `W[1]`-hardness for feedback
  vertex set number, treewidth, clique-width, pathwidth, and treedepth on both bipartite and
  general graphs.
- `Papers/arxiv_2111_05545/NoPolyCompression.lean`: Section 3 (**Theorem 4** and **Theorem 3**),
  giving the polynomial parameter transformation `rbdsToDefensiveAlliance` from `RBDS`
  parameterized by `|T|` to `Defensive Alliance` parameterized by the vertex cover number `vc(G)`
  (with `vc(G') ≤ 3|T| + 4`), proving that `Defensive Alliance` parameterized by `vc` admits no
  polynomial compression or polynomial kernel unless `coNP ⊆ NP/poly`.
- `Papers/arxiv_2111_05545/SubexponentialETH.lean`: Section 4 (**Claim** and **Theorem 5**), giving
  the linear-size polynomial-time reduction `vertexCoverToDefensiveAlliance` from `Vertex Cover` to
  `Defensive Alliance` (`|V(G')| ≤ 198(|V| + |E|) + 9`, linear in `|V|` on subcubic graphs),
  proving `NP`-completeness of `Defensive Alliance` and ruling out `2^{o(n)}`-time algorithms under
  `ETH`.
- `Papers/arxiv_2111_05545/ChordPendants.lean`,
  `Papers/arxiv_2111_05545/CircleForbiddenGadget.lean`, and
  `Papers/arxiv_2111_05545/CircleForbiddenDA.lean`: Section 5 (**Lemma 1**), formalizing endpoint
  normalization, Step-4 pendant attachment, Steps 1–3 circle-graph gadgetry, and the polynomial-time
  reduction `chordDSToChordForbiddenDA` proving that `Defensive Alliance^F` on circle graphs is
  `NP`-complete.
- `Papers/arxiv_2111_05545/CircleNPComplete.lean`: Section 5.1 (**Theorem 6**), proving that
  `Defensive Alliance` restricted to circle graphs is `NP`-complete via the forbidden-vertex
  elimination chord-diagram reduction `chordForbiddenDAToCircleDA`.

Reusable textbook foundations proved under standard Lean axioms in `PaperLib` (`namespace PaperLib`):

- `PaperLib.Combinatorics.SimpleGraph.Alliance`: defensive, offensive, and global `r`-alliances,
  degree upper bound `deg(v) < 2|S|`, induced-subgraph restriction, and isomorphism invariance.
- `PaperLib.Combinatorics.StructuralDecomposition.CliqueWidthDeletion`: Courcelle–Olariu
  single-vertex (`cw(G) ≤ 2 cw(G - v)`) and set-deletion (`cw(G) ≤ 2^{|S|} cw(G - S)`) bounds,
  `cw(T) ≤ 3` for forests, and `cw(G) ≤ 3 · 2^{fvs(G)}`.
- `PaperLib.Combinatorics.StructuralDecomposition.EliminationDepth`: Nešetřil–Ossona de Mendez
  elimination forests, treedepth (`eliminationDepth`), bounded-height forest deletion numbers, and
  inequalities with feedback vertex set number, pathwidth, and treewidth.
- `PaperLib.Computability.ParameterizedComplexity.ParamTransform`: polynomial parameter
  transformations (`IsPolyParamTransform`, `PolyParamTransformable`) and transfer of polynomial
  compressions, polynomial kernels, OR-cross-compositions, and `FPT` membership.
- `PaperLib.Computability.ParameterizedComplexity.MultidimSubsetSum`: `MSS`, `MRSS`, and
  Ganian–Klute–Ordyniak `W[1]`-hardness of `MRSS` parameterized by `k + k'` in unary and binary.
- `PaperLib.Computability.ParameterizedComplexity.RedBlueDomination`: `RBDS` and OR-cross-
  composition from `3-Exact Cover`, ruling out polynomial compressions for `(RBDS, |T|)` unless
  `coNP ⊆ NP/poly`.
- `PaperLib.Computability.Complexity.ChordDiagram` and
  `PaperLib.Computability.Complexity.CircleDominatingSet`: chord diagrams, circle graphs, and
  Keil's (1993) `NP`-completeness of Dominating Set on circle graphs.

## Source-to-Lean Correspondence

| Source item (`October2021DA.tex`) | Module | Lean declaration(s) |
| --- | --- | --- |
| Definition 1 (protected vertex, defensive alliance) | `Defs.lean` | `IsProtectedIn`, `IsDefensiveAlliance` |
| Problem `Defensive Alliance` (``) | `Defs.lean` | `DefensiveAllianceInstance`, `DefensiveAlliance`, `mem_defensiveAlliance_iff`, `defensiveAlliance_mem_NP`, `BipartiteDefensiveAlliance`, `CircleDefensiveAlliance` |
| Definition 2 (feedback vertex set) | `Defs.lean` | `IsFeedbackVertexSet`, `feedbackVertexNumber`, `fvsParam` |
| Definitions 3–4 (tree decomposition, treewidth) | `Defs.lean` | `IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`, `treewidthNumber`, `treewidthParam` |
| Definition 5 (path decomposition, pathwidth) | `Defs.lean` | `IsPathDecomposition`, `IsPathDecompositionOfWidthLe`, `pathwidthNumber`, `pathwidthParam` |
| Definition 6 (elimination forest, treedepth) | `Defs.lean` | `treedepthNumber`, `treedepthParam`, `PaperLib.SimpleGraph.EliminationForest` |
| Section 1.2 (defensive/offensive/global `r`-alliances) | `Defs.lean` | `IsDefensiveRAlliance`, `IsGlobalDefensiveRAlliance`, `IsOffensiveRAlliance`, `IsOffensiveAlliance`, `IsGlobalOffensiveRAlliance` |
| Problem `MSS` (``) | `W1Hardness.lean` | `MSSInstance`, `MSS`, `mssParam` |
| Problem `MRSS` (``) & unary `W[1]`-hardness | `W1Hardness.lean` | `MRSSInstance`, `MRSS`, `mrssParam`, `unaryMRSS_w1Hard`, `mrss_w1Hard` |
| **Theorem 1** (``: tree-height-`≤ 2` deletion `W[1]`-hardness) | `W1Hardness.lean` | `theorem1_bipartite_w1Hard_treeHeightTwoDeletion`, `theorem1_w1Hard_treeHeightTwoDeletion` |
| **Theorem 2** (`fvs`, `tw`, `cw`, `pw`, `td` `W[1]`-hardness) | `W1Hardness.lean` | `theorem2_bipartite_w1Hard_fvs`, `theorem2_w1Hard_fvs`, `theorem2_bipartite_w1Hard_treewidth`, `theorem2_w1Hard_treewidth`, `theorem2_bipartite_w1Hard_cliqueWidth`, `theorem2_w1Hard_cliqueWidth`, `theorem2_bipartite_w1Hard_pathwidth`, `theorem2_w1Hard_pathwidth`, `theorem2_bipartite_w1Hard_treedepth`, `theorem2_w1Hard_treedepth` |
| **Theorem 3** (``: no poly compression for `vc`) | `NoPolyCompression.lean` | `theorem3_no_poly_compression_vertexCover`, `theorem3_no_poly_kernel_vertexCover`, `theorem3_coNP_subset_NPPoly_of_hasPolyCompression`, `theorem3_no_poly_compression_of_PH_ne_SigmaP_three` |
| **Theorem 4** (``: no poly compression for `(RBDS, \|T\|)`) | `NoPolyCompression.lean` | `theorem4_rbds_no_poly_compression` |
| **Theorem 5** (``: no `2^{o(n)}` algorithm under `ETH`) | `SubexponentialETH.lean` | `theorem5_no_subexpTime_defensiveAlliance`, `theorem5_no_powerExpTime_defensiveAlliance_of_SH`, `subexpTime_vertexCover_of_defensiveAlliance`, `defensiveAlliance_npComplete` |
| Section 4 **Claim** (edge/cycle alliance containment) | `SubexponentialETH.lean` | `section4_claim_contains_edges_and_cycles` |
| **Theorem 6** (``: circle graph `NP`-completeness) | `CircleNPComplete.lean` | `theorem6_circleDefensiveAlliance_npComplete`, `theorem6_circleDefensiveAlliance_npHard` |
| Problem `Defensive Alliance^F` (``) | `Defs.lean` | `ForbiddenDAInstance`, `ForbiddenDefensiveAlliance`, `forbiddenDA_mem_NP`, `CircleForbiddenDefensiveAlliance` |
| **Lemma 1** (``: circle `Defensive Alliance^F` `NP`-completeness) | `CircleForbiddenDA.lean` | `lemma1_circleForbiddenDA_npComplete`, `lemma1_chordForbiddenDA_npComplete`, `forbiddenDefensiveAlliance_npComplete` |
