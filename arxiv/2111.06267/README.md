# The Harmless Set Problem (`arXiv:2111.06267`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Harmless Set Problem*
- **Author(s)**: Ajinkya Gaikwad, Soumen Maity
- **Copyright**: Copyright © 2021 Ajinkya Gaikwad, Soumen Maity (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06267 (`arXiv:2111.06267v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the compiled results (prior to `\end{document}` at `main.tex:1672`) of Ajinkya Gaikwad and Soumen Maity, *The Harmless Set Problem* (`arXiv:2111.06267`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Definitions & Example 1)**: `IsHarmlessSet`, `HasHarmlessSet`, `HarmlessSet`, `MajorityHarmlessSet`, `BipartiteHarmlessSet`, `PlanarHarmlessSet` (`Defs.lean`), together with Example 1 (`fig1Graph_treewidth_le_two`, Figure 1 at `main.tex:215–265`) and `harmlessSet_nonvacuity_witness`.
- **Section 2 (Neighborhood Diversity — Theorem 1, Lemmas 1–4)**: `theoremnd1` (`HarmlessSet ∈ FPT encHarmlessSetInstance (fun x => x.toSimpleGraph.neighborhoodDiversity)` in `NeighborhoodDiversity.lean`), structural twin-class characterization (`hslemma1`, `hslemma2`, repaired `hslemma3`, `nd_ilp_characterization` in `NeighborhoodDiversityTheory.lean`), and the proximity-bounded `SmallILP` solver (`ProximityILP.lean`, `ProximityILPSolver.lean`).
- **Section 3 (Twin Cover — Theorem 2, Lemmas 5–6)**: `theorem_tc` (`HarmlessSet ∈ FPT encHarmlessSetInstance (fun x => minTwinCoverCard x.toSimpleGraph)` in `TwinCover.lean`), backed by `hslemma5`, repaired `hslemma6`, and the Twin-Cover ILP formulation (`TwinCoverTheory.lean`, `TwinCoverApprox.lean`).
- **Section 4 (Treewidth `W[1]`-Hardness — Theorem 3)**: `MajorityHarmlessSet_wHard` (`MajorityHarmlessSet` parameterized by treewidth is `W[1]`-hard, proved in `MmoToMhsPolyTime.lean` / `TreewidthHardness.lean` via the two-stage polynomial-time reduction `Clique → MinMaxOutdegree → MajorityHarmlessSet` across `MinMaxOutdegree*.lean`, `CliqueToMMO.lean`, and `MmoToMhs*.lean`).
- **Section 5 (Bipartite Hardness — Theorems 4 & 5)**: `BipartiteHarmlessSet_wHard` (Theorem 4: `W[1]`-hard parameterized by solution size `k` on bipartite graphs of height `≤ 3`) and the five structural hardness consequences of Theorem 5 (`BipartiteHarmlessSet_wHard_fvs`, `_pathwidth`, `_treedepth`, `_distToClique`, `_distToCograph`) in `BipartiteHardnessPolyTime.lean`, via unary `MRSS` (`MrssHardness.lean`, `BipartiteHardness.lean`, `BipartiteHardnessEquiv.lean`), plus `bipartiteHarmlessSet_nonvacuity_witness`.
- **Section 6 (Bounded Clique-Width — Theorem 6, Example 2)**: `cliqueth` (`CwHarmlessSet c ∈ P (encCwHarmlessSet c)` in `CliqueWidth.lean`), backed by Example 2 (`pathExpr4`, `pathExpr` in `CliqueWidthDP.lean`), the repaired bottom-up DP (`CwValidTuple`), and `cwHarmlessSet_nonvacuity_witness`.
- **Section 7 (Planar Graphs — Theorem 7)**: `planarHarmlessSet_in_FPT` (`PlanarHarmlessSet ∈ FPT encPlanarHarmlessSetInstance (fun x => x.val.k)` in `Planar.lean`) and `planarHarmlessSet_nonvacuity_witness`, assembling the diameter-to-treewidth theorem on Wagner-planar graphs (`PlanarTreewidth.lean`), Reduction Rules 1 & 2 (`PlanarReductions.lean`), constructive balanced separators & polynomial-time tree decomposition builder (`PlanarSep*.lean`, `PlanarDecomp*.lean`), and tree-decomposition DP (`PlanarDP*.lean`).

## Upstream Declarations Used

- `PaperLib.Combinatorics.GraphMinor.Treewidth`: `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`
- `PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor` & `PaperLib.Combinatorics.GraphMinor.Contraction`: `SimpleGraph.IsWagnerPlanar`, `SimpleGraph.IsMinor`, `SimpleGraph.isMinor_induce`, `SimpleGraph.Iso.isWagnerPlanar_iff`, `SimpleGraph.IsWagnerPlanar.of_isMinor`, `SimpleGraph.isWagnerPlanar_of_card_le_four`
- `PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity`: `SimpleGraph.IsTwinClass`, `SimpleGraph.neighborhoodDiversity`
- `PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth`: `CwExpr`
- `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`: `SimpleGraph.pathwidth`
- `PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet`: `SimpleGraph.fvsNumber`
- `CslibFrontier.Computability.Complexity.Parameterized` & `.WHierarchy.Clique`: `FPT`, `WHard`, `MultitapeFptReduction`, `CliqueParam`
- `CslibFrontier.Computability.Complexity.Problems.Graph`: `Cslib.Complexity.Graph`

## Formalization Notes

Several statements in the source preprint omit side hypotheses that are tacitly relied upon in their proofs or algorithms. Each discrepancy below is documented by a compiling counterexample theorem proved strictly under standard Lean axioms together with the repaired statement used downstream:

1. **Lemma 3 (`hslemma3`, `main.tex:458–462`, Section 2)**: The literal statement tests whether a single vertex `u₀ ∈ S ∩ C` with minimum threshold `t(u₀) = t(C)` satisfies `degIn G S u₀ < t(C)`. Because clique twins satisfy `degIn G S v = degIn G S u₀ + 1` for `v ∈ C \ S`, a minimum-threshold vertex `v ∉ S` can violate `degIn G S v < t(v)` even when `u₀` passes and `|S ∩ C| ≥ α(C)`. This is witnessed by `Papers.«arxiv-2111.06267».hslemma3_literal_counterexample` (`K_3`, `t = [2, 2, 3]`, `S = {0, 2}`). The formalized `Papers.«arxiv-2111.06267».hslemma3` explicitly requires all minimum-threshold vertices of `C` to belong to `S`, matching the branch in `main.tex:469` and `nd_ilp_characterization`.
2. **Lemma 6 & Twin-Cover ILP (`hslemma6`, `main.tex:606–608, 646–647`, Section 3)**:
   - Symmetrically to Lemma 3, in a small outside clique `C ∈ 𝒞_≤`, equality `|S ∩ C| = t(C) - |N_{S_X}(C)|` suffices only when all minimum-threshold vertices of `C` lie in `S` (witnessed by `Papers.«arxiv-2111.06267».hslemma6_literal_counterexample` and repaired in `Papers.«arxiv-2111.06267».hslemma6`).
   - Equation `(646)` omits the capacity upper bound `x_j ≤ |C_j|` on vertices selected from outside clique `C_j`, and `(647)` omits the intra-twin-cover contribution `|N_X(u) ∩ S_X|`. Both omissions are witnessed by compiling counterexamples `Papers.«arxiv-2111.06267».tc_ilp_missing_cap_counterexample` and `Papers.«arxiv-2111.06267».tc_ilp_missing_intraX_counterexample`, and repaired in `tcILP_equiv` (`TwinCoverTheory.lean`).
3. **Section 6 Bounded Clique-Width Leaf Initialization (`main.tex:1553, 1574–1575`, Lemma 7 analysis)**: Defining `s(i)` at a leaf node `i(v)` with `S = ∅` as `∞` forgets that vertex `v ∉ S` still has threshold requirement `0 < t(v)` (and later neighbors in `S` under joins). On `K_2` with thresholds `(1, 1)` and `k = 1`, that rule falsely accepts `S = {v_1}` (`Papers.«arxiv-2111.06267».lemma7_literal_K2_counterexample`). The formalized DP invariant `CwValidTuple` (`CliqueWidthDP.lean`) defines `s(i)` over all vertices `v ∈ V_t^i` (including unchosen vertices, so leaf `S = ∅` has `s(i) = t(v)`).
4. **Section 7 Reduction Rule 1 (`main.tex:1645–1650`)**: Naively deleting `(G - v, k)` when a red vertex `v` and all its neighbors are red forgets that red neighbors `w` of `v` cannot enter `S` (as witnessed on an 8-vertex tree with valid thresholds in `Papers.«arxiv-2111.06267».naiveReduction1_counterexample`, where naive deletion increases the maximum harmless set size from `2` to `3`). The formalized preprocessing (`reduceActive` / `HasAllowedHarmlessSet` in `PlanarReductions.lean`) freezes the partition `(allowed, active)` first and restricts `active` only, yielding exact equivalence (`reduceActive_iff`) and preserving planarity.
