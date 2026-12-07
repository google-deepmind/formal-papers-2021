# Derandomization of Cell Sampling (`arXiv:2108.05970`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Derandomization of Cell Sampling*
- **Author(s)**: Alexander Golovnev, Tom Gur, Igor Shinkar
- **Copyright**: Copyright © 2021 Alexander Golovnev, Tom Gur, Igor Shinkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05970 (`arXiv:2108.05970v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization of Alexander Golovnev,
Tom Gur, and Igor Shinkar, *Derandomization of Cell Sampling* (`arXiv:2108.05970`). Every
compiled definition, auxiliary claim, lemma, proposition, and theorem in
`main.tex` is formally verified unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes:

1. **Deterministic small dense subgraphs in multigraphs and `t`-hypergraphs** (Claim 4,
   Lemma 5, Lemma 6, and Theorem 2), showing that dense enough `t`-hypergraphs contain a small
   vertex subset spanning strictly more hyperedges than vertices.
2. **Tightness via uniformly random `t`-uniform hypergraphs** (Proposition 3), proving that a
   uniformly random `t`-uniform hypergraph avoids dense `k`-subsets simultaneously across all
   admissible `k ≥ t` with strictly positive probability.
3. **Explicit non-adaptive static cell-probe data structure lower bounds** (Section 4 and
   Theorem 1) over every finite field $\mathbb{F}$ for both $t = 2$ ($s \ge m - \tilde{O}(m/n)$)
   and every $t \ge 3$ ($s \ge \Omega(n \cdot (m/n)^{1/(t-1)} / (2^t \log n \log m))$), using
   an explicit extension-field Vandermonde parity-check construction.

## Module Layout

- `Papers/arxiv_2108_05970.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_2108_05970/Defs.lean`: Spanned edges, multigraph paths/cycles/tadpoles,
  `t`-hypergraphs, and non-adaptive static cell-probe data structures (`NonAdaptiveStaticDS`),
  plus the two trivial constructions (`lookupTable`, `storeInput`).
- `Papers/arxiv_2108_05970/Tadpole.lean`: BFS tadpole lemma (**Claim 4**) and its tightened
  variant `claim_bfs_tadpole_sharp`.
- `Papers/arxiv_2108_05970/MultigraphOps.lean`: Induced submultigraphs, vertex-subset
  contractions, cut-edge identities, and connected multigraph edge bounds.
- `Papers/arxiv_2108_05970/MultigraphDense.lean`: Proofs of **Lemma 5**, **Theorem 2 Part 1**,
  **Lemma 6**, sharpened `lemma_gap_sharp`, and the `s = 1` counterexample
  `lemma_gap_counterexample_card_one`.
- `Papers/arxiv_2108_05970/HypergraphDense.lean`: Proofs of **Theorem 2 Part 2** and
  **Proposition 3** (per-`k` exponential tail bound, simultaneous positive-probability bound,
  and existential corollary).
- `Papers/arxiv_2108_05970/DataStructure.lean`: `k`-wise independence counting lemma,
  parity-check matrix criterion, Vandermonde and extension-field explicit `k`-wise independent
  problems, quantitative `t = 2` and `t ≥ 3` lower bounds, **Theorem 1**, and joint non-vacuity
  witnesses.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2108_05970.*`) |
|---|---|
| Static non-adaptive cell-probe data structure (§1, L71–84) | `NonAdaptiveStaticDS`, `NonAdaptiveStaticDS.Solves`, `NonAdaptiveStaticDS.lookupTable`, `NonAdaptiveStaticDS.storeInput` |
| Multigraph, `t`-hypergraph, spanned edges (§2, L131–132, L165–168) | `Combinatorics.Multigraph`, `spannedEdges`, `spannedEdgeCount`, `MultiHypergraph`, `IsTHypergraph`, `spannedHyperedges`, `spannedHyperedgeCount` |
| **Claim 4** (``, L171–175) | `claim_bfs_tadpole` (and `claim_bfs_tadpole_sharp`) |
| **Lemma 5** (``, L196–198) | `lemma_S_plus_one_edges` |
| **Lemma 6** (``, L229–232) | `lemma_gap` (with explicit `2 ≤ Fintype.card V`; `s = 1` counterexample in `lemma_gap_counterexample_card_one`) |
| **Theorem 2, Part 1** (``, L117–120) | `thm_main_graph_part1` |
| **Theorem 2, Part 2** (``, ``, L122–129) | `thm_main_graph_part2` |
| **Proposition 3** (L138–141) | `prop_random_hypergraph_per_k`, `prop_random_hypergraph_tight`, `exists_sparse_hypergraph` |
| Section 4 `k`-wise independence & parity-check matrices (L301–309) | `spannedQueryCount_le_card_of_isKWiseIndependent`, `isKWiseIndependentHash_of_isParityCheckMatrix`, `isKWiseIndependentHash_vandermonde`, `explicitKWiseProblem`, `isKWiseIndependentHash_explicitKWiseProblem` |
| Section 4 quantitative bounds (`t = 2` & `t ≥ 3`, L312–318) | `space_lower_bound_two_of_isKWiseIndependent`, `space_lower_bound_ge_three_of_isKWiseIndependent` |
| **Theorem 1** (``, L102–112) | `thm_main_ds_part1`, `thm_main_ds_part2`, `thm_main_ds` |

## Upstream Reuse

This formalization builds directly on canonical upstream carriers and results:

- **`PaperLib`**: `Combinatorics.Multigraph` (`PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`),
  `MultiHypergraph` (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`).
- **`CslibFrontier`**: `Cslib.Probability.IsKWiseIndependentHash` and
  `Cslib.Probability.isKWiseIndependentHash_of_surjective`
  (`CslibFrontier.Probability.KWiseIndependent`).
- **`TauCeti`**: `TauCeti.LinearCode`, `TauCeti.LinearCode.IsParityCheckMatrix`
  (`TauCeti.InformationTheory.Coding.Matrix`), and `Set.hammingMinDist`
  (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`).
- **`Mathlib`**: `FiniteField.Extension` (`Mathlib.FieldTheory.Finite.Extension`),
  `Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero` (`Mathlib.LinearAlgebra.Vandermonde`),
  and `Matrix.rank_transpose` (`Mathlib.LinearAlgebra.Matrix.Rank`).

## Formalization Notes

- **Lemma 6 (``, `main.tex:229–232`, `arXiv:2108.05970`)**: While Claim 4,
  Lemma 5, and Theorem 2 explicitly assume $s = |V| \ge 2$, the statement of Lemma 6 writes
  only $|V| = s$ without stating $s \ge 2$. At $s = 1$, $\log_2(1) = 0$, so the single-vertex
  multigraph with $4$ self-loops ($s = 1$, $m = 4$, $g = 1$) satisfies $m \ge 2s + g + 1$
  ($4 \ge 4$) while no subset $S$ satisfies $|S| \le 8g\log_2(1) = 0$ and spans at least
  $|S| + 1 = 1$ edge. We formalize this counterexample in
  `Papers.arxiv_2108_05970.lemma_gap_counterexample_card_one` and state the sharp repaired
  lemma with `2 ≤ Fintype.card V` in `Papers.arxiv_2108_05970.lemma_gap` (which matches the
  base case via Lemma 5 and yields Theorem 2 in full without modification).
