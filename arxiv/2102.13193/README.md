# Minimum Spanning Tree Cycle Intersection Problem (`arXiv:2102.13193`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Dubinsky, César Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem* (`arXiv:2102.13193v2`, 2024-04-22), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimum Spanning Tree Cycle Intersection Problem*
- **Author(s)**: Manuel Dubinsky, César Massri, Gabriel Taubin
- **Copyright**: Copyright © 2021 Manuel Dubinsky, César Massri, Gabriel Taubin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13193 (`arXiv:2102.13193v2`, updated 2024-04-22; originally submitted 2021-02-25); DOI: https://doi.org/10.1016/j.dam.2021.01.031; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Conjecture status**: The Star Spanning Tree Intersection Conjecture (Conjecture 14, Section 4.5) is formalized as the explicit universe-polymorphic `Prop` predicate `Papers.arxiv_2102_13193.StarTreeIntersectionConjecture` rather than assumed as an axiom, and the reduction theorems operate conditionally on `¬ StarTreeIntersectionConjecture`.
- **Empirical experiments out of formal scope**: All mathematical definitions, formulations, lemmas, propositions, theorems, corollaries, and the mathematical search-space structure of Algorithm 1 (Sections 1–5.3) are formalized. The empirical exhaustive `nauty` timing/count data (Table 1 for `n ≤ 9`, Section 5.3) and randomized Bernoulli sampling experiments (Algorithm 2 and Table 2, Section 5.4) are experimental runs outside formal theorem scope.

## Module Structure & Source Correspondence

| Module | Source sections (`mstci.tex`) | Main contents |
|:--- |:--- |:--- |
| `TreeCycles.lean` | §2.2, §2.5 | Fundamental tree-cycles `treeCycleOfAdj` / `treeCycleOfEdge`, `treeCycles`, `cycleIntersectionNumber`, `treeIntersectionNumber`, `IsMSTCISolution`, star characterizations |
| `Formulations.lean` | §1.1 (plus v1 §1.1–1.2) | General `c`-component cellular `ℤ`-flow rank (`finrank_flowSpace_add_card_verts`) & binary `ZMod 2` cycle space bases (§1.1), plus additional equivalent formulations from `arXiv:2102.13193v1` (§1.1–1.2): cycle intersection graph (`cycleIntersectionGraph`) and dual graphic/bond matroid & dendroids (`IsGraphBond`, `fundamentalBond`, `dendroidBasisPairs`) |
| `ClosestPoint.lean` | §2.3–2.4, §3.2 | Closest-point projection `cycleClosestPoint` (Lemma 1), `cycleClosestPointSet` (Definition 2), internal/external/transit partition (`internalTreeCycles`, `externalTreeCycles`, `transitTreeCycles`), chord intersection criteria |
| `CompleteGraphCounts.lean` | §3.2–3.3 | Exact internal/external/transit intersection formulas on `⊤ : SimpleGraph V`, `IsTransitless` (Definition 3), minimal transitless spanning tree `transitlessSpanningTree` (Lemma 4) |
| `CompleteGraphStar.lean` | §3.3 | Star cycle intersection formula (Lemma 5), star optimality (Proposition 6, Corollary 7), strict optimality & uniqueness for `|V| > 4` (Corollary 8), `n = 4` sharpness & `n = 5` witnesses |
| `StarGeneralFormulas.lean` | §4.2–4.3 | General-graph star intersection formulas (§4.2), edge replacement `edgeReplace` (Definition 9), spanning-tree graph `spanningTreeGraph` ($SP_G$, Definition 10), local minimality (Theorem 11), `Fin 5` wheel witness |
| `IntrinsicInvariants.lean` | §4.4 | Cycle-edge removal (Lemma 12), non-existence of positively or negatively correlated intrinsic tree invariants (Theorem 13), non-strict local minimum witness |
| `InterbranchReduction.lean` | §4.5 | `StarTreeIntersectionConjecture` (Conjecture 14), `IsInterbranchCycleEdge` (Definition 15), collinearity equivalence, interbranch cycle-edge bound (Lemmas 16–17) and edge-removal reduction (Lemma 18) |
| `PrincipalSubtreeReduction.lean` | §4.5 | Principal subtrees (`principalSubtreeVerts`, `principalSubtree`, `principalSubgraph`, Definition 19), partition lemma (Lemma 20), principal-subtree reduction (Corollary 21) |
| `Alg1Reduction.lean` | §5.2–5.3 | Reduced `T.degree v = 1` counterexample theorem (`exists_reduced_counterexample_of_not_conjecture`), Algorithm 1 candidate pool `possibleNonInterbranchEdges`, forward soundness and completeness (`reduced_counterexample_mem_alg1_space`), `Fin 5` two-branch witness |
| `Papers/arxiv_2102_13193.lean` | All sections above | Public entry point re-exporting all 10 modules inside `Papers.arxiv_2102_13193` |

## Formalization Notes

- **Manuscript revision & additional v1 formulations**: This formalization targets `arXiv:2102.13193v2` (2024-04-22, `mstci.tex`). Alongside the Section 1.1 cycle-space and flow-lattice results of v2, `Formulations.lean` retains the mathematically equivalent intersection-graph and bond-matroid/dendroid formulations from Sections 1.1–1.2 of `arXiv:2102.13193v1` (which were replaced by the discrete 1-form application in v2).
- **Parenthetical $K_4$ remark in Corollary 8**: In the proof of Corollary 8, a parenthetical remark refers to "the three non-isomorphic spanning trees of $K_4$"; up to isomorphism $K_4$ has two spanning trees (the star $K_{1,3}$ and the path $P_4$). The formalization proves directly (`treeIntersectionNumber_top_eq_three_of_card_eq_four`) that every spanning tree of $K_4$ has tree intersection number $3$, confirming the sharp $|V| > 4$ boundary.

## Canonical Shared Carriers Reused

- `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.starGraph`, `SimpleGraph.IsStar`, `SimpleGraph.SpanningTree`
- `SimpleGraph.SimpleCycle`, `SimpleGraph.allSimpleCycles`
- `SimpleGraph.coTree`, `SimpleGraph.fundamentalCycle`, `SimpleGraph.IsSpanningTree`
- `SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.IsAncestor`, `SimpleGraph.IsTree.sector`, `SimpleGraph.IsTree.treeParent`, `SimpleGraph.IsTree.nearestSubtreeVertex`
- `SimpleGraph.intersectionGraph`, `SimpleGraph.graphicMatroid`, `Matroid.fundCocircuit`
- `SimpleGraph.flowSpace`, `SimpleGraph.signedBoundary`, `SimpleGraph.cycleSpace`
