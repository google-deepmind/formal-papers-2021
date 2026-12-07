# Classifying Nearly Complete Intersection Ideals Generated in Degree Two (`arXiv:2101.07901v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Charlie Miller and Branden Stone, *Classifying Nearly Complete Intersection Ideals Generated in Degree Two* (`arXiv:2101.07901v1`).

## Source & Attribution

- **Title**: *Classifying Nearly Complete Intersection Ideals Generated in Degree Two*
- **Author(s)**: Charlie Miller, Branden Stone
- **Copyright**: Copyright © 2021 Charlie Miller, Branden Stone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07901 (`arXiv:2101.07901v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and examples in `arXiv:2101.07901v1` (Sections 2 and 3) are formalized in `namespace Papers.arxiv_2101_07901` under standard Lean axioms.

## Module Structure

| Paper Reference | Description | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 (``) | Monomials whose variable support is disjoint from the generators of a monomial ideal descend to non-zero-divisors in $R / I$ | [`EdgeIdeal.lean`](Papers/arxiv_2101_07901/EdgeIdeal.lean): `isSMulRegular_quotient_monomial_of_disjoint_support`, `mk_monomial_mem_nonZeroDivisors_of_disjoint_support` |
| Section 2, Definition 2.2 (``) | Squarefree monomial ideals generated in degree $\ge 2$ that are not complete intersections, but become complete intersections under $I(x = 1)$ for every $x \in \operatorname{Supp}(I)$ | [`EdgeIdeal.lean`](Papers/arxiv_2101_07901/EdgeIdeal.lean): `evalVarOne`, `idealSetVarOne`, `le_idealSetVarOne_of_isMonomialIdeal`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `IsMinimalMonomialGenerator`, `idealVariableSupport`, `IsGeneratedInDegreeAtLeastTwo`, `IsNearlyCompleteIntersectionIdeal` (using `MvPolynomial.IsSquarefreeMonomialIdeal`) |
| Section 2, Examples 2.4 & 2.5 | Triangle edge ideal $(ab, ac, bc)$ is NCI; triangle plus isolated vertex $(ab, ac, bc, d)$ is not generated in degree $\ge 2$ | [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `isNearlyCompleteIntersectionIdeal_triangleEdgeIdeal`, `trianglePlusSingletonGraph`, `not_isGeneratedInDegreeAtLeastTwo_trianglePlusSingleton` |
| Section 2, Lemma 2.3 (``) | Bookkeeping edge ideal $I(G)$ is a complete intersection iff $G$ is a disjoint union of edges and singletons | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `IsEdgeSingletonUnion`; [`EdgeIdeal.lean`](Papers/arxiv_2101_07901/EdgeIdeal.lean): `bookkeepingEdgeIdeal`, `embeddedEdgeSingletonIdeal`, `isCompleteIntersectionIdeal_bookkeepingEdgeIdeal_iff` |
| Section 3, Definition 3.1 (``) | Vertex inversion $\mathscr{I}(v, G) = (V \setminus \{v\}, E(G[(V \setminus \{v\}) \setminus N_G(v)]))$ | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `vertexInversion`, `vertexInversionInduceIso`, `vertexInversionIso` |
| Section 3, Lemma 3.2 (``) | $G$ is an NCI graph iff $G$ is not a complete intersection and $\mathscr{I}(v, G)$ is a complete intersection for every $v \in V(G)$ | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `IsInversionNCI`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `IsNCIEdgeIdeal`, `idealSetVarOne_bookkeepingEdgeIdeal_eq`, `isNCIEdgeIdeal_iff_isInversionNCI` |
| Section 3, Corollary 3.3 | Every NCI graph is connected | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `IsInversionNCI.connected`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `IsNCIEdgeIdeal.connected` |
| Section 3, Example 3.4 | Non-NCI 7-vertex graph $G$ (inversions at $c$ and $f$); NCI classification of paths $P_n$ ($n \in \{3, 4\}$), cycles $C_n$ ($n \in \{3, 4, 5\}$), and stars $S_n$ | [`ObstructionTrees.lean`](Papers/arxiv_2101_07901/ObstructionTrees.lean): `sevenVertexExampleGraph`, `isInversionNCI_pathGraph_iff`, `isInversionNCI_cycleGraph_iff`, `isInversionNCI_starGraph`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `not_isNCIEdgeIdeal_sevenVertexExampleGraph`, `isNCIEdgeIdeal_pathGraph_iff`, `isNCIEdgeIdeal_cycleGraph_iff`, `isNCIEdgeIdeal_starGraph` |
| Section 3, Proposition 3.5 | Complete graphs $K_n$ with $n > 2$ are NCI | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `isInversionNCI_top`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `isNCIEdgeIdeal_top` |
| Section 3, Proposition 3.6 (``) | Connected graphs with $|V(G)| \le 2$ are not NCI; connected graphs with $|V(G)| \in \{3, 4\}$ are NCI | [`GraphInversion.lean`](Papers/arxiv_2101_07901/GraphInversion.lean): `not_isInversionNCI_of_card_le_two`, `isInversionNCI_of_card_eq_three_or_four`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `not_isNCIEdgeIdeal_of_card_le_two`, `isNCIEdgeIdeal_of_card_eq_three_or_four` |
| Section 3, Theorem 3.7 (``) | Connected graph $G$ with $|V(G)| \ge 5$ is not NCI iff there exist $v_1, \dots, v_5 \in V(G)$ with $v_1$ a leaf in $G[v_1, \dots, v_5]$ and spanning tree $P_5$ or $T$ whose neighbor of $v_1$ has degree $2$ | [`ObstructionTrees.lean`](Papers/arxiv_2101_07901/ObstructionTrees.lean): `nciForkTree`, `HasObstructionTuple`, `not_isInversionNCI_iff`; [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `not_isNCIEdgeIdeal_iff` |
| Section 3, Example 3.8 | 7-vertex hypergraph $G$ with edge ideal $I(G) = (abc, def, ag, bg, cg, dg, eg, fg) \subseteq \Bbbk[a,b,c,d,e,f,g]$ is a higher-degree NCI ideal | [`Classification.lean`](Papers/arxiv_2101_07901/Classification.lean): `hypergraphEdgeIdeal`, `exampleHypergraphIdeal`, `isNearlyCompleteIntersectionIdeal_exampleHypergraphIdeal` |
