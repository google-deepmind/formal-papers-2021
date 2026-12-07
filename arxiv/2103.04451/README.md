# On the Termination of Some Biclique Operators on Multipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Christophe Crespelle, Matthieu Latapy, and Thi Ha Duong Phan, *"On the Termination of Some Biclique Operators on Multipartite Graphs"* (`arXiv:2103.04451v1`, DOI `10.1016/j.dam.2015.02.006`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Termination of Some Biclique Operators on Multipartite Graphs*
- **Author(s)**: Christophe Crespelle, Matthieu Latapy, Thi Ha Duong Phan
- **Copyright**: Copyright © 2021 Christophe Crespelle, Matthieu Latapy, Thi Ha Duong Phan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04451v1 (`arXiv:2103.04451`, `arXiv:2103.04451v1`); DOI: https://doi.org/10.1016/j.dam.2015.02.006; Discrete Applied Mathematics 195, 2015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, remarks, theorems, corollaries, and concrete multipartite-graph witnesses in `Multipartie.tex` (`arXiv:2103.04451v1`) under standard Lean axioms:

- **Section 1.2 (Preliminaries and Generic Factorisation)**: ordered $k$-partite graphs with nonempty parts (Definition 1; finite simple graphs carry `[Fintype V]` and `[Nonempty V]` so both parts of $B(G)$ are nonempty), part-preserving isomorphisms, bicliques, vertex-clique-incidence bipartite graphs $B(G)$, generic factorisation (Definition 2), iterated factorisation series (Definition 3), and termination (Definition 4).
- **Section 2 (Weak-Factor and Factor Series)**: the weak-factor operator $V_k^+$ and graph $G^+$ (Definition 5), the $4$-wheel infinite weak-factor series (Figure 2), the $7$-vertex terminating weak-factor example (Figure 1), the factor operator $V_k^\circ$ and graph $G^\circ$ (Definition 6), and the $2n$-vertex crown (anti-matching) bipartite graph `crownBipartite` with factor-series termination proved for $1 \le n \le 3$ (`seriesTerminates_factorCandidates_crownBipartite_of_le_three`, `seriesTerminates_factorCandidates_crownBipartite_three`, Section 2.2).
- **Section 3 (Clean-Factor Series, Bijection Theorem, and Termination)**: the clean-factor operator $V_k^*$ and graph $G^*$ (Definition 7), intersection closure $\mathcal{O}'$ and non-simple clique intersections $\mathcal{O}$ (Definition 8), containing-clique sets $K(A)$ and $\mathcal{C}$ (Definition 9), Galois properties (Remarks 1 and 2), intersection-closure stability (Lemma 1), level description $V_0, V_1, V_2$ (Lemma 2), characterising sequences $S(x)$ (Definition 10, Remark 3), the `8`-vertex `5`-level example of Figure 3, the full strong induction proving $H_N, H_{tar}, H_{inj}, H_{sur}, H_E$ and Theorem 1, the clean-factor termination theorem (Theorem 2), and general bipartite termination (Corollary 1, proved directly without the auxiliary-graph reduction noted under Formalization Notes).
- **Section 4 (Size Bound)**: exact vertex decomposition of the terminal clean-factor graph $M$ and the linear size bound $|V(M)| \le \min(k \cdot 2^c \cdot c!,\, 2^k \cdot k! + 1) \cdot n$ (Theorem 3).

Algorithmic runtime discussions and empirical complex-network dataset runs in Sections 1 and 4 (citing external clique/biclique enumeration algorithms and an external non-terminating factor-series construction in Section 2.2), together with the open question in Section 5, are outside the formalized theorem statements.

## Module Overview

All Lean declarations reside inside `namespace Papers.arxiv_2103_04451` and are re-exported by `Papers/arxiv-2103.04451.lean`:

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2103.04451/PartiteGraph.lean` | Section 1.2 (Def. 1, $B(G)$) | `OrderedPartiteGraph`, `PartiteIso`, `IsBiclique`, `IsNonSimpleUpperBiclique`, `bipartiteOrderedPartite`, `vertexCliqueIncidence`, `isoBipartite` |
| `Papers/arxiv-2103.04451/CliqueIntersections.lean` | Section 3 (Defs. 8–9, Remarks 1–2, Lemma 1) | `finsetInter`, `familyClosure`, `containing`, `containingFamily`, `nonSimpleFamilyInters`, `cliqueInterFun`, `nonSimpleCliqueInters`, `maximalCliquesContaining`, `cliqueClosure`/`containingCliqueFamily` intersection closure |
| `Papers/arxiv-2103.04451/ChainBounds.lean` | Section 3 (Theorem 2), Section 4 (Theorem 3) | Chain-height bound, `strictNonemptyChains`, `card_strictNonemptyChains_le`, `minimalNonemptyClosure`, `card_minimalNonemptyClosure_le`, clique-degree bounds, `diamondGraph` & `pathGraph 3` witnesses |
| `Papers/arxiv-2103.04451/FactorOperators.lean` | Sections 1.2–3 (Definitions 2–7) | `maximalCandidates`, `factorise`, `PartiteGraphAt`, `factorSeries`, `SeriesTerminates`, `IsFactorEquivariant`, operator candidates and equivariance |
| `Papers/arxiv-2103.04451/SeriesExamples.lean` | Sections 1, 2.1 (Figures 1–2) | `wheelFourGraph` infinite weak-factor series and `exThreeGraph` 4-step terminating weak-factor series |
| `Papers/arxiv-2103.04451/CrownParticularise.lean` | Sections 2.2, 3 (Corollary 1) | `crownBipartite` factor-series termination for $1 \le n \le 3$ (`seriesTerminates_factorCandidates_crownBipartite_of_le_three`, `seriesTerminates_factorCandidates_crownBipartite_three`), `particulariseBipartite`, and counterexamples to the `B(G')` claim in the proof of Corollary 1 |
| `Papers/arxiv-2103.04451/SeriesLifting.lean` | Section 3 | `PartZero`, `PartOne`, `baseFamily`, vertex-clique bijection transport, step embeddings, and `cleanSeriesLift` |
| `Papers/arxiv-2103.04451/CleanFactorLevels.lean` | Section 3 (Lemma 2, Def. 10, Remark 3) | `cleanNbr0`, `cleanNbr1`, `cleanCharO`, `cleanCharSeq`, `cleanWSet`, `levels012Equiv`, `containing_cleanCharO_pred_eq_cleanNbr1` |
| `Papers/arxiv-2103.04451/CleanFactorStepHelpers.lean` | Section 3 (Theorem 1) | `CleanHN`, `CleanHTar`, `CleanHInj`, `CleanHSur`, `CleanHE` invariant predicates and shared step lemmas |
| `Papers/arxiv-2103.04451/CleanFactorBaseStep.lean` | Section 3 (Theorem 1) | Base step ($k = 3$) of the strong induction for $H_N, H_{tar}, H_{inj}, H_{sur}$ |
| `Papers/arxiv-2103.04451/CleanFactorInductiveStepN.lean` | Section 3 (Theorem 1) | Inductive step ($k \ge 4$) for $H_N(k)$, $H_{tar}(k)$, and $H_{inj}(k)$ |
| `Papers/arxiv-2103.04451/CleanFactorInductiveStepSurE.lean` | Section 3 (Theorem 1) | Inductive step ($k \ge 4$) for $H_{sur}(k)$, $H_E(k)$, and `cleanFactor_invariants` |
| `Papers/arxiv-2103.04451/CleanFactorBijection.lean` | Section 3 (Theorems 1–2, Corollary 1) | `cleanCharSeqVertexCliqueEquiv`, `cleanCharListVertexCliqueEquiv`, `seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence`, `seriesTerminates_cleanFactorCandidates` |
| `Papers/arxiv-2103.04451/CleanFactorExample.lean` | Section 3 (Figure 3) | `figCleanGraph` witness, maximal cliques, non-simple intersections $\mathcal{L}$, chain counts, and `23`-vertex terminal `5`-partite graph |
| `Papers/arxiv-2103.04451/CleanFactorSizeBound.lean` | Sections 3–4 (Lemma 2, Theorems 1 & 3) | Arbitrary-step level bijections, `cleanTerminalIndex`, `cleanTerminalGraph`, `card_terminalGraph_eq`, `card_terminalGraph_le`, `card_cleanTerminalGraph_le` |

## Formalization Notes

- **Particularisation step in the proof of Corollary 1 (`Multipartie.tex`, lines 750–752 and footnote 6, `arXiv:2103.04451v1`)**:
  - *Compiled source statement and proof sketch*: Corollary 1 states that iteratively applying the clean-factor operator starting from an arbitrary finite bipartite graph $H = (V_0, V_1, E)$ always terminates. Its proof constructs $H' = (V'_0, V_1, E')$ by adding, for each $y \in V_1$, one particularising vertex $x \in V'_0$ adjacent only to $y$, and writes that *"in $H'$, the sets of neighbours on $V'_0$ of vertices of $V_1$ are not pairwise included and it follows that $H'$ is the vertex-clique-incidence bipartite graph of some graph $G'$"* (with footnote 6 defining $G'$ on vertex set $V'_0$ with maximal cliques $\{N_{H'}(y) \mid y \in V_1\}$).
  - *Mathematical nuance*: While adding a private degree-$1$ neighbour in $V'_0$ for each $y \in V_1$ makes the neighbourhoods $\{N_{H'}(y) \mid y \in V_1\}$ pairwise incomparable under inclusion (so every $N_{H'}(y)$ is a maximal clique of $G'$), $\{N_{H'}(y) \mid y \in V_1\}$ need not exhaust all maximal cliques of $G'$. Specifically, when $H$ is the $3$-crown bipartite graph `Papers.arxiv_2103_04451.crownBipartite 3` (which satisfies all standing bipartite-graph hypotheses), the three upper neighbourhoods $\{1, 2\}, \{0, 2\}, \{0, 1\}$ on $V_0 = \{0, 1, 2\}$ force every pair in $\{0, 1, 2\}$ to be adjacent in $G'$, creating an extra maximal clique $\{0, 1, 2\}$ absent from $V_1$. Hence `Papers.arxiv_2103_04451.particulariseBipartite (Papers.arxiv_2103_04451.crownBipartite 3)` is not isomorphic—either as a plain simple graph or via a part-preserving isomorphism—to `Papers.arxiv_2103_04451.vertexCliqueIncidence G` for any finite nonempty simple graph $G$.
  - *Formalized counterexamples and direct proof*: Both counterexample statements are proved under standard Lean axioms in `Papers/arxiv-2103.04451/CrownParticularise.lean` (`Papers.arxiv_2103_04451.not_exists_iso_vertexCliqueIncidence_particularise_crownThree` and `Papers.arxiv_2103_04451.not_exists_partiteIso_vertexCliqueIncidence_particularise_crownThree`). Corollary 1 itself holds unconditionally for every finite ordered $2$-partite graph $H$ and is proved directly in `Papers/arxiv-2103.04451/CleanFactorBijection.lean` (`Papers.arxiv_2103_04451.seriesTerminates_cleanFactorCandidates` and `Papers.arxiv_2103_04451.factorSeries_cleanFactorCandidates_eq_none_of_card_lt`) by applying `Papers.arxiv_2103_04451.cleanFactor_invariants` and `Papers.arxiv_2103_04451.length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters` directly to the base neighborhood family `Papers.arxiv_2103_04451.baseFamily H`.
