# Role Coloring Bipartite Graphs (`arXiv:2102.01124`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Role Coloring Bipartite Graphs* by Sukanya Pandey and Vibha Sahlot
(`arXiv:2102.01124`). Every definition, observation, lemma, and theorem of the paper is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building directly on `Mathlib.Combinatorics.SimpleGraph.*` and the `Cslib` / `CslibFrontier`
complexity-theory framework (`P`, `NP`, `NPHard`, `NPComplete`, `ComputableInPolyTime`,
`CookLevin.SAT_npHard`, and `ThreeColoring_npHard`).

## Source & Attribution

- **Title**: *Role Coloring Bipartite Graphs*
- **Author(s)**: Sukanya Pandey, Vibha Sahlot
- **Copyright**: Copyright © 2021 Sukanya Pandey, Vibha Sahlot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01124 (`arXiv:2102.01124v2`); arXiv:2102.01124
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live inside `namespace Papers.arxiv_2102_01124`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Role graph, $R$-role & $k$-role coloring (§1–§2) | `RoleGraph`, `IsRRoleColoring`, `HasRRoleColoring`, `IsKRoleColoring`, `HasKRoleColoring`, `hasKRoleColoring_iff_exists_roleGraph`, `hasKRoleColoring_two_of_isBipartite` | `Defs.lean` |
| Observation 2.1 (`main.tex:331`) | `IsRRoleColoring.degree_le`, `IsKRoleColoring.degree_le` | `Defs.lean` |
| Observation 2.2 (`main.tex:334-337`) | `IsRRoleColoring.connected_roleGraph`, `IsKRoleColoring.connected_inducedRoleGraph` | `Defs.lean` |
| Background hardness: $3$-uniform hypergraph $2$- and $3$-coloring (`main.tex:316-321`) | `Hypergraph3Coloring2_npHard`, `Hypergraph3Coloring3_npHard` | `HypergraphHardness.lean` |
| `NP` membership (`main.tex:375`) | `KRoleColoring.mem_NP`, `BipartiteKRoleColoring.mem_NP`, `ConnectedBipartiteKRoleColoring.mem_NP`, `ConnectedBipartiteRRoleColoring.mem_NP`, `AlmostBipartiteKRoleColoring.mem_NP`, `ConnectedAlmostBipartiteKRoleColoring.mem_NP` | `MembershipNP.lean` |
| Lemma 3.1 (`\label{lem:equal3}`, `main.tex:381-383`) | `Lemma31.hasKRoleColoring_three_iff`, `ConnectedBipartiteKRoleColoring_three_npComplete`, `BipartiteKRoleColoring_three_npComplete` | `BipartiteNPCompleteness.lean` |
| Lemma 3.2 (`\label{lem:2}`, `main.tex:411-413`) | `Lemma32.hasKRoleColoring_four_iff`, `ConnectedBipartiteKRoleColoring_four_npComplete`, `BipartiteKRoleColoring_four_npComplete` | `BipartiteNPCompleteness.lean` |
| Lemma 3.3 (`\label{lem:>5rcol}`, `main.tex:480-482`) | `Lemma33.hasKRoleColoring_ge_five_iff`, `ConnectedBipartiteKRoleColoring_ge_five_npComplete`, `BipartiteKRoleColoring_ge_five_npComplete` | `BipartiteNPCompletenessHigh.lean` |
| **Theorem 3.1** (`\label{thm:1}`, `main.tex:371-373`) | `BipartiteKRoleColoring_npComplete`, `ConnectedBipartiteKRoleColoring_npComplete` | `BipartiteNPCompletenessHigh.lean` |
| Bipartite chain = $2K_2$-free bipartite (`main.tex:530`) | `isBipartiteChainWith_iff_isInducedTwoK2Free`, `isBipartiteChain_iff_isBipartite_and_isInducedTwoK2Free` | `BipartiteChainGraphs.lean` |
| **Theorem 4.1 (characterization)** (`\label{thm:bichain}`, `main.tex:538-547`) | `hasKRoleColoring_three_iff_of_isBipartiteChainWith` | `BipartiteChainGraphs.lean` |
| **Theorem 4.1 (polynomial-time decidability)** (`\label{thm:bichain}`, `main.tex:549`) | `hasKRoleColoring_three_iff_degree_of_isBipartiteChain`, `isBipartiteChain_iff_noC3_noC5_twoK2Free`, `BipartiteChainThreeRoleColoring_mem_P` | `BipartiteChainPolyTime.lean` |
| Cited Fiala–Paulusma (2005) hardness (`main.tex:641`) | `ConnectedBipartiteRRoleColoring_roleK2Loop_npComplete` | `AlmostBipartite.lean` |
| **Theorem 5.1** (`\label{thm:6}`, `main.tex:637-639`) | `AlmostBipartiteVertexTwoRoleColoring_npComplete`, `AlmostBipartiteEdgeTwoRoleColoring_npComplete`, `AlmostBipartiteTwoRoleColoring_npComplete`, `ConnectedAlmostBipartiteTwoRoleColoring_npComplete` | `AlmostBipartite.lean` |
| Non-vacuity & intermediate-reduction witnesses | `paperExtension_counterexample_C8`, `section5_nonvacuity_witnesses` | `AlmostBipartiteCounterexample.lean`, `AlmostBipartite.lean` |

## Module Structure

- `Papers/arxiv_2102_01124.lean` — Root entry point re-exporting all nine submodules.
- `Papers/arxiv_2102_01124/Defs.lean` — Core definitions of role graphs, $k$- and $R$-role
  colorings, Observations 2.1–2.2, bipartite chain and almost bipartite graph predicates, and
  complexity-theoretic languages on `Cslib.Complexity.Graph`.
- `Papers/arxiv_2102_01124/MembershipNP.lean` — Polynomial-time verifier proofs showing every
  decision problem in the paper lies in `NP`.
- `Papers/arxiv_2102_01124/HypergraphHardness.lean` — Self-contained `NP`-hardness proofs for
  connected $3$-uniform hypergraph $2$- and $3$-coloring via polynomial-time reductions from
  `Cslib.Complexity.ThreeColoring_npHard`.
- `Papers/arxiv_2102_01124/BipartiteNPCompleteness.lean` — Shared incidence-graph primitives and
  proofs of Lemma 3.1 ($k = 3$) and Lemma 3.2 ($k = 4$).
- `Papers/arxiv_2102_01124/BipartiteNPCompletenessHigh.lean` — Proof of Lemma 3.3 ($k \ge 5$) and
  the unified statement of Theorem 3.1 ($k \ge 3$).
- `Papers/arxiv_2102_01124/BipartiteChainGraphs.lean` — Equivalence between neighborhood-ordered
  bipartite chain graphs and $2K_2$-free bipartite graphs, plus the full five-case structural
  characterization in Theorem 4.1.
- `Papers/arxiv_2102_01124/BipartiteChainPolyTime.lean` — Degree-based reformulation, forbidden
  induced subgraph characterization (`C_3`-, `C_5`-, and `2K_2`-free), and polynomial-time
  decidability (`∈ P encGraph`) for Theorem 4.1.
- `Papers/arxiv_2102_01124/AlmostBipartiteCounterexample.lean` — Definition of `roleK2Loop`,
  formalization of `paperExtension` (`main.tex:654`), the $C_8$ counterexample witness
  `paperExtension_counterexample_C8`, and the fixed NO-instance graphs `k2NoGraph` and
  `triNoGraph`.
- `Papers/arxiv_2102_01124/AlmostBipartite.lean` — Unified polynomial-time reduction from
  `CookLevin.SAT_npHard` proving both the Fiala–Paulusma (2005) hardness of `roleK2Loop`-role
  coloring on connected bipartite graphs and Theorem 5.1 ($2$-role coloring on $d$-almost
  bipartite graphs, for every $d \ge 1$).

## Proof Highlights

- **Full converse in Theorem 4.1 (`main.tex:538-550`):** When none of the five conditions holds,
  a connected bipartite chain graph with $|V| \ge 3$ is either isomorphic to $P_4$
  ($|X| = |Y| = 2$) or a double-star ($|X| = 2$, $|Y| > 2$, $|U_X| = 1$, $|Y \setminus P_Y| = 1$,
  up to swapping $X$ and $Y$). `hasKRoleColoring_three_iff_of_isBipartiteChainWith` in
  `Papers/arxiv_2102_01124/BipartiteChainGraphs.lean` proves non-$3$-role-colorability in both
  cases.
- **Unconditional proofs of cited background hardness results:** Both external `NP`-hardness
  results cited in the paper—connected $3$-uniform hypergraph $2$- and $3$-coloring
  (`main.tex:316-321`) and `roleK2Loop`-role coloring on connected bipartite graphs
  (`main.tex:641`)—are proved unconditionally from `ThreeColoring_npHard` and
  `CookLevin.SAT_npHard` under standard Lean axioms (`Hypergraph3Coloring2_npHard`,
  `Hypergraph3Coloring3_npHard`, and `ConnectedBipartiteRRoleColoring_roleK2Loop_npComplete`),
  with no external axioms or megatheorems.

## Formalization Notes

- **Intermediate reduction gadget in the proof of Theorem 5.1 (`main.tex:653-664`, `arXiv:2102.01124`):**
  Theorem 5.1 itself (`\label{thm:6}`, `main.tex:637-639`) holds as stated and is proved
  unconditionally in `Papers.arxiv_2102_01124.AlmostBipartite` for every constant $d \ge 1$
  (under vertex deletion, edge deletion, the combined definition, and with connectivity).
  However, the intermediate reduction gadget in `main.tex:654-664` (`paperExtension G x`,
  attaching three new vertices $a, b, c$ with edges $(a,b),(a,c),(x,a),(x,b)$ to a vertex $x$ of
  a connected bipartite graph $G$) does not preserve non-colorability in the converse direction
  (`Subcase 2`, `main.tex:661-662`): when $\alpha'(x) = 1$, $\alpha'(a) = 1$, and
  $\alpha'(b) = 2$, the vertex $x$ already receives a color-$1$ neighbor from $a$, so $x$ need
  not have a color-$1$ neighbor inside $G$, and the restriction of $\alpha'$ to $G$ can fail to
  be an $R$-role coloring of $G$.

  This is witnessed under standard Lean axioms by
  `Papers.arxiv_2102_01124.paperExtension_counterexample_C8`
  (`Papers/arxiv_2102_01124/AlmostBipartiteCounterexample.lean`): the $8$-cycle `cycle8` is
  connected, bipartite, and $2$-regular (non-degenerate), and admits no `roleK2Loop`-role
  coloring (any `roleK2Loop`-role coloring of a cycle forces color-$1$ vertices to occur with
  period $3$, incompatible with length $8$), yet `paperExtension cycle8 0` admits both a
  `roleK2Loop`-role coloring and a $2$-role coloring. To prove Theorem 5.1 unconditionally,
  `Papers/arxiv_2102_01124/AlmostBipartite.lean` constructs a direct polynomial-time reduction
  `SatReduction.reduceGraph` from `CookLevin.SAT_npHard` with an anchor gadget (`triAnchor = false`
  for a $P_4$ anchor yielding connected bipartite graphs, and `triAnchor = true` for a triangle
  anchor yielding connected $1$-vertex- and $1$-edge-almost-bipartite graphs), simultaneously
  proving both the cited Fiala–Paulusma (2005) hardness (`ConnectedBipartiteRRoleColoring_roleK2Loop_npComplete`)
  and all four versions of Theorem 5.1.
