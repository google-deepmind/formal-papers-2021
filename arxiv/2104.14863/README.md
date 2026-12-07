# Reconstruction of hypergraphs from line graphs and degree sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All observations below concern the staged compiled source `main.tex` (`arXiv:2104.14863`, no `arxiv_metadata.json` version record is present in the staged directory).

### 1. Inclusion-Maximal Claw Step in the Proof of Lemma 2.6 (`lem1`)

- **Source location**: `main.tex`, Section 2, Lemma 2.6 (``), Case 1 (lines 341–352).
- **Note**: Starting from an edge $xy \in E(G)$ and a maximal claw $\langle x; y, w_1, \dots, w_r \rangle$ at $x$ containing $y$ (with $r > 0$), the proof extends $\langle x; w_1, \dots, w_r \rangle$ to a maximal claw $\langle x; w_1, \dots, w_r, v_1, \dots, v_s \rangle$ at $x$, sets $z = v_s$, discards from $N(\{x, z\})$ all neighbors of $\{w_1, \dots, w_r, v_1, \dots, v_{s-1}\}$, and concludes that the surviving vertices form a clique together with $x, y, z$. Under inclusion-maximality alone (rather than maximum cardinality), two issues occur:
  1. Even when $G \in L_k^{(p)}$, $\mathcal{F}(p, k)$-free, and $\delta_e(G) \ge f(k, p)$, the surviving subset of $N(\{x, z\})$ need not be a clique when $\langle x; w_1, \dots, w_r, v_1, \dots, v_s \rangle$ is only inclusion-maximal, because two non-adjacent vertices $a_1, a_2$ in that surviving set can replace $v_s$ to produce a larger claw unless $\langle x; w_1, \dots, v_s \rangle$ has maximum cardinality among claws extending $\{w_1, \dots, w_r\}$.
  2. When $z \neq y$, the resulting clique contains $\{x, z\}$ and all surviving neighbors, which need not include $y$ unless the claw construction forces $y$ into the clique (for example via an inclusion-maximal independent set $I_0 \subseteq N(x)$ containing $y$ followed by a maximum-cardinality independent set $I \subseteq N(x)$ containing $I_0 \setminus \{y\}$).
- **Lean counterexample**: `counterHypergraph` and `lemma_2_6_case1_maximal_claw_counterexample` in [`Errata.lean`](Papers/arxiv_2104_14863/Errata.lean) construct an explicit $3$-uniform multi-hypergraph of multiplicity $3$ on $499$ vertices and $250$ hyperedges whose line graph $G = L(H)$ satisfies $G \in L_3^{(3)}$, `HasNoForbiddenInduced 3 3 G`, and $\delta_e(G) \ge f(3, 3) = 82$, yet exhibits two inclusion-maximal $2$-claws $\langle x; y, w_1 \rangle$ and $\langle x; w_1, z \rangle$ whose surviving subset $N(\{x, z\}) \setminus N(w_1)$ contains at least $82 \ge 82 - 2 \cdot 26$ vertices (`counterCa 0` and `counterCb 0`) that are not adjacent.
- **Resolution in formalization**: The statement of Lemma 2.6 itself holds as stated and is proved in `exists_clique_ge_of_edge` ([`KrauszAndMain.lean`](Papers/arxiv_2104_14863/KrauszAndMain.lean)) by choosing an inclusion-maximal independent set $I_0 \subseteq N(x)$ containing $y$ and a maximum-cardinality independent set $I \subseteq N(x)$ containing $I_0 \setminus \{y\}$, and selecting $z \in I \setminus (I_0 \setminus \{y\})$.

### 2. Arithmetic Slip at $z = y$ in Lemma 2.6 (`lem1`)

- **Source location**: `main.tex`, Section 2, Lemma 2.6 (``), line 348.
- **Note**: In the case $z = y$, the text subtracts an additional $1$ from $f(k, p) - (k - 1)(pk^2 - 1)$ to obtain $p k^2 + (p - 2)k - 1$ surviving vertices, and then adjoins $\{x, y, z\}$ to reach $p k^2 + (p - 2)k + 2$. Because $\{x, y, z\} = \{x, y\}$ has only two distinct vertices when $z = y$ (and neither $x$ nor $z$ lies in $N(\{x, z\})$), adding $\{x, y, z\}$ to $p k^2 + (p - 2)k - 1$ vertices yields at most $p k^2 + (p - 2)k + 1 < p k^2 + (p - 2)k + 2$.
- **Lean verification**: Proved for all $k \ge 2$ and $p \ge 1$ in `lemma_2_6_z_eq_y_arithmetic_eq`, `lemma_2_6_z_eq_y_arithmetic_gap`, and `lemma_2_6_z_eq_y_arithmetic_repaired` ([`Errata.lean`](Papers/arxiv_2104_14863/Errata.lean)), showing that omitting the extra $- 1$ recovers the full bound $p k^2 + (p - 2)k + 2$.

### 3. Minor Typographical Notes (Handled Directly)

- **Lemma 2.5 (`necessary`, lines 275 and 278)**: Line 275 writes $pk^2 + 1$ in place of $pk + 1$, and line 278 writes $|V(K_1) \cap V(K_2)| \ge kp + 1$ in place of $p + 1$ (matching line 249 of $\mathcal{F}_3(p, k)$ and line 281).
- **Corollary 3.1 (`deg_hyp`, lines 465–468)**: Line 467 writes $d \mid kN$ in place of $k \mid dN$ (cf. lines 402 and 460). The proof's union $\bigcup_{i = 1}^{dN / L} \mathcal{S}_i$ of distinct partition classes applies when $d \le \binom{N - 1}{k - 1}$ (which is also necessary and sufficient alongside $k \mid dN$ for *simple* $k$-uniform hypergraphs, as formalized in `exists_regular_uniform_hypergraph_iff` in [`DegreeSequence.lean`](Papers/arxiv_2104_14863/DegreeSequence.lean)); for multi-hypergraphs with larger $d$ and $k \mid dN$, repeating classes cyclically yields a $d$-regular $k$-uniform multi-hypergraph (`exists_regular_uniform_multiHypergraph_iff`).

## Source & Attribution

- **Title**: *Reconstruction of hypergraphs from line graphs and degree sequences*
- **Author(s)**: Amitava Bhattacharya, Aloysius Godinho, Pritam Majumder, Navin Singhi
- **Copyright**: Copyright © 2021 Amitava Bhattacharya, Aloysius Godinho, Pritam Majumder, Navin Singhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14863 (`arXiv:2104.14863v1`); staged `main.tex` and `SOURCE_LICENSE.txt` (`Publication Date: 2021-04-30`; `Journal: arXiv math.CO (2021)`), without an `arxiv_metadata.json` version record.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of the staged source `main.tex` (`arXiv:2104.14863`, without an `arxiv_metadata.json` version record) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Hypergraph carrier model**: Section 1 defines a hypergraph as a family of nonempty vertex subsets (allowing parallel edges, as in the paper's Bermond–Meyer discussion and Proposition 2.1 clique-cover reconstruction). This formalization models finite multi-hypergraphs via `MultiHypergraph` (`PaperLib/Combinatorics/Hypergraph/MultiHypergraph.lean`), its intersection line graph and pair degrees (`PaperLib/Combinatorics/Hypergraph/MultiLineGraph.lean`), and simple `k`-uniform hypergraphs via `TauCeti.UniformHypergraph` (`TauCeti/Combinatorics/Hypergraph/Basic.lean`).
- **Threshold polynomial normalization**: In Lean's natural numbers, `p - 3` and `p - 2` truncate at `p = 1, 2`. The natural-number thresholds `thresholdPoly k p = p * k ^ 3 + p * k + 1 - 3 * k` and `cliqueThreshold k p = p * k ^ 2 + p * k + 2 - 2 * k` avoid truncation and match the bivariate integer polynomial `thresholdMvPoly = X 1 * X 0 ^ 3 + (X 1 - 3) * X 0 + 1` (of total degree at most `4`) for all `k, p ≥ 1`.
- **Constant degree sequences (multi vs. simple)**: Corollary 3.1 holds as `k ∣ d * N` for `d`-regular `k`-uniform multi-hypergraphs (`2 ≤ k ≤ N`), whereas simple `k`-uniform hypergraphs additionally require `d ≤ (N - 1).choose (k - 1)` (both proved in `DegreeSequence.lean`, alongside an explicit `(N, k, d) = (4, 2, 4)` separation witness). Polynomial-time algorithmic complexity remarks in Section 3 are outside the scope of this existential formalization.
- **Proof repairs in Lemma 2.6**: The statement of Lemma 2.6 (`exists_clique_ge_of_edge`) is true and fully proved; two discrepancies in the proof text (use of an inclusion-maximal rather than maximum-cardinality claw, and an extra `- 1` in the `z = y` count) are documented with compiling counterexamples in `## Formalization Notes` and `Errata.lean`.

## Module Map & Source Correspondence

- **Umbrella**: [`Papers/arxiv_2104_14863.lean`](Papers/arxiv_2104_14863/)
- [`Defs.lean`](Papers/arxiv_2104_14863/Defs.lean) — Section 1 & Section 2 setup: `InLineGraphClass`, `commonNeighbors`, `edgeDegree`, `HasMinEdgeDegree`, `thresholdPoly`, `thresholdMvPoly`, `cliqueThreshold`, `IsMaximalClique`, `clawGraph`, `IsF1Graph`, `IsF2Graph`, `IsF3Graph`, `forbiddenFamily`, `HasNoForbiddenInduced`.
- [`ClawsAndCliques.lean`](Papers/arxiv_2104_14863/ClawsAndCliques.lean) — Section 2 necessary conditions:
  - Lemma 2.1: `isInducedSubgraphFree_claw_of_inLineGraphClass`
  - Lemma 2.2 (`nonadj`): `card_commonNeighbors_pair_le_of_inLineGraphClass`
  - Lemma 2.3 (`uniqie`): `exists_mem_inc_of_isClique_large`
  - Lemma 2.4 (`commonality`): `card_adj_le_of_isMaximalClique_notMem`
  - Lemma 2.5 (`necessary`): `hasNoForbiddenInduced_of_inLineGraphClass`
- [`KrauszAndMain.lean`](Papers/arxiv_2104_14863/KrauszAndMain.lean) — Section 1–2 main characterization and non-vacuity witnesses:
  - Proposition 2.1 (`prop`): `inLineGraphClass_iff_exists_cliqueCollection`
  - Lemma 2.6 (`lem1`): `exists_clique_ge_of_edge`
  - Lemma 2.7 (`join`): `card_adj_maximalClique_le_of_notMem`
  - Lemma 2.8 (`lem2`): `card_maximalCliques_containing_le`
  - Lemma 2.9 (`lem3`): `card_inter_maximalCliques_le`
  - Theorem 1.1 (`main`): `inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree`, `exists_thresholdPoly_deg_le_four_char`
  - Intended-domain witnesses at `(k, p) = (2, 1)`: `witness_top_fin_seven_inLineGraphClass`, `witness_top_fin_eight_sub_edge`
- [`DegreeSequence.lean`](Papers/arxiv_2104_14863/DegreeSequence.lean) — Section 3 generalized Baranyai partitions and regular degree sequences:
  - Theorem 3.1 (`partition`): `baranyai_generalized_partition_prefix`, `baranyai_generalized_partition` (via `TauCeti.Flow.exists_integerRounding`)
  - Corollary 3.1 (`deg_hyp`): `exists_regular_uniform_multiHypergraph_iff`, `exists_regular_uniform_hypergraph_iff`, `regular_uniform_multi_vs_simple_sharpness`
- [`Errata.lean`](Papers/arxiv_2104_14863/Errata.lean) — Counterexamples and arithmetic gaps documented in `## Formalization Notes`.
