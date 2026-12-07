# Harmonic Centrality in Some Graph Families (`arXiv:2111.12239v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jose Mari E. Ortega** and **Rolito G. Eballe**, *Harmonic Centrality in Some Graph Families*, `arXiv:2111.12239v2` (published in *Advances and Applications in Mathematical Sciences*, Vol. 21, Issue 5, March 2022, pp. 2581–2598).

## Formalization Notes

The notes below record mathematical discrepancies and proof details verified during the Lean 4 formalization of Jose Mari E. Ortega and Rolito G. Eballe, *Harmonic Centrality in Some Graph Families*, `arXiv:2111.12239v2` (`1_AAMS_Harm.tex`). Each item below is accompanied by a compiling witness on finite simple graphs under standard Lean axioms.

### 1. Theorem 3.10 (`1_AAMS_Harm.tex`, Section 2 and Theorem 3.10): Crown Graph $Cr_m$ Requires $m \ge 3$

- **Source text**: Section 2 and Theorem 3.10 of `1_AAMS_Harm.tex` state for the crown graph $Cr_m$ of order $2m$, with $V(Cr_m) = \{u_1, \dots, u_m\} \cup \{v_1, \dots, v_m\}$ and edges joining $u_i$ to $v_j$ whenever $i \neq j$, that
  $$\mathcal{H}_{Cr_m}(u_i) = \mathcal{H}_{Cr_m}(v_j) = \frac{9m - 7}{12m - 6},$$
  without specifying a lower bound on $m$ (unlike $C_m$, $F_m$, $W_m$, $Y_m$, $S_m$, and $H_m$). The proof uses that in $Cr_m$ the shortest-path distance from $u_i$ to every $u_k$ ($k \neq i$) is $2$ and the shortest-path distance from $u_i$ to $v_i$ is $3$.
- **Discrepancy at $m = 2$ (and $m = 1$)**: Definition 2.1 defines harmonic centrality on any nontrivial (not necessarily connected) finite simple graph. At $m = 2$, $Cr_2$ is a nontrivial $4$-vertex simple graph consisting of two disjoint edges $\{u_1, v_2\}$ and $\{u_2, v_1\}$ ($Cr_2 \cong 2 K_2$). Thus $u_1$ has no path to $u_2$ or $v_1$ (contributing $0$ rather than $\frac{1}{2} + \frac{1}{3}$), giving $\mathcal{R}_{Cr_2}(u_i) = 1$ and $\mathcal{H}_{Cr_2}(u_i) = \frac{1}{3}$, whereas $\frac{9m - 7}{12m - 6}$ evaluates at $m = 2$ to $\frac{11}{18}$. Similarly, at $m = 1$, $Cr_1 \cong \overline{K}_2$ is a $2$-vertex edgeless graph with $\mathcal{H}_{Cr_1}(u_1) = 0 \neq \frac{1}{3}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2111_12239.harmonicCentrality_crownGraph_two_ne` (`Papers/arxiv-2111.12239/BipartiteAndProducts.lean`): proves `(crownGraph 2).harmonicCentrality u = 1 / 3` and `(crownGraph 2).harmonicCentrality u ≠ (9 * 2 - 7) / (12 * 2 - 6)` for every vertex `u` of `crownGraph 2`.
  - `Papers.arxiv_2111_12239.harmonicCentrality_crownGraph_one_ne` (`Papers/arxiv-2111.12239/BipartiteAndProducts.lean`): proves `(crownGraph 1).harmonicCentrality u = 0` and `(crownGraph 1).harmonicCentrality u ≠ (9 * 1 - 7) / (12 * 1 - 6)`.
  - `Papers.arxiv_2111_12239.harmonicCentrality_crownGraph` (`Papers/arxiv-2111.12239/BipartiteAndProducts.lean`): proves the closed form `(9 * m - 7) / (12 * m - 6)` for all `3 ≤ m`.

### 2. Theorem 3.1 (`1_AAMS_Harm.tex`, Theorem 3.1): General Bounds Without Connectedness

- **Source text**: Theorem 3.1 of `1_AAMS_Harm.tex` states that $0 \le \mathcal{H}_G(u) \le 1$ for every vertex $u$ of a nontrivial finite simple graph $G$ (without assuming $G$ is connected).
- **Formalization note**: A vertex $u$ in a nontrivial finite simple graph can have a nonempty open neighborhood while $G$ is disconnected: on the $3$-vertex graph $K_2 \sqcup K_1$ with a single edge $\{0, 1\}$ and an isolated vertex $2$, vertex $0$ has $N_G(0) = \{1\} \neq \emptyset$, yet $G$ is disconnected and $\mathcal{H}_G(0) = \frac{1}{2}$. In Lean, `harmonicCentrality_bounds` establishes $0 \le \mathcal{H}_G(u) \le 1$ for all nontrivial finite simple graphs without assuming connectedness, because every vertex $x \notin N_G[u]$ satisfies $\frac{1}{d_G(u, x)} < 1$ whether $x$ is at distance $\ge 2$ or unreachable ($0 < 1$), and $N_G(u) \neq \emptyset$ already yields $\mathcal{R}_G(u) \ge 1 > 0$.
- **Lean witness and proof**:
  - `Papers.arxiv_2111_12239.exists_neighborSet_nonempty_not_connected` (`Papers/arxiv-2111.12239/GeneralResults.lean`): exhibits a $3$-vertex simple graph `G` and vertex `u` with `(G.neighborSet u).Nonempty`, `¬ G.Connected`, and `G.harmonicCentrality u = 1 / 2`.
  - `Papers.arxiv_2111_12239.harmonicCentrality_pos_of_neighborSet_nonempty` and `Papers.arxiv_2111_12239.harmonicCentrality_bounds` (`Papers/arxiv-2111.12239/GeneralResults.lean`): establish $0 < \mathcal{H}_G(u)$ when $N_G(u) \neq \emptyset$ and $0 \le \mathcal{H}_G(u) \le 1$ for all nontrivial finite simple graphs.

### 3. Proof of Theorem 3.4 (`1_AAMS_Harm.tex`, Proof of Theorem 3.4): Concluding Display Typographical Slips

- **Source text**: Theorem 3.4 of `1_AAMS_Harm.tex` states accurately for $P_m$ ($m \ge 2$) that $\mathcal{H}_{P_m}(u_i) = \frac{H_{m-1}}{m - 1}$ for $i \in \{1, m\}$ and $\mathcal{H}_{P_m}(u_i) = \frac{H_{i-1} + H_{m-i}}{m - 1}$ for $1 < i < m$. At the end of the proof, however, the penultimate display writes $H_{i-1} + H_{m-1}$ (in place of $H_{i-1} + H_{m-i}$ from the preceding line) and the concluding display writes $\frac{H_m}{m - 1}$ (in place of $\frac{H_{m-1}}{m - 1}$ from the theorem statement).
- **Lean verification**:
  - `Papers.arxiv_2111_12239.harmonicCentrality_pathGraph` and `Papers.arxiv_2111_12239.harmonicCentrality_pathGraph_oneIndexed` (`Papers/arxiv-2111.12239/PathsAndCycles.lean`): prove the theorem statement verbatim for all $m \ge 2$.
  - `Papers.arxiv_2111_12239.harmonicCentrality_pathGraph_three_witness` (`Papers/arxiv-2111.12239/PathsAndCycles.lean`): verifies on $P_3$ that $\mathcal{H}_{P_3}(u_1) = \frac{3}{4} \neq \frac{H_3}{2} = \frac{11}{12}$ and $\mathcal{R}_{P_3}(u_2) = 2 \neq H_1 + H_2 = \frac{5}{2}$.

## Source & Attribution

- **Title**: *Harmonic Centrality in Some Graph Families*
- **Author(s)**: Jose Mari E. Ortega, Rolito G. Eballe
- **Copyright**: Copyright © 2021 Jose Mari E. Ortega, Rolito G. Eballe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12239 (`arXiv:2111.12239v2`); DOI: https://doi.org/10.5281/zenodo.6396942; Advances and Applications in Mathematical Sciences, Volume 21, Issue 5, March 2022, Pages 2581-2598
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, figure-defined graph family and benchmark example, theorem, and corollary in `arXiv:2111.12239v2` (`1_AAMS_Harm.tex`) is formalized in Lean 4 inside `namespace Papers.arxiv_2111_12239` and exported via `Papers/arxiv-2111.12239.lean`.

- **Canonical carriers**: Built on `Mathlib`'s `SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.boxProd` (`G □ H`), `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `completeBipartiteGraph`, `SimpleGraph.starGraph`, and `harmonic : ℕ → ℚ`, together with `SimpleGraph.rawHarmonic` and `SimpleGraph.harmonicCentrality` (`PaperLib.Combinatorics.SimpleGraph.HarmonicCentrality`), `SimpleGraph.wheelGraph` (`PaperLib.Combinatorics.VertexSpan.Metric`), `SimpleGraph.crownGraph` (`PaperLib.Combinatorics.WeightedSpectrum.Graphs`), and `SimpleGraph.squareBookGraph` (`PaperLib.Combinatorics.SimpleGraph.SquareBook`).
- **Discrepancies & notes**: Theorem 3.10 (`Cr_m`) omits the connectivity lower bound $m \ge 3$ (failing on the $4$-vertex graph $Cr_2 \cong 2 K_2$, where $\mathcal{H}_{Cr_2}(u) = \frac{1}{3} \neq \frac{11}{18}$); see `## Formalization Notes` for full details and compiling counterexamples.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/HarmonicCentrality.lean` | Paper-independent theory of `SimpleGraph.rawHarmonic` and `SimpleGraph.harmonicCentrality`: metric/reachability rewrites, $[0, 1]$ bounds, isomorphism invariance, universal-vertex and completeness characterizations, universal-neighbor degree formulas, and Cartesian box-product formulas. |
| `Papers/arxiv-2111.12239/Defs.lean` | Bridges for Definitions 2.1–2.2 (`rawHarmonic_eq_sum_inv_dist`, `harmonicCentrality_eq_rawHarmonic_div`, `harmonicReal`), the Figure 1 caterpillar graph (`caterpillarFig1` on `Fin 10` with $\mathcal{H}_G(u) = \frac{2}{3}$), and Section 2 graph families (`fanGraph`, `ladderGraph`, `prismGraph`, `helmGraph`, plus bridges to `wheelGraph` and `squareBookGraph`). |
| `Papers/arxiv-2111.12239/GeneralResults.lean` | Theorem 3.1 ($0 \le \mathcal{H}_G(u) \le 1$ via closed-neighborhood decomposition), Theorem 3.2 ($\mathcal{H}_G(u) = 1 \iff \deg_G(u) = m - 1$), and Corollary 3.3 ($(\forall u, \mathcal{H}_G(u) = 1) \iff G = \top$, plus isomorphism to $K_m$). |
| `Papers/arxiv-2111.12239/PathsAndCycles.lean` | Closed-form unnormalized and normalized harmonic centrality for paths $P_m$ (Theorem 3.4), cycles $C_m$ (Theorem 3.5), fans $F_m$ (Theorem 3.6), and wheels $W_m$ (Theorem 3.7), in both canonical `Fin` / `Option (Fin m)` and integer-indexed forms. |
| `Papers/arxiv-2111.12239/BipartiteAndProducts.lean` | Closed-form harmonic centrality for complete bipartite graphs $K_{m,n}$ (Theorem 3.8), ladders $L_m = P_m \square P_2$ (Theorem 3.9), crowns $Cr_m$ for $m \ge 3$ together with $m \in \{1, 2\}$ counterexamples (Theorem 3.10), and prisms $Y_m = C_m \square P_2$ for $m \ge 3$ (Theorem 3.11). |
| `Papers/arxiv-2111.12239/StarsBooksHelms.lean` | Closed-form harmonic centrality for stars $S_m$ (Theorem 3.12), square books $B_m = S_m \square P_2$ (Theorem 3.13), and helms $H_m$ for $m \ge 3$ together with $m = 2$ sharpness witnesses (Theorem 3.14). |
| `Papers/arxiv-2111.12239.lean` | Top-level umbrella re-exporting all modules of the paper formalization. |

## Source-to-Lean Correspondence

| Source item (`1_AAMS_Harm.tex`) | Primary Lean declaration(s) |
|:--- |:--- |
| Definition 2.1 | `SimpleGraph.rawHarmonic`, `SimpleGraph.harmonicCentrality`, `Papers.arxiv_2111_12239.rawHarmonic_eq_sum_inv_dist`, `Papers.arxiv_2111_12239.harmonicCentrality_eq_rawHarmonic_div` |
| Figure 1 | `Papers.arxiv_2111_12239.caterpillarFig1`, `Papers.arxiv_2111_12239.harmonicCentrality_caterpillarFig1` |
| Definition 2.2 | `harmonic`, `Papers.arxiv_2111_12239.harmonicReal`, `Papers.arxiv_2111_12239.harmonicReal_eq_sum_Icc` |
| Theorem 3.1 | `Papers.arxiv_2111_12239.harmonicCentrality_bounds`, `Papers.arxiv_2111_12239.harmonicCentrality_eq_zero_of_neighborSet_eq_empty`, `Papers.arxiv_2111_12239.harmonicCentrality_pos_of_neighborSet_nonempty` |
| Theorem 3.2 | `Papers.arxiv_2111_12239.harmonicCentrality_eq_one_iff_degree_eq_card_sub_one`, `Papers.arxiv_2111_12239.harmonicCentrality_eq_one_iff_degree_eq_sub_one` |
| Corollary 3.3 | `Papers.arxiv_2111_12239.forall_harmonicCentrality_eq_one_iff_complete`, `Papers.arxiv_2111_12239.forall_harmonicCentrality_eq_one_iff_iso_completeGraph` |
| Theorem 3.4 ($P_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_pathGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_pathGraph_oneIndexed` |
| Theorem 3.5 ($C_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_cycleGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_cycleGraph_oneIndexed` |
| Theorem 3.6 ($F_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_fanGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_fanGraph_indexed` |
| Theorem 3.7 ($W_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_wheelGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_wheelGraph_indexed` |
| Theorem 3.8 ($K_{m,n}$) | `Papers.arxiv_2111_12239.harmonicCentrality_completeBipartiteGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_completeBipartiteGraph_inl`, `Papers.arxiv_2111_12239.harmonicCentrality_completeBipartiteGraph_inr` |
| Theorem 3.9 ($L_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_ladderGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_ladderGraph_oneBased` |
| Theorem 3.10 ($Cr_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_crownGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_crownGraph_two_ne` |
| Theorem 3.11 ($Y_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_prismGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_prismGraph_odd`, `Papers.arxiv_2111_12239.harmonicCentrality_prismGraph_even` |
| Theorem 3.12 ($S_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_starGraph_option`, `Papers.arxiv_2111_12239.harmonicCentrality_starGraph_center`, `Papers.arxiv_2111_12239.harmonicCentrality_starGraph_leaf` |
| Theorem 3.13 ($B_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_squareBookGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_starGraph_boxProd_pathGraph_two` |
| Theorem 3.14 ($H_m$) | `Papers.arxiv_2111_12239.harmonicCentrality_helmGraph`, `Papers.arxiv_2111_12239.harmonicCentrality_helmGraph_hub`, `Papers.arxiv_2111_12239.harmonicCentrality_helmGraph_rim`, `Papers.arxiv_2111_12239.harmonicCentrality_helmGraph_pendant` |
