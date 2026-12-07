# On $r$-Dynamic Coloring on Lexicographic Product of Star Graphs (`arXiv:2105.08225`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, and remarks of **Gomathi C S, Mohanapriya N, and Vernold Vivin J**, *"On $r$-dynamic coloring on lexicographic product of star graphs"* (`arXiv:2105.08225`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conditional hypotheses.

## Formalization Notes

**Paper**: Gomathi C S, Mohanapriya N, Vernold Vivin J, *"On $r$-dynamic coloring on lexicographic product of star graphs"*, `arXiv:2105.08225` (submitted 2021-05-17, `main.tex`).

The notes below record minor typographical and boundary discrepancies encountered while formalizing the compiled TeX of `arXiv:2105.08225`, together with the corresponding Lean 4 witnesses in `Papers/arxiv_2105_08225/ErrataCounterexamples.lean` and the amended statements in `Papers/arxiv_2105_08225/PathStarFamily.lean` and `Papers/arxiv_2105_08225/CompletePath.lean`.

---

### 1. Case 6 Path-Length Condition `l ≤ 2` vs. `l ≠ 2` in Theorems 2, 3, and 4

- **Location**: `main.tex`, Theorem 2 (line 158 and proof line 237), Theorem 3 (line 263 and proof line 341), and Theorem 4 (line 364).
- **Printed statement**: Under the standing assumptions $r \ge 1$, $l \ge 2$, and $m \ge 3$, Case 6 of Theorems 2, 3, and 4 specifies the condition $\Delta - m + 2 \le r \le \Delta, ~ l \le 2$ with values $3m$, $3(2m + 1)$, and $3(3m + 1)$, respectively.
- **Note**: Under $l \ge 2$, the inequality $l \le 2$ forces $l = 2$. At $l = 2$ and $m \ge 3$, the interval $\Delta - m + 2 \le r \le \Delta$ is nonempty ($\Delta(P_2[K_{1,m}]) = 2m - 1$, $\Delta(P_2[K_{1,m,m}]) = 3m + 1$, $\Delta(P_2[K_{1,m,m,m}]) = 4m + 1$), and $P_2[H]$ has only $2|V(H)|$ vertices; Case 3 already evaluates $\chi_r(P_2[H]) = 2|V(H)|$ across $\delta \le r \le \Delta$. Conversely, for $l \ge 3$ ($l \ne 2$), no case in the printed display covers $\Delta - m + 2 \le r \le \Delta$.
- **Lean witnesses**:
  - `Papers.arxiv_2105_08225.errata_theorem_2_case_6_l_eq_2` ($l = 2, m = 3, r = 4 \in [4, 5]$: $\chi_4(P_2[K_{1,3}]) = 6 \ne 9$).
  - `Papers.arxiv_2105_08225.errata_theorem_3_case_6_l_eq_2` ($l = 2, m = 3, r = 9 \in [9, 10]$: $\chi_9(P_2[K_{1,3,3}]) = 14 \ne 21$).
  - `Papers.arxiv_2105_08225.errata_theorem_4_case_6_l_eq_2` ($l = 2, m = 3, r = 12 \in [12, 13]$: $\chi_{12}(P_2[K_{1,3,3,3}]) = 20 \ne 30$).
- **Resolution**: Replaced $l \le 2$ in Case 6 by $l \ne 2$ (equivalently $l \ge 3$) in `paper_theorem_2_by_degree`, `paper_theorem_3_by_degree`, and `paper_theorem_4_by_degree` (and in closed form in `paper_theorem_2`, `paper_theorem_3`, and `paper_theorem_4`, with explicit increments $i = r - 2$ in Case 2 and $i = r - \delta$ in Case 5).

---

### 2. Vertex Count and Modulo-3 Fiber Block Partition in the Proof of Theorem 2

- **Location**: `main.tex`, proof of Theorem 2, lines 167 and 240–245.
- **Printed text**: Line 167 writes $|V(P_l[K_{1,m}])| = (l - 1) \times (m - 1)$, and lines 242–243 assign color set $\{1, 2, \dots, m\}$ to fibers $j \equiv 0 \pmod 3$ and $\{m, m + 1, \dots, 2m\}$ to fibers $j \equiv 1 \pmod 3$, which overlap at color $m$ across adjacent path vertices $q_0$ and $q_1$.
- **Lean witnesses**:
  - `Papers.arxiv_2105_08225.errata_theorem_2_order_formula` ($|V(P_2[K_{1,3}])| = 6 \ne (2 - 1)(3 - 1)$).
  - `Papers.arxiv_2105_08225.errata_theorem_2_case_6_color_overlap` (any map assigning a common color across fibers $0$ and $1$ of $P_3[K_{1,3}]$ is not a proper coloring).
- **Resolution**: `PathStarGeneral.lean` uses pairwise disjoint fiber blocks $\{1, \dots, m\}$, $\{m + 1, \dots, 2m\}$, and $\{2m + 1, \dots, 3m\}$ (`(j % 3) * |W| + e(w)`), matching the intended $3m$-coloring of Theorem 2.

---

### 3. Boundary Case $l = 2$ in Remark 1

- **Location**: `main.tex`, Remark 1, lines 250–252.
- **Printed statement**: For $l \ge 2$ and $m = 2$, states $\chi_r(P_l[K_{1,2}]) = 4$ for $1 \le r \le 3$, $\chi_4(P_l[K_{1,2}]) = 5$, $\chi_5(P_l[K_{1,2}]) = 6$, $\delta = 3$, and $\Delta = 5$.
- **Note**: While $\delta = 3$ and $\chi_r(P_l[K_{1,2}]) = 4$ ($1 \le r \le 3$) hold for all $l \ge 2$, at $l = 2$ the graph $P_2[K_{1,2}]$ is isomorphic to $K_4$ on $4$ vertices and therefore has $\Delta(P_2[K_{1,2}]) = 3$ and $\chi_4(P_2[K_{1,2}]) = \chi_5(P_2[K_{1,2}]) = 4$. For $l \ge 3$ and $m = 2$, $\Delta = 5$, $\chi_4 = 5$, and $\chi_5 = 6$ hold as stated.
- **Lean witness**: `Papers.arxiv_2105_08225.errata_remark_1_l_eq_2`.
- **Resolution**: `paper_remark_1_degrees` and `paper_remark_1` establish both the $l = 2$ values ($\Delta = 3$, $\chi_r = 4$ for all $r \ge 1$) and the $l \ge 3$ values ($\Delta = 5$, $\chi_4 = 5$, $\chi_r = 6$ for $r \ge 5$).

---

### 4. Proof Argument of Lemma 5 and Final Identity Subscript in Remark 2

- **Location**: `main.tex`, proof of Lemma 5 (lines 384–386) and Remark 2 (line 441).
- **Printed text**:
  1. In the proof of Lemma 5 (line 386), applying the maximum-degree lower bound of Lemma 1 at $r \ge \Delta(K_m[P_n]) = (m - 1)n + 2$ gives $\min\{r, \Delta\} + 1 = (m - 1)n + 3$, which is strictly smaller than $mn$ whenever $m \ge 3$ and $n \ge 4$ (similarly, line 384 substitutes $r = 2m - 1$ to bound smaller values $1 \le r < 2m - 1$).
  2. In Remark 2 (line 441), where $n = 2$ and $m \ge 3$ are fixed, the closing identity writes $\chi_r(K_m[P_2]) = \chi_r(P_2[K_n])$ with subscript $n$ instead of $m$.
- **Lean witnesses**:
  - `Papers.arxiv_2105_08225.errata_lemma_5_maxDegree_bound_insufficient` (on $K_3[P_4]$ at $r = 10 = \Delta$, $\min\{10, \Delta\} + 1 = 11 < 12 = \chi_{10}(K_3[P_4])$).
  - `Papers.arxiv_2105_08225.errata_remark_2_subscript_n_eq_2` (at $m = 3, n = 2, r = 1$, $\chi_1(K_3[P_2]) = 6 \ne 4 = \chi_1(P_2[K_2])$).
- **Resolution**: The statement of Lemma 5 holds unconditionally and is proved in `paper_lemma_5` by combining pairwise disjointness of the $m$ fibers of $K_m[P_n]$ with leaf-degree neighborhood counting; `paper_remark_2` proves $\chi_r(K_m[P_2]) = 2m = \chi_r(P_2[K_m])$.

## Source & Attribution

- **Title**: *On $r$-dynamic coloring on lexicographic product of star graphs*
- **Author(s)**: Gomathi C S, Mohanapriya N, Vernold Vivin J
- **Copyright**: Copyright © 2021 Gomathi C S, Mohanapriya N, Vernold Vivin J (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08225 (`arXiv:2105.08225v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every lemma, theorem, and remark of Sections 2 and 3 of `arXiv:2105.08225` is formalized on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.lexProd`, `SimpleGraph.chromaticNumber`, and `SimpleGraph.rDynamicChromaticNumber`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the paper's notation (`main.tex`, lines 113, 165, 269, 367):
- $K_{1,m}$ denotes the star tree on $m$ vertices $\{s_0, \dots, s_{m-1}\}$ with $m - 1$ leaves (`starGraph (⟨0, _⟩ : Fin m)`).
- $K_{1,m,m}$ denotes the subdivided double-star tree on $2m + 1$ vertices and $2m$ edges (`doubleStarGraph m`).
- $K_{1,m,m,m}$ denotes the subdivided triple-star tree on $3m + 1$ vertices and $3m$ edges (`tripleStarGraph m`).

Minor typographical and boundary discrepancies in the source (such as the `l ≤ 2` condition in Case 6 of Theorems 2–4, the `l = 2` boundary in Remark 1, and the `K_n` subscript in Remark 2) are documented with compiling witnesses in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Map

| File | Mathematical Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/DynamicColoring.lean` | General theory of $r$-dynamic colorings (`SimpleGraph.IsRDynamicAt`, `SimpleGraph.IsRDynamicColoring`, `SimpleGraph.RDynamicColorable`, `SimpleGraph.rDynamicChromaticNumber`), isomorphism invariance, monotonicity, maximum-degree lower bound, stabilization above $\Delta(G)$, and exact evaluations on edgeless, complete, and cycle graphs. |
| `PaperLib/Combinatorics/SimpleGraph/LexProductColoring.lean` | Geller–Stahl lower bound, Klavžar submultiplicative upper bound and complete-fiber reduction for $\chi(G[H])$, and fiber color-set decompositions for $r$-dynamic colorings of lexicographic products. |
| `Papers/arxiv_2105_08225/Preliminaries.lean` | Constructions and degree, edge-count, connectivity, tree, and bipartiteness APIs for `pathGraph`, `starGraph`, `doubleStarGraph`, and `tripleStarGraph`, together with Section 2's Lemma 1, Theorem 1, and Lemmas 2–4. |
| `Papers/arxiv_2105_08225/PathStarGeneral.lean` | Unified exact $r$-dynamic chromatic number theorem `rDynamicChromaticNumber_pathGraph_lexProd` for `(pathGraph l).lexProd H` when $H$ is finite, bipartite, has no isolated vertices, and possesses a degree-$1$ vertex. |
| `Papers/arxiv_2105_08225/PathStarFamily.lean` | Instantiations proving Theorem 2 (`paper_theorem_2`, `paper_theorem_2_by_degree`), Remark 1 (`paper_remark_1_degrees`, `paper_remark_1`), Theorem 3 (`paper_theorem_3`, `paper_theorem_3_by_degree`), and Theorem 4 (`paper_theorem_4`, `paper_theorem_4_by_degree`). |
| `Papers/arxiv_2105_08225/CompletePath.lean` | Exact evaluation of $\chi_r(K_m[P_n])$ and $\chi_r(K_m[P_2])$: `(m - 1)`-fold step repetition (`completePathStep_repeats_m_sub_one_times`), Lemma 5 (`paper_lemma_5`, `paper_lemma_5_by_degree`), Theorem 5 (`paper_theorem_5`, `paper_theorem_5_by_degree`), and Remark 2 (`paper_remark_2_iso_complete`, `paper_remark_2_degrees`, `paper_remark_2`). |
| `Papers/arxiv_2105_08225/ErrataCounterexamples.lean` | Compiling witnesses for all items in `## Formalization Notes` and concrete evaluations across all regimes of Theorems 2–5. |
| `Papers/arxiv_2105_08225.lean` | Top-level umbrella module exporting `Papers.arxiv_2105_08225`. |
