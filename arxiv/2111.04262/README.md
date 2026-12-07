# Vertex and Mixed $k$-Diameter Component Connectivity (`arXiv:2111.04262v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Vertex and Mixed $k$-Diameter Component Connectivity"* by Adam Buzzard
and Nathan Shank (`arXiv:2111.04262v1`).

## Formalization Notes

- **Section 3.5 statement discrepancies**: Two boundary and algebraic items in
  Section 3.5 of `arXiv:2111.04262v1` are documented with compiling Lean counterexamples and sharp
  amended statements below: the introductory edge-count expression on line 246 (which
  equals $r \lvert E(T_{r, l}) \rvert$ rather than $\lvert E(T_{r, l}) \rvert$) and the branching
  assumption $r \ge 2$ required for Lemma 3.1 and Theorem 3.5 (paired with the exact $r = 1$
  formula $CV_k(T_{1, l}) = \lfloor (l + 1) / (k + 1) \rfloor$).
- **Boundary $p = 0$ in Section 4.2 (Theorem 4.2)**: In Section 4.2, the theorem header
  quantifies over all nonnegative integers $p \le CV_k(C_n)$, whereas the third case of the display
  writes $0 < p < \lfloor \frac{n + k}{k + 1} \rfloor$. At $p = 0$ with $k \le \lfloor n / 2 \rfloor$,
  $CM_k(C_n, 0) = CE_k(C_n) = \lfloor \frac{n - 1}{k} \rfloor + 1$ satisfies the same expression
  $\lfloor \frac{n - p(k + 1) - 1}{k} \rfloor + 1$; `Papers.arxiv_2111_04262.cmConnectivity_cycleGraph`
  therefore covers all $0 \le p \le CV_k(C_n)$, accompanied by branch-specific corollaries
  including `Papers.arxiv_2111_04262.cmConnectivity_cycleGraph_of_pos_of_lt`.

The notes below record statement discrepancies encountered while formalizing
Adam Buzzard and Nathan Shank, *"Vertex and Mixed $k$-Diameter Component Connectivity"*,
`arXiv:2111.04262v1` (2021-11-07; compiled source `Shank-Buzzard-May2021.tex`).

### 1. Edge Count of Perfect $r$-ary Trees in Section 3.5

- **Location**: `Shank-Buzzard-May2021.tex`, Section 3.5, line 246 (`arXiv:2111.04262v1`).
- **Source statement**: For positive integers $r$ and $l$, the introductory paragraph of
  Section 3.5 states that a perfect $r$-ary tree $T_{r, l}$ of height $l$ has
  $\frac{r^{l + 1} - 1}{r - 1}$ vertices and $\frac{r(r^{l + 1} - 1)}{r - 1} - r$ edges.
- **Note**: Because $T_{r, l}$ is a tree on $\frac{r^{l + 1} - 1}{r - 1}$ vertices (for
  $r \ge 2$), its edge count is
  $$\lvert E(T_{r, l}) \rvert = \frac{r^{l + 1} - 1}{r - 1} - 1 = \frac{r(r^l - 1)}{r - 1}.$$
  By contrast,
  $$\frac{r(r^{l + 1} - 1)}{r - 1} - r = r\left(\frac{r^{l + 1} - 1}{r - 1} - 1\right)
    = r \lvert E(T_{r, l}) \rvert,$$
  which exceeds $\lvert E(T_{r, l}) \rvert$ by a factor of $r$ for every $r \ge 2$ and $l \ge 1$.
  For example, on the height-$3$ binary tree $T_{2, 3}$ depicted in Figure 1 ($r = 2$, $l = 3$),
  $\lvert V(T_{2, 3}) \rvert = 15$ and $\lvert E(T_{2, 3}) \rvert = 14$, whereas
  $\frac{2(2^4 - 1)}{2 - 1} - 2 = 28$.
- **Counterexample and amended statements** (`Papers/arxiv_2111_04262/RAryTree.lean`):
  - Counterexample / disproof: `Papers.arxiv_2111_04262.card_edgeFinset_perfectRAryTree_ne_paper_formula` and
    `Papers.arxiv_2111_04262.mul_card_edgeFinset_perfectRAryTree`.
  - Amended statements: `Papers.arxiv_2111_04262.card_edgeFinset_perfectRAryTree`
    ($\frac{r^{l + 1} - 1}{r - 1} - 1$ for $r \ge 2$),
    `Papers.arxiv_2111_04262.card_edgeFinset_perfectRAryTree_eq_mul_div` ($\frac{r(r^l - 1)}{r - 1}$ for
    $r \ge 2$), and `Papers.arxiv_2111_04262.card_edgeFinset_perfectRAryTree_one` ($l$ for $r = 1$).

### 2. Branching Hypothesis $r \ge 2$ in Section 3.5 (Lemma 3.1 and Theorem 3.5)

- **Location**: `Shank-Buzzard-May2021.tex`, Section 3.5, lines 246, 267–272
  (Lemma 3.1), and lines 291–302 (Theorem 3.5) (`arXiv:2111.04262v1`).
- **Source statement**: Section 3.5 (line 246) and Theorem 3.5 (line 293) assume only that $r$,
  $l$, and $k$ are positive integers ($r \ge 1$), while lines 248–250 define $T_{r, l}$ by level
  enumeration for all $r, l \ge 1$. Lemma 3.1 and Theorem 3.5 express $\lvert V' \rvert$ and
  $CV_k(T_{r, l})$ with denominator $r^{\lceil k / 2 \rceil + 1} - 1$, and the proof of
  Theorem 3.5 (line 302) invokes the diameter identity $\mathrm{diam}(T_{r, a}) = 2a$.
- **Note**: Both the geometric-series denominator $r^{\lceil k / 2 \rceil + 1} - 1$ and the
  diameter formula $\mathrm{diam}(T_{r, a}) = 2a$ require branching factor $r \ge 2$. When $r = 1$,
  the level construction on lines 248–250 yields the unary tree $T_{1, l} \cong P_{l + 1}$, which
  has diameter $l$ rather than $2l$ for every $l \ge 1$. Even in the unreduced sum form from
  line 275,
  $$\lvert V' \rvert = \sum_{m = 1}^{\lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor}
    1^{l + 1 - m(\lceil k / 2 \rceil + 1)}
    = \left\lfloor \frac{l + 1}{\lceil k / 2 \rceil + 1} \right\rfloor,$$
  setting $r = 1$, $l = 1$, and $k = 2$ (satisfying all Section 3 standing assumptions $r \ge 1$,
  $l \ge 1$, and $k \ge 2$) gives $\mathrm{diam}(T_{1, 1}) = 1 < 2$ and hence
  $CV_2(T_{1, 1}) = 0$, whereas $\lvert V' \rvert = \lfloor 2 / 2 \rfloor = 1 \neq 0$.
- **Counterexamples and amended statements** (`Papers/arxiv_2111_04262/RAryTree.lean` and
  `Papers/arxiv_2111_04262/PerfectTreeConnectivity.lean`):
  - Counterexamples at $r = 1$: `Papers.arxiv_2111_04262.diam_perfectRAryTree_one_ne_two_mul`,
    `Papers.arxiv_2111_04262.cvConnectivity_perfectRAryTree_one_one_two`, and
    `Papers.arxiv_2111_04262.cvConnectivity_perfectRAryTree_one_one_two_ne_card`.
  - Amended statements: `Papers.arxiv_2111_04262.card_perfectRAryTreeDisconnectingSet` and
    `Papers.arxiv_2111_04262.cvConnectivity_perfectRAryTree` (for $r \ge 2$ and all $l, k \in \mathbb{N}$),
    together with the unary counterparts `Papers.arxiv_2111_04262.card_perfectRAryTreeDisconnectingSet_one` and
    `Papers.arxiv_2111_04262.cvConnectivity_perfectRAryTree_one` ($CV_k(T_{1, l}) = \lfloor (l + 1) / (k + 1) \rfloor$
    for $k \ge 1$).

## Source & Attribution

- **Title**: Vertex and Mixed $k$-Diameter Component Connectivity
- **Authors**: Adam Buzzard, Nathan Shank
- **Copyright**: Copyright © 2021 Adam Buzzard, Nathan Shank (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2111.04262 (`arXiv:2111.04262v1`, submitted 2021-11-07;
  compiled source `Shank-Buzzard-May2021.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 and provided
  "as-is" without warranties of any kind (see Section 5 of CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2111_04262/*.lean`)
  together with `README.md` constitute an AI-generated formalization adapted from the source
  preprint by translating its mathematical definitions, statements, and proofs into Lean 4. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, and theorem of `arXiv:2111.04262v1` — together with the two
prerequisite edge-connectivity formulas for path graphs and complete bipartite graphs cited from
Buzzard and Shank, *"The $k$-diameter component edge connectivity parameter"*, Involve 11(5)
(2018), 848–856 — is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero imported megatheorems and zero conditional conjecture hypotheses.

In the $k$-diameter component connectivity model on a finite simple graph $G = (V, E)$, a network
is *operational* (`Papers.arxiv_2111_04262.IsKDiameterOperational`) if some connected component has
diameter at least $k$, and in a *failure state* (`Papers.arxiv_2111_04262.IsKDiameterFailureState`)
if every connected component has diameter strictly less than $k$. The formalization develops:

1. **General theory (Section 2)**: $k$-neighbors, $k$-pairs, geodesic $k$-paths, failure-state
   equivalence (Lemma 2.1), single-vertex and single-edge deletion bounds on families of
   pairwise vertex-disjoint $k$-paths (Lemma 2.2), the vertex connectivity parameter
   $CV_k(G)$ (`Papers.arxiv_2111_04262.cvConnectivity`), the edge connectivity parameter $CE_k(G)$
   (`Papers.arxiv_2111_04262.ceConnectivity`), the mixed connectivity function $CM_k(G, p)$
   (Definition 2.5, `Papers.arxiv_2111_04262.cmConnectivity`), connectivity pairs, optimal $p$-sets, and
   vertex-disjoint $k$-path lower bounds (Lemma 2.3).
2. **Vertex deletion formulas (Section 3)**: closed-form formulas for $CV_k(G)$ on path graphs
   $P_n$ (`SimpleGraph.pathGraph`), cycle graphs $C_n$ (`SimpleGraph.cycleGraph`), complete graphs
   $K_n$ (`completeGraph`), complete bipartite graphs $K_{a, b}$
   (`SimpleGraph.completeBipartiteGraph`), and perfect $r$-ary trees $T_{r, l}$
   (`Papers.arxiv_2111_04262.perfectRAryTree`, together with canonical graph isomorphisms to
   `pathGraph (l + 1)` at $r = 1$ and `SimpleGraph.perfectBinaryTree l` at $r = 2$).
3. **Mixed vertex-and-edge deletion formulas (Section 4)**: closed-form formulas for $CM_k(G, p)$
   (and prerequisite $CE_k(G)$ values) on $P_n$, $C_n$, $K_n$, and $K_{a, b}$, together with
   optimal $p$-set characterizations and concrete non-degenerate witnesses.

## Module Map

| Source section | Lean module | Principal results |
|:--- |:--- |:--- |
| Section 2 (lines 78–174) | `Papers/arxiv_2111_04262/Defs.lean` | Definitions of $CV_k$, $CE_k$, $CM_k$, connectivity pairs, optimal $p$-sets; Lemmas 2.1, 2.2, 2.3 |
| Sections 3.1, 3.2, 4.1, 4.2 | `Papers/arxiv_2111_04262/PathCycle.lean` | Theorems 3.1, 3.2, 4.1, 4.2, plus $CE_k(P_n)$ and $CE_k(C_n)$ |
| Sections 3.3, 3.4, 4.3, 4.4 | `Papers/arxiv_2111_04262/CompleteGraphs.lean` | Theorems 3.3, 3.4, and Sections 4.3–4.4 mixed formulas, plus $CE_2(K_{a, b})$ |
| Section 3.5 (lines 243–285) | `Papers/arxiv_2111_04262/RAryTree.lean` | `PerfectRAryTreeVertex`, `perfectRAryTree`, tree/metric/subtree/isomorphism theory, and Lemma 3.1 |
| Section 3.5 (lines 288–328) | `Papers/arxiv_2111_04262/PerfectTreeConnectivity.lean` | Theorem 3.5, unary $r = 1$ counterpart, and $T_{2, 3}$ evaluations |
