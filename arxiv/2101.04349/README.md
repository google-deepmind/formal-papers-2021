# A Continuous Generalization of Domination-Like Invariants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michitaka Furuya, *"A continuous generalization of domination-like invariants"* (`arXiv:2101.04349v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Section 1.1, Remark 1 and Equation (1.1) (`main.tex` lines 195–210)

- **Compiled source statement (`arXiv:2101.04349v1`, pp. 2–3)**: With $\mathbb{R}^+ = [0, \infty]$ (including $\infty \in \mathbb{R}^+$, `main.tex` line 164) and arbitrary finite simple graphs (including disconnected graphs with isolated vertices, `main.tex` lines 155, 177, 250), Remark 1 lowers a single vertex value $f(x) \notin \{0, 1, c\}$ of a minimum-weight $c$-SDF $f$ to obtain a $c$-SDF $f'$ with $f'(x) < f(x)$, concludes $w(f') < w(f)$, and summarizes in Equation (1.1) that $\{f(u) : u \in V(G)\} \subseteq \{0, 1, c\}$ for every $\gamma^c$-function $f$ of a graph $G$.
- **Boundary discrepancy at $c = \infty$ with isolated vertices**: When $c = \infty$ and $G$ contains both an isolated vertex $u_0$ and a non-isolated vertex $x$ (for instance $G = K_1 \sqcup K_2$ on $3$ vertices), every $\infty$-SDF assigns $\infty$ to $u_0$, so $\gamma^\infty(G) = \infty$. Assigning $f(u_0) = \infty$ and $f(v) = 2$ on $K_2$ defines an $\infty$-SDF with $w(f) = \infty = \gamma^\infty(G)$ (hence a $\gamma^\infty$-function) taking the value $2 \notin \{0, 1, \infty\}$, because in $[0, \infty]$ replacing $f(x) = 2$ by $f'(x) = 1$ yields $w(f') = \infty + 1 + 2 = \infty = w(f)$ rather than $w(f') < w(f)$.
- **Counterexample and amended statements in Lean**:
  - Counterexample on $G = K_1 \sqcup K_2$ at $c = \infty$: `Papers.arxiv_2101_04349.exists_isMinSelfDominating_top_not_mem` (`Papers/arxiv-2101.04349/Defs.lean`).
  - Unconditional existence of a $\{0, 1, c\}$-valued $\gamma^c$-function (confirming well-definedness of the minimum in Remark 1 for all finite graphs $G$ and all $c \in [0, \infty]$): `Papers.arxiv_2101_04349.exists_isMinSelfDominating_range_subset` (`Papers/arxiv-2101.04349/Defs.lean`).
  - Sharp universal Equation (1.1) under $\gamma^c(G) < \infty$ (`selfDominationNumber G c ≠ ⊤`, which holds whenever $c < \infty$ or $G$ has no isolated vertices, covering every downstream use in Proposition 1.1, Lemma 5.1, and Section 7): `Papers.arxiv_2101_04349.IsMinSelfDominating.mem_zero_one_param`, `Papers.arxiv_2101_04349.IsMinSelfDominating.mem_zero_one_param_of_ne_top`, and `Papers.arxiv_2101_04349.IsMinSelfDominating.mem_zero_one_param_of_hasNoIsolatedVertices` (`Papers/arxiv-2101.04349/Defs.lean`).

## Source & Attribution

- **Title**: *A continuous generalization of domination-like invariants*
- **Author(s)**: Michitaka Furuya
- **Copyright**: Copyright © 2021 Michitaka Furuya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04349 (`arXiv:2101.04349v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, remarks, lemmas, propositions, theorems, and extremal sharpness constructions across Sections 1–7 of `arXiv:2101.04349v1` are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2101_04349` on Mathlib's `SimpleGraph` and `ℝ≥0∞` carriers (modeling $\mathbb{R}^+ = [0, \infty]$):

1. **Core Invariants & Classical Specializations (Section 1.1)**:
   - Vertex weights $w(f) = \sum_{u \in V(G)} f(u)$ (`weight`), extended total domination number $\gamma_t(G) \in [0, \infty]$ (`extTotalDominationNumber`, equal to `totalDominationNumber` on isolate-free graphs and $\infty$ when $G$ has an isolated vertex), Roman dominating functions and Roman domination number $\gamma_R(G)$ (`IsRomanDominating`, `romanDominationNumber`), and $c$-self-dominating functions, minimum weight $\gamma^c(G)$, and $\gamma^c$-functions (`IsSelfDominating`, `selfDominationNumber`, `IsMinSelfDominating`).
   - Clamping into $\{0, 1, c\}$ (`exists_isMinSelfDominating_range_subset` and `IsMinSelfDominating.mem_zero_one_param`; see `## Formalization Notes` for the boundary note at $c = \infty$ on graphs with isolated vertices).
   - Exact interpolation identities (`selfDominationNumber_one_and_top_and_half`): $\gamma^1(G) = \gamma(G)$ (`selfDominationNumber_one`), $\gamma^\infty(G) = \gamma_t(G)$ (`selfDominationNumber_top`), and $\gamma^{1/2}(G) = \frac{1}{2}\gamma_R(G)$ (`selfDominationNumber_half`).
2. **Trees Without Good Edges (Section 2)**:
   - Edge-deletion branch components $T_{x_1 x_2}^{x_1}$ (`treeEdgeComp`), good edges (`IsGoodEdge`, `HasGoodEdge`), and the model tree family $T_{p,q}$ of order $2p + q + 1$ (`TreePQVert`, `treePQ`, Figure 1).
   - Characterization of trees of order at least $3$ having no good edge as $T_{p,q}$ with $2p + q \ge 2$ (`IsTree.not_hasGoodEdge_iff_iso_treePQ`).
3. **Sharp Piecewise Linear Upper Bounds for $c \ge \frac{1}{2}$ (Sections 1.2 & 3–5)**:
   - Unique interval partitions of $[\frac{1}{2}, 1)$ by $[\frac{m}{m+1}, \frac{2m+1}{2m+3}) \sqcup [\frac{2m+1}{2m+3}, \frac{m+1}{m+2})$ (`existsUnique_sub_one_interval`) and of $(1, 2]$ by $(\frac{m+2}{m+1}, \frac{(2m+1)(m+2)}{(2m+3)m}] \sqcup (\frac{(2m+1)(m+2)}{(2m+3)m}, \frac{m+1}{m}]$ (`existsUnique_one_to_two_interval`) for integers $m \ge 1$.
   - Good-edge tree induction and $T_{p,q}$ base cases for $\frac{1}{2} \le c < 1$ (`IsTree.selfDominationNumber_le_of_sub_one`) and $1 < c \le 2$ (`IsTree.selfDominationNumber_le_of_one_to_two`).
   - Collapse $\gamma^c(G) = \gamma_t(G)$ for $c \ge 2$ on connected graphs of order at least $2$ (`Connected.selfDominationNumber_eq_extTotalDominationNumber`) and upper bound $\gamma^c(G) \le \frac{2}{3}n$ for $n \ge 3$ (`Connected.selfDominationNumber_le_two_thirds_card`).
   - Main six-branch upper bound on connected graphs of order $n \ge 3$ (`Connected.selfDominationNumber_le_main` and `Connected.selfDominationNumber_le_furuyaUpperCoeff`), recovering Ore's bound $\gamma(G) \le \frac{1}{2}n$ (`Connected.dominationNumber_le_half_card`), Cockayne–Dawes–Hedetniemi's bound $\gamma_t(G) \le \frac{2}{3}n$ (`Connected.totalDominationNumber_le_two_thirds_card`), and Chambers–Kinnersley–Prince–West's bound $\gamma_R(G) \le \frac{4}{5}n$ (`Connected.romanDominationNumber_le_four_fifths_card`).
4. **Extremal Constructions & Sharpness Across $(0, \infty]$ (Sections 6–7)**:
   - Extremal tree chains $T_p^s$ (`treeChain`), block-weight lower bounds (`IsMinSelfDominating.min_le_blockWeight_of_sub_one`, `IsMinSelfDominating.min_le_blockWeight_of_one_to_two`), and infinite families of connected graphs attaining equality in all six branches of Theorem 1.2 (`exists_infinite_connected_eq_case1` through `exists_infinite_connected_eq_case6`).
   - Full Fink–Jacobson–Kinch–Roberts / Payan–Xuong characterization of connected graphs satisfying $2\gamma(G) = |V(G)|$ as $C_4$ or coronas $H \circ K_1$ (`Connected.two_mul_dominationNumber_eq_card_iff`).
   - General upper bound $\gamma^c(G) \le cn$ for all $c \in [0, \infty]$ (`selfDominationNumber_le_mul_card`) and exact path evaluation $\gamma^c(P_n) = cn$ for $0 < c \le \frac{1}{3}$ (`selfDominationNumber_pathGraph_eq_mul_card`).

## Module Layout

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 1.1, 1.2 (Remark 2), 7 (Prop. 7.1) | `Papers/arxiv-2101.04349/Defs.lean` | Vertex weights, $\gamma_t$, $\gamma_R$, $c$-SDF and $\gamma^c$, clamping into $\{0, 1, c\}$, Proposition 1.1, interval partitions, and $\gamma^c(G) \le cn$. |
| Section 2 & Figure 1 | `Papers/arxiv-2101.04349/GoodEdges.lean` | Edge-deletion components $T_{x_1 x_2}^{x_1}$, good edges, model trees $T_{p,q}$, and Lemma 2.1. |
| Sections 1.2, 3, 4, 5 | `Papers/arxiv-2101.04349/UpperBounds.lean` | Tree subadditivity, Lemmas 3.2/4.2/5.1, Theorems 3.1/4.1, Proposition 5.2, Theorems A/B/C, and Main Theorem 1.2. |
| Sections 6.1–6.4, 7 | `Papers/arxiv-2101.04349/Sharpness.lean` | Extremal tree chains $T_p^s$, Lemmas 6.1/6.2, FJKR / Payan–Xuong corona characterization, infinite extremal families, and $\gamma^c(P_n) = cn$ for $0 < c \le \frac{1}{3}$. |
| Umbrella | `Papers/arxiv-2101.04349.lean` | Public re-export of all paper modules. |
