# Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Remie Janssen and Leonie van Steijn,
*"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"* (`arXiv:2102.12815v2`).

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2102.12815v2` (Sections 2–5) are formalized completely and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Section 2 (Preliminaries)**: hyperrectangles, hypercubes, perpendicular half-spaces, convex cones, induced unit-distance subgraphs and their isometry invariance (`Subsets.lean`), minimal enclosing balls and extended enclosing radius (`EnclosingBall.lean`), and Seidel's minimal enclosing ball characterization on spheres together with well-centered simplices (`SeidelSimplex.lean`).
- **Section 3 (Triangles and $n$-Simplices)**: Lemma 3.1 (`RectangleWiggle.lean`), planar coordinate reductions (`PlanarTriangles.lean`), Lemma 3.2 (`Triangles.lean`), Lemma 3.3 (`ObtuseTriangle.lean`), Lemmas 3.4–3.6 (`Simplices.lean`), and Proposition 3.1 and Lemma 3.7 (`SimplexRadii.lean`).
- **Section 4 (Closed Convex Sets)**: Lemmas 4.1 and 4.2 (`Scaling.lean`), and Theorem 4.3 (both connectedness characterization and finite graph diameter for bounded closed convex sets) and Corollary 4.4 (`ConvexSets.lean`).
- **Section 5 (Hypercubes and Hyperrectangles)**: Proposition 5.1 and Lemma 5.1 (`Hypercubes.lean`), and Proposition 5.2 including the independent `diam ≤ 10` hypercube bound (`Hyperrectangles.lean`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §2.1, §2.3 | `Papers/arxiv_2102_12815/Subsets.lean` | `hyperrectangle`, `planarRectangle`, `hypercube`, `perpHalfSpace`, `convexConeHull`, `unitDistInduceIso` |
| §2.2 | `Papers/arxiv_2102_12815/EnclosingBall.lean` | `IsEnclosingBall`, `IsMinimalEnclosingBall`, `existsUnique_isMinimalEnclosingBall`, `enclosingERadius` |
| §2.2, Lemma 2.1 | `Papers/arxiv_2102_12815/SeidelSimplex.lean` | `isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere`, `isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere`, `IsWellCenteredSimplex` |
| §3.1, Lemma 3.1 | `Papers/arxiv_2102_12815/RectangleWiggle.lean` | `rectangleWiggle_dist_le_two`, `rectangleWiggle_dist_le_four_mul_ceil`, `rectangleWiggle_reachable` |
| §3.1 (planar frames) | `Papers/arxiv_2102_12815/PlanarTriangles.lean` | `planar_arc_segment_reachable`, `planar_triangle_subrect`, `planar_triangle_base_halfball`, `simplex_two_planar_frame` |
| §3.1, Lemma 3.2 | `Papers/arxiv_2102_12815/Triangles.lean` | `triangleWiggle_reachable_and_dist_le`, `triangleWiggle_reachable` |
| §3.1, Lemma 3.3 | `Papers/arxiv_2102_12815/ObtuseTriangle.lean` | `IsObtuseTriangle`, `obtuseTriangle_connected`, `obtuseTriangle_ediam_lt_top` |
| §3.2, Lemmas 3.4–3.6 | `Papers/arxiv_2102_12815/Simplices.lean` | `exists_dist_eq_one_on_segment_of_mem_perpHalfSpace`, `iUnion_perpHalfSpace_eq_univ`, `wellCenteredSimplex_connected`, `wellCenteredSimplex_ediam_lt_top` |
| §3.2, Proposition 3.1, Lemma 3.7 | `Papers/arxiv_2102_12815/SimplexRadii.lean` | `simplex_connected`, `oneRadiusThenAllRadii` |
| §4, Lemmas 4.1–4.2 | `Papers/arxiv_2102_12815/Scaling.lean` | `scale_connected`, `isMinimalEnclosingBall_mem_convexHull_sphere_inter` |
| §4, Theorem 4.3, Corollary 4.4 | `Papers/arxiv_2102_12815/ConvexSets.lean` | `isClosed_convex_connected_iff`, `isClosed_convex_ediam_lt_top`, `convex_connected_of_enclosingERadius_gt_one` |
| §5, Proposition 5.1, Lemma 5.1 | `Papers/arxiv_2102_12815/Hypercubes.lean` | `hypercube_connected_iff`, `hypercube_critical_diam_le_eight`, `planarRectangle_connected_iff`, `planarRectangle_critical_diam_bound` (`≤ 8` for `1 ≤ l₂`, `≤ 4 + 8 * ⌈...⌉₊` for `l₂ < 1`) |
| §5, Proposition 5.2 | `Papers/arxiv_2102_12815/Hyperrectangles.lean` | `hyperrectangle_connected_iff`, `hyperrectangle_critical_diam_bound`, `hypercube_critical_diam_le_ten_of_balanced_partition` |

## Formalization Notes

1. **Lemma 2.1 (Section 2.2, `arXiv:2102.12815v2`)**:
   - *Source statement*: "Let $X$ be a set of points on the boundary of some ball $B$ with center $C$. Then $B$ is the m.e.b. of $X$ if and only if $C \in \operatorname{Conv}(X)$."
   - *Clarification*: While the backward implication ($C \in \operatorname{Conv}(X) \implies B$ is the minimal enclosing ball of $X$) holds for arbitrary subsets $X \subseteq \partial B$, the forward implication requires $X$ to be closed (hence compact, as a closed subset of the sphere $\partial B$). Without closedness, the forward direction fails: for instance, on the unit circle $\mathcal{S}^1(0, 1) \subset \mathbb{R}^2$, the set $X = \{(\cos \theta, \sin \theta) : 0 < \theta < \pi\} \cup \{(-1, 0)\}$ has unique minimal enclosing ball $\mathcal{B}^2(0, 1)$ of radius $1$ centered at $0$, yet $0 \notin \operatorname{Conv}(X)$ since every point of $X$ has either strictly positive second coordinate or zero second coordinate with strictly negative first coordinate.
   - *Formalization*: The counterexample is formalized in `Papers.arxiv_2102_12815.exists_isMinimalEnclosingBall_subset_sphere_and_not_mem_convexHull`, and the repaired biconditional under `IsClosed X` (as well as the exact general condition $C \in \operatorname{Conv}(\overline{X})$) is formalized in `Papers.arxiv_2102_12815.isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere` (`Papers/arxiv_2102_12815/SeidelSimplex.lean`).

2. **Theorem 4.3, Lemma 4.2, and Corollary 4.4 (Section 4, `arXiv:2102.12815v2`)**:
   - *Source statement*: "Let $X \subseteq \mathbb{R}^d$ be closed and convex, then $G^1_{\mathbb{R}^d}[X]$ is connected iff $r(X) = 0$, or $r(X) \geq 1$ and $X$ contains at least three affinely independent points. Moreover, if $X$ is bounded, then the diameter of $G^1_{\mathbb{R}^d}[X]$ is finite."
   - *Clarification*: A connected graph must have a nonempty vertex set (`SimpleGraph.Connected` includes `Nonempty V`), whereas $X = \emptyset$ is closed and convex with enclosing radius $0$ and empty induced unit-distance graph. The same implicit nonemptiness convention applies to Lemma 4.2 (where $C \in \operatorname{Conv}(\partial B \cap X)$ requires $X \neq \emptyset$) and Corollary 4.4. Additionally, the finite-diameter clause for bounded closed convex sets in Theorem 4.3 requires that $G^1_{\mathbb{R}^d}[X]$ is connected (a disconnected bounded set such as a closed ball of radius $1/2$ has infinite extended graph diameter).
   - *Formalization*: Non-connectedness of the empty induced subgraph is recorded in `Papers.arxiv_2102_12815.not_unitDistInduce_empty_connected` (`Papers/arxiv_2102_12815/Subsets.lean`). The explicit hypothesis `X.Nonempty` is included in `Papers.arxiv_2102_12815.isMinimalEnclosingBall_mem_convexHull_sphere_inter` (`Papers/arxiv_2102_12815/Scaling.lean`), `Papers.arxiv_2102_12815.isClosed_convex_connected_iff`, and `Papers.arxiv_2102_12815.convex_connected_of_enclosingERadius_gt_one`, and `Papers.arxiv_2102_12815.isClosed_convex_ediam_lt_top` (`Papers/arxiv_2102_12815/ConvexSets.lean`) includes the connectedness hypothesis for the finite-diameter bound.

3. **Proposition 5.1 (Section 5, `arXiv:2102.12815v2`)**:
   - *Source statement*: "Let $d > 1$, then $G^1_{\mathbb{R}^d}[C^d(l)]$ is connected iff $l \geq 2/\sqrt{d}$. Moreover, for $l = 2/\sqrt{d}$, the diameter of this graph is at most $8$."
   - *Clarification*: Because Section 2.1 allows non-negative side lengths, the degenerate case $l = 0$ gives the singleton $C^d(0) = \{0\}$, whose induced unit-distance graph is trivially connected even though $0 < 2/\sqrt{d}$.
   - *Formalization*: `Papers.arxiv_2102_12815.hypercube_connected_iff` (`Papers/arxiv_2102_12815/Hypercubes.lean`) adds the positivity guard `0 < l`, while the critical diameter bound `Papers.arxiv_2102_12815.hypercube_critical_diam_le_eight` (`ediam ≤ 8` and `diam ≤ 8`) is proved unconditionally for all `2 ≤ d`.

4. **Lemma 5.1 (Section 5, `arXiv:2102.12815v2`)**:
   - *Source statement*: "Let $R^2(l_1, l_2)$ be a $2$-dimensional rectangle with side lengths $l_1 \geq l_2$, then $G^1_{\mathbb{R}^d}[R^2(l_1, l_2)]$ is connected iff $\sqrt{l_1^2 + l_2^2} \geq 2$. Moreover, when $\sqrt{l_1^2 + l_2^2} = 2$, the diameter of $G^1_{\mathbb{R}^d}[R^2(l_1, l_2)]$ is bounded by $8$ if $l_2 \geq 1$, and by $4 + 8 \lceil \frac{l_1 - 1}{2(1 - \sqrt{1 - l_2^2})} \rceil$ if $l_2 < 1$."
   - *Clarification*: The ambient graph $G^1_{\mathbb{R}^d}$ in the source statement is a minor typographical slip for $G^1_{\mathbb{R}^2}$. In addition, strict positivity $0 < l_2$ is required: when $l_2 = 0$ and $l_1 \geq 2$, $R^2(l_1, 0)$ is a collinear segment with $\sqrt{l_1^2 + l_2^2} \geq 2$ yet disconnected induced unit-distance graph; when $l_1 = l_2 = 0$, $R^2(0, 0)$ is a connected singleton with $\sqrt{l_1^2 + l_2^2} = 0$; and the critical diameter bound divides by $1 - \sqrt{1 - l_2^2} = 0$ when $l_2 = 0$.
   - *Formalization*: `Papers.arxiv_2102_12815.planarRectangle_connected_iff` and `Papers.arxiv_2102_12815.planarRectangle_critical_diam_bound` (`Papers/arxiv_2102_12815/Hypercubes.lean`) formalize the planar result in $\mathbb{R}^2$ under the explicit hypothesis `0 < l₂` (with `l₂ ≤ l₁`).

5. **Proposition 5.2 (Section 5, `arXiv:2102.12815v2`)**:
   - *Source statement*: "Let $R^d(l)$ be a $d$-dimensional rectangle with side lengths $l = (l_1, \ldots, l_d)$, then $G^1_{\mathbb{R}^d}[R^d(l)]$ is connected iff $|l| \geq 2$. Moreover, if $|l| = 2$ and $l'_1 = \sqrt{\sum_{i \in I} l_i^2}$ and $l'_2 = \sqrt{\sum_{i \notin I} l_i^2}$ for some $\emptyset \neq I \subsetneq [d]$ then the diameter is bounded by $\operatorname{diam}(G^1_{\mathbb{R}^d}[R^d(l)]) \leq \operatorname{diam}(G^1_{\mathbb{R}^2}[R^2(l'_1, l'_2)]) + 2$."
   - *Clarification*: Because Section 2.1 permits non-negative side lengths, the connectedness equivalence requires $d \geq 2$ and strictly positive side lengths $l_i > 0$ for all $i$ (since $l = 0$ gives a connected singleton with $|l| = 0$, whereas $d \leq 1$ or having at most one positive side length produces a collinear segment that is disconnected even when $|l| \geq 2$). In the critical diameter bound, strict positivity of all side lengths ensures that every nonempty proper coordinate partition $I \subsetneq [d]$ yields strictly positive 2D rectangle side lengths $l'_1, l'_2 > 0$.
   - *Formalization*: `Papers.arxiv_2102_12815.hyperrectangle_connected_iff` and `Papers.arxiv_2102_12815.hyperrectangle_critical_diam_bound` (`Papers/arxiv_2102_12815/Hyperrectangles.lean`) include these dimension and strict-positivity guards (`2 ≤ d` and `∀ i, 0 < l i`). The Section 5 remark obtaining an independent $\operatorname{diam}(C^d(2/\sqrt{d})) \leq 10$ bound from Proposition 5.2 and Lemma 5.1 is formalized in `Papers.arxiv_2102_12815.hypercube_critical_diam_le_ten_of_balanced_partition`.

## Source & Attribution

- **Title**: *Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets*
- **Author(s)**: Remie Janssen, Leonie van Steijn
- **Copyright**: Copyright © 2021 Remie Janssen, Leonie van Steijn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12815 (`arXiv:2102.12815v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
