# Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric Dimension of Multistage Interconnection Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of S. Prabhu, V. Manimozhi, M. Arulperumjothi, and Sandi Klavžar, *"Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric Dimension of Multistage Interconnection Networks"* (`arXiv:2106.14285`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric Dimension of Multistage Interconnection Networks*
- **Author(s)**: S. Prabhu, V. Manimozhi, M. Arulperumjothi, Sandi Klavžar
- **Copyright**: Copyright © 2021 S. Prabhu, V. Manimozhi, M. Arulperumjothi, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14285 (`arXiv:2106.14285v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, and theorems in the compiled source (`BBN-revised.tex`) unconditionally under standard Lean axioms:

1. **Twin Vertices and Fault-Tolerant Metric Dimension (Section 2)**:
   - Every twin vertex of a simple graph belongs to every fault-tolerant resolving set, so $\beta'(G)$ is bounded below by the number of twin vertices.
   - For any finite connected graph $G$, $\beta'(G) = n(G)$ if and only if every vertex of $G$ is a twin vertex (illustrated on $C_4$ with $\beta'(C_4) = 4$ and $P_3$ with $\beta'(P_3) < 3$).

2. **Butterfly Networks $BF(r)$ (Section 3)**:
   - Construction of $BF(r)$ on $(r\text{-bit strings}) \times \{0, \dots, r\}$ of order $2^r(r+1)$, connectedness for $r \ge 1$, shortest-path distance invariants from levels $0$ and $r$, and twin structure on the $2^{r+1}$ boundary vertices.
   - Exact formula $\beta'(BF(r)) = 2^{r+1}$ for all $r \ge 3$, with concrete witness on $BF(3)$.

3. **Benes Networks $B(r)$ (Section 3)**:
   - Construction of $B(r)$ on $(r\text{-bit strings}) \times \{0, \dots, 2r\}$ of order $2^r(2r+1)$, connectedness for $r \ge 1$, vertical reflection automorphism across level $r$, shortest-path distance invariants, and twin structure across levels $0$, $r$, and $2r$.
   - Exact formula $\beta'(B(r)) = 3 \cdot 2^r$ for all $r \ge 3$, with concrete witness on $B(3)$.

4. **Circumcoronene Graphs $H_n$ and Silicate Networks $SL(n)$ (Section 3)**:
   - Construction of $H_n$ in barycentric coordinates of order $6n^2$, exact $\ell^1$ shortest-path metric, characterization of the $6n$ outer degree-$2$ vertices, and proof that the outer degree-$2$ vertices form a metric, edge-metric, mixed-metric, and fault-tolerant resolving set of $H_n$.
   - Construction of $SL(n)$ of order $15n^2 + 3n$ by subdividing edges of $H_n$ and completing silicon-centered $K_4$ tetrahedra, exact shortest-path distances from pendant oxygen vertices, complete classification of the $6n$ true-twin pairs ($12n$ twin vertices), proof of $\beta(SL(n)) = 6n$, and proof of $\beta'(SL(n)) = 12n$ for all $n \ge 2$, with concrete witness on $SL(2)$.

## Module Map

| Module | Mathematical Content | Main Lean Declarations |
|:--- |:--- |:--- |
| [TwinVertices.lean](Papers/arxiv_2106_14285/TwinVertices.lean) | Twin vertex lower bound and $\beta'(G) = n(G)$ characterization | `mem_of_isTwinVertex_of_isFaultTolerantMetricGenerator`, `ncard_twinVertices_le_faultTolerantMetricDim`, `faultTolerantMetricDim_eq_card_iff` |
| [ButterflyNetwork.lean](Papers/arxiv_2106_14285/ButterflyNetwork.lean) | $BF(r)$ definition, distances, twins, and $\beta'(BF(r)) = 2^{r+1}$ | `butterflyGraph`, `connected_butterflyGraph`, `isFaultTolerantMetricGenerator_butterflyBoundary`, `butterflyGraph_faultTolerantMetricDim` |
| [BenesNetwork.lean](Papers/arxiv_2106_14285/BenesNetwork.lean) | $B(r)$ definition, reflection symmetry, twins, and $\beta'(B(r)) = 3 \cdot 2^r$ | `benesGraph`, `benesReflectIso`, `isFaultTolerantMetricGenerator_benesBoundary`, `benesGraph_faultTolerantMetricDim` |
| [Circumcoronene.lean](Papers/arxiv_2106_14285/Circumcoronene.lean) | $H_n$ coordinates, $\ell^1$ metric, degrees, and boundary resolvability | `CircumcoroneneVertex`, `circumcoroneneGraph`, `dist_circumcoroneneGraph`, `card_filter_isOuterCorner`, `isMixedMetricGenerator_outerCornerSet` |
| [SilicateNetwork.lean](Papers/arxiv_2106_14285/SilicateNetwork.lean) | $SL(n)$ construction, distances, twins, $\beta(SL(n)) = 6n$, and $\beta'(SL(n)) = 12n$ | `SilicateVertex`, `silicateGraph`, `isMetricGenerator_silicateOuterSet`, `silicateGraph_metricDim`, `silicateGraph_faultTolerantMetricDim` |
| [../arxiv-2106.14285.lean](Papers/arxiv_2106_14285/) | Top-level umbrella module exporting all paper modules | Re-exports all five modules above |
