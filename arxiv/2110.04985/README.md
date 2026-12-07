# Constructing Families of Cospectral Regular Graphs (`arXiv:2110.04985v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Haythorpe and Alex Newcombe, *"Constructing Families of Cospectral
Regular Graphs"*, `arXiv:2110.04985v1` (`CospecpaperCambridge_revised3.tex`),
inside `namespace Papers.arxiv_2110_04985`.

## Source & Attribution

- **Title**: *Constructing Families of Cospectral Regular Graphs*
- **Author(s)**: Michael Haythorpe, Alex Newcombe
- **Copyright**: Copyright © 2021 Michael Haythorpe, Alex Newcombe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04985 (`arXiv:2110.04985v1`); DOI: https://doi.org/10.1017/s096354832000019x; *Combinatorics, Probability and Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- **Open Conjecture (``) & Empirical Tables (`Tables 1–3`)**: Conjecture 1 of
  Section 4 (`|C^*_N| / |C_N| → 1` for constructed `NUS3` connected cubic graphs) is an open
  mathematical conjecture in the source paper. It is formalized as the named `Prop` definition
  `Papers.arxiv_2110_04985.Nus3AsymptoticConjecture` (indexed over even orders `N = 2 * m`,
  matching the parity of cubic graphs in Tables 1–3; see `cubicClasses_eq_empty_of_odd` and
  `not_tendsto_unrestricted_ratio_one`), and its squeeze consequences for `NUS3C` are proved
  conditionally under `(hconj : Nus3AsymptoticConjecture)`. The exhaustive enumeration counts for
  orders `N ∈ {12, 14, 16, 18, 20, 22}` reported in Tables ``–``
  (`CospecpaperCambridge_revised3.tex`, lines 194–250) are empirical computational data in the
  paper; the Lean formalization defines all exact graph classes, proves the subset/cardinality
  chains and `N = 16, 30` witnesses (`4 ≤ (nus3Classes 16).card`,
  `4 ≤ (constructedNus3Classes 30).card`), and leaves the table counts themselves as empirical
  computational observations.
- **Source Discrepancies**: One minor boundary condition in a remark of Section 2 (connectivity of
  `H \ {v}` / non-bridge `e₂` for the forward implication of planarity in L159) is documented with
  formal counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Shared Upstream Foundations

Genuinely paper-independent spectral-graph and edge-connectivity prerequisites were formalized
under standard Lean axioms on `Mathlib`'s `SimpleGraph` in `PaperLib/`:

- `PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral`: adjacency cospectrality
  (`SimpleGraph.AreCospectral`) and spectral determination (`SimpleGraph.IsDeterminedBySpectrum`).
- `PaperLib.Combinatorics.SpectralGraph.RemovalCospectral`: formal walk-generating matrices
  (`SimpleGraph.walkResolventMatrix`, `SimpleGraph.walkGenMatrix`), Godsil–McKay removal-cospectrality
  (`SimpleGraph.AreRemovalCospectralWith`), orthogonal-intertwiner criteria, neighborhood-extension
  and edge-deletion removal-cospectrality, Schwenk–Godsil–McKay matching joins
  (`SimpleGraph.matchingJoin`, `SimpleGraph.matchingJoin_areCospectral`), and spectral invariance
  of `k`-regularity and connectedness of regular graphs.
- `PaperLib.Combinatorics.EdgeConnectivity.CyclicEdgeConnectivity`: cyclic edge cuts
  (`SimpleGraph.IsCyclicEdgeCut`) and cyclic edge connectivity (`SimpleGraph.cyclicEdgeConnectivity`
  in `ℕ∞`), isomorphism invariance, small-order `= ⊤` criteria, and `2`-core boundary cut bounds.
- `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` &
  `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`: topological, Kuratowski, and
  Wagner planarity (`SimpleGraph.IsTopologicallyPlanar`, `isTopologicallyPlanar_iff_isKuratowskiPlanar`,
  `isTopologicallyPlanar_iff_isWagnerPlanar`).

## Module Map (`Papers/arxiv_2110_04985/`)

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| `VertexReplaceable.lean` | Sec. 1–2 (``–``, ``, ``) | `AreReplaceableVerticesWith`, `AreReplaceableVertices`, Lemma 1 (`AreReplaceableVerticesWith.areRemovalCospectralWith_insert`), `vertexComp`, Theorem 1 (`AreReplaceableVerticesWith.vertexComp_areCospectral`, `.vertexComp_areCospectral_two`), regularity & connectedness of `vertexComp`. |
| `EdgeReplaceable.lean` | Sec. 2 (``, ``, ``, ``) | `AreReplaceableEdgesWith`, `AreReplaceableEdges`, Lemma 2 (`AreReplaceableEdgesWith.deleteEdges`), `edgeComp`, Theorem 2 (`AreReplaceableEdgesWith.edgeComp_areCospectral`, `.edgeComp_areCospectral_two`), regularity & connectedness of `edgeComp`. |
| `CubicBipartite.lean` | Sec. 2 (Remark L159) | Bipartiteness equivalences `vertexComp_isBipartite_iff` and `edgeComp_isBipartite_iff` for finite `3`-regular graphs. |
| `CubicHamiltonian.lean` | Sec. 2 (Remark L159) | Hamiltonicity necessary conditions `vertexComp_isHamiltonian_imp` and `edgeComp_isHamiltonian_imp` via matching-join cycle decomposition. |
| `PlanarBridgeCut.lean` | Sec. 2 (Remark L159, Erratum #1) | Bridge-cut planarity criterion `isTopologicallyPlanar_of_bridge_partition`, swap isomorphisms `vertexCompSwapIso`/`edgeCompSwapIso`, and one-sided repaired forward planarity converses (`isTopologicallyPlanar_{left,right}_of_vertexComp_connected_compl`, `isTopologicallyPlanar_{left,right}_of_edgeComp_not_isBridge`). |
| `CubicPlanarity.lean` | Sec. 2 (Remark L159, Erratum #1) | Backward planarity theorems (`isTopologicallyPlanar_vertexComp`, `isTopologicallyPlanar_edgeComp`) and repaired two-sided equivalences `isTopologicallyPlanar_vertexComp_iff_of_connected_compl` and `isTopologicallyPlanar_edgeComp_iff_of_not_isBridge`. |
| `PlanarityErratum.lean` | Sec. 2 (Remark L159, Erratum #1) | Connected `3`-regular disproof witnesses `exists_not_planar_left_vertexComp_planar` and `exists_not_planar_left_edgeComp_planar` with `G = K_{3,3}` and cut-vertex/bridge planar factors `H`. |
| `FamilyConstruction.lean` | Sec. 2 L91 & Sec. 3 L167, L187 | Single-sided (`vertexCompSingleFamily`, `edgeCompSingleFamily`) and two-sided `Fin m × Fin n` (`vertexCompFamily`, `edgeCompFamily`) cospectral regular families, singleton right-factor remark, cyclic edge connectivity bounds `λ_c ≤ k` (`3 ≤ k`) and `λ_c ≤ 2` (`edgeComp`), cyclic-connectivity non-isomorphism criterion, and `k = 2` (`C₃`) boundary sharpness witnesses. |
| `Examples.lean` | Sec. 3 (``, ``, L169–185) | Explicit `16`-vertex connected cubic graphs `exG1`, `exG2`, `exH1`, `exH2`, half-integer orthogonal walk-generating intertwiners proving `exG_areReplaceableVerticesWith` and `exH_areReplaceableVerticesWith`, `4`-cycle / `5`-cycle non-isomorphism, and the four `30`-vertex pairwise cospectral, pairwise non-isomorphic connected cubic compositions `comp11`, `comp21`, `comp12`, `comp22`. |
| `ConstructedCubic.lean` | Sec. 4 (``–``, L189–252) | `IsConnectedCubic`, parity & order-`≥ 4` bounds, non-orbit self-replaceable vertex/edge predicates, `IsNUS3`, `isNUS3_iff_exists_cubic_mate`, `HasReplaceableVertexWithNUS3`, `HasReplaceableEdgeWithNUS3`, `IsNUS3C`, `IsVertexConstructedNUS3`, `IsEdgeConstructedNUS3`, `IsConstructedNUS3`, equivalence with Section 3 families, and `IsConstructedNUS3.isNUS3C`. |
| `Conjecture.lean` | Sec. 4 (``–``, ``, L189–256) | Finite isomorphism-class quotient `GraphIsoClass N`, `Finset`s `cubicClasses N`, `selfRepEdgeCubicClasses N`, `selfRepVertexCubicClasses N`, `nus3Classes N` (`C_N`), `nus3CClasses N`, `constructedNus3Classes N` (`C^*_N`), subset/cardinality chains, concrete witnesses `4 ≤ (nus3Classes 16).card` and `4 ≤ (constructedNus3Classes 30).card`, and `Nus3AsymptoticConjecture` with `NUS3C` squeeze corollaries. |

## Formalization Notes

This document records one minor mathematical boundary condition noted during the Lean 4
formalization of:

* Michael Haythorpe and Alex Newcombe, *"Constructing Families of Cospectral Regular Graphs"*,
  `arXiv:2110.04985v1` (2021-10-10), `CospecpaperCambridge_revised3.tex`
  (published in *Combinatorics, Probability and Computing*, DOI:
  https://doi.org/10.1017/s096354832000019x).

All repairs and counterexamples are proved under standard Lean axioms in
`Papers/arxiv_2110_04985/PlanarBridgeCut.lean`, `Papers/arxiv_2110_04985/CubicPlanarity.lean`, and
`Papers/arxiv_2110_04985/PlanarityErratum.lean`.

---

### 1. Forward Direction of Planarity in Composition of Connected Cubic Graphs

* **Location in `arXiv:2110.04985v1`**: Section 2, unlabelled remark at
  `CospecpaperCambridge_revised3.tex`, line 159:
  > *"For example, $(G \circ H)$ is planar or bipartite if and only if $G$ and $H$ both are,
  > similarly for $(G \diamond H)$."*
* **Observation**: The backward (`←`) direction holds unconditionally for finite `3`-regular graphs
  under both vertex composition (`vertexComp`) and edge composition (`edgeComp`)
  (`isTopologicallyPlanar_vertexComp` and `isTopologicallyPlanar_edgeComp` in
  `Papers/arxiv_2110_04985/CubicPlanarity.lean`). However, the forward (`→`) direction requires
  that deleting the replaced vertex or edge from the complementary factor (`H \ {v}` for vertex
  composition, or `H - e₂` for edge composition) preserve connectedness so that paths in the
  complementary factor can route a topological minor model across the matching cut:
  * If `v` is a cut-vertex of a connected planar cubic graph `H` (`(H.induce {v}ᶜ)` disconnected)
    and `G` is a connected non-planar cubic graph, `vertexComp G H u v f` can still be planar:
    taking `G = K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`, `6` vertices, connected,
    `3`-regular, non-planar) at `u = .inl 0` and `H = bridgeVertGraph` (`16` vertices: cut-vertex
    `0` attached via `3` bridges to three `5`-vertex planar blocks), the vertex composition
    `vertexComp G H u 0 f` (`20` vertices) consists of `K₃,₃ \ {u}` (`8` edges) joined via `3`
    bridges to the three disjoint `5`-vertex planar blocks, and is connected, `3`-regular, and
    planar even though `G` is non-planar.
  * Analogously, if `e₂` is a bridge of a connected planar cubic graph `H` (`H.IsBridge e₂`),
    `edgeComp G H e₁ e₂ f` can still be planar: taking `G = K₃,₃` along the non-bridge edge
    `e₁ = s(.inl 0, .inr 0)` and `H = bridgeEdgeGraph` (`10` vertices: two `5`-vertex planar
    blocks joined by the bridge `e₂ = s(0, 5)`), the edge composition `edgeComp G H e₁ e₂ f`
    (`16` vertices) joins `K₃,₃ - e₁` (`8` edges) via two bridges to the two disjoint `5`-vertex
    planar blocks, and is connected, `3`-regular, and planar even though `G` is non-planar.
* **Formalized counterexamples and repaired converses (`PlanarityErratum.lean`, `PlanarBridgeCut.lean`, `CubicPlanarity.lean`)**:
  * Counterexamples on connected `3`-regular graphs (`PlanarityErratum.lean`):
    `Papers.arxiv_2110_04985.exists_not_planar_left_vertexComp_planar` and
    `Papers.arxiv_2110_04985.exists_not_planar_left_edgeComp_planar`.
  * One-sided repaired forward implications (`PlanarBridgeCut.lean`):
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_left_of_vertexComp_connected_compl` (under
    `(H.induce ({v}ᶜ : Set V₂)).Connected`),
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_right_of_vertexComp_connected_compl`,
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_left_of_edgeComp_not_isBridge` (under
    `¬ H.IsBridge e₂`), and
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_right_of_edgeComp_not_isBridge`.
  * Two-sided repaired equivalences (`CubicPlanarity.lean`):
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_vertexComp_iff_of_connected_compl` and
    `Papers.arxiv_2110_04985.isTopologicallyPlanar_edgeComp_iff_of_not_isBridge`.
