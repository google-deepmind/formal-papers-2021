# The Geodesic Transversal Problem on Some Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the boundary-case and notational discrepancies encountered while formalizing:

- **Title**: *The geodesic transversal problem on some networks*
- **Authors**: Paul Manuel, Boštjan Brešar, Sandi Klavžar
- **Source**: `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`, 2021-09-20; sole version on arXiv), `geodesic_transversal_problem_on_networks.tex`

All declarations referenced below live in `namespace Papers.arxiv_2109_09372`.

---

### 1. Edgeless Graphs in Observation 1 (`arXiv:2109.09372v2`, Section 2, Line 109)

- **Compiled source statement (`geodesic_transversal_problem_on_networks.tex`:109, `arXiv:2109.09372v2`)**:
  > If $G$ is a graph, and $X$ is the set of end-vertices of all maximal geodesics of $G$, then $\mathrm{gt}(G) \le |X| - 1$. In addition, if there is a subset $X' \subset X$ such that no maximal geodesic lies between two vertices from $X'$, then $\mathrm{gt}(G) \le |X| - |X'|$.
- **Note**: On a graph with isolated vertices, each isolated vertex $v$ admits a trivial length-`0` walk `Walk.nil` that cannot be extended to any longer shortest path, so $v$ is itself a maximal geodesic with coincident endpoints $(v, v)$ and must belong to every geodesic transversal. On a nontrivial edgeless graph such as $G = \bot$ on `Fin 2`, every vertex is an end-vertex of a length-`0` maximal geodesic ($|X| = 2$), so $|X| - 1 = 1$, whereas $\mathrm{gt}(G) = 2$. Conversely, as soon as $G$ has at least one edge (`G ≠ ⊥`), extending an edge to a maximal geodesic yields two distinct non-isolated endpoints $a \neq b$ in $X$ (giving $|X| \ge 2$), and $X \setminus \{a\}$ hits both every length-`0` maximal geodesic at isolated vertices and every maximal geodesic of length `≥ 1` — even when $G$ also contains isolated vertices (e.g. $K_2 \sqcup K_1$).
- **Counterexample & Lean formalization**:
  - `ob_endvertices_left_counterexample_bot` in [`Papers/arxiv_2109_09372/Basic.lean`](Papers/arxiv_2109_09372/Basic.lean) proves `(maxGeodesicEndpointsFinset (⊥ : SimpleGraph (Fin 2))).card - 1 = 1` and `(⊥ : SimpleGraph (Fin 2)).geodesicTransversalNum = 2`.
  - `ob_endvertices_left` proves `G.geodesicTransversalNum ≤ (maxGeodesicEndpointsFinset G).card - 1` (with `two_le_card_maxGeodesicEndpointsFinset` giving `2 ≤ (maxGeodesicEndpointsFinset G).card`) under the sharp condition `G ≠ ⊥`, witnessed in the presence of isolated vertices on $K_2 \sqcup K_1$ (`edgePlusIsolatedFin3`) by `ob_endvertices_left_edge_with_isolated_witness` (`|X| = 3`, `gt = 2 ≤ 3 - 1`), while `ob_endvertices_right` proves `G.geodesicTransversalNum ≤ (maxGeodesicEndpointsFinset G).card - X'.card` unconditionally for every `X' ⊆ maxGeodesicEndpointsFinset G` containing both endpoints of no maximal geodesic.

---

### 2. Single-Layer Case $r = 1$ in Proposition 2.1 (`arXiv:2109.09372v2`, Section 2, Line 127)

- **Compiled source statement (`geodesic_transversal_problem_on_networks.tex`:127, `arXiv:2109.09372v2`)**:
  > If $G$ is an $r$-layer triangular carbon nanosheet, then $\mathrm{gt}(G) = 3$.
- **Note**: The proof partitions the vertices of $G$ into three pendant corner vertices $Y = \{u, v, w\}$ of degree `1`, boundary vertices $X'$ of degree `2`, and internal/external vertices of degree `3`, and shows that no two vertices suffice when $r \ge 2$. At $r = 1$, however, the $1$-layer triangular carbon nanosheet (`9` vertices: a central `6`-cycle with three alternating pendant leaves) has no internal hexagons, and the two degree-`3` support vertices `{⟨(0, 1, 0), _⟩, ⟨(0, 0, 1), _⟩}` of two of the three pendant corners hit every maximal geodesic, so $\mathrm{gt}(G) = 2 \neq 3$.
- **Counterexample & Lean formalization**:
  - `geodesicTransversalNum_triangularCarbonNanosheet_one` in [`Papers/arxiv_2109_09372/TriangularNanosheet.lean`](Papers/arxiv_2109_09372/TriangularNanosheet.lean) proves `(triangularCarbonNanosheet 1).geodesicTransversalNum = 2`.
  - `pgt_tri_car_nano` proves `(triangularCarbonNanosheet r).geodesicTransversalNum = 3` for all `2 ≤ r`.

---

### 3. Maximal-Geodesic Endpoints Outside $8$-Cycles in Lemma 3.3 and Theorem 3.4 (`arXiv:2109.09372v2`, Section 3, Lines 199, 218, 221)

- **Compiled source statement (`geodesic_transversal_problem_on_networks.tex`:199, 218, 221, `arXiv:2109.09372v2`)**:
  - Line 199 (proof of Lemma 3.3): *"Similarly as in the proof of Proposition 3.2 we note that no internal vertex of a complete binary tree (blue or red) is an end-vertex of a maximal geodesic of $MoT(r)$. Therefore, end-vertices of any maximal geodesic of $MoT(r)$ must lie in $8$-cycles of $MoT(r)$."*
  - Line 218 (statement of Theorem 3.4): writes $\mathrm{gt}(G) = 2^{2r - 1}$ in place of $\mathrm{gt}(MoT(r)) = 2^{2r - 1}$.
- **Note**: In a standalone complete binary tree, every internal vertex has degree `2` (the root) or `3` and can be extended toward a leaf; in $MoT(r)$, however, the root `(row, .root)` of a row tree has degree `2` and connects two disjoint subtrees of $2^{r-1}$ leaves each. The root-to-root walk `motRootToRootWalk r` from `(leftmostLeaf r, .root)` down row `leftmostLeaf r` to `(leftmostLeaf r, leftmostLeaf r)` (length `r`), across column `leftmostLeaf r` to `(rightmostLeaf r, leftmostLeaf r)` (length `2 * r`), and up row `rightmostLeaf r` to `(rightmostLeaf r, .root)` (length `r`) has length `4 * r` and is a maximal geodesic for every `1 ≤ r`. For every `2 ≤ r`, neither root endpoint lies in any $8$-cycle (whose red/blue vertices lie at tree depth `r - 1 > 0`).
- **Counterexample & Lean formalization**:
  - `motRootToRootWalk` in [`Papers/arxiv_2109_09372/MeshOfTrees.lean`](Papers/arxiv_2109_09372/MeshOfTrees.lean) constructs this explicit root-to-root walk of length `4 * r` (`length_motRootToRootWalk`), `isMaximalGeodesic_motRootToRootWalk` proves it is a maximal geodesic for every `1 ≤ r`, and `motRootToRootWalk_endpoints_not_mem_motEightCycleVerts` proves that for every `2 ≤ r` neither endpoint belongs to any $8$-cycle `motEightCycleVerts r s`.
  - Both Lemma 3.3 (`lmot`) and Theorem 3.4 (`tmot`, stated cleanly on `meshOfTrees r`) remain true for all `1 ≤ r` and are proved directly by analyzing row-to-column transitions along any maximal geodesic.

---

### 4. Isolated Vertices in Proposition 4.1 (`arXiv:2109.09372v2`, Section 4, Line 244)

- **Compiled source statement (`geodesic_transversal_problem_on_networks.tex`:244, `arXiv:2109.09372v2`)**:
  > If $G$ is a graph, then $\mathrm{gpack}(\mathrm{cor}(G)) = \alpha'(G)$ and $\mathrm{gt}(\mathrm{cor}(G)) = \beta(G)$.
- **Note**: When $G$ contains an isolated vertex $v$, the attached pendant edge $vv'$ in $\mathrm{cor}(G)$ forms a connected component isomorphic to $K_2$ whose unique maximal geodesic is $(v, v')$. Thus each isolated vertex of $G$ adds `1` to both $\mathrm{gpack}(\mathrm{cor}(G))$ and $\mathrm{gt}(\mathrm{cor}(G))$ without contributing to $\alpha'(G)$ or $\beta(G)$. On the nontrivial graph $G = K_2 \sqcup K_1$ (`edgePlusIsolatedFin3` on `Fin 3`), $\alpha'(G) = \beta(G) = 1$ whereas $\mathrm{gpack}(\mathrm{cor}(G)) = \mathrm{gt}(\mathrm{cor}(G)) = 2$ (and similarly `0` vs. `1` on `⊥ : SimpleGraph (Fin 1)`).
- **Counterexample & Lean formalization**:
  - `prp_corona_nontrivial_isolated_sharpness` in [`Papers/arxiv_2109_09372/LeafAttachment.lean`](Papers/arxiv_2109_09372/LeafAttachment.lean) proves `edgePlusIsolatedFin3 ≠ ⊥`, `edgePlusIsolatedFin3.maxMatchingSize = 1`, `edgePlusIsolatedFin3.vertexCoverNum.toNat = 1`, and `edgePlusIsolatedFin3.coronaK1.geodesicPackingNum = edgePlusIsolatedFin3.coronaK1.geodesicTransversalNum = 2` (complemented by `prp_corona_isolated_sharpness` on `⊥ : SimpleGraph (Fin 1)`).
  - `prp_corona_gpack` and `prp_corona_gt` establish $\mathrm{gpack}(\mathrm{cor}(G)) = \alpha'(G)$ and $\mathrm{gt}(\mathrm{cor}(G)) = \beta(G)$ under `G.HasNoIsolatedVertices`, while `prp_corona_general` proves the unconditional formulas `G.coronaK1.geodesicPackingNum = G.maxMatchingSize + G.isolatedCount` and `G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat + G.isolatedCount`.

---

### 5. Vertex Cardinality $|V(H)|$ vs. $|V(G)|$ in Section 5 (`arXiv:2109.09372v2`, Line 341)

- **Compiled source statement (`geodesic_transversal_problem_on_networks.tex`:341, `arXiv:2109.09372v2`)**:
  > Let $G$ be an $r$-layer hexagonal carbon nanosheet, and $M$ the matching as defined above. Then $|M| = 6(1 + \ldots + r - 1) = 3(r^2 - r)$. In addition, $|V(H)| = 6r^2$, cf. also [ChSh90]. Now, it is straightforward to see: $\mathrm{gt}(H) = |V(H)| - |M| = 6r^2 - 3(r^2 - r) = 3(r^2 + r)$.
- **Note**: In Proposition 4.3, $\mathrm{gt}(G_M) = |V(G)| - |M|$ is expressed in terms of the vertex count $|V(G)|$ of the base graph $G$ (`hexCarbonNanosheet r`), which indeed equals $6r^2$ (matching Chen–Shin–Kandlur 1990). Line 341 writes $|V(H)| = 6r^2$ in place of $|V(G)| = 6r^2$. The $r$-layer hexagonal silicate sheet $H$ itself has $6r^2$ silicon vertices, $9r^2 - 3r$ degree-`2` oxygen vertices, and $6r^2 + 6r$ pendant oxygen vertices, for a total of $|V(H)| = 21r^2 + 3r$ vertices ($24 \neq 6$ at $r = 1$).
- **Counterexample & Lean formalization**:
  - `card_hexCarbonVertex` in [`Papers/arxiv_2109_09372/HexCarbonNanosheet.lean`](Papers/arxiv_2109_09372/HexCarbonNanosheet.lean) proves `Fintype.card (HexCarbonVertex r) = 6 * r ^ 2`.
  - `card_hexagonalSilicateSheet` in [`Papers/arxiv_2109_09372/SilicateSheet.lean`](Papers/arxiv_2109_09372/SilicateSheet.lean) proves `Fintype.card V = 21 * r ^ 2 + 3 * r` for every `r`-layer hexagonal silicate sheet `H`, and `card_hexSilicateSheet_one` proves `Fintype.card (HexSilicateVertex 1) = 24 ≠ 6 * 1 ^ 2`.
  - `gt_hexagonalSilicateSheet` proves `H.geodesicPackingNum = 3 * (r ^ 2 + r)` and `H.geodesicTransversalNum = 3 * (r ^ 2 + r)` for all `1 ≤ r`.

## Source & Attribution

- **Title**: *The geodesic transversal problem on some networks*
- **Authors**: Paul Manuel, Boštjan Brešar, Sandi Klavžar
- **Source**: `https://arxiv.org/abs/2109.09372` (`arXiv:2109.09372v2`, arXiv `math.CO`, submitted 2021-09-20; sole version on arXiv)
- **Source Paper License**: CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code `https://creativecommons.org/publicdomain/zero/1.0/legalcode`) — dedicated to the public domain by the authors
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of CC0 1.0 Universal, the original work and this formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_09372.lean`, `Papers/arxiv_2109_09372/*.lean`, and `README.md`) is an AI-generated formalization adapted from `arXiv:2109.09372v2`. Mathematical statements, definitions, and proofs have been translated into Lean 4 and verified with explicit parameter bounds and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors is implied.

## Overview & Scope

This directory formalizes every formalizable compiled result from Sections 1–5 of `geodesic_transversal_problem_on_networks.tex` (Section 6 consists solely of open-problem remarks). All declarations live inside `namespace Papers.arxiv_2109_09372` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2109_09372.lean`](Papers/arxiv_2109_09372/) | Root export importing all nine submodules below |
| [`Papers/arxiv_2109_09372/Basic.lean`](Papers/arxiv_2109_09372/Basic.lean) | Section 1 shortest path union cover comparison; Section 2 bounds (Observation 1, Observation 2), sharpness, and gaps |
| [`Papers/arxiv_2109_09372/TriangularNanosheet.lean`](Papers/arxiv_2109_09372/TriangularNanosheet.lean) | Section 2 Proposition 2.1 on $r$-layer triangular carbon nanosheets (`2 ≤ r` vs `r = 1`) |
| [`Papers/arxiv_2109_09372/GridAndBinaryTree.lean`](Papers/arxiv_2109_09372/GridAndBinaryTree.lean) | Section 3 Propositions 3.1 and 3.2 on $2$-dimensional square grids and complete binary trees |
| [`Papers/arxiv_2109_09372/MeshOfTrees.lean`](Papers/arxiv_2109_09372/MeshOfTrees.lean) | Section 3 meshes of trees $MoT(r)$ (Lemma 3.3, Theorem 3.4) and root-to-root maximal geodesic witness |
| [`Papers/arxiv_2109_09372/LeafAttachment.lean`](Papers/arxiv_2109_09372/LeafAttachment.lean) | Section 4 graph coronas (Proposition 4.1, Corollary 4.2) and matching-controlled leaf attachments (Proposition 4.3, Claim 4.4) |
| [`Papers/arxiv_2109_09372/SilicateSmoothing.lean`](Papers/arxiv_2109_09372/SilicateSmoothing.lean) | Section 5 subdivided matching-controlled leaf attachment `matchingSubdivLeafAttach` and degree-two smoothing invariance |
| [`Papers/arxiv_2109_09372/HexCarbonNanosheet.lean`](Papers/arxiv_2109_09372/HexCarbonNanosheet.lean) | Section 5 coordinate construction, central hexagon $C$, layer distance $d(x, C)$, and degrees of $r$-layer hexagonal carbon nanosheets |
| [`Papers/arxiv_2109_09372/HexCarbonMatching.lean`](Papers/arxiv_2109_09372/HexCarbonMatching.lean) | Section 5 degree/edge counts, layer matching $M$ of cardinality $3(r^2 - r)$, and odd-layer independent transversal $M'$ |
| [`Papers/arxiv_2109_09372/SilicateSheet.lean`](Papers/arxiv_2109_09372/SilicateSheet.lean) | Section 5 silicate sheet classification (Definition 5.1), isomorphism `H ≃g hexSilicateSheet r`, Theorem 5.2, exact formula $3(r^2 + r)$, and vertex count $21r^2 + 3r$ |

## Statement Correspondence

All Lean identifiers below reside in `namespace Papers.arxiv_2109_09372`.

| Source item (file:line) | Lean declaration(s) | Hypotheses | Conclusion | Definitions used | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1 remarks (`geodesic_transversal_problem_on_networks.tex`:90–94) | `geodesicTransversal_isShortestPathUnionCover`, `geodesicTransversal_shortestPathUnionCoverNum_le`, `tree_singleton_isShortestPathUnionCover`, `tree_shortestPathUnionCoverNum_eq_one`, `converse_shortestPathUnionCover_not_geodesicTransversal` | Finite simple graph `G` (`[Finite V]`, plus `[Nontrivial V]` and `G.IsTree` for `gcover(T) = 1`) | Every geodesic transversal is a shortest path union cover, `gcover(G) ≤ gt(G)`, any vertex in a tree is a shortest path union cover (`gcover(T) = 1`), and `K_{1,3}` gives a shortest path union cover that is not a geodesic transversal | `SimpleGraph.IsGeodesicTransversal`, `PaperLib.SimpleGraph.IsShortestPathUnionCover`, `PaperLib.SimpleGraph.shortestPathUnionCoverNum`, `SimpleGraph.starGraph` | Direct formalization |
| Observation 1 (`geodesic_transversal_problem_on_networks.tex`:109) | `two_le_card_maxGeodesicEndpointsFinset`, `ob_endvertices_left`, `ob_endvertices_sdiff_isGeodesicTransversal`, `ob_endvertices_right`, `ob_endvertices_left_edge_with_isolated_witness`, `ob_endvertices_left_counterexample_bot` | Finite simple graph `G` (`[Finite V]`); first inequality adds `G ≠ ⊥`; second inequality takes any `X' ⊆ X` with no maximal geodesic between two vertices of `X'` | `2 ≤ X.card`, `G.geodesicTransversalNum ≤ X.card - 1`, `X \ X'` is a geodesic transversal, and `G.geodesicTransversalNum ≤ X.card - X'.card`; `⊥ : SimpleGraph (Fin 2)` exhibits `X.card - 1 = 1 < 2 = gt(⊥₂)` while $K_2 \sqcup K_1$ witnesses `G ≠ ⊥` with an isolated vertex | `PaperLib.SimpleGraph.maxGeodesicEndpointsFinset`, `SimpleGraph.geodesicTransversalNum`, `edgePlusIsolatedFin3` | See Formalization Notes #1 |
| Section 2 remarks (`geodesic_transversal_problem_on_networks.tex`:113) | `ob_endvertices_sharp_pathGraph`, `ob_endvertices_sharp_completeGraph`, `ob_endvertices_starGraph_gap`, `ob_endvertices_starGraph_lt` | `2 ≤ n` for `pathGraph n`, `⊤ : SimpleGraph (Fin n)`, and `starGraph (0 : Fin (n + 1))` (`3 ≤ n` for strict inequality) | Sharpness `gt(P_n) = 1 = X.card - 1` and `gt(K_n) = n - 1 = X.card - 1`; gap `gt(K_{1,n}) = 1` vs `X.card - 1 = n - 1` | `SimpleGraph.pathGraph`, `⊤ : SimpleGraph (Fin n)`, `SimpleGraph.starGraph` | Direct formalization |
| Proposition 2.1 (`geodesic_transversal_problem_on_networks.tex`:127) | `TriCarbonVertex`, `triangularCarbonNanosheet`, `pgt_tri_car_nano`, `geodesicTransversalNum_triangularCarbonNanosheet_one`, `geodesicTransversalNum_triangularCarbonNanosheet_three` | `r`-layer triangular carbon nanosheet with `2 ≤ r` in `pgt_tri_car_nano` (for `r = 1`, `gt = 2` is proved separately) | `(triangularCarbonNanosheet r).geodesicTransversalNum = 3` for all `2 ≤ r`, and `= 2` at `r = 1` | `TriCarbonVertex`, `triangularCarbonNanosheet`, `triCarbonCorners`, `triCarbonDegTwo` | See Formalization Notes #2 |
| Observation 2 (`geodesic_transversal_problem_on_networks.tex`:139) | `ob_lowBound` | Arbitrary finite simple graph `G` (`{V : Type*} [Finite V]`) | `G.geodesicPackingNum ≤ G.geodesicTransversalNum` | `SimpleGraph.geodesicPackingNum`, `SimpleGraph.geodesicTransversalNum` | Direct formalization |
| Section 2 remarks (`geodesic_transversal_problem_on_networks.tex`:142) | `ob_lowBound_sharp_pathGraph`, `ob_lowBound_completeGraph_gap`, `ob_lowBound_completeGraph_lt` | `1 ≤ n` for `pathGraph n`, `2 ≤ n` (`3 ≤ n` for strict inequality) for `⊤ : SimpleGraph (Fin n)` | `gt(P_n) = 1 = gpack(P_n)`, whereas `gpack(K_n) = n / 2` and `gt(K_n) = n - 1` (`n / 2 < n - 1` for `3 ≤ n`) | `SimpleGraph.pathGraph`, `⊤ : SimpleGraph (Fin n)` | Direct formalization |
| Proposition 3.1 (`geodesic_transversal_problem_on_networks.tex`:158) | `tgt_2d_grid`, `geodesicTransversalNum_boxProd_pathGraph`, `tgt_2d_grid_one_two_sharpness`, `rectGridGraph_two_two_witness` | `2 ≤ r` and `2 ≤ s` (excluding degenerate `1`-row/column paths where `gt = 1`) | `(pathGraph r □ pathGraph s).geodesicTransversalNum = 2` (and same for `Combinatorics.Grid.rectGridGraph r s`); `1 < 2` at `(1, 2)` | `SimpleGraph.BoxProd`, `SimpleGraph.pathGraph`, `Combinatorics.Grid.rectGridGraph` | Direct formalization on both `pathGraph r □ pathGraph s` and `rectGridGraph r s` |
| Proposition 3.2 (`geodesic_transversal_problem_on_networks.tex`:176) | `tgt_cbt`, `tgt_cbt_zero`, `perfectBinaryTree_two_witness` | `1 ≤ r` for `r`-dimensional complete binary tree (`r = 0` gives `gt = 1`) | `(perfectBinaryTree r).geodesicTransversalNum = 2 ^ (r - 1)` | `SimpleGraph.perfectBinaryTree` | Direct formalization via `2^(r-1)` disjoint length-`2` cherry geodesics |
| Lemma 3.3 (`geodesic_transversal_problem_on_networks.tex`:196) | `MeshOfTreesVertex`, `meshOfTrees`, `lmot`, `motRootToRootWalk`, `isMaximalGeodesic_motRootToRootWalk`, `motRootToRootWalk_endpoints_not_mem_motEightCycleVerts` | `1 ≤ r` for `meshOfTrees r` (`MoT(r)`, `N = 2^r`) | Every maximal geodesic `p` in `meshOfTrees r` visits at least one red vertex and one blue vertex of some $8$-cycle `motEightCycleVerts r s`; `motRootToRootWalk r` is a maximal geodesic for `1 ≤ r` whose endpoints lie outside all $8$-cycles for `2 ≤ r` | `MeshOfTreesVertex`, `meshOfTrees`, `motEightCycleVerts`, `IsMotRed`, `IsMotBlue` | See Formalization Notes #3 |
| Theorem 3.4 (`geodesic_transversal_problem_on_networks.tex`:218) | `isGeodesicTransversal_motRedCycleVerts`, `tmot`, `motOneIsoCycleEight`, `meshOfTrees_one_witness`, `meshOfTrees_two_witness` | `1 ≤ r` for `meshOfTrees r` (`MoT(r)`, `N = 2^r`) | `(meshOfTrees r).geodesicTransversalNum = 2 ^ (2 * r - 1)`, realized by `motRedCycleVerts r` | `meshOfTrees`, `motRedCycleVerts`, `motEightCycleVerts` | See Formalization Notes #3 |
| Proposition 4.1 (`geodesic_transversal_problem_on_networks.tex`:244) | `prp_corona_gpack`, `prp_corona_gt`, `prp_corona_general`, `prp_corona_isolated_sharpness`, `prp_corona_nontrivial_isolated_sharpness` | Finite simple graph `G` with `G.HasNoIsolatedVertices` in `prp_corona_gpack`/`prp_corona_gt`; unrestricted finite `G` in `prp_corona_general` | `G.coronaK1.geodesicPackingNum = G.maxMatchingSize` and `G.coronaK1.geodesicTransversalNum = G.vertexCoverNum.toNat` when isolated-free; `+ G.isolatedCount` in general ($K_2 \sqcup K_1$ witnesses `2 ≠ 1`, `⊥ : SimpleGraph (Fin 1)` witnesses `1 ≠ 0`) | `SimpleGraph.coronaK1`, `SimpleGraph.maxMatchingSize`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.isolatedCount` | See Formalization Notes #4 |
| Corollary 4.2 (`geodesic_transversal_problem_on_networks.tex`:257) | `c_konig`, `prp_corona_cycleGraph_four_witness`, `c_konig_top_fin_three_gap` | Finite bipartite simple graph `G` (`G.IsBipartite`, with or without isolated vertices) | `G.coronaK1.geodesicPackingNum = G.coronaK1.geodesicTransversalNum` (strictly fails on non-bipartite `⊤ : SimpleGraph (Fin 3)` where `1 < 2`) | `SimpleGraph.coronaK1`, `SimpleGraph.IsBipartite` | Holds unconditionally for all bipartite `G` via Kőnig–Egerváry |
| Proposition 4.3, Claim 4.4 (`geodesic_transversal_problem_on_networks.tex`:276, 285) | `matchingLeafCount`, `matchingLeafAttach`, `prp_gpackGM_gpack`, `cla_claim1`, `prp_gpackGM_gt`, `prp_gpackGM_gt_eq_gpack`, `prp_gpackGM_cycleGraph_four_witness` | Finite simple graph `G`, matching `M` (`G.IsMatchingSet M`), and independent subset `M' ⊆ edgeMatchingVerts M` meeting every edge of `M` in a unique vertex | `(matchingLeafAttach G M).geodesicPackingNum = Fintype.card V - M.card`, `Sum.inl '' (Finset.univ \ M')` is a geodesic transversal (`cla_claim1`), and `(matchingLeafAttach G M).geodesicTransversalNum = Fintype.card V - M.card = gpack(G_M)` | `matchingLeafAttach`, `SimpleGraph.attachPendants`, `SimpleGraph.IsMatchingSet`, `SimpleGraph.edgeMatchingVerts` | Direct formalization |
| Definition 5.1 (`geodesic_transversal_problem_on_networks.tex`:321) | `IsSilicateSheet`, `IsHexagonalSilicateSheet`, `hexSilicateSheet`, `isSilicateSheet_hexSilicateSheet`, `isHexagonalSilicateSheet_hexSilicateSheet`, `iso_hexSilicateSheet` | `1 ≤ r` and finite simple graph `H` | Characterizes silicate sheets and `r`-layer hexagonal silicate sheets via `(H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r`, with canonical model `hexSilicateSheet r` and uniqueness `H ≃g hexSilicateSheet r` | `IsSilicateSheet`, `IsHexagonalSilicateSheet`, `hexSilicateSheet`, `SimpleGraph.smoothDegTwo`, `SimpleGraph.deletePendants` | Direct formalization |
| Theorem 5.2 (`geodesic_transversal_problem_on_networks.tex`:332) | `matchingSubdivLeafAttach`, `smoothDegTwo_iso_matchingLeafAttach`, `lgt_ggt_sg`, `gpack_eq_gt_smoothDegTwo_hexagonalSilicateSheet` | `1 ≤ r` and any `r`-layer hexagonal silicate sheet `H` (`IsHexagonalSilicateSheet r H`) | `H.geodesicPackingNum = H.geodesicTransversalNum`, both invariant under `smoothDegTwo` and equal to those of `G_M` | `IsSilicateSheet`, `IsHexagonalSilicateSheet`, `hexSilicateSheet`, `matchingSubdivLeafAttach`, `SimpleGraph.smoothDegTwo` | Direct formalization for arbitrary `H` |
| Section 5 calculation (`geodesic_transversal_problem_on_networks.tex`:341) | `card_hexCarbonVertex`, `card_hexCarbonMatching`, `gt_hexagonalSilicateSheet`, `card_hexagonalSilicateSheet`, `card_hexSilicateSheet_one`, `hexSilicateSheet_one_witness`, `hexSilicateSheet_two_witness` | `1 ≤ r` and `IsHexagonalSilicateSheet r H` | `H.geodesicPackingNum = 3 * (r ^ 2 + r)` and `H.geodesicTransversalNum = 3 * (r ^ 2 + r)`, while `Fintype.card V = 21 * r ^ 2 + 3 * r` (with `|V(G)| = 6r^2`) | `hexCarbonNanosheet`, `hexCarbonMatching`, `hexSilicateSheet`, `IsHexagonalSilicateSheet` | See Formalization Notes #5 |
