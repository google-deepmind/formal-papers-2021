# Formalization of *Embedding Grid Graphs on Surfaces* (`arXiv:2104.12270v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Embedding Grid Graphs on Surfaces*
- **Author(s)**: Christian Millichap, Fabian Salinas
- **Copyright**: Copyright © 2021 Christian Millichap, Fabian Salinas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12270v2 (`arXiv:2104.12270v2`, submitted 2021-04-25); DOI: https://doi.org/10.1007/s00373-022-02488-w; *Graphs and Combinatorics*, vol. 38, Article number 87 (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 development formalizes Christian Millichap and Fabian Salinas, *Embedding Grid Graphs on Surfaces* (`arXiv:2104.12270v2`, submitted 2021-04-25, compiled source `EmbedGridFinal.tex`), inside `namespace Papers.arxiv_2104_12270`.

All formalized definitions, theorems, and supporting combinatorial infrastructure across `Papers/arxiv_2104_12270/` and their reusable `PaperLib` prerequisites are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external megatheorems.

### Conventions & Scope Notes

- **Positive grid parameters**: Throughout `EmbedGridFinal.tex`, $\mathbb{N}$ denotes positive integers ($1 \le \alpha_i$) and $\mathbb{N}_0$ denotes nonnegative integers. In Lean, grid parameters $\alpha : \mathrm{Fin}\ k \to \mathbb{N}$ carry the explicit positivity predicate `IsPositiveGridParam α` (`∀ i, 1 ≤ α i`) wherever required by the paper's statements.
- **Open Conjecture 1 (`EmbedGridFinal.tex:618-621`)**: Formalized as the `Prop` predicate `Papers.arxiv_2104_12270.threeDimEvenGridGenusConjecture`, together with verified proofs on the two infinite families `G(α₀, α₁, 1)` (`conjecture1_holds_on_Da_b_1`) and `G(α, 2, 2)` (`conjecture1_holds_on_Da_2_2`).
- **Source statement repairs**: Two discrepancies in the compiled source are formally documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):
  1. Corollary 2 (the outer-perimeter genus corollary, `EmbedGridFinal.tex:420-422`) fails when all three parameters are odd (`cor_perimeter_counterexample_one_one_one`, `cor_perimeter_counterexample_allOdd`), and holds under the repaired hypothesis `∃ i : Fin 3, α i % 2 = 0` (`cor_perimeter_repaired`).
  2. The proof-only remark in Theorem 3 (`EmbedGridFinal.tex:574`) overclaims non-quadrilaterality when one parameter is `1` (`erratum_thm_genus_quadrilateral_overclaim`, disproved via `G(2, 1, 1)`), sharpened to `(α₁ % 2 = 0 ∧ 2 ≤ α₂) ∨ (α₂ % 2 = 0 ∧ 2 ≤ α₁)` (`thm_genus_not_quadrilateral_iff`), while Theorem 3 itself (`thm_genus`) holds in full.

## Module Structure

### Reusable `PaperLib` Foundations

Paper-independent combinatorial graph-embedding results and grid-rotation constructions live in `PaperLib.Combinatorics.*`:

- `PaperLib.Combinatorics.Grid.GridGraph`: $k$-dimensional grid graphs `gridGraph α`, coordinate symmetries (`gridGraphCongr`), product splittings (`gridGraphSnocIso`), subgraph embeddings, vertex/edge counts, connectedness, and girth `4`.
- `PaperLib.Combinatorics.Grid.{RectGridRotation,ThreeWallShell,PrismGrid,AllOddCube,GridRotationGluing,GridGenus}`: explicit planar rotation systems on rectangular grids and three-wall shells, quadrilateral embeddings of prism grids and all-odd 3D grids, explicit single-outer-face rotation gluings for 3D grids with 1, 2, or 3 even parameters, and inductive bridge gluing for `graphGenus_gridGraph_snoc_le`.
- `PaperLib.Combinatorics.RibbonGraph.RotationMap.{Faces,CotreeGenus,WedgeGenus,BlockAdditivity,MaxGenus,UpperEmbeddable,Interpolation,TriangleFreeGenus}`: orientable 2-cell surface embeddings via rotation systems, Euler formula, one-point-union genus additivity, Battle--Harary--Kodama--Youngs block additivity, maximum genus, Xuong/Mohar--Pisanski--Škoviera upper-embeddability of Cartesian products, Duke's interpolation theorem, and bipartite/triangle-free Euler genus bounds (`quadrilateralDistance`, `graphGenus_eq_euler_girth_iff`).
- `PaperLib.Combinatorics.SurfaceEmbedding.{BridgeGluing,ProductGluing,AlternatingGluing}`: handle/bridge gluing of rotation maps and alternating product surface embeddings.

### Paper Modules (`Papers/arxiv_2104_12270/`)

- `Papers/arxiv_2104_12270.lean`: umbrella entry point exporting all nine modules below.
- `Papers/arxiv_2104_12270/Defs.lean`: `IsPositiveGridParam`, the $K_{3,3}$-chain $T_n$ (`chainK33Graph`), outer perimeter `outerPerimeter`, minimal-genus parameter collection `minimalGenusGridParams` ($\mathscr{C}_g$), and `threeDimEvenGridGenusConjecture`.
- `Papers/arxiv_2104_12270/CubeComplex.lean`: Euclidean cube complex $W(\alpha)$, boundary surface $S(\alpha) = \partial W(\alpha)$, boundary 1-skeleton, and Euclidean grid skeleton $Y(\alpha)$.
- `Papers/arxiv_2104_12270/AllOddSurface.lean`: geometric-combinatorial bridge establishing Proposition 2 (`prop_3dalloddgenus`), surface skeleton identity, and the `(2, 2, 2)` failure witness (`allOdd_construction_fails_even_two_two_two`).
- `Papers/arxiv_2104_12270/Background.lean`: vertex/edge counts (`lemma_verticesforgrids`), Euler girth bound (`prop_Eulergirth`, `cor_Eulergirth`), White's Theorem 4 (`thm_kdimgenus1`), and block/component genus additivity (`thm_Blocks`).
- `Papers/arxiv_2104_12270/LowerMinors.lean`: iterated disjoint unions, the subgraph $\Gamma \subset G(\alpha,2,1)$ with $T_{\lfloor \alpha/2 \rfloor}$ minor, vertex-disjoint copies of $\Gamma$ in $G(\alpha_1,\alpha_2,1)$, and the $K_{3,4\alpha}$ minor of $G(\alpha,2,2)$.
- `Papers/arxiv_2104_12270/ChainGenus.lean`: exact block decomposition of $T_n$ (`lem_Kngraph`) and lower bounds `lem_genuslowerbound` and `mul_div_two_le_graphGenus_da_b_one`.
- `Papers/arxiv_2104_12270/EvenUpperBounds.lean`: parity-case 3D upper bounds (`prop_3dcase3`), closed-form rational upper bounds, outer-perimeter counterexamples and repair (`cor_perimeter_repaired`), and general $k$-dimensional inductive bound (`lem_badgenusupperbound`).
- `Papers/arxiv_2104_12270/LowerBounds.lean`: `lem_Da11`, exact genus and non-quadrilateral classification of $G(\alpha_1,\alpha_2,1)$ (`thm_genus`, `thm_genus_not_quadrilateral_iff`), proof-overclaim refutation, quadrilateral distance divergence (`cor_quadrilateralDistance_tendsto`), exact genus of $G(\alpha,2,2)$ (`thm_Da22`), and verified families for Conjecture 1.
- `Papers/arxiv_2104_12270/MaxGenusAndClassification.lean`: upper-embeddability (`thm_UEmaintheorem`), maximum genus formula (`thm_MaxGenusGrids`), hypercube genus range (`cor_hypercuberange`), planar and toroidal grid classifications (`prop_PlanarGrid`, `thm_gridtorus`), and finiteness of $\mathscr{C}_g$ iff $g \neq 0$.

## Result Mapping (`EmbedGridFinal.tex` → Lean 4)

| Compiled Source Claim | Location | Lean 4 Declaration(s) |
| :--- | :--- | :--- |
| Lemma 1 | `EmbedGridFinal.tex:207` | `lemma_verticesforgrids` |
| Proposition 1 | `EmbedGridFinal.tex:222` | `prop_Eulergirth` |
| Corollary 1 | `EmbedGridFinal.tex:237` | `cor_Eulergirth` |
| Theorem 1 (White's Theorem 4) | `EmbedGridFinal.tex:256` | `thm_kdimgenus1` |
| Cube-complex boundary skeleton & `(2,2,2)` note | `EmbedGridFinal.tex:274,356` | `surfaceBoundaryOneSkeleton_eq_cubeUnionWOneSkeleton`, `allOdd_construction_fails_even_two_two_two` |
| Proposition 2 | `EmbedGridFinal.tex:303` | `prop_3dalloddgenus`, `prop_3dalloddgenus_with_surface_skeleton` |
| Proposition 3 | `EmbedGridFinal.tex:370` | `prop_3dcase3_oneEven`, `prop_3dcase3_twoEven`, `prop_3dcase3_allEven`, `prop_3dcase3` |
| Remark 1 (closed-form bounds) | `EmbedGridFinal.tex:410` | `remark_3dcase3_closedForm_{oneEven,twoEven,allEven}` |
| Corollary 2 (outer-perimeter genus; counterexamples & repair) | `EmbedGridFinal.tex:420` | `cor_perimeter_counterexample_{one_one_one,allOdd}`, `cor_perimeter_repaired` |
| Lemma 2 | `EmbedGridFinal.tex:436` | `lem_badgenusupperbound`, `lem_badgenusupperbound_k_eq_one` |
| Theorem 2 | `EmbedGridFinal.tex:460` | `thm_Blocks_blocks`, `thm_Blocks_components`, `thm_Blocks` |
| Definition 1 | `EmbedGridFinal.tex:468` | `chainK33Graph`, `chainK33Graph_one_iso_k33`, `chainK33Graph_succ_iso_onePointUnionPair` |
| Lemma 3 | `EmbedGridFinal.tex:483` | `lem_Kngraph`, `graphGenus_chainK33Graph` |
| Lemma 4 | `EmbedGridFinal.tex:510` | `lem_genuslowerbound`, `mul_div_two_le_graphGenus_da_b_one` |
| Lemma 5 | `EmbedGridFinal.tex:534` | `lem_Da11` |
| Theorem 3 & proof-note repair | `EmbedGridFinal.tex:546,574` | `thm_genus_eq`, `thm_genus`, `thm_genus_not_quadrilateral_iff`, `erratum_thm_genus_quadrilateral_overclaim` |
| Corollary 3 (quadrilateral distance divergence) | `EmbedGridFinal.tex:581` | `quadrilateralDistance_two_mul_two_one`, `cor_quadrilateralDistance_tendsto` |
| Theorem 4 | `EmbedGridFinal.tex:590` | `thm_Da22`, `isMinor_k3_4a_gridGraph` |
| Conjecture 1 & verified families | `EmbedGridFinal.tex:414,618` | `threeDimEvenGridGenusConjecture`, `conjecture1_holds_on_Da_b_1`, `conjecture1_holds_on_Da_2_2` |
| Theorem 5 | `EmbedGridFinal.tex:636` | `thm_UEmaintheorem` |
| Corollary 4 | `EmbedGridFinal.tex:650` | `thm_MaxGenusGrids` |
| Corollary 5 | `EmbedGridFinal.tex:664` | `cor_hypercuberange`, `cor_hypercuberange_hypercube` |
| Proposition 4 | `EmbedGridFinal.tex:683` | `graphGenus_gridGraph_eq_zero_iff`, `prop_PlanarGrid` |
| Theorem 6 | `EmbedGridFinal.tex:700` | `thm_gridtorus` |
| Theorem 7 (finiteness of $\mathscr{C}_g$) | `EmbedGridFinal.tex:736` | `thm_minimalGenusGrids_finite_iff`, `thm_minimalGenusGrids_isoClasses_finite_iff` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2104_12270`
- `lake exe axioms --module Papers.arxiv_2104_12270`

## Formalization Notes

This section records mathematical statement discrepancies and minor typographical notes found while formalizing Christian Millichap and Fabian Salinas, *Embedding Grid Graphs on Surfaces* (`arXiv:2104.12270v2`, submitted 2021-04-25, DOI `10.1007/s00373-022-02488-w`, compiled source `EmbedGridFinal.tex`). Every result, counterexample, and sharp repair below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies (Repaired)

### 1. Corollary 2 omits the even-parameter hypothesis (`EmbedGridFinal.tex:420-422`)

- **Compiled statement**: Immediately after introducing the outer face perimeter $P$ ($P = 0$ if all three parameters are odd, $P = 2\alpha_1 + 2\alpha_2$ if only $\alpha_3$ is even, and $P = 2\alpha_1 + 2\alpha_2 + 2\alpha_3$ if at least two parameters are even), Corollary 2 (`EmbedGridFinal.tex:420-422`) states that every 3-dimensional grid graph $G(\alpha_1, \alpha_2, \alpha_3)$ admits a 2-cell embedding on a surface $S$ of genus
  $$\gamma(S) = \frac{1}{2} + \frac{|E(G(\alpha_1, \alpha_2, \alpha_3))|}{4} - \frac{|V(G(\alpha_1, \alpha_2, \alpha_3))|}{2} + \frac{P}{8}.$$
- **Discrepancy**: The proof at `EmbedGridFinal.tex:425` treats the all-odd case by citing Proposition 2 (`EmbedGridFinal.tex:303-307`). However, Proposition 2 proves $\gamma(G(\alpha_1, \alpha_2, \alpha_3)) = 1 + |E|/4 - |V|/2$ (all faces are 4-cycles, with no exceptional outer face $F^*$ of boundary length $P$), whereas with $P = 0$ the corollary's right-hand side equals $\frac{1}{2} + |E|/4 - |V|/2 = \gamma(G) - \frac{1}{2}$, which is a half-integer and never an integer genus. In particular, for $G(1,1,1)$ we have $|V| = 8$, $|E| = 12$, $P = 0$, and the right-hand side evaluates to $-1/2$.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2104_12270.cor_perimeter_counterexample_one_one_one` (`Papers/arxiv_2104_12270/EvenUpperBounds.lean`): verifies that the right-hand side evaluates to $-1/2$ for $G(1, 1, 1)$ and that no orientable 2-cell surface embedding has genus $-1/2$.
  - `Papers.arxiv_2104_12270.cor_perimeter_counterexample_allOdd` (`Papers/arxiv_2104_12270/EvenUpperBounds.lean`): proves that for every positive all-odd 3-dimensional grid graph $G(\alpha)$, no orientable 2-cell surface embedding realizes genus $\frac{1}{2} + |E|/4 - |V|/2 + P/8$.
  - `Papers.arxiv_2104_12270.cor_perimeter_repaired` (`Papers/arxiv_2104_12270/EvenUpperBounds.lean`): under the repaired hypothesis `∃ i : Fin 3, α i % 2 = 0` (at least one even parameter), constructs an explicit closed orientable 2-cell surface embedding whose genus equals $\frac{1}{2} + |E|/4 - |V|/2 + P/8$. For all-odd parameters, Proposition 2 (`Papers.arxiv_2104_12270.prop_3dalloddgenus`) holds directly with constant term $1$ in place of $1/2$.

### 2. Overclaim in the proof of Theorem 3 on single-layer grids (`EmbedGridFinal.tex:574`)

- **Compiled text**: Theorem 3 (`EmbedGridFinal.tex:546-555`) correctly states that $\gamma(G(\alpha_1, \alpha_2, 1)) = \lfloor \alpha_1 / 2 \rfloor \lfloor \alpha_2 / 2 \rfloor$ and that infinitely many $G(\alpha_1, \alpha_2, 1)$ do not admit quadrilateral embeddings. However, the closing sentence of the proof (`EmbedGridFinal.tex:574`) states: *"Thus, if either $\alpha_1$ or $\alpha_2$ is even, then $G(\alpha_1, \alpha_2, 1)$ does not admit a quadrilateral embedding."*
- **Discrepancy**: Whenever one of $\alpha_1, \alpha_2$ equals $1$, the graph $G(\alpha_1, \alpha_2, 1)$ is isomorphic to the planar prism grid $G(\alpha, 1, 1)$, for which the Euler girth lower bound is $(\alpha - 1)(1 - 1)/4 = 0 = \gamma(G(\alpha, 1, 1))$, and Lemma 5 together with explicit planar quadrilateral rotation systems gives a quadrilateral embedding even when $\alpha$ is even (e.g., $G(2, 1, 1)$).
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2104_12270.gridGraph_two_one_one_admitsQuadrilateralEmbedding` and `Papers.arxiv_2104_12270.gridGraph_even_one_one_admitsQuadrilateralEmbedding` (`Papers/arxiv_2104_12270/LowerBounds.lean`): prove that $G(2, 1, 1)$ and every $G(\alpha, 1, 1)$ ($1 \le \alpha$) admit quadrilateral embeddings.
  - `Papers.arxiv_2104_12270.erratum_thm_genus_quadrilateral_overclaim` (`Papers/arxiv_2104_12270/LowerBounds.lean`): formally refutes the universal statement `∀ α₁ α₂ ≥ 1, (α₁ % 2 = 0 ∨ α₂ % 2 = 0) → ¬ AdmitsQuadrilateralEmbedding (gridGraph ![α₁, α₂, 1])`.
  - `Papers.arxiv_2104_12270.thm_genus_not_quadrilateral_iff` (`Papers/arxiv_2104_12270/LowerBounds.lean`): establishes the sharp characterization that $G(\alpha_1, \alpha_2, 1)$ ($\alpha_1, \alpha_2 \ge 1$) fails to admit a quadrilateral embedding if and only if $(\alpha_1 \text{ even} \land \alpha_2 \ge 2) \lor (\alpha_2 \text{ even} \land \alpha_1 \ge 2)$. Theorem 3 itself (`Papers.arxiv_2104_12270.thm_genus`) holds as stated.

### Minor Typographical Notes in Compiled TeX

- `EmbedGridFinal.tex:374` (Proposition 3, item 2): `G(\al_1, \al_2, -1, \al_3 - 1)` has an extraneous comma and stands for $G(\alpha_1, \alpha_2 - 1, \alpha_3 - 1)$.
- `EmbedGridFinal.tex:401` (proof of Proposition 3): the numerator `\al_1\al_2 + \al_1\al_2 + \al_2\al_3` duplicates $\alpha_1\alpha_2$ in place of $\alpha_1\alpha_2 + \alpha_1\alpha_3 + \alpha_2\alpha_3$, which appears correctly in the statement at `EmbedGridFinal.tex:375`.
- `EmbedGridFinal.tex:760-761` (proof of Theorem 7, finiteness of $\mathscr{C}_g$): the intermediate simplification at line 760 writes `-\frac{k}{4}(\alpha-1)` instead of `-\frac{k}{4}(\alpha+1)`, which simplifies to the correct expression `(\frac{k-3}{4})\alpha - \frac{5+k}{4}` on line 761.
