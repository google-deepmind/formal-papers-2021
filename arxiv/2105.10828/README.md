# Three New Decompositions of Graphs Based on a Vertex-Removing Synchronised Graph Product (`arXiv:2105.10828`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antoon H. Boode's preprint *"Three new decompositions of graphs based on a vertex-removing synchronised graph product"* (`arXiv:2105.10828` v1, 2021-05-22), built inside `namespace Papers.arxiv_2105_10828` on top of canonical `Mathlib` and `PaperLib` graph-theory and order-theory carriers.

## Formalization Notes

All line numbers and references below refer to the compiled body of `threenewgraphdecomposition.tex` (`arXiv:2105.10828` v1, submitted `2021-05-22`). Each statement discrepancy is accompanied by a compiling Lean 4 counterexample on genuine `LabelledDigraph` and matrix-graph carriers satisfying all standing assumptions of the preprint, together with the repaired Lean theorem.

---

### 1. In-Degree-Only vs. Simultaneous In/Out-Degree VRSP Deletion

- **Source locations**: Section 3 (lines 234–245); Section 4, Theorem 1 (lines 280–286) and Theorem 2 (lines 287–293); Section 5, Figures 2–3 discussion (lines 1748–1756).
- **Note**: Lines 234–238 describe deleting vertices with `d_Box^-(v) > 0` and `d_cur^-(v) = 0` iteratively (`vrspIn`), whereas lines 240–242 add `d_cur^+(v) = 0 ∧ d_Box^+(v) > 0` to the termination criterion (`vrsp`). Neither single definition simultaneously makes all of Theorems 1–2 and Figures 2–3 hold as stated:
  - Under `vrspIn`, Theorems 1 and 2 hold without any sink assumptions (`theorem_1_vrspIn`, `theorem_2_vrspIn`), but the Figures 2–3 example retains `37` vertices (`(i, j)` for `0 ≤ i, j < 6` together with `(6, 6)`) rather than `30` (`fig2_vrspIn_37`).
  - Under `vrsp`, the Figures 2–3 example (`fig2_decomp`) gives the intended `30`-vertex isomorphism, but Theorem 1 fails when `G.sinks ⊈ Y` and Theorem 2 fails when `G.sinks ⊈ X₂`.
- **Lean counterexamples**:
  - `fig2_vrspIn_37` (`ExampleFig2.lean`): proves `Nat.card (vrspInSet ...) = 37` and `IsEmpty (Iso fig2Graph (vrspIn ...))`.
  - `thm1_vrsp_counterexample` (`Errata.lean`): on the 3-vertex acyclic connected graph `errThm1G` (`0 →₀ 2`, `0 →₁ 1`) with `X = {0, 1}`, `Y = {2}`, all hypotheses of Theorem 1 hold (`vrspIn` succeeds), yet `vrsp` deletes sink `(1, contracted)`.
  - `thm2_vrsp_counterexample` (`Errata.lean`): on the 4-vertex acyclic connected graph `errThm2G` (`0 →₁ 1`, `0 →₀ 2`, `2 →₂ 3`) with `X₁ = {0, 1}`, `Y = {2}`, `X₂ = {3}`, all hypotheses of Theorem 2 hold (`vrspIn` succeeds), yet `vrsp` deletes sink `(1, [0])`.
- **Formalization**: Formalize both `vrspIn` and `vrsp` (`Products.lean`); state `theorem_1_vrspIn` (`CutDecompositions.lean`) and `theorem_2_vrspIn` (`ThreeCutDecompositions.lean`) verbatim, and add `G.sinks ⊆ Y` in `theorem_1_vrsp` and `G.sinks ⊆ X₂` in `theorem_2_vrsp`.

---

### 2. Slice-Intersection Connectivity on Disjoint Vertex Subsets vs. Slice Collections

- **Source locations**: Section 5 (Requirements 4 and 6, lines 1733 and 1735; Claim 1 proof, lines 2145 and 2150).
- **Note**: Requirements 4 and 6 state that for any division `R'_i = R'_{i_1} ∪ R'_{i_2}` of a row vertex fiber (or `C'_j = C'_{j_1} ∪ C'_{j_2}` of a column fiber), there exist slices `X'_{k,x} ⊆ R_{i_1}` and `X'_{l,y} ⊆ R_{i_2}` with `X'_{k,x} ∩ X'_{l,y} ≠ ∅`. When `R'_{i_1}` and `R'_{i_2}` are disjoint sets (a bipartition of the vertices), any two subsets `s₁ ⊆ R'_{i_1}` and `s₂ ⊆ R'_{i_2}` are necessarily disjoint, making the literal condition unsatisfiable.
- **Lean counterexamples**:
  - `sec5_req4_disjoint_impossible` (`Errata.lean`): proves `Disjoint R₁ R₂ → ¬ ∃ s₁ ∈ slices, ∃ s₂ ∈ slices, s₁ ⊆ R₁ ∧ s₂ ⊆ R₂ ∧ (s₁ ∩ s₂).Nonempty`.
  - `sec5_req4_counterexample` (`Errata.lean`): on `Fin 2` with single slice `[Set.univ]`, `SliceFiberConnected` holds while the literal vertex-bipartition condition fails for `{0} ∪ {1}`.
- **Formalization**: Formulate fiber connectivity over bipartitions `(A₁, A₂)` of the *collection of row/column slices* (`SliceIntersectionConnected`, `SliceFiberConnected` in `MatrixDefs.lean`), which suffices to equate `OverlapRel` with coordinate equality (`overlapRel_iff_coord_eq`).

---

### 3. Omitted Hypotheses in Claim 1 and Theorem 3

- **Source locations**: Section 5, Definition of bipartite matrix graph and semicomplete bipartite subgraphs (lines 201, 1729–1736), Theorem 3 (lines 2099–2179), and Claim 1 (lines 2138–2164).
- **Discrepancies**:
  1. **Global vs. intra-part non-same-row/column bipartite arcs (line 2104)**: Line 2104 forbids arcs with both ends in `X_a` or both ends in `X_b`, rather than forbidding same-row or same-column arcs globally across `B(X_a, X_b)`. On a bipartite matrix graph having a single same-row arc `(0, 0) →₀ (0, 2)` between disjoint singleton grids, Claim 1 and Theorem 3 fail because an extra `0`-arc `(1, 0) →₀ (1, 2)` appears in `induce Z`, `vrspIn`, and `vrsp`.
  2. **Row/column source and sink uniformity (lines 2099–2109)**: When one vertex in a row or column is a source (or sink) while another vertex in the same row or column has an incoming (or outgoing) arc, the coordinate projections create spurious incoming/outgoing Cartesian edges at real vertices or retain isolated phantoms.
  3. **Positive phantom Cartesian in-degree under `vrspIn` (lines 2099–2109, 2170–2176)**: Under `vrspIn`, phantom pairs `(s, t) ∉ Z` having `d_Box^-(s, t) = 0` are never removed, even when `G` is acyclic, has no isolated vertices, and satisfies both source and sink uniformity.
  4. **Positive phantom total Cartesian degree / no isolated vertices under `vrsp` (lines 201, 2099–2109)**: Because line 201 permits edgeless semicomplete bipartite subgraphs, an edgeless graph satisfies the definition while retaining all phantom pairs under `vrsp`.
- **Lean counterexamples**:
  - `thm5_same_row_counterexample` (`ErrataBipartite.lean`): 8-vertex acyclic graph `errSameRowG` (`errSameRowParts`) with no isolated vertices, uniform sources/sinks, and zero intra-part arcs, where Claim 1 (`induce Z`), `vrspIn`, and `vrsp` all have `≥ 2` `0`-arcs vs. `1` in `errSameRowG`.
  - `thm5_non_unif_source_counterexample` (`ErrataBipartite.lean`): 4-vertex acyclic `BipartiteMatrixGraph` `errNonUnifG` (`0 →₀ 2`, `1 →₁ 3`, `2 →₁ 3`, `row 1 = row 2`) satisfying sink uniformity and no isolated vertices, failing both `vrsp` (`3 ≠ 4` vertices) and `vrspIn` (which retains isolated vertex `(0, 1)`).
  - `thm5_vrspIn_phantom_counterexample` (`Errata.lean`): 3-vertex acyclic `BipartiteMatrixGraph` `errInPhantomG` (`0 →₀ 2`, `1 →₁ 2`, no isolated vertices, uniform sources/sinks) whose `vrspIn` retains `4` vertices vs. `3`.
  - `thm5_isolated_edgeless_counterexample` (`Errata.lean`): 2-vertex edgeless `BipartiteMatrixGraph` `errEdgelessG` whose `vrsp` retains `4` vertices vs. `2`.
- **Formalization**: Enforce `no_same_row_col` globally in `BipartiteMatrixGraph`, add source uniformity (`hsrc_unif`) and positive phantom Cartesian in-degree (`hphant_in`) in `theorem_5_vrspIn`, and add `hsrc_unif`, `hsnk_unif`, and `hphant_deg` in `theorem_5_vrsp` (`BipartiteDecomp.lean`; `theorem_5_vrsp_of_no_isolated` discharges `hphant_deg` automatically when `G` has no isolated vertices).

---

### 4. Coordinate-Aligned vs. Unaligned Row/Column Isomorphisms in Theorem 4

- **Source locations**: Section 5, Cartesian matrix graph definition (line 1743) and Theorem 4 (lines 2501–2528).
- **Note**: Requiring only abstract row/column subgraph isomorphisms `G[R_x] ≅ G[R_y]` and `G[C_x] ≅ G[C_y]` does not enforce coordinate alignment across columns or rows: two rows (or columns) can be abstractly isomorphic while carrying identically labelled arcs between misaligned second (or first) coordinates, generating extra arcs in the quotient contractions and products.
- **Lean counterexample**:
  - `thm6_unaligned_counterexample` (`ErrataMatrix.lean`): 6-vertex acyclic weakly connected matrix graph `errUnalignedG` on `Fin 3 × Fin 2` with no isolated vertices, pairwise isomorphic rows `G[R_x] ≅ G[R_y]`, and pairwise isomorphic columns `G[C_0] ≅ G[C_1]` (`(0,0) →₁ (1,0)` vs. `(0,1) →₁ (2,1)`), where `cartesianProd`, `vrspIn`, and `vrsp` all contain `≥ 4` `1`-arcs compared to `2` in `errUnalignedG`.
- **Formalization**: Formalize coordinate-aligned `AlignedCartesianBlock` (`MatrixDefs.lean`) and `CartesianMatrixGraph` (`CartesianDecomp.lean`), proving `theorem_6_cartesianProd`, `theorem_6_vrspIn`, and `theorem_6_vrsp`.

---

### 5. Omitted Hypotheses in Claim 2 and Theorem 5

- **Source locations**: Section 5, Theorem 5 (lines 2561–2572 and 2906–2996) and Claim 2 (lines 2916–2962).
- **Discrepancies**:
  1. **Row and column isolation of maximal Cartesian blocks (Claim 2 & Theorem 5)**: Requiring Cartesian blocks `G_M` to be maximal and pairwise vertex-disjoint (lines 2563, 2567) does not prevent vertices outside a block `G_M` from lying in the same matrix row or column as `G_M`. Those outside vertices receive spurious Cartesian block arcs in the quotient product.
  2. **Global vs. intra-block non-same-row/column bipartite arcs (line 2568, Claim 2 & Theorem 5)**: Line 2568 forbids same-row/column bipartite arcs only when both ends belong to a Cartesian block `V(G_{M_x})`, allowing same-row or same-column bipartite arcs outside `G_M` to duplicate across quotient classes.
  3. **Bipartite source/sink uniformity and phantom boundary walks (Theorem 5, lines 2971–2980)**: The proof of Theorem 5 at lines 2971–2980 argues that every `level > 0` phantom either backtracks to `Z` or backtracks to a `level 0` phantom that is deleted. This overlooks both bipartite source/sink uniformity and directed walks inside the phantom subgraph `(range M.coordPair)ᶜ` starting at a `0`-in-degree-Box phantom (`in-deg_Box = 0`) and ending at a `0`-out-degree-Box phantom (`out-deg_Box = 0`), along which every phantom survives both `vrsp` and `vrspIn`.
- **Lean counterexamples**:
  - `thm7_non_isolated_counterexample` (`ErrataMatrix.lean`): 8-vertex acyclic weakly connected graph `errNonIsolG` with no isolated vertices, maximal block `errNonIsolBlock = {0,1} × {1,2}`, disjoint bipartite arcs, and bipartite source/sink uniformity, where outside vertices `(0,0)` and `(1,0)` share rows `0, 1` with `errNonIsolBlock` and create a spurious `1`-arc `(0,0) →₁ (1,0)` in `induce Z`, `vrspIn`, and `vrsp`.
  - `thm7_same_row_bip_counterexample` (`ErrataCombined.lean`): 9-vertex acyclic weakly connected graph `errCombSameRowG` with no isolated vertices, maximal and isolated `errCombSameRowBlock`, zero intra-block bipartite arcs, and bipartite source/sink uniformity, where same-row bipartite arc `(0,0) →₀ (0,1)` outside `errCombSameRowBlock` creates a spurious `0`-arc `(1,0) →₀ (1,1)` in `induce Z`, `vrspIn`, and `vrsp`.
  - `thm7_phantom_walk_counterexample` (`ErrataCombined.lean`): 8-vertex acyclic weakly connected `CombinedMatrixGraph` `errPhWalkG` (`errPhWalkMatrix`) with two maximal isolated blocks `{0,1} × {0,3}` and `{2,3} × {1,2}`, one bipartite arc `(2,1) →₄ (1,3)`, no isolated vertices, and bipartite source/sink uniformity, containing phantom boundary walk `(0,1) →₂ (0,2) →₁ (1,2)` and retaining `≥ 12` vertices (`≠ 8`) in both `vrsp` and `vrspIn`.
- **Formalization**: Include `cart_isolated` and global `bip_no_same_row_col` in `CombinedMatrixGraph` (`CombinedMatrix.lean`, proving `claim4`), add `hbip_src` and `hphant_in` in `theorem_7_vrspIn`, and add `hbip_src`, `hbip_snk`, and absence of phantom boundary walks `hnowalk` in `theorem_7_vrsp` (`CombinedDecomp.lean`, with corollaries `theorem_7_vrsp_of_phant_in` and `theorem_7_vrsp_of_phant_out`).

## Source & Attribution

- **Title**: *Three new decompositions of graphs based on a vertex-removing synchronised graph product*
- **Author(s)**: Antoon H. Boode
- **Copyright**: Copyright © 2021 Antoon H. Boode (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10828 (`arXiv:2105.10828v1` v1); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers every compiled mathematical definition, proposition, claim, theorem, and worked example (Figures 1–5) in `threenewgraphdecomposition.tex`.
- **Amended statements**: Several theorems in `arXiv:2105.10828` require sharper structural hypotheses or separating the in-degree-only VRSP (`vrspIn`) from the simultaneous in/out-degree VRSP (`vrsp`). All such statement discrepancies are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples on genuine graph carriers.

## Module Architecture

- [`../arxiv_2105_10828.lean`](Papers/arxiv_2105_10828/) — Umbrella module re-exporting all formalization submodules.
- [`Defs.lean`](Papers/arxiv_2105_10828/Defs.lean) — Labelled directed multigraphs (`LabelledDigraph`), bridges to `Digraph` and `DirectedMultigraph`, degrees, sources/sinks, cuts, level sets, weak connectivity, induced and arc-induced subgraphs, bipartite/complete/semicomplete subgraphs, and labelled graph isomorphisms (`Iso`).
- [`Contractions.lean`](Papers/arxiv_2105_10828/Contractions.lean) — Single-subset contractions (`G.contract X`), quotient contractions, simultaneous disjoint-family contractions (`G.contractFamily X`), and iterated sequential contractions (`G.contractSeq slices`) via `OverlapRel`.
- [`Products.lean`](Papers/arxiv_2105_10828/Products.lean) — Cartesian product (`cartesianProd`), intermediate product (`intermProd`), both VRSP variants (`vrspIn` and `vrsp`), fixed-point and finite-iteration equivalence (`Order.interiorFixedPoint`), acyclicity, commutativity/associativity, `n`-fold products, and trivial/non-trivial bipartite idempotence.
- [`DecompositionCore.lean`](Papers/arxiv_2105_10828/DecompositionCore.lean) — Congruence isomorphisms (`vrspInCongr`, `vrspCongr`), disjoint-label collapse, acyclic closure criteria, boundary-walk VRSP elimination (`vrspSet_disjoint_of_no_boundary_walk`), and `coordQuotient`.
- [`CutDecompositions.lean`](Papers/arxiv_2105_10828/CutDecompositions.lean) — Theorem 1: `theorem_1_vrspIn` (verbatim under `vrspIn`) and `theorem_1_vrsp` (repaired under `vrsp` with `G.sinks ⊆ Y`).
- [`ThreeCutHelpers.lean`](Papers/arxiv_2105_10828/ThreeCutHelpers.lean) & [`ThreeCutDecompositions.lean`](Papers/arxiv_2105_10828/ThreeCutDecompositions.lean) — Theorem 2: `theorem_2_vrspIn` (verbatim under `vrspIn`) and `theorem_2_vrsp` (repaired under `vrsp` with `G.sinks ⊆ X₂`).
- [`MatrixDefs.lean`](Papers/arxiv_2105_10828/MatrixDefs.lean) — Matrix coordinate projections, rectangular grids (`IsGrid`), slice-fiber hypergraph connectivity (`SliceFiberConnected`), `AlignedCartesianBlock`, and isolation/maximality predicates.
- [`BipartiteDecomp.lean`](Papers/arxiv_2105_10828/BipartiteDecomp.lean) — Claim 1 (`claim3`) and Theorem 3: `BipartiteMatrixGraph`, `theorem_5_vrspIn`, `theorem_5_vrsp`, and `theorem_5_vrsp_of_no_isolated`.
- [`CartesianDecomp.lean`](Papers/arxiv_2105_10828/CartesianDecomp.lean) — Theorem 4 and `n`-fold Cartesian remark: `CartesianMatrixGraph`, `theorem_6_cartesianProd`, `theorem_6_vrspIn`, `theorem_6_vrsp`, `vrspList_iso_cartesianProdList`, and `cartesianProd_cartesianMatrixGraph`.
- [`CombinedMatrix.lean`](Papers/arxiv_2105_10828/CombinedMatrix.lean) & [`CombinedDecomp.lean`](Papers/arxiv_2105_10828/CombinedDecomp.lean) — Claim 2 (`claim4`) and Theorem 5: `CombinedMatrixGraph`, `theorem_7_vrspIn`, `theorem_7_vrsp`, `theorem_7_vrsp_of_phant_in`, and `theorem_7_vrsp_of_phant_out`.
- [`Examples.lean`](Papers/arxiv_2105_10828/Examples.lean), [`ExampleBipartite.lean`](Papers/arxiv_2105_10828/ExampleBipartite.lean), [`ExampleFig2.lean`](Papers/arxiv_2105_10828/ExampleFig2.lean), & [`ExampleFig4.lean`](Papers/arxiv_2105_10828/ExampleFig4.lean) — Positive examples, Figures 1–5 (`fig1_decomp` for Figure 1, `fig2_decomp` and `fig2_vrspIn_37` for Figures 2–3, `fig3_decomp` for Figure 4, and `fig4_decomp` for Figure 5), non-associativity (`vrsp_not_associative`), bipartite idempotence/non-idempotence, and joint intended-domain witnesses (`theorem_1_witness`, `theorem_2_witness`).
- [`Errata.lean`](Papers/arxiv_2105_10828/Errata.lean), [`ErrataBipartite.lean`](Papers/arxiv_2105_10828/ErrataBipartite.lean), [`ErrataMatrix.lean`](Papers/arxiv_2105_10828/ErrataMatrix.lean), & [`ErrataCombined.lean`](Papers/arxiv_2105_10828/ErrataCombined.lean) — Compiling Lean 4 counterexamples on genuine graph and matrix-graph carriers for every discrepancy in `## Formalization Notes`.
