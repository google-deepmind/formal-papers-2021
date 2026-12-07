# Merging Discrete Morse Vector Fields: Formalization in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric parallelization"* (`arXiv:2111.09295v2`).

## Formalization Notes

The notes below record the five statement discrepancies identified in the compiled LaTeX source of Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric parallelization"*, `arXiv:2111.09295v2` (`stubbornly.tex`), together with compiling Lean 4 counterexamples and amended formulations proved under standard Lean axioms.

### 1. First Parallelization Formula in Section 3 (`stubbornly.tex`, lines 655–657 and 683)

- **Source statement**: The first displayed formula of the main parallelization theorem states
  $$V_\alpha(K) = \bigl(V_\alpha(U[k]) \cup V_\alpha(W[k])\bigr) \setminus \Bigl(\bigl(V_\alpha(U[k]) \cup V_\alpha(W[k])\bigr) \setminus V_\alpha\bigl(U[2k+1] \cap W[2k+1]\bigr)\Bigr).$$
- **Formalization note**: For any sets $A, B$, $A \setminus (A \setminus B) = A \cap B$, so the formula discards every valid cell pair outside $U[2k+1] \cap W[2k+1]$ instead of subtracting only pairs in the overlap $U[k] \cap W[k]$. The proof text (lines 673–685) restricts attention to pairs $\sigma \in U[k] \cap W[k]$ before writing the difference.
- **Counterexample**: `Papers.arxiv_2111_09295.not_parallel_merging_first_formula_raw` in [PathComplex1D.lean](Papers/arxiv_2111_09295/PathComplex1D.lean) constructs the 1D cubical path complex $K = [0, 8]$ covered by $U = [0, 4]$ and $W = [3, 8]$ with $k = 1$ and strictly increasing grayscale values (`pathPrefixSum 9`), showing that $(v_8 \le e_7) \in V_{\mathrm{PLS}}(K)$ is excluded from the raw right-hand side because $U[3] \cap W[3] = [0, 7]$ omits $v_8$.
- **Formalized statement**: Replacing the outer union in the subtrahend by $V_\alpha(U[k] \cap W[k])$ yields the exact identity proved in `parallel_merging_first_formula_repaired` ([ParallelMerging.lean](Papers/arxiv_2111_09295/ParallelMerging.lean)) and `cw_parallel_merging_first_formula_repaired` ([CWParallelMerging.lean](Papers/arxiv_2111_09295/CWParallelMerging.lean)).

### 2. Algorithm 2, Loop 3 Update (`stubbornly.tex`, line 878)

- **Source statement**: Loop 3 updates the horizontally merged vertical strip-intersection field by
  $$(V_{i+1,j}^{j+1}[0,1])' = \bigl((V_{i,j}^{j+1}[0,1])' \cup V_{i+1,j}^{j+1}[0,1]\bigr) \setminus \bigl(V_{i,j}^\cap[1,0] \setminus V_{i,j}^\cap[1,1]\bigr).$$
- **Formalization note**: The subtrahend subtracts $V_{i,j}^\cap[1,0] \setminus V_{i,j}^\cap[1,1]$ instead of $V_{i,j}^\cap[0,1] \setminus V_{i,j}^\cap[1,1]$, leaving the preprocessed field $V_{i,j}^\cap[0,1]$ (line 859) unused and removing pairs on the horizontal boundary of the $[0, 1]$-enlarged overlap that lie in $V_{i,j}^\cap[1,0] \setminus V_{i,j}^\cap[1,1]$.
- **Counterexample**: `Papers.arxiv_2111_09295.not_distributedProcessLowerStars_raw_loop3` in [DistributedGridErrata.lean](Papers/arxiv_2111_09295/DistributedGridErrata.lean) exhibits a $2 \times 2$ grid subdivision with breakpoints $[0, 3, 6] \times [0, 3, 6]$ and injective grayscale function `loop3CounterG` on which the $1$-to-$2$ pair $([1, 2] \times \{4\} \le [1, 2] \times [3, 4])$ belongs to both the exact Loop 3 field and `processLowerStars (gridComplex G) loop3CounterG`, yet is omitted by `alg2Loop3Raw G loop3CounterG 1 0` and by `alg2Loop4WithRawLoop3 G loop3CounterG 1`.
- **Formalized statement**: Subtracting $V_{i,j}^\cap[0,1] \setminus V_{i,j}^\cap[1,1]$ restores exactness (`alg2Loop3`, `alg2Loop3_eq`, and `distributedProcessLowerStars_eq` in [DistributedGridAlgo.lean](Papers/arxiv_2111_09295/DistributedGridAlgo.lean)).

### 3. Algorithm 2, Loop 4 Update (`stubbornly.tex`, line 883)

- **Source statement**: Loop 4 writes for $j = 1, \dots, \ell - 1$:
  $$V'_{j+1} = (V'_{m,j} \cup V'_{m,j+1}) \setminus \bigl((V_{m,j}^{j+1})' \setminus (V_{m,j}^{j+1}[0,1])'\bigr).$$
- **Formalization note**: Indexing $V'_{m,j}$ rather than the accumulated field $V'_j$ (with $V'_1 = V'_{m,1}$) discards strips $1, \dots, j - 1$ at step $j + 1$ whenever $\ell \ge 3$.
- **Counterexample**: `Papers.arxiv_2111_09295.not_distributedProcessLowerStars_raw_loop4` in [DistributedGridErrata.lean](Papers/arxiv_2111_09295/DistributedGridErrata.lean) exhibits a $1 \times 3$ grid subdivision with breakpoints $[0, 3] \times [0, 3, 6, 9]$ and linear injective function `loop4CounterG(x, y) = x + 10y`, where `alg2Loop4Raw G loop4CounterG 2` omits the bottom-row pair $(\{1\} \times \{0\} \le [0, 1] \times \{0\}) \in \mathrm{processLowerStars}(\mathrm{gridComplex}\, G, \mathrm{loop4CounterG})$.
- **Formalized statement**: Accumulating $(V'_j \cup V'_{m,j+1}) \setminus ((V_{m,j}^{j+1})' \setminus (V_{m,j}^{j+1}[0,1])')$ from $V'_1 = V'_{m,1}$ recovers the exact global vector field and critical cell set (`alg2Loop4`, `alg2Loop4_eq`, `distributedProcessLowerStars_eq`, and `distributedProcessLowerStarsCritical_eq` in [DistributedGridAlgo.lean](Papers/arxiv_2111_09295/DistributedGridAlgo.lean)).

### 4. Section 5 Jet Covering Margin: $r$ vs. $r - 1$ (`stubbornly.tex`, lines 926 and 930)

- **Source statement**: For $r > 1$, the covering $\mathcal{V}$ consisting of $B(v_0, 2r)$ and $J(v; r - 1, 3r)$ for $v \in S(v_0, (2n - 1)r)$ is stated in property (3) (line 930) to have margin at least $r$, so that its $r$-enlargement has a simplicial-tree nerve.
- **Formalization note**: An $r$-thickening shifts the inner bound $(r - 1)$ below $0$, causing $B(v_0, 2r)$, $J(v_1; r - 1, 3r)$, and $J(v_2; r - 1, 3r)$ to acquire nonempty triple intersections (for $r = 2$, line 935 already uses margin $r - 1 = 1$, enlarging $J(a_i; 1, 4)$ to $J(a_i; 0, 5)$).
- **Counterexample**: `Papers.arxiv_2111_09295.not_isSimplicialForest_thicken_r_jetCover_real` in [JetCoverings.lean](Papers/arxiv_2111_09295/JetCoverings.lean) shows that on $T = \mathbb{R}$ with $v_0 = 0$ and any $r > 1$, $z = 3r - \frac{1}{2}$ lies in the triple intersection of the $r$-thickenings of $B(0, 2r)$, $J(r; r - 1, 3r)$, and $J(3r; r - 1, 3r)$.
- **Formalized statement**: Every $0 \le m \le r - 1$ yields a simplicial-tree $m$-enlargement (`isTreeLikeDecomp_jetCover`, `isTreeLikeDecomp_treeJetCover` in [JetCoverings.lean](Papers/arxiv_2111_09295/JetCoverings.lean), and `hierarchicalTreeDecomp_piTree` in [TreeDecomposition.lean](Papers/arxiv_2111_09295/TreeDecomposition.lean)).

### 5. Section 5 Jet Covering Nerve Edge Radius: $2(n+1)r$ vs. $3r$ (`stubbornly.tex`, line 928)

- **Source statement**: Property (1) (line 928) states that the edges of the nerve of $\mathcal{V}$ are the pairs $(v, v')$ where $v \in S(v_0, (2n - 1)r)$ and $v' \in J(v, 2(n + 1)r)$.
- **Formalization note**: Two jet sets $J(v; r - 1, 3r)$ and $J(v'; r - 1, 3r)$ at levels $n_1 < n_2$ intersect if and only if $n_2 = n_1 + 1$ and $v' \in J(v, 3r)$ (distance $d(v, v') = 2r$). For $n_1 \ge 2$, the ball radius $2(n_1 + 1)r$ exceeds $4r$ and admits $n_2 = n_1 + 2$ ($d(v, v') = 4r$), whose jet annuli are disjoint.
- **Counterexample**: `Papers.arxiv_2111_09295.not_oneSkeleton_nerve_adj_of_step_two` in [JetCoverings.lean](Papers/arxiv_2111_09295/JetCoverings.lean) checks on $T = \mathbb{R}$ with $r = 2$, $n_1 = 2$ ($v = 6$), and $n_2 = 4$ ($v' = 14$) that $14 \in J(6, 12) = J(6, 2(2 + 1)r)$ holds while $(6, 14)$ is not an edge of `(PreAbstractSimplicialComplex.nerve Set.univ (jetCover 0 2)).oneSkeleton`.
- **Formalized statement**: The exact nerve adjacency condition $v' \in J(v, 3r)$ is proved in `jetCover_oneSkeleton_nerve_adj_iff` ([JetCoverings.lean](Papers/arxiv_2111_09295/JetCoverings.lean)).

## Source & Attribution

- **Title**: *Merging discrete Morse vector fields: a case of stubborn geometric parallelization*
- **Author(s)**: Douglas Lenseth, Boris Goldfarb
- **Copyright**: Copyright © 2021 Douglas Lenseth, Boris Goldfarb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09295 (`arXiv:2111.09295v2`); DOI: https://doi.org/10.3390/a14120360; Algorithms 2021, 14, 360
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and algorithms in Sections 1–5 of `arXiv:2111.09295v2` (`stubbornly.tex`) are formalized in full:
  - **CW and cubical discrete Morse foundations**: combinatorial adjacency, stars, $k$-neighborhoods, $k$-borders, intrinsic locality, discrete vector fields, discrete Morse functions, and Forman's acyclicity theorem on Hausdorff regular CW complexes and cubical subcomplexes.
  - **`ProcessLowerStars`**: full priority-queue matching kernel on finite lower stars with lexicographic vertex-value signatures, loop invariants, partition and Morse-realization proofs, and uniform $1$-locality.
  - **General merging and parallelization (Sections 2–3)**: disjoint-union merging, both parallelization formulas (with repaired first formula), intersection corollary, Algorithm 1, antithetic position, 1D naive-merge counterexample, and 2D two-rectangle overlap merge theorem.
  - **Distributed 2D image Algorithm 2 (Section 4)**: grid subdivisions, directional neighborhoods $P[a, b]$, patch/row nerve invariance, memory-constrained pixel partitioning, exactness of Algorithm 2 (with Loop 3 and Loop 4 repairs), and concrete finite-grid counterexamples to the unedited Loop 3 and Loop 4 formulas.
  - **Hierarchical tree-like decompositions (Section 5)**: nerve complexes, simplicial trees and forests, metric-tree and simplicial-tree jet coverings (with repaired margin $r - 1$ and exact nerve edge radius $3r$), and finite tree-product layer hypercubes.
- **Non-theorem prose boundaries**: Section 5 cites Dranishnikov–Kasprowski coarse embeddings of spaces of finite asymptotic dimension into products of trees as motivation before working on subcomplexes of products of trees; Sections 6–7 discuss robotics motion-planning applications, Morse-Smale comparisons, and future 3D/MorseReduce extensions in prose without numbered definitions or theorems. Five statement discrepancies discovered in `arXiv:2111.09295v2` are documented with compiling counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

### Supporting Library Foundation
- `PaperLib.Topology.CWComplex.Neighborhood` — Hausdorff regular CW cell adjacency, subcomplex `MemCell` and pushforward, combinatorial stars, iterated $k$-neighborhoods, $k$-borders, intrinsic locality, discrete vector fields, discrete Morse functions, and Forman acyclicity.

### Paper Modules (`Papers.arxiv_2111_09295`)
- [Papers/arxiv_2111_09295.lean](Papers/arxiv_2111_09295/) — root export module re-exporting all 16 paper modules.
- [CubicalDiscreteMorse.lean](Papers/arxiv_2111_09295/CubicalDiscreteMorse.lean) — cubical codimension-$1$ pairs, discrete vector fields, Forman acyclicity, stars, and $k$-neighborhoods.
- [LowerStarMatching.lean](Papers/arxiv_2111_09295/LowerStarMatching.lean) — `ProcessLowerStars` priority-queue matching kernel, lexicographic vertex-value signatures, invariants, and vertex-star locality.
- [ProcessLowerStars.lean](Papers/arxiv_2111_09295/ProcessLowerStars.lean) — global `processLowerStars`, critical cells, partition theorem, Morse realization, and uniform $1$-locality.
- [ParallelMerging.lean](Papers/arxiv_2111_09295/ParallelMerging.lean) — Section 2 disjoint-union merging, Section 3 parallelization theorems, repaired first formula, Algorithm 1, and antithetic corollary on cubical complexes.
- [CWParallelMerging.lean](Papers/arxiv_2111_09295/CWParallelMerging.lean) — regular CW complex versions of Sections 2–3 parallelization theorems, Algorithm 1, antithetic corollary, and $[0, 1]$ witness.
- [PathComplex1D.lean](Papers/arxiv_2111_09295/PathComplex1D.lean) — 1D integer path cubical complexes, naive-merge counterexample, and raw first-formula counterexample.
- [RectGridDefs.lean](Papers/arxiv_2111_09295/RectGridDefs.lean) — 2D cubulated rectangles and anisotropic directional neighborhoods $P[a, b]$.
- [RectGridMerge.lean](Papers/arxiv_2111_09295/RectGridMerge.lean) — two-rectangle overlap merging without patch enlargement (horizontal and vertical transpose) and 2D digital-image witness.
- [DistributedGrid2D.lean](Papers/arxiv_2111_09295/DistributedGrid2D.lean) — Section 4 planar grid subdivision, memory-constrained pixel partitioning, prefix unions, clearance, and Figure 2 nerve invariance.
- [DistributedGridAlgo.lean](Papers/arxiv_2111_09295/DistributedGridAlgo.lean) — Algorithm 2 preprocessing fields, repaired Loops 1–4, and exactness theorems for discrete vector fields and critical cells.
- [DistributedGridTraceDefs.lean](Papers/arxiv_2111_09295/DistributedGridTraceDefs.lean) — unedited Loop 3/Loop 4 pseudocode definitions, grid incidence/signature lemmas, and Loop 3 witness data.
- [DistributedGridLoop3Witness.lean](Papers/arxiv_2111_09295/DistributedGridLoop3Witness.lean) — finite `Fin 9` cubical-incidence and priority-queue trace engine proving Loop 3 patch-overlap memberships.
- [DistributedGridErrata.lean](Papers/arxiv_2111_09295/DistributedGridErrata.lean) — compiling counterexamples to the unedited Algorithm 2 Loop 3 ($2 \times 2$ grid) and Loop 4 ($1 \times 3$ grid) updates.
- [NerveDecompositions.lean](Papers/arxiv_2111_09295/NerveDecompositions.lean) — cover nerves, nerve graphs/skeletons, simplicial forests and trees, and hierarchical decompositions.
- [JetCoverings.lean](Papers/arxiv_2111_09295/JetCoverings.lean) — metric-tree jet subsets, geodesic lemmas, repaired margin $r - 1$ jet covers, simplicial-tree specializations, and Section 5 counterexamples.
- [TreeDecomposition.lean](Papers/arxiv_2111_09295/TreeDecomposition.lean) — finite $\ell^\infty$ tree products, depth-$D$ hierarchical decompositions, and trailing-empty coordinate layer hypercubes.
