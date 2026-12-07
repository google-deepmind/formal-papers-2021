# Circular Wirelength for Hypercubes (`arXiv:2108.08177v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qinghui Liu and Zhiyi Tang, *A note on circular wirelength for hypercubes* (`arXiv:2108.08177v1`, `cwl-2021.tex`).

## Source & Attribution

- **Title**: *A note on circular wirelength for hypercubes*
- **Author(s)**: Qinghui Liu, Zhiyi Tang
- **Copyright**: Copyright © 2021 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08177 (`arXiv:2108.08177v1`); DOI: https://doi.org/10.1007/s10473-023-0223-3; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in `namespace Papers.arxiv_2108_08177` on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.hypercubeGraph`, `SimpleGraph.cycleGraph`, `Subcube`, `Subcube.hypercubeSlice`, `Real.takagiT`, and `Real.distToInt`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The level-$12$ dyadic grid inequalities (30) and (31) (`cwl-2021.tex:815-822`, verified via Mathematica in the Appendix at `cwl-2021.tex:1292-1311`) are proved formally inside Lean (`Claim15.lean`) by kernel-checked dyadic subdivision certificates (`guuBivar_twelve_ge_max_guuQuadratic` and `guuQuadratic_lt_guuBivar_twelve_170`), and the $n = 6$ sample embedding and type sequences illustrated in Figures 1, 2, and 3 (`cwl-2021.tex:163-175, 1160-1172, 1194-1227, 1278-1285`) are formalized in `Rearrangement.lean` and `MainTheorem.lean`.

Several minor statement discrepancies in `arXiv:2108.08177v1` were identified during formalization, explicitly disproved at their boundary cases under standard Lean axioms, and proved in repaired form together with all downstream theorems; see `## Formalization Notes` below for exact source references and declarations.

## Formalization Notes

1. **Section 1, Theorem 1.1 (`cwl-2021.tex:103-109`, `arXiv:2108.08177v1`) and Section 2.4, Proposition 2.8 (`cwl-2021.tex:538-541`, `arXiv:2108.08177v1`): `n = 1` boundary case of the closed-form formula.**
   - **Statement in source**: Both results state $WL(Q_n, C_{2^n}) = WL(Q_n, C_{2^n}; \xi_n) = 3 \cdot 2^{2n-3} - 2^{n-1}$ for all $n \ge 1$ (where Proposition 2.8 leaves the dimension range implicit from Section 1).
   - **Clarification & repair**: For $n = 1$, $Q_1$ has one edge and $C_2$ has two vertices joined by an edge, so $WL(Q_1, C_2) = WL(Q_1, C_2; \xi_1) = 1$, whereas substituting $n = 1$ into $3 \cdot 2^{2n-3} - 2^{n-1}$ yields $3 \cdot 2^{-1} - 1 = 1/2$ over $\mathbb{R}$ (and $3 \cdot 2^0 - 1 = 2$ under truncated natural-number subtraction), while the proof of Proposition 2.8 uses (15) and (16) involving $n - 2$ and $n - 3$. Optimality of $\xi_n$ holds for all $n \ge 1$, and the closed-form formula holds for all $n \ge 2$:
     - Disproof at $n = 1$ in both $\mathbb{N}$ and $\mathbb{R}$: `Papers.arxiv_2108_08177.not_minWirelength_eq_formula_one` (`MainTheorem.lean`).
     - Exact $n = 1$ values: `Papers.arxiv_2108_08177.wirelength_grayEmbedding_one` (`GrayWirelength.lean`) and `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph_one` (`MainTheorem.lean`).
     - All-$n \ge 1$ Gray-code optimality: `Papers.arxiv_2108_08177.wirelength_ge_wirelength_grayEmbedding_of_pos` and `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph_eq_gray` (`MainTheorem.lean`).
     - Closed-form theorems for $n \ge 2$: `Papers.arxiv_2108_08177.wirelength_grayEmbedding` (`GrayWirelength.lean`) and `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph` (`MainTheorem.lean`).

2. **Section 2.1, Definition of $k$-cubal (`cwl-2021.tex:251`, `arXiv:2108.08177v1`): reversed subcube inclusion order.**
   - **Statement in source**: For strictly increasing subcube dimensions $0 \le c_1 < c_2 < \dots < c_N \le n$, line 251 writes "such that each $c_i$-subcube lies in a neighbor of every $c_j$-subcube for $j < i$".
   - **Clarification & repair**: Since $2^{c_j} < 2^{c_i}$ when $j < i$, a larger $c_i$-subcube cannot lie inside a neighbor of a smaller $c_j$-subcube. As shown by the cross-subcube count $(N - i) 2^{c_i}$ in Lemma 2.1 (`cwl-2021.tex:255`), each smaller $c_i$-subcube lies in a parallel neighbor of every larger $c_j$-subcube for $i < j$:
     - Disproof for $n = 2, k = 3$: `Papers.arxiv_2108_08177.not_exists_cubal_reversed_two_three` (`Isoperimetric.lean`).
     - Repaired definition with $i < j$, $N = 2$ witness, and Lemma 2.1: `Papers.arxiv_2108_08177.IsCubal`, `Papers.arxiv_2108_08177.isCubal_three_two_witness`, and `Papers.arxiv_2108_08177.IsCubal.hypercubeTheta_eq` (`Isoperimetric.lean`).

3. **Section 2.3, Corollary 2.5 (`cwl-2021.tex:391-402`, `arXiv:2108.08177v1`): $n \ge 3$ dimension hypothesis.**
   - **Statement in source**: Under the standing hypothesis $n > 0$ (`cwl-2021.tex:93`), Corollary 2.5 states without restricting $n \ge 3$ that if adjacent derived-network vertices $U, W \in V(D)$ both have type strictly below $2^{n-3}$, then a unique half-plane $H \in \mathscr{H}_n$ simultaneously realizes $\mathrm{Type}(U) = |U \cap H|$ and $\mathrm{Type}(W) = |W \cap H|$.
   - **Clarification & repair**: The final step $|W \cap H| \le |U \cap H| + 1 \le 2^{n-3}$ (`cwl-2021.tex:400`) requires $2^{n-3}$ to be an integer ($n \ge 3$). For $n = 1$ and $n = 2$, $2^{n-3} < 1$, so adjacent sets can both have type $0 < 2^{n-3}$ with disjoint realizing half-planes:
     - Counterexamples at $n = 1, 2$: `Papers.arxiv_2108_08177.not_exists_common_halfPlane_one` and `Papers.arxiv_2108_08177.not_exists_common_halfPlane_two` (`TypeSequence.lean`).
     - Sharp $3 \le n$ repairs: `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj`, `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj_nat`, and `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj_both` (`TypeSequence.lean`).

4. **Section 2.3, Proposition 2.6(2) (`cwl-2021.tex:414`, `arXiv:2108.08177v1`): $n \ge 3$ dimension hypothesis.**
   - **Statement in source**: Under the standing hypothesis $n > 0$, Proposition 2.6(2) states without restricting $n \ge 3$ that the type sequence $(t_1, \dots, t_{2^{n-1}})$ of any partition path has at least two indices with $t_i \ge 2^{n-3}$.
   - **Clarification & repair**: While part (1) holds for all $n \ge 1$ (`Papers.arxiv_2108_08177.isCircularContinuous_typeSeq`), part (2) invokes Corollary 2.5 and requires $n \ge 3$; for $n = 1, 2$, a partition path can have every type equal to $0 < 2^{n-3}$:
     - Counterexamples at $n = 1, 2$: `Papers.arxiv_2108_08177.not_exists_two_typeSeq_ge_one` and `Papers.arxiv_2108_08177.not_exists_two_typeSeq_ge_two` (`TypeSequence.lean`).
     - Sharp $3 \le n$ theorems: `Papers.arxiv_2108_08177.exists_two_typeSeq_ge` and `Papers.arxiv_2108_08177.exists_typeSeq_ge_in_window` (`TypeSequence.lean`).

5. **Section 2.4, Quadrant Intersection Formula (`cwl-2021.tex:493`, `arXiv:2108.08177v1`): half-plane index $H_{n,2,1}$ vs. $H_{n,2,0}$.**
   - **Statement in source**: Line 493 writes $|G_{2^{n-2}+i+1} \cap H_{n,2,1}| = |\{2^n - 2^{n-2} + 1, \dots, 2^n - 2^{n-2} + i\}| = i$ for $0 \le i \le 2^{n-3}$.
   - **Clarification & repair**: By `cwl-2021.tex:478-479`, the arc $\{2^n - 2^{n-2} + 1, \dots, 2^n\}$ lies in $\xi_n(H_{n,2,0})$, not $\xi_n(H_{n,2,1})$. Consequently, for $n \ge 3$ and $1 \le i \le 2^{n-3}$, $|G_{2^{n-2}+i+1} \cap H_{n,2,1}| = 2^{n-1} - i \ne i$, whereas $|G_{2^{n-2}+i+1} \cap H_{n,2,0}| = i$:
     - Disproof of the $H_{n,2,1}$ identity: `Papers.arxiv_2108_08177.not_card_grayPath_inter_hypercubeSlice_one_eq` (`GrayCode.lean`).
     - Repaired $H_{n,2,0}$ identity: `Papers.arxiv_2108_08177.card_grayPath_q3_inter_hypercubeSlice_one_false` (`GrayCode.lean`).

## Module Map

- [`Embeddings.lean`](Papers/arxiv_2108_08177/Embeddings.lean): graph embeddings via shortest paths (`GraphEmbedding`), symmetric construction from bijections (`GraphEmbedding.ofEquiv`), identity self-embedding (`GraphEmbedding.id`), path-edge-set and path-subgraph injectivity (`edgePathEdgeSet_injective`, `edgePathSubgraph_injective`), `edgeCongestion`, `wirelength`, and `minWirelength` (Section 1).
- [`Isoperimetric.lean`](Papers/arxiv_2108_08177/Isoperimetric.lean): edge-boundary function `hypercubeTheta`, minimum boundary `minHypercubeTheta`, $k$-cubals `IsCubal` (with `isParallelNeighbor_iff_subset_neighbor`, `isCubal_three_two_witness`, and index-order counterexample `not_exists_cubal_reversed_two_three`) and Lemma 2.1, recurrences (7) and (8), prefix-sum identity Lemma 2.2, coordinate-slice preimages, half-planes `halfPlanes`, Guu's `hypercubeType`, `minHypercubeThetaOfType`, (10), (11), (33), (34), Lemma 4.8, and Lemma 4.9.
- [`Takagi.lean`](Papers/arxiv_2108_08177/Takagi.lean): Takagi increments `takagiDelta`, Takagi series `takagiSum` (bridged to `Real.takagiT 1`) and Lemma 3.1, partial sums `takagiPartial`, Guu's quadratic `guuQuadratic` and Lemma 4.3, dyadic sequences `guuY` and `guuP` (Lemma 4.4, Corollary 4.5, Lemma 4.6), and bivariate family `guuBivar` ((27), (29)).
- [`CircularCut.lean`](Papers/arxiv_2108_08177/CircularCut.lean): circular arcs `circularArc`, antipodal two-edge cuts `circularCutEdges`, and the congestion-sum wirelength identity (1) (Section 1).
- [`PartitionPath.lean`](Papers/arxiv_2108_08177/PartitionPath.lean): derived network `derivedNetwork`, symmetric-difference metric `derivedDist`, partition paths `IsPartitionPath`, 1-to-1 bijection `partitionPathEquiv` with difference-set formulas `partitionPathToEquiv_sdiff`, and (9) (Section 2.2).
- [`Rearrangement.lean`](Papers/arxiv_2108_08177/Rearrangement.lean): circular continuity `IsCircularContinuous`, discrete intermediate-value lemmas, `grayTypeModel`, antipodal rearrangement `exists_perm_isCircularContinuous_antipodal`, V-rearrangement inequality `sum_circularContinuous_ge_grayTypeModel`, and joint-hypothesis non-vacuity witnesses `grayTypeModel_satisfies_circularContinuous_hyps` and `nonvacuity_circularContinuous_two` (Section 4).
- [`BaseDim5.lean`](Papers/arxiv_2108_08177/BaseDim5.lean): combinatorial proofs of Table 1 ($n = 5$) and $n = 3, 4$ big-type edge-boundary bounds (Section 4).
- [`Claim15.lean`](Papers/arxiv_2108_08177/Claim15.lean): McFunction bridge `mcFunction`, quarter-cube bound Lemma 4.1, prefix-sum inequality Theorem 4.2, dyadic verification at level `12` ((30), (31), Appendix), and middle-type quadratic bound Theorem 1.2.
- [`Theorem16.lean`](Papers/arxiv_2108_08177/Theorem16.lean): inductive proof of Theorem 1.3 ($n \ge 5$) and unified half-cube lower bound `minHypercubeThetaOfType_half_ge_three_mul_two_pow` (Section 1 and Section 4).
- [`TypeSequence.lean`](Papers/arxiv_2108_08177/TypeSequence.lean): half-plane uniqueness Lemma 2.3, Corollary 2.4, sharp `3 ≤ n` repair and $n = 1, 2$ counterexamples for Corollary 2.5, and Proposition 2.6 (with $n = 1, 2$ counterexamples `not_exists_two_typeSeq_ge_one` and `not_exists_two_typeSeq_ge_two`) (Section 2.3).
- [`GrayCode.lean`](Papers/arxiv_2108_08177/GrayCode.lean): reflected Gray code `grayEquiv` and `grayEmbedding`, half-plane images, quadrant intersection counts (with `cwl-2021.tex:493` disproof and repair), and Gray-code type sequence (13) (Section 2.4).
- [`GrayWirelength.lean`](Papers/arxiv_2108_08177/GrayWirelength.lean): (15), (16), (14), Proposition 2.8 (`wirelength_grayEmbedding` for `2 ≤ n`), and `wirelength_grayEmbedding_one` (`= 1` at `n = 1`) (Section 2.4).
- [`MainTheorem.lean`](Papers/arxiv_2108_08177/MainTheorem.lean): (3), `wirelength_ge_wirelength_grayEmbedding_of_pos`, Theorem 1.1 (`minWirelength_hypercubeGraph_cycleGraph_eq_gray` for `1 ≤ n`, `minWirelength_hypercubeGraph_cycleGraph` for `2 ≤ n`, and `minWirelength_hypercubeGraph_cycleGraph_one` for `n = 1`), the `n = 1` formula disproof `not_minWirelength_eq_formula_one`, non-vacuity witnesses, and the explicit $Q_6 \to C_{64}$ sample embedding `sampleEmbeddingSix` from Section 4.
