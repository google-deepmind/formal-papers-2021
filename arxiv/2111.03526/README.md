# Normal Limiting Distributions for Systems of Linear Equations in Random Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Juanjo Rué and Maximilian Wötzel, *Normal limiting distributions
for systems of linear equations in random sets*, *Linear Algebra and its Applications* (2022),
DOI `10.1016/j.laa.2022.05.003` (`arXiv:2111.03526v2`).

## Source & Attribution

- **Title**: *Normal limiting distributions for systems of linear equations in random sets*
- **Author(s)**: Juanjo Rué, Maximilian Wötzel
- **Copyright**: Copyright © 2022 Juanjo Rué, Maximilian Wötzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03526 (`arXiv:2111.03526v2`); DOI: https://doi.org/10.1016/j.laa.2022.05.003; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `solutions-systems-draft_06.tex`
(`arXiv:2111.03526v2`) is formalized in `Papers/arxiv_2111_03526/` strictly inside
`namespace Papers.arxiv_2111_03526` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Joint non-vacuity witnesses on `threeAPMatrix = !![1, -2, 1]` (including a 3-periodic sequence
visiting all three probability regimes $a \in \{0, 1/2, 1\}$ simultaneously) and on a $3$-vertex
graph with an isolated vertex verify joint satisfiability of the main theorem hypotheses.

## Formalization Notes

1. **Lemma 13 (`solutions-systems-draft_06.tex`, lines 399–401) — raw column-index slicing:**
   For a compounded matrix $A \times_M B$ and subset $Q$ of its columns, defining
   $Q_1 = Q \cap [m_A]$ and $Q_2 = Q \setminus Q_1$ via raw column indices gives
   $\mathrm{rk}((A \times_M B)^{\bar Q}) = 0 < 1 = \mathrm{rk}(A^{[2] \setminus Q_1}) + \mathrm{rk}(B^{\overline{\mathrm{im}(M)} \setminus Q_2})$
   when $A = B = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $P = \{0\}$, $M : 0 \mapsto 0$, and $Q = \{1\}$
   (`Papers.arxiv_2111_03526.erratum_compMatRankLB_raw_index_counterexample` in `CompoundedMatrix.lean`).
   Pulling $Q$ back along the canonical column embeddings `compLeftEmb P M` and `compRightEmb P M`
   (which account for the permutation $\rho_A$ placing $[m_A] \setminus P$ before $P$ and the $|P|$-column
   offset on $B$) yields the sharp inequality
   (`Papers.arxiv_2111_03526.compMatRankLB` and `Papers.arxiv_2111_03526.compMatRankLB_swap`).

2. **Theorem 7 (`solutions-systems-draft_06.tex`, line 502) — positivity of partitions with contracted proper solutions:**
   In the proof of Theorem 7, line 502 asserts that for a positive, abundant,
   strictly balanced homogeneous system $A\bm{x} = \bm{0}$, any partition $\mathfrak{p}$ for which
   $A_{\mathfrak{p}} \bm{y} = \bm{0}$ has a proper solution must satisfy $\mathfrak{p} \in \mathrm{posPartSet}(A)$.
   For $A = \begin{pmatrix} 1 & -3 & -3 & -3 \\ 0 & -3 & 1 & 2 \end{pmatrix}$ and
   $\mathfrak{p} = \{\{0, 1\}, \{2\}, \{3\}\}$ (`solFinpartition ![-3, -3, 13, -11]`), $A$ is positive,
   abundant, and strictly balanced with $m_1(A) = 2$ and $\mathrm{posPartSet}(A) = \{\bot\}$,
   $\mathfrak{p} \in \mathrm{validPartSet}(A)$, and $\bm{y} = (-3, 13, -11)$ is a proper solution of
   $A_{\mathfrak{p}} \bm{y} = \bm{0}$, yet $\mathfrak{p} \notin \mathrm{posPartSet}(A)$
   (`Papers.arxiv_2111_03526.erratum_distHomStrictBal_line502_witness` in `Distribution.lean`).
   Theorem 7 itself holds as stated by restricting the partition family
   directly to `posPartSet A`, since every non-trivial solution in $\mathbb{Z}_{>0}$ induces a
   positive partition (`Papers.arxiv_2111_03526.tendstoInDistribution_stdRV_nonTrivial_strictlyBalanced`
   and `Papers.arxiv_2111_03526.tendstoInDistribution_stdRV_ncard_nonTrivialSolSet`).

3. **Theorem 18 proof, Case 2 item (c) (Section 3.1.2, `solutions-systems-draft_06.tex`, lines 675 & 686) — four-edge path in $S_0' \setminus \mathfrak{M}_s$:**
   For $s = 2$ and a $4$-tuple $\chi \in S_0' \setminus \mathfrak{M}_2$ avoiding $S''$ and $S'''$,
   lines 675 and 686 assert that deleting some solution $x_i$ (or a degree-$1$ endpoint) leaves a
   $3$-tuple of cover number $\tau = 1$. For `threeAPMatrix = [[1, -2, 1]]`, $\mathfrak{P} = \{\bot\}$,
   $\bm{b} = 0$, and $n = 18181$, the $4$-edge $3$-AP path
   $\chi = ((1, 10, 19), (19, 100, 181), (181, 1000, 1819), (1819, 10000, 18181))$ lies in
   `coverTupleFinset ... 4 2 \ milkyWayFinset ... 4 2`, avoids both $S''$ and $S'''$, and has
   `tupleCoverNum = 2` on both $3$-edge subpaths obtained by deleting an endpoint $i \in \{0, 3\}$
   (`Papers.arxiv_2111_03526.erratum_case2_four_path_counterexample` in `CaseDenseP.lean`).
   Bounding `coverTupleFinset ... \ milkyWayFinset ...` directly via component trees
   (`Papers.arxiv_2111_03526.exists_card_coverTupleFinset_sdiff_milkyWayFinset_le` in `MilkyWayCount.lean`)
   establishes the required $o(q^t \sigma^{2t})$ error bound in `CaseDenseP.lean`.

4. **Claim (unnumbered) (Theorem 18 proof, Section 3.1.3, `solutions-systems-draft_06.tex`, lines 846–847) — punctured-rank gain:**
   Line 846 claims unconditionally that
   $\mathrm{rk}(A_{\mathfrak{p}_t}^{\bar Q_1}) \ge \mathrm{rk}(A_{\mathfrak{p}_t}) - |Q_1| + 1$ and
   $\mathrm{rk}(A_{\mathfrak{q}_t}^{\overline{\mathrm{im}(M_t)} \setminus Q_2}) \ge \mathrm{rk}(A_{\mathfrak{q}_t}^{\overline{\mathrm{im}(M_t)}}) - |Q_2| + 1$,
   producing $+ 2$ on line 847. For `threeAPMatrix` with $\mathfrak{p} = \mathfrak{q} = \bot$,
   $R_0 = \{0\}$, $M_0 : 0 \mapsto 0$ ($C = B \times_{M_0} B$, $\ell = 5$), and overlapping column
   $Q_{\mathrm{ovl}} = \{3\}$ in the second factor, we have $Q_1 = \emptyset$ and $Q_2 = \{1\}$, giving
   $\mathrm{rk}(B^{Q_1^c}) = 1 < 2 = \mathrm{rk}(B) - |Q_1| + 1$ and $\mathrm{rk}(C \times_M C) = 4 < 5$
   (`Papers.arxiv_2111_03526.erratum_almostAllDisjoint_line846_counterexample` in `AlmostAllDisjoint.lean`).
   Because $|Q| \ge 1$, at least one of $Q_1$ or $Q_2 \cap \overline{\mathrm{im}(M_t)}$ is nonempty, yielding
   $+ 1$ (`Papers.arxiv_2111_03526.intRank_colSubmatrix_compl_compounded_ge`), which suffices for the
   $O(n^{-1}) = o(1)$ relative error in `almost_all_disjoint_blockDiagonal'` and
   `almost_all_disjoint_emptyGluing`.

5. **Section 4 (`solutions-systems-draft_06.tex`, line 914) — behavior when $n(1 - p_n) \not\to \infty$:**
   Line 914 states that whenever $n(1 - p_n)$ does not diverge to $\infty$, the standardized solution
   count converges in distribution to a Dirac mass at $0$. For `threeAPMatrix`, $\mathfrak{P} = \{\bot\}$,
   $\bm{b} = 0$, and $p_n = 1 - 1 / (n + 2)$, we have $n(1 - p_n) \to 1$, yet $[n] \subseteq [n]_p$
   occurs with probability $p_n^n \ge e^{-2}$ and prevents convergence to `Measure.dirac 0`
   (`Papers.arxiv_2111_03526.erratum_conclusion_not_tendsto_dirac_zero` in `Distribution.lean`).
   Under the sharpened hypothesis $n(1 - p_n) \to 0$, standardized counts converge in distribution to
   `Measure.dirac 0` (`Papers.arxiv_2111_03526.tendstoInDistribution_dirac_zero_of_tendsto_mul_one_sub_zero`).

6. **Theorem 8 (`solutions-systems-draft_06.tex`, lines 271–275) — non-edgeless guard $e(G) \ge 1$:**
   As required by the positive-variance normalization convention on line 206,
   `Papers.arxiv_2111_03526.rucinski_necessity`, `Papers.arxiv_2111_03526.rucinski_sufficiency`,
   `Papers.arxiv_2111_03526.rucinski_iff`, and `Papers.arxiv_2111_03526.rucinski_binomialRandom_iff`
   take the standing non-degeneracy hypothesis `G.edgeSet.Nonempty` (i.e., $e(G) \ge 1$), since
   edgeless graphs have deterministic copy count $\binom{n}{2}$ and zero variance
   (`Papers.arxiv_2111_03526.erratum_rucinski_edgeless_counterexample` in `RucinskiGraph.lean`).

## Module Map

| Module | Contents | Paper Location |
|---|---|---|
| `Papers/arxiv_2111_03526.lean` | Root module importing all 21 submodules | — |
| `LinearAlgebra.lean` | `IsPositive`, `IsAbundant`, `properSolSet`, `colDropRank`, `systemDensity`, threshold divergence | Sec. 1 (Definitions 1, 2, 3) |
| `Contraction.lean` | Partition contraction `contractedMatrix`, `validPartSet`, `posPartSet`, `IsStrictlyBalanced`, non-trivial decomposition | Sec. 1–2 (Definitions 5, 6, 11; Lemma 9) |
| `ProperCounting.lean` | Proper & fixed-coordinate solution counting bounds in `[n]` (`proper_sols_count`, `sols_with_fixed_elts_{one,two}`) | Sec. 2 (Lemmas 10, 12) |
| `CompoundedMatrix.lean` | Compounded matrices `compounded`, rank bounds, positivity, raw-index witness | Sec. 2.1 (Lemmas 13, 14, 15) |
| `IteratedCompounded.lean` | Iterated self-compounded matrices, `milkyWayCompMat`, lower bounds | Sec. 2.1 (Lemmas 16, 17) |
| `BlockDiag.lean` | Block-diagonal rank and proper-solution product bijections | Sec. 2.1 (Lemma 16), Sec. 3.1.3 |
| `Moments.lean` | `randIntSet`, `solSetInd`, `solSetCentered`, hypergraph hitting-set expansion & `O(q^\tau)` bounds | Sec. 3.1 (Equations (4), (6)) |
| `PairDecomposition.lean` | Central-moment expansion, paired tuples, `stdRV`, method-of-moments Gaussian criterion & `[0, 1]` reduction | Sec. 3.1 (Equations (3)–(4)) |
| `CaseConstantP.lean` | Case 1 Gaussian limit along subsequences $p_{\psi(k)} \to a \in (0, 1)$ | Sec. 3.1.1 (Case 1) |
| `MilkyWay.lean` | `s`-milky ways, tuple cover numbers, unique minimum hitting sets | Sec. 3.1.2 (Case 2) |
| `MilkyWayCount.lean` | Cardinality asymptotics & non-milky-way deletion bounds | Sec. 3.1.2 (Case 2) |
| `CaseDenseP.lean` | Case 2 Gaussian limit ($p_{\psi(k)} \to 1$, $n(1 - p_n) \to \infty$) & 4-path counterexample | Sec. 3.1.2 (Case 2) |
| `AlmostAllDisjoint.lean` | Almost-all-disjoint iterated empty-gluing & `blockDiagonal'` products, plus line-846 counterexample | Sec. 3.1.3 (Claim (unnumbered)) |
| `CaseSparseP.lean` | Case 3 Gaussian limit ($p_{\psi(k)} \to 0$) via leading triples | Sec. 3.1.3 (Case 3) |
| `Distribution.lean` | Meta theorem (Theorem 18), proper (Theorem 4), strictly balanced homogeneous (Theorem 7 + line-502 witness), necessity, `Dirac 0` limit + line-914 witness, oscillating witness | Sec. 1, 3, 4 |
| `RucinskiGraph.lean` | `subgraphDensity`, `nonIsoGraph` factorization, Portmanteau necessity, edgeless boundary witness | Sec. 1 (Theorem 8) |
| `RucinskiCounting.lean` | Copy subgraph finsets, uniform upper bounds, and gluing lower bounds | Sec. 1 (Theorem 8) |
| `RucinskiMoments.lean` | Edge encoding to `randIntSet`, moment expansions, paired tuples, `[0, 1]` reduction | Sec. 1 (Theorem 8) |
| `RucinskiDenseP.lean` | Ruciński Cases 1 ($0 < a < 1$) and 2 ($a = 1$, $n^2(1 - p_n) \to \infty$) | Sec. 1 (Theorem 8) |
| `RucinskiSparseP.lean` | Ruciński Case 3 ($a = 0$, $n p_n^{d(G)} \to \infty$) via pulled-back subgraphs | Sec. 1 (Theorem 8) |
| `Rucinski.lean` | `stdRV_const_mul`, `rucinski_sufficiency`, `rucinski_iff`, `rucinski_binomialRandom_iff`, isolated-vertex witnesses | Sec. 1 (Theorem 8) |
