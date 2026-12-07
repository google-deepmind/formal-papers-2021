# A point-plane incidence theorem in matrix rings (`arXiv:2106.03319`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nguyen Van The and Le Anh Vinh, *"A point-plane incidence theorem in matrix rings"* (`arXiv:2106.03319`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `megatheorem`s.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies observed while formalizing Nguyen Van The and Le Anh Vinh, *"A point-plane incidence theorem in matrix rings"* (`arXiv:2106.03319`, `main.tex`). Each item below is accompanied by a compiling counterexample on the intended mathematical carriers under all standing hypotheses of the paper and a amended theorem proved under standard Lean axioms.

### 1. Product upper limit in Theorem 1.2 (``, `main.tex:70–75`)

- **Compiled source statement**: For $d \ge 1, n \ge 2$ and $\mathcal{A}_1, \dots, \mathcal{A}_d, \mathcal{B}_1, \dots, \mathcal{B}_d, \mathcal{E}, \mathcal{F} \subset M_n(\mathbb{F}_q)$, the displayed inequality writes the cardinality product up to $n$:
  $$
  \left| N - \frac{|\mathcal{E}||\mathcal{F}||\mathcal{A}_1||\mathcal{B}_1|\cdots|\mathcal{A}_n||\mathcal{B}_n|}{q^{n^2}} \right| \ll q^{dn^2 - (d-1)n/2 - 1/2}\sqrt{|\mathcal{E}||\mathcal{F}|\prod_{i=1}^n |\mathcal{A}_i||\mathcal{B}_i|}.
  $$
- **Note**: The index upper limit $n$ instead of $d$ is ill-typed when $d < n$ and false when $d > n$. For $d = 4, n = 2$, taking $\mathcal{A}_1 = \mathcal{A}_2 = \mathcal{B}_1 = \mathcal{B}_2 = \{0\}$, $\mathcal{A}_3 = \mathcal{A}_4 = \mathcal{B}_3 = \mathcal{B}_4 = M_2(\mathbb{F}_q)$, $\mathcal{E} = M_2(\mathbb{F}_q)$, and $\mathcal{F} = \{0\}$ gives $N = q^{16}$, whereas the literal $i = 1, \dots, n$ right-hand side is $O(q^{29/2}) = o(q^{16})$.
- **Counterexamples**:
  - `Papers.arxiv_2106_03319.sumProductCount_literal_prod_n_counterexample_zmod3` (`Incidence.lean`): explicit $d = 4, n = 2$ violation over $\mathbb{Z}/3\mathbb{Z}$ for constant $C = 1$.
  - `Papers.arxiv_2106_03319.not_exists_const_sumProductCount_literal_prod_n` (`Incidence.lean`): proves that no universal constant $C > 0$ makes the literal $i = 1, \dots, n$ display hold across all odd prime fields $\mathbb{Z}/p\mathbb{Z}$ for $d = 4, n = 2$.
- **Formalized statement**: Indexing the product over $i \in \mathrm{Fin}\, d$ gives the sharp and paper-exponent bounds `Papers.arxiv_2106_03319.abs_sumProductCount_sub_le_sharp`, `abs_sumProductCount_sub_le`, and `exists_const_abs_sumProductCount_sub_le` (`Incidence.lean`) with explicit constant $C = 1$.

### 2. Unconditioned eigenvalue-based Expander Mixing Lemma (Section 2, ``, `main.tex:80–89`)

- **Compiled source statement**: Section 2 defines $\lambda(G) := \max_{|\lambda_i| \ne d} |\lambda_i|$ for a $d$-regular digraph $G$ and states Lemma `` without requiring $G$ to be normal or accounting for non-trivial eigenvalues of modulus $d$ (such as $\lambda = -d$).
- **Note**:
  1. Without normality (or a singular-value definition of $\lambda(G)$ as the operator norm of $A_G$ on $\mathbf{1}^\perp$), eigenvalues do not control interedge discrepancy: the $4$-vertex binary de Bruijn digraph is strongly connected, $2$-regular, and has simple eigenvalue $2$ with all remaining eigenvalues equal to $0$, yet it is non-normal and fails the $\lambda = 0$ expander mixing inequality.
  2. Even for normal regular digraphs, excluding all eigenvalues with $|\lambda_i| = d$ drops $\lambda = -d$: the directed $2$-cycle is normal and $1$-regular with spectrum $\{1, -1\}$ (so $\{|\lambda_i| : |\lambda_i| \ne 1\} = \emptyset$), yet $B = \{0\}, C = \{1\}$ has $|e(B, C) - \frac{1}{2}|B||C|| = \frac{1}{2} > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2106_03319.deBruijn_literal_expander_mixing_counterexample` and `not_isStarNormal_deBruijnDigraphTwo` (`SpectralDigraph.lean`).
  - `Papers.arxiv_2106_03319.directedCycleTwo_literal_lambda_counterexample` (`SpectralDigraph.lean`).
- **Formalized statement**: `Papers.arxiv_2106_03319.isSpectralExpander_of_isStarNormal_of_eigenvalue_le` and `expander_mixing_of_isStarNormal` (`SpectralDigraph.lean`) prove the eigenvalue-based criterion under `IsStarNormal (D.adjMatrix ℝ)` and `‖lam‖ ≤ μ` on all zero-sum complex eigenvectors `∑ u, z u = 0`. For non-normal digraphs such as `sumProductDigraph`, `Digraph.IsSpectralExpander` (`PaperLib.Combinatorics.Digraph.ExpanderMixing`) supplies the singular-value expander mixing bound directly.

### 3. Strict inequality at $k = 0$ in Lemma 3.2 (``, `main.tex:106–110`)

- **Compiled source statement**: For $n < t$ and $k \le n$, Lemma `` states that the number of rank-$k$ matrices in $M_{n \times t}(\mathbb{F}_q)$ is strictly less than $\binom{t}{k}(q^n - 1)(q^n - q)\cdots(q^n - q^{k-1})q^{(t-k)k}$.
- **Note**: At $k = 0$, the zero matrix is the unique rank-$0$ matrix and the empty product equals $1$, so both sides equal $1$ and strict inequality fails. (The proof in `main.tex:117` also prints $(q^n - q^2)$ in place of $(q^n - q)$.)
- **Counterexamples**:
  - `Papers.arxiv_2106_03319.rank_k_lemma_zero_counterexample` (`MatrixRankBounds.lean`, $n = 1, t = 2, F = \mathbb{Z}/3\mathbb{Z}$).
  - `Papers.arxiv_2106_03319.rank_k_lemma_zero_counterexample_fin_two` (`MatrixRankBounds.lean`, $n = 2, t = 4, F = \mathbb{Z}/3\mathbb{Z}$).
- **Amended theorems**: `Papers.arxiv_2106_03319.card_rankFinset_le_choose_mul` and `card_rankFinset_le_choose_mul_pow` (`MatrixRankBounds.lean`) prove the non-strict upper bound for all $k \le n$; `card_rankFinset_lt_choose_mul_of_pos` and `card_rankFinset_lt_choose_mul_pow_of_pos` prove strict inequality whenever $1 \le k \le n < t$.

### 4. Non-normality of the sum-product digraph in the proof of Proposition 3.1 (Section 3, `main.tex:151–186`)

- **Compiled source claim**: In the proof of Proposition ``, Section 3 claims that the sum-product digraph $G$ is normal (`A_G A_G^t = A_G^t A_G`) by asserting that $|N^+(u, v)| = |N^-(u, v)|$ for all pairs of vertices $u, v$.
- **Note**: Because matrix multiplication in $M_n(\mathbb{F}_q)$ is non-commutative for $n \ge 2$, common out-neighbors solve right-multiplication systems $(A_1 - A_1')B_1 + \dots + (A_d - A_d')B_d = E - E'$ (testing the column space of $E - E'$), whereas common in-neighbors solve left-multiplication systems $B_1(A_1 - A_1') + \dots + B_d(A_d - A_d') = E - E'$ (testing the row space of $E - E'$). For $u = (E_{00}, 0, \dots, 0; E_{01})$ and $v = (0, \dots, 0; 0)$, $E_{00} E_{01} = E_{01}$ gives at least one common out-neighbor, whereas $C E_{00}$ has zero second column for every $C$ and therefore cannot equal $E_{01}$, giving zero common in-neighbors. Thus $G$ is never normal for $d \ge 1, n \ge 2$.
- **Counterexamples**: `Papers.arxiv_2106_03319.exists_commonOutNeighbors_ne_commonInNeighbors_sumProductDigraph` and `sumProductDigraph_not_isStarNormal` (`SpectralDigraph.lean`), valid for every $d \ge 1$, $n \ge 2$, and every nontrivial finite ring $F$ (including every finite field $\mathbb{F}_q$).
- **Amended proof**: Normality is unnecessary for the directed Expander Mixing Lemma, which requires only an operator-norm bound on $A_G^t$ on $\mathbf{1}^\perp$ (equivalently on the quadratic form $g^t (A_G A_G^t) g$). Both `sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose` (`RankSpectralBound.lean`) and `sumProductDigraph_isSpectralExpander_sharp` / `sumProductDigraph_isSpectralExpander` (`SumProductExpander.lean`) establish Proposition `` without normality.

### 5. Full-rank solution count (Case 1) and displayed $A_G A_G^t$ formula in the proof of Proposition 3.1 (Section 3, `main.tex:168, 189, 209`)

- **Compiled source claims**:
  1. In Case 1 (`main.tex:168`), for an $n \times dn$ matrix $M$ of rank $n$, the proof states that $MX = Y$ has a unique solution ($1$ common out-neighbor).
  2. In `main.tex:189` and `` (`main.tex:209`), the decomposition of $A_G A_G^t$ omits the $m = n$ excess over $J$ and writes coefficient $(q^{n(n-m)} - 1)$ on $E_{m,k}$ instead of $(q^{n(dn-m)} - 1)$ (while `main.tex:182, 211` correctly use $q^{n(dn-m)}$).
- **Note**: For $d \ge 2$ and $n \ge 1$, a full-row-rank $n \times dn$ matrix $M$ has right kernel of dimension $dn - n = (d - 1)n > 0$, so $MX = Y$ has $q^{n(dn - n)} = q^{(d-1)n^2} > 1$ matrix solutions, and the displayed $A_G A_G^t$ formula evaluates to $1$ instead of $q^{(d-1)n^2}$ on full-rank vertex pairs.
- **Counterexamples**:
  - `Papers.arxiv_2106_03319.one_lt_commonOutNeighbors_of_rank_eq` and `exists_vertices_rank_eq_commonOutNeighbors_gt_one` (`RankDecomposition.lean`): for all $d \ge 2, n \ge 1$ and every finite field $F$, exhibits distinct vertices $u \ne v$ with $\mathrm{rank}(M) = n$ and $|N^+(u, v)| = q^{(d-1)n^2} > 1$.
  - `Papers.arxiv_2106_03319.adjMatrix_mul_transpose_ne_literal_formula` (`RankDecomposition.lean`): provides a counterexample to the literal displayed $A_G A_G^t$ identity at $d = 2, n = 2, F = \mathbb{Z}/3\mathbb{Z}$ (entry $81 \ne 1$).
- **Amended theorems**: `Papers.arxiv_2106_03319.adjMatrix_mul_transpose_sumProductDigraph` (extending $E_{m,k}$ to $m \le n$ with weight $q^{n(dn - m)} - 1$) and `adjMatrix_mul_transpose_sumProductDigraph_partitioned` (absorbing the $m = n$ stratum into $q^{(d-1)n^2} J$ with weights $q^{n(dn - m)} - q^{(d-1)n^2}$ for $m < n$), from which `sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose` (`RankSpectralBound.lean`) derives the Proposition `` bound directly.

## Source & Attribution

- **Title**: *A point-plane incidence theorem in matrix rings*
- **Author(s)**: Nguyen Van The, Le Anh Vinh
- **Copyright**: Copyright © 2021 Nguyen Van The, Le Anh Vinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03319 (`arXiv:2106.03319v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, lemma, proposition, and theorem in `main.tex` (`arXiv:2106.03319`) is formalized inside `namespace Papers.arxiv_2106_03319` on canonical `Mathlib` matrices (`Matrix (Fin n) (Fin n) F`, `Matrix.rank`, `Matrix.fromCols`, `Matrix.trace`) and `PaperLib` directed-graph, rank-enumeration, and finite-field trace-character APIs (`Digraph`, `Digraph.IsSpectralExpander`, `Matrix.rankFinset`, `FiniteField.traceAddChar`).

All main results are proved unconditionally under standard Lean axioms for every finite field $F$ of order $q$ (without needing $q$ to be odd):

- **Point-line incidence in $M_2(\mathbb{F}_q) \times M_2(\mathbb{F}_q)$ (Theorem 1.1)**: `incidenceCount_fin_two_le` proves $I(\mathcal{P}, \mathcal{L}) \le |\mathcal{P}||\mathcal{L}| / q^4 + \sqrt{2}\, q^{7/2}\sqrt{|\mathcal{P}||\mathcal{L}|}$, together with the sharper two-sided bound `abs_incidenceCount_fin_two_sub_le_pow_three` (error $q^3\sqrt{|\mathcal{P}||\mathcal{L}|}$) and general-$(d, n)$ point-hyperplane incidence bounds (`abs_hyperplaneIncidenceCount_sub_le_sharp`, `abs_hyperplaneIncidenceCount_sub_le`).
- **Matrix sum-product equation bound (Theorem 1.2, ``)**: `abs_sumProductCount_sub_le_sharp` and `abs_sumProductCount_sub_le` establish the solution-count discrepancy bound for $A_1 B_1 + \dots + A_d B_d = E + F$ with explicit constant $C = 1$, indexing the cardinality product over $i \in \mathrm{Fin}\, d$ (see `## Formalization Notes` for the literal $i = 1, \dots, n$ upper limit).
- **Directed spectral graph theory and Expander Mixing Lemma (Section 2, ``)**: `norm_eigenvalue_le_of_isRegularOfDegree` proves the spectral radius bound $|\lambda| \le d$ for $d$-regular digraphs, `isStarNormal_adjMatrix_iff_card_commonOutNeighbors_eq` characterizes normal digraphs via $|N^+(x,y)| = |N^-(x,y)|$, and `isSpectralExpander_of_isStarNormal_of_eigenvalue_le` / `expander_mixing_of_isStarNormal` establish the eigenvalue-based directed expander mixing lemma under normality and zero-sum eigenvector bounds (witnessed on the loopless complete digraph on `Fin 3` in `intended_domain_nonvacuity_normal_expander`; see `## Formalization Notes` for the binary de Bruijn and directed $2$-cycle counterexamples to the unconditioned wording).
- **Rank-counting and solvable matrix-system bounds (Section 3, ``, ``)**: Kronecker–Capelli (`exists_mul_eq_iff_rank_fromCols_eq`), exact solution-space cardinalities `q ^ (r * (t - M.rank))`, non-strict (`k ≤ n`) and strict (`1 ≤ k ≤ n < t`) column-selection bounds on rank-$k$ matrices (`card_rankFinset_le_choose_mul`, `card_rankFinset_lt_choose_mul_of_pos`), and solvable matrix rank-pair bounds (`solvableMatrixRankPairCount_le`).
- **Spectral expansion of the sum-product digraph (Section 3, ``)**: proved by two independent routes — (i) the direct repaired $A_G A_G^t$ rank-stratum decomposition (`adjMatrix_mul_transpose_sumProductDigraph_partitioned` and `sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose`), which avoids the false normality step for $d \ge 1, n \ge 2$, and (ii) finite-field matrix additive-character Plancherel analysis (`sumProductDigraph_isSpectralExpander_sharp` and `sumProductDigraph_isSpectralExpander`), yielding sharp constant $C = 1$ and sharp exponent $dn^2 - dn/2 \le dn^2 - (d-1)n/2 - 1/2$, together with direct eigenvalue bounds for every $\lambda \ne q^{dn^2}$ (`sumProductDigraph_eigenvalue_norm_le_sharp_of_ne_deg`, `sumProductDigraph_eigenvalue_norm_le_of_ne_deg`) and multiplicity-one characterization of the degree eigenvalue (`sumProductDigraph_mulVec_eq_deg_iff_const`).

Several statement and proof discrepancies in the source preprint are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2106_03319.lean` | Public umbrella exporting all seven modules below. |
| `Papers/arxiv_2106_03319/Defs.lean` | Vertex carrier `SumProductVertex`, hyperplanes (`hyperplane`, `IsHyperplane`), matrix lines (`matrixLine`, `IsMatrixLine`), incidence counts, `sumProductCount`, `sumProductDigraph`, `commonOutNeighbors`/`commonInNeighbors`, block matrices `rowBlockMatrix`/`colBlockMatrix`, auxiliary rank graphs `sumProductGraphF`/`H`/`E`, and `solvableMatrixRankPairCount`. |
| `Papers/arxiv_2106_03319/SpectralDigraph.lean` | Spectral radius bound `norm_eigenvalue_le_of_isRegularOfDegree`, common-neighbor normality criterion, repaired normal-digraph eigenvalue Expander Mixing Lemma, `intended_domain_nonvacuity_normal_expander` witness, `deBruijnDigraphTwo` and `directedCycleTwo` counterexamples, regularity of `sumProductDigraph`, and non-normality of `sumProductDigraph` for `1 ≤ d`, `2 ≤ n`. |
| `Papers/arxiv_2106_03319/MatrixRankBounds.lean` | Kronecker–Capelli theorem, exact kernel and affine solution-space cardinalities, column-selection rank-$k$ matrix bounds, $k = 0$ equality counterexamples, and solvable matrix rank-pair bounds. |
| `Papers/arxiv_2106_03319/RankDecomposition.lean` | Common out-neighbor characterization, full-rank solution count witness for $d \ge 2$, repaired $A_G A_G^t$ decompositions, and counterexample to the literal $A_G A_G^t$ formula at $d = 2, n = 2, F = \mathbb{Z}/3\mathbb{Z}$. |
| `Papers/arxiv_2106_03319/RankSpectralBound.lean` | Symmetry, exact regularity, and degree bounds for `sumProductGraphF`, `sumProductGraphH`, and `sumProductGraphE`, plus the direct non-normal $A_G A_G^t$ spectral expansion bound. |
| `Papers/arxiv_2106_03319/SumProductExpander.lean` | Additive trace characters `traceChar`, `matChar`, `vertexChar`, orthogonality, Plancherel identity, sharp $(q^{dn^2}, q^{dn^2 - dn/2})$ spectral expansion, $(q^{dn^2}, q^{dn^2 - (d-1)n/2 - 1/2})$ expansion, non-trivial complex eigenvalue bounds (`lam ≠ q^{dn^2}`), and multiplicity-one characterization of the degree eigenvalue. |
| `Papers/arxiv_2106_03319/Incidence.lean` | Matrix sum-product equation bounds, counterexamples to the literal $i = 1, \dots, n$ product upper limit, general point-hyperplane and point-line incidence bounds, $M_2(\mathbb{F}_q) \times M_2(\mathbb{F}_q)$ point-line bound, and joint non-vacuity witnesses for point-line and point-hyperplane incidences over $\mathbb{Z}/3\mathbb{Z}$. |
