# Formalization of `arXiv:2112.10708` — *Measuring Segregation via Analysis on Graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and omitted hypotheses noted while formalizing
Moon Duchin, James M. Murphy, and Thomas Weighill, *Measuring Segregation via Analysis on Graphs*
(`arXiv:2112.10708`, `arXiv.tex`). For each item we record the
compiled source location in `arXiv:2112.10708`, a brief mathematical explanation, a compiling
Lean 4 counterexample in `namespace Papers.arxiv_2112_10708` satisfying the standing assumptions,
and the corresponding amended theorem(s).

---

### 1. Left Scalar Rescaling of the Weight Matrix in Remark 2.2 (Section 2.1, line 169)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`), Remark 2.2, line 169.
2. **Mathematical explanation**:
   Line 169 writes $\mathcal{I}(\mathsf{v}; \alpha W) = \mathcal{I}(\mathsf{v}; W)$ for all
   scalars $\alpha \neq 0$. Because the total weight $w = \sum_{i,j} |W_{ij}|$ in Definition 2.1
   scales by $|\alpha|$ whereas the quadratic form $\mathsf{x}^\top W \mathsf{x}$ scales by
   $\alpha$, multiplying $W$ by $\alpha < 0$ negates $\mathcal{I}$ whenever
   $\mathcal{I}(\mathsf{v}; W) \neq 0$. On $K_2$ with $\mathsf{v} = (-1, 1)^\top$ and
   $\alpha = -1$, $\mathcal{I}(\mathsf{v}; A) = -1$ whereas $\mathcal{I}(\mathsf{v}; -A) = +1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2112_10708/MoranI.lean`):
   - `Papers.arxiv_2112_10708.moranI_smul_left_neg_counterexample`
4. **Amended theorems** (`Papers/arxiv_2112_10708/MoranI.lean`):
   - `Papers.arxiv_2112_10708.moranI_smul_left`
     ($\mathcal{I}(\mathsf{v}; \alpha W) = \mathrm{sgn}(\alpha)\,\mathcal{I}(\mathsf{v}; W)$ for
     all $\alpha \in \mathbb{R}$)
   - `Papers.arxiv_2112_10708.moranI_smul_left_of_pos` (invariance for $\alpha > 0$)
   - `Papers.arxiv_2112_10708.moranI_neg_left`
     ($\mathcal{I}(\mathsf{v}; -W) = -\mathcal{I}(\mathsf{v}; W)$)

---

### 2. Factor of $1/2$ in Pairs-vs-Singletons Prose for $W = A$ (Section 2.1, line 183)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`), Remark 2.3, line 183.
2. **Mathematical explanation**:
   Line 183 remarks that when $W = A$, Moran's $\mathcal{I}$ is "one-half the ratio of the average
   product across an edge to the average squared value at a vertex." In an undirected simple graph
   $G$, each undirected edge $\{i, j\} \in E(G)$ contributes two directed pairs $(i, j)$ and
   $(j, i)$, so $w = \sum_{i,j} A_{ij} = 2|E(G)|$ and $\sum_{i,j} A_{ij} x_i x_j = 2 \sum_{\{i,j\}
   \in E(G)} x_i x_j$. The two factors of $2$ cancel: on $K_2$ with $\mathsf{x} = (-1, 1)^\top$,
   the single edge product is $-1$ and the vertex sample variance is $1$, giving the exact ratio
   $-1 = \mathcal{I}(\mathsf{x}; A)$ rather than $-1/2$.
3. **Compiling Lean witness** (`Papers/arxiv_2112_10708/MoranI.lean`):
   - `Papers.arxiv_2112_10708.moranI_top_fin_two` ($\mathcal{I}((-1, 1); A(K_2)) = -1$)
4. **Amended theorem** (`Papers/arxiv_2112_10708/MoranI.lean`):
   - `Papers.arxiv_2112_10708.moranI_adjMatrix_eq_edge_avg_div_sampleVariance`

---

### 3. Connectedness Hypotheses in Adjacency Spectral Summary Bullets (Section 3.1, lines 310–313)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`), Section 3.1
   bulleted list, lines 310, 311, and 313.
2. **Mathematical explanation**:
   Lines 310–313 state for an undirected simple graph $\mathcal{G}$ without an explicit
   connectedness assumption that: (i) $\lambda_1 = d_{\max}$ iff $\mathcal{G}$ is regular;
   (ii) $\mathcal{G}$ is connected iff $\lambda_2 < \lambda_1$; and (iii) if $\mathcal{G}$ is not
   bipartite, then $|\lambda_n| < \lambda_1$. Disconnected graphs with positive vertex degrees
   provide standard Perron–Frobenius boundary cases:
   - On $K_3 \sqcup K_2$ (`Fin 3 ⊕ Fin 2`), vertex degrees are $(2, 2, 2, 1, 1)$ with adjacency
     spectrum $(2, 1, -1, -1, -1)$, so $\lambda_1 = 2 = d_{\max}$ and $\lambda_2 = 1 < 2 =
     \lambda_1$ even though $\mathcal{G}$ is irregular and disconnected.
   - On $C_4 \sqcup K_3$ (`Fin 4 ⊕ Fin 3`), $\mathcal{G}$ is $2$-regular and non-bipartite
     (containing $K_3$), while $\lambda_7 = -2$ satisfies $|\lambda_7| = 2 = \lambda_1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.adjEigenvalues_zero_eq_maxDegree_sum_top_fin_three_two`
   - `Papers.arxiv_2112_10708.adjEigenvalues_one_lt_zero_sum_top_fin_three_two`
   - `Papers.arxiv_2112_10708.abs_adjEigenvalues_last_eq_zero_cycle_four_sum_top_three`
4. **Amended theorems** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.adjSpectralRadius_eq_maxDegree_iff_isRegularOfDegree_of_connected`
     and
     `Papers.arxiv_2112_10708.adjSpectralRadius_eq_maxDegree_iff_exists_isRegularOfDegree_of_connected`
   - `Papers.arxiv_2112_10708.adjEigenvalues_one_lt_zero_of_connected` and
     `Papers.arxiv_2112_10708.connected_iff_adjEigenvalues_one_lt_zero_of_isRegularOfDegree`
   - `Papers.arxiv_2112_10708.abs_adjEigenvalues_last_lt_zero_of_connected`

---

### 4. Walk-Matrix Lower Spectral Bound $\lambda_n / d_{\min}$ and Non-Symmetry of $D^{-1/2} A D^{1/2}$ in Theorem 3.2(a) (Section 3.1, lines 326–327, 341–345)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`),
   Theorem 3.2(a), lines 326–327, and proof lines 341–345.
2. **Mathematical explanation**:
   Theorem 3.2(a) states $\mathcal{I}(X; P) \subseteq [\lambda_n / d_{\min}, \lambda_1 / d_{\min}]
   \subseteq [-d_{\max} / d_{\min}, d_{\max} / d_{\min}]$, noting on line 344 that
   $D^{-1/2} A D^{1/2}$ is symmetric and similar to $A$. First, $(D^{-1/2} A D^{1/2})^\top =
   D^{1/2} A D^{-1/2} \neq D^{-1/2} A D^{1/2}$ whenever adjacent vertices have distinct degrees
   (e.g. on $P_3$). Second, the lower spectral bound $\lambda_n / d_{\min} \le \mathcal{I}(v; P)$
   need not hold on connected, irregular, non-bipartite simple graphs with positive degrees: let
   $G$ (`walkBoundGadget`) be the line graph of the rooted tree with one root-leaf edge $e_0$,
   $d_0 = 25$ internal child edges $e_1(i)$, and $M = 500$ leaf edges $e_2(i, j)$ at each child
   ($12{,}526$ vertices). Because $G$ is a line graph, $2 x^\top x + x^\top A x \ge 0$ for all $x$,
   so $\lambda_n(A) \ge -2$, while $d_{\min} = 25$ ($\deg(e_0) = 25$, $\deg(e_1(i)) = 525$,
   $\deg(e_2(i, j)) = 500$), giving $\lambda_n / d_{\min} \ge -2/25 = -0.08$. Evaluating on the
   mean-zero vector $v$ taking $12{,}500$ on $e_0$, $-2{,}500$ on each $e_1(i)$, and $4$ on each
   $e_2(i, j)$ gives $\mathcal{I}(v; P) \approx -0.082775 < -2/25 \le \lambda_n / d_{\min}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.not_isSymm_invSqrtDeg_mul_adj_mul_sqrtDeg_pathGraph_three`
   - `Papers.arxiv_2112_10708.moranI_walkMatrix_walkBoundGadgetVec_lt`
   - `Papers.arxiv_2112_10708.not_moranRange_walkMatrix_walkBoundGadget_subset_Icc`
4. **Amended theorems** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero`
     ($\mathcal{I}(X; P) \subseteq [-\lambda_1 / d_{\min}, \lambda_1 / d_{\min}]$ for all graphs
     with positive vertex degrees)
   - `Papers.arxiv_2112_10708.moranRange_walkMatrix_subset_Icc_adjEigenvalues_of_isBipartite`
     ($[\lambda_n / d_{\min}, \lambda_1 / d_{\min}]$ when $G$ is bipartite)
   - `Papers.arxiv_2112_10708.moranRange_walkMatrix_subset_Icc_maxDegree` (the degree enclosure
     $\mathcal{I}(X; P) \subseteq [-d_{\max} / d_{\min}, d_{\max} / d_{\min}]$ holds for all
     graphs with positive vertex degrees)

---

### 5. Connectedness Hypothesis in Theorem 3.2(b) (Section 3.1, lines 329–330, 347)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`),
   Theorem 3.2(b), lines 329–330 and 347.
2. **Mathematical explanation**:
   Theorem 3.2(b) states that if $\mathcal{G}$ is irregular and not bipartite, then
   $\mathcal{I}(X; A) \subsetneq (-d_{\max} / d_{\mathrm{avg}}, d_{\max} / d_{\mathrm{avg}})$. On
   the disconnected positive-degree graph $G = K_3 \sqcup (K_3 \sqcup K_2)$ (`Fin 3 ⊕ (Fin 3 ⊕
   Fin 2)`), $G$ is irregular ($\deg \in \{1, 2\}$) and not bipartite, yet the mean-zero vector
   $+1$ on the first $K_3$, $-1$ on the second $K_3$, and $0$ on $K_2$ satisfies
   $A x = 2 x = d_{\max} x$, attaining the upper endpoint $d_{\max} / d_{\mathrm{avg}} \in
   \mathcal{I}(X; A)$. When $G$ is connected and irregular, $\lambda_1 < d_{\max}$ implies
   $|\lambda_i| \le \lambda_1 < d_{\max}$ for all $i$, so strict inclusion holds even without
   non-bipartiteness.
3. **Compiling Lean counterexample** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.maxDegree_div_moranAvgDegree_mem_moranRange_disconnected`
4. **Amended theorems** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.moranRange_adjMatrix_ssubset_Ioo_maxDegree_of_connected`
   - `Papers.arxiv_2112_10708.moranRange_adjMatrix_ssubset_Ioo_of_connected_not_isBipartite`

---

### 6. Disconnected Regular Bipartiteness in Theorem 3.3(c) (Section 3.1, lines 411, 423)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`),
   Theorem 3.3(c), line 411 and proof line 423.
2. **Mathematical explanation**:
   Theorem 3.3 allows disconnected $d$-regular graphs (Part (b) characterizes
   $\mathcal{I}(\Phi_2; A) = 1 \iff \mathcal{G}$ is disconnected), and Part (c) states
   $\mathcal{I}(\Phi_n; A) = -1$ iff $\mathcal{G}$ is bipartite. On $G = C_4 \sqcup K_3$
   (`Fin 4 ⊕ Fin 3`), $G$ is $2$-regular and non-bipartite (containing $K_3$), while the
   alternating vector supported on $C_4$ gives $\lambda_7 = -2$ and $\mathcal{I}(\Phi_7; A) = -1$.
   On a general $d$-regular graph ($d > 0$), $\lambda_n / d = -1$ holds iff at least one connected
   component of $\mathcal{G}$ is bipartite, which reduces to $\mathcal{G}$ being bipartite when
   $\mathcal{G}$ is connected.
3. **Compiling Lean counterexample** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.neg_one_mem_moranRange_cycle_four_sum_top_three`
4. **Amended theorems** (`Papers/arxiv_2112_10708/AdjacencyBounds.lean`):
   - `Papers.arxiv_2112_10708.adjEigenvalues_last_div_eq_neg_one_iff_of_isRegularOfDegree` and
     `Papers.arxiv_2112_10708.moranI_walkMatrix_last_eq_neg_one_iff_of_isRegularOfDegree`
     (componentwise characterization for $d$-regular graphs with $d > 0$)
   - `Papers.arxiv_2112_10708.adjEigenvalues_last_div_eq_neg_one_iff_isBipartite_of_isRegularOfDegree`,
     `Papers.arxiv_2112_10708.moranI_adjMatrix_last_eq_neg_one_iff_isBipartite_of_isRegularOfDegree`,
     and
     `Papers.arxiv_2112_10708.moranI_walkMatrix_last_eq_neg_one_iff_isBipartite_of_isRegularOfDegree`
     (equivalence under `G.Connected`)

---

### 7. Normalization Factor $n / w$, Non-Constancy Domain, Off-$X$ Generalized Eigenvectors, and Antipodal Top Level Set (Sections 3.2 & 4, lines 433–554)

1. **Source locations**: `arXiv.tex` (`arXiv:2112.10708`):
   - Section 3.2, line 433, Theorem 3.4 (lines 442, 447), and Corollary 3.6
     (lines 487, 490–492).
   - Section 4.1 (line 554).
2. **Mathematical explanation**:
   - **Normalization factor $n / w$ (lines 433, 447, 487)**: Line 433 writes
     $\mathcal{I}(\mathsf{v}; W) = (\mathsf{v}^\top \Pi W \Pi \mathsf{v}) / (\mathsf{v}^\top \Pi
     \mathsf{v})$, omitting the factor $n / w = d_{\mathrm{avg}}^{-1}$ from Definition 2.1 when
     $w \neq n$ (on $K_3$ with $\mathsf{v} = (1, -1, 0)^\top$, $\mathcal{I}(\mathsf{v}; A) = -1/2$
     whereas the unnormalized centered Rayleigh quotient is $-1$).
   - **Non-constant domain in Theorem 3.4 (line 442)**: Theorem 3.4 quantifies over all non-zero
     $\mathsf{v} \in \mathbb{R}^n$ (writing $\mathsf{v} = \sum_{i=1}^{n-1} \alpha_i \Pi \Phi_i +
     \bar{v}\mathbf{1}$), whereas $\mathsf{v} = \mathbf{1} \neq 0$ lies in $\ker(\Pi)$ and has
     $\sum_{i=1}^{n-1} \alpha_i^2 = 0$; the modal quotient requires $\Pi\mathsf{v} \neq 0$.
   - **Off-$X$ generalized eigenvectors under constant rowsum (lines 490–492)**: Because
     $\ker(\Pi) = \mathbb{R}\mathbf{1}$, adding $c\mathbf{1}$ to a mean-zero eigenvector $\Phi$ of
     $W$ ($W \Phi = \lambda \Phi$, $\lambda \neq k$) preserves $(\Pi W \Pi)(\Phi + c\mathbf{1}) =
     \lambda \Pi(\Phi + c\mathbf{1})$ while altering $W(\Phi + c\mathbf{1})$ off $X$ (e.g.
     $\Phi = (2, 0, 1)^\top$ on $K_3$).
   - **Antipodal sign pair in $X^+(\lambda_1)$ (line 554)**: Setting $\beta_i = \alpha_i^2$
     identifies opposite signs of $\alpha_i$; on the unit sphere in $X$, a simple top eigenvalue
     yields the antipodal pair $\{\Pi \Phi_1, -\Pi \Phi_1\}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10708/GeneralizedSpectrum.lean`):
   - `Papers.arxiv_2112_10708.moranI_ne_centeredRayleigh_counterexample`
   - `Papers.arxiv_2112_10708.exists_ne_zero_sum_sq_piModalCoeff_eq_zero`
   - `Papers.arxiv_2112_10708.exists_isCenteredGenEigenpair_const_rowsum_not_eigenvector`
   - `Papers.arxiv_2112_10708.neg_mem_moranSuperlevel_iff`
4. **Amended theorems** (`Papers/arxiv_2112_10708/GeneralizedSpectrum.lean`):
   - `Papers.arxiv_2112_10708.IsPiOrthonormalGenBasis.moranI_eq_card_div_moranTotalWeight_mul_sum`,
     `Papers.arxiv_2112_10708.IsPiOrthonormalGenBasis.moranI_eq_sum_div_of_moranTotalWeight_eq_card`,
     and `Papers.arxiv_2112_10708.IsPiOrthonormalGenBasis.moranRange_eq_Icc`
   - `Papers.arxiv_2112_10708.IsPiOrthonormalGenBasis.sum_sq_piModalCoeff_ne_zero_iff`
   - `Papers.arxiv_2112_10708.mulVec_eq_smul_iff_isCenteredGenEigenpair`
   - `Papers.arxiv_2112_10708.IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair`

---

### 8. Double-Star Hub Limit, Even-Cycle Caption, and Torus Parseval Moduli (Sections 5 & 6, lines 722, 879, 916)

1. **Source locations**: `arXiv.tex` (`arXiv:2112.10708`):
   - Section 5.1 prose (line 722) vs. Figure 7 table (line 751)
   - Figure 9 caption (line 879)
   - Section 6.2 Parseval display (line 916)
2. **Mathematical explanation**:
   - **Double-star hub limit $-1/4$ vs. $-1/2$ (line 722 vs. line 751)**: Line 722 writes
     $\mathcal{I}(\mathsf{v}_\infty; A) \to -1/4$ as $n \to \infty$, whereas on the double-star
     graph with $n$ leaves per hub the exact value is $-(n + 1) / (2n + 1) \to -1/2$ (matching the
     table in Figure 7, line 751).
   - **Even-cycle high-frequency caption (line 879)**: Figure 9 displays Laplacian eigenvectors on
     an even cycle $C_{2k}$ and writes that $\Psi_n$ gives $\mathcal{I} = -1$; for the alternating
     vector $\Psi_n$, $\mathcal{I}(\Psi_n; A) = -1$ whereas $\mathcal{I}(\Psi_n; L) = +1$.
   - **Complex Fourier squares in Parseval (line 916)**: For $f(x) = \sum_{k \in \mathbb{Z}} c_k
     e^{-ikx}$ (even when $f$ is real-valued, such as $f(x) = \sin x$ with $c_{\pm 1} = \pm i / 2$),
     the algebraic square sum is $\sum_{k \in \mathbb{Z}} c_k^2 = -1/2 < 0$, whereas Parseval's
     identity holds with Hermitian squared moduli $|c_k|^2$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10708/LaplacianDirichlet.lean`):
   - `Papers.arxiv_2112_10708.not_tendsto_moranI_adjMatrix_doubleStarHubVec_neg_quarter`
   - `Papers.arxiv_2112_10708.moranI_lapMatrix_cycleGraph_even_alternating`
   - `Papers.arxiv_2112_10708.exists_real_periodic_tsum_fourierCoeffOn_sq_neg`
4. **Amended theorems** (`Papers/arxiv_2112_10708/LaplacianDirichlet.lean`):
   - `Papers.arxiv_2112_10708.moranI_adjMatrix_doubleStarHubVec` and
     `Papers.arxiv_2112_10708.tendsto_moranI_adjMatrix_doubleStarHubVec`
   - `Papers.arxiv_2112_10708.moranI_adjMatrix_cycleGraph_even_alternating`
   - `Papers.arxiv_2112_10708.integral_norm_sq_eq_tsum_fourierCoeffOn` and
     `Papers.arxiv_2112_10708.integral_norm_deriv_sq_eq_tsum_fourierCoeffOn`

---

### 9. Converse of the Bistochastic Gram Decomposition Remark (Section 7, line 967)

1. **Source location**: `arXiv.tex` (`arXiv:2112.10708`), Section 7, line 967.
2. **Mathematical explanation**:
   Line 967 remarks that $W = Q Q^\top$ for a bistochastic matrix $Q$ if and only if $W$ is
   bistochastic, positive semidefinite, and symmetric. While the forward implication holds, the
   converse fails already at $n = 3$ for
   $$M = \begin{pmatrix} 3/4 & 0 & 1/4 \\ 0 & 3/4 & 1/4 \\ 1/4 & 1/4 & 1/2 \end{pmatrix},$$
   which is doubly stochastic, symmetric, and strictly positive definite, yet admits no
   factorization $Q Q^\top$ with $Q$ doubly stochastic: $M_{01} = 0$ forces rows $0$ and $1$ of a
   nonnegative $Q$ to have disjoint supports on $\{0, 1, 2\}$, forcing one row to concentrate mass
   $1$ in a single column $k$, which by unit column sum forces $Q_{2k} = 0$ and hence $M_{02} = 0$
   or $M_{12} = 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10708/RandomWalks.lean`):
   - `Papers.arxiv_2112_10708.bistochasticPsdCounterexample`
   - `Papers.arxiv_2112_10708.not_exists_mem_doublyStochastic_mul_transpose_eq_counterexample`
   - `Papers.arxiv_2112_10708.not_iff_doublyStochastic_posSemidef_isSymm_fin_three`
4. **Amended theorem** (`Papers/arxiv_2112_10708/RandomWalks.lean`):
   - `Papers.arxiv_2112_10708.exists_mem_doublyStochastic_mul_transpose_imp`

## Source & Attribution

- **Title**: *Measuring Segregation via Analysis on Graphs*
- **Author(s)**: Moon Duchin, James M. Murphy, Thomas Weighill
- **Year**: 2021 (`arXiv:2112.10708v2`, submitted 2021-12-20, updated 2022-05-18; journal version 2023)
- **Copyright**: Copyright © 2021–2023 Moon Duchin, James M. Murphy, Thomas Weighill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10708 (`arXiv:2112.10708`); DOI: https://doi.org/10.1137/21m1466773; *SIAM Journal on Matrix Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source file**: `arXiv.tex` (`arXiv:2112.10708`)
- **Umbrella module**: `Papers/arxiv_2112_10708.lean` (`namespace Papers.arxiv_2112_10708`)
- **Shared library leaf added**: `PaperLib.Combinatorics.SpectralGraph.MetropolisWalk` (`PaperLib/Combinatorics/SpectralGraph/MetropolisWalk.lean`)
- **Axioms & scope**: Every mathematical definition, construction, lemma, proposition, theorem, corollary, and analytical example in Sections 2–7 of `arXiv:2112.10708` is formalized without `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms or open-conjecture hypotheses. Empirical census/geographic case studies and numerical plots (in Sections 1, 2.2, 3.1, 4, 5.1–5.2, 6.1, and 7, together with the Supplementary Material figures) contain no mathematical theorems and lie outside the formalization scope.

## Mathematical Overview

1. **Metropolis–Hastings Chains, Bistochastic Quadratic Forms & Graph Walks (`PaperLib.Combinatorics.SpectralGraph.MetropolisWalk`)**:
   - General finite-state Metropolis–Hastings transition matrices `Matrix.metropolisHastings`, detailed balance, stationarity, and the Billera–Diaconis `π`-weighted off-diagonal `ℓ¹` optimality theorem (`Matrix.sum_offDiag_abs_metropolisHastings_le`).
   - Doubly stochastic Gram closure, `ℓ²` contraction (`Matrix.vecMul_dotProduct_self_le_of_mem_doublyStochastic`), and symmetric bistochastic quadratic and spectral bounds in `[-1, 1]`.
   - Simple random walk `SimpleGraph.walkMatrix` ($P = D^{-1} A$), $D^{1/2}$ similarity to $I - \mathcal{L}_{\mathrm{norm}}$, the componentwise bipartite characterization of eigenvalue $-1$ (`SimpleGraph.exists_walkMatrix_mulVec_eq_neg_smul_iff`), and the uniformizing graph Metropolis matrix `SimpleGraph.metropolisMatrix`.
2. **Moran's $\mathcal{I}$, Anselin's OLS Scatter Plot, Permutation Null & Local LISA (`MoranI.lean`)**:
   - `moranDegree`, `moranTotalWeight`, `moranAvgDegree`, `meanZeroSubspace`, `moranI`, and `moranRange` stated on `Matrix V V ℝ`, `SimpleGraph V`, and `ProbabilityTheory.centerVec` / `sampleMean` / `sampleVariance` / `olsSlope` (`PaperLib.Statistics.LinearModel.SimpleOLS`).
   - Anselin's ordinary least squares slope identity (`moranI_eq_olsSlope_mulVec`), Moran's exact $-1 / (|V| - 1)$ permutation null expectation (`mean_perm_moranI_eq_neg_inv_card_sub_one`), and Anselin's local Moran's $\mathcal{I}_i$ and discrepancy $D_i$ (`localMoranI`, `sum_localMoranI_eq_moranI`, `localMoranDiscrepancy`).
3. **Adjacency Spectral Bounds, Regular Graphs & Line-Graph Counterexample (`AdjacencyBounds.lean`)**:
   - Spectral and degree enclosures for $A$ and $P$ (Theorem 3.2), paired with an explicit 12,526-vertex connected, irregular, non-bipartite tree line-graph gadget (`walkBoundGadget`, analyzed symbolically via a four-squares line-graph identity) separating the lower bound $\lambda_n / d_{\min} \le \mathcal{I}(v; P)$ while establishing the sharp $-\lambda_1 / d_{\min}$ and $-d_{\max} / d_{\min}$ enclosures.
   - Sharp achievable intervals and connectivity / component-bipartiteness characterizations for $d$-regular graphs under both $A$ and $P$ (Theorem 3.3).
4. **Centered Generalized Eigenvalues & Spectral Concentration (`GeneralizedSpectrum.lean`)**:
   - $\Pi$-orthonormal generalized eigenbases `IsPiOrthonormalGenBasis` for $(\Pi W \Pi, \Pi)$, modal expansions (Theorem 3.4), closed achievable intervals (Corollary 3.6), Lagrange symmetrization for $P$ (Remark 3.7), quantitative spectral-gap energy localization on `moranSuperlevel` / `moranSublevel` (Section 4.1), and near-zero orthogonal non-uniqueness (Section 4.2).
5. **Double-Star Unboundedness, Laplacian Dirichlet Energy & Random Walks (`LaplacianDirichlet.lean`, `RandomWalks.lean`)**:
   - Double-star graph family `doubleStarGraph` with all eight closed-form formulas, asymptotic limits, unboundedness across $\mathbb{R}$ (for $A, P$) and $[0, \infty)$ (for $L$), and concrete $11/10$ and $-13/10$ witnesses for row-standardized $P$.
   - Laplacian Moran's $\mathcal{I}$ (`moranRange_lapMatrix_eq_Icc`), Fiedler connectivity (`sInf_moranRange_lapMatrix_pos_iff_connected`), graph Dirichlet energy `graphDirichletEnergy`, and 1D continuum torus Fourier–Parseval identities on `AddCircle (2 * Real.pi)`.
   - Theorem 7.1 two-step variance reduction $\mathcal{I}(v; Q Q^\top) = (\sigma_1 / \sigma_0)^2$ and one-step autocorrelation decomposition $\mathcal{I}(v; Q) = \rho(v, v^\top Q) \cdot (\sigma_1 / \sigma_0)$, top stationary eigenvalue $\lambda_1(M) = 1$ (`eigenvalues₀_metropolisMatrix_zero`), ordinary-eigenvalue achievable interval $\mathcal{I}(X; M) = [\lambda_{|V|}(M), \lambda_2(M)]$ (`moranRange_metropolisMatrix_eq_Icc`), Corollary 7.2 ($\mathcal{I}(v; M) \in [-1, 1]$), and the $3 \times 3$ positive-definite doubly stochastic matrix `bistochasticPsdCounterexample` separating the converse of the $W = Q Q^\top$ remark.

## Source-to-Lean Correspondence

All declarations in `Papers/arxiv_2112_10708/*.lean` live in `namespace Papers.arxiv_2112_10708`:

| Paper Item (`arXiv:2112.10708`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (Def. 2.1, Rem. 2.2, Rem. 2.3) | `MoranI.lean`, `MetropolisWalk.lean` | `moranI`, `moranRange`, `moranI_smul_left`, `moranI_adjMatrix_eq_edge_avg_div_sampleVariance`, `SimpleGraph.walkMatrix` |
| Sec. 2.2 (Moran Scatter Plots) | `MoranI.lean` | `moranI_rowStochastic_eq_sum_sub_mean_lag`, `moranI_eq_olsSlope_mulVec` |
| Sec. 2.3 (lines 275, 283) | `MoranI.lean`, `AdjacencyBounds.lean` | `mean_perm_moranI_eq_neg_inv_card_sub_one`, `exists_mem_Ioo_sampleMean_eq_and_moranI_eq` |
| Sec. 3 intro & 3.1 (Thm. 3.2, Thm. 3.3) | `AdjacencyBounds.lean` | `isLeast_image_rayleighQuotient_of_isSymm`, `moranRange_adjMatrix_subset_Icc_adjEigenvalues`, `moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero`, `walkBoundGadget`, `moranRange_adjMatrix_ssubset_Ioo_maxDegree_of_connected`, `moranRange_adjMatrix_eq_Icc_moranI_of_isRegularOfDegree` |
| Sec. 3.2 (Thm. 3.4, Cor. 3.6, Rem. 3.7) | `GeneralizedSpectrum.lean` | `IsCenteredGenEigenpair`, `IsPiOrthonormalGenBasis`, `exists_isPiOrthonormalGenBasis_of_isSymm`, `IsPiOrthonormalGenBasis.moranI_eq_card_div_moranTotalWeight_mul_sum`, `IsPiOrthonormalGenBasis.moranRange_eq_Icc`, `moranRange_walkMatrix_eq_Icc` |
| Sec. 4 (Sec. 4.1, Sec. 4.2) | `GeneralizedSpectrum.lean` | `moranSuperlevel`, `moranSublevel`, `IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_top_le`, `IsPiOrthonormalGenBasis.exists_orthogonal_unit_moranI_eq_zero` |
| Sec. 5 & 5.1 (Rem. 5.2, Fig. 7) | `LaplacianDirichlet.lean`, `RandomWalks.lean` | `moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree`, `doubleStarGraph`, `forall_real_exists_doubleStarGraph_mem_moranRange_adjMatrix`, `forall_real_exists_doubleStarGraph_mem_moranRange_walkMatrix`, `forall_nonneg_exists_graph_mem_moranRange_lapMatrix`, `moranRange_metropolisMatrix_eq_Icc` |
| Sec. 5.2 (Local Moran's $\mathcal{I}_i$, $D_i$) | `MoranI.lean` | `localMoranI`, `sum_localMoranI_eq_moranI`, `localMoranDiscrepancy` |
| Sec. 6 (Def. 6.1) | `LaplacianDirichlet.lean` | `moranRange_lapMatrix_eq_Icc`, `sInf_moranRange_lapMatrix_pos_iff_connected`, `graphDirichletEnergy`, `integral_norm_sq_eq_tsum_fourierCoeffOn`, `integral_norm_deriv_sq_eq_tsum_fourierCoeffOn` |
| Sec. 7 (Thm. 7.1, Cor. 7.2) | `RandomWalks.lean`, `MetropolisWalk.lean` | `moranI_mul_transpose_eq_sq_sampleStdDev_div`, `moranI_eq_empiricalCorrelation_mul_sampleStdDev_div`, `bistochasticPsdCounterexample`, `isLeast_offDiag_l1_metropolisMatrix`, `eigenvalues₀_metropolisMatrix_zero`, `moranRange_metropolisMatrix_eq_Icc`, `moranI_metropolisMatrix_mem_Icc` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/SpectralGraph/MetropolisWalk.lean` | 946 |
| `Papers/arxiv_2112_10708.lean` | 132 |
| `Papers/arxiv_2112_10708/MoranI.lean` | 860 |
| `Papers/arxiv_2112_10708/AdjacencyBounds.lean` | 1,095 |
| `Papers/arxiv_2112_10708/GeneralizedSpectrum.lean` | 997 |
| `Papers/arxiv_2112_10708/LaplacianDirichlet.lean` | 1,226 |
| `Papers/arxiv_2112_10708/RandomWalks.lean` | 997 |
| **Total** | **6,253** |

## Source Formalization Notes

See `## Formalization Notes` for statement discrepancies noted during formalization, together with compiling Lean counterexamples and amended theorems.
