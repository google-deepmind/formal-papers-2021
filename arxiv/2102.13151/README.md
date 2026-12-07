# Clustering for Epidemics on Networks: A Geometric Approach (`arXiv:2102.13151v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Clustering for epidemics on networks: a geometric approach*
- **Author(s)**: Bastian Prasse, Karel Devriendt, Piet Van Mieghem
- **Copyright**: Copyright © 2021 Bastian Prasse, Karel Devriendt, Piet Van Mieghem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13151 (`arXiv:2102.13151v1`); DOI: https://doi.org/10.1063/5.0048779; Chaos: An Interdisciplinary Journal of Nonlinear Science, 31(6), p. 063115 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and analytical examples in Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric approach"* (`arXiv:2102.13151v1`), built on `Mathlib`, `TauCeti`, and `PaperLib` canonical Euclidean, matrix, equitable-partition, spectral, Perron–Frobenius, and ODE primitives.

- **Empirical / numerical section**: The synthetic SBM plots and real-world network Bethe-clustering benchmarks in Section 4 and Section 4.1 (`main.tex:658-777`, Figures 5–7) are numerical experiments outside formal theorem scope, though the exact mathematical error functional (`prevalenceDeviation`, $\epsilon_{\mathrm{avg}}$) and underlying comparison/equitable-bound theorems (`equitable_partition_nimfa_bounds`, `avg_nimfa_eq_cellAvgVec_of_blockConstant`) are formalized.
- **Formalization notes**: Statement discrepancies and unstated hypotheses identified during formalization of `arXiv:2102.13151v1` are documented with verified Lean counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Module Map

Root entry point: [`Papers/arxiv_2102_13151.lean`](Papers/arxiv_2102_13151/) (imports and documents all 12 submodules inside `namespace Papers.arxiv_2102_13151`).

| Module | Sections / Results Covered | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2102_13151/Defs.lean) | Section 1 (NIMFA ODE, matrix form, homogeneous NIMFA, $R_0$), Section 2 (`NodePartition`), & Section 3 (regular matrices) | `allOnesVec`, `diagVecMul`, `curingMatrix`, `IsRegularMatrix`, `nimfaField`, `homogeneousNimfaField`, `nimfaBasicReproductionNumber`, `IsNimfaSolutionOn`, `IsNimfaSolution`, `eq_of_isNimfaSolution_Ioo`, `mem_Icc_of_isNimfaSolution_Ioo`, `exists_nimfa_trajectory_Icc`, `exists_nimfa_trajectory_Ici`, `NodePartition` |
| [`PodInvariance.lean`](Papers/arxiv_2102_13151/PodInvariance.lean) | Section 1 (POD reduction, Problem 1, affine control, Example 1) & Section 3 (Assumptions 1–4) | `podSubspace`, `podCoeff`, `podRecon`, `hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn`, `IsNimfaInvariantSubspace`, `mem_Ici_of_isNimfaInvariantSubspace`, `affineControlledNimfaField`, `mem_podSubspace_of_affineControlledNimfa`, `mem_podSubspace_of_affineControlledNimfa_Ici`, `pathGraph3Adj`, `pathGraph3Modes`, `pathGraph3_trajectory_reduction`, `pathGraph3Modes_one_erratum_counterexample`, `NimfaAssumption1`–`NimfaAssumption4` |
| [`PartitionDefs.lean`](Papers/arxiv_2102_13151/PartitionDefs.lean) | Section 2 (reduced vectors/curing rates, quotient matrices, equitability, lifting, agitation modes) | `reducedVec`, `reducedCuringRates`, `reducedCuringMatrix`, `NodePartition.quotientMatrix`, `NodePartition.IsEquitable`, `NodePartition.IsCellConstantVec`, `NodePartition.liftVec`, `NodePartition.agitationMode`, `NodePartition.partitionSubspace` |
| [`EquitablePartition.lean`](Papers/arxiv_2102_13151/EquitablePartition.lean) | Section 2 (Theorem 1, Corollary 1, Example 2) | `NodePartition.nimfaField_liftVec`, `NodePartition.isNimfaInvariantSubspace_partitionSubspace`, `NodePartition.equitable_nimfa_reduction`, `NodePartition.equitable_nimfa_reduction_Ici`, `example2Partition`, `example2Matrix`, `example2Matrix_quotientMatrix_erratum_counterexample` |
| [`SpectralInvariance.lean`](Papers/arxiv_2102_13151/SpectralInvariance.lean) | Section 3 & Appendices A–B (Lemma 1, $\mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$, Lemma 2, Example 3) | `inner_diagVecMul_toEuclideanLin_eq_zero`, `toEuclideanLin_mem_of_isNimfaInvariantSubspace`, `orderedEigenvalues`, `exists_eigenbasis_perm_of_isNimfaInvariantSubspace`, `invariantZeroSubspace`, `invariantNonzeroSubspace`, `modeSubspaceMatrix`, `exists_matrix_decomposition_of_isNimfaInvariantSubspace`, `example3Matrix`, `example3Matrix_quotientMatrix_erratum_counterexample` |
| [`ClusteringLemmas.lean`](Papers/arxiv_2102_13151/ClusteringLemmas.lean) | Section 3 & Appendix C (Lemmas 3–5, Example 5) | `HasNoOppositeNonzeroEigenvalues`, `diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace`, `lemma3_oppositeEigenvalues_counterexample`, `orthogonal_tail_eq_sum_head_of_linearIndependent`, `appendixCExample5Modes`, `appendixCExample5_orthogonal_coords`, `invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem`, `invariantNonzeroVanishingNodes_eq_empty` |
| [`ExactClustering.lean`](Papers/arxiv_2102_13151/ExactClustering.lean) | Section 3 (Theorem 2, Example 4) | `diagVecMul_closed_of_eq_partitionSubspace`, `exists_equitable_partition_of_diagVecMul_closed`, `exists_equitable_partition_iff_diagVecMul_closed`, `exists_equitable_partition_of_invariantZeroSubspace_bot`, `exists_equitable_partition_and_zero_eigenvectors`, `theorem2_oppositeEigenvalues_counterexample`, `theorem2_nonzeroKer_counterexample`, `example4GeneralMatrix`, `example4Matrix`, `isNimfaInvariantSubspace_example4_general`, `isNimfaInvariantSubspace_example4Matrix`, `example4_nonvacuity_witness` |
| [`ApproximateClustering.lean`](Papers/arxiv_2102_13151/ApproximateClustering.lean) | Section 4 & Appendices G–H (Theorem 5, Lemma 8, Theorem 6, cell-average system $\bar{v}(t)$) | `nimfa_monotone_comparison_Ioo`, `nimfa_monotone_comparison_Ici`, `NodePartition.minDegreeMatrix`, `NodePartition.maxDegreeMatrix`, `NodePartition.exists_equitable_lower_matrix`, `NodePartition.exists_equitable_upper_matrix`, `equitable_partition_nimfa_bounds`, `exists_equitable_partition_nimfa_bounds`, `equitable_partition_nimfa_bounds_eq_of_isEquitable`, `NodePartition.avgDegreeMatrix`, `NodePartition.prevalenceDeviation`, `avg_nimfa_eq_cellAvgVec_of_blockConstant` |
| [`DynamicsDecomposition.lean`](Papers/arxiv_2102_13151/DynamicsDecomposition.lean) | Section 3.1 & Appendix E (Lemmas 6–7, Theorem 3, kernel invariance, $v_\infty \in \mathcal{V}_\pi$, steady-state affine LTI invariance) | `NodePartition.IsBlockConstantMatrix`, `NodePartition.nimfaField_mem_partitionSubspace_of_mem`, `NodePartition.curing_add_diagVecMul_mem_orthogonal`, `decompose_nimfa_dynamics`, `orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`, `theorem3_singular_quotient_counterexample`, `ker_eq_zero_of_ker_zero_init`, `endemicEquilibrium_mem_partitionSubspace_of_isEquitable`, `tendsto_ker_zero_of_isEquitable`, `steadyState_affine_lti_invariance`, `steadyState_affine_lti_curve_isNimfaSolution` |
| [`EndemicEquilibrium.lean`](Papers/arxiv_2102_13151/EndemicEquilibrium.lean) | Section 1 (Perron–Frobenius threshold & Lajmanovich–Yorke bifurcation around $R_0 = 1$) | `isIrreducible_inv_curingMatrix_mul`, `exists_right_perron_eigenvector_nimfa`, `nimfa_trajectory_pos_of_ne_zero`, `nimfa_eq_zero_and_tendsto_zero_of_R0_le_one`, `existsUnique_endemicEquilibrium_and_tendsto_of_R0_gt_one`, `endemicEquilibrium`, `endemicEquilibrium_of_isRegularMatrix` |
| [`OneDimInvariant.lean`](Papers/arxiv_2102_13151/OneDimInvariant.lean) | Section 3 & Appendix D (Corollary 2: $1$-dimensional invariant subspaces, $v_{\mathrm{apx}} = c(t) v_\infty$, and Assumption 2 / Corollary 2 notes) | `corollary2_iff_invariant_one_dim`, `corollary2_v_apx_exact_iff`, `corollary2_erratum_counterexamples`, `assumption2_not_implied_by_R0_gt_one` |
| [`CompleteGraphSolution.lean`](Papers/arxiv_2102_13151/CompleteGraphSolution.lean) | Section 3.1 & Appendix F (Theorem 4 closed-form solution on the complete graph) | `completeGraphMatrix`, `completeKerProj`, `completeEndemicVec`, `completeC1`, `completeC2`, `completeGlobalAvg`, `completeGlobalC2`, `completeGlobalSol`, `complete_graph_solution_global`, `complete_graph_global_eq_tanh_on_valid_domain`, `complete_graph_solution_tanh`, `theorem4_domain_errata_counterexamples` |

## Formalization Notes

This section records mathematical claims, formulas, and proof steps in Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric approach"* (`arXiv:2102.13151v1`, `main.tex`) that require qualification or repair under the paper's standing assumptions, together with the verified Lean counterexamples and repaired formulations in `Papers.arxiv_2102_13151`.

---

### 1. Example 1 (`main.tex:154`): Factor-$2$ Coefficient Slip in Reduced POD ODE

- **Compiled statement**: For the homogeneous $3$-node path graph ($A_{12} = A_{21} = A_{23} = A_{32} = 1$, remaining entries $0$) and orthonormal agitation modes $y_1 = \frac{1}{\sqrt{2}}(1, 0, 1)^T$, $y_2 = (0, 1, 0)^T$, the second reduced POD equation is displayed as:
  $$\frac{d c_2(t)}{dt} = -\delta c_2(t) + 2\sqrt{2}\beta(1 - c_2(t))c_1(t).$$
- **Counterexample**: Substituting $v = c_1 y_1 + c_2 y_2 = (c_1/\sqrt{2}, c_2, c_1/\sqrt{2})^T$ into $f_{\mathrm{NIMFA}, 2}(v) = -\delta v_2 + \beta(1 - v_2)(v_1 + v_3)$ yields
  $$y_2^T f(c_1 y_1 + c_2 y_2) = -\delta c_2 + \beta(1 - c_2)\left(\frac{c_1}{\sqrt{2}} + \frac{c_1}{\sqrt{2}}\right) = -\delta c_2 + \sqrt{2}\beta(1 - c_2)c_1,$$
  so the factor $2\sqrt{2}$ is twice the true coefficient $\sqrt{2}$. Evaluating at $\delta = \beta = 1$, $c_1 = 1/\sqrt{2}$, $c_2 = 0$ gives $v = (1/2, 0, 1/2)^T \in [0, 1]^3$ where the true derivative is $1$ rather than $2$.
- **Lean witness & repair**: [`inner_pathGraph3Modes_one_homogeneousNimfaField`](Papers/arxiv_2102_13151/PodInvariance.lean), [`pathGraph3Modes_one_erratum_counterexample`](Papers/arxiv_2102_13151/PodInvariance.lean).

---

### 2. Example 2 (`main.tex:247-251`): Omitted Cell-Size Multipliers in Quotient Matrix $B^\pi$

- **Compiled statement**: For the symmetric $6 \times 6$ weighted matrix (Eq. (30), `main.tex:234-243`) and equitable partition $\pi = \{\{1, 2, 3\}, \{4, 5\}, \{6\}\}$, the $3 \times 3$ quotient matrix $B^\pi$ (Eq. (24), $(B^\pi)_{pl} = \sum_{k \in \mathcal{N}_l} \beta_{ik}$) is displayed as the symmetric matrix
  $$\begin{pmatrix} d_{11} & d_{12} & d_{13} \\ d_{12} & d_{22} & 0 \\ d_{13} & 0 & 0 \end{pmatrix}.$$
- **Counterexample**: Summing row $4$ over $\mathcal{N}_1 = \{1, 2, 3\}$ gives $(B^\pi)_{21} = 0 + \frac{1}{2} d_{12} + d_{12} = \frac{3}{2} d_{12}$, and summing row $6$ over $\mathcal{N}_1$ gives $(B^\pi)_{31} = d_{13} + d_{13} + d_{13} = 3 d_{13}$. For $d_{11} = d_{12} = d_{13} = d_{22} = 1$, $\delta \equiv 1$, and cell-constant $v = (1/2, 1/2, 1/2, 0, 0, 0)^T \in [0, 1]^6$, both $B^\pi$ and the reduced NIMFA vector field differ at the third cell coordinate.
- **Lean witness & repair**: [`quotientMatrix_example2Matrix`](Papers/arxiv_2102_13151/EquitablePartition.lean), [`example2Matrix_quotientMatrix_erratum_counterexample`](Papers/arxiv_2102_13151/EquitablePartition.lean).

---

### 3. Example 3, Eq. (52) (`main.tex:383-386`): Omitted Factor $|\mathcal{N}_1| = 2$ in Quotient Matrix $B^\pi$

- **Compiled statement**: For the $3 \times 3$ matrix `example3Matrix` (Eq. (52), `main.tex:375-379`) and equitable partition $\pi = \{\{1, 2\}, \{3\}\}$, the quotient matrix is displayed as
  $$B^\pi = \begin{pmatrix} d_{11} & d_{12} \\ d_{12} & d_{22} \end{pmatrix}.$$
- **Counterexample**: Since $\mathcal{N}_1 = \{1, 2\}$, summing over column cell $\mathcal{N}_1$ multiplies the first column by $|\mathcal{N}_1| = 2$:
  $$B^\pi = \begin{pmatrix} 2 d_{11} & d_{12} \\ 2 d_{12} & d_{22} \end{pmatrix}.$$
  Taking $d_{11} = d_{12} = d_{22} = 1 > 0$ and $\xi = 0$ produces a symmetric irreducible positive matrix where $B^\pi = \begin{pmatrix} 2 & 1 \\ 2 & 1 \end{pmatrix} \ne \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$.
- **Lean witness & repair**: [`quotientMatrix_example3Matrix`](Papers/arxiv_2102_13151/SpectralInvariance.lean), [`example3Matrix_quotientMatrix_erratum_counterexample`](Papers/arxiv_2102_13151/SpectralInvariance.lean).

---

### 4. Lemma 3 (`main.tex:1237-1280`) & Theorem 2 (`main.tex:418-427`): Asymmetric Matrix Step, Opposite Eigenvalues, and Nonzero Kernel $\mathcal{V}_0$

- **Compiled statement & proof gap**:
  1. In the proof of Lemma 3 (`main.tex:1271-1280`), the paper deduces from $z^T \Lambda_1 E_{\mathcal{V}}^T \mathrm{diag}(w) E_{\mathcal{V}} z = 0$ for all $z \in \mathbb{R}^m$ that the matrix $\Lambda_1 E_{\mathcal{V}}^T \mathrm{diag}(w) E_{\mathcal{V}}$ vanishes. Because this matrix is generally not symmetric, vanishing of the quadratic form implies only that its symmetric part vanishes: $(\lambda_{\phi(k)} + \lambda_{\phi(l)}) \langle x_{\phi(k)}, \mathrm{diag}(w) x_{\phi(l)} \rangle = 0$.
  2. In Theorem 2 (`main.tex:418-427`), the paper asserts under `NimfaAssumption1`–`NimfaAssumption4` alone that every NIMFA-invariant subspace $\mathcal{V}$ splits as $\mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$ where $\mathcal{V}_{\neq 0}$ is spanned by the indicator modes of an equitable partition $\pi$ of $B$. Even when all four assumptions hold, this fails in two independent ways: (a) when $B|_{\mathcal{V}}$ has opposite nonzero eigenvalues $\pm \mu$; (b) even when $B \succeq 0$ (hence no opposite nonzero eigenvalues), when $\mathcal{V}_0 \ne \{0\}$, because $\mathrm{diag}(v) w$ for $v, w \in \mathcal{V}_{\neq 0}$ need not remain in $\mathcal{V}_{\neq 0}$ (Lemma 3 only constrains $\mathcal{V}_{\neq 0} \times \mathcal{V}^\perp$ rather than keeping $\mathrm{diag}(\mathcal{V}_{\neq 0})\mathcal{V}_{\neq 0} \subseteq \mathcal{V}_{\neq 0}$).
- **Counterexamples**:
  - **Opposite nonzero eigenvalues (Counterexample A, $N = 4$)**: For $\delta \equiv 1$,
    $$B = \begin{pmatrix} 0 & 0 & 3 & 1 \\ 0 & 0 & 1 & 3 \\ 3 & 1 & 0 & 0 \\ 1 & 3 & 0 & 0 \end{pmatrix}, \quad \mathcal{V} = \mathrm{span}\{(1, 1, -1, -1)^T\}^\perp,$$
    all four standing assumptions, `IsNimfaInvariantSubspace δ B V`, and $\mathcal{V}_0 = \{0\}$ hold (with eigenvalues $4, 2, -2$ on $\mathcal{V}$ and $-4$ on $\mathcal{V}^\perp$), yet `diagVecMul w v ∉ Vᗮ` for $v = (1, -1, 1, -1)^T \in \mathcal{V}_{\neq 0}$ and $w = (1, 1, -1, -1)^T \in \mathcal{V}^\perp$, falsifying Lemma 3, and $\mathcal{V}$ admits no equitable partition $\pi$ satisfying $\mathcal{V}_{\neq 0} = \mathcal{V}_\pi$.
  - **Nonzero kernel with $B \succeq 0$ (Counterexample B, $N = 4$)**: For $\delta \equiv 1$, rank-$1$ positive semidefinite
    $$B = \begin{pmatrix} 1 \\ 2 \\ 1 \\ 2 \end{pmatrix} \begin{pmatrix} 1 & 2 & 1 & 2 \end{pmatrix}, \quad \mathcal{V} = \mathrm{span}\{(1, 0, 1, 0)^T, (0, 1, 0, 1)^T\},$$
    all four standing assumptions, `IsNimfaInvariantSubspace δ B V`, and `HasNoOppositeNonzeroEigenvalues B V` hold with $\dim \mathcal{V}_{\neq 0} = 1$, yet $\mathcal{V}_{\neq 0} = \mathrm{span}\{(1, 2, 1, 2)^T\}$ matches no partition subspace $\mathcal{V}_\pi$ of any size $r$ (and at $r = 1$, the trivial partition is not equitable for $B_{\mathrm{psd}}$).
- **Lean witnesses & repairs**:
  - Counterexamples: [`lemma3_oppositeEigenvalues_counterexample`](Papers/arxiv_2102_13151/ClusteringLemmas.lean), [`theorem2_oppositeEigenvalues_counterexample`](Papers/arxiv_2102_13151/ExactClustering.lean), [`theorem2_nonzeroKer_counterexample`](Papers/arxiv_2102_13151/ExactClustering.lean).
  - Repaired theorems: Lemma 3 holds faithfully when $\mathcal{V}_{\neq 0}$ satisfies `HasNoOppositeNonzeroEigenvalues` (in particular whenever $\dim \mathcal{V}_{\neq 0} \le 1$ or $B \succeq 0$, [`diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace`](Papers/arxiv_2102_13151/ClusteringLemmas.lean)). Lemma 5 holds unconditionally under Assumptions 1–4 and `IsNimfaInvariantSubspace` without assuming Hadamard closure ([`invariantNonzeroVanishingNodes_eq_empty`](Papers/arxiv_2102_13151/ClusteringLemmas.lean), alongside Appendix C's indicator form [`invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem`](Papers/arxiv_2102_13151/ClusteringLemmas.lean)). For Theorem 2, Hadamard closure of $\mathcal{V}_{\neq 0}$ under `diagVecMul` is both necessary and sufficient for $\mathcal{V}_{\neq 0} = \mathcal{V}_\pi$ with an equitable partition $\pi$ ([`exists_equitable_partition_iff_diagVecMul_closed`](Papers/arxiv_2102_13151/ExactClustering.lean), [`exists_equitable_partition_of_diagVecMul_closed`](Papers/arxiv_2102_13151/ExactClustering.lean), [`exists_equitable_partition_and_zero_eigenvectors`](Papers/arxiv_2102_13151/ExactClustering.lean)), and holds automatically when $\mathcal{V}_0 = \{0\}$ and `HasNoOppositeNonzeroEigenvalues` holds ([`exists_equitable_partition_of_invariantZeroSubspace_bot`](Papers/arxiv_2102_13151/ExactClustering.lean)).

---

### 5. Lemma 4 (`main.tex:1385`) & Example 5 (Appendix C, `main.tex:1498`): Vector Count and Omitted $\chi_3$

- **Compiled statement**: Lemma 4 states that there exist $(N - m) \times 1$ vectors $\chi_{N-m}, \dots, \chi_N$ expressing $w_i$ for $i = N - m + 1, \dots, N$ (indexing $m + 1$ vectors rather than $m$ vectors $\chi_{N-m+1}, \dots, \chi_N$). In Example 5 (Appendix C, $N = 5, m = 3$, `main.tex:1498`), the text refers to $N - m = 2$ vectors $\chi_4, \chi_5$, omitting node $3$'s coefficient vector $\chi_3 = (0, 0)^T$ corresponding to $w_3 = 0$ in 1-based indexing.
- **Lean witness & repair**: [`orthogonal_tail_eq_sum_head_of_linearIndependent`](Papers/arxiv_2102_13151/ClusteringLemmas.lean) indexes all $m$ trailing dependence vectors `Fin m → Fin k → ℝ` cleanly, and [`appendixCExample5_orthogonal_coords`](Papers/arxiv_2102_13151/ClusteringLemmas.lean) verifies all three vectors $\chi = [(0, 0), (-1, 0), (0, -1)]$ (0-indexed coordinates `2, 3, 4`).

---

### 6. Corollary 2 (`main.tex:489-490`): "Furthermore" Exactness Clause for $v_{\mathrm{apx}}(t) = c(t) v_\infty$

- **Compiled statement**: After the invariant-subspace equivalence (under Assumptions 1–4 and $R_0 > 1$), the "Furthermore" sentence asserts unconditionally: *"Furthermore, the approximation $v_{\mathrm{apx}}(t) = c(t) v_\infty$ is exact if and only if the matrix $B$ is regular and $v(0) = c(0) v_\infty$ for some scalar $c(0)$."*
- **Counterexamples**:
  1. **Sufficiency fails without homogeneous curing rates**: For the regular $2$-node matrix $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and heterogeneous curing rates $\delta = (1/4, 1/2)$, $v_\infty = (7/10, 7/12)^T$, yet the trajectory starting from $v_0 = \frac{1}{2} v_\infty \in [0, 1]^2 \cap \mathrm{span}\{v_\infty\}$ has $f_{\mathrm{NIMFA}}(\frac{1}{2} v_\infty) \notin \mathrm{span}\{v_\infty\}$ and exits $\mathrm{span}\{v_\infty\}$ for $t > 0$.
  2. **Necessity fails for single equilibrium trajectories**: On the non-regular $3$-node path graph `pathGraph3Adj` with $\delta \equiv 1$, $R_0 = \sqrt{2} > 1$, the constant trajectory $v(t) = v_\infty$ starts at $v(0) = 1 \cdot v_\infty$ and stays in $\mathrm{span}\{v_\infty\}$ for all $t \ge 0$.
- **Lean witness & repair**: [`corollary2_erratum_counterexamples`](Papers/arxiv_2102_13151/OneDimInvariant.lean) establishes both counterexamples; [`corollary2_v_apx_exact_iff`](Papers/arxiv_2102_13151/OneDimInvariant.lean) proves the sharp equivalence under homogeneous curing rates (which are equivalent to Assumption 1 on $\mathrm{span}\{v_\infty\}$) across all initial states $v_0 \in [0, 1]^N \cap \mathrm{span}\{v_\infty\}$.

---

### 7. Theorem 3 (`main.tex:499-518, 1737`) & Lemma 7 (`main.tex:1801-1833`): $\mathcal{V}_\pi^\perp$ vs $\ker B$ When Quotient Matrix $B^\pi$ Is Singular

- **Compiled statement**: Theorem 3 and its proof (`main.tex:499-518, 1737`), together with Lemma 7 (`main.tex:1801-1833`), identify $\ker B$ with $\mathcal{V}_\pi^\perp = \mathrm{span}\{y_{r+1}, \dots, y_N\}$ and assert $\mathbb{R}^N = \mathcal{V}_{\neq 0} \oplus \ker B$.
- **Counterexample**: For any symmetric block-constant matrix $B$, one has $\mathcal{V}_\pi^\perp \subseteq \ker B$, whereas $\mathcal{V}_\pi^\perp = \ker B$ holds if and only if the quotient matrix $B^\pi$ is nonsingular. Taking the $4$-node partition $\pi = \{\{1, 2\}, \{3, 4\}\}$ and the all-ones symmetric irreducible strictly positive matrix $B_{ij} = 1$ gives $B^\pi = \begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix}$ (singular), $\dim \mathcal{V}_\pi^\perp = 2 < 3 = \dim \ker B$, and $y_1 - y_2 \in \ker B \setminus \mathcal{V}_\pi^\perp$; moreover, with cell-constant curing rates $\delta = (1, 1, 2, 2)$, Lemma 7's literal statement on $\ker B$ fails for $v_{\mathrm{ker}} = (1, 1, -1, -1)^T \in \ker B \setminus \mathcal{V}_\pi^\perp$.
- **Lean witness & repair**: [`orthogonal_partitionSubspace_eq_ker_iff_quotient_ker_eq_bot`](Papers/arxiv_2102_13151/DynamicsDecomposition.lean) proves the exact iff criterion, [`theorem3_singular_quotient_counterexample`](Papers/arxiv_2102_13151/DynamicsDecomposition.lean) exhibits the $4$-node positive matrix counterexample, [`NodePartition.curing_add_diagVecMul_mem_orthogonal`](Papers/arxiv_2102_13151/DynamicsDecomposition.lean) proves the repaired Lemma 7 on $\mathcal{V}_\pi^\perp$, and [`decompose_nimfa_dynamics`](Papers/arxiv_2102_13151/DynamicsDecomposition.lean) proves all dynamical decomposition equations unconditionally on $\mathcal{V}_\pi \oplus \mathcal{V}_\pi^\perp$.

---

### 8. Theorem 4 (`main.tex:540-564, 1875`): Domain Restrictions for Closed-Form Hyperbolic Formula and Vector-Ratio Typo

- **Compiled statement**: Theorem 4 claims the $\tanh/\mathrm{artanh}/\mathrm{sech}$ formula for arbitrary $v(0) \in [0, 1]^N$ and all $\delta, \beta > 0$ without restricting $R_0 = \beta N / \delta > 1$, $0 < a_0 < 1 - \delta / (\beta N)$ (where $a_0 = \frac{1}{N} \sum_i v_0(i)$), or $v_{\mathrm{ker}}(0) \ne 0$. In addition, line `1875` in Appendix F prints the `artanh` argument as the vector ratio $2 \frac{v(0)}{v_\infty} - 1$ instead of $2 \frac{v_\infty^T v(0)}{\|v_\infty\|_2^2} - 1$.
- **Counterexamples**: On $N = 2$:
  1. **Subcritical regime ($R_0 = 1/2 \le 1$)**: $\beta = 1/4, \delta = 1, v_0 = (1/2, 1/2)^T$ gives $v_\infty = (-1, -1)^T \notin [0, 1]^2$, $\mathrm{artanh}$ argument $-2 \notin (-1, 1)$ (undefined on $\mathbb{R}$), and $\frac{1}{2}(1 + \tanh u_1) v_\infty + u_2 v_{\mathrm{ker}}(0) \ne v_0$ for all $u_1, u_2 \in \mathbb{R}$.
  2. **Above endemic equilibrium ($R_0 = 2 > 1, a_0 > 1 - \delta/(\beta N)$)**: $\beta = 1, \delta = 1, v_0 = (3/4, 3/4)^T$ gives $\mathrm{artanh}$ argument $2 \notin (-1, 1)$ (undefined on $\mathbb{R}$) and $\frac{1}{2}(1 + \tanh u_1) v_\infty + u_2 v_{\mathrm{ker}}(0) \ne v_0$ for all $u_1, u_2 \in \mathbb{R}$.
  3. **Homogeneous initial state ($v_{\mathrm{ker}}(0) = 0$)**: $\beta = 1, \delta = 1, v_0 = (1/4, 1/4)^T$ gives $0 < a_0 = 1/4 < 1/2 = 1 - \delta/(\beta N)$, $v_{\mathrm{ker}}(0) = 0$, and $\|v_{\mathrm{ker}}(0)\|_2^2 = 0$, making the denominator in Eq. (85) vanish and rendering the displayed ratio defining $\Upsilon_2(0)$ undefined on homogeneous initial states.
- **Lean witness & repair**: [`theorem4_domain_errata_counterexamples`](Papers/arxiv_2102_13151/CompleteGraphSolution.lean) proves all three failure modes, [`complete_graph_solution_tanh`](Papers/arxiv_2102_13151/CompleteGraphSolution.lean) proves the exact hyperbolic formula on its valid domain ($R_0 > 1$, $0 < a_0 < 1 - \delta/(\beta N)$, $v_{\mathrm{ker}}(0) \ne 0$), and [`complete_graph_solution_global`](Papers/arxiv_2102_13151/CompleteGraphSolution.lean) gives a unified rational-exponential closed-form solution valid for all $N \ge 1$, $\delta, \beta > 0$, and every $v_0 \in [0, 1]^N$ (agreeing with the hyperbolic formula on the overlap via [`complete_graph_global_eq_tanh_on_valid_domain`](Papers/arxiv_2102_13151/CompleteGraphSolution.lean)).

---

### 9. Section 3 Assumption 2 Remark (`main.tex:303`): $R_0 > 1$ and Irreducible $B$ Do Not Imply Assumption 2

- **Compiled statement**: Immediately after stating Assumption 2 (`main.tex:300-303`), the text asserts: *"If $R_0 > 1$ and the matrix $B$ is irreducible, then [Lajmanovich–Yorke] there is a unique steady-state $v_\infty$ with positive components $v_{\infty, i} > 0$. Since every viral state $v$ converges to the steady state $v_\infty$, the steady state $v_\infty$ is element of the invariant set $\mathcal{V}$. Hence, Assumption 2 is always satisfied if $R_0 > 1$, provided the matrix $B$ is irreducible."*
- **Counterexample**: Convergence to $v_\infty$ forces $v_\infty \in \mathcal{V}$ only when $\mathcal{V}$ contains a nonzero initial viral state $v(0) \in [0, 1]^N \setminus \{0\}$. Taking the $3$-node path graph `pathGraph3Adj` with uniform curing rates $\delta \equiv 1/2$ gives $R_0 = 2\sqrt{2} > 1$ and symmetric irreducible $B$, while the $1$-dimensional subspace $\mathcal{V} = \mathrm{span}\{(1, 0, -1)^T\} \subseteq \ker B$ satisfies Assumptions 1, 3, and 4 and `IsNimfaInvariantSubspace δ B V`, yet every $v \in \mathcal{V}$ has $v_1 = 0$, so `¬ NimfaAssumption2 V` and `endemicEquilibrium δ B ∉ V`.
- **Lean witness**: [`assumption2_not_implied_by_R0_gt_one`](Papers/arxiv_2102_13151/OneDimInvariant.lean).
