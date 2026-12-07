# Deviation Maximization for Rank-Revealing QR Factorizations (`arXiv:2106.03138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Monica Dessole and Fabio Marcuzzi, *"Deviation
Maximization for Rank-Revealing QR Factorizations"* (`arXiv:2106.03138v1`, June 6, 2021; DOI:
https://doi.org/10.1007/s11075-022-01291-1; *Numerical Algorithms*, 2022). All definitions,
algorithms, lemmas, propositions, theorems, corollaries, and counterexamples are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2106_03138` on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix,
operator-norm, Householder, diagonal-dominance, and singular-value carriers.

## Formalization Notes

The notes below record four minor statement and pseudocode boundary discrepancies encountered while
formalizing Monica Dessole and Fabio Marcuzzi, *"Deviation Maximization for Rank-Revealing QR
Factorizations"* (`arXiv:2106.03138v1`, June 6, 2021; DOI:
https://doi.org/10.1007/s11075-022-01291-1), together with the machine-checked counterexamples and
repairs in `namespace Papers.arxiv_2106_03138`. None of these items undermines the paper's main
worst-case singular-value bounds (Lemma 1, Lemma 2, Theorem 1, and Theorem 2) once stated with the
intended hypotheses.

### 1. Punctured vs. Full Candidate Cardinality in $\delta_{\max}$ (`arXiv:2106.03138v1`, Section 2, Algorithm 1 & eq. (3))

- **Source text** (`Deviation_Maximization_for_Rank-Revealing_QR_Factorizations.tex`, lines
  133–164): Step 2 of Algorithm 1 defines the punctured candidate set
  $I = \{i \neq j : u_i \ge \tau u_{\max}\}$ excluding the initial pivot $j$, Step 3 sets
  $k_{\max} = \mathrm{card}(I)$, line 146 writes $1 \le k \le k_{\max}$, and eq. (3) sets
  $\delta_{\max} = \tau^2 / (k_{\max} - 1)$ so that off-diagonal row sums of the $k \times k$
  selected cosine matrix satisfy $\sum_{q \neq p} |\theta_{pq}| < (k - 1)\delta \le \tau^2$.
- **Observation**: Because the selected index set $J$ includes both $j$ and elements of $I$
  ($J \subseteq \{j\} \cup I$), $J$ can contain up to $\mathrm{card}(I) + 1$ columns. When
  $A$ is the $3 \times 4$ rank-$3$ matrix
  $$A = \begin{pmatrix} 1 & 28/125 & 28/125 & 0 \\ 0 & 96/125 & 0 & 0 \\ 0 & 0 & 96/125 & 0 \end{pmatrix}$$
  with $\tau = 3/5$, column $0$ is the unique maximum-norm column ($\|\mathbf{c}_0\|_2 = 1$), the
  punctured set $I = \{1, 2\}$ has $\mathrm{card}(I) = 2$, and the literal ratio
  $\tau^2 / (\mathrm{card}(I) - 1) = 9/25$ selects all $k = 3 > 2$ columns with minimum cosine
  row-dominance margin $\gamma = 11/25 < 16/25 = 1 - \tau^2$
  (`dmPuncturedWitness`, `counterexample_dm_punctured_delta_max` in `DeviationMaximization.lean`).
- **Resolution**: Using the unpunctured candidate cardinality
  $\mathrm{card}(\{i : u_i \ge \tau u_{\max}\}) = \mathrm{card}(I) + 1$ in the denominator (with
  no upper bound on $\delta$ required when $\mathrm{card}(I) = 0$, where $k = 1$) restores both
  $k \le k_{\max}$ (`dmCount_le_card_dmCandidateFinset`) and the Lemma 1 guarantee
  (`dmSubmatrix_satisfies_lemma_tau_gamma`,
  `dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured`).

### 2. Symmetry and Non-Strictness in Eq. (36) (`arXiv:2106.03138v1`, Appendix A.2)

- **Source text** (lines 86, 1024–1029): With standing notation $\|\cdot\| = \|\cdot\|_2$, Eq. (36)
  states that if $A$ is row strictly diagonally dominant with margin
  $\alpha = \min_i (|a_{ii}| - \sum_{j \neq i} |a_{ij}|) > 0$, then $\|A^{-1}\| < 1/\alpha$ and
  $\sigma_{\min}(A) > \alpha$ (citing Varah 1975).
- **Observation**: First, at $A = I_2$, $\alpha = 1$ and $\sigma_{\min}(I_2) = \|I_2^{-1}\|_2 =
  \|I_2^{-1}\|_\infty = 1 = 1/\alpha$, so the inequalities are non-strict
  (`linfty_opNorm_inv_one_eq_inv_margin`, `l2_opNorm_inv_and_minSingularValue_one_eq_margin`).
  Second, Varah (1975, Theorem 1 & Corollary) proves $\|A^{-1}\|_\infty \le 1/\alpha$ from row
  strict diagonal dominance alone, whereas the Euclidean $2$-norm bound requires both row and
  column margins ($\sigma_{\min}(A) \ge \sqrt{\alpha \beta}$). On the asymmetric row-strictly
  diagonally dominant matrix $A = \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}$, the row margin is
  $\alpha = 1$, yet $\sigma_{\min}(A) < 1$ and $\|A^{-1}\|_2 > 1$
  (`asymmRowSDDWitness`, `counterexample_row_sdd_minSingularValue_lt_margin` in
  `DiagonalDominance.lean`).
- **Resolution**: We formalize Varah's $\ell_\infty$ bound
  (`linfty_opNorm_inv_le_inv_inf'_rowDomMargin`), Varah's two-sided $\ell_2$ bound
  (`sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue`), and its specialization to symmetric
  matrices (`rowDomMargin_le_minSingularValue_of_isSymm`), which applies directly to the symmetric
  Gram matrix $C^T C = D \Theta D$ in Lemma 1 (`lemma_tau_gamma`), leaving Lemma 1 completely
  unaffected.

### 3. Inverse Norm in the Block Diagonal Dominance Display (`arXiv:2106.03138v1`, Appendix A.2)

- **Source text** (lines 1034–1041): The block diagonal dominance display writes
  $\|A_{ii}\|_\infty^{-1} > \sum_{j \neq i} \|A_{ij}\|_\infty$, defines
  $\alpha = \min_i (\|A_{ii}\|_\infty^{-1} - \sum_{j \neq i} \|A_{ij}\|_\infty)$, and states
  $\|A^{-1}\|_\infty < 1/\alpha$.
- **Observation**: In Feingold and Varga (1962) and Varah (1975, Section 3), the diagonal quantity
  is $\|A_{ii}^{-1}\|_\infty^{-1}$ (for invertible diagonal blocks $A_{ii}$) rather than
  $\|A_{ii}\|_\infty^{-1}$, with non-strict bound $\|A^{-1}\|_\infty \le 1/\alpha$. A single
  diagonal block $A_{11} = \mathrm{diag}(1, 1/10)$ has $\|A_{11}\|_\infty^{-1} = 1$, yet
  $\|A^{-1}\|_\infty = 10 > 1$ (`counterexample_block_sdd_uninverted_norm` in
  `DiagonalDominance.lean`).
- **Resolution**: `isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant` proves invertibility and
  $\|A^{-1}\|_\infty \le 1/\alpha$ for $\alpha = \min_i (\|A_{ii}^{-1}\|_\infty^{-1} -
  \sum_{j \neq i} \|A_{ij}\|_\infty) > 0$. (This background remark in Appendix A.2 is not used in
  any main-text proof.)

### 4. Algorithm 4 (`QRDM2`) Pseudocode Boundary and Indexing Details (`arXiv:2106.03138v1`, Section 4)

- **Source text** (lines 701, 711, 715 vs. lines 726–727):
  1. Inside the 1-based loop `for l = 1, ..., k_s` of Algorithm 4 (`QRDM2`), line 711 writes
     `if l + 1 < k_s and ‖[A]_{n_s+l+1:m, n_s+l+1}‖ < ε_s then break`, while lines 726–727 state
     that the check breaks whenever the partial column norm of the next column drops below
     $\varepsilon_s$ so that the reduction terminates with fewer than $k_s$ reflectors when
     linearly dependent columns are present.
  2. Line 701 (and the caption of Algorithm 4) passes the parameter name $\gamma$ to `DM(...)`
     instead of the cosine threshold $\delta$ used in Algorithms 1 and 3.
  3. Line 715 applies the $l$-reflector compact WY trailing update to columns
     `[A]_{n_s+1:m, n_s+k_s+1:n}` rather than `[A]_{n_s+1:m, n_s+l+1:n}` before advancing
     $n_s = n_s + l$.
- **Observation**:
  1. At $l = k_s - 1$ (e.g. $k_s = 2$, $l = 1$), $l + 1 = k_s$ fails the strict inequality
     $l + 1 < k_s$, skipping the check on the $k_s$-th selected column; on
     $C = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ with $\varepsilon_s = 1/2$, accepting both
     columns produces a singular $2 \times 2$ triangular block
     (`counterexample_alg4_strict_succ_guard` in `ModifiedQRDM.lean`).
  2. Passing $\delta$ matches the signature of Algorithm 1 (`DM(A, u, \tau, \delta)`).
  3. When an early break occurs ($l < k_s$), starting the trailing update at $n_s + k_s + 1$
     leaves the rejected panel columns $n_s + l + 1 : n_s + k_s$ un-updated by $Q_s^T$ even though
     they remain in the trailing matrix after $n_s \leftarrow n_s + l$.
- **Resolution**: In `ModifiedQRDM.lean` (`PartialPivotedQR.extendBlockBreak`,
  `PartialPivotedQR.qrdm2Step`, `PartialPivotedQR.qrdm2Step_spec`), we check all remaining panel
  columns $l < k_s$ (`l + 1 ≤ k_s` in 1-based indexing via `panelBreakCount`), pass the cosine
  threshold $\delta$ to Deviation Maximization, and apply the $l$-reflector orthogonal
  transformation $Q_s^T$ to all trailing columns starting at $n_s + l + 1 : n$. This matches the
  prose specification in lines 726–727, preserves the exact factorization invariant
  $A \Pi^{(s+1)} = Q^{(s+1)} R^{(s+1)}$, and guarantees that every accepted diagonal entry has
  modulus at least $\varepsilon_s > 0$.

## Source & Attribution

- **Title**: *Deviation Maximization for Rank-Revealing QR Factorizations*
- **Author(s)**: Monica Dessole, Fabio Marcuzzi
- **Copyright**: Copyright © 2021 Monica Dessole, Fabio Marcuzzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03138 (`arXiv:2106.03138v1`); DOI: https://doi.org/10.1007/s11075-022-01291-1; *Numerical Algorithms* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized arXiv version**: `arXiv:2106.03138v1` (compiled source:
  `Deviation_Maximization_for_Rank-Revealing_QR_Factorizations.tex`).
- **Mathematical coverage**: 100% of compiled mathematical content across Section 1.1 (*Notation*),
  Section 2 (*Deviation Maximization*, Definition 1, Lemma 1, Algorithm 1), Section 3 (*RRQR via
  Deviation Maximization*, Remark 1, Algorithms 2 & 3, Theorems 1 & 2, Lemma 2, and Section 3.4
  termination criteria), Section 4 (*Implementation issues*, $k_{\mathrm{DM}}$-capped selection,
  column-norm conditioning guard and `QRP` fallback, Algorithm 4 `QRDM2` early-break Householder
  reduction, and swap-chain permutations), and Appendices A.1 (*About Singular Values*, Lemma 3 and
  Corollaries 1 & 2) and A.2 (*About Strictly Diagonally Dominant matrices*, Lemmas 4 & 5,
  Corollary 3, and Varah/Feingold–Varga bounds). Section 5 (*Numerical experiments*) consists of
  empirical runtime and accuracy benchmarks on test matrices and contains no mathematical theorems.
- **Source discrepancies**: Four minor statement/indexing discrepancies in `arXiv:2106.03138v1`
  are documented with machine-checked counterexamples and minimal mathematical repairs in
  `## Formalization Notes`.

## Module & Theorem Map

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_03138/DiagonalDominance.lean` | Appendix A.2 | Varah $\ell_\infty$ and two-sided $\ell_2$ inverse bounds (`linfty_opNorm_inv_le_inv_inf'_rowDomMargin`, `sqrt_rowDomMargin_mul_colDomMargin_le_minSingularValue`), Lemma 4 (`isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_one_sub`), Corollary 3 (`isUnit_and_pos_diag_and_isStrictlyRowDiagDominant_inv_smul_one_sub`), symmetric repair & asymmetric counterexample for Eq. (36) (`rowDomMargin_le_minSingularValue_of_isSymm`, `counterexample_row_sdd_minSingularValue_lt_margin`), Feingold–Varga block SDD bound & counterexample (`isUnit_and_linfty_opNorm_inv_le_of_blockDiagDominant`, `counterexample_block_sdd_uninverted_norm`), Lemma 5 (`isStrictlyRowDiagDominant_diagonal_mul_diagonal`) |
| `Papers/arxiv_2106_03138/SingularValueBounds.lean` | Section 1.1, Section 3, Appendix A.1 | `colVec`, `rowVec`, `maxColNorm`, `maxEntryNorm`, `exists_maxEntryNorm_mul_gt`, `rectMinSingularValue`, SVD & orthogonal/zero-block singular-value invariances (`exists_orthogonal_svd`, `singularValues_toEuclideanLin_orthogonal_mul`, `singularValues_toEuclideanLin_fromRows_zero`), Lemma 3 (`maxColNorm_le_l2_opNorm_and_le_sqrt_card`), Corollary 1 (`maxEntryNorm_le_l2_opNorm_and_le_sqrt_card`), Corollary 2 (`minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card`), Thompson interlacing (`singularValues_submatrix_interlaces`), block upper-triangular inverse & singular-value bound (`fromBlocks_upper_inv`, `minSingularValue_fromBlocks_upper_ge`) |
| `Papers/arxiv_2106_03138/CompactWY.lean` | Section 3.2, Section 4 | Schreiber–Van Loan compact WY factors `compactWYY`, `compactWYW`, `compactWYMatrix` (`householderListProd_eq_compactWY`), panel Householder reduction `panelHouseholderVecs`, `panelUpperT`, early-break panel reduction `panelBreakCount`, `panelBreakVecs`, `panelBreak_spec`, and swap-chain permutations `swapLeadingPerm`, `exists_swap_list_swapLeadingPerm`, `colPermMatrix` |
| `Papers/arxiv_2106_03138/DeviationMaximization.lean` | Section 2, Section 4 | Cosine matrix Definition 1 (`cosineMatrix`) & diagonal factorizations (`cosineMatrix_eq_transpose_mul_self`, `cosineMatrix_eq_inv_colNormDiag_mul`), Lemma 1 (`lemma_tau_gamma`), Algorithm 1 greedy selection (`dmSubmatrix`, `dmSubmatrix_satisfies_lemma_tau_gamma`, `dmSubmatrix_satisfies_lemma_tau_gamma_of_punctured`), punctured-count counterexample (`counterexample_dm_punctured_delta_max`), and $k_{\mathrm{DM}}$-capped DM (`dmSubmatrixCapped_satisfies_lemma_tau_gamma`) |
| `Papers/arxiv_2106_03138/RankRevealingQR.lean` | Section 3, 3.1, 3.3, 3.4 | `PartialPivotedQR`, interlacing bounds (`PartialPivotedQR.minSingularValue_R₁₁_le_singularValues`, `PartialPivotedQR.singularValues_le_l2_opNorm_R₂₂`), bordered singular-value identity (`minSingularValue_borderColMatrix`), Remark 1 subspace projections (`PartialPivotedQR.starProjection_orthogonal_colVec_eq`), block extension (`PartialPivotedQR.extendBlock`), Algorithm 2 `QRP` (`qrpIter`, `abs_diag_qrpIter_antitone`), Theorem 1 Chan–Ipsen bound (`minSingularValue_qrpIter_succ_ge`), Golub & practical stopping criteria + non-reversibility witnesses (`PartialPivotedQR.numericalRank_le_of_l2_opNorm_R₂₂_le`, `l2_opNorm_le_of_practical_stopping_criterion`, `exists_unpivoted_R₂₂_gt_of_singularValues_le`, `exists_golub_stop_not_practical_stop`) |
| `Papers/arxiv_2106_03138/WorstCaseBounds.lean` | Section 3.2, Section 3.3 | Algorithm 3 `QRDM` (`PartialPivotedQR.qrdmStep`, `PartialPivotedQR.qrdmStepOfValid`, `qrdmRun`, `rank_eq_qrdmRun_step`), diagonal modulus non-monotonicity (`exists_qrdm_abs_diag_not_antitone`), Lemma 2 (`PartialPivotedQR.minSingularValue_blockUpperT_ge`, `PartialPivotedQR.minSingularValue_qrdmStep_blockUpperT_ge`), interlacing upper bound (`PartialPivotedQR.minSingularValue_extendBlock_R₁₁_le_min`), inverse-row-norm / `maxEntryNorm` bound (`minSingularValue_fromBlocks_upper_ge_via_rowVec_inv`), Theorem 2 `QRDM` worst-case bounds (`PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge`, `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_succ`, `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_sharp`), and intended-domain joint witness (`exists_qrdmStep_theorem2_witness`) |
| `Papers/arxiv_2106_03138/ModifiedQRDM.lean` | Section 4 | Candidate column-norm conditioning (`isUnit_colNormDiag_of_mem_dmCandidateFinset`, `abs_colNormInvDiag_apply_le`), early-break block extension (`PartialPivotedQR.extendBlockBreak`), Algorithm 4 `QRDM2` step, fallback step & full driver (`PartialPivotedQR.qrdm2Step_spec`, `PartialPivotedQR.qrdm2StepWithFallback_spec`, `qrdm2Run_spec`), coplanar early-break robustness witness (`exists_qrdm2Step_early_break_isUnit`), and inner-loop guard boundary witness (`counterexample_alg4_strict_succ_guard`) |
