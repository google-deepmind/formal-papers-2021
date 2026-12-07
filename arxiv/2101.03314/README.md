# Channel Estimation for IRS-Aided Multiuser Communications with Reduced Error Propagation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi Wei, Ming-Min Zhao, Min-Jian Zhao, and Yunlong Cai,
*"Channel Estimation for IRS-aided Multiuser Communications with Reduced Error Propagation"*,
`arXiv:2101.03314v1` (https://arxiv.org/abs/2101.03314).

All definitions, lemmas, propositions, theorems, and counterexamples live inside
`namespace Papers.arxiv_2101_03314`, exported via
`Papers/arxiv-2101.03314.lean`,
and are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms or external postulates.

## Scope

This formalization covers all mathematical definitions, constructions, lemmas, propositions,
theorems, and appendices of `arXiv:2101.03314v1`:

- **Section II (System Model)**: ULA/UPA steering vectors, exponential spatial correlation
  matrices, spatially correlated Rician/Rayleigh channels, proper complex Gaussian and AWGN
  product measures, expanded/compact uplink received-signal equivalence, and channel parameter
  counts.
- **Section III (2PCE Strategy & Overhead)**: Phase I DFT-based estimation over $N + 1$ slots,
  Lemma 1 linear-system identifiability, Phase II ($M \ge N$) orthogonal pilot decoupling over
  $2(K - 1)$ slots, Phase II ($M < N$) index partition, repaired Phase II-A and Phase II-B
  scheduling with exact recovery on channels in General Linear Position (witnessed by complex
  Vandermonde matrices), and overall training overhead comparison with 3PCE and no-correlation
  baselines.
- **Section IV & Appendices A–E (Exact MSE, Certainty Equivalence, Large-$M$ Limits, and
  Theorems 1–2)**:
  - Exact finite-$M$ MSEs for Phase I direct/reflected channels, Phase II ($M \ge N$) direct
    channels and scaling vectors, and Phase II ($M < N$) direct channels and scaling vectors,
    evaluated both under abstract second-moment predicates and on concrete proper complex
    Gaussian / Rayleigh product probability spaces.
  - Proposition 1 ($M \ge N$) and Proposition 2 ($M < N$, with repaired Moore–Penrose pattern
    weights) proved both via certainty-equivalence substitution on the exact Rayleigh/AWGN
    expected Gram and error-weight matrices, and (for $M \ge N$, fixed $N$) via almost-sure
    strong-law limits as $M \to \infty$ (showing in addition that for fixed $N$ as $M \to \infty$,
    $\mathrm{tr}(\mathbf{R}_k(M))$ converges almost surely to
    $\big(\frac{\sigma^2}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2}\big)^2
    \|\boldsymbol{\mu}_k\|^2$).
  - Theorem 1 ($M \ge N$) and Theorem 2 ($M < N$, with the exact direct-channel comparison
    criterion and repaired scaling-factor inequality) comparing 2PCE against 3PCE (Table I).
  - Appendix A matrix and random-matrix lemmas (block Schur inversion, Hartwig block
    pseudoinverse, Bochner trace interchange, cyclic trace invariance, and strong-law
    convergence of normalized sample covariances and `Ring.inverse`).
- **Section V (Numerical Metrics)**: Normalized MSE (NMSE) definitions and scaling/antenna-count
  invariance properties. Monte Carlo simulation plots (Figs. 3–8) and empirical curves are
  outside the scope of theorem proving and are not formalized.

Discrepancies identified between the compiled preprint (`arXiv:2101.03314v1`) and the
corresponding true statements are documented with compiling counterexamples and adjusted formulations in
[`## Formalization Notes`](#formalization-notes).

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| [SystemModel.lean](Papers/arxiv_2101_03314/SystemModel.lean) | Section II | `ulaSteering`, `upaSteering`, `expCorrMatrix`, `upaCorrMatrix`, `ricianDirectChannel`, `rayleighVecMeasure`, `awgnMeasure`, `cascadedReflectedChannel`, `receivedSignalExpanded_eq_receivedSignalCompact` |
| [MatrixProbabilityLemmas.lean](Papers/arxiv_2101_03314/MatrixProbabilityLemmas.lean) | Appendix A (Prop. 3, Lemmas 2–5) | `inv_fromBlocks_of_isUnit`, `pinv_fromBlocks_of_absorption`, `integral_trace_eq_trace_integral`, `trace_mul_cycle_three`, `sampleCovMatrix_tendsto_ae`, `ringInverse_sampleCovMatrix_tendsto_ae`, counterexamples to unnormalized/dependent Gram inversion |
| [MSEComparison.lean](Papers/arxiv_2101_03314/MSEComparison.lean) | Sections IV-C & V, Table I, Thms. 1–2, Apps. D–E | `gammaParam`, `deltaParam`, `mseDirectAll_2P_caseA_lt_3P`, `mseReflected1_2P_lt_3P`, `mseScaling_2P_caseA_lt_3P` (Thm. 1), `mseDirectAll_2P_caseB_lt_3P_iff`, `mseScaling_2P_caseB_repaired_lt_3P` (Thm. 2 repaired), `nmseDirect`, `nmseReflected` |
| [TwoPhaseProtocol.lean](Papers/arxiv_2101_03314/TwoPhaseProtocol.lean) | Sections III-A, III-B (Lemma 1), III-B1 | `dftMatrixUnnorm`, `phaseIEstimator_noiseless`, `existsUnique_mulVec_of_mem_range_iff` (Lemma 1), `phaseIIMatrixCaseA_rank`, `phaseIIEstimatorCaseA_noiseless` |
| [TwoPhaseScheduling.lean](Papers/arxiv_2101_03314/TwoPhaseScheduling.lean) | Sections III-B2 & III-C | `chiBSet`, `chiASet`, `phaseIIA_literal_eq40_rank_deficient`, `phaseIIAEstimator_noiseless`, `phaseIIBEstimator_noiseless`, `vandermondeChannel_inGeneralLinearPosition`, `totalTrainingOverhead2P_eq_3P` |
| [AsymptoticMSE.lean](Papers/arxiv_2101_03314/AsymptoticMSE.lean) | Section IV-A, Appendix B | `IsWhiteNoiseVec`, `IsWhiteNoiseMatrix`, `HasIsoMatrixCov`, `hasIsoMatrixCov_rayleighCascaded`, `phaseIDirectError_expected_norm_sq_awgn`, `phaseIReflectedError_expected_frobenius_sq_awgn`, `expected_H1Hat_gram_eq_rayleigh` |
| [PhaseIIMSE.lean](Papers/arxiv_2101_03314/PhaseIIMSE.lean) | Section IV-B1 (Prop. 1), Appendix B | `pinv_phaseIIBlockMat`, `phaseIIDirectErrorCaseA_expected_norm_sq_awgn`, `phaseIIScalingErrorCaseA_decomp`, `proposition1_certainty_equivalence_rayleigh`, `phaseII_caseA_large_M_trace_tendsto_ae`, `phaseII_caseA_Rk_large_M_tendsto_ae`, `pinv_conjTranspose_mul_pinv_ne_inv_tall` |
| [PhaseIIMSECaseB.lean](Papers/arxiv_2101_03314/PhaseIIMSECaseB.lean) | Section IV-B2 | `phaseIIOrthPattern`, `phaseIISMatCaseB_mulVec_injective_of_inGeneralLinearPosition`, `phaseIIQMatCaseB_conjTranspose_mul_self`, `pinv_phaseIIQMatCaseB`, `phaseIIDirectErrorCaseB_expected_norm_sq_awgn`, `phaseIIScalingErrorCaseB_decomp` |
| [PhaseIIMSECaseBAsymp.lean](Papers/arxiv_2101_03314/PhaseIIMSECaseBAsymp.lean) | Section IV-B2 (Prop. 2), Appendix C | `expected_SMatCaseB_gram_eq_rayleigh`, `expected_SMatCaseB_outer_eq`, `pinv_conjTranspose_mul_diag_mul_self`, `conjTranspose_caseBIncidenceMat_mul_pinv_mul_self`, `expected_error_pinv_S_gram_caseB_rayleigh`, `caseB_eqWeight_paper_ne_exact`, `proposition2_certainty_equivalence_rayleigh` |

## Formalization Notes

The notes below record discrepancies encountered in the compiled LaTeX source
(`IRS_chaEst9_2.tex`, `arXiv:2101.03314v1`) of Yi Wei, Ming-Min Zhao, Min-Jian Zhao, and
Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
Propagation"*, together with compiling counterexamples and adjusted formulations in
`namespace Papers.arxiv_2101_03314`.

---

### 1. Phase II-A Reflection Index Formula (`Section III-B2`, `Eq. (21)`, line 659)

- **Compiled statement**: For time slots $i \in [\xi_k + 1, \xi_k + \gamma - 1]$, the active IRS
  block index is written using $\lfloor (i - \xi_k) / \gamma \rfloor M$.
- **Note**: For every $i$ with $1 \le i - \xi_k \le \gamma - 1$, the integer quotient
  $\lfloor (i - \xi_k) / \gamma \rfloor$ equals $0$, so the same first $M$-element block is
  repeated across all $\gamma - 1$ slots. Whenever $\gamma \ge 3$, the resulting stacked system
  matrix has duplicate row blocks and is rank-deficient for every channel matrix $\mathbf{H}_1$.
- **Counterexample**: `phaseIIA_literal_eq40_rank_deficient` in
  [TwoPhaseScheduling.lean](Papers/arxiv_2101_03314/TwoPhaseScheduling.lean)
  proves that at $(M, N, K) = (2, 5, 2)$ ($\gamma = 3$), the literal stacked matrix
  `phaseIIABlockMatLiteral` has identical first two row blocks and rank strictly less than $6$
  for every $\mathbf{H}_1 \in \mathbb{C}^{2 \times 5}$.
- **Formalization**: Indexing the $t$-th active block by $t = i - \xi_k - 1 \in \{0, \dots, \gamma - 2\}$
  (`phaseIIAReflection`, `phaseIIABlockMat`) yields full column rank
  (`phaseIIABlockMat_mulVec_injective`) and exact noiseless recovery (`phaseIIAEstimator_noiseless`).

### 2. Sign in Phase I CSI Error Matrix (`Section IV-A`, `Eq. (31)`, line 858)

- **Compiled statement**: `Eq. (30)` (line 849) states
  $\hat{\mathbf{X}}^{\mathrm{I}} = \mathbf{X}^{\mathrm{I}} +
  \frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$, and `Eq. (31)`
  writes $\Delta\mathbf{X}^{\mathrm{I}} \triangleq \mathbf{X}^{\mathrm{I}} -
  \hat{\mathbf{X}}^{\mathrm{I}} =
  \frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$.
- **Note**: Subtracting `Eq. (30)` gives
  $\Delta\mathbf{X}^{\mathrm{I}} =
  -\frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$, differing by an
  overall minus sign. Because all subsequent MSE expressions are quadratic in
  $\Delta\mathbf{X}^{\mathrm{I}}$, the MSE formulas in `Eq. (32)` and later sections are
  unaffected.
- **Counterexample and formalization**: `phaseICompositeChannel_sub_phaseIEstimator` and
  `phaseICompositeChannel_sub_phaseIEstimator_ne_pos` (witnessed on non-degenerate multiuser IRS
  parameters $K = 2, M = 2, N = 2, p = 1$ with nonzero channels and all-one noise matrix) in
  [AsymptoticMSE.lean](Papers/arxiv_2101_03314/AsymptoticMSE.lean).

### 3. Pseudoinverse Product Identity for Tall Matrices (`Section IV-B1` & `Appendix B`, `Eq. (57)`, lines 1011–1013 and 1882)

- **Compiled statement**: In the derivation of Proposition 1, `Eq. (57)`
  rewrites
  $\Delta\mathbf{H}_1^H (\hat{\mathbf{H}}_1^H)^\dagger \hat{\mathbf{H}}_1^\dagger \Delta\mathbf{H}_1$
  as $\big(\Delta\mathbf{H}_1^\dagger \hat{\mathbf{H}}_1 (\Delta\mathbf{H}_1^\dagger
  \hat{\mathbf{H}}_1)^H\big)^{-1}$.
- **Note**: This identity holds for square invertible matrices ($M = N$), proved in
  `pinv_conjTranspose_mul_pinv_eq_inv_of_isUnit`, but fails for tall full-column-rank matrices
  ($M > N$). Consequently, in the large-$M$ limit with fixed $N$ and i.i.d. rows,
  $\mathrm{tr}(\mathbf{R}_k(M))$ converges almost surely to
  $\big(\frac{\sigma^2}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2}\big)^2
  \|\boldsymbol{\mu}_k\|^2$ (`phaseII_caseA_Rk_large_M_tendsto_ae`) rather than to
  $\lim_{M \to \infty} \frac{M\sigma^2 \|\boldsymbol{\mu}_k\|^2}{N l_1^{\mathrm{UI}} l^{\mathrm{IB}}
  p(N+1) + M\sigma^2} = \|\boldsymbol{\mu}_k\|^2$.
- **Certainty-equivalence and row-dependence scope**: Proposition 1 (`proposition1_certainty_equivalence`
  and `proposition1_certainty_equivalence_rayleigh`) is proved as a certainty-equivalence
  substitution on the Rayleigh/AWGN expected Gram matrices rather than a true expectation of
  matrix inverses. Moreover, the physical cascaded Rayleigh channel $\mathbf{H}_1 = \mathbf{G}\mathrm{diag}(\mathbf{h}_{r,1})$
  has dependent rows across BS antennas $m$ (sharing $\mathbf{h}_{r,1}$), so the strong-law
  asymptotics `phaseII_caseA_large_M_trace_tendsto_ae` and `phaseII_caseA_Rk_large_M_tendsto_ae`
  require i.i.d. rows.
- **Counterexample & Exact Analysis**: `pinv_conjTranspose_mul_pinv_ne_inv_tall` (witnessed at
  $M = 2, N = 1$ with $\hat{\mathbf{H}}_1 = [1; 0]$ and $\Delta\mathbf{H}_1 = [1; 1]$),
  `proposition1_certainty_equivalence_rayleigh`, and `phaseII_caseA_Rk_large_M_tendsto_ae` in
  [PhaseIIMSE.lean](Papers/arxiv_2101_03314/PhaseIIMSE.lean).

### 4. Block-Pseudoinverse Weights and Scaling-Factor MSE for $M < N$ (`Section IV-B2`, `Appendix C`, & `Appendix E`, `Eq. (58)` and `Eq. (54)`, lines 1277–1278, 1313–1327, 1933–1952)

- **Compiled statement**: Appendix C computes the error-weight matrix
  $\mathbf{E}_Q = \mathrm{diag}(E_{Q,1}, \dots, E_{Q,\gamma})$ with
  $E_{Q,n} = \frac{\gamma^2 + 2\gamma + 2}{M(\gamma+1)^2} - \frac{1}{\delta(\gamma+1)^2}$ for
  $n < \gamma$ and substitutes these weights into Proposition 2 (`Eq. (54)`) and Theorem 2.
  As with Proposition 1, `proposition2_certainty_equivalence` and
  `proposition2_certainty_equivalence_rayleigh` are proved as certainty-equivalence substitutions
  on the Rayleigh/AWGN expected Gram and error-weight matrices rather than true expectations of
  matrix inverses.
- **Note**: The columns $\mathbf{e}_s - \mathbf{e}_{\gamma+1}$ of the $(\gamma+1) \times \gamma$
  incidence matrix $\mathbf{U}_\theta$ (`caseBIncidenceMat`) are not orthonormal
  ($\mathbf{U}_\theta^T \mathbf{U}_\theta = \mathbf{I}_\gamma + \mathbf{1}\mathbf{1}^T \ne
  \mathbf{I}_\gamma$). The published weight $E_{Q,1}$ disagrees with the true value $1/M$ already
  at $(M, N) = (2, 3)$ ($4/9 \ne 1/2$), becomes strictly negative ($-1/12 < 0$) at $(M, N) =
  (40, 41)$, divides by $\delta = 0$ whenever $M \mid N$ ($1 \le M < N$), causes the published
  scaling-factor MSE formula `mseScaling_2P_caseB_paper` to take negative values, and causes it to
  exceed the 3PCE MSE `mseScaling_3P_caseB` in Theorem 2.
- **Counterexamples**:
  - `caseB_eqWeight_paper_ne_exact` in
    [PhaseIIMSECaseBAsymp.lean](Papers/arxiv_2101_03314/PhaseIIMSECaseBAsymp.lean).
  - `mseScaling_2P_caseB_paper_neg_counterexample`,
    `mseScaling_3P_lt_2P_caseB_paper_counterexample`, and
    `mseScaling_3P_lt_2P_caseB_paper_low_snr_counterexample` in
    [MSEComparison.lean](Papers/arxiv_2101_03314/MSEComparison.lean).
- **Formalization**: Applying the closed-form Moore–Penrose pseudoinverse
  $(L D L^H)^\dagger = L (L^H L)^{-1} D^{-1} (L^H L)^{-1} L^H$
  (`pinv_conjTranspose_mul_diag_mul_self`) gives exact weights $E_{Q,n} = 1/M$ for the
  $(\gamma - 1)M$ Phase II-A elements and $1/\delta$ for the $\delta$ tail elements across all
  $1 \le M < N$ including $M \mid N$ (`expected_error_pinv_S_gram_caseB_rayleigh`), and yields
  the amended Proposition 2 formula `mseScaling_2P_caseB_repaired`
  (`proposition2_certainty_equivalence_rayleigh`), which satisfies
  `mseScaling_2P_caseB_repaired < mseScaling_3P_caseB` for all $1 \le M < N$ and $K \ge 2$
  (`mseScaling_2P_caseB_repaired_lt_3P`).

### 5. Direct-Channel Condition in Theorem 2, Boundary $N = 1$ Equality in Theorem 1, and Intermediate Sign Claim in Appendix E (`Section IV-C`, Theorems 1–2, & `Appendices D–E`)

- **Compiled statements**:
  1. Theorem 1 (line 1400) states that when $M \ge N$, 2PCE has strictly lower
     MSEs than 3PCE for all channels (while Appendix D line 1963 writes $\ge 0$ for the
     direct-channel difference).
  2. Theorem 2 (line 1411) states that 2PCE has lower direct-channel MSE than 3PCE
     when $\gamma < K + 2$; Appendix E derives the condition $K < \gamma + 2$ and also claims that
     the intermediate difference term $B_{k,b}$ in the scaling-factor comparison is strictly
     positive.
- **Discrepancies**:
  1. At $N = 1 \le M$ ($K \ge 2, p > 0$), $\epsilon_{d,\mathrm{3P}} - \epsilon_{d,\mathrm{2P}}^a =
     \frac{M\sigma^2}{p}\big(\frac{1}{2} - \frac{1}{1+1}\big) = 0$, so equality holds rather than
     strict inequality (`mseDirectAll_2P_caseA_eq_3P_of_N_eq_one`); strict inequality holds for all
     $2 \le N \le M$ (`mseDirectAll_2P_caseA_lt_3P`), and non-strict inequality holds for all
     $1 \le N \le M$ (`mseDirectAll_2P_caseA_le_3P`).
  2. The Theorem 2 condition $\gamma < K + 2$ is a transposition of $K < \gamma + 2$ and fails at
     $(M, N, K) = (2, 3, 5)$ ($\gamma = 2 < 7$, yet $\epsilon_{d,\mathrm{3P}} <
     \epsilon_{d,\mathrm{2P}}^b$).
  3. The Appendix E condition $K < \gamma + 2$ matches the exact inequality
     $(K - 1)(N + 1) < N(\gamma + 1)$ only when $M \ge 2$; at $(M, N, K) = (1, 2, 4)$ we have
     $\gamma = 3$ and $K = 4 < 5$, yet $(4 - 1)(2 + 1) = 9 > 8 = 2(3 + 1)$ and
     $\epsilon_{d,\mathrm{3P}} < \epsilon_{d,\mathrm{2P}}^b$.
  4. The intermediate term $B_{k,b}$ in Appendix E can be negative when $N = 2$ and $K \ge 3$ for
     large $\sigma^2$ (e.g., $M = 1, N = 2, K = 5, p = l_1^{\mathrm{UI}} = l^{\mathrm{IB}} = 1,
     \sigma^2 = 10$ gives $B_{k,b} = -4/13 < 0$).
- **Counterexamples & Repairs** (all in
  [MSEComparison.lean](Papers/arxiv_2101_03314/MSEComparison.lean)):
  - Counterexamples: `mseDirectAll_2P_caseA_eq_3P_of_N_eq_one`,
    `mseDirectAll_3P_lt_2P_caseB_counterexample_M2`,
    `mseDirectAll_3P_lt_2P_caseB_counterexample_M1`, `appendixE_Bkb_neg_counterexample`.
  - Adjusted formulations: `mseDirectAll_2P_caseA_le_3P` and `mseDirectAll_2P_caseA_lt_3P` ($N \ge 2$),
    `mseDirectAll_2P_caseB_lt_3P_iff` (exact equivalence $(K - 1)(N + 1) < N(\gamma + 1)$ for all
    $M \ge 1$), `mseDirectAll_2P_caseB_lt_3P_iff_of_two_le` (exact equivalence $K < \gamma + 2$ for
    $2 \le M < N$), and `mseScaling_2P_caseB_repaired_lt_3P` (grouping $A_{k,b} + B_{k,b} > 0$).

### 6. Consistent Right-Hand Sides in Lemma 1 (`Section III-B`, `Lemma 1`, lines 550–552)

- **Compiled statement**: Lemma 1 states that given $\mathbf{W} \in \mathbb{C}^{d_1 \times d_2}$,
  for *any* vector $\mathbf{y} \in \mathbb{C}^{d_1 \times 1}$ a unique solution of
  $\mathbf{W}\mathbf{x} = \mathbf{y}$ exists if and only if $d_1 \ge d_2$ and
  $\mathrm{rank}(\mathbf{W}) = d_2$.
- **Note**: When $d_1 > d_2$, vectors $\mathbf{y} \notin \mathrm{range}(\mathbf{W})$ have
  no solution (`existsUnique_mulVec_forall_iff` shows quantification over all
  $\mathbf{y} \in \mathbb{C}^{d_1}$ holds iff $d_1 = d_2$ and $\mathrm{rank}(\mathbf{W}) = d_2$).
- **Counterexample & Repair** (in
  [TwoPhaseProtocol.lean](Papers/arxiv_2101_03314/TwoPhaseProtocol.lean)):
  `not_forall_existsUnique_mulVec_tall` (witnessed at $d_1 = 2, d_2 = 1$ with $\mathbf{W} =
  [1, 0]^T$ and $\mathbf{y} = [0, 1]^T$) and `existsUnique_mulVec_of_mem_range_iff` (proving the
  equivalence for consistent observations $\mathbf{y} \in \mathrm{range}(\mathbf{W})$, as applied
  to the noiseless measurement vector $\mathbf{y}^{\mathrm{II}} = \sqrt{p}\mathbf{W}^{\mathrm{II}}
  \mathbf{x}^{\mathrm{II}}$).

### 7. Sample-Covariance Normalization and Column Independence (`Appendix A`, `Proposition 3`, lines 1772–1792)

- **Compiled statement**: Proposition 3 omits the $1/n$ sample-average normalization
  from its statement (while the proof rescales by $1/\sqrt{n}$), states that diagonality of the
  expected Gram matrix implies independence of the columns, and writes an exact identity between
  the expected inverse Gram matrix and the inverse expected Gram matrix.
- **Discrepancies**: Diagonality of the expected Gram matrix does not imply independence of the
  columns (witnessed on $2 \times 2$ matrices with zero off-diagonal entries); without
  normalization and independence the expected inverse Gram differs from the inverse expected Gram
  for every sample size $n$; and even with i.i.d. columns, exact equality fails at finite sample
  size ($n = 2$ yields $41/160 \ne 1/5$).
- **Counterexamples & Repairs** (all in
  [MatrixProbabilityLemmas.lean](Papers/arxiv_2101_03314/MatrixProbabilityLemmas.lean)):
  - Counterexamples: `not_indep_cols_of_diag_expected_gram`,
    `expected_gram_inv_ne_inv_expected_gram_dependent`,
    `expected_gram_inv_ne_inv_expected_gram_iid`.
  - Adjusted formulations: `sampleCovMatrix_tendsto_ae` and `ringInverse_sampleCovMatrix_tendsto_ae`
    (almost-sure convergence of normalized sample covariances and `Ring.inverse` under i.i.d.
    square-integrable rows and invertible population covariance).

### 8. Non-Cyclic Three-Factor Trace Order and Auxiliary Matrix Dimension Typo (`Section III-B1`, `Eq. (17)`, line 581; `Appendix A`, `Lemma 5`, line 1857)

- **Compiled statements**:
  1. In `Eq. (17)` (line 581), the ambient dimension of $\boldsymbol{\Sigma}_k$ is printed as
     $\mathbb{C}^{2M \times (N+M)(K-1)}$ instead of $\mathbb{C}^{2M \times 2(K-1)M}$ matching its
     $2 \times 2(K-1)$ block structure of $M \times M$ blocks (`phaseIIAuxMatrixCaseA` in
     [TwoPhaseProtocol.lean](Papers/arxiv_2101_03314/TwoPhaseProtocol.lean)).
  2. In `Lemma 5` (line 1857), the three-matrix trace identity includes the
     non-cyclic reversal $\mathrm{tr}(\mathbf{A}\mathbf{B}\mathbf{C}) =
     \mathrm{tr}(\mathbf{C}\mathbf{B}\mathbf{A})$, which fails for non-commuting matrices
     (`trace_mul_three_ne_rev` in
     [MatrixProbabilityLemmas.lean](Papers/arxiv_2101_03314/MatrixProbabilityLemmas.lean);
     the valid cyclic permutations are proved in `trace_mul_cycle_three` and
     `trace_mul_cycle_three'`).

## Source & Attribution

- **Title**: *Channel Estimation for IRS-aided Multiuser Communications with Reduced Error Propagation*
- **Author(s)**: Yi Wei, Ming-Min Zhao, Min-Jian Zhao, Yunlong Cai
- **Copyright**: Copyright © 2021 Yi Wei, Ming-Min Zhao, Min-Jian Zhao, Yunlong Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03314 (`arXiv:2101.03314v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
