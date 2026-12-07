# Formalization of arXiv:2105.01170v1 — *Structured Matrix Approximations via Tensor Decompositions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Misha E. Kilmer and Arvind K. Saibaba, *Structured Matrix Approximations via Tensor Decompositions* ([arXiv:2105.01170v1](https://arxiv.org/abs/2105.01170v1); DOI: https://doi.org/10.1137/21m1418290)
- **Source**: `bHank2.tex` (`arXiv:2105.01170v1`)
- **Module namespace**: `Papers.arxiv_2105_01170` (`Papers/arxiv_2105_01170/`)
- **Upstream `PaperLib` modules used**:
  - `PaperLib.LinearAlgebra.TensorProduct.PatternKronecker`
  - `PaperLib.LinearAlgebra.TensorProduct.TuckerOperator`
  - `PaperLib.LinearAlgebra.TensorProduct.Rank`
  - `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`
  - `PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals`
  - `PaperLib.NumericalAnalysis.ModelReduction.WeightedProj`
  - `PaperLib.LinearAlgebra.TensorProduct.TensorTrain`
  - `PaperLib.LinearAlgebra.ShiftMatrix.Basic`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled theorem, lemma, corollary, and example in `bHank2.tex` is proved; seven minor formula/prose typos in `arXiv:2105.01170v1` (including an obvious missing-"not" prose typo in Section 5.1, with zero omitted downstream results) are documented with compiling Lean 4 witnesses and repairs under `## Formalization Notes`.

## Source & Attribution

- **Title**: *Structured Matrix Approximations via Tensor Decompositions*
- **Author(s)**: Misha E. Kilmer, Arvind K. Saibaba
- **Copyright**: Copyright © 2021 Misha E. Kilmer, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01170v1 (`arXiv:2105.01170v1`; published DOI: https://doi.org/10.1137/21m1418290)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Reusable Pattern Calculus & Lateral-Slice Isometries (`PaperLib.LinearAlgebra.TensorProduct.PatternKronecker`)**:
   - Reuses `Matrix.IsFrobOrthonormal`, `Matrix.normIndicator`, `Matrix.patternKronSum`, `Matrix.patternScalarSum`, multi-mode Kronecker Frobenius inner-product/norm multiplicativity (`Matrix.frobenius_inner_modeKronOp`, `Matrix.frobenius_norm_modeKronOp`), multilevel lifting `Matrix.IsFrobOrthonormal.modeKronOp`, exact contraction recovery via `Matrix.kroneckerRightContract`, Pythagorean least-squares residual decompositions, and order-`3` / order-`(L + 2)` lateral-slice bijections (`Matrix.sliceTensor3`, `Matrix.lateralSlice3`, `Matrix.multiSliceDims`, `Matrix.multiSliceTensor`, `Matrix.multiLateralSlice`).
2. **Invertible Matrix-to-Tensor Mapping & Exact Frobenius Error Equivalence (`Basic.lean`)**:
   - Formalizes Sections 2–3 inside `namespace Papers.arxiv_2105_01170`: order-`3` slices, `twist3`/`squeeze3`, Kolda–Bader unfoldings and mode products, column-major `vecColMajor`/`reshapeColMajor`, CP (`cp3Eval`), Tucker-3 (`tucker3Eval`, `tucker3Core`, `idCore3`), weighted disjoint-block synthesis `structWeighted`, structured pattern families (`blockDiagPattern`, `bandedBlockPairs`, `symmBandedBlockPairs`, `tridiagPattern`, `toeplitzPattern`, `symmToeplitzPattern`), Lemma 3.4 (`frobenius_norm_sub_tensorToMat`), and its unconditional Pythagorean generalization (`frobenius_norm_sq_sub_tensorToMat_general`).
3. **Structure-Preserving Kronecker Sums & Definiteness-Preserving Block Factorizations (`KroneckerApprox.lean`, `BlockFactorization.lean`)**:
   - Proves Theorem 4.1 (`tensorToMat_cp3Eval`), Corollary 4.2 (`tensorToMat_cp3Eval_of_eq_mul_transpose`, generalized to arbitrary inner dimension), entrywise nonnegativity preservation, and Theorem 4.3 (`tensorToMat_tucker3Eval`), together with Toeplitz, banded, and symmetric inheritance of all outer Kronecker factors.
   - Proves thin-QR CP and Tucker block-structured factorizations, mode-1/mode-3 unfolding column-space equality under transpose closure, two-sided SPSD preservation (`posSemidef_symmTwoSidedApprox`), diagonal-block SPD inheritance (`posDef_diagBlock_of_posDef`), Cholesky-preconditioned SPD preservation (`posDef_spdApprox`, `posDef_spdApprox_cholesky` via `TauCeti.cholesky`), and `T₀⁻¹`-self-adjoint projector properties (`spdApprox_eq_weightedProj`, `qInner_inv_weightedProj`).
4. **ERA System Identification, Space-Time Covariance & SuiteSparse Mode-2 Compression (`Applications.lean`)**:
   - Formalizes discrete-time LTI Markov parameters, block-Hankel observability/controllability factorization, Moore–Penrose pseudoinverse similarity recovery (`era_similarity_recovery`), `TuckerRandERA` and `TERA` connections, stationary isotropic space-time covariance SPSD/nugget-SPD compression and trace formulas (`trace_spaceTimeCovMat_of_diag_one`, `trace_symmTwoSidedApprox_spaceTimeCovMat`), and double-tridiagonal inheritance in mode-2 SuiteSparse compression (`isBanded_mode2Approx_tridiagPattern`).
5. **Multilevel Order-`(L + 2)` Generalization, BTTB & 3D Weighted PSF Blurring (`Multilevel.lean`, `MultilevelApps.lean`)**:
   - `Multilevel.lean` proves multilevel inversion and Lemma 7.2 (`frobenius_norm_sub_multiTensorToMat`), mode-`(L + 2)` unfolding (`multiModeLastUnfold_multiTuckerEval`), multilevel Tucker Kronecker-sum decomposition (`multiTensorToMat_multiTuckerEval`), and rank bounds (`rank_multiTensorToMat_multiTuckerEval_le_left`, `rank_multiTensorToMat_multiTuckerEval_le_right`).
   - `MultilevelApps.lean` proves scalar-block specializations, Kamm–Nagy BTTB expansion (`bttb_tucker_expansion`), and the Nagy–Kilmer 3D weighted PSF blurring operator with exact 5th-order Frobenius error equivalence (`weightedPSF3D`, `blurringMat3D`, `blurringMat3D_apply_of_abs_le`, `blurringMat3D_apply_of_lt`, `frobenius_norm_blurringMat3D_sub`, `blurringMat3D_tucker_expansion`).

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2105.01170v1`) | Primary Lean Module(s) | Key Declarations (`Papers.arxiv_2105_01170.*`) |
| :--- | :--- | :--- |
| Sec. 2.1–2.2 (Slices, unfoldings, Kronecker–vec) | `Basic.lean` | `twist3`, `squeeze3`, `mode1Unfold3`, `mode2Unfold3`, `mode3Unfold3`, `vecColMajor_mul_mul_transpose` |
| Sec. 2.3–2.4 (CP & Tucker decompositions) | `Basic.lean` | `cp3Eval`, `lateralSlice3_cp3Eval`, `tucker3Eval`, `mode3Unfold3_tucker3Eval`, `lateralSlice3_tucker3Eval`, `tucker3Core` |
| Sec. 3 (Ex. 3.1–3.3, Lemma 3.4) | `Basic.lean` | `structWeighted`, `blockDiagPattern`, `tridiagPattern`, `toeplitzPattern`, `symmToeplitzPattern`, `matToTensor`, `tensorToMat`, `frobenius_norm_sub_tensorToMat` |
| Sec. 4.1 (Thm. 4.1, Cor. 4.2, Remark 4) | `KroneckerApprox.lean` | `tensorToMat_cp3Eval`, `tensorToMat_cp3Eval_of_eq_mul_transpose`, `tensorToMat_cp3Eval_eq_sum_vecMulVec`, `tensorToMat_cp3Eval_nonneg` |
| Sec. 4.2 (Thm. 4.3, CP-as-Tucker) | `KroneckerApprox.lean` | `tensorToMat_tucker3Eval`, `tensorToMat_tucker3Eval_idCore3`, `isToeplitz_patternScalarSum_toeplitzPattern` |
| Sec. 5 (Thm. 5.1, Eq. (10), Eq. (11)) | `BlockFactorization.lean` | `tensorToMat_cp3Eval_eq_of_eq_mul`, `exists_block_cp_factorization`, `tensorToMat_tucker3Eval_block` |
| Sec. 5.1 (Preserving positive semidefiniteness) | `BlockFactorization.lean` | `range_mulVecLin_mode1Unfold3_matToTensor_eq_mode3Unfold3`, `symmTwoSidedApprox`, `posSemidef_symmTwoSidedApprox`, `isSymm_symmThreeModeApprox` |
| Sec. 5.2 (Preserving positive definiteness, Thm. 5.2) | `BlockFactorization.lean` | `posDef_diagBlock_of_posDef`, `spdApprox`, `posDef_spdApprox`, `posDef_spdApprox_cholesky`, `spdApprox_eq_weightedProj`, `qInner_inv_weightedProj` |
| Sec. 6.1 (ERA, TuckerRandERA, TERA) | `Applications.lean` | `eraHankelMat_eq_obs_mul_ctrl`, `era_similarity_recovery`, `hankelPattern`, `tensorToMat_tucker3Eval_hankelPattern`, `structWeighted_tucker3Eval_teraCore` |
| Sec. 6.2 (Space-time covariance matrices) | `Applications.lean` | `spaceTimeCovMat`, `posSemidef_symmTwoSidedApprox_spaceTimeCovMat`, `posDef_symmTwoSidedApprox_spaceTimeCovMat_add_nugget`, `trace_symmTwoSidedApprox_spaceTimeCovMat` |
| Sec. 6.3 (Block-tridiagonal / SuiteSparse matrices) | `Applications.lean` | `mode2Approx`, `mode2Approx_eq_sum_kronecker`, `isBanded_mode2Approx_tridiagPattern` |
| Sec. 7.1–7.4 (Multilevel framework, Lemma 7.2) | `Multilevel.lean` | `multiMatToTensor`, `multiTensorToMat`, `frobenius_norm_sub_multiTensorToMat`, `multiModeLastUnfold_multiTuckerEval`, `multiTensorToMat_multiTuckerEval`, `rank_multiTensorToMat_multiTuckerEval_le_left` |
| Sec. 7.5 (BTTB & 3D weighted PSF) | `MultilevelApps.lean` | `bttbPattern`, `bttb_tucker_expansion`, `weightedPSF3D`, `blurringMat3D`, `blurringMat3D_apply_of_abs_le`, `blurringMat3D_apply_of_lt`, `frobenius_norm_blurringMat3D_sub`, `blurringMat3D_tucker_expansion` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2105_01170/Basic.lean` | 1,392 |
| `Papers/arxiv_2105_01170/KroneckerApprox.lean` | 762 |
| `Papers/arxiv_2105_01170/BlockFactorization.lean` | 1,294 |
| `Papers/arxiv_2105_01170/Applications.lean` | 1,360 |
| `Papers/arxiv_2105_01170/Multilevel.lean` | 803 |
| `Papers/arxiv_2105_01170/MultilevelApps.lean` | 750 |
| **Total** | **6,361** |

## Formalization Notes

Seven minor mathematical typos and omissions in `bHank2.tex` (`arXiv:2105.01170v1`) are documented below together with compiling standard-Lean-axioms witnesses and sharp repaired theorems in `Papers.arxiv_2105_01170`:

1. **Block-banded subblock cardinality uses `m` instead of `ℓ` (Example 3.2, `bHank2.tex:411–412`, `arXiv:2105.01170v1`)**:
   - For an $\ell \times \ell$ block-banded matrix of $m \times n$ blocks with block semibandwidth $b < \ell$, the preprint writes $p = m(2b + 1) - b(b + 1)$ (block-nonsymmetric) and $p = m(b + 1) - b(b + 1)/2$ (block-symmetric), substituting the inner row size $m$ for the outer block count $\ell$ (despite writing $p = 3\ell - 2$ and $p = 2\ell - 1$ for $b = 1$ in the previous sentence). At $\ell = 3, b = 1, m = 2$, there are $7$ active blocks whereas $m(2b + 1) - b(b + 1) = 4$.
   - Counterexample (`Basic.lean`): `Papers.arxiv_2105_01170.card_bandedBlockPairs_erratum_witness`.
   - Repaired theorems (`Basic.lean`): `Papers.arxiv_2105_01170.card_bandedBlockPairs`, `Papers.arxiv_2105_01170.card_symmBandedBlockPairs`, `Papers.arxiv_2105_01170.card_bandedBlockPairs_one`, `Papers.arxiv_2105_01170.card_symmBandedBlockPairs_one`.
2. **Missing exponent `2` on the second upper-shift matrix in block-Toeplitz patterns (Example 3.3, `bHank2.tex:428`, `arXiv:2105.01170v1`)**:
   - The second upper-diagonal matrix in $\mathcal{E}$ is printed as $\frac{1}{\sqrt{\ell - 2}}\mathbf{E}_u$ instead of $\frac{1}{\sqrt{\ell - 2}}\mathbf{E}_u^2$. At $\ell = 3$, $\mathbf{E}_u$ has two nonzero entries so $\bigl\|\frac{1}{\sqrt{3 - 2}}\mathbf{E}_u\bigr\|_F^2 = 2 \ne 1$, violating Frobenius orthonormality.
   - Counterexample (`Basic.lean`): `Papers.arxiv_2105_01170.not_isFrobOrthonormal_unrepaired_toeplitzPattern_three`.
   - Repaired declarations (`Basic.lean`): `Papers.arxiv_2105_01170.toeplitzPattern`, `Papers.arxiv_2105_01170.isFrobOrthonormal_toeplitzPattern`, `Papers.arxiv_2105_01170.isToeplitz_toeplitzPattern`, `Papers.arxiv_2105_01170.toeplitzPattern_three_witness`.
3. **Upper summation limit `ℓ` instead of `r₂` in block-structured Tucker formula (Section 5, Eq. (11), `bHank2.tex:746`, `arXiv:2105.01170v1`)**:
   - Equation (11) writes $\sum_{j=1}^{\ell} v_{kj}\,\mathrm{sq}(\mathcal{G}_{:,j,:})$ using the outer block count $\ell$ instead of the mode-2 Tucker rank $r_2$ (as in Eq. (4) and Eq. (9)). When $\ell < r_2$ (e.g., $\ell = 2 < 3 = r_2$ on `toeplitzPattern 2`), truncating at $\ell$ omits nonzero terms.
   - Counterexample (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.block_tucker_sum_limit_erratum_witness`.
   - Repaired theorems (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.tensorToMat_tucker3Eval_block`, `Papers.arxiv_2105_01170.tensorToMat_tucker3Eval_block_and_isOrthonormalCols`.
4. **Missing *"not"* in Section 5.1 prose sentence on three-mode symmetric Tucker compression (Section 5.1, `bHank2.tex:763`, `arXiv:2105.01170v1`)**:
   - The prose sentence at `bHank2.tex:763` writes *"The resulting approximation $\mathcal{M}_{\mathcal{E}}[\mathcal{T}]$ is symmetric but does preserve definiteness (if present in the original block matrix)"*—an obvious missing-*"not"* prose typo after *"but"*. Projecting across mode $2$ with an orthonormal-column $\mathbf{V}$ can introduce negative diagonal entries even when $\mathbf{A} \succ 0$ (e.g., $\mathbf{A} = \mathrm{diag}(4\mathbf{I}_2, \mathbf{I}_2)$, $\mathbf{U} = (1, 0)^\top$, $\mathbf{V} = (3/5, -4/5)^\top$ yields $((1, 0), (1, 0))$ entry $-32/25 < 0$). Zero downstream results depend on this prose sentence. In the formalization, symmetry of three-mode compression (`isSymm_symmThreeModeApprox`) holds when every pattern matrix $\mathbf{E}_k$ is symmetric, and SPSD preservation of two-mode compression (`posSemidef_symmTwoSidedApprox`) holds when $\mathcal{E}$ is Frobenius-orthonormal and $\mathbf{A}$ lies in the pattern subspace.
   - Witness (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.symmThreeModeApprox_not_posSemidef_erratum_witness`.
   - Affirmative results (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.isSymm_symmThreeModeApprox`, `Papers.arxiv_2105_01170.posSemidef_symmTwoSidedApprox`.
5. **Transpose order on right projector factor in rearranged SPD formula (Section 5.2, `bHank2.tex:797`, `arXiv:2105.01170v1`)**:
   - Expanding $(\mathbf{I} \otimes \mathbf{L})(\mathbf{I} + (\mathbf{I} \otimes \mathbf{P})\mathbf{A}(\mathbf{I} \otimes \mathbf{P}))(\mathbf{I} \otimes \mathbf{L}^\top)$ with $\mathbf{A}_k = \mathbf{L}^{-1}\mathbf{T}_k\mathbf{L}^{-\top}$ produces right factor $\mathbf{I} \otimes \mathbf{L}^{-\top}\mathbf{P}\mathbf{L}^\top = \mathbf{I} \otimes (\mathbf{L}\mathbf{P}\mathbf{L}^{-1})^\top$, whereas `bHank2.tex:797` prints $\mathbf{I} \otimes \mathbf{L}^\top\mathbf{P}\mathbf{L}^{-\top}$, which breaks symmetry and disagrees with $\widehat{\mathbf{T}}$.
   - Counterexample (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.spdApprox_unrepaired_right_factor_erratum_witness`.
   - Repaired theorems (`BlockFactorization.lean`): `Papers.arxiv_2105_01170.spdApprox_eq_weightedProj`, `Papers.arxiv_2105_01170.mul_self_weightedProj`, `Papers.arxiv_2105_01170.qInner_inv_weightedProj`, `Papers.arxiv_2105_01170.qInner_inv_weightedProj_compl`.
6. **ERA observability/controllability rank, anti-diagonal endpoint `k = 2s - 1`, and Hankel scaling `1 / √ηₖ` (Section 6.1, `bHank2.tex:836, 849, 850`, `arXiv:2105.01170v1`)**:
   - Line 836 writes that $\mathbf{O}_s \in \mathbb{R}^{(ms)\times d}$ and $\mathbf{C}_s \in \mathbb{R}^{d\times(ns)}$ *"both have rank $n$"* (input dimension) instead of $d$ (state dimension); line 849 writes $s < k < 2s - 1$, omitting the endpoint $k = 2s - 1$ ($\eta_{2s-1} = 1$); and line 850 sets nonzero entries of $\mathbf{E}_k$ to $\sqrt{\eta_k}$ instead of $1/\sqrt{\eta_k}$, breaking unit Frobenius norm and Hankel reconstruction.
   - Counterexamples (`Applications.lean`): `Papers.arxiv_2105_01170.era_recovery_and_rank_erratum_witness`, `Papers.arxiv_2105_01170.hankelAntiDiagPairs_last_erratum_witness`, `Papers.arxiv_2105_01170.hankelPattern_unrepaired_scale_erratum_witness`.
   - Repaired theorems (`Applications.lean`): `Papers.arxiv_2105_01170.rank_eraHankelMat_eq`, `Papers.arxiv_2105_01170.era_similarity_recovery`, `Papers.arxiv_2105_01170.card_hankelAntiDiagPairs`, `Papers.arxiv_2105_01170.card_hankelAntiDiagPairs_last`, `Papers.arxiv_2105_01170.hankelPattern`, `Papers.arxiv_2105_01170.isFrobOrthonormal_hankelPattern`, `Papers.arxiv_2105_01170.eraHankelMat_eq_structWeighted`.
7. **Commented-out multilevel repetition weights and one-sided counts in Example 7.1 (Section 7.2, `bHank2.tex:1038, 1044–1045`, `arXiv:2105.01170v1`)**:
   - In `bHank2.tex:1044–1045`, `%\left( \prod_{k=1}^{L}\eta_{i_k} \right)^{1/2}` is commented out, leaving $\mathcal{X}_{:,i_1,\dots,i_L,:} = \mathrm{twist}(\mathbf{A}^{(i_1,\dots,i_L)})$ unweighted contrary to lines 1033, 1056, and 1122. In Example 7.1 (`bHank2.tex:1038`), the $4 \times 4$ symmetric block-pentadiagonal Toeplitz level-1 pattern lists one-sided off-diagonal counts $\eta_1^{(1)} = 4, \eta_2^{(1)} = 3, \eta_3^{(1)} = 2$ instead of the full two-sided support cardinalities $4, 6, 4$.
   - Counterexamples (`MultilevelApps.lean`): `Papers.arxiv_2105_01170.unweighted_multiMatToTensor_erratum_witness`, `Papers.arxiv_2105_01170.symmPentadiagToeplitz_four_erratum_witness`.
   - Repaired theorems (`Multilevel.lean`): `Papers.arxiv_2105_01170.multiLateralSlice_multiMatToTensor_multiStructWeighted`, `Papers.arxiv_2105_01170.multiTensorToMat_multiMatToTensor_multiStructWeighted`, `Papers.arxiv_2105_01170.frobenius_norm_sub_multiTensorToMat`.

Additionally, three harmless notation slips in the preprint text are clarified in the corresponding modules:
- Post-Corollary 4.2 discussion in Section 4.1 (`bHank2.tex:601`) and proof of Theorem 4.3 (`bHank2.tex:624, 629`): bound-variable collision $j = 1$ in $\mathrm{struct}(\mathbf{F}_{:,j})_{j=1}^p$ (`bHank2.tex:601`), swapped $\mathbf{U} \leftrightarrow \mathbf{W}$ in the mode-3 unfolding display (`bHank2.tex:624`), and duplicated $\mathrm{struct}(v_{kj})_{k=1}^p$ inside the inner sum (`bHank2.tex:629`); the theorem statement Eq. (9) itself is exact (`Papers.arxiv_2105_01170.tensorToMat_tucker3Eval`).
- Core tensor definitions (`bHank2.tex:756, 762, 776, 858`): writes $\mathcal{G} = \mathcal{T} \times_1 \mathbf{U}^\top \dots$ instead of $\mathcal{G} = \mathcal{X} \times_1 \mathbf{U}^\top \dots$ (which agree when factors have orthonormal columns, by `Papers.arxiv_2105_01170.tucker3Core_tucker3Eval_of_isOrthonormalCols`); formalized directly from $\mathcal{X}$.
- Dimension symbol switch $K \leftrightarrow N$ in Section 7.5 (`bHank2.tex:1109–1120`): formalized uniformly with $K = 2b + 1$ in `Papers.arxiv_2105_01170.weightedPSF3D` and `Papers.arxiv_2105_01170.blurringMat3D`.
