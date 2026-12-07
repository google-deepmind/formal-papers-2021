# Formalization of `arXiv:2110.11418`: SABMIS — Sparse Approximation Based Blind Multi-Image Steganography Scheme

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical framework, algorithms, reconstruction optimization theory,
ADMM convergence analysis, and quantitative evaluation metrics of Rohit Agrawal, Kapil Ahuja,
Marc C. Steinbach, and Thomas Wick, *SABMIS: Sparse Approximation based Blind Multi-Image
Steganography Scheme* (`arXiv:2110.11418`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *SABMIS: Sparse Approximation based Blind Multi-Image Steganography Scheme*
- **Author(s)**: Rohit Agrawal, Kapil Ahuja, Marc C. Steinbach, Thomas Wick
- **Copyright**: Copyright © 2021 Rohit Agrawal, Kapil Ahuja, Marc C. Steinbach, Thomas Wick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11418 (`arXiv:2110.11418`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv-2110.11418.lean`: root re-export module (`Papers.arxiv_2110_11418`).
- `Papers/arxiv-2110.11418/Transforms.lean`: four-way cover sub-sampling and inverse sampling,
  column-wise block partitioning and assembly, orthonormal 1D/2D DCT-II and IDCT (orthogonality,
  invertibility, and Parseval energy conservation), canonical anti-diagonal zig-zag scanning
  bijection, and linear measurement projection.
- `Papers/arxiv-2110.11418/Embedding.lean`: validated `EmbeddingConfig` (including the exact
  experimental configuration `paperExperimentalConfig`), Algorithms 1 and 2 (`embedBlock`,
  `extractBlock`, `embedBlocks`, `extractBlocks`), full end-to-end block and four-channel
  multi-image SABMIS pipelines, exact lossless low-frequency recovery, high-frequency
  measurement-residual error bounds, Section 3.4 wrong-key sensitivity, and parameter-bound
  counterexamples.
- `Papers/arxiv-2110.11418/Optimization.lean`: equality-constrained overdetermined
  $\ell_1$-minimization (Equation (4b)), overdetermined infeasibility theorem and concrete SABMIS
  counterexample, unnormalized LASSO relaxation bridged to
  `PaperLib.Statistics.HighDimensional.SparseRegression`, global existence, and full-column-rank
  uniqueness.
- `Papers/arxiv-2110.11418/ADMM.lean`: Boyd's scaled-form ADMM iteration for LASSO built on
  `PaperLib.Statistics.HighDimensional.SoftThresholding`, proving SPD invertibility of
  $\Phi^\top \Phi + \rho I$, fixed-point ↔ global LASSO minimizer equivalence, Boyd's one-step
  Lyapunov descent inequality, telescoping $O(1/K)$ residual summability, primal/dual/prediction
  residual convergence, objective convergence, and strong iterate convergence for full-column-rank
  $\Phi$.
- `Papers/arxiv-2110.11418/Metrics.lean`: embedding capacity (Equation (8)), MSE and PSNR
  (Equations (9)–(10)), SSIM and MSSIM (Equations (11)–(12)), NCC (Equation (13)), Shannon image
  entropy (Equation (14)) via `Cslib.Probability.PMF.entropy`, and NAE (Equation (15)).

## Correspondence with the Source Paper (`arXiv:2110.11418`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_11418` |
| :--- | :--- |
| §2.1 Eqs. (1a)–(1d) (`eq:sampling`–`eq:sampling_eq4`, L208–213) & §2.2/§2.3 inverse sampling | `subsample`, `inverseSubsample`, `subsample_zero`–`subsample_three`, `inverseSubsample_subsample`, `subsample_inverseSubsample`, `subsampleLinearEquiv`, `subsample_sum`, `subsample_sub_sum_sq` |
| §2.1–2.3 Block partitioning & column-wise assembly (L225, L255, L357, L360, L430) | `blockIndexEquiv`, `blockPartition`, `blockAssemble`, `blockAssemble_blockPartition`, `blockPartition_blockAssemble`, `blockLinearEquiv`, `blockPartition_sum`, `cover_subimage_block_count` |
| §2.1 Eq. (2), §2.2 Eq. (5), §2.3 Eq. (6) — 2D DCT & IDCT (L227–232, L351–356, L362–366) | `dctWeight`, `dctMatrix`, `dctMatrix_mul_transpose`, `transpose_mul_dctMatrix`, `dct2D`, `idct2D`, `idct2D_dct2D`, `dct2D_idct2D`, `dct2D_sum_sq`, `dct2D_sub_sum_sq` |
| §2.1 Zig-zag scanning order (Fig. 2, L233, L255, L351, L368) | `zigZagKey`, `zigZagKey_injective`, `zigZagEquiv`, `zigZagEquiv_strictMono`, `zigZagEquiv_zero`, `zigZagVec`, `invZigZagVec`, `invZigZagVec_zigZagVec`, `zigZagVec_invZigZagVec`, `zigZagVec_sum_sq` |
| §2.1 Eq. (3) & §2.3 Eq. (7) — Split & linear measurements (L235–244, L368–377) | `splitVecLeft`, `splitVecRight`, `concatVec`, `projectMeasurements`, `IsColNormalized`, `projectMeasurements_injective` |
| §2.1 Algorithm 1 (`alg:Embedding rule SABMIS`, L267–322) & §2.3 Algorithm 2 (`alg:Extraction rule SABMIS`, L381–427) | `EmbeddingConfig`, `paperExperimentalConfig`, `embedBlock`, `extractBlock`, `embedBlocks`, `extractBlocks`, `embedBlock_untouched_low_u`, `extractBlock_embedBlock`, `extractBlocks_embedBlocks` |
| §2.1–2.3 End-to-end block & four-channel SABMIS pipeline (L200–432) | `sabmisModifiedMeasurements`, `sabmisReconstructBlock`, `sabmisExtractCoeffs`, `sabmisExtractBlock`, `sabmisPipeline_low_freq_exact`, `sabmisPipeline_high_freq_error_eq`, `sabmisPipeline_high_freq_error_le`, `sabmisPipeline_exact_of_feasible`, `sabmisEmbedMultiImage`, `sabmisExtractMultiImageCoeffs`, `sabmisMultiImage_channel_low_freq_exact`, `sabmis_embedding_nonvacuity_witness` |
| §2.2 Eq. (4b) (`eq:stego reconstruction SABMIS_eq2`, L335–338) | `IsL1ConstrainedMinimizer`, `exists_l1ConstrainedMinimizer_of_feasible`, `isL1ConstrainedMinimizer_unique_of_injective`, `exists_infeasible_of_overdetermined`, `sabmis_eq4b_infeasible_witness` |
| §2.2 LASSO relaxation & ADMM solver (L349, L521) | `unnormalizedLassoObj`, `IsUnnormalizedLassoMinimizer`, `isUnnormalizedLassoMinimizer_iff_paperLib`, `exists_unnormalizedLassoMinimizer`, `unique_unnormalizedLassoMinimizer_of_injective`, `admmSystemMatrix`, `isUnit_admmSystemMatrix_det`, `vecSoftThreshold`, `ADMMState`, `admmStep`, `admmIter`, `admm_fixedPoint_iff_lassoMinimizer`, `exists_admm_fixedPoint_of_lassoMinimizer`, `admm_lyapunov_descent`, `admm_residual_sum_le`, `admm_primal_residual_tendsto_zero`, `admm_dual_residual_tendsto_zero`, `admm_mulVec_residual_tendsto_zero`, `admm_lassoObj_tendsto`, `admm_tendsto_of_injective` |
| §3.1 Embedding Capacity Eq. (8) (L525–532) | `embeddingCapacity`, `embeddingCapacity_half_size_eight_bit`, `embeddingCapacity_sabmis_values`, `embeddingCapacity_mono` |
| §3.2.1 MSE & PSNR Eqs. (9)–(10) (L596–612) | `imageMSE`, `imagePSNR`, `imageMSE_nonneg`, `imageMSE_symm`, `imageMSE_eq_zero_iff`, `imageMSE_eq_avg_subsample`, `imageMSE_dct2D_eq`, `imagePSNR_symm`, `imagePSNR_strictAnti_mse` |
| §3.2.2 MSSIM & SSIM Eqs. (11)–(12) (L635–652) | `weightedMean`, `weightedVar`, `weightedCov`, `ssim`, `mssim`, `ssim_symm`, `ssim_self`, `ssim_le_one`, `ssim_gt_neg_one`, `ssim_nonneg_of_cov_ge`, `ssim_eq_one_iff`, `mssim_le_one`, `mssim_eq_one_iff`, `ssim_negative_grayscale_counterexample` |
| §3.2.2 NCC Eq. (13) (L654–663) | `imageNCC`, `imageNCC_self`, `imageNCC_zero_right`, `imageNCC_eq_zero_of_orthogonal`, `imageNCC_nonneg` |
| §3.2.2 Shannon Image Entropy Eq. (14) (L665–676) | `imageHistogramPMF`, `imageHistogramPMF_toReal`, `imageEntropy`, `imageEntropy_eq_sum`, `imageEntropy_nonneg`, `imageEntropy_le_eight`, `imageEntropy_const`, `imageEntropy_reindex` |
| §3.2.2 NAE Eq. (15) (L678–686) | `imageNAE`, `imageNAE_nonneg`, `imageNAE_eq_zero_iff`, `imageNAE_le_one_of_le_two_mul`, `imageNAE_gt_one_grayscale_counterexample` |
| §3.4 Security & wrong-key distortion (L775–786) | `extractBlock_wrong_scales`, `paperWrongKeyConfig`, `wrong_c_cover_interference` |

## Upstream Declarations Reused

- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_apply`,
  `uniformOfFintype_map_equiv` (`Cslib.Probability.PMF`).
- **`CslibFrontier`**: `Cslib.Probability.PMF.entropy`, `entropy_eq_sum_surprisal`,
  `entropy_nonneg`, `entropy_le_log_card`, `entropy_pure`, `surprisal`
  (`CslibFrontier.Probability.Entropy`).
- **`PaperLib`**: `Matrix.vecL1Norm`, `Matrix.vecL2NormSq`, `Matrix.lassoObjective`,
  `Matrix.IsLassoMinimizer` (`PaperLib.Statistics.HighDimensional.SparseRegression`);
  `Real.softThreshold`, `Real.proximal_gap_softThreshold`
  (`PaperLib.Statistics.HighDimensional.SoftThresholding`).

## Formalization Notes

During formalization of the compiled source (`main.tex`,
`arXiv:2110.11418`), we recorded the following statement precisions and discrepancies, each
accompanied by a compiling counterexample and sharp repair under standard Lean axioms:

1. **Parameter and index bounds in Algorithms 1 and 2 (`main.tex:259`, `main.tex:289–316`, `main.tex:402–421`, `arXiv:2110.11418`)**:
   - Section 2.1 (L259) states only `p₄ < p₁ + p₃` for the embedding vector lengths. Because the
     third loop of Algorithm 1 writes up to 1-based index `p₁ + 2 p₄ - c`, staying within
     `Fin (p₁ + p₃)` requires the sharper bound `2 * p₄ - c ≤ p₃`, while avoiding read/write
     overlap and index underflow in the first two rules requires `1 ≤ c ≤ p₄` and `2 * c + 1 ≤ p₁`.
     Witnesses: `Papers.arxiv_2110_11418.embed_extract_c_zero_counterexample` (showing `c = 0`
     forces Algorithm 2 to output `0` for any `t(1) ≠ 0`) and
     `Papers.arxiv_2110_11418.paper_p4_bound_insufficient_counterexample`. The paper's
     experimental parameters (`p₁ = 32, p₃ = 1600, p₄ = 32, c = 6`) satisfy all sharpened bounds
     (`paperExperimentalConfig`).
   - In multi-block embedding/extraction (`main.tex:289`, `main.tex:402`), the outer loop runs up
     to `r² / (4 b²)` while `t_{\hat{i}}` is defined only for `1 ≤ \hat{i} ≤ m² / l² ≤ r² / (4 b²)`.
     Our `embedBlocks` and `extractBlocks` restrict embedding/extraction to the `m² / l²` secret
     blocks and preserve excess cover blocks (coinciding with the paper when `m² / l² = r² / (4 b²)`,
     as in `m = 512, l = 8, r = 1024, b = 8`). Similarly, partitioning `(r/2) × (r/2)` sub-images
     into `b × b` blocks requires `2 * b ∣ r` (`cover_subimage_block_count`).
2. **Overdetermined infeasibility of Equation (4b) and necessity of LASSO (`main.tex:335–338`, `main.tex:349`, `arXiv:2110.11418`)**:
   - In the oversampled regime `p₃ > p₂` (Section 2.1 L244), `range Φ` is a proper subspace of
     `ℝ^{p₃}` (`Papers.arxiv_2110_11418.exists_infeasible_of_overdetermined`), and modifying
     `y_v` via Algorithm 1 can move `y'_v` outside `range Φ` even for column-normalized
     full-column-rank `Φ` at the paper's exact dimensions (`p₁ = p₂ = 32, p₃ = 1600, p₄ = 32, c = 6`),
     leaving Equation (4b)'s equality constraint `Φ s'_{i,v} = y'_{i,v}` with empty feasible set
     (`Papers.arxiv_2110_11418.sabmis_eq4b_infeasible_witness`).
   - Passing to the unconstrained LASSO formulation solved via ADMM (Section 2.2 L349) always
     admits a global minimizer for every `λ > 0` (`exists_unnormalizedLassoMinimizer`), which is
     unique with strong ADMM iterate convergence when `Φ` has full column rank
     (`admm_tendsto_of_injective`). Moreover, regardless of the `v`-part reconstruction residual,
     the first `c` secret DCT coefficients are recovered with zero error
     (`sabmisPipeline_low_freq_exact`), while the remaining `p₄ - c` coefficients incur error
     bounded by `2 ε / |γ|` (`sabmisPipeline_high_freq_error_le`).
3. **SSIM and MSSIM lower bound (`main.tex:650–651`, `arXiv:2110.11418`)**:
   - Line 651 states that MSSIM lies between `0` and `1`. However, negatively correlated grayscale
     windows with pixel values in `[0, 255]` and the paper's exact constants
     `C₁ = (0.01 * 255)²` and `C₂ = (0.03 * 255)²` achieve strictly negative SSIM and MSSIM values
     (`Papers.arxiv_2110_11418.ssim_negative_grayscale_counterexample`).
   - The sharp universal bounds for nonnegative means and `C₁, C₂ > 0` are `-1 < SSIM(x, y) ≤ 1`
     (`ssim_gt_neg_one`, `ssim_le_one`), with `SSIM(x, y) = 1 ↔ x = y` for strictly positive
     weights (`ssim_eq_one_iff`) and `0 ≤ SSIM(x, y)` whenever `σ_xy ≥ -C₂ / 2`
     (`ssim_nonneg_of_cov_ge`).
4. **NAE upper bound (`main.tex:685`, `arXiv:2110.11418`)**:
   - Line 685 states that NAE takes values in `[0, 1]`. For valid `[0, 255]` grayscale images with
     positive total cover intensity (e.g. `CI ≡ 1` and `SI ≡ 255`), `NAE(CI, SI) = 254 > 1`
     (`Papers.arxiv_2110_11418.imageNAE_gt_one_grayscale_counterexample`).
   - Under the sharp pointwise hypothesis `0 ≤ SI(i, j) ≤ 2 * CI(i, j)`, NAE is guaranteed to lie
     in `[0, 1]` (`imageNAE_le_one_of_le_two_mul`).
5. **Scope of experimental evaluations (Section 3, Tables 4–5, Figures 1–9)**:
   - The numerical MATLAB benchmarks on USC-SIPI grayscale image datasets (Tables 4–5 and
     Figures 1–9) are empirical experiments rather than mathematical theorems; all underlying
     mathematical definitions, capacity calculations, and analytical metric properties are formally
     proved.
