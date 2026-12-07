# Lagrange--Chebyshev Interpolation for Image Resizing (`arXiv:2109.03779`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, trigonometric basis expansions, matrix
factorizations, image quality metrics, and odd-scale downscaling error estimates from Donatella
Occorsio, Giuliana Ramella, and Woula Themistoclakis, *"Lagrange--Chebyshev Interpolation for image
resizing"* (`arXiv:2109.03779`).

## Source & Attribution

- **Title**: *Lagrange-Chebyshev Interpolation for image resizing*
- **Author(s)**: Donatella Occorsio, Giuliana Ramella, Woula Themistoclakis
- **Copyright**: Copyright © 2021 Donatella Occorsio, Giuliana Ramella, Woula Themistoclakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03779 (`arXiv:2109.03779v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered Content**: All formal mathematical definitions, algebraic and trigonometric identities,
  matrix factorizations, quality metrics, and downscaling error theorems in **Sections 1--4** of
  `arXiv:2109.03779` (staged from the `2021-09-08` source):
  1. Continuous image domain $A = (-1, 1)^2$, internal equidistant nodes $X_\mu^{\mathrm{equ}}$,
     equidistant semicircle angles $t_k^\mu$, first-kind Chebyshev zero nodes $x_k^\mu$,
     two-dimensional sampling grids $X_{n \times m}$, and gray-level / RGB image sampling.
  2. Fundamental Lagrange polynomials $\ell_k^\mu$, bivariate tensor-product Lagrange--Chebyshev
     polynomials $L_{n,m}\tilde{f}$, nodal interpolation property, Vandermonde-like evaluation
     matrices $V_1, V_2$, two-sided matrix factorization $I^{\mathrm{out}} = V_1^{\mathsf{T}}
     I^{\mathrm{in}} V_2$, and trigonometric fast cosine transform representations.
  3. Three-channel RGB color image interpolation and channelwise matrix factorization.
  4. Frobenius norm, gray-level and RGB Mean Squared Error ($\mathrm{MSE}$), Peak Signal-to-Noise
     Ratio ($\mathrm{PSNR}$), Structural Similarity Index ($\mathrm{SSIM}$) with YCbCr luma
     conversion, odd-scale Chebyshev zero grid nesting $x_k^N = x_i^n$ for $n = (2\ell - 1)N$,
     the downscaling MSE bound $\mathrm{MSE}(I^{\mathrm{res}}, I^{\mathrm{out}}) \le
     (2\ell - 1)^2 \mathrm{MSE}(I, I^{\mathrm{in}})$, and noise-free exact recovery
     ($I^{\mathrm{in}} = I \implies I^{\mathrm{out}} = I^{\mathrm{res}}$, $\mathrm{MSE} = 0$,
     $\mathrm{PSNR} = +\infty$, $\mathrm{SSIM} = 1$).
- **Excluded Content**: Section 5 presents empirical numerical evaluations and visual comparisons on
  external image datasets (`BSDS500`, `NASA`, `YAHOO`, `13US`, `URBAN100`) and is not part of the
  formal mathematical claims.
- **Formalization Conventions**: Positive integer grid sizes $n, m, N, M > 0$ and odd-factor
  index $\ell > 0$ (matching the paper's positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$)
  are stated explicitly; $\mathrm{PSNR}$ is valued in `EReal` (taking `⊤` at $\mathrm{MSE} = 0$);
  and $\mathrm{SSIM}$ theorems are proved for arbitrary positive stabilization constants
  $c_1, c_2 > 0$ (including the paper's default $c_1 = 0.01 \cdot 255$, $c_2 = 0.03 \cdot 255$).

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations (`Papers.arxiv_2109_03779`) |
|:--- |:--- |:--- |
| [NodesAndGrid.lean](Papers/arxiv_2109_03779/NodesAndGrid.lean) | Section 1 (``), Section 3 (``) | `imageDomain`, `equiNode`, `semicircleNode`, `chebyshevNode`, `chebyshevNode_mem_Ioo`, `chebyshevGrid`, `sampleGrayImage`, `sampleRGBImage` |
| [InterpolationAndMatrix.lean](Papers/arxiv_2109_03779/InterpolationAndMatrix.lean) | Section 2 (``), Section 3 (``) | `lagrangeBasis`, `eval_lagrangeBasis_cos`, `lciMvPoly`, `lciEval`, `lciInterp`, `lciInterp_chebyshevNode`, `lciResizeGray`, `lagrangeEvalMatrix`, `lciResizeGray_eq_transpose_mul`, `lagrangeEvalMatrix_apply_cos`, `lciResizeRGB`, `lciResizeRGB_eq_transpose_mul` |
| [ImageQualityMetrics.lean](Papers/arxiv_2109_03779/ImageQualityMetrics.lean) | Section 4 (MSE, ``, ``) | `frobeniusNorm_sq_eq_sum_sq`, `mseGray`, `mseRGB`, `psnr`, `psnrGray`, `psnrRGB`, `imageMean`, `imageVar`, `imageCov`, `ssim`, `lumaChannel`, `ssimRGB`, `ssim_self`, `abs_ssim_le_one` |
| [DownscalingError.lean](Papers/arxiv_2109_03779/DownscalingError.lean) | Section 4 (``, ``, ``, ``, ``) | `oddDownscaleIndex`, `chebyshevNode_odd_downscale`, `mseGray_lciResize_le`, `mseRGB_lciResize_le`, `lciResizeGray_eq_of_input_eq`, `lciResizeRGB_eq_of_input_eq`, `proposition_4_1_gray`, `proposition_4_1_rgb`, `downscale3x_gray_noiseFree_witness`, `downscale3x_rgb_noiseFree_witness`, `downscale3x_gray_noisy_witness`, `downscale2x_even_nonExact_witness` |
| [../arxiv-2109.03779.lean](Papers/arxiv_2109_03779/) | Umbrella export | Re-exports all four paper modules |
