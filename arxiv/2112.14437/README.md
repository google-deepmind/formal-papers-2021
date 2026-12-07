# A Color Image Steganography Based on Frequency Sub-band Selection (`arXiv:2112.14437`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, equations, and structural properties from Hai Su, Shan Yang, Shuqing Zhang, and Songsen Yu, *"A Color Image Steganography Based on Frequency Sub-band Selection"* (`arXiv:2112.14437`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Color Image Steganography Based on Frequency Sub-band Selection*
- **Author(s)**: Hai Su, Shan Yang, Shuqing Zhang, Songsen Yu
- **Copyright**: Copyright © 2021 Hai Su, Shan Yang, Shuqing Zhang, Songsen Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14437 (`arXiv:2112.14437v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The compiled source manuscript (`main.tex`, `arXiv:2112.14437`) is an applied deep-learning image steganography paper with no numbered theorem environments. Its mathematical content consists of:

1. The single-channel (B-channel) RGB embedding model and grayscale/color bpp capacity relations (Section 2.2, Section 3.1, Section 4.1.3).
2. The single-level 2D discrete wavelet transform (DWT) four-sub-band decomposition `[cA, cH, cV, cD]`, diagonal sub-band (`cD`) embedding/extraction pipeline, and sub-band zeroing distortion comparison (Section 3.2, Section 3.3, Section 4.2.2).
3. The frequency-domain weighted MSE loss function, Equation (1) (Section 3.3).
4. The CIE94 color-difference formula, Equation (2), the normalized average color difference `CL-MSE`, Equation (3), and the `CL-PSNR` metric, Equation (4) (Section 4.1.2).

This package formalizes all four equations and proves their exact mathematical properties (distortion isolation, exact `1 / 3` channel modification bound, `1 / 4` sub-band dimension ratio, exact decoder `cD'` recovery, Parseval spatial–frequency equivalence, 2D Haar DWT smoothness and energy concentration, Cauchy–Schwarz well-posedness of `ΔH*`, bi-Lipschitz equivalence between CIE94 and CIE76, `CL-MSE` faithfulness, and `CL-PSNR` strict antitonicity and scaling laws), together with unconditional non-degenerate finite-grid witnesses. Empirical TensorFlow CNN training, dataset benchmarks (LFW, ILSVRC2012, PASCAL VOC 2012, TID2013), and subjective Mean Opinion Score (MOS) plots are outside the scope of formal proof.

## Module Structure

- `Papers/arxiv_2112_14437.lean` — Root umbrella re-exporting all modules in `namespace Papers.arxiv_2112_14437`.
- `Papers/arxiv_2112_14437/ColorImage.lean` — RGB `ColorImage` carrier, `embedBlueChannel`, squared `ℓ²` and mean absolute distortion identities, `modifiedChannelSet` `1 / 3` fraction bounds, and `stegoCapacityBpp`.
- `Papers/arxiv_2112_14437/FrequencySubband.lean` — `SubbandDecomp`, `OrthogonalDWT`, orthonormal 2D Haar DWT (`haarDWT2D`), `embedInDiagSubband` / `extractDiagSubband`, sub-band zeroing comparison, smoothness bounds on `cD`, and Equation (1) (`freqLoss`).
- `Papers/arxiv_2112_14437/CLPSNR.lean` — `CIELABPixel`, `CIE94Params`, Equation (2) (`cie94DeltaE`), Equation (3) (`clMse`, `defaultMaxDeltaE = 140`), and Equation (4) (`clPsnr`, `imageClPsnr`).

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2112_14437`) |
| :--- | :--- |
| §2.2 (L86), §4.1.3 (L255): Grayscale (`8` bpp) vs. RGB (`24` bpp) capacity (`1 / 3` ratio) | `stegoCapacityBpp`, `grayscale_capacity_eq_one_third_color`, `grayscale_eight_bit_capacity` |
| §3.1 (L104–L123): Single-channel B-channel embedding modifies at most `1 / 3` of the cover image | `ColorImage`, `embedBlueChannel`, `rgbSqDist_embedBlueChannel`, `rgbMeanAbsError_embedBlueChannel`, `modifiedChannelSet_embedBlueChannel_fraction_le`, `modifiedChannelSet_embedBlueChannel_fraction_eq`, `bChannel_embedding_nonvacuity` |
| §3.2 (L127–L158), §4.2.2 (L321): 2D DWT `[cA, cH, cV, cD]`, `1 / 4` sub-band dimension, sub-band zeroing & energy concentration | `SubbandDecomp`, `OrthogonalDWT`, `OrthogonalDWT.subband_dim_quarter`, `channelSqDist_zeroApproxSubband`, `channelSqDist_zeroDiagSubband`, `zeroDiagSubband_le_zeroApproxSubband`, `zeroDiagSubband_lt_zeroApproxSubband`, `haarDWT2D`, `haarDWT2D_const`, `haarDWT2D_cD_eq_zero_of_additive`, `haarDWT2D_cD_abs_le_of_row_osc`, `haarDWT2D_cD_sqNorm_le_of_row_osc` |
| §3.3 (L168–L172): Frequency sub-band selection module, encoder `cD'` embedding, decoder `cD'` extraction | `embedInDiagSubband`, `extractDiagSubband`, `embedInDiagSubband_self`, `extractDiagSubband_embedInDiagSubband`, `embedInDiagSubband_preserves_other_subbands`, `rgbSqDist_embedInDiagSubband` |
| §3.3, Equation (1) (L184): `Loss(c, c', s, s') = ‖c - c'‖² + β ‖s - s'‖²` | `freqLoss`, `freqLoss_nonneg`, `freqLoss_self`, `freqLoss_symm`, `freqLoss_eq_zero_iff`, `freqLoss_mono_beta`, `freqLoss_strictMono_beta`, `freqLoss_convex`, `freqLoss_eq_spatial`, `freqLoss_embedInDiagSubband`, `haarDWT2D_stego_nonvacuity` |
| §4.1.2, Equation (2) (L214, L222): CIE94 color-difference formula `ΔE_{(x,y)}` | `CIELABPixel`, `chroma`, `deltaL`, `deltaC`, `deltaHSq`, `deltaH`, `deltaHSq_nonneg`, `deltaC_sq_add_deltaH_sq`, `CIE94Params`, `CIE94Params.Pos`, `CIE94Params.unit`, `CIE94Params.graphicArts`, `cie94DeltaE`, `cie76DeltaE`, `cie94DeltaE_eq_zero_iff`, `cie94DeltaE_unit_eq_cie76`, `cie94DeltaE_bounds_cie76`, `cie94DeltaE_graphicArts_le_cie76`, `cie94DeltaE_graphicArts_not_symm` |
| §4.1.2, Equation (3) (L219, L222): `CL-MSE = (∑ (ΔE_n / MAX)) / N` with `MAX = 140` | `defaultMaxDeltaE`, `clMse`, `clMse_eq_sum_div`, `clMse_nonneg`, `clMse_self`, `clMse_eq_zero_iff`, `clMse_pos_of_ne`, `clMse_mono_pointwise`, `clMse_le_of_forall_le`, `clMse_le_one` |
| §4.1.2, Equation (4) (L226): `CL-PSNR = 10 × log₁₀((2^n - 1)² / CL-MSE)` | `clPsnr`, `imageClPsnr`, `clPsnr_eq_sub`, `clPsnr_strictAnti_mse`, `clPsnr_antitone_mse`, `clPsnr_mono_bitDepth`, `clPsnr_scale_mse`, `clPsnr_ge_of_le_one`, `imageClPsnr_antitone_of_pointwise_le`, `clPsnr_nonvacuity` |

## Formalization Notes

- **Orthogonal DWT abstraction and concrete realization:** Section 3.2 (`main.tex`, L127) experimentally selects the `dmey` wavelet for CNN training while relying structurally on exact single-level 4-sub-band decomposition `[cA, cH, cV, cD]`, invertibility, and energy preservation. We capture these structural properties in `OrthogonalDWT` and instantiate the structure unconditionally via the orthonormal 2D Haar DWT `haarDWT2D` on `(2 * m) × (2 * n)` grids.
- **CIE94 component conventions:** Section 4.1.2 (`main.tex`, L214, L222) states Equation (2) in terms of `ΔL*`, `ΔC*_{AB}`, and `ΔH*_{AB}` citing the CIE94 standard and notes default `K_L = S_L = 1` with application-dependent `K_C, K_H, S_C, S_H`. We formalize the standard CIELAB component definitions (`chroma`, `deltaL`, `deltaC`, `deltaH`), prove via Cauchy–Schwarz (`deltaHSq_nonneg`) that the radicand of `ΔH*` is unconditionally nonnegative, and parameterize Equation (2) over general `CIE94Params` with both `CIE94Params.unit` and `CIE94Params.graphicArts` specializations.
- **Bit-depth notation and positivity domain in Equation (4):** In `main.tex` L219 and L226, the symbol `n` denotes the pixel summation index in Equation (3) and the bit depth in Equation (4). In Lean, the pixel index runs over a finite type `ι` while the bit depth is an explicit parameter `bitDepth : ℕ` (`1 ≤ bitDepth`), and logarithmic identities for `clPsnr` carry the domain guard `0 < mse` (which holds automatically for any pair of distinct images by `clMse_pos_of_ne`).
