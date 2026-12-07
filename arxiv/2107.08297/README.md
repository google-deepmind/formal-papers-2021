# Spatial Data Generators (`arXiv:2107.08297`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algorithms, probability distributions, geometric invariants, affine post-transformations, compound datasets, and dataset identifiers presented in *Spatial Data Generators* (`arXiv:2107.08297v2`).

Because the source article is an ACM SIGSPATIAL SpatialGems specification paper consisting of four formal algorithms (Algorithms 1–4), six distribution definitions (Uniform, Diagonal, Gaussian, Sierpinski triangle, Bit, and Parcel), Equations (1)–(6), Table 1 descriptors, and inline quantitative/geometric claims rather than numbered theorem environments, this formalization faithfully models all four algorithms, all six distributions, and all post-transformation specifications, and proves the mathematical and probabilistic properties stated throughout the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Spatial Data Generators*
- **Author(s)**: Tin Vu, Alberto Belussi, Sara Migliorini, Ahmed Eldawy
- **Copyright**: Copyright © 2019 Tin Vu, Alberto Belussi, Sara Migliorini, Ahmed Eldawy (SpatialGems '19, copyright year 2019 in `main.tex`; arXiv preprint `arXiv:2107.08297v2`, 2021; rights retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2107.08297 (`arXiv:2107.08297v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2107_08297` and are re-exported by `Papers/arxiv_2107_08297.lean`.

| Source item (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Reference space `[0, 1]^d`, `Box(x, y, w, h)` (`main.tex:304, 324`) | `Defs.lean` | `unitSquareSet`, `unitCubeSet`, `Box2D`, `Box2D.ofCenter`, `Box2D.center_ofCenter` |
| Equations (1)–(3) primitive samplers (`main.tex:306-321`) | `Defs.lean`, `Distributions.lean` | `bernoulliSample`, `uniformSample`, `boxMullerPair`, `boxMullerSin`, `map_bernoulliSample_uniformMeasure`, `map_uniformSample_uniformMeasure`, `boxMullerPair_law`, `boxMullerSin_law` |
| Algorithm 1 `algo:basicGen` (`main.tex:328-345`) | `Defs.lean`, `Distributions.lean` | `basicGen`, `basicGen_length_le`, `basicGen_length_eq_of_all_mem`, `basicGen_center_mem_unitSquareSet`, `basicGen_dims_mem_Ico` |
| Section 2.1 Uniform `GenPNT_uni` (`main.tex:349-355`) | `Distributions.lean` | `genPntUniform`, `genPntUniform_mem_unitSquareSet`, `genPntUniform_law`, `basicGen_uniform_length` |
| Section 2.2 Diagonal `algo:diagonal` (`main.tex:369-387`) | `DiagonalGaussian.lean` | `diagonalFromOffset`, `genPntDiagonal`, `diagonalFromOffset_orthogonal`, `diagonalFromOffset_euclidDist_eq`, `diagonalFromOffset_min_dist_to_diagonal`, `diagonal_onLine_branch_prob`, `diagonal_offset_mem_buffer_prob` |
| Section 2.3 Gaussian `GenPNT_Gaussian` (`main.tex:392-398`) | `DiagonalGaussian.lean` | `genPntGaussian`, `genPntGaussian_law`, `gaussian_coord_mem_unitInterval_prob`, `gaussian_coord_Icc_optimal`, `gaussian2D_mem_unitSquareSet_prob`, `gaussianND_mem_unitCubeSet_prob` |
| Section 2.4 Sierpinski triangle `GenPNT_sie` (`main.tex:404-423`) | `SierpinskiBit.lean` | `sierpinskiVertex`, `sierpinskiMap`, `sierpinskiGasket`, `dice5`, `genPntSierpinski`, `sierpinskiSeq`, `sierpinski_equilateral_sq`, `contractingWith_sierpinskiMap`, `sierpinskiGasket_eq_union`, `dice5_prob`, `sierpinski_vertex_probs`, `sierpinskiSeq_mem_gasket` |
| Section 2.5 Bit distribution `algo:bit` (`main.tex:436-458`) | `SierpinskiBit.lean` | `bitEval`, `bitLoop`, `genPntBit`, `bitPMF`, `bitLoop_eq_bitEval`, `bitEval_mem_Ico`, `bitEval_injective`, `bitPMF_apply_bitEval`, `bitPMF_half_apply_bitEval`, `bitPMF_expect`, `bitPMF_variance` |
| Section 2.6 Parcel distribution `algo:parcel` (`main.tex:460-500`) | `Parcel.lean` | `splitBox`, `parcelTiling`, `ditherBox`, `parcelGenerate`, `IsUnitSquareTiling`, `parcelTiling_length`, `parcelTiling_isUnitSquareTiling`, `splitBox_half_area`, `parcelGenerate_subset_unitSquareSet`, `parcelGenerate_pairwise_disjoint`, `parcelGenerate_sum_area_bounds`, `parcelGenerate_dither_zero`, `ditherBox_max_shrink` |
| Section 3.1 Affine transformation, Eq. (6) (`main.tex:507-533`) | `Defs.lean`, `Transformations.lean` | `AffineMatrix2D`, `toHomogeneousMatrix_mulVec`, `toHomogeneousMatrix_comp`, `toAffineMap_comp`, `det_toHomogeneousMatrix`, `transformBoxOppositeCorners_axisAligned_toSet`, `transformBoxBoundingBox_contains_image` |
| Section 3.2–3.3 Compounding & Table 1 (`main.tex:535-569`) | `Defs.lean`, `Transformations.lean` | `combineDatasets`, `transformDataset_combine`, `compoundTotalCard_append`, `tableDatasets`, `tableDatasets_valid2D`, `nonvacuity_compoundExample`, `nonvacuity_parcel_four_boxes` |

## Upstream Libraries Reused

- **Mathlib**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.measure_ge_le_exp_mul_mgf`, `polarCoord` (`lintegral_comp_polarCoord_symm`), `lintegral_image_eq_lintegral_abs_deriv_mul`, `AffineMap`, `Matrix.det`, `ContractingWith`, `convexHull`, `Measure.pi`.
- **TauCeti**: `TauCeti.Probability.uniformMeasure` and its CDF/mean/variance API (`TauCeti.Probability.Distributions.Uniform.Basic`).
- **CslibFrontier**: `ProbabilityTheory.gaussianReal_Icc_le` and `ProbabilityTheory.gaussianReal_zero_map_neg` (`CslibFrontier.Foundations.Probability.Gaussian.Real`), and `Cslib.Probability.PMF.iid` (`CslibFrontier.Probability.IID`).

## Formalization Notes

1. **Opposite-corner affine transformation of rectangles (Section 3.1, `main.tex:509`, `arXiv:2107.08297v2`)**: The paper notes that transforming a rectangle by applying the affine map to its lower-left and upper-right corners keeps the resulting box orthogonal. For axis-aligned scaling and translation (`a₂ = a₄ = 0`, `a₁, a₅ ≥ 0`), this reproduces the exact image `M.toAffineMap '' b.toSet` (`Papers.arxiv_2107_08297.transformBoxOppositeCorners_axisAligned_toSet`). For general rotations, however, two clarifications apply:
   - Under a `90°` counterclockwise rotation of `[0, 1]^2`, the transformed upper-right corner `(-1, 1)` has smaller `x`-coordinate than the transformed lower-left corner `(0, 0)` (`Papers.arxiv_2107_08297.rotation90_upperRight_x_lt_lowerLeft`), so taking coordinatewise `min`/`max` (`Box2D.ofOppositeCorners`) is required to maintain nonnegative box dimensions.
   - Under a `45°` counterclockwise rotation of `[0, 1]^2`, both opposite corners `(0, 0)` and `(1, 1)` map onto the line `x = 0`, yielding a zero-width box that does not contain the transformed image of `(1, 0)` (`Papers.arxiv_2107_08297.rotation45_oppositeCorners_misses_corner`). Taking the axis-aligned bounding box over all four transformed corners (`transformBoxBoundingBox`) always encloses the full affine image of any rectangle (`Papers.arxiv_2107_08297.transformBoxBoundingBox_contains_image`).
2. **Dithering ratio wording at `d = 1.0` (Section 2.6, `main.tex:471`, `494-495`, `arXiv:2107.08297v2`)**: Algorithm 4 multiplies each box's width and height by `1 - U(0, d)`. When `d = 1.0`, the uniform draw `U(0, 1)` approaches `1`, so the multiplicative factor `1 - U(0, 1)` approaches `0` (shrinking boxes arbitrarily close to their lower-left corner point, formalized in `Papers.arxiv_2107_08297.ditherBox_max_shrink`), clarifying the informal remark at `main.tex:471`.
3. **Five-sigma concentration bounds (Sections 2.2–2.3, `main.tex:372, 394`, `arXiv:2107.08297v2`)**: The paper states that `N(0, buf / 5)` falls in `[-buf, +buf]` and `N(0.5, 0.1)` falls in `[0, 1]^2` with "almost a 99% probability". Since both correspond to a `5σ` radius, the true probabilities are strictly sharper (`> 99.99%` in 1D and `> 99.98%` in 2D), as proved unconditionally in `Papers.arxiv_2107_08297.gaussianReal_Icc_five_sigma`, `diagonal_offset_mem_buffer_prob`, and `gaussian2D_mem_unitSquareSet_prob`.
