# Graph-Theoretic Estimation of Reconfigurability in Origami-Based Metamaterials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, combinatorial counting laws, defect-mode statistics, shape-resemblance Procrustes analysis, and heterogeneous tessellation witnesses from Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, and Jinkyu Yang (`arXiv:2107.05139v1`).

## Formalization Notes

This document records mathematical discrepancies identified during Lean 4 formalization of Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, *"Graph-theoretic estimation of reconfigurability in origami-based metamaterials"* (`arXiv:2107.05139v1`).

Two sources belong to this arXiv submission:
- **Main manuscript**: `main.tex`, which explicitly cites Supplementary Figure S2 and Supplementary Notes A–C.
- **Companion Supplementary Materials**: `si.tex` (`\documentclass[notitlepage,12pt]{revtex4}`), containing Supplementary Notes A–C and Supplementary Figures S1–S6.

All discrepancies below are supported by verified theorems and explicit counterexamples proved in `Papers/arxiv_2107_05139/` under standard Lean axioms.

---

### 1. Main Manuscript Discrepancies (`main.tex`)

### 1.1 Table 1 (``): `5 × 5` Four-State Count (`16383` vs. `16384`)

- **Source claim (`main.tex`, Table 1, line 268)**: The `5-by-5` row lists `16383` under the `4 states` column.
- **Exact value**: For `X = 5, Y = 5`, `validConfigs P 5 5` has cardinality $2^{5 + 2 \cdot 5 - 1} = 2^{14} = 16384$ (for every `P : TMPParams`), with nearest-integer percentage increase over the three-state count `672` equal to `2338%` (`(16384 - 672) / 672 ≈ 23.3810`).
- **Lean verification**:
  - `ThreeStateAndHeterogeneity.lean`: `Papers.arxiv_2107_05139.table1_5x5` and `Papers.arxiv_2107_05139.card_validConfigs_five_five_ne_16383` prove `#(validConfigs P 5 5) = 16384 ∧ #(validConfigs P 5 5) ≠ 16383`.

### 1.2 Table 1 (``): `2 × 3` Three-State Count (`32` / `300%` vs. `34` / `276%`)

- **Source claim (`main.tex`, Table 1, line 266)**: The `2-by-3` row lists `32` under `3 states` and `300%` under `Increase` (matching `(128 - 32) / 32 = 300%`).
- **Exact value**: For `2 × Y` three-state tessellations (`0 < Y`), the exact count follows the Fibonacci sequence `Nat.fib (2 * Y + 3)` (`13, 34, 89, ..., 4181` for `Y = 2, 3, 4, ..., 8`). At `Y = 3`, the exact three-state count is $F_9 = 34$ for each of the four three-state subsets, giving a rounded percentage increase from `34` to `128` of `(128 - 34) / 34 ≈ 276.47% → 276%`. (All remaining 12 rows of Table 1 match exactly.)
- **Lean verification**:
  - `ThreeStateAndHeterogeneity.lean`: `Papers.arxiv_2107_05139.card_threeStateValidConfigs_two_y`, `Papers.arxiv_2107_05139.table1_2x3`, `Papers.arxiv_2107_05139.card_threeStateValidConfigs_two_three_ne_32` (`34 ≠ 32`), and `Papers.arxiv_2107_05139.roundedIncreasePct_two_three_ne_300` (`276 ≠ 300`).

---

### 2. Companion Supplementary Materials Notes (`si.tex`)

### 2.1 Section 1.2 (Supplementary Note B, line 73, Figure S3): Finite-`N` Defect-Ratio Peak Monotonicity

- **Source statement (`si.tex`, Section 1.2, line 73, Figure S3)**: States for `N × N` tessellations (`N = 3, 4, 5, 6, 7`) that *"the peak of the number of configurations moves rightward as the size of the tessellation enlarges"* while tending toward the asymptotic `1/4` defect ratio.
- **Exact values**: Exact DP enumeration of `defectBudgetTotal P N N k` across all valid `N × N` configurations establishes the unique global peak defect budget `k` and normalized defect ratio for each plotted size `N = 3..7`:
  - `3 × 3`: peak `58` at `k = 2` (`defectRatio = 2 / 9 ≈ 0.2222`).
  - `4 × 4`: peak `326` at `k = 3` (`defectRatio = 3 / 16 = 0.1875`).
  - `5 × 5`: peak `1743` at `k = 3` (`defectRatio = 3 / 25 = 0.1200`).
  - `6 × 6`: peak `10948` at `k = 7` (`defectRatio = 7 / 36 ≈ 0.1944`).
  - `7 × 7`: peak `69685` at `k = 9` (`defectRatio = 9 / 49 ≈ 0.1837`).
  The finite-`N` peak defect ratio is therefore non-monotone (`2/9 > 3/16 > 3/25 < 7/36 > 9/49`, shifting leftward at `3 → 4`, `4 → 5`, and `6 → 7`), whereas the asymptotic concentration around `1 / 4` as `N → ∞` holds rigorously.
- **Lean verification**:
  - `DefectStatistics.lean`: `Papers.arxiv_2107_05139.defectBudgetTotal_three_peak` (`2`, `58`), `defectBudgetTotal_four_peak` (`3`, `326`), `defectBudgetTotal_five_peak` (`3`, `1743`), `defectBudgetTotal_six_peak` (`7`, `10948`), `defectBudgetTotal_seven_peak` (`9`, `69685`), `figS3_finite_peak_nonmonotone`, and `tendsto_prop_defectRatio_near_quarter`.

### 2.2 Section 1.2 (Supplementary Note B, line 75, Figure S4): `6 × 6` Defect Occurrence Counts & Peaks

- **Source statement (`si.tex`, Section 1.2, line 75, Figure S4a–f)**: States that in `6 × 6` tessellations with `k = 10` defects (Figure S4b), `2650` configurations have a defect at 1-based cell `(1, 1)` and `2475` configurations have a defect at 1-based cells `(3, 4)` and `(4, 3)`, and describes the spatial peak transition across Figure S4a–f (`k = 1, 10, 11, 20, 25, 30`).
- **Exact values**: Exhaustive enumeration across all `2 ^ 17 = 131072` valid `6 × 6` configurations yields `9138` configurations with `10` defects, of which `2657 ≠ 2650` have a defect at corners `(0, 0)` and `(5, 5)` (1-based `(1, 1)` and `(6, 6)`) and `2466 ≠ 2475` have a defect at interior cells `(2, 3)` and `(3, 2)` (1-based `(3, 4)` and `(4, 3)`). Across the remaining panels of Figure S4:
  - `k = 1` (Figure S4a): peak `112` at bottom-left / top-right corners `(0, 0)` and `(5, 5)`.
  - `k = 11` (Figure S4c): peak `2548` shifts to top-left / bottom-right corners `(0, 5)` and `(5, 0)`.
  - `k = 20` (Figure S4d) and `k = 25` (Figure S4e): peaks `788` and `180` lie at the central pair `(2, 3)` and `(3, 2)`.
  - `k = 30` (Figure S4f): the maximum `27` is shared by all **four** interior cells `(1, 4), (2, 3), (3, 2), (4, 1)` on the main anti-diagonal (1-based `(2, 5), (3, 4), (4, 3), (5, 2)`), strictly exceeding corners `(0, 5)` and `(5, 0)` (`26`).
- **Lean verification**:
  - `DefectStatistics.lean`: `defectBudgetTotal_six_ten` (`= 9138`), `defectOccurrenceAt_six_ten_zero_zero_ne_2650` (`= 2657 ∧ ≠ 2650`), `defectOccurrenceAt_six_ten_five_five` (`= 2657`), `defectOccurrenceAt_six_ten_two_three_ne_2475` (`= 2466 ∧ ≠ 2475`), `defectOccurrenceAt_six_ten_three_two_ne_2475` (`= 2466 ∧ ≠ 2475`), `defectOccurrenceAt_six_one_argmax`, `defectOccurrenceAt_six_ten_argmax`, `defectOccurrenceAt_six_eleven_argmax`, `defectOccurrenceAt_six_twenty_argmax`, `defectOccurrenceAt_six_twentyFive_argmax`, `defectOccurrenceAt_six_thirty_corners_lt` (`= 26`), and `defectOccurrenceAt_six_thirty_argmax`.

### 2.3 Section 1.4 (Supplementary Note C, Equations S3–S6, lines 99–121): `O(2)` vs. `SO(2)` Procrustes Solution

- **Source statement (`si.tex`, Section 1.4, Equations S3–S6)**: Equation S3 minimizes `‖Ω A - B‖_F` over all orthogonal matrices `Ω^T Ω = I` (`O(2)`), while Equations S4–S6 and the surrounding text refer to the unconstrained SVD solution `Ω = V U^T` (from `A B^T = U Σ V^T`) as a proper 2D rotation matrix `R`.
- **Mathematical note**: Over `O(2)`, `Ω = V U^T` is indeed an exact minimizer for any `A, B`. Over the proper rotation subgroup `SO(2) = {R | Rᵀ * R = 1 ∧ det R = 1}`, `Ω = V U^T` is a proper rotation (and the unique `SO(2)` minimizer when non-singular) whenever `0 < det (A * Bᵀ)` (or `det (A * Bᵀ) ≥ 0` allowing reflected singular sign adjustment when `det = 0`). When `det (A * Bᵀ) < 0`, the unique `O(2)` minimizer is an orientation-reversing reflection (`det = -1`) achieving zero Frobenius error while every proper rotation `R ∈ SO(2)` incurs strictly positive error.
- **Lean verification & counterexamples**:
  - `ProcrustesShape.lean`: Positive `SO(2)` refinement under `0 < det (A * Bᵀ)` (`isProperRotation_mul_transpose_of_svd_of_det_pos`, `existsUnique_left_procrustes_properRotation_of_svd_of_det_pos`), plus concrete normalized unit-Frobenius-norm 2D counterexample (`reflectionLandmarkA`, `reflectionLandmarkB`, `det_reflectionLandmarkA_mul_transpose_lt_zero`, `orthogonal_minimizer_iff_eq_reflectionDiag`, `not_isProperRotation_reflectionDiag`, `norm_mul_reflectionLandmark_sub_pos_of_isProperRotation`).
  - `LandmarkProcrustes.lean`: Genuine `3 × 3` TMP cross-sectional landmark counterexample (`benchmarkLandmarkA`, `benchmarkLandmarkB`, `det_benchmarkLandmarkA_mul_transpose_lt_zero`, `procrustesShapeDistance_benchmarkLandmark_eq_zero`, `norm_mul_benchmarkLandmark_sub_pos_of_isProperRotation`).

---

### 3. Clarification on Boundary Cases (`1 × Y` vs. `2 ≤ X`)

- In `main.tex` Sections 1, 2.1, and 3.1, valid-configuration reduction is discussed for rectangular `X × Y` tessellations (`2 ≤ X, 2 ≤ Y`, Table 1 starts at `2 × 2`). The exact reduction identity `2 ^ ((X - 1) * (2 * Y - 1)) * #(validConfigs P X Y) = 4 ^ (X * Y)` (`ReconfigurabilityGrowth.two_pow_mul_card_validConfigs_eq`) shows that for single-column stacks (`X = 1`), no `2 × 2` holonomy blocks exist so every `1 × Y` assignment is valid (`card_validConfigs_one_left`), and strict reduction `#(validConfigs P X Y) < 4 ^ (X * Y)` holds if and only if `2 ≤ X ∧ 0 < Y` (`card_validConfigs_lt_card_tessConfig_iff`). Similarly, `IsDistMatrixValid P ↔ IsFaceBoundaryValid P` requires `2 ≤ Y` (`TessellationGraph.isDistMatrixValid_iff_isFaceBoundaryValid`), as witnessed by the sharp `2 × 1` counterexample `isDistMatrixValid_twoCellConfig_tmp_otMinus`.

## Source & Attribution

- **Title**: *Graph-theoretic estimation of reconfigurability in origami-based metamaterials*
- **Author(s)**: Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, Jinkyu Yang
- **Copyright**: Copyright © 2021 Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, Jinkyu Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05139 (`arXiv:2107.05139v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Source scope (`main.tex` and companion `si.tex`)**: The main manuscript (`main.tex`, Sections 1–4, Figures 1 and 3–8, Table 1) explicitly cites **Supplementary Figure S2** and **Supplementary Notes A–C**, which are compiled in the companion Supplementary Materials document `si.tex` (Sections 1.1–1.4, Figures S1–S6). Both documents and all referenced mathematical diagrams (`Figures/*.pdf`) are formalized.
- **Physical prototype & visual art boundary**: Physical cardboard/paper prototype demonstrations (Figures 1e, 2c), 3D CAD renderings (Figures 1c–d, 2a–b), and qualitative visual voxel-art comparisons against real-world silhouettes (chair, buffalo, boot, boat in Figure S5) are physical or visual engineering illustrations rather than mathematical theorems; the underlying geometric Procrustes landmark optimization and concrete `3 × 3` shape-matching benchmarks are formalized in `ProcrustesShape.lean` and `LandmarkProcrustes.lean`.

## Module Map

| Module | Scope & Source Mapping |
|:--- |:--- |
| [`Papers.arxiv_2107_05139`](Papers/arxiv_2107_05139/) | Public re-export umbrella for the entire paper |
| [`UnitCellGeometry.lean`](Papers/arxiv_2107_05139/UnitCellGeometry.lean) | `main.tex` §§1, 2.1, Fig. 1: `TMPParams` $(l, m, d, \alpha, \theta_0)$, `CellPhase` (`tmp`, `otPlus`, `otMinus`, `defect`), Klein four-group crease flipping, 2D/3D face geometry, holonomy linear independence, shoelace area, and 3D volume characterization (`cellVolume_eq_zero_iff`) |
| [`ProcrustesShape.lean`](Papers/arxiv_2107_05139/ProcrustesShape.lean) | `main.tex` §3.2, `si.tex` §1.4 (Eqs. S1–S6): landmark centering, Frobenius normalization, left-action $O(d)$ / $SO(d)$ orthogonal Procrustes optimality and uniqueness, plus planar reflection counterexample |
| [`TessellationGraph.lean`](Papers/arxiv_2107_05139/TessellationGraph.lean) | `main.tex` §§2.2–2.3, `si.tex` §1.1 (Note A), Figs. 3–4, S1–S2: `tessGraph` $G = (V, E)$, `interconnectGraph` $G' = (V', E')$, exact $2 \times 2$ node/edge match, `euclidDistSqMatrix`, 32-element `threeCellLibrary`, `canonicalPlacement`, `IsDistMatrixValid ↔ IsThreeCellLibraryValid ↔ IsFaceBoundaryValid ↔ IsCreaseConsistent`, and `validConfigsEquivBits` |
| [`DefectStatistics.lean`](Papers/arxiv_2107_05139/DefectStatistics.lean) | `main.tex` §3.1, `si.tex` §1.2 (Note B), Figs. S3–S4: zero-volume defect modes, exact `1 / 4` mean defect fraction, off-row/off-antidiagonal pairwise independence (`1 / 16`), $O(1/N)$ variance bound and `tendsto_prop_defectRatio_near_quarter`, finite-`N` (`N = 3..7`) Figure S3 peak counts, and subset-sum DP verification of `6 × 6` defect occurrence argmax transitions across Figure S4a–f (`k = 1, 10, 11, 20, 25, 30`) |
| [`LandmarkProcrustes.lean`](Papers/arxiv_2107_05139/LandmarkProcrustes.lean) | `main.tex` §3.2, `si.tex` §§1.3–1.4, Figs. S5–S6: `tessCellCenter2D`, `IsPerimetralNonFlat`, `tessLandmarkMatrix`, `procrustesShapeDistance` invariance, `otPlusFlatBenchmark3x3`, `90°` similarity alignment, and `3 × 3` TMP reflection vs. `SO(2)` separation |
| [`ReconfigurabilityGrowth.lean`](Papers/arxiv_2107_05139/ReconfigurabilityGrowth.lean) | `main.tex` §§1, 2.1, 2.3, 3.1, Figs. 5, 6a, 7: `4 ^ (X * Y)` vs. `2 ^ (X + 2 * Y - 1)` reduction (`2 ^ 78` at `7 × 7`), sequential search equivalence & Figure 5 `3 × 3` trace, linear vs. decaying `log₂` rates (`perCellLogRate`, `marginalPerCellLogRate`), directional `2×`/`4×` fiberwise extensions, and Figure 7(a)–(c) |
| [`ThreeStateAndHeterogeneity.lean`](Papers/arxiv_2107_05139/ThreeStateAndHeterogeneity.lean) | `main.tex` §§3.1–3.2, Figs. 6b, 8, Table 1: `threeStateValidConfigs`, Klein-four invariance across all four 3-state restrictions, strict 3-to-4 state growth, `2 ^ (X + 1) + 5` (`X × 2`), `Nat.fib (2 * Y + 3)` (`2 × Y`), computable DP verification of all 14 Table 1 entries (and `5 × 5` / `2 × 3` discrepancies), and Figure 8(a)–(d) `4 × 4` heterogeneous witnesses |

## Highlights & Formalization Notes Summary

- **Combinatorial classification & reduction**: Proves exact equivalence between midpoint distance-matrix contact validity (`IsDistMatrixValid`, for `2 ≤ Y`), local 32-element three-cell library validity (`IsThreeCellLibraryValid`), sequential search (`IsSequentialSearchValid`), full face-boundary matching (`IsFaceBoundaryValid`), and global row-green / anti-diagonal-blue crease consistency (`IsCreaseConsistent`), yielding `#(validConfigs P X Y) = 2 ^ (X + 2 * Y - 1)` out of `4 ^ (X * Y)` candidates for `0 < X, 0 < Y`.
- **Three-state & four-state Table 1 verification**: Establishes exact counts and rounded percentage increases for all 14 sizes in Table 1 (`2 × 2` through `7 × 7`), recording two typographical discrepancies in `main.tex` Table 1 (`16383` vs. `16384` for `5 × 5` four-state, and `32` / `300%` vs. `34` / `276%` for `2 × 3` three-state) alongside three mathematical notes on `si.tex` (finite-`N` Figure S3 peak non-monotonicity across `N = 3..7`, `2650`/`2475` vs. `2657`/`2466` and the `k = 30` four-way anti-diagonal tie in Figure S4, and `O(2)` vs. `SO(2)` sign conditions in orthogonal Procrustes analysis); see [Formalization Notes](#formalization-notes).
