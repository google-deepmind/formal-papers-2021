# Can one hear a matrix? Recovering a real symmetric matrix from its spectral data

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tomasz Maciążek and Uzy Smilansky,
*Can one hear a matrix? Recovering a real symmetric matrix from its spectral data*
([arXiv:2106.01819v3](https://arxiv.org/abs/2106.01819v3), `arXiv:2106.01819v3`;
DOI: [10.1007/s00023-021-01135-z](https://doi.org/10.1007/s00023-021-01135-z),
*Annales Henri Poincaré*, 2021).

All paper-specific declarations live inside `namespace Papers.arxiv_2106_01819`, built on
reusable `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Formalization Notes

Every compiled theorem, definition, lemma, proposition, algorithm, and remark in
`arXiv:2106.01819v3` is formalized cleanly, with explicit counterexamples and sharp repairs proved
under standard Lean axioms for the following minor formula and indexing discrepancies in the
source preprint:

1. **Squared final eigenvector coordinate denominator limit (Section 2.1, Lemma 5 proof,
   Eq. (16))**: the denominator product in `∏_{r=1, r≠k}^n (λ_k^{(n+1)} - λ_r^{(n+1)})` stops at
   `n` instead of `n + 1`, giving a negative sign on `symTridiag 3 0 (fun _ ↦ 1)` at `n = 2`,
   `k = 1` (0-based). Counterexample:
   `Papers.arxiv_2106_01819.counterexample_eq310_eigenvector_last_sq`; repaired formula:
   `Papers.arxiv_2106_01819.repaired_eigenvector_last_sq_eq`.
2. **Gow Cauchy inverse denominator order (Section 2.1, Lemma 5 proof, Eq. (18))**: the linear
   factor in the denominator of `(C⁻¹)_{r,k}` is written `λ_r^{(n+1)} - λ_k^{(n)}` rather than
   `λ_r^{(n)} - λ_k^{(n+1)}`. Counterexample:
   `Papers.arxiv_2106_01819.counterexample_eq323_cauchyInv_swapped_superscripts`; repaired formula:
   `Papers.arxiv_2106_01819.repaired_cauchyInv_derivative_eq`.
3. **Second `2 × 2 → 3 × 3` sign indicator (Section 2.1.1, Eq. (23))**: the second sign formula
   `-Sign(-s A_{2,3}^{(3)} |α| + A_{1,3}^{(3)})` disagrees with `Sign(⟨a^{(2)} | v^{(2)}(2)⟩)`
   away from `0` (including `symTridiag 3 0 1` and `pentaWitnessFive^{(3)}`), whereas
   `Sign(-s A_{2,3}^{(3)} |α| - A_{1,3}^{(3)})` agrees everywhere (with
   `Sign(α A_{2,3} - A_{1,3})` as the exact non-zero formula). Counterexample:
   `Papers.arxiv_2106_01819.counterexample_eq425_second_sign`; repaired formula:
   `Papers.arxiv_2106_01819.signsTwoToThree_repaired`.
4. **Degenerate Case I free eigenvector parameter indices (Section 2.2, Theorem 6 Case I, and
   Appendix C)**: the text writes `b_{r,k}` with `r ∉ D^{(n)}` as free parameters, whereas
   `b_{k,r}` for `r ∉ D^{(n)}` is determined by the secular ratio and the free orthonormal
   parameters are `b_{k,n+1}` together with `b_{k,r}` for `r ∈ D^{(n)}`. Counterexample:
   `Papers.arxiv_2106_01819.counterexample_thm6_case_I_free_indices`; repaired theorem:
   `Papers.arxiv_2106_01819.thm_degenerate_case_I_repaired`.
5. **Commuting pentadiagonal conics intersection count (Section 3.2.2, Eq. (31))**: the commuting
   criterion (`Commute Q₁ Q₂`) holds for `pentaWitnessFive` at `n = 4` even though the circle and
   two conics intersect in exactly `2` antipodal points rather than `4`, and scalar conics yield
   infinitely many points on the circle; when at least one of `Q₁, Q₂` is non-scalar, the commuting
   intersection cardinality lies in `{0, 2, 4}`. Counterexample:
   `Papers.arxiv_2106_01819.counterexample_eq590_commuting_conics_two_points`; sharp
   classification: `Papers.arxiv_2106_01819.pentaConicSolutions_card_le_four_of_nonscalar` and
   `Papers.arxiv_2106_01819.repaired_conic_noncommute_unique`.
6. **Banded sphere summation limits (Section 3.3, Eq. (33))**: the 1-based summation range
   `k = n - d .. n - 1` omits `n` and includes the vanishing index `n - d`, unlike Algorithm 1
   which uses `n - d + 1 .. n` (0-based `n - d .. n - 1`). Counterexample:
   `Papers.arxiv_2106_01819.counterexample_eq611_sphere_sum_indices`; repaired definition and
   equivalence: `Papers.arxiv_2106_01819.bandedTailNormSq` and
   `Papers.arxiv_2106_01819.stepAlgSolutions_iff_symBorderMatrix_isBanded`.
7. **Transposed Vandermonde inverse (Appendix B, Lemma 11)**: for `V_{i,j} = t_i^{j-1}`, the
   stated Viète formula gives entry `(i, j)` of `(Vᵀ)⁻¹` rather than `V⁻¹`. Counterexample:
   `Papers.arxiv_2106_01819.counterexample_lemma10_vandermonde_inv_transpose`; repaired formula:
   `Papers.arxiv_2106_01819.paper_vandermonde_transpose_inv_apply`.
8. **Optimal sliding-minor initial spectra and disambiguating sign (Section 4.2)**: step (1)
   requires the spectra `σ(A^{(1)}) .. σ(A^{(d+1)})` rather than only up to `A^{(d)}` (to match
   the stated total `N_D + N - d - 1`), step (4) reconstructs `M_{k+1}^{(d+2)}` from
   `M_{k+1}^{(d+1)}`, and disambiguating the antipodal pair uses the outermost band entry
   `A_{k+2, k+d+2}` (0-based `A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩`) rather than `A_{1, d+1}`.
   Counterexample: `Papers.arxiv_2106_01819.counterexample_sec42_sign_and_input`; repaired
   reconstruction and uniqueness: `Papers.arxiv_2106_01819.reconstructSlidingOptimal` and
   `Papers.arxiv_2106_01819.sliding_optimal_repaired_unique`.
9. **Minimal pentadiagonal `3 × 3` sign list (Section 4.3)**: item (2) lists
   `{M_k^{(3)}}_{k=2}^{N-2}`, omitting `M_1^{(3)} = A^{(3)}` (`k = 0` in 0-based indexing).
   Counterexample:
   `Papers.arxiv_2106_01819.penta_minimal_signs_needed_all_three_by_three_counterexample`;
   repaired uniqueness: `Papers.arxiv_2106_01819.penta_minimal_unique`.
10. **Summary pentadiagonal sign counts (Section 5)**: for `3 ≤ N`, generic all-main-minors
    pentadiagonal reconstruction requires `N = 1 + 2 + (N - 3)` signs (two interior off-diagonal
    signs in `A^{(3)}` plus one per column `3 ≤ n < N`) rather than `N - 1`, and minimal `3 × 3`
    sliding reconstruction requires `2 N - 3` signs rather than `2 N - 1`. Counterexample and exact
    counts: `Papers.arxiv_2106_01819.summary_penta_n_minus_one_signs_counterexample` and
    `Papers.arxiv_2106_01819.summary_spectral_param_counts`.

## Module Structure

### Reusable `PaperLib` Foundations

* [`PaperLib.LinearAlgebra.Determinant.CauchyVandermondeInverse`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Determinant/CauchyVandermondeInverse.lean) —
  nodal polynomials, Vandermonde invertibility and explicit Viète inverse, Vandermonde
  factorization of Cauchy matrices, Gow's explicit Cauchy inverse, Lagrange divided-difference
  sums, secular consistency identity, and weighted double sums.
* [`PaperLib.Analysis.Matrix.RegularSpectral`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/RegularSpectral.lean) —
  leading principal submatrices, single-step Cauchy interlacing, `Matrix.IsLeadingRegular`,
  resultant characterizations, tridiagonal (Jacobi) regularity, banded symmetric subspaces
  `Matrix.bandedSymmSubmodule`, and Deift's open/dense/full-measure genericity theorem.
* [`PaperLib.Analysis.Matrix.BorderedSpectral`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/BorderedSpectral.lean) —
  `Matrix.arrowVec`, `Matrix.symBorderMatrix`, telescopic trace/power/determinant identities,
  canonical ascending eigenbasis `Matrix.IsHermitian.eigenvectorBasisInc`, secular equations,
  nodal weights, strict-interlacing positivity, and one-step bordered inverse reconstruction.

### Paper Modules (`Papers/arxiv_2106_01819/`)

* `Papers.arxiv_2106_01819.Defs` (`Defs.lean`) — sign indicators, leading/sliding principal
  submatrices, canonical positive-last eigenbasis tower, conic forms, and witnesses.
* `Papers.arxiv_2106_01819.TelescopicTraces` (`TelescopicTraces.lean`) — Section 2 (Theorem 1,
  Remarks 1–2), Section 3.1, cubic/inverse quadratic forms, diagonal shifting, and Appendix A–B
  identities (Lemma 8, Lemma 9, Proposition 10, Lemma 11).
* `Papers.arxiv_2106_01819.GeneralReconstruction` (`GeneralReconstruction.lean`) — Section 2.1
  (Definition 2, Remark 3, Theorem 3 [Deift], Theorem 4, Lemma 5).
* `Papers.arxiv_2106_01819.LeiteTomei` (`LeiteTomei.lean`) — Remark 4 (Leite–Tomei bordered
  homeomorphism and `C^∞` diffeomorphism).
* `Papers.arxiv_2106_01819.ThreeByThreeExample` (`ThreeByThreeExample.lean`) — Section 2.1.1
  explicit `2 × 2` and `3 × 3` reconstruction.
* `Papers.arxiv_2106_01819.DegenerateFoundations` (`DegenerateFoundations.lean`) — Section 2.2
  degeneracy blocks, single-overlap analysis, Appendix C Lemma 12, and subspace compression.
* `Papers.arxiv_2106_01819.DegenerateReduction` (`DegenerateReduction.lean`) — Theorem 6
  (Cases I–IV) and Appendix C proof.
* `Papers.arxiv_2106_01819.BandedAlgorithm` (`BandedAlgorithm.lean`) — Section 3.3 Algorithm 1,
  hyperplane bounds, and non-regular banded specialization.
* `Papers.arxiv_2106_01819.PentadiagonalLines` (`PentadiagonalLines.lean`) — Section 3.2.1
  line-circle intersections, `α`-condition, Theorem 7, and Remark 5.
* `Papers.arxiv_2106_01819.PentadiagonalConics` (`PentadiagonalConics.lean`) — Section 3.2.2
  conic-circle intersections, commuting classification, `n = 2` vs `n ≥ 3` genericity, and strict
  inclusion witness.
* `Papers.arxiv_2106_01819.SlidingMinors` (`SlidingMinors.lean`) — Section 4.1–4.2 general
  `(2d + 1)`-banded sliding-minor reconstructions.
* `Papers.arxiv_2106_01819.SlidingPentadiagonal` (`SlidingPentadiagonal.lean`) — Section 4.3
  (`d = 2`) and Section 5 summary comparisons.
* `Papers.arxiv_2106_01819.Counterexamples` (`Counterexamples.lean`) — concrete counterexamples
  for source discrepancies.

## Source Correspondence

| Source Item (`arXiv:2106.01819v3`) | Lean Declaration(s) in `Papers.arxiv_2106_01819` |
|---|---|
| §1.1 Sign indicator, Eq. (1) | `signInd` |
| Theorem 1 & Eqs. (2)–(3) | `diagFromSpectra`, `borderNormSqFromSpectra`, `isHermitian_diag_eq_sum_eigenvaluesInc`, `isHermitian_borderNormSq_eq_sum_eigenvaluesInc`, `isHermitian_diag_and_borderNorm_eq_of_leadingEigenvaluesInc_eq` |
| Remark 1 | `isHermitian_eigenvaluesInc_mem_gershgorin_closedBall`, `isHermitian_leadingBorderVec_mem_sphere` |
| Remark 2 & §3.1 Tridiagonal matrices | `isHermitian_tridiag_border_abs_eq`, `tridiag_eq_of_leadingEigenvaluesInc_eq_of_signInd_eq`, `symTridiag_eq_of_topTwo_charpoly_eq_of_signInd_eq`, `symTridiag_eq_of_topTwo_eigenvaluesInc_eq_of_signInd_eq` |
| §2 Cubic/inverse forms & shift, Eqs. (4)–(5) | `isHermitian_leadingBorderVec_cubic_eq_trace`, `isHermitian_leadingBorderVec_cubic_eq_sum_eigenbasis`, `isHermitian_leadingBorderVec_inv_eq_det`, `isHermitian_leadingBorderVec_inv_eq_sum_eigenbasis`, `isHermitian_exists_shift_all_leading_det_ne_zero` |
| Definition 2 (Regular matrix) | `Matrix.IsLeadingRegular`, `isLeadingRegular_iff_paper` |
| Remark 3 & Theorem 3 (Deift) | `deift_regular_generic` |
| Theorem 4 (Main reconstruction theorem) | `isLeadingRegular_eq_of_leadingEigenvaluesInc_eq_of_leadingSignIndicators_eq`, `reconstructFromSpectra`, `eq_reconstructFromSpectra` |
| Lemma 5 & Eqs. (6)–(18) | `lemma_step_existsUnique`, `xiSq_eq_cauchyInv_and_nodal`, `repaired_eigenvector_last_sq_eq`, `secular_last_consistency`, `repaired_cauchyInv_derivative_eq` |
| Remark 4 (Leite–Tomei) | `leiteTomeiClosedHomeomorph`, `leiteTomeiOpenHomeomorph`, `contDiffOn_leiteTomeiMap`, `contDiffOn_borderedSpectrumMap` |
| §2.1.1 Explicit `3 × 3` reconstruction, Eqs. (19)–(23) | `matTwoFromSpectra`, `eigvecTwo₁`, `eigvecTwo₂`, `matThreeCol_eq_sum_eigvecTwo`, `signsTwoToThree_repaired`, `threeByThree_regular_witness` |
| Theorem 6 (Degenerate Cases I–IV) | `thm_degenerate_case_I_repaired`, `thm_degenerate_case_II_III`, `thm_degenerate_case_IV` |
| Theorem 7 & Eqs. (24)–(26) | `PentaAlphaCondition`, `IsPentaAlphaMatrix`, `thm_penta_main` |
| Remark 5 (`α`-condition genericity) | `addHaar_isPentaAlphaMatrix_eq_zero`, `rem_alpha_generic_banded` |
| §3.2.1 Line-origin bound, Eq. (27) | `penta_line_dist_le_leadingBorderRadius` |
| §3.2.2 Conic sections, Eqs. (28)–(31) | `isBanded_two_conic_equations`, `pentaConicSolutions`, `repaired_conic_noncommute_unique`, `pentaConicSolutions_card_le_four_of_nonscalar`, `pentaConicSolutions_fin_two_eq_pentaLineSolutions`, `conic_noncommute_generic_banded`, `pentaComparisonFive_strict_inclusion_witness` |
| §3.3 Algorithm 1, Remark 6 & Eqs. (32)–(33) | `stepAlgSolutions`, `stepAlgSolutions_iff_symBorderMatrix_isBanded`, `isBanded_hyperplane_dist_le_leadingBorderRadius`, `degenerateStepAlgSolutions`, `degenerateBanded_case_II_III`, `degenerateBanded_case_I` |
| §4.1–4.2 Sliding minors, Eqs. (34)–(35) | `bandedParamCount`, `finrank_bandedSymmSubmodule`, `reconstructSlidingMinimal`, `sliding_minimal_unique`, `reconstructSlidingOptimal`, `sliding_optimal_repaired_unique` |
| §4.3 Pentadiagonal sliding minors | `reconstructPentaMinimal`, `penta_minimal_unique`, `pentaStepSolutions`, `penta_sliding_optimal_generic_unique` |
| §5 Summary | `summary_spectral_param_counts`, `summary_penta_n_minus_one_signs_counterexample` |
| Appendix A (Lemma 8, Lemma 9, Proposition 10) | `cauchySubMatrix_eq_paper_vandermonde`, `sum_pow_div_nodalEraseProd_eq_zero`, `sum_pow_div_nodalEraseProd_sub_one`, `sum_pow_div_nodalEraseProd_eq`, `sum_inv_mul_nodalEraseProd_eq` |
| Appendix B (Lemma 11) | `xiSq_sum_cauchyInv_eq`, `paper_vandermonde_transpose_inv_apply` |
| Appendix C (Lemma 12) | `singleOverlap_xi_zero_implies_last_zero`, `singleOverlap_reduction`, `lemma_b_last_eq_zero` |

## Source & Attribution

- **Title**: *Can one hear a matrix? Recovering a real symmetric matrix from its spectral data*
- **Author(s)**: Tomasz Maciążek, Uzy Smilansky
- **Copyright**: Copyright © 2021 Tomasz Maciążek, Uzy Smilansky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01819v3 (`arXiv:2106.01819v3`); DOI: https://doi.org/10.1007/s00023-021-01135-z; Annales Henri Poincaré (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
