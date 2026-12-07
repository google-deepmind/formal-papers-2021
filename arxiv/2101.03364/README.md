# On the Seidel Spectrum of Threshold Graphs (`arXiv:2101.03364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Santanu Mandal and Ranjit Mehatari,
*On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`). All paper-specific
declarations live strictly inside `namespace Papers.arxiv_2101_03364` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: On the Seidel spectrum of threshold graphs
- **Authors**: Santanu Mandal and Ranjit Mehatari (Department of Mathematics, National Institute of Technology Rourkela)
- **Source**: [https://arxiv.org/abs/2101.03364](https://arxiv.org/abs/2101.03364) (`arXiv:2101.03364v1`, 2021-01-09; `Seidel_Threshold_21_01_09_RM.tex`)
- **Copyright**: Copyright © 2021 Santanu Mandal and Ranjit Mehatari (retained under the Creative Commons Attribution 4.0 International License).
- **License**: Creative Commons Attribution 4.0 International License (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope & Formalization Overview

This formalization covers every mathematical definition, theorem, proposition, and concrete
example in the compiled sections (Sections 1–5) of `arXiv:2101.03364v1`, including:

- **Equivalence of threshold graph characterizations**: real-weighted threshold graphs (`SimpleGraph.IsThresholdGraph`), `{P₄, C₄, 2K₂}`-free finite graphs (Chvátal–Hammer), binary creation sequences `SimpleGraph.creationThresholdGraph` with initial `0`, uniqueness up to isomorphism, connectedness criterion, the exact `2^(n - 2)` count for `n ≥ 2`, and unique positive block-run normal forms `0^{s₁} 1^{t₁} ... 0^{sₖ} 1^{tₖ}` (`PaperLib.Combinatorics.SimpleGraph.ThresholdCreation`, recalled in `Basic.lean`).
- **Bapat congruence & Mikkawy tridiagonal pivot factorization**: congruence reduction of symmetric max-indexed matrices and unconditional nonvanishing `|d_i| > 1` for unit off-diagonals (`PaperLib.LinearAlgebra.Determinant.TridiagonalPivot`).
- **Paper-specific results**: all theorems, proofs, and worked examples across Sections 1–5 of `arXiv:2101.03364v1` inside `namespace Papers.arxiv_2101_03364`, including the explicit spectrum of the `0 1^{t₁} 0^{s₂} 1` family (`seidelSpectrumMultiset_one_t1_s2_one`) and sharp repairs plus compiling Lean counterexamples for the four compiled-source discrepancies documented under `## Formalization Notes` below. Theorem 4.2 (`Papers.arxiv_2101_03364.theorem_4_2_no_three_distinct_eigenvalues`) is established unconditionally for all finite threshold graphs (both connected and disconnected), strictly generalizing the connected case; Theorems 4.1, 4.3, 4.4, and 5.1 preserve the paper's standing scope of connected threshold graphs on `2 ≤ n` (or `4 ≤ n` for non-isomorphism in Theorem 5.1) vertices.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations (`Papers.arxiv_2101_03364.*`) |
| :--- | :--- | :--- |
| [`Papers.arxiv_2101_03364`](Papers/arxiv_2101_03364/) | Umbrella | Re-exports all 8 submodules below |
| [`Basic.lean`](Papers/arxiv_2101_03364/Basic.lean) | Sec. 1 | `thresholdGraph_tfae`, `thresholdGraph_creationSeq_unique`, `card_connected_thresholdGraphs`, `seidelSpectrumMultiset`, `seidelDistinctEigenvalues`, `seidelEigenvalueMultiplicity`, `AreSeidelCospectral`, `seidelCreationBeta`, `seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix` |
| [`BlockQuotient.lean`](Papers/arxiv_2101_03364/BlockQuotient.lean) | Sec. 3.1 (setup & Thm 3.1) | `blockPartSize`, `blockSeidelMatrix`, `seidelQuotientMatrix`, `blockSigmaEquiv`, `seidelLiftMatrix`, `seidelMatrix_mul_seidelLiftMatrix`, `charpoly_seidelMatrix_blockBinaryString`, `seidelSpectrumMultiset_blockBinaryString`, `theorem_3_1_seidelQuotientMatrix_diagonalizable`, `seidelQuotientMatrix_eigenvector_lifts` |
| [`DeterminantAndCharpoly.lean`](Papers/arxiv_2101_03364/DeterminantAndCharpoly.lean) | Sec. 2 (Thms 2.1–2.2, Ex. 2.1) | `theorem_2_1_bapat_congruence`, `seidelBapatTridiagonal`, `seidelPivotSeq`, `one_lt_abs_seidelPivotSeq`, `det_seidelMatrix_creationThresholdGraph_eq_prod_pivot`, `example_2_1_pivots`, `example_2_1_det`, `example_2_1_printed_counterexample`, `theorem_2_2_seidel_charpoly_rec`, `theorem_2_2_printed_counterexample` |
| [`QuotientSpectrum.lean`](Papers/arxiv_2101_03364/QuotientSpectrum.lean) | Sec. 3.1 (Thms 3.2–3.4) | `seidelQuotientNegOneEigvec`, `theorem_3_2_quotient_neg_one`, `seidelQuotientPosOneEigvec`, `theorem_3_3_quotient_pos_one`, `theorem_3_4_seidelQuotientMatrix_simple`, `card_toFinset_roots_seidelQuotientMatrix` |
| [`MultiplicityPmOne.lean`](Papers/arxiv_2101_03364/MultiplicityPmOne.lean) | Sec. 3.2 (Thms 3.5–3.6, Ex. 3.2) | `seidelBlockOrthVec`, `seidelNegOneEigvec`, `seidelPosOneEigvec`, `theorem_3_5_neg_one_multiplicity`, `theorem_3_6_pos_one_multiplicity`, `example_3_2_multiplicities_and_eigenvectors` |
| [`FewEigenvalues.lean`](Papers/arxiv_2101_03364/FewEigenvalues.lean) | Sec. 4 (Thms 4.1, 4.3, 4.4) | `card_seidelDistinctEigenvalues_blockBinaryString`, `exists_two_mul_le_card_seidelDistinctEigenvalues_le_add_two`, `theorem_4_1_two_distinct_eigenvalues`, `charpoly_seidelQuotientMatrix_one_t1_s2_one`, `seidelSpectrumMultiset_one_t1_s2_one`, `theorem_4_3_four_distinct_eigenvalues`, `theorem_4_3_printed_counterexample`, `theorem_4_4_five_distinct_eigenvalues`, `theorem_4_4_printed_counterexample` |
| [`NoThreeEigenvalues.lean`](Papers/arxiv_2101_03364/NoThreeEigenvalues.lean) | Sec. 4 (Thm 4.2) | `theorem_4_2_no_three_distinct_eigenvalues`, `theorem_4_2_disconnected_witness` |
| [`CospectralFamilies.lean`](Papers/arxiv_2101_03364/CospectralFamilies.lean) | Sec. 5 (Thm 5.1, Ex. 5.1) | `cospectralSeqOne`, `cospectralSeqTwo`, `charpoly_seidelQuotientMatrix_cospectralSeqOne`, `charpoly_seidelQuotientMatrix_cospectralSeqTwo`, `theorem_5_1_cospectral`, `theorem_5_1_nonisomorphic`, `example_5_1_cospectral_nonisomorphic_four` |

## Formalization Notes

All references below are to the compiled body of `Seidel_Threshold_21_01_09_RM.tex` (`arXiv:2101.03364v1`). Four repairable statement or numerical discrepancies in the compiled source are documented with compiling Lean counterexamples and repaired theorems under standard Lean axioms:

1. **Example 2.1 (`Seidel_Threshold_21_01_09_RM.tex:195`, `arXiv:2101.03364v1`) — Fifth and sixth Mikkawy pivots for `001111`**: For `b = 001111`, the printed pivots are `d_5 = 30 / 11` and `d_6 = -11 / 30`, whereas Mikkawy's recurrence from `d_4 = 11 / 8` and `β_6 = -1` gives `d_5 = 2 - 8 / 11 = 14 / 11` and `d_6 = -11 / 14` (leaving `d_5 * d_6 = -1` and `det(S) = 11` unchanged). Witnessed by `Papers.arxiv_2101_03364.example_2_1_printed_counterexample`, with true pivots and determinant proved in `Papers.arxiv_2101_03364.example_2_1_pivots` and `Papers.arxiv_2101_03364.example_2_1_det`.
2. **Theorem 2.2 / `` (`Seidel_Threshold_21_01_09_RM.tex:200,298`, `arXiv:2101.03364v1`) — Extraneous factor of `2` in the characteristic polynomial recurrence**: The displayed recurrence prints `Φ_r(x) = 2(x + β_{r-1})Φ_{r-1}(x) - 2(x + β_{r-1})^2 Φ_{r-2}(x)`, whereas lines 249 and 285 of the proof derive `2(x + β_{r-1})Φ_{r-1}(x) - (x + β_{r-1})^2 Φ_{r-2}(x)` without the factor `2` in the second term. Witnessed on the connected 3-vertex threshold graph `001` (`P_3`, `r = 3`) by `Papers.arxiv_2101_03364.theorem_2_2_printed_counterexample`, and repaired for all `3 ≤ r ≤ b.length` in `Papers.arxiv_2101_03364.theorem_2_2_seidel_charpoly_rec`.
3. **Theorem 4.3 (`Seidel_Threshold_21_01_09_RM.tex:627-641`, `arXiv:2101.03364v1`) — Two additional `k = 2` families with `4` distinct Seidel eigenvalues**: The printed characterization lists `0^{s_1} 1^{t_1}` (`s_1, t_1 > 1`) and `0 1^{t_1} 0^{s_2} 1`, omitting `0 1^{t_1} 0 1^{t_2}` (`t_1 ≥ 1, t_2 > 1`, where `s_1 = s_2 = 1` gives `n_{-1}(S) = 0`) and `0^{s_1} 1 0^{s_2} 1` (`s_1 > 1, s_2 ≥ 1`, where `t_1 = t_2 = 1` gives `n_{+1}(S) = 0`). Witnessed on `01011` (`0 1^1 0^1 1^2`, with `4` distinct eigenvalues `{1, -3, (1 ± √17) / 2}`) by `Papers.arxiv_2101_03364.theorem_4_3_printed_counterexample`, with the complete four-family equivalence proved in `Papers.arxiv_2101_03364.theorem_4_3_four_distinct_eigenvalues`.
4. **Theorem 4.4 (`Seidel_Threshold_21_01_09_RM.tex:645-653`, `arXiv:2101.03364v1`) — Missing `s_2 > 1` and `t_1 > 1` guards for `5` distinct Seidel eigenvalues**: The printed families `0 1^{t_1} 0^{s_2} 1^{t_2}` (`t_2 > 1`) and `0^{s_1} 1^{t_1} 0^{s_2} 1` (`s_1 > 1`) drop to `4` distinct eigenvalues when `s_2 = 1` or `t_1 = 1` respectively (as reflected in the multiplicities `s_2 - 1` and `t_1 - 1` on lines 650–651). Witnessed on `01011` by `Papers.arxiv_2101_03364.theorem_4_4_printed_counterexample`, and repaired with `1 < s_2 ∧ 1 < t_2` and `1 < s_1 ∧ 1 < t_1` in `Papers.arxiv_2101_03364.theorem_4_4_five_distinct_eigenvalues`.
