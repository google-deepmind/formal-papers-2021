# Formalization of arXiv:2112.12965

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, algorithms, and performance guarantees from *Error-bounded Approximate Time Series Joins Using Compact Dictionary Representations of Time Series* (`arXiv:2112.12965`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Error-bounded Approximate Time Series Joins Using Compact Dictionary Representations of Time Series*
- **Author(s)**: Chin-Chia Michael Yeh, Yan Zheng, Junpeng Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh
- **Copyright**: Copyright © 2021 Chin-Chia Michael Yeh, Yan Zheng, Junpeng Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12965 (`arXiv:2112.12965`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, problem formulations, algorithms, theoretical guarantees, and analytical claims in Sections 2 and 3 of `main.tex` (`arXiv:2112.12965`), modeled on Mathlib's `EuclideanSpace ℝ (Fin n)` with canonical connections to `Metric.infDist` and `Metric.hausdorffDist`. Section 4 (*Empirical Evaluation*: runtime measurements, ECG/pedestrian benchmarks, and plots) consists of empirical experiments and is outside the scope of this formalization.

## Module Overview

- `Papers.arxiv_2112_12965.Defs` (`Papers/arxiv_2112_12965/Defs.lean`): Definitions 1–10 (`TimeSeries`, `subsequence`, `allSubsequencesVec`, `allSubsequencesSet`, `distanceProfile`, `isNearestNeighbor`, `isOneNNJoin`, `similarityJoinSet`, `matrixProfile`, `matrixProfileSim`, `DictEntry`, `Dictionary`, `dictAllSubsequences`, `nnDist`, `nnSim`, `maxError`), Guarantees 1–2 (`NoFalseNegativeGuarantee`, `MaxErrorGuarantee`), discord predicates (`IsDiscord`, `IsStrictDiscord`), and exact identifications `nnDist_dist_eq_infDist` and `maxError_dist_eq_hausdorffDist`.
- `Papers.arxiv_2112_12965.Metrics` (`Papers/arxiv_2112_12965/Metrics.lean`): `$z$-normalized` Euclidean distance (`zNormDist`) and Pearson correlation coefficient (`pearsonCorr`), proving pseudometric axioms, positive affine invariance (`zNormalize_affine`, `zNormDist_affine`), the Cauchy–Schwarz bound `|pearsonCorr x y| ≤ 1`, the exact identity `zNormDist x y = √(2 m (1 - pearsonCorr x y))`, and exact order-reversing equivalence (`pearsonCorr_le_iff_zNormDist_ge`).
- `Papers.arxiv_2112_12965.Guarantees` (`Papers/arxiv_2112_12965/Guarantees.lean`): Lemma 1 and Guarantee 1 (`lemma_no_false_negative`, `no_false_negative_guarantee`, plus similarity/Pearson duals `lemma_no_false_negative_similarity`, `lemma_no_false_negative_pearson`), Lemma 2 and Guarantee 2 (`lemma_max_error`, `abs_approxMatrixProfile_sub_matrixProfile_le`, `max_error_guarantee`, specialized to Euclidean and `$z$-normalized` distances), Problem Statement vector-norm bound (`norm_approxMatrixProfile_sub_matrixProfile_le`), and exact time series discord certification (`approxError`, `exact_eq_approx_sub_error`, `exact_discord_of_approx_gap_gt`, `exact_discord_of_second_largest_gap_gt`, `exact_discord_of_dictionary_gap_gt`).
- `Papers.arxiv_2112_12965.Algorithms` (`Papers/arxiv_2112_12965/Algorithms.lean`): Algorithm 2 (`joinDictionary`) and its exact equivalence with `approxMatrixProfile` (`joinDictionary_eq_approxMatrixProfile`) plus work-sum identity (`joinDictionary_work_sum`); Algorithm 1 (`learnDictionary`, `selfJoinMatrixProfile`, `processedMatrixProfile`, `memoryTermCond`, `maxErrorTermCond`), Proposition 1 (`proposition_dictAllSubsequences_subset`), merged distance profile invariant (`learnDictionary_mergedDP_eq_nnDist`), end-to-end Guarantees 1–2 (`learnDictionary_join_no_false_negative`, `learnDictionary_join_max_error`); context-window extension and overlap merging (`Slice`, `Slice.extendContext`, `Slice.merge`, `dictAllSubsequences_slicesToDictionary_subset`, `merge_len_lt_add_of_overlap`, `maxError_merge_le`); and the sharp exclusion-zone iteration bound (`exclusion_zone_card_le`, `exclusion_zone_card_mul_le`, `learnDictionary_iterations_le`, `exclusion_zone_bound_attained`, `exclusion_zone_exceeds_n_div_m_counterexample`).
- `Papers.arxiv_2112_12965.Witnesses` (`Papers/arxiv_2112_12965/Witnesses.lean`): concrete intended-domain witnesses, including an actual 3-iteration execution of Algorithm 1 on a 10-point time series (`learnDictionary_exceeds_n_div_m_counterexample`), joint non-vacuity of Guarantees 1–2, Algorithm 2, and exact discord certification (`witness_joint_guarantees_and_exact_discord`), boundary sharpness examples (`sharpness_discord_gap_eq_maxError`, `sharpness_discord_gap_lt_maxError`), and concrete witnesses for `zNormDist`/`pearsonCorr` and overlap merging.
- `Papers.arxiv_2112_12965` (`Papers/arxiv_2112_12965.lean`): root umbrella re-exporting all submodules.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2112_12965` |
| :--- | :--- |
| Definition 1 (`L150-152`): Time series | `TimeSeries` |
| Definition 2 (`L157-160`): Subsequence | `subsequence` |
| Definition 3 (`L165-168`): All-subsequences set | `allSubsequencesVec`, `allSubsequencesSet` |
| Definition 4 (`L173-175`): Distance profile | `distanceProfile` |
| Section 2.1 (`L177-178`): $z$-normalized Euclidean distance & Pearson correlation | `zNormalize`, `zNormDist`, `pearsonCorr`, `zNormDist_eq_sqrt_pearsonCorr` |
| Definition 5 (`L205-207`): 1NN-join function | `isNearestNeighbor`, `isOneNNJoin`, `isOneNNJoinSim` |
| Definition 6 (`L211-213`): Similarity join set | `similarityJoinSet` |
| Definition 7 (`def:matrix_pro`, `L217-221`): Matrix profile | `matrixProfile`, `matrixProfileSim`, `dist_eq_matrixProfile_of_isOneNNJoin` |
| Problem Statement (`L247-249`): Approximate join norm error | `approxMatrixProfile`, `norm_approxMatrixProfile_sub_matrixProfile_le` |
| Guarantee 1 (`gua:false`, `L256-259`, `L261`): No false negative | `NoFalseNegativeGuarantee`, `no_false_negative_guarantee`, `lemma_no_false_negative_similarity` |
| Guarantee 2 (`gua:error`, `L268-271`): Max error guarantee | `MaxErrorGuarantee`, `max_error_guarantee` |
| Section 2.1 (`L274-302`, Eqs. (1)–(2)): Exact discord discovery | `IsDiscord`, `IsStrictDiscord`, `approxError`, `exact_eq_approx_sub_error`, `exact_discord_of_approx_gap_gt`, `exact_discord_of_second_largest_gap_gt`, `exact_discord_of_dictionary_gap_gt` |
| Algorithm 1 (`alg:dictionary`, `L339-376`): Dictionary learning | `selfJoinMatrixProfile`, `processedMatrixProfile`, `learnDictionary`, `memoryTermCond`, `maxErrorTermCond`, `learnDictionary_mergedDP_eq_nnDist` |
| Section 3.1 (`L427-454`, Fig. 6): Context windows & overlap merging | `Slice`, `Slice.extendContext`, `Slice.merge`, `dictAllSubsequences_slicesToDictionary_subset`, `merge_len_lt_add_of_overlap`, `maxError_merge_le` |
| Section 3.1 (`L469-474`): Exclusion-zone iteration bound | `exclusion_zone_card_le`, `exclusion_zone_card_mul_le`, `learnDictionary_iterations_le`, `exclusion_zone_bound_attained` |
| Algorithm 2 (`alg:dict_join`, `L481-498`, `L530-531`): Dictionary join | `joinDictionary`, `joinDictionary_eq_approxMatrixProfile`, `joinDictionary_work_sum` |
| Definition 8 (`L538-540`): Dictionary all-subsequences set | `DictEntry`, `Dictionary`, `dictAllSubsequences` |
| Definition 9 (`L546-548`): `NNDist` | `nnDist`, `nnSim`, `nnDist_dist_eq_infDist` |
| Lemma 1 (`lem:false`, `L555-558`): No false negative lemma | `lemma_no_false_negative`, `learnDictionary_join_no_false_negative` |
| Proposition 1 (`prop:false`, `L562-565`): Subset property | `proposition_dictAllSubsequences_subset`, `dictAllSubsequences_slicesToDictionary_subset` |
| Definition 10 (`L584-586`): Theoretical max error `e_max` | `maxError`, `maxError_anti`, `maxError_dist_eq_hausdorffDist` |
| Lemma 2 (`lem:error`, `L590-593`): Max error lemma | `lemma_max_error`, `lemma_max_error_euclidean`, `lemma_max_error_zNorm`, `learnDictionary_join_max_error` |

## Formalization Notes

- **Exclusion-zone iteration bound (`main.tex:471`, `arXiv:2112.12965`)**: Section 3.1 states that using an exclusion zone of length $m$ ($\pm m/2$) in line 10 of Algorithm 1 limits the maximum possible number of iterations $n_{\mathrm{iter}}$ to $n / m$. Because two exclusion zones $[i - \lfloor m/2 \rfloor, i + \lfloor m/2 \rfloor]$ and $[j - \lfloor m/2 \rfloor, j + \lfloor m/2 \rfloor]$ may overlap while their centers remain mutually unexcluded whenever $|i - j| \ge \lfloor m/2 \rfloor + 1$, the sharp upper bound on pairwise non-excluded iterations is $\lfloor (n - m) / (\lfloor m/2 \rfloor + 1) \rfloor + 1 \le 2n / m - 1$ (`Papers.arxiv_2112_12965.exclusion_zone_card_le`, `Papers.arxiv_2112_12965.exclusion_zone_card_mul_le`, `Papers.arxiv_2112_12965.learnDictionary_iterations_le`), which is attained for all $m \le n$ (`Papers.arxiv_2112_12965.exclusion_zone_bound_attained`). At $n = 10$ and $m = 4$, `Papers.arxiv_2112_12965.exclusion_zone_exceeds_n_div_m_counterexample` and `Papers.arxiv_2112_12965.learnDictionary_exceeds_n_div_m_counterexample` exhibit an explicit 10-point time series on which Algorithm 1 executes $3 > 10 / 4 = 2.5$ non-excluded iterations (choosing start indices $0, 6, 3$). The paper's asymptotic conclusions $n_{\mathrm{iter}} = O(n / m)$ and $O(\max(n^2, n_{\mathrm{iter}} n \log n)) = O(n^2)$ (for $m \ge \log n$) hold unchanged.
