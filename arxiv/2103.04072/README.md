# Approximations of the Complete Elliptic Integral of the First Kind by Inverse Hyperbolic Tangent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Song-Liang Qiu, Qi Bao, Xiao-Yan Ma, and Hong-Biao Jiang, *"On a Conjecture Concerning the Approximates of Complete Elliptic Integral of the First Kind by Inverse Hyperbolic Tangent"* (`arXiv:2103.04072v1`).

## Formalization Notes

None; all proved theorems, lemmas, corollaries, and Section 5 remarks match the source manuscript without statement adjustments.

## Source & Attribution

- **Title**: *On a Conjecture Concerning the Approximates of Complete Elliptic Integral of the First Kind by Inverse Hyperbolic Tangent*
- **Author(s)**: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma, Hong-Biao Jiang
- **Copyright**: Copyright © 2021 Song-Liang Qiu, Qi Bao, Xiao-Yan Ma, Hong-Biao Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04072v1 (`arXiv:2103.04072v1`, submitted 2021-03-06); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, auxiliary lemmas, propositions, theorems, corollaries, and remarks in Sections 1–5 of `arXiv:2103.04072v1` (submitted 2021-03-06):
  - **Section 1 & Section 4**: Theorem 1.6 (`strictMonoOn_funGParam_iff`, `strictAntiOn_funGParam_iff`, boundary limits, convexity/concavity of $g$), Theorem 1.7(1)–(3) (`strictMonoOn_funF`, `image_funF_Ioo`, `strictMonoOn_funG`, `image_funG_Ioo`, `legendreK_artanh_pow_bounds_iff`, `legendreK_artanh_pow_bounds_exp`, resolving Question 1.3 and proving Conjecture 1.4), and Theorem 1.8(1)–(5) (`strictConcaveOn_funH1` resolving Question 1.5, monotonicity and ranges of $h_2, h_3, h_4$, sharp two-sided bounds on $2\mathscr{K}(r)/\pi$, and best-constant optimality).
  - **Section 2**: Lemmas 2.1(1)–(10), 2.2(1)–(3), 2.3 (positivity of coefficients $b_n$ and higher-order monotonicity of $f_{18}$), and 2.4 (monotonicity and limits of $c_n$, $\tilde{c}_n$, and $d_n$).
  - **Section 3**: Theorem 3.1 (monotonicity and range of $f_{19}$ and bounds on $\mathscr{E}(r)/\mathscr{K}(r)$), Theorem 3.2(1)–(4) (monotonicity, convexity, and ranges of $f_{20}\text{--}f_{24}$ and quartic polynomial bounds for $f_{25}$), and Corollary 3.3 (monotonicity, range, and best-constant bounds for $f_{25}$).
  - **Section 5**: Remarks 5(ii)–(vi), including the unique crossing between the two lower bounds (`exists_unique_crossing_Ineq1_Ineq2`), monotonicity and range of $h_6$ and $h_7$, comparison against concavity bounds (`funh8_pos`, `lower_bounds_better_than_Bound1OfK`), non-comparability of lower and upper bounds (`exists_pos_neg_funh9`, `exists_neg_pos_funh10`), and the conditional inequalities `conjecture5_1_implies_IneqConj1` and `conjecture5_1_implies_IneqConj2` assuming the open conjecture `Conjecture5_1`.
- **Axioms & Conditional Statements**: Every declaration in `Papers/arxiv_2103_04072.lean` and `Papers/arxiv_2103_04072/*.lean` is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Because Conjecture 5.1 is stated as an open conjecture in the paper, `conjecture5_1_implies_IneqConj1` and `conjecture5_1_implies_IneqConj2` take `(h : Conjecture5_1)` as an explicit hypothesis; all other theorems and corollaries are proved unconditionally under standard Lean axioms.
- **Canonical Carriers**: Stated directly on `TauCeti.Real.legendreK`, `TauCeti.Real.legendreEc`, `Real.artanh`, `ordinaryHypergeometric`, and `Real.centralBinomHalf`, reusing monotone-ratio criteria from `PaperLib.Analysis.MonotoneRatio.LHopital` and `PaperLib.Analysis.MonotoneRatio.BiernackiKrzyz`.

## Module Overview

| Module | Source Reference | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_04072.lean` | Paper root | Re-exports all 11 submodules in `Papers.arxiv_2103_04072` |
| `Papers/arxiv_2103_04072/Defs.lean` | Sections 1–5 | `seqA`, `seqATilde`, `funF0`, `funF1`, `funG0`, `funG1`, `funG`, `funF`, `funGParam`, `funG1Sec1`–`funG4Sec1`, `funH1`–`funH4`, `polyP1`–`polyP4`, `polyP`, `polyQ`, `constAlpha`, `constBeta`, `constDelta`, `constEta`, `funf1`–`funf25`, `seqB`, `seqC`, `seqCTilde`, `seqD`, `funh5`–`funh13`, `HasPosEvenSeriesOnUnit`, `Conjecture5_1` |
| `Papers/arxiv_2103_04072/Background.lean` | Section 1, equations (1.1)–(1.5) | `hasSum_two_div_pi_mul_legendreK`, `hasSum_two_div_pi_mul_legendreEc`, `hasSum_artanh_div`, `strictAntiOn_funH1`, `image_funH1_Ioo`, `strictAntiOn_funH5`–`strictAntiOn_funH7` |
| `Papers/arxiv_2103_04072/PreliminariesA.lean` | Section 2, Lemma 2.1(1)–(6) | `iteratedDeriv_pos_of_hasSum_even`, `strictMonoOn_funf1`–`image_funf6_Ioo`, `convexOn_funf1`, `convexOn_funf5` |
| `Papers/arxiv_2103_04072/PreliminariesA2.lean` | Section 2, Lemma 2.1(7)–(10) | `strictMonoOn_funf7`–`image_funf9_Ioo`, `funf10_gt`, `funf11_gt`, `funf12_lt`, `iteratedDeriv_funf13_pos`, `strictMonoOn_funf13`, `image_funf13_Ioo`, `iteratedDeriv_funf14_pos`, `strictMonoOn_funf14`, `image_funf14_Ioo` |
| `Papers/arxiv_2103_04072/PreliminariesB.lean` | Section 2, Lemma 2.2(1)–(3) | `strictMonoOn_funf15`, `image_funf15_Ioo`, `strictMonoOn_funf16`, `image_funf16_Ioo`, `strictMonoOn_funf17`, `image_funf17_Ioo` |
| `Papers/arxiv_2103_04072/PreliminariesC.lean` | Section 2, Lemmas 2.3–2.4 | `seqB_eq`, `seqB_pos`, `hasSum_funf18`, `iteratedDeriv_funf18_pos`, `strictMonoOn_funf18`, `image_funf18_Ioo`, `strictAnti_seqC`, `tendsto_seqC_atTop`, `strictAnti_seqCTilde`, `tendsto_seqCTilde_atTop`, `seqCTilde_lt_one_div_180`, `strictMono_seqD`, `tendsto_seqD_atTop` |
| `Papers/arxiv_2103_04072/EllipticInequalitiesA.lean` | Section 3, Theorems 3.1 & 3.2(1) | `strictMonoOn_funf19`, `image_funf19_Ioo`, `legendreEc_div_legendreK_bounds`, `strictMonoOn_funf20`, `convexOn_funf20`, `image_funf20_Ioo`, `strictMonoOn_funf21`, `convexOn_funf21`, `image_funf21_Ioo` |
| `Papers/arxiv_2103_04072/EllipticInequalitiesB.lean` | Section 3, Theorem 3.2(2)–(4) & Corollary 3.3 | `strictMonoOn_funf22`, `image_funf22_Ioo`, `strictAntiOn_funf23`, `image_funf23_Ioo`, `strictMonoOn_funf24`, `image_funf24_Ioo`, `funf25_bounds_of_polyP4`, `strictMonoOn_funf25`, `image_funf25_Ioo`, `legendreK_sub_legendreEc_div_bounds`, `best_lower_const_Ineqf25`, `best_upper_const_Ineqf25` |
| `Papers/arxiv_2103_04072/MainTheorems12.lean` | Sections 1 & 4, Theorems 1.6 & 1.7(1)–(3) | `strictMonoOn_funGParam_iff`, `strictAntiOn_funGParam_iff`, `convexOn_funGParam`, `concaveOn_funGParam`, `strictMonoOn_funF`, `image_funF_Ioo`, `strictMonoOn_funG`, `image_funG_Ioo`, `legendreK_artanh_pow_bounds_iff`, `legendreK_artanh_pow_bounds_exp` |
| `Papers/arxiv_2103_04072/MainTheorem3.lean` | Sections 1 & 4, Question 1.5 & Theorem 1.8(1)–(5) | `strictConcaveOn_funH1`, `concaveOn_funH1`, `strictMonoOn_funH2`–`strictMonoOn_funH4`, `image_funH2_Ioo`–`image_funH4_Ioo`, `two_div_pi_mul_legendreK_bounds_series`, `two_div_pi_mul_legendreK_bounds_polyP3`, `two_div_pi_mul_legendreK_bounds_quartic`, `best_lower_const_K_arth2`, `best_upper_const_K_arth2`, `best_lower_const_K_arth3`, `best_upper_const_K_arth3` |
| `Papers/arxiv_2103_04072/ConcludingRemarks.lean` | Section 5, Remarks 5(ii)–(vi) | `strictMonoOn_funh5`, `image_funh5_Ioo`, `exists_unique_crossing_Ineq1_Ineq2`, `strictAntiOn_funh6`, `image_funh6_Ioo`, `legendreK_bounds_of_concave_funH1`, `strictAntiOn_funh7`, `image_funh7_Ioo`, `funh8_pos`, `lower_bounds_better_than_Bound1OfK`, `exists_pos_neg_funh9`, `exists_neg_pos_funh10`, `conjecture5_1_implies_IneqConj1`, `conjecture5_1_implies_IneqConj2` |
