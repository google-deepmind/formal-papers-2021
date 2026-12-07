# Hausdorff's forgotten proof that almost all numbers are normal

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Edmund Weitz
* **Title**: *Hausdorff's forgotten proof that almost all numbers are normal*
* **Publication**: *Mathematische Semesterberichte* **68**, 273–282 (2021), January 31, 2021
* **Source**: `arXiv:2102.00493v5` (`main.tex`)

## Source & Attribution

- **Title**: *Hausdorff's forgotten proof that almost all numbers are normal*
- **Author(s)**: Edmund Weitz
- **Copyright**: Copyright © 2021 Edmund Weitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00493v5 (`arXiv:2102.00493v5`); DOI: https://doi.org/10.1007/s00591-021-00303-w; Math Semesterber 68, 273-282 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections 2–5 of Weitz's article under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without `sorry`, custom axioms, or unproved external
theorem assumptions. All declarations defined in `Papers/arxiv-2102.00493/` reside strictly inside
`namespace Papers.arxiv_2102_00493`, while foundational definitions and lemmas for radix
expansions, prefix cylinders, digit/word counts, and normality predicates are shared via
`PaperLib.NumberTheory.NormalNumber` on top of Mathlib's Lebesgue measure and real analysis
library.

* **Covered mathematical results**: Every formalizable definition, equation `(1)`–`(5)`, lemma,
  theorem, corollary, footnote remark (such as extension from `[0, 1)` to `[m, m + 1)` and `ℝ`), and
  structural benchmark example in Sections 2–5 is formalized faithfully (`1 < r` / `r : ℤ, 1 < r`).
* **Decimal truncation note for $\pi$**: Section 3 remarks numerically that $\pi$ contains digit `3`
  eight times in its first `50` decimal places (`p_{3,50,\pi} = 8`). Our formal benchmarks certify
  the leading base-`10` and base-`100` digits of $\pi$, the exact 20-digit base-`10` count
  `paperDigitCount 10 Real.pi 3 20 = 3` from Mathlib's certified 20-digit bounds `Real.pi_gt_d20`
  and `Real.pi_lt_d20`, the cylinder membership `π - 3 ∈ [0.141, 0.142)` in Section 5, and all
  structural examples ($1/2$, $1/3$, $0.123\overline{345042}_{10}$, $0.11010111011$), leaving the
  50-digit rational certificate for $\pi$ uncomputed.

## Section-to-Module Mapping

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 ("Almost all") | `Papers/arxiv-2102.00493/AlmostAll.lean` | `Papers.arxiv_2102_00493.IsBoundedInterval`, `Papers.arxiv_2102_00493.IsIntervalCoverNull`, `Papers.arxiv_2102_00493.isIntervalCoverNull_iff_volume_eq_zero`, `Papers.arxiv_2102_00493.countable_isIntervalCoverNull`, `Papers.arxiv_2102_00493.isIntervalCoverNull_iUnion`, `Papers.arxiv_2102_00493.volume_subset_add_sdiff`, `Papers.arxiv_2102_00493.AlmostAllOn`, `Papers.arxiv_2102_00493.almostAllOn_univ_iff_ae`, Section 2 witnesses (`[1, 5]`, `(1, 5)`, `{1, 5}`, `ℚ`) |
| Section 3 ("Normal numbers") | `Papers/arxiv-2102.00493/NormalNumbers.lean` | `Papers.arxiv_2102_00493.paperDigit`, `Papers.arxiv_2102_00493.radixDigitAt`, `Papers.arxiv_2102_00493.existsUnique_radixExpansion_nonneg`, `Papers.arxiv_2102_00493.paperDigitCount`, `Papers.arxiv_2102_00493.isSimplyNormal_iff_tendsto_paperDigitCount`, `Papers.arxiv_2102_00493.isNormalInBase_iff_bounded_shifts`, `Papers.arxiv_2102_00493.paperSubword`, `Papers.arxiv_2102_00493.paperWordCount`, `Papers.arxiv_2102_00493.paperWordCount_eq_card_paperSubword`, `Papers.arxiv_2102_00493.IsNormalInBase.tendsto_paperWordCount_div`, `Papers.arxiv_2102_00493.isAbsolutelyNormal_iff_int`, `Papers.arxiv_2102_00493.not_isNormalInBaseInt_of_rat` |
| Section 3 (Numerical benchmarks) | `Papers/arxiv-2102.00493/NormalBenchmarks.lean` | `Papers.arxiv_2102_00493.paperDigit_ten_pi_one`, `Papers.arxiv_2102_00493.paperDigit_hundred_pi_three`, `Papers.arxiv_2102_00493.paperDigitCount_ten_pi_three_twenty`, `Papers.arxiv_2102_00493.half_improper_binary_eq`, `Papers.arxiv_2102_00493.tendsto_paperDigitCount_four_one_third`, `Papers.arxiv_2102_00493.shiftExampleRat`, `Papers.arxiv_2102_00493.not_isSimplyNormal_shiftExampleRat`, `Papers.arxiv_2102_00493.paperWordCount_word101_binary`, `Papers.arxiv_2102_00493.paperWordCount_word101_decimal` |
| Section 4 ("The main lemma") | `Papers/arxiv-2102.00493/FourthMoment.lean` | `Papers.arxiv_2102_00493.hausdorffPoly`, `Papers.arxiv_2102_00493.hausdorffPoly_eq_sum` (Equation (3)), `Papers.arxiv_2102_00493.hausdorffPoly_zero_eq_pow`, `Papers.arxiv_2102_00493.hausdorffPoly_four_eq_of_le`, `Papers.arxiv_2102_00493.hausdorffPoly_four_eq_zpow`, `Papers.arxiv_2102_00493.sum_choose_fourth_central_moment_eq`, `Papers.arxiv_2102_00493.hausdorffFourthMomentConst`, `Papers.arxiv_2102_00493.sum_choose_fourth_moment_le_hausdorffFourthMomentConst`, `Papers.arxiv_2102_00493.exists_fourth_moment_bound`, `Papers.arxiv_2102_00493.sum_choose_fourth_moment_two_le` (`D(2) = 3 / 16`) |
| Section 5 ("Almost all numbers are normal.") | `Papers/arxiv-2102.00493/BorelNormal.lean` | `Papers.arxiv_2102_00493.pi_sub_three_mem_radixCylinder_dec`, `Papers.arxiv_2102_00493.volume_Ico_paperDigitCount_eq`, `Papers.arxiv_2102_00493.badDigitFreqSet`, `Papers.arxiv_2102_00493.volume_badDigitFreqSet_le_hausdorffFourthMomentConst`, `Papers.arxiv_2102_00493.volume_ioBadDigitFreqSet_eq_zero`, `Papers.arxiv_2102_00493.badDigitSet`, `Papers.arxiv_2102_00493.almostAll_isSimplyNormal`, `Papers.arxiv_2102_00493.ae_isSimplyNormal`, `Papers.arxiv_2102_00493.pow_mul_image_Ico_eq_biUnion`, `Papers.arxiv_2102_00493.almostAll_isNormalInBase`, `Papers.arxiv_2102_00493.ae_isNormalInBase`, `Papers.arxiv_2102_00493.almostAll_isAbsolutelyNormal`, `Papers.arxiv_2102_00493.ae_isAbsolutelyNormal`, `Papers.arxiv_2102_00493.volume_Ico_isAbsolutelyNormal_eq_one`, `Papers.arxiv_2102_00493.exists_isAbsolutelyNormal_Ico` |
| Paper umbrella | `Papers/arxiv-2102.00493.lean` | Publicly exports all five modules above |

## Building

```bash
lake build
```
