# Norms of Inclusions Between Some Spaces of Analytic Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrián Llinares, *Norms of inclusions between some spaces of analytic functions* (`arXiv:2107.11315`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized megatheorems. All declarations live inside `namespace Papers.arxiv_2107_11315` and are built on the canonical `PaperLib` carriers `Complex.DiskBlochSpace`, `Complex.NormalizedWeightedBergmanSpace`, `Complex.DiskWeightedBergmanSpace`, `Complex.normalizedWeightedDiskAreaMeasure`, `Complex.weightedDiskAreaMeasure`, `Complex.diskIntegralMeanLp`, `Complex.DiskHardySpace.radialMean`, `Complex.diskMoebius`, `Complex.diskTaylorCoeff`, and `Real.eulerBeta`.

## Source & Attribution

- **Title**: *Norms of inclusions between some spaces of analytic functions*
- **Author(s)**: Adrián Llinares
- **Copyright**: Copyright © 2021 Adrián Llinares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11315 (`arXiv:2107.11315v2`); DOI: https://doi.org/10.1007/s43037-021-00161-7; Banach J. Math. Anal. 16, 9 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Every theorem in `Papers.arxiv_2107_11315` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open conjecture**: Conjecture 3.9 is stated as a `Prop` predicate `Papers.arxiv_2107_11315.blochBergmanAsymptoticConjecture` (not assumed by any proved theorem).
- **Numerical remark**: Section 3 (compiled `.tex` lines 519–523) includes a numerical observation computed via Wolfram Alpha showing that $f(z) = \frac{1}{2}\log\frac{1+z}{1-z}$ has $\|f\|_{A^{25/4}}^{25/4} > 1$ (so $p_0 < 25/4$); this numerical check is noted as empirical software evaluation and is not formalized as a theorem.

## Module Map & Results

Exported via `Papers/arxiv_2107_11315.lean`:

| Module | Source section / results | Key declarations (`Papers.arxiv_2107_11315`) |
|:--- |:--- |:--- |
| `WeightedBergman.lean` | Section 1 canonical carrier bridges (`Complex.normalizedWeightedDiskAreaMeasure`, `Complex.diskIntegralMeanLp`, `Complex.NormalizedWeightedBergmanSpace`, `Real.eulerBeta`, `Complex.diskMoebius`), Lemma A (pointwise estimates in $A_\alpha^p$) | `normalizedWeightedDiskAreaMeasure_eq_smul`, `diskIntegralMeanLp_mono`, `norm_normalizedBergman_rpow_eq_integral`, `norm_le_norm_of_le_exponent`, `eulerBeta_eq_integral`, `two_div_eulerBeta_half_add_one_strictMono`, `deriv_diskMoebius`, `bergmanPointwiseKernel`, `bergman_pointwise_bound`, `bergman_pointwise_eq_iff` |
| `BesovInclusion.lean` | Section 1 $B^q$ / $B^1$, Proposition 2.1, Remark 2.2 | `InBesovQ`, `besovDerivBergman`, `besovDerivNorm`, `besovNormOne`, `besovNormTwo`, `InBesovOne`, `besovOneNorm`, `inBesovOne_diskMoebius`, `besovOneNorm_diskMoebius`, `norm_toBlochOfInBesovQ_le_besovNormOne`, `norm_toBlochOfInBesovQ_le_besovNormTwo`, `eq_extremal_of_norm_bloch_eq_besovNormOne`, `eq_extremal_of_norm_bloch_eq_besovNormTwo`, `norm_bloch_eq_besovNormOne_extremalLinear`, `norm_bloch_eq_besovNormOne_extremalMobius`, `norm_bloch_eq_besovNormTwo_extremalLinear_iff`, `norm_bloch_eq_besovNormTwo_extremalMobius_iff`, `norm_toBlochOfInBesovOne_le`, `sSup_norm_bloch_besovOneNorm_eq_two`, `eq_zero_of_norm_bloch_eq_two_mul_besovOneNorm` |
| `BlochCompactness.lean` | Section 3 Eq. (3.1), Lemma 3.1, Eq. (3.2), Eq. (3.4), Lemma B | `bloch_norm_sub_zero_le`, `integrable_norm_rpow_of_bloch`, `blochToNormalizedBergman`, `exists_subseq_tendsto_bergmanNorm_of_norm_le_one`, `blochToWeightedBergmanCLM`, `isCompact_closure_blochToWeightedBergmanCLM_closedBall`, `blochBergmanNorm`, `blochBergmanNormZero`, `exists_extremal_blochBergmanNorm`, `exists_extremal_blochBergmanNormZero`, `blochBergmanNorm_eq_max_one_blochBergmanNormZero`, `blochBergmanNormZero_strictMono`, `tendsto_bergmanNorm_atTop_of_bddAbove`, `tendsto_bergmanNorm_atTop_of_not_bddAbove`, `tendsto_blochBergmanNorm_atTop`, `chebyshev_integral_ineq` |
| `BlochLowerBound.lean` | Section 3 lower bound test function $f(z) = -\frac{1}{2}\log(1 - z)$ | `negHalfLogOneSub`, `norm_negHalfLogOneSub`, `lowerBoundConst`, `bergmanNorm_negHalfLogOneSub_rpow_ge`, `tendsto_lowerBound_rpow_div`, `exists_pos_mul_le_bergmanNorm_negHalfLogOneSub` |
| `BlochGrowthAndContractivity.lean` | Section 3 Eq. (3.3), Theorem 3.2 | `deriv_diskIntegralMeanLp_rpow_le`, `bergmanNorm_le_eulerBeta_mul_seminorm`, `diskIntegralMeanLp_rpow_chebyshev_eq_of_bergmanNorm_eq`, `blochBergmanNormZero_le_eulerBeta_mul`, `blochBergmanNorm_le_max_eulerBeta_mul`, `growth_order_blochBergmanNorm`, `growth_order_blochBergmanNormZero` |
| `BlochContractivity.lean` | Section 3 Theorem 3.3 | `seminorm_eq_zero_of_one_sub_sq_mul_norm_deriv_eqOn`, `bergmanNorm_le_norm_of_le_two_div_eulerBeta`, `bergmanNorm_eq_norm_iff_of_le_two_div_eulerBeta`, `blochBergmanNorm_eq_one_of_le_two_div_eulerBeta` |
| `BlochContractivityTwo.lean` | Section 3 Theorem 3.4, Corollary 3.5 | `bergmanNorm_two_sq_le`, `bergmanNorm_two_le_norm`, `bergmanNorm_two_eq_norm_iff`, `blochBergmanNorm_two_eq_one`, `exists_contractivity_exponent_gt` |
| `WeightedParseval.lean` | Section 3 Lemma 3.6 on `Complex.diskTaylorCoeff` | `diskTaylorCoeff_deriv`, `circleAverage_norm_sq_eq_tsum`, `bergmanNorm_two_lintegral_eq_tsum`, `weighted_deriv_sq_lintegral_eq_tsum`, `hasSum_weighted_deriv_sq`, `lemma_parseval_weighted_deriv`, `lemma_parseval_vanishing_bound` |
| `BlochAsymptotics.lean` | Section 3 Theorem 3.7, Corollary 3.8, Conjecture 3.9 | `blochBergmanNormZero_two_mul_nat_le`, `limsup_blochBergmanNorm_div_le`, `liminf_blochBergmanNorm_div_ge`, `blochBergmanAsymptoticConjecture`, `blochBergmanAsymptoticConjecture_iff` |
| `ExtremalEquation.lean` | Section 3 conformal invariance (`Complex.diskMoebius`), Theorem 3.10 | `compDiskMoebius`, `seminorm_compDiskMoebius`, `extremalVariation`, `norm_extremalVariation`, `integral_norm_rpow_extremalVariation`, `extremal_integral_equation` |

## Verification

Build and check all modules under Lean 4:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2107_11315'
lake exe axioms --module 'Papers.arxiv_2107_11315'
```
