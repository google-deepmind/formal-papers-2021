# Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Palash Sarkar, Sudhan Majhi, Zilong Liu
- **Title**: *Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths*
- **Source**: `arXiv:2104.10062v1` (https://arxiv.org/abs/2104.10062)
- **Namespace**: `Papers.arxiv_2104_10062`

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Palash Sarkar, Sudhan Majhi, Zilong Liu,
*"Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths"*,
`arXiv:2104.10062v1` (https://arxiv.org/abs/2104.10062). Original paper copyright (c) 2021 the
author(s), licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/, full legal code at
https://creativecommons.org/licenses/by/4.0/legalcode) and provided without warranties.
Modifications: the paper's mathematical definitions, lemmas, theorem, examples, and proofs have
been translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope

All definitions, lemmas, theorems, remarks, and examples from the paper are formalized inside
`namespace Papers.arxiv_2104_10062` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Aperiodic Cross-/Auto-Correlation (Eq. (1)) | `Papers/arxiv_2104_10062/Correlation.lean` | `aperiodicCrossCorr`, `aperiodicAutoCorr`, `aperiodicCrossCorr_eq_sum_filter`, `aperiodicCrossCorr_neg`, `aperiodicCrossCorr_star` |
| Section II: Code ACCF, Definition 1 (ZCCS & CCC, Eqs. (3)–(4)), Optimality | `Papers/arxiv_2104_10062/Correlation.lean` | `codeCrossCorr`, `codeCrossCorr_eq_paperLib`, `conjCode`, `IsZCCS`, `isZCCS_iff_isTypeIZCCS`, `IsZCCS.codeCrossCorr_eq`, `IsCCC`, `IsOptimalZCCS` |
| Section II-A: Binary Vectors, GBFs, Reversal $\tilde{f}$, ANF Expansion, Order & Graph $G(f)$ | `Papers/arxiv_2104_10062/GeneralizedBoolean.lean` | `vecToNat`, `binaryVec`, `binaryVecEquiv`, `vecCompl`, `gbfReversal`, `monomial`, `anfCoeff`, `sum_anfCoeff_mul_monomial`, `existsUnique_monomial_expansion`, `GeneralizedBooleanFunction`, `gbfOrder`, `IsSecondOrderGBF`, `gbfExampleZMod3`, `gbfGraph`, `gbfEdgeWeight` |
| Section II-A: Complex Map $\psi(f)$, Codes $C_t, \bar{C}_t$ (Eqs. (6)–(7)), Lemma 1 | `Papers/arxiv_2104_10062/RathinakumarCCC.lean` | `omegaReal`, `omegaZMod`, `omegaZMod_eq_rootOfUnity`, `psiGBF`, `psiGBFCode`, `gbfCtFunc`, `gbfCtBarFunc`, `codeCt`, `codeCtBar`, `PathAfterDeletionData`, `codeCrossCorr_psiGBFCode_codeCt_zero`, `codeCrossCorr_psiGBFCode_codeCt_ne_zero`, `codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar`, `lemma1CodeSet`, `lemma1_ccc` |
| Section II-B: Pseudo-Boolean Functions, $F^\lambda, G^\lambda$ (Eq. (8)), GBF Reduction when $p \mid q$ | `Papers/arxiv_2104_10062/GeneralizedBoolean.lean`, `Papers/arxiv_2104_10062/PseudoBooleanZCCS.lean` | `PseudoBooleanFunction`, `pbfExampleReal`, `pbfExampleReal_not_int_coeff`, `pbfFLambda`, `pbfGLambda`, `gbfFLambdaOfDvd`, `gbfGLambdaOfDvd`, `pbfFLambda_reduces_to_gbf_of_dvd`, `pbfGLambda_reduces_to_gbf_of_dvd` |
| Section III: Lemma 2 (Root-of-Unity Sum) | `Papers/arxiv_2104_10062/PseudoBooleanZCCS.lean` | `lemma2_root_sum`, `sum_omegaReal_sub_self` |
| Section III: PBF Sets $U_t^\lambda, V_t^\lambda$ (Eqs. (9)–(10)), Map $\psi(F)$ (Eqs. (11)–(13)), $\delta = \mathrm{lcm}(p, q)$ Root of Unity, Truncation $\psi_{2^{m+s}-p2^m}$ (Eqs. (14)–(15)) | `Papers/arxiv_2104_10062/PseudoBooleanZCCS.lean` | `pbfUtLambdaFunc`, `pbfVtLambdaFunc`, `codeUtLambda`, `codeVtLambda`, `psiPBF`, `psiPBF_pbfUtLambdaFunc_factor`, `psiPBF_pbfVtLambdaFunc_factor`, `psiPBF_pbfUtLambdaFunc_pow_lcm_eq_one`, `star_psiPBF_pbfVtLambdaFunc_pow_lcm_eq_one`, `mul_two_pow_le_two_pow_add_iff`, `eq8_upper_bound_counterexample`, `psiTrunc`, `psiTruncCode`, `psiTrunc_pbfUtLambdaFunc_eq_blockConcatSeq`, `psiTrunc_pbfVtLambdaFunc_eq_blockConcatSeq` |
| Section III: Theorem 1 (Eqs. (16)–(27)) & Optimality | `Papers/arxiv_2104_10062/PseudoBooleanZCCS.lean` | `theorem1_eq17_zero_corr`, `theorem1_eq18_nonneg_corr`, `theorem1_eq18_neg_corr`, `theorem1_eq18_corr`, `theorem1_eq18_literal_neg_counterexample`, `theorem1_eq20_ne_zero_corr`, `theorem1_eq22_V_corr`, `theorem1_eq28_cross_corr`, `theorem1CodeSet`, `theorem1_zccs`, `theorem1_isTypeIZCCS`, `theorem1_optimal_zccs`, `theorem1CodeSet_pow_lcm_eq_one` |
| Section III: Remark 1 ($p = 2$), Example 1 (Optimal $(12, 8)\text{-ZCCS}_4^{24}$), Remark 2 | `Papers/arxiv_2104_10062/PseudoBooleanZCCS.lean` | `remark1_p_eq_two`, `example1Gbf`, `example1PathData`, `example1_optimal_zccs`, `remark2_concatenation` |

## Formalization Notes

1. **Block-capacity bound ($p \le 2^s$), primality generalization, and codomain typo in Theorem 1 / Remark 2**:
   - In Eq. (8) of the paper, the parameter condition is written as $2 \le p < 2^{s+1}$. Whenever $2^s < p < 2^{s+1}$ (such as $p = 3, s = 1$), one has $p 2^m > 2^{m+s}$, so the truncation $\psi_{2^{m+s}-p2^m}$ (removing the last $2^{m+s} - p 2^m$ components from a length-$2^{m+s}$ sequence) cannot be formed (`eq8_upper_bound_counterexample`). The formalization establishes $p 2^m \le 2^{m+s} \iff p \le 2^s$ (`mul_two_pow_le_two_pow_add_iff`) and uses the exact block-capacity condition $p \le 2^s$, preserving the full strength of Theorem 1 and Remark 2 since any $p \ge 2$ is accommodated by choosing $s = \lceil \log_2 p \rceil$.
   - Lemma 2, Theorem 1, and Remark 2 are proved for arbitrary natural numbers $p$ with $p \le 2^s$ rather than restricting to prime $p \ge 2$, as $0 < |\lambda - \lambda'| < p$ already suffices for $\omega_p^{\lambda - \lambda'} \neq 1$.
   - In the statement of Theorem 1, the paper's typographical codomain $f : \mathbb{Z}_2^m \to \mathbb{Z}_q^m$ is formalized as the intended generalized Boolean function signature $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$.

2. **Shift-domain and inter-block phase repair in Eq. (18)**:
   - In the proof of Theorem 1, Eq. (18) states a cross-block decomposition involving $\tau - 2^m$ for $0 < |\tau| < 2^m$. That $\tau - 2^m$ formula holds for non-negative shifts $0 \le \tau < 2^m$ (`theorem1_eq18_nonneg_corr`), whereas for negative shifts $-2^m < \tau < 0$ the inter-block shift is $\tau + 2^m$ with swapped block phase indices (`theorem1_eq18_neg_corr`), as witnessed by `theorem1_eq18_literal_neg_counterexample`. The full two-sided Eq. (18) decomposition for all $|\tau| < 2^m$ is formalized in `theorem1_eq18_corr`, and the vanishing for all $0 < |\tau| < 2^m$ (`theorem1_eq20_ne_zero_corr`) follows for both signs.
