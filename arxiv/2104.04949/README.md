# Formalization of arXiv:2104.04949v1 — *Generalized Hilbert series operators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: Generalized Hilbert series operators
- **Authors**: Jianjun Jin and Shuan Tang
- **Copyright**: Copyright © 2021 Jianjun Jin and Shuan Tang (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2104.04949](https://arxiv.org/abs/2104.04949) (`arXiv:2104.04949v1`, 11 April 2021; published in *Filomat* 35 (2021), no. 13, 4577–4586; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2104_04949.lean` and `Papers/arxiv_2104_04949/`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint by translating its definitions, theorems, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2104_04949.lean` (`Papers.arxiv_2104_04949`)
- **Mathematical scope**: Complete formalization of all definitions, propositions, theorems, and corollaries in `arXiv:2104.04949v1` (Sections 1–3), strictly inside `namespace Papers.arxiv_2104_04949`. Positive Borel measures on $[0, 1)$ in Theorem 1.3 are modeled canonically as locally finite Borel measures (`[IsLocallyFiniteMeasure μ]`) on `Set.Ico (0 : ℝ) 1` (so compact subintervals $[0, r] \subset [0, 1)$ carry finite mass while the total mass $\mu([0, 1))$ need not be assumed finite a priori).

## Mathematical Overview

1. **Weighted Sequence Spaces, Borel Moments, Carleson Measures & Operators (`Defs.lean`)**:
   - Models the weighted sequence space $l_\alpha^p$ over $\mathbb{N}^+$ (`ℕ+`) both via the explicit summability predicate `Papers.arxiv_2104_04949.MemWeightedLp` and norm `Papers.arxiv_2104_04949.weightedLpNorm` and via Mathlib's Banach space `Papers.arxiv_2104_04949.WeightedSeqLp` (`MeasureTheory.Lp ℝ (ENNReal.ofReal p) (weightedSeqMeasure α)`), linked isometrically by `Papers.arxiv_2104_04949.toWeightedSeqLp` and `Papers.arxiv_2104_04949.opNorm_eq_sSup_weightedLpNorm`.
   - Defines extended-real moments `Papers.arxiv_2104_04949.borelMoment` ($\mu[n] = \int_{[0, 1)} t^{n-1}\,d\mu(t)$), $s$-Carleson measures `Papers.arxiv_2104_04949.IsSCarlesonMeasure`, the generalized Hilbert series operator `Papers.arxiv_2104_04949.genHilbertOp` and boundedness predicate `Papers.arxiv_2104_04949.IsBoundedGenHilbertOp` (bundled as a continuous linear map via `Papers.arxiv_2104_04949.IsBoundedGenHilbertOp.toCLM`), the classical Hilbert series operator `Papers.arxiv_2104_04949.hilbertOp` induced by Lebesgue measure `Papers.arxiv_2104_04949.unitIcoVolume`, and the density-induced operator `Papers.arxiv_2104_04949.densityHilbertOp` ($H_g$) with supremum norm `Papers.arxiv_2104_04949.supNormIco` (shown equal to the essential supremum for monotone densities in `Papers.arxiv_2104_04949.supNormIco_eq_essSup`).
2. **Beta Integrals, Weight Coefficients, Gamma Ratios & Power-Series Bounds (`AuxEstimates.lean`)**:
   - Establishes the half-line Beta integral `Papers.arxiv_2104_04949.beta_eq_integral_Ioi`, Euler reflection specialization `Papers.arxiv_2104_04949.beta_one_sub_eq_pi_div_sin` ($B(s, 1-s) = \pi / \sin(\pi s)$), and the Schur weight-coefficient bounds `Papers.arxiv_2104_04949.weightCoeff1_le` and `Papers.arxiv_2104_04949.weightCoeff2_le` (Eqs. (2.1) and (2.2)).
   - Proves two-sided Gamma-ratio asymptotics `Papers.arxiv_2104_04949.exists_gamma_ratio_asymp`, the shifted Beta decay bound `Papers.arxiv_2104_04949.exists_mul_beta_nat_le`, Zhu's power-series asymptotic `Papers.arxiv_2104_04949.exists_tsum_pnat_rpow_mul_pow_asymp` (Eq. (2.4)), real-exponent Bernoulli inequality `Papers.arxiv_2104_04949.one_sub_mul_le_rpow_one_sub`, and $\mathbb{N}^+$ sum-integral comparison lemmas.
3. **Off-Diagonal Unboundedness & Carleson Characterization (`Boundedness.lean`)**:
   - Proves that the classical Hilbert operator $H : l_\alpha^p \to l_\beta^p$ fails to map $l_\alpha^p$ into $l_\beta^p$ whenever $p > 0$ and $-1 < \alpha < \beta$ (`Papers.arxiv_2104_04949.exists_memWeightedLp_not_memWeightedLp_hilbertOp`, `Papers.arxiv_2104_04949.not_isBoundedGenHilbertOp_unitIcoVolume_of_lt`).
   - Proves Theorem 1.3 in `Papers.arxiv_2104_04949.tfae_isBoundedGenHilbertOp`: for $p > 1$, $-1 < \alpha, \beta < p - 1$, and a locally finite Borel measure $\mu$ on $[0, 1)$, boundedness of $H_\mu : l_\alpha^p \to l_\beta^p$, the $[1 + (\beta - \alpha)/p]$-Carleson condition, and moment decay $\mu[n] = O(n^{-1 - (\beta - \alpha)/p})$ (`Papers.arxiv_2104_04949.HasMomentDecay`, equivalent to `Asymptotics.IsBigO` via `Papers.arxiv_2104_04949.hasMomentDecay_iff_isBigO`) are all equivalent, accompanied by diagonal and off-diagonal witnesses (`Papers.arxiv_2104_04949.isBoundedGenHilbertOp_unitIcoVolume_witness`, `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_offDiag_witness`) and a sharpness counterexample (`Papers.arxiv_2104_04949.isBoundedGenHilbertOp_top_dirac_zero`, `Papers.arxiv_2104_04949.not_isSCarlesonMeasure_top_dirac_zero`) showing local finiteness at $0$ cannot be dropped.
4. **Sharp Operator Norms & Generalized Hilbert Series Inequalities (`SharpNorm.lean`)**:
   - Proves Theorem 3.2 in both `ContinuousLinearMap` norm form (`Papers.arxiv_2104_04949.norm_densityHilbertCLM_eq`) and supremum-quotient form (`Papers.arxiv_2104_04949.sSup_weightedLpNorm_densityHilbertOp_eq`): $\|H_g\|_\alpha = \|g\|_\infty \pi \csc(\pi(1+\alpha)/p)$ for every non-negative, non-decreasing, bounded function $g$ on $[0, 1)$ (extending smoothly to $\|g\|_\infty = 0$).
   - Deduces Corollary 3.4 and Eq. (3.1) (`Papers.arxiv_2104_04949.generalized_hilbert_inequality`, `Papers.arxiv_2104_04949.generalized_hilbert_inequality_nonneg`, and best-constant optimality `Papers.arxiv_2104_04949.generalized_hilbert_inequality_sharp`), Proposition 1.1 (`Papers.arxiv_2104_04949.norm_hilbertCLM_eq`, `Papers.arxiv_2104_04949.sSup_weightedLpNorm_hilbertOp_eq`), the classical unweighted norm `Papers.arxiv_2104_04949.norm_hilbertCLM_zero`, and concrete $p = 2, \alpha = 0$ evaluations (`Papers.arxiv_2104_04949.norm_hilbertCLM_two_zero_witness`, `Papers.arxiv_2104_04949.norm_densityHilbertCLM_id_two_zero_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2104_04949.*`) |
|:--- |:--- |:--- |
| Sec. 1, $l_\alpha^p$, $H$, $\mu[n]$, $H_\mu$, $s$-Carleson (lines 109–159) | `Defs.lean` | `weightedSeqMeasure`, `WeightedSeqLp`, `MemWeightedLp`, `weightedLpNorm`, `borelMoment`, `IsSCarlesonMeasure`, `genHilbertOp`, `IsBoundedGenHilbertOp`, `unitIcoVolume`, `hilbertOp` |
| Sec. 1, Classical $l^p$ norm & Prop. 1.1 (lines 116–123) | `SharpNorm.lean` | `isBoundedGenHilbertOp_unitIcoVolume`, `hilbertCLM`, `norm_hilbertCLM_eq`, `sSup_weightedLpNorm_hilbertOp_eq`, `norm_hilbertCLM_zero`, `norm_hilbertCLM_two_zero_witness` |
| Sec. 1, Unboundedness for $-1 < \alpha < \beta$ (Eq. (1.1), lines 128–146) | `Boundedness.lean` | `exists_memWeightedLp_not_memWeightedLp_hilbertOp`, `not_isBoundedGenHilbertOp_unitIcoVolume_of_lt` |
| Sec. 1 & 2, Weight bounds (Eqs. (2.1)–(2.2)) & power series (Eq. (2.4)) | `AuxEstimates.lean` | `weightCoeff1_le`, `weightCoeff2_le`, `exists_mul_beta_nat_le`, `exists_tsum_pnat_rpow_mul_pow_asymp`, `one_sub_mul_le_rpow_one_sub` |
| Sec. 1 & 2, Theorem 1.3 (lines 161–169, 202–266) | `Boundedness.lean` | `HasMomentDecay`, `hasMomentDecay_iff_isBigO`, `IsSCarlesonMeasure.hasMomentDecay`, `weightedLpNorm_genHilbertOp_le_of_moment_le`, `HasMomentDecay.isBoundedGenHilbertOp`, `IsBoundedGenHilbertOp.isSCarlesonMeasure`, `tfae_isBoundedGenHilbertOp` |
| Sec. 3, $\Lambda_g[n]$, $H_g$, $1$-Carleson remark (lines 274–282) | `Defs.lean` | `densityMeasure`, `lambdaMoment`, `densityHilbertOp`, `supNormIco`, `supNormIco_eq_essSup`, `isSCarlesonMeasure_densityMeasure` |
| Sec. 3, Theorem 3.2 (lines 284–287, 298–399) | `SharpNorm.lean` | `weightedLpNorm_densityHilbertOp_le`, `isBoundedGenHilbertOp_densityMeasure`, `densityHilbertCLM`, `norm_densityHilbertCLM_eq`, `sSup_weightedLpNorm_densityHilbertOp_eq`, `norm_densityHilbertCLM_id_two_zero_witness` |
| Sec. 3, Corollary 3.4 & Eq. (3.1) (lines 292–296) | `SharpNorm.lean` | `generalized_hilbert_inequality`, `generalized_hilbert_inequality_nonneg`, `generalized_hilbert_inequality_sharp` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2104_04949/Defs.lean` | 1,264 |
| `Papers/arxiv_2104_04949/AuxEstimates.lean` | 734 |
| `Papers/arxiv_2104_04949/Boundedness.lean` | 1,445 |
| `Papers/arxiv_2104_04949/SharpNorm.lean` | 1,408 |
| `Papers/arxiv_2104_04949.lean` | 84 |
| **Total (`Papers/arxiv_2104_04949*`)** | **4,935** |
