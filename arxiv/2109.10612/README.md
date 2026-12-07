# Formalization of *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Law of Large Numbers for Risk Measures*
- **Author(s)**: Freddy Delbaen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.10612 (`arXiv:2109.10612v1`); arXiv math.PR (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Freddy Delbaen's preprint *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`, `main.tex`, lines 213–320). All definitions and theorems reside inside `namespace Papers.arxiv_2109_10612`, reuse canonical Orlicz, empirical-measure, CDF/quantile, order-statistic, and atomless-transport carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`OrliczYoung.lean`](Papers/arxiv_2109_10612/OrliczYoung.lean) | Section 1 (`lines 222–231`) | `IsYoungDerivative`, `youngPhi`, `youngRightInv`, `youngPsi`, `youngPsi_eq_nComplement`, `MemSmallOrlicz`, `memSmallOrlicz_iff_memOrlicz_of_satisfiesDelta2` |
| [`RiskMeasure.lean`](Papers/arxiv_2109_10612/RiskMeasure.lean) | Sections 1–2 (`lines 213–247, 272–273`) | `ScenarioSet`, `ScenarioSet.bddAbove_luxemburgNorm_of_inOrlicz`, `ScenarioSet.risk`, `ScenarioSet.abs_risk_le`, `ScenarioSet.abs_risk_sub_le` (Lemma 1), `ScenarioSet.abs_risk_sub_le_L1` |
| [`ScenarioHull.lean`](Papers/arxiv_2109_10612/ScenarioHull.lean) | Sections 1–2, 4 (`lines 216–220, 252, 313–316`) | `ScenarioSet.ofConvexHullClosure`, `ScenarioSet.integral_le_of_mem_ofConvexHullClosure`, `trivialScenarioSet` |
| [`LawInvariance.lean`](Papers/arxiv_2109_10612/LawInvariance.lean) | Sections 1–2 (`lines 214, 220, 249–252`) | `unitProbMeasure`, `ScenarioSet.IsLawInvariant`, `ScenarioSet.lawRisk`, `ScenarioSet.IsRearrangementClosed`, `ScenarioSet.isLawInvariant_iff_isRearrangementClosed`, `ScenarioSet.abs_lawRisk_sub_le_quantile` |
| [`OrliczDualityDelta2.lean`](Papers/arxiv_2109_10612/OrliczDualityDelta2.lean) | Section 1 (`line 231`) | `mem_orliczClosure_iff_memSmallOrlicz`, `orliczClosure_dual_eq_orliczSpace`, `HasOrliczDualEq`, `SatisfiesLargeDelta2`, `exists_modified_youngDeriv_satisfiesDelta2_of_largeDelta2`, `orlicz_duality_delta2_equiv` |
| [`OrliczWeakStarClosed.lean`](Papers/arxiv_2109_10612/OrliczWeakStarClosed.lean) | Section 2 (`line 233`) | `ScenarioSet.orliczDensities`, `ScenarioSet.weakStarDensities`, `ScenarioSet.isWeakStarClosed_of_inOrlicz`, `ScenarioSet.isCompact_weakStar_of_inOrlicz`, `ScenarioSet.isClosed_orlicz_of_inOrlicz`, `exists_orliczClosed_convex_not_L1Closed` |
| [`PortmanteauQuantile.lean`](Papers/arxiv_2109_10612/PortmanteauQuantile.lean) | Section 2 (`line 254`) | `tendsto_cdf_at_continuousAt_of_tendsto`, `tendsto_of_forall_continuousAt_cdf_tendsto`, `tendsto_quantile_ae_of_tendsto` |
| [`QuantileConvergence.lean`](Papers/arxiv_2109_10612/QuantileConvergence.lean) | Section 2 (`lines 255–273`) | `tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg` (Scheffé), `tendsto_luxemburgNorm_quantile_of_tendsto` (Prop. 1), `ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_smallOrlicz` (Thm. 1), `ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_L1` (Remark 2) |
| [`AndoCompactness.lean`](Papers/arxiv_2109_10612/AndoCompactness.lean) | Section 3 (`lines 274–281`) | `SatisfiesAndoCondition`, `exists_luxemburgNorm_le_of_satisfiesAndoCondition`, `IsWeakStarRelSeqCompact`, `isWeakStarRelSeqCompact_of_satisfiesAndoCondition` (Thm. 2 sufficiency), `satisfiesAndoCondition_of_satisfiesDelta2`, `satisfiesAndoCondition_of_satisfiesLargeDelta2` |
| [`AndoSlidingHump.lean`](Papers/arxiv_2109_10612/AndoSlidingHump.lean) | Section 3 (`lines 276–280`) | `dualSecant`, `exists_sliding_hump_contradiction` |
| [`AndoNecessity.lean`](Papers/arxiv_2109_10612/AndoNecessity.lean) | Section 3 (`lines 276–280`) | `satisfiesAndoCondition_of_isWeakStarRelSeqCompact`, `isWeakStarRelSeqCompact_iff_satisfiesAndoCondition` (Thm. 2 full equivalence) |
| [`OrliczRiskConvergence.lean`](Papers/arxiv_2109_10612/OrliczRiskConvergence.lean) | Section 3 (`lines 282–309`) | `ScenarioSet.tendsto_lawRisk_of_ando` (Prop. 2), `ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz` (Thm. 3) |
| [`ChoquetDistortion.lean`](Papers/arxiv_2109_10612/ChoquetDistortion.lean) | Section 4 (`lines 311–316`) | `IsConvexDistortion`, `distortionDeriv`, `choquetScenarioSet`, `choquetScenarioSet_isRearrangementClosed`, `choquetScenarioSet_isLawInvariant`, `integral_max_sub_le_of_mem_choquetScenarioSet` |
| [`ChoquetDominance.lean`](Papers/arxiv_2109_10612/ChoquetDominance.lean) | Section 4 (`line 316`) | `integral_comp_le_of_mem_choquetScenarioSet`, `mem_choquetScenarioSet_iff_convex_dominance` |
| [`ChoquetOrliczAndo.lean`](Papers/arxiv_2109_10612/ChoquetOrliczAndo.lean) | Section 4 (`line 316`) | `choquetScenarioSet_inOrlicz_iff`, `choquetScenarioSet_satisfiesAndo`, `weakStar_tendsto_iff_weakL1_tendsto_on_choquetScenarioSet` |
| [`ChoquetWeakCompactness.lean`](Papers/arxiv_2109_10612/ChoquetWeakCompactness.lean) | Section 4 (`line 316`) | `IsPreConvexDistortion`, `coreDensities`, `coreWeakSpaceSet_isCompact_iff_continuousWithinAt_one`, `coreDensities_isWeakL1SeqCompact_iff_continuousWithinAt_one` |
| [`ChoquetRepresentation.lean`](Papers/arxiv_2109_10612/ChoquetRepresentation.lean) | Section 4 (`lines 316, 318`) | `integral_mul_quantile_le_of_mem_choquetScenarioSet`, `choquetRisk_eq_integral_quantile_mul_deriv`, `choquetLawRisk_eq_integral_quantile_mul_deriv` |
| [`ChoquetRyffCoupling.lean`](Papers/arxiv_2109_10612/ChoquetRyffCoupling.lean) | Section 4 (`line 316`) | `measurePreserving_fract_add_unitProbMeasure`, `exists_piecewise_uniform_Ioo`, `tight_compactSet_of_nFunction_moment_bound`, `eq_mean_of_tendsto_and_uniform_nFunction_bound`, `cyclicShift_quantile_orlicz_bound` |
| [`ChoquetRyff.lean`](Papers/arxiv_2109_10612/ChoquetRyff.lean) | Section 4 (`line 316`) | `isoLawDensities`, `choquetScenarioSet_eq_L1_closed_convexHull`, `choquetScenarioSet_eq_orlicz_closed_convexHull` |
| [`ChoquetIntegration.lean`](Papers/arxiv_2109_10612/ChoquetIntegration.lean) | Section 4 (`lines 317–320`) | `empiricalMeasure_quantile_eq_orderStat`, `empiricalQuantile_integral_deriv_eq_orderStat_sum`, `ae_tendsto_orderStat_choquetRisk` |

## Scope

- Every compiled definition, lemma, proposition, theorem, remark, and section argument in `main.tex` (`lines 213–320`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- Ando's weak* compactness characterization (Theorem 2, `isWeakStarRelSeqCompact_iff_satisfiesAndoCondition`) is proved on general finite measure spaces without separability assumptions, and the $\Delta_2$ sufficiency corollary covers both global `SatisfiesDelta2` (`satisfiesAndoCondition_of_satisfiesDelta2`) and large-$x$ `SatisfiesLargeDelta2` (`satisfiesAndoCondition_of_satisfiesLargeDelta2`).
- Ryff's $L^\Phi$-closed convex hull equality (`choquetScenarioSet_eq_orlicz_closed_convexHull`) is proved for arbitrary $N$-functions $\Phi$ satisfying $f' \in L^\Phi(0, 1)$, without any $\Delta_2$ assumption on $\Phi$.
- Empirical strong laws (`ae_tendsto_lawRisk_empiricalMeasure_smallOrlicz`, `ae_tendsto_lawRisk_empiricalMeasure_L1`, `ae_tendsto_lawRisk_empiricalMeasure_orlicz`, and `ae_tendsto_orderStat_choquetRisk`) use `TauCeti.Probability.empiricalMeasure · n` (sample size `n + 1`) and hold under pairwise independence (`Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P`), strictly covering mutually independent i.i.d. sequences.
- See `## Formalization Notes` for formalization notes status (`None.`).

## Formalization Notes

None.
