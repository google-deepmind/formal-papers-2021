# A User Centric Blockage Model for Wireless Networks (`arXiv:2111.10815v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of F. Baccelli, B. Liu, L. Decreusefond, and R. Song, *A User Centric Blockage Model for Wireless Networks* (`arXiv:2111.10815v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A User Centric Blockage Model for Wireless Networks*
- **Author(s)**: F. Baccelli, B. Liu, L. Decreusefond, R. Song
- **Copyright**: Copyright © 2021 F. Baccelli, B. Liu, L. Decreusefond, R. Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10815 (`arXiv:2111.10815v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalized Results

All mathematical definitions, functional equations, convergence theorems, comparison inequalities, point-process shot-noise identities, and multi-beam SIR coverage formulas in `cas_model_final_V6.tex` (Sections II–VI) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Simulation figures (`Figs. 3–4, 7–10`) are numerical experiments rather than mathematical statements; the analytical 16-beam correlation hierarchy illustrated in Section VI.A (`Fig. 10`) is proved formally as `beamforming_sixteen_beam_example`.

| Paper Section / Equation | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A, Eq. (1) | [`Defs.lean`](Papers/arxiv_2111_10815/Defs.lean) | `cascadeRadius`, `cascadeRadius_sq_succ`, `cascadeRadius_strictMono`, `CascadeNode`, `ancestorArc`, `pathBlockageCount` |
| Section II.B | [`Defs.lean`](Papers/arxiv_2111_10815/Defs.lean), [`Interference.lean`](Papers/arxiv_2111_10815/Interference.lean) | `boxArea`, `annularSector`, `cascadeBox`, `volume_cascadeBox`, `measureReal_losBox`, `expected_losBoxes_halfPlane`, `summable_expected_losArea_iff`, `tsum_expected_losArea_of_one_half_lt` |
| Section III.A, Eq. (3) | [`Defs.lean`](Papers/arxiv_2111_10815/Defs.lean), [`Interference.lean`](Papers/arxiv_2111_10815/Interference.lean) | `rayleighLaplace`, `boxLaplace`, `hasSum_boxLaplace`, `tsum_boxLaplace`, `compoundPoissonBox`, `integral_exp_neg_mul_compoundPoissonBox`, `hasLaw_sum_cascadeBox_ppp`, `laplaceFunctional_marked_ppp_cascadeBox` |
| Section III.A, Eqs. (4)–(7) | [`Defs.lean`](Papers/arxiv_2111_10815/Defs.lean), [`Interference.lean`](Papers/arxiv_2111_10815/Interference.lean) | `cascadeStepOp`, `cascadeIter`, `cascadeLimit`, `finiteCascadeLaplace`, `omnidirectionalTotalLaplace`, `integral_exp_neg_cascadeStep`, `integral_exp_neg_omnidirectional_sum`, `cascadeProductMeasure`, `finiteStageInterference`, `integral_exp_neg_finiteStageInterference`, `cascadeIter_antitone`, `tendsto_cascadeIter`, `cascadeLimit_fixedPoint` |
| Section III.A, Eq. (8) | [`Defs.lean`](Papers/arxiv_2111_10815/Defs.lean), [`Interference.lean`](Papers/arxiv_2111_10815/Interference.lean) | `rayleighCoverage`, `integral_exp_neg_mul_expMeasure_one`, `prob_coverage_mul_le`, `prob_coverage_mul_lt`, `prob_coverage_mul_le_eq_rayleighCoverage`, `prob_coverage_div_le` |
| Section IV.A, Lemma 1, Eqs. (9)–(10) | [`Variants.lean`](Papers/arxiv_2111_10815/Variants.lean) | `lessCorrelatedBoxArea`, `lessCorrelatedFiniteTotalLaplace`, `lessCorrelatedTotalLaplace`, `lessCorrelatedQuarterPlane_laplace_eq`, `cascadeIter_half_sq_le`, `lemma1_finite_stage`, `lessCorrelatedFiniteTotalLaplace_le`, `lemma1_finite_coverage`, `lessCorrelatedFiniteTotalLaplace_lt`, `lemma1_infinite_stage`, `lessCorrelatedTotalLaplace_le`, `lemma1_coverage` |
| Section IV.B, Eq. (11) | [`Variants.lean`](Papers/arxiv_2111_10815/Variants.lean) | `periodicStepOp`, `periodicCascadeIter`, `periodicFiniteLaplace`, `periodicFiniteLaplace_step`, `periodic_stochastic_step`, `periodicCascadeIter_le_cascadeIter`, `periodicFiniteLaplace_le_basic`, `periodicFiniteCoverage_le_basic`, `periodicFiniteLaplace_lt_basic` |
| Section IV.C, Eqs. (12)–(14) | [`Variants.lean`](Papers/arxiv_2111_10815/Variants.lean) | `shellObstacleCount`, `indepBlockageProb`, `indepRadialMarkLaplace`, `integral_binomial_rayleigh`, `penetration_loss_prob_eq`, `indepModelLaplace`, `integrableOn_indepRadialIntegrand`, `integral_indepRadial_polarCoord`, `integrable_indepSpatialIntegrand`, `indepMarkKernel`, `indep_marked_shotNoise_laplaceFunctional`, `indep_ground_laplaceFunctional`, `exists_indepMarkedPoissonRandomMeasure` |
| Section V.B–V.C, Eqs. (15)–(24) | [`Beamforming.lean`](Papers/arxiv_2111_10815/Beamforming.lean) | `sectorGroupLaplace`, `sectorGroupLaplace_one`, `jointSectorLaplace`, `jointSectorLaplace_zero`, `jointSectorLaplace_one_step`, `jointSectorLaplace_stage_one`, `singleBeamGroupLaplace`, `jointSectorLaplace_single`, `boxLaw`, `integral_exp_neg_boxLaw`, `CascadeSample`, `cascadeProbMeasure`, `sectorInterference`, `sectorGroupLaplace_eq_integral_block`, `jointSectorLaplace_eq_integral_sectorInterference` |
| Section V.D–V.E, Eq. (25) | [`BeamSelection.lean`](Papers/arxiv_2111_10815/BeamSelection.lean) | `bestBeamCoverage`, `bestBeamCoverage_eq_sum_powersetCard`, `bestBeamCoverage_eq_prob`, `bestBeamCoverage_eq_prob_max`, `randomBeamCoverage`, `randomBeamCoverage_eq_prob`, `randomBeamCoverage_le_bestBeamCoverage_of_prob`, `randomBeamCoverage_le_bestBeamCoverage` |
| Section VI, Eq. (26) | [`BeamSelection.lean`](Papers/arxiv_2111_10815/BeamSelection.lean) | `beamSwitchCondCoverage`, `beamSwitchCondCoverage_self`, `beamSwitchCondCoverage_eq_add_single`, `beamSwitchCondCoverage_eq_cond_prob`, `beamSwitchOutage_eq_cond_prob`, `beamLcaDepth`, `beamSwitchCondCoverage_opposite_half`, `randomBeamCoverage_le_beamSwitchCondCoverage`, `beamSwitchCondCoverage_antitone_lcaDepth`, `beamSwitchCondCoverage_antitone`, `beamforming_sixteen_beam_example` |

## Module Layout

- [`Papers/arxiv_2111_10815.lean`](Papers/arxiv_2111_10815/) — Root module re-exporting all five components.
- [`Papers/arxiv_2111_10815/Defs.lean`](Papers/arxiv_2111_10815/Defs.lean) — Concentric equal-area geometry, annular sector boxes, binary cascade tree, and Laplace transform operators.
- [`Papers/arxiv_2111_10815/Interference.lean`](Papers/arxiv_2111_10815/Interference.lean) — Omnidirectional interference, compound-Poisson and spatial PPP derivations, iterative convergence, and the `p > 1 / 2` LOS threshold.
- [`Papers/arxiv_2111_10815/Variants.lean`](Papers/arxiv_2111_10815/Variants.lean) — Less correlated cascade (Lemma 1), periodic cascade comparison, and independent blockage Poisson shot-noise model.
- [`Papers/arxiv_2111_10815/Beamforming.lean`](Papers/arxiv_2111_10815/Beamforming.lean) — Multi-beam dyadic sector-group Laplace transforms and product-space interference realization.
- [`Papers/arxiv_2111_10815/BeamSelection.lean`](Papers/arxiv_2111_10815/BeamSelection.lean) — Max-SIR best beam selection, random beam baseline, and conditional beam-switching coverage with binary-tree LCA correlation decay.

## Formalization Notes

- **Polar-coordinate branch cut**: `cascadeBox` shifts the angular intervals from `[0, 2π)` to `(-π, π)` so each annular sector lies inside `polarCoord.target`, preserving exact 2D Lebesgue area `π R^2 / 2`.
- **0-based indexing**: Beam sectors and cascade stages use 0-based `Fin (2 ^ k)` indices in Lean (corresponding to 1-based `1, ..., 2^k` in the paper).
