# Obstructions to Extension of Wasserstein Distances for Variable Masses

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Obstructions to extension of Wasserstein distances for variable masses* by
Luca Lombardini and Francesco Rossi.

## Formalization Notes

Source: *Obstructions to extension of Wasserstein distances for variable masses* by Luca Lombardini
and Francesco Rossi (`arXiv:2112.04763`, `Obstruction_Wass_dist.tex`).

None.

## Source & Attribution

- **Title**: Obstructions to extension of Wasserstein distances for variable masses
- **Authors / Creators**: Luca Lombardini, Francesco Rossi
- **Source**: `arXiv:2112.04763v1` (<https://arxiv.org/abs/2112.04763>); published in *Proceedings of
  the American Mathematical Society* (2022), DOI: <https://doi.org/10.1090/proc/16030>
- **Copyright**: Copyright © 2021–2022 Luca Lombardini and Francesco Rossi (retained under the
  source license).
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is without
  warranties in accordance with Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_04763.lean`,
  `Papers/arxiv_2112_04763/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors or publisher is implied.

## Overview & Scope

This formalization covers every compiled theorem, proposition, corollary, lemma, remark, and
example in Sections 1–3 of `Obstruction_Wass_dist.tex` (`arXiv:2112.04763`), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and no
additional axioms.

Key features and formalization conventions:

- **Genuine measure-theoretic and geometric carriers**:
  - Compactly supported finite measures $\mathcal{M}_c(X)$, positive compactly supported measures
    $\mathcal{M}_c^*(X)$, and compactly supported probability measures $\mathcal{P}_c(X)$ are
    modeled directly on `MeasureTheory.Measure` via `MeasureTheory.CompactSupportMeasure`,
    `MeasureTheory.PosCompactSupportMeasure`, and `MeasureTheory.CompactSupportProbabilityMeasure`
    (`PaperLib.MeasureTheory.OptimalTransport.CompactSupport`), equipped with the polar
    decomposition $\mathcal{M}_c^*(X) \simeq \mathbb{R}_{>0} \times \mathcal{P}_c(X)$ and the
    canonical $p$-Wasserstein metric built on `TauCeti.wassersteinEDist`.
  - Euclidean space $\mathbb{R}^n$ is modeled by `EuclideanSpace ℝ (Fin n)`, with the standing
    dimension hypothesis $n \ge 1$ (`[NeZero n]`) made explicit wherever unboundedness of
    $\mathbb{R}^n$ is invoked.
  - All Wasserstein statements are proved for arbitrary exponents $p \in [1, \infty]$
    (`p : ℝ≥0∞`, `1 ≤ p`), strictly covering the paper's range $p \in [1, +\infty)$.
  - The warped product metrics of Example 3.5 are built directly on the general metric warped
    product $B \times_g F$ of geodesic metric spaces (`PaperLib.Geometry.Metric.WarpedProduct`,
    proving Chen's Proposition 3.1 and Lemma 3.2 under standard Lean axioms) together with the
    geodesic space structure of $(\mathcal{P}_c(\mathbb{R}^n), W_p)$ via displacement interpolation.

## Section-to-Module Map

| Paper Location | Source Label | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `Teo_pWas` | `Papers.arxiv_2112_04763.MainResults` | `Papers.arxiv_2112_04763.exists_const_scaling_of_wasserstein_fiber_unbounded`, `Papers.arxiv_2112_04763.exists_const_scaling_of_unbounded_prob_metric` |
| Section 1, Corollary 1.2 | `Cor_pWas` | `Papers.arxiv_2112_04763.MainResults` | `Papers.arxiv_2112_04763.no_extension_to_zero_of_wasserstein_fiber_unbounded`, `Papers.arxiv_2112_04763.no_zero_extension_of_const_fiber_tendsto_zero` |
| Section 1, Proposition 1.3 | `general_Teo` | `Papers.arxiv_2112_04763.MainResults` | `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace`, `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_fiber`, `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_vertical`, `Papers.arxiv_2112_04763.exists_nonconst_boundedProbWithZeroMetricSpace_Icc` |
| Section 2, Theorem 2.1 | `Teo1` | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.exists_const_scaling_of_fiber_metric_unbounded`, `Papers.arxiv_2112_04763.abs_sub_mul_dist_le_of_fiber_metric`, `Papers.arxiv_2112_04763.scaledAddProdMetricSpace` |
| Section 2, Remark 2.2 | — | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.discreteFiberMetricSpace`, `Papers.arxiv_2112_04763.exists_nonconst_discreteFiberMetricSpace` |
| Section 2, Proposition 2.3 | `bded_prop` | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.minScalingProdMetricSpace`, `Papers.arxiv_2112_04763.minScalingProdMetricSpace_fiber`, `Papers.arxiv_2112_04763.minScalingProdMetricSpace_unif_lip` |
| Section 2, Corollary 2.4 | `cor_to0` | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.ediam_lt_top_of_tendsto_zero_two_points`, `Papers.arxiv_2112_04763.isBounded_univ_of_tendsto_zero_two_points` |
| Section 2, Lemma 2.5 | `bded_lem` | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero` |
| Section 2, Remark 2.6 | `bded_rmk` | `Papers.arxiv_2112_04763.ProductMetrics` | `Papers.arxiv_2112_04763.minScalingProdWithZeroMetricSpace` |
| Section 3, Proposition 3.1 | `isom_inv_dist_prop` | `Papers.arxiv_2112_04763.IsometryObstructions` | `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_single_fiber`, `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_mass_eq` |
| Section 3, Proposition 3.2 | `final_prop` | `Papers.arxiv_2112_04763.IsometryObstructions` | `Papers.arxiv_2112_04763.exists_const_scaling_of_isometry_invariant_continuous` |
| Section 3.1, Example 3.3 | `exe_prod` | `Papers.arxiv_2112_04763.Examples` | `Papers.arxiv_2112_04763.l2ProdMeasureMetricSpace`, `Papers.arxiv_2112_04763.lpProdMeasureMetricSpace`, `Papers.arxiv_2112_04763.linfProdMeasureMetricSpace` |
| Section 3.1, Example 3.4 | `discont_exe` | `Papers.arxiv_2112_04763.Examples` | `Papers.arxiv_2112_04763.boundedMassAddMeasureMetricSpace`, `Papers.arxiv_2112_04763.discreteMassAddMeasureMetricSpace`, `Papers.arxiv_2112_04763.not_tendsto_discreteMassAddMeasureMetricSpace_vertical` |
| Section 3.1, Example 3.5 | `warped_exe`, `eqn_wrp` | `Papers.arxiv_2112_04763.Examples` | `Papers.arxiv_2112_04763.warpedMeasureMetricSpace`, `Papers.arxiv_2112_04763.warpedMeasureDist_eq_sInf_lpTwo_curves`, `Papers.arxiv_2112_04763.warpedMeasureDist_eq_wassersteinDist_of_mass_eq`, `Papers.arxiv_2112_04763.not_unif_mass_bound_warpedWeightDiracZero`, `Papers.arxiv_2112_04763.not_global_unif_mass_bound_warpedWeightInfDirac`, `Papers.arxiv_2112_04763.no_zero_extension_warpedMeasureMetricSpace` |

## Supporting Reusable Modules

- `PaperLib.MeasureTheory.OptimalTransport.CompactSupport`: compactly supported finite,
  positive, and probability Borel measures, polar decomposition equivalences, canonical
  $p$-Wasserstein metric, two-point midpoint distance bounds, and geodesic structure of
  $(\mathcal{P}_c(E), W_p)$ on separable real Banach spaces.
- `PaperLib.Geometry.Metric.WarpedProduct`: metric warped product $B \times_g F$ of geodesic
  metric spaces via metric derivatives, metric axioms (Chen 1999, Proposition 3.1), horizontal
  fiber isometry (Chen 1999, Lemma 3.2), vertical upper and Lipschitz lower bounds, and
  classical-derivative identification for $F = \mathbb{R}_{>0}$.
