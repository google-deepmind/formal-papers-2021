# The "Ant on a Rubber Rope" Paradox (`arXiv:2101.03890v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Ant on a Rubber Rope Paradox*
- **Author(s)**: Ting-Yang Hsiao
- **Copyright**: Copyright © 2020 Ting-Yang Hsiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03890 (`arXiv:2101.03890v1`); arXiv math.HO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Ting-Yang Hsiao's paper *The "Ant on a Rubber Rope" Paradox* (`arXiv:2101.03890v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the classical puzzle, an ant starts at the left endpoint of a $1\text{ km}$ ($100{,}000\text{ cm}$) rubber rope and crawls at $1\text{ cm/s}$, while at the end of each second the rope stretches uniformly by $1\text{ km}$. Because uniform stretching leaves the ant's fractional progress along the rope invariant, after $m$ seconds the ant has covered

$$\frac{1}{100{,}000}\left(1 + \frac{1}{2} + \dots + \frac{1}{m}\right)$$

of the rope, which exceeds $1$ for sufficiently large $m$ by divergence of the harmonic series.

Hsiao generalizes this setting to a stochastic model in which the ant's per-second step lengths $X_0, X_1, \dots$ are positive, independent, identically distributed random variables with $\mathbb{E}[X_i] = \mu_X > 0$, and the rope's per-second stretches $L_1, L_2, \dots$ are positive, independent, identically distributed, integrable random variables with $\mathbb{E}[L_i] = \mu_L < \infty$, starting from initial length $l_0 > 0$. Using the Strong Law of Large Numbers and a block-averaging comparison with the harmonic series, the paper proves that

$$\frac{X_0}{l_0} + \frac{X_1}{l_0 + L_1} + \frac{X_2}{l_0 + L_1 + L_2} + \dots = \infty \quad \text{almost surely},$$

and therefore the first arrival time $T = \min\left\{n \;\middle|\; \sum_{j=0}^{n-1} \frac{X_j}{l_0 + L_1 + \dots + L_j} \ge 1\right\}$ satisfies $T < \infty$ almost surely.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2101_03890`:

- [`Papers/arxiv_2101_03890.lean`](Papers/arxiv_2101_03890/): Root module re-exporting all formalization modules.
- [`Papers/arxiv_2101_03890/Basic.lean`](Papers/arxiv_2101_03890/Basic.lean):
  - `ropeLength`, `antPosition`, `antProgress`, `clampedAntPosition`, `clampedAntProgress`, `antSeriesPartialSum`, `ReachesEndpointAt`, and `arrivalTime`.
  - Section 1 classical deterministic case (`classical_ropeLength_eq`, `classical_antProgress_eq`, `classical_antProgress_eq_harmonic`, `classical_ant_reaches_endpoint`, `classical_clampedAntProgress_reaches_one`, `classical_arrivalTime_lt_top`).
  - Section 2, Lemma 1 (`antProgress_succ`, `antProgress_eq_antSeriesPartialSum`, `antProgress_eq_of_pos`, `lemma1_clampedAntProgress_eq`, `arrivalTime_eq_sInf_partialSum`, `arrivalTime_eq_hittingAfter_clamped`).
- [`Papers/arxiv_2101_03890/StochasticModel.lean`](Papers/arxiv_2101_03890/StochasticModel.lean):
  - Pathwise block-averaging divergence criterion (`tendsto_ropeLength_div_nat`, `abs_block_avg_sub_le`, `antSeriesPartialSum_tendsto_atTop_of_cesaro_tendsto`).
  - Section 2, Lemma 2 (`lemma2_partialSum_tendsto_atTop_of_integrable`, `lemma2_partialSum_tendsto_atTop`, `lemma2_ennreal_tsum_eq_top`, `lemma2_not_summable`).
  - Sections 1 & 2, Theorem 1 (`theorem1_arrivalTime_lt_top`, `theorem1_reaches_endpoint_ae`), and non-vacuity witness (`stochasticModel_hypotheses_nonempty`).

## Scope

Every theorem, lemma, and deterministic calculation in `main.tex` (`arXiv:2101.03890v1`) is formalized with zero `sorry`s.

## Formalization Notes

None.
