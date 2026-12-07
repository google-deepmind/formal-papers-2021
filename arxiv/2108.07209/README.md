# Fractional Poincaré and Localized Hardy Inequalities on Metric Spaces (`arXiv:2108.07209`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bartłomiej Dyda, Juha Lehrbäck, and Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces* (`arXiv:2108.07209`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2108_07209`.

## Formalization Notes

### Source Statement Discrepancy and Amended Formulations

- **Theorem 5.3 (`main.tex:1710–1726`, singleton case)**:
  In Definition 4.4 (`main.tex:1322–1323`), the restriction `R < diam(E)` is explicitly removed when `E` consists of one point, so singletons have positive upper Assouad codimension on Euclidean spaces (`upperAssouadCodim volume {0} = 1` on `(ℝ, volume)` via `upperAssouadCodim_volume_singleton_zero_real` in `AssouadCodimension.lean`, and `upperAssouadCodim volume {x₀} = n` on `(EuclideanSpace ℝ (Fin n), volume)` for `n ≥ 1` via `upperAssouadCodim_volume_singleton_euclideanSpace`). However, Theorem 5.3 (`main.tex:1712, 1721`) assumes only that `E ⊂ X` is a nonempty closed set satisfying the localized fractional `(s, t)`-Hardy inequality on balls `B(w, r)` with `w ∈ E` and `0 < r < diam(E)` (and its proof at `main.tex:1726` chooses `0 < r < R_0 < diam(E)`). When `E` is a singleton (`diam(E) = 0`), the radius condition `0 < r < diam(E)` is empty, so the localized Hardy hypothesis holds vacuously for every `0 < s < 1`, `1 < t < ∞`, `λ ≥ 1`, and `C > 0`, whereas `upperAssouadCodim μ E ≤ s * t` fails whenever `s * t < upperAssouadCodim μ E` (for instance `E = {0}`, `s = 1 / 4`, `t = 2`, `λ = 1`, `C = 1` on `(ℝ, volume)` or `(EuclideanSpace ℝ (Fin n), volume)` for `n ≥ 1`, where `s * t = 1 / 2 < 1 ≤ n`).
  - **Formal counterexamples (`FractionalHardyConverse.lean`)**: `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real` and `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace`.
  - **Sharp amended formulations (`FractionalHardyConverse.lean`)**:
    1. `upperAssouadCodim_le_of_local_fractionalHardy` (and `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy`), which extends the radius quantifier in the localized Hardy hypothesis to `ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton` (matching Definition 4.4's removal of `r < diam(E)` on singletons); and
    2. `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial` (and `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`), which restricts `E.Nonempty` to `E.Nontrivial` (`0 < Metric.ediam E`) with the literal `0 < r < diam(E)` condition, instantiated non-vacuously on `(ℝ, volume)` with `E = {0, 1}` in `exists_local_fractionalHardy_pair_zero_one_real_and_codim_le`.

All other compiled definitions, lemmas, theorems, and corollaries in `main.tex` (`arXiv:2108.07209`) are mathematically sound as stated under the paper's standing assumptions.

### Minor Strict Generalizations

- In Theorem 3.2 (`Truncation.lean`), the hypothesis `0 < s < 1` (`main.tex`, line 780) is not used in the equivalence between weak-type `(A)` and strong-type `(B)` for an arbitrary nonnegative measurable kernel `K : X × X → ℝ≥0∞`; omitting the unused `s` hypothesis strictly generalizes the theorem.
- In Theorem 4.3 (`CapacityMazya.lean`), once `SupportsFractionalPoincareWith s q p t c_P lam μ` is assumed, the proof only requires `s < 1` (for Lemma 4.2 with exponent `t * (1 - s) > 0`); omitting `0 < s` strictly generalizes Theorem 4.3.
- Under Lean's standing `[BorelSpace X]` assumption (`main.tex`, line 556, taking `μ` to be a Borel measure), the Sobolev–Poincaré case of Corollary 4.8 (`BoundaryPoincare.lean`) also assumes `[BorelSpace X]` via Theorem 3.4.

## Source & Attribution

- **Title**: *Fractional Poincaré and localized Hardy inequalities on metric spaces*
- **Author(s)**: Bartłomiej Dyda, Juha Lehrbäck, Antti V. Vähäkangas
- **Copyright**: Copyright © 2022 Bartłomiej Dyda, Juha Lehrbäck, Antti V. Vähäkangas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07209 (`arXiv:2108.07209v1`); DOI: https://doi.org/10.1515/acv-2021-0069; Advances in Calculus of Variations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 17 compiled definitions, lemmas, propositions, theorems, and corollaries of Sections 2–5 of `main.tex` (`arXiv:2108.07209`), together with Lehrbäck's uniform Hausdorff content lower bound (`[Leh17, Lemma 5.1]`), proved completely under standard Lean axioms with no `sorry`s and no additional axioms. For Theorem 5.3, where `0 < r < diam(E)` is vacuous when `E` is a singleton, `FractionalHardyConverse.lean` proves both sharp amended formulations (`ENNReal.ofReal r < Metric.ediam E ∨ E.Subsingleton` and `E.Nontrivial`), formal singleton counterexamples to the unguarded statement, and a concrete non-vacuous witness on `(ℝ, volume)`; see [Formalization Notes](#formalization-notes).

Definitions are built on canonical shared metric-measure carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`IsDoublingMeasure`, `IsDoublingMetricMeasure`, `IsAhlforsRegular`, `TauCeti.maximalFunction`, `TauCeti.uncenteredMaximalFunction`, `MeasureTheory.fractionalMaximalFunction`, and `MeasureTheory.IsOpenBallLebesguePoint`).

## Module Map & Source Correspondence

Top-level umbrella module: [`Papers/arxiv_2108_07209.lean`](Papers/arxiv_2108_07209/).

| Module | Paper section & labels | Main declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2108_07209/Preliminaries.lean) | §2 (Eqs. (2.1)–(2.4)) | `IsOpenBallDoublingWith`, `IsOpenBallDoubling`, `IsQuantDoublingWith`, `IsReverseDoublingDecayWith`, `IsReverseDoubling`, `IsQuantReverseDoublingWith`, `IsOpenBallAhlforsRegularWith`, Euclidean `volume` instances |
| [`FractionalPoincare.lean`](Papers/arxiv_2108_07209/FractionalPoincare.lean) | §2 (Def 2.1, Lemma 2.2) | `IntegrableOnBalls`, `fractionalSlobodeckijGrad`, `SupportsFractionalPoincareWith`, `SupportsFractionalPoincare`, `IsOpenBallDoublingWith.supportsFractionalPoincareWith_one` |
| [`Truncation.lean`](Papers/arxiv_2108_07209/Truncation.lean) | §3 (Lemma 3.1, Thm 3.2) | `measure_setOf_lt_le_two_mul_iInf`, `doubleKernelEnergy`, `SupportsWeakKernelPoincareWith`, `SupportsStrongKernelPoincareWith`, `SupportsWeakKernelPoincareWith.toStrong`, `weak_kernel_poincare_iff_strong` |
| [`RestrictedMaximal.lean`](Papers/arxiv_2108_07209/RestrictedMaximal.lean) | §3 ($M_B^* u$, Lemma 3.3) | `ballUncenteredMaximalFunction`, `lowerSemicontinuousOn_ballUncenteredMaximalFunction`, `IsOpenBallDoublingWith.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le`, `IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal` |
| [`SobolevChain.lean`](Papers/arxiv_2108_07209/SobolevChain.lean) | §3 (Thm 3.4 dyadic chain, Eq. (3.5)) | `sobolevOscillationConst`, `sobolevPoincareConst`, `sobolevChainBall`, `sobolev_dyadic_chain_le` |
| [`SobolevOscillation.lean`](Papers/arxiv_2108_07209/SobolevOscillation.lean) | §3 (Thm 3.4 index splitting) | `enorm_sub_setAverage_ball_le_sobolev_maximal` |
| [`SobolevPoincare.lean`](Papers/arxiv_2108_07209/SobolevPoincare.lean) | §3 (Thm 3.4) | `IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev`, `supportsFractionalPoincareWith_sobolev_of_decay`, `supportsFractionalPoincareWith_sobolev_real` |
| [`CapacityMazya.lean`](Papers/arxiv_2108_07209/CapacityMazya.lean) | §4 (Def 4.1, Lemma 4.2, Thm 4.3) | `IsRelCapTestFun`, `relFractionalCapacity`, `alphaKernelConst`, `IsOpenBallDoublingWith.rpow_neg_mul_setLIntegral_dist_rpow_div_measure_ball_le`, `SupportsFractionalPoincareWith.relFractionalCapacity_mul_setLAverage_rpow_le` |
| [`AssouadCodimension.lean`](Papers/arxiv_2108_07209/AssouadCodimension.lean) | §4 (Def 4.4, Def 4.5, `[Leh17, Lemma 5.1]`) | `IsAssouadCodimBoundWith`, `upperAssouadCodim`, `hausdorffContentCodim`, `IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul`, concrete codimension evaluations |
| [`BoundaryPoincare.lean`](Papers/arxiv_2108_07209/BoundaryPoincare.lean) | §4 (Lemma 4.6, Thm 4.7, Cor 4.8) | `codimCapConst`, `IsOpenBallDoublingWith.hausdorffContentCodim_le_rpow_mul_relFractionalCapacity`, `SupportsFractionalPoincareWith.exists_boundary_poincare`, `IsOpenBallDoublingWith.exists_boundary_poincare_corollary`, `exists_boundary_poincare_corollary` |
| [`FractionalHardy.lean`](Papers/arxiv_2108_07209/FractionalHardy.lean) | §5 (Thm 5.1, Thm 5.2) | `SupportsFractionalPoincareWith.exists_pointwise_fractionalHardy`, `IsOpenBallDoublingWith.exists_integrated_fractionalHardy`, `exists_integrated_fractionalHardy` |
| [`FractionalHardyConverse.lean`](Papers/arxiv_2108_07209/FractionalHardyConverse.lean) | §5 (Thm 5.3) | `upperAssouadCodim_le_of_local_fractionalHardy`, `upperAssouadCodim_le_of_local_fractionalHardy_of_nontrivial`, `IsOpenBallDoubling.upperAssouadCodim_le_of_local_fractionalHardy`, `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_real`, `not_upperAssouadCodim_le_of_unedited_local_fractionalHardy_euclideanSpace`, `exists_local_fractionalHardy_pair_zero_one_real_and_codim_le` |

## Verification

To build and verify axioms:

```bash
lake build
lake exe axioms --module Papers.arxiv_2108_07209
```
