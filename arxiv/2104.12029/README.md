# Formalization of "The SIR model of an epidemic" (`arXiv:2104.12029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the differential-equation analysis, closed-form invariants, peak and
final-size theorems, inflection-point rate bounds, logistic SI limit, and Kermack–McKendrick
modified SIR model from William G. Faris, *"The SIR model of an epidemic"* (`arXiv:2104.12029v1`).

## Source & Attribution

- **Title**: *The SIR model of an epidemic*
- **Author(s)**: William G. Faris
- **Copyright**: Copyright © 2021 William G. Faris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12029 (`arXiv:2104.12029v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical claims, identities, propositions (Propositions 1–3), asymptotic limits,
distributional identifications, and model reductions in `sirmodel.tex`
(`arXiv:2104.12029v1`) are formalized inside `namespace Papers.arxiv_2104_12029`. Illustrative
solution plots (`Figures 1–5`), rounded decimal values (`Table 1`), and `%`-commented draft
passages in the TeX source are outside the formal scope.

## Formalization Notes

Three minor discrepancies in the compiled source `sirmodel.tex`
(`arXiv:2104.12029v1`) were identified and resolved with compiling counterexamples and sharp
repaired statements under standard Lean axioms:

1. **Threshold hypothesis in Section 6, Proposition 3 (`sirmodel.tex:275–285`, `arXiv:2104.12029v1`)**:
   Proposition 3 states that the rate of new infections `-dS/dτ = r₀ S I` attains its maximum
   where `r₀ I = r₀ S - 1` (with value `S (r₀ S - 1)`), omitting the sharp initial-data threshold
   `r₀ (S₀ - I₀) > 1` (alluded to informally on line 273 via *"Suppose $I_0 \approx 0$ and
   $S_0 \approx 1$. When $r_0 > 1$..."*). Whenever `r₀ (S₀ - I₀) ≤ 1` (which includes supercritical
   epidemics with `1 < r₀ S₀` and `r₀ (S₀ - I₀) ≤ 1`), `d²S/dτ² > 0` for all `τ > 0`, so `-dS/dτ`
   decreases strictly on `[0, ∞)` and attains its global maximum at `τ = 0` rather than at an
   interior inflection point.
   - Counterexample: `Papers.arxiv_2104_12029.counterexample_prop3_max_rate_not_inflection` and
     `Papers.arxiv_2104_12029.IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_of_le`
     (`r₀ = 3 / 2`, `S₀ = 3 / 4`, `I₀ = 1 / 4`, `r₀ S₀ = 9 / 8 > 1`) in
     [`ErrataAndWitnesses.lean`](Papers/arxiv_2104_12029/ErrataAndWitnesses.lean).
   - Repaired statement: `IsRescaledSIRSolution.existsUnique_inflectionTime`,
     `IsRescaledSIRSolution.isMaxOn_neg_deriv_s_inflectionTime`, and their physical-time
     counterparts in [`FastestIncrease.lean`](Papers/arxiv_2104_12029/FastestIncrease.lean) under `1 < r₀ * (S₀ - I₀)`.

2. **Sign in the exponent of the `S₀ ≈ 1` final-size equation in Section 5 (`sirmodel.tex:216`, `arXiv:2104.12029v1`)**:
   Line 216 prints `1 - R_∞ ≈ e^{r₀ R_∞}` with a positive exponent rather than `1 - R_∞ = e^{-r₀ R_∞}`
   (the negative-exponent form immediately used in the fixed-point iteration `g(R) = 1 - e^{-r₀ R}`
   on line 220). For every `r₀ > 0` and `R ∈ (0, 1)`, `1 - R < 1 < e^{r₀ R}`, so `1 - R = e^{r₀ R}`
   has no solution in `(0, 1)`.
   - Counterexample: `Papers.arxiv_2104_12029.counterexample_eq15_positive_exponent` in
     [`ErrataAndWitnesses.lean`](Papers/arxiv_2104_12029/ErrataAndWitnesses.lean).
   - Repaired statement: `existsUnique_limitFinalRemoved`, `limitFinalRemoved_eq`,
     `strictMonoOn_limitFinalRemoved`, `tendsto_limitFinalRemoved_atTop`, and
     `tendsto_sirFixedPtIter_one` in [`FinalSize.lean`](Papers/arxiv_2104_12029/FinalSize.lean).

3. **Square-root branch flip in the Section 8 modified SIR system for `r₀ > 2` (`sirmodel.tex:351–382`, `409–417`, `arXiv:2104.12029v1`)**:
   Section 8 writes the square-root ODE `dS/dτ = -r₀ √(2S - 1) I`, the conservation relation
   `r₀ R = 1 - √(2S - 1)`, and the explicit `tanh`/`sech²` solution for all `r₀ > 1`. However,
   when `r₀ > 2`, the limiting removed proportion satisfies `r₀ R_∞ = 2 (1 - 1 / r₀) > 1`, so past
   the turning point `r₀ R(τ) = 1` (after the infection peak `τ*`), the explicit trajectory touches
   `S = 1 / 2` tangentially and enters the sign-flipped branch `r₀ R = 1 + √(2S - 1)` with
   `dS/dτ = +r₀ √(2S - 1) I > 0`, failing the original square-root ODE on `ℝ`.
   - Counterexample: `Papers.arxiv_2104_12029.modSIR_branch_flip_of_gt_one`,
     `Papers.arxiv_2104_12029.not_isModifiedSIRSolutionOn_univ_of_two_lt`, and
     `Papers.arxiv_2104_12029.counterexample_modSIR_branch_flip` (`r₀ = 3`, `τ* = 0`, `τ = 1`)
     in [`ErrataAndWitnesses.lean`](Papers/arxiv_2104_12029/ErrataAndWitnesses.lean).
   - Repaired statement: `isModifiedSIRSolutionOn_preTurn` (valid on `{τ | r₀ * R τ ≤ 1}` for all
     `r₀ > 1`, containing `(-∞, τ*]`), `isModifiedSIRSolutionOn_univ` (valid globally on `ℝ` for
     `1 < r₀ ≤ 2`), and global polynomial ODE validity `hasDerivAt_modSIRSusceptible_poly` /
     `hasDerivAt_modSIRInfected_poly` on `ℝ` for all `r₀ > 1` in
     [`ModifiedSIR.lean`](Papers/arxiv_2104_12029/ModifiedSIR.lean).

## Module Overview

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| [`SIRModel.lean`](Papers/arxiv_2104_12029/SIRModel.lean) | Sections 1–3 | Physical-time (`IsSIRSolution`) and rescaled-time (`IsRescaledSIRSolution`) SIR equations, reproduction numbers (`basicReproNumber`, `effectiveReproNumber`), conservation `S + I + R = 1`, all three two-equation reductions, exponential/logarithmic first integrals, integral formulas `timeOfRemoved` and `timeOfSusceptible`, and global existence and uniqueness on `[0, ∞)`. |
| [`PeakInfection.lean`](Papers/arxiv_2104_12029/PeakInfection.lean) | Sections 1, 2 & 4 (Proposition 1) | Peak values `S*`, `I*`, `R*`, phase-plane `susceptibleOfRemoved` / `infectedOfRemoved` with `dS/dR` and `dI/dR`, existence and uniqueness of peak time `τ*` (`r₀ S(τ*) = 1`), unimodality of `I` in `τ` and `R`, asymmetry of `I` about its peak (`I'''(τ*) = r₀² I*³ > 0`), monotone decay when `r₀ S₀ ≤ 1`, comparative statics in `r₀`, and `R* ≤ S₀ / e < 1 / e`. |
| [`FinalSize.lean`](Papers/arxiv_2104_12029/FinalSize.lean) | Section 5 (Proposition 2) | Existence and uniqueness for `1 - R_∞ = S₀ e^{-r₀ R_∞}`, long-time convergence `(S, I, R) → (S_∞, 0, R_∞)`, strict monotonicity and `r₀ → ∞` limits (for both `S₀ ∈ (0, 1)` and `S₀ = 1`), sharp bound `1 - 1 / r₀ < R_∞`, `S₀ → 1⁻` continuity, and monotone convergence of the fixed-point iteration `sirFixedPtIter`. |
| [`FastestIncrease.lean`](Papers/arxiv_2104_12029/FastestIncrease.lean) | Sections 6 & 7 (Proposition 3) | Derivative comparison `deriv I τ ≤ -deriv S τ`, universal `r₀ / 4` and `b / 4` bounds, second derivatives of `S` and `I`, inflection-point existence/uniqueness (`r₀ I = r₀ S - 1`) and unimodality of `-dS/dτ` for `r₀ (S₀ - I₀) > 1`, uniform convergence on `[0, T]` to the SI model as `a → 0⁺` with `b` fixed, and non-uniformity on `[0, ∞)`. |
| [`SIModel.lean`](Papers/arxiv_2104_12029/SIModel.lean) | Section 7 | Closed-form `tanh` and `Real.sech ^ 2` logistic solution (`siSusceptible`, `siInfected`, `siRate`), log-odds inversion, symmetry, unimodality, identification with `TauCeti.Probability.logisticMeasure` (CDF, PDF, total integral `1`, mean `t*`, and standard deviation `(π / √3) * (1 / b)`), and global uniqueness on `ℝ`. |
| [`ModifiedSIR.lean`](Papers/arxiv_2104_12029/ModifiedSIR.lean) | Section 8 | Kermack–McKendrick modified SIR model with `r₀ √(2S - 1)`, phase-plane `dS/dR` and `dI/dR`, quadratic conservation `S = 1 - r₀ R + ½ r₀² R²`, logistic reduction, explicit `tanh`/`Real.sech ^ 2` solution and global uniqueness, `1 / 2` epidemic caps, asymptotic limits, and strict comparison with the standard SIR model. |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2104_12029/ErrataAndWitnesses.lean) | Sections 5, 6 & 8 | Compiling counterexamples for the Section 6 Proposition 3 threshold, Section 5 exponent sign, and Section 8 `r₀ > 2` branch flip, plus concrete supercritical and subcritical SIR trajectory witnesses. |
| [`../arxiv-2104.12029.lean`](Papers/arxiv_2104_12029/) | All | Top-level module re-exporting the entire formalization. |
