# Monotonicity in the Averaging Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of E. Ben-Naim and P. L. Krapivsky, *Monotonicity in the averaging process* (`arXiv:2109.06984v1`).

## Source & Attribution

- **Title**: *Monotonicity in the averaging process*
- **Author(s)**: E. Ben-Naim, P. L. Krapivsky
- **Copyright**: Copyright © 2021 E. Ben-Naim, P. L. Krapivsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06984 (`arXiv:2109.06984v1`); DOI: https://doi.org/10.1088/1751-8121/ac354f; J. Phys. A 54, 494002 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2109_06984` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external `megatheorem`s.

Every analytical definition, rate equation, moment law, self-similar scaling ansatz, nonlinear profile solution, linear integro-differential eigenvalue reduction, asymptotic tail ODE, dispersion relation, extremal selection identity, monotonicity/limit property in the partial-averaging parameter `p`, crossover scale balance, and subleading logarithmic-derivative identity across Sections 1–4 and Appendices A–B of `arXiv:2109.06984v1` is formalized. Numerical Monte Carlo simulation measurements and curve-fit estimates reported in Figures 1–7 (`α = 0.272 ± 0.003`, `α = 0.2715 ± 0.0005`, `M_+ = 0.74 ± 0.01`, `β = 0.188 ± 0.01`, `μ = 3.6 ± 0.2`, `ρ = 0.6488 ± 0.0001`) are empirical simulation outputs rather than analytical theorems; the exact theoretical formulas plotted in those figures are formalized in full.

## Module Structure

- `Papers/arxiv_2109_06984.lean`: root umbrella importing all five modules.
- `Papers/arxiv_2109_06984/AveragingProcess.lean`:
  - Pairwise partial compromise `partialPairStep` (`\eqref{partial}`) and symmetric averaging `pairStep` (`\eqref{averaging}`), sum conservation, opinion-difference contraction by `|2p - 1|`, discrete `N`-agent update `agentPairUpdate`, and trajectory monotonicity `IsMonotonicAgent`.
  - Nonlinear kinetic collision operators `partialCollisionOp` (`\eqref{Fvt-eq-p}`) and `collisionOp` (`\eqref{Fvt-eq}`), translation, dilation, and parity symmetries.
  - Exact conservation of total mass (`integral_partialCollisionOp_eq_zero`) and mean opinion (`integral_mul_partialCollisionOp_eq_zero`), second-moment dissipation rate `-2 p (1 - p)` (`integral_sq_mul_partialCollisionOp_eq`), and exponential variance decay both at the operator level (`second_moment_decay_partial`, `second_moment_decay`) and directly along classical solutions `F(v, t)` of `\eqref{Fvt-eq-p}` and `\eqref{Fvt-eq}` (`partialCollisionOp_solution_mean_const`, `partialCollisionOp_solution_second_moment_decay`, `collisionOp_solution_second_moment_decay`, `\eqref{M2}`).
- `Papers/arxiv_2109_06984/SelfSimilarProfile.lean`:
  - Universal self-similar opinion profile `scalingProfile` (`𝓕(V) = 2 / (π (1 + V²)²)`) and time-dependent densities `selfSimilarDensityPartial` (`\eqref{Fvt-scaling-p}`) and `selfSimilarDensity` (`\eqref{Fvt-scaling}`).
  - Unit normalization (`integral_scalingProfile`), zero mean (`integral_mul_scalingProfile`), unit variance (`integral_sq_mul_scalingProfile`), exact partial-averaging collision identity `partialCollisionOp_scalingProfile`, and exact rate-equation verification `selfSimilarDensityPartial_solves_rateEq` and `selfSimilarDensity_solves_rateEq`.
- `Papers/arxiv_2109_06984/Monotonicity.lean`:
  - Linear kinetic operators `partialMonotonicOp` (`\eqref{Mvt-eq-p}`) and `monotonicOp` (`\eqref{Mvt-eq}`), dual reflection law `monotonicOp_reflect`, total monotonic fraction rate equation `integral_monotonicOp_eq` (`\eqref{Mt-eq}`), and universal bounds `e^{-t} ≤ M(t) ≤ 1` (`exp_neg_le_monotonicFraction`, `monotonicFraction_le_one`).
  - Multiplicative cascade operators `cascadeOp` (`\eqref{cascade-eq}`) and `partialCascadeOp`, self-similar scaling forms `selfSimilarMonotonic` (`\eqref{Mvt-scaling}`) and `selfSimilarMonotonicPartial`, integrated exponential decay `integral_selfSimilarMonotonic_eq` (`\eqref{Mt}`), and equivalence with the linear eigenvalue and cascade tail equations (`selfSimilarMonotonic_solves_iff` for `\eqref{MV-eq}`, `selfSimilarMonotonic_solves_cascade_iff` for `\eqref{MV-tail-eq}`, and `selfSimilarMonotonicPartial_solves_cascade_iff`).
  - Rigorous large-`V` multiplicative cascade asymptotics `tendsto_rpow_mul_integral_Ioi_right` and `tendsto_rpow_mul_integral_Ioi_rpow_right` (`2 ∫_V^∞ dU ℳ(U) ℱ(2V - U) ~ 2 ℳ(2V)` as `V → +∞`), negative-`V` reflection `integral_Ioi_scaling_eq_Iic`, left-tail algebraic ODE `leftTailPowerLaw_ode`, left-tail asymptotic negligibility `tendsto_rpow_mul_integral_Iic_left` and `tendsto_rpow_mul_monotonicScalingOp_left` (`\eqref{MV-tails}`), and positive/negative monotonic fractions `monotonicPosFraction` and `monotonicNegFraction` (`\eqref{M+}`).
- `Papers/arxiv_2109_06984/DispersionExtrema.lean`:
  - Algebraic tail dispersion relation `dispersionAlpha` (`\eqref{alpha-nu}`), `rpow_neg_solves_tail_iff`, strict concavity `strictConcaveOn_dispersionAlpha`, and unique global maximum `alphaStar` at `nuStar` (`\eqref{alpha}`, `\eqref{nu-star}`, `dispersionAlpha_le_alphaStar`, `dispersionAlpha_eq_alphaStar_iff`).
  - Tail-exponent asymmetry `nuStar < 5 - 4 * alphaStar < 4` (`nuStar_lt_leftTailExponent`, `leftTailExponent_lt_four`, `nuStar_lt_four`) and crossover scales `crossoverScalePos` and `crossoverScaleNeg` (`\eqref{MV-tails}`).
  - Partial-averaging dispersion relation `partialDispersionAlpha` (`\eqref{alpha-nu-p}`), `rpow_neg_solves_partialTail_iff`, unique maximization `partialAlphaStar` at `partialNuStar` (`\eqref{alpha-max}`), strict decrease of `partialAlphaStar` and strict increase of `partialNuStar` on `(0, 1)`, `partialNuStar_lt_four`, and boundary limits `p → 0⁺` (`1`) and `p → 1⁻` (`0`).
  - Subleading Bramson / Ebert–van Saarloos effective exponent `subleadingAlpha` and ansatz `subleadingMonotonicAnsatz` (`\eqref{w-t}`, `\eqref{alpha-t}`, `neg_deriv_log_subleadingMonotonicAnsatz`).
- `Papers/arxiv_2109_06984/Positivity.lean`:
  - Linear evolution operator `positivityOp` (`\eqref{Pvt-eq}`), dual negative-agent reflection `positivityOp_reflect`, and total positive fraction rate equation `integral_Ioi_positivityOp_eq` (`\eqref{Pt-eq}`).
  - Self-similar positive scaling form `selfSimilarPositive` (`\eqref{Pvt-scaling}`), integrated exponential decay `integral_Ioi_selfSimilarPositive_eq` (`\eqref{Pt}`), and eigenvalue reduction `selfSimilarPositive_solves_iff` (`\eqref{PV-eq}`).
  - Rigorous large-`V` gain asymptotics `tendsto_rpow_mul_positivityGain_right` and `tendsto_rpow_mul_positivityGain_rpow_right`, asymptotic operator `positivityTailScalingOp` (`\eqref{PV-asymp}`), dispersion equivalence `rpow_neg_solves_positivityTail_iff` (`\eqref{beta-mu}`), and dominance over `scalingProfile` for `μ < 4` (`scalingProfile_lt_rpow_of_lt_four`).
