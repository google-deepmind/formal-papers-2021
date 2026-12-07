# Formalization of *Conditions for Advantageous Quantum Bitcoin Mining* (`arXiv:2110.00878`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Robert R. Nerem and Daya R. Gaur, *"Conditions for
Advantageous Quantum Bitcoin Mining"* (`arXiv:2110.00878`), proved unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *Conditions for Advantageous Quantum Bitcoin Mining*
- **Author(s)**: Robert R. Nerem, Daya R. Gaur
- **Copyright**: Copyright © 2021 Robert R. Nerem, Daya R. Gaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00878 (`arXiv:2110.00878v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2110_00878` and are re-exported from
`Papers/arxiv_2110_00878.lean`. The formalization reuses upstream quantum query-complexity,
discrete-time Markov-chain, and exponential-distribution libraries from `CslibFrontier` and
`Mathlib`:

- `Papers/arxiv_2110_00878/GroverMining.lean`: Bitcoin block headers, feasibility/validity, and
  difficulty `D = 2 ^ 256 / τ` (Section 3.1, Problem 2); **Theorem 1** (`thm:prob`, Eq. (26) in
  Gingrich et al.) proved directly from `Cslib.Quantum.sum_regProb_run_grover` on genuine
  Hilbert-space quantum states; parallel Grover success probability `ν` and small-power
  approximation `ν̃`; exponential classical arrival probability `μ = 1 - e^{-λ T}` and
  memorylessness via `ProbabilityTheory.expMeasure`; and exact closed-form integration of the
  aggressive mining approximation `φ̃` (Section 4.1.1).
- `Papers/arxiv_2110_00878/MarkovChain.lean`: the 8-state discrete-time quantum mining Markov
  chain (Figure 1, `fig:markov`) realized as a `Cslib.Probability.MarkovChain MiningState`;
  **Lemma 1** (`p₁₄`) and **Theorem 2** (`thm:success`, `P = p₁₄ + p₁₈`, `p₁₂ = 1 - p₁₄`,
  peaceful specialization, absorbing completeness) proved both via exact `n`-step limits
  (`Tendsto`) and via `Cslib.Probability.MarkovChain.firstHit` geometric series; and the
  small-computational-power closed forms `p̃₁₄`, `p̃₁₈`, and `P̃` (`eq:probility of success`,
  Section 4.1.2).
- `Papers/arxiv_2110_00878/Optimization.lean`: principal branch `lambertW` of the real Lambert
  `W` function on `[-e⁻¹, ∞)`, the optimal dimensionless time `y₀ = W(-2 / e²) + 2`,
  **Theorem 3** (`thm:max`, Section 4.1.3) proving that `p̃₁₄(K)` attains its unique strict global
  maximum on `(0, ∞)` at `K = y₀ r / λ` independently of `m` and `D`, the survival identity
  `e^{-y₀} = (2 - y₀) / 2`, and verified 8-digit numerical enclosures
  `1.59362426 < y₀ < 1.59362427`, `0.20318 < e^{-y₀} < 0.20319`, and `15.936 < 10 y₀ < 15.937`.
- `Papers/arxiv_2110_00878/Efficiency.lean`: effective hash rate (`eq:eff hash`), expected Grover
  iterations and cost per block (`eq:Qcost`, `eq:Q efficiency`), the optimal constant
  `a = (e^{y₀} - 1) / y₀² = 1 / (y₀(2 - y₀))` (`1.54413 < a < 1.54414`), the first-order Taylor
  expansion `x / (a + x) ≈ x / a` (`eq:x/a`), the advantageous quantum mining equivalences
  (`eq:1conditions`, `eq:effecient`, `eq:introcond`: `Q < C r b` with `b = 4 / (a λ₀)` and
  `2.59044 < 4 / a < 2.59045`), sufficiency of peaceful advantage for aggressive mining, verified
  numerical estimates for the Section 4.3 hardware example, and joint non-vacuity witnesses for
  the headline theorems.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_00878` |
| :--- | :--- |
| Theorem 1 (`thm:prob`, L217–223) | `grover_search_marked_prob`, `grover_search_marked_prob_general` |
| Problem 2 (`pro:mining`, L252–261) | `BlockHeader`, `IsFeasibleHeader`, `IsValidHeader`, `miningDifficulty` |
| Figure 1 (`fig:markov`, L338–385) | `MiningState`, `miningMarkovChain` |
| Exponential memorylessness (L395–400) | `expMeasure_Ioi_eq`, `expMeasure_memoryless` |
| Transition probabilities `ν, μ, φ, φ̃` (L432–504) | `groverParallelSuccessProb`, `classicalArrivalProb_eq_integral`, `classicalArrivalProb_eq_cdf_expMeasure`, `aggressiveNormFactor_mul_integral`, `approxPhiIntegral_eq_approxPhi` |
| Lemma 1 (L510–537) | `tendsto_pow_s1_s4`, `firstHit_s4_tsum`, `firstHit_s4_formulas` |
| Theorem 2 (`thm:success`, L547–568) | `tendsto_pow_s1_success`, `tendsto_pow_s1_s8`, `firstHit_s2_tsum`, `firstHit_s8_tsum`, `successProb_peaceful`, `absorbing_probs_sum_eq_one` |
| Closed-form `P̃` (`eq:probility of success`, L575–584) | `approxP14_eq_p14`, `approxP18_eq_p18`, `approxSuccessProb_eq_successProb` |
| Theorem 3 (`thm:max`, L594–643) | `lambertW`, `y0`, `approxP14_eq_reducedP14`, `hasDerivAt_reducedP14`, `approxP14_isMaxOn`, `approxP14_lt_at_optimal`, `y0_bounds` |
| Survival probability at optimal time (L644–648) | `classical_no_block_at_optimal`, `exp_neg_y0_eq`, `exp_neg_y0_bounds`, `optimal_minutes_bounds` |
| Effective hash rate & efficiency (`eq:eff hash`, `eq:1conditions`, `eq:x/a`, `eq:effecient`, `eq:introcond`, L654–714) | `effectiveHashRate`, `quantumCostPerBlock`, `IsQuantumAdvantageous`, `optConstA`, `optConstA_eq_inv_mul`, `optConstA_bounds`, `four_div_optConstA_bounds`, `approxP14_at_optimal`, `hasDerivAt_optProb_zero`, `tendsto_optProb_div_linear`, `advantageous_linear_iff_effecient`, `advantageous_linear_iff_introcond`, `advantageous_exact_opt_iff`, `advantageous_peaceful_implies_aggressive`, `quantum_advantage_eq_hash_ratio` |
| Example application (Section 4.3, L719–756) | `example_rate_bounds`, `example_x_eq`, `example_p14_bounds`, `example_effectiveHashRate_bounds`, `example_networkHashRate_bounds`, `example_efficiency_ratio_bounds` |

## Scope & Precision Notes

- **Standing non-degeneracy hypotheses**: Lemma 1 and Theorem 2 require `0 < μ ∨ 0 < ν` so that
  the `(1) ↔ (3)` cycle does not persist with probability `1` (satisfied automatically in the
  mining model whenever `λ > 0` and `T > 0`, where `μ = 1 - e^{-λ T} > 0`). Theorem 3 maximizes
  `p̃₁₄(K)` over continuous `K ∈ (0, ∞)` with `D, m, r, λ > 0`.
- **Section 4.3 efficiency ratio**: For the Section 4.3 hardware parameters (`r = 224`,
  `m = 1`, `D = 10^{20}`, `λ₀ = 1 / 600`), both the unapproximated optimal efficiency multiplier
  `4 r / (λ₀ (a + x))` and the linear-regime multiplier `4 r / (λ₀ a)` evaluate to
  `3.48155... × 10⁵` (`example_efficiency_ratio_bounds`, agreeing to better than `10⁻³`),
  compared to the rounded prose value `3.49 × 10⁵` printed in Eq. `eq:condition`.
