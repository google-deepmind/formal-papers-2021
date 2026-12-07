# Relaxation Dynamics of SIR-Flocks with Random Epidemic States (`arXiv:2110.15539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seung-Yeal Ha, Hansol Park, and Seoyeon Yang, *"Relaxation dynamics of SIR-flocks with random epidemic states"* (`arXiv:2110.15539v1`, compiled source `SIR.tex`).

## Formalization Notes

All items below concern compiled statements in `SIR.tex` (`arXiv:2110.15539v1`) that fail as literally written under the paper's standing assumptions, together with compiling counterexamples and amended formulations in `Papers/arxiv_2110_15539/`.

1. **Section 2.2, Proposition 2.3 (Framework `(ℱ2)`, `SIR.tex` lines 304–319, Eq. (2.9))**:
   - **Note**: For `N ≥ 3` and `α > 1`, the literal conditions of `(ℱ2)` in Eq. (2.9) — `D(X⁰) < y*`, `Λ > (M̃_r / m̃_a)^{β - α}` (with `Λ` defined in Eq. (2.7) using `max{D₁(0), 1}^𝒬`), and the line-308 inequality `-γ₁ (γ₁(α - 1) / (γ₂(β - 1)))^{(β - α)(α - 1)} + γ₂ (γ₁(α - 1) / (γ₂(β - 1)))^{(β - α)(β - 1)} + γ₃ ≤ 0` — do not prevent particles in a multi-cluster configuration from drifting unboundedly apart when `N = 6`. In particular, Eq. (2.7) uses `max{D₁(0), 1}^𝒬` and Eq. (2.9) uses exponent `β - α` rather than `1 / (β - α)` (together with non-matching critical exponents), so the literal hypotheses do not enforce the uniform minimal-distance lower bound `minDist (X t) ≥ (M̃_r / m̃_a)^{1 / (β - α)}` needed to control `maxDist (X t)`.
   - **Counterexample**: [`counterexample_prop_2_3_F2`](Papers/arxiv_2110_15539/SwarmalatorCounterexamples.lean) constructs an explicit `N = 6`, `d = 1` swarmalator system (`α = 8, β = 9, Ψ̃_a ≡ 1, Ψ̃_r ≡ 100, κ = 1`, `X₀ i = 20 i`, `w = (0, g_3, g_3, g_3, g_3, g_3)`) satisfying every literal condition of `(ℱ2)` whose global solution has unbounded `maxDist (X t)`.
   - **Formalization**: [`proposition_2_3_F2`](Papers/arxiv_2110_15539/SwarmalatorDiamBounds.lean) and [`proposition_2_3`](Papers/arxiv_2110_15539/SwarmalatorDiamBounds.lean) strengthen `(ℱ2)` by assuming `N = 2 ∨ ∀ t ≥ 0, (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist (X t)` together with `maxDist X₀ ≤ R` and `S.diamRate R ≤ 0`.

2. **Section 2.2, Theorem 2.1 (`SIR.tex` lines 340–348)**:
   - **Note**: Theorem 2.1 omits the zero-mean natural velocity assumption `∑_{i=1}^N w_i = 0` (the center of mass satisfies `(1/N) ∑_i ẋ_i = (1/N) ∑_i w_i`).
   - **Counterexample**: [`counterexample_theorem_2_1_nonzero_mean_vel`](Papers/arxiv_2110_15539/SwarmalatorCounterexamples.lean) constructs an `N = 2`, `d = 1` Kuramoto-cosine swarmalator (`J = 0, α = 1, β = 2, γ = 0, κ = 1, ν ≡ 0, w_0 = w_1 = e_0 ≠ 0`) satisfying `(ℱ1)` and `0 < phaseDiam Θ₀ < π` whose global solution satisfies `∑_i x_i(t) = 100 e_0 + 2 t e_0` and therefore does not converge.
   - **Formalization**: [`theorem_2_1`](Papers/arxiv_2110_15539/Swarmalator.lean) adds the explicit zero-mean velocity hypothesis `∑ i : Fin N, w i = 0`.

3. **Section 2.3, Lemma 2.1(i) (`SIR.tex` lines 397 and 427)**:
   - **Note**: The right-hand side of inequality `(i)` omits the coupling strengths `κ₂` and `κ₃` (which appear in Eqs. (2.13)–(2.14) and in part `(ii)` at line 398).
   - **Counterexample**: [`counterexample_lemma_2_1_missing_kappa`](Papers/arxiv_2110_15539/ClusterEstimates.lean) constructs an `N = 2`, `d = 1` configuration (`κ₂ = 2, κ₃ = 1, α = 1, β = 2`, `W_i = (1, 0, 0)`, unit-separated positions) for which `ℐ₁₁ + ℐ₁₃ = -12 < -4`, giving a counterexample to the displayed inequality without `κ₂, κ₃`.
   - **Formalization**: [`lemma_2_1`](Papers/arxiv_2110_15539/ClusterEstimates.lean) includes `P.κ₂` and `P.κ₃` in both terms of part `(i)`.

4. **Section 2.3, Theorem 2.2 (`SIR.tex` lines 482–487)**:
   - **Note**: The standing assumptions at `SIR.tex` line 103 only require `κ₂, κ₃ ≥ 0`, and Theorem 2.2 omits the strict positivity condition `0 < κ₃` used in Eq. (2.16) (`c₂ = 2 κ₃ m_r |𝒞| / N > 0`).
   - **Counterexample**: [`counterexample_theorem_2_2_zero_kappa3`](Papers/arxiv_2110_15539/ClusterEstimates.lean) constructs an `N = 2`, `d = 1` system with `κ₃ = 0, κ₂ = 2, α = 2, β = 3` and non-collisional initial data `minDist x₀ = 1` for which no global non-collisional classical solution exists on `[0, ∞)` (the particles collide in finite time).
   - **Formalization**: [`no_finite_time_collision`](Papers/arxiv_2110_15539/ClusterEstimates.lean) and [`theorem_2_2`](Papers/arxiv_2110_15539/WellPosedness.lean) assume `0 < P.κ₃`.

5. **Section 3.2, Proposition 3.1 (Homogeneous Reduction, `SIR.tex` lines 590–606, Eqs. (3.9)–(3.10))**:
   - **Note**: Equation (3.9) at line 593 prints `Ψ = 0` instead of `γ = 0` (the interaction exponent in Eq. (3.1) governing `a^{ij}`). When `γ > 0`, `a^{ij}(x) = (‖x_i - x_j‖ + L)^{-γ} ≠ 1` whenever `‖x_i - x_j‖ + L ≠ 1` (in particular, `a^{ij}(x) < 1` whenever `‖x_i - x_j‖ + L > 1`, e.g., when `L ≥ 1` and `‖x_i - x_j‖ > 0`), so Eq. (3.10) fails even with `κ₁ = a / (N - 1)` and `b^i = b`.
   - **Counterexample**: [`counterexample_sec3_nonzero_gamma`](Papers/arxiv_2110_15539/HomogeneousReduction.lean) constructs an explicit `N = 2`, `d = 1` system with `γ = 1 > 0`, `L = 1`, `κ₁ = a = 1`, `b = 1`, `x₀ = (0, 1)`, and `W₀ = (1/2, 1/2, 0)` where both the single SIR and SIR-flock solutions exist globally yet `W t i ≠ Wsingle t`.
   - **Formalization**: [`proposition_3_2_reduction`](Papers/arxiv_2110_15539/HomogeneousReduction.lean) assumes `P.γ = 0`.

6. **Section 5, Theorem 5.1(2) (`SIR.tex` lines 854–863)**:
   - **Note**: Under the standing assumption `0 ≤ κ₂, κ₃` (`SIR.tex` line 103), Theorem 5.1(2) writes `κ₂` in the denominator of `(κ₃ M_r / (κ₂ m_a))^{β - α}` without explicitly assuming `0 < κ₂`. In the degenerate case `κ₂ = 0` (`m_a` / `ε_a` positive), the attractive force vanishes and particles separate unboundedly.
   - **Counterexample**: [`counterexample_zero_kappa2_unbounded`](Papers/arxiv_2110_15539/DistanceBounds.lean) constructs an explicit `N = 2`, `d = 1` global classical solution with `κ₂ = 0, κ₃ = 1, α = 1, β = 2` whose diameter `maxDist (x t) = 2 √(1 + t / 2)` diverges to `+∞`.
   - **Formalization**: [`theorem_5_1`](Papers/arxiv_2110_15539/DistanceBounds.lean) and [`theorem_5_1_upper_of_kappa2_pos`](Papers/arxiv_2110_15539/DistanceBounds.lean) assume `0 < P.κ₂` (under which boundedness holds unconditionally without the `Λ` inequality).

7. **Section 5.1–5.2, Lemma 5.2 (`SIR.tex` lines 954–1008, 1036), Lemma 5.3 (`SIR.tex` lines 1013–1028), and Remark 5.1 (`SIR.tex` lines 1158–1160)**:
   - **Note**: Under the standing assumption `0 ≤ κ₂, κ₃` (`SIR.tex` line 103), neither Lemma 5.2, Lemma 5.3, the proof of Theorem 5.1(1) (line 1036), nor Remark 5.1 at lines 1158–1160 assumes `0 < κ₃`. When `κ₃ = 0 < κ₂`: (a) the Lemma 5.2 formula `δ_𝒬 = min{D(0), (κ₃ m_r / (κ₂ M_a))^{1 / (β - α)}}` collapses to `0`, giving a counterexample to `δ_𝒬 > 0` at line 1036; (b) on compact intervals `[0, T]`, non-collisional classical solutions to Eq. (1.6) can shrink `maxDist (x T)` and `orderedDist (x T) 0` below any `δ > 0`, giving a counterexample to any `T`-independent lower bound in Lemmas 5.2 and 5.3; and (c) Remark 5.1 at lines 1158–1160 overlooks finite-time collisions when `κ₃ = 0 < κ₂` (`counterexample_theorem_2_2_zero_kappa3`).
   - **Counterexample**: [`counterexample_lemma_5_2_zero_kappa3`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean) constructs an explicit `N = 2, d = 1` system with `κ₃ = 0, κ₂ = 2, α = 2, β = 3` and `minDist x₀ = 1` where `δ_𝒬 = 0` and, for every `δ > 0`, a classical non-collisional solution on `[0, T]` (`T > 0`) satisfies `maxDist (x T) < δ` and `orderedDist (x T) 0 < δ`. (Global finite-time collision when `κ₃ = 0 < κ₂` is proved in [`counterexample_theorem_2_2_zero_kappa3`](Papers/arxiv_2110_15539/ClusterEstimates.lean).)
   - **Formalization**: [`lemma_5_2_maxDist_lower_uniform`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean), [`lemma_5_2_maxDist_lower`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean), [`lemma_5_3_backward_prop_uniform`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean), and [`lemma_5_3_backward_prop`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean) assume `0 < P.κ₃`. Meanwhile, [`theorem_5_1_lower`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean) and [`theorem_5_1`](Papers/arxiv_2110_15539/DistanceBounds.lean) Part 1 establish the global `[0, ∞)` uniform lower bound *without* `0 < P.κ₃` by combining the `0 < P.κ₃` case with [`not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos`](Papers/arxiv_2110_15539/ClusterEstimates.lean) and the constant-trajectory case `P.κ₂ = P.κ₃ = 0`.

8. **Section 6, Theorem 6.1 (`SIR.tex` lines 1195–1252)**:
   - **Note**: The statement of Theorem 6.1 (`SIR.tex` lines 1195–1203) lists only `Λ > (κ₃ M_r / (κ₂ m_a))^{β - α}`, omitting (a) strict positivity `0 < κ₂` needed both to avoid division by `0` in that ratio and to prevent unbounded spatial separation, and (b) the recovery-rate threshold Eq. (4.3) (`∀ i, κ₁ (N - 1) / L^γ < b^i`) from Theorem 4.1(2) invoked in the proof at line 1225 for exponential infection decay.
   - **Counterexample**: [`counterexample_zero_kappa2_unbounded`](Papers/arxiv_2110_15539/DistanceBounds.lean) already exhibits an `N = 2, d = 1` global classical solution with `κ₂ = 0` (even for `W₀ = ((1, 0, 0), (1, 0, 0))`, where `I_i ≡ 0` satisfies Eq. (4.3) trivially) whose positions diverge as `2 √(1 + t / 2)` and therefore do not converge to any `x^∞`.
   - **Formalization**: [`theorem_6_1`](Papers/arxiv_2110_15539/SpatialRelaxation.lean) assumes `0 < P.κ₂` and Eq. (4.3) (omitting the superfluous `Λ` bound), while [`theorem_6_1_relaxed`](Papers/arxiv_2110_15539/SpatialRelaxation.lean) weakens Eq. (4.3) to the pointwise threshold Eq. (4.4); neither requires `0 < P.κ₃` thanks to [`not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos`](Papers/arxiv_2110_15539/ClusterEstimates.lean) and [`theorem_5_1_lower`](Papers/arxiv_2110_15539/DistanceLowerBounds.lean).

9. **Section 6, Theorem 6.2 (Two-Particle Infection Decay, `SIR.tex` lines 1311–1343)**:
   - **Note**: Theorem 6.2 (at `SIR.tex` lines 1311–1323) (a) cites system Eq. (2.1) (the classical single SIR ODE) instead of the SIR-flock system Eq. (1.6), (b) leaves `0 < κ₂, 0 < κ₃` implicit from the equilibrium formula `x^∞ = (κ₃ ε_r / (κ₂ (1 + ε_a)))^{1 / (β - α)}` at line 1308, and (c) asserts `0 < A` and the strict inequality `|I₁(t) + I₂(t)| < A e^{-(b/2)t}` for the explicit constant `A := e^{t_{ε*}} ∫_0^{t_{ε*}} (I₁(t) + I₂(t)) dt` without assuming `0 < I₁(0) + I₂(0)`. When `I₁(0) = I₂(0) = 0`, `I₁(t) = I₂(t) = 0` for all `t ≥ 0`, giving `A = 0` and giving a counterexample to `0 < A`.
   - **Counterexample**: [`counterexample_theorem_6_2_zero_infection`](Papers/arxiv_2110_15539/TwoParticle.lean) constructs an explicit `N = 2, d = 1` global classical solution (`0 < κ₂, 0 < κ₃`, `b = 1 > 2 κ₁ / (r_∞ + L)^γ`, equilibrium separation `twoParticleEqDist P`, and `W₀ = ((1, 0, 0), (1, 0, 0))`) for which `A = 0` and `¬ 0 < A` for all `t_{ε*}`.
   - **Formalization**: [`theorem_6_2_two_particle_decay`](Papers/arxiv_2110_15539/TwoParticle.lean) assumes `IsSIRFlockSolution` (Eq. (1.6)), `0 < P.κ₂`, and `0 < P.κ₃` to establish `∃ A > 0`, while [`theorem_6_2_two_particle_decay_explicit_A`](Papers/arxiv_2110_15539/TwoParticle.lean) establishes the exact integral constant `A` under the additional hypothesis `0 < (W₀ 0).I + (W₀ 1).I`.

## Source & Attribution

- **Title**: *Relaxation dynamics of SIR-flocks with random epidemic states*
- **Author(s)**: Seung-Yeal Ha, Hansol Park, Seoyeon Yang
- **Copyright**: Copyright © 2021 Seung-Yeal Ha, Hansol Park, Seoyeon Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15539 (`arXiv:2110.15539`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Generalizations

- **Formalized mathematical scope**: All definitions, propositions, lemmas, theorems, corollaries, and remarks in Sections 1–6 of `SIR.tex` (`arXiv:2110.15539v1`, 1,573 lines), together with the compartmental flow structure depicted in the diagram of Section 3.1, unconditional non-degenerate joint-hypothesis witness theorems (`Witnesses.lean`), and reusable multivariate real-analytic Łojasiewicz gradient inequality and perturbed analytic gradient-flow modules in `PaperLib.Analysis.GradientFlow`. Section 7 consists solely of numerical simulation plots (`sir1`–`move2`), and Section 8 is a prose summary; neither contains mathematical theorem statements.
- **Generalizations & statement repairs**:
  - Several results hold in strictly greater generality than stated in `SIR.tex`: `proposition_2_2` omits the unnecessary `0 < S.κ` condition; `proposition_2_3_F1` and `theorem_5_1_upper_of_kappa2_pos` omit the superfluous `Λ` lower-bound threshold; `theorem_5_1` Part 1 (`theorem_5_1_lower`) holds without `0 < P.κ₃` by combining the `0 < P.κ₃` estimate with finite-time collision contradiction (`κ₃ = 0 < κ₂`) and constant-trajectory preservation (`κ₂ = κ₃ = 0`); `theorem_6_1` omits the superfluous `Λ` threshold (under `0 < P.κ₂` and Eq. (4.3), as documented in [Formalization Notes](#formalization-notes)) and `theorem_6_1_relaxed` weakens Eq. (4.3) to Eq. (4.4); `proposition_2_3_F2_of_crit` omits the line-308 discriminant and maximality hypotheses once a root `y_star` is supplied; `theorem_2_1` weakens `0 < phaseDiam Θ₀ < π` to `phaseDiam Θ₀ < π`; `theorem_6_1_two_particle` holds in arbitrary dimension `d` and arbitrary initial simplex states `W₀ ∈ 𝒮^2`; and `theorem_6_2_two_particle_decay` yields `∃ A > 0` without `0 < I₁(0) + I₂(0)` while `theorem_6_2_two_particle_decay_explicit_A` recovers the explicit integral constant `A` under `0 < I₁(0) + I₂(0)`.
  - Nine statement discrepancies in `arXiv:2110.15539v1` are documented in [Formalization Notes](#formalization-notes), each paired with a compiling counterexample and its amended theorem.

## Module Map

All declarations live in `namespace Papers.arxiv_2110_15539` and are re-exported by `Papers/arxiv_2110_15539.lean`.

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec 1, 3 | `SIRCompartment`, `epidemicSimplex`, `similarityKernel`, `attrWeight`, `repWeight`, `interactionWeight`, `FlockInteraction`, `standardFlockInteraction`, `posDeriv`, `epidemicDeriv`, `IsNoncollisional`, `IsSIRFlockSolution`, `IsSymptomVector`, `IsConfirmedPatient` |
| `Distances.lean` | Sec 2.2, 5 | `numPairs`, `upperPairs`, `orderedDist`, `minDist`, `maxDist`, `lambdaConst`, continuity & rank-counting API |
| `SingleSIR.lean` | Sec 2.1 | `classicSIRDeriv`, `IsClassicSIRSolution`, `proposition_2_1` (Proposition 2.1) |
| `HomogeneousReduction.lean` | Sec 3.2 | `proposition_3_2_reduction` (Proposition 3.1, Eqs. (3.9)–(3.10)), `counterexample_sec3_nonzero_gamma` |
| `SwarmalatorDefs.lean` | Sec 2.2 | `phaseDiam`, `SwarmalatorCoupling`, `kuramotoSwarmalatorCoupling`, `swarmPosDeriv`, `swarmPhaseDeriv`, `sum_swarmPosDeriv`, `IsSwarmalatorSolution` |
| `SwarmalatorBounds.lean` | Sec 2.2 | `clusterVar`, `swarmMinDistLowerBound`, `clusterVar_contradiction`, `sup_le_of_deriv_nonpos_Icc` |
| `SwarmalatorWellPosedness.lean` | Sec 2.2 | `minDist_ge_of_posDeriv_Icc`, `minDist_ge_of_isSwarmalatorSolution`, `proposition_2_2` (Proposition 2.2) |
| `SwarmalatorDiamBounds.lean` | Sec 2.2 | `proposition_2_3_F1`, `proposition_2_3_F2`, `proposition_2_3_F2_of_crit`, `proposition_2_3` (Proposition 2.3) |
| `SwarmalatorCounterexamples.lean` | Sec 2.2 | `counterexample_prop_2_3_F2`, `counterexample_theorem_2_1_nonzero_mean_vel` |
| `Swarmalator.lean` | Sec 2.2 | `phaseDiam_exp_decay_of_dist_bounds`, `theorem_2_1` (Theorem 2.1) |
| `EpidemicRelaxation.lean` | Sec 4 | `mem_epidemicSimplex_on_Icc`, `lemma_4_1` (Lemma 4.1), `theorem_4_1_relaxation`, `theorem_4_1_exp_decay`, `theorem_4_1` (Theorem 4.1), `corollary_4_1` (Corollary 4.1, Eq. (4.4)), `remark_4_1` |
| `ClusterEstimates.lean` | Sec 2.3 | `clusterDiamSq`, `clusterDiam`, `hasDerivAt_clusterDiamSq`, `lemma_2_1` (Lemma 2.1), `counterexample_lemma_2_1_missing_kappa`, `no_finite_time_collision`, `not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos`, `counterexample_theorem_2_2_zero_kappa3` |
| `DistanceLowerBounds.lean` | Sec 5.1 | `lemma_5_1_maxDist_deriv`, `lemma_5_2_maxDist_lower_uniform`, `lemma_5_2_maxDist_lower`, `counterexample_lemma_5_2_zero_kappa3`, `lemma_5_3_backward_prop_uniform`, `lemma_5_3_backward_prop`, `theorem_5_1_lower_uniform`, `theorem_5_1_lower` |
| `DistanceBounds.lean` | Sec 5, 5.2 | `lemma_5_4_ode_upper` (Lemma 5.4), `theorem_5_1_upper_of_kappa2_pos`, `theorem_5_1` (Theorem 5.1), `counterexample_zero_kappa2_unbounded` |
| `WellPosedness.lean` | Sec 2.3 | `theorem_2_2` (Theorem 2.2), `theorem_2_2_Icc` |
| `SpatialPotential.lean` | Sec 6 | `proposition_6_1` (Proposition 6.1), `pairPotential`, `flockPotential`, `asympPosDeriv`, `spatial_relaxation_of_bounds_and_exp_decay_equilibrium`, `spatial_relaxation_of_bounds_and_exp_decay` |
| `SpatialRelaxation.lean` | Sec 6 | `theorem_6_1_relaxed`, `theorem_6_1` (Theorem 6.1) |
| `TwoParticle.lean` | Sec 6 | `twoParticleEqDist`, `two_particle_center_const`, `theorem_6_1_two_particle`, `theorem_6_2_two_particle_decay`, `theorem_6_2_two_particle_decay_explicit_A`, `counterexample_theorem_6_2_zero_infection`, `remark_6_1_case_a`, `remark_6_1_total_infection` |
| `Witnesses.lean` | Sec 2–6 | `nonvacuity_sir_flock_relaxation`, `nonvacuity_two_particle_explicit_decay`, `nonvacuity_swarmalator_synchronization`, `nonvacuity_homogeneous_reduction` |
