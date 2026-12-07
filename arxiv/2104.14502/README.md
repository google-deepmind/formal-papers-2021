# Classical Simulated Annealing Using Quantum Analogues (`arXiv:2104.14502`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classical Simulated Annealing Using Quantum Analogues*
- **Author(s)**: Brian R. La Cour, James E. Troupe, Hans M. Mark
- **Copyright**: Copyright © 2016 The Author(s) (Brian R. La Cour, James E. Troupe, Hans M. Mark; published in *Journal of Statistical Physics*, 2016, DOI: 10.1007/s10955-016-1570-4; posted to arXiv in 2021 as `arXiv:2104.14502`; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14502 (`arXiv:2104.14502v1`, posted 2021); DOI: https://doi.org/10.1007/s10955-016-1570-4 (published 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, exact identities, Markov-chain dynamics,
problem-class characterizations, and analytical bounds of Brian R. La Cour, James E. Troupe, and
Hans M. Mark, *Classical Simulated Annealing Using Quantum Analogues* (`arXiv:2104.14502`), in
Lean 4 (`v4.36.0`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The source article combines exact mathematical definitions and analytical derivations (Sections 2,
3.1–3.6, and 4) with numerical Monte Carlo performance comparisons across random Ising instances
(Figs. 1–9 and Clopper–Pearson confidence-interval plots). Every deductive mathematical definition,
equation (Eqs. (1)–(5)), algorithm transition kernel (SA, SAM, SAQ), problem-class property, and
analytical inequality stated in the paper is formalized and proved with zero `sorry`s; the
empirical Monte Carlo simulation plots (Figs. 1–9) are experimental data outside the scope of
deductive proof.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2104_14502` and are re-exported by
`Papers/arxiv_2104_14502.lean`:

- **`Papers/arxiv_2104_14502/Defs.lean`** — Spin configuration space `SpinConfig n` (`{-1, +1}^n`,
  cardinality `2^n`), single- and multi-spin flip operators, general Ising energy `IsingInstance.energy`
  (Eq. (1)), global and local optimality, Ising-to-QUBO equivalence (`energy_eq_quboEnergy`,
  `isGlobalMin_iff_quboMin`) and MSB-first integer encoding `spinToNat` (`Cslib.BitString`),
  initial temperature bound `IsingInstance.initialTemp` (`|E(s)| ≤ T_0`, Eq. (2)) with linear and
  quadratic scaling, fast schedule `fastSchedule T₀ k = T₀ / k`, and Boltzmann / quantum-like
  tunneling acceptance probabilities (Eqs. (3)–(4)) with exact crossover threshold
  `boltzmannFactor_le_quantumTunnelingFactor_iff`.
- **`Papers/arxiv_2104_14502/MarkovChains.lean`** — Boltzmann distribution `boltzmannPMF`,
  symmetric SA (`saProposal`) and SAM (`samProposal`) proposal kernels, Metropolis transition
  kernels `saStep` and `samStep` built on `Cslib.Probability.MarkovChain.metropolis` with
  detailed balance (`isReversible_saStep`, `isReversible_samStep`) and Boltzmann stationarity,
  SAQ transition kernel `saqStep`, time-inhomogeneous `K`-step annealing chains (`saAnnealing`,
  `samAnnealing`, `saqAnnealing`), and exact single-spin-flip state-space traversal (`K = 2^n`,
  `not_surjective_of_lt_two_pow` and reflected Gray code `exists_singleFlip_traversal`).
- **`Papers/arxiv_2104_14502/BenchmarkProblems.lean`** — False minimum problem (`falseMinField`,
  coupling-independent gap `falseMin_energy_gap : ΔE = n * ε`, strict local minimum criterion
  `falseMin_allUp_isStrictLocalMin`, and explicit `4m`-spin `K_{2,2}` cluster realization
  `falseMinCluster_globalMin_and_falseMin`), zero-coupling problem (`zeroCouplingOpt`,
  `energy_zeroCoupling_pmOne_eq_hammingDist`, `isLocalMin_iff_isGlobalMin_zeroCoupling`), spin-glass
  `ℤ₂` spin-flip symmetry (`energy_spinGlass_negSpin`, `two_le_ncard_globalMins_spinGlass`),
  uniform spin-glass scaling (`T_0 = n(n - 1)`) and energy-difference quantization in multiples of
  `4` (`energy_sub_uniformSpinGlass_dvd_four`), and time-to-solution metric (`timeToSolution`,
  `timeToSolution99`, `one_sub_rpow_timeToSolution_div`, `timeToSolution_strictAntiOn`).
- **`Papers/arxiv_2104_14502/BruteForce.lean`** — Uniform without-replacement brute-force sampling
  (`bruteForceSamplePMF`, `bruteForceHitProb`), exact bridge to
  `TauCeti.Probability.hypergeometricMeasure` (`bruteForceHitProb_eq_hypergeometric`), exact Eq. (5)
  combinatorial and closed-form identities (`card_bruteForceHitFinsets_two`,
  `eq5_binomial_eq_bruteForceProb`, `bruteForceHitProb_two_eq`, `bruteForceHitProb_spinPair_eq`),
  boundaries (`p_N = 1`, `p_1 = 2 / N`, `p_{N-1} = 1`), suboptimality of repeated shorter brute-force
  runs (`repeated_bruteForce_le`, strict sharpness `repeated_bruteForce_lt` for `N ≥ 3` and
  `K' < K`, equality witness `repeated_bruteForce_eq_at_two` at `N = 2`), arbitrary ground-state
  degeneracy generalization (`repeated_hypergeometric_hit_le`), and the repetition-advantage
  contrast criterion (`repeated_runs_advantage_iff`, `repeated_runs_strict_advantage_of_le`).
- **`Papers/arxiv_2104_14502/Witnesses.lean`** — Concrete intended-domain non-vacuity and
  sharpness witnesses (`falseMin_four_witness`, `spinGlass_four_bruteForce_witness`,
  `saqStep_not_reversible_boltzmann_witness`, `quantum_vs_boltzmann_crossover_witness`).

## Source-to-Lean Correspondence

| Source reference | Main Lean declaration(s) |
| :--- | :--- |
| Section 2 (State space `S = {-1, +1}^n`, `N = 2^n`) | `SpinConfig`, `card_spinConfig` |
| Section 2, Eq. (1) (Ising energy & global minimum) | `IsingInstance.energy`, `IsingInstance.IsGlobalMin`, `IsingInstance.exists_globalMin` |
| Section 2 (QUBO conversion & binary encoding `x`) | `spinToBit`, `bitVal_spinToBit`, `spinToNat`, `val_spinToNat_eq_sum`, `IsingInstance.energy_eq_quboEnergy`, `IsingInstance.isGlobalMin_iff_quboMin` |
| Section 2, Eq. (2) (`T_0 ≥ E(s)`, scaling, fast schedule `T(k) = T_0/k`) | `IsingInstance.initialTemp`, `IsingInstance.energy_le_initialTemp`, `IsingInstance.initialTemp_eq_linear_of_zeroCoupling`, `IsingInstance.initialTemp_eq_quadratic_of_zeroField`, `fastSchedule`, `fastSchedule_antitone`, `tendsto_fastSchedule_zero` |
| Section 2, Eq. (3) (Boltzmann acceptance & SA/SAM chains) | `boltzmannFactor`, `boltzmannAcceptProb`, `boltzmannAcceptProb_eq_min`, `saProposal`, `samProposal`, `saStep`, `samStep`, `saStep_apply_of_ne`, `samStep_apply_of_ne`, `isReversible_saStep`, `isReversible_samStep`, `saAnnealing`, `samAnnealing` |
| Section 3 (Single-spin-flip traversal in `K = N = 2^n` evaluations) | `not_surjective_of_lt_two_pow`, `grayCodeSpin`, `exists_singleFlip_traversal` |
| Section 3.1 (False minimum gap `ΔE = nε` & local/global minima) | `falseMinField`, `falseMin_energy_gap`, `falseMin_allUp_isStrictLocalMin`, `falseMinCluster_globalMin_and_falseMin` |
| Section 3.2 (Zero coupling problem) | `zeroCouplingInstance`, `zeroCouplingOpt`, `isGlobalMin_zeroCoupling_iff`, `energy_zeroCoupling_pmOne_eq_hammingDist`, `isLocalMin_iff_isGlobalMin_zeroCoupling` |
| Sections 3.3–3.4 (Spin-glass symmetry, `T_0 = n(n-1)`, gap quantization) | `spinGlassInstance`, `energy_spinGlass_negSpin`, `two_le_ncard_globalMins_spinGlass`, `initialTemp_uniformSpinGlass`, `energy_sub_uniformSpinGlass_dvd_four` |
| Section 3.5 (Time to solution `TTS`) | `timeToSolution`, `timeToSolution99`, `one_sub_rpow_timeToSolution_div`, `timeToSolution_strictAntiOn` |
| Section 3.6, Eq. (4) (Quantum-like tunneling & SAQ) | `quantumTunnelingFactor`, `quantumAcceptProb`, `boltzmannFactor_le_quantumTunnelingFactor_iff`, `saqStep`, `saqStep_apply_of_ne`, `saqAnnealing`, `saqStep_not_reversible_boltzmann_witness` |
| Section 4, Eq. (5) (Brute-force probability & boundaries) | `bruteForceSamplePMF`, `bruteForceHitProb_eq_hypergeometric`, `card_bruteForceHitFinsets_two`, `eq5_binomial_eq_bruteForceProb`, `bruteForceHitProb_two_eq`, `bruteForceHitProb_spinPair_eq`, `bruteForceProb_self`, `bruteForceProb_one` |
| Section 4 (Suboptimality of repeated shorter brute-force runs) | `repeated_bruteForce_le`, `repeated_bruteForce_lt`, `repeated_bruteForce_eq_at_two`, `repeated_hypergeometric_hit_le`, `repeated_runs_advantage_iff`, `repeated_runs_strict_advantage_of_le` |

## Upstream Libraries Used

- `Mathlib.InformationTheory.Hamming` (`hammingDist`)
- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`) and `Cslib.Probability.PMF`
  (`Cslib.Probability.PMF.uniformOfFinset`, `uniformOfFintype`)
- `CslibFrontier.Foundations.Data.BitString.{Basic,Flip,Sign}` (`equivFin`, `flipOn`, `bitVal`)
- `CslibFrontier.Probability.MarkovChain.{Basic,Metropolis}` (`MarkovChain`, `metropolis`,
  `acceptCoin`, `isReversible_metropolis`, `isStationary_metropolis`, `metropolisRatio_of_symm`)
- `TauCeti.Probability.Distributions.Hypergeometric.Basic` (`hypergeometricMeasure`,
  `isProbabilityMeasure_hypergeometricMeasure`, `hypergeometricMeasure_real_singleton`)

## Formalization Notes

- **Boundary convention at `K = 1` in Eq. (5) (Section 4, `arXiv:2104.14502`)**: The binomial
  numerator `2 * choose (N - 2) (K - 1) + choose (N - 2) (K - 2)` uses the standard mathematical
  convention `choose (N - 2) (-1) = 0` when `K = 1`. Because natural-number subtraction in Lean
  truncates `1 - 2 = 0` (which would give `Nat.choose (N - 2) 0 = 1`), `eq5_binomial_eq_bruteForceProb`
  and `card_bruteForceHitFinsets_two` require `2 ≤ K`, while `card_bruteForceHitFinsets_two_one`,
  `bruteForceHitProb_two_eq`, and `bruteForceHitProb_eq_hypergeometric` hold for all `0 ≤ K ≤ N`
  including `K = 1` (`p_1 = 2 / N`).
- **Zero-temperature convention in Eq. (3) (Section 2, `arXiv:2104.14502`)**: Under the fast
  schedule `T(k) = T_0 / k` (`k ≥ 1`), `T(k) = 0` occurs if and only if `T_0 = 0`, which holds if
  and only if `h = 0` and `J = 0` (`IsingInstance.initialTemp_eq_zero_iff`), in which case `E ≡ 0`
  identically (`IsingInstance.energy_eq_zero_of_initialTemp_eq_zero`). Thus taking the acceptance
  probability to be `1` at `T = 0` (`boltzmannFactor`) is fully consistent with the schedule.
- **Strictness boundary in Section 4 (Section 4, `arXiv:2104.14502`)**: The non-strict
  inequality `1 - (1 - p_{K'})^(K / K') ≤ p_K` holds for all `2 ≤ N`, `K ≤ N`, and `K' ∣ K`
  (`repeated_bruteForce_le`). Strict suboptimality `<` holds whenever `3 ≤ N` and `1 ≤ K' < K ≤ N`
  (`repeated_bruteForce_lt`), and `3 ≤ N` is sharp because at `N = 2`, `K' = 1`, `K = 2` we have
  `p_1 = p_2 = 1` and equality `1 - (1 - p_1)^2 = p_2` (`repeated_bruteForce_eq_at_two`).
- **False minimum couplings (Section 3.1, `arXiv:2104.14502`)**: The coupling-independent gap
  `ΔE = n * ε` is proved for every even `n` and arbitrary coupling matrix `J` (`falseMin_energy_gap`).
  Because the Chimera graph couplings of Ref. [17] are cited rather than written out explicitly in
  the paper, `falseMin_allUp_isStrictLocalMin` gives the general ferromagnetic row-sum criterion
  and `falseMinClusterCoupling m` provides an explicit `4m`-spin `K_{2,2}` cluster realization
  whose unique global minimum is `allDown` (`x = 0`) and whose strict false minimum is `allUp`
  (`x = 2^(4m) - 1`).
