# Formalization of `arXiv:2101.01778`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sung Chan Choi, *"Spatial Parrondo games and an interacting particle system"* (`arXiv:2101.01778`, `arXiv math.PR (2021)`), from `main.tex`.

## Formalization Notes

Reference: Sung Chan Choi, *"Spatial Parrondo games and an interacting particle system"*, `arXiv:2101.01778`, `main.tex`.

### Minor Typographical Discrepancy (Repaired)

1. **Missing factor of $1/2$ in `\eqref{Omega_C'2}` (`main.tex:519`)**:
   - **Printed display**: Equation `\eqref{Omega_C'2}` (`main.tex:517–520`) writes
     $$(\Omega_{C'} f)(\eta) = \gamma \sum_x c'(x, \eta)[f(\eta_x) - f(\eta)] + \gamma \sum_x [f({}_x \eta_{x+1}) - f(\eta)] + (1 - \gamma) \sum_x c(x, \eta)[f(\eta_x) - f(\eta)],$$
     with coefficient $\gamma$ rather than $\frac{\gamma}{2}$ on the exclusion sum $\sum_x [f({}_x \eta_{x+1}) - f(\eta)]$.
   - **Comparison with paper definitions**: Earlier in Section 1 (`main.tex:121, 141`) and Section 2 (`\eqref{Omega-C'}`, `main.tex:159`), $\Omega_{A'}$ carries the factor $\frac{1}{2}$ in front of $\sum_x [f({}_x \eta_{x+1}) - f(\eta)]$, so $\Omega_{C'} := \gamma \Omega_{A'} + (1 - \gamma) \Omega_B$ has coefficient $\frac{\gamma}{2}$, matching the periodic generator limit `\eqref{Omega^N}` (`main.tex:513`).
   - **Formalized difference and counterexample (`Papers/arxiv_2101_01778/GeneratorIntertwining.lean`)**:
     - `Papers.arxiv_2101_01778.infGenCPrimeMisprint_sub_infGenCPrime` proves that `\eqref{Omega_C'2}` minus `infGenCPrime` (`\eqref{Omega-C'}`) equals $\frac{\gamma}{2} \sum_{x \in [-K, K]} [f({}_x \eta_{x+1}) - f(\eta)]$.
     - `Papers.arxiv_2101_01778.infGenCPrimeMisprint_ne_infGenCPrime_witness` gives an explicit counterexample ($K = 1$, $\gamma = 1/2$, $f(\eta) = \mathbf{1}_{\{\eta(0) = 1\}}$, $\eta = \mathbf{1}_{\{0\}}$) proved under standard Lean axioms.
   - **Formalization**: Theorem 4 (`Papers.arxiv_2101_01778.tendsto_meanProfitPeriodicFin` in `Papers/arxiv_2101_01778/PeriodicPatternLimit.lean`) formalizes the limiting interacting particle system using the corrected generator `infGenCPrime` from `\eqref{Omega-C'}` (`main.tex:159`), which agrees with `\eqref{Omega^N}` (`main.tex:513`).

## Source & Attribution

- **Title**: *Spatial Parrondo games and an interacting particle system*
- **Author(s)**: Sung Chan Choi
- **Copyright**: Copyright © 2021 Sung Chan Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01778 (`arXiv:2101.01778v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate constructions, parameter-space volume identities, Feller semigroup existence/Trotter–Kato convergence, finite-circle unichain ergodicity, and main theorems (Theorem 1 ``, Lemma 2 ``, Theorem 3 ``, and Theorem 4 ``) from `main.tex` are formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

A minor factor-of-2 typographical discrepancy in `\eqref{Omega_C'2}` (`main.tex:519`) is verified via a concrete counterexample (`Papers.arxiv_2101_01778.infGenCPrimeMisprint_ne_infGenCPrime_witness`) and repaired in Theorem 4 using the true generator `\eqref{Omega-C'}`; see `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2101_01778.lean` | Umbrella re-export of all 15 modules |
| `Papers/arxiv_2101_01778/Defs.lean` | Relabeled sites `{l_N, ..., r_N}`, `embedConfig`, `psiN`, `transferInf`/`transferFin`, jump rates, matrices `transMatAPrime`/`transMatB`/`transMatCPrime`, generators, `ergodicityCondition`, mean profits |
| `Papers/arxiv_2101_01778/ErgodicityConstants.lean` | Jump measures `jumpMeasureSingleton`/`jumpMeasurePair`, exact Liggett constants `liggettM` and `liggettEps` (`\eqref{M-for-C'}`, `\eqref{eps-for-C'}`), and equivalence `M < ε ↔ ergodicityCondition` |
| `Papers/arxiv_2101_01778/FiniteChainEquilibrium.lean` | Row-stochasticity and unichain ergodicity (`isUnichain_transMatCPrime`) of `P_{C'}`, cyclic shift invariance of `π^N`, and `\eqref{mean-limit}` (`expected_profit_eq_meanProfitRandomFin`) |
| `Papers/arxiv_2101_01778/GeneratorIntertwining.lean` | Equivalence of directed-transfer and spin-flip/exclusion forms of `Ω_{A'}`, Lemma 2 `` (`discGenAPrime_psiN_eq_infGenAPrime`, `discGenB_psiN`, `discGenCPrime_psiN`), and `\eqref{Omega_C'2}` discrepancy witness |
| `Papers/arxiv_2101_01778/ParameterVolume.lean` | Section 2 parameter-space Lebesgue volumes: `5/6` on `[0,1]^4` at `γ = 1/2`, and `3/4` on `[0,1]^3` (`p_1 = p_2`) iff `γ ≥ 1/3` |
| `Papers/arxiv_2101_01778/CylinderPreGenerator.lean` | Dense cylinder-function core `cylinderSubmodule` (Stone–Weierstrass), `preGenerator`, positive maximum principle, and dissipativity |
| `Papers/arxiv_2101_01778/BoxResolventDensity.lean` | Finite-box resolvent estimates with exponential tail decay and density of `range (100 I - preGenerator)` |
| `Papers/arxiv_2101_01778/FellerSemigroup.lean` | Hille–Yosida / Lumer–Phillips Feller semigroup `cPrimeSemigroup`, positivity, conservativity, varying-space Trotter–Kato convergence `tendstoSemigroupSOT_discCPrimeSemigroup`, and generator invariance criterion |
| `Papers/arxiv_2101_01778/PeriodicChainUnichain.lean` | Unichain ergodicity (`isUnichain_transMatAPrime_pow_mul_transMatB_pow`) and cyclic shift invariance of `π^N` for `P_{A'}^r P_B^s` (`r, s ≥ 1`, `N ≥ 3`) |
| `Papers/arxiv_2101_01778/OscillationSeminorm.lean` | Finite-circle oscillation seminorms `siteOsc` and `totalOsc` and uniform `ψ_{n+3} f` oscillation bound |
| `Papers/arxiv_2101_01778/OscillationContraction.lean` | Finite-circle bond decomposition of `Ω^N_{A'}` and resolvent oscillation contraction under `ergodicityCondition` |
| `Papers/arxiv_2101_01778/LiggettErgodicity.lean` | Yosida passage, infinite-volume exponential oscillation decay, Riesz–Markov–Kakutani invariant measure, and **Theorem 1** (`cPrimeSemigroup_ergodic`, ``) |
| `Papers/arxiv_2101_01778/PeriodicGeneratorLimit.lean` | Sequential operators, expansions `\eqref{P_A^rP_B^s}`, `\eqref{Omega_[r,s]}`, `\eqref{decomposition}`, and uniform `O(N^{-1})` generator limit `\eqref{Omega^N}` |
| `Papers/arxiv_2101_01778/RandomMixtureLimit.lean` | Finite-chain probability embedding, Liggett Proposition I.2.14 convergence criterion, weak convergence `π^N → π`, and **Theorem 3** (`tendsto_meanProfitRandomFin`, ``) |
| `Papers/arxiv_2101_01778/PeriodicPatternLimit.lean` | Weak convergence of periodic stationary distributions, `\eqref{mu^N}` expansion with `O(N^{-1})` marginal error, and **Theorem 4** (`tendsto_meanProfitPeriodicFin`, ``) |

## Paper-to-Lean Correspondence

- **Section 1 (``, ``, ``, ``)**: `leftIndex`, `rightIndex`, `playerFinset`, `circPred`, `circSucc`, `rateAPrimeInf`, `rateBInf`, `rateBFin`, `infGenAPrime`, `infGenB`, `infGenCPrime` (`Defs.lean`), and `infGenAPrimeTwoSided_eq_infGenAPrime` (`GeneratorIntertwining.lean`).
- **Section 2 (``, `\eqref{M-for-C'}`, `\eqref{eps-for-C'}`, Theorem 1 ``, line 258 volumes)**: `liggettM`, `liggettEps`, `liggettM_lt_liggettEps_iff` (`ErgodicityConstants.lean`), `cPrimeSemigroup_ergodic` & `cPrimeSemigroup_unique_invariant_of_ergodicityCondition` (`LiggettErgodicity.lean`), and `volume_ergodicityCondition_half`, `volume_ergodicityCondition_sym_eq_three_quarters_iff`, `volume_ergodicityCondition_sym_half` (`ParameterVolume.lean`).
- **Section 3 (``, Lemma 2 ``, `\eqref{mean-limit}`, Theorem 3 ``, `\eqref{P_A^rP_B^s}`, `\eqref{Omega_[r,s]}`, `\eqref{decomposition}`, `\eqref{Omega^N}`, `\eqref{mu^N}`, Theorem 4 ``)**: `discGenAPrime_psiN_eq_infGenAPrime`, `discGenB_psiN`, `discGenCPrime_psiN` (`GeneratorIntertwining.lean`), `isUnichain_transMatCPrime`, `expected_profit_eq_meanProfitRandomFin` (`FiniteChainEquilibrium.lean`), `tendsto_meanProfitRandomFin` & `tendsto_expected_profit_randomFin` (`RandomMixtureLimit.lean`), `isUnichain_transMatAPrime_pow_mul_transMatB_pow` (`PeriodicChainUnichain.lean`), `transMatAPrime_pow_mul_transMatB_pow_apply`, `discGenPeriodic_expansion`, `discGenPeriodic_psiN_eq_infGenCPrime_add_error` (`PeriodicGeneratorLimit.lean`), and `tendsto_meanProfitPeriodicFin` & `abs_meanProfitPeriodicFin_sub_meanProfitRandomFin_le` (`PeriodicPatternLimit.lean`).
