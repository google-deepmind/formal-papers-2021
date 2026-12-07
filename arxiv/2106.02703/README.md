# Dissipative search of an unstructured database (`arXiv:2106.02703`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dissipative search of an unstructured database*
- **Author(s)**: Armen E. Allahverdyan, David Petrosyan
- **Copyright**: Copyright © 2021 Armen E. Allahverdyan, David Petrosyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02703 (`arXiv:2106.02703v2`); DOI: https://doi.org/10.1103/PhysRevA.105.032447
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical results of Armen E. Allahverdyan and David Petrosyan, *Dissipative search of an unstructured database* (`arXiv:2106.02703`, published in Phys. Rev. A 105, 032447, 2022), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms.

The paper analyzes dissipative search of an unknown target state $|w_\ell\rangle$ among $N$ basis states using a composite Hamiltonian $H = H_0 + H_1$ coupled to a thermal bath at inverse temperature $\beta = 1/T$, where $H_0 = \varepsilon |w_\ell\rangle\langle w_\ell|$ ($\varepsilon < 0$) is the oracle Hamiltonian and $H_1 = \sum_k \eta_k |w_k\rangle\langle w_k|$ is a target-independent auxiliary spectrum. Under a logarithmic auxiliary spectrum $\eta_k = a \ln(k + 1)$ and $\varepsilon = -b \ln N$ ($0 < a < b$), Glauber dynamics achieves small equilibrium error probability $P_{\mathrm{err}} \to 0$ whenever $\max(1, a\beta) < b\beta$ and accelerates the search from $\Theta(N)$ (flat spectrum $H_1 = 0$) to $\Theta(N^{1 - a\beta})$ for $0 < a\beta < 1$ (surpassing $\sqrt{N}$ for $1/2 < a\beta < 1$) and $\Theta(\ln N)$ from a uniform initial distribution for $a\beta > 1$ (with uniform $O(1/v)$ spectral relaxation time).

## Structure

All declarations live inside `namespace Papers.arxiv_2106_02703` and are exported through [Papers/arxiv_2106_02703.lean](Papers/arxiv_2106_02703/):

- [Papers/arxiv_2106_02703/Defs.lean](Papers/arxiv_2106_02703/Defs.lean): Hamiltonians (`searchHamiltonian`, `auxHamiltonian`, `totalEnergies`, `totalHamiltonian`), Gibbs equilibrium (`gibbsPartition`, `gibbsProb`, `errorProb`, `gibbsDensity`), master-equation generator (`masterMatrix`, `exitRate`, `SatisfiesDetailedBalance`, `symmetrizedMatrix`), Glauber rates (`rankCount`, `glauberRate`, `glauberMatrix`), and logarithmic spectrum (`logAuxSpectrum`, `logTargetShift`, `sortedLogPerm`, `sortedLogEnergies`).
- [Papers/arxiv_2106_02703/SpectrumAndMasterEq.lean](Papers/arxiv_2106_02703/SpectrumAndMasterEq.lean): Auxiliary-spectrum condition (Eq. (3)), exact target Gibbs probability (Eq. (6) repaired, with sign witness `not_eq_mont_minus_sign`), reversible spectral theory (`secondEigenvalue`, `relaxationTime`, simplicity of $\alpha_1 = 0$, permutation invariance, Rayleigh/Poincaré characterization).
- [Papers/arxiv_2106_02703/FormalSolution.lean](Papers/arxiv_2106_02703/FormalSolution.lean): Appendix B biorthogonal eigenresolution, column-stochasticity and ODE uniqueness of $e^{t A}$, $L^2(\pi^{-1})$ chi-squared contraction, and exact Section 2 flat-spectrum ($H_1 = 0$) solution with $\Theta(N)$ relaxation time.
- [Papers/arxiv_2106_02703/LogSpectrumRates.lean](Papers/arxiv_2106_02703/LogSpectrumRates.lean): Appendix C explicit Glauber rates for $\ell = 0$ and $\ell = N - 1$, uniform exit-rate bound $\gamma_k \le v(1 + (a\beta)^{-1})$, $p$-series two-sided bounds, sharp equilibrium error threshold `errorProb_log_tendsto_zero_iff`, and exponent witness `not_line329_error_exponent`.
- [Papers/arxiv_2106_02703/DyadicPoincare.lean](Papers/arxiv_2106_02703/DyadicPoincare.lean): Permutation transfer to the sorted logarithmic spectrum, upper-triangular Dirichlet form, dyadic block decomposition, and discrete 1D Hardy inequalities.
- [Papers/arxiv_2106_02703/RelaxationScaling.lean](Papers/arxiv_2106_02703/RelaxationScaling.lean): Analytical upper and lower bounds for $\tau_{\mathrm{rlx}}$ across all three regimes ($a\beta > 1$, $0 < a\beta < 1$, $a\beta = 1$), $O(\ln N / v)$ uniform-start search-time upper bound for $a\beta > 1$, and universal $\Omega(\ln N / v)$ Lyapunov lower bound.
- [Papers/arxiv_2106_02703/QuantumSearch.lean](Papers/arxiv_2106_02703/QuantumSearch.lean): Section 1 analog Farhi–Gutmann search (`farhiGutmann_hitting_time`, Appendix D `farhiGutmann_energy_variance`), discrete Grover recall (`grover_discrete_quadratic_speedup` via `Cslib.Quantum.grover_success`), Appendix A.2 Stinespring unitary dilation on $\mathcal{H}_N \otimes \mathcal{H}_{N^2}$ (`stinespring_unitary_dilation`), and $O(1)$ known-target rotation (`knownTarget_rotation_O1_time`).
- [Papers/arxiv_2106_02703/MicroscopicBath.lean](Papers/arxiv_2106_02703/MicroscopicBath.lean): Appendix A exact reduced transition matrix (`systemBathTransitionMatrix_mem_colStochastic`, `systemBath_diagonal_evolution`), bath-correlator stationarity/conjugation/KMS symmetries and spectral detailed balance (`bathSpectralWeight_detailed_balance`), second-order Dyson kernel derivative (`hasDerivAt_dysonSecondOrder`) and Markov limit (`markov_rate_combination`), Appendix A.1 exact Glauber bath correlator integral (`glauber_bath_correlator_integral`, with finite-regulator witness `not_ga2_unscaled_regulator`), bandwidth bound (`bandwidth_validity_iff`), and concrete joint non-vacuity witness (`joint_nonvacuity_witness`).

## Main Results

| Source section / equation (`arXiv:2106.02703`) | Lean declaration(s) |
| :--- | :--- |
| Sec. 1, Eq. (2) (`eq:bobo`) & App. D (Farhi–Gutmann analog search & variance) | `farhiGutmann_evolution`, `farhiGutmann_target_prob`, `farhiGutmann_hitting_time`, `farhiGutmann_energy_variance` |
| Sec. 1 (discrete Grover $O(\sqrt{N})$ search) | `grover_discrete_quadratic_speedup` (recalling `Cslib.Quantum.grover_success`) |
| Sec. 2, Eqs. (3) (`eq:H1spcetcond`) & (6) (`eq:mont`) (spectrum gap & Gibbs probability) | `unique_ground_state_of_spectrum_cond`, `isDensityMatrix_gibbsDensity`, `gibbsProb_target_eq_inv_one_add`, `not_eq_mont_minus_sign` |
| Sec. 2, Eqs. (4)–(5), (8) (`eq:markov`, `eq:detbal`, `eq:ME`) & App. B (master equation & formal solution) | `exp_smul_masterMatrix_mem_colStochastic`, `exp_smul_masterMatrix_eq_sum_outer`, `abs_sub_gibbsProb_le_exp_secondEigenvalue`, `secondEigenvalue_lt_zero` |
| Sec. 2, unnumbered flat-spectrum `gather*` equations ($H_1 = 0$, $\Theta(N)$ scaling) | `flat_ground_solution`, `flat_secondEigenvalue_eq`, `flat_relaxationTime_linear_scaling` |
| Sec. 2, Eqs. (7) (`eq:cri`), (10) (`eq:H1spect`), (11) (unlabeled $P_{\mathrm{err}}$ equation) & App. C (logarithmic spectrum, exit rates, $P_{\mathrm{err}}$) | `logSpectrum_satisfies_cond`, `exitRate_log_unsorted_uniform_bound`, `errorProb_log_supercritical_bound`, `errorProb_log_tendsto_zero_iff`, `not_line329_error_exponent` |
| Sec. 2, Eqs. (12)–(13) (`eq:tauln`–`eq:taupl`), Figs. 1–2 (relaxation & search time scaling) | `relaxationTime_log_supercritical_le`, `relaxationTime_log_subcritical_le`, `relaxationTime_log_critical_le`, `relaxationTime_log_subcritical_lower`, `relaxationTime_log_critical_lower`, `uniform_search_log_time_upper`, `uniform_search_lyapunov_lower` |
| App. A, Eqs. (A3)–(A5) (`bora`, `me`, `mesh`) (exact non-RWA reduced population dynamics) | `systemBathTransitionMatrix_mem_colStochastic`, `systemBath_diagonal_evolution` |
| App. A, Eqs. (A8)–(A12), (A14)–(A18) (`gret`–`k2`, `master`–`aa2`) (bath correlator, Dyson kernel, KMS, detailed balance) | `bathCorr_stationary`, `bathCorr_conj_neg`, `bathCorr_thermal_kms`, `bathSpectralWeight_detailed_balance`, `hasDerivAt_dysonSecondOrder`, `markov_rate_combination` |
| App. A.1, Eqs. (A20)–(A21) (`ga2`, `tarzan`) (Glauber bath correlator integral & bandwidth) | `glauber_bath_correlator_integral`, `not_ga2_unscaled_regulator`, `bandwidth_validity_iff` |
| App. A.2 (Stinespring unitary dilation on $\mathcal{H}_{N^3}$ & $O(1)$ known-target rotation) | `stinespringIsometry_realizes_channel`, `stinespring_unitary_dilation`, `knownTarget_rotation_O1_time` |

## Formalization Notes

Three minor typographical slips in the source preprint (`arXiv:2106.02703`) were noticed during formalization and are recorded with compiling witnesses alongside the repaired statements:

1. **Sign in Eq. (6) (`eq:mont`, Sec. 2)**: The displayed reciprocal prints a minus sign,
   $\left[1 - e^{\beta\varepsilon}\bigl(e^{\beta\eta_\ell}\sum_{k=1}^N e^{-\beta\eta_k} - 1\bigr)\right]^{-1}$,
   whereas the exact identity has a plus sign (`gibbsProb_target_eq_inv_one_add`). The printed minus-sign formula is refuted on a concrete 2-state system in `not_eq_mont_minus_sign`.
2. **Error-probability exponent as $a \to 0$ (Sec. 2)**: The inline text following Eq. (13) writes $P_{\mathrm{err}} \sim N^{-(b-1)\beta}$ instead of $N^{-(b\beta - 1)}$. At $a = 0$, $b = 1$, $\beta = 2$, the printed formula evaluates identically to $1$ for all $N \ge 1$, while the true equilibrium error probability $(N-1)/(N^2+N-1) \to 0$ as proved in `not_line329_error_exponent` (matching the sharp threshold $\max(1, a\beta) < b\beta$ established in `errorProb_log_tendsto_zero_iff`).
3. **Finite-regulator scaling in Eq. (A20) (`ga2`, App. A.1)**: The middle equality equates $\int \frac{d\omega}{2\pi} \frac{e^{-i\omega(t-i\zeta)}}{1+e^{-\omega/T}}$ with $\frac{T}{2i \sinh[\pi t T - i\zeta]}$, omitting the factor $\pi T$ multiplying $\zeta$ inside $\sinh$. While rescaling $\zeta \mapsto \pi T \zeta$ leaves the distributional limit $\zeta \to 0^+$ unchanged, for finite $\zeta \in (0, 1/T)$ the exact value is $\frac{T}{2i \sinh[\pi T(t - i\zeta)]}$ (`glauber_bath_correlator_integral`), and `not_ga2_unscaled_regulator` witnesses the mismatch at $T = 1$, $t = 0$, $\zeta = 1/2$.

Additionally, the paper illustrates the logarithmic-spectrum relaxation-time scalings in Eqs. (12)–(13) (`eq:tauln`–`eq:taupl`) and Fig. 2 numerically. Here we establish rigorous analytical proofs for all $N \ge 2$ and all targets $\ell$: in the supercritical phase $a\beta > 1$, the spectral relaxation time $\tau_{\mathrm{rlx}} = -\alpha_2^{-1}$ is in fact uniformly bounded by $O(1/v)$ (`relaxationTime_log_supercritical_le`, sharpening Eq. (12)), while the search time starting from the uniform distribution is exactly $\Theta(\ln N / v)$ (`uniform_search_log_time_upper` and `uniform_search_lyapunov_lower`); in the subcritical phase $0 < a\beta < 1$, $\tau_{\mathrm{rlx}} = \Theta(N^{1 - a\beta} / v)$ (`relaxationTime_log_subcritical_le` and `relaxationTime_log_subcritical_lower`).
