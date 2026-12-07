# Phase Estimation of Local Hamiltonians on NISQ Hardware (`arXiv:2110.13584`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, analytical bounds, quantum
protocols, and reduction theorems in *Phase Estimation of Local Hamiltonians on NISQ Hardware*
(`arXiv:2110.13584`) by Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt.
All formalized results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), reusing quantum-circuit, density-matrix, spectral,
Fourier, and measure-theoretic foundations from `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Phase Estimation of Local Hamiltonians on NISQ Hardware*
- **Author(s)**: Laura Clinton, Johannes Bausch, Joel Klassen, Toby Cubitt
- **Copyright**: Copyright © 2021 Laura Clinton, Johannes Bausch, Joel Klassen, Toby Cubitt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13584 (`arXiv:2110.13584v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

The formalization covers all analytical definitions, problem statements, protocols, lemmas, and
theorems in the compiled preprint `main.tex` (Sections 2–4 and
Appendices A–B). Empirical numerical simulations and plotted curves in Section 4.3 (Figure 4) and
Appendix B.1 (Figure 6), which extrapolate Trotter constants numerically from small Fermi-Hubbard
lattices, are outside pure-theorem formalization scope, while all analytical formulas appearing
in those sections (qubit counts, spectral rescaling, Trotter step cost identities, and asymptotic
runtime scaling) are proved formally.

- [`Papers/arxiv_2110_13584.lean`](Papers/arxiv_2110_13584/) — root export module.
- [`Papers/arxiv_2110_13584/SubCircuitModel.lean`](Papers/arxiv_2110_13584/SubCircuitModel.lean) — sub-circuit model
  (`def:short-pulse-circuit`), physical run-time (`def:time-cost`), `CNOT` equivalence to
  `exp (-i (π / 4) Z Z)`, depolarizing noise channel (`eq:noise-channel`), stochastic error bound
  and logarithmic inversion (`eq:stoch-noise-bound`), asymptotic Trotter runtime scaling
  (`subsec:runtime`), and analytical 2D Fermi-Hubbard formulas (`subsec:numerics`).
- [`Papers/arxiv_2110_13584/PhaseKickback.lean`](Papers/arxiv_2110_13584/PhaseKickback.lean) — Fourier conventions
  (`subsec:phaseEst-by-cpp`), spectral time-series data `g(t)` (`eq:g(t)`), QFT-free phase
  kickback (`eq:gk`), and the local-control augmented Hamiltonian and cat-state protocol
  (`subsec:subcicuit-soln-QEEP`, `fig:local-time-series`).
- [`Papers/arxiv_2110_13584/QEEPIndicators.lean`](Papers/arxiv_2110_13584/QEEPIndicators.lean) — QEEP indicator functions
  (`prob:qeep`), smoothing-kernel convolution (`eq:fConv`), and Fourier series expansion and
  truncation bounds (`eq:pExact`, `eq:pApprox`, `eq:qApprox`, `eq:fourier-bound1`).
- [`Papers/arxiv_2110_13584/QEEPAppendix.lean`](Papers/arxiv_2110_13584/QEEPAppendix.lean) — the alternative `cos²`
  indicator (`subsec:altInd`, `eq:f_j2`, `eq:T-bound-2`), the `-1` branch of the Lambert `W`
  function with Somma's Fourier cutoff (`ap:sommaT`, `eq:T-bound-1`), and non-vacuity witnesses.
- [`Papers/arxiv_2110_13584/RQEEPDefs.lean`](Papers/arxiv_2110_13584/RQEEPDefs.lean) — Randomized Quantum Eigenvalue
  Estimation Problem (`prob:sQEEA`), deterministic well-posedness, endpoint-exact envelope
  sandwich, product uniform probability measure, and Lemma 4 (`lem:exp`).
- [`Papers/arxiv_2110_13584/RQEEP.lean`](Papers/arxiv_2110_13584/RQEEP.lean) — single-round Markov bound, four-interval
  overlap perturbation bound, multi-round `argmin` reduction and runtime/confidence theorems
  (`thm:runtime-main`, `thm:runtime-ap`), parameter-inversion identities (`eq:m`, `eq:Delta`),
  and joint non-vacuity witnesses.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_13584` |
| :--- | :--- |
| Definition 1 (`def:short-pulse-circuit`, L284–287) | `TwoQubitPulseSpec`, `SubCircuitLayer`, `SubCircuit`, `twoQubitPulse`, `cnot_eq_phase_singleQubit_zzPulse` |
| Noise channel (`eq:noise-channel`, L298–301) | `depolarizingNoiseLayer`, `isDensityMatrix_depolarizingNoiseLayer` |
| Definition 2 (`def:time-cost`, L305–310) | `SubCircuitLayer.layerCost`, `SubCircuit.cost`, `SubCircuit.cost_nonneg`, `SubCircuit.cost_append` |
| Stochastic noise bound (`eq:stoch-noise-bound`, L333–347) | `observable_error_le_of_mixture`, `one_sub_prod_le_one_sub_rpow_volume`, `stochastic_noise_bound_iff` |
| Time-series data & phase kickback (`eq:g(t)`, `eq:gk`, L375–440) | `timeSeries`, `timeSeries_eq_spectral_sum`, `norm_timeSeries_le_one`, `phaseKickbackState`, `phaseKickback_expect_X_add_I_Y` |
| Problem 1 QEEP & convolution (`prob:qeep`, `eq:fConv`, `eq:pExact`, L451–521) | `QEEPIndicator`, `QEEPIndicator.sum_range_eq_one`, `qeepIdealProb`, `convIndicator_isQEEPIndicator`, `qeepIdealProb_hasSum_fourier`, `qeep_truncation_error_le_tail`, `qeep_combined_l1_error_le` |
| Problem 2 rQEEP & well-posedness (`prob:sQEEA`, L546–563) | `rQEEPSegment`, `abscissa`, `abscissa_step_le_xi`, `abscissa_cover_half_xi`, `rQEEPBin`, `trueBinCount`, `rQEEP_deterministic_well_posed` |
| Parameter inversions (`eq:m`, `eq:Delta`, L612–615) | `rQEEP_delta_eq`, `rQEEP_m_eq` |
| Local-control cat-state protocol (`subsec:subcicuit-soln-QEEP`, L637–703) | `augmentedHamiltonian`, `exp_smul_augmentedHamiltonian_apply`, `catStateVector`, `catState_evolved_eq`, `uncomputeCatMatrix`, `localControl_after_uncompute_expect` |
| Asymptotic runtime & Fermi-Hubbard formulas (`subsec:runtime`, `subsec:numerics`, L711–820) | `asymptotic_trotter_cost_delta`, `asymptotic_trotter_cost_eps`, `fermiHubbard_compact_localControl_qubits`, `fermiHubbard_spectral_rescaling`, `fermiHubbard_standard_trotter_layer_cost` |
| Lemma 4 (`lem:exp`, L865–889) | `rQEEPProductMeasure`, `segmentMeasure_ambigSet_le`, `rQEEPGap_le_sum_ambig`, `lem_exp_repaired_lintegral`, `lem_exp_repaired` |
| Theorems 3 & 5 (`thm:runtime-main`, L604–610; `thm:runtime-ap`, L890–936) | `repaired_envelope_sandwich`, `rQEEP_single_round_markov`, `repairedUpperEnv_overlap_le_four`, `rQEEP_perturbation_bound`, `rQEEP_argmin_deterministic`, `thm_rQEEP_multiround_classical_prob`, `thm_rQEEP_confidence_amplification`, `paper_round_count_ineq` |
| Alternative `cos²` indicator (`subsec:altInd`, `eq:f_j2`, `eq:T-bound-2`, L940–969) | `cosSqIndicator`, `cosSqIndicator_isQEEPIndicator`, `cosSqIndicator_fourier_zero`, `cosSqIndicator_fourier_ne`, `cosSqIndicator_fourier_bound`, `cosSq_tail_integral_eq`, `cosSq_twoSided_tail_le_integral`, `cosSq_repaired_T_bound_iff`, `cosSq_paper_oneSided_T_bound_iff`, `cosSq_qeep_truncation_error_le` |
| Somma's indicator & Lambert `W_{-1}` (`ap:sommaT`, `eq:T-bound-1`, L984–1005) | `lambertWm1`, `lambertWm1_mul_exp`, `le_mul_exp_iff_le_lambertWm1`, `somma_tail_integral_eq`, `somma_T_bound_iff`, `somma_qeep_truncation_error_le` |

## Formalization Notes

During formalization of `arXiv:2110.13584` (`main.tex`), several
statement discrepancies were identified, witnessed with compiling counterexamples under standard
Lean axioms, and repaired sharply so that all downstream results hold unconditionally:

1. **Sub-unit pulse duration in the Bernoulli volume bound (`main.tex:341–342`)**:
   The step `1 - ∏_l (1 - q |t^l|)^Q ≤ 1 - (1 - q)^{Q 𝒯(C)}` relies on `(1 - q)^t ≤ 1 - q t`,
   which holds by convexity for `t ∈ [0, 1]` (`one_sub_prod_le_one_sub_rpow_volume`) but reverses
   for `t > 1` (`counterexample_pulse_gt_one_rpow_bound` at `q = 1/4, t = 2, Q = 1`).
2. **Factor of `2π` in the Fourier reflection remark (`main.tex:369`)**:
   Under the asymmetric normalization `ℱ[f](w) = (1 / 2π) ∫ f(t) e^{-i w t} dt` and
   `ℱ⁻¹[F](t) = ∫ F(w) e^{i w t} dw` (`main.tex:359–361`), the inversion relation is
   `ℱ⁻¹ = 2π ℱ ℛ` (`paperInvFourier_eq_two_pi_mul_paperFourier_reflection`), rather than
   `ℱ⁻¹ = ℱ ℛ` (`counterexample_paperInvFourier_ne_paperFourier_reflection`).
3. **Open support at `±η` for QEEP indicators (`prob:qeep`, `main.tex:456`)**:
   Requiring `f(w) = 0` only outside the closed interval `[-η, η]` permits `f(±η) > 0`, for which
   `∑_j f(λ - w_j)` can exceed `1` (`counterexample_closed_support_sum_gt_one`). Requiring
   `f(w) = 0` outside the open interval `(-η, η)` (as satisfied by the paper's `cos²` indicator in
   `eq:f_j2`) guarantees the exact partition of unity `QEEPIndicator.sum_range_eq_one`.
4. **Cat-state uncomputation and measurement sign (`subsec:subcicuit-soln-QEEP`, `main.tex:647, 650, 695–696`)**:
   For `K ≥ 2` local control ancillas, measuring `X_{1'} + i Y_{1'}` directly on the entangled
   cat state `|ψ(t)⟩_{CI}` of `main.tex:647` without uncomputing the ancillas yields `0`
   (`counterexample_catState_without_uncompute_expect_zero`). Including the uncomputation CNOT
   cascade drawn in `fig:local-time-series` (`main.tex:695–696`), measuring `X_{1'} - i Y_{1'}`
   recovers `g(t)` and measuring `X_{1'} + i Y_{1'}` recovers `g(-t) = g(t)*`
   (`localControl_after_uncompute_expect`).
5. **Two-sided tail factor of `2` for the `cos²` indicator (`subsec:altInd`, `main.tex:961–967`)**:
   In `main.tex:961`, bounding the two-sided sum `∑_{|t|>T}` by the one-sided integral
   `∫_T^∞` drops a factor of `2`; at `η = 1, T = 4`, even the five-term partial two-sided sum
   over `|t| ∈ {5, …, 9}` exceeds `(1 / (4 π)) log (16 / (16 - π²))`
   (`counterexample_cosSq_twoSided_sum_gt_paper_integral`). Retaining the factor of `2` gives
   `(1 / (2 π)) log (η² T² / (η² T² - π²))` (`cosSq_twoSided_tail_le_integral`) and the sharp
   cutoff `T ≥ (π / η) exp(π η ε / 4) / √(exp(π η ε / 2) - 1)` (`cosSq_repaired_T_bound_iff`,
   `cosSq_qeep_truncation_error_le`). The exact algebraic equivalence of the paper's one-sided
   formula `eq:T-bound-2` is also recorded in `cosSq_paper_oneSided_T_bound_iff`.
6. **Random abscissa covering radius (`prob:sQEEA`, `main.tex:555`)**:
   Choosing `x_k` uniformly from segments `S_k` of width `ξ / 2` guarantees `|x_i - x_{i-1}| ≤ ξ`
   (`abscissa_step_le_xi`) and `∀ y ∈ [-1/2, 1/2], ∃ x_i, |y - x_i| ≤ ξ / 2`
   (`abscissa_cover_half_xi`), whereas `< ξ / 4` can fail (`counterexample_rQEEP_spacing_quarter_xi`).
7. **Fixed-endpoint envelopes and `M = ⌈1/η⌉` in Lemma 4 (`lem:exp`, `main.tex:459, 593–595, 865–889`)**:
   Because `x_0 = -1/2` and `x_{m+1} = 1/2` are deterministic rather than random, the literal
   lower envelope `R_0^{lwr} = [-1/2 + η, x_1 - η]` excludes `w_0 = -1/2` deterministically, so
   for `H = (-1 / 2) • I` the literal envelope gap is at least `2^Q` everywhere, violating Lemma 4
   whenever `6 η (m + 1)² < 1` (`counterexample_literal_lem_exp_endpoint`). Similarly, taking
   `M = ⌊1 / η⌋` when `1 / η ∉ ℤ` omits mass above `w_M < 1/2`, violating `n_i ≤ y_i^{upr}` for
   `H = (1 / 2) • I` (`counterexample_floor_M_breaks_upper_envelope`). Removing the unnecessary
   margins at the fixed endpoints `±1/2` and taking `M = ⌈1 / η⌉` restores both the exact
   envelope sandwich (`repaired_envelope_sandwich`) and Lemma 4 (`lem_exp_repaired_lintegral`,
   `lem_exp_repaired`, yielding the tighter bound `2^Q · 6 η m² ≤ 2^Q · 6 η (m + 1)²`).
8. **Single-QEEP-call reduction and confidence composition (`thm:runtime-main`, `thm:runtime-ap`, `main.tex:584–610, 890–936`)**:
   Calling QEEP inside the subloop and selecting the round minimizing the observed envelope gap
   is vulnerable to a failed QEEP call returning `q = 0` (whose observed gap is `0` while its
   eigenvalue-count error is `2^Q`; `counterexample_argmin_failed_qeep_zero`). Because the QEEP
   instance does not depend on the random partition `(x_1, …, x_m)`, running QEEP *once*
   (matching the single-call quantum runtime in Theorems 3 and 5) with confidence `c₁ ∈ (c, 1]`
   and taking `K = ⌈log₂(c₁ / (c₁ - c))⌉` independent classical partition rounds selected by
   minimizing the observed gap guarantees error `≤ Δ` using only the `ℓ₁` QEEP guarantee
   `‖q - p‖₁ ≤ ε` (via the four-interval overlap bound `repairedUpperEnv_overlap_le_four`,
   `rQEEP_perturbation_bound`, and `rQEEP_argmin_deterministic`) with overall confidence
   `c₁ (1 - 2^{-K}) ≥ c` (`thm_rQEEP_multiround_classical_prob`,
   `thm_rQEEP_confidence_amplification`). The paper's round-count inequality
   `(1 - c/2)^{⌈log_{1-c/2}(1-c)⌉} ≤ 1 - c` (`main.tex:932`) is also proved in
   `paper_round_count_ineq`.
