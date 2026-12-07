# Black-Box Quantum State Preparation with Inverse Coefficients (`arXiv:2112.05937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Black-Box Quantum State Preparation with Inverse Coefficients*
- **Author(s)**: Shengbin Wang, Zhimin Wang, Runhong He, Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei, Yongjian Gu
- **Copyright**: Copyright © 2021 Shengbin Wang, Zhimin Wang, Runhong He, Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei, Yongjian Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05937 (`arXiv:2112.05937v1`); DOI: https://doi.org/10.1088/1367-2630/ac93a8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algorithms, unitary state-evolution proofs, precision and complexity bounds, and uniform superposition preparation analysis from Wang et al., *Black-Box Quantum State Preparation with Inverse Coefficients* (`arXiv:2112.05937`, published in *New Journal of Physics*, DOI `10.1088/1367-2630/ac93a8`).

All quantum states, circuits, gates, computational basis states, bipartite conditioning, post-measurement normalization, and bit-string encodings are built directly on the shared `Cslib.Quantum` and `Cslib.BitString` carriers (`CslibFrontier`) together with `Mathlib`. Every result is proved without `sorry` strictly under standard Lean axioms.

## Modules and Main Results

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2112_05937.Primitives` | Parallel Hadamard `H^{\otimes m}`, `R_y(θ)`, fixed-point counting, amplitude amplification [19] | `hadamardCircuit`, `hadamardUnitary`, `ryUnitary`, `card_filter_lt_mul_two_pow`, `ampAmpStep_decomp`, `ampAmpStep_exact_half`, `ampAmpStep_iterate_eq`, `ampAmp_rounds_bound` |
| `Papers.arxiv_2112_05937.InverseCircuit` | Section II, Fig. 1, Eqs. (1)–(6), un-computation amplitude analysis | `oracleUnitary_uniform`, `multUnitary`, `compUnitary`, `psiIniti_eq`, `psiMulti_eq`, `psiComp_eq`, `psiComp_flagZero_prob_at_index`, `psiUndo_good_amplitude`, `psiUndo_orthogonal_decomp` |
| `Papers.arxiv_2112_05937.InverseAnalysis` | Section II, Step (5), Eqs. (2) & (7), division `β_i / α_i`, AA rounds, Newton–Raphson comparison | `psiUndo_success_prob`, `postMeasureIB_eq`, `finalStateIB_eq`, `amplitude_truncation_error_lt`, `discretizedPreparedState_dist_le`, `division_exact_recovery`, `inverse_exact_recovery`, `inverse_amplitude_amplification_rounds`, `newton_raphson_mult_count_gt_two` |
| `Papers.arxiv_2112_05937.GeneralExtension` | Section III, Fig. 2, Eqs. (8)–(10), parallel `U_g` / `U_{h⁻¹}`, `f(α_i) = 1 / √(1 + α_i)` | `forwardUnitary_comm_backwardUnitary`, `genPsiU_eq`, `genPsiComp_eq`, `genPsiUndo_good_amplitude`, `strictMono_factorization_iff`, `genFinalStateIB_eq`, `genFinalStateIB_exact_recovery`, `invSqrtOneAdd_ineq_iff`, `invSqrtOneAdd_circuit_correct` |
| `Papers.arxiv_2112_05937.UniformSuperposition` | Appendix, Fig. 3, Eqs. (11)–(15), 1-round exact AA & angle-error analysis | `uniformSuperpos_pow_two`, `unifPsiI_eq`, `unifPsiComp_eq`, `unifPsiRy_eq`, `uniformPrep_one_round_exact`, `uniformPrep_one_round_perturbed_prob`, `eq13_repaired_full`, `eq14_repaired`, `amplified_angle_interval`, `eq15_error_chain`, `uniformPrep_perturbed_amplitude_and_prob` |

## Formalization Notes

1. **Sign convention and derivative-interval domain in Appendix Eqs. (13)–(14) (`arXiv:2112.05937`, Appendix, Eqs. (13) and (14)):**
   - In the Appendix error analysis for `θ = 2 arccos √(2^{l-2} / d)` with `2^{l-1} < d < 2^l`, we have `θ / 2 ∈ (π / 4, π / 3)` where `cos` is strictly decreasing. As printed, Eqs. (13) and (14) write `cos(θ / 2) - cos((θ - ε₀) / 2)`, which is strictly negative for every small `ε₀ > 0` (the subsequent angle interval `(π / 2 - 3 ε₀, π / 2 - 3 ε₀ / 8)` corresponds to the positively shifted angle `θ + ε₀`, i.e. `cos(θ / 2) - cos((θ + ε₀) / 2)`). This sign flip is witnessed under standard Lean axioms by `Papers.arxiv_2112_05937.eq13_literal_sign_counterexample` (`l = 2`, `d = 3`, `ε₀ = 1/10`).
   - In addition, even with the corrected sign `cos(θ / 2) - cos((θ + ε₀) / 2)`, the tight intermediate upper bound `(√3 / 2) * (ε₀ / 2)` in Eq. (13) uses `sin ξ ≤ √3 / 2` and therefore holds when `(θ + ε₀) / 2 ≤ π / 3` (`ε₀ ≤ 2π / 3 - θ`); once `(θ + ε₀) / 2` crosses `π / 3`, `sin` exceeds `√3 / 2`, as witnessed by `Papers.arxiv_2112_05937.eq13_upper_derivative_counterexample` (`l = 2`, `d = 3`, `ε₀ = π - θ`).
   - All downstream conclusions of the Appendix hold sharply: `eq13_repaired_full` proves the full Eq. (13) chain for `0 < ε₀ ≤ 2π / 3 - θ`; `eq14_repaired` proves the full Eq. (14) chain for `0 < ε₀ ≤ π / 2`; `amplified_angle_interval` proves the exact post-amplification angle interval `(π / 2 - 3 ε₀, π / 2 - 3 ε₀ / 8)` for `0 < ε₀ ≤ 1`; `eq15_error_chain` proves the full Eq. (15) chain for any two-sided perturbation `|θ' - θ| ≤ ε₀` with `0 < ε₀ ≤ √3 - 1`; and `uniformPrep_perturbed_amplitude_and_prob` proves the headline amplitude bound `> 1 - 2³ ε₀²` (in fact `> 1 - 2 ε₀²`) and success probability bound `> 1 - 2⁴ ε₀²` unconditionally for every `ε₀ > 0` and every `|θ' - θ| ≤ ε₀`.
2. **Finite `m`-bit discretization in Sections II–III (Eqs. (5)–(7) and (10)):**
   - For arbitrary positive integers `α_i` and `m`-bit precision in Reg. A, the exact number of computational basis states `j ∈ {0, ..., 2^m - 1}` satisfying `α_i · j < 2^m C` is `K_i = ⌈2^m C / α_i⌉` (and `⌈2^m f(α_i)⌉` in Section III), producing transduced amplitudes `K_i / 2^m ∈ [C / α_i, C / α_i + 2⁻ᵐ)`. We formalize both this general `m`-bit fixed-point evolution (with explicit `< 2⁻ᵐ` amplitude error and `l₂` state distance bounds matching Section II, p. 3 and Section III, p. 4) and the exact divisibility specialization (`α_i ∣ 2^m C`, resp. `2^m f(α_i) ∈ ℕ`) recovering Eqs. (2), (7), and (8) identically.
