# Quantum Amplitude Amplification Operators (`arXiv:2105.09559`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum Amplitude Amplification Operators*
- **Author(s)**: Hyeokjea Kwon, Joonwoo Bae
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.09559 (`arXiv:2105.09559`); DOI: https://doi.org/10.1103/PhysRevA.104.062438
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical results of Hyeokjea Kwon and Joonwoo Bae, *Quantum Amplitude Amplification Operators* (`arXiv:2105.09559`, compiled source `main.tex`), in Lean 4 (`v4.36.0`). All definitions live in `namespace Papers.arxiv_2105_09559` and all theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorem axioms, and zero open-conjecture axioms.

The formalization covers:

- General complex Hilbert-space definitions of phase-shift operators `R(γ) = exp(-i γ |t⟩⟨t|)`, `D(β) = exp(-i β |s₀⟩⟨s₀|)`, generalized iterations `G(β, γ) = D(β) R(γ)`, and the exact trigonometric increment identity `Δ(β, γ) = A(β) cos θ + B(β, γ) sin θ`, together with concrete `n`-qubit instantiations on `Cslib.Quantum.Qubits n` prepared by Hadamard circuits `H^{⊗ n} |0⟩^{⊗ n}`.
- Proposition 1 and Appendix A: exact Lebesgue measure `1 / 2` of `{B(β, γ) > 0}` on `[-π, π]²`, limiting probability `1 / 2` as `ε → 0⁺` and `N → ∞`, `O(√N)` query complexity for Algorithms 1–2, and noise resilience around Grover's `(π, π)`.
- Proposition 2 and Appendix B: first- and second-derivative optimization of `(γ*, β*)`, far-regime optimality of `G(π, π)`, near-target exact search reaching measurement probability `1` (for both the exact count `groverExactCount` and the asymptotic count `groverPaperCount`, plus single-qubit `n = 1` and general `n`-qubit registers), query-count optimality lower bound, near-target Grover overshoot, necessity of `γ ≠ π`, and exact 3-qubit demonstration probabilities.
- Comparison and Appendix C: Grover's `π / 3` fixed-point contractivity (`ε ↦ ε³`) and `Ω(N)` query lower bound, the Yoder–Low–Chuang (YLC) Chebyshev phase parameterization, conjugation symmetry, and a certified 10-step rational proof on 8 qubits (`N = 256`, `ℓ = 21`, `L = 43`, `δ = 0.316`) showing `Δ₁₀ < -0.07 < 0` and hence that YLC fixed-point search is not a sequence of QAAOs.
- Concrete joint non-vacuity witnesses on 3-qubit and 8-qubit registers.

## Module Structure

- `Papers/arxiv_2105_09559.lean`: Root export module for `Papers.arxiv_2105_09559`.
- `Papers/arxiv_2105_09559/Defs.lean`: Hilbert-space operators (`phaseShiftOp`, `oracleOp`, `diffusionOp`, `qaaoOp`), two-dimensional states (`twoDimState`), increment decomposition (`increment_eq_sim`), `n`-qubit `Cslib.Quantum.Qubits n` Hadamard circuit instantiation, unitarity/Lipschitz bounds, and Grover rotation identities.
- `Papers/arxiv_2105_09559/Proposition1.lean`: Proposition 1, Appendix A measure-theoretic and limiting proofs, Algorithms 1–2 query complexity, noise resilience (`coeffB_ge_of_near_grover`), and compiled-source refinements with counterexamples.
- `Papers/arxiv_2105_09559/Proposition2.lean`: Proposition 2, Appendix B calculus optimization, far- and near-regime optimality, exact quantum search (`proposition2_exact_search_exactCount`, `proposition2_exact_search_paperCount`, `proposition2_exact_search_qubits`, `proposition2_one_qubit`), query-count optimality (`proposition2_query_optimality`), and 3-qubit demonstration calculations.
- `Papers/arxiv_2105_09559/FixedPointComparison.lean`: Grover's `π / 3` fixed-point analysis, YLC Chebyshev/phase definitions (`chebyshevReal`, `ylcEta`, `ylcAlpha`, `ylcParams`), conjugation symmetry (`qaaoOp_neg_params_targetProb`), Weierstrass phase formula (`exp_neg_I_two_arctan_inv`), certified 8-qubit `η` bracket, and Appendix C `L` vs `K*` witness.
- `Papers/arxiv_2105_09559/YlcEightQubit.lean`: Certified 10-step 8-qubit YLC negative-increment proof (`ylc_eight_qubit_step10_neg_increment`, `ylc_eight_qubit_not_qaao_sequence`) and joint 3-qubit and 8-qubit non-vacuity witnesses (`nonvacuity_three_qubit_witness`, `nonvacuity_eight_qubit_witness`).

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers and theorems:

- **Quantum states, circuits, measurement, and Grover angle (`CslibFrontier`)**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.norm_ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.run`, `Cslib.Quantum.groverAngle`.
- **Trigonometric polynomial bounds (`CslibFrontier`)**: `Real.sin_bound_ten`, `Real.cos_bound_ten`.
- **Hilbert spaces, operator exponentials, measure theory, and Chebyshev polynomials (`Mathlib`)**: `InnerProductSpace.rankOne`, `NormedSpace.exp`, `MeasureTheory.volume`, `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.T_real_cosh`, `Real.arcosh`, `Real.cosh_arcosh`.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2105_09559` |
| :--- | :--- |
| Two-dimensional state `\|s(θ, φ)⟩` (Eq. `eq:state`, `main.tex:179`) | `twoDimState`, `norm_twoDimState`, `targetProb_twoDimState` |
| Hadamard initial state `H^{⊗ n}\|0⟩^{⊗ n}` (`main.tex:193`) | `hadamardLayerCircuit`, `hadamardLayerCircuit_run_zero`, `uniformQubitState_eq_twoDimState` |
| Generalized iteration `G(β, γ) = D(β) R(γ)` (Eq. `eq:io`, `main.tex:200`) | `phaseShiftOp`, `oracleOp`, `diffusionOp`, `qaaoOp`, `phaseShiftOp_eq_one_add`, `norm_qaaoOp` |
| Definition of QAAO & increment `Δ(β, γ)` (Eq. `eq:inc`, `main.tex:206-210`) | `increment`, `IsAmplitudeAmplifying`, `IsQAAO`, `IsQAAOSequence` |
| Grover rotation `G(π, π)^k` (`main.tex:203, 213`) | `qaaoOp_grover_apply`, `qaaoOp_grover_pow_apply`, `targetProb_grover_pow`, `increment_grover_eq` |
| Trigonometric increment formula `Δ = A cos θ + B sin θ` (Eq. `eq:sim`, `main.tex:233-239`) | `coeffA`, `coeffC`, `coeffB`, `increment_eq_sim`, `coeffA_le_four_div`, `abs_coeffB_lt_two_div_sqrt` |
| Proposition 1 & Appendix A (`main.tex:252-265, 444-458`, Eq. `eq:a1`) | `coeffB_pos_iff`, `increment_ge_of_coeffB_gt_of_le_pi_div_two`, `increment_ge_half_of_coeffB_gt`, `prob_coeffB_pos_eq_half`, `tendsto_paramProb_coeffB_gt_eps`, `tendsto_paramProb_increment_pos`, `coeffC_eq_zero_iff_cot_half_beta`, `coeffC_eq_zero_iff_tan_varphi` |
| Algorithms 1 & 2 (`main.tex:270-303`) | `qaaoSeq_targetProb_gt_of_nonempty`, `qaaoSeq_targetProb_le`, `qaaoSeq_length_le_of_step_bound` |
| Proposition 2 & Appendix B (`main.tex:308-323, 462-518`, Eqs. `eq:opt`–`eq:conv_inc`) | `optimalGamma`, `optimalBeta`, `coeffB_optimalGamma`, `increment_le_optimalGamma`, `hasDerivAt_increment_varphi`, `deriv_increment_varphi_eq_zero_iff`, `second_deriv_increment_optimalGamma_neg`, `increment_optimalGamma_eq_half_cos_sub`, `increment_optimalGamma_eq_sin_mul_sin`, `proposition2_far_regime`, `proposition2_near_regime`, `proposition2_near_exact_target`, `proposition2_seq_targetProb_le`, `proposition2_query_optimality`, `proposition2_exact_search_exactCount`, `proposition2_exact_search_paperCount`, `proposition2_exact_search_qubits`, `proposition2_one_qubit`, `grover_not_qaao_near_target`, `exact_search_requires_gamma_ne_pi` |
| Noise resilience around `(π, π)` (Eq. `eq:ex`, `main.tex:327-332`) | `coeffB_ge_of_near_grover`, `norm_qaaoOp_sub_le` |
| Comparison: Grover `π / 3` algorithm (`main.tex:160, 349`, Fig. 4(B)) | `increment_pi_div_three_general`, `increment_pi_div_three`, `pi_div_three_query_lower_bound` |
| Comparison & Appendix C: YLC fixed-point search (`main.tex:354-379, 521-579`, Tables 1–2) | `chebyshevReal`, `chebyshevReal_nat_eq_T`, `ylcEta`, `ylcAlpha`, `ylcParams`, `qaaoOp_neg_params_targetProb`, `exp_neg_I_two_arctan_inv`, `ylc_eta_eight_qubit_bounds`, `ylc_eight_qubit_step10_neg_increment`, `ylc_eight_qubit_not_qaao_sequence` |
| 3-qubit & 8-qubit demonstrations and joint non-vacuity (`main.tex:386-409`, Figs. 5–6) | `three_qubit_grover_prob`, `nonvacuity_three_qubit_witness`, `nonvacuity_eight_qubit_witness` |

## Formalization Notes

During formalization of `arXiv:2105.09559` (`main.tex`), five minor formula or quantifier discrepancies in the source text were identified, witnessed by compiling counterexample theorems under standard Lean axioms, and paired with exact characterizations:

1. **Proposition 1 threshold `B(β, γ) > c N⁻¹/²` and measure bound (`main.tex:255`, Appendix A `main.tex:446`, `arXiv:2105.09559`)**:
   Proposition 1 states that randomly chosen `(β, γ) ∈ [-π, π]²` satisfy `B(β, γ) > c N⁻¹/²` for a constant `c > 1` with probability "almost `1 / 2`". Because `B(β, γ) = -C(β, γ) sin(β / 2) sin θ₀` itself scales as `sin θ₀ = 2 √(N - 1) / N < 2 N⁻¹/²`, the normalized threshold `c / (N^{1/2} sin θ₀)` remains bounded below by `c / 2` rather than tending to `0` as `N → ∞`.
   - *Counterexamples*: `Papers.arxiv_2105_09559.prob_coeffB_gt_c_le_one_third` proves that for every `N ≥ 2` and every `c ≥ 1`, the uniform probability on `[-π, π]²` of `{B(β, γ) > c N⁻¹/²}` is at most `1 / 3` (strictly bounded away from `1 / 2`); `Papers.arxiv_2105_09559.coeffB_gt_two_empty` shows the set is empty for all `c ≥ 2` and all `N ≥ 1`, and `Papers.arxiv_2105_09559.coeffB_gt_one_four_empty` shows it is empty at `N = 4` for all `c ≥ 1`. In addition, at the target boundary `θ = π`, `Papers.arxiv_2105_09559.increment_neg_at_pi` shows `Δ(β, γ) = -A(β) < 0` whenever `sin(β / 2) ≠ 0`.
   - *Sharp formulation*: `Papers.arxiv_2105_09559.prob_coeffB_pos_eq_half` proves that `paramProb {B(β, γ) > 0} = 1 / 2` holds identically for all `θ₀ ∈ (0, π)`. As the threshold `ε → 0⁺`, `Papers.arxiv_2105_09559.tendsto_paramProb_coeffB_gt_eps` proves `paramProb {B(β, γ) > ε N⁻¹/²} → 1 / 2`, and for any fixed `θ ∈ (0, π)`, `Papers.arxiv_2105_09559.tendsto_paramProb_increment_pos` proves `paramProb {Δ(β, γ) > 0} → 1 / 2` as `N → ∞`. Sufficiency `B > c N⁻¹/² ⇒ Δ = Ω(N⁻¹/²)` is proved unconditionally on `θ ∈ (0, π / 2]` (`increment_ge_of_coeffB_gt_of_le_pi_div_two`) and for any fixed `θ ∈ (0, π)` at sufficiently large `N` (`increment_ge_half_of_coeffB_gt`).

2. **Appendix A zero-locus curve for `C(β, γ) = 0` (`main.tex:450`, Fig. 7 caption `main.tex:456`, `arXiv:2105.09559`)**:
   Appendix A prints the boundary curve `C(β, γ) = 0` as `φ = 2 cot⁻¹(-cot β cos θ₀)`, transposing the roles of `β` and `φ_ = φ - γ`.
   - *Counterexample*: `Papers.arxiv_2105_09559.appendixA_zero_locus_counterexample` evaluates `N = 256`, `β = π / 2`, `φ = 0`, `γ = -π`, where `φ - γ = π = 2 arccot(-cot(π / 2) cos θ₀)` holds yet `C(β, γ) ≠ 0`.
   - *Exact locus*: `Papers.arxiv_2105_09559.coeffC_eq_zero_iff_cot_half_beta` proves `C(β, γ) = 0 ↔ cot(β / 2) = -cot(φ - γ) cos θ₀` (when `sin(β / 2) ≠ 0` and `sin(φ - γ) ≠ 0`), and `Papers.arxiv_2105_09559.coeffC_eq_zero_iff_tan_varphi` proves the equivalent form `tan(φ - γ) = -tan(β / 2) cos θ₀`.

3. **Appendix B cotangent and sine-modulus conditions (`main.tex:478-485`, Eqs. (`eq:con1`), (`eq:con2`), (`eq:res_con2`), `arXiv:2105.09559`)**:
   Appendix B presents Eq. (`eq:con2`), `cot(β / 2) sin φ_ + cos φ_ cos θ₀ < sin θ₀ cot θ`, as equivalent to `B(β, γ) > 0` (Eq. (`eq:con1`)), and simplifies it to `|sin(β / 2)| ≤ |sin θ / sin θ₀|` (Eq. (`eq:res_con2`)). In fact, Eq. (`eq:con2`) characterizes `Δ(β, γ) > 0` rather than `B(β, γ) > 0` (which has right-hand side `0`), and `|sin(β / 2)| ≤ |sin θ / sin θ₀|` characterizes `Δ(β, γ*) ≥ 0` on `θ ∈ (π / 2, π)` whereas `Δ(β, γ*) ≥ 0` holds unconditionally on `θ ∈ (0, π / 2]`.
   - *Counterexamples*: `Papers.arxiv_2105_09559.appendixB_con2_not_equiv_coeffB_pos` exhibits `N = 4`, `θ = π / 6`, `β = π`, `φ = γ = 0` where Eq. (`eq:con2`) holds (`1 / 2 < 3 / 2`) while `B(π, 0) < 0`; `Papers.arxiv_2105_09559.appendixB_res_con2_counterexample` shows that at `N = 4`, `θ = π / 6`, `β = π`, `Δ(π, γ*) > 0` holds even though `|sin(π / 2)| = 1 > 1 / √3 = |sin(π / 6) / sin(π / 3)|`.
   - *Exact characterizations*: `Papers.arxiv_2105_09559.coeffB_pos_iff_cot` characterizes `B(β, γ) > 0`, `Papers.arxiv_2105_09559.increment_pos_iff_cot` proves Eq. (`eq:con2`) is equivalent to `Δ(β, γ) > 0`, and `Papers.arxiv_2105_09559.increment_optimalGamma_nonneg_iff_of_gt_pi_div_two` proves Eq. (`eq:res_con2`) characterizes `Δ(β, γ*) ≥ 0` for `θ ∈ (π / 2, π)`.

4. **Appendix B intermediate increment formula (`main.tex:498`, Eq. (`eq:inc_opt_gamma`), `arXiv:2105.09559`)**:
   Eq. (`eq:inc_opt_gamma`) prints `Δ(β, γ*) = sin(t + θ / 2) sin t`, whereas Eq. (`eq:conv_inc`) at `main.tex:516` gives the correct identity `(cos θ - cos(θ + t)) / 2 = sin(θ + t / 2) sin(t / 2)`.
   - *Counterexample*: `Papers.arxiv_2105_09559.appendixB_eq_inc_opt_gamma_counterexample` shows at `N = 4` (`θ₀ = π / 3`), `θ = π / 3`, `β = π` (`t = 2 π / 3`) that `Δ(π, γ*) = 3 / 4 ≠ √3 / 4 = sin(t + θ / 2) sin t`.
   - *Exact identities*: `Papers.arxiv_2105_09559.increment_optimalGamma_eq_half_cos_sub` and `Papers.arxiv_2105_09559.increment_optimalGamma_eq_sin_mul_sin` prove both `(cos θ - cos(θ + t)) / 2` and `sin(θ + t / 2) sin(t / 2)` for all `θ ∈ [0, π]` and all `β ∈ ℝ`, and all Proposition 2 conclusions follow identically.

5. **Appendix C fixed-point query count and Table 2 phase sign (`main.tex:529-531`, Eq. (`eq:fpa_pg`), Table 2, `arXiv:2105.09559`)**:
   In Yoder–Low–Chuang fixed-point search (`ℓ = 21` iterations, `L = 2 ℓ + 1 = 43` queries, `δ = 0.316`), `η⁻¹ = T_{1 / L}(1 / δ)` and `α_j = 2 arccot(tan(2 π j / L) √(1 - η²))`. Eq. (`eq:fpa_pg`) at `main.tex:529-531` prints `K*` (`= 21`) in place of `L` (`= 43`) inside `tan(2 π i / K*)` and `T_{1 / K*}`, while Table 2 is computed with `L = 43` (and lists the negated oracle phase sign corresponding to YLC's `e^{+i γ |t⟩⟨t|}` convention).
   - *Witness and symmetry*: `Papers.arxiv_2105_09559.appendixC_eq_fpa_pg_L_vs_K_discrepancy` proves `ylcAlpha 21 (316 / 1000) 1 < 3.10` (`≈ 3.0883`) whereas `ylcAlpha 43 (316 / 1000) 1 > 3.12` (`≈ 3.1291`, matching Table 2); `Papers.arxiv_2105_09559.qaaoOp_neg_params_targetProb` proves exact conjugation symmetry of target probabilities under `(β_j, γ_j) ↦ (-β_j, -γ_j)`. Using the YLC `L = 43` sequence, `Papers.arxiv_2105_09559.ylc_eight_qubit_step10_neg_increment` and `Papers.arxiv_2105_09559.ylc_eight_qubit_not_qaao_sequence` verify the paper's main Comparison theorem (`Δ₁₀ < -0.07 < 0`, `¬ IsQAAOSequence`).

*Remark on Proposition 2 iteration count (`main.tex:313-317`, Eq. (`eq:optal`))*: The exact optimal Grover count is `K = ⌊π / (2 θ₀) - 1 / 2⌋` (`groverExactCount`), while Eq. (`eq:optal`) writes the asymptotic approximation `K* = ⌊π √N / 4 - 1 / 2⌋` (`groverPaperCount`). `Papers.arxiv_2105_09559.groverExactCount_le_paperCount_le_succ` proves `K ≤ K* ≤ K + 1` for every `N ≥ 2`, and `Papers.arxiv_2105_09559.proposition2_exact_search_paperCount` proves that exact search with `K*` still reaches target probability `1` for every `N ≥ 3` via the canonical angle representation in `[π - 2 θ₀, π] × {0, π}` (with `n = 1` handled explicitly by `Papers.arxiv_2105_09559.proposition2_one_qubit`).
