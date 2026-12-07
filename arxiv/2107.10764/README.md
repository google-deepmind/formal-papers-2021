# Nonlinear Transformation of Complex Amplitudes via Quantum Singular Value Transformation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Naixu Guo, Kosuke Mitarai, and Keisuke Fujii**, *"Nonlinear transformation of complex amplitudes via quantum singular value transformation"* (`arXiv:2107.10764`).

Every theorem, circuit construction, complexity bound, application, and counterexample in this package is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms, built over `Cslib.Quantum` and `Mathlib`.

## Source & Attribution

- **Title**: *Nonlinear transformation of complex amplitudes via quantum singular value transformation*
- **Author(s)**: Naixu Guo, Kosuke Mitarai, Keisuke Fujii
- **Copyright**: Copyright © 2021 Naixu Guo, Kosuke Mitarai, Keisuke Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10764 (`arXiv:2107.10764`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2107_10764` and are re-exported by `Papers/arxiv-2107.10764.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (NTCA, L116–129) | `IsNTCAApprox`, `IsNTCAOutputState`, `IsNTCAPostSelectedState` | `Defs.lean`, `NTCA.lean` |
| Definition 2 (block-encoding, L131–138) | `IsBlockEncoding`, `isBlockEncoding_iff`, `IsBlockEncoding.mono` | `Defs.lean` |
| Lemma 3 (QSVT, L140–147) | `lemma_qsvt`, `lemma_qsvt_real`, `lemma_qsvt_counterexample_without_norm_bound` | `QSVTLemma.lean` |
| Theorem 4 (block-encoding of amplitudes, L166–170; Eqs. (4)–(12)) | `theorem_bca`, `bcaWGate`, `bcaGGate`, `bcaGtildeGate`, `bcaHermOp_eigenvec`, `orthonormal_bcaPsiState` | `BcaGates.lean`, `BlockEncodingAmplitudes.lean` |
| Appendix A (details for Theorem 4, L485–541) | `eval_bcaWGate_eq`, `bcaGGate_eigenvec_pm`, `elemCount_multiCtrlBcaGtildeCircuit`, `implements_multiCtrlBcaGtildeCircuit` | `BcaGates.lean`, `BlockEncodingAmplitudes.lean` |
| Fig. 3 & partial NTCA state equations (L290–349) | `exists_ntca_prep_circuit`, `ntcaSharedWCircuit`, `ntcaQsvtLoopCircuit` | `NTCACircuitBase.lean`, `NTCACircuit.lean` |
| Real `3`-ancilla NTCA equation (L351–357) | `exists_ntca_real_prep_circuit`, `theorem_real_ntca` | `NTCACircuitReal.lean`, `NTCA.lean` |
| Theorem 5 (NTCA algorithm, L246–251) & BHMT00 amplification (L323–332) | `theorem_ntca`, `theorem_ntca_small_eps`, `theorem_ntca_scale_counterexample`, `ntca_nonvacuity_witness`, `aa_fixed_round_success`, `aa_unknown_expected_cost` | `NTCA.lean`, `AmplitudeAmplification.lean` |
| Appendix B (error analysis for Theorem 5, L543–565) | `appendix_b_error_analysis` | `NTCA.lean` |
| Section 5 single-layer QNNs (classical amplitude encoding & quantum-data QNN, L374–412) | `preparedState_mul_apply`, `section5_single_layer_real_qnn`, `section5_single_layer_complex_qnn` | `Applications.lean` |
| Section 5 amplitude estimation readout (L421–426) | `amplitude_re_im_reconstruction`, `amplitude_reconstruction_error`, `section5_amplitude_estimation_readout` | `Applications.lean` |
| Appendix C (polynomial approximation of `tanh`, L568–605) | `tanhTaylorCoeff`, `tanhTaylorPoly`, `hasSum_tanh_taylor`, `abs_tanhTaylorCoeff_le`, `leeming_bernoulli_bound`, `appendix_c_tanh_approx_bound`, `appendix_c_tanh_approx`, `appendix_c_tanh_sign_counterexample`, `appendix_c_leeming_n1_counterexample` | `Applications.lean` |
| Appendix D (multi-layer QNNs, L607–646) | `appendix_d_two_layer_linear_step`, `appendix_d_multilayer_query_bound` | `Applications.lean` |

## Upstream Infrastructure Reused

- **Cslib**: `Cslib.Quantum` (`Qubits`, `Gate`, `Circuit`, `PlacedGate`, `place`, `ket`, `Gate.hadamard`, `Gate.not`, `Gate.pauliZ`, `Gate.cnot`, `unitaryEquiv`).
- **Mathlib**: `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `Matrix.Norms.L2Operator`, `Polynomial.Chebyshev`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent` (`cot_series_rep'`, `summable_cotTerm`), `Mathlib.NumberTheory.ZetaValues` (`hasSum_zeta_nat`, `hasSum_zeta_two`, `hasSum_zeta_four`), `Mathlib.Analysis.SpecialFunctions.Stirling` (`Stirling.stirlingSeq`, `Stirling.stirlingSeq'_antitone`), `Mathlib.Analysis.Real.Pi.Bounds`, and `Mathlib.Analysis.Complex.ExponentialBounds`.

## Formalization Notes

During formalization of `arXiv:2107.10764`, four statements in the compiled TeX required minor boundary or hypothesis refinements so that the formal statements hold unconditionally; each case is paired with a compiling counterexample theorem under standard Lean axioms and a repaired theorem used throughout the package.

1. **Lemma 3 operator-norm hypothesis (`main.tex:140-147`, QSVT lemma)**: The statement of Lemma 3 (citing Gilyén–Su–Low–Wiebe, Theorem 56) assumes `U` is an `(α, a, ε)`-block-encoding of a Hermitian matrix `A` without explicitly stating `‖A‖ ≤ α`. When `ε > 0`, an `(α, a, ε)`-block-encoding permits `‖A / α‖ > 1`, in which case eigenvalues of `A / α` can lie outside `[-1, 1]` and the QSVT approximation error `4 d √(ε / α) + 2^n δ` can fail. This is witnessed by `Papers.arxiv_2107_10764.lemma_qsvt_counterexample_without_norm_bound` (for `n = 1`, `a = 0`, `U = I`, `α = 1`, `ε = 1`, `A = 2 I`, `d = 8`, `P(x) = (1/4) x^8`, `δ = 0`, where `P(A / α) = 64 I`). Adding the standard hypothesis `‖A‖ ≤ α` restores the full statement, proved in `Papers.arxiv_2107_10764.lemma_qsvt` and `Papers.arxiv_2107_10764.lemma_qsvt_real` (and automatically satisfied in Theorem 4 where `‖H_re‖, ‖H_im‖ ≤ 1 = α`).
2. **Theorem 5 polynomial rescaling factor (`main.tex:259`, NTCA algorithm)**: In the proof of Theorem 5, `γ` is defined as `max_{x ∈ [-1, 1]} {|P(x)|, |Q(x)|}`, and `P'(x) / (4 γ)` is passed to Lemma 3 as having magnitude `≤ 1 / 4` on `[-1, 1]`. Because `P'` approximates `P` to additive error `ε / (4 N)`, `|P'(x)|` can reach `γ + ε / (4 N) > γ`, so `|P'(x) / (4 γ)|` can exceed `1 / 4` (witnessed by `Papers.arxiv_2107_10764.theorem_ntca_scale_counterexample` with `N = 1`, `ε = 1`, `γ = 1`, `P ≡ 1`, `Q ≡ 0`, `P' ≡ 5 / 4`, where `‖P'(0) / (4 γ)‖ = 5 / 16 > 1 / 4`). Rescaling instead by `γ_eff := γ + ε / (4 N₁)` ensures `‖P'(x) / (4 γ_eff)‖ ≤ 1 / 4` unconditionally (`Papers.arxiv_2107_10764.theorem_ntca`), and under the natural small-error condition `ε ≤ 4 N₁ γ` one has `γ_eff ≤ 2 γ`, recovering the exact `O(d γ √(N₁ / ∑|P'(x_k) + Q'(y_k)|^2))` complexity (`Papers.arxiv_2107_10764.theorem_ntca_small_eps`).
3. **Appendix C `tanh` Taylor series sign convention (`main.tex:573-578`, polynomial approximation of `tanh`)**: Equations (38)–(39) include an explicit factor `(-1)^(n - 1)` alongside the Bernoulli numbers `B_{2n}`. Under the standard sign convention `B_2 = 1/6`, `B_4 = -1/30`, ..., `B_{2n}` already carries the alternating sign `(-1)^(n - 1)`, so multiplying by an extra `(-1)^(n - 1)` makes all terms positive (producing `x + x^3 / 3` at `d = 2`, which evaluates to `4 / 3 > 1 > tanh(1)` at `x = 1`, witnessed by `Papers.arxiv_2107_10764.appendix_c_tanh_sign_counterexample`). Dropping the redundant `(-1)^(n - 1)` yields the exact Taylor series (`Papers.arxiv_2107_10764.hasSum_tanh_taylor`) and the claimed `O(log(1 / ε))` polynomial approximation (`Papers.arxiv_2107_10764.appendix_c_tanh_approx`).
4. **Appendix C Leeming Bernoulli bound at `n = 1` (`main.tex:585-587`, polynomial approximation of `tanh`)**: The inequality `|B_{2n}| < 5 √(π n) (n / (π e))^(2n)` does not hold at `n = 1`, where `|B_2| = 1 / 6 ≈ 0.1667` exceeds `5 √π / (π e)^2 ≈ 0.1215` (witnessed by `Papers.arxiv_2107_10764.appendix_c_leeming_n1_counterexample`). The inequality holds for all `n ≥ 2` (`Papers.arxiv_2107_10764.leeming_bernoulli_bound`), and the Appendix C truncation bound `|(tanhTaylorPoly d).eval x - Real.tanh x| ≤ (5 √π / (1 - 2 / π)) (2 / π)^(d + 1)` holds for all `d ≥ 0` on `[-1, 1]` (`Papers.arxiv_2107_10764.appendix_c_tanh_approx_bound`).
