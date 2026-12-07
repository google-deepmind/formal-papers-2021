# Probabilistic Imaginary-Time Evolution via Forward and Backward Real-Time Evolution (`arXiv:2111.12471`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, quantum circuits, asymptotic error bounds, finite-temperature Gibbs-state preparation, two-level system dynamics, and non-Hermitian evolution algorithm in `arXiv:2111.12471`.

## Source & Attribution

- **Title**: *Probabilistic imaginary-time evolution by using forward and backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum chemistry for ground states*
- **Author(s)**: Taichi Kosugi, Yusuke Nishiya, Hirofumi Nishi, Yu-ichiro Matsushita
- **Copyright**: Copyright © 2021 Taichi Kosugi, Yusuke Nishiya, Hirofumi Nishi, Yu-ichiro Matsushita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12471 (`arXiv:2111.12471v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Libraries

The formalization covers all analytical definitions, circuit identities, error bounds, resource scaling laws, and appendices in `main.tex` (Sections 2.1–2.3, Section 3.1, and Appendices A–E; numerical plots and simulation curves in Sections 3.2–3.3 and Figs. 4–9 are outside symbolic proof scope, while the underlying 1D potentials, parity symmetry, and discretized operators in Appendices C–E are formalized in full).

The modules build directly on canonical carriers from `Mathlib`, `TauCeti`, and `CslibFrontier`:

- `CslibFrontier.Foundations.Quantum.{Measurement,Bipartite,Bell,DensityMatrix,Fourier}` (`ket`, `prodState`, `maxEntangled`, `IsDensityMatrix`, `pureState`, `partialTraceLeft`, `qft`)
- `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Gate.hadamardMatrix`, `unitaryEquiv`)
- `TauCeti.Analysis.CStarAlgebra.Action.Gibbs` (`Matrix.gibbsState`) and `TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.ZeroTemperature` (`TauCeti.tendsto_exp_mul_sInf_smul_exp_neg_smul`)
- `Mathlib.Analysis.Matrix.{HermitianFunctionalCalculus,Order,PosDef,Spectrum}` (`cfc`, `CFC.sqrt`, `Matrix.IsHermitian.eigenvectorUnitary`, `NormedSpace.exp`)

## Module Structure & Paper Correspondence

Modules directory: [`Papers/arxiv_2111_12471/`](Papers/arxiv_2111_12471/) (`namespace Papers.arxiv_2111_12471`).

| Paper Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
| --- | --- | --- |
| Sec. 2.1.1, Eq. (2), App. A | Gates `W`, `R_z`, controlled unitaries, master Appendix A expansion | [`ExactPITE.lean`](Papers/arxiv_2111_12471/ExactPITE.lean): `gateW`, `gateRz`, `ctrlUnitary`, `piteCircuitUnitary_exp_apply` |
| Sec. 2.1.1, Eq. (3) | Exact single-ancilla PITE circuit `C_PITE`, `M = m₀ e^{-H Δτ}`, `Θ`, signed variant | [`ExactPITE.lean`](Papers/arxiv_2111_12471/ExactPITE.lean): `iteOp`, `thetaOp`, `signedThetaOp`, `exactPiteCircuit_apply`, `exactPiteCircuitSigned_apply`, `exactPiteCircuit_nonvacuous_witness` |
| Sec. 2.1.1 (prob., symmetry, ground state) | Single/multi-step success probability, symmetry eigenspace invariance, `Δτ → ∞` ground projection | [`ExactPITE.lean`](Papers/arxiv_2111_12471/ExactPITE.lean): `exactPite_successProb`, `exactPite_multiStep_survivalProb`, `iteOp_preserves_eigenspace`, `exactPite_tendsto_groundProjection` |
| Sec. 2.1.2, Eqs. (4)–(5), Fig. 1(b) | Constants `θ₀`, `s₁`, `(1 + tan θ₀)/(1 - tan θ₀) = s₁`, `U_RTE`, `C_PITE^(1)`, `O(Δτ²)` bounds | [`ApproxPITE.lean`](Papers/arxiv_2111_12471/ApproxPITE.lean): `thetaZero`, `sOne`, `one_add_tan_thetaZero_div_one_sub`, `approxPiteCircuit_apply`, `kappa_thetaOp_isBigO_sq`, `ctrl_exact_vs_approx_isBigO_sq`, `approxPiteCircuit_state_isBigO_sq` |
| Sec. 2.2.1, Eqs. (6)–(7), Fig. 2(a) | First-order Suzuki–Trotter, 1D `CQFT` via `Cslib.Quantum.qft`, momentum kets, `CQFT` cancellation | [`FirstQuantized.lean`](Papers/arxiv_2111_12471/FirstQuantized.lean): `suzukiTrotter_firstOrder`, `cqft_mulVec_ket`, `orthonormal_momentumKet`, `cqft_conj_kineticPhaseGate`, `st1_ctrl_cqft_cancellation` |
| Sec. 2.2.2 | 3D interacting FQE qubit/memory scaling, pairwise gate factorization, cost bounds | [`FirstQuantized.lean`](Papers/arxiv_2111_12471/FirstQuantized.lean): `fqeClassicalDim_eq_two_pow_qubits`, `card_electronPairs`, `exp_pairwiseIntOp_eq_prod`, `pite1D_cost_isBigO`, `fqe3D_int_dominates_kin` |
| App. C | Real-space kinetic propagator `J(ℓ; λ)`, symmetry, amplitude sum, norm sum, `⟨k\|T̂\|k'⟩` | [`FirstQuantized.lean`](Papers/arxiv_2111_12471/FirstQuantized.lean): `kineticEvolution_apply_ket`, `kineticPropagator_neg`, `sum_kineticPropagator`, `sum_norm_sq_kineticPropagator`, `kineticOp_apply` |
| App. D & App. E | Asymmetric double-well continuity/extrema/nonnegativity; harmonic odd-parity invariance | [`FirstQuantized.lean`](Papers/arxiv_2111_12471/FirstQuantized.lean): `doubleWellPotential_continuous`, `doubleWellPotential_nonneg`, `discreteReflection_commute_kineticOp`, `parabolic_preserves_oddParity` |
| Sec. 2.3, Eqs. (8)–(10), Fig. 3 | Partition function `Z(β)`, free energy `F(β)`, `U_ME`, `C_Gibbs`, `ρ`, `P₀ = m₀² Z(β)/2^n`, Gibbs state bridge | [`GibbsPITE.lean`](Papers/arxiv_2111_12471/GibbsPITE.lean): `isDensityMatrix_gibbsDensity`, `gibbsState_eq_trace_gibbsDensity`, `gateUME_apply_zero`, `gibbsReducedDensity_eq`, `gibbs_successProb_eq`, `gibbs_postMeasure_eq`, `gibbs_partitionFunction_and_prob_bounds` |
| Sec. 3.1.1–3.1.2, Eqs. (11)–(17) | Two-level exact/approx `R_z` decomposition, monotonicity, saturation, cumulative `P_k`, small-`Δτ` asymptotics | [`TwoLevel.lean`](Papers/arxiv_2111_12471/TwoLevel.lean): `twoLevel_exp_thetaOp_eq_rz`, `twoLevel_exact_successProb`, `twoLevel_exact_nextState`, `twoLevel_exact_prob_strictMono`, `twoLevel_exact_prob_tendsto`, `twoLevel_exact_cumulativeProb`, `twoLevel_rteOp_eq_rz`, `twoLevel_approx_successProb`, `twoLevel_approx_nSteps_tendsto` |
| App. B, Fig. 10 | Two-ancilla non-Hermitian circuit `C_L`, `(1/2)(M + m₀ U) = m₀ e^{L Δt} + O(Δt²)`, general Jordan-block dominant convergence | [`NonHermitian.lean`](Papers/arxiv_2111_12471/NonHermitian.lean): `nonHermitianCircuit_mem_unitaryGroup`, `nonHermitianCircuit_apply_zero_zero`, `nonHermitian_half_sum_isBigO_sq`, `nonHermitian_half_sum_vs_exp_isBigO_sq`, `nonHermitian_jordan_largest_realPart_convergence`, `nonHermitian_jordan_neg_lowest_realPart_convergence`, `nonHermitian_jordan_convergence_of_ne_zero`, `nonHermitian_jordan_witness`, `nonHermitianCircuit_nonvacuous_witness` |

## Formalization Notes

During formalization of `arXiv:2111.12471`, four subtle sign or algebraic discrepancies in the compiled source text were identified, verified with compiling counterexamples under standard Lean axioms, and paired with sharp repaired theorems:

1. **Sign-flip in the literal `arccos` definition of `Θ` (`main.tex:242–264, 361, 1518–1536`, `arXiv:2111.12471`)**:
   The text defines `Θ = arccos((M + √(1 - M²))/√2)` with scalar sign `κ = sgn(m₀ - 1/√2)` and assumes `sin Θ = κ(M - √(1 - M²))/√2`. Because `arccos` takes values in `[0, π/2]`, `sin Θ` is always nonnegative (`|M - √(1 - M²)|/√2`). Whenever `1/√2 < m₀ < 1` (so `κ = +1`) and an excited-state eigenvalue `μ = m₀ e^{-ε Δτ}` crosses below `1/√2`, the sign of `μ - √(1 - μ²)` flips and Eq. (3) swaps `M` and `√(1 - M²)` on that eigenspace.
   - Counterexample: `Papers.arxiv_2111_12471.thetaOp_sin_counterexample` (`m₀ = 4/5`, `H = diag(0, 1)`, `Δτ = 1`).
   - Sharp repairs: `Papers.arxiv_2111_12471.exactPiteCircuit_apply` establishes Eq. (3) for literal `Θ` under the exact spectral same-side hypothesis `∀ μ ∈ spectrum ℝ M, 0 ≤ κ (μ - √(1 - μ²))` (which holds automatically for all `Δτ ≥ 0` when `0 < m₀ < 1/√2` and `H ≥ 0` via `Papers.arxiv_2111_12471.spectrum_iteOp_same_side_of_lt_inv_sqrt_two`), while `Papers.arxiv_2111_12471.exactPiteCircuitSigned_apply` shows that replacing `κ Θ` by the smooth signed angle `signedThetaOp = arcsin(M) - (π/4) I` makes Eq. (3) hold globally for every `0 ≤ M ≤ I`.

2. **Missing `±` sign inside `R_z` in Section 3.1.1 (`main.tex:1156–1160`, `arXiv:2111.12471`)**:
   The two-level exact-circuit decomposition writes `e^{± i κ Θ} = e^{± i κ θ̄} R_z(κ Δθ)`, omitting the `±` sign inside `R_z` on the minus branch. Under the paper's `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` convention (consistent with `R_z(-2 θ₀)` in Eq. (4) and `U_RTE(Δt) = e^{-i ε̄ Δt} R_z(-Δε Δt)` at `main.tex:1248`), the minus branch requires `R_z(-κ Δθ)`.
   - Counterexample: `Papers.arxiv_2111_12471.twoLevel_exp_neg_rz_counterexample` (`m₀ = 1/2`, `ε_gs = 0`, `ε_ex = 1`, `Δτ = 1`).
   - Sharp repair: `Papers.arxiv_2111_12471.twoLevel_exp_thetaOp_eq_rz` (`e^{s i κ Θ} = e^{s i κ θ̄} R_z(s κ Δθ)` for all `s : ℝ`).

3. **Omitted `(1 - tan θ₀)` factor in the approximate step-count estimate (`main.tex:1311–1318`, `arXiv:2111.12471`)**:
   For the approximate-circuit decay factor `α' = γ_ex / γ_gs` with `γ_λ = cos(θ₀ - ε_λ s₁ Δτ) + sin(θ₀ - ε_λ s₁ Δτ)`, the text estimates `n_steps(δ) ≈ -(1 + tan θ₀) ln(δ / w₀) / (2 s₁ Δε Δτ)`. Differentiating both terms of `γ_λ` at `Δτ = 0` gives `γ_λ'(0) / γ_λ(0) = -ε_λ s₁ (1 - tan θ₀) / (1 + tan θ₀) = -ε_λ` (since `(1 + tan θ₀) / (1 - tan θ₀) = s₁`), so `ln α'(Δτ) = -Δε Δτ + O(Δτ²)` and the exact small-`Δτ` prefactor is `1`, independent of `m₀`.
   - Counterexample: `Papers.arxiv_2111_12471.twoLevel_approx_nSteps_coeff_counterexample` (at `m₀ = 4/5`, `(1 + tan θ₀) / s₁ = 6/7 ≠ 1`, whereas `(1 + tan θ₀) / ((1 - tan θ₀) s₁) = 1`).
   - Sharp repairs: `Papers.arxiv_2111_12471.hasDerivAt_log_twoLevelDecayApprox` and `Papers.arxiv_2111_12471.twoLevel_approx_nSteps_tendsto`.

4. **Eigenvalue real-part direction for non-Hermitian evolution (`main.tex:1683–1685`, `arXiv:2111.12471`)**:
   Appendix B considers `d|ψ(t)⟩/dt = L|ψ(t)⟩` with formal step `|ψ(t + Δt)⟩ = e^{+L Δt}|ψ(t)⟩` (`Δt > 0`) and states that repeated steps converge to the Jordan block with the *lowest* real part of eigenvalue. Under `+L Δt` (`Δt > 0`), `|e^{λ k Δt}| = e^{(Re λ) k Δt}`, and the normalized state concentrates onto the eigenspace inside the Jordan blocks with the *largest* real part of eigenvalue (and onto the lowest real part under `-L Δt`).
   - Counterexample: `Papers.arxiv_2111_12471.nonHermitian_lowest_realPart_counterexample` (`L = diag(1, 2)`, `|ψ₀⟩ = (|0⟩ + |1⟩)/√2`, `Δt > 0`: normalized weight on `|0⟩` tends to `0` while weight on `|1⟩` tends to `1`).
   - Sharp repairs (arbitrary square matrices / general Jordan blocks): `Papers.arxiv_2111_12471.exists_jordan_dominant_decomposition`, `Papers.arxiv_2111_12471.exists_jordan_lowest_decomposition`, `Papers.arxiv_2111_12471.nonHermitian_jordan_largest_realPart_convergence`, `Papers.arxiv_2111_12471.nonHermitian_jordan_neg_lowest_realPart_convergence`, and `Papers.arxiv_2111_12471.nonHermitian_jordan_convergence_of_ne_zero` (exercised on a non-diagonalizable `3 × 3` Jordan block in `Papers.arxiv_2111_12471.nonHermitian_jordan_witness`), together with the diagonal specializations `Papers.arxiv_2111_12471.nonHermitian_largest_realPart_convergence` and `Papers.arxiv_2111_12471.nonHermitian_neg_lowest_realPart_convergence`.
