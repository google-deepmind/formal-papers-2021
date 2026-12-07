# Quantum Amplitude Damping for Solving Homogeneous Linear Differential Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of João H. Romeiro and Frederico Brito, *"Quantum amplitude damping for solving homogeneous linear differential equations: A noninterferometric algorithm"* (`arXiv:2111.05646`, Phys. Rev. A **107**, 012431).

## Source & Attribution

- **Title**: *Quantum amplitude damping for solving homogeneous linear differential equations: A noninterferometric algorithm*
- **Author(s)**: João H. Romeiro, Frederico Brito
- **Copyright**: Copyright © 2021 João H. Romeiro, Frederico Brito (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05646 (`arXiv:2111.05646v2`); DOI: https://doi.org/10.1103/PhysRevA.107.012431
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

The formalization models the full noninterferometric HLDE quantum algorithm in finite-dimensional complex Hilbert spaces `EuclideanSpace ℂ ι` (`[Fintype ι] [DecidableEq ι]`), reusing canonical upstream definitions and theorems from `Mathlib` and `CslibFrontier`:

- **Linear ODEs**: `ContinuousLinearMap.IsTrajectoryOn`, `isTrajectoryOn_exp_smul_apply`, `eqOn_exp_smul_apply_Ici`, and `Matrix.toEuclideanCLM_exp` (`CslibFrontier.Foundations.Analysis.ODE.LinearFlow`).
- **Quantum registers, QFT, measurement, channels & gates**: `Cslib.Quantum.qft`, `Cslib.Quantum.onFirst`, `Cslib.Quantum.onSecond`, `Cslib.Quantum.ket`, `Cslib.Quantum.prodState`, `Cslib.Quantum.condState`, `Cslib.Quantum.postMeasure`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, and `Cslib.Quantum.Gate.cnotMatrix` (`CslibFrontier.Foundations.Quantum.*` and `CslibFrontier.Computability.Circuit.Quantum.GateMatrix`).
- **Spectral theory & matrix exponentials**: `Matrix.IsHermitian.spectral_theorem`, `Matrix.IsHermitian.eigenvectorBasis`, `Matrix.PosDef`, `Matrix.toEuclideanCLM`, and `Matrix.exp_*` (`Mathlib.Analysis.Matrix.*`, `Mathlib.Analysis.CStarAlgebra.Matrix`).

All declarations live in `namespace Papers.arxiv_2111_05646` and are exported via `Papers/arxiv_2111_05646.lean`.

## Module Structure and Source Mapping

| Module | Paper Section / Equations | Main Formalized Results |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 2–4, Apps. A–B | Core operators (`spectralOpNorm`, `exactSolution`, `normFactor`, `targetState`, `posDefUnitary`, `genUnitary`, `simADGate`, `krausE0`, `krausE1`, `dampingOp`, `genDampingOp`, `augmentedMatrix`). |
| `SpectralODE.lean` | Sections 2–3.1 (Eqs. 1–2) | Spectral operator-norm identities (`spectralOpNorm_eq_sup_abs_eigenvalues`, `spectralOpNorm_posDef_eq_sup_eigenvalues`), ODE existence & uniqueness (`exactSolution_isTrajectoryOn`, `eqOn_exactSolution_Ici`), spectral expansion (`exactSolution_eq_sum_eigenbasis`), target-state normalization & observable scaling (`norm_targetState`, `exactSolution_eq_scale_targetState`, `observable_expectation_scaling`), and asymptotic decay (`tendsto_normFactor_zero_of_eigenvalues_lt`). |
| `AmplitudeDamping.lean` | Section 3.2.3 (Fig. 2, Eqs. 5–6), Apps. A–B (Eqs. 11, 14) | Unitarity of `rotY`, `ctrlRotY`, `simADGate`, and `simADChainUnitary`; Kraus completeness (`kraus_completeness`), post-measurement conditioning (`simADGate_condState_zero`, `simADGate_postMeasure_zero`), reduced density-matrix channel (`simADGate_partialTraceLeft_eq_krausChannel`), and binary-weighted `l`-qubit damping operators (`tensorKrausE0_eq_dampingOp`, `tensorKrausE0_eq_genDampingOp`). |
| `QPE.lean` | Section 3.2.2 (Eq. 3), App. C | Explicit QPE unitary `qpeUnitary` with `l`-gate controlled-power factorization (`ctrlPowUnitary_eq_prod_ctrlPowBit`), exact eigenstate QPE amplitudes (`qpeUnitary_apply_eigenstate`, `qpeUnitary_apply_posDef`, `qpePhaseState_exact`), Parseval identity (`sum_norm_sq_qpeAmp`), closed-form Dirichlet kernel modulus (`norm_qpeAmp_eq_sin_div`), and Nielsen–Chuang tail bounds (`qpe_tail_prob_le_inv_two_mul`, `qpe_tail_prob_le_inv_two_mul_sub_one`). |
| `Algorithm.lean` | Section 3.2 (Fig. 1, Eqs. 4, 7), App. A | Full 3-register circuit `fullCircuitUnitary`, deferred measurement (`deferred_measurement_condState`, `fullCircuitUnitary_condState_zero`, `fullCircuitUnitary_successProb_eq`), exact spectral success probability (`norm_sq_dampedPhaseWork_eq_sum`), exact-phase correctness (`exact_phase_algorithm_correct`), rounding bound (`round_div_sub_le`), and `l → ∞` convergence (`tendsto_idealized_damping_error_zero`). |
| `GeneralizedHermitian.lean` | Appendix B (Fig. 4, Eqs. 12–14) | Arbitrary nonzero Hermitian extension: `genHamiltonian_isHermitian`, `genHamiltonian_rowSparsity_le` (`≤ s + 1`), `genUnitary_mem_unitaryGroup`, `genUnitary_toEuclideanCLM_eigenvectorBasis`, `genPhase_mem_Icc`, `genNearestIndex_no_wraparound`, `gen_exact_phase_algorithm_correct`, and `tendsto_gen_idealized_damping_error_zero`. |
| `ProbabilityBoost.lean` | Section 4 (Eq. 8), App. B | `2N × 2N` augmented matrix preserving Hermiticity, positive definiteness, and `‖Ã‖₂ = ‖A‖₂` (`spectralOpNorm_augmentedMatrix`), decoupled ODE flow (`exactSolution_augmentedMatrix`), `t`-independent lower bounds on both `γ̃(t)` (`normFactor_augmentedMatrix_ge_half`) and the exact unapproximated 3-register circuit success probability (`exactSuccessProb_augmented_posDef_ge_half`, `exactSuccessProb_augmented_gen_ge_half`), plus zero-sum observable invariance (`augmented_sum_eq_of_zero_sum`). |
| `ErrorAnalysis.lean` | Section 5 (Eqs. 9–10), App. C (Eqs. 15–18) | Total QPE simulated time (`totalSimulatedTime_eq`), `sim`-AD gate count (`simAD_twoQubit_gateCount`), exponential error propagation (`exp_diff_le_of_abs_sub_le`), `1 / log(1 + a e^{-bx}) =Θ e^{bx}/a` (`isTheta_inv_log_one_add_exp`), simple global bound & `t`-scaling lower bound (`simple_L_sufficient`, `simple_L_lower_bound_scaling_t`), polylogarithmic speedup (`polylog_complexity_speedup`), exact Hilbert-space Parseval circuit error (`circuit_error_sq_eq_parseval`), and repaired end-to-end phase-register bounds (`phase_register_size_end_to_end_posDef`, `phase_register_size_end_to_end_generalized`). |
| `FormalizationNotes.lean` | Apps. A & C | Compiling standard-Lean-axioms counterexample witnesses for the four source-level discrepancies noted below, plus concrete non-diagonal `2 × 2` intended-domain instantiations (`witness_posDef_nonDiagonal_exact_phase`, `witness_negDef_nonDiagonal_generalized`). |

## Formalization Notes

During formalization of `arXiv:2111.05646`, four localized algebraic and boundary discrepancies were found in Appendices A and C of `main.tex`. None affects the main algorithm or its asymptotic complexity conclusions (Sections 2–5 and Appendix B hold unconditionally); each discrepancy is documented with a compiling counterexample in `FormalizationNotes.lean` and paired with its sharp repaired theorem:

1. **Missing square root in Appendix A post-measurement normalization (`main.tex:370`, `arXiv:2111.05646`).**
   In prose, Appendix A writes the post-selected state after measuring `|0⟩^{⊗ l}` as $G_0|\psi_2\rangle / \langle\psi_2|G_0^\dagger G_0|\psi_2\rangle$, omitting the square root present in Section 3.2.3 (`main.tex:239`) and Eq. 7 (`main.tex:254`). Whenever $0 < \|G_0|\psi_2\rangle\| < 1$, dividing by $\|G_0|\psi_2\rangle\|^2$ yields a vector of norm $1/\|G_0|\psi_2\rangle\| > 1$.
   - *Counterexample*: `Papers.arxiv_2111_05646.counterexample_appendixA_missing_sqrt` (for `simADGate (π / 2)` on `|0⟩ ⊗ |1⟩`, the resulting norm is `√2 ≠ 1`).
   - *Repair*: `Papers.arxiv_2111_05646.simADGate_postMeasure_zero` and `Papers.arxiv_2111_05646.exact_phase_algorithm_correct` normalize by `√(‖G₀|ψ₂⟩‖²) = ‖G₀|ψ₂⟩‖`.

2. **Linear vs. squared QPE amplitudes in Appendix C error splitting (`main.tex:481–493`, `arXiv:2111.05646`).**
   Appendix C defines $\|\epsilon_{\mathrm{QPE}}\|^2 = \big(\sum_{|j|>p} |\alpha_{j|i}| e^{b_{j|i} t}\big)^2$ with linear amplitude weights and bounds it on line 493 by $\big(\sum_{|j|>p} |\alpha_{j|i}|^2\big) e^{2\|A\|t}$, reversing the inequality $(\sum c_j)^2 \ge \sum c_j^2$ whenever two or more tail amplitudes are nonzero (and line 481 omits the factor of $2$ in $|u+v|^2 \le 2(|u|^2+|v|^2)$).
   - *Counterexample*: `Papers.arxiv_2111_05646.counterexample_appendixC_linear_vs_sq_qpe_tail` at $l = 3$ ($L = 8$), $\phi = 1/32$, $p = 1$, $t = 0$.
   - *Repair*: Evaluating the exact Hilbert-space error of the unapproximated circuit via unitarity of $U_{\mathrm{QPE}}$ and Parseval (`Papers.arxiv_2111_05646.circuit_error_sq_eq_parseval`) yields $\sum_i |\tilde c_i|^2 \sum_j |\beta_{i;j}|^2 (e^{b_j t} - e^{a_i t})^2$, where the squared weights $|\beta_{i;j}|^2$ split into an exact equality `Papers.arxiv_2111_05646.mode_error_sq_split` and satisfy `Papers.arxiv_2111_05646.qpe_tail_error_sq_le` directly.

3. **Intermediate Appendix C precision-error steps (`main.tex:504, 517, 520, 524`, `arXiv:2111.05646`).**
   Four minor slips occur in the intermediate algebra of Appendix C: (i) line 504 prints $l \le \log_2(\cdots)$ instead of $l \ge \log_2(\cdots)$; (ii) line 517 asserts $|e^{b_{j|i}t} - e^{a_i t}|^2 \le |e^{b_{-p|i}t} - e^{a_i t}|^2$ for all $|j| \le p$, which fails at $j = +p$ when $a_i > b_{0|i}$; (iii) line 520 omits the factor of $2$ in $(u + v)^2 \le 2(u^2 + v^2)$; and (iv) line 524 drops the $\|A\|t$ factor from the exponent in $e^{p/L} - 1$ instead of $e^{\|A\|t p/L} - 1$.
   - *Counterexamples*: `Papers.arxiv_2111_05646.counterexample_appendixC_precision_endpoint` ($L = 10, p = 1, \|A\| = 1, t = 1, a_i = 0.54, d_i = 5$) and `Papers.arxiv_2111_05646.counterexample_appendixC_missing_At_factor` ($\|A\| = 2, t = 1, p = 1, L = 2$).
   - *Repairs*: `Papers.arxiv_2111_05646.qpe_register_size_sufficient`, `Papers.arxiv_2111_05646.precision_error_sq_le`, and `Papers.arxiv_2111_05646.precision_error_split_le`, preserving the logarithmic register scaling $l = \mathcal{O}(\|A\|t + \log(\|x_0\|/\epsilon) + \cdots)$ since $\log(\|A\|t)$ is absorbed into $\mathcal{O}(\|A\|t)$.

4. **Symmetric upper spectral gap required against modular wraparound at $0$ (`main.tex:538` and Eq. 18, `arXiv:2111.05646`).**
   In the positive-definite phase encoding $\phi_i = 1 - a_i/\|A\| \in [0, 1)$, guarding only $P < a_1/\|A\| = 1/\kappa$ prevents core QPE indices $d_i + j$ ($|j| \le p$) from wrapping past $L$ into $0$, but does not prevent eigenvalues $a_i$ very close to $\|A\|$ (with $0 < \phi_i \ll 1/L$) from wrapping past $0$ into $m = L - 1$, where $G_0$ applies near-maximal damping $e^{-\|A\|(L-1)t/L}$ instead of $1$.
   - *Counterexample*: `Papers.arxiv_2111_05646.counterexample_appendixC_upper_gap_wraparound` shows that for every $l \ge 2$ and $t > 0$, $A = \mathrm{diag}(1, 1 - \frac{1}{2L})$ is positive definite with $\|A\|_2 = 1$ and $\kappa \le 2$, yet the exact 3-register circuit error on $x_0 = |1\rangle$ is at least $\frac{2}{3\pi}\big(e^{(1 - 1/(2L))t} - e^{t/L}\big)$.
   - *Repair*: Including both the lower spectral ratio $\delta_{\mathrm{lo}} \le a_i/\|A\|$ ($= 1/\kappa$) and the upper relative spectral gap $\delta_{\mathrm{hi}} \le 1 - a_i/\|A\|$ over sub-maximal eigenvalues $a_i < \|A\|$ (noting that modes with $a_i = \|A\|$ have exact phase $0$ and incur zero error) yields the unconditional end-to-end bound `Papers.arxiv_2111_05646.phase_register_size_end_to_end_posDef`, as well as the analogous bound `Papers.arxiv_2111_05646.phase_register_size_end_to_end_generalized` for Appendix B's generalized Hermitian circuit (where both endpoints $\pm\|A\|$ incur zero error).
