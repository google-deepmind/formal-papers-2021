# Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries (`arXiv:2105.06230`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shengbin Wang, Zhimin Wang, Guolong Cui, Shangshang Shi, Ruimin Shang,
Lixin Fan, Wendong Li, Zhiqiang Wei, and Yongjian Gu, *"Fast Black-Box Quantum State Preparation
Based on Linear Combination of Unitaries"* (`arXiv:2105.06230`).

## Source & Attribution

- **Title**: *Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries*
- **Author(s)**: Shengbin Wang, Zhimin Wang, Guolong Cui, Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu
- **Copyright**: Copyright © 2021 Shengbin Wang, Zhimin Wang, Guolong Cui, Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06230 (`arXiv:2105.06230v1`); DOI: https://doi.org/10.1007/s11128-021-03203-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, quantum circuit constructions, state-evolution
identities, gate/qubit complexity analyses, truncation-error bounds, and exact theoretical
demonstration probabilities in `arXiv:2105.06230`:

- **Section 2 (Standard-LCU algorithm & Appendix A)**: general LCU transduction (Eq. 3),
  Fermat-product factorization of the $m$-qubit Control state $|\psi_A\rangle$ into $m$ parallel
  $R_y$ gates (Eqs. A1–A3), full Standard-LCU circuit evolution (Fig. 1, Eq. 4), strict
  single-shot success-probability boost from $a = (2^n - 1)/2^n < 1$, post-measurement Data
  uncomputation via $U_o$, and $O(a\sqrt{d}/\|\vec{x}\|_2)$ amplitude amplification.
- **Section 3 (Modified-LCU algorithm)**: one-hot Control state preparation via $X_0$ followed by
  $n$ controlled-Hadamard + CNOT pairs (Eq. 5), the exact 1-CNOT decomposition
  $CH = R_y(-\pi/4) \circ \mathrm{CNOT} \circ R_y(\pi/4)$, the Section 3 remark on preparing
  arbitrary nonnegative one-hot superpositions via controlled-$R_y$ cascades, Fig. 2 transduction
  circuit evolution (Eq. 6), post-measurement Data uncomputation, and
  $O(\sqrt{d}/\|\vec{x}\|_2)$ amplitude amplification.
- **Section 4 (Complexity analysis, Tables 1–2)**: explicit binary-tree unary-iteration circuit
  implementing the Standard-LCU selector with $3n - 4$ Toffoli gates ($n$ leaf Toffolis plus
  $n - 2$ compute/uncompute pairs) and $n - 2$ CNOT gates using $m - 1$ clean ancillas; direct
  gate counts for Modified-LCU ($n$ Toffoli gates, $4n$ CNOT gates, $n + 2$ additional qubits);
  and an explicit Nielsen–Chuang V-chain $k$-controlled NOT decomposition ($2k - 3$ Toffoli gates,
  $k - 2$ clean ancillas) verifying all Table 2 oracle ($O_f$) and diffusion ($O_0$) reflection
  costs for both algorithms.
- **Section 5 (Demonstration)**: exact formal verification of the state
  $|\varphi\rangle = 5^{-1/2}(|0\rangle + 2|1\rangle)$ ($d = 2, n = 2$) with exact 1-round
  amplified success probabilities $1445/1458 \approx 99.11\%$ (Standard-LCU) and
  $1805/2048 \approx 88.13\%$ (Modified-LCU). *(Empirical shot-averaged measurements obtained on
  the IBM `ibmq_qasm_simulator` cloud service — `99.01%` and `88.04%` across 10 runs of 8192
  shots — are empirical simulator runs outside the scope of mathematical proof.)*
- **Appendix B (Rotation-angle truncation error, Eqs. B1–B6)**: monotonicity (Eq. B2), individual
  bounds for $|0\rangle$ (Eq. B3) and $|2^m - 1\rangle$ (Eq. B4), a uniform 1-Lipschitz error
  bound over all $2^m$ basis states, exact geometric-series summation (Eq. B6), and a rigorous
  proof without heuristic approximations that $k \ge n + 5 + \lceil\log_2 m\rceil$ bits of
  rotation-angle precision guarantee transduction error strictly less than $2^{-n}$ on the actual
  truncated circuit.

All quantum circuits, states, and measurement probabilities are built on canonical `Cslib.Quantum`
and `CslibFrontier` carriers (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `ket`, `measureProb`,
`prodState`, `condState`, `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`,
`Gate.controlled`, `Circuit.mapWires`, `Cslib.BitString.equivFin`).

## Module & Theorem Map

| Module | Paper Section / Results | Key Declarations (`Papers.arxiv_2105_06230.*`) |
| --- | --- | --- |
| `Defs.lean` | Preliminaries, Eqs. (1)–(2), elementary gates, 1-CNOT `CH` decomposition | `binaryValue`, `lcuNormConst`, `targetState`, `dataOracle`, `dataOracle_apply_uniform`, `dataOracle_mul_self`, `ryGate`, `chDecompCircuit`, `matrix_chDecompCircuit`, `mcnotGate`, `toffoliCount`, `cnotCount` |
| `LCU.lean` | General LCU (Eq. 3), Amplitude Amplification | `lcuSelect`, `lcuUnitary`, `lcuOperator`, `lcu_action`, `lcu_success_prob`, `lcu_postMeasure`, `ampAmpIter`, `ampAmp_iterate`, `ampAmp_success_prob`, `ampAmp_one_round_prob`, `ampAmp_optimal_rounds` |
| `StandardLCU.lean` | Section 2, Fig. 1, Eq. (4), Appendix A Eqs. (A1)–(A3) | `fermat_prod_two`, `sqrt_lcuNormConst_inv_factorization`, `prodAmplitude_stdAngle`, `run_stdPrepareCircuit`, `eval_stdTransduceCircuitWith_flag_apply`, `eval_stdTransduceCircuit_flag_apply`, `stdLCU_state_evolution`, `stdLCU_success_prob`, `stdLCU_success_prob_boost`, `stdLCU_postMeasure_uncompute`, `stdLCU_ampAmp` |
| `ModifiedLCU.lean` | Section 3, Fig. 2, Eqs. (5)–(6), controlled-$R_y$ remark | `modPrepareCircuit`, `modPrepareCircuitDecomp`, `matrix_modPrepareCircuitDecomp`, `run_modPrepareCircuit`, `exists_genOneHotPrepareCircuit`, `modTransduceCircuit`, `modTransduceCircuitDecomp`, `matrix_modTransduceCircuitDecomp`, `eval_modTransduceCircuit_flag_apply`, `modLCU_state_evolution`, `modLCU_success_prob`, `modLCU_postMeasure_uncompute`, `modLCU_ampAmp` |
| `TruncationError.lean` | Appendix B Eqs. (B1)–(B6), precision theorem | `trunc_cos_sin_mono`, `uniform_basis_amplitude_error_lt`, `error_zero_basis_bound`, `error_all_ones_basis_bound`, `counterexample_max_error_not_zero_basis`, `counterexample_max_error_witness`, `sum_inv_sqrt_two_pow`, `stdLCU_sq_amplitude_error_lt`, `stdLCU_precision_theorem` |
| `Complexity.lean` | Sections 4–5, Tables 1–2, demonstration & witnesses | `unarySelectCircuit`, `eval_unarySelectCircuit_ket`, `toffoliCount_unarySelectCircuit`, `cnotCount_unarySelectCircuit`, `gateCounts_unaryTransduceCircuit`, `unarySelectCircuit_logical_and_partition`, `stdLCU_additional_qubits_table1_discrepancy`, `stdLCU_no_zero_ancilla_degree_three`, `table1_modLCU_complexity`, `mcnotVChain`, `eval_mcnotVChain_ket`, `gateCounts_mcnotVChain`, `table2_stdLCU_reflection_costs`, `table2_modLCU_reflection_costs`, `targetState_demoBits`, `demo_stdLCU_probs`, `demo_modLCU_probs`, `joint_nonVacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2105.06230`, two minor mathematical discrepancies in intermediate
bookkeeping/steps were identified; in both cases the main algorithmic results remain valid, and
both the counterexample/obstruction and the sharpened statement are formally proved:

1. **Additional-qubit count of Standard-LCU (Table 1, `paper.md:121`, Abstract & Section 6; Table 2, `paper.md:134`)**:
   - Table 1 reports $2\log_2(n) - 1$ additional qubits for Standard-LCU amplitude transduction
     and Table 2 reports $n$ extra ancillas for amplitude-amplification reflections.
   - However, Fig. 1 uses $m = \log_2 n$ Control qubits plus $1$ Flag qubit, and the Section 4
     unary-iteration decomposition (`paper.md:104`) uses $m - 1$ clean ancilla qubits, totaling
     $m + 1 + (m - 1) = 2m = 2\log_2(n)$ additional qubits beyond the $n$ Data qubits. In
     particular, at $m = 1$ ($n = 2$), $2\log_2(n) - 1 = 1 < 2 = \text{Control (1)} + \text{Flag (1)}$.
     Furthermore, at $m = 2$ ($n = 4$), we prove in
     `Papers.arxiv_2105_06230.stdLCU_no_zero_ancilla_degree_three` that with $0$ ancillas
     ($2m - 1 = 3$ additional qubits) no circuit of read-only $\{X, \mathrm{CNOT}, \mathrm{Toffoli}\}$
     gates targeting Flag can realize `stdSelectCircuit 4 2`, because any such circuit has
     $\mathbb{F}_2$-degree at most $2$ whereas the selector $\mathrm{Data}[\mathrm{val}(\mathrm{Control})]$
     has degree $3$.
   - Reusing the $m - 1$ transduction ancillas in the Table 2 diffusion reflection ($k = n + m$,
     which needs $n + m - 2$ ancillas total) requires $(n + m - 2) - (m - 1) = n - 1$ extra
     ancillas rather than $n$, so the combined qubit overhead $2m + (n - 1) = (2m - 1) + n = n + 2m - 1$
     is unchanged (`Papers.arxiv_2105_06230.stdLCU_additional_qubits_table1_discrepancy` and
     `Papers.arxiv_2105_06230.table2_stdLCU_reflection_costs`).

2. **Intermediate basis-state maximum-error step in Appendix B (`paper.md:212`, `paper.md:252`)**:
   - Appendix B argues that because $\cos\theta'_i > \cos\theta_i$ and $\sin\theta'_i < \sin\theta_i$,
     the maximum per-basis amplitude error in $|\psi_A\rangle$ occurs at $|0\rangle$ (comparing
     Eq. B3 against Eq. B4) and uses $\varepsilon_{|0\rangle}$ as an upper bound for every basis
     state's amplitude error.
   - That intermediate claim is false as stated: for $m = 1$, we prove in
     `Papers.arxiv_2105_06230.counterexample_max_error_not_zero_basis` (with concrete witness
     $\omega'_0 = 1/8$ in `Papers.arxiv_2105_06230.counterexample_max_error_witness`) that
     $\varepsilon_{|1\rangle} > \varepsilon_{|0\rangle}$ strictly for every $0 \le \omega'_0 < \omega_0$,
     since $\sin\theta_0 - \sin\theta'_0 = 2\sin\frac{\theta_0 - \theta'_0}{2}\cos\frac{\theta_0 + \theta'_0}{2}
     > 2\sin\frac{\theta_0 - \theta'_0}{2}\sin\frac{\theta_0 + \theta'_0}{2} = \cos\theta'_0 - \cos\theta_0$
     on $(0, \pi/4)$.
   - Nevertheless, the upper bound itself (`2^{2 + ⌈log₂ m⌉ - k}`) holds **uniformly** for every
     basis state $|b\rangle$ ($b \in \{0, 1\}^m$) by 1-Lipschitz product telescoping
     (`Papers.arxiv_2105_06230.uniform_basis_amplitude_error_lt`), and the final Appendix B
     precision theorem (`k ≥ n + 5 + ⌈log₂ m⌉` guarantees transduction error `< 2^{-n}`) is proved
     rigorously without approximation in `Papers.arxiv_2105_06230.stdLCU_precision_theorem`.
