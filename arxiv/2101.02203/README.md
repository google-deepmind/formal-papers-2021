# Translation of Quantum Circuits into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems (`arXiv:2101.02203`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Giuseppe Corrente, *Translation of Quantum Circuits into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems* (`arXiv:2101.02203v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Translation of Quantum Circuits into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems*
- **Author(s)**: Giuseppe Corrente
- **Copyright**: Copyright © 2021 Giuseppe Corrente (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02203v1 (`arXiv:2101.02203v1`); DOI: https://doi.org/10.32604/jqc.2020.014586
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2101_02203` and are re-exported by `Papers/arxiv_2101_02203.lean`:

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2101_02203/DeutschCircuit.lean` | Sections 3–5 (Figs. 1–4, Eqs. 1–4) | `IsConstant`, `IsBalanced`, `bool_fun_cases`, `classical_deutsch_complexity`, `classical_deutschJozsa_complexity`, `oracleGate`, `oracleGate_eval_ket`, `oracleGate_eval_twice`, `oracleGate_matrix_mul_self`, `oneStepCircuit`, `oneStepCircuit_run`, `oneStepCircuit_bottom_measureProb`, `hadamardLayer`, `hadamardLayer_top_eq_hadamardTransform`, `deutschCircuit`, `deutschCircuit_stage1`, `deutschCircuit_stage2`, `deutschCircuit_stage2_cases`, `deutschCircuit_run`, `deutschCircuit_measure_top`, `deutschJozsaCircuit`, `deutschJozsaCircuit_topZeroProb`, `deutschJozsaCircuit_topZeroProb_of_isConstant`, `deutschJozsaCircuit_topZeroProb_of_isBalanced`, `deutschJozsaCircuit_topZeroProb_eq_upstream` |
| `Papers/arxiv_2101_02203/QTM.lean` | Section 6 (QTM model, Eq. 5) | `HeadMove`, `QTM`, `Cfg`, `normSq`, `QTM.stepCfg`, `QTM.transitionAmp`, `QTM.step`, `QTM.runSteps`, `QTM.runFromBlank`, `QTM.SatisfiesNormalization`, `QTM.IsStationaryUnitary`, `QTM.ofStationaryUnitary`, `QTM.isStationaryUnitary_satisfiesNormalization`, `QTM.isStationaryUnitary_step_bijective`, `QTM.isStationaryUnitary_normSq_step`, `QTM.runFromBlank_eq_singleCellEmb`, `QTM.ofDeterministic`, `QTM.ofDeterministic_stepCfg` |
| `Papers/arxiv_2101_02203/DeutschQTM.lean` | Section 6 (Rules 6–18, 7a–18d) | `QTMState`, `stageShiftPerm`, `stageBlockDiag`, `threeStageUnitary`, `threeStageQTM`, `threeStageQTM_run1`–`threeStageQTM_run4`, `threeStageQTM_run4_isFinal`, `deutschQTM`, `deutschQTM_isStationaryUnitary`, `deutschQTM_satisfiesNormalization`, `deutschQTM_rule6`, `deutschQTM_rules7_to_10`, `deutschQTM_rules11_to_14`, `deutschQTM_rules15_to_18`, `deutschQTM_superposition_equivalences_7_to_10`, `deutschQTM_superposition_equivalences_15_to_18`, `deutschQTM_simulates_deutschCircuit`, `deutschQTM_solves_deutsch` |
| `Papers/arxiv_2101_02203/DeutschJozsaQTM.lean` | Section 7 (Rules 19–32, induction, oracle role) | `deutschJozsaQTM`, `deutschJozsaQTM_isStationaryUnitary`, `deutschJozsaQTM_satisfiesNormalization`, `deutschJozsaQTM_rule19`, `deutschJozsaQTM_rules20_21`, `deutschJozsaQTM_rules22_23`, `deutschJozsaQTM_rules24_25`, `deutschJozsaQTM_one_eq_deutschQTM`, `hadamard_single_qubit`, `hadamardLayer_tensor_factorization`, `deutschJozsaQTM_rules27_28_of_20_21`, `deutschJozsaQTM_rules31_32_of_24_25`, `deutschJozsaQTM_step1`–`deutschJozsaQTM_step3`, `deutschJozsaQTM_oracle_classical`, `deutschJozsaQTM_simulates_circuit`, `deutschJozsaQTM_topZeroProb`, `deutschJozsaQTM_solves_deutschJozsa`, `deutschJozsaQTM_circuit_classical_separation`, `firstBitFun`, `isBalanced_firstBitFun`, `witness_deutschJozsa_m2`, `witness_deutschJozsa_m3` |

## Upstream Libraries Reused

This formalization builds directly on canonical `Cslib`, `CslibFrontier`, and `Mathlib` carriers:

- **Quantum circuits and gates (`CslibFrontier`):** `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.run`, `Cslib.Quantum.unitaryEquiv`, and `Cslib.Quantum.xorQuery` (for the coherent XOR oracle gate `U_f`).
- **Quantum states, Hadamard transform, and measurement (`CslibFrontier`):** `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.hadamardTransform`, and `Cslib.Quantum.regProb_run_bernsteinVazirani_zero` / `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal`.
- **Boolean functions and classical query complexity (`CslibFrontier`):** `Cslib.BitString.IsBalanced`, `Cslib.BitString.signVal`, `Cslib.QueryComplexity.SolvesDeutschJozsa`, and `Cslib.QueryComplexity.isLeast_complexity_solvesDeutschJozsa`.
- **Bi-infinite Turing machine tapes (`Cslib`):** `Cslib.Turing.BiTape` and `Cslib.Turing.StackTape` for QTM configurations and head movement (`BiTape.write`, `BiTape.optionMove`).
- **Linear algebra and unitary matrices (`Mathlib`):** `Matrix.unitaryGroup`, `Equiv.Perm.permMatrix`, `EuclideanSpace`, and `Finsupp.linearCombination`.

## Formalization Notes

- **Parameter indexing between Sections 5 and 7:** Section 5 uses `n` for the number of input bits (`f : {0, 1}^n → {0, 1}` on `n + 1` qubits), whereas Section 7 uses `n` for the total tape-symbol bitwidth (`n = 2` for Deutsch, with `f` acting on `n - 1` input bits). The Lean formalization uniformly indexes by `m : ℕ` for the number of input bits (`f : (Fin m → Bool) → Bool`) on `m + 1` qubits (`Fin (m + 1) → Bool`), so Deutsch corresponds to `m = 1` (`n = 2` qubits).
- **Rule (13) output symbol:** In the source text (`Section 6`, Eq. 13), the written symbol is printed as `f(1)` rather than `1 f(1)`, omitting the unchanged top qubit `1`. Following Eq. (1) (`U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩`), Rule (14), and Rule (22'), `deutschQTM_rules11_to_14` uses the intended 2-bit tape symbol `1 f(1)`.
- **Unitary completion of QTM transition rules:** Sections 6 and 7 list only the active transitions reachable from the blank-tape initial configuration `(Φ₀, □)` prior to halting in `Φ₃` (Eqs. 6–18 and 19–25). To satisfy Section 6's global unitarity requirement and Equation (5) normalization on every configuration, `threeStageUnitary` completes the partial isometry to an explicit unitary matrix `P_π * D ∈ Matrix.unitaryGroup (QTMState × Option (Fin (m + 1) → Bool)) ℂ` on the unreachable and post-halting configurations, agreeing identically with all specified rules on every reachable transition.
- **Section 4 one-step evaluation readout:** After `U_f (H ⊗ I) |0, 0⟩ = (|0, f(0)⟩ + |1, f(1)⟩) / √2` (Figure 3), each computational basis branch has squared amplitude `1/2`; `oneStepCircuit_bottom_measureProb` records the exact marginal probability `(if f false = b then 1/2 else 0) + (if f true = b then 1/2 else 0)` of measuring `b` on the bottom qubit (which is `1/2` for each outcome when `f` is balanced, and `1` for `f false` when `f` is constant).
