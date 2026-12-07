# Importance of Diagonal Gates in Tensor Network Simulations (`arXiv:2106.15740`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Importance of Diagonal Gates in Tensor Network Simulations*
- **Author(s)**: Danylo Lykov, Yuri Alexeev
- **Copyright**: Copyright © 2021 Danylo Lykov, Yuri Alexeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15740 (`arXiv:2106.15740v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical foundations, quantum circuit identities, tensor network contraction model, and diagonal gate simplification theorems from Sections 2, 3, and 4 of `arXiv:2106.15740` on top of canonical `Mathlib` and `CslibFrontier` (`Cslib.Quantum` and `Cslib.Circuits.Frontier`) carriers:

* [`Papers/arxiv_2106_15740.lean`](Papers/arxiv_2106_15740/): Umbrella re-export module for `Papers.arxiv_2106_15740`.
* [`QAOAGates.lean`](Papers/arxiv_2106_15740/QAOAGates.lean): Pauli rotation and fractional power matrices (`rzMatrix`, `rxMatrix`, `zPowMatrix`, `xPowMatrix`, `zzMatrix`), Hadamard conjugation (`H Z^t H = X^t` and `H R_z(θ) H = R_x(θ)`), CNOT conjugation identities, and circuit equivalence Eq. `(4)` (`eq:zz_gates_circ`) both on 2 qubits and embedded in arbitrary `n`-qubit circuits.
* [`QAOAAnsatz.lean`](Papers/arxiv_2106_15740/QAOAAnsatz.lean): Multi-qubit Pauli operators, MaxCut cost Hamiltonian `maxCutHamiltonian`, computational basis eigenstates (`maxCutHamiltonian_ket`), Hadamard state preparation (`eval_hadamardCodes_eq_ketPlus`), QAOA ansatz Eq. `(1)` (`qaoaAnsatz`), commuting-product factorization Eq. `(2)` (`qaoaCost_eq_phase_prod`, `qaoaAnsatz_eq_phase_prod`), expectation decomposition, and backward causal lightcone cancellation (`expectation_lightconeCircuit_eq`).
* [`TensorNetworks.lean`](Papers/arxiv_2106_15740/TensorNetworks.lean): Product states, placed-gate index contraction (`placedGate_eval_apply`), hypergraph tensor networks (`HyperTensorNetwork`) linked to `Cslib.Circuits.Frontier.TensorNetwork`, sequential bucket elimination (`HyperTensorNetwork.contraction_contractIndex`), diagonal 2-index (`HyperTensorNetwork.contraction_elimDiagPair`) and 4-index (`HyperTensorNetwork.contraction_elimDiagTwoQubit`) gate elimination, `ZZ(γ)` diagonalization Eq. `(7)` (`zzMatrix_eq_diagonal`), 4-index-to-2-index reduction (`zzMatrix_fourIndex_eq`), circuit amplitude compilation (`contraction_circuitToHyperTensorNetwork`), end-to-end 2-qubit QAOA amplitude preservation (`qaoa_twoQubit_zz_diagonal_amplitude_eq`), and a joint non-vacuity witness (`nonvacuity_qaoa_circuit_and_tensor_network`).

Section 5 (`sec:results`) reports empirical runtime and flop benchmarks from the QTensor simulator on random 3-regular MaxCut instances rather than mathematical theorems and is intentionally outside the formalization scope. All code is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Declaration Mapping

| Paper Reference (`main.tex`) | Mathematical Content | Formalized Lean Declaration |
| :--- | :--- | :--- |
| §2 (`eq:qaoa1`, `main.tex:153–171`) | MaxCut Hamiltonian, eigenstates, `|γ, β⟩_p` ansatz | `Papers.arxiv_2106_15740.maxCutHamiltonian_ket`, `eval_hadamardCodes_eq_ketPlus`, `qaoaAnsatz` |
| §2 (`main.tex:175`, Eq. `(2)`) | Commuting-product factorization of `U_B`, `U_C`, `|γ, β⟩_p` | `Papers.arxiv_2106_15740.qaoaMixer_eq_prod`, `qaoaCost_eq_phase_prod`, `qaoaAnsatz_eq_phase_prod` |
| §2 (`main.tex:186–190`) | Energy sum decomposition & backward causal lightcone pruning | `Papers.arxiv_2106_15740.expectation_maxCut_eq_sum`, `expectation_lightconeCircuit_eq`, `supportsOn_edgeCutTerm` |
| §3.1 (`main.tex:224–242`) | Product states & single-gate index contraction | `Papers.arxiv_2106_15740.productState`, `placedGate_eval_apply`, `placedPauliX0_twoQubit_apply` |
| §3.2 (`eq:tn`, `main.tex:254–276`) | Hypergraph tensor network contraction & bucket elimination | `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction`, `HyperTensorNetwork.contraction_ofFrontierNetwork`, `HyperTensorNetwork.contraction_contractIndex` |
| §4.1 (`eq:zz_gates_circ`, `main.tex:296–315`) | Hadamard & CNOT conjugation, Eq. `(4)` gate-merging equivalence | `Papers.arxiv_2106_15740.hadamardMatrix_conj_rzMatrix`, `cnotMatrix_conj_rz_neg_eq_zz`, `eq4_twoQubitCircuit_eval`, `eq4_placedCircuit_eval` |
| §4.2 (`sec:diagonal_gates`, `eq:example`, `main.tex:330–352`) | Diagonal 2-index tensor elimination & two-gate matrix example | `Papers.arxiv_2106_15740.HyperTensorNetwork.twoGate_diag_mulVec`, `HyperTensorNetwork.pathWeight_eq_zero_of_diag_ne`, `HyperTensorNetwork.contraction_elimDiagPair` |
| §4.2 (Eq. `(7)`, `main.tex:360–375`) | `ZZ(γ)` diagonal form and 4-index-to-2-index gate elimination | `Papers.arxiv_2106_15740.zzMatrix_eq_diagonal`, `zzMatrix_fourIndex_eq`, `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction_elimDiagTwoQubit` |
| §4.2–4.3 (`main.tex:370–442`) | Closed circuit tensor network compilation & reduced QAOA amplitude | `Papers.arxiv_2106_15740.contraction_circuitToHyperTensorNetwork`, `qaoa_twoQubit_zz_diagonal_amplitude_eq`, `nonvacuity_qaoa_circuit_and_tensor_network` |

## Formalization Notes

During formalization of the compiled preprint (`arXiv:2106.15740`), three minor notation and prose discrepancies were reconciled as follows:

1. **QAOA cost factorization and ordering in Eq. `(2)` (`main.tex:168`, `main.tex:175` in `arXiv:2106.15740`)**: Eq. `(1)` defines $U_C(\gamma) = \exp(-i(\gamma/2)\sum_{(i,j)\in E}(I - Z_i Z_j))$, which factors into edge gates $\exp(i(\gamma/2) Z_i Z_j)$ with global phase $\exp(-i(\gamma/2)|E|)$, whereas Eq. `(2)` omits the factor $1/2$ in the exponent ($e^{i\gamma_q Z_i Z_j}$) and writes both the cost and mixer factors inside a single product $\prod_{ij\in E, k\in V}$ even though $e^{i\gamma Z_i Z_j}$ and $e^{-i\beta X_k}$ do not commute when $k \in \{i, j\}$. The formalization retains the exact half-angle and ordered layer structure in `Papers.arxiv_2106_15740.qaoaCost_eq_phase_prod` and `Papers.arxiv_2106_15740.qaoaAnsatz_eq_phase_prod`, alongside witness theorems `Papers.arxiv_2106_15740.eq2_unrescaled_counterexample` and `Papers.arxiv_2106_15740.zz_mixer_noncommuting_witness`.
2. **Gate parameter conventions in Eq. `(4)` and Eq. `(5)` (`main.tex:296–315` in `arXiv:2106.15740`)**: Using the standard rotation definition $R_z(\theta) = \exp(-i(\theta/2) Z)$ and $H R_z(2\beta) H = R_x(2\beta)$, the `ZZ(γ) = \exp(i\gamma Z \otimes Z)` gate in Eq. `(7)` equals $\mathrm{CNOT}(I \otimes R_z(-2\gamma))\mathrm{CNOT}$ (`Papers.arxiv_2106_15740.cnotMatrix_conj_rz_neg_eq_zz`, used in `eq4_twoQubitCircuit_matrix_eq`). We also record the opposite-sign rotation identity `Papers.arxiv_2106_15740.cnotMatrix_conj_rz_eq_zz_neg` and the fractional-power identity $Z^{2\gamma} = \mathrm{diag}(1, e^{2i\pi\gamma})$ giving $e^{i\pi\gamma}\mathrm{ZZ}(-\pi\gamma)$ in `Papers.arxiv_2106_15740.cnotMatrix_conj_zPow_eq`.
3. **Kronecker-delta prose slip in diagonal elimination (`main.tex:333–335` in `arXiv:2106.15740`)**: The prose states that assignments in which the diagonal tensor indices *"match"* yield zero product weight, whereas $W^{i_0}_{lm} = \alpha_l \delta_{lm}$ and the succeeding sentence indicate assignments where they *"differ"* ($l \neq m$). The formal theorem `Papers.arxiv_2106_15740.HyperTensorNetwork.pathWeight_eq_zero_of_diag_ne` proves vanishing for $y_l \neq y_m$, and `Papers.arxiv_2106_15740.HyperTensorNetwork.diag_prose_match_counterexample` constructs an explicit non-zero matching assignment.
