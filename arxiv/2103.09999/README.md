# Lower Bound for the $T$ Count via Unitary Stabilizer Nullity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jiaqing Jiang and Xin Wang, *"Lower bound for the T count via unitary stabilizer nullity"*, `arXiv:2103.09999v2` (*Physical Review Applied* 19(3), 034052, 2023), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lower bound for the T count via unitary stabilizer nullity*
- **Author(s)**: Jiaqing Jiang, Xin Wang
- **Copyright**: Copyright © 2021 Jiaqing Jiang, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09999 (`arXiv:2103.09999v2`); DOI: https://doi.org/10.1103/PhysRevApplied.19.034052; Physical Review Applied 19 (3), 034052, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, corollary, and theorem in `arXiv:2103.09999v2` (`final-version-0202.tex`, Sections 2–4 and Appendices A–D) is formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2103_09999`, built on the multi-qubit quantum gate, Pauli group, Clifford stabilizer, and gate-synthesis library in `PaperLib.LinearAlgebra.QuantumInformation.{QubitGates,QuantumState,ProjectivePauli,CliffordStabilizer,GateSynthesis}` (`namespace PaperLib.QuantumInformation`, reusing `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Gate.hadamardMatrix`, and `Cslib.Tensor.piKronecker`).

In particular:
- Proposition `` in Appendix B.3 is proved under standard Lean axioms by combining an explicit $4$-$|T\rangle$ adaptive magic-state gadget showing $w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|\mathrm{Toffoli}^\dagger) \le 4$ on all $3$-qubit stabilizer states with a symplectic-centralizer and $2 \times 2$ coset-block determinant lower bound showing $t(\mathrm{Toffoli}) \ge 5$ (alongside a $7$-$T$ synthesis upper bound $t(\mathrm{Toffoli}) \le 7$).
- Definition `` and Theorem `` in Appendix B.4 are proved under standard Lean axioms via the exact magic-state extent identity $\xi(|T\rangle) = 4 - 2\sqrt{2}$ and the two-term Clifford operator decomposition $T^{(j)} = c_1 I + c_2 S^{(j)}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2103.09999v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2.1 (Notation, Pauli & Clifford groups, $T$-count) | `PaperLib.LinearAlgebra.QuantumInformation.{QubitGates,QuantumState,ProjectivePauli,CliffordStabilizer,GateSynthesis}` | `QubitSpace`, `pauliStringMat`, `pauliGroup`, `quotientPauliGroup`, `cliffordGroup`, `IsStabilizerState`, `tCount` |
| Sections 2.2, 2.3, 3.1 (Pauli functions, unitary stabilizer nullity, integrality) | `Papers/arxiv_2103_09999/PauliFunction.lean` | `statePauliFun`, `unitaryPauliFun`, `unitaryPauliSubgroup`, `unitaryStabilizerNullity`, `clifford_unitaryPauliFun_row_unique`, `eq_pm_pauliStringMat_of_unitaryPauliFun_eq_pm_one`, `natCard_unitaryPauliSubgroup_eq_unitaryPauliOneCount`, `exists_nat_unitaryStabilizerNullity` |
| Sections 3.2, 4.1 (Faithfulness, Clifford invariance, tensor & composition bounds, $T$-count lower bound) | `Papers/arxiv_2103_09999/StabilizerNullity.lean` | `unitaryStabilizerNullity_nonneg`, `unitaryStabilizerNullity_eq_zero_iff`, `unitaryStabilizerNullity_mul_left_of_mem_cliffordGroup`, `unitaryStabilizerNullity_tensorMat`, `unitaryStabilizerNullity_mul_le`, `unitaryStabilizerNullity_tGateUnitary`, `unitaryStabilizerNullity_le_tCount`, `unitaryStabilizerNullity_div_le_gateSynthesisCount` |
| Appendix B.1–B.3 (Adaptive stabilizer programs, magic-state cost $w_s(\rho)$, $T$-gate injection) | `Papers/arxiv_2103_09999/MagicStateModel.lean` | `AdaptiveStabilizerProgram`, `programSemantics`, `magicStateCost`, `tInjectionGadget`, `exists_tGate_injection_program`, `magicStateCost_ketProj_matAction_le_tCount` |
| Section 4.1 (Magic-state cost and ancilla-assisted $T$-count lower bounds) | `Papers/arxiv_2103_09999/MagicStateCost.lean` | `stateStabilizerNullity_le_magicStateCost`, `stateStabilizerNullity_tensor_le_tCount` |
| Section 4.2 (Comparison with state stabilizer nullity; diagonal unitaries) | `Papers/arxiv_2103_09999/Comparison.lean` | `stateStabilizerNullity_le_unitaryStabilizerNullity`, `stateStabilizerNullity_eq_unitaryStabilizerNullity_iff`, `pauliAbsSupportMat_mem_range_pauliXString`, `diagonal_statePauliFun_ketPlus_eq_pm_one_iff`, `diagonal_quotientPauliX_mul_unitaryPauliSubgroup`, `diagonal_stateStabilizerNullity_ketPlus_eq_unitaryStabilizerNullity` |
| Section 4.3 (Explicit $2n$-nullity unitary families) | `Papers/arxiv_2103_09999/ExplicitUnitary.lean` | `explicitNullityUnitary`, `unitaryStabilizerNullity_explicitNullityUnitary`, `two_mul_le_tCount_explicitNullityUnitaryUnitary`, `thtTensorUnitary`, `unitaryStabilizerNullity_thtTensorMat`, `exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity_of_pos`, `unitaryStabilizerNullity_zero_qubits` |
| Section 4.4, Appendix C.1, Appendix C.3, Appendix D (Entangled ancillas & transpose trick) | `Papers/arxiv_2103_09999/EntangledAncilla.lean` | `transpose_trick`, `unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled`, `isStabilizerState_maxEntangledState`, `stateStabilizerNullity_maxEntangled_ge`, `exists_stateStabilizerNullity_maxEntangled_strict_of_pos`, `exists_unitary_maxEntangled_gt_product_clifford`, `iSup_stateStabilizerNullity_aux_mono`, `unitaryStabilizerNullity_eq_iSup_aux` |
| Appendix A, Appendix C.1, Appendix C.2 (Stabilizer-group equivalence, Clifford asymmetry, non-subadditivity) | `Papers/arxiv_2103_09999/StateStabilizerNullity.lean` | `statePauliOneCount_eq_natCard_pauliStabilizer`, `stateStabilizerNullity_eq_log_natCard_pauliStabilizer`, `stateStabilizerNullity_matAction_clifford_left`, `exists_stateStabilizerNullity_matAction_clifford_right_ne_of_pos`, `exists_stabilizerStates_stateStabilizerNullity_ne`, `not_subadditive_stateStabilizerNullity_of_pos` |
| Appendix B.4 (Stabilizer extent & $T$-count lower bound) | `Papers/arxiv_2103_09999/StabilizerExtent.lean` | `IsStabilizerDecomposition`, `stabilizerExtent`, `stabilizerExtent_tState`, `multiQubitProductState`, `stabilizerExtent_log_div_le_tCount`, `stabilizerExtent_log_div_le_tCount_product` |
| Appendix B.3 (Toffoli/CCZ bridge, $7$-$T$ upper bound, $4$-$|T\rangle$ adaptive gadget) | `Papers/arxiv_2103_09999/ToffoliMagicCost.lean` | `magicStateCost_matAction_le_tCount_of_isStabilizerState`, `toffoliUnitary`, `cczUnitary`, `tCount_toffoliUnitary_eq_tCount_cczUnitary`, `tCount_toffoliUnitary_le_seven`, `magicStateCost_matAction_toffoliUnitary_le_four`, `isGreatest_iSup_magicStateCost_toffoliUnitary` |
| Appendix B.3 (Unconditional $5$-$T$ lower bound & strict separation on Toffoli) | `Papers/arxiv_2103_09999/ToffoliSeparation.lean` | `five_le_tCount_cczUnitary`, `five_le_tCount_toffoliUnitary`, `toffoliUnitary_not_mem_cliffordGroup`, `iSup_magicStateCost_lt_tCount_toffoliUnitary`, `exists_unitary_iSup_magicStateCost_lt_tCount` |
