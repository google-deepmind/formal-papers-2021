# Decomposition of High-Rank Factorized Unitary Coupled-Cluster Operators (`arXiv:2111.02589`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Luogen Xu, Joseph T. Lee, and J. K. Freericks, *"Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and multi-qubit controlled low-rank counterparts"* (`arXiv:2111.02589`, DOI `10.1103/PhysRevA.105.012406`).

All definitions and theorems are proved inside `namespace Papers.arxiv_2111_02589` unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All five high-rank decomposition tables (quadruples, triples, quintuples, 2-4 sextuples, and 3-3 sextuples) are proved exact on the intended $(p + q)$-electron sector and valid ancilla-zero subspace, together with a formal counterexample on 5-electron states and a full-Fock-space 0-controlled repair (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and multi-qubit controlled low-rank counterparts*
- **Author(s)**: Luogen Xu, Joseph T. Lee, J. K. Freericks
- **Copyright**: Copyright © 2021 Luogen Xu, Joseph T. Lee, J. K. Freericks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02589 (`arXiv:2111.02589v1`); DOI: https://doi.org/10.1103/PhysRevA.105.012406
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical `Mathlib` and `Cslib.Quantum` carriers:

- **`Cslib.Quantum`** (`Cslib.Quantum.Basic`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Circuit`): `Gate`, `PlacedGate`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `ket`, `unitaryEquiv`, `pauliX`, `pauliZ`, `Gate.hadamardMatrix`, `Gate.cnot`, `Gate.not`, `Gate.controlled`, `place`.
- **`Mathlib`**: `Matrix.unitaryGroup`, `NormedSpace.exp` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), finite sums/products, and real/complex trigonometric identities.

## Module Overview

- [`Papers/arxiv_2111_02589.lean`](Papers/arxiv_2111_02589/): Root umbrella re-exporting all eight submodules.
- [`Papers/arxiv_2111_02589/PauliStrings.lean`](Papers/arxiv_2111_02589/PauliStrings.lean): `N`-qubit Pauli strings on `Cslib.Quantum` matrices, Section II.D commutation criterion, and matrix exponential identities.
- [`Papers/arxiv_2111_02589/FermionUCC.lean`](Papers/arxiv_2111_02589/FermionUCC.lean): Jordan–Wigner creation/annihilation operators, canonical anticommutation relations, general rank-$n$ UCC factors, and hidden $\mathrm{SU}(2)$ operator identities.
- [`Papers/arxiv_2111_02589/DoublesExactness.lean`](Papers/arxiv_2111_02589/DoublesExactness.lean): Exact 8-term Jordan–Wigner expansion for UCC doubles, Table 1 commutativity, arbitrary-rank Trotter-free factorization, and Appendix A conjugate symmetry.
- [`Papers/arxiv_2111_02589/QuantumCircuits.lean`](Papers/arxiv_2111_02589/QuantumCircuits.lean): CNOT parity cascades, basis-change layers, Table 2 parity verification, Pauli-string exponential circuits, and the 8-subcircuit UCC doubles circuit.
- [`Papers/arxiv_2111_02589/ControlledGates.lean`](Papers/arxiv_2111_02589/ControlledGates.lean): Barenco singly- and doubly-controlled unitary and $R_z$ decompositions (8 CNOTs + 6 $R_z$ gates), plus the Section III.C ancilla-copy controlled Pauli-string circuit.
- [`Papers/arxiv_2111_02589/Decomposition.lean`](Papers/arxiv_2111_02589/Decomposition.lean): Exact fermionic sign identity for arbitrary $(p, q)$-splits, 5-step decomposition master theorem, linearity extension, $(p + q)$-electron sector corollary, and full-Fock-space 0-controlled repair.
- [`Papers/arxiv_2111_02589/DecompositionTables.lean`](Papers/arxiv_2111_02589/DecompositionTables.lean): Specializations for all five paper tables, Section III.A necessity counterexamples, and the 5-electron formalization-note counterexample witness.
- [`Papers/arxiv_2111_02589/GateCounts.lean`](Papers/arxiv_2111_02589/GateCounts.lean): Section IV worst-case gate counts, circuit CNOT bounds, triple/quadruple/quintuple/sextuple crossover theorems, general asymptotic slope reduction, and non-degenerate non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2111_02589` | Module |
| :--- | :--- | :--- |
| Sec. II.A–B CAR (`\ref{ccr}`, L127–169) | `jwAnnihilate`, `jwCreate`, `jwNumber`, `jwAnnihilate_anticomm`, `jwCreate_anticomm`, `jwAnnihilate_jwCreate_anticomm` | `FermionUCC` |
| Sec. II.C Hidden $\mathrm{SU}(2)$ (`\ref{eq:square_identity}`–`\ref{eq:identity}`, L170–194) | `uccFactor`, `uccHermitian_sq`, `uccHermitian_cube`, `uccGenerator_sq`, `uccGenerator_cube`, `uccFactor_eq_su2_identity`, `uccFactor_mulVec_ket_{excite,deexcite,fix}` | `FermionUCC` |
| Sec. II.D Jordan–Wigner doubles (`\ref{doublefactor_jw}`, L214–228) | `doublePauliString`, `doubleGenerator_eq_jw_sum`, `doubleFactor_jw_eq`, `doubleFactor_eq_prod_exp` | `DoublesExactness` |
| Sec. II.D Pauli Commutation Theorem (L236–255) | `pauliString_commute_iff_even_anticomm`, `pauliString_commute_iff_even_matrix_anticomm` | `PauliStrings` |
| Sec. II.D Table 1 & general rank-$n$ exactness (`\ref{table:commutation}`, L229–258) | `doublePauli_commutation_table`, `rankNPauliString_commute_of_odd`, `card_odd_subsets_even`, `exp_sum_odd_rankNPauli_eq_prod` | `DoublesExactness` |
| Sec. II.E Conventional circuits, Figs. `\ref{circuit_expz}`, `\ref{ucc_x}`, `\ref{ucc_doubles}`, Tables 2–3 (L259–337) | `zStringExpCircuit_matrix_eq`, `parity_table_four`, `pauliExpCircuit_matrix_eq`, `uccDoublesCircuit_matrix_eq`, `hadamard_conj_pauliZ`, `rxNegHalfPi_conj_pauliZ` | `QuantumCircuits` |
| Sec. II.F & III.C Barenco decompositions, Figs. `\ref{singly ctrl unitary}`, `\ref{doubly ctrl unitary}` (L338–360, L631) | `barenco_singlyControlled_su2`, `barenco_singlyControlled_rz`, `barenco_doublyControlled_eq`, `barenco_doublyControlled_rz_eq`, `barencoDoublyControlledRzCircuit_gateCounts` | `ControlledGates` |
| Sec. III.A–B General $(p, q)$-split decomposition & fermionic sign law (L362–620) | `excitation_chain_mul`, `decomposedUccOp`, `decomposedUccOp_mulVec_ket_eq`, `decomposedUccOp_mulVec_eq_on_subspace`, `decomposedUccOp_eq_on_particleSector` | `Decomposition` |
| Sec. III.A Quadruple Table `\ref{quaddecomp}` & Eqs. `\ref{eq:init}`–`\ref{eq:final}` (L381–471) | `quadruple_decomposition_eq`, `quadruple_superposition_eq`, `quadruple_decomposition_witness` | `DecompositionTables`, `GateCounts` |
| Sec. III.A Necessity of ancillas & controls, Tables `\ref{tab:nocontrol}`, `\ref{tab:nocontroldecomp}` (L474–531) | `naive_two_doubles_ne_quadruple`, `uncontrolled_ancilla_ne_quadruple` | `DecompositionTables` |
| Sec. III.B Triples, Quintuples, 2-4 & 3-3 Sextuples, Tables `\ref{tripledecomp}`, `\ref{quintdecomp}`, `\ref{24sextdecomp}`, `\ref{33sextdecomp}` (L533–620) | `triple_decomposition_eq`, `quintuple_decomposition_eq`, `sextuple_24_decomposition_eq`, `sextuple_33_decomposition_eq`, `triple_decomposition_witness` | `DecompositionTables`, `GateCounts` |
| Sec. III.C Ancilla-copy controlled UCC factor, Fig. `\ref{doubly controlled double}` (L621–632) | `ancilla_copy_controlled_pauli_exp`, `ancilla_copy_controlled_pauli_witness` | `ControlledGates`, `GateCounts` |
| Sec. IV Resource & CNOT gate counts, Figs. 5–8 (L537, L634–687) | `trad_quadruple_counts`, `uccDoublesCircuit_cnot_le_trad`, `decompQuadCnotPaper_eq`, `decompQuadCnotTight_le_paper`, `decompQuadCnotPaper_lt_trad_iff`, `decompTripleCnot_crossover`, `quintuple_cnot_lt_trad`, `sextuple_cnot_comparison`, `decompSplit_slope_lt_trad` | `GateCounts` |
| Appendix A Conjugate swap symmetry, Figs. `\ref{quad schematic}`–`\ref{quad schematic gate 2}` (L705–729) | `doublePauli_swap_pattern_and_sign`, `doubleFactor_swap_eq_conjTranspose` | `DoublesExactness` |

## Formalization Notes

### Particle-number / subspace scope of the 5-step decomposition (`main.tex:384-390, 531`, `arXiv:2111.02589`)

In Section III.A (`main.tex:384-390`), the quadruple decomposition is analyzed on a 4-electron initial superposition $\ket{\Psi_{\mathrm{in}}}$ (Eq. `\ref{eq:init}`), where every computational basis state has at most 4 occupied spin-orbitals; consequently, whenever the four target virtual orbitals $w, x, y, z$ are all occupied, the four source orbitals $a, b, c, d$ are necessarily empty. Under this condition (generalized to arbitrary $(p + q)$-electron sectors in `Papers.arxiv_2111_02589.decomposedUccOp_eq_on_particleSector` and arbitrary ancilla-zero states satisfying $(\forall o \in O, x_o = 1) \to (\forall i \in I, x_i = 0)$ in `Papers.arxiv_2111_02589.decomposedUccOp_mulVec_ket_eq`), the paper's 5-step decomposition is exact with exact fermionic sign $+1$.

However, the prose in `main.tex:531` states without particle-number restriction that placing 1-controls on $w$ and $y$ ensures *"only the state $\ket{wxyz}$ will be affected by the double $\eta_1 \eta_2 \to xz$"*. On a higher-particle-number ancilla-zero state such as the 5-electron determinant $\ket{a w x y z}$ (occupied on $a, w, x, y, z$ and empty on $b, c, d, \eta_1, \eta_2$), the true UCC quadruple $\exp(\theta(\hat A_{abcd}^{wxyz} - \text{h.c.}))$ acts as the identity (since $b$ is empty and $a$ is occupied), whereas Step 3 of `decomposedUccOp` still triggers (because $w, y, x, z$ are all occupied and $\eta_1, \eta_2$ are empty), Step 4 maps $y \eta_2 \to c d$, and Step 5 is blocked by $a = 1$, leaving ancilla $\eta_1$ occupied with amplitude $\pm \sin\theta \neq 0$ whenever $\sin\theta \neq 0$.

- **Counterexample theorems (standard Lean axioms)**: `Papers.arxiv_2111_02589.quadruple_decomposition_ne_on_five_electron_state` and concrete 10-qubit witness `Papers.arxiv_2111_02589.five_electron_counterexample_witness` (`Papers/arxiv_2111_02589/DecompositionTables.lean`).
- **Sharp full-Fock-space repair**: Adding 0-controls on the source orbitals $a, b, c, d$ (in general `occ1 ++ occ2`) to Step 3 (`Papers.arxiv_2111_02589.repairedDecomposedUccOp`) eliminates the 5-electron discrepancy and yields exact equality on every ancilla-zero basis state of arbitrary particle number (`Papers.arxiv_2111_02589.repairedDecomposedUccOp_mulVec_ket_eq` in `Papers/arxiv_2111_02589/Decomposition.lean`).
