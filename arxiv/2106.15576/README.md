# Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Howard A. Blair, H Shelton Jacinto, and Paul M. Alsing, *"Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction"* (`arXiv:2106.15576v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction*
- **Authors**: Howard A. Blair, H Shelton Jacinto, Paul M. Alsing
- **Source**: https://arxiv.org/abs/2106.15576 (`arXiv:2106.15576v1`)

The following two statement discrepancies in the compiled Section 4.1 source (`MultipleTensorProductOps.tex`) are documented with explicit Lean counterexamples and amended identities:

1. **Bell state index in the Section 4.1 post-measurement formulas (`MultipleTensorProductOps.tex`, lines 799–808, ``)**:
   - *Source statement*: For the measurement of ${\sf Q}_2$ in circuit `ct0a` (with observable $I \otimes_1 Z$ and eigenprojectors $P_1, P_{-1}$) and circuit `ct0b` (with observable $I \otimes_2 Z$ and eigenprojectors $Q_1, Q_{-1}$), the text writes the second post-measurement outcome in both equations (``, lines 800 and 805) using $\lvert\beta_{11}\rangle_{\otimes_1}$:
     $$\frac{P_{-1}\lvert\beta_{11}\rangle_{\otimes_1}}{\sqrt{\langle\beta_{11}\rvert_{\otimes_1} P_{-1} \lvert\beta_{11}\rangle_{\otimes_1}}}, \qquad \frac{Q_{-1}\lvert\beta_{11}\rangle_{\otimes_1}}{\sqrt{\langle\beta_{11}\rvert_{\otimes_1} Q_{-1} \lvert\beta_{11}\rangle_{\otimes_1}}},$$
     and states on line 808 that the second expression in `ct0b` is undefined (zero denominator) while the first has unit probability.
   - *Discrepancy and counterexample*: The circuit prior to measurement prepares $\lvert\beta_{00}\rangle_{\otimes_1} = \frac{1}{\sqrt{2}}(\lvert 0\rangle \otimes_1 \lvert 0\rangle + \lvert 1\rangle \otimes_1 \lvert 1\rangle)$, not $\lvert\beta_{11}\rangle_{\otimes_1} = \frac{1}{\sqrt{2}}(\lvert 0\rangle \otimes_1 \lvert 1\rangle - \lvert 1\rangle \otimes_1 \lvert 0\rangle)$. Since $I \otimes_2 Z = Z \otimes_1 Z$ satisfies $(Z \otimes_1 Z)\lvert\beta_{11}\rangle_{\otimes_1} = -\lvert\beta_{11}\rangle_{\otimes_1}$, the $-1$ eigenprojector $Q_{-1}$ actually fixes $\lvert\beta_{11}\rangle_{\otimes_1}$ with Born probability $1$ and denominator $\sqrt{\langle\beta_{11}\rvert_{\otimes_1} Q_{-1}\lvert\beta_{11}\rangle_{\otimes_1}} = 1 \neq 0$, as proved in `Papers.arxiv_2106_15576.errata_obsTn1_bell11_counterexample`.
   - *Repair*: Measuring the prepared state $\lvert\beta_{00}\rangle_{\otimes_1}$ with $P_{-1}$ in `ct0a` yields Born probability $1/2$ and post-measurement state $\lvert 1\rangle \otimes_1 \lvert 1\rangle$ (`postMeasurementState_projP_neg_bell00_t1`), whereas applying $Q_{-1}$ to $\lvert\beta_{00}\rangle_{\otimes_1}$ in `ct0b` yields $Q_{-1}\lvert\beta_{00}\rangle_{\otimes_1} = 0$ and Born probability $0$ (`projQ_neg_bell00_t1`, `inner_bell00_t1_projQ_neg`).

2. **Tensor product operator index in the factorization of $S'$ (`MultipleTensorProductOps.tex`, line 870)**:
   - *Source statement*: After defining $S$ in the $\bm{B}_1$ basis (lines 860–866) and stating that $S$ is local with respect to $\otimes_2$ (line 868), line 870 writes
     $$S' = (CX)S(CX) = (\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_3 I$$
     using $\otimes_3$ instead of $\otimes_1$.
   - *Discrepancy and counterexample*: Evaluating both sides on the computational basis vector $\bm{B}_1(0) = \lvert 0\rangle \otimes_1 \lvert 0\rangle$ gives $(S'\,\bm{B}_1(0))_0 = 1/\sqrt{2}$ whereas $(((\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_3 I)\,\bm{B}_1(0))_0 = 0$, so $S' \neq (\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_3 I$, as proved in `Papers.arxiv_2106_15576.errata_eq870_t3_counterexample`.
   - *Repair*: Because $S$ is conjugated by $CX$ and $\otimes_2 = CX \circ \otimes_1$, the factored operator $S' = (CX)S(CX)$ is local with respect to $\otimes_1$: $S' = (\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_1 I$ (`observableSPrime_eq_opTensor_t1`), which conjugates via Lemma 3.1 / Corollary 3.1 to $S = (\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_2 I$ (`observableS_eq_opTensor_t2`).

## Source & Attribution

- **Title**: *Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction*
- **Author(s)**: Howard A. Blair, H Shelton Jacinto, Paul M. Alsing
- **Copyright**: Copyright © 2021 Howard A. Blair, H Shelton Jacinto, Paul M. Alsing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15576 (`arXiv:2106.15576`, `arXiv:2106.15576v1`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, example, lemma, corollary, circuit calculation, projective measurement analysis, and mixed-tensor teleportation derivation in `arXiv:2106.15576v1` under standard Lean axioms:

- **Section 2.1 (Basis-Independent Tensor Product Operators)**: universal factorization property `IsVectorTensorProductOp` and canonical equivalence `(V₁ ⊗[𝕜] V₂) ≃ₗ[𝕜] V`; complex Hilbert-space tensor product operators `IsHilbertTensorProductOp` with the unit-sphere norm-preservation axiom; deduction of full norm multiplicativity and inner-product multiplicativity $\langle x_1 \otimes y_1, x_2 \otimes y_2 \rangle = \langle x_1, x_2 \rangle \langle y_1, y_2 \rangle$ via double complex polarization; unitary equivalence `transitionIsometryEquiv` between any two Hilbert-space tensor product operators of the same type; induced operator tensor products `opTensor`, state separability/entanglement (`IsSeparableState`, `IsEntangledState`), and operator locality/localizability (`IsLocalOp`, `IsLocalizableOp`).
- **Section 2.2 (Ordered-Basis Construction & Example 2.1)**: ordered orthonormal basis construction `basisTensorProductOp` and the bijection `orthonormalBasisEquivHilbertTensorProductOp` with ordered orthonormal bases of the target Hilbert space; Kronecker product matrix law `toMatrix_opTensor_basisTensorProductOp`; explicit bases $\bm{B}_0, \bm{B}_1, \bm{B}_2$, gates $CX$ and $CZ$, tensor product operators $\otimes_1$ and $\otimes_2$, and cross-separability vs. self-entanglement of $|\beta_{00}\rangle_{\otimes_1}$ and $|\beta_{00}\rangle_{\otimes_2}$ (Example 2.1).
- **Section 3 (Unitary Relationship & Circuit Equivalence)**: Lemma 3.1 (existence, uniqueness, orthonormal-basis determination, and Kronecker conjugation $L_1 \otimes_b L_2 = W (L_1 \otimes_a L_2) W^\dagger$) and Corollary 3.1 (equivalence between unitary similarity and change of tensor product operator, extended to multi-gate quantum circuit evolution `evolveCircuit_map_unitary_conj`).
- **Section 4 & Section 4.1 (Coordination of Gates & Measurements)**: independence of `IsLocalizableOp` from the choice of Hilbert-space tensor product operator; trace multiplicativity and non-localizability of `cxGate` and `czGate` relative to every tensor product operator (`not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two`); Bell-preparation circuits `ct0a` and `ct0b`; projective measurements `obsQ2_t1` ($I \otimes_1 Z$) and `obsQ2_t2` ($I \otimes_2 Z = CX (I \otimes_1 Z) CX = Z \otimes_1 Z$) with eigenspace projectors, Born probabilities, and post-measurement states; localizability of observable $S = (\lvert -\rangle\langle 0\rvert - \lvert +\rangle\langle 1\rvert) \otimes_2 I$ with eigenvalues $\pm 1$ of multiplicity $2$; four-qubit mid-circuit swap `ct0c`; and explicit counterexamples and repairs for two Section 4.1 typographic discrepancies documented in `## Formalization Notes`.
- **Section 4.2 (Mixing Tensor Products in Quantum Teleportation)**: three-qubit space $\mathbb{C}^8$ over any ordered orthonormal basis $\bm{B} = \{\lvert b_{ijk}\rangle\}$ (with canonical specialization `B_C8`), auxiliary Hilbert-space tensor product operators $\otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)}$, $\otimes_{\mathsf{A}_2(\mathsf{A}_1\mathsf{B})}$, and $\otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}$, coordinated gate $(CX)_{\bm{B}_3}$ (non-localizable on two qubits, yet $(CX)_{\bm{B}_3} \otimes_{\mathsf{B}(\mathsf{A}_1\mathsf{A}_2)} I_{\mathsf{B}}$ is localizable and non-local under $\otimes_{\mathsf{A}_1(\mathsf{A}_2\mathsf{B})}$), all basis/subsystem expansions of $|\varphi_1\rangle, |\varphi_2\rangle, |\varphi_3\rangle$, Alice's commuting Pauli-$Z$ observables and joint four-outcome projective measurement (`bornPMF_phi3_aliceJointMeasurement`), normalized post-measurement states, and Bob's exact Pauli recovery $Z^i X^j$.

## Module Overview

All Lean declarations reside inside `namespace Papers.arxiv_2106_15576` and are re-exported by `Papers/arxiv_2106_15576.lean`:

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_15576/Defs.lean` | Section 2.1 (`sse:bia2tpos`, `pr:unitary`), Section 4 | `IsVectorTensorProductOp`, `IsHilbertTensorProductOp`, `inner_tmul`, `transitionIsometryEquiv`, `opTensor`, `IsSeparableState`, `IsEntangledState`, `IsLocalOp`, `IsLocalizableOp` |
| `Papers/arxiv_2106_15576/QubitGates.lean` | Section 2.2 (`ex:2tnsrs`, `eq:B1`, `eq:B2`, `eq:W`, `eq:tnsrDpndntEntnglmnt`), Section 4.2 (`matrixS`) | `Qubit`, `TwoQubit`, `B0`, `B1`, `B2`, `B3`, `pauliX`, `pauliZ`, `hadamardGate`, `cxGate`, `czGate`, `observableS`, `singleQubitK`, `t1`, `t2`, `t3`, Bell states, and Example 2.1 theorems |
| `Papers/arxiv_2106_15576/UnitaryEquivalence.lean` | Section 2.2 (`sse:dependency`), Section 3 (`le:lem1`, `cor:lem1`), Section 4 (`coord`) | `basisTensorProductOp`, `orthonormalBasisEquivHilbertTensorProductOp`, `toMatrix_opTensor_basisTensorProductOp`, Lemma 3.1, Corollary 3.1, `evolveCircuit`, localizability invariance, and trace-2 involution non-localizability |
| `Papers/arxiv_2106_15576/GateCoordination.lean` | Section 4 & Section 4.1 (`subcoord`, `ct0a`, `ct0b`, `obsTn1`, `ct0c`) | Non-localizability of `cxGate` and `czGate`, circuits `ct0a`/`ct0b`, projective measurements `projMeasurementP`/`projMeasurementQ`, localization and spectrum of `observableS`, circuit `ct0c`, and Section 4.1 discrepancy counterexamples |
| `Papers/arxiv_2106_15576/TeleportationMixing.lean` | Section 4.2 (`subsec:mixing`, `ct0`, `C^8Basis`, `phi1`–`phi3`, `Aobs`, `outcome`) | `ThreeQubit`, `B_C8`, `ketB`, auxiliary tensor operators `tAux_B_A1A2`/`tAux_A2_A1B`/`tAux_A1_A2B`, `cxGate_B3`, teleportation states `phi1`/`phi2`/`phi3`, `aliceJointMeasurement`, `teleportPostMeasurementState`, and `bobRecovery` |
