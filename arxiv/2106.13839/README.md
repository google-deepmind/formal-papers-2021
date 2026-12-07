# Universal quantum circuits for quantum chemistry (`arXiv:2106.13839`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Juan Miguel Arrazola, Olivia Di Matteo, Nicolás Quesada, Soran Jahangiri, Alain Delgado, and Nathan Killoran,
> *Universal quantum circuits for quantum chemistry*, Quantum **6**, 742 (2022), `arXiv:2106.13839v2` (originally posted June 2021; accepted May 31, 2022).

All definitions, intermediate constructions, universality theorems, state-preparation theorems, analytical gradient formulas, hardware decompositions, and non-vacuity witnesses are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Universal quantum circuits for quantum chemistry*
- **Author(s)**: Juan Miguel Arrazola, Olivia Di Matteo, Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran
- **Copyright**: Copyright © 2021–2022 Juan Miguel Arrazola, Olivia Di Matteo, Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13839v2 (`arXiv:2106.13839v2`, accepted May 31, 2022; originally posted June 2021); published in *Quantum* **6**, 742 (2022), DOI: https://doi.org/10.22331/q-2022-06-20-742
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint/article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

The formalization lives under `namespace Papers.arxiv_2106_13839` and is exported via `Papers/arxiv_2106_13839.lean`:

- **`Papers/arxiv_2106_13839/Defs.lean`** — Hamming weight, excitation order, qubit ladder operators and total particle-number operator `N`, fixed-particle subspaces `ℋ_k` (`dim ℋ_k = n.choose k`), particle-conserving unitaries (`[U, N] = 0`), block-diagonal sector restriction/lifting, and spin-conservation preservation.
- **`Papers/arxiv_2106_13839/TwoLevelDecomp.lean`** — Constructive two-level unitary decomposition of `U(ι)` into products of two-level unitaries for any finite type `ι` with `2 ≤ Fintype.card ι`.
- **`Papers/arxiv_2106_13839/Gates.lean`** — Real Givens rotations `G(θ)`, general `U(2)` single-, double-, and order-`ℓ` excitation gates (`G`, `G^(2)`, `G^(ℓ)`), multi-controlled gates `C^(m) V`, three-qubit controlled single-excitation gates `CG`, Fredkin gates `F`, identification of two-level unitaries with placed `C^(m) G^(ℓ)` gates, and proof that uncontrolled excitation gates are not universal on three qubits.
- **`Papers/arxiv_2106_13839/Gradients.lean`** — Section 5.3 block-generator decomposition `H = (H₊ + H₋) / 2`, matrix-exponential Euler identity `exp(i θ H) = cos θ · I + i sin θ · H` for self-inverse `H`, exact parameter-shift rules, and the four-term analytical gradient formula for Givens rotations `G(θ) = G₊(θ/2) G₋(θ/2)`.
- **`Papers/arxiv_2106_13839/AncillaCascade.lean`** — Dual-rail logical-zero ancilla states `|01⟩^{⊗ a}`, exact ancilla-assisted circuit implementation `ImplementsWithAncilla`, the 3-Fredkin decomposition of doubly-controlled SWAP (`CC-SWAP`, Fig. 7), and the recursive dual-rail cascade decomposing any placed `C^(m) G(U)` into three-qubit controlled single-excitation gates (Fig. 6).
- **`Papers/arxiv_2106_13839/Universality.lean`** — Complete three-step Section 3 universality proof: Step 1 (`C^(m) G^(ℓ)` universality on `ℋ_k`), Step 2 (Gray-code `C^(m) SWAP` ladder reduction to `C^(m) G`), and Step 3 (universality of three-qubit controlled single-excitation gates both on every fixed-particle subspace `ℋ_k` and simultaneously across all particle sectors of any particle-conserving unitary).
- **`Papers/arxiv_2106_13839/StatePrep.lean`** — Section 4 lexicographical enumeration of weight-`k` basis strings, real-`a` `2 × 2` state-preparation unitaries, exact `(n.choose k - 1)`-gate iterative fixed-particle state preparation, the 3-gate six-qubit `H₃⁺` state-preparation circuit (Fig. 8), and the uncontrolled-final-gate leakage proof.
- **`Papers/arxiv_2106_13839/Decompositions.lean`** — Appendix A decompositions of single- and double-excitation Givens rotations over `{CNOT, R_y}` (6-gate Fig. 12 and 22-gate Fig. 11 circuits) together with concrete non-degenerate joint non-vacuity witnesses.

## Paper-to-Lean Mapping

| Paper section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_13839` | Module |
| :--- | :--- | :--- |
| Sec. 2.1, `N = ∑ σ†_i σ_i`, `N\|x⟩ = w(x)\|x⟩` (`main.tex:107-111`) | `numberOp`, `numberOp_mulVec_ket`, `numberOpLiteral_counterexample`, `commute_numberOpLiteral_iff` | `Defs.lean` |
| Sec. 2.1, `[U, N] = 0`, `ℋ_k`, `dim ℋ_k = C(n, k)` (`main.tex:112-142`) | `IsParticleConserving`, `particleSubspace`, `finrank_particleSubspace`, `isParticleConserving_iff_mapsTo_particleSubspace` | `Defs.lean` |
| Sec. 2.1, Even Hamming distance & order-`ℓ` excitation (`main.tex:124-133`) | `even_hammingDist_of_hammingWeight_eq`, `DiffersByExcitation`, `exists_differsByExcitation` | `Defs.lean` |
| Sec. 2.1, Block-diagonal sector decomposition (`main.tex:141-142`) | `restrictSector`, `liftSector`, `eq_prod_liftSector_restrictSector` | `Defs.lean` |
| Sec. 2.2, Spin-conservation preservation (`main.tex:223-226`) | `IsSpinConserving`, `IsSpinConserving.isParticleConserving`, `isSpinConserving_place_of_same_spin` | `Defs.lean` |
| Sec. 3.1, Constructive `U(d)` → `U(2)` two-level decomposition (`main.tex:258`) | `twoLevelUnitary`, `IsTwoLevelUnitary`, `exists_prod_twoLevelUnitary` | `TwoLevelDecomp.lean` |
| Sec. 1 & 2.2, Eqs. (1)–(2) and (5)–(12), `G(θ)`, `G`, `G^(2)`, `G^(ℓ)`, `CG`, `F` (`main.tex:75-95, 147-222`) | `givensGate`, `singleExcitationGate`, `doubleExcitationGate`, `excitationGate`, `controlledSingleExcitationGate`, `fredkinGate`, `controlledSingleExcitationGateSet` | `Gates.lean` |
| Sec. 2.2 & 3, Non-universality of uncontrolled excitation gates (`main.tex:181-182`) | `uncontrolledExcitationGateSet`, `not_universal_uncontrolled_excitation_three_qubits` | `Gates.lean` |
| Sec. 3.1, Two-level unitaries as `C^(m) G^(ℓ)` (`main.tex:279-320`, Fig. 4) | `twoLevelUnitary_eq_place_multiControlledExcitation`, `multiControlledExcitation_universal_sector` | `Gates.lean`, `Universality.lean` |
| Sec. 3.2, `C^(m) SWAP` Gray-code ladder to `C^(m) G` (`main.tex:323-350`, Fig. 5) | `twoLevelUnitary_conj_swap`, `twoLevelUnitary_eq_circuit_multiControlledSingleExcitation`, `multiControlledSingleExcitation_universal_sector` | `Universality.lean` |
| Sec. 3.3, Dual-rail ancillas & 3-Fredkin `CC-SWAP` (`main.tex:352-376`, Figs. 6–7) | `dualRailZero`, `ImplementsWithAncilla`, `ccSwapThreeFredkinCircuit_implements`, `multiControlledSingleExcitation_decompose_placed` | `AncillaCascade.lean` |
| Sec. 3, Main Universality Theorems (`main.tex:71-73, 240-376`) | `controlledSingleExcitation_universal_fixedParticle`, `controlledSingleExcitation_universal_particleConserving` | `Universality.lean` |
| Sec. 4, Lexicographical ordering & real-`a` `U(2)` (`main.tex:382-408`) | `lexWeightKList`, `length_lexWeightKList`, `pairwise_lexLt_lexWeightKList`, `lexWeightKList_three_two`, `statePrepUnitary2_paper_formula` | `StatePrep.lean` |
| Sec. 4, `(C(n, k) - 1)`-gate fixed-particle state preparation (`main.tex:386-408`) | `statePrep_multiControlledExcitation`, `statePrep_controlledSingleExcitation` | `StatePrep.lean` |
| Sec. 4 & 5, 6-qubit `H₃⁺` circuit & uncontrolled-gate leakage (`main.tex:412-437`, Fig. 8) | `h3PlusCircuit`, `h3PlusCircuit_prepares`, `h3PlusCircuitUncontrolled`, `h3Plus_uncontrolled_last_gate_amplitude` | `StatePrep.lean` |
| Sec. 5.3, Block generator decomposition `H = (H₊ + H₋)/2` (`main.tex:462-480`) | `blockGenerator_eq_half_sum`, `blockGeneratorPlus_mul_self`, `commute_blockGeneratorPlus_blockGeneratorMinus`, `exp_blockGenerator_eq_mul_half`, `exp_blockGenerator_eq_fromBlocks` | `Gradients.lean` |
| Sec. 5.3, Parameter-shift rules & Givens gradient (`main.tex:481-498`) | `parameterShift_selfInverse`, `parameterShift_halfAngle`, `parameterShift_literal_counterexample`, `parameterShift_blockGivens`, `givensGate_eq_givensPlus_mul_givensMinus`, `parameterShift_givensGate` | `Gradients.lean` |
| App. A, Fig. 12: 6-gate `{CNOT, R_y}` decomposition of `G(θ)` (`main.tex:521-534`) | `controlledRyCircuit_matrix`, `singleExcitationCnotRyCircuit_matrix`, `singleExcitationCnotRyCircuit_halfAngle` | `Decompositions.lean` |
| App. A, Fig. 11: 22-gate `{CNOT, R_y}` decomposition of `G^(2)(θ)` (`main.tex:513-536`) | `triplyControlledRy011Circuit`, `doubleExcitationCnotRyCircuit_matrix`, `doubleExcitationCnotRyCircuit_halfAngle` | `Decompositions.lean` |
| Joint non-vacuity witnesses | `witness_universality_and_statePrep`, `witness_h3Plus_and_gradients` | `Decompositions.lean` |

## Formalization Notes

1. **Qubit ladder-operator sign convention in Section 2.1 (`main.tex:107-111`, `arXiv:2106.13839v2`)**:
   Line 107 defines $\sigma^\dagger = (X + iY)/2$ and $\sigma = (X - iY)/2$, and states that $N = \sum_i \sigma_i^\dagger \sigma_i$ satisfies $N\ket{x} = w(x)\ket{x}$ where $w(x)$ is the Hamming weight of $x$. Under the standard Pauli matrices $X = \begin{psmallmatrix}0&1\\1&0\end{psmallmatrix}$ and $Y = \begin{psmallmatrix}0&-i\\i&0\end{psmallmatrix}$ with $\ket{0} = e_0$, $\ket{1} = e_1$, one has $((X + iY)/2)((X - iY)/2) = \ket{0}\bra{0}$, so the literal operator `numberOpLiteral` evaluates to $(n - w(x))\ket{x}$ rather than $w(x)\ket{x}$; this is witnessed by `Papers.arxiv_2106_13839.numberOpLiteral_counterexample` (showing $N_{\text{lit}}\ket{1} = 0 \ne 1\cdot\ket{1}$ for $n = 1$). Swapping the sign convention to $\sigma^\dagger = (X - iY)/2 = \ket{1}\bra{0}$ and $\sigma = (X + iY)/2 = \ket{0}\bra{1}$ yields `numberOp_mulVec_ket` ($N\ket{x} = w(x)\ket{x}$). Because $N_{\text{lit}} = nI - N$ (`numberOpLiteral_eq_sub`), both operators define the exact same particle-conserving commutant (`commute_numberOpLiteral_iff`), so all downstream sections are completely unaffected.

2. **Parameter-shift denominator convention in Section 5.3 (`main.tex:462-488`, `arXiv:2106.13839v2`)**:
   Lines 462 and 473 parameterize $U(\theta) = e^{i\theta H}$ with $H^2 = I$, while line 483 writes $\partial_\theta C(\theta) = (C(\theta+s) - C(\theta-s)) / (2\sin s)$ for $C(\theta) = \langle\psi|U^\dagger(\theta) K U(\theta)|\psi\rangle$. Because $U^\dagger(\theta) K U(\theta)$ conjugates by $e^{\pm i\theta H}$, the Fourier frequency in $\theta$ is $2$ when $U(\theta) = e^{i\theta H}$, giving the exact denominator $\sin(2s)$ (`Papers.arxiv_2106_13839.parameterShift_selfInverse`), whereas the denominator $2\sin s$ holds for the half-angle parameterization $e^{i(\theta/2)H}$ (`Papers.arxiv_2106_13839.parameterShift_halfAngle`). The discrepancy for the unhalved parameterization is witnessed at $\theta = \pi/4$, $s = \pi/2$, $H = X$, $K = Z$, $\ket{\psi} = \ket{0}$ by `Papers.arxiv_2106_13839.parameterShift_literal_counterexample` (where the exact derivative is $-2$ while $(C(\pi/4 + \pi/2) - C(\pi/4 - \pi/2))/(2\sin(\pi/2)) = 0$). Crucially, when applied to the halved factorization $U(\theta) = U_+(\theta/2) U_-(\theta/2)$ of line 488 (and $G(\theta) = G_+(\theta/2) G_-(\theta/2)$ of line 489), the factor of $1/2$ restores frequency $1$ in each argument, yielding the exact denominator $2\sin s$ in both `Papers.arxiv_2106_13839.parameterShift_blockGivens` and `Papers.arxiv_2106_13839.parameterShift_givensGate`.

3. **Minor typographical and angle-convention notes (no mathematical impact)**:
   - In Figure 8's caption (`main.tex:423`), the fourth basis state is printed as $c_4\ket{101000}$, whereas the surrounding prose and circuit specification (`main.tex:414, 418, 437`) apply the final single-excitation gate to qubits 2 and 4, preparing $c_4\ket{100100}$; `h3PlusCircuit_prepares` follows the text and circuit.
   - In Appendix A (Figs. 11–12, `main.tex:515, 523`), the captions write Pauli-$Y$ rotation angles $\pm\theta/2$ and $\pm\theta/8$, following the half-angle parameterization $G(\theta/2)$, $G^{(2)}(\theta/2)$ of Anselmetti et al. (2021), whereas Eq. (5) (`main.tex:148-153`) uses $\cos\theta, \sin\theta$. Using standard $R_y(\phi) = \exp(-i(\phi/2)Y)$, both parameterizations are formalized side-by-side (`singleExcitationCnotRyCircuit_matrix` / `singleExcitationCnotRyCircuit_halfAngle` and `doubleExcitationCnotRyCircuit_matrix` / `doubleExcitationCnotRyCircuit_halfAngle`).

## Upstream Foundations Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Computability.Circuit.Quantum.Basic`: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.place`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Circuit.IsOver`.
  - `CslibFrontier.Computability.Circuit.Quantum.Parallel`: `Cslib.Quantum.AgreeOff`, `Cslib.Quantum.Circuit.mapWires`, `Cslib.Quantum.Circuit.eval_ket_apply`.
  - `CslibFrontier.Foundations.Quantum.Clifford`: `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and their unitarity/Hermiticity/involution lemmas.
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`: `Matrix.unitaryGroup` API.
- **`Mathlib`**:
  - `Mathlib.InformationTheory.Hamming` (`hammingDist`), `Mathlib.LinearAlgebra.Dimension.Finrank` (`Module.finrank`), `Mathlib.Analysis.Normed.Algebra.MatrixExponential` (`NormedSpace.exp`), `Mathlib.Analysis.Calculus.Deriv.Basic` (`deriv`, `HasDerivAt`), `Mathlib.LinearAlgebra.Matrix.Block` (`Matrix.fromBlocks`), and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`.
