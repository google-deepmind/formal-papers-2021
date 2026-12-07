# Formalization of *The Entanglement-Assisted Communication Capacity over Quantum Trajectories*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record localized Case-1 discrepancies and minor notational slips found while formalizing `main.tex` (`arXiv:2110.08078v2`, *The Entanglement-Assisted Communication Capacity over Quantum Trajectories* by Daryus Chandra, Marcello Caleffi, and Angela Sara Cacciapuoti). Each item is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2110_08078`, and all downstream claims and capacity bounds are unaffected.

1. **Eq. (9) and Fig. 3 operator-order sign (`main.tex:190,195`, `arXiv:2110.08078v2`) — Case-1 repair**
   - **Source text**: Line 190 defines the two-bit encoding on Alice's half of the EPR pair $|\Phi^+\rangle_{AB}$ as $(Z)^{b_0}(X)^{b_1}$ (giving $Z_A X_A$ for $b_0 b_1 = 11$), whereas Eq. (9) (line 195) writes $X_A Z_A \ket{\Phi^+}_{AB} = \frac{1}{\sqrt{2}}(\ket{01} - \ket{10})_{AB} = \ket{\Psi^-}_{AB}$ (matching Fig. 3's gate order $Z$ followed by $X$).
   - **Lean 4 counterexample and formalization**: Because $X Z = -Z X$, applying $X_A Z_A \otimes I_B$ produces $-\ket{\Psi^-}_{AB} \ne \ket{\Psi^-}_{AB}$, while $Z_A X_A \otimes I_B$ produces $\ket{\Psi^-}_{AB}$ exactly and the global phase $-1$ cancels on the density operator $\ket{\Psi^-}\bra{\Psi^-}_{AB}$.
   - **Formalization**:
     - Non-vacuity witness: `Papers.arxiv_2110_08078.isPureStateVector_eprState`.
     - Disproof: `Papers.arxiv_2110_08078.pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState_ne`.
     - Exact evaluations & repair: `Papers.arxiv_2110_08078.pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState`, `Papers.arxiv_2110_08078.pauliMatrix_three_mul_one_kronecker_one_mulVec_eprState`, and `Papers.arxiv_2110_08078.pauliMatrix_one_mul_three_kronecker_one_conj_bellDensity_zero`.

2. **Remark 7 unconditional strict positivity of $C_{\mathrm{E, Q}}$ (`main.tex:656–658`, `arXiv:2110.08078v2`) — Case-1 repair**
   - **Source text**: Remark 7 writes: *"The entanglement-assisted classical communication capacity over quantum trajectory is always strictly positive, which means that we can always send classical information through quantum channels even when we cannot send any classical information through the individual quantum channel."*
   - **Lean 4 counterexample and formalization**: On the Section V.A.3 depolarizing domain $(p, q) \in [0, 1]^2$, the boundary pairs $(0, 3 / 4)$ and $(3 / 4, 0)$ define valid Pauli channels (`IsPauliProb`), include a zero-capacity individual depolarizing channel ($C_E(3 / 4) = 0$), and yield $C_{\mathrm{E, Q}}(0, 3 / 4) = C_{\mathrm{E, Q}}(3 / 4, 0) = 0$ because a noiseless channel ($p = 0$) commutes with every Pauli operator and reduces the switch to the single channel. Strict positivity holds on the full open interior $(0, 1]^2$, on the symmetric diagonal $p = q \in [0, 1]$ depicted in Fig. 10, and everywhere on $[0, 1]^2 \setminus \{(0, 3 / 4), (3 / 4, 0)\}$.
   - **Formalization**:
     - Disproof & boundary counterexamples: `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_boundary_zero_witness` and `Papers.arxiv_2110_08078.not_forall_depolarizingSwitchEACapacity_pos`.
     - Adjusted formulations: `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_pos`, `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_self_pos`, and `Papers.arxiv_2110_08078.depolarizingSwitchEACapacity_pos_iff`.

3. **Minor typographical slips (`arXiv:2110.08078v2`)**
   - **Corollary 5 proof (`main.tex:610`)**: The proof sentence prints $p_0 = q_0 = 1 - p$ and $p_1 = p_2 = p_3 = q_1 = q_2 = q_3 = p / 3$ (repeating $p$ in place of $q$ for the second channel). Corollary 5 itself (`Eq. (46)`, `main.tex:604–607`) uses the intended asymmetric channels `depolarizingProb p` and `depolarizingProb q` (`Papers.arxiv_2110_08078.pauliSerialEAClassicalCapacity_depolarizingProb`).
   - **Corollary 7 prose (`main.tex:678`)**: The prose sentence writes $Q_{\text{E,Q}}$ before `Eq. (49)` (`main.tex:679–682`), where the classical-trajectory quantum capacity $Q_{\text{E,C}}$ is intended (`Papers.arxiv_2110_08078.pauliSerialEAQuantumCapacity`).

## Source & Attribution

- **Title**: *The Entanglement-Assisted Communication Capacity over Quantum Trajectories*
- **Author(s)**: Daryus Chandra, Marcello Caleffi, Angela Sara Cacciapuoti
- **Copyright**: Copyright © 2021 Daryus Chandra, Marcello Caleffi, Angela Sara Cacciapuoti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08078 (`arXiv:2110.08078v2`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all definitions, propositions, corollaries, remarks, appendix derivations, and capacity bounds in Sections III–V and Appendices A–B of `arXiv:2110.08078v2`, built inside `namespace Papers.arxiv_2110_08078` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Specifically:
- Quantum channels and single-qubit Pauli channels are represented via `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`), `CStarMatrix.krausMap` (`PaperLib.Analysis.OperatorSpace.Choi`), and `QuantumInformation.pauli{X,Y,Z}Mat` / `TauCeti.pauli`.
- Classical communication capacities over superdense coding and bit-marginal channels are evaluated through `InformationTheory.DiscreteChannel` and `InformationTheory.infoCapacity` (`PaperLib.InformationTheory.ChannelCapacity.Defs`).
- For Section V.B, the entanglement-assisted quantum capacity formulas $Q_E = C_E / 2$ (Corollaries 7–8) and the unassisted / two-way entanglement-assisted bounds $Q_{LB}(p)$ and $Q_{UB}(p)$ (Eqs. 52–53) are formalized directly by their closed-form expressions from Section V.B, and proved to satisfy $Q_{\mathrm{E, C}} \le Q_{\mathrm{E, B}}$, $Q_{\mathrm{E, C}} \le Q_{\mathrm{E, Q}}$, and $Q_{LB}(p) \le Q_{\mathrm{E, Q}}(p) \le Q_{UB}(p)$ for $p \in [0, 1]$.

Two localized Case-1 discrepancies and two minor typographical slips in `arXiv:2110.08078v2` are resolved with explicit disproofs and adjusted formulations proved under standard Lean axioms and logged in `## Formalization Notes`: (i) in Eq. (9) and Fig. 3 (`main.tex:190,195`), `(X_A Z_A ⊗ I_B) |\Phi^+\rangle = -|\Psi^-\rangle \neq |\Psi^-\rangle` (`pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState_ne`), whereas `(Z_A X_A ⊗ I_B) |\Phi^+\rangle = |\Psi^-\rangle` matches the `(Z)^{b_0}(X)^{b_1}` definition and the global phase `-1` cancels on `bellDensity 3`; and (ii) Remark 7 (`main.tex:656–658`) fails at the `[0, 1]^2` boundary points `(0, 3/4)` and `(3/4, 0)` (`depolarizingSwitchEACapacity_boundary_zero_witness`, `not_forall_depolarizingSwitchEACapacity_pos`), repaired via `depolarizingSwitchEACapacity_pos` on `(0, 1]^2`, `depolarizingSwitchEACapacity_self_pos` along `p = q \in [0, 1]`, and `depolarizingSwitchEACapacity_pos_iff` on `[0, 1]^2 \setminus \{(0, 3/4), (3/4, 0)\}` (plus minor notation slips in the proof of Corollary 5 at `main.tex:610` and the prose of Corollary 7 at `main.tex:678`). All downstream capacities and bounds remain intact.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Content |
|:--- |:--- |:--- |
| Section III.A | `Papers/arxiv_2110_08078/QuantumChannels.lean` | Pure/mixed states, Kraus operators & completeness (Def. 1), random unitary channels, extended channels |
| Sections III.A–III.B | `Papers/arxiv_2110_08078/PauliSuperdense.lean` | Pauli channels (Def. 2), Bell states & EPR pair, superdense transitions (Fig. 4(a)), bit marginals (Fig. 4(b)) |
| Section III.C | `Papers/arxiv_2110_08078/SingleChannelCapacity.lean` | Symmetric `infoCapacity` reduction (Def. 3), general Pauli EA capacity (Eq. 19), depolarizing benchmark & Remark 2 |
| Sections IV–V (shared) | `Papers/arxiv_2110_08078/TrajectoryDefs.lean` | Base-2 binary entropy, trajectory coefficients $A_i, A_i^\pm, \alpha$, bottleneck & metric definitions (Defs. 4–6) |
| Section IV.A, App. A | `Papers/arxiv_2110_08078/ClassicalTrajectory.lean` | Classical trajectory channel, Proposition 1 ($C_{\mathrm{E, C}}$), bottleneck bound $C_{\mathrm{E, C}} \le C_{\mathrm{E, B}}$ |
| Section IV.B, App. B | `Papers/arxiv_2110_08078/QuantumSwitch.lean` | Control-qubit projectors, quantum switch CPTP supermap, Remark 3, collapsed Pauli branches |
| Section IV.B/V, App. B | `Papers/arxiv_2110_08078/SwitchCapacity.lean` | Proposition 2 ($C_{\mathrm{E, Q}}$), 8-outcome discrete channel, weighted-branch formula, $C_{\mathrm{E, C}} \le C_{\mathrm{E, Q}}$, Remark 4 |
| Section V.A.1 | `Papers/arxiv_2110_08078/BitPhaseFlip.lean` | Bit-flip/phase-flip channels, Corollaries 1–2, Remark 5, $G = H(p q)$, golden ratio threshold, $p + q > 1$ region |
| Section V.A.2 | `Papers/arxiv_2110_08078/EntanglementBreaking.lean` | Separable bipartite states, EPR test at $p = 1/2$, Corollaries 3–4, Remark 6, $C_{\mathrm{E, Q}} = 2$, violation on $(0, 1)^2$ |
| Section V.A.3 | `Papers/arxiv_2110_08078/DepolarizingTrajectory.lean` | Depolarizing trajectories, Corollaries 5–6, causal activation at $p = q = 3/4$, positivity (Remark 7), $(1, 1)$ bounds (Remark 8) |
| Section V.B | `Papers/arxiv_2110_08078/QuantumCapacity.lean` | Quantum capacities $Q_E = C_E / 2$, Corollaries 7–8, $Q_{LB} \le Q_{\mathrm{E, Q}} \le Q_{UB}$, quantum $G_Q$ and $V_Q$ bounds |
