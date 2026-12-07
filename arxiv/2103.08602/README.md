# Graph Optimization Perspective for Low-Depth Trotter-Suzuki Decomposition (`arXiv:2103.08602v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, graph-theoretic reductions,
symplectic and Hilbert-space Clifford circuit theory, ultra-greedy scheduling analysis, retracing
construction, and four-qubit synthesis circuit of Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, *"Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition"* (`arXiv:2103.08602v2`). All declarations live in
`namespace Papers.arxiv_2103_08602` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external megatheorems and no conditional conjecture
hypotheses.

## Source & Attribution

- **Title**: *Graph Optimization Perspective for Low-Depth Trotter-Suzuki Decomposition*
- **Author(s)**: Albert T. Schmitz, Nicolas P. D. Sawaya, Sonika Johri, A.Y. Matsuura
- **Copyright**: Copyright © 2021 Albert T. Schmitz, Nicolas P. D. Sawaya, Sonika Johri,
  A.Y. Matsuura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08602 (`arXiv:2103.08602v2`); arXiv quant-ph (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_08602.lean` and
  `Papers/arxiv_2103_08602/*.lean`) and this `README.md` file are an AI-generated mathematical
  formalization adapted from the source preprint. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every mathematical definition, proposition, algebraic identity, graph-optimization reduction,
circuit-synthesis theorem, and worked example in Sections 1–5 of `arXiv:2103.08602v2` is
formalized under standard Lean axioms:

1. **Multi-Qubit Pauli Space, Symplectic Form, Pauli Frames, and Clifford Factor Group
   (Section 3.1, Eqs. 3–13)**:
   - The $2N$-dimensional $\mathbb{F}_2$-vector space $\mathcal{P}_N$ (`PauliSpace`), its
     alternating nondegenerate symplectic bilinear form $\lambda$ (`symplecticForm`,
     `symplecticBilin`, `isAlt_symplecticBilin`, `nondegenerate_symplecticBilin`), and concrete
     Hermitian Pauli operators $P_p$ (`pauliHermitianOp`) on `QuantumInformation.QubitSpace N`
     satisfying $P_p^2 = I$, self-adjointness, $P_p P_q = (-1)^{\lambda(p, q)} P_q P_p$, and
     $P_r P_p P_r = (-1)^{\lambda(p, r)} P_p$.
   - Pauli frames $\mathcal{B}_N$ (`PauliFrame`), `originFrame`, the symplectic basis expansion
     (`pauli_eq_sum_frame_expansion`, Eq. 8), the symplectic group `SymplecticAut N` (isomorphic to
     `Matrix.symplecticGroup (Fin N) (ZMod 2)` via `symplecticAutEquivMatrixSymplecticGroup`) and
     its regular action on $\mathcal{B}_N$ (`existsUnique_symplecticAut_smul_eq`,
     `frameEquivSymplecticAut`, Eqs. 9 & 11), `SignedPauliFrame`, uniqueness of the residual Pauli
     operator (`residualPauli`, `existsUnique_symplecticForm_eq_signs`), and Hilbert-space Clifford
     conjugation `CliffordConj` modulo Pauli unitaries and $U(1)$ phases (Eqs. 10, 12–13).
2. **Clifford Generators, $\mathrm{PFG}_N$, Symplectic Generation, and PoPR Circuit Synthesis
   (Sections 3.2–3.3.2, Eqs. 14–21)**:
   - Backward and forward actions of $\mathrm{CX}_{ij}$, $\mathrm{H}_i$, $\mathrm{P}_i$,
     $\mathrm{K}_i = \mathrm{H}_i \mathrm{P}_i \mathrm{H}_i$, and $\mathrm{SWAP}_{ij}$, the
     three-CNOT SWAP decomposition (`swapGate_eq_cxGate_comp`, Eq. 16), and the forward-backward
     conjugation law (`PfgGate.apply_eq_conj`, Eq. 14).
   - The Pauli Frame Graph `pauliFrameGraph N`, path-independence of `gateListSymplecticAut`,
     connectedness (`connected_pauliFrameGraph`), and generation of the full symplectic group
     $\mathrm{Sp}(2N, \mathbb{F}_2)$ (`closure_pfgGenerators_eq_top`).
   - Banach-algebra Pauli rotations `pauliRotationCLM` and `pauliRotationUnitary` on
     `QubitSpace N`, single-qubit $Z$-rotation conjugation equivalence
     (`pauliRotationCLM_eq_conj_pauliZ_iff`, `pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc`,
     Eq. 18; see `## Formalization Notes` below for the $\theta = 0$ boundary case), residual Pauli
     push-through (`pauliRotationCLM_mul_pauliHermitianCLM`, Eq. 19), elementary Clifford unitaries
     `pQubitUnitary`, `hQubitUnitary`, `cxQubitUnitary`, closed-cycle PoPR circuit reduction
     (`exists_signs_poprUnitary_eq_residualPauli_mul_circuit`,
     `exists_signs_poprUnitary_and_circuit_eq_signedResidualPauli`, Eqs. 13 & 20), sign-free
     pure-CNOT cycle synthesis (`poprUnitary_eq_poprCircuitCLM_of_cnot_cycle`), commuting Pauli
     Hamiltonians (`exp_pauliHamiltonianCLM_eq_poprUnitary`, Eq. 21), general non-commuting first-
     and second-order Trotter-Suzuki error bounds
     (`norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1`,
     `norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2`,
     `norm_exp_pauliHamiltonianCLM_sub_firstOrderPopr_isBigO`,
     `norm_exp_pauliHamiltonianCLM_sub_secondOrderPopr_isBigO`), `IsTrotterPath`, `IsTrotterCycle`,
     and `pfgShopperInstance`.
   - General $\mathrm{Clifford} + R_Z$ to PoPR conversion (Section 3.3.2, Use-case II):
     `CliffordRzGate`, `cliffordRzCircuitCLM`, signed Pauli frame realization and phase
     uniqueness (`RealizesSignedFrame`, `realizesSignedFrame_unique`, Eqs. 12–13), and
     non-cycle factorization (`exists_popr_and_signedFrame_of_cliffordRzCircuit`,
     `poprCircuitCLM_eq_signedFrame_mul_popr`).
3. **Traveling Shopper Problem, Coarse-Grained Graph $[\mathrm{PFG}_N]$, Relative Support, and
   Nine Two-Qubit Entangling Gates (Section 4 & Figure 3, Eqs. 22–25)**:
   - `TravelingShopperInstance`, valid shopper tours, and the exact cost-preserving reduction from
     the Traveling Salesman Problem under unique-store availability (`tspToShopperInstance`).
   - The non-entangling subgroup `nonEntanglingSubgroup N`, `EquallyEntangled`, the quotient type
     `EEF N`, the coarse-grained graph `coarsePFG N` (Eq. 22), connectedness
     (`connected_coarsePFG`), and non-normality of `nonEntanglingSubgroup N` for $N \ge 2$
     (`not_normal_nonEntanglingSubgroup`).
   - Relative support `relSupport` (Eq. 23) and all four items of **Proposition 1** (Section 4):
     faithfulness (`relSupport_eq_zero_iff`), subadditivity (`relSupport_add_le`),
     $\cancel{E}_N$-invariance (`relSupport_eq_of_equallyEntangled`), and exact minimum distance
     $\mathrm{Supp}(p, B) - 1$ in `coarsePFG N` for every $p \ne 0$
     (`relSupport_sub_one_isMinWalkLength_coarsePFG`, `sInf_coarsePFGWalkLengths`,
     `dist_coarsePFG_isMin_relSupport_sub_one`; see `## Formalization Notes` below for the $p = 0$
     boundary case).
   - All nine two-qubit entangling gates `tqeGate` (`2qEdef.tex`), the $\mathrm{CX}_{01}$ vs.
     $\mathrm{CZ}_{01}$ separation on $B_0$ (Eqs. 24–25), and the exact coordination number
     `(coarsePFG N).degree c = 9 * (N * (N - 1) / 2)` (`degree_coarsePFG`).
4. **Ultra-Greedy Heuristic, Retracing, and Exact Four-Qubit Synthesis (Sections 2 & 5, Figure 1,
   Eqs. 1–2 & 26)**:
   - Local axis classification, $\mathcal{O}(1)$ local support update
     (`deltaSupport_tqeGate_eq_local`),
     the **four-of-nine support reduction theorem** (`card_tqeGate_support_reduction_eq_four`),
     ASAP scheduling (`QubitSchedule`, `scheduleSingleQubitGate`, `circuitDepth`, `gatePace`), the
     ultra-greedy cost metric `ultraGreedyCost` (Eq. 26), well-founded lexicographic termination
     (`greedyMeasure`, `exists_tqeMove_relSupport_sub_one_and_greedyMeasure_lt`), and the
     complete ultra-greedy search loop (`GreedyAction`, `ultraGreedyRun`, `IsUltraGreedyTrace`,
     `isUltraGreedyTrace_ultraGreedyRun`, `greedyActionsRotations_perm_ultraGreedyRun`,
     `exists_prefix_rotate_of_mem_ultraGreedyRun`).
   - Compilation from `ultraGreedyRun` to $\mathrm{PFG}_N$ walks (`controlConjugateGates`,
     `targetConjugateGates`, `tqeMoveToPfgGates`, `axisToPfgGates`, `ultraGreedyPfgPath`),
     Trotter-path soundness (`isTrotterPath_ultraGreedyPfgPath`), retraced Trotter cycles and
     Traveling Shopper tours (`isTrotterCycle_retrace_ultraGreedyPfgPath`,
     `isValidShopperTour_retrace_ultraGreedyPfgPath`), and weighted-Hamiltonian second-order
     PoPR synthesis (`ultraGreedyRawSchedule`, `forwardSynthesizedTerms_ultraGreedyRawSchedule_perm`,
     `exists_signs_ultraGreedy_retrace_circuit`,
     `exists_signs_ultraGreedy_retrace_exp_of_commute`).
   - Cycle completion via `retraceGates` (`isTrotterCycle_retraceGates`), second-order
     Suzuki-Trotter circuit synthesis (`retraceRawSchedule`,
     `exists_signs_retrace_circuit_eq_secondOrderTrotter`), commuting angle doubling
     (`poprUnitary_retrace_eq_double_of_commute`), and non-cancellation of retracing without sign
     reversal (`poprUnitary_retrace_singleton_ne_one`).
   - Complete verification of the four-qubit commuting Hamiltonian and 8-CNOT / ASAP depth-8
     circuit of Section 2 and Figure 1 (`circeg.tex`): linear dependence
     `exZall_eq_exZ01_add_exZ23`, all intermediate frames (`exFrame1_s`, `exFrame2_s`,
     `exFrame3_s`), cycle closure (`isTrotterCycle_exAllGates`), ASAP depth `8`
     (`circuitDepth_exSchedule`), and exact Hilbert-space unitary synthesis
     (`poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM`).

### Section 6: Physical Benchmark Models and Empirical Plots

Section 6 (`ham_definitions.tex` and `ham_results_subsection.tex`) summarizes four standard
physical test-input families (Fermi-Hubbard, cis-polyacetylene STO-3G molecular integrals from
Avogadro/Psi4/OpenFermion, Bose-Hubbard, and Franck-Condon vibronic oscillators) and reports
empirical C++ gate-count, circuit-depth, and NERSC wall-clock benchmark plots comparing heuristic
runs across parameter values of $c$. Those subsections state no mathematical theorems, lemmas, or
proofs and are outside the scope of theorem formalization.

## Formalization Notes

1. **Boundary condition $p \ne 0$ in Proposition 1, item 4 (`circsynth_paper.tex`, lines 375 and
   380, `arXiv:2103.08602v2`):** Proposition 1 quantifies over all $p \in \mathcal{P}_N$, including
   the identity operator $p = I$ ($0 \in \mathcal{P}_N$) explicitly referenced in item 1
   ($\mathrm{Supp}(p, B) = 0 \iff p = I$). Since every Pauli frame $B = \{(s_i, \tilde s_i)\}$
   satisfies $\lambda(s_i, \tilde s_i) = 1$, no frame contains $0$, so no walk in $[\mathrm{PFG}_N]$
   can reach a frame containing $0$ (and $\mathrm{Supp}(0, B) - 1 = -1$ in $\mathbb{Z}$).
   Formalized in `CoarseDistance.lean` via the counterexamples `not_eefContainsPauli_zero` and
   `not_exists_walk_coarsePFG_zero_two` (plus `relSupport_zero_originFrame_two_sub_one`) together
   with the exact repaired distance theorem `dist_coarsePFG_isMin_relSupport_sub_one` under $p \ne 0$.
2. **Inline $Z_2$ expansion in `exFrame1` (`circsynth_paper.tex`, line 137, `arXiv:2103.08602v2`):**
   After the first parallel CNOT layer of Figure 1, the frame is `exFrame1 = (Z_0, Z_0 Z_1, Z_2 Z_3, Z_3)`.
   The inline prose writes $Z_1 Z_2 = Z_0 \times Z_0 Z_1 \times Z_2$ and
   $Z_0 Z_3 = Z_0 \times Z_2 \times Z_2 Z_3$ using $Z_2$, whereas $Z_2 \notin \mathrm{exFrame1}$
   (`not_mem_pauliZ_two_exFrame1`). The unique expansions in `exFrame1` are
   $Z_1 Z_2 = Z_0 \cdot (Z_0 Z_1) \cdot (Z_2 Z_3) \cdot Z_3$ (`exZ12_eq_sum_exFrame1`, relative
   support `4` in `relSupport_exZ12_exFrame1`) and $Z_0 Z_3 = Z_0 \cdot Z_3$ (`exZ03_eq_sum_exFrame1`,
   relative support `2` in `relSupport_exZ03_exFrame1`), matching the paper's subsequent statement
   that one additional CNOT suffices to compute $Z_0 Z_3$.
3. **Conjugation order in the forward-backward gate equivalence (`circsynth_paper.tex`, line 271,
   `arXiv:2103.08602v2`):** Under the frame-to-Clifford convention $B = V_B^\dagger B_0 V_B$
   (Eq. 12) and the backward/forward definitions $B \mapsto V_B^\dagger V_g^\dagger B_0 V_g V_B$
   and $B \mapsto V_g B V_g^\dagger$ (Eq. 14), the inline identity on line 271 writes
   $V_g^{\text{backward}} = (V_B V_g V_B^\dagger)^{\text{forward}}$. Substituting
   $B = V_B^\dagger B_0 V_B$ shows that $(V_B V_g V_B^\dagger) B (V_B V_g^\dagger V_B^\dagger)$
   does not cancel $V_B$ against $V_B^\dagger$; the exact unitary identity is
   $V_g^{\text{backward}}(B) = (V_B^\dagger V_g^\dagger V_B)^{\text{forward}}(B)$
   (`CliffordCircuits.lean:backward_conj_eq_forward_conj_unitary`), with symplectic counterpart
   $(\gamma_B \gamma) \cdot B_0 = (\gamma_B \gamma \gamma_B^{-1}) \cdot B$
   (`ElementaryGates.lean:backward_eq_forward_conj`). The literal order fails already on one qubit
   for $V_B = \mathrm{H}_0 \mathrm{P}_0$ and the Hermitian gate $V_g = \mathrm{H}_0$, as proved at
   both the symplectic level (`ElementaryGates.lean:not_backward_eq_rev_conj_symplectic`) and the
   Hilbert-space unitary level (`CliffordCircuits.lean:not_backward_conj_eq_literal_forward_unitary`,
   even up to any scalar multiple).
4. **Boundary condition $\theta \ne 0$ in Eq. (18) (`circsynth_paper.tex`, line 319,
   `arXiv:2103.08602v2`):** Eq. (18) states that for $\theta \in (-\pi, \pi]$,
   $V^\dagger e^{-i\frac{\theta}{2} Z_j} V = e^{-i\frac{\theta}{2} P_p}$ holds if and only if
   $V^\dagger Z_j V = P_p$. While the backward implication ($\Leftarrow$) holds unconditionally
   for every $\theta \in \mathbb{R}$ (`PauliRotations.lean:conj_pauliRotationCLM`), at
   $\theta = 0$ both sides equal the identity operator for every unitary $V$ and every
   $p \in \mathcal{P}_N$, so the forward implication ($\Rightarrow$) fails when
   $\sin(\theta / 2) = 0$. Formalized in `PauliRotations.lean` with the exact necessary and
   sufficient guard `Real.sin (θ / 2) ≠ 0` (`pauliRotationCLM_eq_conj_pauliZ_iff`), and
   specialized to $\theta \in (-\pi, \pi]$ with $\theta \ne 0$
   (`pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc`).

## Module Map

| Module | Source sections (`circsynth_paper.tex`) | Key declarations |
| :--- | :--- | :--- |
| `PauliSpace.lean` | Section 3.1, Eqs. (3)–(4), (10) | `PauliSpace`, `symplecticForm`, `symplecticBilin`, `nondegenerate_symplecticBilin`, `pauliHermitianOp`, `pauliHermitianOp_comp_comm`, `pauliHermitianOp_conj` |
| `PauliFrames.lean` | Section 3.1, Eqs. (5)–(9), (11)–(13) | `PauliFrame`, `originFrame`, `pauli_eq_sum_frame_expansion`, `SymplecticAut`, `symplecticAutEquivMatrixSymplecticGroup`, `frameEquivSymplecticAut`, `SignedPauliFrame`, `residualPauli`, `existsUnique_symplecticForm_eq_signs` |
| `ElementaryGates.lean` | Section 3.2, Eqs. (14)–(16) | `cxGate`, `hGate`, `pGate`, `kGate`, `swapGate`, `swapGate_eq_cxGate_comp`, `hAut`, `pAut`, `kAut`, `cxAut`, `backward_eq_forward_conj`, `not_backward_eq_rev_conj_symplectic`, `cxGate_eq_conj_cxAut`, `closure_swap_eq_range_permToSymplecticAut` |
| `CoarseGraph.lean` | Section 4, Eq. (22) | `TravelingShopperInstance`, `IsValidShopperTour`, `tspToShopperInstance`, `nonEntanglingSubgroup`, `backwardAct`, `EquallyEntangled`, `EEF`, `coarsePFG` |
| `RelativeSupport.lean` | Section 4, Eq. (23), Prop. 1(1)–(3) | `localSupport`, `relSupport`, `relSupport_eq_zero_iff`, `relSupport_add_le`, `relSupport_eq_of_equallyEntangled`, `eefRelSupport` |
| `CoarseDistance.lean` | Section 4, Prop. 1(4) | `eefContainsPauli`, `not_exists_walk_coarsePFG_zero_two`, `relSupport_sub_one_isMinWalkLength_coarsePFG`, `sInf_coarsePFGWalkLengths`, `coarsePfgShopperInstance` |
| `EntanglingGates.lean` | Section 4.0.1, Fig. 3 (`2qEdef.tex`), Eqs. (24)–(25) | `PauliAxisType`, `tqeGate`, `czGate`, `not_equallyEntangled_cxGate_czGate_originFrame`, `not_normal_nonEntanglingSubgroup`, `TqeMove`, `tqeMoveEquivNeighborSetEEF`, `degree_coarsePFG` |
| `UltraGreedy.lean` | Section 5, Eq. (26) | `localAxisType`, `eq_axisPauli_localAxisType_of_relSupport_eq_one`, `deltaSupport_tqeGate_eq_local`, `card_tqeGate_support_reduction_eq_four`, `QubitSchedule`, `scheduleSingleQubitGate`, `circuitDepth`, `gatePace`, `ultraGreedyCost`, `greedyMeasure`, `GreedyAction`, `ultraGreedyRun`, `IsUltraGreedyTrace`, `isUltraGreedyTrace_ultraGreedyRun`, `greedyActionsRotations_perm_ultraGreedyRun`, `exists_prefix_rotate_of_mem_ultraGreedyRun`, `ultraGreedyRun_rotate_spec_of_split`, `length_ultraGreedyRun_le`, `exists_nondegenerate_isUltraGreedyTrace` |
| `FrameGraph.lean` | Sections 3.2–3.3, Section 4 | `PfgGate`, `applyGateList`, `pauliFrameGraph`, `gateListSymplecticAut_path_independent`, `connected_pauliFrameGraph`, `closure_pfgGenerators_eq_top`, `connected_coarsePFG`, `dist_coarsePFG_isMin_relSupport_sub_one` |
| `CliffordGroup.lean` | Section 3.1, Eqs. (10), (12)–(13) | `pauliUnitary`, `CliffordConj`, `cliffordConj_mul_pauliUnitary`, `signedFrame_conj_pauliZ`, `signedFrame_conj_pauliX`, `existsUnique_pauli_of_cliffordConj_one`, `cliffordConj_same_iff_exists_pauli` |
| `PauliRotations.lean` | Section 3.3, Eqs. (17)–(19) | `pauliRotationCLM`, `pauliRotationUnitary`, `conj_pauliRotationCLM`, `pauliRotationCLM_eq_conj_pauliZ_iff`, `pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc`, `pauliRotationCLM_mul_pauliHermitianCLM`, `norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1`, `norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2` |
| `CliffordCircuits.lean` | Sections 3.2–3.3 | `pQubitUnitary`, `hQubitUnitary`, `cxQubitUnitary`, `gateListQubitUnitary`, `cliffordConj_gateListQubitUnitary`, `exists_pauli_gateListQubitUnitary_of_same_endpoint` |
| `PoprSynthesis.lean` | Sections 3.3–3.3.2, Section 4, Eqs. (12)–(13), (17), (20)–(21) | `poprUnitary`, `PoprCircuitStep`, `poprCircuitCLM`, `exists_signs_poprUnitary_eq_residualPauli_mul_circuit`, `exists_signs_poprUnitary_and_circuit_eq_signedResidualPauli`, `poprUnitary_eq_poprCircuitCLM_of_cnot_cycle`, `pauliHamiltonianCLM`, `exp_pauliHamiltonianCLM_eq_poprUnitary`, `norm_exp_pauliHamiltonianCLM_sub_firstOrderPopr_isBigO`, `norm_exp_pauliHamiltonianCLM_sub_secondOrderPopr_isBigO`, `CliffordRzGate`, `RealizesSignedFrame`, `realizesSignedFrame_unique`, `exists_popr_and_signedFrame_of_cliffordRzCircuit`, `poprCircuitCLM_eq_signedFrame_mul_popr`, `IsTrotterPath`, `IsTrotterCycle`, `pfgShopperInstance` |
| `TrotterSynthesis.lean` | Section 2 & Fig. 1 (`circeg.tex`), Sections 5–5.1 | `retraceGates`, `isTrotterCycle_retraceGates`, `retraceRawSchedule`, `exists_signs_retrace_circuit_eq_secondOrderTrotter`, `poprUnitary_retrace_eq_double_of_commute`, `poprUnitary_retrace_singleton_ne_one`, `tqeMoveToPfgGates`, `axisToPfgGates`, `ultraGreedyPfgPath`, `isTrotterPath_ultraGreedyPfgPath`, `isTrotterCycle_retrace_ultraGreedyPfgPath`, `isValidShopperTour_retrace_ultraGreedyPfgPath`, `ultraGreedyRawSchedule`, `forwardSynthesizedTerms_ultraGreedyRawSchedule_perm`, `exists_signs_ultraGreedy_retrace_circuit`, `exists_signs_ultraGreedy_retrace_exp_of_commute`, `exCircuitSteps`, `isTrotterCycle_exAllGates`, `circuitDepth_exSchedule`, `poprCircuitCLM_ex_eq_exp_pauliHamiltonianCLM`, `exists_nondegenerate_isTrotterCycle`, `exists_nondegenerate_realizesSignedFrame`, `exists_nondegenerate_tspToShopperInstance` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_08602
```
