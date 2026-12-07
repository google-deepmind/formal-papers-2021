# Divide-and-Conquer Verification Method for Noisy Intermediate-Scale Quantum Computation (`arXiv:2109.14928`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a Lean 4 formalization of every mathematical definition, identity, concentration
bound, and theorem in:

> Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki Morimae, and Seiichiro Tani,
> *Divide-and-conquer verification method for noisy intermediate-scale quantum computation*,
> `arXiv:2109.14928`, DOI: `10.22331/q-2022-07-07-758`.

All declarations live in `namespace Papers.arxiv_2109_14928` and are exported through
[Papers/arxiv_2109_14928.lean](Papers/arxiv_2109_14928/). Every theorem is proved without `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Divide-and-conquer verification method for noisy intermediate-scale quantum computation*
- **Author(s)**: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki Morimae, Seiichiro Tani
- **Copyright**: Copyright © 2021 Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki Morimae, Seiichiro Tani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14928 (`arXiv:2109.14928v3`); DOI: https://doi.org/10.22331/q-2022-07-07-758
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Coverage |
| :--- | :--- |
| [SparseState.lean](Papers/arxiv_2109_14928/SparseState.lean) | Section II (Definitions 1 & 2, linear-chip denseness bound), Section III.A (generalized stabilizers, Eq. `(1)`) |
| [SpaceDivision.lean](Papers/arxiv_2109_14928/SpaceDivision.lean) | Section III.B (bipartite cross-`CZ` decomposition, Bravyi–Smith–Smolin decomposition, Eqs. `(2)`–`(6)`), Appendix A (Eq. `(A1)`) |
| [TimeDivision.lean](Papers/arxiv_2109_14928/TimeDivision.lean) | Section III.C (Clifford family `C_l`, Eq. `(7)`, observable `B` and outcome `β`), Appendix B (Eqs. `(B1)`–`(B3)`) |
| [DiamondNorm.lean](Papers/arxiv_2109_14928/DiamondNorm.lean) | Section III.D (CPTP channels, Choi–Kraus theorem, Schatten 1-norm Kronecker multiplicativity, diamond norm & exact tensor multiplicativity, telescoping error bounds, Eq. `(8)`) |
| [SampleComplexity.lean](Papers/arxiv_2109_14928/SampleComplexity.lean) | Section III.C–D (Algorithm 1 as a nested finite `PMF`, Hoeffding bounds, Eqs. `(9)`–`(13)`, Theorem 1 in decomposition and circuit forms, explicit non-asymptotic and asymptotic copy-count bounds) |
| [Examples.lean](Papers/arxiv_2109_14928/Examples.lean) | Section IV (linear-graph elementary gate threshold, Fig. 5 circuit identities, `CZ \|+⟩^{⊗ 2}` cross-term reduction, Eq. `(14)`, stabilizers, depolarizing CPTP channel, and non-degenerate non-vacuity witness for Theorem 1) |

## Mapping of Paper Results to Lean Declarations

All declarations below are prefixed by `Papers.arxiv_2109_14928.`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1: Sparse quantum computing chip (`\label{sparse}`, lines 149–158) | `edgeCut`, `IsSparseChipFamily`, `linearChipGraph`, `isSparseChipFamily_linearChipGraph` |
| Definition 2: Denseness & sparse states (`\label{sparse2}`, lines 166–177) | `czGate`, `singleQubitAndCZGateSet`, `isCrossCZ`, `czCutCount`, `balancedPartitions`, `circuitDenseness`, `ChipLayer`, `flattenLayers`, `czCutCount_flattenLayers_le`, `circuitDenseness_flattenLayers_le` |
| Generalized stabilizers & Eq. `(1)` (`\label{sampling1}`, lines 187–200) | `allZeroKet`, `targetState`, `pureStateFidelity`, `pureStateFidelity_mem_Icc`, `genStabilizer`, `genStabilizer_eval_targetState`, `genStabilizer_comm`, `genStabilizerProd`, `pureState_targetState_eq_prod`, `pureState_targetState_eq_sum`, `fidelity_eq_avg_re_trace_genStabilizerProd` |
| Alternating cross-`CZ` decomposition (lines 208–216) | `crossCZ`, `BipartiteCZDecomp`, `exists_bipartiteCZDecomp_of_isOver` |
| Bravyi–Smith–Smolin decomposition & Eqs. `(2)`–`(6)` (`\label{Vi}`–`\label{cross}`, lines 220–254) | `cz_twoQubit_eq_sum`, `crossCZ_eq_sum_kronecker`, `BipartiteCZDecomp.decompV`, `BipartiteCZDecomp.decompW`, `BipartiteCZDecomp.decompQ`, `BipartiteCZDecomp.unitary_eq_sum_kronecker`, `BipartiteCZDecomp.stabilizer_eq_sum_cross`, `BipartiteCZDecomp.crossTerm`, `BipartiteCZDecomp.abs_crossTerm_le_one`, `BipartiteCZDecomp.avg_crossTerm_eq` |
| Appendix A & Eq. `(A1)` (`\label{A}`, lines 686–710) | `controlledUnitary`, `circuitLeftU`, `circuitRightV`, `circuitAB`, `circuitAB_eq_mul`, `alphaSign`, `alphaObservable`, `trace_alphaObservable_circuitAB`, `expect_alpha_pureState` |
| Clifford family `C_l` (Eq. `(7)`, lines 281–286) & observable `B` | `pauliY`, `phaseS`, `cliffordOp`, `ignoreAncilla1`, `ancilla1Obs`, `ancilla2Prep`, `dividedGate1`, `dividedGate2`, `betaSign`, `betaObservable`, `betaPOVM`, `expect_betaSign_basis_measureDensity` |
| Appendix B & Eqs. `(B1)`–`(B3)` (`\label{B}`, lines 711–750) | `two_by_two_pauli_expansion`, `measure_prepare_tensor_identity`, `time_division_expectation_eq_crossTerm` |
| CPTP channels, diamond norm multiplicativity & Eq. `(8)` (`\label{diamond}`, lines 342–386) | `Superoperator`, `IsCPTP`, `IsCPTP.exists_kraus`, `isCPTP_of_kraus`, `traceNorm_kronecker`, `diamondNorm`, `diamondNorm_tensor`, `diamondNorm_eq_one_of_isCPTP`, `diamondNorm_tensor_sub_le`, `diamondNorm_comp_sub_le`, `diamondNorm_composeChannels_sub_le`, `abs_re_trace_sub_mul_observable_le_traceNorm`, `abs_expect_beta_sub_le_two_mul_diamond` |
| Algorithm 1 & Hoeffding bounds (Eqs. `(9)`–`(13)`, `\label{bound1}`–`\label{condition2}`, lines 302–326, 391–480) | `stepBetaPMF`, `stepAlphaPMF`, `stepACPMF`, `algorithm1PMF`, `betaTilde`, `stabEstimate`, `algorithm1Estimate`, `algorithm1_copy_count`, `stepBeta_prob_ge`, `stepAlpha_prob_ge`, `stepAC_prob_ge`, `algorithm1_prob_ge`, `hoeffdingParam`, `sampleCountReal`, `sampleCount`, `condition1_holds`, `condition2_holds` |
| **Theorem 1** (`\label{theorem}`, lines 329–339) & sample-complexity bounds (lines 476–480) | `theorem_divide_and_conquer_verification_decomp`, `theorem_divide_and_conquer_verification`, `sampleCount_le_nonasymptotic`, `totalCopies_le_nonasymptotic`, `totalCopies_le_of_one_le`, `totalCopies_poly_of_log_denseness` |
| Section IV: Linear-graph gate threshold, Fig. 5 identities, `CZ \|+⟩^{⊗ 2}` Eq. `(14)`, stabilizers (lines 488–536) | `linear_graph_gate_count`, `linear_graph_elementary_gate_bound`, `controlledHadamard`, `twoQubitCZ`, `fig5_cz_identity`, `fig5_ch_identity`, `twoQubitGraphCircuit`, `twoQubitGraphDecomp`, `twoQubitGraphDecomp_unitary_eq_reindexed`, `twoQubitGraphState_cross_reduction`, `twoQubitGraphState_fidelity_eq`, `twoQubitGraphState_stabilizers` |
| Depolarizing CPTP noise model & Theorem 1 non-vacuity witness | `depolarizingChannel`, `isCPTP_depolarizingChannel`, `diamondNorm_unitaryChannel_sub_depolarizingChannel_le`, `depolarizingChannel_ne_unitaryChannel`, `theorem_divide_and_conquer_verification_nonvacuous` |

## Upstream Libraries Reused

- **CslibFrontier (`Cslib.Quantum`)**: `Qubits`, `ket`, `pauliX`, `pauliZ`, `Gate`, `Gate.hadamard`,
  `Gate.controlled`, `PlacedGate`, `Circuit`, `Circuit.IsOver`, `Circuit.matrix`, `place`,
  `unitaryEquiv`, `IsDensityMatrix`, `pureState`, `POVM`, `POVM.basis`, `POVM.ofObservable`,
  `POVM.half_sum_abs_densityProb_sub_le_traceDistance`, `traceDistance`, `traceNorm_kraus_le`,
  `Matrix.traceNorm`, `Matrix.traceNorm_eq_max_re_trace`, `Matrix.traceNorm_isometry_conj`.
- **CslibFrontier (`Cslib.Probability.PMF`)**: `PMF.pi`, `PMF.uniformOfFintype`,
  `PMF.pi_abs_sum_div_sub_sum_mul_ge_le`, `PMF.uniform_abs_sum_div_sub_expect_ge_le`,
  `PMF.toOuterMeasure_toReal_add_compl`, `PMF.toOuterMeasure_toReal_eq_sum_ite`,
  `PMF.sum_bind_mul`, `PMF.sum_map_mul`.
- **Mathlib**: `SimpleGraph`, `Matrix.unitaryGroup`, `Matrix.PosSemidef`, `Matrix.IsHermitian`,
  `Matrix.kroneckerMap`, `CFC.sqrt`, `PMF`, `Real.exp`, `Real.log`, `Nat.ceil`.

## Modeling Notes

- In Theorem 1, the real inequality `n / 2 ≤ m` (`main.tex:332`) is expressed over `ℕ` as the exact
  equivalent inequality `n ≤ 2 * A.card` (ensuring `Aᶜ.card + 1 ≤ A.card + 1` for both even and odd
  `n`, rather than integer floor division).
- The copy-count parameter `T = ⌈(4 / ε_h²) log(640 / (δ ε_h⁴))⌉` (`sampleCount`) is formalized
  with both a universal non-asymptotic upper bound (`totalCopies_le_nonasymptotic`, valid for all
  `D : ℕ` and `0 < ε, δ < 1`) and the paper's asymptotic scaling
  `O((2^{12 D} / ε⁶) (D + log(1 / (δ ε⁴)))³)` (`totalCopies_le_of_one_le`, valid whenever
  `1 ≤ D + log(1 / (δ ε⁴))`, and `totalCopies_poly_of_log_denseness` yielding polynomial sample
  complexity when `D = O(log n)`).
- Section IV also includes experimental device numbers from running the simplified 2-qubit circuits
  on the IBM Manila 5-qubit processor (Appendix C); those empirical hardware counts are outside the
  scope of mathematical theorem proving, while every mathematical identity and threshold in
  Section IV is formally verified in [Examples.lean](Papers/arxiv_2109_14928/Examples.lean).
