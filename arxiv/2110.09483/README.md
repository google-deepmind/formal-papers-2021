# Evaluating NISQ Devices with Quadratic Nonresidues (`arXiv:2110.09483`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, quantum and classical algorithms, explicit
4-qubit `p = 17` benchmark circuits, reversibility analysis, and Pearson chi-square uniformity
test from Thomas G. Draper, *Evaluating NISQ Devices with Quadratic Nonresidues*
(`arXiv:2110.09483`). All formalized results are proved without `sorry` under standard Lean
axioms.

## Scope

All mathematical definitions, lemmas, equations, quantum circuits, complexity-theoretic results,
and statistical test definitions in `main.tex` (Sections 2–9 and 11)
are formalized in `namespace Papers.arxiv_2110_09483`. Experimental NISQ hardware benchmark data
collected across IBM, IonQ, Honeywell, and Rigetti devices during Summer 2021 (Section 10,
Table 2, Figures 12–14) and the unincluded external appendix listing `qnr17_nn.qasm` are empirical
measurement records outside the formal proof scope.

## Source & Attribution

- **Title**: *Evaluating NISQ Devices with Quadratic Nonresidues*
- **Author(s)**: Thomas G. Draper
- **Copyright**: Copyright © 2021 Thomas G. Draper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09483 (`arXiv:2110.09483v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2110_09483.NumberTheory` | §§2, 7 | Quadratic residues/nonresidues, Legendre & Jacobi symbols, Lemma 1, Lemma 2, Fermat primes |
| `Papers.arxiv_2110_09483.GroverAmplification` | §§3, 4 | Grover diffusion, complex-phase amplification, uniform QNR output law, `p = 41, N = 64` example |
| `Papers.arxiv_2110_09483.FermatAmplification` | §7 | Fermat prime angles (`π`, `π/2`), Algorithm 3 ancilla circuit, balanced permutation existence |
| `Papers.arxiv_2110_09483.ComplexityEQP` | §§5, 6.2, 9 | Algorithm 1 uniform `EQP_C` family (`QNR ∈ EQP_C`), Algorithm 2 (`3/4` & `1 - 2^{-(k+1)}`), Algorithm 4 (`P/poly`), `RP ⊆ P/poly` |
| `Papers.arxiv_2110_09483.Circuit17` | §§8, 9, 11 | Table 1, cubic `I_17`, 2-Toffoli lower bound & optimum, `√T` symmetric-polynomial Grover gate (18 NN CNOTs), forward-path removal, reduced QNR17 circuit, reversibility attack, Pearson `χ²(7)` test |
| `Papers.arxiv_2110_09483` | All | Public umbrella re-exporting all five submodules |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2110_09483.*`) |
| :--- | :--- |
| Def. 1 (`main.tex:320-324`) | `IsQuadResidue`, `IsQuadNonresidue`, `isQuadResidue_iff_isSquare_zmod`, `isQuadNonresidue_iff_not_isSquare_zmod` |
| Def. 2 & Legendre/Jacobi (`main.tex:326-352`) | `legendreSym_eq_one_iff_isQuadResidue`, `legendreSym_eq_neg_one_iff_isQuadNonresidue`, `legendreSym_eq_zero_iff_modEq`, `legendreSym_trichotomy`, `jacobiSym_eq_legendreSym` |
| Eqs. `\ref{pos}`, `\ref{neg}`, `\ref{qnr1}`, `\ref{qnr2}` (`main.tex:370-391`) | `card_quadResidues_zmod`, `card_quadNonresidues_zmod`, `card_quadResidues_Ico`, `card_quadNonresidues_Ico`, `legendreSym_neg_one_eq_pow`, `legendreSym_two_eq_pow`, `neg_one_or_two_isQuadNonresidue_of_mod_eight_ne_one` |
| Lemma 1 (`main.tex:394-412`) | `card_even_qnr_eq_card_odd_qnr_Ico`, `card_even_qnr_Ico`, `card_odd_qnr_Ico`, `card_even_qnr_range`, `card_odd_qnr_range`, `lt_sub_one_of_qnr_of_mod_four_eq_one` |
| Lemma 2 (``, `main.tex:421-428`) | `legendreSym_prime_eq_mod`, `isQuadNonresidue_prime_iff_mod`, `three_isQuadNonresidue_of_mod_four_and_three` |
| §3.1 Grover diffusion (`main.tex:441-468`) | `hadamardLayer`, `eval_hadamardLayer_ket`, `eval_hadamardLayer_self`, `amplitudeMean`, `zeroPhaseFlipGate`, `groverDiffusion`, `eval_groverDiffusion_apply`, `eval_groverDiffusion_neg_apply` |
| §4 Complex-phase QNR amplification (`main.tex:475-570`) | `qnrIndicator`, `qnrRotationAngle`, `cos_qnrRotationAngle`, `qnrPhaseFactor`, `qnrPhaseFactor_eq_two_step`, `qnrAmplifyCircuit`, `qnrRotatedState_mean`, `qnrAmplify_eval_neg_apply`, `qnrAmplify_prob_apply`, `qnrAmplify_measureProb_qnr`, `qnrAmplify_measure_eq_uniform` |
| §4.1 Worked example `p = 41, N = 64` (`main.tex:492-530`) | `example41_cos_theta`, `example41_sin_theta`, `example41_rotated_amplitude_even`, `example41_rotated_amplitude_odd`, `example41_mean`, `example41_final_prob` |
| §5 Algorithm 1 & `QNR ∈ EQP_C` (``, `main.tex:573-634`) | `qnrBitWidth`, `qnrBitWidth_spec`, `euler_powMod_eq_sub_one_iff_qnr`, `computableInPolyTime_qnrLtBitsFn`, `isAlgebraic_exp_qnrRotationAngle`, `UniformEQPQNRAlgorithm`, `qnr_in_EQP_C` |
| §6.2 Algorithm 2 & `k`-query bound (``, `main.tex:687-750`) | `singleJacobiQNR`, `singleJacobiQNR_apply`, `singleJacobiQNR_success_prob`, `kJacobiQNR`, `kJacobiQNR_one`, `kJacobiQNR_success_prob` |
| §7 Fermat primes & Algorithm 3 (``, `main.tex:757-836`) | `fermatNumber`, `exists_eq_two_pow_of_prime_two_pow_add_one`, `fermatNumber_zero_prime`..`fermatNumber_four_prime`, `fermat_full_width_angle`, `fermat_reduced_width_angle`, `qnrIndicator_fermat_eq`, `fermatQnrAncillaCircuit`, `fermatQnrAncilla_run_apply`, `fermatQnrAncilla_measureOut_uniform`, `exists_perm_of_balanced`, `exists_perm_fixing_lsb_of_fermat_qnr` |
| §8.1 `Q_17`, Table 1, cubic `I_17`, 2-Toffoli bound (`main.tex:876-946`) | `qnr17_max_lt_16`, `qnr17_truth_table`, `qnr17_card`, `qnr17_zero_and_allOnes`, `qnr17BitPoly`, `qnr17Indicator_eq_bitPoly`, `qnr17Indicator_two_le_toffoliCount`, `qnr17IndicatorRevGates`, `qnr17IndicatorRevGates_toffoliCount`, `qnr17Perm`, `qnr17Perm_zero`, `qnr17Perm_one` |
| §8.2 Symmetric polynomials & 4-qubit `√T` Grover gate (`main.tex:948-1029`) | `esymm4`, `xor_two_eq_esymm`, `xor_three_eq_esymm`, `xor_four_eq_esymm`, `sum_all_nonzero_linear_combos_eq_esymm`, `prod_add_one_eq_esymm`, `prod_add_one_odd_iff`, `eight_esymm_mod_sixteen`, `phaseSqrtTGate`, `phaseSqrtTGate_sq`, `groverZeroFlip4Ops`, `groverZeroFlip4Ops_nearestNeighbor`, `groverZeroFlip4Ops_gate_counts`, `groverZeroFlip4Circuit`, `eval_groverZeroFlip4Circuit` |
| §8.3 Forward-path removal & reduced QNR17 circuit (`main.tex:1042-1057`) | `eval_ofPerm_hadamardZero`, `eval_qnr17IndicatorCircuit_hadamardZero`, `qnr17ReducedCircuit`, `qnr17Reduced_preDiffusion_eq`, `qnr17ReducedCircuit_run_eq_neg`, `qnr17ReducedCircuit_prob_apply`, `qnr17ReducedCircuit_measure_eq_uniform` |
| §9 `P/poly` advice (Algorithm 4), `RP ⊆ P/poly`, reversibility attack (``, `main.tex:1060-1139`) | `adviceQNR`, `adviceQNR_eq_uniform_qnr`, `rp_subset_ppoly`, `inv_perm_uniform_of_balanced_coord`, `qnr17Perm_symm_uniform_qnr` |
| §11 Pearson chi-square uniformity test (`main.tex:1205-1220`) | `pearsonChiSquare`, `pearsonChiSquare_nonneg`, `pearsonChiSquare_eq_zero_iff`, `pearsonChiSquare_eq_mul_pmf_chiSquare`, `chiSquarePValue`, `chiSquarePValue_mem_Icc`, `chiSquarePValue_antitone`, `chiSquarePValue_of_nonpos` |

## Upstream Libraries Reused

- **Mathlib**: `legendreSym`, `jacobiSym`, quadratic reciprocity (`Mathlib.NumberTheory.LegendreSymbol.*`), `Multiset.esymm` (`Mathlib.RingTheory.MvPolynomial.Symmetric.Defs`), `IsAlgebraic`, `PMF`.
- **TauCeti**: `TauCeti.Probability.chiSquaredMeasure`, `TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure`, `TauCeti.Probability.ae_nonneg_chiSquaredMeasure`, and `Multiset.esymm` lemmas (`TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary`).
- **CSLib / cslib-frontier**: `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `ket`, `measure`, `measureProb`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`, `Gate.phaseT`, `hadamardCodes`, `IsClassical`, `classicalRun`, `classicalUnrun`), `Cslib.Quantum.Reversible` (`samplerClassicalCodes`, `samplerReadout_classicalRun`), `Cslib.Quantum.measureOut`, `Cslib.BitString.equivFin`, `Turing.MultiTapeTM.ComputableInPolyTime` (`powMod`, `binary_size`, `binary_sub'`, `binary_div'`, `binary_lt'`), `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`, `Cslib.Circuits.Boolean.RP_subset_PPolyOn`, `Cslib.Probability.PMF.uniformOfFinset`, and `Cslib.Probability.PMF.chiSquare`.

## Building

```bash
lake build
```
