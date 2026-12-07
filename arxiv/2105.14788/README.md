# Hash Function Based on Controlled Alternate Quantum Walks with Memory (`arXiv:2105.14788v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hash function based on controlled alternate quantum walks with memory*
- **Author(s)**: Qing Zhou, Songfeng Lu
- **Copyright**: Copyright © 2021 Qing Zhou, Songfeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14788 (`arXiv:2105.14788v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes in Lean 4 (`v4.36.0`) all mathematical definitions, algebraic derivations, unitarity claims, hash-construction properties, statistical-indicator identities, amplitude recurrences, and classical time/space complexity theorems of `arXiv:2105.14788v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2105_14788` across the five modules under `Papers/arxiv_2105_14788/`.

Empirical MATLAB simulation measurements reported on the arXiv abstract dataset in Section 4 (hexadecimal example digests in §4.1, Tables 2–4, and Figures 1–2) are experimental outputs rather than mathematical claims and are outside the scope of formal proof; all theoretical formulas, distributions, and identities in §4.2–§4.4 are formalized.

## Module Structure & Source Correspondence

| Module | Paper Section (`main.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2105_14788.Walk` | §2 (`main.tex:146-204`), Eqs. (1)–(8) | `InternalState`, `internalStateEquiv`, `decodeInternal_components`, `coinMatrix`, `coinMatrix_mem_unitaryGroup`, `dirPerm0`, `dirPerm1`, `dirPerm0_encode`, `dirPerm1_encode`, `dirMatrix_mem_unitaryGroup`, `lineShiftEquiv`, `cycleShiftEquiv`, `shiftOp_mem_unitaryGroup`, `stepOp_mem_unitaryGroup`, `walkOp_mem_unitaryGroup`, `norm_walkOp_toEuclideanLin` |
| `Papers.arxiv_2105_14788.Hash` | §3 (`main.tex:208-215`), Table 1 (`main.tex:223-242`) | `QHFMParams`, `initialState`, `initialState_eq_fourTerm`, `norm_initialState`, `finalState`, `norm_finalState`, `nodeProb`, `sum_nodeProb`, `positionPMF`, `positionPMF_apply`, `nodeWord`, `nodeBlock`, `qhfmHash`, `length_qhfmHash`, `qhfm296`–`qhfm120`, `table1_digest_lengths` |
| `Papers.arxiv_2105_14788.Statistics` | §4.2–§4.4 (`main.tex:273-413`), Eqs. (9)–(13) | `changedBits`, `meanChangedBits_eq_mul_meanChangedProb`, `stdChangedBits_eq_mul_stdChangedProb`, `flipCountAt`, `sum_changedBits_eq_sum_flipCountAt`, `meanChangedProb_eq_meanFlipProb`, `mul_meanChangedProb_eq_meanFlipCount`, `meanFlipCount_eq_half_draws_of_meanFlipProb_eq_half`, `meanFlipCount_ideal_ne_half_length`, `padToBytes`, `byteHits`, `byteHits_le`, `sum_expHitCount`, `theoHitMeasure`, `theoHitProb_eq_measure`, `sum_theoHitProb`, `klDivBits`, `klDivBits_nonneg`, `klDivBits_eq_zero_iff`, `expected_abs_sub_uniform`, `expected_singleByteAbsDiff_exact`, `expected_byteAbsDiff_exact`, `expected_byteAbsDiff_approx` |
| `Papers.arxiv_2105_14788.Recurrence` | §5.1 (`main.tex:451-528`), Eqs. (14)–(21) | `state_eq_sum_ket`, `generalCoinOp_toEuclideanLin_ket`, `generalCoinOp_toEuclideanLin_ket_arith`, `generalCoinOp_fourTerm_action`, `qw1m_component_actions`, `qw2m_component_actions`, `qw1mRecurrence`, `qw2mRecurrence`, `qw1m_amplitude_recurrence`, `qw2m_amplitude_recurrence`, `qw1mRecurrence_single_neighbor`, `qw2mRecurrence_single_neighbor`, `classicalWalkSimReal`, `classicalWalkSimReal_eq_finalState`, `finalState_im_eq_zero`, `nodeProb_eq_sum_classicalWalkSimReal_sq` |
| `Papers.arxiv_2105_14788.Complexity` | §5.1–§5.2 (`main.tex:449-540`) | `ArithCost`, `ArithRun`, `initRun_cost`, `initRun_space`, `nodeStepRun_val`, `nodeStepRun_cost`, `nodeStepRun_space`, `cycleStepRun_cost`, `cycleStepRun_space`, `walkRun_val`, `walkRun_cost`, `walkRun_space`, `qhfmRun_val`, `qhfmRun_cost`, `qhfmRun_space`, `qhfmTime_isBigO_Mn`, `qhfmSpace_isBigO_n`, `qhfmTime_fixed_m_isBigO_ML`, `qhfmSpace_fixed_m_isBigO_L`, `johnsonNeighbors`, `length_johnsonNeighbors`, `johnsonWalk`, `johnsonRun`, `johnsonRun_spec`, `johnsonTime_isBigO_Mn2`, `johnsonSpace_isBigO_n`, `qhfmRun_time_isLittleO_johnsonRun_fixed_M`, `qhfmTime_isLittleO_johnsonTime_fixed_M`, `qhfm_end_to_end_witness` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries:

- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `measureProb`, `measure`) and `CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled` (`Cslib.Quantum.oneKronecker`) for the Hilbert space, tensor-product operators, and Born-rule position measurements.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup` and `TauCeti.Analysis.Matrix.EuclideanLin` for unitary norm preservation and Hermitian-involution unitarity.
- `Cslib.Foundations.Data.BitString` and `CslibFrontier.Foundations.Data.BitString.List.Binary` (`Cslib.BitString`, `binaryWord`, `binaryValue`, `ofList`) for fixed-length bitstrings, big-endian node blocks, and zero-prefix byte padding.
- `Mathlib.InformationTheory.Hamming` (`hammingDist`), `Mathlib.InformationTheory.KullbackLeibler.KLFun` (`InformationTheory.klFun`), `Mathlib.Probability.Distributions.Binomial` (`ProbabilityTheory.binomial`), `Mathlib.LinearAlgebra.Matrix.Permutation` (`Equiv.Perm.permMatrix`), and `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`, `Asymptotics.IsLittleO`).

## Formalization Notes

- **Theoretical value of $\overline{T}$ (`main.tex:324`, `arXiv:2105.14788v2`)**: In Section 4.3 (`main.tex:324`), the text states that "The theoretical values of $\overline{T}$ and $Q$ are $(n \times m)/2$ and $50\%$, respectively." Under the paper's standing definitions $\overline{T} = \frac{1}{n \times m}\sum_{j=1}^{n \times m} T_j$ (`main.tex:317`), $Q = \overline{T}/N \times 100\%$ (`main.tex:318`), and $N \times P = \overline{T}$ (`main.tex:338`), an ideal flip proportion $Q = 1/2$ yields $\overline{T} = N / 2$ rather than $(n \times m)/2$ (matching Table 3, where $N = 10000$ and $\overline{T} \approx 5000$). The corrected identity is proved in `Papers.arxiv_2105_14788.meanFlipCount_eq_half_draws_of_meanFlipProb_eq_half`, and the discrepancy for the paper's own `QHFM-195` parameters (`N = 10000`, `n × m = 195`) is witnessed by `Papers.arxiv_2105_14788.meanFlipCount_ideal_ne_half_length`.

