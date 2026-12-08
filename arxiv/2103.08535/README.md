# Quantum projective measurements and the CHSH inequality (`arXiv:2103.08535`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum projective measurements and the CHSH inequality in Isabelle/HOL*
- **Author(s)**: Mnacho Echenim, Mehdi Mhalla
- **Copyright**: Copyright © 2021 Mnacho Echenim, Mehdi Mhalla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08535 (`arXiv:2103.08535v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, lemmas, and theorems of Mnacho Echenim and
Mehdi Mhalla, *Quantum projective measurements and the CHSH inequality in Isabelle/HOL*
(`arXiv:2103.08535`), in Lean 4 under standard Lean axioms. Every result is proved unconditionally
without `sorry`, reusing canonical finite-dimensional quantum and measure-theoretic machinery from
`Mathlib` and `CslibFrontier` (`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
`Cslib.Quantum.bell`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.POVM`,
`Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.kronecker`,
and `MeasureTheory.integral`).

## Module Structure

- `Papers/arxiv_2103_08535.lean`: root module re-exporting all submodules.
- `Papers/arxiv_2103_08535/LinearAlgebra.lean`: orthogonal projectors, Kronecker products of
  Hermitian and unitary matrices, rank-1 projectors, density operators, maximally mixed states,
  general quantum measurement postulates, qubits, separability, and entanglement of all four Bell
  states (Section 2).
- `Papers/arxiv_2103_08535/ProjectiveMeasurements.lean`: projective measurements (`IsProjMeasurement`)
  and their bridge to `Cslib.Quantum.POVM`, measurement outcome probabilities (with the corrected
  full-index sum and a counterexample to the literal lower index in `main.tex:445`),
  post-measurement state collapse and repeatability, spectral construction `makePm` from Hermitian
  observables, canonical uniqueness of `spectralProj`, and Kronecker spectral compatibility
  (Section 3).
- `Papers/arxiv_2103_08535/CHSH.lean`: the measure-theoretic CHSH inequality `chsh_expect` on
  arbitrary probability spaces under almost-everywhere bounds, sharpness witness, local
  hidden-variable models (`IsPosRV`, `IsPrvSum`, `IsLHV`), the quantum expectation identity
  `sum_qtExpect`, exact Bell-state correlations for the four CHSH observable pairs, the refutation
  `no_lhv`, and non-vacuity witnesses for separable states and single entangled observable pairs
  (Section 4).

## Statement Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2103_08535`) |
| :--- | :--- |
| `tensor-mat-hermitian` (`main.tex:275-279`) | `tensor_mat_hermitian` |
| `tensor-mat-unitary` (`main.tex:280-283`) | `tensor_mat_unitary` |
| `rank-1-proj`, `rank-1-proj-adjoint` (`main.tex:298-301`) | `rankOneProj`, `rankOneProj_adjoint`, `rankOneProj_isHermitian` |
| `rank-1-proj-unitary` (`main.tex:302-304`) | `rankOneProj_isOrthogonalProjector` |
| `rank-1-proj-trace` (`main.tex:305-307`) | `rankOneProj_trace` |
| `density-operator` (`main.tex:312-315`) | `IsDensityOperator` (`Cslib.Quantum.IsDensityMatrix`) |
| Example / `rank-1-proj-sum-density` (`main.tex:317-321`) | `rankOneProj_sum_isDensityOperator` |
| `max-mix-density` (`main.tex:326-329`) | `maxMixDensity`, `isDensityOperator_maxMixDensity` |
| Evolution, Measurement & Composite postulates (`main.tex:346-354`) | `isDensityOperator_conj_unitary`, `IsMeasurementOps`, `measurementOpProb_nonneg`, `measurementOpProb_sum`, `isDensityOperator_measurementCollapse`, `isDensityOperator_kronecker` |
| Qubit example (`main.tex:356-358`) | `qubitVec`, `isDensityOperator_pureState_qubitVec` |
| Definition: separable / entangled (`main.tex:361-365`) | `IsSeparable`, `IsEntangled` |
| Bell states (`main.tex:367-374`) | `bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`, `isEntangled_pureState_bellPhiPlus`, `isEntangled_pureState_bellPhiMinus`, `isEntangled_pureState_bellPsiPlus`, `isEntangled_pureState_bellPsiMinus` |
| Projective measurement postulate derivation (`main.tex:389-394`) | `IsProjMeasurement.isMeasurementOps`, `measOutcomeProb_eq_measurementOpProb`, `densityCollapse_eq_measurementCollapse` |
| `measure-outcome`, `proj-measurement` (`main.tex:409-422`) | `MeasureOutcome`, `IsProjMeasurement`, `IsProjMeasurement.toPOVM` |
| `meas-outcome-prob`, `meas-outcome-prob-real`, `meas-outcome-prob-pos` (`main.tex:426-441`) | `measOutcomeProb`, `measOutcomeProb_real`, `measOutcomeProb_nonneg`, `measOutcomeProb_re_nonneg` |
| `meas-outcome-prob-sum` (`main.tex:442-446`) | `measOutcomeProb_sum` (repaired full range); `measOutcomeProb_sum_from_one_counterexample` |
| `density-collapse` (`main.tex:450-457`) | `densityCollapse`, `isDensityOperator_densityCollapse`, `measOutcomeProb_densityCollapse_self`, `measOutcomeProb_densityCollapse_of_ne` |
| `diag-elem-indices-disjoint`, `diag-elem-indices-union` (`main.tex:471`) | `diagElemIndices_disjoint`, `diagElemIndices_biUnion` |
| `project-vecs`, `mk-meas-outcome`, `make-pm` (`main.tex:472-479`) | `projectVecs`, `mkMeasOutcome`, `makePm`, `spectralProj`, `spectralProj_eq_of_isProjMeasurement` |
| `make-pm-proj-measurement`, `make-pm-sum` (`main.tex:482-490`) | `makePm_isProjMeasurement`, `makePm_sum` |
| `chsh-expect` (`main.tex:517-531`) | `chsh_expect`, `chsh_expect_sharp` |
| `pos-rv`, `prv-sum`, `lhv`, `qt-expect` (`main.tex:537-562`) | `IsPosRV`, `IsPrvSum`, `IsLHV`, `quantumExpect`, `qtExpect` |
| `sum-qt-expect` (`main.tex:566-571`) | `integrable_qtExpect_mul`, `sum_qtExpect` |
| CHSH observables & `ρ_C` (`main.tex:583-598`) | `rhoCHSH`, `obsZ`, `obsX`, `obsXpZ`, `obsZmX`, `obsZI`, `obsXI`, `obsIXpZ`, `obsIZmX` |
| `Z-I-XpZ-chsh`, `X-I-XpZ-chsh`, `X-I-ZmX-chsh`, `Z-I-ZmX-chsh` (`main.tex:601-613`) | `zI_iXpZ_chsh`, `xI_iXpZ_chsh`, `xI_iZmX_chsh`, `zI_iZmX_chsh` |
| `no-lhv` (`main.tex:617-623`) | `no_lhv`, `isLHV_separable_joint_witness`, `isLHV_rhoCHSH_single_pair_witness` |

## Formalization Notes

- **Lower summation index in `meas-outcome-prob-sum` (`main.tex:445`, `arXiv:2103.08535`)**:
  The displayed statement of `meas-outcome-prob-sum` prints the sum starting at $j = 1$
  ($\sum_{j = 1}^{n-1} \texttt{meas-outcome-prob}\ \rho\ M\ j = 1$), whereas `proj-measurement`
  (`main.tex:418-421`) and `make-pm-sum` (`main.tex:489`) index outcomes over $j \in \{0, \dots, n-1\}$.
  Omitting the $j = 0$ outcome breaks the identity whenever outcome $0$ has nonzero probability;
  `Papers.arxiv_2103_08535.measOutcomeProb_sum_from_one_counterexample` exhibits a concrete
  two-outcome projective measurement on $\mathbb{C}^{\mathrm{Bool}}$ and pure density operator
  $|0\rangle\langle 0|$ for which the sum over $1 \le j < 2$ equals $0 \ne 1$. The corrected
  statement summing over all outcomes is proved unconditionally in
  `Papers.arxiv_2103_08535.measOutcomeProb_sum`.
- **Typed matrix carriers and Isabelle locale conventions**:
  Section 2.1 of `arXiv:2103.08535` introduces the Isabelle locales `fixed-carrier-mat` and
  `cpx-sq-mat` (and `sum-mat`) because Isabelle/HOL matrix types do not encode matrix dimensions.
  In Lean 4, `Matrix ι ι ℂ` with `[Fintype ι]` carries the index type directly and natively
  supports `Finset.sum`, so matrix-dimension membership assumptions are satisfied by type checking;
  positive-dimension hypotheses (`dimR > 0`) correspond to `[Nonempty ι]`.
- **Orthogonal projectors and canonical spectral decomposition**:
  Following the prose of Section 3.1 (`main.tex:407`), the predicate `IsOrthogonalProjector`
  captures Hermitian idempotent matrices (`P.IsHermitian ∧ P * P = P`), which matches the paper's
  `projector` predicate in `rank-1-proj-unitary` (`main.tex:302-304`) and `proj-measurement`
  (`main.tex:419`). In Section 3.2, `makePm` builds the eigenspace projectors from Mathlib's
  spectral theorem (`Matrix.IsHermitian.spectral_theorem`), and `spectralProj_eq_of_isProjMeasurement`
  verifies that the resulting spectral projectors depend only on the Hermitian observable and are
  independent of the choice of eigenvector basis.

## Related formalizations

- **Original Isabelle/AFP formalization (Mnacho Echenim, Mehdi Mhalla)** — Original Isabelle/AFP formalization described in arXiv:2103.08535; this Lean 4 package is an independent AI-generated formalization from the paper.
