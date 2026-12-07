# Spatial Covariance Matrix Reconstruction for DOA Estimation in Hybrid Massive MIMO Systems with Multiple Radio Frequency Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the hybrid massive MIMO signal model, statistical spatial covariance matrix
derivation, MUSIC noise-subspace orthogonality, Kronecker-product beam-sweeping equations,
Toeplitz lag compression, uniform spatial-frequency predetermined DOA selection, Gram matrix
diagonalization, and closed-form inversion-free spatial covariance matrix (SCM) recovery from
`arXiv:2106.10709v1`.

## Source & Attribution

- **Title**: *Spatial Covariance Matrix Reconstruction for DOA Estimation in Hybrid Massive MIMO Systems with Multiple Radio Frequency Chains*
- **Author(s)**: Yinsheng Liu, Yiwei Yan, Li You, Wenji Wang, Hongtao Duan
- **Copyright**: Copyright © 2021 Yinsheng Liu, Yiwei Yan, Li You, Wenji Wang, Hongtao Duan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10709 (`arXiv:2106.10709v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate algebraic and statistical identities, and main
reconstruction theorems in Sections II–IV of `arXiv:2106.10709v1` are formalized inside
`namespace Papers.arxiv_2106_10709` and verified in Lean 4 strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section V of the preprint presents numerical Monte
Carlo simulation plots (normalized square error and MUSIC estimation MSE) rather than mathematical
theorems and is not included in the deductive formalization.

## Module Map

- [`Papers/arxiv_2106_10709.lean`](Papers/arxiv_2106_10709/): top-level entry module re-exporting
  the signal-model, Toeplitz-compression, and DOA-orthogonalization modules.
- [`Papers/arxiv_2106_10709/SignalModel.lean`](Papers/arxiv_2106_10709/SignalModel.lean):
  - Half-wavelength ($d = \lambda/2$) uniform linear array steering vectors
    `subarraySteering` ($\mathbf{a}_n(\theta)$) and `arraySteering` ($\mathbf{a}(\theta)$),
    block-indexing compatibility `arraySteering_block`, and received signal models
    `subarraySignal` ($\mathbf{y}_n$), `overallSignal` ($\mathbf{y}$), and `overallSignal_block`.
  - Theoretical sub-SCMs `subSCM` ($\mathbf{R}_{n_1, n_2}$) and overall SCM `overallSCM`
    ($\mathbf{R}$), statistical second-moment derivations `integral_subarraySignal_mul_conj` and
    `integral_overallSignal_mul_conj`, block partition identity `overallSCM_block`, Toeplitz
    invariance `isToeplitz_subSCM`, Hermitian symmetry `isHermitian_overallSCM`, and MUSIC
    noise-subspace orthogonality `noiseSubspace_orth_steering`.
  - Sample beamformer outputs `beamformerSample`, output cross-correlations
    `sampleCorrelation`, and quadratic-form identity `sampleCorrelation_eq_quadratic`.
  - Kronecker steering vectors `kroneckerSteering`
    ($\mathbf{a}_{n_1, n_2}^{(q)} = \mathbf{a}_{n_2}(\theta^{(q)}) \otimes
    \mathbf{a}_{n_1}^*(\theta^{(q)})$), linear measurement equations
    `quadratic_eq_kronecker_dot` and `beamSweepingMatrix_mulVec` on canonical `Matrix.vec`,
    inverse unvectorization `unvec`, invertibility of the diagonally loaded normal matrix
    `isUnit_diagLoadedGram` for $\sigma^2 > 0$, and the basic estimator
    `basicBeamSweepingEstimate`.
- [`Papers/arxiv_2106_10709/ToeplitzCompression.lean`](Papers/arxiv_2106_10709/ToeplitzCompression.lean):
  - Bijection between $(M/N) \times (M/N)$ Toeplitz matrices and $(2M/N - 1)$-entry non-repeated
    lag vectors (`toeplitzFromLagVec`, `lagVecOfToeplitz`,
    `toeplitzFromLagVec_lagVecOfToeplitz`, `lagVecOfToeplitz_toeplitzFromLagVec`), and
    duplication matrix `toeplitzExpansionMatrix` ($\mathbf{E}$) satisfying
    `vec_toeplitzFromLagVec_eq_mulVec`.
  - Compressed steering vectors `compressedSteering` ($\mathbf{b}_{n_1, n_2}^{(q)}$), compressed
    sensing matrix `compressedSensingMatrix` ($\mathbf{B}_{n_1, n_2}$), zero-padded sequence
    `paddedSubarraySteering` ($\widetilde{a}_{m, n}$), discrete linear-convolution identities
    `compressedSteering_apply_eq_padded_sum` and `compressedSteering_apply_eq_sum`, and necessity
    of the sample-count bound `gramMatrix_det_eq_zero_of_lt` for $Q < 2M/N - 1$.
- [`Papers/arxiv_2106_10709/DOAOrthogonalization.lean`](Papers/arxiv_2106_10709/DOAOrthogonalization.lean):
  - Uniform spatial-frequency DOA grid `predeterminedDOA`
    ($\theta^{(q)} = \arcsin(-1 + 2q/Q)$), steering-quartet phase cancellation
    `steering_quartet_phase`, and DFT orthogonality `sum_exp_predeterminedSpatialFreq`.
  - Main Gram matrix diagonalization and invertibility theorems `gramMatrix_apply`,
    `gramMatrix_isDiag`, `gramMatrix_eq_diagonal`, `gramMatrix_isUnit`, and
    `gramDiagWeight_eq_piecewise` for $Q \ge 2M/N - 1$.
  - Closed-form inversion-free recovery `leastSquares_eq_closedFormLagRecovery`,
    `closedFormLagRecovery_eq`, `reconstructSubSCM_eq`, `reconstructOverallSCM_block`,
    `reconstructOverallSCM_eq`, and concrete non-vacuity witness
    `nonvacuity_hybridMIMO_exact_recovery`.

## Formalization Notes

None.
