# Lean 4 Formalization of `arXiv:2103.11122v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical model, algorithms, linearization, Cramér–Rao lower bound (CRLB) / BLUE optimality proofs, neural-network-assisted WLS / ensemble estimators, and Section VI scenario witnesses from Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia Guo, Michail Matthaiou, and Bo Gao, *"Model-based Learning Network for 3-D Localization in mmWave Communications"* (`arXiv:2103.11122v1`).

All modules live strictly inside `namespace Papers.arxiv_2103_11122` and verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized megatheorems, and zero conjecture/preprint assumptions.

## Source & Attribution

- **Title**: *Model-based Learning Network for 3-D Localization in mmWave Communications*
- **Author(s)**: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia Guo, Michail Matthaiou, Bo Gao
- **Copyright**: Copyright © 2021 Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia Guo, Michail Matthaiou, Bo Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11122 (`arXiv:2103.11122v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Repairs

- **Sections II–V, Algorithms 1(a)–(c), Remarks 1–3, Appendices A–B**: Fully formalized across the modules below using shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (multivariate Gaussian distributions, Aitken BLUE generalized least squares, Sherman–Morrison / Woodbury matrix inversion, 2-class K-means Lloyd descent, and ReLU/sigmoid multilayer neural networks).
- **Source repairs and regularization**: Three minor source adjustments are documented in [Formalization Notes](#formalization-notes): Eqs. (10)–(11) (`arctan` quadrant restriction) and Eq. (33) (`cos^2 phi` typo and subscript mismatches in the scatterer error Jacobian) are explicitly refuted by machine-checked counterexamples and repaired throughout the downstream CRLB and asymptotic proofs, and Eq. (41) adds a positive diagonal nugget `+ eps I` in ENN-B-WLS to ensure covariance invertibility (while retaining the literal unregularized definitions in `ennBWls*Unreg`).
- **Section VI empirical plots**: Monte Carlo simulation curves (Figs. 4–11) and empirical benchmark/runtime tables in Section VI are empirical numerical evaluations rather than mathematical theorems; Table II RRH positions, Eq. (42) noise covariance matrices, neural-network dimensions, and joint non-vacuity / optimality witnesses for the Section VI geometry are formalized in `Witnesses.lean`.

## Module Map

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_11122.lean` | Umbrella re-export | Re-exports all 12 submodules |
| `Defs.lean` | Sec. II-A, II-C, IV-A, App. B | `vec3`, `stateVec6`, `unitDir`, `azOrthVec`, `elOrthVec`, `azChart`, `elChart`, `arctan_azimuth_counterexample` |
| `ChannelModel.lean` | Sec. II-B, II-C, IV-A, App. B | `receivedSignal`, `ue{Range,Tdoa,RangeRate,Fdoa}`, `scatterer{Range,Tdoa,RangeRate,Fdoa}`, `angle_rates_of_velocity`, `UEMeasIdx`, `wlsEstimate`, `crlbMatrix` |
| `UEModel.lean` | Sec. III-A, IV-A, Alg. 1(a)–(b) | `roughUePos`, `los_delay_lt_nlos_delay`, `losClassAssign`, `partitionWCSS_losLloydStep_le`, `disjoint_selectedLos_remaining`, `ue_pseudolinear_{tdoa,fdoa}`, `ueExactLinearSystem`, `ueWlsStep` |
| `UELinearization.lean` | Sec. IV-A, App. A | `ueErrorJacobian{B1,B2,B3,}`, `hasFDerivAt_ueErrorVec`, `isUnit_ueErrorJacobian`, `ueErrorCov`, `posDef_ueErrorCov` |
| `UEAlg1bAsymptotics.lean` | Sec. IV-C, Alg. 1(b), Rem. 1 | `vecAzimuth`, `ueErrorJacobianAtState`, `ueAlg1bEstimate`, `ueAlg1bEstimate_exact`, `hasFDerivAt_ueAlg1bEstimate`, `tendsto_ueAlg1bEstimate_smallNoise` |
| `UECRLB.lean` | Sec. IV-C, Rem. 1, App. B | `ueForwardMeasMap`, `ueMeasJacobian`, `hasFDerivAt_ueForwardMeasMap`, `appendixB_identity_{a,b}`, `ueErrorJacobian_mul_measJacobian`, `crlbMatrix_ue_eq`, `integral_ueLinearizedWls_gaussian`, `cov_ueLinearizedWls_gaussian_eq_crlb`, `ueLinearizedWls_blue_optimal`, `hasFDerivAt_ueAlg1bEstimate_crlb` |
| `ScattererModel.lean` | Sec. IV-B, Alg. 1(c) | `stateVec4`, `collinearTransform`, `scattererExactLinearSystem_collinear`, `scattererErrorJacobian`, `eq_s16_literal_counterexample`, `hasFDerivAt_scattererErrorVec`, `isUnit_scattererErrorJacobian`, `scattererWlsStep`, `scattererAlg1cStep` |
| `ScattererLinearization.lean` | Sec. IV-B, App. B | `scattererForwardMeasMap`, `scattererMeasJacobian`, `hasFDerivAt_scattererForwardMeasMap`, `scattererErrorJacobian_mul_measJacobian`, `injective_scattererDesignMat_mul_collinearTransform`, `crlbMatrix_scatterer_eq` |
| `ScattererCRLB.lean` | Sec. IV-C, Rem. 1 | `scattererLinearizedWls`, `integral_scattererLinearizedWls_gaussian`, `cov_scattererLinearizedWls_gaussian_eq_crlb`, `scattererLinearizedWls_blue_optimal` |
| `ScattererAsymptotics.lean` | Sec. IV-C, Alg. 1(c), Rem. 1 | `hasFDerivAt_scattererWlsStep`, `scattererWlsJacobian_eq_measJacobian_inv`, `hasFDerivAt_scattererAlg1cStep`, `tendsto_scattererAlg1cStep_smallNoise` |
| `NNModel.lean` | Sec. III-B, V-A, V-B, Figs. 2–3 | `blackBox{Ue,Scatterer}Pred`, `nnResidualNetEval`, `nnMseLoss`, `nnWlsWeight_eq_sherman_morrison`, `nnUeScattererPipeline_exact`, `nnUeLsEstimate_exact_of_trueResidual`, `subtractiveDensity`, `ennAWls{Ue,Scatterer}Estimate`, `ennMWlsEstimate`, `inv_nuggetMatrix_ennBErrorCov`, `ennBWls{Ue,Scatterer}Estimate` |
| `Witnesses.lean` | Table II, Sec. VI, Eq. (42) | `rrhTable`, `rrhSub6`, `ueBlockNoiseCov`, `scattererDiagNoiseCov`, `scattererSectionVI_{nonvacuity,guarantees}`, `ueSectionVI_{nonvacuity,alg1b_guarantees,crlb_guarantees}`, `nnSectionVI_nonvacuity`, `ennSectionVI_nonvacuity` |

## Formalization Notes

This section records mathematical adjustments and repairs made when formalizing `paper.tex` (`arXiv:2103.11122v1`), together with machine-checked counterexamples and regularized formulations inside `namespace Papers.arxiv_2103_11122` (proved under standard Lean axioms only).

### 1. Azimuth branch restriction in Eqs. (10) and (11) (`paper.tex:335, 339`)

- **Compiled statement**: Eq. (10) (`paper.tex:335`) writes
  `phi_n^o = arctan((y^o - y_n^b) / (x^o - x_n^b))`, and Eq. (11) (`paper.tex:339`) uses the same principal-branch `arctan` formula for scatterer azimuth `phi_{n,l}^{so}`.
- **Discrepancy**: The principal branch `arctan` maps into `(-pi/2, pi/2)`, forcing `cos phi > 0`. Whenever `x^o < x_n^b` — including RRH 2 in Table II (`paper.tex:935`, `b_2 = [287.5042, 389.5038, 32]^T` with `u^o = [250, 450, 0]^T`) — principal `arctan` yields the opposite horizontal half-plane (`||u - b_2|| * unitDir phi theta != u - b_2`), and is undefined at `x^o = x_n^b`.
- **Counterexample**: `Papers.arxiv_2103_11122.arctan_azimuth_counterexample` (`Papers/arxiv_2103_11122/Defs.lean`) refutes the literal `arctan` direction reconstruction on RRH 2 and `u^o`.
- **Repair**: `Defs.lean` defines the smooth local four-quadrant chart `azChart phi_0 p` around any reference angle `phi_0` (matching the Appendix B derivatives across all quadrants), and `UEAlg1bAsymptotics.lean` defines the global two-argument azimuth `vecAzimuth` via `Complex.arg` (`atan2`), proving full-quadrant reconstruction `unitDir_vecAzimuth_elChart` and continuity off the vertical axis.

### 2. Scatterer error Jacobian `(1, 2)` entry and subscript typos in Eq. (33) (`paper.tex:676-684`)

- **Compiled statement**: Eq. (33) (`paper.tex:678`) prints the `(2, 3)` entry (1-indexed; `(1, 2)` in 0-indexed matrix coordinates) of the scatterer equation-error Jacobian `B_{n,l}^s` as
  `-r_{n,l}^{so} d_{1,n,l}^o \dot{\phi}_{n,l}^{so} \cos^2 \phi_{n,l}^{so}`.
  Lines `679-684` also write `d_{n1}^o \cos \theta_n^{so}` and `d_{n1}^o` on the lower-right diagonal and `\mathbf{d}_1^o` in `\dot{\theta}_{n,l}^{so}` instead of the scatterer range `d_{1,n,l}^o = ||s_{n,l}^o - b_n||` and vector `\mathbf{d}_{n,l}^{so}`.
- **Discrepancy**: Differentiating the FDOA pseudo-linear error `e^s(m, x^s)_1` with respect to azimuth `\phi_{n,l}^s` produces a factor `\cos^2 \theta_{n,l}^{so}` (elevation), matching the UE FDOA linearization in Eq. (46) (`paper.tex:1448`), rather than `\cos^2 \phi_{n,l}^{so}` (azimuth).
- **Counterexample**: `Papers.arxiv_2103_11122.eq_s16_literal_counterexample` (`Papers/arxiv_2103_11122/ScattererModel.lean`) instantiates a valid non-degenerate 3-D single-bounce scatterer geometry (`b_n = (0,0,0)`, `b_1 = (1,0,0)`, `u = (0,5,0)`, `s = (3,0,4)`, `phi = 0`, `theta = arcsin(4/5)`) and proves that `scattererErrorJacobianLiteral` (using `\cos^2 \phi`) is not the Fréchet derivative of `m ↦ scattererErrorVec u uDot b_n b_1 m (stateVec6 s sDot)` at `m_0`.
- **Repair**: `scattererErrorJacobian` (`ScattererModel.lean`) replaces `\cos^2 \phi` with `\cos^2 \theta` and uses consistent single-bounce scatterer subscripts (`d_1 = ||s - b_n||`, `elOrthVec phi theta`). `hasFDerivAt_scattererErrorVec` proves exact Fréchet differentiability at `m_0`, and `ScattererLinearization.lean`, `ScattererCRLB.lean`, and `ScattererAsymptotics.lean` prove `B^s D^s = G^s T`, CRLB equivalence, BLUE optimality, and Algorithm 1(c) small-noise CRLB attainment for the repaired Jacobian.

### 3. Diagonal nugget regularization for ENN-B-WLS in Eq. (41) (Section V-B)

- **Compiled statement**: Eq. (41) defines the ENN-B-WLS weighting matrix from an ensemble of `P` residual predictions as `W = ((1/P) sum_{p=1}^P eHat^p (eHat^p)^T)^{-1}` without an explicit diagonal regularization term.
- **Discrepancy**: The sample outer-product matrix `(1/P) sum_{p=1}^P eHat^p (eHat^p)^T` in `R^{d x d}` has rank at most `P`, so it is singular whenever `P < d` (for example, `P < 4 N_a - 2` for UE localization) or whenever the ensemble residual predictions are rank-deficient; in those regimes the literal matrix inverse does not exist.
- **Formalization**: `Papers/arxiv_2103_11122/NNModel.lean` retains the literal unregularized formulas in `ennBWlsUeEstimateUnreg` and `ennBWlsScattererEstimateUnreg`, and adds a positive diagonal nugget `+ eps I` (`0 < eps`) in `ennBWlsUeEstimate` and `ennBWlsScattererEstimate` (mirroring the `eps I` regularization already used for NN-WLS in Section V-A). Under `0 < eps`, `posDef_nuggetMatrix_ennBErrorCov` and `inv_nuggetMatrix_ennBErrorCov` guarantee positive definiteness and Woodbury invertibility for any ensemble size, yielding the exact noiseless recovery theorems `ennBWlsUeEstimate_exact` and `ennBWlsScattererEstimate_exact`.
