# Joint Estimation of Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew Zhang, Jie Zeng, and Ren Ping Liu, *Joint Estimation of Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends*, `arXiv:2102.10746v1`.

## Source & Attribution

- **Title**: *Joint Estimation of Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends*
- **Author(s)**: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew Zhang, Jie Zeng, Ren Ping Liu
- **Copyright**: Copyright © 2021 Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew Zhang, Jie Zeng, Ren Ping Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10746 (`arXiv:2102.10746v1`); DOI: https://doi.org/10.1109/TWC.2021.3061159; arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algebraic identities, analytic bounds, algorithmic guarantees, and counterexamples in `Papers.arxiv_2102_10746` (and the supporting Bessel/Kapteyn module `PaperLib.Analysis.SpecialFunctions.BesselKapteynExt`) are formalized with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or custom axioms.

- **System model & hybrid beamformers (Sections II & III)**: uniform cylindrical array (UCyA) geometry (`CylindricalArray`), wideband OFDM subcarrier grid (`OfdmGrid`), multipath parameters (`PropagationPath`), Kronecker steering factorization (`ucyaSteering_eq_kronecker`), unit-norm steering vectors (`sum_normSq_ucyaSteering`), Step 1 DFT beamforming and Parseval power conservation (`step1TotalPower_eq_sum_vertGroupNormSq`), Algorithm 1 greedy vertical beam selection (`greedyBeamSelect_threshold`, `greedyBeamSelect_minimal_card`, `overallBeamSet_card_le`), Step 2 channel decomposition (`hybridBeamformerStep2_conjTranspose_mulVec_channelVector`), and exact vertical Dirichlet kernel (`vertTransformedSteering_eq_dirichlet`, `vertTransformedSteering_isReal`).
- **Horizontal Q-DFT, Lemma 1, and Theorem 1 (Section III.B & Appendices I–II)**: cosine Jacobi–Anger series (`hasSum_jacobiAnger_cos`, `hasSum_horizSteering`), exact Q-DFT aliasing decomposition (`qDFTPhaseMode_eq_tsum_aliasing`, `horizTransformedSteering_eq_tsum_aliasing`), Watson's steepest-descent integral (`Real.besselJ_eq_watson_integral`), monotonicity/antitonicity and Kapteyn bounds (`bessel_order_exceeds_arg_monotone_rho`, `bessel_order_exceeds_arg_antitone_order`, `bessel_order_exceeds_arg_kapteyn`, `bessel_order_exceeds_arg_tendsto_zero`), and explicit factorial/Kapteyn aliasing bounds plus uniform convergence as the horizontal antenna count grows (`appendixII_order_gt_arg`, `tsum_abs_besselJ_aliasing_le_factorial`, `tsum_abs_besselJ_aliasing_le_kapteyn`, `horizTransformedSteering_tendsto_principal`).
- **MDSI, subspace estimation, matching, and 3D localization (Sections III.C & IV.A–IV.C)**: virtual frequency invariance (`vertTransformedSteering_virtual`, `horizTransformedSteering_virtual`, `horizBesselApprox_virtual`), multidimensional linear interpolation (`mdsiReconstruct`), unique invertible signal-subspace factorization (`subspace_factor_existsUnique`), delay ESPRIT shift invariance and recovery (`signalSubspace_delay_shift`, `delay_recovery_of_eigenvalue`), elevation ESPRIT generalized pencil and recovery (`pencilF0_mulVec_vertTransformedSteering_eq`, `signalSubspace_angle_pencil`, `elevation_recovery_of_eigenvalue_Ioo`), horizontal MUSIC nullspace orthogonality (`music_nullspace_orthogonality_of_cov`), Sylvester Kronecker-sum parameter matching and Moore–Penrose minimum Frobenius norm optimality (`sylvester_matching_vec_iff`, `sylvester_matching_min_frob_of_solution`), 3D ray intersection uniqueness and projection loss (`twoPathRay_unique_intersection`, `twoPathProjectionLoss_eq_zero_iff`), and a non-degenerate joint domain witness (`ucya_joint_witness`).
- **Non-theorem simulation & complexity figures**: Sections IV.D and V present empirical computational-complexity curves (Fig. 4) and Monte Carlo RMSE/CDF simulation plots (Figs. 5–7) rather than mathematical theorems, and are outside the formalized theorem set. Statement discrepancies identified in the source preprint are documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Content |
| :--- | :--- |
| [`Papers/arxiv_2102_10746.lean`](Papers/arxiv_2102_10746/) | Root export module importing all paper components |
| [`Defs.lean`](Papers/arxiv_2102_10746/Defs.lean) | Array geometry, OFDM grid, steering vectors, Step 1 & Step 2 hybrid beamformers |
| [`VerticalBeamSelection.lean`](Papers/arxiv_2102_10746/VerticalBeamSelection.lean) | Vertical DFT unitarity, Parseval identity, Algorithm 1 optimality, Dirichlet kernel |
| [`HorizontalQDFT.lean`](Papers/arxiv_2102_10746/HorizontalQDFT.lean) | Cosine Jacobi–Anger expansion, Q-DFT aliasing series, Lemma 1, Theorem 1 |
| [`MDSIAndESPRIT.lean`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean) | MDSI spatial interpolation, subspace factorization, delay/angle ESPRIT, MUSIC |
| [`MatchingAndLocalization.lean`](Papers/arxiv_2102_10746/MatchingAndLocalization.lean) | Sylvester parameter matching, Moore–Penrose optimality, 3D localization, joint witness |
| [`Errata.lean`](Papers/arxiv_2102_10746/Errata.lean) | Genuine-carrier counterexamples for source statement discrepancies |
| [`PaperLib/Analysis/SpecialFunctions/BesselKapteynExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/BesselKapteynExt.lean) | Paper-independent Watson steepest-descent integral and Kapteyn Bessel bounds |

## Formalization Notes

All notes below refer strictly to the compiled source text in `paper_twocolumn_.tex` (`arXiv:2102.10746v1`). Every discrepancy is witnessed by a compiling genuine-carrier counterexample under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2102_10746/Errata.lean).

### 1. Appendix I Inequality Chain, Partial Derivative Formula, and Strict Endpoint (Proof of Lemma 1)

- **Compiled source location**: Appendix I, Eqs. (48) and (50), and the final inequality of Appendix I (`paper_twocolumn_.tex`, lines 1323–1346).
- **Discrepancy**:
  1. The inequality chain in Eq. (48) writes
     `g(\vartheta, \rho) = (\vartheta - \rho^2 \sin\vartheta \cos\vartheta)/D \ge (\vartheta - \sin\vartheta \cos\vartheta)/D`
     for all `\vartheta \in (0, \pi)` and `\rho \in (0, 1]`. When `\vartheta \in (\pi/2, \pi)` (so `\sin\vartheta \cos\vartheta < 0`) and `0 < \rho < 1`, we have `-\rho^2 \sin\vartheta \cos\vartheta < -\sin\vartheta \cos\vartheta`, reversing the inequality. Note that `g(\vartheta, \rho) > 0` itself holds on all of `(0, \pi) \times (0, 1]` via a direct sign split on `\cos\vartheta`.
  2. The `\vartheta`-derivative of `F(\vartheta, \rho)` in Eq. (50) prints `(1 - \rho \cot\vartheta)^2` in the numerator of the first term instead of `(1 - \vartheta \cot\vartheta)^2`.
  3. Line 1345 writes the strict inequality `J_v(v\rho) < J_v(v) \le J_1(1) \approx 0.44` for `\rho \in (0, 1]` and `v \in \mathbb{Z}^+`. At the right endpoint `\rho = 1 \in (0, 1]`, equality `J_v(v \cdot 1) = J_v(v)` holds, so strict inequality requires `\rho \in (0, 1)`.
- **Counterexamples**: [`erratum_appendixI_g_chain_false`](Papers/arxiv_2102_10746/Errata.lean) (`\vartheta = 3\pi/4`, `\rho = 1/2`), [`erratum_appendixI_dFdtheta_typo`](Papers/arxiv_2102_10746/Errata.lean) (`\vartheta = \pi/4`, `\rho = 1/2`, comparing against `deriv (fun t ↦ Real.watsonExponent t ρ) ϑ`), and [`erratum_appendixI_rho_eq_one_strict`](Papers/arxiv_2102_10746/Errata.lean) (`v = 1`, `\rho = 1`).
- **Formalized repair**: `Real.sub_sq_mul_sin_mul_cos_pos`, `Real.hasDerivAt_watsonExponent_fst`, `Real.besselJ_mul_lt_besselJ_self` (on `Set.Ioo 0 1`), and `Real.besselJ_mul_le_besselJ_one_one` (on `Set.Ioc 0 1`) in [`BesselKapteynExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/BesselKapteynExt.lean), together with [`bessel_order_exceeds_arg_monotone_rho`](Papers/arxiv_2102_10746/HorizontalQDFT.lean), prove the sharp derivatives and monotonicity bounds directly.

### 2. Theorem 1 and Appendix II Condition `N_H \ge 2P`

- **Compiled source location**: Theorem 1 (`paper_twocolumn_.tex`, lines 589–594) and Appendix II (`paper_twocolumn_.tex`, lines 1358–1365).
- **Discrepancy**: Theorem 1 asserts that `N_H \ge 2P` with `P = \lfloor 2\pi f_0 r / c \rfloor` implies `|p - Q N_H| \ge |\varpi_{m,l}|` for every `p \in [-P, P] \cap \mathbb{Z}` and `Q \in \mathbb{Z} \setminus \{0\}`, where `\varpi_{m,l} = 2\pi f_m r \sin(\theta_{R,l}) / c`. Because `P` is rounded down, `2\pi f_0 r / c` can strictly exceed `P`, and wideband subcarriers `f_m \ge f_0` can increase `|\varpi_{m,l}|` further; thus at `N_H = 2P`, `p = P`, and `Q = 1`, we can have `|p - Q N_H| = P < |\varpi_{0,l}|`. Moreover, for finite `N_H`, the nonzero aliasing tail `\sum_{Q \ne 0} \varepsilon_{p,Q}` is bounded rather than identically zero.
- **Counterexample**: [`erratum_thm1_nh_ge_two_P_insufficient`](Papers/arxiv_2102_10746/Errata.lean) exhibits `f_0 = 1`, `r = 5/(4\pi)`, `c = 1`, `\theta = \pi/2`, `P = 2`, `N_H = 4 = 2P`, `p = 2`, `Q = 1`, giving `|p - Q N_H| = 2 < 5/2 = |\varpi|`.
- **Formalized repair**: [`appendixII_order_gt_arg`](Papers/arxiv_2102_10746/HorizontalQDFT.lean) proves `|\varpi| < |Q N_H - p|` under `P + |\varpi| < N_H` (and [`appendixII_order_gt_arg_of_two_mul_add_one`](Papers/arxiv_2102_10746/HorizontalQDFT.lean) under `N_H \ge 2 P_{\max} + 1` with `P, |\varpi| \le P_{\max}`), paired with explicit factorial/Kapteyn tail bounds and uniform convergence as `N_H \to \infty` in [`horizTransformedSteering_tendsto_principal`](Papers/arxiv_2102_10746/HorizontalQDFT.lean).

### 3. Section III.B Sign Reversal in `U_{sV}`

- **Compiled source location**: Section III.B, `paper_twocolumn_.tex`, lines 646–647 (`\mathbf{U}_{\textrm{sV}}`, following Eq. (16)).
- **Discrepancy**: The entry formula printed on line 647 reads `[\mathbf{U}_{\textrm{sV}}]_{n_V, u} = \exp(-j (2\pi / N_V)((N_V + 1)/2 - n_V)\eta(u))`, reversing the sign of `(n_V - (N_V + 1)/2)` relative to `\mathbf{U}_d` in Eq. (5) (`\mathbf{U}_{\textrm{sV}} = \mathbf{U}_d \mathbf{J}_B` in Eq. (16) and the vertical Dirichlet kernel in Eq. (18)).
- **Counterexample**: [`erratum_eq647_selectedVert_sign`](Papers/arxiv_2102_10746/Errata.lean) shows that [`paperEq647SelectedVert`](Papers/arxiv_2102_10746/Errata.lean) differs from `(vertDftMat 4 * beamSelectorMat η) 0 0` for `N_V = 4`, `N_B = 2`.
- **Formalized repair**: [`selectedVertMat`](Papers/arxiv_2102_10746/Defs.lean) is defined directly via `vertDftMat N_V * beamSelectorMat η` (matching Eq. (16) and yielding Eq. (18)).

### 4. Section IV.A.1 Single-Row Delay-ESPRIT Estimator

- **Compiled source location**: Section IV.A.1, `paper_twocolumn_.tex`, lines 825–850 (`\mathbf{E}_{D,m}` and `\Psi_D = \mathbf{E}_{D,\tilde{m}}^{\dagger}\mathbf{E}_{D,\tilde{m}+1}`).
- **Discrepancy**: Lines 828 and 840 define `\mathbf{E}_{D,m} = \tilde{\mathbf{J}}_{D,m}\mathbf{J}_D\mathbf{E}_s \in \mathbb{C}^{1 \times N_p}` as a single `1 \times N_p` row vector, whereas line 848 writes `\Psi_D = \mathbf{T}^{-1}\mathbf{\Theta}_D\mathbf{T} = \mathbf{E}_{D,\tilde{m}}^{\dagger}\mathbf{E}_{D,\tilde{m}+1}` and states that each `\hat{\mathbf{\Psi}}_{D,\tilde{m}}` yields `N_p` eigenvalues matching `\mathbf{\Theta}_D`. Whenever `N_p \ge 2`, `\mathbf{E}_{D,\tilde{m}}^{\dagger}\mathbf{E}_{D,\tilde{m}+1}` is an `(N_p \times 1)(1 \times N_p)` outer product of rank at most `1` (`\det = 0`), so it cannot equal the invertible matrix `\mathbf{T}^{-1}\mathbf{\Theta}_D\mathbf{T}`.
- **Counterexample**: [`erratum_eq848_delay_single_row_rank`](Papers/arxiv_2102_10746/Errata.lean) constructs a 32-antenna, 3-subcarrier, 2-path UCyA signal subspace `\mathbf{E}_s = \mathbf{U}\mathbf{T}` with `\mathbf{E}_{D,0} \ne 0` and `\mathbf{E}_{D,1} = \mathbf{E}_{D,0}\mathbf{\Psi}_D`, showing `\det(\mathbf{\Psi}_D) \ne 0` while `\det(\mathbf{E}_{D,0}^{\dagger}\mathbf{E}_{D,1}) = 0`, whence `\mathbf{E}_{D,0}^{\dagger}\mathbf{E}_{D,1} \ne \mathbf{\Psi}_D`.
- **Formalized repair**: [`delaySubmat_row_succ`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean), [`signalSubspace_delay_shift`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean), and [`delay_recovery_of_eigenvalue`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean) prove the exact subcarrier shift invariance row-by-row on the full `M \times N_p` delay matrix `\mathbf{E}_D = \mathbf{J}_D \mathbf{E}_s` and recover each delay from eigenvalues of `\mathbf{T}^{-1}\mathbf{\Theta}_D\mathbf{T}`.

### 5. Section IV.A.2 Angle-ESPRIT Pencil Factors `F_0, F_1`, Selection Matrix `J_V`, and Speed of Light `c`

- **Compiled source location**: Section IV.A.2, `paper_twocolumn_.tex`, lines 895–909 (`F_0`, `F_1`, following Eq. (36)), line 923 (`J_V`), and Eq. (40) (`\hat{\theta}_{R,l}`, line 939).
- **Discrepancy**:
  1. Lines 895–909 introduce two discrepancies in the piecewise formulas for `[\mathbf{F}_0]_{\tilde{u},u}` and `[\mathbf{F}_1]_{\tilde{u},u}` relative to Eqs. (35)–(36):
     - **(a) Factor of `2` in angle**: `2\pi \eta(\cdot) / N_V` is printed instead of `\pi \eta(\cdot) / N_V`.
     - **(b) Column-index condition**: the cases check `u = \eta(\tilde{u})` and `u = \eta(\tilde{u}+1)` (comparing the compressed slot index `u \in \{1,\ldots,N_B\}` against the selected DFT beam index `\eta(\cdot) \in \{1,\ldots,N_V\}`) instead of `u = \tilde{u}` and `u = \tilde{u}+1`. On any beam selection with `\eta(u) > N_B` for all `u` (such as `N_V = 4, N_B = 2, \eta = \{3, 4\}` in 1-based indexing), literal `F_0` and `F_1` vanish identically; on non-contiguous selections starting within `\{1,\ldots,N_B\}` (such as `\eta = \{1, 3\}`), they are nonzero yet fail Eq. (36) even after correcting `2\pi \to \pi`.
  2. Line 923 defines `\mathbf{J}_V = \mathbf{I}_{(2P+1)} \otimes \mathbf{1}_{N_B}^T \in \mathbb{R}^{N_B \times N_{DS,2}}`, whose row count is `2P + 1` rather than `N_B` whenever `2P + 1 \ne N_B` (requiring the transposed Kronecker factor order `\mathbf{I}_{N_B} \otimes \mathbf{1}_{2P+1}^T`).
  3. Eq. (40) omits `c` in the elevation inversion `\arccos(\arctan(\lambda_{V,l}) / (\pi f_0 h))`, inconsistent with `g(\theta) = 2\pi f_0 h \cos\theta / c` following Eq. (34).
- **Counterexamples**: [`erratum_eq895_pencil_factor_two`](Papers/arxiv_2102_10746/Errata.lean) (`N_V = 4`, `N_B = 2`, `\eta = ![0, 1]`, `\theta = \pi/4`), [`erratum_eq895_pencil_index_typo`](Papers/arxiv_2102_10746/Errata.lean) (using [`paperLiteralEq895PencilF0`](Papers/arxiv_2102_10746/Errata.lean)/[`paperLiteralEq895PencilF1`](Papers/arxiv_2102_10746/Errata.lean) and [`paperIndexOnlyEq895PencilF0`](Papers/arxiv_2102_10746/Errata.lean)/[`paperIndexOnlyEq895PencilF1`](Papers/arxiv_2102_10746/Errata.lean) on `\eta_1 = ![2, 3]` and `\eta_2 = ![0, 2]`), [`erratum_eq923_JV_shape`](Papers/arxiv_2102_10746/Errata.lean) (`P = 1`, `N_B = 2`), and [`erratum_eq939_missing_c`](Papers/arxiv_2102_10746/Errata.lean) (`f_0 = 3\times 10^{10}`, `h = 0.005`, `c = 3\times 10^8`, `\theta = \pi/3`).
- **Formalized repair**: [`pencilF0`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean) and [`pencilF1`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean) (`\pi \eta(\cdot) / N_V` with columns `u = \tilde{u}` and `u = \tilde{u}+1`), [`vertSelMat`](Papers/arxiv_2102_10746/MDSIAndESPRIT.lean) (`I_{N_B} \otimes 1_{2P+1}^T`), and [`elevation_recovery_of_eigenvalue_Ioo`](Papers/arxiv_2102_10746/MatchingAndLocalization.lean) (`c * arctan(·) / (\pi f_0 h)`) restore all three formulas and prove the angle-ESPRIT pencil and exact recovery theorems.

### 6. Section IV.B Perturbation Commutation Constraint and Expansion

- **Compiled source location**: Section IV.B, Eqs. (43) and (44) (`paper_twocolumn_.tex`, lines 1023 and 1032).
- **Discrepancy**: Eq. (43) prints `(\Psi_D + P_D)(\Psi_V + P_V) = (\Psi_D + P_V)(\Psi_V + P_D)` instead of `(\Psi_D + P_D)(\Psi_V + P_V) = (\Psi_V + P_V)(\Psi_D + P_D)`, and Eq. (44) prints `P_D P_V - P_V P_D = \Psi_D \Psi_V + P_V \Psi_V + \Psi_D P_D - \Psi_D \Psi_V - \Psi_D P_V - P_D \Psi_V` with mismatched perturbation signs/products relative to both the commutation relation and the Sylvester equation Eq. (45).
- **Counterexample**: [`erratum_eq1023_commutation_typo`](Papers/arxiv_2102_10746/Errata.lean) constructs invertible `2 \times 2` complex matrices `\Psi_D, \Psi_V` and nonzero `P_D` (with `P_V = 0`) that satisfy `(\Psi_D + P_D)\Psi_V = \Psi_V(\Psi_D + P_D)` and the Sylvester vectorization Eq. (45) while violating both Eq. (43) and Eq. (44).
- **Formalized repair**: [`sylvester_matching_commutes_iff`](Papers/arxiv_2102_10746/MatchingAndLocalization.lean) and [`sylvester_matching_min_frob_of_solution`](Papers/arxiv_2102_10746/MatchingAndLocalization.lean) formalize the exact commutation condition `(\Psi_D + P_D)\Psi_V = \Psi_V(\Psi_D + P_D)` and prove its equivalence to the Moore–Penrose Sylvester solution in Eq. (45).
