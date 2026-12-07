# Formalization of `arXiv:2104.07738v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A one-sided direct forcing immersed boundary method using moving least squares* by Rahul Bale, Amneet Pal Singh Bhalla, Boyce E. Griffith, and Makoto Tsubokura.

## Formalization Notes

During formalization of *A one-sided direct forcing immersed boundary method using moving least squares* (`arXiv:2104.07738v1`, `Appendix.tex`), two typographical coefficient transcription discrepancies were identified in Appendix A. Both discrepancies are isolated to the printed polynomial formulas in `Appendix.tex` and do not affect the main theoretical results or corrected B-spline kernels.

### 1. Five-Point B-Spline Kernel $\varphi_5$ (`Appendix.tex`, Line 28)

- **Printed formula (`arXiv:2104.07738v1`, `Appendix.tex`, line 28)**: For $0.5 \le |r| < 1.5$ with $\kappa = |r| + 2.5$, the middle branch of the five-point B-spline $\varphi_5(r)$ is printed as
  $$\frac{1}{24}\bigl(-4\kappa^4 + 60\kappa^3 - 330\kappa^2 + 780\kappa + 655\bigr),$$
  with $+655$ in place of $-655$.
- **Note**: Because the constant term has sign $+655$ instead of $-655$, the middle branch is shifted upward by $1310 / 24 = 655 / 12$, creating jump discontinuities at $|r| = 1/2$ and $|r| = 3/2$ and violating both the discrete zeroth-order partition-of-unity condition $\sum_{k \in \mathbb{Z}} \varphi_5(r - k) = 1$ and the discrete first-order moment condition $\sum_{k \in \mathbb{Z}} (r - k)\,\varphi_5(r - k) = 0$.
- **Formalization & counterexamples (`Papers/arxiv_2104_07738/AppendixKernels.lean`)**:
  - The printed formula is formalized verbatim as `Papers.arxiv_2104_07738.appendixPhi5Printed`, together with compiling disproofs of continuity at $r = 1/2$ (`not_continuousAt_appendixPhi5Printed_half`), zeroth-moment reproduction at $r = 0$ (`tsum_appendixPhi5Printed_zero_ne_one`), and first-moment reproduction at $r = 1/5$ (`tsum_mul_appendixPhi5Printed_one_fifth_ne_zero`).
  - The standard centered quartic B-spline with $-655$ is formalized as `Papers.arxiv_2104_07738.phi5SplineKernel`, proved continuous on $\mathbb{R}$ (`continuous_phi5SplineKernel`) and proved to satisfy both discrete moment conditions (`sum_phi5SplineKernel_eq_one`, `sum_mul_phi5SplineKernel_eq_zero`).

### 2. Six-Point B-Spline Kernel $\varphi_6$ (`Appendix.tex`, Line 33)

- **Printed formula (`arXiv:2104.07738v1`, `Appendix.tex`, line 33)**: For $0 \le |r| < 1$ with $\kappa = |r| + 3$, the inner branch of the six-point B-spline $\varphi_6(r)$ is printed as
  $$\frac{1}{60}\bigl(-5\kappa^5 + 90\kappa^4 - 630\kappa^3 + 2130\kappa^2 - 3645\kappa + 2193\bigr),$$
  with linear coefficient $-3645\kappa$ in place of $-3465\kappa$ (transposed digits).
- **Note**: At $r = 0$ ($\kappa = 3$), the printed polynomial evaluates to $-507 / 60 = -169 / 20 < 0$ (instead of the standard positive B-spline peak $33 / 60 = 11 / 20$), breaking nonnegativity, continuity at $|r| = 1$, and both discrete moment conditions.
- **Formalization & counterexamples (`Papers/arxiv_2104_07738/AppendixKernels.lean`)**:
  - The printed formula is formalized verbatim as `Papers.arxiv_2104_07738.appendixPhi6Printed`, together with compiling disproofs of nonnegativity (`appendixPhi6Printed_zero_lt_zero`), zeroth-moment reproduction at $r = 0$ (`tsum_appendixPhi6Printed_zero_ne_one`), and first-moment reproduction at $r = 1/5$ (`tsum_mul_appendixPhi6Printed_one_fifth_ne_zero`).
  - The standard centered quintic B-spline with $-3465\kappa$ is formalized as `Papers.arxiv_2104_07738.phi6SplineKernel`, proved nonnegative (`phi6SplineKernel_pos_iff`), continuous on $\mathbb{R}$ (`continuous_phi6SplineKernel`), and proved to satisfy both discrete moment conditions (`sum_phi6SplineKernel_eq_one`, `sum_mul_phi6SplineKernel_eq_zero`).

## Source & Attribution

- **Title**: *A one-sided direct forcing immersed boundary method using moving least squares*
- **Author(s)**: Rahul Bale, Amneet Pal Singh Bhalla, Boyce E. Griffith, Makoto Tsubokura
- **Copyright**: Copyright © 2021 Rahul Bale, Amneet Pal Singh Bhalla, Boyce E. Griffith, Makoto Tsubokura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.07738 (`arXiv:2104.07738v1`); DOI: https://doi.org/10.1016/j.jcp.2021.110359
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized mathematical content**: All analytical definitions, continuous and discrete immersed boundary (IB) operators, conservation laws, operator-splitting and pressure-projection identities, adaptive mesh refinement (AMR) CFL conditions, Backus–Gilbert and standard weighted Moving Least Squares (MLS) formulations and KKT/equivalence theorems, full-support kernel reproduction, one-sided kernel undershoot/overshoot and nullspace-shift theorems, Constant Vector Shift (CVS) and Non-Constant Vector Shift (NCVS) mollification bounds and radial monotonicity comparisons, analytical Navier–Stokes/Stokes validation solutions, and Appendix A kernel moment identities are formalized in Lean 4 with zero `sorry`s.
- **Out-of-scope empirical computations**: Numerical PDE solver runs, floating-point convergence plots, and comparisons against wind-tunnel/DNS tables in Section 5 (oscillating cylinder, sphere wake at $Re \in \{100, 300, 1000, 10000\}$, impulsively started plate/cylinder, and Ahmed vehicle model) are empirical computational experiments rather than deductive mathematical theorems and are not simulated in Lean.
- **Source transcription notes**: Two typographical coefficient discrepancies in Appendix A (`Appendix.tex`, lines 28 and 33) for the five-point and six-point B-spline formulas are documented with compiling counterexamples and corrected definitions in `## Formalization Notes`.

## Module Organization

All paper-specific declarations reside in `namespace Papers.arxiv_2104_07738` and are re-exported by `Papers/arxiv_2104_07738.lean`:

- **`PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares`** (shared library module): Domain-agnostic Backus–Gilbert and standard weighted Moving Least Squares theory, centered Euclidean linear basis, Gram positive-definiteness and polynomial unisolvency, $\mathrm{GL}_\kappa$ basis invariance, polynomial reproduction, fixed-point reproduction ($\mathbf{\Psi} = \mathbf{w}$ when $1 \in \mathrm{span}\{p_j\}$ and $A\mathbf{w} = \mathbf{P}(X)$), Lebesgue quasi-optimality, and multivariate Taylor error bounds.
- **`Papers.arxiv_2104_07738.ContinuousIB`**: Section 2.1 (`ContinuousEqns.tex`) spatial and temporal differential operators on `EuclideanSpace ℝ (Fin d)`, incompressible Navier–Stokes momentum and continuity predicates, interface partition $\Omega = \Omega_b^+(t) \cup \Omega_b^-(t)$, continuous force-spreading and velocity-interpolation operators, $L^2$-adjointness, and continuous power, force, and torque equivalences.
- **`Papers.arxiv_2104_07738.DiscreteIBScheme`**: Section 2.2 (`DiscreteEqns.tex`) collocated-grid discrete IB interpolation and spreading operators, discrete power/force/torque balances, MAC finite-difference operators, fixed-point direct-forcing operator splitting, Brown–Cortez–Minion pressure projection, and AMR convective CFL conditions.
- **`Papers.arxiv_2104_07738.AppendixKernels`**: Appendix A (`Appendix.tex`) 1D regularized IB kernels ($\delta_3$, $\delta_4$), non-reproducing kernels ($\mathrm{RBF}$, $\varphi_2$), five- and six-point B-splines ($\varphi_5$, $\varphi_6$), tensor-product extensions, discrete zeroth- and first-order moment identities, and counterexamples to the printed Appendix A sign/digit typos.
- **`Papers.arxiv_2104_07738.MLSReview`**: Section 3.1 (`MLSTheory.tex`, lines 1–95) Backus–Gilbert constrained quadratic minimization, explicit Backus–Gilbert Lagrangian (`backusGilbertLagrangian`) and KKT stationarity equivalence, closed-form generating weights and Gram matrix structure, equivalence with standard weighted least-squares MLS, data-independence of generating functions, and 2D centered linear basis target vector $\mathbf{P}(\mathbf{X}) = (1, 0, 0)^\top$.
- **`Papers.arxiv_2104_07738.OneSidedMLS`**: Sections 3.1–3.3 and 5.6 (`MLSTheory.tex`, `Results.tex`, `Conclusion.tex`) Lemma 1 full-support kernel invariance, Heaviside-masked one-sided IB/MLS operators, half-space Gram singularity for narrow kernels ($\delta_3$, $\varphi_2$) versus universal positive definiteness for width-$\ge 2$ kernels ($\delta_4$, $\varphi_5$, $\varphi_6$), half-space undershoot/overshoot bounds, and Lemma 2 unrestricted constant nullspace shifting.
- **`Papers.arxiv_2104_07738.MollifiedMLS`**: Sections 3.4 and 3.6 (`MLSTheory.tex`) CVS and NCVS weight-shifting operators, one-sidedness preservation, shifted moment formulas, exact minimum nonnegativity thresholds, reversion on nonnegative generating weights, and radial monotonicity / tail-decay comparison (`ncvsWeights_le_of_antitone_halfSpace_1d`, `peskin4_oneSided_cvs_nonmonotone_vs_ncvs_monotone_witness`).
- **`Papers.arxiv_2104_07738.AnalyticalBenchmarks`**: Section 5 (`Results.tex`) dimensionless flow numbers ($Re$, $KC$, $C_D$, $C_L$, $C_p$, Blasius boundary-layer scaling), Taylor–Green decaying vortex exact 2D Navier–Stokes solution, Stokes' first problem complementary error-function solution, drag coefficient, and 2D Navier–Stokes satisfaction (`satisfiesMomentumEq_stokesFirstVel2D`), and oscillating-cylinder kinematics.

## Source Correspondence

| Source Section / Reference | Lean Declarations (`Papers.arxiv_2104_07738.*`) |
|:--- |:--- |
| Section 2.1 (Continuous IB equations) | `IsInterfacePartition`, `SatisfiesMomentumEq`, `IsDivergenceFreeOn`, `contForceSpread`, `contVelInterp`, `SatisfiesBodyMotion`, `contForceSpread_inner_eq_contVelInterp`, `contEulerianPower_eq_lagrangianPower`, `contForceSpread_integral_eq`, `contForceSpread_torque_eq` |
| Section 2.2.1 (Discrete IB interpolation and spreading) | `gridCellCenter`, `gridCellVolume`, `discVelInterp`, `discForceSpread`, `discTwoSidedInterp`, `discTwoSidedSpread`, `discForceSpread_inner_eq_discVelInterp_inner`, `sum_discForceSpread_eq_of_zeroth_moment`, `sum_torque2D_discForceSpread_eq`, `sum_torque3D_discForceSpread_eq` |
| Section 2.2.2 (Direct-forcing operator splitting, pressure projection, and AMR CFL) | `SatisfiesAdvDiffStep`, `slipVelocity`, `directForcingVelUpdate`, `directForcingVelUpdate_iff_momentum_force`, `projectedCellVel`, `projectedFaceVel`, `bcmPressureUpdate`, `faceDiv_projectedFaceVel_eq_zero`, `split_momentum_fixed_point_eq`, `satisfiesAdvDiffStep_and_projection_nondegenerate_witness`, `amrGridSpacing`, `SatisfiesConvectiveCFL`, `satisfiesConvectiveCFL_min_level_dt`, `satisfiesConvectiveCFL_amr_nondegenerate_witness` |
| Section 3.1 (Backus–Gilbert and standard MLS, Lemma 1, Fig. 2) | `quasiInterp_eq_sum`, `basisMatrix_mulVec_generatingVec_eq_targetVec`, `isLeast_backusGilbert_constrained`, `backusGilbertLagrangian`, `kkt_stationarity_backusGilbertLagrangian_iff`, `multipliers_eq_inv_gramMatrix_mulVec`, `generatingVec_eq_hadamard_factorVec`, `standard_mls_eq_backusGilbert_mls`, `generatingVec_data_independent`, `targetVec_centeredLinearBasis2D_eq_one_zero_zero`, `trivial_factorVec_and_generatingVec_of_moments`, `fullSupport_mls_invariance_delta3Kernel`, `fullSupport_mls_invariance_peskin4Kernel`, `fullSupport_mls_invariance_phi5SplineKernel`, `fullSupport_mls_invariance_phi6SplineKernel`, `fullSupport_mls_modifies_phi2SplineKernel`, `fullSupport_mls_modifies_rbfKernel` |
| Section 3.2 (One-sided MLS operators) | `heavisideBody`, `oneSidedWeightKernel_eq_mul_heavisideBody`, `oneSidedGeneratingVec`, `oneSidedIBKernel`, `discOneSidedInterp`, `discOneSidedSpread`, `discOneSidedSpread_inner_eq_discOneSidedInterp_inner`, `sum_discOneSidedSpread_eq`, `sum_torque2D_discOneSidedSpread_eq`, `sum_torque3D_discOneSidedSpread_eq` |
| Section 3.3 (Nullspace shifting, Lemma 2) | `constShiftWeights`, `constShiftWeights_eq_div_one_add_card_mul`, `basisMatrix_mulVec_constShiftWeights`, `constShiftWeights_first_moment_eq_zero_of_involutive`, `constShiftWeights_moments_at_uniformGridCenter`, `constShiftWeights_second_moment_ne_zero`, `constShiftWeights_of_eq_zero` |
| Sections 3.4 & 3.6 (CVS and NCVS mollification and positivity) | `cvsWeights`, `ncvsWeights`, `ncvsBlendWeights`, `ncvsWeights_of_heaviside_eq_cvsWeights`, `basisMatrix_mulVec_ncvsWeights`, `sum_sub_mul_ncvsWeights_eq`, `minCvsShift`, `minNcvsShift`, `peskin4_oneSided_minNcvsShift_pos_and_nonneg`, `ncvsWeights_le_of_le`, `ncvsWeights_le_of_antitone_halfSpace_1d`, `peskin4_oneSided_ncvsWeights_antitone_1d`, `ncvsWeights_eq_zero_lt_cvsWeights_at_tail`, `cvsWeights_lt_at_tail_of_neg`, `peskin4_oneSided_cvs_nonmonotone_vs_ncvs_monotone_witness` |
| Section 5 (Taylor–Green decaying vortex, Stokes' first problem including Eq. (32), oscillating cylinder, Section 5.6) | `taylorGreenVel`, `taylorGreenPressure`, `isDivergenceFreeOn_taylorGreenVel`, `satisfiesMomentumEq_taylorGreen`, `stokesFirstVel`, `stokesFirstDragCoeff`, `stokesFirstVel_heat_pde`, `stokesFirstWallShearStress`, `stokesFirstDragCoeff_eq_forceCoeff`, `stokesFirstVel2D`, `isDivergenceFreeOn_stokesFirstVel2D`, `satisfiesMomentumEq_stokesFirstVel2D`, `oscillatingCylinderVel`, `not_isUnit_oneSided_gramMatrix_delta3_halfCell`, `posDef_oneSided_gramMatrix_peskin4_halfSpace` |
| Appendix A (Regularized IB and B-spline kernels) | `delta3Kernel`, `peskin4Kernel`, `rbfKernel`, `phi2SplineKernel`, `phi5SplineKernel`, `phi6SplineKernel`, `tensorKernelWeight`, `sum_tensorKernelWeight_eq_one`, `sum_coord_mul_tensorKernelWeight_eq_zero` |
