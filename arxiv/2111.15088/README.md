# A Novel Multigrid Method for Elliptic Distributed Control Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:2111.15088v1`**, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero imported `megatheorem`s and zero open-conjecture
hypotheses:

- **Author**: Yunhui He
- **Title**: *A novel multigrid method for elliptic distributed control problems*
- **Preprint**: [`arXiv:2111.15088v1`](https://arxiv.org/abs/2111.15088) (`math.NA`, 29 Nov 2021)

## Formalization Notes

The following minor discrepancy was found in `mass_control.tex`
(`arXiv:2111.15088v1`) during formalization:

1. **Section 2, Equation (8) vs. Equation (9) (`arXiv:2111.15088v1`, lines 155–163)**:
   - **Source text**: Equation (8) writes the preconditioned
     relaxation update as
     $$\hat{z}_k = z_k - \omega \mathcal{K}_h^{-1}(b_h - \mathcal{L}_h z_k) = z_k - \omega \delta z,$$
     with a minus sign, and then states in Equation (9) that the
     corresponding error-propagation operator is
     $$\mathcal{S}_h = I - \omega \mathcal{K}_h^{-1}\mathcal{L}_h.$$
   - **Note**: For an exact solution $\mathcal{L}_h z^* = b_h$ and residual $r_k = b_h -
     \mathcal{L}_h z_k = \mathcal{L}_h(z^* - z_k)$, subtracting $\omega \mathcal{K}_h^{-1} r_k$ yields
     $$z^* - \hat{z}_k = (I + \omega \mathcal{K}_h^{-1}\mathcal{L}_h)(z^* - z_k)$$
     (and symmetrically $\hat{z}_k - z^* = (I + \omega \mathcal{K}_h^{-1}\mathcal{L}_h)(z_k - z^*)$),
     whereas Equation (9) and all smoothing-factor theorems in Section 3 use $I - \omega
     \mathcal{K}_h^{-1}\mathcal{L}_h$.
   - **Counterexample**: On the concrete two-dimensional $Q_1$ distributed-control
     saddle-point system `L = q1ControlSaddleMatrix 2 (1 / 3) 1` preconditioned by
     `K = q1StiffnessBSRPrecond 1 1 2 (1 / 3)` at `m = 2`, `h = 1 / 3`, `β = 1`, `α = 1`, and
     `ω = 3 / 4`, theorem [`errata_eq8_sign_counterexample_q1`](Papers/arxiv_2111_15088/ControlDiscretization.lean) proves
     that there exist `z_star`, `b`, and `z` satisfying `L *ᵥ z_star = b` for which the literal
     minus-sign update [`relaxationStepLiteralMinus`](Papers/arxiv_2111_15088/ControlDiscretization.lean) disagrees with
     [`relaxationErrorMatrix`](Papers/arxiv_2111_15088/ControlDiscretization.lean) under both sign conventions `z_star - z`
     and `z - z_star`.
   - **Formalized statement**: Using addition for the correction step,
     $$\hat{z}_k = z_k + \omega \mathcal{K}_h^{-1}(b_h - \mathcal{L}_h z_k)$$
     ([`relaxationStep`](Papers/arxiv_2111_15088/ControlDiscretization.lean)), yields exact error propagation
     $z^* - \hat{z}_k = (I - \omega \mathcal{K}_h^{-1}\mathcal{L}_h)(z^* - z_k)$
     ([`sub_relaxationStep_eq_errorMatrix_mulVec`](Papers/arxiv_2111_15088/ControlDiscretization.lean) and
     [`relaxationStep_sub_eq_errorMatrix_mulVec`](Papers/arxiv_2111_15088/ControlDiscretization.lean)) matching
     Equation (9) and the entire Section 3 LFA smoothing analysis.

## Source & Attribution

- **Title**: *A novel multigrid method for elliptic distributed control problems*
- **Author / Creator**: Yunhui He
- **Source**: <https://arxiv.org/abs/2111.15088> (exact version formalized: `arXiv:2111.15088v1`,
  submitted 29 Nov 2021)
- **Copyright**: Copyright © 2021 Yunhui He (retained by the original author(s) under the license)
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: The Lean 4 source files in `Papers/arxiv_2111_15088/`,
  `Papers/arxiv_2111_15088.lean`, `Papers/arxiv_2111_15088/README.md`, and
  `## Formalization Notes` are an AI-generated formal mathematical translation and
  adaptation of `arXiv:2111.15088v1` into Lean 4 on top of Mathlib and TauCeti.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission,
  review, or endorsement by Yunhui He or any affiliated institution.

## Scope & Mathematical Overview

All continuous and discrete analytical definitions, theorems, lemmas, corollaries, remarks,
finite-grid spectral bridges, four-harmonic two-grid convergence bounds, discrete LFA sampling-grid
invariants, and empirical convergence-rate relations of `arXiv:2111.15088v1` are proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The floating-point MATLAB
$32 \times 32$ two-grid eigenvalue scans in Tables 1–2 and finite-grid $W$-cycle /
inner-$V(2,2)$-cycle benchmark runs in Tables 3–6 are empirical numerical experiments outside formal
proof scope beyond these analytical and algebraic properties:

- **Section 1 & Section 2 (`ControlDiscretization.lean`, `FourierStencils.lean`)**:
  - Continuous $L^2$-regularized distributed Poisson optimal control on slab-contained planar open
    domains $\Omega \subset \mathbb{R}^2$ (`IsWeakPoissonState`, `controlCostFunctional`), where the
    state $u \in H^1(\Omega)$ (`TauCeti.W1p volume Omega 2`) satisfies the boundary trace condition
    $u - u_g \in H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) for boundary lift
    $u_g \in H^1(\Omega)$ and control $f \in L^2(\Omega)$; Lax–Milgram solvability of the state
    equation (`existsUnique_isWeakPoissonState`), existence, uniqueness, and strict global
    optimality of $(u^*, f^*) \in H^1(\Omega) \times L^2(\Omega)$ for $\beta > 0$
    (`existsUnique_optimalControlPair`, `controlCostFunctional_lt_of_optimal`), and the unit-square
    benchmark domain $\Omega = (0, 1)^2$ (`openUnitSquare2D`) with both the zero-data test
    (`optimalControlPair_zero_data`) and the nonzero piecewise biquadratic target $\hat{u}$
    (`piecewiseBiquadraticTargetLp`, `norm_sq_piecewiseBiquadraticTargetLp`).
  - Discrete 2D $Q_1$ finite-element mass matrix $M = M_1 \otimes M_1$, stiffness matrix $K$, and
    five-point finite-difference Laplacian $A_{fd}$ on uniform interior grids (`Matrix.q1Mass2D`,
    `Matrix.q1Stiffness2D`, `Matrix.laplacian2D`), positive definiteness, orthonormal DST-I
    eigenbases, and exact finite-box eigenvalues matching the infinite-grid LFA symbols at discrete
    Dirichlet frequencies (`q1Mass2DEigenvalue_eq_q1MassSymbol2D`,
    `q1Stiffness2DEigenvalue_eq_q1StiffnessSymbol2D`,
    `laplacian2DEigenvalue_eq_fdLaplacianSymbol2D`).
  - $3 \times 3$ block KKT matrix (`control3BlockMatrix`) and $2 \times 2$ saddle-point formulation
    $\mathcal{L}_h$ (`controlSaddleMatrix`, `q1ControlSaddleMatrix`), nonsingularity and exact KKT
    optimality equivalence (`isUnit_controlSaddleMatrix`, `controlSaddleMatrix_kkt_iff`), two-stage
    Braess–Sarazin preconditioning (`bsrPreconditioner_mulVec_eq_iff_twoStage`), stiffness-based BSR
    preconditioner $\mathcal{K}_f$ (`stiffnessBSRPrecond`, `q1StiffnessBSRPrecond`) with the
    matrix-inversion-free approximate Schur complement
    $B C_f^{-1} B^T = \frac{1}{2\beta} M A_{fd} M^T + K A_{fd} K^T$ (`schur_stiffnessApproxInv`,
    `schur_stiffnessApproxBlock`), and diagonal-mass Jacobi BSR preconditioner $\mathcal{K}_D$
    (`jacobiBSRPrecond`, `q1JacobiBSRPrecond`).
- **Section 3 (`FourierStencils.lean`, `BraessSarazinLFA.lean`, `TwoGridConvergence.lean`,
  `TwoGridBounds.lean`)**:
  - Shift-invariant Toeplitz stencil operators on $\ell^2(\mathbf{G}_h)$ (`stencil2DL2Op`), compact
    cosine-pair characterization of $T^{\mathrm{high}} = [-\pi/2, 3\pi/2)^2 \setminus
    [-\pi/2, \pi/2)^2$ (`cosPair_image_highFreqDomain`), $3 \times 3$ block symbols
    $\widetilde{\mathcal{L}}(\boldsymbol{\theta})$,
    $\widetilde{\mathcal{K}}_f(\boldsymbol{\theta})$, and
    $\widetilde{\mathcal{S}}_B(\boldsymbol{\theta})$, and generalized characteristic determinant
    factorization $(1 - \lambda)^2 (a - \lambda \alpha_B \hat{a})(-2\beta b^2 - a^2)$
    (`det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol`), giving eigenvalue $1 - \omega_B$ with
    multiplicity $2$ and $1 - \frac{\omega_B}{\alpha_B}\frac{a}{\hat{a}}$ with multiplicity $1$
    (`spectrum_stiffnessBSRErrorSymbol`, `matrixSpectralRadius_stiffnessBSRErrorSymbol`).
  - Sharp high-frequency ratio enclosure $a / \hat{a} = \widetilde{M}\widetilde{A}_{fd} \in
    [8/9, 16/9]$ over $T^{\mathrm{high}}$ (`ratio_q1Mass_fdLaplacianInv_mem_Icc`, Lemma 3.1),
    scalar mass–Laplacian smoothers (`optimalLFASmoothingFactor_massApproxLaplaceErrorSymbol`,
    `optimalLFASmoothingFactor_laplaceApproxMassErrorSymbol`, Lemma 3.2 and Corollary 3.1), Theorem
    3.1 proving $\mu_{\mathrm{opt}, B} = \frac{1}{3}$ uniquely at $\omega_B = \frac{3}{4}$ for
    $\alpha = 1$ (`optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol`,
    `lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_le_iff`), and scaling invariance across
    $\alpha \in [8/9, 16/9]$ with $\omega_B = \frac{3}{4}\alpha$
    (`optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_joint`,
    `optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_eq_one_third_iff`).
  - Diagonal-mass Jacobi BSR analysis ($\mathrm{diag}(M)$ symbol $a_D = \frac{4}{9}h^2$), proving
    $a / a_D \in [1/4, 3/2]$ over $T^{\mathrm{high}}$ (`ratio_q1Mass_diagMass_mem_Icc`), Theorem 3.2
    establishing $\mu_{\mathrm{opt}, D} = \frac{5}{7}$ uniquely at $\omega_D = \frac{8}{7}$
    (`optimalLFASmoothingFactor_jacobiBSRErrorSymbol`,
    `lfaSmoothingFactor_jacobiBSRErrorSymbol_le_iff`), and strict convergence superiority
    $\frac{1}{3} < \frac{5}{7}$ (`optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR`).
  - Standard bilinear prolongation/restriction stencils (`bilinearProlongStencil2D`), coupled
    $12 \times 12$ four-harmonic two-grid symbol (`twoGridSymbol`), four-harmonic preconditioner
    nonsingularity across $T^{\mathrm{low}} \setminus \{(0, 0)\}$
    (`isUnit_stiffnessBSRPrecondSymbol_harmonicFreq`), exact corner spectral radius
    $(1/3)^{\nu_1 + \nu_2}$ at $(-\pi/2, -\pi/2)$
    (`matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair`), universal nonsingularity of the
    $3 \times 3$ Galerkin coarse-grid symbol for all $\boldsymbol{\theta} \in \mathbb{R}^2$
    (`isUnit_galerkinCoarseSymbol`), uniform spectral boundedness (`BddAbove`) across both
    $T^{\mathrm{low}} \setminus \{(0, 0)\}$ and $T^{\mathrm{low}}$
    (`bddAbove_twoGridSymbol_punctured_lowFreqDomain`, `bddAbove_twoGridSymbol_lowFreqDomain`), and
    unconditional lower bounds $(1/3)^{\nu_1 + \nu_2}$ on the punctured and full two-grid LFA
    factors (`one_third_pow_le_lfaTwoGridFactorOn_punctured`,
    `one_third_pow_le_lfaTwoGridFactor`).
- **Section 4 (`MultigridValidation.lean`)**:
  - Discrete $32 \times 32$ Fourier sampling grid `lfaSampleFreq32` with step $\tau = \pi/64$ in
    $[-\pi/2 + \tau, \pi/2 - \tau]^2 \subseteq T^{\mathrm{low}} \setminus \{(0, 0)\}$, verified
    nonsingularity of both `stiffnessBSRPrecondSymbol` (across all four harmonics) and
    `galerkinCoarseSymbol` at every sample node, 3-digit decimal enclosures (`0.333`, `0.111`,
    `0.037`, `0.012`) and two-grid bounds for $\mu^\nu$ ($\nu = 1, 2, 3, 4$,
    `exactStiffnessBSR_pow_mem_decimal_intervals`), the empirical $n$-step convergence factor
    $\hat{\rho}_h = (\|d_h^{(n)}\|_2 / \|d_h^{(0)}\|_2)^{1/n}$ (`measuredConvergenceFactor`,
    `measuredConvergenceFactor_pow`, `measuredConvergenceFactor_lt_rpow_iff_div_lt`), relative
    residual stopping bounds for $n = 19$ and $n = 10$
    (`residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_nineteen_le`,
    `residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_ten_le`), and the joint concrete
    witness `intendedDomainWitness_m4` (`m = 4`, `h = 1/5`, $\beta = 10^{-2}$).

## Module Map & Source Correspondence

| Lean Module | Source Correspondence (`arXiv:2111.15088v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_15088.lean` | Umbrella re-export of Sections 1–4 (including Tables 1–6 analytical invariants & Section 2 formalization note note) | Re-exports `ControlDiscretization`, `FourierStencils`, `BraessSarazinLFA`, `TwoGridConvergence`, `TwoGridBounds`, `MultigridValidation` |
| `Papers/arxiv_2111_15088/ControlDiscretization.lean` | Sec. 1 (–), Sec. 2 (–, including Eq. (8) sign counterexample), Sec. 3.2, Sec. 4.2 | `IsWeakPoissonState`, `controlCostFunctional`, `existsUnique_optimalControlPair`, `piecewiseBiquadraticTargetLp`, `control3BlockMatrix`, `controlSaddleMatrix`, `controlSaddleMatrix_kkt_iff`, `bsrPreconditioner_mulVec_eq_iff_twoStage`, `schur_stiffnessApproxBlock`, `q1ControlSaddleMatrix`, `q1StiffnessBSRPrecond`, `errata_eq8_sign_counterexample_q1` |
| `Papers/arxiv_2111_15088/FourierStencils.lean` | Sec. 2–3 (, , , –) | `stencil2DL2Op`, `cosPair_image_highFreqDomain`, `lfaSmoothingFactor`, `optimalLFASmoothingFactor`, `lfaTwoGridFactor`, `q1MassSymbol2D`, `q1StiffnessSymbol2D`, `fdLaplacianSymbol2D` |
| `Papers/arxiv_2111_15088/BraessSarazinLFA.lean` | Sec. 3.2 (, , , , , ) | `det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol`, `ratio_q1Mass_fdLaplacianInv_mem_Icc`, `optimalLFASmoothingFactor_massApproxLaplaceErrorSymbol`, `optimalLFASmoothingFactor_laplaceApproxMassErrorSymbol`, `optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol`, `lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_le_iff`, `optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_eq_one_third_iff`, `optimalLFASmoothingFactor_jacobiBSRErrorSymbol`, `optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR` |
| `Papers/arxiv_2111_15088/TwoGridConvergence.lean` | Sec. 3 & Sec. 4.1 (`LFA predictions`) | `bilinearProlongStencil2D`, `harmonicFreq`, `galerkinCoarseSymbol`, `twoGridSymbol`, `isUnit_stiffnessBSRPrecondSymbol_harmonicFreq`, `matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair` |
| `Papers/arxiv_2111_15088/TwoGridBounds.lean` | Sec. 3 & Sec. 4.1 (`LFA predictions`) | `isUnit_galerkinCoarseSymbol`, `bddAbove_twoGridSymbol_punctured_lowFreqDomain`, `bddAbove_twoGridSymbol_lowFreqDomain`, `one_third_pow_le_lfaTwoGridFactorOn_punctured`, `one_third_pow_le_lfaTwoGridFactor` |
| `Papers/arxiv_2111_15088/MultigridValidation.lean` | Sec. 4.1 () & Sec. 4.2 (–) | `lfaSampleFreq32`, `isUnit_stiffnessBSRPrecondSymbol_lfaSampleFreq32`, `isUnit_galerkinCoarseSymbol_lfaSampleFreq32`, `exactStiffnessBSR_pow_mem_decimal_intervals`, `measuredConvergenceFactor`, `measuredConvergenceFactor_pow`, `measuredConvergenceFactor_lt_rpow_iff_div_lt`, `residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_nineteen_le`, `residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_ten_le`, `intendedDomainWitness_m4` |
