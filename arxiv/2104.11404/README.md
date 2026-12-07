# Reduced Order Models for Lagrangian Hydrodynamics (`arXiv:2104.11404`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Target source: Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi,
*Reduced order models for Lagrangian hydrodynamics* (`arXiv:2104.11404`, DOI
`10.1016/j.cma.2021.114259`, compiled file `pap_rev.tex`).

### 1. Theorem 5.2 — Omitted Position-Equation Projection Residual (Eq. (5.27))

- **Compiled location**: `pap_rev.tex`, Section 5.2, Theorem 5.2,
  Eq. (5.27) (lines 1824–1841) and proof steps
  Eqs. (5.30)–(5.32) (lines 1901–1953).
- **Note**: In the componentwise integral inequality Eq. (5.30) (line 1907),
  the position error satisfies
  $$\|\varepsilon_x(t)\|_2 \le \|\varepsilon_x(0)\|_2 + \int_0^t \|(\mathbb{I}_{\mathcal{V}} - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2 \, ds + \|M_V^{-1/2}\|_2 \int_0^t \|(\varepsilon_v(s), \varepsilon_e(s), \varepsilon_x(s))\|_W \, ds.$$
  When assembling the three components into Eq. (5.31) (lines 1916–1928) and the
  final theorem statement Eq. (5.27) (lines 1829–1841), the integrated position
  projection residual $\int_0^t \|(\mathbb{I}_{\mathcal{V}} - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2 \, ds$
  was omitted. Without this term (or an additional subspace inclusion assumption such as
  $\tilde{v}(t) \in \mathrm{Range}(\Phi_x)$), the stated inequality Eq. (5.27)
  does not hold in general.
- **Formal counterexample**: `Papers.arxiv_2104_11404.aposteriori_semidiscrete_error_bound_counterexample`
  in `SemidiscreteAposterioriBound.lean` constructs a system on `Fin 2 × Fin 1 × Fin 2` with
  positive-definite non-identity mass matrices $M_V = \mathrm{diag}(2, 3)$ and $M_E = \mathrm{diag}(4)$,
  Euclidean-orthonormal bases $\Phi_v = e_1$, $\Phi_e = I_1$, $\Phi_x = e_2$, valid DEIM oblique
  projectors $P_1, P_2$, zero force $F \equiv 0$ (satisfying Eq. (5.6) with $K_1 = K_2 = 1$),
  and exact FOM and ROM-HR solutions on $[0, 1]$ with zero initial error $\varepsilon(0) = 0$ and
  constant velocity $\tilde{v}(t) = (1, 0)^T \notin \mathrm{Range}(\Phi_x)$. The FOM position
  evolves as $x(t) = (t, 0)^T$ while the ROM position remains $\tilde{x}(t) = (0, 0)^T$, yielding
  $\|\varepsilon(1)\|_W = 1 > 0$ even though every term on the right-hand side of unamended
  Eq. (5.27) vanishes identically.
- **Amended statement and exact corollary**:
  - `Papers.arxiv_2104_11404.aposteriori_semidiscrete_error_bound_repaired` proves the amended
    a-posteriori inequality including $\int_0^t \|(I - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2 \, ds$.
  - `Papers.arxiv_2104_11404.aposteriori_semidiscrete_error_bound_of_vel_in_posSubspace`
    recovers the exact unamended inequality Eq. (5.27) under the sharp
    sufficient condition $\tilde{v}(t) \in \mathrm{Range}(\Phi_x)$ for all $t \in [0, t_f]$.

## Source & Attribution

- **Title**: *Reduced order models for Lagrangian hydrodynamics*
- **Author(s)**: Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, Youngsoo Choi
- **Copyright**: Copyright © 2021 Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, Youngsoo Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11404 (`arXiv:2104.11404v3`); DOI: https://doi.org/10.1016/j.cma.2021.114259; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical constructions, model-reduction formulations, and error-analysis theorems of Copeland, Cheung, Huynh, and Choi, *Reduced order models for Lagrangian hydrodynamics* (`arXiv:2104.11404`, compiled source `pap_rev.tex` + `commands.tex`).

All definitions and theorems are isolated in `namespace Papers.arxiv_2104_11404` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

**Scope summary**:
- **Formalized**: Sections 2–5 in full — continuous Lagrangian compressible Euler equations, finite-element mass matrices, semidiscrete full-order model (FOM) and discrete total energy conservation, RK2-midpoint / RK2-average / RK4 / adaptive CFL time integrators, projection-based reduced order models (ROM), hyper-reduction via oversampled DEIM, Solution Nonlinear Subspace (SNS), Proper Orthogonal Decomposition (POD) thin-SVD optimality and energy criterion, DEIM and sRRQR conditioning bounds, physical and sample-count time windowing, window initial conditions and offset constructions (including parametric inverse-distance weighting), multi-window error stacking, and all three main error theorems in Section 5 (Theorem 5.1 a-priori semidiscrete bound, amended Theorem 5.2 a-posteriori semidiscrete bound together with an exact subspace corollary and a counterexample to the unamended inequality, and Theorem 5.3 fixed-grid and grid-uniform second-order RK2-average truncation error bounds).
- **Non-theorem experimental sections**: Section 6 (Laghos/libROM numerical simulations and empirical speed-up/error plots for Gresho, Sedov, Taylor–Green, and triple-point benchmarks) and Appendix A (Laghos command-line options) contain numerical experiments rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `LagrangianFOM.lean` | Section 2 | `IsContinuousLagrangianEuler`, `kinematicMassMatrix`, `thermodynamicMassMatrix`, `IsSemidiscreteFOMSol`, `totalDiscreteEnergy_const_on`, `midpointRK2Tableau`, `rk2AvgStep`, `totalDiscreteEnergy_rk2AvgStep_eq`, `rk4Tableau`, `cflTimestepEstimate`, `adaptiveStepNext` |
| `WeightedNormsAndProjection.lean` | Section 5 setup | `choleskyOuterLower`, `fullNorm`, `galReducedMass`, `galOrthProj`, `choleskyGalerkinProj`, `qNorm_galerkinForce_le`, `deimObliqProj`, `l2_opNorm_one_sub_deimObliqProj_le` |
| `ReducedOrderModel.lean` | Sections 3.1–3.4, 3.6 | `reducedSubspace`, `liftedState`, `IsGalerkinROMSol`, `hyperReducedCoords`, `IsSemidiscreteROMHRSol`, `romRK2AvgStep`, `IsSemidiscreteROMSNSSol` |
| `PodAndDeim.lean` | Sections 3.5, 3.7 | `podBasis`, `pod_frobenius_optimal`, `podEnergyRatio`, `exists_min_podRank`, `deim_error_bound`, `deim_error_bound_greedy_crude`, `deim_error_bound_srrqr` |
| `TimeWindowing.lean` | Section 4 | `IsWindowPartition`, `uniformWindowGrid`, `windowInitEuclidean`, `windowInitWeighted`, `windowInitWeighted_minimizes_fullNorm`, `exists_sampleWindowPartition`, `idwInterpolate` |
| `SemidiscreteErrorSetup.lean` | Section 5 setup | `contApproxError`, `ForceLipCondition`, `initMismatch`, `projError`, `initMismatch_fullNorm_le_contApproxError`, `aprioriErrorConst`, `aposterioriErrorConst` |
| `SemidiscreteAprioriBound.lean` | Section 5.1 | `apriori_semidiscrete_error_ode`, `apriori_semidiscrete_error_int_decomp`, `apriori_semidiscrete_error_bound_explicit`, `apriori_semidiscrete_error_bound` (Theorem 5.1) |
| `SemidiscreteAposterioriBound.lean` | Section 5.2 | `aposteriori_semidiscrete_error_ode`, `aposteriori_semidiscrete_error_bound_explicit`, `aposteriori_semidiscrete_error_bound_repaired` (Theorem 5.2 repaired), `aposteriori_semidiscrete_error_bound_of_vel_in_posSubspace`, `aposteriori_semidiscrete_error_bound_counterexample` |
| `MultiWindowErrorBounds.lean` | Section 5 (multi-window) | `multiwindow_error_stacking`, `multiwindow_apriori_error_bound`, `multiwindow_aposteriori_error_bound`, `exists_semidiscrete_error_bounds_witness_fin_two` |
| `TruncationErrorTaylor.lean` | Section 5.3 (Part 1) | `discTruncError`, `IsSemidiscreteROMHRSol.contDiffOn_three_liftedState`, `rom_taylor_expansion`, `fullNorm_lifted_taylorRem1_le`, `forceOne_taylor_expansion`, `forceTv_taylor_expansion`, `discTruncError_step_decomposition` |
| `TruncationErrorBound.lean` | Section 5.3 (Part 2) | `ForceJacLipCondition`, `fullNorm_rkErrorCoeff1_le`, `fullNorm_rkErrorCoeff2_le`, `rkErrorCoeff3_cubic_poly_bound`, `discrete_gronwall_rk2_step`, `fully_discrete_truncation_error_bound_uniform`, `fully_discrete_truncation_error_bound` (Theorem 5.3), `exists_fully_discrete_truncation_error_witness_fin_two` |

## Statement Notes

See `## Formalization Notes` for the statement discrepancy identified in Theorem 5.2 (Eq. (5.27)), together with its formal counterexample, amended theorem, and exact subspace corollary.
