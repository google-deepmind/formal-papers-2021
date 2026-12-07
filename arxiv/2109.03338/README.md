# $\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model Predictive Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2109.03338` inside `namespace Papers.arxiv_2109_03338`.

## Formalization Notes

Paper: Kai Pfeiffer and Ludovic Righetti, *"$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model Predictive Control"*, `arXiv:2109.03338` (`mpcIntPt.tex`).

All items below concern compiled mathematical statements in `mpcIntPt.tex` (`arXiv:2109.03338`) and are accompanied by machine-checked counterexamples on genuine matrix/QP carriers together with sharp amended theorems under standard Lean axioms in `namespace Papers.arxiv_2109_03338`.

---

### 1. Predictor-Residual Convergence Test (Section 3, line 349; Section 8, Algorithm 1, lines 641–642, 658)

- **Compiled statement**: Section 3 (line 349) and Algorithm 1 (``, lines 641–642 and 658) test KKT convergence via $\lVert N^\top r_1 \rVert^2 < \epsilon$ (or $\lVert N^\top r_1 \rVert < \epsilon$) where $r_1 = -H y - g + A_e^\top \lambda_e + A_i^\top F$ is evaluated using the predictor vector
  $$F_{\mathrm{pred}} = \lambda_i + W_i^{-1} (\lambda_i \odot (b_i - A_i y))$$
  from `` (lines 299–302).
- **Note**:
  1. Whenever slack consistency $w_i = A_i y - b_i > 0$ ($k_3 = 0$) holds at a strictly interior iterate, $b_i - A_i y = -w_i$ gives $F_{\mathrm{pred}} = \lambda_i - \lambda_i = 0$ identically regardless of $\lambda_i > 0$. Consequently, $N^\top r_1(F_{\mathrm{pred}}) = -N^\top(H y + g)$ vanishes at non-KKT interior points where $\lambda_i \odot w_i > 0$ (`Papers.arxiv_2109_03338.predictor_projected_r1_zero_non_kkt_witness` in `NullSpaceIPM.lean`), as well as at inequality-infeasible points satisfying $A_i y - b_i < 0$ (`Papers.arxiv_2109_03338.predictor_projected_r1_zero_infeasible_witness`).
  2. Conversely, along an equality-feasible interior sequence $(y^{(k)}, \lambda_e^{(k)}, \lambda_i^{(k)}, w_i^{(k)})$ converging to an active-constraint KKT point ($k_1 = 0$, $k_2 = 0$, $k_3 \to 0$, $k_4 \to 0$ with $A_i y^* = b_i$ and $\lambda_i^* > 0$), $N^\top r_1(F_{\mathrm{pred}})$ can remain constant and bounded away from zero (`Papers.arxiv_2109_03338.predictor_projected_r1_bounded_below_along_kkt_limit`).
- **Amended characterization**: Preserving the paper's elimination of the equality multipliers $\lambda_e$, `Papers.arxiv_2109_03338.exists_lamE_isKKTZero_iff_nullSpace_kkt` (`NullSpaceIPM.lean`) proves that whenever $\mathrm{range}(N) = \ker(A_e)$, there exists $\lambda_e$ satisfying the full unperturbed KKT system $K(y, \lambda_e, \lambda_i, w_i) = 0$ if and only if
  $$N^\top (H y + g - A_i^\top \lambda_i) = 0, \qquad b_e - A_e y = 0, \qquad b_i - A_i y + w_i = 0, \qquad \lambda_i \odot w_i = 0.$$

---

### 2. Sign in Case 1 ($P_1$) Sparse QR Factorization (Section 6, lines 511–520)

- **Compiled statement**: For the permuted equality constraint matrix $A_e P_1 = [\mathrm{diag}(-B_{\hat{u},e}, \dots, -B_{\hat{u},e}) \;\mid\; D]$ constructed from $B_{\hat{u},e} = Q_{\hat{u},e} R_{\hat{u},e}$, lines 518–519 write
  $$Q = \mathrm{diag}(Q_{\hat{u},e}, \dots, Q_{\hat{u},e}), \qquad R = \mathrm{diag}(R_{\hat{u},e}, \dots, R_{\hat{u},e}).$$
- **Note**: The product of the printed factors is $\mathrm{diag}(+B_{\hat{u},e}, \dots, +B_{\hat{u},e})$ rather than $\mathrm{diag}(-B_{\hat{u},e}, \dots, -B_{\hat{u},e})$, so back-solving $R z = Q^\top b_e$ yields $A_e x = -b_e \ne b_e$ whenever $b_e \ne 0$. A concrete counterexample on `MPCProblem 2 2 2 2` satisfying $\tilde{\kappa}(B_{\hat{u},e}) < \xi = 10$ is formalized in `Papers.arxiv_2109_03338.erratum_case1_printed_qr_mismatch` (`SparseQRSolve.lean`).
- **Amended factorization**: Negating the orthogonal factor via `sparseQRCase1Q` ($Q = \mathrm{diag}(-Q_{\hat{u},e}, \dots, -Q_{\hat{u},e})$) while keeping positive-diagonal upper-triangular `sparseQRCase1R` restores $Q R = \mathrm{diag}(-B_{\hat{u},e}, \dots, -B_{\hat{u},e})$ (`eqMatLeftBlock_perm1_eq_sparseQRCase1` in `SparseQR.lean`, `witnessCase1_repaired_solves_eq_and_dual` in `SparseQRSolve.lean`).

---

### 3. Signs and Subscript in Case 2 ($P_2$) Sparse QR Factorization (Section 6, lines 522–551)

- **Compiled statement**: For $A_e P_2$, whose leading $T n_x \times T n_x$ block has block diagonal $(-B_{\hat{u},e}, -A_{x,e}, \dots, -A_{x,e})$ and unit block superdiagonal $(I, \dots, I)$, lines 536–550 write $Q = \mathrm{diag}(Q_{\hat{u},e}, Q_{x,e}, \dots, Q_{x,e})$ and $R$ with block diagonal $(R_{\hat{u},e}, R_{x,e}, \dots, R_{x,e})$ and positive block superdiagonal $(Q_{u,e}^\top, Q_{x,e}^\top, \dots, Q_{x,e}^\top)$ (with $Q_{u,e}^\top$ printed in place of $Q_{\hat{u},e}^\top$ at line 545).
- **Note**: Multiplying the printed $Q$ and $R$ yields positive diagonal blocks $(+B_{\hat{u},e}, +A_{x,e}, \dots, +A_{x,e})$ instead of $(-B_{\hat{u},e}, -A_{x,e}, \dots, -A_{x,e})$, so the resulting point fails $A_e x = b_e$. A concrete counterexample on `MPCProblem 2 2 2 2` satisfying $\tilde{\kappa}(B_{\hat{u},e}) \ge \xi$ and $\tilde{\kappa}(A_{x,e}) < \xi$ is proved in `Papers.arxiv_2109_03338.erratum_case2_printed_qr_mismatch` (`SparseQRSolve.lean`).
- **Amended factorization**: Taking $Q = \mathrm{diag}(-Q_{\hat{u},e}, -Q_{x,e}, \dots, -Q_{x,e})$ (`sparseQRCase2Q`) and $R$ with block diagonal $(R_{\hat{u},e}, R_{x,e}, \dots, R_{x,e})$ and block superdiagonal $(-Q_{\hat{u},e}^\top, -Q_{x,e}^\top, \dots, -Q_{x,e}^\top)$ (`sparseQRCase2R`) satisfies $(-Q_{\hat{u},e})(-Q_{\hat{u},e}^\top) = I$ and $(-Q_{x,e})(-Q_{x,e}^\top) = I$ while matching the negated diagonal blocks (`eqMatLeftBlock_perm2_eq_sparseQRCase2` in `SparseQR.lean`, `witnessCase2_repaired_solves_eq_and_dual` in `SparseQRSolve.lean`).

---

### 4. Full-Rank Condition for Bound-Constraint Scaling (Section 7, line 628)

- **Compiled statement**: Line 628 notes that for two-sided bound constraints on both states and controls, the matrix $A_i^\top W_i^{-1} \Lambda_i A_i$ has full rank $n$ "(assuming that $\Lambda_i \ne 0$)".
- **Note**: Taken literally, $\Lambda_i = \mathrm{diag}(\lambda_i) \ne 0$ only requires at least one nonzero multiplier entry; if both lower and upper bound multipliers vanish on some primal coordinate while another coordinate has a positive multiplier, the corresponding diagonal entry of $A_i^\top W_i^{-1} \Lambda_i A_i$ is zero and the rank is strictly less than $n$ (`Papers.arxiv_2109_03338.erratum_bound_ineq_nonzero_lam_not_full_rank` in `OperationalComparison.lean`, giving a rank-$1 < 2$ witness on `MPCVarIdx 1 1 1`).
- **Amended characterization**: For $w_i > 0$ and $\lambda_i \ge 0$, `posDef_bound_ineq_scaling_iff` and `rank_bound_ineq_scaling_mpcVarIdx` (`OperationalComparison.lean`) prove that $A_i^\top W_i^{-1} \Lambda_i A_i$ is positive definite and has full rank $n = T(n_u + n_x)$ if and only if each variable has at least one strictly positive bound multiplier (in particular whenever $\lambda_i > 0$ entrywise, as holds at every strictly interior primal–dual iterate).

## Source & Attribution

- **Title**: *$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model Predictive Control*
- **Author(s)**: Kai Pfeiffer, Ludovic Righetti
- **Copyright**: Copyright © 2021 Kai Pfeiffer, Ludovic Righetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03338 (`arXiv:2109.03338v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, structural derivations, algorithmic invariants, and complexity bounds from Sections 2–8 (plus the structural $n_u$-invariance and dense-cost comparisons discussed in Section 9) of `mpcIntPt.tex` (`arXiv:2109.03338`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

Section 9 (``) additionally reports empirical wall-clock C++/Python solver benchmarks comparing NIPM-MPC against FORCESPRO, FASTMPC, GUROBI, and OSQP on randomly generated matrices and a mass-spring simulation (`figures/perfProfile.png`, `figures/randTestX60U60T60_3.png`, `figures/XU4sparse.png`, `figures/X12U3T30log2.png`, `figures/XU4dense.png`); those empirical runtime measurements are outside the mathematical scope, whereas the underlying mathematical operation-count, $n_u$-invariance, and dense-$\Phi$ dominance claims are formalized in `OperationalComparison.lean`.

Four compiled statement discrepancies in `mpcIntPt.tex` (the predictor-residual stopping criterion in Section 3 / Algorithm 1, the printed sign conventions in Sparse QR Cases 1 and 2 in Section 6, and the literal $\Lambda_i \ne 0$ full-rank condition for bound constraints in Section 7) are documented with machine-checked counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2109_03338` and are exported via `Papers/arxiv_2109_03338.lean`:

| Module | Paper Section | Key Formalized Content |
|:--- |:--- |:--- |
| `MPCFormulation.lean` | Section 2 (``) | Receding-horizon LTI dynamics, quadratic stage/terminal costs, stacked QP matrices (`mpcHessian`, `mpcGrad`, `mpcEqMat`, `mpcEqVec`, `mpcIneqMat`, `mpcIneqVec`), symmetry and positive definiteness (`posDef_mpcHessian`), trajectory/stacked feasibility, objective, and global optimality equivalences (`isMinOn_mpcObj_iff_stacked`), full row rank (`hasFullRowRank_mpcEqMat`), and double-integrator witness `sampleMPCProblem`. |
| `NullSpaceIPM.lean` | Section 3 (``) | Primal–dual KKT system (`IsKKTZero`), 4-block Newton linearization (`IsLinearizedKKTStep`), 2-block augmented system (`ipmAugmentedMat`, `IsAugmentedStep`), predictor/corrector vectors (`predictorF`, `correctorF`), classical vs. null-space projected normal equations (`IsClassicalNormalStep`, `IsProjectedNormalStep`), dual recovery (`IsDualRecoveryStep`), and predictor-residual convergence counterexamples + sharp $\lambda_e$-free characterization (`exists_lamE_isKKTZero_iff_nullSpace_kkt`). |
| `BarrierCalculus.lean` | Section 3 (``) | Log-barrier objective `barrierObj`, Lagrangian `barrierLagrangian`, duality measure `nipmDualityMeasure`, Fréchet derivatives (`HasFDerivAt`) proving $\nabla_q \mathcal{L} = 0 \iff K = 0$ (`barrierLagrangian_stationary_iff_isKKTZero`), 4×4 block Jacobian `kktJacobianMat` (`hasFDerivAt_kktResidualVec`), and fraction-to-boundary step size `nipmStepSize`. |
| `SparseBasisAndCholesky.lean` | Section 4 (``) | Sparse null-space basis `sparseNullBasis` with coupling $C = -B_{u,e}^+ A_{x,e} B_{u,e}$, exact kernel equality `ker_mpcEqMat_eq_range_sparseNullBasis`, block-tridiagonal projections (``, ``) via `Matrix.blockTridiag`, positive definiteness `posDef_projectedMPCPhi`, and block lower-bidiagonal Cholesky factorization and solver (`exists_blockLowerBidiagCholesky`, `exists_projectedMPCPhi_blockCholesky`). |
| `VirtualControls.lean` | Section 5 (``) | Underactuated right-inverse impossibility (`no_rightInverse_of_lt`), Householder QR virtual-control transfer augmentation (`augTransferMat`, `exists_vcQR_transfer`), augmented problem `vcMPCProblem` with $u^* \ge 0$ and $-u^* \ge 0$, and exact trajectory feasibility, objective, and global optimality equivalences (`isMinOn_vcMPCProblem_iff`, `isMinOn_vcMPCProblem_stacked_iff`). |
| `VirtualControlsGeometry.lean` | Section 5 (``) | Projected Hessian/barrier positive definiteness for any semidefinite virtual weight including `rStar = 0` (`posDef_projectedVCHessian`, `posDef_projectedVCPhi`) vs. unprojected singularity (`not_posDef_vcHessian_zero`), projected dimension bounds (`vc_projected_dim_le`, `vc_projected_dim_lt`), empty strict primal interior vs. nonempty primal–dual interior, and underactuated double-integrator witnesses. |
| `SparseQR.lean` | Section 6 (``) | Approximate condition ratio `approxCondRatio` and threshold `qrCondThreshold` ($\xi = 10$), column permutations $P_1, P_2, P_3$, repaired sparse QR factorizations for Cases 1–3, and automatic selector `selectSparseQRPerm` (`exists_sparseQR_selected`). |
| `SparseQRSolve.lean` | Section 6 (``) | $V$-independent initial equality solve `sparseQRFeasPoint`, dual multiplier step reuse `sparseQRDualStep`, printed Case 1–2 QR counterexamples (`erratum_case1_printed_qr_mismatch`, `erratum_case2_printed_qr_mismatch`), and amended Case 1–3 witnesses. |
| `OperationalComparison.lean` | Section 7 (``, ``) & Section 9 | Box-bound scaling diagonalization (`mpcBoundIneqMat_transpose_mul_scaling_mul`), active-multiplier full-rank equivalence (`posDef_bound_ineq_scaling_iff`) and $\Lambda_i \ne 0$ counterexample (`erratum_bound_ineq_nonzero_lam_not_full_rank`), projected bound-constraint off-diagonal density (`bound_ineq_projected_dense_witness`), and operation-count asymptotics and regime comparisons (`nipmOnlineIterOps_isBigO_horizon`, `nipmOnlineIterOps_isLittleO_denseQPCholeskyOps`, `nipmOnlineIterOps_lt_forcesOnlineIterOpsDense`). |
| `NIPMMPCAlgorithm.lean` | Section 8 (``) | Single-Cholesky Mehrotra predictor–corrector algorithm (`nipmInitState`, `nipmIter`, `nipmRun`), $\lambda_e$-free projected residual evaluation, equality-feasibility and strict-interior invariants (`isNIPMInteriorFeas_nipmRun`), single-Cholesky 4-block KKT exactness (`nipmIter_single_cholesky_exact`, `nipmIter_single_cholesky_exact_of_projectedPosDef`), and end-to-end underactuated pipeline (`exists_underactuated_nipmRun`, `vcSample_underactuated_nipmRun_zero`). |
