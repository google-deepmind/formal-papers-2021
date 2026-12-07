# Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Serry and Jun Liu, *"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"* (`arXiv:2112.13503v5`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs*
- **Author(s)**: Mohamed Serry, Jun Liu
- **Copyright**: Copyright © 2021 Mohamed Serry, Jun Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13503 (`arXiv:2112.13503v5`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2112.13503v5` (`main.tex`).
- **Non-theorem empirical content**: Sections VI-B (5-D CORA plot comparison) and VI-C (MATLAB random-matrix runtime benchmarks and comparison tables) report empirical software simulations without mathematical theorems or proofs and are outside the formalization scope; Section VI-A's closed-form 2-D double integrator reachable set and its under-approximation/convergence guarantees are fully formalized.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2112_13503/Preliminaries.lean` | Spectral radius identities (`Matrix.realSpectralRadius`), induced matrix norms, Lemma 1 (`lem:SpectralRadius`), Lemma 2 (`Lem:ContinuityOfMatrixInverse`). |
| `Papers/arxiv_2112_13503/MatrixLowerBounds.lean` | Full-row-rank pseudoinverse identities, matrix lower bounds, Lemma 3 (`lem:MatrixLowerBounds`), set norms, affine unit balls $\mathbb{A}_n$ (`AffineUnitBall`), Lemma 17 (`lem:BoundingGwithOmega`). |
| `Papers/arxiv_2112_13503/SetMetrics.lean` | Seminorm-induced metric space (`seminormMetricSpace`), Hausdorff distance (`hausdorffDistWrt`), thickening characterization, Lemma 4 (`lem:HausdorffDistance`). |
| `Papers/arxiv_2112_13503/MatrixExpTaylor.lean` | Truncated Taylor expansions $\mathcal{L}(t, k)$ and $\mathcal{T}(t, k)$, remainder $\theta(r, p)$, arbitrary induced-norm bounds, Ostrowski average estimate, $k_{\min}(t)$ and Lemma 7 (`Lem:Kmin`), integral invertibility (`invertibleIntegralTimes`, Lemma 9 `lem:IntegralInvertible`, Lemma 10 `lem:InvertibilityInterval`). |
| `Papers/arxiv_2112_13503/Reachability.lean` | Set-valued Bochner integral (`setValuedIntegral`), LTI trajectories (`ltiSolution`), reachable sets/tubes and norm bounds, Remark 1 (`rem:Applications`), Lemma 5 (`lem:TheoreticalRecursiveRelation`), Lemma 13 (`lem:SemiGroup`), Section V zonotopes, Section VI-A closed-form 2-D double integrator (`doubleIntegratorReachSet_eq`). |
| `Papers/arxiv_2112_13503/UnderApproximation.lean` | Deflation factors $\alpha_m$ (`lem:UnderApproximatingImageofLinearMap`), $\lambda$ (`cor:UnderApproximatingRX`), and $\gamma_m$ (`lem:UnderApproximatingSetValuedIntegral` via Kuratowski–Ryll-Nardzewski measurable selection, `cor:UnderApproximatingRU`), Taylor order criteria $\kappa, \eta$, operators $\mathcal{H}, \mathcal{I}$, Theorem 11 (`thm:ProposedMethod`), Remark 2 (`rem:Assumptions`), zonotope generator counts. |
| `Papers/arxiv_2112_13503/Convergence.lean` | Hahn–Banach seminorm integral inequality, set-valued integral Hausdorff bound, Lemmas 14–16 (`lem:ErrorHomogeneous`, `lem:ErrorInput`, `lem:BoundingSandV`), Theorem 12 (`thm:Convergence`, covering both $\|A\| = 0$ and $\|A\| > 0$ with $N$-independent constants), and joint 2-D double integrator witnesses for Theorems 11 and 12. |

## Source Correspondence

| Source Location | Lean Declaration(s) |
|:--- |:--- |
| Lemma 1 (`lem:SpectralRadius`) | `exists_inducedMatrixNorm_le_realSpectralRadius_add` |
| Lemma 2 (`Lem:ContinuityOfMatrixInverse`) | `isUnit_of_inducedMatrixNorm_sub_mul_lt_one`, `isUnit_of_norm_sub_mul_lt_one` |
| Lemma 3 (`lem:MatrixLowerBounds`) | `smul_closedUnitBall_subset_image_mulVec`, `inv_inducedMatrixNorm_pinv_le_matrixLowerBound`, `matrixLowerBound_mul_le_matrixLowerBound_mul` |
| Lemma 4 (`lem:HausdorffDistance`) | `hausdorffDistWrt_add_le`, `hausdorffDistWrt_image_mulVec_le`, `hausdorffDistWrt_image_mulVec_sub_le`, `hausdorffDistWrt_iUnion_le` |
| Section II Taylor bounds & $\theta$ | `taylorExp`, `taylorExpIntegral`, `expRemainderTheta`, `inducedMatrixNorm_exp_le`, `inducedMatrixNorm_taylorExp_le`, `inducedMatrixNorm_exp_sub_taylorExp_le`, `inducedMatrixNorm_taylorExpIntegral_le` |
| Remark 1 (`rem:Applications`) | `falsification_of_subset_reachTube`, `backwardReachSet`, `exists_ltiSolution_mem_of_mem_backwardReachSet` |
| Lemma 5 (`lem:TheoreticalRecursiveRelation`) | `exactSeqS`, `exactSeqV`, `exactSeqW`, `exactSeqGamma`, `exactSeqS_eq`, `exactSeqV_eq`, `exactSeqW_eq`, `exactSeqGamma_eq`, `iUnion_exactSeqGamma_subset_reachTube` |
| Lemma 6 (`lem:UnderApproximatingImageofLinearMap`) | `alphaMax`, `alphaMax_nonneg`, `image_mulVec_subset_of_le_alphaMax` |
| Deflation $\lambda$ & Corollary 1 (`cor:UnderApproximatingRX`) | `deflationLambda`, `taylorExp_image_subset_homogReachSet` |
| Lemma 7 (`Lem:Kmin`) | `kMin`, `isUnit_taylorExp_of_kMin_le` |
| Lemma 8 (`lem:UnderApproximatingSetValuedIntegral`) & Corollary 2 (`cor:UnderApproximatingRU`) | `gammaMax`, `gammaMax_nonneg`, `integral_image_subset_setValuedIntegral`, `taylorExpIntegral_image_subset_inputReachSet` |
| Lemmas 9–10 (`lem:IntegralInvertible`, `lem:InvertibilityInterval`) | `invertibleIntegralTimes`, `isUnit_integral_exp_iff`, `pureImaginaryEigenvalueModuli`, `tMaxInvertible`, `mem_invertibleIntegralTimes_of_lt_tMaxInvertible`, `exists_invertible_taylorExpIntegral` |
| Definitions $\kappa, \eta, \mathcal{H}, \mathcal{I}$ | `taylorTermsKappa`, `taylorTermsEta`, `homogUnderApprox`, `inputUnderApprox` |
| Theorem 11 (`thm:ProposedMethod`) & Remark 2 (`rem:Assumptions`) | `approxSeqS`, `approxSeqV`, `approxSeqW`, `approxSeqLambda`, `proposedMethod_underApprox`, `approxSeqW_subset_reachSet_zero`, `approxSeqS_subset_reachSet_zero` |
| Section V (Zonotopes & complexity) | `linftyBall`, `zonotopeSet`, `zonotopeSet_eq_vadd_convex_zonotope`, `image_mulVec_zonotopeSet`, `zonotopeSet_add_zonotopeSet`, `exists_zonotopeSet_approxSeqS`, `exists_zonotopeSet_approxSeqV`, `exists_zonotopeSet_approxSeqW`, `exists_zonotopeSet_approxSeqLambda`, `sum_generatorCount_approxSeqLambda` |
| Theorem 12 (`thm:Convergence`), Lemmas 13–16 | `reachSet_semigroup`, `homogUnderApprox_hausdorffDistWrt_le`, `inputUnderApprox_hausdorffDistWrt_le`, `setNorm_exactSeqS_le`, `setNorm_exactSeqV_le`, `convergenceD1`, `convergenceD2`, `convergenceD3`, `convergenceD4`, `proposedMethod_convergence` |
| Appendix Lemma 17 (`lem:BoundingGwithOmega`) | `norm_center_le_setNorm`, `inducedMatrixNorm_gen_le_two_mul_setNorm` |
| Section VI-A (2-D Double Integrator) | `doubleIntegratorA`, `doubleIntegratorX0`, `doubleIntegratorU`, `doubleIntegratorReachSet_eq`, `doubleIntegrator_approxSeqW_subset_closedForm`, `doubleIntegrator_joint_underApprox_and_convergence` |
