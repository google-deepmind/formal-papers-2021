module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2111_13037.BenchmarkSystems
import Papers.arxiv_2111_13037.ExperimentalKernel
public import Papers.arxiv_2111_13037.IrregularTimeSeries
import Papers.arxiv_2111_13037.KernelFamilies
public import Papers.arxiv_2111_13037.KernelFlows
import Papers.arxiv_2111_13037.NewtonBasis
import Papers.arxiv_2111_13037.OptimalRecovery
import Papers.arxiv_2111_13037.ReproducingKernel

/-!
# Learning Dynamical Systems from Data: Irregularly-Sampled Time Series

Synthesis module for the formalization of:

* Jonghyeon Lee, Edward De Brouwer, Boumediene Hamzi, and Houman Owhadi,
  *Learning dynamical systems from data: A simple cross-validation perspective, part III:
  Irregularly-Sampled Time Series*, `arXiv:2111.13037v2` (`submitted2.tex`; published in
  *Physica D: Nonlinear Phenomena*, Volume 454, 15 November 2023, 133853,
  `https://doi.org/10.1016/j.physd.2023.133853`).

All definitions, propositions, theorems, and refutations/repairs from the paper and its
appendix are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
across eight modules under `namespace Papers.arxiv_2111_13037` (see `README.md#formalization-notes`
for details on the refuted kernel formulas and their positive-semidefinite repairs):

* `Papers.arxiv_2111_13037.ReproducingKernel`: Non-circular reproducing kernel predicate
  `IsReproducingKernelOf`, uniqueness/symmetry/positive-semidefiniteness/inner-product properties
  of reproducing kernels (Appendix 5.1, Definition 5.1 and Proposition 5.1), canonical `RKHS`
  interface, the Moore--Aronszajn and Riesz point-evaluation theorems (Theorem 5.1), and the
  Kolmogorov feature-map characterization (Theorem 5.2).
* `Papers.arxiv_2111_13037.KernelFamilies`: The seven standard kernel families (Appendix 5.1,
  Examples (1)--(7)) and the five-term composite time-series kernel (Section 3, Equation (7) of
  earlier v1 preprint), positive semidefiniteness proofs for Examples (1)--(5) and 1D Example (7),
  standard-axiom counterexample disproofs for Example (6), 2D Example (7), and Equation (7), and
  sharp positive-semidefinite repairs (`tentKernel`, `prodLocallyPeriodicKernel`,
  `repairedCompositeKernel`).
* `Papers.arxiv_2111_13037.ExperimentalKernel`: The unnumbered 24-parameter experimental
  time-series kernel (Section 3, `submitted2.tex`, `arXiv:2111.13037v2`), standard-axiom
  counterexample disproofs (including at all-unit parameters), and sharp coordinate-product
  positive-semidefinite repair (`repairedExperimentalKernel`).
* `Papers.arxiv_2111_13037.OptimalRecovery`: Sample Gram matrices and cross vectors,
  Banach-space quadratic norms via $Q : \mathcal{B}^* \simeq \mathcal{B}$, dual variational
  norm identity, and direct $Q$-norm `sSup` minimax optimality and strict uniqueness,
  Hilbert-space optimal recovery with exact `sSup` minimax optimality and strict uniqueness, the
  classical RKHS representer theorem, RKHS norm lower bound, and Kriging pointwise error bound
  (Appendix 5.2, Equations (13)--(18)).
* `Papers.arxiv_2111_13037.KernelFlows`: Nugget-regularized Gram matrices
  $K(X, X) + \lambda I$, scalar and vector-valued kernel ridge regression (KRR) predictors,
  exact RKHS variational optimality of KRR, the Kernel Flows cross-validation loss $\rho(\theta)$
  (Section 2.3, Equation (5)) with Properties (a)--(c), and gradient descent step decrease.
* `Papers.arxiv_2111_13037.NewtonBasis`: Positive-definite Cholesky factorization $A = L L^\top$,
  Cholesky-orthonormalized Newton bases $v_j = \sum_i (L^{-\top})_{ij} K_{x_i}$, span equivalence,
  block Cholesky updates, and exact incremental real-time RKHS interpolant updates (Section 3,
  Remark).
* `Papers.arxiv_2111_13037.IrregularTimeSeries`: Quantized irregular observation-time schemes
  $\Delta_k = \alpha_k \delta_t$, regular vs. Euler vs. time-aware irregular delay-embedding
  models (Sections 2.1--2.5), the irregular-sampling separation theorem for autonomous flows with
  a continuous periodic-flow witness, multi-step chunked autoregressive rollout, and vector-valued
  forecast evaluation metrics ($\mathrm{MSE}$ and $R^2$).
* `Papers.arxiv_2111_13037.BenchmarkSystems`: Exact Fréchet derivative (`HasFDerivAt`) and
  Jacobian analyses, determinants/divergences, symmetries, and equilibrium classifications for the
  Hénon map, Van der Pol oscillator, and Lorenz system (Subsections 3.1--3.3).

## Main declarations

* `Papers.arxiv_2111_13037.irregularKernelFlows_pipeline_guarantees`: end-to-end synthesis
  theorem combining irregular time-delay windowing (`IrregularTimeSeries`), positive-semidefinite
  KRR invertibility (`KernelFlows`), and Kernel Flows cross-validation loss bounds
  $0 \le \rho(\theta) \le 1$ under injective subsampling.

## Source correspondence

* Section 2 (Statement of the problem and proposed solution):
  - Subsection 2.1--2.2 (Eqs. (1)--(3)):
    `timeDiff`, `regularDelayWindow`, `satisfiesRegularDelayModel`, `sampleGramMatrix`,
    `regSampleGramMatrix`, `krrDualWeights`, `krrPredictor`, `krrVecPredictor`, `krrElement`.
  - Subsection 2.3 (Eqs. (4)--(5), properties (a)--(c), Step 4):
    `krrRegLoss`, `krrRegLoss_krrElement_eq_quadForm`, `krrRegLoss_eq_add_sq`, `kernelFlowsRho`,
    `krrQuadForm_subsample_le`, `kernelFlowsRho_zero_eq_relSqError`,
    `kernelFlowsRho_pos_eq_relRegLoss`, `kernelFlowsRho_mem_Icc`, `kernelFlowsGradStep`,
    `exists_step_kernelFlowsGradStep_lt`.
  - Subsection 2.4--2.5 (Eqs. (6)--(7)):
    `eulerStep`, `eulerDividedDiff`, `irregularDelayWindow`, `satisfiesIrregularDelayModel`,
    `flow_satisfiesIrregularDelayModel_one`, `not_exists_regularDelayModel_of_irregular_flow`,
    `exists_continuous_periodic_flow_irregular_separation`.
* Section 3 (Experiments, metrics, experimental kernels, dynamical systems, Newton basis):
  - Irregular sampling & forecast metrics: `irregularTimeDiff`, `irregularObsTime`,
    `multistepRollout`, `chunkPredict`, `testSampleMean`, `forecastMSE`, `forecastR2`,
    `forecastR2_neg_iff_mse_gt_mean_mse`.
  - Unnumbered 24-parameter experimental kernel (`submitted2.tex`): `ExperimentalKernelParams`,
    `defaultExperimentalKernelParams`, `experimentalKernel`,
    `not_posSemidef_experimentalKernel_of_diag_neg`,
    `not_posSemidef_experimentalKernel_of_s_only`, `not_posSemidef_experimentalKernel_default`,
    `repairedExperimentalKernel`, `posSemidef_repairedExperimentalKernel`.
  - Equation (7) composite kernel (earlier v1 preprint): `l1VecNorm`, `CompositeKernelParams`,
    `compositeKernel`, `not_posSemidef_compositeKernel_of_gamma4`,
    `not_posSemidef_compositeKernel_default`, `repairedCompositeKernel`,
    `posSemidef_repairedCompositeKernel`.
  - Subsection 3.1 (Hénon map): `henonA`, `henonB`, `henonMap`, `henonFDeriv`,
    `hasFDerivAt_henonMap`, `henonJacobianMatrix`, `det_henonJacobianMatrix`, `henonInverse`,
    `henonEquiv`, `henonMap_eq_self_iff`, `exists_two_fixedPts_henonMap_paper`.
  - Subsection 3.2 (Van der Pol oscillator): `vanDerPolEps`, `vanDerPolF`, `vanDerPolG`,
    `vanDerPolVectorField`, `vanDerPolFDeriv`, `hasFDerivAt_vanDerPolVectorField`,
    `vanDerPolEquilibrium`, `vanDerPolVectorField_eq_zero_iff`, `vanDerPolJacobianMatrix`,
    `trace_vanDerPolJacobianMatrix_equilibrium`, `det_vanDerPolJacobianMatrix`.
  - Subsection 3.3 (Lorenz system): `lorenzSigma`, `lorenzRho`, `lorenzBeta`,
    `lorenzVectorField`, `lorenzFDeriv`, `hasFDerivAt_lorenzVectorField`, `lorenzSymmetry`,
    `lorenzJacobianMatrix`, `trace_lorenzJacobianMatrix`, `lorenzVectorField_eq_zero_iff`,
    `lorenzEquilibriumPos`, `lorenzEquilibriumNeg`, `lorenzVectorField_eq_zero_classification`.
  - Remark on real-time learning and Newton basis: `rkhsGramMatrix`, `exists_posDef_cholesky`,
    `newtonBasisVec`, `inner_newtonBasisVec_eq`, `orthonormal_newtonBasisVec_of_cholesky`,
    `span_newtonBasisVec_eq_span`, `exists_block_cholesky_update`,
    `rkhsOptimalRecovery_append_eq_add_newton`, `newtonExpansion`, `newtonExpansion_append`.
* Section 5 (Appendix on RKHSs and optimal recovery):
  - Subsection 5.1 (Definition 5.1, Proposition 5.1, Examples (1)--(7), Theorems 5.1--5.2):
    `IsReproducingKernelOf`, `rkhsScalarKernel`, `rkhsKernelSection`, `rkhs_span_dense`,
    `rkhs_reproducing`, `reproducingKernel_unique`, `rkhsScalarKernel_symm`,
    `rkhsScalarKernel_quadForm_nonneg`, `posSemidef_rkhsScalarKernel`, `inner_rkhsKernelSection`,
    `constKernel`, `linearKernel`, `polynomialKernel`, `laplaceKernel`, `gaussianKernel`,
    `triangularKernel`, `not_posSemidef_triangularKernel_Icc`, `tentKernel`,
    `posSemidef_tentKernel_real`, `locallyPeriodicKernel`, `posSemidef_locallyPeriodicKernel_real`,
    `not_posSemidef_locallyPeriodicKernel_unitSquare`, `prodLocallyPeriodicKernel`,
    `posSemidef_prodLocallyPeriodicKernel`, `mooreAronszajn_exists_rkhs`,
    `riesz_exists_reproducingKernel_of_eval_bounded`, `posSemidef_iff_exists_featureMap`.
  - Subsection 5.2 (Eqs. (13)--(16) and (18)):
    `dualQuadInner`, `dualQuadNormSq`, `dualQuadNormSq_eq_sSup`, `dualOptimalRecoveryGram`,
    `dualOptimalRecoverySol`, `dualOptimalRecoveryFixedDataRisk`,
    `dualOptimalRecoveryFixedDataRisk_vStar_le`, `dualOptimalRecoveryGamePayoff`,
    `dualOptimalRecoveryGamePayoff_optimalRecoverySol_le`, `optimalRecoveryGram`,
    `optimalRecoverySol`, `optimalRecoveryFixedDataRisk_vStar_le`,
    `optimalRecoveryFixedDataRisk_vStar_lt_of_ne`,
    `optimalRecoveryGamePayoff_optimalRecoverySol_le`, `rkhsOptimalRecovery`,
    `rkhsOptimalRecovery_apply`, `rkhsOptimalRecovery_eval`,
    `sqrt_quadForm_le_norm_of_rkhs_interpolates`, `krigingCondVar`, `krigingCondStd`,
    `abs_eval_sub_rkhsOptimalRecovery_le_norm`.
-/

public noncomputable section

namespace Papers.arxiv_2111_13037

/-- End-to-end mathematical guarantees for the irregular time-series Kernel Flows learning pipeline:
given an observed trajectory `x : ℕ → S` at observation times `t : ℕ → ℝ`, delay length `τ : ℕ`,
a positive-semidefinite kernel `K` on time-aware delay windows `Fin τ → S × ℝ`, batch sample size
`M`, sub-batch sample size `m` embedded via an injective subsampling map `ι : Fin m → Fin M`,
training window indices `π : Fin M → ℕ`, scalar targets `yPi : Fin M → ℝ`, and nugget `0 < lam`,
the nugget-regularized Gram matrix on the batch delay windows
`X_k = irregularDelayWindow τ x t (π k)` is strictly positive definite and invertible, and the
Kernel Flows cross-validation ratio `kernelFlowsRho` lies in `[0, 1]`. -/
theorem irregularKernelFlows_pipeline_guarantees {S : Type*} {τ M m : ℕ}
    (x : ℕ → S) (t : ℕ → ℝ) {K : (Fin τ → S × ℝ) → (Fin τ → S × ℝ) → ℝ}
    (hK : Matrix.PosSemidef K) (π : Fin M → ℕ) {ι : Fin m → Fin M} (hι : Function.Injective ι)
    (yPi : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (regSampleGramMatrix K (fun i ↦ irregularDelayWindow τ x t (π i)) lam).PosDef ∧
      IsUnit (regSampleGramMatrix K (fun i ↦ irregularDelayWindow τ x t (π i)) lam) ∧
      kernelFlowsRho K (fun i ↦ irregularDelayWindow τ x t (π i)) yPi
        ((fun i ↦ irregularDelayWindow τ x t (π i)) ∘ ι) (yPi ∘ ι) lam ∈
          Set.Icc (0 : ℝ) 1 := by
  refine ⟨posDef_regSampleGramMatrix hK _ hlam,
    isUnit_regSampleGramMatrix hK _ hlam,
    kernelFlowsRho_mem_Icc hK _ yPi hlam hι⟩

end Papers.arxiv_2111_13037
