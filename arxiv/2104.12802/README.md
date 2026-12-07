# Formalization of `arXiv:2104.12802v3` (*Inf-Sup-Constant-Free State Error Estimator for Model Order Reduction of Parametric Systems in Electromagnetics*)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Chellappa, Feng, de la Rubia, and Benner (`arXiv:2104.12802v3`), proved entirely inside `namespace Papers.arxiv_2104_12802` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Notes

All notes below pertain strictly to compiled source text in `InfSup_Free_Error_Estimation_MPITemplate.tex` (`arXiv:2104.12802v3`).

1. **Section 4 (Eqs. (15), (17), (19), (20), lines 389–437): real-bilinear transpose forms applied to complex state vectors**
   - **Compiled claim**: In Sections 2 and 5, the standing parametric system $A(\mu) x(\mu) = b(\mu)$ is complex-valued ($A(\mu) \in \mathbb{C}^{n \times n}$, $x(\mu), \hat{x}(\mu), e(\mu) \in \mathbb{C}^n$, with $\Sigma = I$ in Subsection 4.1 and Section 5). Reviewing [41], Section 4 writes the randomized estimator formulas using unconjugated transpose products
     $$\|e\|_\Sigma^2 = e^{\top} \Sigma e = e^{\top} \mathbb{E}(zz^{\top}) e = \mathbb{E}((z^{\top} e)^2), \qquad \Big(\frac{1}{K} \sum_{i=1}^K (z_i^{\top} e)^2\Big)^{1/2} = \Big(\frac{1}{K} \sum_{i=1}^K (\xi_i(\mu)^{\top} r(\mu))^2\Big)^{1/2},$$
     and likewise $(\tilde{\xi}_i(\mu)^{\top} r(\mu))^2$ and $(z_i^{\top} \tilde{e}(\mu))^2$ in Eqs. (19)–(20).
   - **Discrepancy and counterexample**: For real $e \in \mathbb{R}^n$ (as in [41]), the stated identities hold verbatim (`integral_dotProduct_sq_multivariateGaussian`, `empiricalSampleNormEst_eq_randomizedDualEst`, `randomizedDualEst_eq_empiricalSampleNormEst_of_eq`). Over $\mathbb{C}^n$, however, unconjugated transpose products fail to produce a norm or nonnegative expectation: for $n = 1$, $\Sigma = I_1$, $A = I_1$, $e = [i] \in \mathbb{C}^1$, $K = 1$, $z_0 = [1]$, and $z \sim \mathcal{N}(0, I_1)$, we have $\|e\|_2^2 = 1$, whereas $e^{\top} I_1 e = -1$, $\mathbb{E}((z^{\top} e)^2) = -1 \neq 1$, and $(z_0^{\top} e)^2 = -1 < 0$ (`Papers.arxiv_2104_12802.erratum_sec4_eq_err_rand_complex_counterexample` in `RandomizedEstimator.lean`).
   - **Repair formalized**: Both the real identities (over `ℝ`) and their Hermitian / modulus-squared complex counterparts (`complexCovWeightedNormSq`, `empiricalSampleNormEstComplex`, `randomizedDualEstComplex`, `integral_norm_dotProduct_sq_multivariateGaussian`, `empiricalSampleNormEstComplex_eq_randomizedDualEstComplex`, `randomizedDualEstComplex_eq_empiricalSampleNormEstComplex_of_eq`) are proved under standard Lean axioms in `RandomizedEstimator.lean`.

2. **Section 4 (Eq. (16), line 400): omitted square root on the left-hand side expectation**
   - **Compiled claim**: Equation (16) writes
     $$\mathbb{E}((z^{\top} e)^2) \approx \Big(\frac{1}{K} \sum_{i=1}^K (z_i^{\top} e)^2\Big)^{1/2},$$
     whereas line 446 interprets the right-hand side as approximating the unsquared norm $\|e\|_\Sigma$.
   - **Discrepancy and counterexample**: Without the $1/2$ power on the left-hand side, the left-hand side equals $\|e\|_\Sigma^2$ while the right-hand side is an empirical approximation to $\|e\|_\Sigma$. For $n = 1$, $\Sigma = I_1$, $e = [2]$, and $z_0 = [1]$, $\mathbb{E}((z^{\top} e)^2) = 4$, whereas $(\mathbb{E}((z^{\top} e)^2))^{1/2} = 2 \neq 4$ and the sample estimator at $z_0$ equals $2$ (`Papers.arxiv_2104_12802.erratum_sec4_eq_err_approx_missing_sqrt_counterexample` in `RandomizedEstimator.lean`).
   - **Repair formalized**: `integral_dotProduct_sq_multivariateGaussian` and `integral_dotProduct_sq_stdGaussian` formalize $\mathbb{E}((z^{\top} e)^2) = \|e\|_\Sigma^2$, while `empiricalSampleNormEst` and `empiricalSampleNormEstComplex` take the square root approximating $\|e\|_\Sigma$.

## Source & Attribution

- **Title**: *Inf-Sup-Constant-Free State Error Estimator for Model Order Reduction of Parametric Systems in Electromagnetics*
- **Author(s)**: Sridhar Chellappa, Lihong Feng, Valentín de la Rubia, Peter Benner
- **Copyright**: Copyright © 2021 Sridhar Chellappa, Lihong Feng, Valentín de la Rubia, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12802 (`arXiv:2104.12802v3`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized mathematical content (`InfSup_Free_Error_Estimation_MPITemplate.tex`, `arXiv:2104.12802v3`)**:
  - **Section 2 (Subsection 2.1, Remark 1)**: Parametric full-order system `A x = b`, Galerkin ROM `Vᵀ A V z = Vᵀ b`, multi-input matrix extension (`IsMultiInputFomSol`, `IsMultiInputGalerkinRomSol`, port-by-port decoupling), residual-error identities (`linearResidual_eq_toEuclideanLin_error`, `error_eq_inv_linearResidual`), Galerkin orthogonality (`galerkinRhs_linearResidual_eq_zero`), Proposition 1 (`norm_sub_sandwich_singularValues`), and `Fin 2` overestimation/underestimation sharpness witnesses (`exists_stdErrorEstimator_overestimation_witness`, `exists_residual_underestimation_witness`).
  - **Section 3 (Subsection 3.1, Remarks 2–3, Algorithm 1)**: Residual-system ROM (`IsResidualRomSol`), Theorem 1 (Eq. (11)) over real and complex bases (`norm_error_sub_le_proposed_and_le_add`, `norm_error_sub_le_proposed_and_le_add_realEmbed`), Algorithm 1 Step 9 residual-of-residual singular-value reliability bounds (`norm_sub_estimator_sandwich_singularValues`, `norm_error_sub_le_add_inv_minSingularValue_mul_norm_resOfEst`), trajectory decomposition and exactness on `range V_e` (`liftReducedVec_eq_error_of_mem_range`, `exact_estimator_of_x_mem_range_and_subspace`), Theorem 2 collapse for `V_e = V` and `range V_e ≤ range V` (`proposedEstimator_eq_zero_of_eq`, `proposedEstimator_eq_zero_of_range_le`, `residualRomSol_eq_zero_of_orth_fromCols_of_range_le`), column concatenation and orthonormalization `orth([V_r, V])` (`range_mulVecLin_fromCols`, `exists_orth_unitaryCols_of_rank_eq`, `exists_span_preserving_unitaryCols`), paired Algorithm 1 greedy loop with snapshot reproduction, `μ* ≠ μ_e*` separation, and finite-step termination (`alg1GreedyIter_converges_at_card`, `alg1Linear_posDef_real_converges_at_card`, `alg1Realified_posDef_converges_at_card`).
  - **Section 4 (Subsection 4.1)**: Real covariance-weighted quadratic forms and multivariate Gaussian expectations (`covWeightedNormSq`, `integral_dotProduct_sq_multivariateGaussian`, `quadForm_integral_outer_multivariateGaussian`, `integral_dotProduct_sq_stdGaussian`), empirical and dual Monte Carlo estimators (`empiricalSampleNormEst`, `randomizedDualEst`), algebraic/full/reduced dual equivalences (`empiricalSampleNormEst_eq_randomizedDualEst`, `randomizedDualEst_eq_empiricalSampleNormEst_of_eq` for `V_rd = V_e`), complex Hermitian/modulus-squared repairs (`complexCovWeightedNormSq`, `empiricalSampleNormEstComplex`, `randomizedDualEstComplex`, `integral_norm_dotProduct_sq_multivariateGaussian`), and `Fin 1` counterexamples documenting the two Section 4 statement discrepancies detailed in `## Formalization Notes`.
  - **Section 5 (Remarks 4 & 7)**: Multi-port maximal state error, maximal error estimator, and effectivity (`maxPortStateError`, `maxEstimatorValue`, `estimatorEffectivity`), right-hand-side scaling invariance (`rhs_scaling_recovery_and_effectivity_invariant`, `multiInput_rhs_scaling_invariance`), complex-to-real basis realification preserving tangential interpolation and moment matching (`realifyCols`, `range_mulVecLin_le_realEmbed_realifyCols`, `realEmbed_resolvent_tangential_interp_of_realifyCols_le`, `realEmbed_moment_match_infty_of_realifyCols_le`, `realEmbed_moment_match_zero_of_realifyCols_le`), affine Maxwell FEM pencils (`maxwellAffineMatrix`, `maxwellAffineRhs`, `threeParamMaxwellMatrix`), and `Fin 2`/`Fin 3` convergence witnesses.
- **Explicit standing assumptions and empirical boundaries**: Matrix invertibility (`IsUnit A`, `IsUnit (galerkinMatrix A V)`, `IsUnit (galerkinMatrix A V_e)`) and positive state dimension (`[NeZero n]` for indexing minimal singular values `(toEuclideanLin A).singularValues (n - 1)`) are passed explicitly where inverse matrices or minimal singular values appear. Empirical FEM mesh discretizations, MATLAB runtime measurements, and simulation plots/tables (Examples I–VI, Tables 1–3, Figures 1–24) are computational artifacts outside mathematical theorem proving and are not executed in Lean.

## Module Map

- [`Papers/arxiv_2104_12802/ParametricSystem.lean`](Papers/arxiv_2104_12802/ParametricSystem.lean) — Parametric FOM, Galerkin ROM, multi-port decoupling, standard singular-value error bounds, multi-port metrics, and `Fin 2` sharpness witnesses.
- [`Papers/arxiv_2104_12802/ResidualEstimator.lean`](Papers/arxiv_2104_12802/ResidualEstimator.lean) — Residual ROM, Theorem 1, `r_e` bounds, trajectory exactness, Theorem 2 (`V_e = V` collapse), two-ROM comparison, and RHS scaling invariance.
- [`Papers/arxiv_2104_12802/GreedyAlgorithm.lean`](Papers/arxiv_2104_12802/GreedyAlgorithm.lean) — `orth([V_r, V])` orthonormalization, Remark 7 realification and Krylov moment preservation, Algorithm 1 paired greedy convergence, and affine Maxwell FEM pencils.
- [`Papers/arxiv_2104_12802/RandomizedEstimator.lean`](Papers/arxiv_2104_12802/RandomizedEstimator.lean) — Randomized dual estimator, Gaussian covariance expectations, `V_rd = V_e` equivalence, complex Hermitian repairs, and formalization notes counterexamples.
- `## Formalization Notes` — Statement discrepancies in Section 4 (Eqs. (15)–(17), (19)–(20)) and formal `Fin 1` counterexamples.

## Canonical Upstream Carriers Reused

- `Matrix`, `EuclideanSpace`, `[RCLike 𝕜]`, and `LinearMap.singularValues` (`Mathlib.Analysis.CStarAlgebra.Matrix`, `Mathlib.Analysis.InnerProductSpace.SingularValues`)
- `Matrix.linearResidual`, `Matrix.l2_opNorm_eq_singularValues_zero`, `Matrix.l2_opNorm_inv_eq_inv_singularValues_pred`, `Matrix.singularValues_pred_pos_of_isUnit` (`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`)
- `Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary` (`TauCeti.Analysis.Matrix.SingularValues`)
- `Matrix.exists_thin_qr_factorization`, `Matrix.IsUnitaryCols` (`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`)
- `Matrix.petrovGalerkin_resolvent_tangential_interp`, `Matrix.petrovGalerkin_moment_match_infty`, `Matrix.petrovGalerkin_moment_match_zero`, `Matrix.exists_eq_mul_of_range_le` (`PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov`)
- `ReducedBasis.greedyArgmax`, `ReducedBasis.greedyArgmax_mem`, `ReducedBasis.le_apply_greedyArgmax` (`PaperLib.NumericalAnalysis.ReducedOrder.ReducedBasisProjection`)
- `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.covarianceBilin_multivariateGaussian` (`Mathlib.Probability.Distributions.Gaussian.Multivariate`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2104_12802
lake exe axioms --module Papers.arxiv_2104_12802
```
