module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Chellappa, Lihong Feng, Valentin de
   la Rubia, Peter Benner, "Inf-Sup-Constant-Free State Error Estimator for Model Order
   Reduction of Parametric Systems in Electromagnetics", arXiv:2104.12802 (v3),
   https://arxiv.org/abs/2104.12802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_12802.ParametricSystem
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Randomized State Error Estimator, Complex Hermitian Repair, and Estimator Comparison

This module formalizes the randomized state error estimator reviewed in Section 4 (`sec:rand_est`
and `subsec:comp`) of Chellappa, Feng, de la Rubia, and Benner (`arXiv:2104.12802v3`), along with
the complex Hermitian/norm-squared repairs required for complex electromagnetic systems and
explicit one-dimensional errata counterexamples.

## Main declarations

- `Papers.arxiv_2104_12802.covWeightedNormSq`,
  `Papers.arxiv_2104_12802.integral_dotProduct_sq_multivariateGaussian`,
  `Papers.arxiv_2104_12802.quadForm_integral_outer_multivariateGaussian`,
  `Papers.arxiv_2104_12802.integral_dotProduct_sq_stdGaussian`.
- `Papers.arxiv_2104_12802.empiricalSampleNormEst`,
  `Papers.arxiv_2104_12802.randomizedDualEst`,
  `Papers.arxiv_2104_12802.empiricalSampleNormEstComplex`,
  `Papers.arxiv_2104_12802.randomizedDualEstComplex`.
- `Papers.arxiv_2104_12802.dotProduct_dual_eq_dotProduct_residual`,
  `Papers.arxiv_2104_12802.empiricalSampleNormEst_eq_randomizedDualEst`,
  `Papers.arxiv_2104_12802.empiricalSampleNormEstComplex_eq_randomizedDualEstComplex`.
- `Papers.arxiv_2104_12802.dotProduct_reducedDual_eq_dotProduct_proposedError`,
  `Papers.arxiv_2104_12802.randomizedDualEst_eq_empiricalSampleNormEst_of_eq`,
  `Papers.arxiv_2104_12802.randomizedDualEstComplex_eq_empiricalSampleNormEstComplex_of_eq`.
- `Papers.arxiv_2104_12802.complexCovWeightedNormSq`,
  `Papers.arxiv_2104_12802.complexCovWeightedNormSq_one_eq_norm_sq`,
  `Papers.arxiv_2104_12802.integral_norm_dotProduct_sq_multivariateGaussian`.
- `Papers.arxiv_2104_12802.erratum_sec4_eq_err_rand_complex_counterexample`,
  `Papers.arxiv_2104_12802.erratum_sec4_eq_err_approx_missing_sqrt_counterexample`,
  `Papers.arxiv_2104_12802.exists_randomizedEstimator_witness_fin_two_real`,
  `Papers.arxiv_2104_12802.exists_randomizedEstimator_witness_fin_two_complex`.

## Source correspondence

- `InfSup_Free_Error_Estimation_MPITemplate.tex`
  (`arXiv:2104.12802v3`, Section `\label{sec:rand_est}` & Subsection `\label{subsec:comp}`):
  - Eq. (`eq:err_rand`) and bullet 3 of `\label{subsec:comp}`: `covWeightedNormSq`,
    `covWeightedNormSq_one_eq_norm_sq`, `integral_dotProduct_sq_multivariateGaussian`,
    `quadForm_integral_outer_multivariateGaussian`, `integral_dotProduct_sq_stdGaussian`.
  - Eqs. (`eq:err_approx`), (`eq:err_approx_equi`), (`eq:dual_rand`): `empiricalSampleNormEst`,
    `randomizedDualEst`, `dotProduct_dual_eq_dotProduct_residual`,
    `empiricalSampleNormEst_eq_randomizedDualEst`, and complex repaired
    `empiricalSampleNormEstComplex`, `randomizedDualEstComplex`,
    `empiricalSampleNormEstComplex_eq_randomizedDualEstComplex`.
  - Eqs. (`eq:estrand`), (`eq:estrand_var`): `dotProduct_reducedDual_eq_dotProduct_proposedError`,
    `randomizedDualEst_eq_empiricalSampleNormEst_of_eq`,
    `randomizedDualEstComplex_eq_empiricalSampleNormEstComplex_of_eq`.
  - Complex Hermitian repairs: `complexCovWeightedNormSq`,
    `complexCovWeightedNormSq_one_eq_norm_sq`,
    `integral_norm_dotProduct_sq_multivariateGaussian`.

## Formalization Notes

- Section `\label{sec:rand_est}` writes bilinear transpose forms $e^{\top} \Sigma e$ and
  $(z_i^{\top} e)^2$ without complex conjugation or modulus, which fail on complex vectors $e$
  (giving $-1 < 0$ for $e = [i]$ and $\Sigma = I_1$, $z_0 = [1]$); formalized in
  `erratum_sec4_eq_err_rand_complex_counterexample` and repaired via `complexCovWeightedNormSq`,
  `empiricalSampleNormEstComplex`, and `randomizedDualEstComplex`.
- Eq. (`eq:err_approx`) compares squared expectation
  $\mathbb{E}((z^{\top} e)^2) = \|e\|_{\Sigma}^2$ to the unsquared square-root sample estimator
  $(\frac{1}{K} \sum (z_i^{\top} e)^2)^{1/2}$; formalized in
  `erratum_sec4_eq_err_approx_missing_sqrt_counterexample`.
-/

public section

namespace Papers.arxiv_2104_12802

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Covariance Quadratic Norm and Multivariate Gaussian Expectations -/

section CovWeightedNorm

variable {n : Type*} [Fintype n]

/-- The $\Sigma$-weighted squared norm $\|e\|_{\Sigma}^2 = e^{\top} \Sigma e$ for a real matrix
`S : Matrix n n ℝ` and `e : EuclideanSpace ℝ n`. -/
noncomputable def covWeightedNormSq (S : Matrix n n ℝ) (e : EuclideanSpace ℝ n) : ℝ :=
  e.ofLp ⬝ᵥ (S *ᵥ e.ofLp)

/-- Definitional unfolding of `covWeightedNormSq`. -/
theorem covWeightedNormSq_def (S : Matrix n n ℝ) (e : EuclideanSpace ℝ n) :
    covWeightedNormSq S e = e.ofLp ⬝ᵥ (S *ᵥ e.ofLp) := by rfl

@[simp, grind =]
theorem covWeightedNormSq_zero_left (e : EuclideanSpace ℝ n) :
    covWeightedNormSq (0 : Matrix n n ℝ) e = 0 := by
  rw [covWeightedNormSq_def, Matrix.zero_mulVec, dotProduct_zero]

@[simp, grind =]
theorem covWeightedNormSq_zero_right (S : Matrix n n ℝ) :
    covWeightedNormSq S (0 : EuclideanSpace ℝ n) = 0 := by
  rw [covWeightedNormSq_def]
  change (0 : n → ℝ) ⬝ᵥ (S *ᵥ (0 : n → ℝ)) = 0
  rw [Matrix.mulVec_zero, dotProduct_zero]

@[simp, grind =]
theorem covWeightedNormSq_one_eq_norm_sq [DecidableEq n] (e : EuclideanSpace ℝ n) :
    covWeightedNormSq (1 : Matrix n n ℝ) e = ‖e‖ ^ 2 := by
  rw [covWeightedNormSq_def, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

@[simp, grind =]
theorem covWeightedNormSq_neg_right (S : Matrix n n ℝ) (e : EuclideanSpace ℝ n) :
    covWeightedNormSq S (-e) = covWeightedNormSq S e := by
  rw [covWeightedNormSq_def, covWeightedNormSq_def]
  change (-e.ofLp) ⬝ᵥ (S *ᵥ (-e.ofLp)) = e.ofLp ⬝ᵥ (S *ᵥ e.ofLp)
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Scalar homogeneity of `covWeightedNormSq` in `e`. -/
theorem covWeightedNormSq_smul_right (S : Matrix n n ℝ) (c : ℝ) (e : EuclideanSpace ℝ n) :
    covWeightedNormSq S (c • e) = c ^ 2 * covWeightedNormSq S e := by
  rw [covWeightedNormSq_def, covWeightedNormSq_def]
  change (c • e.ofLp) ⬝ᵥ (S *ᵥ (c • e.ofLp)) = c ^ 2 * (e.ofLp ⬝ᵥ (S *ᵥ e.ofLp))
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Nonnegativity of `covWeightedNormSq S e` when `S` is positive semidefinite. -/
theorem covWeightedNormSq_nonneg {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (e : EuclideanSpace ℝ n) : 0 ≤ covWeightedNormSq S e := by
  rw [covWeightedNormSq_def]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg e.ofLp

end CovWeightedNorm

section GaussianExpectation

variable {n : Type*} [Fintype n]

private lemma inner_euclideanSpace_real_eq_dotProduct (e z : EuclideanSpace ℝ n) :
    ⟪e, z⟫ = z.ofLp ⬝ᵥ e.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

/-- **Multivariate Gaussian quadratic-form expectation**: for a zero-mean multivariate Gaussian
vector `z ~ N(0, S)` with positive semidefinite covariance `S`,
`E[(zᵀ e)²] = eᵀ S e = covWeightedNormSq S e`. -/
theorem integral_dotProduct_sq_multivariateGaussian [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (e : EuclideanSpace ℝ n) :
    ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) =
      covWeightedNormSq S e := by
  have hcov := covarianceBilin_apply (μ := multivariateGaussian (0 : EuclideanSpace ℝ n) S)
    IsGaussian.memLp_two_id e e
  rw [covarianceBilin_multivariateGaussian hS, integral_id_multivariateGaussian'] at hcov
  have heq : ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) =
      ∫ z : EuclideanSpace ℝ n, ⟪e, z - 0⟫ * ⟪e, z - 0⟫
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [sub_zero, inner_euclideanSpace_real_eq_dotProduct, sq])
  rw [heq, ← hcov, covWeightedNormSq_def]

/-- **Outer-product covariance identity**: letting
`S_hat = E[z zᵀ]` entrywise under `z ~ N(0, S)` with `hS : S.PosSemidef`, we have
`S_hat = S` and `eᵀ S_hat e = E[(zᵀ e)²] = covWeightedNormSq S e`. -/
theorem quadForm_integral_outer_multivariateGaussian [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (e : EuclideanSpace ℝ n) :
    let S_hat : Matrix n n ℝ := Matrix.of fun i j ↦
      ∫ z : EuclideanSpace ℝ n, z.ofLp i * z.ofLp j
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S)
    S_hat = S ∧
      e.ofLp ⬝ᵥ (S_hat *ᵥ e.ofLp) =
        ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) ∧
      ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) =
        covWeightedNormSq S e := by
  dsimp only
  have hS_eq : (Matrix.of fun i j ↦ ∫ z : EuclideanSpace ℝ n, z.ofLp i * z.ofLp j
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S)) = S := by
    ext i j; rw [Matrix.of_apply]
    have hcov := covarianceBilin_apply (μ := multivariateGaussian (0 : EuclideanSpace ℝ n) S)
      IsGaussian.memLp_two_id (EuclideanSpace.basisFun n ℝ i) (EuclideanSpace.basisFun n ℝ j)
    rw [covarianceBilin_multivariateGaussian hS, integral_id_multivariateGaussian'] at hcov
    have hlhs : (EuclideanSpace.basisFun n ℝ i : EuclideanSpace ℝ n).ofLp ⬝ᵥ
        (S *ᵥ (EuclideanSpace.basisFun n ℝ j : EuclideanSpace ℝ n).ofLp) = S i j := by
      simp [EuclideanSpace.basisFun_apply]
    have hrhs : ∫ z : EuclideanSpace ℝ n,
        ⟪EuclideanSpace.basisFun n ℝ i, z - 0⟫ * ⟪EuclideanSpace.basisFun n ℝ j, z - 0⟫
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) =
        ∫ z : EuclideanSpace ℝ n, z.ofLp i * z.ofLp j
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp only [sub_zero, EuclideanSpace.basisFun_inner])
    rw [hlhs, hrhs] at hcov
    exact hcov.symm
  have hquad := integral_dotProduct_sq_multivariateGaussian hS e
  refine ⟨hS_eq, ?_, hquad⟩
  rw [hS_eq, ← covWeightedNormSq_def, hquad]

/-- **Standard Gaussian specialization**: for `z ~ N(0, I_n)`,
`E[(zᵀ e)²] = ‖e‖²` (corresponding to `S = I_n` for the Euclidean norm). -/
theorem integral_dotProduct_sq_stdGaussian (e : EuclideanSpace ℝ n) :
    ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ n)) = ‖e‖ ^ 2 := by
  have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ n))
    IsGaussian.memLp_two_id e e
  have hmean : (stdGaussian (EuclideanSpace ℝ n))[id] = 0 := integral_id_stdGaussian
  rw [covarianceBilin_stdGaussian, hmean, innerSL_apply_apply, real_inner_self_eq_norm_sq] at hcov
  have heq : ∫ z : EuclideanSpace ℝ n, (z.ofLp ⬝ᵥ e.ofLp) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ n)) =
      ∫ z : EuclideanSpace ℝ n, ⟪e, z - 0⟫ * ⟪e, z - 0⟫
        ∂(stdGaussian (EuclideanSpace ℝ n)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [sub_zero, inner_euclideanSpace_real_eq_dotProduct, sq])
  exact heq.trans hcov.symm

end GaussianExpectation

/-! ### 2. Empirical Sample Estimators and Dual Equivalence -/

section SampleEstimators

variable {n : Type*} [Fintype n]

/-- Real empirical Monte Carlo state error estimator
`((1 / K) * ∑ i, (z_iᵀ e)²)^{1/2}`. -/
noncomputable def empiricalSampleNormEst (K : ℕ) (z : Fin K → EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ((z i).ofLp ⬝ᵥ e.ofLp) ^ 2)

/-- Definitional unfolding of `empiricalSampleNormEst`. -/
theorem empiricalSampleNormEst_def (K : ℕ) (z : Fin K → EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ n) :
    empiricalSampleNormEst K z e =
      Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ((z i).ofLp ⬝ᵥ e.ofLp) ^ 2) := by rfl

/-- Nonnegativity of `empiricalSampleNormEst K z e`. -/
theorem empiricalSampleNormEst_nonneg (K : ℕ) (z : Fin K → EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ n) : 0 ≤ empiricalSampleNormEst K z e := Real.sqrt_nonneg _

@[simp, grind =]
theorem empiricalSampleNormEst_zero_left (z : Fin 0 → EuclideanSpace ℝ n)
    (e : EuclideanSpace ℝ n) : empiricalSampleNormEst 0 z e = 0 := by
  simp [empiricalSampleNormEst_def]

@[simp, grind =]
theorem empiricalSampleNormEst_zero_right (K : ℕ) (z : Fin K → EuclideanSpace ℝ n) :
    empiricalSampleNormEst K z 0 = 0 := by simp [empiricalSampleNormEst_def]

@[simp, grind =]
theorem empiricalSampleNormEst_zero_samples (K : ℕ) (e : EuclideanSpace ℝ n) :
    empiricalSampleNormEst K 0 e = 0 := by simp [empiricalSampleNormEst_def]

/-- Real randomized dual state error estimator `((1 / K) * ∑ i, (ξ_iᵀ r)²)^{1/2}`. -/
noncomputable def randomizedDualEst (K : ℕ) (ξ : Fin K → EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ((ξ i).ofLp ⬝ᵥ r.ofLp) ^ 2)

/-- Definitional unfolding of `randomizedDualEst`. -/
theorem randomizedDualEst_def (K : ℕ) (ξ : Fin K → EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ n) :
    randomizedDualEst K ξ r =
      Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ((ξ i).ofLp ⬝ᵥ r.ofLp) ^ 2) := by rfl

/-- Nonnegativity of `randomizedDualEst K ξ r`. -/
theorem randomizedDualEst_nonneg (K : ℕ) (ξ : Fin K → EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ n) : 0 ≤ randomizedDualEst K ξ r := Real.sqrt_nonneg _

@[simp, grind =]
theorem randomizedDualEst_zero_left (ξ : Fin 0 → EuclideanSpace ℝ n)
    (r : EuclideanSpace ℝ n) : randomizedDualEst 0 ξ r = 0 := by simp [randomizedDualEst_def]

@[simp, grind =]
theorem randomizedDualEst_zero_right (K : ℕ) (ξ : Fin K → EuclideanSpace ℝ n) :
    randomizedDualEst K ξ 0 = 0 := by simp [randomizedDualEst_def]

@[simp, grind =]
theorem randomizedDualEst_zero_samples (K : ℕ) (r : EuclideanSpace ℝ n) :
    randomizedDualEst K 0 r = 0 := by simp [randomizedDualEst_def]

/-- Repaired complex empirical Monte Carlo state error estimator using squared modulus
`((1 / K) * ∑ i, ‖z_iᵀ e‖²)^{1/2}` on `EuclideanSpace ℂ n`. -/
noncomputable def empiricalSampleNormEstComplex (K : ℕ) (z : Fin K → EuclideanSpace ℂ n)
    (e : EuclideanSpace ℂ n) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ‖(z i).ofLp ⬝ᵥ e.ofLp‖ ^ 2)

/-- Definitional unfolding of `empiricalSampleNormEstComplex`. -/
theorem empiricalSampleNormEstComplex_def (K : ℕ) (z : Fin K → EuclideanSpace ℂ n)
    (e : EuclideanSpace ℂ n) :
    empiricalSampleNormEstComplex K z e =
      Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ‖(z i).ofLp ⬝ᵥ e.ofLp‖ ^ 2) := by rfl

/-- Nonnegativity of `empiricalSampleNormEstComplex K z e`. -/
theorem empiricalSampleNormEstComplex_nonneg (K : ℕ) (z : Fin K → EuclideanSpace ℂ n)
    (e : EuclideanSpace ℂ n) : 0 ≤ empiricalSampleNormEstComplex K z e := Real.sqrt_nonneg _

@[simp, grind =]
theorem empiricalSampleNormEstComplex_zero_left (z : Fin 0 → EuclideanSpace ℂ n)
    (e : EuclideanSpace ℂ n) : empiricalSampleNormEstComplex 0 z e = 0 := by
  simp [empiricalSampleNormEstComplex_def]

@[simp, grind =]
theorem empiricalSampleNormEstComplex_zero_right (K : ℕ) (z : Fin K → EuclideanSpace ℂ n) :
    empiricalSampleNormEstComplex K z 0 = 0 := by simp [empiricalSampleNormEstComplex_def]

@[simp, grind =]
theorem empiricalSampleNormEstComplex_zero_samples (K : ℕ) (e : EuclideanSpace ℂ n) :
    empiricalSampleNormEstComplex K 0 e = 0 := by simp [empiricalSampleNormEstComplex_def]

/-- Repaired complex randomized dual state error estimator using squared modulus
`((1 / K) * ∑ i, ‖ξ_iᵀ r‖²)^{1/2}` on `EuclideanSpace ℂ n`. -/
noncomputable def randomizedDualEstComplex (K : ℕ) (ξ : Fin K → EuclideanSpace ℂ n)
    (r : EuclideanSpace ℂ n) : ℝ :=
  Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ‖(ξ i).ofLp ⬝ᵥ r.ofLp‖ ^ 2)

/-- Definitional unfolding of `randomizedDualEstComplex`. -/
theorem randomizedDualEstComplex_def (K : ℕ) (ξ : Fin K → EuclideanSpace ℂ n)
    (r : EuclideanSpace ℂ n) :
    randomizedDualEstComplex K ξ r =
      Real.sqrt ((K : ℝ)⁻¹ * ∑ i : Fin K, ‖(ξ i).ofLp ⬝ᵥ r.ofLp‖ ^ 2) := by rfl

/-- Nonnegativity of `randomizedDualEstComplex K ξ r`. -/
theorem randomizedDualEstComplex_nonneg (K : ℕ) (ξ : Fin K → EuclideanSpace ℂ n)
    (r : EuclideanSpace ℂ n) : 0 ≤ randomizedDualEstComplex K ξ r := Real.sqrt_nonneg _

@[simp, grind =]
theorem randomizedDualEstComplex_zero_left (ξ : Fin 0 → EuclideanSpace ℂ n)
    (r : EuclideanSpace ℂ n) : randomizedDualEstComplex 0 ξ r = 0 := by
  simp [randomizedDualEstComplex_def]

@[simp, grind =]
theorem randomizedDualEstComplex_zero_right (K : ℕ) (ξ : Fin K → EuclideanSpace ℂ n) :
    randomizedDualEstComplex K ξ 0 = 0 := by simp [randomizedDualEstComplex_def]

@[simp, grind =]
theorem randomizedDualEstComplex_zero_samples (K : ℕ) (r : EuclideanSpace ℂ n) :
    randomizedDualEstComplex K 0 r = 0 := by simp [randomizedDualEstComplex_def]

end SampleEstimators

section AlgebraicDual

variable {n ell 𝕜 : Type*} [Fintype n] [CommRing 𝕜]

/-- General algebraic dual identity over any commutative ring `𝕜`: if `r = A *ᵥ e` and
`Aᵀ *ᵥ ξ = z`, then `z ⬝ᵥ e = ξ ⬝ᵥ r`. -/
theorem dotProduct_dual_eq_dotProduct_residual {A : Matrix n n 𝕜} {e r z ξ : n → 𝕜}
    (hr : r = A *ᵥ e) (hξ : Aᵀ *ᵥ ξ = z) :
    z ⬝ᵥ e = ξ ⬝ᵥ r := by
  rw [← hξ, hr, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- General algebraic reduced-dual identity for `V_rd = V_e` over any commutative ring `𝕜`:
if `(V_eᵀ * Aᵀ * V_e) *ᵥ hat_ξ = V_eᵀ *ᵥ z_i` and `(V_eᵀ * A * V_e) *ᵥ z_e = V_eᵀ *ᵥ r`, then
`(V_e *ᵥ hat_ξ) ⬝ᵥ r = z_i ⬝ᵥ (V_e *ᵥ z_e)`. -/
theorem dotProduct_reducedDual_eq_dotProduct_proposedError [Fintype ell]
    {A : Matrix n n 𝕜} {V_e : Matrix n ell 𝕜} {r z_i : n → 𝕜} {hat_ξ z_e : ell → 𝕜}
    (hξ : (V_eᵀ * Aᵀ * V_e) *ᵥ hat_ξ = V_eᵀ *ᵥ z_i)
    (hze : (V_eᵀ * A * V_e) *ᵥ z_e = V_eᵀ *ᵥ r) :
    (V_e *ᵥ hat_ξ) ⬝ᵥ r = z_i ⬝ᵥ (V_e *ᵥ z_e) := by
  have hT : (V_eᵀ * A * V_e)ᵀ = V_eᵀ * Aᵀ * V_e := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  calc
    (V_e *ᵥ hat_ξ) ⬝ᵥ r = (V_eᵀᵀ *ᵥ hat_ξ) ⬝ᵥ r := by rw [Matrix.transpose_transpose]
    _ = (hat_ξ ᵥ* V_eᵀ) ⬝ᵥ r := by rw [Matrix.mulVec_transpose]
    _ = hat_ξ ⬝ᵥ (V_eᵀ *ᵥ r) := by rw [Matrix.dotProduct_mulVec]
    _ = hat_ξ ⬝ᵥ ((V_eᵀ * A * V_e) *ᵥ z_e) := by rw [hze]
    _ = ((V_eᵀ * A * V_e)ᵀ *ᵥ hat_ξ) ⬝ᵥ z_e := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ = ((V_eᵀ * Aᵀ * V_e) *ᵥ hat_ξ) ⬝ᵥ z_e := by rw [hT]
    _ = (V_eᵀ *ᵥ z_i) ⬝ᵥ z_e := by rw [hξ]
    _ = z_i ⬝ᵥ (V_e *ᵥ z_e) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

end AlgebraicDual

section FullDualEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Dual equivalence between the real empirical error sample average and the randomized dual
estimator when `A x = b`, `r = b - A xHat`, and `Aᵀ ξ_i = z_i`. -/
theorem empiricalSampleNormEst_eq_randomizedDualEst
    {A : Matrix n n ℝ} {b x : EuclideanSpace ℝ n} (hx : IsFomSol A b x)
    (xHat : EuclideanSpace ℝ n) {K : ℕ} {z ξ : Fin K → EuclideanSpace ℝ n}
    (hξ : ∀ i : Fin K, IsFomSol Aᵀ (z i) (ξ i)) :
    empiricalSampleNormEst K z (x - xHat) =
      randomizedDualEst K ξ (A.linearResidual b xHat) := by
  have hr : (A.linearResidual b xHat).ofLp = A *ᵥ (x - xHat).ofLp := by
    rw [linearResidual_eq_toEuclideanLin_error hx xHat]; rfl
  rw [empiricalSampleNormEst_def, randomizedDualEst_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_dual_eq_dotProduct_residual hr (isFomSol_iff_mulVec.mp (hξ i))]

/-- Dual equivalence between the complex repaired empirical sample estimator and the complex
repaired randomized dual estimator when `A x = b`, `r = b - A xHat`, and `Aᵀ ξ_i = z_i`. -/
theorem empiricalSampleNormEstComplex_eq_randomizedDualEstComplex
    {A : Matrix n n ℂ} {b x : EuclideanSpace ℂ n} (hx : IsFomSol A b x)
    (xHat : EuclideanSpace ℂ n) {K : ℕ} {z ξ : Fin K → EuclideanSpace ℂ n}
    (hξ : ∀ i : Fin K, IsFomSol Aᵀ (z i) (ξ i)) :
    empiricalSampleNormEstComplex K z (x - xHat) =
      randomizedDualEstComplex K ξ (A.linearResidual b xHat) := by
  have hr : (A.linearResidual b xHat).ofLp = A *ᵥ (x - xHat).ofLp := by
    rw [linearResidual_eq_toEuclideanLin_error hx xHat]; rfl
  rw [empiricalSampleNormEstComplex_def, randomizedDualEstComplex_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_dual_eq_dotProduct_residual hr (isFomSol_iff_mulVec.mp (hξ i))]

end FullDualEquivalence

section ReducedDualEquivalence

variable {n ell : Type*} [Fintype n] [Fintype ell] [DecidableEq ell]

/-- **Reduced dual equivalence for `V_rd = V_e` over `ℝ`**: when `V_rd = V_e`, the randomized
dual estimator evaluated on reduced dual solutions `V_rd hat_ξ_i` and residual `r` equals the
empirical sample estimator evaluated on `z_i` and the proposed error `tilde_e = V_e z_e`. -/
theorem randomizedDualEst_eq_empiricalSampleNormEst_of_eq
    {A : Matrix n n ℝ} {r : EuclideanSpace ℝ n} {V_rd V_e : Matrix n ell ℝ}
    (hV : V_rd = V_e) {K : ℕ} {z : Fin K → EuclideanSpace ℝ n}
    {hat_ξ : Fin K → EuclideanSpace ℝ ell} {z_e : EuclideanSpace ℝ ell}
    (hξ : ∀ i : Fin K, IsGalerkinRomSol Aᵀ (z i) V_rd (hat_ξ i))
    (hze : IsGalerkinRomSol A r V_e z_e) :
    randomizedDualEst K (fun i ↦ liftReducedVec V_rd (hat_ξ i)) r =
      empiricalSampleNormEst K z (liftReducedVec V_e z_e) := by
  subst hV
  rw [randomizedDualEst_def, empiricalSampleNormEst_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hξi : (V_rdᵀ * Aᵀ * V_rd) *ᵥ (hat_ξ i).ofLp = V_rdᵀ *ᵥ (z i).ofLp := by
    simpa [galerkinMatrix_def] using isGalerkinRomSol_iff_mulVec.mp (hξ i)
  have hze' : (V_rdᵀ * A * V_rd) *ᵥ z_e.ofLp = V_rdᵀ *ᵥ r.ofLp := by
    simpa [galerkinMatrix_def] using isGalerkinRomSol_iff_mulVec.mp hze
  rw [ofLp_liftReducedVec, ofLp_liftReducedVec,
    dotProduct_reducedDual_eq_dotProduct_proposedError hξi hze']

/-- **Reduced dual equivalence for `V_rd = V_e` over `ℂ` (norm-squared repair)**: when
`V_rd = V_e`, the repaired complex randomized dual estimator on `V_rd hat_ξ_i` and `r` equals
the repaired complex empirical sample estimator on `z_i` and `tilde_e = V_e z_e`. -/
theorem randomizedDualEstComplex_eq_empiricalSampleNormEstComplex_of_eq
    {A : Matrix n n ℂ} {r : EuclideanSpace ℂ n}
    {V_rd V_e : Matrix n ell ℂ} (hV : V_rd = V_e) {K : ℕ}
    {z : Fin K → EuclideanSpace ℂ n} {hat_ξ : Fin K → EuclideanSpace ℂ ell}
    {z_e : EuclideanSpace ℂ ell}
    (hξ : ∀ i : Fin K, IsGalerkinRomSol Aᵀ (z i) V_rd (hat_ξ i))
    (hze : IsGalerkinRomSol A r V_e z_e) :
    randomizedDualEstComplex K (fun i ↦ liftReducedVec V_rd (hat_ξ i)) r =
      empiricalSampleNormEstComplex K z (liftReducedVec V_e z_e) := by
  subst hV
  rw [randomizedDualEstComplex_def, empiricalSampleNormEstComplex_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hξi : (V_rdᵀ * Aᵀ * V_rd) *ᵥ (hat_ξ i).ofLp = V_rdᵀ *ᵥ (z i).ofLp := by
    simpa [galerkinMatrix_def] using isGalerkinRomSol_iff_mulVec.mp (hξ i)
  have hze' : (V_rdᵀ * A * V_rd) *ᵥ z_e.ofLp = V_rdᵀ *ᵥ r.ofLp := by
    simpa [galerkinMatrix_def] using isGalerkinRomSol_iff_mulVec.mp hze
  rw [ofLp_liftReducedVec, ofLp_liftReducedVec,
    dotProduct_reducedDual_eq_dotProduct_proposedError hξi hze']

end ReducedDualEquivalence

/-! ### 3. Complex Hermitian Repair and Complex Gaussian Expectation -/

section ComplexHermitianRepair

variable {n : Type*} [Fintype n]

/-- Repaired complex $\Sigma$-weighted squared norm `Re(eᴴ S e)` for a real covariance matrix
`S : Matrix n n ℝ` and complex state error `e : EuclideanSpace ℂ n`. -/
noncomputable def complexCovWeightedNormSq (S : Matrix n n ℝ) (e : EuclideanSpace ℂ n) : ℝ :=
  Complex.re (star e.ofLp ⬝ᵥ ((S.map Complex.ofReal) *ᵥ e.ofLp))

/-- Definitional unfolding of `complexCovWeightedNormSq`. -/
theorem complexCovWeightedNormSq_def (S : Matrix n n ℝ) (e : EuclideanSpace ℂ n) :
    complexCovWeightedNormSq S e =
      Complex.re (star e.ofLp ⬝ᵥ ((S.map Complex.ofReal) *ᵥ e.ofLp)) := by rfl

@[simp, grind =]
theorem complexCovWeightedNormSq_zero_left (e : EuclideanSpace ℂ n) :
    complexCovWeightedNormSq (0 : Matrix n n ℝ) e = 0 := by
  rw [complexCovWeightedNormSq_def]
  have h0 : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [h0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]

@[simp, grind =]
theorem complexCovWeightedNormSq_zero_right (S : Matrix n n ℝ) :
    complexCovWeightedNormSq S (0 : EuclideanSpace ℂ n) = 0 := by
  rw [complexCovWeightedNormSq_def]
  change Complex.re (star (0 : n → ℂ) ⬝ᵥ ((S.map Complex.ofReal) *ᵥ (0 : n → ℂ))) = 0
  rw [Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]

private lemma complexCovWeightedNormSq_eq_covWeightedNormSq_re_add_im (S : Matrix n n ℝ)
    (e : EuclideanSpace ℂ n) :
    complexCovWeightedNormSq S e =
      covWeightedNormSq S (WithLp.toLp 2 fun i ↦ (e.ofLp i).re) +
        covWeightedNormSq S (WithLp.toLp 2 fun i ↦ (e.ofLp i).im) := by
  rw [complexCovWeightedNormSq_def, covWeightedNormSq_def, covWeightedNormSq_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

@[simp, grind =]
theorem complexCovWeightedNormSq_one_eq_norm_sq [DecidableEq n] (e : EuclideanSpace ℂ n) :
    complexCovWeightedNormSq (1 : Matrix n n ℝ) e = ‖e‖ ^ 2 := by
  rw [complexCovWeightedNormSq_eq_covWeightedNormSq_re_add_im,
    covWeightedNormSq_one_eq_norm_sq, covWeightedNormSq_one_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Nonnegativity of `complexCovWeightedNormSq S e` for positive semidefinite `S`. -/
theorem complexCovWeightedNormSq_nonneg {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (e : EuclideanSpace ℂ n) : 0 ≤ complexCovWeightedNormSq S e := by
  rw [complexCovWeightedNormSq_eq_covWeightedNormSq_re_add_im]
  exact add_nonneg (covWeightedNormSq_nonneg hS _) (covWeightedNormSq_nonneg hS _)

/-- When `S` is real symmetric (`S.IsHermitian`), the complex Hermitian quadratic form
`star e ⬝ᵥ ((S.map Complex.ofReal) *ᵥ e)` is purely real and equals
`(complexCovWeightedNormSq S e : ℂ)`. -/
theorem star_dotProduct_map_ofReal_mulVec_of_isHermitian {S : Matrix n n ℝ}
    (hS : S.IsHermitian) (e : EuclideanSpace ℂ n) :
    star e.ofLp ⬝ᵥ ((S.map Complex.ofReal) *ᵥ e.ofLp) =
      (complexCovWeightedNormSq S e : ℂ) := by
  rw [complexCovWeightedNormSq_def]
  apply Complex.ext
  · simp
  rw [Complex.ofReal_im]
  have hsym : ∀ i j : n, S j i = S i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.eq i) j
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
    Complex.im_sum, Finset.mul_sum]
  calc
    ∑ i : n, ∑ j : n, ((starRingEnd ℂ) (e.ofLp i) * ((S i j : ℂ) * e.ofLp j)).im =
        ∑ i : n, ∑ j : n, S i j * ((e.ofLp i).re * (e.ofLp j).im -
          (e.ofLp i).im * (e.ofLp j).re) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    _ = ∑ i : n, ∑ j : n, S i j * ((e.ofLp i).re * (e.ofLp j).im) -
          ∑ i : n, ∑ j : n, S i j * ((e.ofLp i).im * (e.ofLp j).re) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = 0 := by
      rw [sub_eq_zero]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym j i]; ring

/-- **Repaired complex Gaussian expectation identity**: for a real zero-mean Gaussian random
vector `z ~ N(0, S)` with `hS : S.PosSemidef` and complex vector `e : EuclideanSpace ℂ n`,
`E[‖zᵀ e‖²] = Re(eᴴ S e) = complexCovWeightedNormSq S e`. -/
theorem integral_norm_dotProduct_sq_multivariateGaussian [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (e : EuclideanSpace ℂ n) :
    ∫ z : EuclideanSpace ℝ n, ‖(fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp‖ ^ 2
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ n) S) =
      complexCovWeightedNormSq S e := by
  let e_re : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (e.ofLp i).re
  let e_im : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (e.ofLp i).im
  have hsplit (z : EuclideanSpace ℝ n) :
      ‖(fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp‖ ^ 2 =
        (z.ofLp ⬝ᵥ e_re.ofLp) ^ 2 + (z.ofLp ⬝ᵥ e_im.ofLp) ^ 2 := by
    have hdot : (fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp =
        ((z.ofLp ⬝ᵥ e_re.ofLp : ℝ) : ℂ) + ((z.ofLp ⬝ᵥ e_im.ofLp : ℝ) : ℂ) * Complex.I := by
      simp only [dotProduct, e_re, e_im, Complex.ofReal_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc (z.ofLp i : ℂ), ← mul_add,
        Complex.re_add_im]
    rw [hdot, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hint (v : EuclideanSpace ℝ n) :
      Integrable (fun z : EuclideanSpace ℝ n ↦ (z.ofLp ⬝ᵥ v.ofLp) ^ 2)
        (multivariateGaussian (0 : EuclideanSpace ℝ n) S) :=
    (((innerSL ℝ v).comp_memLp' IsGaussian.memLp_two_id).ae_eq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply, id_eq, innerSL_apply_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, dotProduct])).integrable_sq
  simp_rw [hsplit]
  rw [integral_add (hint e_re) (hint e_im),
    integral_dotProduct_sq_multivariateGaussian hS e_re,
    integral_dotProduct_sq_multivariateGaussian hS e_im,
    complexCovWeightedNormSq_eq_covWeightedNormSq_re_add_im]

/-- **Repaired complex standard Gaussian expectation**: for `z ~ N(0, I_n)` and complex
`e : EuclideanSpace ℂ n`, `E[‖zᵀ e‖²] = ‖e‖²`. -/
theorem integral_norm_dotProduct_sq_stdGaussian (e : EuclideanSpace ℂ n) :
    ∫ z : EuclideanSpace ℝ n, ‖(fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ n)) = ‖e‖ ^ 2 := by
  classical
  rw [← multivariateGaussian_zero_one,
    integral_norm_dotProduct_sq_multivariateGaussian Matrix.PosSemidef.one e,
    complexCovWeightedNormSq_one_eq_norm_sq]

end ComplexHermitianRepair

/-! ### 4. Section 4 Errata Counterexamples (`Fin 1`) and Non-Vacuity Witnesses (`Fin 2`) -/

section ErrataAndWitnesses

/-- **Erratum counterexample (complex bilinear forms in the randomized estimator)**: for `n = 1`,
`S = I_1`, and `e = [i] : EuclideanSpace ℂ (Fin 1)`, the squared Euclidean norm is `‖e‖² = 1` (and
the repaired Hermitian norm and Gaussian expectation both equal `1`), whereas the unconjugated
bilinear form `eᵀ I_1 e = -1`, its Gaussian expectation `E[(zᵀ e)²] = -1 ≠ 1`, and for `K = 1`,
`z₀ = [1]`, `A = I_1`, `(z₀ᵀ e)² = -1` has negative real part `-1 < 0` (while the repaired
`empiricalSampleNormEstComplex` equals `1`). -/
theorem erratum_sec4_eq_err_rand_complex_counterexample :
    let e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![Complex.I]
    let z₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(1 : ℂ)]
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    ‖e‖ ^ 2 = 1 ∧
      complexCovWeightedNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) e = 1 ∧
      ∫ z : EuclideanSpace ℝ (Fin 1), ‖(fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 ∧
      e.ofLp ⬝ᵥ (A *ᵥ e.ofLp) = -1 ∧
      ∫ z : EuclideanSpace ℝ (Fin 1), ((fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = (-1 : ℂ) ∧
      (∫ z : EuclideanSpace ℝ (Fin 1), ((fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1)))) ≠ (1 : ℂ) ∧
      (z₀.ofLp ⬝ᵥ e.ofLp) ^ 2 = (-1 : ℂ) ∧
      ((z₀.ofLp ⬝ᵥ e.ofLp) ^ 2).re < 0 ∧
      empiricalSampleNormEstComplex 1 (fun _ ↦ z₀) e = 1 := by
  dsimp only
  let e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![Complex.I]
  let z₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(1 : ℂ)]
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hnorm_e : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e]
  have hint_real1 :
      ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp 0) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 := by
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    have h1 := integral_dotProduct_sq_stdGaussian e₁
    have hnorm1 : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₁]
    rw [hnorm1] at h1
    exact (integral_congr_ae
      (Filter.Eventually.of_forall fun z ↦ by simp [e₁, dotProduct])).trans h1
  have hint_bad :
      ∫ z : EuclideanSpace ℝ (Fin 1), ((fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = (-1 : ℂ) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ((fun i ↦ (z.ofLp i : ℂ)) ⬝ᵥ e.ofLp) ^ 2) = fun z ↦ -(((z.ofLp 0) ^ 2 : ℝ) : ℂ) := by
      ext z; simp [e, dotProduct, mul_pow, Complex.I_sq]
    rw [hfun, integral_neg, integral_complex_ofReal, hint_real1, Complex.ofReal_one]
  have hsample_bad : (z₀.ofLp ⬝ᵥ e.ofLp) ^ 2 = (-1 : ℂ) := by
    simp [z₀, e, dotProduct, Complex.I_sq]
  refine ⟨hnorm_e, by rw [complexCovWeightedNormSq_one_eq_norm_sq, hnorm_e],
    by rw [integral_norm_dotProduct_sq_stdGaussian, hnorm_e],
    by rw [Matrix.one_mulVec]; simp [dotProduct],
    hint_bad, hint_bad ▸ by norm_num, hsample_bad,
    by rw [hsample_bad]; norm_num, ?_⟩
  rw [empiricalSampleNormEstComplex_def]; simp [dotProduct]

/-- **Erratum counterexample (missing square root / exponent mismatch)**:
for `n = 1`, `S = I_1`, and `e = [2] : EuclideanSpace ℝ (Fin 1)`, the Gaussian expectation is
`E[(zᵀ e)²] = 4`, whereas its square root `√(E[(zᵀ e)²]) = 2 ≠ 4` (and for `z₀ = [1]`,
`empiricalSampleNormEst 1 (fun _ ↦ z₀) e = 2 ≠ 4`). -/
theorem erratum_sec4_eq_err_approx_missing_sqrt_counterexample :
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp ⬝ᵥ e.ofLp) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 4 ∧
      Real.sqrt (∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp ⬝ᵥ e.ofLp) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1)))) = 2 ∧
      Real.sqrt (∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp ⬝ᵥ e.ofLp) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1)))) ≠ 4 ∧
      empiricalSampleNormEst 1 (fun _ ↦ z₀) e = 2 := by
  dsimp only
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
  have hnorm : ‖e‖ ^ 2 = 4 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e]; norm_num
  have hint : ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp ⬝ᵥ e.ofLp) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 4 := by
    rw [integral_dotProduct_sq_stdGaussian, hnorm]
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hint, by rw [hint, hsqrt], by rw [hint, hsqrt]; norm_num, ?_⟩
  rw [empiricalSampleNormEst_def]; simp [dotProduct]

/-- **Real non-vacuity witness on `Fin 2`**: exhibits a non-identity positive semidefinite
covariance `S ≠ 1`, FOM `(A, b, x)`, nonzero approximation error `x - xHat`, residual `r`,
projection `V_rd = V_e`, and `K = 2` sample/dual vectors satisfying all real identities
simultaneously. -/
theorem exists_randomizedEstimator_witness_fin_two_real :
    ∃ (S A : Matrix (Fin 2) (Fin 2) ℝ) (b x xHat : EuclideanSpace ℝ (Fin 2))
      (V_e : Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ξ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hat_ξ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (z_e : EuclideanSpace ℝ (Fin 1)),
      S.PosSemidef ∧ S ≠ 1 ∧ IsFomSol A b x ∧
      x - xHat ≠ 0 ∧ A.linearResidual b xHat ≠ 0 ∧
      0 < covWeightedNormSq S (x - xHat) ∧
      ∫ w : EuclideanSpace ℝ (Fin 2), (w.ofLp ⬝ᵥ (x - xHat).ofLp) ^ 2
          ∂(multivariateGaussian 0 S) = covWeightedNormSq S (x - xHat) ∧
      (∀ i : Fin 2, IsFomSol Aᵀ (z i) (ξ i)) ∧
      0 < empiricalSampleNormEst 2 z (x - xHat) ∧
      empiricalSampleNormEst 2 z (x - xHat) =
        randomizedDualEst 2 ξ (A.linearResidual b xHat) ∧
      IsGalerkinRomSol A (A.linearResidual b xHat) V_e z_e ∧
      (∀ i : Fin 2, IsGalerkinRomSol Aᵀ (z i) V_e (hat_ξ i)) ∧
      randomizedDualEst 2 (fun i ↦ liftReducedVec V_e (hat_ξ i)) (A.linearResidual b xHat) =
        empiricalSampleNormEst 2 z (liftReducedVec V_e z_e) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let xHat : EuclideanSpace ℝ (Fin 2) := 0
  let V_e : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 3]]
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let hat_ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], 0]
  let z_e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hS : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS_ne : S ≠ 1 := fun h ↦ by simpa [S] using congr_fun (congr_fun h 0) 0
  have hx : IsFomSol A b x := isFomSol_iff_mulVec.mpr <| by
    ext i; fin_cases i <;> simp [A, b, x, Matrix.mulVec_diagonal]
  have herr_ne : x - xHat ≠ 0 := fun h0 ↦ by
    simpa [x, xHat] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hres_ne : A.linearResidual b xHat ≠ 0 := fun h0 ↦ by
    rw [Matrix.linearResidual_zero_right] at h0
    simpa [b] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hcov_pos : 0 < covWeightedNormSq S (x - xHat) := by
    rw [covWeightedNormSq_def]
    simp [S, x, xHat, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num
  have hξ : ∀ i : Fin 2, IsFomSol Aᵀ (z i) (ξ i) := fun i ↦ by
    rw [isFomSol_iff_mulVec, Matrix.diagonal_transpose]
    fin_cases i <;> · ext j; fin_cases j <;> simp [z, ξ, Matrix.mulVec_diagonal]
  have hest_pos : 0 < empiricalSampleNormEst 2 z (x - xHat) := by
    rw [empiricalSampleNormEst_def]; refine Real.sqrt_pos.mpr ?_
    simp [z, x, xHat, dotProduct, Fin.sum_univ_two]; norm_num
  have hze : IsGalerkinRomSol A (A.linearResidual b xHat) V_e z_e := by
    rw [isGalerkinRomSol_iff_mulVec, Matrix.linearResidual_zero_right]
    ext i; fin_cases i; simp [galerkinMatrix_apply, A, b, V_e, z_e, Matrix.mulVec, dotProduct]
  have hhat_ξ : ∀ i : Fin 2, IsGalerkinRomSol Aᵀ (z i) V_e (hat_ξ i) := fun i ↦ by
    rw [isGalerkinRomSol_iff_mulVec, Matrix.diagonal_transpose]
    fin_cases i
    · ext j; fin_cases j; simp [galerkinMatrix_apply, z, V_e, hat_ξ, Matrix.mulVec, dotProduct]
    · ext j; fin_cases j; simp [z, V_e, hat_ξ, Matrix.mulVec, dotProduct]
  exact ⟨S, A, b, x, xHat, V_e, z, ξ, hat_ξ, z_e, hS, hS_ne, hx, herr_ne, hres_ne,
    hcov_pos, integral_dotProduct_sq_multivariateGaussian hS _, hξ, hest_pos,
    empiricalSampleNormEst_eq_randomizedDualEst hx xHat hξ, hze, hhat_ξ,
    randomizedDualEst_eq_empiricalSampleNormEst_of_eq rfl hhat_ξ hze⟩

/-- **Complex non-vacuity witness on `Fin 2`**: exhibits a non-identity positive semidefinite
real covariance `S ≠ 1`, genuinely complex system `(A, b, x)`, nonzero approximation error
`x - xHat`, real projection embedded via `realEmbedMatrix V_e`, and `K = 2` sample/dual vectors
satisfying all repaired complex identities simultaneously. -/
theorem exists_randomizedEstimator_witness_fin_two_complex :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
      (b x xHat : EuclideanSpace ℂ (Fin 2)) (V_e : Matrix (Fin 2) (Fin 1) ℝ)
      (z : Fin 2 → EuclideanSpace ℂ (Fin 2)) (ξ : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (hat_ξ : Fin 2 → EuclideanSpace ℂ (Fin 1)) (z_e : EuclideanSpace ℂ (Fin 1)),
      S.PosSemidef ∧ S ≠ 1 ∧ IsFomSol A b x ∧
      x - xHat ≠ 0 ∧ A.linearResidual b xHat ≠ 0 ∧
      0 < complexCovWeightedNormSq S (x - xHat) ∧
      ∫ w : EuclideanSpace ℝ (Fin 2), ‖(fun i ↦ (w.ofLp i : ℂ)) ⬝ᵥ (x - xHat).ofLp‖ ^ 2
          ∂(multivariateGaussian 0 S) = complexCovWeightedNormSq S (x - xHat) ∧
      (∀ i : Fin 2, IsFomSol Aᵀ (z i) (ξ i)) ∧
      0 < empiricalSampleNormEstComplex 2 z (x - xHat) ∧
      empiricalSampleNormEstComplex 2 z (x - xHat) =
        randomizedDualEstComplex 2 ξ (A.linearResidual b xHat) ∧
      IsGalerkinRomSol A (A.linearResidual b xHat) (realEmbedMatrix V_e) z_e ∧
      (∀ i : Fin 2, IsGalerkinRomSol Aᵀ (z i) (realEmbedMatrix V_e) (hat_ξ i)) ∧
      randomizedDualEstComplex 2
          (fun i ↦ liftReducedVec (realEmbedMatrix V_e) (hat_ξ i))
          (A.linearResidual b xHat) =
        empiricalSampleNormEstComplex 2 z (liftReducedVec (realEmbedMatrix V_e) z_e) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), Complex.I]
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]
  let xHat : EuclideanSpace ℂ (Fin 2) := 0
  let V_e : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let z : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![(2 : ℂ), 0], WithLp.toLp 2 ![0, Complex.I]]
  let ξ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let hat_ξ : Fin 2 → EuclideanSpace ℂ (Fin 1) := ![WithLp.toLp 2 ![1], 0]
  let z_e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hS : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS_ne : S ≠ 1 := fun h ↦ by simpa [S] using congr_fun (congr_fun h 0) 0
  have hx : IsFomSol A b x := isFomSol_iff_mulVec.mpr <| by
    ext i; fin_cases i <;> simp [A, b, x, Matrix.mulVec_diagonal]
  have herr_ne : x - xHat ≠ 0 := fun h0 ↦ by
    simpa [x, xHat] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hres_ne : A.linearResidual b xHat ≠ 0 := fun h0 ↦ by
    rw [Matrix.linearResidual_zero_right] at h0
    simpa [b] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hcov_pos : 0 < complexCovWeightedNormSq S (x - xHat) := by
    rw [complexCovWeightedNormSq_def]
    simp [S, x, xHat, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num
  have hξ : ∀ i : Fin 2, IsFomSol Aᵀ (z i) (ξ i) := fun i ↦ by
    rw [isFomSol_iff_mulVec, Matrix.diagonal_transpose]
    fin_cases i <;> · ext j; fin_cases j <;> simp [z, ξ, Matrix.mulVec_diagonal]
  have hest_pos : 0 < empiricalSampleNormEstComplex 2 z (x - xHat) := by
    rw [empiricalSampleNormEstComplex_def]; refine Real.sqrt_pos.mpr ?_
    simp [z, x, xHat, dotProduct, Fin.sum_univ_two]; norm_num
  have hze : IsGalerkinRomSol A (A.linearResidual b xHat) (realEmbedMatrix V_e) z_e := by
    rw [isGalerkinRomSol_iff_mulVec, Matrix.linearResidual_zero_right]
    ext i; fin_cases i; simp [galerkinMatrix_apply, A, b, V_e, z_e, Matrix.mulVec, dotProduct]
  have hhat_ξ : ∀ i : Fin 2, IsGalerkinRomSol Aᵀ (z i) (realEmbedMatrix V_e) (hat_ξ i) :=
      fun i ↦ by
    rw [isGalerkinRomSol_iff_mulVec, Matrix.diagonal_transpose]
    fin_cases i
    · ext j; fin_cases j; simp [galerkinMatrix_apply, z, V_e, hat_ξ, Matrix.mulVec, dotProduct]
    · ext j; fin_cases j; simp [z, V_e, hat_ξ, Matrix.mulVec, dotProduct]
  exact ⟨S, A, b, x, xHat, V_e, z, ξ, hat_ξ, z_e, hS, hS_ne, hx, herr_ne, hres_ne,
    hcov_pos, integral_norm_dotProduct_sq_multivariateGaussian hS _, hξ, hest_pos,
    empiricalSampleNormEstComplex_eq_randomizedDualEstComplex hx xHat hξ, hze, hhat_ξ,
    randomizedDualEstComplex_eq_empiricalSampleNormEstComplex_of_eq rfl hhat_ξ hze⟩

end ErrataAndWitnesses

end Papers.arxiv_2104_12802
