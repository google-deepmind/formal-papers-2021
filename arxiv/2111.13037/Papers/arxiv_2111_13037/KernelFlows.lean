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

public import Papers.arxiv_2111_13037.OptimalRecovery
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef

/-!
# Kernel Ridge Regression and the Kernel Flows Algorithm

Formalization of Sections 2.2--2.3 and the subsampling cross-validation theory in Appendix 5.2 of
*Learning dynamical systems from data: A simple cross-validation perspective, part III:
Irregularly-Sampled Time Series* (J. Lee, E. De Brouwer, B. Hamzi, H. Owhadi,
`arXiv:2111.13037v2`, `submitted2.tex`) under standard Lean axioms.

## Main declarations

* `regSampleGramMatrix`, `posDef_regSampleGramMatrix`, `posDef_regSampleGramMatrix_of_posDef`,
  `isUnit_regSampleGramMatrix`, `regSampleGramMatrix_mul_inv`, `inv_mul_regSampleGramMatrix`,
  `krrDualWeights`, `regSampleGramMatrix_mulVec_krrDualWeights`, `krrPredictor`,
  `krrPredictor_eval_sample`, `krrVecPredictor`, `krrQuadForm`: nugget-regularized Gram matrix
  $K(X, X) + \lambda I$ (bridged to `ProbabilityTheory.nuggetMatrix`), dual weights, scalar and
  vector-valued KRR predictors, and precision quadratic form.
* `krrElement`, `krrElement_apply`, `krrRegLoss`, `krrElement_eval_sub`,
  `krrRegLoss_krrElement_eq_quadForm`, `krrRegLoss_eq_add_sq`, `krrRegLoss_krrElement_le`,
  `krrRegLoss_eq_krrElement_iff`: scalar RKHS representer element $u_N$, exact residual identity
  $u_N(x_i) - Y_i = -\lambda \alpha_i$, minimum regularized loss identity, Pythagorean
  decomposition, and unique global minimality.
* `kernelFlowsRho`, `subsampleEmbedMatrix`, `quadForm_sub_submatrix_eq_quadForm`,
  `quadForm_submatrix_le`, `regSampleGramMatrix_comp_eq_submatrix`, `krrQuadForm_subsample_le`,
  `rkhsOptimalRecovery_subsample_eq`: Kernel Flows cross-validation ratio $\rho(\theta)$,
  submatrix precision quadratic-form monotonicity, and subsampled optimal recovery consistency.
* `kernelFlowsRho_zero_eq_relSqError`, `kernelFlowsRho_pos_eq_relRegLoss`,
  `kernelFlowsRho_mem_Icc_of_posDef`, `kernelFlowsRho_nonneg`, `kernelFlowsRho_le_one`,
  `kernelFlowsRho_mem_Icc`, `kernelFlowsRho_zero_mem_Icc`: Properties (a)--(c) of $\rho(\theta)$.
* `kernelFlowsGradStep`, `exists_step_kernelFlowsGradStep_lt`: gradient descent update
  $\theta \leftarrow \theta - \eta \nabla_\theta \rho(\theta)$ and local strict decrease for
  small positive step sizes whenever $\nabla_\theta \rho(\theta) \neq 0$.
* `kernelFlowsRho_one_fin_two_witness`, `kernelFlowsRho_posNugget_euclidean_two_witness`:
  concrete non-vacuity witnesses at $\lambda = 0$ on `Fin 2` and at $\lambda = 1$ on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Section 2.2 (Eq. (3), `submitted2.tex`): `regSampleGramMatrix*`,
  `posDef_regSampleGramMatrix*`, `isUnit_regSampleGramMatrix`, `krrDualWeights*`,
  `krrPredictor*`, `krrVecPredictor*`, `krrQuadForm*`.
* Section 2.2--2.3 (Eq. (4), `submitted2.tex`): `krrElement*`, `krrRegLoss*`.
* Section 2.3 (Eq. (5), Properties (a)--(c), Step 4, `submitted2.tex`) and
  Appendix 5.2 (`submitted2.tex`): `kernelFlowsRho*`, `subsampleEmbedMatrix*`,
  `quadForm_sub_submatrix_eq_quadForm`, `quadForm_submatrix_le`, `krrQuadForm_subsample_le`,
  `rkhsOptimalRecovery_subsample_eq`, `kernelFlowsGradStep*`,
  `exists_step_kernelFlowsGradStep_lt`.
-/

namespace Papers.arxiv_2111_13037

open Matrix InnerProductSpace Filter
open scoped Matrix InnerProductSpace Topology

public noncomputable section

/-! ## Section 1: Regularized Sample Gram Matrix and Kernel Ridge Regression -/

section RegularizedGramAndKRR

variable {X : Type*} {N d : ℕ}

/-- Nugget-regularized sample Gram matrix $K(X, X) + \lambda I_N$ via
`ProbabilityTheory.nuggetMatrix`. -/
def regSampleGramMatrix (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ProbabilityTheory.nuggetMatrix (sampleGramMatrix K x) lam

/-- Bridge expressing `regSampleGramMatrix` via `ProbabilityTheory.nuggetMatrix`. -/
lemma regSampleGramMatrix_eq_nuggetMatrix (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) :
    regSampleGramMatrix K x lam = ProbabilityTheory.nuggetMatrix (sampleGramMatrix K x) lam := by
  rfl

/-- Unfolding equation for `regSampleGramMatrix` as $K(X, X) + \lambda I_N$. -/
lemma regSampleGramMatrix_def (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) :
    regSampleGramMatrix K x lam =
      sampleGramMatrix K x + lam • (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ProbabilityTheory.nuggetMatrix_def (sampleGramMatrix K x) lam

/-- Entrywise evaluation of `regSampleGramMatrix`. -/
@[simp, grind =]
lemma regSampleGramMatrix_apply (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (i j : Fin N) :
    regSampleGramMatrix K x lam i j =
      K (x i) (x j) + lam * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  rw [regSampleGramMatrix_eq_nuggetMatrix, ProbabilityTheory.nuggetMatrix_apply,
    sampleGramMatrix_apply]

/-- At zero regularization $\lambda = 0$, `regSampleGramMatrix` reduces to `sampleGramMatrix`. -/
@[simp, grind =]
lemma regSampleGramMatrix_zero (K : X → X → ℝ) (x : Fin N → X) :
    regSampleGramMatrix K x 0 = sampleGramMatrix K x :=
  ProbabilityTheory.nuggetMatrix_zero (sampleGramMatrix K x)

/-- Positive definiteness of $K(X, X) + \lambda I_N$ for positive semidefinite $K$ and
$\lambda > 0$. -/
theorem posDef_regSampleGramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) : (regSampleGramMatrix K x lam).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (posSemidef_sampleGramMatrix hK x) hlam

/-- Positive definiteness of $K(X, X) + \lambda I_N$ for positive definite $K(X, X)$ and
$\lambda \ge 0$. -/
theorem posDef_regSampleGramMatrix_of_posDef {K : X → X → ℝ} {x : Fin N → X}
    (hG : (sampleGramMatrix K x).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (regSampleGramMatrix K x lam).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posDef hG hlam

/-- Invertibility of $K(X, X) + \lambda I_N$ for positive semidefinite $K$ and $\lambda > 0$. -/
theorem isUnit_regSampleGramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) : IsUnit (regSampleGramMatrix K x lam) :=
  (posDef_regSampleGramMatrix hK x hlam).isUnit

/-- Right-inverse identity $(K(X, X) + \lambda I_N)(K(X, X) + \lambda I_N)^{-1} = I_N$. -/
theorem regSampleGramMatrix_mul_inv {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) :
    regSampleGramMatrix K x lam * (regSampleGramMatrix K x lam)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (posDef_regSampleGramMatrix hK x hlam).det_pos.ne'.isUnit

/-- Left-inverse identity $(K(X, X) + \lambda I_N)^{-1}(K(X, X) + \lambda I_N) = I_N$. -/
theorem inv_mul_regSampleGramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) :
    (regSampleGramMatrix K x lam)⁻¹ * regSampleGramMatrix K x lam = 1 :=
  Matrix.nonsing_inv_mul _ (posDef_regSampleGramMatrix hK x hlam).det_pos.ne'.isUnit

/-- KRR dual weight vector $\alpha = (K(X, X) + \lambda I_N)^{-1} Y \in \mathbb{R}^N$. -/
def krrDualWeights (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) : Fin N → ℝ :=
  (regSampleGramMatrix K x lam)⁻¹ *ᵥ Y

/-- Unfolding equation for `krrDualWeights`. -/
lemma krrDualWeights_def (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) :
    krrDualWeights K x lam Y = (regSampleGramMatrix K x lam)⁻¹ *ᵥ Y := by rfl

/-- Coordinatewise evaluation of `krrDualWeights`. -/
@[simp, grind =]
lemma krrDualWeights_apply (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (i : Fin N) :
    krrDualWeights K x lam Y i = ((regSampleGramMatrix K x lam)⁻¹ *ᵥ Y) i := by rfl

/-- Linear system $(K(X, X) + \lambda I_N) \alpha = Y$ for positive semidefinite $K$ and
$\lambda > 0$. -/
theorem regSampleGramMatrix_mulVec_krrDualWeights {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) (Y : Fin N → ℝ) :
    regSampleGramMatrix K x lam *ᵥ krrDualWeights K x lam Y = Y := by
  rw [krrDualWeights_def, Matrix.mulVec_mulVec, regSampleGramMatrix_mul_inv hK x hlam,
    Matrix.one_mulVec]

/-- Scalar KRR predictor $f(z) = K(z, X) (K(X, X) + \lambda I_N)^{-1} Y$. -/
def krrPredictor (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (z : X) : ℝ :=
  dotProduct (sampleCrossVec K x z) (krrDualWeights K x lam Y)

/-- Unfolding equation for `krrPredictor`. -/
lemma krrPredictor_def (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) :
    krrPredictor K x lam Y = fun z ↦ dotProduct (sampleCrossVec K x z) (krrDualWeights K x lam Y) :=
  by rfl

/-- Pointwise evaluation of `krrPredictor`. -/
@[simp, grind =]
lemma krrPredictor_apply (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (z : X) :
    krrPredictor K x lam Y z = dotProduct (sampleCrossVec K x z) (krrDualWeights K x lam Y) := by
  rfl

/-- Sample evaluation $f(x_i) = (K(X, X) \alpha)_i$. -/
lemma krrPredictor_eval_sample (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ)
    (i : Fin N) :
    krrPredictor K x lam Y (x i) = (sampleGramMatrix K x *ᵥ krrDualWeights K x lam Y) i := by
  simp only [krrPredictor_apply, Matrix.mulVec, dotProduct, sampleCrossVec_apply,
    sampleGramMatrix_apply]

/-- Vector-valued KRR predictor $f(z)_c = K(z, X) (K(X, X) + \lambda I_N)^{-1} Y_{\bullet, c}$. -/
def krrVecPredictor (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ)
    (Y : Fin N → (Fin d → ℝ)) (z : X) (c : Fin d) : ℝ :=
  krrPredictor K x lam (fun i ↦ Y i c) z

/-- Unfolding equation for `krrVecPredictor`. -/
lemma krrVecPredictor_def (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ)
    (Y : Fin N → (Fin d → ℝ)) :
    krrVecPredictor K x lam Y = fun z c ↦ krrPredictor K x lam (fun i ↦ Y i c) z := by rfl

/-- Coordinatewise evaluation of `krrVecPredictor`. -/
@[simp, grind =]
lemma krrVecPredictor_apply (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ)
    (Y : Fin N → (Fin d → ℝ)) (z : X) (c : Fin d) :
    krrVecPredictor K x lam Y z c = krrPredictor K x lam (fun i ↦ Y i c) z := by rfl

/-- Precision quadratic form $Y^\top (K(X, X) + \lambda I_N)^{-1} Y$. -/
def krrQuadForm (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) : ℝ :=
  dotProduct Y ((regSampleGramMatrix K x lam)⁻¹ *ᵥ Y)

/-- Unfolding equation for `krrQuadForm`. -/
lemma krrQuadForm_def (K : X → X → ℝ) (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) :
    krrQuadForm K x lam Y = dotProduct Y ((regSampleGramMatrix K x lam)⁻¹ *ᵥ Y) := by rfl

end RegularizedGramAndKRR

/-! ## Section 2: Scalar RKHS Representer Element and Regularized Loss Optimality -/

section ScalarRKHSRidgeRegression

variable {X : Type*} {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

private lemma rkhs_sum_smul_section_apply (x : Fin N → X) (c : Fin N → ℝ) (z : X) :
    (∑ i : Fin N, c i • rkhsKernelSection H (x i)) z =
      ∑ i : Fin N, rkhsScalarKernel H z (x i) * c i := by
  rw [← inner_rkhsKernelSection_right H _ z, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_rkhsKernelSection, rkhsScalarKernel_symm H (x i) z, mul_comm]

private lemma rkhs_norm_sum_smul_section_sq (x : Fin N → X) (c : Fin N → ℝ) :
    ‖∑ i : Fin N, c i • rkhsKernelSection H (x i)‖ ^ 2 =
      dotProduct c (sampleGramMatrix (rkhsScalarKernel H) x *ᵥ c) := by
  rw [← rkhsScalarKernel_quadForm_eq_norm_sq H c x]
  simp only [dotProduct, Matrix.mulVec, sampleGramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- KRR representer element $u_N = \sum_{i=1}^N \alpha_i K_{x_i} \in H$ with
$\alpha = (K(X, X) + \lambda I_N)^{-1} Y$. -/
def krrElement (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) : H :=
  ∑ i : Fin N, krrDualWeights (rkhsScalarKernel H) x lam Y i • rkhsKernelSection H (x i)

/-- Unfolding equation for `krrElement`. -/
lemma krrElement_def (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) :
    krrElement H x lam Y =
      ∑ i : Fin N, krrDualWeights (rkhsScalarKernel H) x lam Y i • rkhsKernelSection H (x i) := by
  rfl

/-- Evaluating `krrElement` at $z \in X$ recovers `krrPredictor`. -/
@[simp, grind =]
theorem krrElement_apply (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (z : X) :
    krrElement H x lam Y z = krrPredictor (rkhsScalarKernel H) x lam Y z := by
  simp [krrElement_def, rkhs_sum_smul_section_apply, krrPredictor_apply, dotProduct,
    sampleCrossVec_apply]

omit [CompleteSpace H] in
/-- Scaled regularized KRR objective
$\mathcal{J}_\lambda(u) = \|u\|_H^2 + \lambda^{-1} \sum_{i=1}^N (u(x_i) - Y_i)^2$. -/
def krrRegLoss (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (u : H) : ℝ :=
  ‖u‖ ^ 2 + lam⁻¹ * ∑ i : Fin N, (u (x i) - Y i) ^ 2

omit [CompleteSpace H] in
/-- Unfolding equation for `krrRegLoss`. -/
lemma krrRegLoss_def (x : Fin N → X) (lam : ℝ) (Y : Fin N → ℝ) (u : H) :
    krrRegLoss H x lam Y u = ‖u‖ ^ 2 + lam⁻¹ * ∑ i : Fin N, (u (x i) - Y i) ^ 2 := by rfl

/-- Exact point-evaluation residual identity $u_N(x_i) - Y_i = -\lambda \alpha_i$ for
$\lambda > 0$. -/
theorem krrElement_eval_sub (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam) (Y : Fin N → ℝ)
    (i : Fin N) :
    krrElement H x lam Y (x i) - Y i =
      -lam * krrDualWeights (rkhsScalarKernel H) x lam Y i := by
  set K := rkhsScalarKernel H
  set α := krrDualWeights K x lam Y
  have hsys : (regSampleGramMatrix K x lam *ᵥ α) i = Y i :=
    congr_fun
      (regSampleGramMatrix_mulVec_krrDualWeights (posSemidef_rkhsScalarKernel H) x hlam Y) i
  have hexp : (regSampleGramMatrix K x lam *ᵥ α) i =
      (sampleGramMatrix K x *ᵥ α) i + lam * α i := by
    simp [regSampleGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [krrElement_apply, krrPredictor_eval_sample, ← hsys, hexp]; ring

/-- Minimum regularized loss identity
$\mathcal{J}_\lambda(u_N) = Y^\top (K(X, X) + \lambda I_N)^{-1} Y$ for $\lambda > 0$. -/
theorem krrRegLoss_krrElement_eq_quadForm (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam)
    (Y : Fin N → ℝ) :
    krrRegLoss H x lam Y (krrElement H x lam Y) =
      dotProduct Y ((regSampleGramMatrix (rkhsScalarKernel H) x lam)⁻¹ *ᵥ Y) := by
  set K := rkhsScalarKernel H
  set α := krrDualWeights K x lam Y
  have hnorm : ‖krrElement H x lam Y‖ ^ 2 = dotProduct α (sampleGramMatrix K x *ᵥ α) :=
    rkhs_norm_sum_smul_section_sq H x α
  have hres : lam⁻¹ * ∑ i : Fin N, (krrElement H x lam Y (x i) - Y i) ^ 2 =
      dotProduct α ((lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ α) := by
    have hsum : (∑ i : Fin N, (krrElement H x lam Y (x i) - Y i) ^ 2) =
        lam ^ 2 * ∑ i : Fin N, α i * α i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [krrElement_eval_sub H x hlam Y i]; ring
    rw [hsum, ← mul_assoc,
      show lam⁻¹ * lam ^ 2 = lam by rw [sq, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]]
    simp [dotProduct, Matrix.smul_mulVec, Finset.mul_sum, mul_left_comm]
  rw [krrRegLoss_def, hnorm, hres, ← dotProduct_add, ← Matrix.add_mulVec,
    ← regSampleGramMatrix_def,
    regSampleGramMatrix_mulVec_krrDualWeights (posSemidef_rkhsScalarKernel H) x hlam Y,
    dotProduct_comm]
  rfl

/-- Exact Pythagorean decomposition of the regularized RKHS regression loss around $u_N$ for
$\lambda > 0$. -/
theorem krrRegLoss_eq_add_sq (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam)
    (Y : Fin N → ℝ) (u : H) :
    krrRegLoss H x lam Y u =
      krrRegLoss H x lam Y (krrElement H x lam Y) + ‖u - krrElement H x lam Y‖ ^ 2 +
        lam⁻¹ * ∑ i : Fin N, (u (x i) - krrElement H x lam Y (x i)) ^ 2 := by
  set K := rkhsScalarKernel H
  set uStar := krrElement H x lam Y
  set δ := u - uStar
  set α := krrDualWeights K x lam Y
  have hinner : ⟪uStar, δ⟫_ℝ = ∑ i : Fin N, α i * δ (x i) := by
    change ⟪krrElement H x lam Y, δ⟫_ℝ = _
    rw [krrElement_def, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, inner_rkhsKernelSection_left]
  have hnorm : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + ‖δ‖ ^ 2 + 2 * ∑ i : Fin N, α i * δ (x i) := by
    rw [show u = uStar + δ from (add_sub_cancel uStar u).symm, norm_add_sq_real, hinner]; ring
  have hpoint (i : Fin N) :
      (u (x i) - Y i) ^ 2 =
        (uStar (x i) - Y i) ^ 2 + (δ (x i)) ^ 2 - 2 * lam * (α i * δ (x i)) := by
    rw [show u (x i) - Y i = (uStar (x i) - Y i) + δ (x i) by simp [δ],
      add_sq, krrElement_eval_sub H x hlam Y i]; ring
  have hsum :
      lam⁻¹ * ∑ i : Fin N, (u (x i) - Y i) ^ 2 =
        lam⁻¹ * ∑ i : Fin N, (uStar (x i) - Y i) ^ 2 +
          lam⁻¹ * ∑ i : Fin N, (δ (x i)) ^ 2 - 2 * ∑ i : Fin N, α i * δ (x i) := by
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcancel : lam⁻¹ * (2 * lam * ∑ i : Fin N, α i * δ (x i)) =
        2 * ∑ i : Fin N, α i * δ (x i) := by
      rw [show lam⁻¹ * (2 * lam * ∑ i : Fin N, α i * δ (x i)) =
        2 * (lam⁻¹ * lam) * ∑ i : Fin N, α i * δ (x i) by ring, inv_mul_cancel₀ hlam.ne', mul_one]
    linarith
  have hδeval (i : Fin N) : δ (x i) = u (x i) - uStar (x i) := by simp [δ]
  simp_rw [krrRegLoss_def, hnorm, hsum, ← hδeval]; ring

/-- Global optimality $\mathcal{J}_\lambda(u_N) \le \mathcal{J}_\lambda(u)$ for $\lambda > 0$. -/
theorem krrRegLoss_krrElement_le (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam)
    (Y : Fin N → ℝ) (u : H) :
    krrRegLoss H x lam Y (krrElement H x lam Y) ≤ krrRegLoss H x lam Y u := by
  rw [krrRegLoss_eq_add_sq H x hlam Y u]
  have h2 : 0 ≤ lam⁻¹ * ∑ i : Fin N, (u (x i) - krrElement H x lam Y (x i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [sq_nonneg ‖u - krrElement H x lam Y‖]

/-- Unique global optimality $\mathcal{J}_\lambda(u) = \mathcal{J}_\lambda(u_N) \iff u = u_N$
for $\lambda > 0$. -/
theorem krrRegLoss_eq_krrElement_iff (x : Fin N → X) {lam : ℝ} (hlam : 0 < lam)
    (Y : Fin N → ℝ) (u : H) :
    krrRegLoss H x lam Y u = krrRegLoss H x lam Y (krrElement H x lam Y) ↔
      u = krrElement H x lam Y := by
  rw [krrRegLoss_eq_add_sq H x hlam Y u]
  refine ⟨fun h ↦ ?_, fun hu ↦ by simp [hu]⟩
  have h2 : 0 ≤ lam⁻¹ * ∑ i : Fin N, (u (x i) - krrElement H x lam Y (x i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnorm0 : ‖u - krrElement H x lam Y‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖u - krrElement H x lam Y‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

end ScalarRKHSRidgeRegression

/-! ## Section 3: Kernel Flows Loss $\rho(\theta)$ and Properties (a)--(c) -/

section KernelFlowsLoss

variable {X : Type*} {M m : ℕ}

/-- Kernel Flows cross-validation loss
$\rho(\theta) = 1 - \frac{Y^{\beta, \top} (K_\theta(X^\beta, X^\beta) + \lambda I)^{-1} Y^\beta}
{Y^{\pi, \top} (K_\theta(X^\pi, X^\pi) + \lambda I)^{-1} Y^\pi}$. -/
def kernelFlowsRho (K : X → X → ℝ) (xPi : Fin M → X) (yPi : Fin M → ℝ)
    (xBeta : Fin m → X) (yBeta : Fin m → ℝ) (lam : ℝ) : ℝ :=
  1 - krrQuadForm K xBeta lam yBeta / krrQuadForm K xPi lam yPi

/-- Unfolding equation for `kernelFlowsRho`. -/
lemma kernelFlowsRho_def (K : X → X → ℝ) (xPi : Fin M → X) (yPi : Fin M → ℝ)
    (xBeta : Fin m → X) (yBeta : Fin m → ℝ) (lam : ℝ) :
    kernelFlowsRho K xPi yPi xBeta yBeta lam =
      1 - krrQuadForm K xBeta lam yBeta / krrQuadForm K xPi lam yPi := by rfl

/-- Coordinate embedding matrix $P_\iota \in \mathbb{R}^{M \times m}$ with entries
$(P_\iota)_{i, j} = \delta_{i, \iota(j)}$. -/
def subsampleEmbedMatrix (ι : Fin m → Fin M) : Matrix (Fin M) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = ι j then 1 else 0

/-- Unfolding equation for `subsampleEmbedMatrix`. -/
lemma subsampleEmbedMatrix_def (ι : Fin m → Fin M) :
    subsampleEmbedMatrix ι = Matrix.of fun i j ↦ if i = ι j then 1 else 0 := by rfl

/-- Entrywise evaluation of `subsampleEmbedMatrix`. -/
@[simp, grind =]
lemma subsampleEmbedMatrix_apply (ι : Fin m → Fin M) (i : Fin M) (j : Fin m) :
    subsampleEmbedMatrix ι i j = if i = ι j then 1 else 0 := by rfl

/-- Restriction identity $P_\iota^\top v = v \circ \iota$. -/
@[simp, grind =]
lemma transpose_subsampleEmbedMatrix_mulVec (ι : Fin m → Fin M) (v : Fin M → ℝ) :
    (subsampleEmbedMatrix ι)ᵀ *ᵥ v = v ∘ ι := by
  ext j; simp [Matrix.mulVec, dotProduct, subsampleEmbedMatrix_apply]

/-- Principal submatrix identity $P_\iota^\top A P_\iota = A.\mathrm{submatrix}\,\iota\,\iota$. -/
@[simp, grind =]
lemma transpose_subsampleEmbedMatrix_mul_self (A : Matrix (Fin M) (Fin M) ℝ)
    (ι : Fin m → Fin M) :
    (subsampleEmbedMatrix ι)ᵀ * A * subsampleEmbedMatrix ι = A.submatrix ι ι := by
  ext j k; simp [Matrix.mul_apply, subsampleEmbedMatrix_apply]

/-- Exact Schur quadratic-form decomposition for positive definite $A$ and injective $\iota$:
$y^\top A^{-1} y - (y \circ \iota)^\top (A_{\iota, \iota})^{-1} (y \circ \iota) =
\delta^\top A \delta$. -/
theorem quadForm_sub_submatrix_eq_quadForm {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) (y : Fin M → ℝ) :
    let A_sub := A.submatrix ι ι
    let y_sub := y ∘ ι
    let P := subsampleEmbedMatrix ι
    let δ := A⁻¹ *ᵥ y - P *ᵥ (A_sub⁻¹ *ᵥ y_sub)
    dotProduct y (A⁻¹ *ᵥ y) - dotProduct y_sub (A_sub⁻¹ *ᵥ y_sub) =
      dotProduct δ (A *ᵥ δ) := by
  intro A_sub y_sub P δ
  have hA_sub : A_sub.PosDef := hA.submatrix hι
  have hAsymm : Aᵀ = A := hA.isHermitian.isSymm.eq
  set w := A⁻¹ *ᵥ y
  set w_sub := A_sub⁻¹ *ᵥ y_sub
  have hAw : A *ᵥ w = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hAsubw : A_sub *ᵥ w_sub = y_sub := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_sub.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have h1 : dotProduct w (A *ᵥ w) = dotProduct y (A⁻¹ *ᵥ y) := by rw [hAw, dotProduct_comm]
  have h2 : dotProduct (P *ᵥ w_sub) (A *ᵥ w) = dotProduct y_sub (A_sub⁻¹ *ᵥ y_sub) := by
    rw [hAw, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      transpose_subsampleEmbedMatrix_mulVec, dotProduct_comm]
  have h3 : dotProduct w (A *ᵥ (P *ᵥ w_sub)) = dotProduct y_sub (A_sub⁻¹ *ᵥ y_sub) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm, hAw, dotProduct_comm, ← hAw,
      h2]
  have h4 : dotProduct (P *ᵥ w_sub) (A *ᵥ (P *ᵥ w_sub)) =
      dotProduct y_sub (A_sub⁻¹ *ᵥ y_sub) := by
    calc
      dotProduct (P *ᵥ w_sub) (A *ᵥ (P *ᵥ w_sub)) =
          dotProduct (w_sub ᵥ* Pᵀ) (A *ᵥ (P *ᵥ w_sub)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct w_sub ((Pᵀ * A * P) *ᵥ w_sub) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      _ = dotProduct y_sub (A_sub⁻¹ *ᵥ y_sub) := by
        rw [transpose_subsampleEmbedMatrix_mul_self, hAsubw, dotProduct_comm]
  change _ = dotProduct (w - P *ᵥ w_sub) (A *ᵥ (w - P *ᵥ w_sub))
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, h1, h2, h3, h4]; ring

/-- Submatrix precision quadratic-form monotonicity:
$0 \le (y \circ \iota)^\top (A_{\iota, \iota})^{-1} (y \circ \iota) \le y^\top A^{-1} y$. -/
theorem quadForm_submatrix_le {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) (y : Fin M → ℝ) :
    0 ≤ dotProduct (y ∘ ι) ((A.submatrix ι ι)⁻¹ *ᵥ (y ∘ ι)) ∧
      dotProduct (y ∘ ι) ((A.submatrix ι ι)⁻¹ *ᵥ (y ∘ ι)) ≤ dotProduct y (A⁻¹ *ᵥ y) := by
  have hA_sub : (A.submatrix ι ι).PosDef := hA.submatrix hι
  have hnn : 0 ≤ dotProduct (y ∘ ι) ((A.submatrix ι ι)⁻¹ *ᵥ (y ∘ ι)) := by
    simpa only [star_trivial] using hA_sub.inv.posSemidef.dotProduct_mulVec_nonneg (y ∘ ι)
  set δ := A⁻¹ *ᵥ y - subsampleEmbedMatrix ι *ᵥ ((A.submatrix ι ι)⁻¹ *ᵥ (y ∘ ι))
  have hdiff : 0 ≤ dotProduct y (A⁻¹ *ᵥ y) -
      dotProduct (y ∘ ι) ((A.submatrix ι ι)⁻¹ *ᵥ (y ∘ ι)) := by
    rw [quadForm_sub_submatrix_eq_quadForm hA hι y]
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg δ
  exact ⟨hnn, sub_nonneg.mp hdiff⟩

/-- Principal-submatrix compatibility of `regSampleGramMatrix` under injective $\iota$. -/
theorem regSampleGramMatrix_comp_eq_submatrix (K : X → X → ℝ) (xPi : Fin M → X) (lam : ℝ)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    regSampleGramMatrix K (xPi ∘ ι) lam = (regSampleGramMatrix K xPi lam).submatrix ι ι := by
  ext i j; simp [regSampleGramMatrix_apply, Matrix.one_apply, hι.eq_iff]

/-- Subsampling monotonicity of `krrQuadForm` under positive definite regularized Gram matrix
and injective $\iota$. -/
theorem krrQuadForm_subsample_le (K : X → X → ℝ) (xPi : Fin M → X) (yPi : Fin M → ℝ) (lam : ℝ)
    (hG : (regSampleGramMatrix K xPi lam).PosDef)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    0 ≤ krrQuadForm K (xPi ∘ ι) lam (yPi ∘ ι) ∧
      krrQuadForm K (xPi ∘ ι) lam (yPi ∘ ι) ≤ krrQuadForm K xPi lam yPi := by
  simp only [krrQuadForm_def, regSampleGramMatrix_comp_eq_submatrix K xPi lam hι]
  exact quadForm_submatrix_le hG hι yPi

/-- Subsampled optimal recovery consistency: $v^s$ is the optimal recovery of both any
interpolating target $u^*$ and the full-batch optimal recovery $v^* = u_\pi$ restricted to
$x_\pi \circ \iota$. -/
theorem rkhsOptimalRecovery_subsample_eq
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {xPi : Fin M → X} (hΘ : (sampleGramMatrix (rkhsScalarKernel H) xPi).PosDef)
    (yPi : Fin M → ℝ) (ι : Fin m → Fin M) :
    let vStar := rkhsOptimalRecovery H xPi yPi
    rkhsOptimalRecovery H (xPi ∘ ι) (fun j ↦ vStar ((xPi ∘ ι) j)) =
        rkhsOptimalRecovery H (xPi ∘ ι) (yPi ∘ ι) ∧
      ∀ uStar : H, (∀ i : Fin M, uStar (xPi i) = yPi i) →
        rkhsOptimalRecovery H (xPi ∘ ι) (fun j ↦ uStar ((xPi ∘ ι) j)) =
          rkhsOptimalRecovery H (xPi ∘ ι) (yPi ∘ ι) := by
  intro vStar
  refine ⟨?_, fun uStar hu ↦ ?_⟩
  · congr 1; ext j; exact rkhsOptimalRecovery_eval H hΘ yPi (ι j)
  · congr 1; ext j; exact hu (ι j)

/-- **Property (a) ($\lambda = 0$)**: $\|u_\pi - u_\beta\|_H^2 = \|u_\pi\|_H^2 - \|u_\beta\|_H^2$,
and whenever $u_\pi \neq 0$, $\rho(\theta) = \|u_\pi - u_\beta\|_H^2 / \|u_\pi\|_H^2$. -/
theorem kernelFlowsRho_zero_eq_relSqError
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {xPi : Fin M → X} (hΘ : (sampleGramMatrix (rkhsScalarKernel H) xPi).PosDef)
    (yPi : Fin M → ℝ) {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    let K := rkhsScalarKernel H
    let uPi := rkhsOptimalRecovery H xPi yPi
    let uBeta := rkhsOptimalRecovery H (xPi ∘ ι) (yPi ∘ ι)
    ‖uPi - uBeta‖ ^ 2 = ‖uPi‖ ^ 2 - ‖uBeta‖ ^ 2 ∧
      (uPi ≠ 0 → kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) 0 =
        ‖uPi - uBeta‖ ^ 2 / ‖uPi‖ ^ 2) := by
  intro K uPi uBeta
  have hsub_eq : sampleGramMatrix K (xPi ∘ ι) = (sampleGramMatrix K xPi).submatrix ι ι := by
    ext i j; simp [sampleGramMatrix_apply]
  have hΘ_beta : (sampleGramMatrix K (xPi ∘ ι)).PosDef := hsub_eq ▸ hΘ.submatrix hι
  have hΘ_beta' :
      (optimalRecoveryGram (fun j : Fin m ↦ rkhsKernelSection H ((xPi ∘ ι) j))).PosDef := by
    rwa [optimalRecoveryGram_rkhsKernelSection]
  have huPi_meas (j : Fin m) :
      ⟪uPi, rkhsKernelSection H ((xPi ∘ ι) j)⟫_ℝ = (yPi ∘ ι) j := by
    rw [inner_rkhsKernelSection_right]; exact rkhsOptimalRecovery_eval H hΘ yPi (ι j)
  have hpyth : ‖uPi‖ ^ 2 = ‖uBeta‖ ^ 2 + ‖uPi - uBeta‖ ^ 2 := by
    simpa only [uBeta, rkhsOptimalRecovery_def] using
      norm_sq_eq_optimalRecoverySol_add hΘ_beta' huPi_meas
  have hdiff : ‖uPi - uBeta‖ ^ 2 = ‖uPi‖ ^ 2 - ‖uBeta‖ ^ 2 := by linarith
  refine ⟨hdiff, fun huPi0 ↦ ?_⟩
  have hnormPi : ‖uPi‖ ^ 2 = krrQuadForm K xPi 0 yPi := by
    simpa [krrQuadForm_def, regSampleGramMatrix_zero] using norm_rkhsOptimalRecovery_sq H hΘ yPi
  have hnormBeta : ‖uBeta‖ ^ 2 = krrQuadForm K (xPi ∘ ι) 0 (yPi ∘ ι) := by
    simpa [krrQuadForm_def, regSampleGramMatrix_zero] using
      norm_rkhsOptimalRecovery_sq H hΘ_beta (yPi ∘ ι)
  have hsq0 : ‖uPi‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr huPi0)
  rw [kernelFlowsRho_def, ← hnormPi, ← hnormBeta, hdiff, sub_div, div_self hsq0]

/-- **Property (b) ($\lambda > 0$)**: $\rho(\theta) = 1 - \mathcal{J}_\lambda(u_\beta) /
\mathcal{J}_\lambda(u_\pi)$. (The source paper prints $\lambda \ge 0$ alongside $\lambda^{-1}$;
the penalty $\lambda^{-1}$ is well-defined for $\lambda > 0$, while $\lambda = 0$ is Property (a),
`kernelFlowsRho_zero_eq_relSqError`.) -/
theorem kernelFlowsRho_pos_eq_relRegLoss
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (xPi : Fin M → X) (yPi : Fin M → ℝ) (xBeta : Fin m → X) (yBeta : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let K := rkhsScalarKernel H
    let uPi := krrElement H xPi lam yPi
    let uBeta := krrElement H xBeta lam yBeta
    kernelFlowsRho K xPi yPi xBeta yBeta lam =
      1 - krrRegLoss H xBeta lam yBeta uBeta / krrRegLoss H xPi lam yPi uPi := by
  intro K uPi uBeta
  rw [kernelFlowsRho_def, krrQuadForm_def, krrQuadForm_def,
    ← krrRegLoss_krrElement_eq_quadForm H xPi hlam yPi,
    ← krrRegLoss_krrElement_eq_quadForm H xBeta hlam yBeta]

/-- **Property (c)**: $0 \le \rho(\theta) \le 1$ whenever $K(X^\pi, X^\pi) + \lambda I_M$ is
positive definite and $\iota$ is injective. -/
theorem kernelFlowsRho_mem_Icc_of_posDef (K : X → X → ℝ) (xPi : Fin M → X) (yPi : Fin M → ℝ)
    (lam : ℝ) (hG : (regSampleGramMatrix K xPi lam).PosDef)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    0 ≤ kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) lam ∧
      kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) lam ≤ 1 := by
  obtain ⟨hnn, hle⟩ := krrQuadForm_subsample_le K xPi yPi lam hG hι
  have hPi_nn : 0 ≤ krrQuadForm K xPi lam yPi := le_trans hnn hle
  rw [kernelFlowsRho_def]
  exact ⟨by linarith [div_le_one_of_le₀ hle hPi_nn], by linarith [div_nonneg hnn hPi_nn]⟩

/-- Nonnegativity $0 \le \rho(\theta)$ for positive semidefinite $K$, $\lambda > 0$, and injective
$\iota$. -/
theorem kernelFlowsRho_nonneg {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (xPi : Fin M → X) (yPi : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    0 ≤ kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) lam :=
  (kernelFlowsRho_mem_Icc_of_posDef K xPi yPi lam (posDef_regSampleGramMatrix hK xPi hlam) hι).1

/-- Upper bound $\rho(\theta) \le 1$ for positive semidefinite $K$, $\lambda > 0$, and injective
$\iota$. -/
theorem kernelFlowsRho_le_one {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (xPi : Fin M → X) (yPi : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) lam ≤ 1 :=
  (kernelFlowsRho_mem_Icc_of_posDef K xPi yPi lam (posDef_regSampleGramMatrix hK xPi hlam) hι).2

/-- Unit-interval inclusion $\rho(\theta) \in [0, 1]$ for positive semidefinite $K$, $\lambda > 0$,
and injective $\iota$. -/
theorem kernelFlowsRho_mem_Icc {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (xPi : Fin M → X) (yPi : Fin M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) lam ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨kernelFlowsRho_nonneg hK xPi yPi hlam hι, kernelFlowsRho_le_one hK xPi yPi hlam hι⟩

/-- Unit-interval inclusion $\rho(\theta) \in [0, 1]$ at $\lambda = 0$ for positive definite
$K(X^\pi, X^\pi)$ and injective $\iota$. -/
theorem kernelFlowsRho_zero_mem_Icc (K : X → X → ℝ) {xPi : Fin M → X}
    (hΘ : (sampleGramMatrix K xPi).PosDef) (yPi : Fin M → ℝ)
    {ι : Fin m → Fin M} (hι : Function.Injective ι) :
    kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) 0 ∈ Set.Icc (0 : ℝ) 1 :=
  kernelFlowsRho_mem_Icc_of_posDef K xPi yPi 0 (by simpa [regSampleGramMatrix_zero] using hΘ) hι

end KernelFlowsLoss

/-! ## Section 4: Gradient Descent Step and Local Strict Decrease -/

section GradientDescentStep

/-- Kernel Flows gradient descent update step
$\theta \leftarrow \theta - \eta \nabla_\theta \rho$. -/
def kernelFlowsGradStep {P : Type*} [AddCommGroup P] [Module ℝ P]
    (θ gradRho : P) (η : ℝ) : P :=
  θ - η • gradRho

/-- Unfolding equation for `kernelFlowsGradStep`. -/
@[simp, grind =]
lemma kernelFlowsGradStep_def {P : Type*} [AddCommGroup P] [Module ℝ P]
    (θ gradRho : P) (η : ℝ) :
    kernelFlowsGradStep θ gradRho η = θ - η • gradRho := by rfl

/-- Local strict decrease of gradient descent: if $f : P \to \mathbb{R}$ on a real Hilbert space
has nonzero gradient $g = \nabla f(\theta) \neq 0$, then for sufficiently small $\eta > 0$,
$f(\theta - \eta g) < f(\theta)$. -/
theorem exists_step_kernelFlowsGradStep_lt {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {f : P → ℝ} {θ g : P}
    (hf : HasGradientAt f g θ) (hg : g ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      f (kernelFlowsGradStep θ g η) < f θ := by
  let γ : ℝ → P := fun η ↦ θ - η • g
  have hγ : HasDerivAt γ (-g) 0 := by
    simpa [γ, Pi.sub_def] using
      (hasDerivAt_const (0 : ℝ) θ).sub ((hasDerivAt_id (0 : ℝ)).smul_const g)
  have hγ0 : γ 0 = θ := by simp [γ]
  have hcomp : HasDerivAt (f ∘ γ) (-(‖g‖ ^ 2)) 0 := by
    have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ P g) (γ 0) := by
      simpa only [hγ0] using hf.hasFDerivAt
    have hval : (InnerProductSpace.toDual ℝ P g) (-g) = -(‖g‖ ^ 2) := by
      simp [InnerProductSpace.toDual_apply_apply, inner_neg_right]
    simpa only [hval] using hf'.comp_hasDerivAt (0 : ℝ) hγ
  have hneg : -(‖g‖ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have htend : Tendsto (fun η : ℝ ↦ η⁻¹ • (f (γ η) - f (γ 0))) (𝓝[>] 0) (𝓝 (-(‖g‖ ^ 2))) := by
    simpa only [Function.comp_apply, zero_add] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
        (nhdsWithin_mono (0 : ℝ) fun η (hη : η ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hη)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η⁻¹ * (f (γ η) - f (γ 0)) < 0 := by
    simpa only [smul_eq_mul] using htend.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨η₀, hη₀_pos, hη₀⟩
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hdist : dist η (0 : ℝ) < η₀ := by
    simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt
  have hslope : η⁻¹ * (f (γ η) - f θ) < 0 := by simpa only [hγ0] using hη₀ hdist hη_pos
  have hmul := mul_neg_of_pos_of_neg hη_pos hslope
  rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
  exact sub_neg.mp hmul

end GradientDescentStep

/-! ## Section 5: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness at $\lambda = 0$ on $\mathrm{Fin}\,2$ with $K = I_2$, $x_\pi = \mathrm{id}$,
$y_\pi = (1, 1)$, and $\iota(0) = 0$, giving $\rho = 1/2 \in (0, 1)$. -/
theorem kernelFlowsRho_one_fin_two_witness :
    let K : Fin 2 → Fin 2 → ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let xPi : Fin 2 → Fin 2 := id
    let yPi : Fin 2 → ℝ := fun _ ↦ 1
    let ι : Fin 1 → Fin 2 := fun _ ↦ 0
    Matrix.PosSemidef K ∧
      (sampleGramMatrix K xPi).PosDef ∧
      Function.Injective ι ∧
      krrQuadForm K xPi 0 yPi = 2 ∧
      krrQuadForm K (xPi ∘ ι) 0 (yPi ∘ ι) = 1 ∧
      kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) 0 = 1 / 2 := by
  intro K xPi yPi ι
  have hGramPi : sampleGramMatrix K xPi = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [sampleGramMatrix_apply]; rfl
  have hGramBeta : sampleGramMatrix K (xPi ∘ ι) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; rw [sampleGramMatrix_apply]; rfl
  have hqPi : krrQuadForm K xPi 0 yPi = 2 := by
    simp only [krrQuadForm_def, regSampleGramMatrix_zero, hGramPi, inv_one,
      Matrix.one_mulVec, dotProduct, yPi, Fin.sum_univ_two]; norm_num
  have hqBeta : krrQuadForm K (xPi ∘ ι) 0 (yPi ∘ ι) = 1 := by
    simp only [krrQuadForm_def, regSampleGramMatrix_zero, hGramBeta, inv_one,
      Matrix.one_mulVec, dotProduct, yPi, Function.comp_apply, Fin.sum_univ_one]; norm_num
  refine ⟨Matrix.PosSemidef.one, hGramPi ▸ Matrix.PosDef.one,
    Function.injective_of_subsingleton ι, hqPi, hqBeta, ?_⟩
  rw [kernelFlowsRho_def, hqPi, hqBeta]; norm_num

/-- Non-vacuity witness at positive nugget $\lambda = 1$ on `EuclideanSpace ℝ (Fin 2)` with the
linear inner-product kernel $K(u, v) = \langle u, v \rangle$, orthonormal points $(e_0, e_1)$,
non-constant targets $y_\pi = (1, 2)$, and $\iota(0) = 0$, giving $\rho = 4/5 \in (0, 1)$. -/
theorem kernelFlowsRho_posNugget_euclidean_two_witness :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    let xPi : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let yPi : Fin 2 → ℝ := ![1, 2]
    let ι : Fin 1 → Fin 2 := fun _ ↦ 0
    Matrix.PosSemidef K ∧
      (regSampleGramMatrix K xPi 1).PosDef ∧
      Function.Injective ι ∧
      krrQuadForm K xPi 1 yPi = 5 / 2 ∧
      krrQuadForm K (xPi ∘ ι) 1 (yPi ∘ ι) = 1 / 2 ∧
      kernelFlowsRho K xPi yPi (xPi ∘ ι) (yPi ∘ ι) 1 = 4 / 5 := by
  intro K xPi yPi ι
  have hK : Matrix.PosSemidef K := by
    have hgram : K = Matrix.gram ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      ext u v; rfl
    exact hgram ▸ TauCeti.posSemidef_gram ℝ id
  have hGramPi : sampleGramMatrix K xPi = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sampleGramMatrix_apply, K, xPi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
  have hInvPi : (regSampleGramMatrix K xPi 1)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [regSampleGramMatrix_def, hGramPi, one_smul, ← two_smul ℝ]
    exact Matrix.inv_eq_right_inv (by simp [smul_smul])
  have hGramBeta : sampleGramMatrix K (xPi ∘ ι) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [sampleGramMatrix_apply, K, xPi, ι, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hInvBeta :
      (regSampleGramMatrix K (xPi ∘ ι) 1)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [regSampleGramMatrix_def, hGramBeta, one_smul, ← two_smul ℝ]
    exact Matrix.inv_eq_right_inv (by simp [smul_smul])
  have hqPi : krrQuadForm K xPi 1 yPi = 5 / 2 := by
    rw [krrQuadForm_def, hInvPi, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, yPi, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hqBeta : krrQuadForm K (xPi ∘ ι) 1 (yPi ∘ ι) = 1 / 2 := by
    rw [krrQuadForm_def, hInvBeta, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one, Function.comp_apply,
      yPi, ι, Matrix.cons_val_zero]; norm_num
  refine ⟨hK, posDef_regSampleGramMatrix hK xPi zero_lt_one, Function.injective_of_subsingleton ι,
    hqPi, hqBeta, ?_⟩
  rw [kernelFlowsRho_def, hqPi, hqBeta]; norm_num

end NonVacuityWitnesses

end

end Papers.arxiv_2111_13037
