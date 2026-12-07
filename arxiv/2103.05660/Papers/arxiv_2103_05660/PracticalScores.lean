module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.TwoStageIdentifiability
public import Papers.arxiv_2103_05660.SphereWeibull
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.PDF

/-!
# Practical Identifiability Scores and Linearized MSE Analysis

Formalization of the Smoothed Condition Number (SCN), the Practical Identifiability Score (PIS),
its exact Fréchet derivative, and its linearized MSE analysis (including counterexamples for
non-symmetric $S$ and heteroscedastic matrix entry inequalities) from Sections 3.3.2–3.3.4 and
Section 4.1 (REE) of Qiu, Xu, Soltanalizadeh, and Wu, *Identifiability Analysis of Linear
Ordinary Differential Equation Systems with a Single Trajectory* (`arXiv:2103.05660v1`).
(Two-stage matrix constructions, SIM1/SIM2, and linear-in-parameters systems are in
`Papers.arxiv_2103_05660.Simulations`.)

## Main declarations

- `smoothedCondNum`, `twoStageMatrixEst`, `relativeEstimationError`: SCN $\tau(Y, S)$, two-stage
  estimator $\hat{A}(Y) = (Y L Y^\top)(Y S Y^\top)^{-1}$, and REE
  $\|\hat{A} - A\|_F / \|A\|_F$.
- `quadPerturb`, `linearizedEstDeriv`, `linearizedEstDerivCLM`, `hasFDerivAt_twoStageMatrixEst`:
  exact Fréchet derivative $E \mapsto (\varepsilon_L - A \varepsilon_S) N$ of `twoStageMatrixEst`
  at an invertible noiseless matrix $X$.
- `pisCoreMatrix`, `pisScalarTerm`, `pisWeight`, `pisWeight_eq_vec_dotProduct`, `pisScore`:
  the PIS weight functional $W(X \mid A, S, L)$, its $\mathrm{vec}$-dot-product identity, and the
  sample score $w^*(Y \mid S, L)$.
- `integral_quadPerturb_mul_self`, `integral_quadPerturb_cross`, `integral_quadPerturb_quad`,
  `integral_frobeniusNorm_sq_linearizedEstDeriv_eq`,
  `integral_frobeniusNorm_sq_linearizedEstDeriv_le`, `pisWeight_nonneg`,
  `counterexample_pisWeight_nonsymmetric_S`, `counterexample_eq34_matrix_ineq`:
  exact homoscedastic linearized expectations, linearized MSE identity and heteroscedastic upper
  bound under `Sᵀ = S`, and counterexamples without symmetry or for matrix inequalities.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 3.3.2 & 3.3.3 (Eqs. (29), (32)): `twoStageMatrixEst`, `smoothedCondNum`.
- Section 3.3.4 (Eqs. (33)–(37)): `linearizedEstDeriv`,
  `hasFDerivAt_twoStageMatrixEst`, `integral_quadPerturb_mul_self`, `integral_quadPerturb_cross`,
  `integral_quadPerturb_quad`, `pisCoreMatrix`, `pisScalarTerm`, `pisWeight`,
  `pisWeight_eq_vec_dotProduct`, `integral_frobeniusNorm_sq_linearizedEstDeriv_eq`,
  `integral_frobeniusNorm_sq_linearizedEstDeriv_le`, `counterexample_pisWeight_nonsymmetric_S`,
  `counterexample_eq34_matrix_ineq`, `pisScore`.
- Section 4.1 (Eq. (38)): `relativeEstimationError`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Smoothed condition number, two-stage estimator, and relative estimation error -/

section BasicScores

/-- Smoothed Condition Number (SCN) $\tau(Y, S) = \kappa(Y S Y^\top)$. -/
def smoothedCondNum {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobeniusCondNum (Y * S * Yᵀ)

/-- Definitional unfolding of `smoothedCondNum`. -/
theorem smoothedCondNum_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    smoothedCondNum Y S = frobeniusCondNum (Y * S * Yᵀ) := by rfl

/-- The smoothed condition number is nonnegative. -/
theorem smoothedCondNum_nonneg {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ smoothedCondNum Y S :=
  frobeniusCondNum_nonneg _

/-- General matrix form of the two-stage estimator $\hat{A}(Y) = (Y L Y^\top)(Y S Y^\top)^{-1}$.
-/
def twoStageMatrixEst {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Y * L * Yᵀ) * (Y * S * Yᵀ)⁻¹

/-- Definitional unfolding of `twoStageMatrixEst`. -/
theorem twoStageMatrixEst_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    twoStageMatrixEst Y S L = (Y * L * Yᵀ) * (Y * S * Yᵀ)⁻¹ := by rfl

/-- Relative Estimation Error (REE) $\|\hat{A} - A\|_F / \|A\|_F$. -/
def relativeEstimationError {d : ℕ} (Ahat A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  frobeniusNorm (Ahat - A) / frobeniusNorm A

/-- Definitional unfolding of `relativeEstimationError`. -/
theorem relativeEstimationError_def {d : ℕ} (Ahat A : Matrix (Fin d) (Fin d) ℝ) :
    relativeEstimationError Ahat A = frobeniusNorm (Ahat - A) / frobeniusNorm A := by rfl

/-- Relative estimation error is nonnegative. -/
theorem relativeEstimationError_nonneg {d : ℕ} (Ahat A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ relativeEstimationError Ahat A :=
  div_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)

/-- Exact recovery yields zero relative estimation error. -/
@[simp] theorem relativeEstimationError_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    relativeEstimationError A A = 0 := by simp [relativeEstimationError_def]

end BasicScores

/-! ### 2. Exact Fréchet derivative of the two-stage matrix estimator -/

section Linearization

/-- First-order quadratic perturbation $\varepsilon_M = E M X^\top + X M E^\top$ of
$Z \mapsto Z M Z^\top$ at $X$ in direction $E$. -/
def quadPerturb {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  E * M * Xᵀ + X * M * Eᵀ

/-- Definitional unfolding of `quadPerturb`. -/
theorem quadPerturb_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    quadPerturb X M E = E * M * Xᵀ + X * M * Eᵀ := by rfl

/-- Transposing `quadPerturb X M E` transposes the inner weight matrix `M`. -/
@[simp] theorem quadPerturb_transpose {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin d) (Fin n) ℝ) :
    (quadPerturb X M E)ᵀ = quadPerturb X Mᵀ E := by
  simp only [quadPerturb_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  exact add_comm _ _

/-- First-order linearized perturbation
$(\varepsilon_L - A \varepsilon_S)(X S X^\top)^{-1}$ of `twoStageMatrixEst`. -/
def linearizedEstDeriv {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((E * L * Xᵀ + X * L * Eᵀ) - A * (E * S * Xᵀ + X * S * Eᵀ)) * (X * S * Xᵀ)⁻¹

/-- Definitional unfolding of `linearizedEstDeriv`. -/
theorem linearizedEstDeriv_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    linearizedEstDeriv X A S L E =
      ((E * L * Xᵀ + X * L * Eᵀ) - A * (E * S * Xᵀ + X * S * Eᵀ)) * (X * S * Xᵀ)⁻¹ := by rfl

/-- Expression of `linearizedEstDeriv` in terms of `quadPerturb`. -/
theorem linearizedEstDeriv_eq_quadPerturb {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    linearizedEstDeriv X A S L E =
      (quadPerturb X L E - A * quadPerturb X S E) * (X * S * Xᵀ)⁻¹ := by rfl

/-- Additivity of `linearizedEstDeriv` in the perturbation `E`. -/
theorem linearizedEstDeriv_add {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (E₁ E₂ : Matrix (Fin d) (Fin n) ℝ) :
    linearizedEstDeriv X A S L (E₁ + E₂) =
      linearizedEstDeriv X A S L E₁ + linearizedEstDeriv X A S L E₂ := by
  simp only [linearizedEstDeriv_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul]
  abel

/-- Scalar homogeneity of `linearizedEstDeriv` in the perturbation `E`. -/
theorem linearizedEstDeriv_smul {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (E : Matrix (Fin d) (Fin n) ℝ) :
    linearizedEstDeriv X A S L (c • E) = c • linearizedEstDeriv X A S L E := by
  simp only [linearizedEstDeriv_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, ← smul_sub]

/-- Continuous linear map packaging `linearizedEstDeriv X A S L`. -/
def linearizedEstDerivCLM {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := linearizedEstDeriv X A S L
      map_add' := linearizedEstDeriv_add X A S L
      map_smul' := linearizedEstDeriv_smul X A S L }

/-- Evaluation of `linearizedEstDerivCLM`. -/
@[simp, grind =] theorem linearizedEstDerivCLM_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin d) (Fin n) ℝ) :
    linearizedEstDerivCLM X A S L E = linearizedEstDeriv X A S L E := by rfl

private lemma isBoundedBilinearMap_quad {d n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦ p.1 * M * p.2ᵀ) where
  add_left U₁ U₂ V := by simp [Matrix.add_mul]
  smul_left c U V := by simp [Matrix.smul_mul]
  add_right U V₁ V₂ := by simp [Matrix.transpose_add, Matrix.mul_add]
  smul_right c U V := by simp [Matrix.transpose_smul, Matrix.mul_smul]
  bound := ⟨‖M‖ + 1, by positivity, fun U V ↦ by
    have h1 : ‖U * M * Vᵀ‖ ≤ ‖U‖ * ‖M‖ * ‖V‖ := by
      calc
        ‖U * M * Vᵀ‖ ≤ ‖U * M‖ * ‖Vᵀ‖ := Matrix.frobenius_norm_mul (U * M) Vᵀ
        _ = ‖U * M‖ * ‖V‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ (‖U‖ * ‖M‖) * ‖V‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul U M) (norm_nonneg V)
    have hU : 0 ≤ ‖U‖ := norm_nonneg U
    have hV : 0 ≤ ‖V‖ := norm_nonneg V
    nlinarith⟩

private lemma hasFDerivAt_quad {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ Z * M * Zᵀ)
      (LinearMap.toContinuousLinearMap
        ({ toFun := quadPerturb X M
           map_add' := fun E₁ E₂ ↦ by
             simp only [quadPerturb_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
             abel
           map_smul' := fun c E ↦ by
             simp only [quadPerturb_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
               ← smul_add, RingHom.id_apply] } :
          Matrix (Fin d) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)) X := by
  have hdiag : HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ (Z, Z))
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_id X)
  have hcomp := HasFDerivAt.comp (f := fun Z : Matrix (Fin d) (Fin n) ℝ ↦ (Z, Z)) X
    ((isBoundedBilinearMap_quad (d := d) M).hasFDerivAt (X, X)) hdiag
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro E
  change X * M * Eᵀ + E * M * Xᵀ = quadPerturb X M E
  rw [quadPerturb_def, add_comm]

/-- Exact Fréchet derivative of `twoStageMatrixEst`: when `X * S * Xᵀ` is invertible and
`A = twoStageMatrixEst X S L`, the map $Z \mapsto (Z L Z^\top)(Z S Z^\top)^{-1}$ has Fréchet
derivative `linearizedEstDerivCLM X A S L` at `X`. -/
theorem hasFDerivAt_twoStageMatrixEst {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ)
    (hUnit : IsUnit (X * S * Xᵀ)) (hA : A = twoStageMatrixEst X S L) :
    HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ twoStageMatrixEst Z S L)
      (linearizedEstDerivCLM X A S L) X := by
  have hgL := hasFDerivAt_quad X L
  have hgS := hasFDerivAt_quad X S
  have hinv : HasFDerivAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ)
        (X * S * Xᵀ)⁻¹ (X * S * Xᵀ)⁻¹) (X * S * Xᵀ) := by
    obtain ⟨u, hu⟩ := hUnit
    have hinv_eq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
        Ring.inverse := funext Matrix.nonsing_inv_eq_ringInverse
    rw [hinv_eq, ← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcompInv : HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ (Z * S * Zᵀ)⁻¹) _ X :=
    hinv.comp X hgS
  have hmul := hgL.mul' hcompInv
  have hfun : (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ twoStageMatrixEst Z S L) =
      (fun Z ↦ (Z * L * Zᵀ) * (Z * S * Zᵀ)⁻¹) := funext fun _ ↦ twoStageMatrixEst_def _ _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro E
  change (X * L * Xᵀ) * -((X * S * Xᵀ)⁻¹ * quadPerturb X S E * (X * S * Xᵀ)⁻¹) +
      quadPerturb X L E * (X * S * Xᵀ)⁻¹ =
    linearizedEstDeriv X A S L E
  rw [linearizedEstDeriv_eq_quadPerturb, hA, twoStageMatrixEst_def, sub_mul, mul_neg]
  simp only [Matrix.mul_assoc]
  abel

end Linearization

/-! ### 3. Linearized noise expectations and Practical Identifiability Score (PIS) -/

section PISAndExpectations

private local instance instContinuousENormMatrixPractical {m k : ℕ} :
    ContinuousENorm (Matrix (Fin m) (Fin k) ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix (Fin m) (Fin k) ℝ)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix (Fin m) (Fin k) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

/-- The 9-term core matrix appearing inside the PIS weight $W(X \mid A, S, L)$. -/
def pisCoreMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  X * L ^ 2 * Xᵀ + (d : ℝ) • (X * Lᵀ * L * Xᵀ) + X * (Lᵀ) ^ 2 * Xᵀ -
    (2 : ℝ) • (A * X * S * L * Xᵀ) - (2 * A.trace) • (X * Sᵀ * L * Xᵀ) -
    (2 : ℝ) • (X * Sᵀ * Lᵀ * Xᵀ * A) + Aᵀ * A * X * S ^ 2 * Xᵀ +
    (Aᵀ * A).trace • (X * Sᵀ * S * Xᵀ) + X * (Sᵀ) ^ 2 * Xᵀ * Aᵀ * A

/-- Definitional unfolding of `pisCoreMatrix`. -/
theorem pisCoreMatrix_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    pisCoreMatrix X A S L =
      X * L ^ 2 * Xᵀ + (d : ℝ) • (X * Lᵀ * L * Xᵀ) + X * (Lᵀ) ^ 2 * Xᵀ -
        (2 : ℝ) • (A * X * S * L * Xᵀ) - (2 * A.trace) • (X * Sᵀ * L * Xᵀ) -
        (2 : ℝ) • (X * Sᵀ * Lᵀ * Xᵀ * A) + Aᵀ * A * X * S ^ 2 * Xᵀ +
        (Aᵀ * A).trace • (X * Sᵀ * S * Xᵀ) + X * (Sᵀ) ^ 2 * Xᵀ * Aᵀ * A := by rfl

/-- Scalar trace coefficient $\mathrm{tr}(L^\top X^\top X L - 2 S^\top X^\top A^\top X L +
S^\top X^\top A^\top A X S)$ in the PIS weight $W(X \mid A, S, L)$. -/
def pisScalarTerm {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Lᵀ * Xᵀ * X * L - (2 : ℝ) • (Sᵀ * Xᵀ * Aᵀ * X * L) + Sᵀ * Xᵀ * Aᵀ * A * X * S).trace

/-- Definitional unfolding of `pisScalarTerm`. -/
theorem pisScalarTerm_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    pisScalarTerm X A S L =
      (Lᵀ * Xᵀ * X * L - (2 : ℝ) • (Sᵀ * Xᵀ * Aᵀ * X * L) +
        Sᵀ * Xᵀ * Aᵀ * A * X * S).trace := by rfl

/-- The PIS weight functional $W(X \mid A, S, L) =
\mathrm{tr}(N^2 (M_{\mathrm{core}} + c_{\mathrm{scal}} I_d))$ with $N = (X S X^\top)^{-1}$. -/
def pisWeight {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let N := (X * S * Xᵀ)⁻¹
  (N ^ 2 * (pisCoreMatrix X A S L + pisScalarTerm X A S L • (1 : Matrix (Fin d) (Fin d) ℝ))).trace

/-- Definitional unfolding of `pisWeight`. -/
theorem pisWeight_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    pisWeight X A S L =
      ((X * S * Xᵀ)⁻¹ ^ 2 *
        (pisCoreMatrix X A S L + pisScalarTerm X A S L • (1 : Matrix (Fin d) (Fin d) ℝ))).trace :=
  by rfl

/-- Vectorized dot-product identity for `pisWeight`:
$W(X \mid A, S, L) = \mathrm{vec}((X S^\top X^\top)^{-2})^\top \mathrm{vec}(M_{\mathrm{core}}) +
c_{\mathrm{scal}} \mathrm{tr}(N^2)$. -/
theorem pisWeight_eq_vec_dotProduct {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) :
    pisWeight X A S L =
      ((X * Sᵀ * Xᵀ)⁻¹ ^ 2).vec ⬝ᵥ (pisCoreMatrix X A S L).vec +
        pisScalarTerm X A S L * ((X * S * Xᵀ)⁻¹ ^ 2).trace := by
  have htr : ((X * Sᵀ * Xᵀ)⁻¹ ^ 2)ᵀ = (X * S * Xᵀ)⁻¹ ^ 2 := by
    have h1 : (X * Sᵀ * Xᵀ)ᵀ = X * S * Xᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [sq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, ← sq]
  rw [Matrix.vec_dotProduct_vec, htr, pisWeight_def, mul_add, Matrix.trace_add,
    mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- The sample Practical Identifiability Score (PIS) $w^*(Y \mid S, L) =
W(Y \mid \hat{A}(Y), S, L)$. -/
def pisScore {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  pisWeight Y (twoStageMatrixEst Y S L) S L

/-- Definitional unfolding of `pisScore`. -/
theorem pisScore_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) :
    pisScore Y S L = pisWeight Y (twoStageMatrixEst Y S L) S L := by rfl

private lemma matrix_eq_sum_single_practical {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin k, M i j • Matrix.single i j (1 : ℝ) := by
  ext r c
  rw [Matrix.sum_apply, Finset.sum_eq_single r
    (fun i _ hi ↦ by rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun hr ↦ absurd (Finset.mem_univ r) hr),
    Matrix.sum_apply, Finset.sum_eq_single c
      (fun j _ hj ↦ by simp [hj]) (fun hc ↦ absurd (Finset.mem_univ c) hc)]
  simp

private lemma integrable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m k : ℕ} {F : Ω → Matrix (Fin m) (Fin k) ℝ}
    (h : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ := by
  have hsum : F = fun ω ↦ ∑ i : Fin m, ∑ j : Fin k, F ω i j • Matrix.single i j (1 : ℝ) :=
    funext fun ω ↦ matrix_eq_sum_single_practical (F ω)
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma integrable_pair_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (i i' : Fin d) (j j' : Fin n) : Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ := by
  by_cases h : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa [sq] using hsq_int i j
  · exact hmix_int i j i' j' h

private def mulLeftRightCLM {l m k p : ℕ} (L : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin k) (Fin p) ℝ) :
    Matrix (Fin m) (Fin k) ℝ →L[ℝ] Matrix (Fin l) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ L * M * R
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }

private lemma integral_left_right_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l m k p : ℕ} (L : Matrix (Fin l) (Fin m) ℝ) (R : Matrix (Fin k) (Fin p) ℝ)
    {F : Ω → Matrix (Fin m) (Fin k) ℝ} (hF : Integrable F μ) :
    (∫ ω, L * F ω * R ∂μ) = L * (∫ ω, F ω ∂μ) * R :=
  (mulLeftRightCLM L R).integral_comp_comm hF

private lemma integrable_left_right_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l m k p : ℕ} (L : Matrix (Fin l) (Fin m) ℝ) (R : Matrix (Fin k) (Fin p) ℝ)
    {F : Ω → Matrix (Fin m) (Fin k) ℝ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ L * F ω * R) μ :=
  (mulLeftRightCLM L R).integrable_comp hF

private lemma integral_transpose_mul_matrix_mul_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (ε ω)ᵀ * C * ε ω ∂μ) = (σ ^ 2 * C.trace) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h := integral_mul_matrix_mul_transpose_of_uncorrelated (ε := fun ω ↦ (ε ω)ᵀ) (σ := σ)
    (fun j i ↦ hsq_int i j) (fun j i ↦ hsq i j)
    (fun j i j' i' hne ↦ hmix_int i j i' j' fun heq ↦
      hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1))
    (fun j i j' i' hne ↦ hmix i j i' j' fun heq ↦
      hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)) C
  simpa only [Matrix.transpose_transpose] using h

private lemma integral_transpose_mul_matrix_mul_transpose_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    (∫ ω, (ε ω)ᵀ * M * (ε ω)ᵀ ∂μ) = (σ ^ 2) • Mᵀ :=
  integral_mul_matrix_mul_of_uncorrelated (ε := fun ω ↦ (ε ω)ᵀ) (σ := σ)
    (fun j i ↦ hsq_int i j) (fun j i ↦ hsq i j)
    (fun j i j' i' hne ↦ hmix_int i j i' j' fun heq ↦
      hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1))
    (fun j i j' i' hne ↦ hmix i j i' j' fun heq ↦
      hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)) M

private lemma integrable_quad_matrix_terms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {ε : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ) :
    (∀ P : Matrix (Fin n) (Fin d) ℝ, Integrable (fun ω ↦ ε ω * P * ε ω) μ) ∧
    (∀ B : Matrix (Fin n) (Fin n) ℝ, Integrable (fun ω ↦ ε ω * B * (ε ω)ᵀ) μ) ∧
    (∀ C : Matrix (Fin d) (Fin d) ℝ, Integrable (fun ω ↦ (ε ω)ᵀ * C * ε ω) μ) ∧
    (∀ M : Matrix (Fin d) (Fin n) ℝ, Integrable (fun ω ↦ (ε ω)ᵀ * M * (ε ω)ᵀ) μ) := by
  refine ⟨fun P ↦ integrable_matrix_of_entries fun i j ↦ ?_,
    fun B ↦ integrable_matrix_of_entries fun i j ↦ ?_,
    fun C ↦ integrable_matrix_of_entries fun i j ↦ ?_,
    fun M ↦ integrable_matrix_of_entries fun i j ↦ ?_⟩
  · have h : (fun ω ↦ (ε ω * P * ε ω) i j) =
        fun ω ↦ ∑ l : Fin n, ∑ k : Fin d, P l k * (ε ω i l * ε ω k j) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_pair_entry hsq_int hmix_int i k l j).const_mul (P l k)
  · have h : (fun ω ↦ (ε ω * B * (ε ω)ᵀ) i j) =
        fun ω ↦ ∑ l : Fin n, ∑ k : Fin n, B l k * (ε ω i l * ε ω j k) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_pair_entry hsq_int hmix_int i j l k).const_mul (B l k)
  · have h : (fun ω ↦ ((ε ω)ᵀ * C * ε ω) i j) =
        fun ω ↦ ∑ l : Fin d, ∑ k : Fin d, C l k * (ε ω l i * ε ω k j) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_pair_entry hsq_int hmix_int l k i j).const_mul (C l k)
  · have h : (fun ω ↦ ((ε ω)ᵀ * M * (ε ω)ᵀ) i j) =
        fun ω ↦ ∑ l : Fin d, ∑ k : Fin n, M l k * (ε ω l i * ε ω j k) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_pair_entry hsq_int hmix_int l j i k).const_mul (M l k)

private lemma integrable_add_matrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m k : ℕ}
    {f g : Ω → Matrix (Fin m) (Fin k) ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ :=
  (hf.sub hg.neg).congr (Filter.Eventually.of_forall fun ω ↦ sub_neg_eq_add (f ω) (g ω))

private lemma quadPerturb_bilinear_expand {d n : ℕ} (X E : Matrix (Fin d) (Fin n) ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    (quadPerturb X M₁ E)ᵀ * C * quadPerturb X M₂ E =
      ((1 : Matrix (Fin d) (Fin d) ℝ) * (E * (M₁ᵀ * Xᵀ * C) * E) * (M₂ * Xᵀ) +
        (X * M₁ᵀ) * (Eᵀ * C * E) * (M₂ * Xᵀ)) +
      (E * (M₁ᵀ * Xᵀ * C * X * M₂) * Eᵀ +
        (X * M₁ᵀ) * (Eᵀ * (C * X * M₂) * Eᵀ) * (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [quadPerturb_transpose]
  simp only [quadPerturb_def, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]

private lemma integrable_quadPerturb_bilinear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {ε : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (X : Matrix (Fin d) (Fin n) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω ↦ (quadPerturb X M₁ (ε ω))ᵀ * C * quadPerturb X M₂ (ε ω)) μ := by
  obtain ⟨hI1, hI2, hI3, hI4⟩ := integrable_quad_matrix_terms hsq_int hmix_int
  simp_rw [quadPerturb_bilinear_expand]
  exact integrable_add_matrix
    (integrable_add_matrix (integrable_left_right_mul 1 (M₂ * Xᵀ) (hI1 _))
      (integrable_left_right_mul (X * M₁ᵀ) (M₂ * Xᵀ) (hI3 C)))
    (integrable_add_matrix (hI2 _) (integrable_left_right_mul (X * M₁ᵀ) 1 (hI4 _)))

/-- Master homoscedastic bilinear expectation for `quadPerturb`:
$\mathbb{E}[\varepsilon_{M_1}^\top C \varepsilon_{M_2}] =
\sigma^2 (C^\top X M_1 M_2 X^\top + \mathrm{tr}(C) X M_1^\top M_2 X^\top +
\mathrm{tr}(M_1^\top X^\top C X M_2) I_d + X M_1^\top M_2^\top X^\top C^\top)$. -/
theorem integral_quadPerturb_bilinear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, (quadPerturb X M₁ (ε ω))ᵀ * C * quadPerturb X M₂ (ε ω) ∂μ) =
      σ ^ 2 • (Cᵀ * X * M₁ * M₂ * Xᵀ + C.trace • (X * M₁ᵀ * M₂ * Xᵀ) +
        (M₁ᵀ * Xᵀ * C * X * M₂).trace • (1 : Matrix (Fin d) (Fin d) ℝ) +
        X * M₁ᵀ * M₂ᵀ * Xᵀ * Cᵀ) := by
  obtain ⟨hI1, hI2, hI3, hI4⟩ := integrable_quad_matrix_terms hsq_int hmix_int
  let T1 := fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) * (ε ω * (M₁ᵀ * Xᵀ * C) * ε ω) * (M₂ * Xᵀ)
  let T2 := fun ω ↦ (X * M₁ᵀ) * ((ε ω)ᵀ * C * ε ω) * (M₂ * Xᵀ)
  let T3 := fun ω ↦ ε ω * (M₁ᵀ * Xᵀ * C * X * M₂) * (ε ω)ᵀ
  let T4 := fun ω ↦ (X * M₁ᵀ) * ((ε ω)ᵀ * (C * X * M₂) * (ε ω)ᵀ) * (1 : Matrix (Fin d) (Fin d) ℝ)
  have hT1 : Integrable T1 μ := integrable_left_right_mul 1 (M₂ * Xᵀ) (hI1 _)
  have hT2 : Integrable T2 μ := integrable_left_right_mul (X * M₁ᵀ) (M₂ * Xᵀ) (hI3 C)
  have hT3 : Integrable T3 μ := hI2 _
  have hT4 : Integrable T4 μ := integrable_left_right_mul (X * M₁ᵀ) 1 (hI4 _)
  have h1 : ∫ ω, T1 ω ∂μ = σ ^ 2 • (Cᵀ * X * M₁ * M₂ * Xᵀ) := by
    rw [integral_left_right_mul 1 (M₂ * Xᵀ) (hI1 _),
      integral_mul_matrix_mul_of_uncorrelated hsq_int hsq hmix_int hmix]
    simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.smul_mul]
  have h2 : ∫ ω, T2 ω ∂μ = (σ ^ 2 * C.trace) • (X * M₁ᵀ * M₂ * Xᵀ) := by
    rw [integral_left_right_mul (X * M₁ᵀ) (M₂ * Xᵀ) (hI3 C),
      integral_transpose_mul_matrix_mul_of_uncorrelated hsq_int hsq hmix_int hmix]
    simp [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : ∫ ω, T3 ω ∂μ = (σ ^ 2 * (M₁ᵀ * Xᵀ * C * X * M₂).trace) • 1 :=
    integral_mul_matrix_mul_transpose_of_uncorrelated hsq_int hsq hmix_int hmix _
  have h4 : ∫ ω, T4 ω ∂μ = σ ^ 2 • (X * M₁ᵀ * M₂ᵀ * Xᵀ * Cᵀ) := by
    rw [integral_left_right_mul (X * M₁ᵀ) 1 (hI4 _),
      integral_transpose_mul_matrix_mul_transpose_of_uncorrelated hsq_int hsq hmix_int hmix]
    simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_smul]
  simp_rw [quadPerturb_bilinear_expand]
  change (∫ ω, (T1 ω + T2 ω) + (T3 ω + T4 ω) ∂μ) = _
  rw [integral_add (integrable_add_matrix hT1 hT2) (integrable_add_matrix hT3 hT4),
    integral_add hT1 hT2, integral_add hT3 hT4, h1, h2, h3, h4]
  simp only [smul_add, smul_smul]; abel

/-- Exact homoscedastic expectation of $\varepsilon_L^\top \varepsilon_L$. -/
theorem integral_quadPerturb_mul_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, (quadPerturb X L (ε ω))ᵀ * quadPerturb X L (ε ω) ∂μ) =
      σ ^ 2 • (X * L ^ 2 * Xᵀ + (Lᵀ * Xᵀ * X * L).trace • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (d : ℝ) • (X * Lᵀ * L * Xᵀ) + X * (Lᵀ) ^ 2 * Xᵀ) := by
  have h := integral_quadPerturb_bilinear hsq_int hsq hmix_int hmix X 1 L L
  simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one,
    Fintype.card_fin] at h
  rw [h]
  congr 1
  simp only [sq, Matrix.mul_assoc]
  abel

/-- Exact homoscedastic expectation of $\varepsilon_S^\top A^\top \varepsilon_L$. -/
theorem integral_quadPerturb_cross {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, (quadPerturb X S (ε ω))ᵀ * Aᵀ * quadPerturb X L (ε ω) ∂μ) =
      σ ^ 2 • (A * X * S * L * Xᵀ + A.trace • (X * Sᵀ * L * Xᵀ) +
        (Sᵀ * Xᵀ * Aᵀ * X * L).trace • (1 : Matrix (Fin d) (Fin d) ℝ) +
        X * Sᵀ * Lᵀ * Xᵀ * A) := by
  simpa only [Matrix.transpose_transpose, Matrix.trace_transpose] using
    integral_quadPerturb_bilinear hsq_int hsq hmix_int hmix X Aᵀ S L

/-- Exact homoscedastic expectation of $\varepsilon_S^\top A^\top A \varepsilon_S$. -/
theorem integral_quadPerturb_quad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, (quadPerturb X S (ε ω))ᵀ * (Aᵀ * A) * quadPerturb X S (ε ω) ∂μ) =
      σ ^ 2 • (Aᵀ * A * X * S ^ 2 * Xᵀ + (Aᵀ * A).trace • (X * Sᵀ * S * Xᵀ) +
        (Sᵀ * Xᵀ * Aᵀ * A * X * S).trace • (1 : Matrix (Fin d) (Fin d) ℝ) +
        X * (Sᵀ) ^ 2 * Xᵀ * Aᵀ * A) := by
  have h := integral_quadPerturb_bilinear hsq_int hsq hmix_int hmix X (Aᵀ * A) S S
  have hAtA : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
  rw [hAtA] at h
  rw [h]
  congr 1
  simp only [sq, Matrix.mul_assoc]

/-- Exact homoscedastic linearized MSE identity: when $S^\top = S$ and $\varepsilon$ has
uncorrelated entries with $\mathbb{E}[\varepsilon_{ij}^2] = \sigma^2$,
$\mathbb{E}[\|(\varepsilon_L - A \varepsilon_S) N\|_F^2] = \sigma^2 W(X \mid A, S, L)$. -/
theorem integral_frobeniusNorm_sq_linearizedEstDeriv_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    (∫ ω, frobeniusNorm (linearizedEstDeriv X A S L (ε ω)) ^ 2 ∂μ) =
      σ ^ 2 * pisWeight X A S L := by
  let N : Matrix (Fin d) (Fin d) ℝ := (X * S * Xᵀ)⁻¹
  have hNT : Nᵀ = N := by
    dsimp only [N]
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS, Matrix.mul_assoc]
  have hN2T : (N ^ 2)ᵀ = N ^ 2 := by rw [sq, Matrix.transpose_mul, hNT, ← sq]
  let Q₁ := fun ω ↦ (quadPerturb X L (ε ω))ᵀ * quadPerturb X L (ε ω)
  let Q₂ := fun ω ↦ (quadPerturb X S (ε ω))ᵀ * Aᵀ * quadPerturb X L (ε ω)
  let Q₃ := fun ω ↦ (quadPerturb X S (ε ω))ᵀ * (Aᵀ * A) * quadPerturb X S (ε ω)
  have hpt (ω : Ω) :
      frobeniusNorm (linearizedEstDeriv X A S L (ε ω)) ^ 2 =
        (N ^ 2 * (Q₁ ω - (2 : ℝ) • Q₂ ω + Q₃ ω)).trace := by
    rw [frobeniusNorm_sq_eq_trace, linearizedEstDeriv_eq_quadPerturb]
    set P := quadPerturb X L (ε ω) - A * quadPerturb X S (ε ω)
    have hstep1 : ((P * N)ᵀ * (P * N)).trace = (N ^ 2 * (Pᵀ * P)).trace := by
      rw [Matrix.transpose_mul, hNT, Matrix.mul_assoc N, ← Matrix.mul_assoc Pᵀ,
        ← Matrix.mul_assoc N (Pᵀ * P), Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← sq]
    rw [hstep1]
    have hPP : Pᵀ * P =
        Q₁ ω - Q₂ ω - (quadPerturb X L (ε ω))ᵀ * A * quadPerturb X S (ε ω) + Q₃ ω := by
      simp only [P, Q₁, Q₂, Q₃, Matrix.transpose_sub, Matrix.transpose_mul, sub_mul, mul_sub,
        Matrix.mul_assoc]; abel
    have hcross : (N ^ 2 * ((quadPerturb X L (ε ω))ᵀ * A * quadPerturb X S (ε ω))).trace =
        (N ^ 2 * Q₂ ω).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hN2T, Matrix.trace_mul_comm]
      congr 1; simp [Q₂, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hPP]
    simp only [mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub, hcross, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul]
    ring
  simp_rw [hpt]
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (N ^ 2 * M).trace
        map_add' := fun M₁ M₂ ↦ by rw [mul_add, Matrix.trace_add]
        map_smul' := fun c M ↦ by simp [Matrix.trace_smul] }
  have hIQ₁ : Integrable Q₁ μ := by
    simpa only [Q₁, Matrix.mul_one] using
      integrable_quadPerturb_bilinear hsq_int hmix_int X 1 L L
  have hIQ₂ : Integrable Q₂ μ := integrable_quadPerturb_bilinear hsq_int hmix_int X Aᵀ S L
  have hIQ₃ : Integrable Q₃ μ := integrable_quadPerturb_bilinear hsq_int hmix_int X (Aᵀ * A) S S
  have hIQ₂' : Integrable (fun ω ↦ (2 : ℝ) • Q₂ ω) μ := hIQ₂.smul (2 : ℝ)
  have hQ12 : Integrable (fun ω ↦ Q₁ ω - (2 : ℝ) • Q₂ ω) μ := hIQ₁.sub hIQ₂'
  have hcomm := trCLM.integral_comp_comm (integrable_add_matrix hQ12 hIQ₃)
  calc
    (∫ ω, (N ^ 2 * (Q₁ ω - (2 : ℝ) • Q₂ ω + Q₃ ω)).trace ∂μ)
      = trCLM (∫ ω, Q₁ ω - (2 : ℝ) • Q₂ ω + Q₃ ω ∂μ) := hcomm
    _ = (N ^ 2 * ((∫ ω, Q₁ ω ∂μ) - (2 : ℝ) • (∫ ω, Q₂ ω ∂μ) + (∫ ω, Q₃ ω ∂μ))).trace := by
      rw [integral_add hQ12 hIQ₃, integral_sub hIQ₁ hIQ₂', integral_smul]
      rfl
    _ = σ ^ 2 * pisWeight X A S L := by
      rw [integral_quadPerturb_mul_self hsq_int hsq hmix_int hmix X L,
        integral_quadPerturb_cross hsq_int hsq hmix_int hmix X A S L,
        integral_quadPerturb_quad hsq_int hsq hmix_int hmix X A S]
      have hcomb :
          σ ^ 2 • (X * L ^ 2 * Xᵀ + (Lᵀ * Xᵀ * X * L).trace • 1 + (d : ℝ) • (X * Lᵀ * L * Xᵀ) +
              X * (Lᵀ) ^ 2 * Xᵀ) -
            (2 : ℝ) • (σ ^ 2 • (A * X * S * L * Xᵀ + A.trace • (X * Sᵀ * L * Xᵀ) +
              (Sᵀ * Xᵀ * Aᵀ * X * L).trace • 1 + X * Sᵀ * Lᵀ * Xᵀ * A)) +
            σ ^ 2 • (Aᵀ * A * X * S ^ 2 * Xᵀ + (Aᵀ * A).trace • (X * Sᵀ * S * Xᵀ) +
              (Sᵀ * Xᵀ * Aᵀ * A * X * S).trace • 1 + X * (Sᵀ) ^ 2 * Xᵀ * Aᵀ * A) =
          σ ^ 2 • (pisCoreMatrix X A S L + pisScalarTerm X A S L • 1) := by
        rw [pisCoreMatrix_def, pisScalarTerm_def, Matrix.trace_add, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul, add_smul, sub_smul, smul_comm (2 : ℝ) (σ ^ 2),
          ← smul_sub, ← smul_add]
        congr 1; simp only [smul_add, smul_smul]; abel
      rw [hcomb, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, pisWeight_def]

private lemma integral_frobeniusNorm_sq_linearizedEstDeriv_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, frobeniusNorm (linearizedEstDeriv X A S L (ε ω)) ^ 2 ∂μ) =
      ∑ i : Fin d, ∑ j : Fin n,
        (∫ ω, (ε ω i j) ^ 2 ∂μ) *
          frobeniusNorm (linearizedEstDeriv X A S L (Matrix.single i j 1)) ^ 2 := by
  let Φ := linearizedEstDerivCLM X A S L
  have hdecomp (E : Matrix (Fin d) (Fin n) ℝ) :
      Φ E = ∑ p : Fin d × Fin n, E p.1 p.2 • Φ (Matrix.single p.1 p.2 1) := by
    have hE : E = ∑ p : Fin d × Fin n, E p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
      rw [Fintype.sum_prod_type]; exact matrix_eq_sum_single_practical E
    conv_lhs => rw [hE]
    simp only [map_sum, map_smul]
  let c (p q : Fin d × Fin n) : ℝ :=
    ∑ r : Fin d, ∑ s : Fin d, Φ (Matrix.single p.1 p.2 1) r s * Φ (Matrix.single q.1 q.2 1) r s
  have hpt (ω : Ω) :
      frobeniusNorm (linearizedEstDeriv X A S L (ε ω)) ^ 2 =
        ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, c p q * (ε ω p.1 p.2 * ε ω q.1 q.2) := by
    change frobeniusNorm (Φ (ε ω)) ^ 2 = _
    rw [frobeniusNorm_sq, hdecomp (ε ω)]
    let g (r s : Fin d) (p q : Fin d × Fin n) : ℝ :=
      (Φ (Matrix.single p.1 p.2 1) r s * Φ (Matrix.single q.1 q.2 1) r s) *
        (ε ω p.1 p.2 * ε ω q.1 q.2)
    have hinner (r s : Fin d) :
        ((∑ p : Fin d × Fin n, ε ω p.1 p.2 • Φ (Matrix.single p.1 p.2 1)) r s) ^ 2 =
          ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, g r s p q := by
      rw [Matrix.sum_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [g, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hinner]
    calc
      ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, g r s p q
        = ∑ r : Fin d, ∑ p : Fin d × Fin n, ∑ s : Fin d, ∑ q : Fin d × Fin n, g r s p q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin d × Fin n, ∑ r : Fin d, ∑ s : Fin d, ∑ q : Fin d × Fin n, g r s p q :=
          Finset.sum_comm
      _ = ∑ p : Fin d × Fin n, ∑ r : Fin d, ∑ q : Fin d × Fin n, ∑ s : Fin d, g r s p q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, ∑ r : Fin d, ∑ s : Fin d, g r s p q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, c p q * (ε ω p.1 p.2 * ε ω q.1 q.2) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            simp only [c, g, Finset.sum_mul]
  have hint_pq (p q : Fin d × Fin n) :
      Integrable (fun ω ↦ c p q * (ε ω p.1 p.2 * ε ω q.1 q.2)) μ :=
    (integrable_pair_entry hsq_int hmix_int p.1 q.1 p.2 q.2).const_mul (c p q)
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
    hint_pq p q, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun q _ ↦ hint_pq (i, j) q]
  rw [Finset.sum_eq_single (i, j)]
  · rw [integral_const_mul, mul_comm, frobeniusNorm_sq]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (sq _).symm)
    · simp only [c, Φ, linearizedEstDerivCLM_apply, sq]
  · intro q _ hq
    rw [integral_const_mul, hmix i j q.1 q.2 (Ne.symm hq), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Purely algebraic sum-of-squares representation of `pisWeight` when $S^\top = S$:
$W(X \mid A, S, L) = \sum_{i,j} \|(\varepsilon_L(e_{ij}) - A \varepsilon_S(e_{ij})) N\|_F^2$. -/
theorem pisWeight_eq_sum_single {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    pisWeight X A S L =
      ∑ i : Fin d, ∑ j : Fin n,
        frobeniusNorm (linearizedEstDeriv X A S L (Matrix.single i j 1)) ^ 2 := by
  let ε : Fin d × Fin n → Matrix (Fin d) (Fin n) ℝ := fun p ↦ Matrix.single p.1 p.2 1
  have hsq_int (i : Fin d) (j : Fin n) :
      Integrable (fun p : Fin d × Fin n ↦ (ε p i j) ^ 2) Measure.count := Integrable.of_finite
  have hmix_int (i : Fin d) (j : Fin n) (i' : Fin d) (j' : Fin n) (_ : (i, j) ≠ (i', j')) :
      Integrable (fun p : Fin d × Fin n ↦ ε p i j * ε p i' j') Measure.count :=
    Integrable.of_finite
  have hsq (i : Fin d) (j : Fin n) :
      ∫ p : Fin d × Fin n, (ε p i j) ^ 2 ∂Measure.count = (1 : ℝ) ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    have hcount (p : Fin d × Fin n) : (Measure.count ({p} : Set (Fin d × Fin n))).toReal = 1 := by
      simp
    simp only [Measure.real, hcount, one_smul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [ε, Matrix.single]
    · intro p _ hp
      have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [ε, Matrix.single, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmix (i : Fin d) (j : Fin n) (i' : Fin d) (j' : Fin n) (hne : (i, j) ≠ (i', j')) :
      ∫ p : Fin d × Fin n, ε p i j * ε p i' j' ∂Measure.count = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases h1 : p.1 = i ∧ p.2 = j
    · have h2 : ¬ (p.1 = i' ∧ p.2 = j') := fun h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      simp [ε, Matrix.single, h2]
    · simp [ε, Matrix.single, h1]
  have h1 := integral_frobeniusNorm_sq_linearizedEstDeriv_eq hsq_int hsq hmix_int hmix X A S L hS
  have h2 := integral_frobeniusNorm_sq_linearizedEstDeriv_eq_sum hsq_int hmix_int hmix X A S L
  simp only [hsq, one_pow, one_mul] at h1 h2
  exact h1.symm.trans h2

/-- Nonnegativity of `pisWeight` whenever $S^\top = S$. -/
theorem pisWeight_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (S L : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    0 ≤ pisWeight X A S L := by
  rw [pisWeight_eq_sum_single X A S L hS]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Heteroscedastic linearized MSE upper bound: when $S^\top = S$ and $\varepsilon$ has
uncorrelated entries satisfying $\mathbb{E}[\varepsilon_{ij}^2] \le \sigma^2$,
$\mathbb{E}[\|(\varepsilon_L - A \varepsilon_S) N\|_F^2] \le \sigma^2 W(X \mid A, S, L)$. -/
theorem integral_frobeniusNorm_sq_linearizedEstDeriv_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq_le : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ ≤ σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (S L : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    (∫ ω, frobeniusNorm (linearizedEstDeriv X A S L (ε ω)) ^ 2 ∂μ) ≤
      σ ^ 2 * pisWeight X A S L := by
  rw [integral_frobeniusNorm_sq_linearizedEstDeriv_eq_sum hsq_int hmix_int hmix X A S L,
    pisWeight_eq_sum_single X A S L hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsq_le i j) (sq_nonneg _)

section GaussianCounterexamples

open ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal ENNReal

private lemma scaledGaussianMatrix_ac {d n : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    scaledGaussianMatrix d n τ ≪ volume := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure,
    matrixNormalMeasure_eq_withDensity 0 (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hτ))
      Matrix.PosDef.one]
  exact withDensity_absolutelyContinuous _ _

private lemma memLp_apply_scaledGaussianMatrix_two (d n : ℕ) (σ : ℝ) (i : Fin d) (j : Fin n) :
    MemLp (fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j) 2 (scaledGaussianMatrix d n σ) := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure]
  exact memLp_apply_matrixNormalMeasure 0 ((σ ^ 2) • 1) 1 i j 2

private lemma integral_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ) (i : Fin d) (j : Fin n) :
    (∫ E, E i j ∂scaledGaussianMatrix d n σ) = 0 := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure, integral_apply_matrixNormalMeasure]; rfl

private lemma covariance_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ)
    (i i' : Fin d) (j j' : Fin n) :
    cov[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j,
        fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i' j';
        scaledGaussianMatrix d n σ] =
      σ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i i' * (1 : Matrix (Fin n) (Fin n) ℝ) j j' := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure,
    covariance_matrixNormalMeasure 0 (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      Matrix.PosSemidef.one i i' j j']
  simp

private lemma scaledGaussianMatrix_entry_moments {d n : ℕ} (τ : ℝ) :
    (∀ i j, Integrable (fun E : Matrix (Fin d) (Fin n) ℝ ↦ (E i j) ^ 2)
      (scaledGaussianMatrix d n τ)) ∧
    (∀ i j, (∫ E, (E i j) ^ 2 ∂scaledGaussianMatrix d n τ) = τ ^ 2) ∧
    (∀ i j i' j', (i, j) ≠ (i', j') →
      Integrable (fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j * E i' j')
        (scaledGaussianMatrix d n τ)) ∧
    (∀ i j i' j', (i, j) ≠ (i', j') →
      (∫ E, E i j * E i' j' ∂scaledGaussianMatrix d n τ) = 0) := by
  have hmem := memLp_apply_scaledGaussianMatrix_two d n τ
  have hmean := integral_apply_scaledGaussianMatrix d n τ
  refine ⟨fun i j ↦ (hmem i j).integrable_sq, fun i j ↦ ?_,
    fun i j i' j' _ ↦ (hmem i j).integrable_mul (hmem i' j'), fun i j i' j' hne ↦ ?_⟩
  · have hv : Var[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j; scaledGaussianMatrix d n τ] =
        τ ^ 2 := by
      rw [← covariance_self (hmem i j).aemeasurable, covariance_apply_scaledGaussianMatrix]
      simp
    rw [variance_eq_sub (hmem i j)] at hv
    simpa [Pi.pow_apply, hmean i j] using hv
  · have hc : cov[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j,
        fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i' j';
        scaledGaussianMatrix d n τ] = 0 := by
      rw [covariance_apply_scaledGaussianMatrix]
      by_cases hi : i = i'
      · subst hi; simp [Matrix.one_apply_ne (fun hj : j = j' ↦ hne (Prod.ext rfl hj))]
      · simp [Matrix.one_apply_ne hi]
    rw [covariance_eq_sub (hmem i j) (hmem i' j'), hmean i j, hmean i' j'] at hc
    simpa [Pi.mul_apply] using hc

/-- Counterexample showing why symmetry `Sᵀ = S` is genuinely necessary in Section 3.3.4:
for $d = n = 2$, $X = L = I_2$, skew-symmetric invertible
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ ($S^\top \ne S$),
$A = \hat{A}(X, S, L) = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (separable spectrum,
satisfying Assumption 3), and i.i.d. standard Gaussian noise $\varepsilon \sim N(0, 1)^{2 \times 2}$
($\mu \ll \mathrm{vol}$), we have `pisWeight X A S L = -8 < 0` while the linearized MSE is
`8 > 1 ^ 2 * pisWeight X A S L`. -/
theorem counterexample_pisWeight_nonsymmetric_S :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := twoStageMatrixEst X S L
    let μ : Measure (Matrix (Fin 2) (Fin 2) ℝ) := scaledGaussianMatrix 2 2 1
    IsProbabilityMeasure μ ∧
      μ ≪ volume ∧
      IsUnit (X * S * Xᵀ) ∧
      Sᵀ ≠ S ∧
      A.charpoly.Separable ∧
      A = twoStageMatrixEst X S L ∧
      pisWeight X A S L = -8 ∧
      (∫ E, frobeniusNorm (linearizedEstDeriv X A S L E) ^ 2 ∂μ) = 8 ∧
      (1 : ℝ) ^ 2 * pisWeight X A S L <
        ∫ E, frobeniusNorm (linearizedEstDeriv X A S L E) ^ 2 ∂μ := by
  intro X L S A μ
  obtain ⟨hsq_int, hsq, hmix_int, hmix⟩ := scaledGaussianMatrix_entry_moments (d := 2) (n := 2) 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hac : μ ≪ volume := scaledGaussianMatrix_ac one_ne_zero
  have hSdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
  have hSunit : IsUnit (X * S * Xᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [X, hSdet]
  have hSinv : S⁻¹ = !![0, 1; -1, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_eq : A = !![0, 1; -1, 0] := by
    dsimp [A, twoStageMatrixEst]; simp [X, L, hSinv]
  have hAsep : A.charpoly.Separable := by
    have hcp : A.charpoly = Polynomial.X ^ 2 + 1 := by
      rw [hA_eq, Matrix.charpoly_fin_two]
      simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    have hder : Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℝ) =
        Polynomial.C (2 : ℝ) * Polynomial.X := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Nat.cast_ofNat,
        Polynomial.derivative_one, add_zero]
      ring
    rw [hcp, Polynomial.separable_def]
    refine ⟨1, Polynomial.C (-1 / 2 : ℝ) * Polynomial.X, ?_⟩
    rw [hder, one_mul]
    have hmul : Polynomial.C (-1 / 2 : ℝ) * Polynomial.X *
        (Polynomial.C (2 : ℝ) * Polynomial.X) = -Polynomial.X ^ 2 := by
      calc Polynomial.C (-1 / 2 : ℝ) * Polynomial.X * (Polynomial.C (2 : ℝ) * Polynomial.X) =
            (Polynomial.C (-1 / 2 : ℝ) * Polynomial.C (2 : ℝ)) * (Polynomial.X * Polynomial.X) := by
              ring
        _ = -Polynomial.X ^ 2 := by
              rw [← Polynomial.C_mul]; norm_num; ring
    rw [hmul]
    ring
  have hSne : Sᵀ ≠ S := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [S] at h01
    norm_num at h01
  have hpis : pisWeight X A S L = -8 := by
    rw [pisWeight_def, pisCoreMatrix_def, pisScalarTerm_def]
    simp [X, L, hA_eq, hSinv, S, sq, Matrix.trace, Matrix.mul_apply,
      Matrix.of_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hfnorm : ∀ E : Matrix (Fin 2) (Fin 2) ℝ,
      frobeniusNorm (linearizedEstDeriv X A S L E) ^ 2 =
        2 * (E 0 0) ^ 2 + 2 * (E 1 1) ^ 2 - 4 * (E 0 0 * E 1 1) +
        2 * (E 0 1) ^ 2 + 2 * (E 1 0) ^ 2 + 4 * (E 0 1 * E 1 0) := by
    intro E
    rw [frobeniusNorm_sq, linearizedEstDeriv_def]
    simp [X, L, hA_eq, hSinv, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hmse : (∫ E, frobeniusNorm (linearizedEstDeriv X A S L E) ^ 2 ∂μ) = 8 := by
    simp_rw [hfnorm]
    have h1 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 2 * (E 0 0) ^ 2) μ :=
      (hsq_int 0 0).const_mul 2
    have h2 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 2 * (E 1 1) ^ 2) μ :=
      (hsq_int 1 1).const_mul 2
    have h3 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 4 * (E 0 0 * E 1 1)) μ :=
      (hmix_int 0 0 1 1 (by decide)).const_mul 4
    have h4 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 2 * (E 0 1) ^ 2) μ :=
      (hsq_int 0 1).const_mul 2
    have h5 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 2 * (E 1 0) ^ 2) μ :=
      (hsq_int 1 0).const_mul 2
    have h6 : Integrable (fun E : Matrix (Fin 2) (Fin 2) ℝ ↦ 4 * (E 0 1 * E 1 0)) μ :=
      (hmix_int 0 1 1 0 (by decide)).const_mul 4
    have hadd1 := integral_add ((((h1.add h2).sub h3).add h4).add h5) h6
    have hadd2 := integral_add (((h1.add h2).sub h3).add h4) h5
    have hadd3 := integral_add ((h1.add h2).sub h3) h4
    have hsub1 := integral_sub (h1.add h2) h3
    have hadd4 := integral_add h1 h2
    simp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hadd3 hsub1 hadd4
    rw [hadd1, hadd2, hadd3, hsub1, hadd4]
    dsimp only [μ]
    simp only [integral_const_mul, hsq, hmix 0 0 1 1 (by decide), hmix 0 1 1 0 (by decide)]
    norm_num
  exact ⟨hprob, hac, hSunit, hSne, hAsep, rfl, hpis, hmse, by linarith⟩

/-- Counterexample refuting the heteroscedastic matrix-level entrywise inequality written in
Eq. (34) of the paper (`main.tex`, line 811) under ALL standing and local hypotheses (including
`d = 2` minimal dimension, `Sᵀ = S`, `IsUnit (X * S * Xᵀ)`, `A.charpoly.Separable`, Assumption 3
`A = twoStageMatrixEst X S L`, `0 < σ < 1`, and continuous i.i.d. Gaussian noise `μ ≪ volume`
with `Var(ε_{ij}) = (σ / 2)² ≤ σ²`): the `(0, 1)` entry of
`𝔼[ε_Sᵀ Aᵀ ε_L]` equals `-2 (σ / 2)²`, strictly exceeding the asserted bound `-2 σ²`. -/
theorem counterexample_eq34_matrix_ineq :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 0, -1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := A
    let σ : ℝ := 1 / 10
    let μ : Measure (Matrix (Fin 2) (Fin 2) ℝ) := scaledGaussianMatrix 2 2 (σ / 2)
    IsProbabilityMeasure μ ∧
      μ ≪ volume ∧
      0 < σ ∧ σ < 1 ∧
      Sᵀ = S ∧
      IsUnit (X * S * Xᵀ) ∧
      A.charpoly.Separable ∧
      A = twoStageMatrixEst X S L ∧
      (∀ i j, Integrable (fun E ↦ (E i j) ^ 2) μ) ∧
      (∀ i j, (∫ E, (E i j) ^ 2 ∂μ) ≤ σ ^ 2) ∧
      (∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun E ↦ E i j * E i' j') μ) ∧
      (∀ i j i' j', (i, j) ≠ (i', j') → (∫ E, E i j * E i' j' ∂μ) = 0) ∧
      (σ ^ 2 • (A * X * S * L * Xᵀ + A.trace • (X * Sᵀ * L * Xᵀ) +
        (Sᵀ * Xᵀ * Aᵀ * X * L).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        X * Sᵀ * Lᵀ * Xᵀ * A)) 0 1 <
        (∫ E, (quadPerturb X S E)ᵀ * Aᵀ * quadPerturb X L E ∂μ) 0 1 := by
  intro X S A L σ μ
  obtain ⟨hsq_int, hsq, hmix_int, hmix⟩ :=
    scaledGaussianMatrix_entry_moments (d := 2) (n := 2) (σ / 2)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hac : μ ≪ volume := scaledGaussianMatrix_ac (by dsimp [σ]; norm_num)
  have hunit : IsUnit (X * S * Xᵀ) := by simp [X, S]
  have hAsep : A.charpoly.Separable := by
    have hcp : A.charpoly = Polynomial.X ^ 2 - 1 := by
      rw [Matrix.charpoly_fin_two]
      simp [A, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
      ring
    rw [hcp]
    have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
      simp only [map_one, map_neg]; ring
    rw [hfac]
    refine (Polynomial.separable_X_sub_C (x := (1 : ℝ))).mul
      (Polynomial.separable_X_sub_C (x := (-1 : ℝ))) ?_
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by norm_num)
  have hassump3 : A = twoStageMatrixEst X S L := by
    simp [twoStageMatrixEst, X, S, L]
  have hle : ∀ i j, (∫ E, (E i j) ^ 2 ∂μ) ≤ σ ^ 2 := by
    intro i j; rw [hsq i j]; dsimp [σ]; norm_num
  have hbilin := integral_quadPerturb_bilinear (μ := μ) (ε := id) (σ := σ / 2)
    hsq_int hsq hmix_int hmix X Aᵀ S L
  dsimp only [id] at hbilin
  have hlhs_val :
      (∫ E, (quadPerturb X S E)ᵀ * Aᵀ * quadPerturb X L E ∂μ) 0 1 = -2 * (σ / 2) ^ 2 := by
    rw [hbilin]
    simp [X, S, L, A, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  have hrhs_val :
      (σ ^ 2 • (A * X * S * L * Xᵀ + A.trace • (X * Sᵀ * L * Xᵀ) +
        (Sᵀ * Xᵀ * Aᵀ * X * L).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        X * Sᵀ * Lᵀ * Xᵀ * A)) 0 1 = -2 * σ ^ 2 := by
    simp [X, S, L, A, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  refine ⟨hprob, hac, by dsimp [σ]; norm_num, by dsimp [σ]; norm_num,
    by simp [S], hunit, hAsep, hassump3, hsq_int, hle, hmix_int, hmix, ?_⟩
  rw [hlhs_val, hrhs_val]
  dsimp [σ]; norm_num

end GaussianCounterexamples

end PISAndExpectations

end Papers.arxiv_2103_05660

end
