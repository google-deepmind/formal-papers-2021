module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Autoencoding Model, Empirical Covariance, and MMSE Reduction

This module formalizes the foundational mathematical model of Section 2 (`sec:FRAMEWORK`) of
Bhadane, Wagner, and Acharya (2021), *Principal Bit Analysis: Autoencoding with Schur-Concave
Loss* (`arXiv:2106.02796v2`):

1. **Empirical covariance (`eq:cov`)**: Given a dataset `x : Fin n → Fin d → ℝ` (canonically
   centered via `IsCenteredDataset`), its empirical covariance `empCovariance x` equals
   `TauCeti.sampleSecondMoment x` (`(n : ℝ)⁻¹ ∑ i, x_i x_iᵀ`), which is symmetric and positive
   semidefinite.
2. **MSE objective and stochastic reduction (`eq:1stmse` → `eq:MASTEROPTI_LIN`)**:
   `linearAutoencoderMSE K noiseVar W T` and its equivalence with the empirical expected squared
   error over any zero-mean additive noise vector `ε` with covariance `noiseVar • 1`.
3. **LLSE optimal decoder and MMSE reduction (`eq:MASTEROPTI_MMSE`)**:
   `llseDecoder K noiseVar W = K * W * (Wᵀ * K * W + noiseVar • 1)⁻¹`, proved to be the unique
   global minimizer over `T` when `K.PosSemidef` and `0 < noiseVar` (via
   `capacitance_posDef`), reducing the objective to `mmseObj K noiseVar W`.
4. **Diagonalized objective (`eq:MASTEROPTI_S`) and eigenvector alignment**:
   `diagMmseObj`, `latentVariances`, `IsRateFeasible`, `IsOptimalEncoder`, and
   `NonzeroColsAreEigenvectors`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2106_02796

section DatasetAndCovariance

/-- A finite dataset `x : Fin n → Fin d → ℝ` is centered if the vector sum of its points
vanishes. -/
def IsCenteredDataset {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ j : Fin d, ∑ i : Fin n, x i j = 0

/-- Definitional unfolding of `IsCenteredDataset`. -/
theorem isCenteredDataset_def {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    IsCenteredDataset x ↔ ∀ j : Fin d, ∑ i : Fin n, x i j = 0 := Iff.rfl

/-- Empirical second-moment / covariance matrix `K = (1/n) ∑_{i=1}^n x_i x_iᵀ`,
implemented directly via `TauCeti.sampleSecondMoment`. -/
noncomputable def empCovariance {n d : ℕ} (x : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment x

/-- Definitional unfolding of `empCovariance`. -/
theorem empCovariance_def {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    empCovariance x = TauCeti.sampleSecondMoment x := rfl

/-- Entrywise formula for `empCovariance` when `0 < n`. -/
theorem empCovariance_apply {n d : ℕ} (x : Fin n → Fin d → ℝ) (j k : Fin d) :
    empCovariance x j k = (n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k := by
  simp [empCovariance_def, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]

/-- The empirical covariance matrix is symmetric. -/
theorem isSymm_empCovariance {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    (empCovariance x).IsSymm :=
  TauCeti.isHermitian_sampleSecondMoment x

/-- The empirical covariance matrix is positive semidefinite. -/
theorem posSemidef_empCovariance {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    (empCovariance x).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment x

/-- If `M` is symmetric `ℝ`-valued, its conjugate transpose equals `M` and transpose equals `M`. -/
lemma isSymm_transpose_eq {m : Type*} {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := hM

end DatasetAndCovariance

section AutoencoderObjectives

/-- The reduced quadratic MSE objective:
`tr(K) - 2 tr(K W Tᵀ) + tr(T (Wᵀ K W + σ² I) Tᵀ)`. -/
def linearAutoencoderMSE {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W T : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  K.trace - 2 * (K * W * Tᵀ).trace + (T * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) *
    Tᵀ).trace

/-- Definitional unfolding of `linearAutoencoderMSE`. -/
theorem linearAutoencoderMSE_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W T : Matrix (Fin d) (Fin d) ℝ) :
    linearAutoencoderMSE K noiseVar W T =
      K.trace - 2 * (K * W * Tᵀ).trace +
        (T * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) * Tᵀ).trace := rfl

/-- The linear least-squares optimal decoder `T*(W) = K W (Wᵀ K W + σ² I)⁻¹`. -/
noncomputable def llseDecoder {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  K * W * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹

/-- Definitional unfolding of `llseDecoder`. -/
theorem llseDecoder_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    llseDecoder K noiseVar W =
      K * W * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ := rfl

/-- The MMSE objective in encoder `W` alone:
`tr(K) - tr(K W (Wᵀ K W + σ² I)⁻¹ Wᵀ K)`. -/
noncomputable def mmseObj {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  K.trace - (K * W * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * Wᵀ * K).trace

/-- Definitional unfolding of `mmseObj`. -/
theorem mmseObj_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    mmseObj K noiseVar W =
      K.trace -
        (K * W * (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * Wᵀ * K).trace :=
  rfl

/-- Diagonalized MMSE objective `∑_{i=1}^d σ² σ_i² / (σ² + s_i² σ_i²)`. -/
noncomputable def diagMmseObj {d : ℕ} (σSq : Fin d → ℝ) (noiseVar : ℝ) (s : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i)

/-- Definitional unfolding of `diagMmseObj`. -/
theorem diagMmseObj_def {d : ℕ} (σSq : Fin d → ℝ) (noiseVar : ℝ) (s : Fin d → ℝ) :
    diagMmseObj σSq noiseVar s =
      ∑ i : Fin d, noiseVar * σSq i / (noiseVar + s i ^ 2 * σSq i) := rfl

/-- Latent variance vector `{w_jᵀ K w_j}_{j=1}^d` of the diagonal entries of `Wᵀ K W`. -/
def latentVariances {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun j ↦ (Wᵀ * K * W) j j

/-- Definitional unfolding of `latentVariances`. -/
theorem latentVariances_def {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    latentVariances K W j = (Wᵀ * K * W) j j := rfl

/-- Column dot-product form `(w_j ⬝ᵥ K *ᵥ w_j)` of `latentVariances K W j`. -/
theorem latentVariances_eq_dotProduct {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    latentVariances K W j = (fun i ↦ W i j) ⬝ᵥ (K *ᵥ fun i ↦ W i j) := by
  simp only [latentVariances_def, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Every latent variance is nonnegative when `K` is positive semidefinite. -/
theorem latentVariances_nonneg {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    (W : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : 0 ≤ latentVariances K W j := by
  rw [latentVariances_eq_dotProduct]
  simpa using hK.re_dotProduct_nonneg (fun i ↦ W i j)

/-- Rate-constraint feasibility predicate `ρ({w_jᵀ K w_j}) ≤ R`. -/
def IsRateFeasible {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (ρ : (Fin d → ℝ) → ℝ) (R : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ρ (latentVariances K W) ≤ R

/-- Definitional unfolding of `IsRateFeasible`. -/
theorem isRateFeasible_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (ρ : (Fin d → ℝ) → ℝ) (R : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsRateFeasible K ρ R W ↔ ρ (latentVariances K W) ≤ R := Iff.rfl

/-- Global MMSE optimality predicate over rate-feasible encoders `W`. -/
def IsOptimalEncoder {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (noiseVar : ℝ)
    (ρ : (Fin d → ℝ) → ℝ) (R : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsRateFeasible K ρ R W ∧ ∀ W', IsRateFeasible K ρ R W' → mmseObj K noiseVar W ≤
    mmseObj K noiseVar W'

/-- Predicate stating that every nonzero column of `W` is an eigenvector of `K`. -/
def NonzeroColsAreEigenvectors {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ j : Fin d, (fun i ↦ W i j) ≠ 0 → ∃ μ : ℝ, K *ᵥ (fun i ↦ W i j) = μ • (fun i ↦ W i j)

/-- Definitional unfolding of `NonzeroColsAreEigenvectors`. -/
theorem nonzeroColsAreEigenvectors_def {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) :
    NonzeroColsAreEigenvectors K W ↔
      ∀ j : Fin d, (fun i ↦ W i j) ≠ 0 → ∃ μ : ℝ, K *ᵥ (fun i ↦ W i j) = μ • (fun i ↦ W i j) :=
  Iff.rfl

end AutoencoderObjectives

section CovariancePosDefAndLLSE

private lemma posSemidef_transpose_mul_mul_real {m k : Type*} [Fintype m] [Finite k]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) (W : Matrix m k ℝ) :
    (Wᵀ * K * W).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same W

/-- For positive-semidefinite `K` and `0 < noiseVar`, the capacitance matrix
`Wᵀ * K * W + noiseVar • 1` is positive definite for every `W`. -/
theorem capacitance_posDef {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (W : Matrix (Fin d) (Fin d) ℝ) :
    (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_transpose_mul_mul_real hK W) (Matrix.PosDef.one.smul hσ)

/- Trace of any positive-semidefinite real matrix is nonnegative. -/
private lemma trace_nonneg_of_posSemidef {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace :=
  Finset.sum_nonneg fun _ _ ↦ hA.diag_nonneg

/-- Completing the square for the linear autoencoder MSE: for positive-semidefinite `K` and
`0 < noiseVar`, `linearAutoencoderMSE K noiseVar W T` equals `mmseObj K noiseVar W` plus the
positive-semidefinite quadratic form `tr((T - T*(W)) (Wᵀ K W + σ² I) (T - T*(W))ᵀ)`. -/
theorem linearAutoencoderMSE_eq_mmseObj_add_quad {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar) (W T : Matrix (Fin d) (Fin d) ℝ) :
    linearAutoencoderMSE K noiseVar W T = mmseObj K noiseVar W +
      ((T - llseDecoder K noiseVar W) *
        (Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (T - llseDecoder K noiseVar W)ᵀ).trace := by
  set A := Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := capacitance_posDef hK hσ W
  have hA_unit : IsUnit A.det := Matrix.isUnit_iff_isUnit_det A |>.mp hA.isUnit
  have hA_symm : Aᵀ = A := hA.isHermitian
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := hA.inv.isHermitian
  have hK_symm : Kᵀ = K := hK.isHermitian
  set Tstar := llseDecoder K noiseVar W
  have hTstar_eq : Tstar = K * W * A⁻¹ := rfl
  have hTstar_trans : Tstarᵀ = A⁻¹ * Wᵀ * K := by
    rw [hTstar_eq, Matrix.transpose_mul, Matrix.transpose_mul, hAinv_symm, hK_symm,
      Matrix.mul_assoc]
  have hTstarA : Tstar * A = K * W := by
    rw [hTstar_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
  have hATstar_t : A * Tstarᵀ = Wᵀ * K := by
    rw [hTstar_trans, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mul]
  have hcross1 : (T * A * Tstarᵀ).trace = (K * W * Tᵀ).trace := by
    rw [Matrix.mul_assoc T A Tstarᵀ, hATstar_t, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hK_symm, Matrix.mul_assoc]
  have hcross2 : (Tstar * A * Tᵀ).trace = (K * W * Tᵀ).trace := by rw [hTstarA]
  have hquad_Tstar : (Tstar * A * Tstarᵀ).trace = (K * W * A⁻¹ * Wᵀ * K).trace := by
    rw [hTstarA, hTstar_trans]; simp only [Matrix.mul_assoc]
  have hquad_expand :
      ((T - Tstar) * A * (T - Tstar)ᵀ).trace =
        (T * A * Tᵀ).trace - (T * A * Tstarᵀ).trace - (Tstar * A * Tᵀ).trace +
          (Tstar * A * Tstarᵀ).trace := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [linearAutoencoderMSE_def, mmseObj_def, hquad_expand, hcross1, hcross2, hquad_Tstar]
  ring

/-- **LLSE optimality**: for positive-semidefinite `K` and `0 < noiseVar`,
`mmseObj K noiseVar W ≤ linearAutoencoderMSE K noiseVar W T` for every decoder `T`. -/
theorem mmseObj_le_linearAutoencoderMSE {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar) (W T : Matrix (Fin d) (Fin d) ℝ) :
    mmseObj K noiseVar W ≤ linearAutoencoderMSE K noiseVar W T := by
  rw [linearAutoencoderMSE_eq_mmseObj_add_quad hK hσ W T]
  set M := T - llseDecoder K noiseVar W
  set A := Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := capacitance_posDef hK hσ W
  have hMA : (M * A * Mᵀ).PosSemidef := by
    have hM' := hA.posSemidef.conjTranspose_mul_mul_same Mᵀ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hM'
  linarith [trace_nonneg_of_posSemidef hMA]

/-- **Uniqueness of the LLSE optimal decoder**: equality holds in
`mmseObj K noiseVar W ≤ linearAutoencoderMSE K noiseVar W T` if and only if
`T = llseDecoder K noiseVar W`. -/
theorem linearAutoencoderMSE_eq_mmseObj_iff {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar) (W T : Matrix (Fin d) (Fin d) ℝ) :
    linearAutoencoderMSE K noiseVar W T = mmseObj K noiseVar W ↔
      T = llseDecoder K noiseVar W := by
  refine ⟨fun heq ↦ ?_, fun hT ↦ by rw [linearAutoencoderMSE_eq_mmseObj_add_quad hK hσ, hT]; simp⟩
  rw [linearAutoencoderMSE_eq_mmseObj_add_quad hK hσ W T] at heq
  set M := T - llseDecoder K noiseVar W
  set A := Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := capacitance_posDef hK hσ W
  have hMA : (M * A * Mᵀ).PosSemidef := by
    have hM' := hA.posSemidef.conjTranspose_mul_mul_same Mᵀ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hM'
  have htr0 : (M * A * Mᵀ).trace = 0 := by linarith
  have hzero : M * A * Mᵀ = 0 := hMA.trace_eq_zero_iff.mp htr0
  have hM0 : M = 0 := by
    ext i j
    by_contra hne
    have hrow : (fun k ↦ M i k) ≠ 0 := fun h0 ↦ hne (congrFun h0 j)
    have hpos : 0 < (fun k ↦ M i k) ⬝ᵥ (A *ᵥ fun k ↦ M i k) := by
      simpa using hA.re_dotProduct_pos hrow
    have hent : (M * A * Mᵀ) i i = (fun k ↦ M i k) ⬝ᵥ (A *ᵥ fun k ↦ M i k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hzero, Matrix.zero_apply] at hent
    linarith
  exact sub_eq_zero.mp hM0

/-- Diagonal specialization: when `K = diagonal σSq` (`0 ≤ σSq`) and
`W = diagonal s` with `0 < noiseVar`, `mmseObj K noiseVar W = diagMmseObj σSq noiseVar s`. -/
theorem mmseObj_diagonal_eq {d : ℕ} {σSq : Fin d → ℝ} (hσSq : ∀ i, 0 ≤ σSq i)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (s : Fin d → ℝ) :
    mmseObj (diagonal σSq) noiseVar (diagonal s) = diagMmseObj σSq noiseVar s := by
  have hdiag : (diagonal s)ᵀ * diagonal σSq * diagonal s +
      noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ) =
      diagonal (fun i ↦ s i ^ 2 * σSq i + noiseVar) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1; ext i; simp [sq]; ring
  have hden : ∀ i, 0 < noiseVar + s i ^ 2 * σSq i := fun i ↦
    add_pos_of_pos_of_nonneg hσ (mul_nonneg (sq_nonneg _) (hσSq i))
  have hinv : (diagonal (fun i ↦ s i ^ 2 * σSq i + noiseVar))⁻¹ =
      diagonal (fun i ↦ (s i ^ 2 * σSq i + noiseVar)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (by linarith [hden i]))
  rw [mmseObj_def, hdiag, hinv, Matrix.diagonal_transpose]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, diagMmseObj_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden' : σSq i * s i ^ 2 + noiseVar ≠ 0 := by linarith [hden i]
  have hi : (σSq i * s i ^ 2 + noiseVar) * (σSq i * s i ^ 2 + noiseVar)⁻¹ = 1 :=
    mul_inv_cancel₀ hden'
  field_simp [(hden i).ne', hden']
  linear_combination -(σSq i * noiseVar) * hi

end CovariancePosDefAndLLSE

section StochasticMSEReduction

/-- **Stochastic MSE reduction**:
for any dataset `x : Fin n → Fin d → ℝ` (`0 < n`) and zero-mean additive noise vector
`ε : Ω → Fin d → ℝ` on a probability space `(Ω, P)` with square-integrable entries, zero mean
(`∫ ω, ε ω j ∂P = 0`), and diagonal covariance `∫ ω, ε ω j * ε ω k ∂P = if j = k then σ² else 0`,
the empirical expected reconstruction squared error
`(n : ℝ)⁻¹ ∑ i, ∫ ω, ‖x_i - T (Wᵀ x_i + ε ω)‖₂² ∂P`
equals `linearAutoencoderMSE (empCovariance x) noiseVar W T`. -/
theorem stochastic_mse_eq_linearAutoencoderMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) (x : Fin n → Fin d → ℝ) {noiseVar : ℝ}
    (W T : Matrix (Fin d) (Fin d) ℝ) {ε : Ω → Fin d → ℝ}
    (hε_int : ∀ j, Integrable (fun ω ↦ ε ω j) P)
    (hε_sq : ∀ j k, Integrable (fun ω ↦ ε ω j * ε ω k) P)
    (hε_mean : ∀ j, ∫ ω, ε ω j ∂P = 0)
    (hε_cov : ∀ j k, ∫ ω, ε ω j * ε ω k ∂P = if j = k then noiseVar else 0) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω,
        ∑ r : Fin d, (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2 ∂P =
      linearAutoencoderMSE (empCovariance x) noiseVar W T := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - T * Wᵀ
  have hres_split : ∀ i : Fin n, ∀ r : Fin d, ∀ ω : Ω,
      x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r = (A *ᵥ x i) r - ∑ j : Fin d, T r j * ε ω j := by
    intro i r ω
    have hA : (A *ᵥ x i) r = x i r - (T *ᵥ (Wᵀ *ᵥ x i)) r := by
      simp [A, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hTadd : (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r = (T *ᵥ (Wᵀ *ᵥ x i)) r + (T *ᵥ ε ω) r := by
      simp [Matrix.mulVec_add]
    have hTe : (T *ᵥ ε ω) r = ∑ j : Fin d, T r j * ε ω j := rfl
    rw [hA, hTadd, hTe]
    ring
  have hint_res : ∀ i : Fin n, ∀ r : Fin d,
      Integrable (fun ω ↦ (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2) P := by
    intro i r
    have hrew : (fun ω ↦ (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2) =
        fun ω ↦ ((A *ᵥ x i) r) ^ 2 - 2 * ((A *ᵥ x i) r) * (∑ j, T r j * ε ω j) +
          (∑ j, T r j * ε ω j) ^ 2 := by
      ext ω; rw [hres_split i r ω]; ring
    rw [hrew]
    have hlin : Integrable (fun ω ↦ ∑ j, T r j * ε ω j) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hε_int j).const_mul _
    have hsq : Integrable (fun ω ↦ (∑ j, T r j * ε ω j) ^ 2) P := by
      have hsq_eq : (fun ω ↦ (∑ j, T r j * ε ω j) ^ 2) =
          fun ω ↦ ∑ j : Fin d, ∑ k : Fin d, (T r j * T r k) * (ε ω j * ε ω k) := by
        ext ω; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsq_eq]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hε_sq j k).const_mul _
    exact ((integrable_const _).sub (hlin.const_mul _)).add hsq
  have hinner : ∀ i : Fin n, ∫ ω, ∑ r : Fin d, (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2 ∂P =
      (∑ r : Fin d, ((A *ᵥ x i) r) ^ 2) +
        (T * (noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) * Tᵀ).trace := by
    intro i
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint_res i r]
    have hterm : ∀ r : Fin d,
        ∫ ω, (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2 ∂P =
          ((A *ᵥ x i) r) ^ 2 + noiseVar * ∑ j : Fin d, T r j ^ 2 := by
      intro r
      have hrew : (fun ω ↦ (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε ω)) r) ^ 2) =
          fun ω ↦ (((A *ᵥ x i) r) ^ 2 - 2 * ((A *ᵥ x i) r) * (∑ j, T r j * ε ω j)) +
            ∑ j : Fin d, ∑ k : Fin d, (T r j * T r k) * (ε ω j * ε ω k) := by
        ext ω
        have hsum2 : (∑ j : Fin d, T r j * ε ω j) ^ 2 =
            ∑ j : Fin d, ∑ k : Fin d, (T r j * T r k) * (ε ω j * ε ω k) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hres_split i r ω, ← hsum2]
        ring
      have hlin : Integrable (fun ω ↦ 2 * ((A *ᵥ x i) r) * ∑ j : Fin d, T r j * ε ω j) P :=
        (integrable_finsetSum Finset.univ fun j _ ↦ (hε_int j).const_mul _).const_mul _
      have hf1 : Integrable (fun ω ↦
          ((A *ᵥ x i) r) ^ 2 - 2 * ((A *ᵥ x i) r) * ∑ j : Fin d, T r j * ε ω j) P :=
        (integrable_const _).sub hlin
      have hquad : Integrable (fun ω ↦
          ∑ j : Fin d, ∑ k : Fin d, (T r j * T r k) * (ε ω j * ε ω k)) P :=
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hε_sq j k).const_mul _
      rw [hrew, integral_add hf1 hquad,
        integral_sub (integrable_const _) hlin, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hε_int j).const_mul _]
      have h0 : ∑ j : Fin d, ∫ ω, T r j * ε ω j ∂P = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hε_mean j, mul_zero]
      have hq : ∫ ω, ∑ j : Fin d, ∑ k : Fin d, (T r j * T r k) * (ε ω j * ε ω k) ∂P =
          noiseVar * ∑ j : Fin d, T r j ^ 2 := by
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hε_sq j k).const_mul _]
        simp_rw [integral_finsetSum Finset.univ fun k _ ↦ (hε_sq _ k).const_mul _,
          integral_const_mul, hε_cov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, ← sq, ← Finset.sum_mul, mul_comm]
      rw [h0, mul_zero, sub_zero, hq]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hinner, Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hdata_tr :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ r : Fin d, ((A *ᵥ x i) r) ^ 2 =
        (A * empCovariance x * Aᵀ).trace := by
    have hLHS : (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ r : Fin d, ((A *ᵥ x i) r) ^ 2 =
        ∑ r : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          A r j * A r k * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsq : ∀ i : Fin n, ((A *ᵥ x i) r) ^ 2 =
          ∑ j : Fin d, ∑ k : Fin d, A r j * A r k * (x i j * x i k) := fun i ↦ by
        simp only [mulVec, dotProduct, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [hsq]
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hRHS : (A * empCovariance x * Aᵀ).trace =
        ∑ r : Fin d, ∑ j : Fin d, ∑ k : Fin d, A r j * A r k * empCovariance x j k := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hLHS, hRHS, empCovariance_apply]
  rw [hdata_tr, linearAutoencoderMSE_def]
  have hK_symm : (empCovariance x)ᵀ = empCovariance x := isSymm_empCovariance x
  have hA_expand :
      (A * empCovariance x * Aᵀ).trace =
        (empCovariance x).trace - 2 * (empCovariance x * W * Tᵀ).trace +
          (T * (Wᵀ * empCovariance x * W) * Tᵀ).trace := by
    have h1 : (A * empCovariance x * Aᵀ).trace =
        (empCovariance x - T * Wᵀ * empCovariance x - empCovariance x * W * Tᵀ +
          T * Wᵀ * empCovariance x * W * Tᵀ).trace := by
      simp only [A, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      congr 1; noncomm_ring
    have hcyc1 : (T * Wᵀ * empCovariance x).trace = (empCovariance x * W * Tᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hK_symm, Matrix.mul_assoc]
    have hcyc2 : (T * Wᵀ * empCovariance x * W * Tᵀ).trace =
        (T * (Wᵀ * empCovariance x * W) * Tᵀ).trace := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc1, hcyc2]
    ring
  have hnoise_add :
      (T * (Wᵀ * empCovariance x * W) * Tᵀ).trace +
          (T * (noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) * Tᵀ).trace =
        (T * (Wᵀ * empCovariance x * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          Tᵀ).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [hA_expand]
  linarith

end StochasticMSEReduction

end Papers.arxiv_2106_02796
