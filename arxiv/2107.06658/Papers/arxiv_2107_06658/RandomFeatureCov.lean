module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.RCLike.Basic

/-!
# Random-Feature Covariance Matrices and Frobenius Algebra (`arXiv:2107.06658`)

Matrix outer products, time-averaged random-feature covariances `Z`, cross-covariances `Y`,
Frobenius inner product identities, and positive semidefiniteness / definiteness of `Z + λ I`
from Section 5.1.1 (`\label{ssec:ImpMarkCont}`, `\label{eq:ZY}`) and Section 8.5 (Appendix,
`\label{sec:ipderivation}`) of Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine
Learning of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`).

## Main declarations

* `Papers.arxiv_2107_06658.outerProd`, `Papers.arxiv_2107_06658.vecOuterProd`,
  `Papers.arxiv_2107_06658.matrixTimeAvg`: outer products and matrix time averages.
* `Papers.arxiv_2107_06658.rfCovMatrix`, `Papers.arxiv_2107_06658.rfCrossMatrix`:
  feature covariance `Z` and cross-covariance `Y` (`\label{eq:ZY}`).
* `Papers.arxiv_2107_06658.frobeniusInner`,
  `Papers.arxiv_2107_06658.frobeniusNormSq`,
  `Papers.arxiv_2107_06658.frobeniusNormSq_add_sub`: Frobenius inner product and squared norm.
* `Papers.arxiv_2107_06658.isHermitian_rfCovMatrix`,
  `Papers.arxiv_2107_06658.posSemidef_rfCovMatrix`,
  `Papers.arxiv_2107_06658.posDef_smul_one`,
  `Papers.arxiv_2107_06658.posDef_rfCovMatrix_add_smul_one`: spectral properties of `Z` and
  `Z + λ I`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.1.1 (`\label{eq:ZY}`) & Section 8.5 / Appendix (`\label{sec:ipderivation}`):
  `outerProd`, `matrixTimeAvg`, `rfCovMatrix`, `rfCrossMatrix`, `posSemidef_rfCovMatrix`,
  `posDef_rfCovMatrix_add_smul_one`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set WithLp

namespace Papers.arxiv_2107_06658

section RandomFeatureCov

variable {dx D : ℕ}

/-- Matrix outer product `A ⊗ B := A Bᵀ` (Section 5.1.1 and Section 8.5 / Appendix). -/
def outerProd {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin l) (Fin n) ℝ) :
    Matrix (Fin m) (Fin l) ℝ :=
  A * Bᵀ

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin l) (Fin n) ℝ) :
    outerProd A B = A * Bᵀ :=
  rfl

/-- Vector outer product `u ⊗ v` yielding the matrix `(i, j) ↦ u_i * v_j`. -/
def vecOuterProd {m l : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin l)) :
    Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

/-- Definitional unfolding of `vecOuterProd`. -/
theorem vecOuterProd_def {m l : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin l)) :
    vecOuterProd u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j :=
  rfl

@[simp, grind =]
theorem vecOuterProd_apply {m l : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin l)) (i : Fin m) (j : Fin l) :
    vecOuterProd u v i j = u.ofLp i * v.ofLp j :=
  rfl

/-- Entrywise time average `Ā_T := T⁻¹ ∫₀ᵀ A(t) dt` of a matrix-valued path `A : ℝ → Matrix`. -/
def matrixTimeAvg {m l : ℕ} (A : ℝ → Matrix (Fin m) (Fin l) ℝ) (T : ℝ) :
    Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, A t i j

/-- Definitional unfolding of `matrixTimeAvg`. -/
theorem matrixTimeAvg_def {m l : ℕ} (A : ℝ → Matrix (Fin m) (Fin l) ℝ) (T : ℝ) :
    matrixTimeAvg A T = Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, A t i j :=
  rfl

@[simp, grind =]
theorem matrixTimeAvg_apply {m l : ℕ} (A : ℝ → Matrix (Fin m) (Fin l) ℝ) (T : ℝ)
    (i : Fin m) (j : Fin l) :
    matrixTimeAvg A T i j = T⁻¹ * ∫ t in (0 : ℝ)..T, A t i j :=
  rfl

/-- Feature covariance matrix `Z = \overline{[φ ⊗ φ]}_T ∈ ℝ^{D × D}` (`\label{eq:ZY}`). -/
def rfCovMatrix (φ : ℝ → EuclideanSpace ℝ (Fin D)) (T : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  matrixTimeAvg (fun t ↦ vecOuterProd (φ t) (φ t)) T

/-- Definitional unfolding of `rfCovMatrix`. -/
theorem rfCovMatrix_def (φ : ℝ → EuclideanSpace ℝ (Fin D)) (T : ℝ) :
    rfCovMatrix φ T = matrixTimeAvg (fun t ↦ vecOuterProd (φ t) (φ t)) T :=
  rfl

@[simp, grind =]
theorem rfCovMatrix_apply (φ : ℝ → EuclideanSpace ℝ (Fin D)) (T : ℝ) (i j : Fin D) :
    rfCovMatrix φ T i j = T⁻¹ * ∫ t in (0 : ℝ)..T, (φ t).ofLp i * (φ t).ofLp j :=
  rfl

/-- Cross-covariance matrix `Y = \overline{[φ ⊗ m†]}_T ∈ ℝ^{D × dx}` (`\label{eq:ZY}`). -/
def rfCrossMatrix (φ : ℝ → EuclideanSpace ℝ (Fin D)) (y : ℝ → EuclideanSpace ℝ (Fin dx)) (T : ℝ) :
    Matrix (Fin D) (Fin dx) ℝ :=
  matrixTimeAvg (fun t ↦ vecOuterProd (φ t) (y t)) T

/-- Definitional unfolding of `rfCrossMatrix`. -/
theorem rfCrossMatrix_def (φ : ℝ → EuclideanSpace ℝ (Fin D)) (y : ℝ → EuclideanSpace ℝ (Fin dx))
    (T : ℝ) :
    rfCrossMatrix φ y T = matrixTimeAvg (fun t ↦ vecOuterProd (φ t) (y t)) T :=
  rfl

@[simp, grind =]
theorem rfCrossMatrix_apply (φ : ℝ → EuclideanSpace ℝ (Fin D)) (y : ℝ → EuclideanSpace ℝ (Fin dx))
    (T : ℝ) (i : Fin D) (j : Fin dx) :
    rfCrossMatrix φ y T i j = T⁻¹ * ∫ t in (0 : ℝ)..T, (φ t).ofLp i * (y t).ofLp j :=
  rfl

/-- Frobenius inner product `⟨A, B⟩_F = ∑ i, ∑ j, A i j * B i j` on `Matrix (Fin m) (Fin n) ℝ`. -/
def frobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

/-- Definitional unfolding of `frobeniusInner`. -/
theorem frobeniusInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j :=
  rfl

/-- Squared Frobenius norm `‖C‖_F² = ∑ i, ∑ j, (C i j)²`. -/
def frobeniusNormSq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobeniusInner C C

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq C = ∑ i : Fin m, ∑ j : Fin n, C i j * C i j :=
  rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq C := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Characterization `‖C‖_F² = 0 ↔ C = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {m n : ℕ} {C : Matrix (Fin m) (Fin n) ℝ} :
    frobeniusNormSq C = 0 ↔ C = 0 := by
  constructor
  · intro h
    rw [frobeniusNormSq_def] at h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∑ j : Fin n, C i j * C i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _).mp h
    ext i j
    have hj : C i j * C i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp
        (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp [frobeniusNormSq_def]

/-- Polarization identity `‖C + H‖_F² - ‖C‖_F² = 2 ⟨C, H⟩_F + ‖H‖_F²`. -/
theorem frobeniusNormSq_add_sub {m n : ℕ} (C H : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq (C + H) - frobeniusNormSq C =
      2 * frobeniusInner C H + frobeniusNormSq H := by
  simp only [frobeniusNormSq_def, frobeniusInner_def, Matrix.add_apply]
  calc
    (∑ i : Fin m, ∑ j : Fin n, (C i j + H i j) * (C i j + H i j)) -
        (∑ i : Fin m, ∑ j : Fin n, C i j * C i j)
        = ∑ i : Fin m, ∑ j : Fin n, (2 * (C i j * H i j) + H i j * H i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 2 * (∑ i : Fin m, ∑ j : Fin n, C i j * H i j) +
          ∑ i : Fin m, ∑ j : Fin n, H i j * H i j := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Symmetry of the feature covariance matrix `Z = \overline{[φ ⊗ φ]}_T`. -/
theorem rfCovMatrix_transpose (φ : ℝ → EuclideanSpace ℝ (Fin D)) (T : ℝ) :
    (rfCovMatrix φ T)ᵀ = rfCovMatrix φ T := by
  ext i j
  simp only [Matrix.transpose_apply, rfCovMatrix_apply, mul_comm ((φ _).ofLp j)]

/-- `rfCovMatrix φ T` is Hermitian (real symmetric). -/
theorem isHermitian_rfCovMatrix (φ : ℝ → EuclideanSpace ℝ (Fin D)) (T : ℝ) :
    (rfCovMatrix φ T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact rfCovMatrix_transpose φ T

/-- Quadratic form identity `vᵀ Z v = T⁻¹ ∫₀ᵀ (v · φ(t))² dt` for continuous `φ`. -/
theorem dotProduct_rfCovMatrix_mulVec {φ : ℝ → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hφ : ContinuousOn φ (Icc 0 T)) (hT : 0 ≤ T) (v : Fin D → ℝ) :
    v ⬝ᵥ (rfCovMatrix φ T).mulVec v =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (∑ i : Fin D, v i * (φ t).ofLp i) ^ 2 := by
  have hint_prod (i j : Fin D) :
      IntervalIntegrable (fun t ↦ (φ t).ofLp i * (φ t).ofLp j) volume 0 T := by
    have hci : ContinuousOn (fun t ↦ (φ t).ofLp i) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).comp_continuousOn hφ
    have hcj : ContinuousOn (fun t ↦ (φ t).ofLp j) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) j).comp_continuousOn hφ
    exact (hci.mul hcj).intervalIntegrable
  have hexp : ∀ t, (∑ i : Fin D, v i * (φ t).ofLp i) ^ 2 =
      ∑ i : Fin D, ∑ j : Fin D, (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j) := fun t ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hint_inner (i : Fin D) :
      IntervalIntegrable
        (fun t ↦ ∑ j : Fin D, (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j)) volume 0 T := by
    have heq : (fun t ↦ ∑ j : Fin D, (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j)) =
        ∑ j : Fin D, fun t ↦ (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j) := by
      ext t; simp
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint_prod i j).const_mul _
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦
    ∑ j : Fin D, (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j)) fun i _ ↦ hint_inner i]
  have hstep : ∀ i : Fin D,
      (∫ t in (0 : ℝ)..T, ∑ j : Fin D, (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j)) =
        ∑ j : Fin D, (v i * v j) * ∫ t in (0 : ℝ)..T, (φ t).ofLp i * (φ t).ofLp j := fun i ↦ by
    rw [intervalIntegral.integral_finsetSum (f := fun j t ↦
      (v i * v j) * ((φ t).ofLp i * (φ t).ofLp j)) fun j _ ↦ (hint_prod i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hstep]
  rw [Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, rfCovMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `Z = \overline{[φ ⊗ φ]}_T` for `T > 0` and continuous `φ`. -/
theorem posSemidef_rfCovMatrix {φ : ℝ → EuclideanSpace ℝ (Fin D)} {T : ℝ} (hT : 0 < T)
    (hφ : ContinuousOn φ (Icc 0 T)) :
    (rfCovMatrix φ T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rfCovMatrix φ T) fun v ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_rfCovMatrix_mulVec hφ hT.le v]
  refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
  exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _

/-- Positive definiteness of `lam • 1` for `lam > 0`. -/
theorem posDef_smul_one {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hsum : 0 < v ⬝ᵥ v := by
      have hex : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
      obtain ⟨i₀, hi₀⟩ := hex
      refine lt_of_lt_of_le (mul_self_pos.mpr hi₀) ?_
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i₀)
    exact mul_pos hlam hsum

/-- For `T > 0`, `λ > 0`, and continuous `φ`, `Z + λ I` is positive definite (hence invertible). -/
theorem posDef_rfCovMatrix_add_smul_one {φ : ℝ → EuclideanSpace ℝ (Fin D)} {T lam : ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hφ : ContinuousOn φ (Icc 0 T)) :
    (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
  have hZ := posSemidef_rfCovMatrix hT hφ
  have hI := posDef_smul_one (n := D) hlam
  exact Matrix.PosDef.of_dotProduct_mulVec_pos (hZ.isHermitian.add hI.isHermitian) fun v hv ↦ by
    simp only [Matrix.add_mulVec, dotProduct_add]
    have h1 : 0 ≤ star v ⬝ᵥ (rfCovMatrix φ T).mulVec v := hZ.dotProduct_mulVec_nonneg v
    have h2 : 0 < star v ⬝ᵥ (lam • (1 : Matrix (Fin D) (Fin D) ℝ)).mulVec v :=
      hI.dotProduct_mulVec_pos hv
    linarith

end RandomFeatureCov

end Papers.arxiv_2107_06658
