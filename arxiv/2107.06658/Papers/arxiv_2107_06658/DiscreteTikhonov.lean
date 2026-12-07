module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.RandomFeatureCov

import Mathlib.Analysis.RCLike.Basic

/-!
# Discrete-Time Tikhonov-Regularized Linear Inverse Problem (`arXiv:2107.06658`)

Formalizes Section 5.1.2 (`\label{eq:Jd_rfrc}`) of Matthew E. Levine and Andrew M. Stuart,
*A Framework for Machine Learning of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`):
discrete-time empirical feature covariance `Z_K`, cross-covariance `Y_K`, discrete-time Tikhonov
objective `𝒥_K(C)`, positive semidefiniteness of `Z_K`, and existence and uniqueness of the
global minimizer satisfying `(2 Z_K + λ I) C*ᵀ = 2 Y_K`.

## Main declarations

* `Papers.arxiv_2107_06658.discreteRfCovMatrix`,
  `Papers.arxiv_2107_06658.discreteRfCrossMatrix`: discrete covariances `Z_K, Y_K`.
* `Papers.arxiv_2107_06658.discreteTikhonovLoss`: discrete Tikhonov loss `\label{eq:Jd_rfrc}`.
* `Papers.arxiv_2107_06658.discreteRfCovMatrix_transpose`,
  `Papers.arxiv_2107_06658.posSemidef_discreteRfCovMatrix`: symmetry and positive
  semidefiniteness of `Z_K`.
* `Papers.arxiv_2107_06658.existsUnique_globalMinimizer_discreteTikhonovLoss`: existence and
  uniqueness of the global minimizer satisfying `(2 Z_K + λ I) C*ᵀ = 2 Y_K`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.1.2 (`\label{eq:Jd_rfrc}`): `discreteRfCovMatrix`, `discreteRfCrossMatrix`,
  `discreteTikhonovLoss`, `existsUnique_globalMinimizer_discreteTikhonovLoss` (note that
  `\label{eq:Jd_rfrc}` omits the `1/2` factor on the empirical sum while keeping `λ / 2`, so the
  exact optimality equation is `(2 Z_K + λ I) C*ᵀ = 2 Y_K`).
-/

@[expose] public section

noncomputable section

open Finset Matrix WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section DiscreteTikhonov

variable {dx D : ℕ}

/-- Discrete-time feature covariance `Z_K = K⁻¹ ∑_{k=0}^{K-1} φ_k ⊗ φ_k` (Section 5.1.2). -/
def discreteRfCovMatrix {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (φ k).ofLp j

/-- Definitional unfolding of `discreteRfCovMatrix`. -/
theorem discreteRfCovMatrix_def {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D)) :
    discreteRfCovMatrix φ =
      Matrix.of fun i j ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (φ k).ofLp j :=
  rfl

@[simp, grind =]
theorem discreteRfCovMatrix_apply {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (i j : Fin D) :
    discreteRfCovMatrix φ i j = (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (φ k).ofLp j :=
  rfl

/-- Discrete-time cross-covariance `Y_K = K⁻¹ ∑_{k=0}^{K-1} φ_k ⊗ y_k` (Section 5.1.2). -/
def discreteRfCrossMatrix {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (y : Fin K → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin D) (Fin dx) ℝ :=
  Matrix.of fun i j ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (y k).ofLp j

/-- Definitional unfolding of `discreteRfCrossMatrix`. -/
theorem discreteRfCrossMatrix_def {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (y : Fin K → EuclideanSpace ℝ (Fin dx)) :
    discreteRfCrossMatrix φ y =
      Matrix.of fun i j ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (y k).ofLp j :=
  rfl

@[simp, grind =]
theorem discreteRfCrossMatrix_apply {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (y : Fin K → EuclideanSpace ℝ (Fin dx)) (i : Fin D) (j : Fin dx) :
    discreteRfCrossMatrix φ y i j = (K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (y k).ofLp j :=
  rfl

/-- Discrete-time Tikhonov objective (Section 5.1.2, `\label{eq:Jd_rfrc}`):
`𝒥_K(C) = K⁻¹ ∑_{k=0}^{K-1} ‖y_k - C φ_k‖₂² + (λ / 2) ‖C‖_F²`. -/
def discreteTikhonovLoss {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (y : Fin K → EuclideanSpace ℝ (Fin dx)) (lam : ℝ) (C : Matrix (Fin dx) (Fin D) ℝ) : ℝ :=
  (K : ℝ)⁻¹ * (∑ k : Fin K, ‖y k - C.toEuclideanLin (φ k)‖ ^ 2) +
    (lam / 2) * frobeniusNormSq C

/-- Definitional unfolding of `discreteTikhonovLoss`. -/
theorem discreteTikhonovLoss_def {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D))
    (y : Fin K → EuclideanSpace ℝ (Fin dx)) (lam : ℝ) (C : Matrix (Fin dx) (Fin D) ℝ) :
    discreteTikhonovLoss φ y lam C =
      (K : ℝ)⁻¹ * (∑ k : Fin K, ‖y k - C.toEuclideanLin (φ k)‖ ^ 2) +
        (lam / 2) * frobeniusNormSq C :=
  rfl

/-- Symmetry of `discreteRfCovMatrix`. -/
theorem discreteRfCovMatrix_transpose {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D)) :
    (discreteRfCovMatrix φ)ᵀ = discreteRfCovMatrix φ := by
  ext i j
  simp only [Matrix.transpose_apply, discreteRfCovMatrix_apply, mul_comm ((φ _).ofLp j)]

/-- Positive semidefiniteness of `discreteRfCovMatrix`. -/
theorem posSemidef_discreteRfCovMatrix {K : ℕ} (φ : Fin K → EuclideanSpace ℝ (Fin D)) :
    (discreteRfCovMatrix φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact discreteRfCovMatrix_transpose φ
  · simp only [star_trivial]
    have hq : v ⬝ᵥ (discreteRfCovMatrix φ).mulVec v =
        (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ i : Fin D, v i * (φ k).ofLp i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, discreteRfCovMatrix_apply]
      calc
        ∑ i : Fin D, v i * ∑ j : Fin D,
            ((K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (φ k).ofLp j) * v j
            = (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin D, ∑ j : Fin D,
                (v i * (φ k).ofLp i) * (v j * (φ k).ofLp j) := by
          rw [Finset.mul_sum]
          calc
            ∑ i : Fin D, v i * ∑ j : Fin D,
                ((K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp i * (φ k).ofLp j) * v j
                = ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin K,
                    (K : ℝ)⁻¹ * ((v i * (φ k).ofLp i) * (v j * (φ k).ofLp j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ i : Fin D, ∑ k : Fin K, ∑ j : Fin D,
                    (K : ℝ)⁻¹ * ((v i * (φ k).ofLp i) * (v j * (φ k).ofLp j)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k : Fin K, ∑ i : Fin D, ∑ j : Fin D,
                    (K : ℝ)⁻¹ * ((v i * (φ k).ofLp i) * (v j * (φ k).ofLp j)) := Finset.sum_comm
            _ = ∑ k : Fin K, (K : ℝ)⁻¹ * ∑ i : Fin D, ∑ j : Fin D,
                    (v i * (φ k).ofLp i) * (v j * (φ k).ofLp j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [← Finset.mul_sum]
        _ = (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ i : Fin D, v i * (φ k).ofLp i) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    rw [hq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Existence and uniqueness of the global minimizer for discrete-time Tikhonov regression**
(Section 5.1.2, `\label{eq:Jd_rfrc}`): note that because `\label{eq:Jd_rfrc}` omits the `1/2`
factor on the empirical sum while retaining `λ / 2` on `‖C‖²`, the exact normal equation is
`(2 Z_K + λ I) C*ᵀ = 2 Y_K` (equivalently `(Z_K + (λ / 2) I) C*ᵀ = Y_K`). -/
theorem existsUnique_globalMinimizer_discreteTikhonovLoss {K : ℕ}
    (φ : Fin K → EuclideanSpace ℝ (Fin D)) (y : Fin K → EuclideanSpace ℝ (Fin dx))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! Cstar : Matrix (Fin dx) (Fin D) ℝ,
      (∀ C : Matrix (Fin dx) (Fin D) ℝ,
        discreteTikhonovLoss φ y lam Cstar ≤ discreteTikhonovLoss φ y lam C) ∧
      ((2 : ℝ) • discreteRfCovMatrix φ + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) * Cstarᵀ =
        (2 : ℝ) • discreteRfCrossMatrix φ y := by
  let Z := discreteRfCovMatrix φ
  let Y := discreteRfCrossMatrix φ y
  let M : Matrix (Fin D) (Fin D) ℝ := (2 : ℝ) • Z + lam • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hM : M.PosDef := by
    have hZ : Z.PosSemidef := posSemidef_discreteRfCovMatrix φ
    have hZ2 : ((2 : ℝ) • Z).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hZ.isHermitian.eq])
        fun v ↦ by
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg (by norm_num) (hZ.dotProduct_mulVec_nonneg v)
    have hI := posDef_smul_one (n := D) hlam
    exact Matrix.PosDef.of_dotProduct_mulVec_pos (hZ2.isHermitian.add hI.isHermitian) fun v hv ↦ by
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 : 0 ≤ star v ⬝ᵥ ((2 : ℝ) • Z).mulVec v := hZ2.dotProduct_mulVec_nonneg v
      have h2 : 0 < star v ⬝ᵥ (lam • (1 : Matrix (Fin D) (Fin D) ℝ)).mulVec v :=
        hI.dotProduct_mulVec_pos hv
      linarith
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hMt : Mᵀ = M := by
    dsimp only [M, Z]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      discreteRfCovMatrix_transpose]
  have hexp (C H : Matrix (Fin dx) (Fin D) ℝ) :
      discreteTikhonovLoss φ y lam (C + H) - discreteTikhonovLoss φ y lam C =
        frobeniusInner (C * M - (2 : ℝ) • Yᵀ) H +
        (K : ℝ)⁻¹ * (∑ k : Fin K, ‖H.toEuclideanLin (φ k)‖ ^ 2) +
        (lam / 2) * frobeniusNormSq H := by
    rw [discreteTikhonovLoss_def, discreteTikhonovLoss_def]
    have hsum_diff :
        (∑ k : Fin K, ‖y k - (C + H).toEuclideanLin (φ k)‖ ^ 2) -
          (∑ k : Fin K, ‖y k - C.toEuclideanLin (φ k)‖ ^ 2) =
        2 * (∑ k : Fin K, ⟪C.toEuclideanLin (φ k), H.toEuclideanLin (φ k)⟫_ℝ) -
          2 * (∑ k : Fin K, ⟪y k, H.toEuclideanLin (φ k)⟫_ℝ) +
          ∑ k : Fin K, ‖H.toEuclideanLin (φ k)‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hpt (k : Fin K) :
          ‖y k - (C + H).toEuclideanLin (φ k)‖ ^ 2 - ‖y k - C.toEuclideanLin (φ k)‖ ^ 2 =
            2 * ⟪C.toEuclideanLin (φ k), H.toEuclideanLin (φ k)⟫_ℝ -
              2 * ⟪y k, H.toEuclideanLin (φ k)⟫_ℝ + ‖H.toEuclideanLin (φ k)‖ ^ 2 := by
        have hlin : (C + H).toEuclideanLin (φ k) =
            C.toEuclideanLin (φ k) + H.toEuclideanLin (φ k) := by
          simp [Matrix.toEuclideanLin]
        rw [hlin, sub_add_eq_sub_sub, norm_sub_sq_real, inner_sub_left]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hCH : (K : ℝ)⁻¹ * (∑ k : Fin K, ⟪C.toEuclideanLin (φ k), H.toEuclideanLin (φ k)⟫_ℝ) =
        frobeniusInner (C * Z) H := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, frobeniusInner_def, Matrix.mul_apply,
        Z, discreteRfCovMatrix_apply]
      calc
        (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin dx,
            (∑ j : Fin D, H i j * (φ k).ofLp j) * (∑ l : Fin D, C i l * (φ k).ofLp l)
            = ∑ i : Fin dx, ∑ j : Fin D, ∑ l : Fin D, ∑ k : Fin K,
                (K : ℝ)⁻¹ * (H i j * C i l * ((φ k).ofLp l * (φ k).ofLp j)) := by
          rw [Finset.mul_sum]
          calc
            ∑ k : Fin K, (K : ℝ)⁻¹ * ∑ i : Fin dx,
                (∑ j : Fin D, H i j * (φ k).ofLp j) * (∑ l : Fin D, C i l * (φ k).ofLp l)
                = ∑ i : Fin dx, ∑ k : Fin K,
                    (K : ℝ)⁻¹ * ((∑ j : Fin D, H i j * (φ k).ofLp j) *
                      (∑ l : Fin D, C i l * (φ k).ofLp l)) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = ∑ i : Fin dx, ∑ k : Fin K, ∑ j : Fin D, ∑ l : Fin D,
                    (K : ℝ)⁻¹ * (H i j * C i l * ((φ k).ofLp l * (φ k).ofLp j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
            _ = ∑ i : Fin dx, ∑ j : Fin D, ∑ k : Fin K, ∑ l : Fin D,
                    (K : ℝ)⁻¹ * (H i j * C i l * ((φ k).ofLp l * (φ k).ofLp j)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin dx, ∑ j : Fin D,
              (∑ l : Fin D, C i l * ((K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp l * (φ k).ofLp j)) *
                H i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hyH : (K : ℝ)⁻¹ * (∑ k : Fin K, ⟪y k, H.toEuclideanLin (φ k)⟫_ℝ) =
        frobeniusInner H Yᵀ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, frobeniusInner_def, Matrix.transpose_apply,
        Y, discreteRfCrossMatrix_apply]
      rw [Finset.mul_sum]
      calc
        ∑ k : Fin K, (K : ℝ)⁻¹ * ∑ i : Fin dx,
            (∑ j : Fin D, H i j * (φ k).ofLp j) * (y k).ofLp i
            = ∑ i : Fin dx, ∑ k : Fin K, ∑ j : Fin D,
                (K : ℝ)⁻¹ * (H i j * ((φ k).ofLp j * (y k).ofLp i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin dx, ∑ j : Fin D, ∑ k : Fin K,
                (K : ℝ)⁻¹ * (H i j * ((φ k).ofLp j * (y k).ofLp i)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin dx, ∑ j : Fin D, H i j *
                ((K : ℝ)⁻¹ * ∑ k : Fin K, (φ k).ofLp j * (y k).ofLp i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hnorm_frob := frobeniusNormSq_add_sub C H
    have hCM : frobeniusInner (C * M - (2 : ℝ) • Yᵀ) H =
        2 * frobeniusInner (C * Z) H + lam * frobeniusInner C H - 2 * frobeniusInner H Yᵀ := by
      simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, frobeniusInner_def,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin dx, ∑ j : Fin D, (2 * (C * Z) i j + lam * C i j - 2 * Yᵀ i j) * H i j
            = ∑ i : Fin dx, ∑ j : Fin D,
                ((2 * ((C * Z) i j * H i j) + lam * (C i j * H i j)) - 2 * (H i j * Yᵀ i j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (K : ℝ)⁻¹ * (∑ k : Fin K, ‖y k - (C + H).toEuclideanLin (φ k)‖ ^ 2) +
          lam / 2 * frobeniusNormSq (C + H) -
          ((K : ℝ)⁻¹ * (∑ k : Fin K, ‖y k - C.toEuclideanLin (φ k)‖ ^ 2) +
            lam / 2 * frobeniusNormSq C)
          = (K : ℝ)⁻¹ * ((∑ k : Fin K, ‖y k - (C + H).toEuclideanLin (φ k)‖ ^ 2) -
              (∑ k : Fin K, ‖y k - C.toEuclideanLin (φ k)‖ ^ 2)) +
            lam / 2 * (frobeniusNormSq (C + H) - frobeniusNormSq C) := by ring
      _ = 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ⟪C.toEuclideanLin (φ k), H.toEuclideanLin (φ k)⟫_ℝ) -
            2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ⟪y k, H.toEuclideanLin (φ k)⟫_ℝ) +
            (K : ℝ)⁻¹ * (∑ k : Fin K, ‖H.toEuclideanLin (φ k)‖ ^ 2) +
            lam * frobeniusInner C H + lam / 2 * frobeniusNormSq H := by
        rw [hsum_diff, hnorm_frob]; ring
      _ = frobeniusInner (C * M - (2 : ℝ) • Yᵀ) H +
            (K : ℝ)⁻¹ * (∑ k : Fin K, ‖H.toEuclideanLin (φ k)‖ ^ 2) +
            (lam / 2) * frobeniusNormSq H := by
        rw [hCH, hyH, hCM]; ring
  let Cstar : Matrix (Fin dx) (Fin D) ℝ := (M⁻¹ * ((2 : ℝ) • Y))ᵀ
  have hnorm : M * Cstarᵀ = (2 : ℝ) • Y := by
    simp only [Cstar, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
  have hCMstar : Cstar * M - (2 : ℝ) • Yᵀ = 0 := by
    rw [sub_eq_zero]
    have ht := congrArg Matrix.transpose hnorm
    simpa only [Matrix.transpose_mul, hMt, Matrix.transpose_transpose,
      Matrix.transpose_smul] using ht
  refine ⟨Cstar, ⟨fun C ↦ ?_, hnorm⟩, ?_⟩
  · have h := hexp Cstar (C - Cstar)
    rw [add_sub_cancel, hCMstar] at h
    have hzero : frobeniusInner (0 : Matrix (Fin dx) (Fin D) ℝ) (C - Cstar) = 0 := by
      simp [frobeniusInner_def]
    rw [hzero, zero_add] at h
    have hnn1 : 0 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖(C - Cstar).toEuclideanLin (φ k)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ lam / 2 * frobeniusNormSq (C - Cstar) :=
      mul_nonneg (by positivity) (frobeniusNormSq_nonneg _)
    linarith
  · rintro C ⟨_, hC⟩
    have hMC : M * Cᵀ = M * Cstarᵀ := hC.trans hnorm.symm
    have htr : Cᵀ = Cstarᵀ := by
      have := congrArg (fun X ↦ M⁻¹ * X) hMC
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul] using this
    simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose htr

end DiscreteTikhonov

end Papers.arxiv_2107_06658
