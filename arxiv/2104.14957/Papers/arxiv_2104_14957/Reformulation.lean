module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Defs
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Equivalence of Original and Augmented Reformulated GMM Log-Likelihoods

Formalizes Section 2.2 (`RiemSetting_GMM.tex`, eqs. (3)–(7) and Theorem 1 `\label{Th: equiv_opt}`)
of Sembach, Burgard, and Schulz (2021), establishing the block-congruence and Schur-complement
properties of the Hosseini–Sra augmented covariance embedding `embedCovMatrix`, the exact
preservation of log-likelihood under `embedParams`, the Schur-complement upper bound for general
`(d + 1) × (d + 1)` positive-definite matrices, and the equivalence of local maxima between the
original GMM log-likelihood `gmmLogLik` and the reformulated log-likelihood `reformulatedLogLik`.

## Main declarations

- **Block congruence & embedding**: `isSymm_embedCovMatrix`, `posDef_embedCovMatrix_iff`,
  `det_embedCovMatrix`, `inv_embedCovMatrix`, `qGaussian_augObs_embedCovMatrix`,
  `softmaxWeight_embedEta`, `embedEta_softmaxWeight`, `reformulatedLogLik_embedParams_eq`.
- **Schur-complement decomposition**: `schurMean`, `schurCov`, `posDef_schurCov`,
  `det_eq_mul_det_schurCov`, `qGaussian_augObs_eq_mul_gaussianDensity_schur`,
  `qGaussian_augObs_le_gaussianDensity_schur`, `qGaussian_augObs_lt_gaussianDensity_schur`.
- **Theorem 1**: `isLocalMax_original_of_isLocalMax_reformulated`,
  `isLocalMax_reformulated_embedParams_of_isLocalMax_original`.

## Source correspondence

- `Chapters/RiemSetting_GMM.tex`:
  - Eqs. (3)–(7), `\label{opt_ref}`–`\label{ref_2}`: `qGaussian_augObs_embedCovMatrix`,
    `softmaxWeight_embedEta`, `reformulatedLogLik_embedParams_eq`.
  - Theorem 1: `isLocalMax_original_of_isLocalMax_reformulated`,
    `isLocalMax_reformulated_embedParams_of_isLocalMax_original`.

## Formalization Notes

None for Section 2.2 (`Th: equiv_opt`).
-/

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology

namespace Papers.arxiv_2104_14957

/-! ### Local Unfolding Lemmas for `Defs` Symbols -/

section DefsUnfold

private lemma isOpenSimplex_iff {K : ℕ} (α : Fin K → ℝ) :
    IsOpenSimplex α ↔ (∀ j, 0 < α j) ∧ ∑ j, α j = 1 := Iff.rfl

private lemma gmmDensity_def {d K : ℕ} (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gmmDensity α μ cov x = ∑ j, α j * gaussianDensity (μ j) (cov j) x := rfl

private lemma gmmLogLik_def {d K m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    gmmLogLik x α μ cov = ∑ i, Real.log (gmmDensity α μ cov (x i)) := rfl

private lemma embedCovMatrix_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    embedCovMatrix μ cov =
      Matrix.of (Fin.lastCases (Fin.lastCases 1 μ.ofLp)
        fun i ↦ Fin.lastCases (μ.ofLp i) fun j ↦ cov i j + μ.ofLp i * μ.ofLp j) := rfl

private lemma embedEta_def {K : ℕ} (α : Fin K → ℝ) (r : Fin (K - 1)) :
    embedEta α r = Real.log (α ⟨r.1, Nat.lt_of_lt_pred r.2⟩ / α ⟨K - 1, by
      have : r.1 < K - 1 := r.2
      omega⟩) := rfl

private lemma embedParams_def {d K : ℕ} (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    embedParams α μ cov = (fun j ↦ embedCovMatrix (μ j) (cov j), embedEta α) := rfl

end DefsUnfold

/-! ### Block Congruence Helpers for `(d + 1) × (d + 1)` Matrices -/

section BlockHelpers

private lemma last_ne_castSucc {d : ℕ} (j : Fin d) : Fin.last d ≠ j.castSucc :=
  (Fin.castSucc_lt_last j).ne'

/-- Upper-triangular unit shear matrix
$\begin{pmatrix} I_d & \mu \\ 0 & 1 \end{pmatrix} \in \mathbb{R}^{(d+1)\times(d+1)}$. -/
private def embedShift {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0))
    fun i ↦ Fin.lastCases (μ.ofLp i) fun j ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j)

/-- Block-diagonal matrix
$\begin{pmatrix} \Sigma & 0 \\ 0 & s \end{pmatrix} \in \mathbb{R}^{(d+1)\times(d+1)}$. -/
private def schurBlockDiag {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases s (fun _ ↦ 0))
    fun i ↦ Fin.lastCases 0 fun j ↦ cov i j)

private lemma embedShift_mul_neg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    embedShift μ * embedShift (-μ) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [embedShift, Matrix.one_apply, last_ne_castSucc]

private lemma embedShift_neg_mul {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    embedShift (-μ) * embedShift μ = 1 := by
  simpa using embedShift_mul_neg (-μ)

private lemma det_embedShift {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    (embedShift μ).det = 1 := by
  have htri : (embedShift μ).BlockTriangular id := by
    intro a b hab
    change b < a at hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact False.elim (lt_irrefl _ hab)
      | cast j => simp [embedShift]
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact False.elim (not_lt.mpr (Fin.le_last i.castSucc) hab)
      | cast j =>
        have hij : i ≠ j := (Fin.castSucc_lt_castSucc_iff.mp hab).ne'
        simp [embedShift, Matrix.one_apply, hij]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  simp [embedShift]

private lemma det_schurBlockDiag {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    (schurBlockDiag cov s).det = s * cov.det := by
  let e : Fin d ⊕ Unit ≃ Fin (d + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last d)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun a ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) a }
  have hblk : Matrix.reindex e e
      (Matrix.fromBlocks cov 0 0 (Matrix.diagonal fun _ : Unit ↦ s)) =
      schurBlockDiag cov s := by
    ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
      simp [e, schurBlockDiag]
  rw [← hblk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, Fintype.prod_unique, mul_comm]

private lemma schurBlockDiag_mul {d : ℕ} (cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ) (s₁ s₂ : ℝ) :
    schurBlockDiag cov₁ s₁ * schurBlockDiag cov₂ s₂ = schurBlockDiag (cov₁ * cov₂) (s₁ * s₂) := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [schurBlockDiag, Matrix.mul_apply]

private lemma schurBlockDiag_one {d : ℕ} :
    schurBlockDiag (1 : Matrix (Fin d) (Fin d) ℝ) 1 = 1 := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [schurBlockDiag, Matrix.one_apply, last_ne_castSucc]

private lemma posDef_schurBlockDiag_iff {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    (schurBlockDiag cov s).PosDef ↔ cov.PosDef ∧ 0 < s := by
  have hquad : ∀ v : Fin (d + 1) → ℝ,
      v ⬝ᵥ (schurBlockDiag cov s *ᵥ v) =
        (fun i : Fin d ↦ v i.castSucc) ⬝ᵥ (cov *ᵥ fun i : Fin d ↦ v i.castSucc) +
          s * (v (Fin.last d)) ^ 2 := by
    intro v
    simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.lastCases_last,
      Fin.lastCases_castSucc, schurBlockDiag, Matrix.of_apply]
    ring_nf
    simp [Finset.mul_sum, mul_comm, mul_left_comm]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hcov, hs⟩ ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      have := h.isHermitian.apply i.castSucc j.castSucc
      simpa [schurBlockDiag] using this
    · let v : Fin (d + 1) → ℝ := Fin.snoc u 0
      have hv : v ≠ 0 := by
        intro hv0
        apply hu
        ext i
        simpa [v] using congr_fun hv0 i.castSucc
      have hpos := h.dotProduct_mulVec_pos hv
      rw [star_trivial, hquad] at hpos
      simpa [v] using hpos
  · simpa [schurBlockDiag] using h.diag_pos (i := Fin.last d)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rfl
      · simp [schurBlockDiag]
      · simp [schurBlockDiag]
      · have hij : cov j i = cov i j := by simpa using hcov.isHermitian.apply i j
        simp [schurBlockDiag, hij]
    · rw [star_trivial, hquad]
      by_cases hu : (fun i : Fin d ↦ v i.castSucc) = 0
      · have hlast : v (Fin.last d) ≠ 0 := by
          intro hlast0
          apply hv
          ext a
          refine Fin.lastCases hlast0 (fun i ↦ congr_fun hu i) a
        rw [hu, mulVec_zero, dotProduct_zero, zero_add]
        exact mul_pos hs (sq_pos_of_ne_zero hlast)
      · exact add_pos_of_pos_of_nonneg (by simpa using hcov.dotProduct_mulVec_pos hu)
          (mul_nonneg (le_of_lt hs) (sq_nonneg _))

private lemma posDef_congruence_embedShift_iff {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (embedShift μ * D * (embedShift μ)ᵀ).PosDef ↔ D.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hvec : Function.Injective (embedShift (-μ)).vecMul := by
      intro u v huv
      have := congr_arg (fun w ↦ w ᵥ* embedShift μ) huv
      simpa [Matrix.vecMul_vecMul, embedShift_neg_mul] using this
    have h1 := h.mul_mul_conjTranspose_same hvec
    have heq : embedShift (-μ) * (embedShift μ * D * (embedShift μ)ᵀ) * (embedShift (-μ))ᴴ = D := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      calc embedShift (-μ) * (embedShift μ * D * (embedShift μ)ᵀ) * (embedShift (-μ))ᵀ
          = (embedShift (-μ) * embedShift μ) * D * ((embedShift μ)ᵀ * (embedShift (-μ))ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * D * 1ᵀ := by
            rw [← Matrix.transpose_mul, embedShift_neg_mul]
        _ = D := by simp
    rwa [heq] at h1
  · have hvec : Function.Injective (embedShift μ).vecMul := by
      intro u v huv
      have := congr_arg (fun w ↦ w ᵥ* embedShift (-μ)) huv
      simpa [Matrix.vecMul_vecMul, embedShift_mul_neg] using this
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same hvec

private lemma inv_congruence_embedShift {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : IsUnit cov.det) {s : ℝ} (hs : s ≠ 0) :
    (embedShift μ * schurBlockDiag cov s * (embedShift μ)ᵀ)⁻¹ =
      (embedShift (-μ))ᵀ * schurBlockDiag cov⁻¹ s⁻¹ * embedShift (-μ) := by
  apply Matrix.inv_eq_right_inv
  have hD : schurBlockDiag cov s * schurBlockDiag cov⁻¹ s⁻¹ = 1 := by
    rw [schurBlockDiag_mul, Matrix.mul_nonsing_inv _ hcov, mul_inv_cancel₀ hs, schurBlockDiag_one]
  calc (embedShift μ * schurBlockDiag cov s * (embedShift μ)ᵀ) *
        ((embedShift (-μ))ᵀ * schurBlockDiag cov⁻¹ s⁻¹ * embedShift (-μ))
      = embedShift μ * (schurBlockDiag cov s *
          ((embedShift μ)ᵀ * (embedShift (-μ))ᵀ) * schurBlockDiag cov⁻¹ s⁻¹) *
          embedShift (-μ) := by
        simp only [Matrix.mul_assoc]
    _ = embedShift μ * (schurBlockDiag cov s * schurBlockDiag cov⁻¹ s⁻¹) * embedShift (-μ) := by
        rw [← Matrix.transpose_mul, embedShift_neg_mul, Matrix.transpose_one, Matrix.mul_one]
    _ = embedShift μ * 1 * embedShift (-μ) := by rw [hD]
    _ = 1 := by rw [Matrix.mul_one, embedShift_mul_neg]

private lemma embedShift_neg_mulVec_augObs {d : ℕ}
    (μ x : EuclideanSpace ℝ (Fin d)) :
    embedShift (-μ) *ᵥ augObs x = Fin.snoc (x.ofLp - μ.ofLp) 1 := by
  ext a
  rw [augObs_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [embedShift]
  · simp [embedShift, Matrix.one_apply, sub_eq_add_neg]

private lemma augObs_quadForm_congruence {d : ℕ}
    (μ x : EuclideanSpace ℝ (Fin d))
    (covInv : Matrix (Fin d) (Fin d) ℝ) (sInv : ℝ) :
    augObs x ⬝ᵥ
        (((embedShift (-μ))ᵀ * schurBlockDiag covInv sInv * embedShift (-μ)) *ᵥ augObs x) =
      (x.ofLp - μ.ofLp) ⬝ᵥ (covInv *ᵥ (x.ofLp - μ.ofLp)) + sInv := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, embedShift_neg_mulVec_augObs]
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.lastCases_last,
    Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc, schurBlockDiag, Matrix.of_apply]
  ring_nf
  simp [Finset.mul_sum, mul_left_comm]

end BlockHelpers

/-! ### Properties of the Parameter Embedding `embedCovMatrix`, `embedEta`, and `embedParams` -/

section EmbeddingProperties

/-- `embedCovMatrix μ cov` is symmetric if and only if `cov` is symmetric. -/
theorem isSymm_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (embedCovMatrix μ cov).IsSymm ↔ cov.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have := h.apply i.castSucc j.castSucc
    simpa [embedCovMatrix_def, add_comm, mul_comm] using this
  · ext a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · rfl
    · simp [embedCovMatrix_def]
    · simp [embedCovMatrix_def]
    · simp [embedCovMatrix_def, h.apply i j, mul_comm]

private lemma embedCovMatrix_eq_mul {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    embedCovMatrix μ cov = embedShift μ * schurBlockDiag cov 1 * (embedShift μ)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    simp [embedCovMatrix_def, embedShift, schurBlockDiag, Matrix.one_apply]

/-- `embedCovMatrix μ cov` is positive definite if and only if `cov` is positive definite
(`RiemSetting_GMM.tex`, eq. (`ref_1`)). -/
theorem posDef_embedCovMatrix_iff {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (embedCovMatrix μ cov).PosDef ↔ cov.PosDef := by
  rw [embedCovMatrix_eq_mul, posDef_congruence_embedShift_iff, posDef_schurBlockDiag_iff]
  simp

/-- The determinant of the augmented covariance matrix equals $\det(\Sigma)$:
$\det(S(\mu, \Sigma)) = \det(\Sigma)$. -/
theorem det_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    (embedCovMatrix μ cov).det = cov.det := by
  rw [embedCovMatrix_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_embedShift, det_schurBlockDiag]
  ring

/-- Explicit block inverse of $S(\mu, \Sigma)$ when $\Sigma$ is nonsingular:
$S(\mu, \Sigma)^{-1} =
\begin{pmatrix} \Sigma^{-1} & -\Sigma^{-1}\mu \\
-\mu^T \Sigma^{-1} & 1 + \mu^T \Sigma^{-1}\mu \end{pmatrix}$. -/
theorem inv_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : IsUnit cov.det) :
    (embedCovMatrix μ cov)⁻¹ =
      Matrix.of (Fin.lastCases
        (Fin.lastCases (1 + μ.ofLp ⬝ᵥ (cov⁻¹ *ᵥ μ.ofLp)) fun j ↦ -(μ.ofLp ᵥ* cov⁻¹) j)
        fun i ↦ Fin.lastCases (-(cov⁻¹ *ᵥ μ.ofLp) i) fun j ↦ cov⁻¹ i j) := by
  rw [embedCovMatrix_eq_mul, inv_congruence_embedShift μ hcov one_ne_zero, inv_one]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp only [embedShift, schurBlockDiag, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, WithLp.ofLp_neg, Pi.neg_apply, mulVec, dotProduct,
      mul_zero, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, mul_one]
    rw [add_comm _ 1, add_right_inj]
    simp only [add_zero, neg_mul, mul_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp [embedShift, schurBlockDiag, Matrix.one_apply, Matrix.vecMul, dotProduct]
  · simp [embedShift, schurBlockDiag, Matrix.one_apply, Matrix.mulVec, dotProduct]
  · simp [embedShift, schurBlockDiag, Matrix.one_apply]

/-- Exact Gaussian factor identity (`RiemSetting_GMM.tex`, eqs. (4)–(6)):
$q_{\mathcal{N}}((x, 1)^T; S(\mu, \Sigma)) = p_{\mathcal{N}}(x; \mu, \Sigma)$. -/
theorem qGaussian_augObs_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qGaussian (augObs x) (embedCovMatrix μ cov) = gaussianDensity μ cov x := by
  rw [qGaussian_def, gaussianDensity_def, det_embedCovMatrix]
  by_cases hdet : cov.det = 0
  · have hhalf : (-(1 : ℝ) / 2) ≠ 0 := by norm_num
    simp [hdet, Real.zero_rpow hhalf]
  · have hunit : IsUnit cov.det := Ne.isUnit hdet
    rw [embedCovMatrix_eq_mul, inv_congruence_embedShift μ hunit one_ne_zero, inv_one,
      augObs_quadForm_congruence]
    congr 2
    ring

/-- Left inverse of `embedEta` on the open probability simplex $\Delta_K$:
$\alpha(\eta(\alpha)) = \alpha$ (`RiemSetting_GMM.tex`, eq. (`ref_2`)). -/
theorem softmaxWeight_embedEta {K : ℕ} {α : Fin K → ℝ} (hα : IsOpenSimplex α) :
    softmaxWeight (embedEta α) = α := by
  have hK : 1 ≤ K := by
    by_contra hK0
    have hKeq : K = 0 := by omega
    subst hKeq
    simpa [isOpenSimplex_iff] using hα.2
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  have hlast_pos : 0 < α lastIdx := hα.1 lastIdx
  have hlast_ne : α lastIdx ≠ 0 := ne_of_gt hlast_pos
  have hexp_eq : ∀ j : Fin K, Real.exp (fullEta (embedEta α) j) = α j / α lastIdx := by
    intro j
    by_cases hj : j.1 < K - 1
    · have hval : fullEta (embedEta α) j = embedEta α ⟨j.1, hj⟩ := by
        rw [fullEta_def]
        split_ifs
        rfl
      rw [hval, embedEta_def]
      have hj_eq : (⟨j.1, Nat.lt_of_lt_pred hj⟩ : Fin K) = j := Fin.ext rfl
      rw [hj_eq]
      exact Real.exp_log (div_pos (hα.1 j) hlast_pos)
    · have hval : fullEta (embedEta α) j = 0 := by
        rw [fullEta_def]
        split_ifs
        rfl
      have hj_eq : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
      rw [hval, Real.exp_zero, hj_eq, div_self hlast_ne]
  have hsum : ∑ k : Fin K, Real.exp (fullEta (embedEta α) k) = 1 / α lastIdx := by
    simp_rw [hexp_eq, ← Finset.sum_div, hα.2]
  ext j
  rw [softmaxWeight_def, hexp_eq j, hsum, div_div_div_cancel_right₀ hlast_ne, div_one]

/-- Right inverse of `embedEta`: $\eta(\alpha(\eta)) = \eta$ for $K \ge 1$. -/
theorem embedEta_softmaxWeight {K : ℕ} [NeZero K] (η : Fin (K - 1) → ℝ) :
    embedEta (softmaxWeight η) = η := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  have hZ : 0 < ∑ k : Fin K, Real.exp (fullEta η k) := sum_exp_fullEta_pos η
  have hZ_ne : ∑ k : Fin K, Real.exp (fullEta η k) ≠ 0 := ne_of_gt hZ
  have hlast_not : ¬ lastIdx.1 < K - 1 := by simp [lastIdx]
  have hlast0 : fullEta η lastIdx = 0 := by
    rw [fullEta_def]
    split_ifs
    rfl
  ext r
  have hr_lt : (⟨r.1, Nat.lt_of_lt_pred r.2⟩ : Fin K).1 < K - 1 := r.2
  have hr0 : fullEta η ⟨r.1, Nat.lt_of_lt_pred r.2⟩ = η r := by
    rw [fullEta_def]
    split_ifs
    rfl
  rw [embedEta_def, softmaxWeight_def, softmaxWeight_def]
  change Real.log
    ((Real.exp (fullEta η ⟨r.1, Nat.lt_of_lt_pred r.2⟩) / ∑ k, Real.exp (fullEta η k)) /
      (Real.exp (fullEta η lastIdx) / ∑ k, Real.exp (fullEta η k))) = η r
  rw [hlast0, hr0, Real.exp_zero, one_div, div_inv_eq_mul, div_mul_cancel₀ _ hZ_ne, Real.log_exp]

/-- Exact equality of original and reformulated log-likelihoods under parameter embedding
(`RiemSetting_GMM.tex`, eqs. (3)–(7)):
$\hat{\mathcal{L}}(\Phi(\alpha, \mu, \Sigma)) = \mathcal{L}(\alpha, \mu, \Sigma)$. -/
theorem reformulatedLogLik_embedParams_eq {d K m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin K → ℝ} (hα : IsOpenSimplex α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (cov : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    reformulatedLogLik x (embedParams α μ cov).1 (embedParams α μ cov).2 =
      gmmLogLik x α μ cov := by
  simp only [reformulatedLogLik_def, gmmLogLik_def, gmmDensity_def, compDensity_def,
    embedParams_def, softmaxWeight_embedEta hα, qGaussian_augObs_embedCovMatrix]

end EmbeddingProperties

/-! ### Schur-Complement Decomposition of General Positive-Definite Matrices -/

section SchurDecomposition

/-- Schur-complement mean $\mu(S) = s^{-1} b \in \mathbb{R}^d$ extracted from
$S = \begin{pmatrix} A & b \\ b^T & s \end{pmatrix} \in \mathbb{R}^{(d+1)\times(d+1)}$. -/
def schurMean {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d)

/-- Schur-complement covariance $\Sigma(S) = A - s^{-1} b b^T \in \mathbb{R}^{d\times d}$
extracted from $S = \begin{pmatrix} A & b \\ b^T & s \end{pmatrix}$. -/
def schurCov {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    S i.castSucc j.castSucc -
      (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) * S j.castSucc (Fin.last d)

/-- Unfolding lemma for `schurMean`. -/
theorem schurMean_def {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    schurMean S = WithLp.toLp 2 fun i : Fin d ↦
      (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) := rfl

/-- Unfolding lemma for `schurCov`. -/
theorem schurCov_def {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    schurCov S = Matrix.of fun i j : Fin d ↦
      S i.castSucc j.castSucc -
        (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) * S j.castSucc (Fin.last d) :=
  rfl

/-- `schurMean` recovers $\mu$ from $S(\mu, \Sigma)$. -/
@[simp]
theorem schurMean_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    schurMean (embedCovMatrix μ cov) = μ := by
  ext i
  simp [schurMean, embedCovMatrix_def]

/-- `schurCov` recovers $\Sigma$ from $S(\mu, \Sigma)$. -/
@[simp]
theorem schurCov_embedCovMatrix {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    schurCov (embedCovMatrix μ cov) = cov := by
  ext i j
  simp [schurCov, embedCovMatrix_def]

/-- Any symmetric matrix $S \in \mathbb{R}^{(d+1)\times(d+1)}$ with $S_{d+1,d+1} = 1$ equals
$S(\mu(S), \Sigma(S))$. -/
theorem embedCovMatrix_schurMean_schurCov {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : S.IsSymm) (hlast : S (Fin.last d) (Fin.last d) = 1) :
    embedCovMatrix (schurMean S) (schurCov S) = S := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp [embedCovMatrix_def, hlast]
  · simpa [embedCovMatrix_def, schurMean, hlast] using hS.apply (Fin.last d) j.castSucc
  · simp [embedCovMatrix_def, schurMean, hlast]
  · simp [embedCovMatrix_def, schurCov, schurMean, hlast]

private lemma schur_eq_mul {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : S.IsSymm) (hs : S (Fin.last d) (Fin.last d) ≠ 0) :
    S = embedShift (schurMean S) * schurBlockDiag (schurCov S) (S (Fin.last d) (Fin.last d)) *
      (embedShift (schurMean S))ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp [embedShift, schurBlockDiag]
  · simp only [embedShift, schurBlockDiag, schurMean, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, WithLp.ofLp_toLp, zero_mul, sum_const_zero, zero_add, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact (hS.apply (Fin.last d) j.castSucc).symm
  · simp only [embedShift, schurBlockDiag, schurMean, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, WithLp.ofLp_toLp, mul_zero, sum_const_zero, zero_add, mul_one]
    rw [mul_comm _ (S (Fin.last d) (Fin.last d)), ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · simp only [embedShift, schurBlockDiag, schurCov, schurMean, Matrix.of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc, WithLp.ofLp_toLp, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_const_zero, zero_add]
    have hcancel :
        (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) *
          S (Fin.last d) (Fin.last d) *
          ((S (Fin.last d) (Fin.last d))⁻¹ * S j.castSucc (Fin.last d)) =
        (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) *
          S j.castSucc (Fin.last d) := by
      calc (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) *
            S (Fin.last d) (Fin.last d) *
            ((S (Fin.last d) (Fin.last d))⁻¹ * S j.castSucc (Fin.last d))
          = (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) *
              (S (Fin.last d) (Fin.last d) * (S (Fin.last d) (Fin.last d))⁻¹) *
              S j.castSucc (Fin.last d) := by ring
        _ = (S (Fin.last d) (Fin.last d))⁻¹ * S i.castSucc (Fin.last d) *
              S j.castSucc (Fin.last d) := by rw [mul_inv_cancel₀ hs, mul_one]
    linarith

/-- If $S \in \mathbb{R}^{(d+1)\times(d+1)}$ is positive definite, its Schur complement
$\Sigma(S)$ is positive definite. -/
theorem posDef_schurCov {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    (schurCov S).PosDef := by
  have hs : 0 < S (Fin.last d) (Fin.last d) := hS.diag_pos
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hS' := hS
  rw [schur_eq_mul hS_symm (ne_of_gt hs), posDef_congruence_embedShift_iff,
    posDef_schurBlockDiag_iff] at hS'
  exact hS'.1

/-- Determinant factorization $\det(S) = s \cdot \det(\Sigma(S))$ for $S \succ 0$. -/
theorem det_eq_mul_det_schurCov {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    S.det = S (Fin.last d) (Fin.last d) * (schurCov S).det := by
  have hs : 0 < S (Fin.last d) (Fin.last d) := hS.diag_pos
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  conv_lhs => rw [schur_eq_mul hS_symm (ne_of_gt hs)]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_embedShift, det_schurBlockDiag]
  ring

/-- Factorization of $q_{\mathcal{N}}((x, 1)^T; S)$ into the Schur-complement Gaussian density
and the scalar scale factor $s^{-1/2} \exp(\frac{1}{2}(1 - s^{-1}))$ for $S \succ 0$. -/
theorem qGaussian_augObs_eq_mul_gaussianDensity_schur {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    qGaussian (augObs x) S =
      (S (Fin.last d) (Fin.last d)) ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 2 : ℝ) * (1 - (S (Fin.last d) (Fin.last d))⁻¹)) *
        gaussianDensity (schurMean S) (schurCov S) x := by
  have hs : 0 < S (Fin.last d) (Fin.last d) := hS.diag_pos
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hcov : (schurCov S).PosDef := posDef_schurCov hS
  have hcov_unit : IsUnit (schurCov S).det := Ne.isUnit (ne_of_gt hcov.det_pos)
  have hquad : augObs x ⬝ᵥ (S⁻¹ *ᵥ augObs x) =
      (x.ofLp - (schurMean S).ofLp) ⬝ᵥ
        ((schurCov S)⁻¹ *ᵥ (x.ofLp - (schurMean S).ofLp)) +
      (S (Fin.last d) (Fin.last d))⁻¹ := by
    conv_lhs =>
      rw [schur_eq_mul hS_symm (ne_of_gt hs),
        inv_congruence_embedShift (schurMean S) hcov_unit (ne_of_gt hs)]
    exact augObs_quadForm_congruence (schurMean S) x (schurCov S)⁻¹
      (S (Fin.last d) (Fin.last d))⁻¹
  rw [qGaussian_def, gaussianDensity_def, det_eq_mul_det_schurCov hS,
    Real.mul_rpow (le_of_lt hs) (le_of_lt hcov.det_pos), hquad]
  have hexp :
      Real.exp ((1 / 2 : ℝ) *
        (1 - ((x.ofLp - (schurMean S).ofLp) ⬝ᵥ
          ((schurCov S)⁻¹ *ᵥ (x.ofLp - (schurMean S).ofLp)) +
            (S (Fin.last d) (Fin.last d))⁻¹))) =
      Real.exp ((1 / 2 : ℝ) * (1 - (S (Fin.last d) (Fin.last d))⁻¹)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((x.ofLp - (schurMean S).ofLp) ⬝ᵥ
            ((schurCov S)⁻¹ *ᵥ (x.ofLp - (schurMean S).ofLp)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma scaleFactor_le_one {s : ℝ} (hs : 0 < s) :
    s ^ (-(1 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - s⁻¹)) ≤ 1 := by
  rw [Real.rpow_def_of_pos hs, ← Real.exp_add]
  have hlog : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hlog
  have hexp_le : Real.log s * (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - s⁻¹) ≤ 0 := by linarith
  exact Real.exp_le_one_iff.mpr hexp_le

private lemma scaleFactor_lt_one {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    s ^ (-(1 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - s⁻¹)) < 1 := by
  rw [Real.rpow_def_of_pos hs, ← Real.exp_add]
  have hinv_ne : s⁻¹ ≠ 1 := fun h ↦ hs1 (inv_eq_one.mp h)
  have hlog : Real.log s⁻¹ < s⁻¹ - 1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hs) hinv_ne
  rw [Real.log_inv] at hlog
  have hexp_lt : Real.log s * (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - s⁻¹) < 0 := by linarith
  exact Real.exp_lt_one_iff.mpr hexp_lt

/-- Upper bound $q_{\mathcal{N}}((x, 1)^T; S) \le p_{\mathcal{N}}(x; \mu(S), \Sigma(S))$
for every $S \succ 0$. -/
theorem qGaussian_augObs_le_gaussianDensity_schur {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    qGaussian (augObs x) S ≤ gaussianDensity (schurMean S) (schurCov S) x := by
  rw [qGaussian_augObs_eq_mul_gaussianDensity_schur hS x]
  have hdens := gaussianDensity_pos (μ := schurMean S) (posDef_schurCov hS) x
  simpa using mul_le_mul_of_nonneg_right (scaleFactor_le_one hS.diag_pos) (le_of_lt hdens)

/-- Strict upper bound $q_{\mathcal{N}}((x, 1)^T; S) < p_{\mathcal{N}}(x; \mu(S), \Sigma(S))$
whenever $S \succ 0$ and $S_{d+1,d+1} \ne 1$. -/
theorem qGaussian_augObs_lt_gaussianDensity_schur {d : ℕ}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (hs1 : S (Fin.last d) (Fin.last d) ≠ 1) (x : EuclideanSpace ℝ (Fin d)) :
    qGaussian (augObs x) S < gaussianDensity (schurMean S) (schurCov S) x := by
  rw [qGaussian_augObs_eq_mul_gaussianDensity_schur hS x]
  have hdens := gaussianDensity_pos (μ := schurMean S) (posDef_schurCov hS) x
  simpa using mul_lt_mul_of_pos_right (scaleFactor_lt_one hS.diag_pos hs1) hdens

end SchurDecomposition

/-! ### Theorem 1: Equivalence of Local Maxima (`Th: equiv_opt`) -/

section LocalMaximaEquivalence

private lemma continuous_matrix_of_entries {X m n : Type*} [TopologicalSpace X]
    {f : X → Matrix m n ℝ} (h : ∀ i j, Continuous (fun y ↦ f y i j)) :
    Continuous f :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ h i j

private lemma continuousWithinAt_matrix_of_entries {X m n : Type*} [TopologicalSpace X]
    {f : X → Matrix m n ℝ} {s : Set X} {x : X}
    (h : ∀ i j, ContinuousWithinAt (fun y ↦ f y i j) s x) :
    ContinuousWithinAt f s x :=
  continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ h i j

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih h1)

private lemma scaleFactor_strict_increase_toward_one {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hbetween : (u - s) * (u - 1) < 0) :
    s ^ (-(1 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - s⁻¹)) <
      u ^ (-(1 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - u⁻¹)) := by
  rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos hu, ← Real.exp_add, ← Real.exp_add,
    Real.exp_lt_exp]
  have hus_ne : u / s ≠ 1 := by
    intro h
    have : u = s := (div_eq_one_iff_eq (ne_of_gt hs)).mp h
    rw [this, sub_self, zero_mul] at hbetween
    exact lt_irrefl 0 hbetween
  have hlog : Real.log (u / s) < u / s - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hu hs) hus_ne
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hs)] at hlog
  have hquad : (u - s) * (u - 1) / (u * s) < 0 :=
    div_neg_of_neg_of_pos hbetween (mul_pos hu hs)
  have halg : u / s - 1 + (u⁻¹ - s⁻¹) = (u - s) * (u - 1) / (u * s) := by
    field_simp [ne_of_gt hu, ne_of_gt hs]
    ring
  linarith

private lemma last_entry_eq_one_of_isLocalMaxOn {d K m : ℕ}
    (hm : 1 ≤ m) (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {η : Fin (K - 1) → ℝ}
    (hS : IsReformulatedParam S)
    (hmax : IsLocalMaxOn (fun p ↦ reformulatedLogLik x p.1 p.2)
      {p | IsReformulatedParam p.1} (S, η))
    (j₀ : Fin K) :
    S j₀ (Fin.last d) (Fin.last d) = 1 := by
  have : NeZero K := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  by_contra hs1
  set s₀ : ℝ := S j₀ (Fin.last d) (Fin.last d)
  have hs₀ : 0 < s₀ := (hS j₀).diag_pos
  have hcov₀ : (schurCov (S j₀)).PosDef := posDef_schurCov (hS j₀)
  have hcov₀_unit : IsUnit (schurCov (S j₀)).det := Ne.isUnit (ne_of_gt hcov₀.det_pos)
  let perturbMat : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun t ↦
    embedShift (schurMean (S j₀)) * schurBlockDiag (schurCov (S j₀)) (t * s₀) *
      (embedShift (schurMean (S j₀)))ᵀ
  let perturb : ℝ → (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) :=
    fun t ↦ (Function.update S j₀ (perturbMat t), η)
  have hperturb_one : perturb 1 = (S, η) := by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j = j₀
    · subst hj
      have hS_symm : (S j).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hS j).isHermitian
      simp only [perturb, Function.update_self, perturbMat, one_mul]
      exact (schur_eq_mul hS_symm (ne_of_gt hs₀)).symm
    · simp [perturb, hj]
  have hperturb_cont : Continuous perturb := by
    refine Continuous.prodMk ?_ continuous_const
    rw [continuous_pi_iff]
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self, perturbMat]
      refine Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
      refine continuous_matrix_of_entries fun a b ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun k ↦ ?_) b
      · simp only [schurBlockDiag, Matrix.of_apply, Fin.lastCases_last]
        exact continuous_id.mul continuous_const
      · simp only [schurBlockDiag, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact continuous_const
      · simp only [schurBlockDiag, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact continuous_const
      · simp only [schurBlockDiag, Matrix.of_apply, Fin.lastCases_castSucc]
        exact continuous_const
    · simp only [Function.update_of_ne hj]
      exact continuous_const
  have hperturb_mem : ∀ t : ℝ, 0 < t → perturb t ∈ {p | IsReformulatedParam p.1} := by
    intro t ht j
    by_cases hj : j = j₀
    · subst hj
      simp only [perturb, Function.update_self, perturbMat]
      rw [posDef_congruence_embedShift_iff, posDef_schurBlockDiag_iff]
      exact ⟨hcov₀, mul_pos ht hs₀⟩
    · simp only [perturb, Function.update_of_ne hj]
      exact hS j
  have ht_nhds : Tendsto perturb (𝓝 1) (𝓝[ {p | IsReformulatedParam p.1} ] (S, η)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [hperturb_one] using hperturb_cont.tendsto 1
    · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hperturb_mem t ht
  have hev_le : ∀ᶠ t in 𝓝 (1 : ℝ),
      reformulatedLogLik x (perturb t).1 (perturb t).2 ≤ reformulatedLogLik x S η :=
    ht_nhds hmax
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_le
  let t : ℝ := if s₀ < 1 then 1 + min (δ / 2) ((1 - s₀) / (2 * s₀))
               else 1 - min (δ / 2) ((s₀ - 1) / (2 * s₀))
  have ht_pos : 0 < t := by
    dsimp [t]
    split_ifs with hlt
    · have h1 : 0 < min (δ / 2) ((1 - s₀) / (2 * s₀)) :=
        lt_min (half_pos hδ_pos) (div_pos (by linarith) (by linarith))
      linarith
    · have h1 : min (δ / 2) ((s₀ - 1) / (2 * s₀)) ≤ (s₀ - 1) / (2 * s₀) := min_le_right _ _
      have h2 : (s₀ - 1) / (2 * s₀) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
        linarith
      linarith
  have ht_dist : dist t 1 < δ := by
    rw [Real.dist_eq]
    dsimp [t]
    split_ifs with hlt
    · have h1 : 0 < min (δ / 2) ((1 - s₀) / (2 * s₀)) :=
        lt_min (half_pos hδ_pos) (div_pos (by linarith) (by linarith))
      have h2 : min (δ / 2) ((1 - s₀) / (2 * s₀)) ≤ δ / 2 := min_le_left _ _
      rw [abs_of_pos (by linarith)]
      linarith
    · have h1 : 0 < min (δ / 2) ((s₀ - 1) / (2 * s₀)) :=
        lt_min (half_pos hδ_pos)
          (div_pos (by linarith [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hs1)]) (by linarith))
      have h2 : min (δ / 2) ((s₀ - 1) / (2 * s₀)) ≤ δ / 2 := min_le_left _ _
      rw [abs_of_neg (by linarith)]
      linarith
  have hbetween : (t * s₀ - s₀) * (t * s₀ - 1) < 0 := by
    dsimp [t]
    split_ifs with hlt
    · have h1 : 0 < min (δ / 2) ((1 - s₀) / (2 * s₀)) :=
        lt_min (half_pos hδ_pos) (div_pos (by linarith) (by linarith))
      have h2 : min (δ / 2) ((1 - s₀) / (2 * s₀)) ≤ (1 - s₀) / (2 * s₀) := min_le_right _ _
      have hts_gt : s₀ < (1 + min (δ / 2) ((1 - s₀) / (2 * s₀))) * s₀ := by nlinarith
      have hts_lt : (1 + min (δ / 2) ((1 - s₀) / (2 * s₀))) * s₀ < 1 := by
        have : min (δ / 2) ((1 - s₀) / (2 * s₀)) * (2 * s₀) ≤ 1 - s₀ :=
          (le_div_iff₀ (by linarith)).mp h2
        nlinarith
      nlinarith
    · have hs_gt : 1 < s₀ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hs1)
      have h1 : 0 < min (δ / 2) ((s₀ - 1) / (2 * s₀)) :=
        lt_min (half_pos hδ_pos) (div_pos (by linarith) (by linarith))
      have h2 : min (δ / 2) ((s₀ - 1) / (2 * s₀)) ≤ (s₀ - 1) / (2 * s₀) := min_le_right _ _
      have hts_lt : (1 - min (δ / 2) ((s₀ - 1) / (2 * s₀))) * s₀ < s₀ := by nlinarith
      have hts_gt : 1 < (1 - min (δ / 2) ((s₀ - 1) / (2 * s₀))) * s₀ := by
        have : min (δ / 2) ((s₀ - 1) / (2 * s₀)) * (2 * s₀) ≤ s₀ - 1 :=
          (le_div_iff₀ (by linarith)).mp h2
        nlinarith
      nlinarith
  have hq_lt : ∀ i : Fin m,
      qGaussian (augObs (x i)) (S j₀) < qGaussian (augObs (x i)) (perturbMat t) := by
    intro i
    rw [qGaussian_augObs_eq_mul_gaussianDensity_schur (hS j₀) (x i)]
    have hq_pert : qGaussian (augObs (x i)) (perturbMat t) =
        (t * s₀) ^ (-(1 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (1 - (t * s₀)⁻¹)) *
          gaussianDensity (schurMean (S j₀)) (schurCov (S j₀)) (x i) := by
      rw [qGaussian_def, gaussianDensity_def]
      dsimp [perturbMat]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_embedShift,
        det_schurBlockDiag, mul_one, one_mul,
        Real.mul_rpow (le_of_lt (mul_pos ht_pos hs₀)) (le_of_lt hcov₀.det_pos),
        inv_congruence_embedShift (schurMean (S j₀)) hcov₀_unit (ne_of_gt (mul_pos ht_pos hs₀)),
        augObs_quadForm_congruence]
      have hexp :
          Real.exp ((1 / 2 : ℝ) *
            (1 - (((x i).ofLp - (schurMean (S j₀)).ofLp) ⬝ᵥ
              ((schurCov (S j₀))⁻¹ *ᵥ ((x i).ofLp - (schurMean (S j₀)).ofLp)) +
                (t * s₀)⁻¹))) =
          Real.exp ((1 / 2 : ℝ) * (1 - (t * s₀)⁻¹)) *
            Real.exp (-(1 / 2 : ℝ) *
              (((x i).ofLp - (schurMean (S j₀)).ofLp) ⬝ᵥ
                ((schurCov (S j₀))⁻¹ *ᵥ ((x i).ofLp - (schurMean (S j₀)).ofLp)))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hq_pert]
    exact mul_lt_mul_of_pos_right
      (scaleFactor_strict_increase_toward_one hs₀ (mul_pos ht_pos hs₀) hbetween)
      (gaussianDensity_pos (μ := schurMean (S j₀)) hcov₀ (x i))
  have hll_lt : reformulatedLogLik x S η < reformulatedLogLik x (perturb t).1 (perturb t).2 := by
    simp only [reformulatedLogLik_def]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    apply Real.log_lt_log
      (Finset.sum_pos (fun j _ ↦ compDensity_pos x hS η i j) Finset.univ_nonempty)
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = j₀
      · subst hj
        simp only [compDensity_def, perturb, Function.update_self]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hq_lt i)) (le_of_lt (softmaxWeight_pos η j))
      · simp [compDensity_def, perturb, Function.update_of_ne hj]
    · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      simp only [compDensity_def, perturb, Function.update_self]
      exact mul_lt_mul_of_pos_left (hq_lt i) (softmaxWeight_pos η j₀)
  exact not_lt.mpr (hδ ht_dist) hll_lt

private def projectParams {d K : ℕ}
    (p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) :
    (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → Matrix (Fin d) (Fin d) ℝ) :=
  (softmaxWeight p.2, fun j ↦ schurMean (p.1 j), fun j ↦ schurCov (p.1 j))

private lemma continuous_embedParams {d K : ℕ} (hK : 1 ≤ K) :
    ContinuousOn
      (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ embedParams q.1 q.2.1 q.2.2)
      {q | IsOpenSimplex q.1 ∧ ∀ j, (q.2.2 j).PosDef} := by
  intro q hq
  refine ContinuousWithinAt.prodMk ?_ ?_
  · refine continuousWithinAt_pi.mpr fun j ↦ continuousWithinAt_matrix_of_entries fun a b ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun k ↦ ?_) b
    · simp only [embedCovMatrix_def, Matrix.of_apply, Fin.lastCases_last]
      exact continuousWithinAt_const
    · simp only [embedCovMatrix_def, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc]
      exact ((continuous_apply k).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))).continuousWithinAt
    · simp only [embedCovMatrix_def, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc]
      exact ((continuous_apply i).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))).continuousWithinAt
    · simp only [embedCovMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]
      have hcov_ab : Continuous
          (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
              (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ q.2.2 j i k) :=
        (continuous_apply k).comp ((continuous_apply i).comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))
      have hμ_i : Continuous
          (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
              (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ (q.2.1 j).ofLp i) :=
        (continuous_apply i).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
      have hμ_k : Continuous
          (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
              (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ (q.2.1 j).ofLp k) :=
        (continuous_apply k).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
      exact (hcov_ab.add (hμ_i.mul hμ_k)).continuousWithinAt
  · refine continuousWithinAt_pi.mpr fun r ↦ ?_
    simp only [embedEta_def]
    have hnum : Continuous
        (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ q.1 ⟨r.1, Nat.lt_of_lt_pred r.2⟩) :=
      (continuous_apply _).comp continuous_fst
    have hden : Continuous
        (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ q.1 ⟨K - 1, by omega⟩) :=
      (continuous_apply _).comp continuous_fst
    have hdiv_pos : q.1 ⟨r.1, Nat.lt_of_lt_pred r.2⟩ / q.1 ⟨K - 1, by omega⟩ ≠ 0 :=
      ne_of_gt (div_pos (hq.1.1 _) (hq.1.1 _))
    exact (hnum.continuousWithinAt.div hden.continuousWithinAt
      (ne_of_gt (hq.1.1 _))).log hdiv_pos

private lemma continuous_projectParams {d K : ℕ} :
    ContinuousOn (@projectParams d K) {p | IsReformulatedParam p.1} := by
  intro p hp
  have hfullEta : ∀ k : Fin K, Continuous
      (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
        fullEta p.2 k) := by
    intro k
    by_cases hk : k.1 < K - 1
    · have : (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          fullEta p.2 k) = fun p ↦ p.2 ⟨k.1, hk⟩ := by
        funext p
        rw [fullEta_def]
        split_ifs
        rfl
      rw [this]
      exact (continuous_apply _).comp continuous_snd
    · have : (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          fullEta p.2 k) = fun _ ↦ 0 := by
        funext p
        rw [fullEta_def]
        split_ifs
        rfl
      rw [this]
      exact continuous_const
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_)
  · refine continuousWithinAt_pi.mpr fun j ↦ ?_
    have hnum : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          Real.exp (fullEta p.2 j)) :=
      Real.continuous_exp.comp (hfullEta j)
    have hden : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          ∑ k : Fin K, Real.exp (fullEta p.2 k)) :=
      continuous_finset_sum_real Finset.univ fun k _ ↦ Real.continuous_exp.comp (hfullEta k)
    have hden_ne : ∑ k : Fin K, Real.exp (fullEta p.2 k) ≠ 0 := by
      have : NeZero K := ⟨by
        intro hK0
        subst hK0
        exact Fin.elim0 j⟩
      exact ne_of_gt (sum_exp_fullEta_pos p.2)
    have hgoal : ContinuousWithinAt
        (fun y : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          Real.exp (fullEta y.2 j) / ∑ k : Fin K, Real.exp (fullEta y.2 k))
        {p | IsReformulatedParam p.1} p :=
      hnum.continuousWithinAt.div hden.continuousWithinAt hden_ne
    simpa [projectParams, softmaxWeight_def] using hgoal
  · refine continuousWithinAt_pi.mpr fun j ↦ ?_
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousWithinAt.comp ?_
      (Set.mapsTo_univ _ _)
    refine continuousWithinAt_pi.mpr fun i ↦ ?_
    have hlast_ne : p.1 j (Fin.last d) (Fin.last d) ≠ 0 := ne_of_gt (hp j).diag_pos
    have hlast_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j (Fin.last d) (Fin.last d)) :=
      (continuous_apply (Fin.last d)).comp ((continuous_apply (Fin.last d)).comp
        ((continuous_apply j).comp continuous_fst))
    have hb_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j i.castSucc (Fin.last d)) :=
      (continuous_apply (Fin.last d)).comp ((continuous_apply i.castSucc).comp
        ((continuous_apply j).comp continuous_fst))
    exact (hlast_cont.continuousWithinAt.inv₀ hlast_ne).mul hb_cont.continuousWithinAt
  · refine continuousWithinAt_pi.mpr fun j ↦
      continuousWithinAt_matrix_of_entries fun i k ↦ ?_
    have hlast_ne : p.1 j (Fin.last d) (Fin.last d) ≠ 0 := ne_of_gt (hp j).diag_pos
    have hA_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j i.castSucc k.castSucc) :=
      (continuous_apply k.castSucc).comp ((continuous_apply i.castSucc).comp
        ((continuous_apply j).comp continuous_fst))
    have hlast_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j (Fin.last d) (Fin.last d)) :=
      (continuous_apply (Fin.last d)).comp ((continuous_apply (Fin.last d)).comp
        ((continuous_apply j).comp continuous_fst))
    have hbi_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j i.castSucc (Fin.last d)) :=
      (continuous_apply (Fin.last d)).comp ((continuous_apply i.castSucc).comp
        ((continuous_apply j).comp continuous_fst))
    have hbk_cont : Continuous
        (fun p : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          p.1 j k.castSucc (Fin.last d)) :=
      (continuous_apply (Fin.last d)).comp ((continuous_apply k.castSucc).comp
        ((continuous_apply j).comp continuous_fst))
    exact hA_cont.continuousWithinAt.sub
      (((hlast_cont.continuousWithinAt.inv₀ hlast_ne).mul hbi_cont.continuousWithinAt).mul
        hbk_cont.continuousWithinAt)

/-- **Theorem 1, forward direction (`RiemSetting_GMM.tex`)**:
If $(S^*, \eta^*) \in (\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ is a local maximum of the
reformulated log-likelihood $\hat{\mathcal{L}}$ (with $m \ge 1$ and $K \ge 1$), then every
$(S^*_j)_{d+1,d+1} = 1$, $(S^*, \eta^*) = \Phi(\alpha^*, \mu^*, \Sigma^*)$ via eqs.
(`ref_1`)–(`ref_2`), and $(\alpha^*, \mu^*, \Sigma^*)$ is a local maximum of the original GMM
log-likelihood $\mathcal{L}$. -/
theorem isLocalMax_original_of_isLocalMax_reformulated {d K m : ℕ}
    (hm : 1 ≤ m) (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {η : Fin (K - 1) → ℝ}
    (hS : IsReformulatedParam S)
    (hmax : IsLocalMaxOn (fun p ↦ reformulatedLogLik x p.1 p.2)
      {p | IsReformulatedParam p.1} (S, η)) :
    (∀ j, S j (Fin.last d) (Fin.last d) = 1) ∧
    ∃ (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
      (cov : Fin K → Matrix (Fin d) (Fin d) ℝ),
      IsOpenSimplex α ∧ (∀ j, (cov j).PosDef) ∧
      (S, η) = embedParams α μ cov ∧
      IsLocalMaxOn (fun q ↦ gmmLogLik x q.1 q.2.1 q.2.2)
        {q | IsOpenSimplex q.1 ∧ ∀ j, (q.2.2 j).PosDef} (α, μ, cov) := by
  have : NeZero K := ⟨by omega⟩
  have hlast : ∀ j, S j (Fin.last d) (Fin.last d) = 1 :=
    last_entry_eq_one_of_isLocalMaxOn hm hK x hS hmax
  let α : Fin K → ℝ := softmaxWeight η
  let μ : Fin K → EuclideanSpace ℝ (Fin d) := fun j ↦ schurMean (S j)
  let cov : Fin K → Matrix (Fin d) (Fin d) ℝ := fun j ↦ schurCov (S j)
  have hα : IsOpenSimplex α := isOpenSimplex_softmaxWeight η
  have hcov : ∀ j, (cov j).PosDef := fun j ↦ posDef_schurCov (hS j)
  have hemp : (S, η) = embedParams α μ cov := by
    refine Prod.ext (funext fun j ↦ ?_) (embedEta_softmaxWeight η).symm
    have hS_symm : (S j).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hS j).isHermitian
    exact (embedCovMatrix_schurMean_schurCov hS_symm (hlast j)).symm
  refine ⟨hlast, α, μ, cov, hα, hcov, hemp, ?_⟩
  let origSet : Set ((Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
      (Fin K → Matrix (Fin d) (Fin d) ℝ)) :=
    {q | IsOpenSimplex q.1 ∧ ∀ j, (q.2.2 j).PosDef}
  let refSet : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) :=
    {p | IsReformulatedParam p.1}
  have hmaps : Set.MapsTo
      (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ embedParams q.1 q.2.1 q.2.2)
      origSet refSet := by
    intro q hq j
    exact (posDef_embedCovMatrix_iff (q.2.1 j) (q.2.2 j)).mpr (hq.2 j)
  have htendsto : Tendsto
      (fun q : (Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) ↦ embedParams q.1 q.2.1 q.2.2)
      (𝓝[origSet] (α, μ, cov)) (𝓝[refSet] (S, η)) := by
    rw [hemp]
    exact (continuous_embedParams hK (α, μ, cov) ⟨hα, hcov⟩).tendsto_nhdsWithin hmaps
  have hev1 : ∀ᶠ q in 𝓝[origSet] (α, μ, cov),
      reformulatedLogLik x (embedParams q.1 q.2.1 q.2.2).1 (embedParams q.1 q.2.1 q.2.2).2 ≤
        reformulatedLogLik x S η :=
    htendsto hmax
  filter_upwards [hev1, self_mem_nhdsWithin] with q hle hq_mem
  rw [← reformulatedLogLik_embedParams_eq x hq_mem.1 q.2.1 q.2.2,
    ← reformulatedLogLik_embedParams_eq x hα μ cov, ← hemp]
  exact hle

/-- **Theorem 1, converse (`RiemSetting_GMM.tex`)**:
If $(\alpha^*, \mu^*, \Sigma^*)$ is a local maximum of the original GMM log-likelihood
$\mathcal{L}$ (with $K \ge 1$), then $\Phi(\alpha^*, \mu^*, \Sigma^*)$ is a local maximum of the
reformulated log-likelihood $\hat{\mathcal{L}}$ on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$.
-/
theorem isLocalMax_reformulated_embedParams_of_isLocalMax_original {d K m : ℕ}
    (hK : 1 ≤ K)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {α : Fin K → ℝ} {μ : Fin K → EuclideanSpace ℝ (Fin d)}
    {cov : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hα : IsOpenSimplex α) (hcov : ∀ j, (cov j).PosDef)
    (hmax : IsLocalMaxOn (fun q ↦ gmmLogLik x q.1 q.2.1 q.2.2)
      {q | IsOpenSimplex q.1 ∧ ∀ j, (q.2.2 j).PosDef} (α, μ, cov)) :
    IsLocalMaxOn (fun p ↦ reformulatedLogLik x p.1 p.2)
      {p | IsReformulatedParam p.1} (embedParams α μ cov) := by
  have : NeZero K := ⟨by omega⟩
  let origSet : Set ((Fin K → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ×
      (Fin K → Matrix (Fin d) (Fin d) ℝ)) :=
    {q | IsOpenSimplex q.1 ∧ ∀ j, (q.2.2 j).PosDef}
  let refSet : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) :=
    {p | IsReformulatedParam p.1}
  have hemp_mem : embedParams α μ cov ∈ refSet := fun j ↦
    (posDef_embedCovMatrix_iff (μ j) (cov j)).mpr (hcov j)
  have hproj_eq : projectParams (embedParams α μ cov) = (α, μ, cov) := by
    refine Prod.ext (softmaxWeight_embedEta hα) (Prod.ext ?_ ?_)
    · funext j
      exact schurMean_embedCovMatrix (μ j) (cov j)
    · funext j
      exact schurCov_embedCovMatrix (μ j) (cov j)
  have hmaps : Set.MapsTo (@projectParams d K) refSet origSet := by
    intro p hp
    exact ⟨isOpenSimplex_softmaxWeight p.2, fun j ↦ posDef_schurCov (hp j)⟩
  have htendsto : Tendsto (@projectParams d K)
      (𝓝[refSet] (embedParams α μ cov)) (𝓝[origSet] (α, μ, cov)) := by
    rw [← hproj_eq]
    exact (continuous_projectParams (embedParams α μ cov) hemp_mem).tendsto_nhdsWithin hmaps
  have hev1 : ∀ᶠ p in 𝓝[refSet] (embedParams α μ cov),
      gmmLogLik x (projectParams p).1 (projectParams p).2.1 (projectParams p).2.2 ≤
        gmmLogLik x α μ cov :=
    htendsto hmax
  filter_upwards [hev1, self_mem_nhdsWithin] with p hle hp_mem
  have href_le_gmm :
      reformulatedLogLik x p.1 p.2 ≤
        gmmLogLik x (projectParams p).1 (projectParams p).2.1 (projectParams p).2.2 := by
    rw [reformulatedLogLik_def, gmmLogLik_def]
    apply Finset.sum_le_sum
    intro i _
    apply Real.log_le_log
      (Finset.sum_pos (fun j _ ↦ compDensity_pos x hp_mem p.2 i j) Finset.univ_nonempty)
    rw [gmmDensity_def]
    apply Finset.sum_le_sum
    intro j _
    rw [compDensity_def]
    exact mul_le_mul_of_nonneg_left
      (qGaussian_augObs_le_gaussianDensity_schur (hp_mem j) (x i))
      (le_of_lt (softmaxWeight_pos p.2 j))
  rw [reformulatedLogLik_embedParams_eq x hα μ cov]
  exact le_trans href_le_gmm hle

end LocalMaximaEquivalence

end Papers.arxiv_2104_14957
