module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.MimoKYP

import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov

/-!
# Positive Real Balanced Truncation, Rational Interpolation, IRKA, and IRKA-pH

This module formalizes positive real balanced truncation (PRBT), tangential and Hermite rational
interpolation via Petrov–Galerkin projection, the IRKA fixed-point optimality property, and
structure-preserving port-Hamiltonian IRKA (IRKA-pH) from Tobias Breiten and Benjamin Unger,
*Passivity preserving model reduction via spectral factorization* (`arXiv:2103.13194v3`).

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`), Sections 2.3
and 2.4 (`\label{alg:prbt}`, `\label{thm:rationalInterp}`, `\label{alg:IRKA}`,
`\label{alg:pHIRKA}`).
-/

open Complex Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### Private Matrix Helpers -/

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_ofReal_transpose {p q : Type*} (A : Matrix p q ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma isUnit_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) : IsUnit Q := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy; by_contra hne
  have hpos := hQ.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [show Q *ᵥ (x - y) = 0 by rw [Matrix.mulVec_sub, hxy, sub_self], dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

private lemma transpose_eq_self_of_posDef {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian

private lemma diag_sqrt_inv_mul_diag {r : Type*} [Fintype r] [DecidableEq r]
    {σ : r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) * Matrix.diagonal σ *
        Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) = 1 ∧
      Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) * Matrix.diagonal (fun i ↦ σ i ^ 2) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) = Matrix.diagonal σ := by
  constructor <;>
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h
      have hsq : Real.sqrt (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
      have hmul : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ i).le
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      field_simp [hsq]; nlinarith [hmul]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

/-! ### 1. Positive Real Balanced Truncation (`alg:prbt`) -/

section PRBT

variable {n r m : Type*}

/-- Right PRBT projection matrix `V = L_Yᵀ U₁ Σ₁^{-1/2}` built from a Cholesky factor `L_Y` of
`Y_min = L_Yᵀ L_Y`, truncated left singular vectors `U₁`, and positive Hankel singular values
`σ₁`. -/
def prbtV [Fintype n] [Fintype r] [DecidableEq r] (LY : Matrix n n ℝ) (U₁ : Matrix n r ℝ)
    (σ₁ : r → ℝ) : Matrix n r ℝ :=
  LYᵀ * U₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹)

/-- Definitional expansion of `prbtV`. -/
theorem prbtV_def [Fintype n] [Fintype r] [DecidableEq r] (LY : Matrix n n ℝ) (U₁ : Matrix n r ℝ)
    (σ₁ : r → ℝ) :
    prbtV LY U₁ σ₁ = LYᵀ * U₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) := by rfl

/-- Left PRBT projection matrix `W = L_Xᵀ Z₁ Σ₁^{-1/2}` built from a Cholesky factor `L_X` of
`X_min = L_Xᵀ L_X`, truncated right singular vectors `Z₁`, and positive Hankel singular values
`σ₁`. -/
def prbtW [Fintype n] [Fintype r] [DecidableEq r] (LX : Matrix n n ℝ) (Z₁ : Matrix n r ℝ)
    (σ₁ : r → ℝ) : Matrix n r ℝ :=
  LXᵀ * Z₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹)

/-- Definitional expansion of `prbtW`. -/
theorem prbtW_def [Fintype n] [Fintype r] [DecidableEq r] (LX : Matrix n n ℝ) (Z₁ : Matrix n r ℝ)
    (σ₁ : r → ℝ) :
    prbtW LX Z₁ σ₁ = LXᵀ * Z₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) := by rfl

/-- Biorthogonality `Wᵀ V = I_r` of the positive real balanced truncation projection matrices
whenever `U₁ᵀ (L_Y L_Xᵀ) Z₁ = diag(σ₁)` with `σ₁ i > 0`. -/
theorem prbt_biorthogonal [Fintype n] [Fintype r] [DecidableEq r]
    (LX LY : Matrix n n ℝ) (U₁ Z₁ : Matrix n r ℝ) (σ₁ : r → ℝ)
    (hσ : ∀ i, 0 < σ₁ i) (hsvd : U₁ᵀ * (LY * LXᵀ) * Z₁ = Matrix.diagonal σ₁) :
    (prbtW LX Z₁ σ₁)ᵀ * prbtV LY U₁ σ₁ = 1 := by
  have hsvdT : Z₁ᵀ * (LX * LYᵀ) * U₁ = Matrix.diagonal σ₁ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hsvd
  rw [prbtW_def, prbtV_def]
  calc (LXᵀ * Z₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))ᵀ *
        (LYᵀ * U₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))
      = Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) * (Z₁ᵀ * (LX * LYᵀ) * U₁) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = 1 := by rw [hsvdT]; exact (diag_sqrt_inv_mul_diag hσ).1

/-- Balancing of `X_min = L_Xᵀ L_X`: under `U₁ᵀ (L_Y L_Xᵀ) (L_Y L_Xᵀ)ᵀ U₁ = diag(σ₁²)`, one has
`Vᵀ X_min V = diag(σ₁)`. -/
theorem prbt_balanced_Xmin [Fintype n] [Fintype r] [DecidableEq r]
    (LX LY Xmin : Matrix n n ℝ) (U₁ : Matrix n r ℝ) (σ₁ : r → ℝ)
    (hX : Xmin = LXᵀ * LX) (hσ : ∀ i, 0 < σ₁ i)
    (hU : U₁ᵀ * (LY * LXᵀ) * (LY * LXᵀ)ᵀ * U₁ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2)) :
    (prbtV LY U₁ σ₁)ᵀ * Xmin * prbtV LY U₁ σ₁ = Matrix.diagonal σ₁ := by
  rw [prbtV_def, hX]
  calc (LYᵀ * U₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))ᵀ * (LXᵀ * LX) *
        (LYᵀ * U₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))
      = Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) *
          (U₁ᵀ * (LY * LXᵀ) * (LY * LXᵀ)ᵀ * U₁) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = Matrix.diagonal σ₁ := by rw [hU]; exact (diag_sqrt_inv_mul_diag hσ).2

/-- Balancing of `Y_min = L_Yᵀ L_Y`: under `Z₁ᵀ (L_Y L_Xᵀ)ᵀ (L_Y L_Xᵀ) Z₁ = diag(σ₁²)`, one has
`Wᵀ Y_min W = diag(σ₁)`. -/
theorem prbt_balanced_Ymin [Fintype n] [Fintype r] [DecidableEq r]
    (LX LY Ymin : Matrix n n ℝ) (Z₁ : Matrix n r ℝ) (σ₁ : r → ℝ)
    (hY : Ymin = LYᵀ * LY) (hσ : ∀ i, 0 < σ₁ i)
    (hZ : Z₁ᵀ * (LY * LXᵀ)ᵀ * (LY * LXᵀ) * Z₁ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2)) :
    (prbtW LX Z₁ σ₁)ᵀ * Ymin * prbtW LX Z₁ σ₁ = Matrix.diagonal σ₁ := by
  rw [prbtW_def, hY]
  calc (LXᵀ * Z₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))ᵀ * (LYᵀ * LY) *
        (LXᵀ * Z₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹))
      = Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) *
          (Z₁ᵀ * (LY * LXᵀ)ᵀ * (LY * LXᵀ) * Z₁) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i))⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = Matrix.diagonal σ₁ := by rw [hZ]; exact (diag_sqrt_inv_mul_diag hσ).2

private lemma submatrix_transpose_mul_self [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (ι : r → n) :
    (U.submatrix id ι)ᵀ * U = Matrix.of fun i j ↦ if ι i = j then 1 else 0 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU (ι i)) j

/-- Full-SVD derivation of biorthogonality and Gramian balancing for positive real balanced
truncation: given orthogonal `U, Z` with `L_Y L_Xᵀ = U diag(σ) Zᵀ` and any injective index
selection `ι : r → n` with positive singular values `σ (ι i) > 0`, the truncated bases yield
`Wᵀ V = 1`, `Vᵀ (L_Xᵀ L_X) V = diag(σ ∘ ι)`, and `Wᵀ (L_Yᵀ L_Y) W = diag(σ ∘ ι)`. -/
theorem prbt_of_full_svd [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (LX LY U Z : Matrix n n ℝ) (σ : n → ℝ) (ι : r → n)
    (hι : Function.Injective ι) (hU : Uᵀ * U = 1) (hZ : Zᵀ * Z = 1)
    (hsvd : LY * LXᵀ = U * Matrix.diagonal σ * Zᵀ) (hσ : ∀ i, 0 < σ (ι i)) :
    let U₁ := U.submatrix id ι
    let Z₁ := Z.submatrix id ι
    let σ₁ := σ ∘ ι
    (prbtW LX Z₁ σ₁)ᵀ * prbtV LY U₁ σ₁ = 1 ∧
      (prbtV LY U₁ σ₁)ᵀ * (LXᵀ * LX) * prbtV LY U₁ σ₁ = Matrix.diagonal σ₁ ∧
      (prbtW LX Z₁ σ₁)ᵀ * (LYᵀ * LY) * prbtW LX Z₁ σ₁ = Matrix.diagonal σ₁ := by
  dsimp only
  set U₁ := U.submatrix id ι; set Z₁ := Z.submatrix id ι; set σ₁ := σ ∘ ι
  have hU₁U := submatrix_transpose_mul_self hU ι
  have hZ₁Z := submatrix_transpose_mul_self hZ ι
  have hZZ₁ : Zᵀ * Z₁ = (Z₁ᵀ * Z)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hUU₁ : Uᵀ * U₁ = (U₁ᵀ * U)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdiag_sel : ∀ d : n → ℝ,
      (Matrix.of fun i j ↦ if ι i = j then (1 : ℝ) else 0) * Matrix.diagonal d *
        (Matrix.of fun i j ↦ if ι i = j then (1 : ℝ) else 0)ᵀ = Matrix.diagonal (d ∘ ι) := by
    intro d; ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hι.ne hij]
  have h1 : U₁ᵀ * (LY * LXᵀ) * Z₁ = Matrix.diagonal σ₁ := by
    rw [hsvd]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᵀ U, ← Matrix.mul_assoc (U₁ᵀ * U), hU₁U, hZZ₁, hZ₁Z]
    exact hdiag_sel σ
  have h2 : U₁ᵀ * (LY * LXᵀ) * (LY * LXᵀ)ᵀ * U₁ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2) := by
    have hprod : (LY * LXᵀ) * (LY * LXᵀ)ᵀ = U * Matrix.diagonal (fun k ↦ σ k ^ 2) * Uᵀ := by
      rw [hsvd]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal σ),
        Matrix.diagonal_mul_diagonal]
      simp_rw [sq]
    calc U₁ᵀ * (LY * LXᵀ) * (LY * LXᵀ)ᵀ * U₁
        = U₁ᵀ * ((LY * LXᵀ) * (LY * LXᵀ)ᵀ) * U₁ := by simp only [Matrix.mul_assoc]
      _ = (U₁ᵀ * U) * Matrix.diagonal (fun k ↦ σ k ^ 2) * (Uᵀ * U₁) := by
          rw [hprod]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2) := by
          rw [hUU₁, hU₁U]; exact hdiag_sel (fun k ↦ σ k ^ 2)
  have h3 : Z₁ᵀ * (LY * LXᵀ)ᵀ * (LY * LXᵀ) * Z₁ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2) := by
    have hprod : (LY * LXᵀ)ᵀ * (LY * LXᵀ) = Z * Matrix.diagonal (fun k ↦ σ k ^ 2) * Zᵀ := by
      rw [hsvd]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal σ),
        Matrix.diagonal_mul_diagonal]
      simp_rw [sq]
    calc Z₁ᵀ * (LY * LXᵀ)ᵀ * (LY * LXᵀ) * Z₁
        = Z₁ᵀ * ((LY * LXᵀ)ᵀ * (LY * LXᵀ)) * Z₁ := by simp only [Matrix.mul_assoc]
      _ = (Z₁ᵀ * Z) * Matrix.diagonal (fun k ↦ σ k ^ 2) * (Zᵀ * Z₁) := by
          rw [hprod]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ σ₁ i ^ 2) := by
          rw [hZZ₁, hZ₁Z]; exact hdiag_sel (fun k ↦ σ k ^ 2)
  exact ⟨prbt_biorthogonal LX LY U₁ Z₁ σ₁ hσ h1,
    prbt_balanced_Xmin LX LY (LXᵀ * LX) U₁ σ₁ rfl hσ h2,
    prbt_balanced_Ymin LX LY (LYᵀ * LY) Z₁ σ₁ rfl hσ h3⟩

/-- Truncation of a balanced KYP inequality: if `kypMatrix A B C D (diagonal σ)` is positive
semidefinite, then for any index selection `ι : r → n`, the principal submatrix system
`(A.submatrix ι ι, B.submatrix ι id, C.submatrix id ι, D)` satisfies the KYP inequality with
`diagonal (σ ∘ ι)`. -/
theorem balanced_truncation_kyp_posSemidef [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Finite m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (σ : n → ℝ) (ι : r → n)
    (hkyp : (kypMatrix A B C D (Matrix.diagonal σ)).PosSemidef) :
    (kypMatrix (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) D
      (Matrix.diagonal (σ ∘ ι))).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  let P : Matrix n r ℝ := Matrix.of fun k i ↦ if k = ι i then 1 else 0
  let Q : Matrix (n ⊕ m) (r ⊕ m) ℝ := Matrix.fromBlocks P 0 0 1
  have hPA : Pᵀ * A * P = A.submatrix ι ι := by
    ext i j; simp [P, Matrix.mul_apply]
  have hPB : Pᵀ * B = B.submatrix ι id := by ext i j; simp [P, Matrix.mul_apply]
  have hCP : C * P = C.submatrix id ι := by ext i j; simp [P, Matrix.mul_apply]
  have hXP : Matrix.diagonal σ * P = P * Matrix.diagonal (σ ∘ ι) := by
    ext k j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, P, Matrix.of_apply, Function.comp_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hPX : Pᵀ * Matrix.diagonal σ = Matrix.diagonal (σ ∘ ι) * Pᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose] using congrArg Matrix.transpose hXP
  have hcong : kypMatrix (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) D
      (Matrix.diagonal (σ ∘ ι)) = Qᵀ * kypMatrix A B C D (Matrix.diagonal σ) * Q := by
    rw [kypMatrix_def, kypMatrix_def]
    simp only [Q, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one]
    congr 1
    · rw [← hPA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc -(Pᵀ * (Aᵀ * P)) * Matrix.diagonal (σ ∘ ι) -
              Matrix.diagonal (σ ∘ ι) * (Pᵀ * A * P)
          = -(Pᵀ * Aᵀ * (P * Matrix.diagonal (σ ∘ ι))) -
              (Matrix.diagonal (σ ∘ ι) * Pᵀ) * A * P := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Pᵀ * Aᵀ * (Matrix.diagonal σ * P)) -
              (Pᵀ * Matrix.diagonal σ) * A * P := by rw [← hXP, ← hPX]
        _ = Pᵀ * (-Aᵀ * Matrix.diagonal σ - Matrix.diagonal σ * A) * P := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_assoc]
    · rw [← hCP, ← hPB, Matrix.transpose_mul]
      calc Pᵀ * Cᵀ - Matrix.diagonal (σ ∘ ι) * (Pᵀ * B)
          = Pᵀ * Cᵀ - (Matrix.diagonal (σ ∘ ι) * Pᵀ) * B := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * Cᵀ - (Pᵀ * Matrix.diagonal σ) * B := by rw [← hPX]
        _ = Pᵀ * (Cᵀ - Matrix.diagonal σ * B) := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
    · rw [← hCP, ← hPB, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc C * P - Bᵀ * P * Matrix.diagonal (σ ∘ ι)
          = C * P - Bᵀ * (P * Matrix.diagonal (σ ∘ ι)) := by simp only [Matrix.mul_assoc]
        _ = C * P - Bᵀ * (Matrix.diagonal σ * P) := by rw [← hXP]
        _ = (C - Bᵀ * Matrix.diagonal σ) * P := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [hcong]; exact Dynamics.congruence_posSemidef hkyp Q

/-- Passivity preservation of positive real balanced truncation: given a passive system satisfying
`(kypMatrix A B C D X_min).PosSemidef` with `X_min = L_Xᵀ L_X`, full SVD
`L_Y L_Xᵀ = U diag(σ) Zᵀ` with positive singular values `σ k > 0`, and any index selection
`ι : r → n`, the PRBT reduced-order model `(Wᵀ A V, Wᵀ B, C V, D)` satisfies the KYP inequality
with the positive definite balanced storage matrix `diag(σ ∘ ι)`. -/
theorem prbt_kyp_posSemidef [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Finite m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (LX LY U Z : Matrix n n ℝ) (σ : n → ℝ) (ι : r → n)
    (hU : Uᵀ * U = 1) (hZ : Zᵀ * Z = 1)
    (hsvd : LY * LXᵀ = U * Matrix.diagonal σ * Zᵀ) (hσ : ∀ k, 0 < σ k)
    (hkyp : (kypMatrix A B C D (LXᵀ * LX)).PosSemidef) :
    let V := prbtV LY (U.submatrix id ι) (σ ∘ ι)
    let W := prbtW LX (Z.submatrix id ι) (σ ∘ ι)
    (kypMatrix (Wᵀ * A * V) (Wᵀ * B) (C * V) D (Matrix.diagonal (σ ∘ ι))).PosSemidef ∧
      (Matrix.diagonal (σ ∘ ι)).PosDef := by
  classical
  have := Fintype.ofFinite m
  dsimp only
  let Tbal : Matrix n n ℝ := prbtV LY U σ
  let Wbal : Matrix n n ℝ := prbtW LX Z σ
  have hfull := prbt_of_full_svd LX LY U Z σ id Function.injective_id hU hZ hsvd hσ
  have hTW : Tbal * Wbalᵀ = 1 :=
    mul_eq_one_comm.mp (by simpa [Wbal, Tbal] using hfull.1)
  have hWT_T : Wbal * Tbalᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hTW
  have hbalX : Tbalᵀ * (LXᵀ * LX) * Tbal = Matrix.diagonal σ := by simpa [Tbal] using hfull.2.1
  let Abal : Matrix n n ℝ := Wbalᵀ * A * Tbal
  let Bbal : Matrix n m ℝ := Wbalᵀ * B
  let Cbal : Matrix m n ℝ := C * Tbal
  have hkyp_bal : (kypMatrix Abal Bbal Cbal D (Matrix.diagonal σ)).PosSemidef := by
    let Q : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks Tbal 0 0 1
    have hcong : kypMatrix Abal Bbal Cbal D (Matrix.diagonal σ) =
        Qᵀ * kypMatrix A B C D (LXᵀ * LX) * Q := by
      rw [kypMatrix_def, kypMatrix_def, ← hbalX]
      simp only [Q, Abal, Bbal, Cbal, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.transpose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
      congr 1
      · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wbal Tbalᵀ, hWT_T, Matrix.one_mul,
          ← Matrix.mul_assoc Tbal Wbalᵀ, hTW, Matrix.one_mul]
      · simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Tbal Wbalᵀ, hTW, Matrix.one_mul]
      · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mul,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wbal Tbalᵀ, hWT_T, Matrix.one_mul]
    rw [hcong]; exact Dynamics.congruence_posSemidef hkyp Q
  have hV_eq : prbtV LY (U.submatrix id ι) (σ ∘ ι) = Tbal.submatrix id ι := by
    ext k j
    simp only [Tbal, prbtV_def, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, Matrix.transpose_apply]
  have hW_eq : prbtW LX (Z.submatrix id ι) (σ ∘ ι) = Wbal.submatrix id ι := by
    ext k j
    simp only [Wbal, prbtW_def, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, Matrix.transpose_apply]
  have hA_eq : (prbtW LX (Z.submatrix id ι) (σ ∘ ι))ᵀ * A *
      prbtV LY (U.submatrix id ι) (σ ∘ ι) = Abal.submatrix ι ι := by
    rw [hV_eq, hW_eq]; ext i j; simp [Abal, Matrix.mul_apply]
  have hB_eq : (prbtW LX (Z.submatrix id ι) (σ ∘ ι))ᵀ * B = Bbal.submatrix ι id := by
    rw [hW_eq]; ext i j; simp [Bbal, Matrix.mul_apply]
  have hC_eq : C * prbtV LY (U.submatrix id ι) (σ ∘ ι) = Cbal.submatrix id ι := by
    rw [hV_eq]; ext i j; simp [Cbal, Matrix.mul_apply]
  rw [hA_eq, hB_eq, hC_eq]
  exact ⟨balanced_truncation_kyp_posSemidef Abal Bbal Cbal D σ ι hkyp_bal,
    Matrix.PosDef.diagonal fun i ↦ hσ (ι i)⟩

end PRBT

/-! ### 2. Tangential and Hermite Rational Interpolation (`thm:rationalInterp`) -/

section RationalInterpolation

variable {n m p r : Type*} [Fintype n] [DecidableEq n] [DecidableEq r]

private lemma proj_ofReal_identities (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1) :
    (W.map Complex.ofReal)ᵀ * (1 : Matrix n n ℂ) * V.map Complex.ofReal = 1 ∧
      (W.map Complex.ofReal)ᵀ * A.map Complex.ofReal * V.map Complex.ofReal =
        (Wᵀ * A * V).map Complex.ofReal ∧
      (W.map Complex.ofReal)ᵀ * B.map Complex.ofReal = (Wᵀ * B).map Complex.ofReal ∧
      C.map Complex.ofReal * V.map Complex.ofReal = (C * V).map Complex.ofReal :=
  ⟨by rw [Matrix.mul_one, ← map_ofReal_transpose, ← map_ofReal_mul, hWV, map_ofReal_one],
   by rw [← map_ofReal_transpose, ← map_ofReal_mul, ← map_ofReal_mul],
   by rw [← map_ofReal_transpose, ← map_ofReal_mul],
   by rw [← map_ofReal_mul]⟩

/-- Right tangential rational interpolation via Petrov–Galerkin projection: if `Wᵀ V = 1`, both
`lam • I_n - A` and `lam • I_r - Wᵀ A V` are invertible, and `(lam • I_n - A)⁻¹ B r_vec` lies in
the column space of `V`, then `G(lam) r_vec = G̃(lam) r_vec`. -/
theorem thm_rationalInterp_right [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1) (lam : ℂ) (r_vec : m → ℂ)
    (hfull : IsUnit (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hred : IsUnit (lam • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal))
    (hrange : (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
        (B.map Complex.ofReal *ᵥ r_vec) ∈
      LinearMap.range (V.map Complex.ofReal).mulVecLin) :
    transferFun A B C D lam *ᵥ r_vec =
      transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D lam *ᵥ r_vec := by
  obtain ⟨hWVc, hAc, hBc, hCc⟩ := proj_ofReal_identities A B C V W hWV
  have h := Matrix.petrovGalerkin_pencilTransfer_tangential_interp
    (1 : Matrix n n ℂ) (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
    (V.map Complex.ofReal) (W.map Complex.ofReal) lam r_vec hfull (by rwa [hWVc, hAc]) hrange
  rw [hWVc, hAc, hBc, hCc] at h
  simp only [transferFun_def, Matrix.pencilTransferWithFeedthrough_def, Matrix.add_mulVec, h]

/-- Left tangential rational interpolation via Petrov–Galerkin projection: if `Wᵀ V = 1`, both
`mu • I_n - A` and `mu • I_r - Wᵀ A V` are invertible, and `(mu • I_n - Aᵀ)⁻¹ Cᵀ l_vec` lies in
the column space of `W`, then `l_vecᵀ G(mu) = l_vecᵀ G̃(mu)`. -/
theorem thm_rationalInterp_left [Fintype p] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1) (mu : ℂ) (l_vec : p → ℂ)
    (hfull : IsUnit (mu • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hred : IsUnit (mu • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal))
    (hrange : (mu • (1 : Matrix n n ℂ) - (A.map Complex.ofReal)ᵀ)⁻¹ *ᵥ
        ((C.map Complex.ofReal)ᵀ *ᵥ l_vec) ∈
      LinearMap.range (W.map Complex.ofReal).mulVecLin) :
    l_vec ᵥ* transferFun A B C D mu =
      l_vec ᵥ* transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D mu := by
  obtain ⟨hWVc, hAc, hBc, hCc⟩ := proj_ofReal_identities A B C V W hWV
  have h := Matrix.petrovGalerkin_pencilTransfer_left_tangential_interp
    (1 : Matrix n n ℂ) (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
    (V.map Complex.ofReal) (W.map Complex.ofReal) mu l_vec hfull (by rwa [hWVc, hAc])
    (by simpa only [Matrix.transpose_one] using hrange)
  rw [hWVc, hAc, hBc, hCc] at h
  simp only [transferFun_def, Matrix.pencilTransferWithFeedthrough_def, Matrix.vecMul_add, h]

/-- Bitangential Hermite derivative interpolation via Petrov–Galerkin projection: when both the
right and left Krylov range conditions hold simultaneously at `lam`, the complex derivatives match
along `(l_vec, r_vec)`. -/
theorem thm_rationalInterp_hermite [Fintype m] [Fintype p] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1) (lam : ℂ) (l_vec : p → ℂ) (r_vec : m → ℂ)
    (hfull : IsUnit (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hred : IsUnit (lam • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal))
    (hrangeR : (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
        (B.map Complex.ofReal *ᵥ r_vec) ∈
      LinearMap.range (V.map Complex.ofReal).mulVecLin)
    (hrangeL : (lam • (1 : Matrix n n ℂ) - (A.map Complex.ofReal)ᵀ)⁻¹ *ᵥ
        ((C.map Complex.ofReal)ᵀ *ᵥ l_vec) ∈
      LinearMap.range (W.map Complex.ofReal).mulVecLin) :
    l_vec ⬝ᵥ (deriv (transferFun A B C D) lam *ᵥ r_vec) =
      l_vec ⬝ᵥ (deriv (transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D) lam *ᵥ r_vec) := by
  obtain ⟨hWVc, hAc, hBc, hCc⟩ := proj_ofReal_identities A B C V W hWV
  have hherm := Matrix.petrovGalerkin_pencilTransfer_hermite_tangential_interp
    (1 : Matrix n n ℂ) (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
    (V.map Complex.ofReal) (W.map Complex.ofReal) lam l_vec r_vec hfull (by rwa [hWVc, hAc])
    hrangeR (by simpa only [Matrix.transpose_one] using hrangeL)
  rw [hWVc, hAc, hBc, hCc] at hherm
  have hfun1 : transferFun A B C D = Matrix.pencilTransferWithFeedthrough (1 : Matrix n n ℂ)
      (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
      (D.map Complex.ofReal) := funext (transferFun_def A B C D)
  have hfun2 : transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D =
      Matrix.pencilTransferWithFeedthrough (1 : Matrix r r ℂ) ((Wᵀ * A * V).map Complex.ofReal)
        ((Wᵀ * B).map Complex.ofReal) ((C * V).map Complex.ofReal) (D.map Complex.ofReal) :=
    funext (transferFun_def (Wᵀ * A * V) (Wᵀ * B) (C * V) D)
  have hder_full : deriv (transferFun A B C D) lam =
      -(C.map Complex.ofReal * (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        (1 : Matrix n n ℂ) * (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        B.map Complex.ofReal) := by
    rw [hfun1]
    exact (Matrix.hasDerivAt_pencilTransferWithFeedthrough (1 : Matrix n n ℂ)
      (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal)
      (D.map Complex.ofReal) hfull).deriv
  have hder_red : deriv (transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D) lam =
      -((C * V).map Complex.ofReal *
        (lam • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal)⁻¹ *
        (1 : Matrix r r ℂ) *
        (lam • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal)⁻¹ *
        (Wᵀ * B).map Complex.ofReal) := by
    rw [hfun2]
    exact (Matrix.hasDerivAt_pencilTransferWithFeedthrough (1 : Matrix r r ℂ)
      ((Wᵀ * A * V).map Complex.ofReal) ((Wᵀ * B).map Complex.ofReal)
      ((C * V).map Complex.ofReal) (D.map Complex.ofReal) hred).deriv
  rw [hder_full, hder_red]
  simpa only [Matrix.neg_mulVec, dotProduct_neg, neg_inj, Matrix.mul_one, Matrix.mul_assoc]
    using hherm

/-- Real-direction specialization of right, left, and Hermite tangential rational interpolation
for real tangent vectors `r_vec : m → ℝ` and `l_vec : p → ℝ`. -/
theorem thm_rationalInterp_real [Fintype m] [Fintype p] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1) (lam : ℂ) (l_vec : p → ℝ) (r_vec : m → ℝ)
    (hfull : IsUnit (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hred : IsUnit (lam • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal))
    (hrangeR : (lam • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
        (B.map Complex.ofReal *ᵥ (Complex.ofReal ∘ r_vec)) ∈
      LinearMap.range (V.map Complex.ofReal).mulVecLin)
    (hrangeL : (lam • (1 : Matrix n n ℂ) - (A.map Complex.ofReal)ᵀ)⁻¹ *ᵥ
        ((C.map Complex.ofReal)ᵀ *ᵥ (Complex.ofReal ∘ l_vec)) ∈
      LinearMap.range (W.map Complex.ofReal).mulVecLin) :
    transferFun A B C D lam *ᵥ (Complex.ofReal ∘ r_vec) =
      transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D lam *ᵥ (Complex.ofReal ∘ r_vec) ∧
    (Complex.ofReal ∘ l_vec) ᵥ* transferFun A B C D lam =
      (Complex.ofReal ∘ l_vec) ᵥ* transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D lam ∧
    (Complex.ofReal ∘ l_vec) ⬝ᵥ
        (deriv (transferFun A B C D) lam *ᵥ (Complex.ofReal ∘ r_vec)) =
      (Complex.ofReal ∘ l_vec) ⬝ᵥ
        (deriv (transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D) lam *ᵥ
          (Complex.ofReal ∘ r_vec)) :=
  ⟨thm_rationalInterp_right A B C D V W hWV lam (Complex.ofReal ∘ r_vec) hfull hred hrangeR,
    thm_rationalInterp_left A B C D V W hWV lam (Complex.ofReal ∘ l_vec) hfull hred hrangeL,
    thm_rationalInterp_hermite A B C D V W hWV lam (Complex.ofReal ∘ l_vec)
      (Complex.ofReal ∘ r_vec) hfull hred hrangeR hrangeL⟩

end RationalInterpolation

/-! ### 3. IRKA (`alg:IRKA`) and Port-Hamiltonian IRKA (`alg:pHIRKA`) -/

section IRKA

variable {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
  [DecidableEq n] [DecidableEq r]

/-- IRKA fixed-point optimality theorem: if a Petrov–Galerkin reduced-order model
`(Wᵀ A V, Wᵀ B, C V, 0)` (`Wᵀ V = 1`) with biorthogonal pole-residue expansion `(lam, l, r_dir)`
satisfies the IRKA Krylov subspace conditions at the mirror shifts `-lam k`, then all three
`H₂`-optimality conditions hold at every `-lam k`. -/
theorem irka_fixed_point_satisfies_H2optimal
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (V W : Matrix n r ℝ) (hWV : Wᵀ * V = 1)
    {S T : Matrix r r ℂ} {lam : r → ℂ}
    (hbio : Matrix.IsBiorthogonalPencil (1 : Matrix r r ℂ)
      ((Wᵀ * A * V).map Complex.ofReal) S T lam)
    (hA : A.IsHurwitzStable) (hlam : ∀ k, lam k ∈ openLeftHalfPlane)
    (hrangeR : ∀ k : r,
      ((-lam k) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
          (B.map Complex.ofReal *ᵥ (fun j ↦ (Sᴴ * (Wᵀ * B).map Complex.ofReal) k j)) ∈
        LinearMap.range (V.map Complex.ofReal).mulVecLin)
    (hrangeL : ∀ k : r,
      ((-lam k) • (1 : Matrix n n ℂ) - (A.map Complex.ofReal)ᵀ)⁻¹ *ᵥ
          ((C.map Complex.ofReal)ᵀ *ᵥ ((C * V).map Complex.ofReal * T).col k) ∈
        LinearMap.range (W.map Complex.ofReal).mulVecLin)
    (k : r) :
    let l_k := ((C * V).map Complex.ofReal * T).col k
    let r_k := fun j ↦ (Sᴴ * (Wᵀ * B).map Complex.ofReal) k j
    transferFun A B C 0 (-lam k) *ᵥ r_k =
        transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) 0 (-lam k) *ᵥ r_k ∧
      l_k ᵥ* transferFun A B C 0 (-lam k) =
        l_k ᵥ* transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) 0 (-lam k) ∧
      l_k ⬝ᵥ (deriv (transferFun A B C 0) (-lam k) *ᵥ r_k) =
        l_k ⬝ᵥ (deriv (transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) 0) (-lam k) *ᵥ r_k) := by
  dsimp only
  have hre_pos : 0 ≤ (-lam k).re := by
    simp only [Complex.neg_re]; linarith [Complex.mem_openLeftHalfPlane_iff.mp (hlam k)]
  have hfull : IsUnit ((-lam k) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) :=
    (isHurwitzPencil_of_isHurwitzStable hA).2 (-lam k) hre_pos
  have hred : IsUnit ((-lam k) • (1 : Matrix r r ℂ) - (Wᵀ * A * V).map Complex.ofReal) :=
    ((Matrix.isHurwitzPencil_iff_re_neg hbio).mpr
      fun a ↦ Complex.mem_openLeftHalfPlane_iff.mp (hlam a)).2 (-lam k) hre_pos
  exact ⟨thm_rationalInterp_right A B C 0 V W hWV (-lam k) _ hfull hred (hrangeR k),
    thm_rationalInterp_left A B C 0 V W hWV (-lam k) _ hfull hred (hrangeL k),
    thm_rationalInterp_hermite A B C 0 V W hWV (-lam k) _ _ hfull hred (hrangeR k) (hrangeL k)⟩

end IRKA

section PHIRKA

variable {n m r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Left projection matrix `W = Q V (Vᵀ Q V)⁻¹` used by structure-preserving port-Hamiltonian
IRKA. -/
def phIrkaW (Q : Matrix n n ℝ) (V : Matrix n r ℝ) : Matrix n r ℝ :=
  Q * V * (Vᵀ * Q * V)⁻¹

/-- Definitional expansion of `phIrkaW`. -/
theorem phIrkaW_def (Q : Matrix n n ℝ) (V : Matrix n r ℝ) :
    phIrkaW Q V = Q * V * (Vᵀ * Q * V)⁻¹ := by rfl

/-- Biorthogonality `Wᵀ V = 1` of the IRKA-pH test basis `W = Q V (Vᵀ Q V)⁻¹` for positive
definite `Q` and full-column-rank `V`. -/
theorem phIrka_biorthogonal {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    (phIrkaW Q V)ᵀ * V = 1 := by
  have hQr : (Vᵀ * Q * V).PosDef := Dynamics.congruence_posDef hQ hV
  have hQrdet : IsUnit (Vᵀ * Q * V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_posDef hQr)
  rw [phIrkaW_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    transpose_eq_self_of_posDef hQr, transpose_eq_self_of_posDef hQ]
  calc (Vᵀ * Q * V)⁻¹ * (Vᵀ * Q) * V = (Vᵀ * Q * V)⁻¹ * (Vᵀ * Q * V) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hQrdet

/-- Structure preservation for port-Hamiltonian IRKA: given a port-Hamiltonian representation
`(J, R, Q, G, P, S, N)` of `(A, B, C, D)` and full-column-rank `V`, setting
`W = Q V (Vᵀ Q V)⁻¹`, `J̃ = Wᵀ J W`, `R̃ = Wᵀ R W`, `Q̃ = Vᵀ Q V`, `G̃ = Wᵀ G`, `P̃ = Wᵀ P`
yields a valid port-Hamiltonian representation of `(Wᵀ A V, Wᵀ B, C V, D)`. -/
theorem phIrka_preserves_pH [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsPHRepresentation A B C D J R Q G P S N)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    let W := phIrkaW Q V
    IsPHRepresentation (Wᵀ * A * V) (Wᵀ * B) (C * V) D
      (Wᵀ * J * W) (Wᵀ * R * W) (Vᵀ * Q * V) (Wᵀ * G) (Wᵀ * P) S N := by
  classical
  have := Fintype.ofFinite m
  dsimp only
  obtain ⟨hQ, hA, hB, hC, hD, hskew, hpsd⟩ := isPHRepresentation_iff.mp hPH
  set Qr : Matrix r r ℝ := Vᵀ * Q * V
  set W : Matrix n r ℝ := phIrkaW Q V
  have hQr : Qr.PosDef := Dynamics.congruence_posDef hQ hV
  have hWQr : W * Qr = Q * V := by
    change phIrkaW Q V * Qr = Q * V
    rw [phIrkaW_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Qr ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_posDef hQr)),
      Matrix.mul_one]
  let M : Matrix (n ⊕ m) (r ⊕ m) ℝ := Matrix.fromBlocks W 0 0 1
  have hA' : Wᵀ * A * V = (Wᵀ * J * W - Wᵀ * R * W) * Qr := by
    calc Wᵀ * A * V = Wᵀ * ((J - R) * (Q * V)) := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * ((J - R) * (W * Qr)) := by rw [← hWQr]
      _ = (Wᵀ * J * W - Wᵀ * R * W) * Qr := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hC' : C * V = (Wᵀ * G + Wᵀ * P)ᵀ * Qr := by
    calc C * V = (G + P)ᵀ * (Q * V) := by rw [hC, Matrix.mul_assoc]
      _ = (G + P)ᵀ * (W * Qr) := by rw [← hWQr]
      _ = (Wᵀ * G + Wᵀ * P)ᵀ * Qr := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_add, Matrix.transpose_mul,
            Matrix.transpose_transpose]
  have hskew_eq : Matrix.fromBlocks (-(Wᵀ * J * W)) (-(Wᵀ * G)) (Wᵀ * G)ᵀ N =
      Mᵀ * Matrix.fromBlocks (-J) (-G) Gᵀ N * M := by
    simp only [M, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpsd_eq : Matrix.fromBlocks (Wᵀ * R * W) (Wᵀ * P) (Wᵀ * P)ᵀ S =
      Mᵀ * Matrix.fromBlocks R P Pᵀ S * M := by
    simp only [M, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact isPHRepresentation_iff.mpr ⟨hQr, hA', by rw [hB, Matrix.mul_sub], hC', hD,
    by rw [hskew_eq]; exact Dynamics.congruence_skewSymm hskew M,
    by rw [hpsd_eq]; exact Dynamics.congruence_posSemidef hpsd M⟩

/-- Port-Hamiltonian structure preservation of the projected IRKA-pH reduced-order model. -/
theorem phIrka_isPortHamiltonian [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsPHRepresentation A B C D J R Q G P S N)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    let W := phIrkaW Q V
    IsPortHamiltonian (Wᵀ * A * V) (Wᵀ * B) (C * V) D :=
  isPortHamiltonian_iff.mpr ⟨_, _, _, _, _, _, _, phIrka_preserves_pH hPH hV⟩

/-- Sign-convention variant of IRKA-pH structure preservation with feedthrough `D = S - N`. -/
theorem phIrka_preserves_pH_sub_N [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hQ : Q.PosDef) (hA : A = (J - R) * Q) (hB : B = G - P) (hC : C = (G + P)ᵀ * Q)
    (hD : D = S - N) (hJ : Jᵀ = -J) (hN : Nᵀ = -N)
    (hpsd : (Matrix.fromBlocks R P Pᵀ S).PosSemidef)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    let W := phIrkaW Q V
    IsPHRepresentation (Wᵀ * A * V) (Wᵀ * B) (C * V) D
      (Wᵀ * J * W) (Wᵀ * R * W) (Vᵀ * Q * V) (Wᵀ * G) (Wᵀ * P) S (-N) := by
  have hskew : (Matrix.fromBlocks (-J) (-G) Gᵀ (-N))ᵀ = -Matrix.fromBlocks (-J) (-G) Gᵀ (-N) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_neg,
      Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose, hJ, hN]; simp
  exact phIrka_preserves_pH
    (isPHRepresentation_iff.mpr ⟨hQ, hA, hB, hC, by rwa [sub_eq_add_neg] at hD, hskew, hpsd⟩) hV

/-- Right tangential interpolation of the IRKA-pH reduced-order model whenever
`(s • I_n - A)⁻¹ B b` lies in the column space of `V`. -/
theorem phIrka_right_interp [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec)
    (s : ℂ) (b : m → ℂ)
    (hfull : IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hred : IsUnit (s • (1 : Matrix r r ℂ) - ((phIrkaW Q V)ᵀ * A * V).map Complex.ofReal))
    (hrange : (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
        (B.map Complex.ofReal *ᵥ b) ∈
      LinearMap.range (V.map Complex.ofReal).mulVecLin) :
    let W := phIrkaW Q V
    transferFun A B C D s *ᵥ b = transferFun (Wᵀ * A * V) (Wᵀ * B) (C * V) D s *ᵥ b :=
  thm_rationalInterp_right A B C D V (phIrkaW Q V) (phIrka_biorthogonal hQ hV) s b hfull hred hrange

end PHIRKA

end Papers.arxiv_2103_13194
