module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bendokat, Ralf Zimmermann,
   "Efficient Quasi-Geodesics on the Stiefel Manifold", arXiv:2105.07017,
   https://arxiv.org/abs/2105.07017, DOI: https://doi.org/10.1007/978-3-030-80209-7_82. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Foundations for Quasi-Geodesics on the Stiefel Manifold

This module formalizes the geometric setup of Section 2 and the shared block-matrix exponential
calculus for Thomas Bendokat and Ralf Zimmermann, *Efficient Quasi-Geodesics on the Stiefel
Manifold* (`arXiv:2105.07017`, `quasigeodesics_arxiv.tex`).

## Main definitions

* `hcatMat`, `vcatMat`: horizontal and vertical block-concatenation helpers matching
  `Matrix.fromBlocks`.
* `Stiefel`: the Stiefel manifold $\mathrm{St}(n, p) = \{U \in \mathbb{R}^{n \times p} \mid
  U^T U = I_p\}$ backed by `Matrix.IsOrthonormalCols`.
* `StiefelTangent`: the tangent space $T_U \mathrm{St}(n, p)$ at $U \in \mathrm{St}(n, p)$.
* `IsOrthonormalCompletion`: predicate asserting that $\begin{pmatrix} U & U_\perp \end{pmatrix}$
  is orthogonal.
* `canonicalInner`, `canonicalNormSq`, `frobeniusNormSq`: the canonical Riemannian inner product
  $g_U(\Delta_1, \Delta_2) = \mathrm{tr}(\Delta_1^T (I_n - \tfrac{1}{2} U U^T) \Delta_2)$
  and Frobenius norm squared.
* `covariantAccel`, `IsQuasiGeodesic`, `IsGeodesic`, `curveLength`: covariant acceleration along a
  curve on $\mathrm{St}(n, p)$ (eq. (4)), quasi-geodesics, geodesics, and curve length.
* `riemExp`, `riemExpEconomy`: the full and QR-reduced Riemannian exponential formulas (Section 2).

## Main results

* `mem_stiefelTangent_iff_exists_decomp`: equivalence between $U^T \Delta \in \mathfrak{so}(p)$ and
  the parameterization $\Delta = U A + U_\perp B$.
* `exists_orthonormalCompletion`: every $U \in \mathrm{St}(n, p)$ admits an orthonormal completion.
* `riemExp_eq_riemExpEconomy`: equality of the full and economy-size Riemannian exponentials.
* `exp_skewAdjoint_mem_orthogonalGroup`, `exp_transpose_of_skewAdjoint`, `exp_fromBlocks_diag`,
  `exp_fromBlocks_skew_diagonal`: block matrix exponential identities used in Sections 3.1 and 3.2.
-/

public section

namespace Papers.arxiv_2105_07017

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 0. Horizontal and Vertical Block Concatenation Helpers -/

/-- Horizontal block concatenation $\begin{pmatrix} A & B \end{pmatrix}$ of two matrices with the
same row index type `m`. -/
def hcatMat {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    Matrix m (n₁ ⊕ n₂) R :=
  Matrix.of fun i j ↦ Sum.elim (A i) (B i) j

/-- Vertical block concatenation $\begin{pmatrix} A \\ B \end{pmatrix}$ of two matrices with the
same column index type `n`. -/
def vcatMat {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    Matrix (m₁ ⊕ m₂) n R :=
  Matrix.of fun i j ↦ Sum.elim (fun a ↦ A a j) (fun b ↦ B b j) i

@[simp]
theorem hcatMat_apply_inl {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R)
    (i : m) (j : n₁) : hcatMat A B i (Sum.inl j) = A i j := by rfl

@[simp]
theorem hcatMat_apply_inr {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R)
    (i : m) (j : n₂) : hcatMat A B i (Sum.inr j) = B i j := by rfl

@[simp]
theorem vcatMat_apply_inl {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R)
    (i : m₁) (j : n) : vcatMat A B (Sum.inl i) j = A i j := by rfl

@[simp]
theorem vcatMat_apply_inr {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R)
    (i : m₂) (j : n) : vcatMat A B (Sum.inr i) j = B i j := by rfl

@[simp]
theorem transpose_hcatMat {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (hcatMat A B)ᵀ = vcatMat Aᵀ Bᵀ := by
  ext i j
  cases i <;> rfl

@[simp]
theorem transpose_vcatMat {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    (vcatMat A B)ᵀ = hcatMat Aᵀ Bᵀ := by
  ext i j
  cases j <;> rfl

@[simp]
theorem hcatMat_mul_vcatMat {m n₁ n₂ k R : Type*} [Fintype n₁] [Fintype n₂] [NonUnitalSemiring R]
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) (C : Matrix n₁ k R) (D : Matrix n₂ k R) :
    hcatMat A B * vcatMat C D = A * C + B * D := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem vcatMat_mul_hcatMat {m₁ m₂ n k₁ k₂ R : Type*} [Fintype n] [NonUnitalSemiring R]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) (C : Matrix n k₁ R) (D : Matrix n k₂ R) :
    vcatMat A B * hcatMat C D = Matrix.fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem hcatMat_mul_fromBlocks {m n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [NonUnitalSemiring R]
    (U : Matrix m n₁ R) (V : Matrix m n₂ R)
    (A : Matrix n₁ k₁ R) (B : Matrix n₁ k₂ R) (C : Matrix n₂ k₁ R) (D : Matrix n₂ k₂ R) :
    hcatMat U V * Matrix.fromBlocks A B C D = hcatMat (U * A + V * C) (U * B + V * D) := by
  ext i j
  cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp]
theorem fromBlocks_mul_vcatMat {m₁ m₂ n₁ n₂ k R : Type*} [Fintype n₁] [Fintype n₂]
    [NonUnitalSemiring R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₁ n₂ R) (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R)
    (X : Matrix n₁ k R) (Y : Matrix n₂ k R) :
    Matrix.fromBlocks A B C D * vcatMat X Y = vcatMat (A * X + B * Y) (C * X + D * Y) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp]
theorem mul_hcatMat {m n k₁ k₂ R : Type*} [Fintype n] [NonUnitalSemiring R]
    (M : Matrix m n R) (A : Matrix n k₁ R) (B : Matrix n k₂ R) :
    M * hcatMat A B = hcatMat (M * A) (M * B) := by
  ext i j
  cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem vcatMat_mul {m₁ m₂ n k R : Type*} [Fintype n] [NonUnitalSemiring R]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) (M : Matrix n k R) :
    vcatMat A B * M = vcatMat (A * M) (B * M) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply]

theorem hcatMat_mul_vcatMat_one_zero {m n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [Semiring R]
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    hcatMat A B * vcatMat (1 : Matrix n₁ n₁ R) (0 : Matrix n₂ n₁ R) = A := by
  simp

theorem hcatMat_mul_vcatMat_zero_one {m n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [Semiring R]
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    hcatMat A B * vcatMat (0 : Matrix n₁ n₂ R) (1 : Matrix n₂ n₂ R) = B := by
  simp

/-! ### 1. Stiefel Manifold, Tangent Space, and Canonical Metric -/

/-- The Stiefel manifold $\mathrm{St}(n, p) = \{U \in \mathbb{R}^{n \times p} \mid U^T U = I_p\}$,
using the canonical orthonormal-column predicate `Matrix.IsOrthonormalCols`. -/
def Stiefel (n p : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {U | U.IsOrthonormalCols}

/-- Definitional expansion of `Stiefel`. -/
theorem stiefel_def (n p : ℕ) : Stiefel n p = {U | U.IsOrthonormalCols} := by rfl

@[simp]
theorem mem_stiefel_iff {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ} :
    U ∈ Stiefel n p ↔ Uᵀ * U = 1 :=
  Matrix.isOrthonormalCols_iff

/-- Membership in the real skew-symmetric matrices `skewAdjoint (Matrix m m ℝ)` is characterized
by `Aᵀ = -A`. -/
theorem mem_skewAdjoint_real_iff {m : Type*} {A : Matrix m m ℝ} :
    A ∈ skewAdjoint (Matrix m m ℝ) ↔ Aᵀ = -A := by
  change Aᴴ = -A ↔ Aᵀ = -A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The tangent space $T_U \mathrm{St}(n, p) = \{\Delta \in \mathbb{R}^{n \times p} \mid
U^T \Delta \in \mathfrak{so}(p)\}$. -/
def StiefelTangent {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {Δ | Uᵀ * Δ ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)}

/-- Definitional expansion of `StiefelTangent`. -/
theorem stiefelTangent_def {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) :
    StiefelTangent U = {Δ | Uᵀ * Δ ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)} := by rfl

@[simp]
theorem mem_stiefelTangent_iff {n p : ℕ} {U Δ : Matrix (Fin n) (Fin p) ℝ} :
    Δ ∈ StiefelTangent U ↔ (Uᵀ * Δ)ᵀ = -(Uᵀ * Δ) := by
  rw [stiefelTangent_def, Set.mem_ofPred_eq, mem_skewAdjoint_real_iff]

theorem mem_stiefelTangent_iff_add_eq_zero {n p : ℕ} {U Δ : Matrix (Fin n) (Fin p) ℝ} :
    Δ ∈ StiefelTangent U ↔ Uᵀ * Δ + Δᵀ * U = 0 := by
  rw [mem_stiefelTangent_iff, Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · intro h
    rw [h, add_neg_cancel]
  · intro h
    exact eq_neg_of_add_eq_zero_right h

/-- An orthonormal completion $U_\perp \in \mathbb{R}^{n \times q}$ of
$U \in \mathbb{R}^{n \times p}$ means that $\begin{pmatrix} U & U_\perp \end{pmatrix}$ is
orthogonal, i.e., $U^T U = I_p$, $U_\perp^T U_\perp = I_q$, $U^T U_\perp = 0$, and
$U U^T + U_\perp U_\perp^T = I_n$. -/
def IsOrthonormalCompletion {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ)
    (U_perp : Matrix (Fin n) (Fin q) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U_perpᵀ * U_perp = 1 ∧ Uᵀ * U_perp = 0 ∧ U * Uᵀ + U_perp * U_perpᵀ = 1

/-- Definitional expansion of `IsOrthonormalCompletion`. -/
theorem isOrthonormalCompletion_def {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ)
    (U_perp : Matrix (Fin n) (Fin q) ℝ) :
    IsOrthonormalCompletion U U_perp ↔
      Uᵀ * U = 1 ∧ U_perpᵀ * U_perp = 1 ∧ Uᵀ * U_perp = 0 ∧
        U * Uᵀ + U_perp * U_perpᵀ = 1 :=
  Iff.rfl

theorem IsOrthonormalCompletion.transpose_mul_self_left {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : Uᵀ * U = 1 := h.1

theorem IsOrthonormalCompletion.transpose_mul_self_right {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U_perpᵀ * U_perp = 1 := h.2.1

theorem IsOrthonormalCompletion.transpose_mul_perp {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : Uᵀ * U_perp = 0 := h.2.2.1

theorem IsOrthonormalCompletion.perp_transpose_mul {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U_perpᵀ * U = 0 := by
  have h1 := congr_arg Matrix.transpose h.2.2.1
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h1

theorem IsOrthonormalCompletion.proj_add_eq_one {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U * Uᵀ + U_perp * U_perpᵀ = 1 := h.2.2.2

theorem IsOrthonormalCompletion.perp_mul_perp_transpose {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U_perp * U_perpᵀ = 1 - U * Uᵀ :=
  eq_sub_of_add_eq' h.2.2.2

theorem IsOrthonormalCompletion.mem_stiefel {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U ∈ Stiefel n p :=
  mem_stiefel_iff.2 h.1

theorem IsOrthonormalCompletion.perp_mem_stiefel {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) : U_perp ∈ Stiefel n q :=
  mem_stiefel_iff.2 h.2.1

/-- The horizontal block matrix `hcatMat U U_perp` of an orthonormal completion satisfies
`Wᵀ * W = 1`. -/
theorem IsOrthonormalCompletion.hcatMat_transpose_mul {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) :
    (hcatMat U U_perp)ᵀ * hcatMat U U_perp = 1 := by
  rw [transpose_hcatMat, vcatMat_mul_hcatMat, h.1, h.2.1, h.2.2.1, h.perp_transpose_mul,
    Matrix.fromBlocks_one]

/-- The horizontal block matrix `hcatMat U U_perp` of an orthonormal completion satisfies
`W * Wᵀ = 1`. -/
theorem IsOrthonormalCompletion.hcatMat_mul_transpose {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (h : IsOrthonormalCompletion U U_perp) :
    hcatMat U U_perp * (hcatMat U U_perp)ᵀ = 1 := by
  rw [transpose_hcatMat, hcatMat_mul_vcatMat, h.2.2.2]

/-- Section 2 parameterization of $T_U \mathrm{St}(n, p)$: given an orthonormal completion
$U_\perp$, $\Delta \in T_U \mathrm{St}(n, p)$ iff $\Delta = U A + U_\perp B$ for some
$A \in \mathfrak{so}(p)$ and $B \in \mathbb{R}^{q \times p}$. -/
theorem mem_stiefelTangent_iff_exists_decomp {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp) {Δ : Matrix (Fin n) (Fin p) ℝ} :
    Δ ∈ StiefelTangent U ↔
      ∃ (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ),
        A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧ Δ = U * A + U_perp * B := by
  constructor
  · intro hΔ
    refine ⟨Uᵀ * Δ, U_perpᵀ * Δ, hΔ, ?_⟩
    calc
      Δ = (1 : Matrix (Fin n) (Fin n) ℝ) * Δ := (Matrix.one_mul Δ).symm
      _ = (U * Uᵀ + U_perp * U_perpᵀ) * Δ := by rw [hcomp.2.2.2]
      _ = U * (Uᵀ * Δ) + U_perp * (U_perpᵀ * Δ) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  · rintro ⟨A, B, hA, rfl⟩
    rw [mem_stiefelTangent_iff]
    have hmul : Uᵀ * (U * A + U_perp * B) = A := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hcomp.1, Matrix.one_mul,
        ← Matrix.mul_assoc, hcomp.2.2.1, Matrix.zero_mul, add_zero]
    rw [hmul]
    exact mem_skewAdjoint_real_iff.1 hA

/-- Every point $U \in \mathrm{St}(n, p)$ admits an orthonormal completion
$U_\perp \in \mathbb{R}^{n \times (n - p)}$. -/
theorem exists_orthonormalCompletion {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) :
    ∃ U_perp : Matrix (Fin n) (Fin (n - p)) ℝ, IsOrthonormalCompletion U U_perp := by
  have hle : p ≤ n := Matrix.IsOrthonormalCols.le_of_fin hU
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD U
  rcases hD with ⟨hDU, hDV, hs_nn, _, hUeq⟩
  have hDU_mul : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hDU
  have hDU_mul' : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hDU
  have hDV_mul : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hDV
  have hmin : min n p = p := Nat.min_eq_right hle
  have hs_one : ∀ i : Fin (min n p), D.s i = 1 := by
    have hUtU : Uᵀ * U = 1 := mem_stiefel_iff.1 hU
    have hsig : D.sigmaMatrixᵀ * D.sigmaMatrix = 1 := by
      have h1 : D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ = 1 := by
        calc
          D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ
              = (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
                have h2 : D.sigmaMatrixᵀ * (D.Uᵀ * (D.U * (D.sigmaMatrix * D.Vᵀ))) =
                    D.sigmaMatrixᵀ * (D.sigmaMatrix * D.Vᵀ) := by
                  rw [← Matrix.mul_assoc D.Uᵀ, hDU_mul, Matrix.one_mul]
                rw [h2]
          _ = D.evalᵀ * D.eval := by rw [Matrix.FullSVD.eval_def]
          _ = Uᵀ * U := by rw [← hUeq]
          _ = 1 := hUtU
      calc
        D.sigmaMatrixᵀ * D.sigmaMatrix
            = D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ) * D.V := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Vᵀ, hDV_mul, Matrix.one_mul,
                Matrix.mul_one]
        _ = D.Vᵀ * 1 * D.V := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hDV_mul]
    intro i
    have hdiag := congr_fun (congr_fun hsig (Fin.cast hmin i)) (Fin.cast hmin i)
    have hsq : D.s i ^ 2 = 1 := by
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
      have hsum :
          ∑ k : Fin n, D.sigmaMatrixᵀ (Fin.cast hmin i) k *
            D.sigmaMatrix k (Fin.cast hmin i) = D.s i * D.s i := by
        rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_left n p)⟩]
        · simp [Matrix.FullSVD.sigmaMatrix_apply]
        · intro k _ hk
          have hne : k.1 ≠ i.1 := fun heq ↦ hk (Fin.ext heq)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at hdiag
      linarith [sq (D.s i)]
    nlinarith [hs_nn i]
  let U_perp : Matrix (Fin n) (Fin (n - p)) ℝ :=
    Matrix.of fun i j ↦ D.U i ⟨p + j.1, by omega⟩
  have hU_cols : ∀ i : Fin n, ∀ j : Fin p,
      U i j = ∑ k : Fin p, D.U i ⟨k.1, by omega⟩ * D.V j k := by
    intro i j
    rw [hUeq, Matrix.FullSVD.eval_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte]
      rw [hs_one, mul_one]
    · intro l _ hl
      have hne : l.1 ≠ k.1 := fun heq ↦ hl (Fin.ext heq)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hU_eq_lead : U = (Matrix.of fun i (k : Fin p) ↦ D.U i ⟨k.1, by omega⟩) * D.Vᵀ := by
    ext i j
    rw [hU_cols, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.transpose_apply]
  refine ⟨U_perp, mem_stiefel_iff.1 hU, ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply]
    have hdot := congr_fun (congr_fun hDU_mul ⟨p + a.1, by omega⟩) ⟨p + b.1, by omega⟩
    rw [Matrix.mul_apply] at hdot
    simpa [U_perp, Matrix.one_apply, Fin.ext_iff] using hdot
  · rw [hU_eq_lead, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hzero : (Matrix.of fun i (k : Fin p) ↦ D.U i ⟨k.1, by omega⟩)ᵀ * U_perp = 0 := by
      ext a b
      rw [Matrix.mul_apply]
      have hdot := congr_fun (congr_fun hDU_mul ⟨a.1, by omega⟩) ⟨p + b.1, by omega⟩
      rw [Matrix.mul_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)] at hdot
      simpa [U_perp] using hdot
    rw [hzero, Matrix.mul_zero]
  · have hUUt : U * Uᵀ =
        (Matrix.of fun i (k : Fin p) ↦ D.U i ⟨k.1, by omega⟩) *
          (Matrix.of fun i (k : Fin p) ↦ D.U i ⟨k.1, by omega⟩)ᵀ := by
      rw [hU_eq_lead, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc D.Vᵀ, hDV_mul, Matrix.one_mul]
    rw [hUUt]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hrow := congr_fun (congr_fun hDU_mul' i) j
    rw [Matrix.mul_apply] at hrow
    rw [← hrow]
    let e : Fin p ⊕ Fin (n - p) ≃ Fin n :=
      (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hle))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1

/-- The canonical Riemannian inner product on $T_U \mathrm{St}(n, p)$ (Section 2):
$$g_U(\Delta_1, \Delta_2) = \mathrm{tr}\!\left(\Delta_1^T (I_n - \tfrac{1}{2} U U^T)
\Delta_2\right).$$ -/
noncomputable def canonicalInner {n p : ℕ} (U Δ₁ Δ₂ : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (Δ₁ᵀ * (1 - ((1 : ℝ) / 2) • (U * Uᵀ)) * Δ₂).trace

/-- Definitional expansion of `canonicalInner`. -/
theorem canonicalInner_def {n p : ℕ} (U Δ₁ Δ₂ : Matrix (Fin n) (Fin p) ℝ) :
    canonicalInner U Δ₁ Δ₂ = (Δ₁ᵀ * (1 - ((1 : ℝ) / 2) • (U * Uᵀ)) * Δ₂).trace := by rfl

/-- The canonical Riemannian squared norm $\|\Delta\|_U^2 = g_U(\Delta, \Delta)$. -/
noncomputable def canonicalNormSq {n p : ℕ} (U Δ : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  canonicalInner U Δ Δ

/-- Definitional expansion of `canonicalNormSq`. -/
theorem canonicalNormSq_def {n p : ℕ} (U Δ : Matrix (Fin n) (Fin p) ℝ) :
    canonicalNormSq U Δ = canonicalInner U Δ Δ := by rfl

/-- The squared Frobenius norm $\|M\|_F^2 = \mathrm{tr}(M^T M)$ of a real matrix. -/
noncomputable def frobeniusNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Definitional expansion of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = (Mᵀ * M).trace := by rfl

theorem frobeniusNormSq_eq_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = ∑ j : Fin n, ∑ i : Fin m, M i j ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

theorem frobeniusNormSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (M i j)

theorem frobeniusNormSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∑ i : Fin m, M i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (M i j)).1 h
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin m)), M i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (M i j)).1 (h1 j (Finset.mem_univ j))
    exact sq_eq_zero_iff.1 (h2 i (Finset.mem_univ i))
  · rintro rfl
    simp

/-- Evaluating `canonicalInner` on tangent vectors decomposed as $U A_i + W B_i$ where
$U^T U = I_p$, $W^T W = I_q$, and $U^T W = 0$. -/
theorem canonicalInner_decomp {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ}
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (hUW : Uᵀ * W = 0)
    (A₁ A₂ : Matrix (Fin p) (Fin p) ℝ) (B₁ B₂ : Matrix (Fin q) (Fin p) ℝ) :
    canonicalInner U (U * A₁ + W * B₁) (U * A₂ + W * B₂) =
      (1 / 2 : ℝ) * (A₁ᵀ * A₂).trace + (B₁ᵀ * B₂).trace := by
  have hWU : Wᵀ * U = 0 := by
    have h1 := congr_arg Matrix.transpose hUW
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h1
  have hmid : (1 - ((1 : ℝ) / 2) • (U * Uᵀ)) * (U * A₂ + W * B₂) =
      ((1 : ℝ) / 2) • (U * A₂) + W * B₂ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add]
    have h1 : U * Uᵀ * (U * A₂) = U * A₂ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have h2 : U * Uᵀ * (W * B₂) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUW, Matrix.zero_mul, Matrix.mul_zero]
    rw [h1, h2, add_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [canonicalInner_def, Matrix.mul_assoc, hmid]
  have hprod : (U * A₁ + W * B₁)ᵀ * (((1 : ℝ) / 2) • (U * A₂) + W * B₂) =
      ((1 : ℝ) / 2) • (A₁ᵀ * A₂) + B₁ᵀ * B₂ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    have hAA : A₁ᵀ * Uᵀ * (U * A₂) = A₁ᵀ * A₂ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have hAB : A₁ᵀ * Uᵀ * (W * B₂) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUW, Matrix.zero_mul, Matrix.mul_zero]
    have hBA : B₁ᵀ * Wᵀ * (U * A₂) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWU, Matrix.zero_mul, Matrix.mul_zero]
    have hBB : B₁ᵀ * Wᵀ * (W * B₂) = B₁ᵀ * B₂ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul]
    rw [hAA, hAB, hBA, hBB, smul_zero, add_zero, zero_add]
  rw [hprod, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Evaluating `canonicalNormSq` on a decomposed tangent vector $U A + W B$ where
$U^T U = I_p$, $W^T W = I_q$, $U^T W = 0$. -/
theorem canonicalNormSq_decomp {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ}
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (hUW : Uᵀ * W = 0)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) :
    canonicalNormSq U (U * A + W * B) =
      (1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace :=
  canonicalInner_decomp hU hW hUW A A B B

/-- Evaluating `canonicalNormSq` on a horizontal vector $W B$ where $U^T W = 0$ and
$W^T W = I_q$. -/
theorem canonicalNormSq_horiz {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ}
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) (hUW : Uᵀ * W = 0)
    (B : Matrix (Fin q) (Fin p) ℝ) :
    canonicalNormSq U (W * B) = frobeniusNormSq B := by
  have h := canonicalNormSq_decomp hU hW hUW 0 B
  simpa [frobeniusNormSq_def] using h

/-! ### 2. Covariant Acceleration, Quasi-Geodesics, Geodesics, and Curve Length -/

/-- Covariant acceleration $D_t \dot{\gamma}(t)$ along a curve $\gamma : \mathbb{R} \to
\mathrm{St}(n, p)$ under the canonical metric (eq. (4), citing Edelman–Arias–Smith 1998,
eqs. (2.41), (2.48)):
$$D_t \dot{\gamma}(t) = \ddot{\gamma}(t) + \dot{\gamma}(t)\dot{\gamma}(t)^T \gamma(t)
  + \gamma(t)\left((\gamma(t)^T \dot{\gamma}(t))^2 + \dot{\gamma}(t)^T \dot{\gamma}(t)\right).$$ -/
noncomputable def covariantAccel {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  deriv (deriv γ) t + deriv γ t * (deriv γ t)ᵀ * γ t +
    γ t * (((γ t)ᵀ * deriv γ t) ^ 2 + (deriv γ t)ᵀ * deriv γ t)

/-- Definitional expansion of `covariantAccel`. -/
theorem covariantAccel_def {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) (t : ℝ) :
    covariantAccel γ t =
      deriv (deriv γ) t + deriv γ t * (deriv γ t)ᵀ * γ t +
        γ t * (((γ t)ᵀ * deriv γ t) ^ 2 + (deriv γ t)ᵀ * deriv γ t) := by rfl

/-- A *quasi-geodesic* on $\mathrm{St}(n, p)$ (Sections 1 & 3) is a $C^2$ curve in
$\mathrm{St}(n, p)$ with constant canonical speed and constant canonical-norm covariant
acceleration. -/
def IsQuasiGeodesic {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ t, γ t ∈ Stiefel n p) ∧ ContDiff ℝ 2 γ ∧
    (∃ v : ℝ, ∀ t, canonicalNormSq (γ t) (deriv γ t) = v) ∧
    (∃ a : ℝ, ∀ t, canonicalNormSq (γ t) (covariantAccel γ t) = a)

/-- Definitional expansion of `IsQuasiGeodesic`. -/
theorem isQuasiGeodesic_def {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) :
    IsQuasiGeodesic γ ↔
      (∀ t, γ t ∈ Stiefel n p) ∧ ContDiff ℝ 2 γ ∧
        (∃ v : ℝ, ∀ t, canonicalNormSq (γ t) (deriv γ t) = v) ∧
        (∃ a : ℝ, ∀ t, canonicalNormSq (γ t) (covariantAccel γ t) = a) := Iff.rfl

/-- A *geodesic* on $\mathrm{St}(n, p)$ under the canonical metric is a $C^2$ curve in
$\mathrm{St}(n, p)$ with vanishing covariant acceleration $D_t \dot{\gamma}(t) = 0$. -/
def IsGeodesic {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ t, γ t ∈ Stiefel n p) ∧ ContDiff ℝ 2 γ ∧ ∀ t, covariantAccel γ t = 0

/-- Definitional expansion of `IsGeodesic`. -/
theorem isGeodesic_def {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) :
    IsGeodesic γ ↔ (∀ t, γ t ∈ Stiefel n p) ∧ ContDiff ℝ 2 γ ∧ ∀ t, covariantAccel γ t = 0 :=
  Iff.rfl

/-- Arc length of a curve $\gamma : [0, 1] \to \mathrm{St}(n, p)$ under the canonical metric:
$L(\gamma) = \int_0^1 \sqrt{g_{\gamma(t)}(\dot{\gamma}(t), \dot{\gamma}(t))}\, \mathrm{d}t$. -/
noncomputable def curveLength {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (canonicalNormSq (γ t) (deriv γ t))

/-- Definitional expansion of `curveLength`. -/
theorem curveLength_def {n p : ℕ} (γ : ℝ → Matrix (Fin n) (Fin p) ℝ) :
    curveLength γ = ∫ t in (0 : ℝ)..1, Real.sqrt (canonicalNormSq (γ t) (deriv γ t)) := by rfl

theorem curveLength_of_const_speed {n p : ℕ} {γ : ℝ → Matrix (Fin n) (Fin p) ℝ} {v : ℝ}
    (hv : ∀ t, canonicalNormSq (γ t) (deriv γ t) = v) :
    curveLength γ = Real.sqrt v := by
  rw [curveLength_def]
  simp [hv]

/-! ### 3. Block Matrix Exponential & Calculus Helpers -/

/-- The matrix exponential of a real skew-symmetric matrix lies in the orthogonal group $O(m)$. -/
theorem exp_skewAdjoint_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X ∈ skewAdjoint (Matrix m m ℝ)) :
    NormedSpace.exp X ∈ Matrix.orthogonalGroup m ℝ := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  rw [Matrix.mem_orthogonalGroup_iff]
  have hXt : Xᵀ = -X := mem_skewAdjoint_real_iff.1 hX
  rw [← Matrix.exp_transpose, hXt, ← NormedSpace.exp_add_of_commute (Commute.neg_right rfl),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Transpose of `exp X` for skew-symmetric `X` equals `exp (-X)`. -/
theorem exp_transpose_of_skewAdjoint {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X ∈ skewAdjoint (Matrix m m ℝ)) :
    (NormedSpace.exp X)ᵀ = NormedSpace.exp (-X) := by
  rw [← Matrix.exp_transpose, mem_skewAdjoint_real_iff.1 hX]

/-- `exp (t • X)` is smooth (`ContDiff ℝ ⊤`) in `t : ℝ`. -/
theorem contDiff_exp_smul {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ NormedSpace.exp (t • X)) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix m m ℝ → Matrix m m ℝ) :=
    NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix m m ℝ)
  exact h1.comp (contDiff_id.smul contDiff_const)

/-- Derivative of `t ↦ exp (t • X)` is `exp (t • X) * X`. -/
theorem hasDerivAt_exp_smul_mat {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • X)) (NormedSpace.exp (t • X) * X) t := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  exact hasDerivAt_exp_smul_const X t

/-- Left-multiplied form: derivative of `t ↦ exp (t • X)` is `X * exp (t • X)`. -/
theorem hasDerivAt_exp_smul_mat' {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • X)) (X * NormedSpace.exp (t • X)) t := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  exact hasDerivAt_exp_smul_const' X t

/-- `Matrix.fromBlocks` of a block-diagonal matrix intertwines with `NormedSpace.exp`. -/
theorem exp_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (C : Matrix n n ℝ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 C) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp C) := by
  let _ : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (m ⊕ n) (m ⊕ n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ)
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix m m ℝ)
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)
  have hpow : ∀ k : ℕ, (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) C) ^ k =
      Matrix.fromBlocks (A ^ k) 0 0 (C ^ k) := by
    intro k
    induction k with
    | zero => simp [Matrix.fromBlocks_one]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply]
      simp [← pow_succ]
  let φ₁ : Matrix m m ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.fromBlocks_add]
        map_smul' := fun r M ↦ by simp [Matrix.fromBlocks_smul] }
  let φ₂ : Matrix n n ℝ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ Matrix.fromBlocks 0 0 0 N
        map_add' := fun N₁ N₂ ↦ by simp [Matrix.fromBlocks_add]
        map_smul' := fun r N ↦ by simp [Matrix.fromBlocks_smul] }
  have hsumA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map φ₁ φ₁.continuous
  have hsumC := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C).map φ₂ φ₂.continuous
  have hsum1 := hsumA.add hsumC
  have hsum2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) C)
  have heq : (fun k : ℕ ↦ φ₁ ((k.factorial : ℝ)⁻¹ • A ^ k) + φ₂ ((k.factorial : ℝ)⁻¹ • C ^ k)) =
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ •
        (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) C) ^ k) := by
    funext k
    rw [hpow k]
    simp [φ₁, φ₂, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  rw [show (fun k ↦ (φ₁ ∘ fun n ↦ (n.factorial : ℝ)⁻¹ • A ^ n) k +
        (φ₂ ∘ fun n ↦ (n.factorial : ℝ)⁻¹ • C ^ n) k) =
      (fun k ↦ (k.factorial : ℝ)⁻¹ •
        (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) C) ^ k) from heq] at hsum1
  have htarget : φ₁ (NormedSpace.exp A) + φ₂ (NormedSpace.exp C) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp C) := by
    simp [φ₁, φ₂, Matrix.fromBlocks_add]
  rw [htarget] at hsum1
  exact hsum2.unique hsum1

/-- Intertwining property for matrix exponential: if `X * J = J * Y` for rectangular `J`, then
`exp (t • X) * J = J * exp (t • Y)`. -/
theorem exp_smul_mul_eq_mul_exp_smul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {X : Matrix m m ℝ} {Y : Matrix n n ℝ} {J : Matrix m n ℝ} (hXJ : X * J = J * Y) (t : ℝ) :
    NormedSpace.exp (t • X) * J = J * NormedSpace.exp (t • Y) := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hpow : ∀ k : ℕ, (t • X) ^ k * J = J * (t • Y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (t • X) ^ (k + 1) * J = (t • X) * ((t • X) ^ k * J) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (t • X) * (J * (t • Y) ^ k) := by rw [ih]
        _ = (t • (X * J)) * (t • Y) ^ k := by rw [← Matrix.mul_assoc, Matrix.smul_mul]
        _ = (t • (J * Y)) * (t • Y) ^ k := by rw [hXJ]
        _ = J * ((t • Y) * (t • Y) ^ k) := by
          rw [← Matrix.mul_smul, Matrix.mul_assoc]
        _ = J * (t • Y) ^ (k + 1) := by rw [← pow_succ']
  let L₁ : Matrix m m ℝ →L[ℝ] Matrix m n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * J
        map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ J
        map_smul' := fun r M ↦ Matrix.smul_mul r M J }
  let L₂ : Matrix n n ℝ →L[ℝ] Matrix m n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ J * N
        map_add' := fun N₁ N₂ ↦ Matrix.mul_add J N₁ N₂
        map_smul' := fun r N ↦ Matrix.mul_smul J r N }
  have hsum₁ : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • X) ^ k) * J)
      (NormedSpace.exp (t • X) * J) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)).map L₁ L₁.continuous
  have hsum₂ : HasSum (fun k : ℕ ↦ J * ((k.factorial : ℝ)⁻¹ • (t • Y) ^ k))
      (J * NormedSpace.exp (t • Y)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Y)).map L₂ L₂.continuous
  have heq : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • X) ^ k) * J) =
      (fun k : ℕ ↦ J * ((k.factorial : ℝ)⁻¹ • (t • Y) ^ k)) := by
    funext k
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]
  rw [heq] at hsum₁
  exact hsum₁.unique hsum₂

/-- For diagonal $\Sigma = \mathrm{diag}(\sigma)$, the $2p \times 2p$ skew-symmetric block matrix
satisfies
$$\exp_m\!\left(t \begin{pmatrix} 0 & -\Sigma \\ \Sigma & 0 \end{pmatrix}\right)
  = \begin{pmatrix} \cos(t\Sigma) & -\sin(t\Sigma) \\ \sin(t\Sigma) & \cos(t\Sigma) \end{pmatrix}.$$
Used in both Section 3.1 (Proposition 1) and Section 3.2 (Algorithm 2). -/
theorem exp_fromBlocks_skew_diagonal {p : Type*} [Fintype p] [DecidableEq p]
    (σ : p → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.fromBlocks (0 : Matrix p p ℝ) (-Matrix.diagonal σ)
      (Matrix.diagonal σ) 0) =
    Matrix.fromBlocks (Matrix.diagonal (fun i ↦ Real.cos (t * σ i)))
      (-Matrix.diagonal (fun i ↦ Real.sin (t * σ i)))
      (Matrix.diagonal (fun i ↦ Real.sin (t * σ i)))
      (Matrix.diagonal (fun i ↦ Real.cos (t * σ i))) := by
  let _ : NormedAlgebra ℝ (Matrix (p ⊕ p) (p ⊕ p) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (p ⊕ p) (p ⊕ p) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (p ⊕ p) (p ⊕ p) ℝ)
  let K : Matrix (p ⊕ p) (p ⊕ p) ℝ :=
    Matrix.fromBlocks 0 (-Matrix.diagonal σ) (Matrix.diagonal σ) 0
  let R : ℝ → Matrix (p ⊕ p) (p ⊕ p) ℝ := fun u ↦
    Matrix.fromBlocks (Matrix.diagonal (fun i ↦ Real.cos (u * σ i)))
      (-Matrix.diagonal (fun i ↦ Real.sin (u * σ i)))
      (Matrix.diagonal (fun i ↦ Real.sin (u * σ i)))
      (Matrix.diagonal (fun i ↦ Real.cos (u * σ i)))
  let E₁ : p → Matrix (p ⊕ p) (p ⊕ p) ℝ := fun i ↦
    Matrix.fromBlocks (Matrix.single i i 1) 0 0 (Matrix.single i i 1)
  let E₂ : p → Matrix (p ⊕ p) (p ⊕ p) ℝ := fun i ↦
    Matrix.fromBlocks 0 (-Matrix.single i i 1) (Matrix.single i i 1) 0
  have hsum_ne : ∀ (i j : p), i ≠ j → ∀ (f : p → ℝ),
      (∑ x : p, if x = i ∧ x = j then f x else 0) = 0 := fun i j hij f ↦
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hij (h.1.symm.trans h.2)
  have hR_eq : ∀ u : ℝ,
      R u = ∑ i : p, (Real.cos (u * σ i) • E₁ i + Real.sin (u * σ i) • E₂ i) := by
    intro u
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        by_cases hij : i = j
        · simp [hij, R, E₁, E₂, Matrix.single_apply]
        · simp [hij, R, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
      | inr j =>
        by_cases hij : i = j
        · simp [hij, R, E₁, E₂, Matrix.single_apply]
        · simp [hij, R, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
    | inr i =>
      cases b with
      | inl j =>
        by_cases hij : i = j
        · simp [hij, R, E₁, E₂, Matrix.single_apply]
        · simp [hij, R, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
      | inr j =>
        by_cases hij : i = j
        · simp [hij, R, E₁, E₂, Matrix.single_apply]
        · simp [hij, R, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
  have hR_deriv : ∀ u : ℝ, HasDerivAt R (R u * K) u := by
    intro u
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ i : p, (Real.cos (x * σ i) • E₁ i + Real.sin (x * σ i) • E₂ i))
        (∑ i : p, ((-Real.sin (u * σ i) * σ i) • E₁ i + (Real.cos (u * σ i) * σ i) • E₂ i))
        u := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun x : ℝ ↦ x * σ i) (σ i) u := by
        simpa using (hasDerivAt_id u).mul_const (σ i)
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (x * σ i))
          (-Real.sin (u * σ i) * σ i) u := by
        simpa [mul_comm] using hlin.cos
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (x * σ i))
          (Real.cos (u * σ i) * σ i) u := by
        simpa [mul_comm] using hlin.sin
      exact (hcos.smul_const (E₁ i)).add (hsin.smul_const (E₂ i))
    have hfun : R = fun x : ℝ ↦ ∑ i : p, (Real.cos (x * σ i) • E₁ i + Real.sin (x * σ i) • E₂ i) :=
      funext hR_eq
    have hval :
        (∑ i : p, ((-Real.sin (u * σ i) * σ i) • E₁ i + (Real.cos (u * σ i) * σ i) • E₂ i)) =
        R u * K := by
      have hRK : R u * K =
          Matrix.fromBlocks
            (-Matrix.diagonal (fun i ↦ Real.sin (u * σ i) * σ i))
            (-Matrix.diagonal (fun i ↦ Real.cos (u * σ i) * σ i))
            (Matrix.diagonal (fun i ↦ Real.cos (u * σ i) * σ i))
            (-Matrix.diagonal (fun i ↦ Real.sin (u * σ i) * σ i)) := by
        simp only [R, K, Matrix.fromBlocks_multiply, Matrix.mul_zero,
          Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, Matrix.diagonal_mul_diagonal]
      rw [hRK]
      ext a b
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          by_cases hij : i = j
          · simp [hij, E₁, E₂, Matrix.single_apply]
          · simp [hij, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
        | inr j =>
          by_cases hij : i = j
          · simp [hij, E₁, E₂, Matrix.single_apply]
          · simp [hij, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
      | inr i =>
        cases b with
        | inl j =>
          by_cases hij : i = j
          · simp [hij, E₁, E₂, Matrix.single_apply]
          · simp [hij, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
        | inr j =>
          by_cases hij : i = j
          · simp [hij, E₁, E₂, Matrix.single_apply]
          · simp [hij, E₁, E₂, Matrix.single_apply, hsum_ne i j hij]
    rw [← hval, hfun]
    exact hsum
  let F : ℝ → Matrix (p ⊕ p) (p ⊕ p) ℝ := fun u ↦ R u * NormedSpace.exp (u • (-K))
  have hF_deriv : ∀ u : ℝ, HasDerivAt F 0 u := by
    intro u
    have hE : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • (-K)))
        ((-K) * NormedSpace.exp (u • (-K))) u := hasDerivAt_exp_smul_mat' (-K) u
    have hprod := (hR_deriv u).mul hE
    have hzero : R u * K * NormedSpace.exp (u • (-K)) +
        R u * (-K * NormedSpace.exp (u • (-K))) = 0 := by
      simp [Matrix.mul_assoc]
    rwa [hzero] at hprod
  have hF_const : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
      (fun u ↦ (hF_deriv u).deriv) t 0
  have hF0 : F 0 = 1 := by
    simp [F, R, Matrix.fromBlocks_one]
  rw [hF0] at hF_const
  calc
    NormedSpace.exp (t • K) = 1 * NormedSpace.exp (t • K) := (Matrix.one_mul _).symm
    _ = F t * NormedSpace.exp (t • K) := by rw [hF_const]
    _ = R t * (NormedSpace.exp (t • (-K)) * NormedSpace.exp (t • K)) := by
      simp [F, Matrix.mul_assoc]
    _ = R t := by
      have hcomm : Commute (t • (-K)) (t • K) :=
        ((Commute.neg_left rfl).smul_left t).smul_right t
      rw [← NormedSpace.exp_add_of_commute hcomm]
      simp [smul_neg]

/-! ### 4. Section 2 Riemannian Exponential Formulas -/

/-- Full-size Riemannian exponential on $\mathrm{St}(n, p)$ (Section 2):
$$\mathrm{Exp}_U(t\Delta) = \begin{pmatrix} U & U_\perp \end{pmatrix}
  \exp_m\!\left(t \begin{pmatrix} A & -B^T \\ B & 0 \end{pmatrix}\right)
  \begin{pmatrix} I_p \\ 0 \end{pmatrix}.$$ -/
noncomputable def riemExp {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  hcatMat U U_perp *
    NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B 0) *
    vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)

/-- Definitional expansion of `riemExp`. -/
theorem riemExp_def {n p q : ℕ}
    (U : Matrix (Fin n) (Fin p) ℝ) (U_perp : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    riemExp U U_perp A B t =
      hcatMat U U_perp *
        NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B 0) *
        vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ) := by rfl

/-- Economy-size QR formula for the Riemannian exponential (Section 2):
$$\begin{pmatrix} U & Q \end{pmatrix}
  \exp_m\!\left(t \begin{pmatrix} A & -R^T \\ R & 0 \end{pmatrix}\right)
  \begin{pmatrix} I_p \\ 0 \end{pmatrix}.$$ -/
noncomputable def riemExpEconomy {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A R : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  riemExp U Q A R t

/-- Definitional expansion of `riemExpEconomy`. -/
theorem riemExpEconomy_def {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A R : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    riemExpEconomy U Q A R t = riemExp U Q A R t := by rfl

/-- Equality of the full-size and QR economy-size Riemannian exponential formulas (Section 2):
if $(I_n - U U^T)\Delta = U_\perp B = Q R$ with $Q \in \mathrm{St}(n, p)$, then
$$\begin{pmatrix} U & U_\perp \end{pmatrix}\exp_m\!\left(t\begin{pmatrix} A & -B^T \\ B & 0
\end{pmatrix}\right)\begin{pmatrix} I_p \\ 0 \end{pmatrix}
= \begin{pmatrix} U & Q \end{pmatrix}\exp_m\!\left(t\begin{pmatrix} A & -R^T \\ R & 0
\end{pmatrix}\right)\begin{pmatrix} I_p \\ 0 \end{pmatrix}.$$ -/
theorem riemExp_eq_riemExpEconomy {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {U_perp : Matrix (Fin n) (Fin q) ℝ}
    (hcomp : IsOrthonormalCompletion U U_perp)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q ∈ Stiefel n p)
    {A R : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin q) (Fin p) ℝ}
    (hQR : U_perp * B = Q * R) (t : ℝ) :
    riemExp U U_perp A B t = riemExpEconomy U Q A R t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  have hRTR : Rᵀ * R = Bᵀ * B := by
    calc
      Rᵀ * R = Rᵀ * (Qᵀ * Q) * R := by rw [mem_stiefel_iff.1 hQ, Matrix.mul_one]
      _ = (Q * R)ᵀ * (Q * R) := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = (U_perp * B)ᵀ * (U_perp * B) := by rw [hQR]
      _ = Bᵀ * (U_perpᵀ * U_perp) * B := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = Bᵀ * B := by rw [hcomp.2.1, Matrix.mul_one]
  let M₁ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks A (-Bᵀ) B 0
  let M₂ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks A (-Rᵀ) R 0
  have hpow : ∀ k : ℕ, ∃ X Y : Matrix (Fin p) (Fin p) ℝ,
      M₁ ^ k * vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ) =
        vcatMat X (B * Y) ∧
      M₂ ^ k * vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin p) ℝ) =
        vcatMat X (R * Y) := by
    intro k
    induction k with
    | zero => refine ⟨1, 0, by simp, by simp⟩
    | succ k ih =>
      rcases ih with ⟨X, Y, h1, h2⟩
      refine ⟨A * X - Bᵀ * B * Y, X, ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_assoc, h1]
        simp only [M₁, fromBlocks_mul_vcatMat, Matrix.neg_mul, Matrix.zero_mul, add_zero]
        congr 1; simp [sub_eq_add_neg, Matrix.mul_assoc]
      · rw [pow_succ', Matrix.mul_assoc, h2]
        simp only [M₂, fromBlocks_mul_vcatMat, Matrix.neg_mul, Matrix.zero_mul, add_zero]
        congr 1
        rw [← Matrix.mul_assoc Rᵀ R Y, hRTR]
        simp [sub_eq_add_neg, Matrix.mul_assoc]
  let L₁ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ hcatMat U U_perp * W *
          vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
        map_add' := fun W₁ W₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r W ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let L₂ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ hcatMat U Q * W *
          vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin p) ℝ)
        map_add' := fun W₁ W₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r W ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hsum₁ : HasSum (fun k : ℕ ↦ L₁ ((k.factorial : ℝ)⁻¹ • (t • M₁) ^ k))
      (L₁ (NormedSpace.exp (t • M₁))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M₁)).map L₁ L₁.continuous
  have hsum₂ : HasSum (fun k : ℕ ↦ L₂ ((k.factorial : ℝ)⁻¹ • (t • M₂) ^ k))
      (L₂ (NormedSpace.exp (t • M₂))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M₂)).map L₂ L₂.continuous
  have hterm : (fun k : ℕ ↦ L₁ ((k.factorial : ℝ)⁻¹ • (t • M₁) ^ k)) =
      (fun k : ℕ ↦ L₂ ((k.factorial : ℝ)⁻¹ • (t • M₂) ^ k)) := by
    funext k
    rcases hpow k with ⟨X, Y, h1, h2⟩
    simp only [L₁, L₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_pow, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.smul_mul, smul_pow, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, h2]
    simp only [hcatMat_mul_vcatMat, ← Matrix.mul_assoc, hQR]
  rw [hterm] at hsum₁
  simpa [riemExpEconomy_def, riemExp_def, L₁, L₂, M₁, M₂] using hsum₁.unique hsum₂

end Papers.arxiv_2105_07017
