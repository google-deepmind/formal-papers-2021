module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Pázman, Markus Hainy, Werner G.
   Müller, "A convex approach to optimum design of experiments with correlated observations",
   arXiv:2103.02989, https://arxiv.org/abs/2103.02989. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_02989.VirtualNoise

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Normed

/-!
# Perturbed-Covariance Concavity, Continuity, and Optimal Information Uniqueness

This module formalizes the global matrix-resolvent representation, continuity on `Ξ`, Loewner
concavity of the virtual-noise Fisher information matrix `M(ξ)`, Theorem 1 on concavity of
`ξ ↦ Φ(M(ξ))`, automatic Loewner monotonicity of nonnegative concave criteria, existence and
optimal information-matrix uniqueness, and sharpness of `κ < λ_min(C)`, following Pázman, Hainy,
and Müller (`arXiv:2103.02989v3`, Sections 2.3, 2.5, and Appendices A.1, A.5):

1. **Auxiliary matrices `Z(ξ)`, `T(ξ)`, `L(ξ)` and `L(ξ) = M(ξ)`**: defines `auxZMatrix`,
   `auxTMatrix`, and `auxLMatrix`; proves transpose duality `T(ξ) = (Z(ξ)ᵀ)⁻¹`, invertibility
   both under `(C - κ • 1).PosDef` on `{ξ | ∀ x, 0 ≤ ξ x}` and under `C.PosDef` on
   `designPolytope X n`, the parallel-sum kernel identity
   `Z(ξ)⁻¹ * diagonal ξ = X₀ - X₀ (X₀ + (n / κ) • diagonal ξ)⁻¹ X₀`, global agreement
   `L(ξ) = M(ξ)`, and continuity of `L(ξ)`.
2. **Continuity of `γ_u(ξ)` and `M(ξ)` on `Ξ` (Lemma A2)**: proves `continuousOn_gammaForm` and
   `continuousOn_infoMatrix` on `designPolytope X n` for every positive-definite `C`, `0 < κ`, and
   `1 ≤ n`, along with their `κ < minEigenvalue C hC` specializations.
3. **Kernel Loewner concavity, concavity of `γ_u`, and segment calculus (Lemma A1)**: proves
   Loewner concavity of `ξ ↦ Z(ξ)⁻¹ * diagonal ξ` via quadratic-over-linear Schur convexity,
   concavity of `γ_u`, positive definiteness of `(C - κ • 1) * T(ξ)ᵀ`, and the exact first and
   nonpositive second derivatives of `psiSegment` on `posDesignSet X n`.
4. **Theorem 1, automatic monotonicity, optimal uniqueness, and threshold sharpness**: proves
   Loewner concavity of `infoMatrix`, concavity of `ξ ↦ Φ(M(ξ))`, automatic Loewner monotonicity
   of nonnegative concave criteria on `{M | M.PosSemidef}`, maximizer existence, optimal
   information-matrix uniqueness under strict concavity, and a `Fin 2` witness showing concavity
   fails for every `κ > minEigenvalue C hC` even when `C + W(ξ)` stays positive definite on `Ξ_+`.

## Main declarations

- `Papers.«arxiv-2103.02989».auxZMatrix`, `Papers.«arxiv-2103.02989».auxTMatrix`,
  `Papers.«arxiv-2103.02989».auxLMatrix`, `Papers.«arxiv-2103.02989».isUnit_auxZMatrix`,
  `Papers.«arxiv-2103.02989».isUnit_auxZMatrix_of_posDef`,
  `Papers.«arxiv-2103.02989».auxZMatrix_inv_mul_diagonal_eq`,
  `Papers.«arxiv-2103.02989».one_sub_sub_mul_auxZMatrix_inv_mul_diagonal`,
  `Papers.«arxiv-2103.02989».auxLMatrix_eq_infoMatrix`,
  `Papers.«arxiv-2103.02989».auxLMatrix_eq_infoMatrix_of_posDef`,
  `Papers.«arxiv-2103.02989».continuousOn_auxLMatrix`.
- `Papers.«arxiv-2103.02989».continuousOn_gammaForm`,
  `Papers.«arxiv-2103.02989».continuousOn_infoMatrix`,
  `Papers.«arxiv-2103.02989».posSemidef_auxZMatrix_inv_mul_diagonal_combo_sub`,
  `Papers.«arxiv-2103.02989».concaveOn_gammaForm`, `Papers.«arxiv-2103.02989».psiSegment`,
  `Papers.«arxiv-2103.02989».posDef_sub_smul_mul_auxTMatrix_transpose`,
  `Papers.«arxiv-2103.02989».hasDerivAt_psiSegment`,
  `Papers.«arxiv-2103.02989».hasDerivAt_deriv_psiSegment`,
  `Papers.«arxiv-2103.02989».deriv_deriv_psiSegment_nonpos`.
- `Papers.«arxiv-2103.02989».posSemidef_infoMatrix_combo_sub`,
  `Papers.«arxiv-2103.02989».concaveOn_comp_infoMatrix`,
  `Papers.«arxiv-2103.02989».loewner_mono_of_concaveOn_nonneg`,
  `Papers.«arxiv-2103.02989».concaveOn_comp_infoMatrix_of_nonneg`,
  `Papers.«arxiv-2103.02989».exists_isMaxOn_comp_infoMatrix`,
  `Papers.«arxiv-2103.02989».infoMatrix_eq_of_isMaxOn_of_strictConcaveOn`,
  `Papers.«arxiv-2103.02989».exists_not_concaveOn_gammaForm_of_gt_minEigenvalue`.

## Source correspondence

Corresponds to `phm.tex` (`arXiv:2103.02989v3`):
- Section 2.5 (lines 481–483) and Appendix A.5, Lemma A4 (`\label{eq:L_xi}`, lines 1169–1285,
  1301–1302): `auxZMatrix`, `auxTMatrix`, `auxLMatrix`, `auxLMatrix_eq_infoMatrix`,
  `auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue`, `auxLMatrix_eq_infoMatrix_of_posDef`,
  `one_sub_sub_mul_auxZMatrix_inv_mul_diagonal`, `continuousOn_auxLMatrix`.
- Section 2.3 (line 284) and Appendix A.5, Lemma A2 (`\label{cont}`, lines 1068–1079):
  `continuousOn_gammaForm`, `continuousOn_infoMatrix`,
  `continuousOn_gammaForm_of_lt_minEigenvalue`, `continuousOn_infoMatrix_of_lt_minEigenvalue`.
- Appendix A.1, Lemma A1 (lines 766–853): `posSemidef_auxZMatrix_inv_mul_diagonal_combo_sub`,
  `concaveOn_gammaForm_of_posDef_sub`, `concaveOn_gammaForm`, `psiSegment`,
  `sub_smul_mul_auxTMatrix_transpose`, `posDef_sub_smul_mul_auxTMatrix_transpose`,
  `hasDerivAt_psiSegment`, `hasDerivAt_deriv_psiSegment`, `deriv_deriv_psiSegment_nonpos`.
- Section 2.1 (line 179), Section 2.3, Theorem 1 (`\label{concav}`, lines 289–306), Section 2.5
  (line 486), and Appendix A.1 (lines 855–882): `posSemidef_infoMatrix_combo_sub`,
  `concaveOn_comp_infoMatrix`, `loewner_mono_of_concaveOn_nonneg`,
  `concaveOn_comp_infoMatrix_of_nonneg`, `continuousOn_comp_infoMatrix`,
  `exists_isMaxOn_comp_infoMatrix`, `infoMatrix_eq_of_isMaxOn_of_strictConcaveOn`,
  `exists_not_concaveOn_gammaForm_of_gt_minEigenvalue`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix

/-! ### 1. Auxiliary Matrices `Z(ξ)`, `T(ξ)`, `L(ξ)` and Global Identity `L(ξ) = M(ξ)` -/

section AuxMatrices

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- Auxiliary nonsymmetric resolvent factor
`Z(ξ) = diagonal ξ * (C - κ • 1) + (κ / n) • 1`. -/
def auxZMatrix (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal ξ * (C - κ • (1 : Matrix X X ℝ)) + (κ / (n : ℝ)) • (1 : Matrix X X ℝ)

theorem auxZMatrix_def (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    auxZMatrix C κ n ξ =
      Matrix.diagonal ξ * (C - κ • (1 : Matrix X X ℝ)) +
        (κ / (n : ℝ)) • (1 : Matrix X X ℝ) := by rfl

@[simp, grind =]
theorem auxZMatrix_apply_same (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (x : X) :
    auxZMatrix C κ n ξ x x = ξ x * (C x x - κ) + κ / (n : ℝ) := by
  simp [auxZMatrix_def]

@[simp, grind =]
theorem auxZMatrix_apply_of_ne (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) {x y : X}
    (hxy : x ≠ y) : auxZMatrix C κ n ξ x y = ξ x * C x y := by
  simp [auxZMatrix_def, hxy]

/-- Auxiliary inverse matrix
`T(ξ) = ((C - κ • 1) * diagonal ξ + (κ / n) • 1)⁻¹`. -/
def auxTMatrix (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : Matrix X X ℝ :=
  ((C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal ξ + (κ / (n : ℝ)) • (1 : Matrix X X ℝ))⁻¹

theorem auxTMatrix_def (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    auxTMatrix C κ n ξ =
      ((C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal ξ +
        (κ / (n : ℝ)) • (1 : Matrix X X ℝ))⁻¹ := by rfl

/-- When `C` is symmetric (`IsHermitian`),
`(auxZMatrix C κ n ξ)ᵀ = (C - κ • 1) * diagonal ξ + (κ / n) • 1`. -/
theorem transpose_auxZMatrix {C : Matrix X X ℝ} (hC : C.IsHermitian) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) :
    (auxZMatrix C κ n ξ)ᵀ =
      (C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal ξ +
        (κ / (n : ℝ)) • (1 : Matrix X X ℝ) := by
  have hCsym : Cᵀ = C := (Matrix.isHermitian_iff_isSymm.mp hC).eq
  simp [auxZMatrix_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_smul, hCsym]

/-- When `C` is symmetric (`IsHermitian`), `auxTMatrix C κ n ξ = ((auxZMatrix C κ n ξ)ᵀ)⁻¹`. -/
theorem auxTMatrix_eq_transpose_auxZMatrix_inv {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    auxTMatrix C κ n ξ = ((auxZMatrix C κ n ξ)ᵀ)⁻¹ := by
  rw [auxTMatrix_def, transpose_auxZMatrix hC]

/-- When `C` is symmetric (`IsHermitian`), `(auxTMatrix C κ n ξ)ᵀ = (auxZMatrix C κ n ξ)⁻¹`. -/
theorem transpose_auxTMatrix {C : Matrix X X ℝ} (hC : C.IsHermitian) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) :
    (auxTMatrix C κ n ξ)ᵀ = (auxZMatrix C κ n ξ)⁻¹ := by
  rw [auxTMatrix_eq_transpose_auxZMatrix_inv hC, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose]

/-- Global resolvent representation
`L(ξ) = Fᵀ * (auxZMatrix C κ n ξ)⁻¹ * diagonal ξ * F` of the virtual-noise information matrix. -/
def auxLMatrix (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    Matrix P P ℝ :=
  Fᵀ * (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ * F

theorem auxLMatrix_def (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    auxLMatrix C F κ n ξ = Fᵀ * (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ * F := by rfl

end AuxMatrices

section HermitianHelper

private lemma isHermitian_of_posDef_sub_smul_one {X : Type*} [DecidableEq X] {C : Matrix X X ℝ}
    {κ : ℝ} (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) : C.IsHermitian := by
  have h1 : (κ • (1 : Matrix X X ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  simpa only [sub_add_cancel] using hCκ.isHermitian.add h1

end HermitianHelper

section AuxMatricesPosDef

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- When `(C - κ • 1).PosDef`, `0 ≤ κ`, and `∀ x, 0 ≤ ξ x`, the matrix
`(C - κ • 1)⁻¹ + (n / κ) • diagonal ξ` is positive definite. -/
theorem posDef_inv_sub_add_smul_diagonal {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 ≤ κ) (n : ℕ) {ξ : X → ℝ}
    (hξ : ∀ x : X, 0 ≤ ξ x) :
    ((C - κ • (1 : Matrix X X ℝ))⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ).PosDef :=
  hCκ.inv.add_posSemidef
    ((Matrix.PosSemidef.diagonal hξ).smul (div_nonneg (Nat.cast_nonneg n) hκ))

/-- When `(C - κ • 1).PosDef`, `0 ≤ κ`, and `∀ x, 0 ≤ ξ x`, the matrix
`(C - κ • 1)⁻¹ + (n / κ) • diagonal ξ` is invertible (`IsUnit`). -/
theorem isUnit_inv_sub_add_smul_diagonal {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 ≤ κ) (n : ℕ) {ξ : X → ℝ}
    (hξ : ∀ x : X, 0 ≤ ξ x) :
    IsUnit ((C - κ • (1 : Matrix X X ℝ))⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) :=
  (posDef_inv_sub_add_smul_diagonal hCκ hκ n hξ).isUnit

/-- Factorization `Z(ξ) = (κ / n) • (((C - κ • 1)⁻¹ + (n / κ) • diagonal ξ) * (C - κ • 1))`
when `(C - κ • 1).PosDef`, `0 < κ`, and `1 ≤ n`. -/
theorem auxZMatrix_eq_smul_mul_inv {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (ξ : X → ℝ) :
    auxZMatrix C κ n ξ =
      (κ / (n : ℝ)) •
        (((C - κ • (1 : Matrix X X ℝ))⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) *
          (C - κ • (1 : Matrix X X ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdet : IsUnit (C - κ • (1 : Matrix X X ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hCκ.isUnit
  have hprod : (κ / (n : ℝ)) * ((n : ℝ) / κ) = 1 := by
    field_simp [hκ.ne', hn_pos.ne']
  rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.smul_mul, smul_add, smul_smul, hprod,
    one_smul, add_comm, auxZMatrix_def]

/-- When `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`, `auxZMatrix C κ n ξ` is
invertible (`IsUnit`). -/
theorem isUnit_auxZMatrix {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    IsUnit (auxZMatrix C κ n ξ) := by
  have hc : (κ / (n : ℝ)) ≠ 0 := (div_pos hκ (Nat.cast_pos.mpr hn)).ne'
  rw [auxZMatrix_eq_smul_mul_inv hCκ hκ hn ξ, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc),
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_sub_add_smul_diagonal hCκ hκ.le n hξ),
    (Matrix.isUnit_iff_isUnit_det _).mp hCκ.isUnit⟩

/-- When `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`, `(auxZMatrix C κ n ξ)ᵀ` is
invertible (`IsUnit`). -/
theorem isUnit_auxZMatrix_transpose {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    IsUnit (auxZMatrix C κ n ξ)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_auxZMatrix hCκ hκ hn hξ

/-- When `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`, `auxTMatrix C κ n ξ` is
invertible (`IsUnit`). -/
theorem isUnit_auxTMatrix {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    IsUnit (auxTMatrix C κ n ξ) := by
  rw [auxTMatrix_eq_transpose_auxZMatrix_inv (isHermitian_of_posDef_sub_smul_one hCκ)]
  exact (Matrix.isUnit_nonsing_inv_iff).mpr (isUnit_auxZMatrix_transpose hCκ hκ hn hξ)

/-- Explicit inverse formula
`(auxZMatrix C κ n ξ)⁻¹ = (n / κ) • ((C - κ • 1)⁻¹ * ((C - κ • 1)⁻¹ + (n / κ) • diagonal ξ)⁻¹)`. -/
theorem auxZMatrix_inv_eq {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (auxZMatrix C κ n ξ)⁻¹ =
      ((n : ℝ) / κ) •
        ((C - κ • (1 : Matrix X X ℝ))⁻¹ *
          ((C - κ • (1 : Matrix X X ℝ))⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹) := by
  let A := C - κ • (1 : Matrix X X ℝ)
  let M := A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hCκ.isUnit
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_sub_add_smul_diagonal hCκ hκ.le n hξ)
  have hprod : (κ / (n : ℝ)) * ((n : ℝ) / κ) = 1 := by field_simp [hκ.ne', hn_pos.ne']
  apply Matrix.inv_eq_right_inv
  rw [auxZMatrix_eq_smul_mul_inv hCκ hκ hn ξ]
  change ((κ / (n : ℝ)) • (M * A)) * (((n : ℝ) / κ) • (A⁻¹ * M⁻¹)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, one_smul]
  calc (M * A) * (A⁻¹ * M⁻¹)
      = M * (A * A⁻¹) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = M * M⁻¹ := by rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hM_det

/-- Parallel-sum difference representation of the kernel `Z(ξ)⁻¹ * diagonal ξ`: with
`X₀ = (C - κ • 1)⁻¹`, `Z(ξ)⁻¹ * diagonal ξ = X₀ - X₀ * (X₀ + (n / κ) • diagonal ξ)⁻¹ * X₀`. -/
theorem auxZMatrix_inv_mul_diagonal_eq {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ =
      (C - κ • (1 : Matrix X X ℝ))⁻¹ -
        (C - κ • (1 : Matrix X X ℝ))⁻¹ *
          ((C - κ • (1 : Matrix X X ℝ))⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹ *
          (C - κ • (1 : Matrix X X ℝ))⁻¹ := by
  let X₀ := (C - κ • (1 : Matrix X X ℝ))⁻¹
  let Y := ((n : ℝ) / κ) • Matrix.diagonal ξ
  have hM_det : IsUnit (X₀ + Y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_sub_add_smul_diagonal hCκ hκ.le n hξ)
  rw [auxZMatrix_inv_eq hCκ hκ hn hξ]
  change (((n : ℝ) / κ) • (X₀ * (X₀ + Y)⁻¹)) * Matrix.diagonal ξ = X₀ - X₀ * (X₀ + Y)⁻¹ * X₀
  calc (((n : ℝ) / κ) • (X₀ * (X₀ + Y)⁻¹)) * Matrix.diagonal ξ
      = X₀ * (X₀ + Y)⁻¹ * Y := by
          rw [Matrix.smul_mul, ← Matrix.mul_smul]
    _ = X₀ * (X₀ + Y)⁻¹ * ((X₀ + Y) - X₀) := by rw [add_sub_cancel_left]
    _ = X₀ * ((X₀ + Y)⁻¹ * (X₀ + Y)) - X₀ * (X₀ + Y)⁻¹ * X₀ := by
          rw [Matrix.mul_sub, Matrix.mul_assoc X₀ (X₀ + Y)⁻¹ (X₀ + Y)]
    _ = X₀ - X₀ * (X₀ + Y)⁻¹ * X₀ := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one]

/-- Resolvent push-through identity
`1 - (C - κ • 1) * (auxZMatrix C κ n ξ)⁻¹ * diagonal ξ = (κ / n) • auxTMatrix C κ n ξ`. -/
theorem one_sub_sub_mul_auxZMatrix_inv_mul_diagonal {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (1 : Matrix X X ℝ) -
        (C - κ • (1 : Matrix X X ℝ)) * (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ =
      (κ / (n : ℝ)) • auxTMatrix C κ n ξ := by
  let A := C - κ • (1 : Matrix X X ℝ)
  let D := Matrix.diagonal ξ
  let Z := auxZMatrix C κ n ξ
  let c := κ / (n : ℝ)
  have hC : C.IsHermitian := isHermitian_of_posDef_sub_smul_one hCκ
  have hZ_det : IsUnit Z.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_auxZMatrix hCκ hκ hn hξ)
  have hZt_det : IsUnit Zᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_auxZMatrix_transpose hCκ hκ hn hξ)
  have hDA : D * A = Z - c • (1 : Matrix X X ℝ) := by simp [Z, A, D, c, auxZMatrix_def]
  have hZinvDA : Z⁻¹ * (D * A) = 1 - c • Z⁻¹ := by
    rw [hDA, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hZ_det, Matrix.mul_smul, Matrix.mul_one]
  have hmul : (1 - A * Z⁻¹ * D) * Zᵀ = c • (1 : Matrix X X ℝ) := by
    rw [transpose_auxZMatrix hC]
    change (1 - A * Z⁻¹ * D) * (A * D + c • 1) = c • 1
    calc (1 - A * Z⁻¹ * D) * (A * D + c • 1)
        = (A * D + c • 1) - A * (Z⁻¹ * (D * A)) * D - c • (A * Z⁻¹ * D) := by
            rw [Matrix.sub_mul 1 (A * Z⁻¹ * D), Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc, sub_add_eq_sub_sub]
      _ = (A * D + c • 1) - A * (1 - c • Z⁻¹) * D - c • (A * Z⁻¹ * D) := by rw [hZinvDA]
      _ = (A * D + c • 1) - (A * D - c • (A * Z⁻¹ * D)) - c • (A * Z⁻¹ * D) := by
            rw [Matrix.mul_sub A 1 (c • Z⁻¹), Matrix.mul_one,
              Matrix.sub_mul A (A * (c • Z⁻¹)) D, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc A Z⁻¹ D]
      _ = c • 1 := by abel
  rw [auxTMatrix_eq_transpose_auxZMatrix_inv hC]
  calc (1 : Matrix X X ℝ) - A * Z⁻¹ * D
      = ((1 - A * Z⁻¹ * D) * Zᵀ) * (Zᵀ)⁻¹ := by
          rw [Matrix.mul_assoc _ Zᵀ, Matrix.mul_nonsing_inv _ hZt_det, Matrix.mul_one]
    _ = c • (Zᵀ)⁻¹ := by rw [hmul, Matrix.smul_mul, Matrix.one_mul]

private lemma posDef_support_cov_of_posDef {C : Matrix X X ℝ} (hC : C.PosDef) {κ : ℝ}
    (hκ : 0 ≤ κ) (n : ℕ) {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹) :
    (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).PosDef := by
  have hv : (virtualNoiseDiag κ n ξ).PosSemidef := by
    rw [virtualNoiseDiag_def]
    exact Matrix.PosSemidef.diagonal fun x ↦ by
      rw [virtualNoiseVar_def]
      exact mul_nonneg hκ (div_nonneg (sub_nonneg.mpr (hξ x).2) (hξ x).1)
  exact (posDef_exactCovMatrix hC _).add_posSemidef (hv.submatrix Subtype.val)

private lemma posDef_support_cov_of_posDef_sub {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).PosDef := by
  rw [exactCovMatrix_add_virtualNoiseDiag_submatrix_eq_auxHMatrix]
  have hsplit : (auxHMatrix C κ n ξ).submatrix Subtype.val Subtype.val =
      (C - κ • (1 : Matrix X X ℝ)).submatrix Subtype.val Subtype.val +
        (κ / (n : ℝ)) • Matrix.diagonal (fun i : designSupport ξ ↦ (ξ i.1)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [auxHMatrix_def]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [auxHMatrix_def, hij, hval]
  rw [hsplit]
  refine (hCκ.submatrix Subtype.val_injective).add ?_
  refine (Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr ?_).smul (div_pos hκ (Nat.cast_pos.mpr hn))
  exact lt_of_le_of_ne (hξ i.1) (mem_designSupport_iff.mp i.2).symm

/-- Entrywise relationship between `auxZMatrix C κ n ξ` and `auxHMatrix C κ n ξ` on rows in
`designSupport ξ`. -/
private lemma auxZMatrix_apply_of_mem_designSupport (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    {ξ : X → ℝ} {x : X} (hx : x ∈ designSupport ξ) (y : X) :
    auxZMatrix C κ n ξ x y = ξ x * auxHMatrix C κ n ξ x y := by
  have hx0 : ξ x ≠ 0 := mem_designSupport_iff.mp hx
  by_cases hxy : x = y
  · subst hxy
    rw [auxZMatrix_apply_same, auxHMatrix_apply_same]
    calc ξ x * (C x x - κ) + κ / (n : ℝ)
        = ξ x * (C x x - κ) + (κ / (n : ℝ)) * (ξ x * (ξ x)⁻¹) := by
            rw [mul_inv_cancel₀ hx0, mul_one]
      _ = ξ x * (C x x - κ + κ / (n : ℝ) * (ξ x)⁻¹) := by ring
  · rw [auxZMatrix_apply_of_ne C κ n ξ hxy, auxHMatrix_apply_of_ne C κ n ξ hxy]

/-- General invertibility of `auxZMatrix C κ n ξ` whenever `C.PosDef`, `0 < κ`, `1 ≤ n`, and
`∀ x, 0 ≤ ξ x ∧ ξ x ≤ n⁻¹` (without requiring `κ < λ_min(C)`). -/
theorem isUnit_auxZMatrix_of_posDef {C : Matrix X X ℝ} (hC : C.PosDef) {κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹) :
    IsUnit (auxZMatrix C κ n ξ) := by
  have hc_pos : 0 < κ / (n : ℝ) := div_pos hκ (Nat.cast_pos.mpr hn)
  let S := designSupport ξ
  let B := exactCovMatrix C S + (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val
  have hB_pd : B.PosDef := posDef_support_cov_of_posDef hC hκ.le n hξ
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit
  have hker : ∀ v : X → ℝ, auxZMatrix C κ n ξ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hv_off : ∀ x : X, x ∉ S → v x = 0 := by
      intro x hxS
      have hx0 : ξ x = 0 := not_not.mp (mt mem_designSupport_iff.mpr hxS)
      have hrow : (auxZMatrix C κ n ξ *ᵥ v) x = (κ / (n : ℝ)) * v x := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
        · rw [auxZMatrix_apply_same, hx0, zero_mul, zero_add]
        · intro y _ hyx
          rw [auxZMatrix_apply_of_ne C κ n ξ hyx.symm, hx0, zero_mul, zero_mul]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      have h0 : (κ / (n : ℝ)) * v x = 0 := hrow ▸ congrFun hv x
      exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    let vS : S → ℝ := fun i ↦ v i.1
    have hBvS : B *ᵥ vS = 0 := by
      ext i
      have hi_ne : ξ i.1 ≠ 0 := mem_designSupport_iff.mp i.2
      have hB_eq : B = (auxHMatrix C κ n ξ).submatrix Subtype.val Subtype.val :=
        exactCovMatrix_add_virtualNoiseDiag_submatrix_eq_auxHMatrix C κ n ξ
      have hrow : (auxZMatrix C κ n ξ *ᵥ v) i.1 = ξ i.1 * (B *ᵥ vS) i := by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.sum_subset (Finset.subset_univ S) fun y _ hyS ↦ by
            rw [hv_off y hyS, mul_zero]]
        rw [← Finset.sum_coe_sort S]
        simp only [hB_eq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, vS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [auxZMatrix_apply_of_mem_designSupport C κ n i.2 j.1, mul_assoc]
      have h0 : ξ i.1 * (B *ᵥ vS) i = 0 := hrow ▸ congrFun hv i.1
      exact (mul_eq_zero.mp h0).resolve_left hi_ne
    have hvS_zero : vS = 0 := by
      calc vS = (B⁻¹ * B) *ᵥ vS := by rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
        _ = B⁻¹ *ᵥ (B *ᵥ vS) := (Matrix.mulVec_mulVec vS B⁻¹ B).symm
        _ = 0 := by rw [hBvS, Matrix.mulVec_zero]
    ext x
    by_cases hxS : x ∈ S
    · exact congrFun hvS_zero ⟨x, hxS⟩
    · exact hv_off x hxS
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (hker v hv0)

/-- Zero-extension bridge: whenever the support-restricted perturbed covariance `B_S` and
`auxZMatrix C κ n ξ` are invertible, `(auxZMatrix C κ n ξ)⁻¹ * diagonal ξ` equals the zero-padded
inverse `Eᵀ * B_S⁻¹ * E` on `X × X`. -/
private lemma auxZMatrix_inv_mul_diagonal_eq_padded (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) (hZ : IsUnit (auxZMatrix C κ n ξ))
    (hB : IsUnit (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)) :
    let S := designSupport ξ
    let E : Matrix S X ℝ := (1 : Matrix X X ℝ).submatrix Subtype.val id
    let B : Matrix S S ℝ :=
      exactCovMatrix C S + (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val
    (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ = Eᵀ * B⁻¹ * E := by
  intro S E B
  have hZ_det : IsUnit (auxZMatrix C κ n ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hB_eq : B = (auxHMatrix C κ n ξ).submatrix Subtype.val Subtype.val :=
    exactCovMatrix_add_virtualNoiseDiag_submatrix_eq_auxHMatrix C κ n ξ
  let DS : Matrix S S ℝ := Matrix.diagonal fun i : S ↦ ξ i.1
  have hZEt : auxZMatrix C κ n ξ * Eᵀ = Eᵀ * (DS * B) := by
    ext x j
    have lhs_eq : (auxZMatrix C κ n ξ * Eᵀ) x j = auxZMatrix C κ n ξ x j.1 := by
      simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      rw [Finset.sum_eq_single j.1]
      · simp
      · intro z _ hzj; simp [hzj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [lhs_eq]
    by_cases hx : x ∈ S
    · have rhs_eq : (Eᵀ * (DS * B)) x j = (DS * B) ⟨x, hx⟩ j := by
        simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro i _ hix; simp [show i.1 ≠ x from fun h ↦ hix (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [rhs_eq, Matrix.diagonal_mul, auxZMatrix_apply_of_mem_designSupport C κ n hx j.1, hB_eq,
        Matrix.submatrix_apply]
    · have hx0 : ξ x = 0 := not_not.mp (mt mem_designSupport_iff.mpr hx)
      rw [auxZMatrix_apply_of_ne C κ n ξ (fun h : x = j.1 ↦ hx (h.symm ▸ j.2)), hx0, zero_mul]
      symm
      simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ x from fun h ↦ hx (h ▸ i.2)]
  have hEDS : Eᵀ * DS = Matrix.of fun x (i : S) ↦ (if i.1 = x then (1 : ℝ) else 0) * ξ i.1 := by
    ext x i; simp [E, DS, Matrix.one_apply, eq_comm]
  have hEDSE : Eᵀ * DS * E = Matrix.diagonal ξ := by
    rw [hEDS]
    ext x y
    simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ S
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro i _ hix; simp [show i.1 ≠ x from fun h ↦ hix (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [Matrix.diagonal_apply_eq, not_not.mp (mt mem_designSupport_iff.mpr hx)]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ x from fun h ↦ hx (h ▸ i.2)]
    · simp only [Matrix.diagonal_apply_ne _ hxy]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hix : i.1 = x
        · simp [hix, show x ≠ y from hxy]
        · simp [hix]
  have hZP : auxZMatrix C κ n ξ * (Eᵀ * B⁻¹ * E) = Matrix.diagonal ξ := by
    calc auxZMatrix C κ n ξ * (Eᵀ * B⁻¹ * E)
        = (auxZMatrix C κ n ξ * Eᵀ) * B⁻¹ * E := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * DS * (B * B⁻¹) * E := by rw [hZEt]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ξ := by rw [Matrix.mul_nonsing_inv _ hB_det, Matrix.mul_one, hEDSE]
  calc (auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ
      = (auxZMatrix C κ n ξ)⁻¹ * (auxZMatrix C κ n ξ * (Eᵀ * B⁻¹ * E)) := by rw [← hZP]
    _ = ((auxZMatrix C κ n ξ)⁻¹ * auxZMatrix C κ n ξ) * (Eᵀ * B⁻¹ * E) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = Eᵀ * B⁻¹ * E := by rw [Matrix.nonsing_inv_mul _ hZ_det, Matrix.one_mul]

private lemma submatrix_one_mulVec (S : Finset X) (u : X → ℝ) :
    ((1 : Matrix X X ℝ).submatrix (Subtype.val : S → X) id) *ᵥ u = fun i : S ↦ u i.1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma submatrix_one_mul_eq_exactDesignMatrix (S : Finset X) (F : Matrix X P ℝ) :
    ((1 : Matrix X X ℝ).submatrix (Subtype.val : S → X) id) * F = exactDesignMatrix F S := by
  ext i p
  simp only [exactDesignMatrix_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Global resolvent formula for `gammaForm` when `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and
`∀ x, 0 ≤ ξ x`: `gammaForm C κ n u ξ = u ⬝ᵥ (((auxZMatrix C κ n ξ)⁻¹ * diagonal ξ) *ᵥ u)`. -/
theorem gammaForm_eq_dotProduct_auxZMatrix_inv {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (u : X → ℝ) {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    gammaForm C κ n u ξ = u ⬝ᵥ (((auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ) *ᵥ u) := by
  have hpad := auxZMatrix_inv_mul_diagonal_eq_padded C κ n ξ (isUnit_auxZMatrix hCκ hκ hn hξ)
    (posDef_support_cov_of_posDef_sub hCκ hκ hn hξ).isUnit
  rw [hpad, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, submatrix_one_mulVec, gammaForm_def]

/-- Global resolvent formula for `gammaForm` under `C.PosDef`, `0 < κ`, `1 ≤ n`, and
`∀ x, 0 ≤ ξ x ∧ ξ x ≤ n⁻¹`. -/
theorem gammaForm_eq_dotProduct_auxZMatrix_inv_of_posDef {C : Matrix X X ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (u : X → ℝ) {ξ : X → ℝ}
    (hξ : ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹) :
    gammaForm C κ n u ξ = u ⬝ᵥ (((auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ) *ᵥ u) := by
  have hpad := auxZMatrix_inv_mul_diagonal_eq_padded C κ n ξ
    (isUnit_auxZMatrix_of_posDef hC hκ hn hξ) (posDef_support_cov_of_posDef hC hκ.le n hξ).isUnit
  rw [hpad, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, submatrix_one_mulVec, gammaForm_def]

private lemma auxLMatrix_eq_infoMatrix_of_isUnit (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ)
    (n : ℕ) (ξ : X → ℝ) (hZ : IsUnit (auxZMatrix C κ n ξ))
    (hB : IsUnit (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)) :
    auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ := by
  have hpad := auxZMatrix_inv_mul_diagonal_eq_padded C κ n ξ hZ hB
  have hEF := submatrix_one_mul_eq_exactDesignMatrix (designSupport ξ) F
  calc auxLMatrix C F κ n ξ
      = Fᵀ * ((auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ) * F := by
          simp only [auxLMatrix_def, Matrix.mul_assoc]
    _ = (Fᵀ * ((1 : Matrix X X ℝ).submatrix (Subtype.val : designSupport ξ → X) id)ᵀ) *
          (exactCovMatrix C (designSupport ξ) +
            (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)⁻¹ *
          (((1 : Matrix X X ℝ).submatrix (Subtype.val : designSupport ξ → X) id) * F) := by
          rw [hpad]; simp only [Matrix.mul_assoc]
    _ = infoMatrix C F κ n ξ := by rw [← Matrix.transpose_mul, hEF, infoMatrix_def]

/-- Global identity `auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ` when `(C - κ • 1).PosDef`,
`0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`. -/
theorem auxLMatrix_eq_infoMatrix {C : Matrix X X ℝ} (F : Matrix X P ℝ) {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ :=
  auxLMatrix_eq_infoMatrix_of_isUnit C F κ n ξ (isUnit_auxZMatrix hCκ hκ hn hξ)
    (posDef_support_cov_of_posDef_sub hCκ hκ hn hξ).isUnit

/-- Global identity `auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ` when `0 < κ < minEigenvalue C hC`,
`1 ≤ n`, and `ξ ∈ designPolytope X n`. -/
theorem auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) :
    auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ :=
  auxLMatrix_eq_infoMatrix F ((posDef_sub_smul_one_iff_lt_minEigenvalue hC).mpr hκ) hκ₀ hn
    (nonneg_of_mem_designPolytope hξ)

/-- Global identity `auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ` under general `C.PosDef`,
`0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x ∧ ξ x ≤ n⁻¹` (without requiring `κ < λ_min(C)`). -/
theorem auxLMatrix_eq_infoMatrix_of_posDef {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ)
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {ξ : X → ℝ}
    (hξ : ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹) :
    auxLMatrix C F κ n ξ = infoMatrix C F κ n ξ :=
  auxLMatrix_eq_infoMatrix_of_isUnit C F κ n ξ (isUnit_auxZMatrix_of_posDef hC hκ hn hξ)
    (posDef_support_cov_of_posDef hC hκ.le n hξ).isUnit

private lemma continuous_auxZMatrix (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) :
    Continuous (auxZMatrix C κ n) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [auxZMatrix_apply_same]; fun_prop
  · simp only [auxZMatrix_apply_of_ne C κ n _ hij]; fun_prop

end AuxMatricesPosDef

section ContinuousHelpers

private lemma continuous_diagonal {X : Type*} [DecidableEq X] :
    Continuous (fun ξ : X → ℝ ↦ Matrix.diagonal ξ) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; exact continuous_apply i
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

private lemma continuous_transpose_mul_mul {X P : Type*} [Fintype X] (F : Matrix X P ℝ) :
    Continuous (fun M : Matrix X X ℝ ↦ Fᵀ * M * F) := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

end ContinuousHelpers

section AuxLMatrixContinuity

variable {X P : Type*} [Fintype X] [DecidableEq X]

private lemma continuousOn_matrix_inv_of_isUnit (s : Set (X → ℝ)) {A : (X → ℝ) → Matrix X X ℝ}
    (hA : Continuous A) (hunit : ∀ ξ ∈ s, IsUnit (A ξ)) :
    ContinuousOn (fun ξ ↦ (A ξ)⁻¹) s := by
  intro ξ hξ
  have hdet : IsUnit (A ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit ξ hξ)
  have hinv : ContinuousAt (fun M : Matrix X X ℝ ↦ M⁻¹) (A ξ) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet.ne_zero)
  exact (hinv.comp hA.continuousAt).continuousWithinAt

/-- Continuity of `auxTMatrix C κ n` on `{ξ : X → ℝ | ∀ x, 0 ≤ ξ x}` when `(C - κ • 1).PosDef`,
`0 < κ`, and `1 ≤ n`. -/
theorem continuousOn_auxTMatrix_nonneg {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (auxTMatrix C κ n) {ξ : X → ℝ | ∀ x : X, 0 ≤ ξ x} := by
  have hC : C.IsHermitian := isHermitian_of_posDef_sub_smul_one hCκ
  have htr : Continuous (fun M : Matrix X X ℝ ↦ Mᵀ) :=
    continuous_matrix fun i j ↦ by simp only [Matrix.transpose_apply]; fun_prop
  have hinv := continuousOn_matrix_inv_of_isUnit {ξ : X → ℝ | ∀ x : X, 0 ≤ ξ x}
    (continuous_auxZMatrix C κ n) fun _ hξ ↦ isUnit_auxZMatrix hCκ hκ hn hξ
  exact (htr.comp_continuousOn hinv).congr fun ξ _ ↦ by
    simp only [Function.comp_apply, ← transpose_auxTMatrix hC, Matrix.transpose_transpose]

/-- Continuity of `auxLMatrix C F κ n` on the nonnegative orthant `{ξ : X → ℝ | ∀ x, 0 ≤ ξ x}`
when `(C - κ • 1).PosDef`, `0 < κ`, and `1 ≤ n`. -/
theorem continuousOn_auxLMatrix_nonneg {C : Matrix X X ℝ} (F : Matrix X P ℝ) {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (auxLMatrix C F κ n) {ξ : X → ℝ | ∀ x : X, 0 ≤ ξ x} := by
  have hinv := continuousOn_matrix_inv_of_isUnit {ξ : X → ℝ | ∀ x : X, 0 ≤ ξ x}
    (continuous_auxZMatrix C κ n) fun _ hξ ↦ isUnit_auxZMatrix hCκ hκ hn hξ
  exact ((continuous_transpose_mul_mul F).comp_continuousOn
    (hinv.mul continuous_diagonal.continuousOn)).congr fun _ _ ↦ by
      simp only [Function.comp_apply, Pi.mul_apply, auxLMatrix_def, Matrix.mul_assoc]

/-- Continuity of `auxLMatrix C F κ n` on `designPolytope X n` under general `C.PosDef`, `0 < κ`,
and `1 ≤ n`. -/
theorem continuousOn_auxLMatrix {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ) {κ : ℝ}
    (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (auxLMatrix C F κ n) (designPolytope X n) := by
  have hinv := continuousOn_matrix_inv_of_isUnit (designPolytope X n)
    (continuous_auxZMatrix C κ n) fun _ hξ ↦
      isUnit_auxZMatrix_of_posDef hC hκ hn (mem_designPolytope_iff.mp hξ).2
  exact ((continuous_transpose_mul_mul F).comp_continuousOn
    (hinv.mul continuous_diagonal.continuousOn)).congr fun _ _ ↦ by
      simp only [Function.comp_apply, Pi.mul_apply, auxLMatrix_def, Matrix.mul_assoc]

end AuxLMatrixContinuity

/-! ### 2. Lemma A2: Continuity of `γ_u(ξ)` and `M(ξ)` on `Ξ` -/

section ContinuityLemma

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- **Continuity of `γ_u` on `Ξ` (general `C.PosDef`)**: for every positive-definite covariance
matrix `C`, `0 < κ`, `1 ≤ n`, and `u : X → ℝ`, `gammaForm C κ n u` is continuous on
`designPolytope X n`. -/
theorem continuousOn_gammaForm {C : Matrix X X ℝ} (hC : C.PosDef) {κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) (u : X → ℝ) :
    ContinuousOn (gammaForm C κ n u) (designPolytope X n) := by
  have hinv := continuousOn_matrix_inv_of_isUnit (designPolytope X n)
    (continuous_auxZMatrix C κ n) fun _ hξ ↦
      isUnit_auxZMatrix_of_posDef hC hκ hn (mem_designPolytope_iff.mp hξ).2
  have hquad : Continuous (fun M : Matrix X X ℝ ↦ u ⬝ᵥ (M *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  exact (hquad.comp_continuousOn (hinv.mul continuous_diagonal.continuousOn)).congr fun _ hξ ↦
    gammaForm_eq_dotProduct_auxZMatrix_inv_of_posDef hC hκ hn u (mem_designPolytope_iff.mp hξ).2

/-- **Continuity of `M(ξ)` on `Ξ` (general `C.PosDef`)**: for every positive-definite covariance
matrix `C`, design matrix `F`, `0 < κ`, and `1 ≤ n`, `infoMatrix C F κ n` is continuous on
`designPolytope X n`. -/
theorem continuousOn_infoMatrix {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ) {κ : ℝ}
    (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (infoMatrix C F κ n) (designPolytope X n) :=
  (continuousOn_auxLMatrix hC F hκ hn).congr fun _ hξ ↦
    (auxLMatrix_eq_infoMatrix_of_posDef hC F hκ hn (mem_designPolytope_iff.mp hξ).2).symm

/-- Continuity of `gammaForm C κ n u` on `designPolytope X n` when `0 < κ < minEigenvalue C hC`
and `1 ≤ n`. -/
theorem continuousOn_gammaForm_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) (u : X → ℝ) :
    ContinuousOn (gammaForm C κ n u) (designPolytope X n) :=
  continuousOn_gammaForm (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) hκ₀ hn u

/-- Continuity of `infoMatrix C F κ n` on `designPolytope X n` when `0 < κ < minEigenvalue C hC`
and `1 ≤ n`. -/
theorem continuousOn_infoMatrix_of_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC)
    {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (infoMatrix C F κ n) (designPolytope X n) :=
  continuousOn_infoMatrix (posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ) F hκ₀ hn

end ContinuityLemma

/-! ### 3. Lemma A1: Kernel Loewner Concavity, Concavity of `γ_u`, and Segment Calculus -/

section KernelConcavityAndSegment

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped MatrixOrder in
/-- **Kernel Loewner concavity**: when `(C - κ • 1).PosDef`, `0 < κ`, and `1 ≤ n`, the kernel
`ξ ↦ (auxZMatrix C κ n ξ)⁻¹ * diagonal ξ` is Loewner concave on `{ξ : X → ℝ | ∀ x, 0 ≤ ξ x}`. -/
theorem posSemidef_auxZMatrix_inv_mul_diagonal_combo_sub {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ μ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) (hμ : ∀ x : X, 0 ≤ μ x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((auxZMatrix C κ n (a • ξ + b • μ))⁻¹ * Matrix.diagonal (a • ξ + b • μ) -
      (a • ((auxZMatrix C κ n ξ)⁻¹ * Matrix.diagonal ξ) +
        b • ((auxZMatrix C κ n μ)⁻¹ * Matrix.diagonal μ))).PosSemidef := by
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hcomb : ∀ x : X, 0 ≤ ((1 - b) • ξ + b • μ) x := fun x ↦
    add_nonneg (mul_nonneg ha (hξ x)) (mul_nonneg hb (hμ x))
  let X₀ := (C - κ • (1 : Matrix X X ℝ))⁻¹
  let Y₁ := X₀ + ((n : ℝ) / κ) • Matrix.diagonal ξ
  let Y₂ := X₀ + ((n : ℝ) / κ) • Matrix.diagonal μ
  have hX₀_sym : X₀ᴴ = X₀ := hCκ.inv.isHermitian.eq
  have hY₁ : Y₁.PosDef := posDef_inv_sub_add_smul_diagonal hCκ hκ.le n hξ
  have hY₂ : Y₂.PosDef := posDef_inv_sub_add_smul_diagonal hCκ hκ.le n hμ
  have hY_comb : (1 - b) • Y₁ + b • Y₂ =
      X₀ + ((n : ℝ) / κ) • Matrix.diagonal ((1 - b) • ξ + b • μ) := by
    have hdiag_lin : Matrix.diagonal ((1 - b) • ξ + b • μ) =
        (1 - b) • Matrix.diagonal ξ + b • Matrix.diagonal μ := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    dsimp [Y₁, Y₂]
    calc (1 - b) • (X₀ + ((n : ℝ) / κ) • Matrix.diagonal ξ) +
            b • (X₀ + ((n : ℝ) / κ) • Matrix.diagonal μ)
        = ((1 - b) + b) • X₀ +
            (((n : ℝ) / κ) • ((1 - b) • Matrix.diagonal ξ) +
              ((n : ℝ) / κ) • (b • Matrix.diagonal μ)) := by
          rw [smul_add, smul_add, add_smul, smul_comm (1 - b) ((n : ℝ) / κ),
            smul_comm b ((n : ℝ) / κ)]
          abel
      _ = X₀ + ((n : ℝ) / κ) • Matrix.diagonal ((1 - b) • ξ + b • μ) := by
          rw [hab, one_smul, ← smul_add, hdiag_lin]
  have hX_comb : (1 - b) • X₀ + b • X₀ = X₀ := by rw [← add_smul, hab, one_smul]
  have hqol := (Matrix.quadOverLin_one_sub_smul_add_smul_le X₀ X₀ hY₁ hY₂ hb_mem).2
  rw [hX_comb, hY_comb, Matrix.quadOverLin_def, Matrix.quadOverLin_def, Matrix.quadOverLin_def,
    hX₀_sym, Matrix.le_iff] at hqol
  rw [auxZMatrix_inv_mul_diagonal_eq hCκ hκ hn hcomb, auxZMatrix_inv_mul_diagonal_eq hCκ hκ hn hξ,
    auxZMatrix_inv_mul_diagonal_eq hCκ hκ hn hμ]
  let Zc := X₀ * (X₀ + ((n : ℝ) / κ) • Matrix.diagonal ((1 - b) • ξ + b • μ))⁻¹ * X₀
  have hdiff : (X₀ - Zc) - ((1 - b) • (X₀ - X₀ * Y₁⁻¹ * X₀) + b • (X₀ - X₀ * Y₂⁻¹ * X₀)) =
      ((1 - b) • (X₀ * Y₁⁻¹ * X₀) + b • (X₀ * Y₂⁻¹ * X₀)) - Zc := by
    calc (X₀ - Zc) - ((1 - b) • (X₀ - X₀ * Y₁⁻¹ * X₀) + b • (X₀ - X₀ * Y₂⁻¹ * X₀))
        = (X₀ - ((1 - b) • X₀ + b • X₀)) +
            (((1 - b) • (X₀ * Y₁⁻¹ * X₀) + b • (X₀ * Y₂⁻¹ * X₀)) - Zc) := by
          rw [smul_sub, smul_sub]; abel
      _ = ((1 - b) • (X₀ * Y₁⁻¹ * X₀) + b • (X₀ * Y₂⁻¹ * X₀)) - Zc := by
          rw [hX_comb, sub_self, zero_add]
  change ((X₀ - Zc) - ((1 - b) • (X₀ - X₀ * Y₁⁻¹ * X₀) + b • (X₀ - X₀ * Y₂⁻¹ * X₀))).PosSemidef
  rwa [hdiff]

/-- Concavity of `gammaForm C κ n u` on `designPolytope X n` when `(C - κ • 1).PosDef`, `0 < κ`,
and `1 ≤ n`. -/
theorem concaveOn_gammaForm_of_posDef_sub {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (u : X → ℝ) :
    ConcaveOn ℝ (designPolytope X n) (gammaForm C κ n u) := by
  refine ⟨convex_designPolytope X n, fun ξ hξ μ hμ a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • ξ + b • μ ∈ designPolytope X n := convex_designPolytope X n hξ hμ ha hb hab
  have hpsd := posSemidef_auxZMatrix_inv_mul_diagonal_combo_sub hCκ hκ hn
    (nonneg_of_mem_designPolytope hξ) (nonneg_of_mem_designPolytope hμ) ha hb hab
  have hquad := hpsd.dotProduct_mulVec_nonneg u
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hquad
  rw [gammaForm_eq_dotProduct_auxZMatrix_inv hCκ hκ hn u (nonneg_of_mem_designPolytope hξ),
    gammaForm_eq_dotProduct_auxZMatrix_inv hCκ hκ hn u (nonneg_of_mem_designPolytope hμ),
    gammaForm_eq_dotProduct_auxZMatrix_inv hCκ hκ hn u (nonneg_of_mem_designPolytope hcomb_mem)]
  simp only [smul_eq_mul]; linarith

/-- **Concavity of `γ_u` on `Ξ`**: if `0 < κ < minEigenvalue C hC` and `1 ≤ n`, then
`gammaForm C κ n u` is concave on `designPolytope X n`. -/
theorem concaveOn_gammaForm [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) (u : X → ℝ) :
    ConcaveOn ℝ (designPolytope X n) (gammaForm C κ n u) :=
  concaveOn_gammaForm_of_posDef_sub ((posDef_sub_smul_one_iff_lt_minEigenvalue hC).mpr hκ) hκ₀ hn u

/-- Auxiliary 1D segment function `ψ_u(α) = γ_u((1 - α) • ξ + α • μ)`. -/
def psiSegment (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u ξ μ : X → ℝ) (α : ℝ) : ℝ :=
  gammaForm C κ n u ((1 - α) • ξ + α • μ)

theorem psiSegment_def (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u ξ μ : X → ℝ) (α : ℝ) :
    psiSegment C κ n u ξ μ α = gammaForm C κ n u ((1 - α) • ξ + α • μ) := by rfl

@[simp, grind =]
theorem psiSegment_zero (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u ξ μ : X → ℝ) :
    psiSegment C κ n u ξ μ 0 = gammaForm C κ n u ξ := by simp [psiSegment_def]

@[simp, grind =]
theorem psiSegment_one (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u ξ μ : X → ℝ) :
    psiSegment C κ n u ξ μ 1 = gammaForm C κ n u μ := by simp [psiSegment_def]

/-- Factorization `(C - κ • 1) * (auxTMatrix C κ n ξ)ᵀ = (diagonal ξ + (κ / n) • (C - κ • 1)⁻¹)⁻¹`
when `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`. -/
theorem sub_smul_mul_auxTMatrix_transpose {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (C - κ • (1 : Matrix X X ℝ)) * (auxTMatrix C κ n ξ)ᵀ =
      (Matrix.diagonal ξ + (κ / (n : ℝ)) • (C - κ • (1 : Matrix X X ℝ))⁻¹)⁻¹ := by
  let A := C - κ • (1 : Matrix X X ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC : C.IsHermitian := isHermitian_of_posDef_sub_smul_one hCκ
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hCκ.isUnit
  have hM_det : IsUnit (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_sub_add_smul_diagonal hCκ hκ.le n hξ)
  have hprod : (κ / (n : ℝ)) * ((n : ℝ) / κ) = 1 := by field_simp [hκ.ne', hn_pos.ne']
  rw [transpose_auxTMatrix hC, auxZMatrix_inv_eq hCκ hκ hn hξ]
  symm
  apply Matrix.inv_eq_right_inv
  have hscale : Matrix.diagonal ξ + (κ / (n : ℝ)) • A⁻¹ =
      (κ / (n : ℝ)) • (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) := by
    rw [smul_add, smul_smul, hprod, one_smul, add_comm]
  rw [hscale]
  change ((κ / (n : ℝ)) • (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)) *
      (A * (((n : ℝ) / κ) • (A⁻¹ * (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹))) = 1
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm ((n : ℝ) / κ), hprod,
    one_smul]
  calc (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) *
        (A * (A⁻¹ * (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹))
      = (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) *
          ((A * A⁻¹) * (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ) *
          (A⁻¹ + ((n : ℝ) / κ) • Matrix.diagonal ξ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mul]
    _ = 1 := Matrix.mul_nonsing_inv _ hM_det

/-- When `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 ≤ ξ x`, the matrix
`(C - κ • 1) * (auxTMatrix C κ n ξ)ᵀ` is symmetric positive definite (`PosDef`). -/
theorem posDef_sub_smul_mul_auxTMatrix_transpose {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    ((C - κ • (1 : Matrix X X ℝ)) * (auxTMatrix C κ n ξ)ᵀ).PosDef := by
  rw [sub_smul_mul_auxTMatrix_transpose hCκ hκ hn hξ, add_comm]
  exact ((hCκ.inv.smul (div_pos hκ (Nat.cast_pos.mpr hn))).add_posSemidef
    (Matrix.PosSemidef.diagonal hξ)).inv

end KernelConcavityAndSegment

section SegmentDerivHelpers

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_quad_of_hasDerivAt {X : Type*} [Fintype X]
    {M : ℝ → Matrix X X ℝ} {M' : Matrix X X ℝ}
    {α : ℝ} (hM : HasDerivAt M M' α) (u : X → ℝ) :
    HasDerivAt (fun β : ℝ ↦ u ⬝ᵥ (M β *ᵥ u)) (u ⬝ᵥ (M' *ᵥ u)) α := by
  let Llin : Matrix X X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun N ↦ u ⬝ᵥ (N *ᵥ u)
      map_add' := fun N₁ N₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c N ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have hcont : Continuous Llin := by
    change Continuous (fun N : Matrix X X ℝ ↦ u ⬝ᵥ (N *ᵥ u))
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  let L : Matrix X X ℝ →L[ℝ] ℝ := ⟨Llin, hcont⟩
  exact L.hasFDerivAt.comp_hasDerivAt α hM

private lemma diagonal_segment_eq_add_smul {X : Type*} [DecidableEq X] (ξ μ : X → ℝ) (β : ℝ) :
    Matrix.diagonal ((1 - β) • ξ + β • μ) =
      Matrix.diagonal ξ + β • Matrix.diagonal (μ - ξ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

end SegmentDerivHelpers

section SegmentDerivatives

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_matrix_inv_of_hasDerivAt {A : ℝ → Matrix X X ℝ} {A' : Matrix X X ℝ}
    {α : ℝ} (hA : HasDerivAt A A' α) (hunit : IsUnit (A α)) :
    HasDerivAt (fun β : ℝ ↦ (A β)⁻¹) (-(A α)⁻¹ * A' * (A α)⁻¹) α := by
  let u : (Matrix X X ℝ)ˣ := hunit.unit
  have hu : (u : Matrix X X ℝ) = A α := IsUnit.unit_spec hunit
  have hu_inv : ((u⁻¹ : (Matrix X X ℝ)ˣ) : Matrix X X ℝ) = (A α)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hu]
    exact u.mul_inv
  have hinv_fderiv : HasFDerivAt (fun M : Matrix X X ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix X X ℝ) (A α)⁻¹ (A α)⁻¹) (A α) := by
    have hfun : (fun M : Matrix X X ℝ ↦ M⁻¹) = Ring.inverse :=
      funext fun M ↦ Matrix.nonsing_inv_eq_ringInverse (A := M)
    rw [hfun, ← hu_inv, ← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := hinv_fderiv.comp_hasDerivAt α hA
  refine hcomp.congr_deriv ?_
  change -((A α)⁻¹ * A' * (A α)⁻¹) = -(A α)⁻¹ * A' * (A α)⁻¹
  simp only [Matrix.neg_mul]

private lemma auxZMatrix_segment_eq_add_smul (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    (ξ μ : X → ℝ) (β : ℝ) :
    auxZMatrix C κ n ((1 - β) • ξ + β • μ) =
      auxZMatrix C κ n ξ + β • (Matrix.diagonal (μ - ξ) * (C - κ • (1 : Matrix X X ℝ))) := by
  rw [auxZMatrix_def, auxZMatrix_def, diagonal_segment_eq_add_smul, Matrix.add_mul,
    Matrix.smul_mul]
  abel

private lemma auxTMatrix_denom_segment_eq_add_smul (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    (ξ μ : X → ℝ) (β : ℝ) :
    (C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal ((1 - β) • ξ + β • μ) +
        (κ / (n : ℝ)) • (1 : Matrix X X ℝ) =
      ((C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal ξ +
        (κ / (n : ℝ)) • (1 : Matrix X X ℝ)) +
        β • ((C - κ • (1 : Matrix X X ℝ)) * Matrix.diagonal (μ - ξ)) := by
  rw [diagonal_segment_eq_add_smul, Matrix.mul_add, Matrix.mul_smul]
  abel

open scoped Matrix.Norms.Operator in
/-- **First derivative of `ψ_u` along interior design segments**: for
`(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, `ξ, μ ∈ posDesignSet X n`, and `α ∈ Ioo 0 1`,
`ψ_u'(α) = (κ / n) * (u ⬝ᵥ ((T(ξ_α)ᵀ * diagonal (μ - ξ) * T(ξ_α)) *ᵥ u))`. -/
theorem hasDerivAt_psiSegment {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (u : X → ℝ) {ξ μ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) (hμ : μ ∈ posDesignSet X n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (psiSegment C κ n u ξ μ)
      ((κ / (n : ℝ)) *
        (u ⬝ᵥ
          (((auxTMatrix C κ n ((1 - α) • ξ + α • μ))ᵀ * Matrix.diagonal (μ - ξ) *
            auxTMatrix C κ n ((1 - α) • ξ + α • μ)) *ᵥ u))) α := by
  have hC : C.IsHermitian := isHermitian_of_posDef_sub_smul_one hCκ
  let ξα : X → ℝ := (1 - α) • ξ + α • μ
  have hξα_pos : ξα ∈ posDesignSet X n :=
    convex_posDesignSet X n hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  have hξα_nn : ∀ x : X, 0 ≤ ξα x :=
    nonneg_of_mem_designPolytope (posDesignSet_subset_designPolytope X n hξα_pos)
  have hZ_deriv := (((hasDerivAt_id' α).smul_const
    (Matrix.diagonal (μ - ξ) * (C - κ • (1 : Matrix X X ℝ)))).const_add
      (auxZMatrix C κ n ξ)).congr_of_eventuallyEq
        (Eventually.of_forall fun β ↦ auxZMatrix_segment_eq_add_smul C κ n ξ μ β)
  rw [one_smul] at hZ_deriv
  have hZinv_deriv := hasDerivAt_matrix_inv_of_hasDerivAt hZ_deriv
    (isUnit_auxZMatrix hCκ hκ hn hξα_nn)
  have hD_deriv := (((hasDerivAt_id' α).smul_const (Matrix.diagonal (μ - ξ))).const_add
    (Matrix.diagonal ξ)).congr_of_eventuallyEq
      (Eventually.of_forall fun β ↦ diagonal_segment_eq_add_smul ξ μ β)
  rw [one_smul] at hD_deriv
  have hK_deriv := hZinv_deriv.mul hD_deriv
  have hK_simp :
      (-(auxZMatrix C κ n ξα)⁻¹ *
          (Matrix.diagonal (μ - ξ) * (C - κ • (1 : Matrix X X ℝ))) *
          (auxZMatrix C κ n ξα)⁻¹) * Matrix.diagonal ξα +
        (auxZMatrix C κ n ξα)⁻¹ * Matrix.diagonal (μ - ξ) =
      (κ / (n : ℝ)) •
        ((auxTMatrix C κ n ξα)ᵀ * Matrix.diagonal (μ - ξ) * auxTMatrix C κ n ξα) := by
    let Zinv := (auxZMatrix C κ n ξα)⁻¹
    let Δ := Matrix.diagonal (μ - ξ)
    let A := C - κ • (1 : Matrix X X ℝ)
    let Dα := Matrix.diagonal ξα
    calc (-Zinv * (Δ * A) * Zinv) * Dα + Zinv * Δ
        = Zinv * Δ * 1 - Zinv * Δ * (A * Zinv * Dα) := by
            rw [Matrix.mul_one]; simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_neg_add]
      _ = Zinv * Δ * (1 - A * Zinv * Dα) := (Matrix.mul_sub _ _ _).symm
      _ = Zinv * Δ * ((κ / (n : ℝ)) • auxTMatrix C κ n ξα) := by
            rw [one_sub_sub_mul_auxZMatrix_inv_mul_diagonal hCκ hκ hn hξα_nn]
      _ = (κ / (n : ℝ)) • ((auxTMatrix C κ n ξα)ᵀ * Δ * auxTMatrix C κ n ξα) := by
            dsimp only [Zinv]; rw [Matrix.mul_smul, ← transpose_auxTMatrix hC]
  have hquad_deriv := hasDerivAt_quad_of_hasDerivAt (hK_deriv.congr_deriv hK_simp) u
  have hval_eq : (κ / (n : ℝ)) *
      (u ⬝ᵥ (((auxTMatrix C κ n ξα)ᵀ * Matrix.diagonal (μ - ξ) * auxTMatrix C κ n ξα) *ᵥ u)) =
      u ⬝ᵥ (((κ / (n : ℝ)) •
        ((auxTMatrix C κ n ξα)ᵀ * Matrix.diagonal (μ - ξ) * auxTMatrix C κ n ξα)) *ᵥ u) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hval_eq]
  refine hquad_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hα] with β hβ
  have hξβ_pos : (1 - β) • ξ + β • μ ∈ posDesignSet X n :=
    convex_posDesignSet X n hξ hμ (sub_nonneg.mpr hβ.2.le) hβ.1.le (sub_add_cancel 1 β)
  rw [psiSegment_def, gammaForm_eq_dotProduct_auxZMatrix_inv hCκ hκ hn u
    (nonneg_of_mem_designPolytope (posDesignSet_subset_designPolytope X n hξβ_pos))]
  rfl

open scoped Matrix.Norms.Operator in
/-- **Second derivative of `ψ_u` along interior design segments**: for
`(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, `ξ, μ ∈ posDesignSet X n`, and `α ∈ Ioo 0 1`,
`deriv (psiSegment C κ n u ξ μ)` has derivative at `α` given by the explicit two-term quadratic
form in `T(ξ_α)` and `C - κ • 1`. -/
theorem hasDerivAt_deriv_psiSegment {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (u : X → ℝ) {ξ μ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) (hμ : μ ∈ posDesignSet X n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let ξα : X → ℝ := (1 - α) • ξ + α • μ
    let Tα := auxTMatrix C κ n ξα
    let Δ := Matrix.diagonal (μ - ξ)
    let A := C - κ • (1 : Matrix X X ℝ)
    HasDerivAt (deriv (psiSegment C κ n u ξ μ))
      (-(κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * A * Tαᵀ * Δ * Tα) *ᵥ u)) -
        (κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * Tα * A * Δ * Tα) *ᵥ u))) α := by
  intro ξα Tα Δ A
  have hC : C.IsHermitian := isHermitian_of_posDef_sub_smul_one hCκ
  have hξα_pos : ξα ∈ posDesignSet X n :=
    convex_posDesignSet X n hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  have hξα_nn : ∀ x : X, 0 ≤ ξα x :=
    nonneg_of_mem_designPolytope (posDesignSet_subset_designPolytope X n hξα_pos)
  have hZ_deriv := (((hasDerivAt_id' α).smul_const (Δ * A)).const_add
    (auxZMatrix C κ n ξ)).congr_of_eventuallyEq
      (Eventually.of_forall fun β ↦ auxZMatrix_segment_eq_add_smul C κ n ξ μ β)
  rw [one_smul] at hZ_deriv
  have hTt_deriv := (hasDerivAt_matrix_inv_of_hasDerivAt hZ_deriv
    (isUnit_auxZMatrix hCκ hκ hn hξα_nn)).congr_of_eventuallyEq
      (Eventually.of_forall fun β ↦ transpose_auxTMatrix hC κ n _)
  rw [← transpose_auxTMatrix hC] at hTt_deriv
  have hT_denom_deriv := (((hasDerivAt_id' α).smul_const (A * Δ)).const_add
    (A * Matrix.diagonal ξ + (κ / (n : ℝ)) • 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun β ↦ auxTMatrix_denom_segment_eq_add_smul C κ n ξ μ β)
  rw [one_smul] at hT_denom_deriv
  have hT_denom_unit : IsUnit (A * Matrix.diagonal ξα + (κ / (n : ℝ)) • 1) := by
    rw [← transpose_auxZMatrix hC]; exact isUnit_auxZMatrix_transpose hCκ hκ hn hξα_nn
  have hT_deriv := (hasDerivAt_matrix_inv_of_hasDerivAt hT_denom_deriv
    hT_denom_unit).congr_of_eventuallyEq
      (Eventually.of_forall fun β ↦ auxTMatrix_def C κ n ((1 - β) • ξ + β • μ))
  change HasDerivAt (fun β : ℝ ↦ auxTMatrix C κ n ((1 - β) • ξ + β • μ))
    (-Tα * (A * Δ) * Tα) α at hT_deriv
  have hprod_deriv := (hTt_deriv.mul_const Δ).mul hT_deriv
  have hquad := (hasDerivAt_quad_of_hasDerivAt hprod_deriv u).const_mul (κ / (n : ℝ))
  have hval_eq :
      (κ / (n : ℝ)) *
        (u ⬝ᵥ ((((-Tαᵀ * (Δ * A) * Tαᵀ) * Δ * Tα +
          Tαᵀ * Δ * (-Tα * (A * Δ) * Tα)) *ᵥ u))) =
      -(κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * A * Tαᵀ * Δ * Tα) *ᵥ u)) -
        (κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * Tα * A * Δ * Tα) *ᵥ u)) := by
    have hmat : (-Tαᵀ * (Δ * A) * Tαᵀ) * Δ * Tα + Tαᵀ * Δ * (-Tα * (A * Δ) * Tα) =
        -(Tαᵀ * Δ * A * Tαᵀ * Δ * Tα) - (Tαᵀ * Δ * Tα * A * Δ * Tα) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    rw [hmat, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg]
    ring
  rw [← hval_eq]
  refine hquad.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hα] with β hβ
  exact (hasDerivAt_psiSegment hCκ hκ hn u hξ hμ hβ).deriv

/-- **Nonpositivity of the second derivative `ψ_u''(α) ≤ 0`**: for `(C - κ • 1).PosDef`,
`0 < κ`, `1 ≤ n`, `ξ, μ ∈ posDesignSet X n`, and `α ∈ Ioo 0 1`,
`deriv (deriv (psiSegment C κ n u ξ μ)) α ≤ 0`. -/
theorem deriv_deriv_psiSegment_nonpos {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (u : X → ℝ) {ξ μ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) (hμ : μ ∈ posDesignSet X n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (psiSegment C κ n u ξ μ)) α ≤ 0 := by
  let ξα : X → ℝ := (1 - α) • ξ + α • μ
  let Tα := auxTMatrix C κ n ξα
  let Δ := Matrix.diagonal (μ - ξ)
  let A := C - κ • (1 : Matrix X X ℝ)
  let S := A * Tαᵀ
  let v : X → ℝ := (Δ * Tα) *ᵥ u
  have hξα_pos : ξα ∈ posDesignSet X n :=
    convex_posDesignSet X n hξ hμ (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
  have hS_pd : S.PosDef :=
    posDef_sub_smul_mul_auxTMatrix_transpose hCκ hκ hn
      (nonneg_of_mem_designPolytope (posDesignSet_subset_designPolytope X n hξα_pos))
  have hS_sym : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS_pd.isHermitian).eq
  have hTA : Tα * A = S := by
    have hAsym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hCκ.isHermitian).eq
    calc Tα * A = (Aᵀ * Tαᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = S := by rw [hAsym, hS_sym]
  have hΔT : (Δ * Tα)ᵀ = Tαᵀ * Δ := by rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hconj : u ⬝ᵥ (((Δ * Tα)ᵀ * S * (Δ * Tα)) *ᵥ u) = v ⬝ᵥ (S *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec u S (Δ * Tα)]
  have ht1 : u ⬝ᵥ ((Tαᵀ * Δ * A * Tαᵀ * Δ * Tα) *ᵥ u) = v ⬝ᵥ (S *ᵥ v) := by
    have hassoc : Tαᵀ * Δ * A * Tαᵀ * Δ * Tα = (Δ * Tα)ᵀ * S * (Δ * Tα) := by
      rw [hΔT]; simp only [S, Matrix.mul_assoc]
    rw [hassoc, hconj]
  have ht2 : u ⬝ᵥ ((Tαᵀ * Δ * Tα * A * Δ * Tα) *ᵥ u) = v ⬝ᵥ (S *ᵥ v) := by
    have hassoc : Tαᵀ * Δ * Tα * A * Δ * Tα = (Δ * Tα)ᵀ * S * (Δ * Tα) := by
      rw [hΔT]
      calc Tαᵀ * Δ * Tα * A * Δ * Tα
          = Tαᵀ * Δ * (Tα * A) * (Δ * Tα) := by simp only [Matrix.mul_assoc]
        _ = Tαᵀ * Δ * S * (Δ * Tα) := by rw [hTA]
    rw [hassoc, hconj]
  have hv_nonneg : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
    simpa only [star_trivial] using hS_pd.posSemidef.dotProduct_mulVec_nonneg v
  have hc_nonneg : 0 ≤ κ / (n : ℝ) := (div_pos hκ (Nat.cast_pos.mpr hn)).le
  rw [(hasDerivAt_deriv_psiSegment hCκ hκ hn u hξ hμ hα).deriv]
  change -(κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * A * Tαᵀ * Δ * Tα) *ᵥ u)) -
      (κ / (n : ℝ)) * (u ⬝ᵥ ((Tαᵀ * Δ * Tα * A * Δ * Tα) *ᵥ u)) ≤ 0
  rw [ht1, ht2]
  nlinarith

end SegmentDerivatives

/-! ### 4. Theorem 1, Automatic Monotonicity, Existence/Uniqueness, and Threshold Sharpness -/

section ConcavityTheorem

variable {X P : Type*} [Fintype X] [DecidableEq X]

/-- **Loewner concavity of `M(ξ)` on `Ξ`**: if `0 < κ < minEigenvalue C hC` and `1 ≤ n`, then
for any `ξ, μ ∈ designPolytope X n` and `a, b ≥ 0` with `a + b = 1`,
`infoMatrix C F κ n (a • ξ + b • μ) - (a • infoMatrix C F κ n ξ + b • infoMatrix C F κ n μ)` is
positive semidefinite. -/
theorem posSemidef_infoMatrix_combo_sub [Nonempty X] [Finite P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n)
    {ξ μ : X → ℝ} (hξ : ξ ∈ designPolytope X n) (hμ : μ ∈ designPolytope X n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (infoMatrix C F κ n (a • ξ + b • μ) -
      (a • infoMatrix C F κ n ξ + b • infoMatrix C F κ n μ)).PosSemidef := by
  cases nonempty_fintype P
  have hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef :=
    (posDef_sub_smul_one_iff_lt_minEigenvalue hC).mpr hκ
  have hcomb : a • ξ + b • μ ∈ designPolytope X n :=
    convex_designPolytope X n hξ hμ ha hb hab
  rw [← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC F hκ₀ hκ hn hcomb,
    ← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC F hκ₀ hκ hn hξ,
    ← auxLMatrix_eq_infoMatrix_of_lt_minEigenvalue hC F hκ₀ hκ hn hμ]
  let K := fun ν : X → ℝ ↦ (auxZMatrix C κ n ν)⁻¹ * Matrix.diagonal ν
  have hdiff : auxLMatrix C F κ n (a • ξ + b • μ) -
      (a • auxLMatrix C F κ n ξ + b • auxLMatrix C F κ n μ) =
      Fᵀ * (K (a • ξ + b • μ) - (a • K ξ + b • K μ)) * F := by
    simp only [auxLMatrix_def, K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hdiff]
  have hK_psd : (K (a • ξ + b • μ) - (a • K ξ + b • K μ)).PosSemidef :=
    posSemidef_auxZMatrix_inv_mul_diagonal_combo_sub hCκ hκ₀ hn
      (nonneg_of_mem_designPolytope hξ) (nonneg_of_mem_designPolytope hμ) ha hb hab
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK_psd.conjTranspose_mul_mul_same F

/-- **Concavity of composed optimality criteria (`ξ ↦ Φ(M(ξ))`)**: if `0 < κ < minEigenvalue C hC`,
`1 ≤ n`, and `Φ : Matrix P P ℝ → ℝ` is concave and Loewner-monotone on `{M | M.PosSemidef}`, then
`fun ξ ↦ Φ (infoMatrix C F κ n ξ)` is concave on `designPolytope X n`. -/
theorem concaveOn_comp_infoMatrix [Nonempty X] [Finite P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_mono : ∀ ⦃A B : Matrix P P ℝ⦄, A.PosSemidef → B.PosSemidef → (B - A).PosSemidef →
      Φ A ≤ Φ B) :
    ConcaveOn ℝ (designPolytope X n) (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) := by
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  refine ⟨convex_designPolytope X n, fun ξ hξ μ hμ a b ha hb hab ↦ ?_⟩
  have hcomb : a • ξ + b • μ ∈ designPolytope X n :=
    convex_designPolytope X n hξ hμ ha hb hab
  have hMξ : (infoMatrix C F κ n ξ).PosSemidef := posSemidef_infoMatrix hC_pd F hκ₀.le hξ
  have hMμ : (infoMatrix C F κ n μ).PosSemidef := posSemidef_infoMatrix hC_pd F hκ₀.le hμ
  have hMcomb : (infoMatrix C F κ n (a • ξ + b • μ)).PosSemidef :=
    posSemidef_infoMatrix hC_pd F hκ₀.le hcomb
  have hMlin : (a • infoMatrix C F κ n ξ + b • infoMatrix C F κ n μ).PosSemidef :=
    (hMξ.smul ha).add (hMμ.smul hb)
  have hloew := posSemidef_infoMatrix_combo_sub hC F hκ₀ hκ hn hξ hμ ha hb hab
  calc a • Φ (infoMatrix C F κ n ξ) + b • Φ (infoMatrix C F κ n μ)
      ≤ Φ (a • infoMatrix C F κ n ξ + b • infoMatrix C F κ n μ) :=
        hΦ_conc.2 hMξ hMμ ha hb hab
    _ ≤ Φ (infoMatrix C F κ n (a • ξ + b • μ)) :=
        hΦ_mono hMlin hMcomb hloew

/-- **Automatic Loewner monotonicity of nonnegative concave criteria**: every function
`Φ : Matrix P P ℝ → ℝ` that is concave and nonnegative on `{M | M.PosSemidef}` is automatically
Loewner-nondecreasing on `{M | M.PosSemidef}`. -/
theorem loewner_mono_of_concaveOn_nonneg {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M)
    {A B : Matrix P P ℝ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) :
    Φ A ≤ Φ B := by
  have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add hAB
  by_contra! hlt
  have hΦB_nn : 0 ≤ Φ B := hΦ_nonneg hB
  have hΦA_pos : 0 < Φ A := lt_of_le_of_lt hΦB_nn hlt
  let t : ℝ := min (1 / 2) ((Φ A - Φ B) / (2 * Φ A))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (mul_pos (by norm_num) hΦA_pos))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
  have ht_le_div : t ≤ (Φ A - Φ B) / (2 * Φ A) := min_le_right _ _
  let Mt : Matrix P P ℝ := A + t⁻¹ • (B - A)
  have hMt : Mt.PosSemidef := hA.add (hAB.smul (inv_nonneg.mpr ht_pos.le))
  have hcomb : (1 - t) • A + t • Mt = B := by
    dsimp [Mt]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul, add_sub_cancel]
  have hconc_ineq : (1 - t) * Φ A + t * Φ Mt ≤ Φ B := by
    simpa only [hcomb, smul_eq_mul] using
      hΦ_conc.2 hA hMt (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  have htMt_nn : 0 ≤ t * Φ Mt := mul_nonneg ht_pos.le (hΦ_nonneg hMt)
  have hle_B : (1 - t) * Φ A ≤ Φ B := by linarith
  have htA_le : t * Φ A ≤ (Φ A - Φ B) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right ht_le_div hΦA_pos.le
    have hsimp : ((Φ A - Φ B) / (2 * Φ A)) * Φ A = (Φ A - Φ B) / 2 := by
      field_simp [hΦA_pos.ne']
    rwa [hsimp] at hmul
  linarith

/-- **Concavity of `ξ ↦ Φ(M(ξ))` for nonnegative concave criteria**: if
`0 < κ < minEigenvalue C hC`, `1 ≤ n`, and `Φ : Matrix P P ℝ → ℝ` is concave and nonnegative on
`{M | M.PosSemidef}`, then `fun ξ ↦ Φ (infoMatrix C F κ n ξ)` is concave on `designPolytope X n`. -/
theorem concaveOn_comp_infoMatrix_of_nonneg [Nonempty X] [Finite P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_conc : ConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_nonneg : ∀ ⦃M : Matrix P P ℝ⦄, M.PosSemidef → 0 ≤ Φ M) :
    ConcaveOn ℝ (designPolytope X n) (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) :=
  concaveOn_comp_infoMatrix hC F hκ₀ hκ hn hΦ_conc fun _ _ hA _ hAB ↦
    loewner_mono_of_concaveOn_nonneg hΦ_conc hΦ_nonneg hA hAB

/-- Continuity of `fun ξ ↦ Φ (infoMatrix C F κ n ξ)` on `designPolytope X n` whenever `C.PosDef`,
`0 < κ`, `1 ≤ n`, and `Φ` is continuous on `{M | M.PosSemidef}`. -/
theorem continuousOn_comp_infoMatrix [Finite P] {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ {M : Matrix P P ℝ | M.PosSemidef}) :
    ContinuousOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) :=
  hΦ_cont.comp (continuousOn_infoMatrix hC F hκ hn) fun _ hξ ↦
    posSemidef_infoMatrix hC F hκ.le hξ

/-- **Existence of `Φ`-optimal designs on `Ξ`**: when `C.PosDef`, `0 < κ`, `1 ≤ n`,
`n ≤ Fintype.card X`, and `Φ` is continuous on `{M | M.PosSemidef}`, `fun ξ ↦ Φ (M(ξ))` attains
its maximum on `designPolytope X n`. -/
theorem exists_isMaxOn_comp_infoMatrix [Finite P] {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : n ≤ Fintype.card X) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ {M : Matrix P P ℝ | M.PosSemidef}) :
    ∃ ξ₀ ∈ designPolytope X n,
      IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₀ :=
  (isCompact_designPolytope X n).exists_isMaxOn
    ⟨uniformDesign X, uniformDesign_mem_designPolytope hn hcard⟩
    (continuousOn_comp_infoMatrix hC F hκ hn hΦ_cont)

/-- **Uniqueness of the optimal information matrix under strict concavity**: if
`0 < κ < minEigenvalue C hC`, `1 ≤ n`, and `Φ` is strictly concave and Loewner-monotone on
`{M | M.PosSemidef}`, then any two maximizers `ξ₁, ξ₂ ∈ designPolytope X n` of
`fun ξ ↦ Φ (infoMatrix C F κ n ξ)` share the exact same information matrix
`infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂`. -/
theorem infoMatrix_eq_of_isMaxOn_of_strictConcaveOn [Nonempty X] [Finite P] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) (F : Matrix X P ℝ) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < minEigenvalue C hC) {n : ℕ} (hn : 1 ≤ n) {Φ : Matrix P P ℝ → ℝ}
    (hΦ_strict : StrictConcaveOn ℝ {M : Matrix P P ℝ | M.PosSemidef} Φ)
    (hΦ_mono : ∀ ⦃A B : Matrix P P ℝ⦄, A.PosSemidef → B.PosSemidef → (B - A).PosSemidef →
      Φ A ≤ Φ B)
    {ξ₁ ξ₂ : X → ℝ} (hξ₁ : ξ₁ ∈ designPolytope X n) (hξ₂ : ξ₂ ∈ designPolytope X n)
    (hmax₁ : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₁)
    (hmax₂ : IsMaxOn (fun ξ ↦ Φ (infoMatrix C F κ n ξ)) (designPolytope X n) ξ₂) :
    infoMatrix C F κ n ξ₁ = infoMatrix C F κ n ξ₂ := by
  by_contra hne
  have hC_pd : C.PosDef := posDef_of_nonneg_lt_minEigenvalue hC hκ₀.le hκ
  let ξm : X → ℝ := (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hξm : ξm ∈ designPolytope X n :=
    convex_designPolytope X n hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hM₁ : (infoMatrix C F κ n ξ₁).PosSemidef := posSemidef_infoMatrix hC_pd F hκ₀.le hξ₁
  have hM₂ : (infoMatrix C F κ n ξ₂).PosSemidef := posSemidef_infoMatrix hC_pd F hκ₀.le hξ₂
  have hMm : (infoMatrix C F κ n ξm).PosSemidef := posSemidef_infoMatrix hC_pd F hκ₀.le hξm
  have hMlin : ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
      (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂).PosSemidef :=
    (hM₁.smul hhalf_pos.le).add (hM₂.smul hhalf_pos.le)
  have hstrict : (1 / 2 : ℝ) • Φ (infoMatrix C F κ n ξ₁) +
      (1 / 2 : ℝ) • Φ (infoMatrix C F κ n ξ₂) <
      Φ ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ + (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂) :=
    hΦ_strict.2 hM₁ hM₂ hne hhalf_pos hhalf_pos hhalf_sum
  have hloew : Φ ((1 / 2 : ℝ) • infoMatrix C F κ n ξ₁ +
      (1 / 2 : ℝ) • infoMatrix C F κ n ξ₂) ≤ Φ (infoMatrix C F κ n ξm) :=
    hΦ_mono hMlin hMm
      (posSemidef_infoMatrix_combo_sub hC F hκ₀ hκ hn hξ₁ hξ₂ hhalf_pos.le hhalf_pos.le hhalf_sum)
  have hle₁₂ : Φ (infoMatrix C F κ n ξ₂) ≤ Φ (infoMatrix C F κ n ξ₁) := hmax₁ hξ₂
  have hle₂₁ : Φ (infoMatrix C F κ n ξ₁) ≤ Φ (infoMatrix C F κ n ξ₂) := hmax₂ hξ₁
  have hlem : Φ (infoMatrix C F κ n ξm) ≤ Φ (infoMatrix C F κ n ξ₁) := hmax₁ hξm
  simp only [smul_eq_mul] at hstrict
  linarith

end ConcavityTheorem

section PosDesignDensityConcavity

variable {X : Type*} [Fintype X]

private lemma approx_mem_posDesignSet {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ Fintype.card X)
    {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) (k : ℕ) :
    (1 - ((k : ℝ) + 1)⁻¹) • ξ + ((k : ℝ) + 1)⁻¹ • uniformDesign X ∈ posDesignSet X n := by
  obtain ⟨hu_mem, hu_pos⟩ := mem_posDesignSet_iff.mp (uniformDesign_mem_posDesignSet hn hcard)
  have ht_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have ht_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact mem_posDesignSet_iff.mpr
    ⟨convex_designPolytope X n hξ hu_mem (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 _),
      fun x ↦ add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht_le) (nonneg_of_mem_designPolytope hξ x))
        (mul_pos ht_pos (hu_pos x))⟩

private lemma tendsto_approx_uniformDesign (ξ : X → ℝ) :
    Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) • ξ + ((k : ℝ) + 1)⁻¹ • uniformDesign X)
      atTop (𝓝 ξ) := by
  have htend_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  rw [tendsto_pi_nhds]; intro x
  rw [show ξ x = (1 - (0 : ℝ)) * ξ x + (0 : ℝ) * uniformDesign X x by ring]
  exact (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul tendsto_const_nhds).add
    (htend_inv.mul tendsto_const_nhds)

private lemma tendsto_comp_within_polytope {n : ℕ} {f : (X → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (designPolytope X n)) {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n)
    {seq : ℕ → X → ℝ} (htend : Tendsto seq atTop (𝓝 ξ))
    (hmem : ∀ k : ℕ, seq k ∈ designPolytope X n) :
    Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝 (f ξ)) :=
  (hf_cont ξ hξ).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem))

private lemma concaveOn_designPolytope_of_concaveOn_posDesignSet {n : ℕ} (hn : 1 ≤ n)
    {f : (X → ℝ) → ℝ} (hf_cont : ContinuousOn f (designPolytope X n))
    (hf_conc : ConcaveOn ℝ (posDesignSet X n) f) :
    ConcaveOn ℝ (designPolytope X n) f := by
  refine ⟨convex_designPolytope X n, fun ξ hξ μ hμ a b ha hb hab ↦ ?_⟩
  have hcard : n ≤ Fintype.card X := (nonempty_designPolytope_iff hn).mp ⟨ξ, hξ⟩
  let ξseq : ℕ → X → ℝ := fun k ↦ (1 - ((k : ℝ) + 1)⁻¹) • ξ + ((k : ℝ) + 1)⁻¹ • uniformDesign X
  let μseq : ℕ → X → ℝ := fun k ↦ (1 - ((k : ℝ) + 1)⁻¹) • μ + ((k : ℝ) + 1)⁻¹ • uniformDesign X
  have hξp : ∀ k, ξseq k ∈ posDesignSet X n := approx_mem_posDesignSet hn hcard hξ
  have hμp : ∀ k, μseq k ∈ posDesignSet X n := approx_mem_posDesignSet hn hcard hμ
  have hξm : ∀ k, ξseq k ∈ designPolytope X n :=
    fun k ↦ posDesignSet_subset_designPolytope X n (hξp k)
  have hμm : ∀ k, μseq k ∈ designPolytope X n :=
    fun k ↦ posDesignSet_subset_designPolytope X n (hμp k)
  have hf_ξ := tendsto_comp_within_polytope hf_cont hξ (tendsto_approx_uniformDesign ξ) hξm
  have hf_μ := tendsto_comp_within_polytope hf_cont hμ (tendsto_approx_uniformDesign μ) hμm
  have hf_comb := tendsto_comp_within_polytope hf_cont (convex_designPolytope X n hξ hμ ha hb hab)
    (((tendsto_approx_uniformDesign ξ).const_smul a).add
      ((tendsto_approx_uniformDesign μ).const_smul b))
    (fun k ↦ convex_designPolytope X n (hξm k) (hμm k) ha hb hab)
  exact le_of_tendsto_of_tendsto ((hf_ξ.const_smul a).add (hf_μ.const_smul b)) hf_comb
    (Eventually.of_forall fun k ↦ hf_conc.2 (hξp k) (hμp k) ha hb hab)

end PosDesignDensityConcavity

section ThresholdSharpness

/-- **Sharpness of the `κ < λ_min(C)` concavity threshold**: on `X = Fin 2` with `n = 1` and
correlated positive-definite covariance matrix `C = [[2, 1], [1, 2]]` (`minEigenvalue C = 1`), for
every `κ > minEigenvalue C` the perturbed covariance `C + W(ξ)` remains positive definite across
`posDesignSet (Fin 2) 1`, yet `gammaForm C κ 1 (1, 1)` fails to be concave both on
`posDesignSet (Fin 2) 1` and on `designPolytope (Fin 2) 1`. -/
theorem exists_not_concaveOn_gammaForm_of_gt_minEigenvalue :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosDef) (u : Fin 2 → ℝ),
      ∀ ⦃κ : ℝ⦄, minEigenvalue C hC.isHermitian < κ →
        (∀ ξ ∈ posDesignSet (Fin 2) 1, (C + virtualNoiseDiag κ 1 ξ).PosDef) ∧
        ¬ ConcaveOn ℝ (posDesignSet (Fin 2) 1) (gammaForm C κ 1 u) ∧
        ¬ ConcaveOn ℝ (designPolytope (Fin 2) 1) (gammaForm C κ 1 u) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  have hsub_pd : ∀ {μ : ℝ}, μ < 1 → (C - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    intro μ hμ
    have hsub_sym : (C - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsub_sym, fun x hx ↦ ?_⟩
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := hnz.elim
      (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
    have hquad : star x ⬝ᵥ ((C - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        (x 0 + x 1) ^ 2 + (1 - μ) * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [C, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      norm_num; ring
    rw [hquad]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hμ) hsq_pos)
  have hC : C.PosDef := by simpa using hsub_pd (μ := 0) zero_lt_one
  have hmin_eq : minEigenvalue C hC.isHermitian = 1 := by
    apply le_antisymm
    · by_contra! hgt
      have hpd1 := (posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian).mpr hgt
      let v : Fin 2 → ℝ := ![1, -1]
      have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
      have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd1).2 hv_ne
      have hv_zero : star v ⬝ᵥ ((C - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) = 0 := by
        simp only [C, v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      exact (lt_irrefl (0 : ℝ)) (hv_zero ▸ hv_pos)
    · by_contra! hlt
      exact (lt_irrefl _)
        ((posDef_sub_smul_one_iff_lt_minEigenvalue hC.isHermitian).mp (hsub_pd hlt))
  refine ⟨C, hC, u, fun κ hκ_gt ↦ ?_⟩
  rw [hmin_eq] at hκ_gt
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt
  have hpos_W : ∀ ξ ∈ posDesignSet (Fin 2) 1, (C + virtualNoiseDiag κ 1 ξ).PosDef :=
    fun ξ hξ ↦ posDef_add_virtualNoiseDiag hC hκ_pos.le hξ
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let t1 : Fin 1 → ℝ := fun _ ↦ 1
  have hFt : F *ᵥ t1 = u := by ext i; simp [F, t1, u, Matrix.mulVec, dotProduct]
  have hgamma_singleton : ∀ a : Fin 2, gammaForm C κ 1 u (exactDesignMeasure 1 {a}) = 1 / 2 := by
    intro a
    rw [← hFt, ← dotProduct_infoMatrix_mulVec_eq_gammaForm,
      infoMatrix_exactDesignMeasure le_rfl C F κ {a}, exactInfoMatrix_def]
    have hcov_inv : (exactCovMatrix C {a})⁻¹ = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
      apply Matrix.inv_eq_right_inv
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hi with rfl
      rcases Finset.mem_singleton.mp hj with rfl
      simp only [Matrix.mul_apply, exactCovMatrix_apply, Matrix.of_apply, C, Matrix.one_apply_eq]
      norm_num
    rw [hcov_inv]
    simp only [t1, F, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply, exactDesignMatrix_apply, Matrix.of_apply]
    norm_num
  let ξ₀ : Fin 2 → ℝ := exactDesignMeasure 1 {0}
  let ξ₁ : Fin 2 → ℝ := exactDesignMeasure 1 {1}
  let ξm : Fin 2 → ℝ := uniformDesign (Fin 2)
  have hξ₀ : ξ₀ ∈ designPolytope (Fin 2) 1 :=
    (exactDesignMeasure_mem_designPolytope_iff le_rfl {0}).mpr (Finset.card_singleton 0)
  have hξ₁ : ξ₁ ∈ designPolytope (Fin 2) 1 :=
    (exactDesignMeasure_mem_designPolytope_iff le_rfl {1}).mpr (Finset.card_singleton 1)
  have hξm_pos : ξm ∈ posDesignSet (Fin 2) 1 := uniformDesign_mem_posDesignSet le_rfl (by decide)
  have hmid_eq : (1 / 2 : ℝ) • ξ₀ + (1 / 2 : ℝ) • ξ₁ = ξm := by
    ext i; fin_cases i <;> simp [ξ₀, ξ₁, ξm]
  have hgamma_mid : gammaForm C κ 1 u ξm = 2 / (3 + κ) := by
    rw [gammaForm_of_mem_posDesignSet C κ 1 u hξm_pos]
    let B := C + virtualNoiseDiag κ 1 ξm
    have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp (hpos_W ξm hξm_pos).isUnit
    have h3κ : 3 + κ ≠ 0 := by linarith
    have hBu : B *ᵥ ((3 + κ)⁻¹ • u) = u := by
      ext i; fin_cases i <;>
      · simp only [B, C, u, ξm, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply, virtualNoiseDiag_apply_same,
          virtualNoiseDiag_apply_of_ne, Ne, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one,
          one_ne_zero, not_false_eq_true, ↓reduceIte, virtualNoiseVar_def, uniformDesign_apply,
          Fintype.card_fin]
        field_simp [h3κ]; ring
    have hBinv_u : B⁻¹ *ᵥ u = (3 + κ)⁻¹ • u := by
      calc B⁻¹ *ᵥ u = (B⁻¹ * B) *ᵥ ((3 + κ)⁻¹ • u) := by rw [← Matrix.mulVec_mulVec, hBu]
        _ = (3 + κ)⁻¹ • u := by rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
    rw [hBinv_u]
    simp only [u, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
  have hnot_poly : ¬ ConcaveOn ℝ (designPolytope (Fin 2) 1) (gammaForm C κ 1 u) := by
    intro hconc
    have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hineq := hconc.2 hξ₀ hξ₁ hhalf_nn hhalf_nn (by norm_num)
    rw [hmid_eq, hgamma_singleton 0, hgamma_singleton 1, hgamma_mid] at hineq
    simp only [smul_eq_mul] at hineq
    have h3κ_pos : 0 < 3 + κ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hineq h3κ_pos.le
    rw [div_mul_cancel₀ 2 h3κ_pos.ne'] at hmul
    linarith
  have hnot_pos : ¬ ConcaveOn ℝ (posDesignSet (Fin 2) 1) (gammaForm C κ 1 u) :=
    mt (concaveOn_designPolytope_of_concaveOn_posDesignSet le_rfl
      (continuousOn_gammaForm hC hκ_pos le_rfl u)) hnot_poly
  exact ⟨hpos_W, hnot_pos, hnot_poly⟩

end ThresholdSharpness

end Papers.arxiv_2103_02989
