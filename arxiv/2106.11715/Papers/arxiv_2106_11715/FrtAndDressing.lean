/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baseilhac, "Freidel-Maillet type
   presentations of $U_q(sl_2)$", arXiv:2106.11715, https://arxiv.org/abs/2106.11715, DOI:
   https://doi.org/10.1016/j.nuclphysb.2022.115682. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.UqGl2.FrtQuot
public import PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.Hopf

import Mathlib.Tactic

/-!
# FRT Presentation of $U_q(\mathfrak{gl}_2)$ and Abstract Freidel--Maillet Dressing

This module formalizes Subsection 3.1 and the abstract matrix-dressing
framework of Subsection 3.2 of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 768--1025) under standard Lean axioms.

## Main declarations

* `permMatrix_mulVec_swap`, `rMatrix_entries`, `rMatrix_inv_eq_rMatrixInv`,
  `rMatrix_sub_perm_inv_perm`, `permMatrix_mul_rMatrix_mul_permMatrix`,
  `rMatrix_transpose_eq_rMatrix21`, `rMatrix21_inv_eq`, `heckeU_relations`: $R$-matrix,
  permutation, and Hecke identities.
* `frt_iso_uqGl2`, `frt_rMatrix21Inv_rtt`, `uqGl2_rMatrix21Inv_rtt`, `frtPsiLPlusInv`,
  `frtPsiLMinusInv`, `comul_mapMatrix_frtPsiLPlus`, `comul_mapMatrix_frtPsiLMinus`,
  `qDet1_mem_center`, `qDet2_mem_center`, `lPlusQuot`, `lMinusQuot`, `isRTTPair_lPlusQuot`,
  `isRTTPair_lMinusQuot`, `isRTTPair_lPlusQuot_lMinusQuot`: FRT relations, inverse
  $\mathcal{L}$-operators, Hopf rules, quantum determinants, and $U'_q(\mathfrak{sl}_2)$
  quotient Lax matrices.
* `rZero`, `rZeroInv`, `IsFreidelMailletPair`, `IsScalarFreidelMailletPair`,
  `isScalarFreidelMailletPair_blockMatrix_iff`, `IsFreidelMailletPair.dress`,
  `IsFreidelMailletPair.coact_dress`, `IsFreidelMailletPair.conj`,
  `IsFreidelMailletPair.conj_diag`, `isFreidelMailletPair_lowerTriangular`: diagonal matrix
  $R^{(0)}$, Freidel--Maillet predicates, Sklyanin-style dressing, tensor coaction dressing,
  diagonal gauge conjugation, and elementary $K^{0,\alpha}$ solution.

## Source correspondence

Corresponds to `main.tex`:

* `\label{sec31}` (`\label{Rgl}`,
  `\label{frt1}`--`\label{frt4}`):
  `permMatrix_mulVec_swap`, `rMatrix_entries`, `rMatrix_inv_eq_rMatrixInv`,
  `rMatrix_inv_eq_rMatrix_inv`, `rMatrix_sub_perm_inv_perm`,
  `permMatrix_mul_rMatrix_mul_permMatrix`, `rMatrix_transpose_eq_rMatrix21`, `rMatrix21_inv_eq`,
  `heckeU_relations`, `lMat_diag_mul`, `frtPsi_diag_mul`, `frt_iso_uqGl2`,
  `frt_rMatrix21Inv_rtt`, `uqGl2_rMatrix21Inv_rtt`, `frtPsiLPlusInv`, `frtPsiLMinusInv`,
  `isRTTPair_rMatrix21_frtPsiLPlusInv`, `isRTTPair_rMatrix21_frtPsiLMinusInv`,
  `isRTTPair_rMatrix21_frtPsiLMinusInv_frtPsiLPlusInv`, `comul_mapMatrix_frtPsiLPlus`,
  `comul_mapMatrix_frtPsiLMinus`, `counit_mapMatrix_frtPsiLPlus`, `counit_mapMatrix_frtPsiLMinus`,
  `antipode_mapMatrix_frtPsiLPlus`, `antipode_mapMatrix_frtPsiLMinus`, `qDet1_mem_center`,
  `qDet2_mem_center`, `lPlusQuot`, `lMinusQuot`, `isRTTPair_lPlusQuot`, `isRTTPair_lMinusQuot`,
  `isRTTPair_lPlusQuot_lMinusQuot`.
* `\label{R0}`, `\label{RKinit}`--`\label{comKL}`,
  `\label{lemRKR0K}` (abstract dressing mechanism): `rZero`, `rZeroInv`, `IsFreidelMailletPair`,
  `IsScalarFreidelMailletPair`, `IsFreidelMailletPair.dress`, `IsFreidelMailletPair.coact_dress`,
  `IsFreidelMailletPair.conj_diag`, `isFreidelMailletPair_lowerTriangular`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma toRingHom_mapMatrix {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Semiring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (M : Matrix (Fin 2) (Fin 2) A) :
    φ.toRingHom.mapMatrix M = φ.mapMatrix M := rfl

section FRTPresentation

variable {𝕜 : Type*} [Field 𝕜]

/-! ### 1. $R$-matrix, permutation, and Hecke identities -/

/-- `UqGl2.permMatrix` acts on elementary tensor vectors `v₁ ⊗ v₂` by swapping the factors. -/
theorem permMatrix_mulVec_swap (v₁ v₂ : Fin 2 → 𝕜) :
    (UqGl2.permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) *ᵥ
        (fun p : Fin 2 × Fin 2 ↦ v₁ p.1 * v₂ p.2) =
      fun p : Fin 2 × Fin 2 ↦ v₂ p.1 * v₁ p.2 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Explicit entries of `UqGl2.rMatrix q` on basis pairs of `Fin 2 × Fin 2`. -/
theorem rMatrix_entries (q : 𝕜) :
    UqGl2.rMatrix q (0, 0) (0, 0) = q ∧ UqGl2.rMatrix q (0, 1) (0, 1) = 1 ∧
    UqGl2.rMatrix q (0, 1) (1, 0) = q - q⁻¹ ∧ UqGl2.rMatrix q (1, 0) (1, 0) = 1 ∧
    UqGl2.rMatrix q (1, 1) (1, 1) = q ∧
    (∀ p r : Fin 2 × Fin 2, p ≠ r → ¬(p = (0, 1) ∧ r = (1, 0)) → UqGl2.rMatrix q p r = 0) :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun _ _ hpr h01 ↦ by simp [hpr, h01]⟩

/-- When `q ≠ 0`, the matrix inverse of `UqGl2.rMatrix q` equals `UqGl2.rMatrixInv q`. -/
theorem rMatrix_inv_eq_rMatrixInv {q : 𝕜} (hq : q ≠ 0) :
    (UqGl2.rMatrix q)⁻¹ = UqGl2.rMatrixInv q :=
  Matrix.inv_eq_right_inv (UqGl2.rMatrix_mul_rMatrixInv q hq)

/-- When `q ≠ 0`, inverting `q` in `UqGl2.rMatrix` gives `(UqGl2.rMatrix q)⁻¹ = R(q⁻¹)`. -/
theorem rMatrix_inv_eq_rMatrix_inv {q : 𝕜} (hq : q ≠ 0) :
    (UqGl2.rMatrix q)⁻¹ = UqGl2.rMatrix q⁻¹ := by
  rw [rMatrix_inv_eq_rMatrixInv hq, UqGl2.rMatrixInv_def]

/-- Hecke skein relation $R - P R^{-1} P = (q - q^{-1}) P$ when `q ≠ 0`. -/
theorem rMatrix_sub_perm_inv_perm {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.rMatrix q - UqGl2.permMatrix * (UqGl2.rMatrix q)⁻¹ * UqGl2.permMatrix =
      (q - q⁻¹) • UqGl2.permMatrix := by
  rw [rMatrix_inv_eq_rMatrixInv hq]; exact UqGl2.rMatrix_sub_swap_inv q

/-- Conjugation by `UqGl2.permMatrix` yields the leg-swapped $R$-matrix: $P R P = R_{21}$. -/
theorem permMatrix_mul_rMatrix_mul_permMatrix (q : 𝕜) :
    UqGl2.permMatrix * UqGl2.rMatrix q * UqGl2.permMatrix = UqGl2.rMatrix21 q := by
  rw [← UqGl2.swapLeg_eq_permMatrix_mul, UqGl2.rMatrix21_def]

/-- Partial-transpose symmetry of the quantum $R$-matrix: $R^{t_1 t_2} = R_{21}$. -/
theorem rMatrix_transpose_eq_rMatrix21 (q : 𝕜) : (UqGl2.rMatrix q)ᵀ = UqGl2.rMatrix21 q := by
  ext p r; fin_cases p <;> fin_cases r <;> simp

/-- When `q ≠ 0`, the matrix inverse of $R_{21}$ equals $P R^{-1} P$. -/
theorem rMatrix21_inv_eq {q : 𝕜} (hq : q ≠ 0) :
    (UqGl2.rMatrix21 q)⁻¹ = UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← permMatrix_mul_rMatrix_mul_permMatrix q, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc UqGl2.permMatrix (UqGl2.permMatrix * _),
    ← Matrix.mul_assoc UqGl2.permMatrix UqGl2.permMatrix, UqGl2.permMatrix_mul_self,
    Matrix.one_mul, ← Matrix.mul_assoc (UqGl2.rMatrix q), UqGl2.rMatrix_mul_rMatrixInv q hq,
    Matrix.one_mul, UqGl2.permMatrix_mul_self]

/-- The Hecke generator $U = P R - q I$ satisfies $U_{12} U_{23} U_{12} = U_{12}$ and
$U^2 = -(q + q^{-1}) U$ when `q ≠ 0`. -/
theorem heckeU_relations {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.heckeU q = UqGl2.permMatrix * UqGl2.rMatrix q - q • 1 ∧
    UqGl2.embed12 (UqGl2.heckeU q) * UqGl2.embed23Pair (UqGl2.heckeU q) *
      UqGl2.embed12 (UqGl2.heckeU q) = UqGl2.embed12 (UqGl2.heckeU q) ∧
    UqGl2.heckeU q * UqGl2.heckeU q = -(q + q⁻¹) • UqGl2.heckeU q :=
  ⟨UqGl2.heckeU_def q, UqGl2.heckeU_braid q hq, UqGl2.heckeU_sq q hq⟩

/-! ### 2. FRT presentation, inverse $\mathcal{L}$-operators, and Hopf rules -/

/-- Diagonal invertibility of the FRT generators $\mathcal{L}^\pm_{ii}$ in `UqGl2.Frt 𝕜 q`. -/
theorem lMat_diag_mul (q : 𝕜) (i : Fin 2) :
    UqGl2.lPlusMat q i i * UqGl2.lMinusMat q i i = 1 ∧
      UqGl2.lMinusMat q i i * UqGl2.lPlusMat q i i = 1 := by fin_cases i <;> simp

/-- Diagonal invertibility $\mathcal{L}^+_{ii} \mathcal{L}^-_{ii} =
\mathcal{L}^-_{ii} \mathcal{L}^+_{ii} = 1$ for `UqGl2.frtPsiLPlus` and `UqGl2.frtPsiLMinus`. -/
theorem frtPsi_diag_mul (q : 𝕜) (i : Fin 2) :
    UqGl2.frtPsiLPlus q i i * UqGl2.frtPsiLMinus q i i = 1 ∧
      UqGl2.frtPsiLMinus q i i * UqGl2.frtPsiLPlus q i i = 1 := by fin_cases i <;> simp

/-- The FRT Hopf isomorphism `UqGl2.frtBialgEquivUqGl2` identifies the generating FRT matrices
with `UqGl2.frtPsiLPlus` and `UqGl2.frtPsiLMinus` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem frt_iso_uqGl2 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    let e := UqGl2.frtBialgEquivUqGl2 hq hqd
    e.toAlgEquiv.toAlgHom.mapMatrix (UqGl2.lPlusMat q) = UqGl2.frtPsiLPlus q ∧
      e.toAlgEquiv.toAlgHom.mapMatrix (UqGl2.lMinusMat q) = UqGl2.frtPsiLMinus q := by
  dsimp only
  have hmap : ∀ M : Matrix (Fin 2) (Fin 2) (UqGl2.Frt 𝕜 q),
      (UqGl2.frtBialgEquivUqGl2 hq hqd).toAlgEquiv.toAlgHom.mapMatrix M =
        (UqGl2.frtToUqGl2 q).mapMatrix M := fun M ↦ by
    ext i j; exact UqGl2.frtBialgEquivUqGl2_apply hq hqd (M i j)
  rw [hmap, hmap, UqGl2.frtToUqGl2_mapMatrix_lPlusMat, UqGl2.frtToUqGl2_mapMatrix_lMinusMat]
  exact ⟨rfl, rfl⟩

/-- Swapped-inverse RTT relation for $(\mathcal{L}^+, \mathcal{L}^+)$ in `UqGl2.Frt 𝕜 q`. -/
theorem isRTTPair_rMatrix21Inv_lPlusMat {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (UqGl2.lPlusMat q) (UqGl2.lPlusMat q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq UqGl2.isRTTPair_lPlusMat

/-- Swapped-inverse RTT relation for $(\mathcal{L}^-, \mathcal{L}^-)$ in `UqGl2.Frt 𝕜 q`. -/
theorem isRTTPair_rMatrix21Inv_lMinusMat {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (UqGl2.lMinusMat q) (UqGl2.lMinusMat q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq UqGl2.isRTTPair_lMinusMat

/-- Swapped-inverse RTT relation for $(\Psi(\mathcal{L}^+), \Psi(\mathcal{L}^+))$ in
`UqGl2 𝕜 q`. -/
theorem isRTTPair_rMatrix21Inv_frtPsiLPlus {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (UqGl2.frtPsiLPlus q) (UqGl2.frtPsiLPlus q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (UqGl2.isRTTPair_frtPsiLPlus q)

/-- Swapped-inverse RTT relation for $(\Psi(\mathcal{L}^-), \Psi(\mathcal{L}^-))$ in
`UqGl2 𝕜 q`. -/
theorem isRTTPair_rMatrix21Inv_frtPsiLMinus {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (UqGl2.frtPsiLMinus q) (UqGl2.frtPsiLMinus q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (UqGl2.isRTTPair_frtPsiLMinus q)

/-- All three swapped-inverse RTT relations for $(R_{21})^{-1}$ in `UqGl2.Frt 𝕜 q`. -/
theorem frt_rMatrix21Inv_rtt {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.lPlusMat q) (UqGl2.lPlusMat q) ∧
      UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.lMinusMat q) (UqGl2.lMinusMat q) ∧
      UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.lMinusMat q) (UqGl2.lPlusMat q) := by
  rw [rMatrix21_inv_eq hq]
  exact ⟨isRTTPair_rMatrix21Inv_lPlusMat hq, isRTTPair_rMatrix21Inv_lMinusMat hq,
    UqGl2.isRTTPair_rMatrix21Inv_lMinusMat_lPlusMat hq⟩

/-- All three swapped-inverse RTT relations for $(R_{21})^{-1}$ in `UqGl2 𝕜 q`. -/
theorem uqGl2_rMatrix21Inv_rtt {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.frtPsiLPlus q) (UqGl2.frtPsiLPlus q) ∧
      UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.frtPsiLMinus q) (UqGl2.frtPsiLMinus q) ∧
      UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)⁻¹)
        (UqGl2.frtPsiLMinus q) (UqGl2.frtPsiLPlus q) := by
  rw [rMatrix21_inv_eq hq]
  exact ⟨isRTTPair_rMatrix21Inv_frtPsiLPlus hq, isRTTPair_rMatrix21Inv_frtPsiLMinus hq,
    UqGl2.isRTTPair_rMatrix21Inv_frtPsiLMinus_frtPsiLPlus hq⟩

/-- Explicit inverse $(\mathcal{L}^+)^{-1} \in M_2(U_q(\mathfrak{gl}_2))$. -/
def frtPsiLPlusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  UqGl2.triUpperMat (UqGl2.k₁Inv q) (-(q - q⁻¹) • (UqGl2.f q * UqGl2.k₂Inv q)) (UqGl2.k₂Inv q)

theorem frtPsiLPlusInv_def (q : 𝕜) : frtPsiLPlusInv q = UqGl2.triUpperMat (UqGl2.k₁Inv q)
    (-(q - q⁻¹) • (UqGl2.f q * UqGl2.k₂Inv q)) (UqGl2.k₂Inv q) := rfl
@[simp] theorem frtPsiLPlusInv_00 (q : 𝕜) : frtPsiLPlusInv q 0 0 = UqGl2.k₁Inv q := rfl
@[simp] theorem frtPsiLPlusInv_01 (q : 𝕜) :
    frtPsiLPlusInv q 0 1 = -(q - q⁻¹) • (UqGl2.f q * UqGl2.k₂Inv q) := rfl
@[simp] theorem frtPsiLPlusInv_10 (q : 𝕜) : frtPsiLPlusInv q 1 0 = 0 := rfl
@[simp] theorem frtPsiLPlusInv_11 (q : 𝕜) : frtPsiLPlusInv q 1 1 = UqGl2.k₂Inv q := rfl

/-- Explicit inverse $(\mathcal{L}^-)^{-1} \in M_2(U_q(\mathfrak{gl}_2))$. -/
def frtPsiLMinusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  UqGl2.triLowerMat (UqGl2.k₁ q) ((q - q⁻¹) • (UqGl2.k₂ q * UqGl2.e q)) (UqGl2.k₂ q)

theorem frtPsiLMinusInv_def (q : 𝕜) : frtPsiLMinusInv q = UqGl2.triLowerMat (UqGl2.k₁ q)
    ((q - q⁻¹) • (UqGl2.k₂ q * UqGl2.e q)) (UqGl2.k₂ q) := rfl
@[simp] theorem frtPsiLMinusInv_00 (q : 𝕜) : frtPsiLMinusInv q 0 0 = UqGl2.k₁ q := rfl
@[simp] theorem frtPsiLMinusInv_01 (q : 𝕜) : frtPsiLMinusInv q 0 1 = 0 := rfl
@[simp] theorem frtPsiLMinusInv_10 (q : 𝕜) :
    frtPsiLMinusInv q 1 0 = (q - q⁻¹) • (UqGl2.k₂ q * UqGl2.e q) := rfl
@[simp] theorem frtPsiLMinusInv_11 (q : 𝕜) : frtPsiLMinusInv q 1 1 = UqGl2.k₂ q := rfl

private lemma frtPsiLPlusInv_eq_mapMatrix (q : 𝕜) :
    (UqGl2.frtToUqGl2 q).mapMatrix (UqGl2.lPlusMatInv q) = frtPsiLPlusInv q :=
  UqGl2.frtToUqGl2_mapMatrix_lPlusMatInv q

private lemma frtPsiLMinusInv_eq_mapMatrix (q : 𝕜) :
    (UqGl2.frtToUqGl2 q).mapMatrix (UqGl2.lMinusMatInv q) = frtPsiLMinusInv q :=
  UqGl2.frtToUqGl2_mapMatrix_lMinusMatInv q

/-- Right and left inverse identities for `UqGl2.frtPsiLPlus q` and `frtPsiLPlusInv q`. -/
theorem frtPsiLPlus_mul_inv (q : 𝕜) :
    UqGl2.frtPsiLPlus q * frtPsiLPlusInv q = 1 ∧ frtPsiLPlusInv q * UqGl2.frtPsiLPlus q = 1 := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lPlusMat q, ← frtPsiLPlusInv_eq_mapMatrix q]
  exact ⟨by rw [← map_mul, UqGl2.lPlusMat_mul_lPlusMatInv, map_one],
    by rw [← map_mul, UqGl2.lPlusMatInv_mul_lPlusMat, map_one]⟩

/-- Right and left inverse identities for `UqGl2.frtPsiLMinus q` and `frtPsiLMinusInv q`. -/
theorem frtPsiLMinus_mul_inv (q : 𝕜) :
    UqGl2.frtPsiLMinus q * frtPsiLMinusInv q = 1 ∧
      frtPsiLMinusInv q * UqGl2.frtPsiLMinus q = 1 := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lMinusMat q, ← frtPsiLMinusInv_eq_mapMatrix q]
  exact ⟨by rw [← map_mul, UqGl2.lMinusMat_mul_lMinusMatInv, map_one],
    by rw [← map_mul, UqGl2.lMinusMatInv_mul_lMinusMat, map_one]⟩

private lemma mapMatrix_rMatrix21_frtToUqGl2 (q : 𝕜) :
    (UqGl2.frtToUqGl2 q).toRingHom.mapMatrix
        ((algebraMap 𝕜 (UqGl2.Frt 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q)) =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q) := by
  ext p r; exact (UqGl2.frtToUqGl2 q).commutes (UqGl2.rMatrix21 q p r)

/-- Inverse RTT relation for `(frtPsiLPlusInv q, frtPsiLPlusInv q)` in `UqGl2 𝕜 q`. -/
theorem isRTTPair_rMatrix21_frtPsiLPlusInv (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q))
      (frtPsiLPlusInv q) (frtPsiLPlusInv q) := by
  have h := (UqGl2.isRTTPair_rMatrix21_lPlusMatInv q).map (UqGl2.frtToUqGl2 q).toRingHom
  rwa [mapMatrix_rMatrix21_frtToUqGl2, toRingHom_mapMatrix, frtPsiLPlusInv_eq_mapMatrix] at h

/-- Inverse RTT relation for `(frtPsiLMinusInv q, frtPsiLMinusInv q)` in `UqGl2 𝕜 q`. -/
theorem isRTTPair_rMatrix21_frtPsiLMinusInv (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q))
      (frtPsiLMinusInv q) (frtPsiLMinusInv q) := by
  have h := (UqGl2.isRTTPair_rMatrix21_lMinusMatInv q).map (UqGl2.frtToUqGl2 q).toRingHom
  rwa [mapMatrix_rMatrix21_frtToUqGl2, toRingHom_mapMatrix, frtPsiLMinusInv_eq_mapMatrix] at h

/-- Mixed inverse RTT relation for `(frtPsiLMinusInv q, frtPsiLPlusInv q)` in `UqGl2 𝕜 q`. -/
theorem isRTTPair_rMatrix21_frtPsiLMinusInv_frtPsiLPlusInv (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix21 q))
      (frtPsiLMinusInv q) (frtPsiLPlusInv q) := by
  have h := (UqGl2.isRTTPair_rMatrix21_lMinusMatInv_lPlusMatInv q).map
    (UqGl2.frtToUqGl2 q).toRingHom
  rwa [mapMatrix_rMatrix21_frtToUqGl2, toRingHom_mapMatrix, toRingHom_mapMatrix,
    frtPsiLMinusInv_eq_mapMatrix, frtPsiLPlusInv_eq_mapMatrix] at h

private lemma comul_bialgHom_mapMatrix {A B : Type*} [Ring A] [Bialgebra 𝕜 A]
    [Ring B] [Bialgebra 𝕜 B] (f : A →ₐc[𝕜] B) (M : Matrix (Fin 2) (Fin 2) A)
    (hM : (Bialgebra.comulAlgHom 𝕜 A).mapMatrix M = UqGl2.matMulTensor12 M M) :
    (Bialgebra.comulAlgHom 𝕜 B).mapMatrix (f.toAlgHom.mapMatrix M) =
      UqGl2.matMulTensor12 (f.toAlgHom.mapMatrix M) (f.toAlgHom.mapMatrix M) := by
  ext i j
  have hc : Bialgebra.comulAlgHom 𝕜 B (f.toAlgHom (M i j)) =
      Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (Bialgebra.comulAlgHom 𝕜 A (M i j)) :=
    (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) (M i j)).symm
  have hmat := congrFun (congrFun hM i) j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at hmat ⊢
  rw [hc, hmat]; simp [UqGl2.matMulTensor12_apply, Fin.sum_univ_two]

private lemma antipode_frtToUqGl2_mapMatrix (q : 𝕜)
    (M N : Matrix (Fin 2) (Fin 2) (UqGl2.Frt 𝕜 q))
    (hM : (HopfAlgebra.antipode 𝕜).mapMatrix M = N) :
    (HopfAlgebra.antipode 𝕜).mapMatrix ((UqGl2.frtToUqGl2 q).mapMatrix M) =
      (UqGl2.frtToUqGl2 q).mapMatrix N := by
  ext i j
  have hmat := congrFun (congrFun hM i) j
  simp only [LinearMap.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply] at hmat ⊢
  rw [← UqGl2.frtToUqGl2_antipode, hmat]

/-- Matrix coproduct identity $\Delta(\mathcal{L}^+) = \mathcal{L}^+_{[1]} \mathcal{L}^+_{[2]}$
in `UqGl2 𝕜 q`. -/
theorem comul_mapMatrix_frtPsiLPlus (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.frtPsiLPlus q) =
      UqGl2.matMulTensor12 (UqGl2.frtPsiLPlus q) (UqGl2.frtPsiLPlus q) := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lPlusMat q]
  exact comul_bialgHom_mapMatrix (UqGl2.frtToUqGl2BialgHom q) (UqGl2.lPlusMat q)
    (UqGl2.comul_mapMatrix_lPlusMat q)

/-- Matrix coproduct identity $\Delta(\mathcal{L}^-) = \mathcal{L}^-_{[1]} \mathcal{L}^-_{[2]}$
in `UqGl2 𝕜 q`. -/
theorem comul_mapMatrix_frtPsiLMinus (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.frtPsiLMinus q) =
      UqGl2.matMulTensor12 (UqGl2.frtPsiLMinus q) (UqGl2.frtPsiLMinus q) := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lMinusMat q]
  exact comul_bialgHom_mapMatrix (UqGl2.frtToUqGl2BialgHom q) (UqGl2.lMinusMat q)
    (UqGl2.comul_mapMatrix_lMinusMat q)

/-- Matrix counit identity $\varepsilon(\mathcal{L}^+) = I_2$ in `UqGl2 𝕜 q`. -/
theorem counit_mapMatrix_frtPsiLPlus (q : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.frtPsiLPlus q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix counit identity $\varepsilon(\mathcal{L}^-) = I_2$ in `UqGl2 𝕜 q`. -/
theorem counit_mapMatrix_frtPsiLMinus (q : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.frtPsiLMinus q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix antipode identity $S(\mathcal{L}^+) = (\mathcal{L}^+)^{-1}$ in `UqGl2 𝕜 q`. -/
theorem antipode_mapMatrix_frtPsiLPlus (q : 𝕜) :
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLPlus q) = frtPsiLPlusInv q := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lPlusMat q, ← frtPsiLPlusInv_eq_mapMatrix q]
  exact antipode_frtToUqGl2_mapMatrix q _ _ (UqGl2.antipode_mapMatrix_lPlusMat q)

/-- Matrix antipode identity $S(\mathcal{L}^-) = (\mathcal{L}^-)^{-1}$ in `UqGl2 𝕜 q`. -/
theorem antipode_mapMatrix_frtPsiLMinus (q : 𝕜) :
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLMinus q) = frtPsiLMinusInv q := by
  rw [← UqGl2.frtToUqGl2_mapMatrix_lMinusMat q, ← frtPsiLMinusInv_eq_mapMatrix q]
  exact antipode_frtToUqGl2_mapMatrix q _ _ (UqGl2.antipode_mapMatrix_lMinusMat q)

/-- Antipode matrix-product identities $\mathcal{L}^\pm S(\mathcal{L}^\pm) =
S(\mathcal{L}^\pm) \mathcal{L}^\pm = I_2$ in `UqGl2.Frt 𝕜 q`. -/
theorem lMat_mul_antipode (q : 𝕜) :
    UqGl2.lPlusMat q * (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.lPlusMat q) = 1 ∧
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.lPlusMat q) * UqGl2.lPlusMat q = 1 ∧
    UqGl2.lMinusMat q * (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.lMinusMat q) = 1 ∧
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.lMinusMat q) * UqGl2.lMinusMat q = 1 := by
  rw [UqGl2.antipode_mapMatrix_lPlusMat, UqGl2.antipode_mapMatrix_lMinusMat]; simp

/-- Antipode matrix-product identities $\mathcal{L}^\pm S(\mathcal{L}^\pm) =
S(\mathcal{L}^\pm) \mathcal{L}^\pm = I_2$ in `UqGl2 𝕜 q`. -/
theorem frtPsi_mul_antipode (q : 𝕜) :
    UqGl2.frtPsiLPlus q * (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLPlus q) = 1 ∧
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLPlus q) * UqGl2.frtPsiLPlus q = 1 ∧
    UqGl2.frtPsiLMinus q * (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLMinus q) = 1 ∧
    (HopfAlgebra.antipode 𝕜).mapMatrix (UqGl2.frtPsiLMinus q) * UqGl2.frtPsiLMinus q = 1 := by
  rw [antipode_mapMatrix_frtPsiLPlus, antipode_mapMatrix_frtPsiLMinus]
  exact ⟨(frtPsiLPlus_mul_inv q).1, (frtPsiLPlus_mul_inv q).2,
    (frtPsiLMinus_mul_inv q).1, (frtPsiLMinus_mul_inv q).2⟩

/-! ### 3. Quantum determinants and the $U'_q(\mathfrak{sl}_2)$ FRT quotient -/

/-- The first quantum determinant `UqGl2.qDet1 q` lies in the center of `UqGl2 𝕜 q`. -/
theorem qDet1_mem_center (q : 𝕜) : UqGl2.qDet1 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) := by
  rw [UqGl2.qDet1_eq_omega1]; exact Subalgebra.smul_mem _ UqGl2.omega1_mem_center _

/-- The second quantum determinant `UqGl2.qDet2 q` lies in the center of `UqGl2 𝕜 q` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem qDet2_mem_center {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    UqGl2.qDet2 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) := by
  rw [UqGl2.qDet2_eq_omega2 hq hqd]; exact Subalgebra.smul_mem _ UqGl2.omega2_mem_center _

/-- Positive Lax matrix $\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)} \in
M_2(U'_q(\mathfrak{sl}_2))$. -/
def lPlusQuot (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2.UqGl2Quot 𝕜 q) :=
  (UqGl2.quotMk q).mapMatrix (UqGl2.frtPsiLPlus q)

theorem lPlusQuot_def (q : 𝕜) :
    lPlusQuot q = (UqGl2.quotMk q).mapMatrix (UqGl2.frtPsiLPlus q) := rfl
@[simp] theorem lPlusQuot_00 (q : 𝕜) : lPlusQuot q 0 0 = UqGl2.quotMk q (UqGl2.k₁ q) := rfl
@[simp] theorem lPlusQuot_01 (q : 𝕜) :
    lPlusQuot q 0 1 = (q - q⁻¹) • (UqGl2.quotMk q (UqGl2.k₁ q) * UqGl2.quotMk q (UqGl2.f q)) := by
  simp [lPlusQuot_def]
@[simp] theorem lPlusQuot_10 (q : 𝕜) : lPlusQuot q 1 0 = 0 := by simp [lPlusQuot_def]
@[simp] theorem lPlusQuot_11 (q : 𝕜) : lPlusQuot q 1 1 = UqGl2.quotMk q (UqGl2.k₁Inv q) := by
  simp [lPlusQuot_def, UqGl2.quotMk_k₂_eq_k₁Inv q]

/-- Negative Lax matrix $\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)} \in
M_2(U'_q(\mathfrak{sl}_2))$. -/
def lMinusQuot (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2.UqGl2Quot 𝕜 q) :=
  (UqGl2.quotMk q).mapMatrix (UqGl2.frtPsiLMinus q)

theorem lMinusQuot_def (q : 𝕜) :
    lMinusQuot q = (UqGl2.quotMk q).mapMatrix (UqGl2.frtPsiLMinus q) := rfl
@[simp] theorem lMinusQuot_00 (q : 𝕜) : lMinusQuot q 0 0 = UqGl2.quotMk q (UqGl2.k₁Inv q) := rfl
@[simp] theorem lMinusQuot_01 (q : 𝕜) : lMinusQuot q 0 1 = 0 := by simp [lMinusQuot_def]
@[simp] theorem lMinusQuot_10 (q : 𝕜) :
    lMinusQuot q 1 0 =
      -(q - q⁻¹) • (UqGl2.quotMk q (UqGl2.e q) * UqGl2.quotMk q (UqGl2.k₁Inv q)) := by
  simp [lMinusQuot_def]
@[simp] theorem lMinusQuot_11 (q : 𝕜) : lMinusQuot q 1 1 = UqGl2.quotMk q (UqGl2.k₁ q) := by
  simp [lMinusQuot_def, UqGl2.quotMk_k₂Inv_eq_k₁ q]

/-- The central FRT quotient map sends `UqGl2.lPlusMat q` to `lPlusQuot q`. -/
theorem frtQuotToUqGl2Quot_mapMatrix_lPlusMat (q : 𝕜) :
    (UqGl2.frtQuotToUqGl2Quot q).mapMatrix ((UqGl2.frtQuotMk q).mapMatrix (UqGl2.lPlusMat q)) =
      lPlusQuot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [UqGl2.lPlusMat_def, UqGl2.quotMk_k₂_eq_k₁Inv q]

/-- The central FRT quotient map sends `UqGl2.lMinusMat q` to `lMinusQuot q`. -/
theorem frtQuotToUqGl2Quot_mapMatrix_lMinusMat (q : 𝕜) :
    (UqGl2.frtQuotToUqGl2Quot q).mapMatrix ((UqGl2.frtQuotMk q).mapMatrix (UqGl2.lMinusMat q)) =
      lMinusQuot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [UqGl2.lMinusMat_def, UqGl2.quotMk_k₂Inv_eq_k₁ q]

/-- Diagonal determinant condition $\mathcal{L}^+_{11} \mathcal{L}^+_{22} = 1$ in
`UqGl2.UqGl2Quot 𝕜 q`. -/
theorem lPlusQuot_det_diag (q : 𝕜) : lPlusQuot q 0 0 * lPlusQuot q 1 1 = 1 := by simp [← map_mul]

/-- Diagonal determinant condition $\mathcal{L}^-_{11} \mathcal{L}^-_{22} = 1$ in
`UqGl2.UqGl2Quot 𝕜 q`. -/
theorem lMinusQuot_det_diag (q : 𝕜) : lMinusQuot q 0 0 * lMinusQuot q 1 1 = 1 := by simp [← map_mul]

private lemma mapMatrix_quotMk_rMatrix (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (q : 𝕜) :
    (UqGl2.quotMk q).toRingHom.mapMatrix ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix M) =
      (algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix M := by
  ext p r; exact (UqGl2.quotMk q).commutes (M p r)

/-- RTT relation for `(lPlusQuot q, lPlusQuot q)` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem isRTTPair_lPlusQuot (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      (lPlusQuot q) (lPlusQuot q) := by
  have h := (UqGl2.isRTTPair_frtPsiLPlus q).map (UqGl2.quotMk q).toRingHom
  rwa [mapMatrix_quotMk_rMatrix, toRingHom_mapMatrix, ← lPlusQuot_def] at h

/-- RTT relation for `(lMinusQuot q, lMinusQuot q)` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem isRTTPair_lMinusQuot (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      (lMinusQuot q) (lMinusQuot q) := by
  have h := (UqGl2.isRTTPair_frtPsiLMinus q).map (UqGl2.quotMk q).toRingHom
  rwa [mapMatrix_quotMk_rMatrix, toRingHom_mapMatrix, ← lMinusQuot_def] at h

/-- Mixed RTT relation for `(lPlusQuot q, lMinusQuot q)` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem isRTTPair_lPlusQuot_lMinusQuot (q : 𝕜) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      (lPlusQuot q) (lMinusQuot q) := by
  have h := (UqGl2.isRTTPair_frtPsiLPlus_frtPsiLMinus q).map (UqGl2.quotMk q).toRingHom
  rwa [mapMatrix_quotMk_rMatrix, toRingHom_mapMatrix, toRingHom_mapMatrix,
    ← lPlusQuot_def, ← lMinusQuot_def] at h

/-- Swapped-inverse RTT relation for `(lPlusQuot q, lPlusQuot q)` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_lPlusQuot {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (lPlusQuot q) (lPlusQuot q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (isRTTPair_lPlusQuot q)

/-- Swapped-inverse RTT relation for `(lMinusQuot q, lMinusQuot q)` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_lMinusQuot {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (lMinusQuot q) (lMinusQuot q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (isRTTPair_lMinusQuot q)

/-- Mixed swapped-inverse RTT relation for `(lMinusQuot q, lPlusQuot q)` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_lMinusQuot_lPlusQuot {q : 𝕜} (hq : q ≠ 0) :
    UqGl2.IsRTTPair ((algebraMap 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix
        (UqGl2.permMatrix * UqGl2.rMatrixInv q * UqGl2.permMatrix))
      (lMinusQuot q) (lPlusQuot q) :=
  UqGl2.isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (isRTTPair_lPlusQuot_lMinusQuot q)

/-- Matrix coproduct identity for `lPlusQuot q` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem comul_mapMatrix_lPlusQuot (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (lPlusQuot q) =
      UqGl2.matMulTensor12 (lPlusQuot q) (lPlusQuot q) := by
  rw [lPlusQuot_def]
  exact comul_bialgHom_mapMatrix (UqGl2.quotMkBialgHom q) (UqGl2.frtPsiLPlus q)
    (comul_mapMatrix_frtPsiLPlus q)

/-- Matrix coproduct identity for `lMinusQuot q` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem comul_mapMatrix_lMinusQuot (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (lMinusQuot q) =
      UqGl2.matMulTensor12 (lMinusQuot q) (lMinusQuot q) := by
  rw [lMinusQuot_def]
  exact comul_bialgHom_mapMatrix (UqGl2.quotMkBialgHom q) (UqGl2.frtPsiLMinus q)
    (comul_mapMatrix_frtPsiLMinus q)

/-- Matrix counit identity for `lPlusQuot q` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem counit_mapMatrix_lPlusQuot (q : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (lPlusQuot q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix counit identity for `lMinusQuot q` in `UqGl2.UqGl2Quot 𝕜 q`. -/
theorem counit_mapMatrix_lMinusQuot (q : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2.UqGl2Quot 𝕜 q)).mapMatrix (lMinusQuot q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end FRTPresentation

section FreidelMailletCalculus

section RZeroMatrix

variable {𝕜 : Type*} [Field 𝕜]

/-- Diagonal Freidel--Maillet $R$-matrix $R^{(0)} = \mathrm{diag}(1, q^{-1}, q^{-1}, 1)$. -/
def rZero (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦ if p = r then (if p.1 = p.2 then 1 else q⁻¹) else 0
theorem rZero_def (q : 𝕜) :
    rZero q = Matrix.of fun p r ↦ if p = r then (if p.1 = p.2 then 1 else q⁻¹) else 0 := rfl
@[simp] theorem rZero_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    rZero q p r = if p = r then (if p.1 = p.2 then 1 else q⁻¹) else 0 := rfl
/-- Inverse diagonal Freidel--Maillet matrix $(R^{(0)})^{-1} = \mathrm{diag}(1, q, q, 1)$. -/
def rZeroInv (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := rZero q⁻¹
theorem rZeroInv_def (q : 𝕜) : rZeroInv q = rZero q⁻¹ := rfl
@[simp] theorem rZeroInv_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    rZeroInv q p r = rZero q⁻¹ p r := rfl

/-- Right inverse relation $R^{(0)} (R^{(0)})^{-1} = I$ when $q \ne 0$. -/
theorem rZero_mul_rZeroInv (q : 𝕜) (hq : q ≠ 0) : rZero q * rZeroInv q = 1 := by
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp [hq]
/-- Left inverse relation $(R^{(0)})^{-1} R^{(0)} = I$ when $q \ne 0$. -/
theorem rZeroInv_mul_rZero (q : 𝕜) (hq : q ≠ 0) : rZeroInv q * rZero q = 1 := by
  ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp [hq]

end RZeroMatrix

/-- Abstract Freidel--Maillet relation $R K_1 R' K'_2 = K'_2 R' K_1 R$. -/
def IsFreidelMailletPair {A : Type*} [Semiring A]
    (R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (K K' : Matrix (Fin 2) (Fin 2) A) : Prop :=
  R * leg1 K * R' * leg2 K' = leg2 K' * R' * leg1 K * R
@[simp] theorem isFreidelMailletPair_iff {A : Type*} [Semiring A]
    (R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) (K K' : Matrix (Fin 2) (Fin 2) A) :
    IsFreidelMailletPair R R' K K' ↔ R * leg1 K * R' * leg2 K' = leg2 K' * R' * leg1 K * R :=
  Iff.rfl
/-- Scalar-representation Freidel--Maillet relation
$R_{12} K_{13} R'_{12} K'_{23} = K'_{23} R'_{12} K_{13} R_{12}$ on `Fin 2 × Fin 2 × ι`. -/
def IsScalarFreidelMailletPair {A ι : Type*} [Semiring A] [Fintype ι] [DecidableEq ι]
    (R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (K K' : Matrix (Fin 2 × ι) (Fin 2 × ι) A) : Prop :=
  embed12 R * embed13Mat K * embed12 R' * embed23Mat K' =
    embed23Mat K' * embed12 R' * embed13Mat K * embed12 R
@[simp] theorem isScalarFreidelMailletPair_iff {A ι : Type*} [Semiring A] [Fintype ι]
    [DecidableEq ι] (R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (K K' : Matrix (Fin 2 × ι) (Fin 2 × ι) A) :
    IsScalarFreidelMailletPair R R' K K' ↔
      embed12 R * embed13Mat K * embed12 R' * embed23Mat K' =
        embed23Mat K' * embed12 R' * embed13Mat K * embed12 R := Iff.rfl

/-- Functoriality of `IsFreidelMailletPair` under ring homomorphisms. -/
theorem IsFreidelMailletPair.map {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair R R' K K') :
    IsFreidelMailletPair (f.mapMatrix R) (f.mapMatrix R') (f.mapMatrix K) (f.mapMatrix K') := by
  have h1 : leg1 (f.mapMatrix K) = f.mapMatrix (leg1 K) := leg1_map K f (map_zero f)
  have h2 : leg2 (f.mapMatrix K') = f.mapMatrix (leg2 K') := leg2_map K' f (map_zero f)
  rw [isFreidelMailletPair_iff, h1, h2]
  simpa only [← f.mapMatrix.map_mul] using congrArg f.mapMatrix h
private def block4Flatten {A ι : Type*}
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Matrix ι ι A)) :
    Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A :=
  Matrix.of fun p q ↦ M (p.1, p.2.1) (q.1, q.2.1) p.2.2 q.2.2
private theorem block4Flatten_injective {A ι : Type*} :
    Function.Injective (block4Flatten : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Matrix ι ι A) →
      Matrix (Fin 2 × Fin 2 × ι) (Fin 2 × Fin 2 × ι) A) := fun _ _ h ↦ by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ a b; exact congrFun (congrFun h (i₁, i₂, a)) (j₁, j₂, b)
private theorem block4Flatten_mul {A ι : Type*} [Semiring A] [Fintype ι]
    (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Matrix ι ι A)) :
    block4Flatten (M * N) = block4Flatten M * block4Flatten N := by
  ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
  simp only [block4Flatten, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
/-- Equivalence between operator Freidel--Maillet relations in `Matrix ι ι A` and
three-leg scalar Freidel--Maillet relations on `Fin 2 × Fin 2 × ι`. -/
theorem isScalarFreidelMailletPair_blockMatrix_iff {A ι : Type*} [Semiring A]
    [Fintype ι] [DecidableEq ι] (R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (K K' : Matrix (Fin 2) (Fin 2) (Matrix ι ι A)) :
    IsFreidelMailletPair ((Matrix.scalar ι).mapMatrix R) ((Matrix.scalar ι).mapMatrix R')
        K K' ↔ IsScalarFreidelMailletPair R R' (blockMatrix K) (blockMatrix K') := by
  have hS : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A,
      block4Flatten (M.map (Matrix.scalar ι)) = embed12 M := fun M ↦ by
    ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases hab : a = b <;> simp [block4Flatten, hab]
  have h1 : ∀ L : Matrix (Fin 2) (Fin 2) (Matrix ι ι A),
      block4Flatten (leg1 L) = embed13Mat (blockMatrix L) := fun L ↦ by
    ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases h2 : i₂ = j₂ <;> simp [block4Flatten, h2]
  have h2 : ∀ L : Matrix (Fin 2) (Fin 2) (Matrix ι ι A),
      block4Flatten (leg2 L) = embed23Mat (blockMatrix L) := fun L ↦ by
    ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩; by_cases h1' : i₁ = j₁ <;> simp [block4Flatten, h1']
  rw [isFreidelMailletPair_iff, isScalarFreidelMailletPair_iff, ← block4Flatten_injective.eq_iff]
  simp only [block4Flatten_mul, RingHom.mapMatrix_apply, hS, h1, h2]


section Dressing

/-- Sklyanin-style dressing theorem for Freidel--Maillet pairs: if `(K0, K0')` is a
Freidel--Maillet pair for `(R, R')`, `(L, L')` and `(L0, L0')` are RTT pairs for `R`, the pairs
`(L0, L')` and `(L, L0')` cross-commute across `R'`, and `K0` commutes in `leg1` with `leg2 L0'`
and `leg2 L'` while `K0'` commutes in `leg2` with `leg1 L0` and `leg1 L`, then
`(L0 * K0 * L, L0' * K0' * L')` is a Freidel--Maillet pair for `(R, R')`. -/
theorem IsFreidelMailletPair.dress {A : Type*} [Semiring A]
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    {K0 K0' L0 L0' L L' : Matrix (Fin 2) (Fin 2) A}
    (hK : IsFreidelMailletPair R R' K0 K0') (hL : IsRTTPair R L L') (hL0 : IsRTTPair R L0 L0')
    (h01 : leg1 L0 * R' * leg2 L' = leg2 L' * R' * leg1 L0)
    (h10 : leg1 L * R' * leg2 L0' = leg2 L0' * R' * leg1 L)
    (hcomm : leg1 K0 * leg2 L0' = leg2 L0' * leg1 K0 ∧
      leg1 K0 * leg2 L' = leg2 L' * leg1 K0 ∧
      leg1 L0 * leg2 K0' = leg2 K0' * leg1 L0 ∧
      leg1 L * leg2 K0' = leg2 K0' * leg1 L) :
    IsFreidelMailletPair R R' (L0 * K0 * L) (L0' * K0' * L') := by
  rcases hcomm with ⟨hKL0', hKL', hL0K', hLK'⟩
  rw [isFreidelMailletPair_iff, leg1_mul, leg1_mul, leg2_mul, leg2_mul]
  rw [isFreidelMailletPair_iff] at hK; rw [isRTTPair_iff] at hL hL0
  calc
    R * (leg1 L0 * leg1 K0 * leg1 L) * R' * (leg2 L0' * leg2 K0' * leg2 L')
      = R * leg1 L0 * leg1 K0 * (leg1 L * R' * leg2 L0') * leg2 K0' * leg2 L' := by
        simp only [Matrix.mul_assoc]
    _ = R * leg1 L0 * (leg1 K0 * leg2 L0') * R' * (leg1 L * leg2 K0') * leg2 L' := by
        rw [h10]; simp only [Matrix.mul_assoc]
    _ = (R * leg1 L0 * leg2 L0') * leg1 K0 * R' * leg2 K0' * leg1 L * leg2 L' := by
        rw [hKL0', hLK']; simp only [Matrix.mul_assoc]
    _ = leg2 L0' * leg1 L0 * (R * leg1 K0 * R' * leg2 K0') * leg1 L * leg2 L' := by
        rw [hL0]; simp only [Matrix.mul_assoc]
    _ = leg2 L0' * (leg1 L0 * leg2 K0') * R' * leg1 K0 * (R * leg1 L * leg2 L') := by
        rw [hK]; simp only [Matrix.mul_assoc]
    _ = leg2 L0' * leg2 K0' * leg1 L0 * R' * (leg1 K0 * leg2 L') * leg1 L * R := by
        rw [hL0K', hL]; simp only [Matrix.mul_assoc]
    _ = leg2 L0' * leg2 K0' * (leg1 L0 * R' * leg2 L') * leg1 K0 * leg1 L * R := by
        rw [hKL']; simp only [Matrix.mul_assoc]
    _ = leg2 L0' * leg2 K0' * leg2 L' * R' * (leg1 L0 * leg1 K0 * leg1 L) * R := by
        rw [h01]; simp only [Matrix.mul_assoc]

private theorem includeLeft_mapMatrix_algebraMap {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).toRingHom.mapMatrix
        ((algebraMap 𝕜 A).mapMatrix M) =
      (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix M := by
  ext p q; exact (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).commutes (M p q)

private theorem includeRight_mapMatrix_algebraMap {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).toRingHom.mapMatrix
        ((algebraMap 𝕜 B).mapMatrix M) =
      (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix M := by
  ext p q; exact (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).commutes (M p q)

private theorem isRTTPair_tensorLeft {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {L L' : Matrix (Fin 2) (Fin 2) A}
    (hL : IsRTTPair ((algebraMap 𝕜 A).mapMatrix R) L L') :
    IsRTTPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R) (tensorLeft L) (tensorLeft L') := by
  have h := hL.map (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
  rw [includeLeft_mapMatrix_algebraMap] at h; exact h

private theorem isRTTPair_tensorRight {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {L L' : Matrix (Fin 2) (Fin 2) B}
    (hL : IsRTTPair ((algebraMap 𝕜 B).mapMatrix R) L L') :
    IsRTTPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R) (tensorRight L) (tensorRight L') := by
  have h := hL.map (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
  rw [includeRight_mapMatrix_algebraMap] at h; exact h

/-- Tensor-coaction dressing theorem for `QuantumGroup.UqGl2.matMulTensor212`: dressing a
Freidel--Maillet pair
`(K, K')` over `A` by RTT and cross-commuting pairs `(L0, L0')` and `(L, L')` over `B` produces
a Freidel--Maillet pair `(matMulTensor212 L0 K L, matMulTensor212 L0' K' L')` over `A ⊗[𝕜] B`.
-/
theorem IsFreidelMailletPair.coact_dress {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    {K K' : Matrix (Fin 2) (Fin 2) A} {L0 L0' L L' : Matrix (Fin 2) (Fin 2) B}
    (hK : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix R)
      ((algebraMap 𝕜 A).mapMatrix R') K K')
    (hL : IsRTTPair ((algebraMap 𝕜 B).mapMatrix R) L L')
    (hL0 : IsRTTPair ((algebraMap 𝕜 B).mapMatrix R) L0 L0')
    (h01 : leg1 L0 * (algebraMap 𝕜 B).mapMatrix R' * leg2 L' =
      leg2 L' * (algebraMap 𝕜 B).mapMatrix R' * leg1 L0)
    (h10 : leg1 L * (algebraMap 𝕜 B).mapMatrix R' * leg2 L0' =
      leg2 L0' * (algebraMap 𝕜 B).mapMatrix R' * leg1 L) :
    IsFreidelMailletPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R)
      ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R')
      (matMulTensor212 L0 K L) (matMulTensor212 L0' K' L') := by
  have hK' : IsFreidelMailletPair ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R)
      ((algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R') (tensorLeft K) (tensorLeft K') := by
    have h := hK.map (Algebra.TensorProduct.includeLeft : A →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
    rw [includeLeft_mapMatrix_algebraMap, includeLeft_mapMatrix_algebraMap] at h; exact h
  have hcross : ∀ X Y : Matrix (Fin 2) (Fin 2) B,
      leg1 X * (algebraMap 𝕜 B).mapMatrix R' * leg2 Y =
        leg2 Y * (algebraMap 𝕜 B).mapMatrix R' * leg1 X →
      leg1 (tensorRight X : Matrix _ _ (A ⊗[𝕜] B)) * (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R' *
        leg2 (tensorRight Y : Matrix _ _ (A ⊗[𝕜] B)) =
      leg2 (tensorRight Y : Matrix _ _ (A ⊗[𝕜] B)) * (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R' *
        leg1 (tensorRight X : Matrix _ _ (A ⊗[𝕜] B)) := fun X Y hXY ↦ by
    let incR := (Algebra.TensorProduct.includeRight : B →ₐ[𝕜] A ⊗[𝕜] B).toRingHom
    have h := congrArg incR.mapMatrix hXY
    simp only [map_mul] at h
    rw [show incR.mapMatrix (leg1 X) = leg1 (tensorRight X : Matrix _ _ (A ⊗[𝕜] B)) from by
        rw [RingHom.mapMatrix_apply, ← leg1_map X incR (map_zero incR)]; rfl,
      show incR.mapMatrix (leg2 Y) = leg2 (tensorRight Y : Matrix _ _ (A ⊗[𝕜] B)) from by
        rw [RingHom.mapMatrix_apply, ← leg2_map Y incR (map_zero incR)]; rfl,
      show incR.mapMatrix ((algebraMap 𝕜 B).mapMatrix R') =
        (algebraMap 𝕜 (A ⊗[𝕜] B)).mapMatrix R' from includeRight_mapMatrix_algebraMap R'] at h
    exact h
  rw [matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight,
    matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight]
  exact hK'.dress (isRTTPair_tensorRight hL) (isRTTPair_tensorRight hL0)
    (hcross L0 L' h01) (hcross L L0' h10)
    ⟨leg1_tensorLeft_comm_leg2_tensorRight K L0', leg1_tensorLeft_comm_leg2_tensorRight K L',
      leg1_tensorRight_comm_leg2_tensorLeft L0 K', leg1_tensorRight_comm_leg2_tensorLeft L K'⟩

end Dressing

section DiagonalConjugation

private theorem leg1_diagonal_mul_leg2_diagonal_comm_rZero_aux {𝕜 : Type*} [Field 𝕜]
    (d : Fin 2 → 𝕜) (q : 𝕜) :
    leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * rZero q =
      rZero q * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d)) := by
  ext p r
  have hD : leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) =
      Matrix.diagonal fun x : Fin 2 × Fin 2 ↦ d x.1 * d x.2 := by
    ext x y; rw [leg1_mul_leg2_apply, Matrix.diagonal_apply]; fin_cases x <;> fin_cases y <;> simp
  rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hpr : p = r
  · subst hpr; exact mul_comm _ _
  · simp [rZero_apply, hpr]

/-- Diagonal tensor conjugation commutes with `rZero`. -/
theorem leg1_diagonal_mul_leg2_diagonal_comm_rZero {𝕜 : Type*} [Field 𝕜]
    (d : Fin 2 → 𝕜) (q : 𝕜) :
    leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * rZero q =
      rZero q * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d)) :=
  leg1_diagonal_mul_leg2_diagonal_comm_rZero_aux d q

/-- Conjugation by an invertible $2 \times 2$ matrix whose entries commute pairwise and with `K`
and `K'`, and whose tensor square commutes with `R` and `R'`, preserves `IsFreidelMailletPair`. -/
theorem IsFreidelMailletPair.conj {A : Type*} [Semiring A]
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} {K K' D DInv : Matrix (Fin 2) (Fin 2) A}
    (hK : IsFreidelMailletPair R R' K K') (hD : D * DInv = 1) (hD' : DInv * D = 1)
    (hDD : leg1 D * leg2 D = leg2 D * leg1 D)
    (hDInvDInv : leg1 DInv * leg2 DInv = leg2 DInv * leg1 DInv)
    (hDK' : leg1 D * leg2 K' = leg2 K' * leg1 D)
    (hDInvK' : leg1 DInv * leg2 K' = leg2 K' * leg1 DInv)
    (hKD : leg1 K * leg2 D = leg2 D * leg1 K)
    (hKDInv : leg1 K * leg2 DInv = leg2 DInv * leg1 K)
    (hR : leg1 D * leg2 D * R = R * (leg1 D * leg2 D))
    (hR' : leg1 D * leg2 D * R' = R' * (leg1 D * leg2 D)) :
    IsFreidelMailletPair R R' (D * K * DInv) (D * K' * DInv) := by
  have h12 : leg1 D * leg1 DInv = 1 := by rw [← leg1_mul, hD, leg1_one]
  have h12' : leg1 DInv * leg1 D = 1 := by rw [← leg1_mul, hD', leg1_one]
  have h21 : leg2 D * leg2 DInv = 1 := by rw [← leg2_mul, hD, leg2_one]
  have h21' : leg2 DInv * leg2 D = 1 := by rw [← leg2_mul, hD', leg2_one]
  have hmidL : leg1 DInv * R' * leg2 D = leg2 D * R' * leg1 DInv := by
    calc leg1 DInv * R' * leg2 D
        = leg1 DInv * R' * leg2 D * (leg1 D * leg1 DInv) := by rw [h12, Matrix.mul_one]
      _ = leg1 DInv * (R' * (leg2 D * leg1 D)) * leg1 DInv := by simp only [Matrix.mul_assoc]
      _ = leg1 DInv * (leg1 D * leg2 D * R') * leg1 DInv := by rw [← hDD, ← hR']
      _ = leg2 D * R' * leg1 DInv := by simp only [← Matrix.mul_assoc, h12', Matrix.one_mul]
  have hmidR : leg2 DInv * R' * leg1 D = leg1 D * R' * leg2 DInv := by
    calc leg2 DInv * R' * leg1 D
        = leg2 DInv * R' * leg1 D * (leg2 D * leg2 DInv) := by rw [h21, Matrix.mul_one]
      _ = leg2 DInv * (R' * (leg1 D * leg2 D)) * leg2 DInv := by simp only [Matrix.mul_assoc]
      _ = leg2 DInv * (leg2 D * leg1 D * R') * leg2 DInv := by rw [← hR', hDD]
      _ = leg1 D * R' * leg2 DInv := by simp only [← Matrix.mul_assoc, h21', Matrix.one_mul]
  have hRInv : leg1 DInv * leg2 DInv * R = R * (leg1 DInv * leg2 DInv) := by
    have hmul : (leg1 D * leg2 D) * (leg1 DInv * leg2 DInv) = 1 := by
      rw [hDD, Matrix.mul_assoc, ← Matrix.mul_assoc (leg1 D), h12, Matrix.one_mul, h21]
    have hmul' : (leg1 DInv * leg2 DInv) * (leg1 D * leg2 D) = 1 := by
      rw [hDD, Matrix.mul_assoc, ← Matrix.mul_assoc (leg2 DInv), h21', Matrix.one_mul, h12']
    calc leg1 DInv * leg2 DInv * R
        = (leg1 DInv * leg2 DInv) * (R * ((leg1 D * leg2 D) * (leg1 DInv * leg2 DInv))) := by
          rw [hmul, Matrix.mul_one]
      _ = (leg1 DInv * leg2 DInv) * (R * (leg1 D * leg2 D)) * (leg1 DInv * leg2 DInv) := by
          simp only [Matrix.mul_assoc]
      _ = ((leg1 DInv * leg2 DInv) * (leg1 D * leg2 D)) * R * (leg1 DInv * leg2 DInv) := by
          rw [← hR]; simp only [Matrix.mul_assoc]
      _ = R * (leg1 DInv * leg2 DInv) := by rw [hmul', Matrix.one_mul]
  rw [isFreidelMailletPair_iff, leg1_mul, leg1_mul, leg2_mul, leg2_mul]
  rw [isFreidelMailletPair_iff] at hK
  calc
    R * (leg1 D * leg1 K * leg1 DInv) * R' * (leg2 D * leg2 K' * leg2 DInv)
      = R * leg1 D * leg1 K * (leg1 DInv * R' * leg2 D) * leg2 K' * leg2 DInv := by
        simp only [Matrix.mul_assoc]
    _ = R * leg1 D * (leg1 K * leg2 D) * R' * (leg1 DInv * leg2 K') * leg2 DInv := by
        rw [hmidL]; simp only [Matrix.mul_assoc]
    _ = R * (leg1 D * leg2 D) * (leg1 K * R' * leg2 K') * (leg1 DInv * leg2 DInv) := by
        rw [hKD, hDInvK']; simp only [Matrix.mul_assoc]
    _ = (leg1 D * leg2 D) * (R * leg1 K * R' * leg2 K') * (leg1 DInv * leg2 DInv) := by
        rw [← hR]; simp only [Matrix.mul_assoc]
    _ = (leg2 D * leg1 D) * (leg2 K' * R' * leg1 K * R) * (leg1 DInv * leg2 DInv) := by
        rw [hDD, hK]
    _ = leg2 D * (leg1 D * leg2 K') * R' * leg1 K * (R * (leg1 DInv * leg2 DInv)) := by
        simp only [Matrix.mul_assoc]
    _ = leg2 D * leg2 K' * leg1 D * R' * (leg1 K * leg2 DInv) * leg1 DInv * R := by
        rw [hDK', ← hRInv, hDInvDInv]; simp only [Matrix.mul_assoc]
    _ = leg2 D * leg2 K' * (leg1 D * R' * leg2 DInv) * leg1 K * leg1 DInv * R := by
        rw [hKDInv]; simp only [Matrix.mul_assoc]
    _ = (leg2 D * leg2 K' * leg2 DInv) * R' * (leg1 D * leg1 K * leg1 DInv) * R := by
        rw [← hmidR]; simp only [Matrix.mul_assoc]

/-- Conjugation by an invertible scalar diagonal matrix
`D = (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)` preserves `IsFreidelMailletPair` whenever
`leg1 D * leg2 D` commutes with `R` and `R'`. -/
theorem IsFreidelMailletPair.conj_diag {𝕜 A : Type*} [Field 𝕜] [Semiring A] [Algebra 𝕜 A]
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} {K K' : Matrix (Fin 2) (Fin 2) A}
    (hK : IsFreidelMailletPair R R' K K') (d : Fin 2 → 𝕜) (hd : ∀ i, d i ≠ 0)
    (hR : leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) * R =
      R * (leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d))))
    (hR' : leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) * R' =
      R' * (leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)))) :
    IsFreidelMailletPair R R'
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K' *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹)) := by
  let D := (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)
  let DInv := (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹)
  have hD : D * DInv = 1 := by
    rw [← map_mul ((algebraMap 𝕜 A).mapMatrix), Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 := funext fun i ↦ mul_inv_cancel₀ (hd i)
    rw [hdiag, Matrix.diagonal_one, map_one]
  have hD' : DInv * D = 1 := by
    rw [← map_mul ((algebraMap 𝕜 A).mapMatrix), Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hd i)
    rw [hdiag, Matrix.diagonal_one, map_one]
  have hcentral : ∀ (e : Fin 2 → 𝕜) (M : Matrix (Fin 2) (Fin 2) A) (a b c d' : Fin 2),
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal e)) a b * M c d' =
        M c d' * ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal e)) a b := fun e M a b c d' ↦ by
    by_cases hab : a = b <;> [subst hab; skip] <;> simp [Algebra.commutes, *]
  refine hK.conj hD hD' (leg1_mul_leg2_eq_leg2_mul_leg1 D D (hcentral d D))
    (leg1_mul_leg2_eq_leg2_mul_leg1 DInv DInv (hcentral (fun i ↦ (d i)⁻¹) DInv))
    (leg1_mul_leg2_eq_leg2_mul_leg1 D K' (hcentral d K'))
    (leg1_mul_leg2_eq_leg2_mul_leg1 DInv K' (hcentral (fun i ↦ (d i)⁻¹) K'))
    (leg1_mul_leg2_eq_leg2_mul_leg1 K D fun a b c d' ↦ (hcentral d K c d' a b).symm)
    (leg1_mul_leg2_eq_leg2_mul_leg1 K DInv fun a b c d' ↦
      (hcentral (fun i ↦ (d i)⁻¹) K c d' a b).symm) hR hR'

private theorem mapMatrix_comm_diag {𝕜 A : Type*} [Field 𝕜] [Semiring A] [Algebra 𝕜 A]
    (d : Fin 2 → 𝕜) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (hM : leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * M =
      M * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d))) :
    leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        (algebraMap 𝕜 A).mapMatrix M =
      (algebraMap 𝕜 A).mapMatrix M *
        (leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
          leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d))) := by
  have hmap := congrArg (algebraMap 𝕜 A).mapMatrix hM
  have hl1 : leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) =
      (algebraMap 𝕜 A).mapMatrix (leg1 (Matrix.diagonal d)) := leg1_map _ _ (map_zero _)
  have hl2 : leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) =
      (algebraMap 𝕜 A).mapMatrix (leg2 (Matrix.diagonal d)) := leg2_map _ _ (map_zero _)
  simpa only [hl1, hl2, ← map_mul ((algebraMap 𝕜 A).mapMatrix)] using hmap

/-- Scalar-diagonal conjugation invariance of `IsFreidelMailletPair` for `rMatrix` and `rZero`. -/
theorem IsFreidelMailletPair.conj_diag_rMatrix {𝕜 A : Type*} [Field 𝕜] [Semiring A]
    [Algebra 𝕜 A] (q : 𝕜) {K K' : Matrix (Fin 2) (Fin 2) A}
    (hK : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K')
    (d : Fin 2 → 𝕜) (hd : ∀ i, d i ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q))
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K' *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹)) :=
  hK.conj_diag d hd
    (mapMatrix_comm_diag d (rMatrix q) (leg1_diagonal_mul_leg2_diagonal_comm_rMatrix d q))
    (mapMatrix_comm_diag d (rZero q) (leg1_diagonal_mul_leg2_diagonal_comm_rZero d q))

/-- Scalar-diagonal conjugation invariance of `IsFreidelMailletPair` for `rMatrixSpectral` and
`rZero`. -/
theorem IsFreidelMailletPair.conj_diag_rMatrixSpectral {𝕜 A : Type*} [Field 𝕜] [Semiring A]
    [Algebra 𝕜 A] (q u : 𝕜) {K K' : Matrix (Fin 2) (Fin 2) A}
    (hK : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q u))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K')
    (d : Fin 2 → 𝕜) (hd : ∀ i, d i ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q u))
      ((algebraMap 𝕜 A).mapMatrix (rZero q))
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d) * K' *
        (algebraMap 𝕜 A).mapMatrix (Matrix.diagonal fun i ↦ (d i)⁻¹)) :=
  hK.conj_diag d hd
    (mapMatrix_comm_diag d (rMatrixSpectral q u)
      (leg1_diagonal_mul_leg2_diagonal_comm_rMatrixSpectral d q u))
    (mapMatrix_comm_diag d (rZero q) (leg1_diagonal_mul_leg2_diagonal_comm_rZero d q))

end DiagonalConjugation

section NonVacuityWitness

/-- Explicit elementary lower-triangular Freidel--Maillet solution $K^{0,\alpha}$ satisfying
`IsFreidelMailletPair (rMatrix q) (rZero q) K K` over any field `𝕜` when $q \ne 0$. -/
theorem isFreidelMailletPair_lowerTriangular {𝕜 : Type*} [Field 𝕜] (q α : 𝕜) (hq : q ≠ 0) :
    let K0 : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then α else 0
    IsFreidelMailletPair (rMatrix q) (rZero q) K0 K0 := by
  intro K0; rw [isFreidelMailletPair_iff]
  ext p r; simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases r <;> simp [K0] <;> field_simp <;> ring

end NonVacuityWitness

end FreidelMailletCalculus

end Papers.arxiv_2106_11715
