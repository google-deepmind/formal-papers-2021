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

public import Papers.arxiv_2106_11715.FrtAndDressing

import Mathlib.Tactic

/-!
# Dressed $K$-Operators in $U_q(\mathfrak{gl}_2)$ and $U_q(\mathfrak{sl}_2)$ $K$-Operators

This module formalizes Subsection 3.2 (`\label{lemRKR0K}`, equations
`(3.12)`--`(3.27)`) and the $U_q(\mathfrak{sl}_2)$ $K$-operator definitions and Freidel--Maillet
satisfaction of Subsection 3.3 of Pascal
Baseilhac, *Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 895--1116) under standard Lean axioms.

## Main declarations

* `lZeroPlus`, `lZeroMinusBar`, `kZeroAlpha`, `kDressedPlus`, `kDressedMinus`,
  `kDressedPlus_eq_matrix`, `kDressedMinus_eq_matrix`, `kDressedPlus_mem_sl2Subalgebra`,
  `kDressedMinus_mem_sl2Subalgebra`, `isFreidelMailletPair_kDressedPlus`,
  `isFreidelMailletPair_kDressedMinus`, `isFreidelMailletPair_kDressedPlus_kDressedMinus`,
  `isFreidelMailletPair_rMatrix21Inv_kDressedMinus_kDressedPlus`: dressed $K$-operators
  $\mathcal{K}^{\pm,\alpha}$ in $U_q(\mathfrak{gl}_2)$, explicit $2 \times 2$ formulas,
  membership in `sl2Subalgebra`, and Lemma 3.2 Freidel--Maillet equations.
* `comul_kDressedPlus`, `comul_kDressedMinus`, `counit_kDressedPlus`, `counit_kDressedMinus`,
  `kDressedPlus_mul_antipode_rTensor_comul`, `kDressedPlus_mul_antipode_lTensor_comul`,
  `kDressedMinus_mul_antipode_rTensor_comul`, `kDressedMinus_mul_antipode_lTensor_comul`,
  `kBarDressedPlus`, `kBarDressedMinus`, `isFreidelMailletPair_kBarDressedPlus`,
  `isFreidelMailletPair_kBarDressedMinus`,
  `isFreidelMailletPair_kBarDressedPlus_kBarDressedMinus`, `comul_kDressedPlus_eq_kBar`,
  `comul_kDressedMinus_eq_kBar`, `kDressed_counit_compat`, `kDressed_antipode_compat`: Lemma 3.3
  coacted $K$-operators $\bar{\mathcal{K}}^{\pm,\alpha}$ and Hopf compatibility laws.
* `kChevPlus`, `kChevMinus`, `kChevAlphaPlus`, `kChevAlphaMinus`, `kEqPlus`, `kEqMinus`,
  `equitableEquivChevalley_mapMatrix_kEqPlus`, `equitableEquivChevalley_mapMatrix_kEqMinus`,
  `isFreidelMailletPair_kChevPlus`, `isFreidelMailletPair_kChevMinus`,
  `isFreidelMailletPair_kChevPlus_kChevMinus`, `isFreidelMailletPair_kEqPlus`,
  `isFreidelMailletPair_kEqMinus`, `isFreidelMailletPair_kEqPlus_kEqMinus`: Chevalley and equitable
  $K$-operators of $U_q(\mathfrak{sl}_2)$ and their Freidel--Maillet equations.

## Source correspondence

Corresponds to `main.tex`:

* `\label{R0}`,
  `\label{aKpmgl}`: `lZeroPlus`, `lZeroMinusBar`, `kZeroAlpha`, `kDressedPlus`, `kDressedMinus`,
  `kDressedPlus_eq_matrix`, `kDressedMinus_eq_matrix`, `kDressedPlus_mem_sl2Subalgebra`,
  `kDressedMinus_mem_sl2Subalgebra`, `isFreidelMailletPair_kDressedPlus`,
  `isFreidelMailletPair_kDressedMinus`, `isFreidelMailletPair_kDressedPlus_kDressedMinus`,
  `kDressed_freidelMaillet`, `kDressedPlus_entries`, `kDressedMinus_entries`, `kBarDressedPlus`,
  `kBarDressedMinus`, `isFreidelMailletPair_kBarDressedPlus`,
  `isFreidelMailletPair_kBarDressedMinus`, `isFreidelMailletPair_kBarDressedPlus_kBarDressedMinus`,
  `kBarDressedPlus_00`--`kBarDressedPlus_11`, `kBarDressedMinus_00`--`kBarDressedMinus_11`,
  `comul_kDressedPlus_eq_kBar`, `comul_kDressedMinus_eq_kBar`, `kDressed_counit_compat`,
  `kDressed_antipode_compat`.
* `\label{notK}`, `\label{Kpme}`: `kChevPlus`, `kChevMinus`,
  `kChevAlphaPlus`, `kChevAlphaMinus`, `kChevAlphaPlus_zero`, `kChevAlphaMinus_zero`,
  `chevalleyToUqGl2_mapMatrix_kChevAlphaPlus`, `chevalleyToUqGl2_mapMatrix_kChevAlphaMinus`,
  `chevalleyToUqGl2_mapMatrix_kChevPlus`, `chevalleyToUqGl2_mapMatrix_kChevMinus`, `kEqPlus`,
  `kEqMinus`, `equitableEquivChevalley_mapMatrix_kEqPlus`,
  `equitableEquivChevalley_symm_mapMatrix_kChevAlphaPlus`,
  `equitableEquivChevalley_mapMatrix_kEqMinus`,
  `equitableEquivChevalley_symm_mapMatrix_kChevAlphaMinus`, `equitableToUqGl2_mapMatrix_kEqPlus`,
  `equitableToUqGl2_mapMatrix_kEqMinus`, `isFreidelMailletPair_kChevAlphaPlus`,
  `isFreidelMailletPair_kChevAlphaMinus`, `isFreidelMailletPair_kChevAlphaPlus_kChevAlphaMinus`,
  `isFreidelMailletPair_kChevPlus`, `isFreidelMailletPair_kChevMinus`,
  `isFreidelMailletPair_kChevPlus_kChevMinus`, `isFreidelMailletPair_kEqPlus`,
  `isFreidelMailletPair_kEqMinus`, `isFreidelMailletPair_kEqPlus_kEqMinus`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma toRingHom_mapMatrix_aux {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Semiring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (M : Matrix (Fin 2) (Fin 2) A) :
    φ.toRingHom.mapMatrix M = φ.mapMatrix M := rfl

/-! ### 3. Dressed Freidel--Maillet $K$-operators in `UqGl2 𝕜 q` -/

/-- Elementary scalar lower-triangular Freidel--Maillet solution
$\mathcal{K}^{0,\alpha} = \begin{pmatrix} 1 & 0 \\ \alpha & 1 \end{pmatrix} \in M_2(\Bbbk)$. -/
def kZeroAlpha (𝕜 : Type*) [Field 𝕜] (α : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  triLowerMat 1 α 1

theorem kZeroAlpha_def (𝕜 : Type*) [Field 𝕜] (α : 𝕜) : kZeroAlpha 𝕜 α = triLowerMat 1 α 1 := rfl

section DressedKOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Diagonal Cartan matrix $\mathcal{L}^{0,+} = \mathrm{diag}(K_1, K_2)$ in
$M_2(U_q(\mathfrak{gl}_2))$. -/
def lZeroPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  triUpperMat (k₁ q) 0 (k₂ q)

theorem lZeroPlus_def (q : 𝕜) : lZeroPlus q = triUpperMat (k₁ q) 0 (k₂ q) := rfl
@[simp] theorem lZeroPlus_00 (q : 𝕜) : lZeroPlus q 0 0 = k₁ q := rfl
@[simp] theorem lZeroPlus_01 (q : 𝕜) : lZeroPlus q 0 1 = 0 := rfl
@[simp] theorem lZeroPlus_10 (q : 𝕜) : lZeroPlus q 1 0 = 0 := rfl
@[simp] theorem lZeroPlus_11 (q : 𝕜) : lZeroPlus q 1 1 = k₂ q := rfl

/-- Swapped inverse Cartan matrix $\bar{\mathcal{L}}^{0,-} = \mathrm{diag}(K_2^{-1}, K_1^{-1}) \in
M_2(U_q(\mathfrak{gl}_2))$. -/
def lZeroMinusBar (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  triUpperMat (k₂Inv q) 0 (k₁Inv q)

theorem lZeroMinusBar_def (q : 𝕜) : lZeroMinusBar q = triUpperMat (k₂Inv q) 0 (k₁Inv q) := rfl
@[simp] theorem lZeroMinusBar_00 (q : 𝕜) : lZeroMinusBar q 0 0 = k₂Inv q := rfl
@[simp] theorem lZeroMinusBar_01 (q : 𝕜) : lZeroMinusBar q 0 1 = 0 := rfl
@[simp] theorem lZeroMinusBar_10 (q : 𝕜) : lZeroMinusBar q 1 0 = 0 := rfl
@[simp] theorem lZeroMinusBar_11 (q : 𝕜) : lZeroMinusBar q 1 1 = k₁Inv q := rfl

@[simp] theorem kZeroAlpha_00 (α : 𝕜) : kZeroAlpha 𝕜 α 0 0 = 1 := rfl
@[simp] theorem kZeroAlpha_01 (α : 𝕜) : kZeroAlpha 𝕜 α 0 1 = 0 := rfl
@[simp] theorem kZeroAlpha_10 (α : 𝕜) : kZeroAlpha 𝕜 α 1 0 = α := rfl
@[simp] theorem kZeroAlpha_11 (α : 𝕜) : kZeroAlpha 𝕜 α 1 1 = 1 := rfl

/-- Positive dressed $K$-operator $\mathcal{K}^{+,\alpha} =
\bar{\mathcal{L}}^{0,-} \mathcal{K}^{0,\alpha} \Psi(\mathcal{L}^+)$ in $M_2(U_q(\mathfrak{gl}_2))$.
-/
def kDressedPlus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  lZeroMinusBar q * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) * frtPsiLPlus q

theorem kDressedPlus_def (q α : 𝕜) :
    kDressedPlus q α =
      lZeroMinusBar q * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) * frtPsiLPlus q :=
  rfl

/-- Negative dressed $K$-operator $\mathcal{K}^{-,\alpha} =
\mathcal{L}^{0,+} \mathcal{K}^{0,\alpha} \Psi(\mathcal{L}^-)$ in $M_2(U_q(\mathfrak{gl}_2))$. -/
def kDressedMinus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  lZeroPlus q * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) * frtPsiLMinus q

theorem kDressedMinus_def (q α : 𝕜) :
    kDressedMinus q α =
      lZeroPlus q * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) * frtPsiLMinus q :=
  rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Explicit $2 \times 2$ entry formula for `kDressedPlus q α`. -/
theorem kDressedPlus_eq_matrix (q α : 𝕜) :
    kDressedPlus q α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => k₁ q * k₂Inv q
      | 0, 1 => (q - q⁻¹) • (k₁ q * k₂Inv q * f q)
      | 1, 0 => algebraMap 𝕜 (UqGl2 𝕜 q) α
      | 1, 1 => k₁Inv q * k₂ q + (α * (q - q⁻¹)) • f q := by
  ext i j
  simp only [kDressedPlus_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp [k₂Inv_mul_k₁]
  · simp only [Fin.isValue, lZeroMinusBar_00, lZeroMinusBar_01, RingHom.mapMatrix_apply,
      Matrix.map_apply, kZeroAlpha_00, kZeroAlpha_01, kZeroAlpha_10, frtPsiLPlus_01,
      frtPsiLPlus_11, map_one, map_zero, mul_one, mul_zero, zero_mul, add_zero]
    rw [mul_smul_comm, ← mul_assoc, k₂Inv_mul_k₁]
  · simp only [Fin.isValue, lZeroMinusBar_10, lZeroMinusBar_11, RingHom.mapMatrix_apply,
      Matrix.map_apply, kZeroAlpha_00, kZeroAlpha_10, kZeroAlpha_11, frtPsiLPlus_00,
      frtPsiLPlus_10, map_one, mul_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [← Algebra.commutes α (k₁Inv q), mul_assoc, k₁Inv_mul_k₁, mul_one]
  · simp only [Fin.isValue, lZeroMinusBar_10, lZeroMinusBar_11, RingHom.mapMatrix_apply,
      Matrix.map_apply, kZeroAlpha_00, kZeroAlpha_10, kZeroAlpha_11, frtPsiLPlus_01,
      frtPsiLPlus_11, map_one, mul_one, zero_mul, zero_add]
    rw [add_comm]
    congr 1
    rw [← Algebra.commutes α (k₁Inv q), mul_assoc (algebraMap 𝕜 _ α), mul_smul_comm,
      k₁Inv_mul_k₁_mul, ← Algebra.smul_def, smul_smul]

/-- Explicit $2 \times 2$ entry formula for `kDressedMinus q α`. -/
theorem kDressedMinus_eq_matrix (q α : 𝕜) :
    kDressedMinus q α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => α • (k₁Inv q * k₂ q) - (q * (q - q⁻¹)) • (k₁Inv q * k₂ q * e q)
      | 1, 1 => 1 := by
  ext i j
  simp only [kDressedMinus_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp
  · simp
  · simp only [Fin.isValue, lZeroPlus_10, lZeroPlus_11, RingHom.mapMatrix_apply, Matrix.map_apply,
      kZeroAlpha_00, kZeroAlpha_10, kZeroAlpha_11, frtPsiLMinus_00, frtPsiLMinus_10,
      map_one, mul_one, zero_mul, zero_add]
    have h1 : k₂ q * algebraMap 𝕜 (UqGl2 𝕜 q) α * k₁Inv q = α • (k₁Inv q * k₂ q) := by
      rw [← Algebra.commutes α (k₂ q), mul_assoc, k₂_mul_k₁Inv, Algebra.smul_def]
    have h2 : k₂ q * (-(q - q⁻¹) • (e q * k₁Inv q)) =
        -((q * (q - q⁻¹)) • (k₁Inv q * k₂ q * e q)) := by
      rw [neg_smul, mul_neg, mul_smul_comm]
      congr 1
      rw [e_mul_k₁Inv, mul_smul_comm, ← mul_assoc (k₂ q), k₂_mul_k₁Inv, smul_smul,
        mul_comm (q - q⁻¹) q, mul_assoc]
    rw [h1, h2, ← sub_eq_add_neg]
  · simp

/-- Every entry of `kDressedPlus q α` belongs to `sl2Subalgebra 𝕜 q`. -/
theorem kDressedPlus_mem_sl2Subalgebra (q α : 𝕜) (i j : Fin 2) :
    kDressedPlus q α i j ∈ sl2Subalgebra 𝕜 q := by
  rw [kDressedPlus_eq_matrix]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    dsimp only [Matrix.of_apply]
  · exact k₁_mul_k₂Inv_mem_sl2Subalgebra
  · exact Subalgebra.smul_mem _
      (mul_mem k₁_mul_k₂Inv_mem_sl2Subalgebra f_mem_sl2Subalgebra) _
  · exact Subalgebra.algebraMap_mem _ α
  · exact add_mem k₁Inv_mul_k₂_mem_sl2Subalgebra (Subalgebra.smul_mem _ f_mem_sl2Subalgebra _)

/-- Every entry of `kDressedMinus q α` belongs to `sl2Subalgebra 𝕜 q`. -/
theorem kDressedMinus_mem_sl2Subalgebra (q α : 𝕜) (i j : Fin 2) :
    kDressedMinus q α i j ∈ sl2Subalgebra 𝕜 q := by
  rw [kDressedMinus_eq_matrix]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    dsimp only [Matrix.of_apply]
  · exact one_mem _
  · exact zero_mem _
  · exact sub_mem (Subalgebra.smul_mem _ k₁Inv_mul_k₂_mem_sl2Subalgebra _)
      (Subalgebra.smul_mem _ (mul_mem k₁Inv_mul_k₂_mem_sl2Subalgebra e_mem_sl2Subalgebra) _)
  · exact one_mem _

private lemma rMatrix_comm_diag_cartan {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    {a₁ d₁ a₂ d₂ : A} (h1 : a₁ * a₂ = a₂ * a₁) (h2 : a₁ * d₂ = d₂ * a₁)
    (h3 : d₁ * a₂ = a₂ * d₁) (h4 : d₁ * d₂ = d₂ * d₁)
    (hdiag : a₁ * d₂ = a₂ * d₁) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      (triUpperMat a₁ 0 d₁) (triUpperMat a₂ 0 d₂) := by
  rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hL : ((algebraMap 𝕜 A).mapMatrix (rMatrix q) *
      leg1 (triUpperMat a₁ 0 d₁) * leg2 (triUpperMat a₂ 0 d₂)) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (i₁, i₂) (a, b) •
        (triUpperMat a₁ 0 d₁ a j₁ * triUpperMat a₂ 0 d₂ b j₂) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_leg2_apply, ← Algebra.smul_def]
  have hR : (leg2 (triUpperMat a₂ 0 d₂) * leg1 (triUpperMat a₁ 0 d₁) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q)) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) (j₁, j₂) •
        (triUpperMat a₂ 0 d₂ i₂ b * triUpperMat a₁ 0 d₁ i₁ a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [leg2_mul_leg1_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← Algebra.commutes,
      ← Algebra.smul_def]
  rw [hL, hR]
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    simp [Fin.sum_univ_two, h1, h2, h3, h4, ← hdiag]

private lemma cross_rZero_iff {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) :
    (leg1 X * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Y =
      leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 X) ↔
    ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (if j₁ = i₂ then (1 : 𝕜) else q⁻¹) • (X i₁ j₁ * Y i₂ j₂) =
        (if i₁ = j₂ then (1 : 𝕜) else q⁻¹) • (Y i₂ j₂ * X i₁ j₁) := by
  have hLR : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (leg1 X * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Y) (i₁, i₂) (j₁, j₂) =
        (if j₁ = i₂ then (1 : 𝕜) else q⁻¹) • (X i₁ j₁ * Y i₂ j₂) ∧
      (leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 X) (i₁, i₂) (j₁, j₂) =
        (if i₁ = j₂ then (1 : 𝕜) else q⁻¹) • (Y i₂ j₂ * X i₁ j₁) := by
    intro i₁ i₂ j₁ j₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply, leg2_apply]
    rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
      rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
      simp [← Algebra.commutes, ← Algebra.smul_def]
  constructor
  · intro h i₁ i₂ j₁ j₂
    have e := congrFun (congrFun h (i₁, i₂)) (j₁, j₂)
    rwa [(hLR i₁ i₂ j₁ j₂).1, (hLR i₁ i₂ j₁ j₂).2] at e
  · intro h; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [(hLR i₁ i₂ j₁ j₂).1, (hLR i₁ i₂ j₁ j₂).2]
    exact h i₁ i₂ j₁ j₂

private lemma cross_lZeroMinusBar_frtPsiLPlus (q : 𝕜) :
    leg1 (lZeroMinusBar q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (frtPsiLPlus q) =
      leg2 (frtPsiLPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (lZeroMinusBar q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₂Inv_mul_k₁, k₁Inv_mul_k₂]; done)
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, lZeroMinusBar_00, frtPsiLPlus_01,
      mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc (k₂Inv q), k₂Inv_mul_k₁, mul_assoc (k₁ q), k₂Inv_mul_f, mul_smul_comm,
      ← mul_assoc (k₁ q), smul_comm]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, lZeroMinusBar_11, frtPsiLPlus_01,
      mul_smul_comm, smul_mul_assoc]
    rw [k₁Inv_mul_k₁_mul, mul_assoc (k₁ q), f_mul_k₁Inv, mul_smul_comm, ← mul_assoc (k₁ q),
      k₁_mul_k₁Inv, one_mul, smul_comm]

private lemma cross_frtPsiLPlus_lZeroMinusBar {q : 𝕜} (hq : q ≠ 0) :
    leg1 (frtPsiLPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (lZeroMinusBar q) =
      leg2 (lZeroMinusBar q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (frtPsiLPlus q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₁_mul_k₂Inv, k₂_mul_k₁Inv]; done)
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, frtPsiLPlus_01, lZeroMinusBar_00,
      smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc (k₁ q), f_mul_k₂Inv, mul_smul_comm, ← mul_assoc (k₁ q), k₁_mul_k₂Inv,
      mul_assoc, smul_comm q⁻¹, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one,
      ← mul_assoc]
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, frtPsiLPlus_01, lZeroMinusBar_11,
      smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc (k₁ q), f_mul_k₁Inv, mul_smul_comm, ← mul_assoc (k₁ q), k₁_mul_k₁Inv, one_mul,
      k₁Inv_mul_k₁_mul, smul_comm]

private lemma cross_lZeroPlus_frtPsiLMinus {q : 𝕜} (hq : q ≠ 0) :
    leg1 (lZeroPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (frtPsiLMinus q) =
      leg2 (frtPsiLMinus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (lZeroPlus q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₁_mul_k₂Inv, k₂_mul_k₁Inv]; done)
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, lZeroPlus_00, frtPsiLMinus_10,
      neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    rw [← mul_assoc (k₁ q), k₁_mul_e, smul_mul_assoc, mul_assoc (e q), k₁_mul_k₁Inv, mul_one,
      mul_assoc (e q), k₁Inv_mul_k₁, mul_one, smul_smul, mul_comm q⁻¹, smul_smul, mul_assoc,
      inv_mul_cancel₀ hq, mul_one]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, lZeroPlus_11, frtPsiLMinus_10,
      neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    rw [← mul_assoc (k₂ q), k₂_mul_e, smul_mul_assoc, mul_assoc (e q), k₂_mul_k₁Inv, ← mul_assoc,
      smul_comm]

private lemma cross_frtPsiLMinus_lZeroPlus {q : 𝕜} (hq : q ≠ 0) :
    leg1 (frtPsiLMinus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (lZeroPlus q) =
      leg2 (lZeroPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (frtPsiLMinus q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₁Inv_mul_k₂, k₂Inv_mul_k₁]; done)
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, frtPsiLMinus_10, lZeroPlus_00,
      neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg]
    rw [mul_assoc (e q), k₁Inv_mul_k₁, mul_one, ← mul_assoc (k₁ q), k₁_mul_e, smul_mul_assoc,
      mul_assoc (e q), k₁_mul_k₁Inv, mul_one, smul_comm q⁻¹, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hq, mul_one]
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, frtPsiLMinus_10, lZeroPlus_11,
      neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg]
    rw [mul_assoc (e q), k₁Inv_mul_k₂, ← mul_assoc (e q), e_mul_k₂, smul_mul_assoc,
      ← mul_assoc (k₂ q), k₂_mul_e, smul_mul_assoc, smul_comm q⁻¹, smul_smul, smul_smul,
      mul_assoc (q - q⁻¹), inv_mul_cancel₀ hq, mul_one]

private lemma cross_lZeroMinusBar_frtPsiLMinus {q : 𝕜} (hq : q ≠ 0) :
    leg1 (lZeroMinusBar q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (frtPsiLMinus q) =
      leg2 (frtPsiLMinus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (lZeroMinusBar q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₁Inv_mul_k₂Inv]; done)
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, lZeroMinusBar_00, frtPsiLMinus_10,
      neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    rw [← mul_assoc (k₂Inv q), k₂Inv_mul_e, smul_mul_assoc, smul_smul, mul_comm q⁻¹, smul_smul,
      mul_assoc, inv_mul_cancel₀ hq, mul_one, mul_assoc (e q), ← k₁Inv_mul_k₂Inv, ← mul_assoc]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, lZeroMinusBar_11, frtPsiLMinus_10,
      neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
    rw [← mul_assoc (k₁Inv q), k₁Inv_mul_e, smul_mul_assoc, mul_assoc (e q), smul_comm]

private lemma cross_frtPsiLPlus_lZeroPlus {q : 𝕜} (hq : q ≠ 0) :
    leg1 (frtPsiLPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg2 (lZeroPlus q) =
      leg2 (lZeroPlus q) * (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q) *
        leg1 (frtPsiLPlus q) := by
  rw [cross_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
    (try simp [k₁_mul_k₂]; done)
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, one_smul, frtPsiLPlus_01, lZeroPlus_00,
      smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc (k₁ q), f_mul_k₁, mul_smul_comm, smul_smul, mul_comm q⁻¹, smul_smul, mul_assoc,
      inv_mul_cancel₀ hq, mul_one, ← mul_assoc]
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_smul, frtPsiLPlus_01, lZeroPlus_11,
      smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc (k₁ q), f_mul_k₂, mul_smul_comm, ← mul_assoc (k₁ q), k₁_mul_k₂, mul_assoc,
      smul_comm]

private lemma isFreidelMailletPair_kZeroAlpha {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) := by
  have hK : kZeroAlpha 𝕜 α =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then α else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hK]
  exact (isFreidelMailletPair_lowerTriangular q α hq).map (algebraMap 𝕜 (UqGl2 𝕜 q))

private lemma scalar_leg1_comm_leg2 {q : 𝕜} (α : 𝕜) (M : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q)) :
    leg1 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) * leg2 M =
      leg2 M * leg1 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) ∧
    leg1 M * leg2 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) =
      leg2 ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) * leg1 M :=
  ⟨leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun i j a b ↦ Algebra.commutes (kZeroAlpha 𝕜 α i j) (M a b),
   leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun i j a b ↦
     (Algebra.commutes (kZeroAlpha 𝕜 α a b) (M i j)).symm⟩

/-- `(kDressedPlus q α, kDressedPlus q α)` satisfies the Freidel--Maillet equation for
`(rMatrix q, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kDressedPlus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kDressedPlus q α) (kDressedPlus q α) := by
  refine (isFreidelMailletPair_kZeroAlpha α hq).dress (isRTTPair_frtPsiLPlus q)
    (rMatrix_comm_diag_cartan q rfl k₁Inv_mul_k₂Inv.symm k₁Inv_mul_k₂Inv rfl rfl)
    (cross_lZeroMinusBar_frtPsiLPlus q) (cross_frtPsiLPlus_lZeroMinusBar hq)
    ⟨(scalar_leg1_comm_leg2 α _).1, (scalar_leg1_comm_leg2 α _).1,
     (scalar_leg1_comm_leg2 α _).2, (scalar_leg1_comm_leg2 α _).2⟩

/-- `(kDressedMinus q α, kDressedMinus q α)` satisfies the Freidel--Maillet equation for
`(rMatrix q, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kDressedMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kDressedMinus q α) (kDressedMinus q α) := by
  refine (isFreidelMailletPair_kZeroAlpha α hq).dress (isRTTPair_frtPsiLMinus q)
    (rMatrix_comm_diag_cartan q rfl k₁_mul_k₂ k₁_mul_k₂.symm rfl rfl)
    (cross_lZeroPlus_frtPsiLMinus hq) (cross_frtPsiLMinus_lZeroPlus hq)
    ⟨(scalar_leg1_comm_leg2 α _).1, (scalar_leg1_comm_leg2 α _).1,
     (scalar_leg1_comm_leg2 α _).2, (scalar_leg1_comm_leg2 α _).2⟩

/-- `(kDressedPlus q α, kDressedMinus q α)` satisfies the mixed Freidel--Maillet equation for
`(rMatrix q, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kDressedPlus_kDressedMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kDressedPlus q α) (kDressedMinus q α) := by
  refine (isFreidelMailletPair_kZeroAlpha α hq).dress (isRTTPair_frtPsiLPlus_frtPsiLMinus q)
    (rMatrix_comm_diag_cartan q k₂Inv_mul_k₁ (by simp) (by simp) k₁Inv_mul_k₂ (by simp))
    (cross_lZeroMinusBar_frtPsiLMinus hq) (cross_frtPsiLPlus_lZeroPlus hq)
    ⟨(scalar_leg1_comm_leg2 α _).1, (scalar_leg1_comm_leg2 α _).1,
     (scalar_leg1_comm_leg2 α _).2, (scalar_leg1_comm_leg2 α _).2⟩

/-- Swapped-inverse mixed Freidel--Maillet equation
$R_{21}^{-1} \mathcal{K}^{-,\alpha}_1 R^{(0)} \mathcal{K}^{+,\alpha}_2 =
\mathcal{K}^{+,\alpha}_2 R^{(0)} \mathcal{K}^{-,\alpha}_1 R_{21}^{-1}$ when `q ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kDressedMinus_kDressedPlus {q : 𝕜} (α : 𝕜)
    (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (permMatrix * rMatrixInv q * permMatrix))
      ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kDressedMinus q α) (kDressedPlus q α) := by
  let R := (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q)
  let RInv := (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrixInv q)
  let R0 := (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q)
  have hRR : R * RInv = 1 := by
    rw [← (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix.map_mul, rMatrix_mul_rMatrixInv q hq, map_one]
  have hRR' : RInv * R = 1 := by
    rw [← (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix.map_mul, rMatrixInv_mul_rMatrix q hq, map_one]
  have hpm := isFreidelMailletPair_kDressedPlus_kDressedMinus α hq
  rw [isFreidelMailletPair_iff] at hpm
  have hinv : leg1 (kDressedPlus q α) * R0 * leg2 (kDressedMinus q α) * RInv =
      RInv * leg2 (kDressedMinus q α) * R0 * leg1 (kDressedPlus q α) := by
    calc
      leg1 (kDressedPlus q α) * R0 * leg2 (kDressedMinus q α) * RInv
        = RInv * (R * leg1 (kDressedPlus q α) * R0 * leg2 (kDressedMinus q α)) * RInv := by
          simp only [← Matrix.mul_assoc, hRR', Matrix.one_mul]
      _ = RInv * (leg2 (kDressedMinus q α) * R0 * leg1 (kDressedPlus q α) * R) * RInv := by
          rw [hpm]
      _ = RInv * leg2 (kDressedMinus q α) * R0 * leg1 (kDressedPlus q α) := by
          simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hswap := congrArg swapLeg hinv
  simp only [swapLeg_mul, swapLeg_leg1, swapLeg_leg2] at hswap
  have hR0 : swapLeg R0 = R0 := by
    ext p r
    rw [swapLeg_apply]
    dsimp only [R0]
    fin_cases p <;> fin_cases r <;> simp
  have hR21Inv : swapLeg RInv =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (permMatrix * rMatrixInv q * permMatrix) := by
    dsimp only [RInv]
    rw [RingHom.mapMatrix_apply, swapLeg_map, ← swapLeg_eq_permMatrix_mul]
    rfl
  rw [hR0, hR21Inv] at hswap
  rw [isFreidelMailletPair_iff]
  exact hswap.symm

private lemma comul_mapMatrix_lZeroPlus (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (lZeroPlus q) =
      tensorRight (lZeroPlus q) * tensorLeft (lZeroPlus q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lZeroPlus_def, Algebra.TensorProduct.tmul_mul_tmul]

private lemma comul_mapMatrix_lZeroMinusBar (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (lZeroMinusBar q) =
      tensorRight (lZeroMinusBar q) * tensorLeft (lZeroMinusBar q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lZeroMinusBar_def,
      Algebra.TensorProduct.tmul_mul_tmul]

private lemma comul_mapMatrix_kZeroAlpha (q α : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix
        ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) =
      tensorLeft ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α)) := by
  ext i j
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- Matrix coproduct formula $\Delta(\mathcal{K}^{+,\alpha}) =
\bar{\mathcal{L}}^{0,-}_{[2]} \mathcal{K}^{+,\alpha}_{[1]} \Psi(\mathcal{L}^+)_{[2]}$. -/
theorem comul_kDressedPlus (q α : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedPlus q α) =
      matMulTensor212 (lZeroMinusBar q) (kDressedPlus q α) (frtPsiLPlus q) := by
  rw [kDressedPlus_def, map_mul, map_mul, comul_mapMatrix_lZeroMinusBar,
    comul_mapMatrix_kZeroAlpha, comul_mapMatrix_frtPsiLPlus,
    matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight]
  simp only [tensorLeft_mul, Matrix.mul_assoc]

/-- Matrix coproduct formula $\Delta(\mathcal{K}^{-,\alpha}) =
\mathcal{L}^{0,+}_{[2]} \mathcal{K}^{-,\alpha}_{[1]} \Psi(\mathcal{L}^-)_{[2]}$. -/
theorem comul_kDressedMinus (q α : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedMinus q α) =
      matMulTensor212 (lZeroPlus q) (kDressedMinus q α) (frtPsiLMinus q) := by
  rw [kDressedMinus_def, map_mul, map_mul, comul_mapMatrix_lZeroPlus,
    comul_mapMatrix_kZeroAlpha, comul_mapMatrix_frtPsiLMinus,
    matMulTensor12_eq_tensorLeft_mul_tensorRight,
    matMulTensor212_eq_tensorRight_mul_tensorLeft_mul_tensorRight]
  simp only [tensorLeft_mul, Matrix.mul_assoc]

/-- Matrix counit formula $\varepsilon(\mathcal{K}^{+,\alpha}) = \mathcal{K}^{0,\alpha}$. -/
theorem counit_kDressedPlus (q α : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedPlus q α) = kZeroAlpha 𝕜 α := by
  ext i j; rw [kDressedPlus_eq_matrix]
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix counit formula $\varepsilon(\mathcal{K}^{-,\alpha}) = \mathcal{K}^{0,\alpha}$. -/
theorem counit_kDressedMinus (q α : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedMinus q α) = kZeroAlpha 𝕜 α := by
  ext i j; rw [kDressedMinus_eq_matrix]
  fin_cases i <;> fin_cases j <;> simp

private lemma mapMatrix_mul_antipode_rTensor {q : 𝕜} {M : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q)} :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix M =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
        ((Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix M) := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply, LinearMap.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    Bialgebra.counitAlgHom_apply]

private lemma mapMatrix_mul_antipode_lTensor {q : 𝕜} {M : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q)} :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix M =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
        ((Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix M) := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply, LinearMap.comp_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply,
    Bialgebra.counitAlgHom_apply]

/-- Right antipode compatibility $(\mu \circ (S \otimes \mathrm{id}) \circ \Delta)
(\mathcal{K}^{+,\alpha}) = \eta(\varepsilon(\mathcal{K}^{+,\alpha}))$. -/
theorem kDressedPlus_mul_antipode_rTensor_comul (q α : 𝕜) :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedPlus q α) =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) := by
  rw [mapMatrix_mul_antipode_rTensor, counit_kDressedPlus]

/-- Left antipode compatibility $(\mu \circ (\mathrm{id} \otimes S) \circ \Delta)
(\mathcal{K}^{+,\alpha}) = \eta(\varepsilon(\mathcal{K}^{+,\alpha}))$. -/
theorem kDressedPlus_mul_antipode_lTensor_comul (q α : 𝕜) :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedPlus q α) =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) := by
  rw [mapMatrix_mul_antipode_lTensor, counit_kDressedPlus]

/-- Right antipode compatibility $(\mu \circ (S \otimes \mathrm{id}) \circ \Delta)
(\mathcal{K}^{-,\alpha}) = \eta(\varepsilon(\mathcal{K}^{-,\alpha}))$. -/
theorem kDressedMinus_mul_antipode_rTensor_comul (q α : 𝕜) :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedMinus q α) =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) := by
  rw [mapMatrix_mul_antipode_rTensor, counit_kDressedMinus]

/-- Left antipode compatibility $(\mu \circ (\mathrm{id} \otimes S) \circ \Delta)
(\mathcal{K}^{-,\alpha}) = \eta(\varepsilon(\mathcal{K}^{-,\alpha}))$. -/
theorem kDressedMinus_mul_antipode_lTensor_comul (q α : 𝕜) :
    (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedMinus q α) =
      (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 α) := by
  rw [mapMatrix_mul_antipode_lTensor, counit_kDressedMinus]

end DressedKOperators

section DressedGl2

variable {𝕜 : Type*} [Field 𝕜]

/-! ### 4. Dressed $K$-operators and coaction in $U_q(\mathfrak{gl}_2)$ -/

/-- The dressed $K$-operators `kDressedPlus q α` and `kDressedMinus q α` satisfy both
the diagonal and mixed Freidel--Maillet equations for `(rMatrix q, rZero q)` when `q ≠ 0`. -/
theorem kDressed_freidelMaillet {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
        ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
        (kDressedPlus q α) (kDressedPlus q α) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
        ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
        (kDressedMinus q α) (kDressedMinus q α) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
        ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rZero q))
        (kDressedPlus q α) (kDressedMinus q α) :=
  ⟨isFreidelMailletPair_kDressedPlus α hq, isFreidelMailletPair_kDressedMinus α hq,
   isFreidelMailletPair_kDressedPlus_kDressedMinus α hq⟩

/-- Explicit entries of `kDressedPlus q α` with Cartan product `K₂ K₁⁻¹` in `(1, 1)`. -/
theorem kDressedPlus_entries (q α : 𝕜) :
    kDressedPlus q α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => UqGl2.k₁ q * UqGl2.k₂Inv q
      | 0, 1 => (q - q⁻¹) • (UqGl2.k₁ q * UqGl2.k₂Inv q * UqGl2.f q)
      | 1, 0 => algebraMap 𝕜 (UqGl2 𝕜 q) α
      | 1, 1 => UqGl2.k₂ q * UqGl2.k₁Inv q + (α * (q - q⁻¹)) • UqGl2.f q := by
  rw [kDressedPlus_eq_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [UqGl2.k₂_mul_k₁Inv]

/-- Explicit entries of `kDressedMinus q α` with Cartan product `K₂ K₁⁻¹` in `(1, 0)`. -/
theorem kDressedMinus_entries (q α : 𝕜) :
    kDressedMinus q α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => α • (UqGl2.k₂ q * UqGl2.k₁Inv q) -
          (q * (q - q⁻¹)) • (UqGl2.k₂ q * UqGl2.k₁Inv q * UqGl2.e q)
      | 1, 1 => 1 := by
  rw [kDressedMinus_eq_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [UqGl2.k₂_mul_k₁Inv]

/-- Coacted positive dressed $K$-operator $\bar{\mathcal{K}}^{+,\alpha} =
(\bar{\mathcal{L}}^{0,-})_{[2]} (\mathcal{K}^{+,\alpha})_{[1]} \Psi(\mathcal{L}^+)_{[2]}$. -/
def kBarDressedPlus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q) :=
  UqGl2.matMulTensor212 (lZeroMinusBar q) (kDressedPlus q α) (UqGl2.frtPsiLPlus q)

theorem kBarDressedPlus_def (q α : 𝕜) :
    kBarDressedPlus q α = UqGl2.matMulTensor212 (lZeroMinusBar q)
      (kDressedPlus q α) (UqGl2.frtPsiLPlus q) := rfl

/-- Coacted negative dressed $K$-operator $\bar{\mathcal{K}}^{-,\alpha} =
(\mathcal{L}^{0,+})_{[2]} (\mathcal{K}^{-,\alpha})_{[1]} \Psi(\mathcal{L}^-)_{[2]}$. -/
def kBarDressedMinus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q) :=
  UqGl2.matMulTensor212 (lZeroPlus q) (kDressedMinus q α) (UqGl2.frtPsiLMinus q)

theorem kBarDressedMinus_def (q α : 𝕜) :
    kBarDressedMinus q α = UqGl2.matMulTensor212 (lZeroPlus q)
      (kDressedMinus q α) (UqGl2.frtPsiLMinus q) := rfl

/-- Matrix coproduct identity $\Delta(\mathcal{K}^{+,\alpha}) = \bar{\mathcal{K}}^{+,\alpha}$. -/
theorem comul_kDressedPlus_eq_kBar (q α : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedPlus q α) =
      kBarDressedPlus q α := by rw [kBarDressedPlus_def, comul_kDressedPlus]

/-- Matrix coproduct identity $\Delta(\mathcal{K}^{-,\alpha}) = \bar{\mathcal{K}}^{-,\alpha}$. -/
theorem comul_kDressedMinus_eq_kBar (q α : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedMinus q α) =
      kBarDressedMinus q α := by rw [kBarDressedMinus_def, comul_kDressedMinus]

private lemma mapMatrix_comul_scalar (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (q : 𝕜) :
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).toRingHom.mapMatrix
        ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix M) =
      (algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix M := by
  ext p r; exact (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).commutes (M p r)

/-- Freidel--Maillet equation for `(kBarDressedPlus q α, kBarDressedPlus q α)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kBarDressedPlus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kBarDressedPlus q α) (kBarDressedPlus q α) := by
  have h := (isFreidelMailletPair_kDressedPlus α hq).map
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).toRingHom
  rwa [mapMatrix_comul_scalar, mapMatrix_comul_scalar, toRingHom_mapMatrix_aux,
    comul_kDressedPlus_eq_kBar] at h

/-- Freidel--Maillet equation for `(kBarDressedMinus q α, kBarDressedMinus q α)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kBarDressedMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kBarDressedMinus q α) (kBarDressedMinus q α) := by
  have h := (isFreidelMailletPair_kDressedMinus α hq).map
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).toRingHom
  rwa [mapMatrix_comul_scalar, mapMatrix_comul_scalar, toRingHom_mapMatrix_aux,
    comul_kDressedMinus_eq_kBar] at h

/-- Mixed Freidel--Maillet equation for `(kBarDressedPlus q α, kBarDressedMinus q α)` when
`q ≠ 0`. -/
theorem isFreidelMailletPair_kBarDressedPlus_kBarDressedMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (UqGl2 𝕜 q ⊗[𝕜] UqGl2 𝕜 q)).mapMatrix (rZero q))
      (kBarDressedPlus q α) (kBarDressedMinus q α) := by
  have h := (isFreidelMailletPair_kDressedPlus_kDressedMinus α hq).map
    (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).toRingHom
  rwa [mapMatrix_comul_scalar, mapMatrix_comul_scalar, toRingHom_mapMatrix_aux,
    toRingHom_mapMatrix_aux,
    comul_kDressedPlus_eq_kBar, comul_kDressedMinus_eq_kBar] at h

/-- Explicit `(0, 0)` entry of `kBarDressedPlus q α`. -/
theorem kBarDressedPlus_00 (q α : 𝕜) :
    kBarDressedPlus q α 0 0 =
      (UqGl2.k₁ q * UqGl2.k₂Inv q) ⊗ₜ[𝕜] (UqGl2.k₁ q * UqGl2.k₂Inv q) := by
  rw [kBarDressedPlus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [kDressedPlus_eq_matrix, UqGl2.k₂Inv_mul_k₁]

/-- Explicit `(0, 1)` entry of `kBarDressedPlus q α`. -/
theorem kBarDressedPlus_01 (q α : 𝕜) :
    kBarDressedPlus q α 0 1 =
      (UqGl2.k₁ q * UqGl2.k₂Inv q) ⊗ₜ[𝕜]
          ((q - q⁻¹) • (UqGl2.k₁ q * UqGl2.k₂Inv q * UqGl2.f q)) +
        ((q - q⁻¹) • (UqGl2.k₁ q * UqGl2.k₂Inv q * UqGl2.f q)) ⊗ₜ[𝕜] 1 := by
  rw [kBarDressedPlus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [lZeroMinusBar_00, lZeroMinusBar_01, UqGl2.frtPsiLPlus_01,
    UqGl2.frtPsiLPlus_11, zero_mul, TensorProduct.tmul_zero, Finset.sum_const_zero, add_zero,
    kDressedPlus_eq_matrix, Matrix.of_apply, mul_smul_comm, ← mul_assoc (UqGl2.k₂Inv q),
    UqGl2.k₂Inv_mul_k₁, UqGl2.k₂Inv_mul_k₂]

/-- Explicit `(1, 0)` entry of `kBarDressedPlus q α`. -/
theorem kBarDressedPlus_10 (q α : 𝕜) :
    kBarDressedPlus q α 1 0 = α • ((1 : UqGl2 𝕜 q) ⊗ₜ[𝕜] 1) := by
  rw [kBarDressedPlus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [kDressedPlus_eq_matrix, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- Explicit `(1, 1)` entry of `kBarDressedPlus q α`. -/
theorem kBarDressedPlus_11 (q α : 𝕜) :
    kBarDressedPlus q α 1 1 =
      (UqGl2.k₂ q * UqGl2.k₁Inv q + (α * (q - q⁻¹)) • UqGl2.f q - α • (1 : UqGl2 𝕜 q)) ⊗ₜ[𝕜]
          (UqGl2.k₂ q * UqGl2.k₁Inv q) +
        (1 : UqGl2 𝕜 q) ⊗ₜ[𝕜]
          (α • (UqGl2.k₂ q * UqGl2.k₁Inv q) + (α * (q - q⁻¹)) • UqGl2.f q) := by
  rw [kBarDressedPlus_def, UqGl2.matMulTensor212_apply]
  simp only [Fin.sum_univ_two, lZeroMinusBar_10, lZeroMinusBar_11,
    UqGl2.frtPsiLPlus_01, UqGl2.frtPsiLPlus_11, zero_mul, smul_zero, TensorProduct.tmul_zero,
    zero_add, kDressedPlus_eq_matrix, Matrix.of_apply, mul_smul_comm, UqGl2.k₁Inv_mul_k₁_mul,
    UqGl2.k₁Inv_mul_k₂, Algebra.algebraMap_eq_smul_one]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_add, smul_smul, mul_comm (q - q⁻¹) α]
  abel

/-- Explicit `(0, 0)` entry of `kBarDressedMinus q α`. -/
theorem kBarDressedMinus_00 (q α : 𝕜) :
    kBarDressedMinus q α 0 0 = (1 : UqGl2 𝕜 q) ⊗ₜ[𝕜] 1 := by
  rw [kBarDressedMinus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [kDressedMinus_eq_matrix]

/-- Explicit `(0, 1)` entry of `kBarDressedMinus q α`. -/
theorem kBarDressedMinus_01 (q α : 𝕜) : kBarDressedMinus q α 0 1 = 0 := by
  rw [kBarDressedMinus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [kDressedMinus_eq_matrix]

/-- Explicit `(1, 0)` entry of `kBarDressedMinus q α`. -/
theorem kBarDressedMinus_10 (q α : 𝕜) :
    kBarDressedMinus q α 1 0 =
      (α • (UqGl2.k₂ q * UqGl2.k₁Inv q - 1) -
          (q * (q - q⁻¹)) • (UqGl2.k₂ q * UqGl2.k₁Inv q * UqGl2.e q)) ⊗ₜ[𝕜]
          (UqGl2.k₂ q * UqGl2.k₁Inv q) +
        (1 : UqGl2 𝕜 q) ⊗ₜ[𝕜]
          (α • (UqGl2.k₂ q * UqGl2.k₁Inv q) -
            (q * (q - q⁻¹)) • (UqGl2.k₂ q * UqGl2.k₁Inv q * UqGl2.e q)) := by
  rw [kBarDressedMinus_def, UqGl2.matMulTensor212_apply]
  simp only [Fin.sum_univ_two, lZeroPlus_10, lZeroPlus_11, UqGl2.frtPsiLMinus_00,
    UqGl2.frtPsiLMinus_10, zero_mul, TensorProduct.tmul_zero, zero_add,
    kDressedMinus_eq_matrix, Matrix.of_apply, UqGl2.k₂_mul_k₁Inv]
  have hr : UqGl2.k₂ q * (-(q - q⁻¹) • (UqGl2.e q * UqGl2.k₁Inv q)) =
      -((q * (q - q⁻¹)) • (UqGl2.k₁Inv q * UqGl2.k₂ q * UqGl2.e q)) := by
    rw [neg_smul, mul_neg, mul_smul_comm, UqGl2.e_mul_k₁Inv, mul_smul_comm,
      ← mul_assoc (UqGl2.k₂ q), UqGl2.k₂_mul_k₁Inv, smul_smul, mul_comm (q - q⁻¹) q, mul_assoc]
  rw [hr]
  simp only [TensorProduct.tmul_neg, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub]
  abel

/-- Explicit `(1, 1)` entry of `kBarDressedMinus q α`. -/
theorem kBarDressedMinus_11 (q α : 𝕜) :
    kBarDressedMinus q α 1 1 = (1 : UqGl2 𝕜 q) ⊗ₜ[𝕜] 1 := by
  rw [kBarDressedMinus_def, UqGl2.matMulTensor212_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [kDressedMinus_eq_matrix]

/-- Counit identities $\varepsilon(\mathcal{K}^{\pm,\alpha}) = \mathcal{K}^{0,\alpha}$. -/
theorem kDressed_counit_compat (q α : 𝕜) :
    (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedPlus q α) =
        kZeroAlpha 𝕜 α ∧
      (Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedMinus q α) =
        kZeroAlpha 𝕜 α :=
  ⟨counit_kDressedPlus q α, counit_kDressedMinus q α⟩

/-- Antipode compatibility $(\mu \circ (\mathrm{id} \otimes S) \circ \Delta)
(\mathcal{K}^{\pm,\alpha}) = (\mu \circ (S \otimes \mathrm{id}) \circ \Delta)
(\mathcal{K}^{\pm,\alpha}) = \eta(\varepsilon(\mathcal{K}^{\pm,\alpha}))$. -/
theorem kDressed_antipode_compat (q α : 𝕜) :
    ((LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedPlus q α) =
        (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
          (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
        (kDressedPlus q α) ∧
      (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
        (kDressedPlus q α) =
          (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
            ((Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedPlus q α))) ∧
    ((LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kDressedMinus q α) =
        (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
          (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
        (kDressedMinus q α) ∧
      (LinearMap.mul' 𝕜 (UqGl2 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (UqGl2 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
        (kDressedMinus q α) =
          (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix
            ((Bialgebra.counitAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix (kDressedMinus q α))) :=
  ⟨⟨(kDressedPlus_mul_antipode_lTensor_comul q α).trans
      (kDressedPlus_mul_antipode_rTensor_comul q α).symm,
    (kDressedPlus_mul_antipode_rTensor_comul q α).trans
      (congrArg _ (counit_kDressedPlus q α).symm)⟩,
   ⟨(kDressedMinus_mul_antipode_lTensor_comul q α).trans
      (kDressedMinus_mul_antipode_rTensor_comul q α).symm,
    (kDressedMinus_mul_antipode_rTensor_comul q α).trans
      (congrArg _ (counit_kDressedMinus q α).symm)⟩⟩

end DressedGl2

section UqSl2KOperators

variable {𝕜 : Type*} [Field 𝕜]

/-! ### 5. Chevalley and equitable $K$-operators of $U_q(\mathfrak{sl}_2)$ -/

/-- Positive Chevalley $K$-operator $\mathcal{K}_c^+$. -/
def kChevPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Chevalley 𝕜 q) :=
  UqGl2.triUpperMat (QuantumGroup.chevK q)
    ((q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q)) (QuantumGroup.chevKInv q)

theorem kChevPlus_def (q : 𝕜) : kChevPlus q = UqGl2.triUpperMat (QuantumGroup.chevK q)
    ((q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q)) (QuantumGroup.chevKInv q) := rfl
@[simp] theorem kChevPlus_00 (q : 𝕜) : kChevPlus q 0 0 = QuantumGroup.chevK q := rfl
@[simp] theorem kChevPlus_01 (q : 𝕜) :
    kChevPlus q 0 1 = (q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q) := rfl
@[simp] theorem kChevPlus_10 (q : 𝕜) : kChevPlus q 1 0 = 0 := rfl
@[simp] theorem kChevPlus_11 (q : 𝕜) : kChevPlus q 1 1 = QuantumGroup.chevKInv q := rfl

/-- Negative Chevalley $K$-operator $\mathcal{K}_c^-$. -/
def kChevMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Chevalley 𝕜 q) :=
  UqGl2.triLowerMat 1 (-(q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q)) 1

theorem kChevMinus_def (q : 𝕜) : kChevMinus q = UqGl2.triLowerMat 1
    (-(q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q)) 1 := rfl
@[simp] theorem kChevMinus_00 (q : 𝕜) : kChevMinus q 0 0 = 1 := rfl
@[simp] theorem kChevMinus_01 (q : 𝕜) : kChevMinus q 0 1 = 0 := rfl
@[simp] theorem kChevMinus_10 (q : 𝕜) :
    kChevMinus q 1 0 = -(q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q) := rfl
@[simp] theorem kChevMinus_11 (q : 𝕜) : kChevMinus q 1 1 = 1 := rfl

/-- Restricted positive $K$-operator $(\mathcal{K}^{+,\alpha})|_{U_q(\mathfrak{sl}_2)}$. -/
def kChevAlphaPlus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Chevalley 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => QuantumGroup.chevK q
    | 0, 1 => (q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q)
    | 1, 0 => algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q) α
    | 1, 1 => QuantumGroup.chevKInv q + (α * (q - q⁻¹)) • QuantumGroup.chevF q

theorem kChevAlphaPlus_def (q α : 𝕜) : kChevAlphaPlus q α = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => QuantumGroup.chevK q
    | 0, 1 => (q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q)
    | 1, 0 => algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q) α
    | 1, 1 => QuantumGroup.chevKInv q + (α * (q - q⁻¹)) • QuantumGroup.chevF q := rfl
@[simp] theorem kChevAlphaPlus_00 (q α : 𝕜) :
    kChevAlphaPlus q α 0 0 = QuantumGroup.chevK q := rfl
@[simp] theorem kChevAlphaPlus_01 (q α : 𝕜) :
    kChevAlphaPlus q α 0 1 = (q - q⁻¹) • (QuantumGroup.chevK q * QuantumGroup.chevF q) := rfl
@[simp] theorem kChevAlphaPlus_10 (q α : 𝕜) :
    kChevAlphaPlus q α 1 0 = algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q) α := rfl
@[simp] theorem kChevAlphaPlus_11 (q α : 𝕜) :
    kChevAlphaPlus q α 1 1 =
      QuantumGroup.chevKInv q + (α * (q - q⁻¹)) • QuantumGroup.chevF q := rfl

/-- Restricted negative $K$-operator $(\mathcal{K}^{-,\alpha})|_{U_q(\mathfrak{sl}_2)}$. -/
def kChevAlphaMinus (q α : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Chevalley 𝕜 q) :=
  UqGl2.triLowerMat 1
    (α • QuantumGroup.chevKInv q -
      (q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q)) 1

theorem kChevAlphaMinus_def (q α : 𝕜) : kChevAlphaMinus q α = UqGl2.triLowerMat 1
    (α • QuantumGroup.chevKInv q -
      (q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q)) 1 := rfl
@[simp] theorem kChevAlphaMinus_00 (q α : 𝕜) : kChevAlphaMinus q α 0 0 = 1 := rfl
@[simp] theorem kChevAlphaMinus_01 (q α : 𝕜) : kChevAlphaMinus q α 0 1 = 0 := rfl
@[simp] theorem kChevAlphaMinus_10 (q α : 𝕜) :
    kChevAlphaMinus q α 1 0 = α • QuantumGroup.chevKInv q -
      (q * (q - q⁻¹)) • (QuantumGroup.chevKInv q * QuantumGroup.chevE q) := rfl
@[simp] theorem kChevAlphaMinus_11 (q α : 𝕜) : kChevAlphaMinus q α 1 1 = 1 := rfl

/-- Specializing `kChevAlphaPlus q α` at `α = 0` yields `kChevPlus q`. -/
@[simp] theorem kChevAlphaPlus_zero (q : 𝕜) : kChevAlphaPlus q 0 = kChevPlus q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Specializing `kChevAlphaMinus q α` at `α = 0` yields `kChevMinus q`. -/
@[simp] theorem kChevAlphaMinus_zero (q : 𝕜) : kChevAlphaMinus q 0 = kChevMinus q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_smul]

/-- `QuantumGroup.chevalleyToUqGl2 q` sends `kChevAlphaPlus q α` to `kDressedPlus q α`. -/
theorem chevalleyToUqGl2_mapMatrix_kChevAlphaPlus (q α : 𝕜) :
    (QuantumGroup.chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevAlphaPlus q α) =
      kDressedPlus q α := by
  rw [kDressedPlus_eq_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [AlgHomClass.commutes]

/-- `QuantumGroup.chevalleyToUqGl2 q` sends `kChevAlphaMinus q α` to
`kDressedMinus q α`. -/
theorem chevalleyToUqGl2_mapMatrix_kChevAlphaMinus (q α : 𝕜) :
    (QuantumGroup.chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevAlphaMinus q α) =
      kDressedMinus q α := by
  rw [kDressedMinus_eq_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `QuantumGroup.chevalleyToUqGl2 q` sends `kChevPlus q` to `kDressedPlus q 0`. -/
theorem chevalleyToUqGl2_mapMatrix_kChevPlus (q : 𝕜) :
    (QuantumGroup.chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevPlus q) =
      kDressedPlus q 0 := by
  rw [← kChevAlphaPlus_zero, chevalleyToUqGl2_mapMatrix_kChevAlphaPlus]

/-- `QuantumGroup.chevalleyToUqGl2 q` sends `kChevMinus q` to `kDressedMinus q 0`. -/
theorem chevalleyToUqGl2_mapMatrix_kChevMinus (q : 𝕜) :
    (QuantumGroup.chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevMinus q) =
      kDressedMinus q 0 := by
  rw [← kChevAlphaMinus_zero, chevalleyToUqGl2_mapMatrix_kChevAlphaMinus]

/-- Positive equitable $K$-operator $\mathcal{K}_e^+ =
\begin{pmatrix} X & X Y - 1 \\ 1 & Y \end{pmatrix}$. -/
def kEqPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => QuantumGroup.eqX q
    | 0, 1 => QuantumGroup.eqX q * QuantumGroup.eqY q - 1
    | 1, 0 => 1
    | 1, 1 => QuantumGroup.eqY q

theorem kEqPlus_def (q : 𝕜) : kEqPlus q = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => QuantumGroup.eqX q
    | 0, 1 => QuantumGroup.eqX q * QuantumGroup.eqY q - 1
    | 1, 0 => 1
    | 1, 1 => QuantumGroup.eqY q := rfl
@[simp] theorem kEqPlus_00 (q : 𝕜) : kEqPlus q 0 0 = QuantumGroup.eqX q := rfl
@[simp] theorem kEqPlus_01 (q : 𝕜) :
    kEqPlus q 0 1 = QuantumGroup.eqX q * QuantumGroup.eqY q - 1 := rfl
@[simp] theorem kEqPlus_10 (q : 𝕜) : kEqPlus q 1 0 = 1 := rfl
@[simp] theorem kEqPlus_11 (q : 𝕜) : kEqPlus q 1 1 = QuantumGroup.eqY q := rfl

/-- Negative equitable $K$-operator $\mathcal{K}_e^- =
\begin{pmatrix} 1 & 0 \\ Z & 1 \end{pmatrix}$. -/
def kEqMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (QuantumGroup.Equitable 𝕜 q) :=
  UqGl2.triLowerMat 1 (QuantumGroup.eqZ q) 1

theorem kEqMinus_def (q : 𝕜) : kEqMinus q = UqGl2.triLowerMat 1 (QuantumGroup.eqZ q) 1 := rfl
@[simp] theorem kEqMinus_00 (q : 𝕜) : kEqMinus q 0 0 = 1 := rfl
@[simp] theorem kEqMinus_01 (q : 𝕜) : kEqMinus q 0 1 = 0 := rfl
@[simp] theorem kEqMinus_10 (q : 𝕜) : kEqMinus q 1 0 = QuantumGroup.eqZ q := rfl
@[simp] theorem kEqMinus_11 (q : 𝕜) : kEqMinus q 1 1 = 1 := rfl

/-- Under `QuantumGroup.equitableEquivChevalley hq hqd`, `kEqPlus q` maps to
`kChevAlphaPlus q 1`. -/
theorem equitableEquivChevalley_mapMatrix_kEqPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (QuantumGroup.equitableEquivChevalley hq hqd).toAlgHom.mapMatrix (kEqPlus q) =
      kChevAlphaPlus q 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]

/-- Under `(QuantumGroup.equitableEquivChevalley hq hqd).symm`, `kChevAlphaPlus q 1` maps back
to `kEqPlus q`. -/
theorem equitableEquivChevalley_symm_mapMatrix_kChevAlphaPlus {q : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    (QuantumGroup.equitableEquivChevalley hq hqd).symm.toAlgHom.mapMatrix
        (kChevAlphaPlus q 1) = kEqPlus q := by
  rw [← equitableEquivChevalley_mapMatrix_kEqPlus hq hqd]; ext i j; simp

/-- Under `QuantumGroup.equitableEquivChevalley hq hqd`, `kEqMinus q` maps to
`kChevAlphaMinus q 1`. -/
theorem equitableEquivChevalley_mapMatrix_kEqMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (QuantumGroup.equitableEquivChevalley hq hqd).toAlgHom.mapMatrix (kEqMinus q) =
      kChevAlphaMinus q 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Under `(QuantumGroup.equitableEquivChevalley hq hqd).symm`, `kChevAlphaMinus q 1` maps back
to `kEqMinus q`. -/
theorem equitableEquivChevalley_symm_mapMatrix_kChevAlphaMinus {q : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    (QuantumGroup.equitableEquivChevalley hq hqd).symm.toAlgHom.mapMatrix
        (kChevAlphaMinus q 1) = kEqMinus q := by
  rw [← equitableEquivChevalley_mapMatrix_kEqMinus hq hqd]; ext i j; simp

private lemma ne_zero_of_sub_inv_ne_zero {q : 𝕜} (h : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl; simp at h

/-- `QuantumGroup.equitableToUqGl2 q` sends `kEqPlus q` to `kDressedPlus q 1`. -/
theorem equitableToUqGl2_mapMatrix_kEqPlus (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (QuantumGroup.equitableToUqGl2 q).toAlgHom.mapMatrix (kEqPlus q) =
      kDressedPlus q 1 := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  rw [← chevalleyToUqGl2_mapMatrix_kChevAlphaPlus q 1,
    ← equitableEquivChevalley_mapMatrix_kEqPlus (ne_zero_of_sub_inv_ne_zero hqd) hqd]
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, BialgHom.coe_toAlgHom,
    QuantumGroup.equitableToUqGl2_apply]
  rfl

/-- `QuantumGroup.equitableToUqGl2 q` sends `kEqMinus q` to `kDressedMinus q 1`. -/
theorem equitableToUqGl2_mapMatrix_kEqMinus (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (QuantumGroup.equitableToUqGl2 q).toAlgHom.mapMatrix (kEqMinus q) =
      kDressedMinus q 1 := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  rw [← chevalleyToUqGl2_mapMatrix_kChevAlphaMinus q 1,
    ← equitableEquivChevalley_mapMatrix_kEqMinus (ne_zero_of_sub_inv_ne_zero hqd) hqd]
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, BialgHom.coe_toAlgHom,
    QuantumGroup.equitableToUqGl2_apply]
  rfl

/-- Backward transfer of `IsFreidelMailletPair` along an injective `𝕜`-algebra map. -/
theorem isFreidelMailletPair_of_algHom_injective {A B : Type*} [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (hφ : Function.Injective φ)
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix R)
      ((algebraMap 𝕜 B).mapMatrix R') (φ.mapMatrix K) (φ.mapMatrix K')) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix R) ((algebraMap 𝕜 A).mapMatrix R')
      K K' := by
  have h1 : φ.mapMatrix (UqGl2.leg1 K) = UqGl2.leg1 (φ.mapMatrix K) := by
    ext p r; by_cases hp : p.2 = r.2 <;> simp [UqGl2.leg1_apply, hp]
  have h2 : φ.mapMatrix (UqGl2.leg2 K') = UqGl2.leg2 (φ.mapMatrix K') := by
    ext p r; by_cases hp : p.1 = r.1 <;> simp [UqGl2.leg2_apply, hp]
  have hR : φ.mapMatrix ((algebraMap 𝕜 A).mapMatrix R) = (algebraMap 𝕜 B).mapMatrix R := by
    ext p r; exact φ.commutes (R p r)
  have hR' : φ.mapMatrix ((algebraMap 𝕜 A).mapMatrix R') = (algebraMap 𝕜 B).mapMatrix R' := by
    ext p r; exact φ.commutes (R' p r)
  have hlhs : φ.mapMatrix ((algebraMap 𝕜 A).mapMatrix R * UqGl2.leg1 K *
      (algebraMap 𝕜 A).mapMatrix R' * UqGl2.leg2 K') =
      (algebraMap 𝕜 B).mapMatrix R * UqGl2.leg1 (φ.mapMatrix K) *
        (algebraMap 𝕜 B).mapMatrix R' * UqGl2.leg2 (φ.mapMatrix K') := by
    simp only [map_mul, hR, hR', h1, h2]
  have hrhs : φ.mapMatrix (UqGl2.leg2 K' * (algebraMap 𝕜 A).mapMatrix R' *
      UqGl2.leg1 K * (algebraMap 𝕜 A).mapMatrix R) =
      UqGl2.leg2 (φ.mapMatrix K') * (algebraMap 𝕜 B).mapMatrix R' *
        UqGl2.leg1 (φ.mapMatrix K) * (algebraMap 𝕜 B).mapMatrix R := by
    simp only [map_mul, hR, hR', h1, h2]
  rw [isFreidelMailletPair_iff] at h ⊢
  ext p r; exact hφ (congrFun (congrFun (hlhs.trans (h.trans hrhs.symm)) p) r)

/-- Freidel--Maillet equation for `(kChevAlphaPlus q α, kChevAlphaPlus q α)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevAlphaPlus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevAlphaPlus q α) (kChevAlphaPlus q α) := by
  refine isFreidelMailletPair_of_algHom_injective (QuantumGroup.chevalleyToUqGl2 q).toAlgHom
    (QuantumGroup.chevalleyToUqGl2_injective q) ?_
  rw [chevalleyToUqGl2_mapMatrix_kChevAlphaPlus]; exact isFreidelMailletPair_kDressedPlus α hq

/-- Freidel--Maillet equation for `(kChevAlphaMinus q α, kChevAlphaMinus q α)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevAlphaMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevAlphaMinus q α) (kChevAlphaMinus q α) := by
  refine isFreidelMailletPair_of_algHom_injective (QuantumGroup.chevalleyToUqGl2 q).toAlgHom
    (QuantumGroup.chevalleyToUqGl2_injective q) ?_
  rw [chevalleyToUqGl2_mapMatrix_kChevAlphaMinus]
  exact isFreidelMailletPair_kDressedMinus α hq

/-- Mixed Freidel--Maillet equation for `(kChevAlphaPlus q α, kChevAlphaMinus q α)`. -/
theorem isFreidelMailletPair_kChevAlphaPlus_kChevAlphaMinus {q : 𝕜} (α : 𝕜) (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevAlphaPlus q α) (kChevAlphaMinus q α) := by
  refine isFreidelMailletPair_of_algHom_injective (QuantumGroup.chevalleyToUqGl2 q).toAlgHom
    (QuantumGroup.chevalleyToUqGl2_injective q) ?_
  rw [chevalleyToUqGl2_mapMatrix_kChevAlphaPlus, chevalleyToUqGl2_mapMatrix_kChevAlphaMinus]
  exact isFreidelMailletPair_kDressedPlus_kDressedMinus α hq

/-- Freidel--Maillet equation for `(kChevPlus q, kChevPlus q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevPlus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevPlus q) (kChevPlus q) := by
  rw [← kChevAlphaPlus_zero q]; exact isFreidelMailletPair_kChevAlphaPlus 0 hq

/-- Freidel--Maillet equation for `(kChevMinus q, kChevMinus q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevMinus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevMinus q) (kChevMinus q) := by
  rw [← kChevAlphaMinus_zero q]; exact isFreidelMailletPair_kChevAlphaMinus 0 hq

/-- Mixed Freidel--Maillet equation for `(kChevPlus q, kChevMinus q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevPlus_kChevMinus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevPlus q) (kChevMinus q) := by
  rw [← kChevAlphaPlus_zero q, ← kChevAlphaMinus_zero q]
  exact isFreidelMailletPair_kChevAlphaPlus_kChevAlphaMinus 0 hq

/-- Freidel--Maillet equation for `(kEqPlus q, kEqPlus q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (rZero q))
      (kEqPlus q) (kEqPlus q) := by
  refine isFreidelMailletPair_of_algHom_injective
    (QuantumGroup.equitableEquivChevalley hq hqd).toAlgHom
    (QuantumGroup.equitableEquivChevalley hq hqd).injective ?_
  rw [equitableEquivChevalley_mapMatrix_kEqPlus hq hqd]
  exact isFreidelMailletPair_kChevAlphaPlus 1 hq

/-- Freidel--Maillet equation for `(kEqMinus q, kEqMinus q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (rZero q))
      (kEqMinus q) (kEqMinus q) := by
  refine isFreidelMailletPair_of_algHom_injective
    (QuantumGroup.equitableEquivChevalley hq hqd).toAlgHom
    (QuantumGroup.equitableEquivChevalley hq hqd).injective ?_
  rw [equitableEquivChevalley_mapMatrix_kEqMinus hq hqd]
  exact isFreidelMailletPair_kChevAlphaMinus 1 hq

/-- Mixed Freidel--Maillet equation for `(kEqPlus q, kEqMinus q)` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqPlus_kEqMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (UqGl2.rMatrix q))
      ((algebraMap 𝕜 (QuantumGroup.Equitable 𝕜 q)).mapMatrix (rZero q))
      (kEqPlus q) (kEqMinus q) := by
  refine isFreidelMailletPair_of_algHom_injective
    (QuantumGroup.equitableEquivChevalley hq hqd).toAlgHom
    (QuantumGroup.equitableEquivChevalley hq hqd).injective ?_
  rw [equitableEquivChevalley_mapMatrix_kEqPlus hq hqd,
    equitableEquivChevalley_mapMatrix_kEqMinus hq hqd]
  exact isFreidelMailletPair_kChevAlphaPlus_kChevAlphaMinus 1 hq

end UqSl2KOperators

end Papers.arxiv_2106_11715
