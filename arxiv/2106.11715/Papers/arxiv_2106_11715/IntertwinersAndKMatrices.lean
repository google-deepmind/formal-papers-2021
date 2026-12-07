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

public import Papers.arxiv_2106_11715.Defs
public import Papers.arxiv_2106_11715.KOperators

import Mathlib.Tactic

/-!
# Intertwining Relations for $K$-Operators and Constant $K$-Matrices of $U_q(\mathfrak{sl}_2)$

This module formalizes Subsections 3.4 and 3.5 of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 1298--1451) under standard Lean axioms.

## Main declarations

* `leftRepComul`, `leftRepComulOp`: algebra homomorphisms $(\rho \otimes \mathrm{id})\Delta$
  and $(\rho \otimes \mathrm{id})\Delta'$ on any `𝕜`-bialgebra `H`.
* `uqGl2Quot_intertwines_lPlusQuot`, `uqGl2Quot_intertwines_lMinusQuot`,
  `drinfeldTwistHalfQuot`, `chevalleyToUqGl2Quot_mapMatrix_kChevPlus`,
  `chevalleyToUqGl2Quot_mapMatrix_kChevMinus`, `drinfeldTwistHalfQuot_conj_leftRepComul`:
  $\mathcal{L}^\pm|_{U'_q(\mathfrak{sl}_2)}$ intertwining and Drinfeld-twist factorization.
* `chevTildeDeltaHalf`, `eqTildeDeltaHalf`, `borelDeltaPrimeHalf`, `borelTildeDeltaHalf`,
  `borelKOperator`, and their intertwining theorems `chevTildeDeltaHalf_intertwines_kChevPlus`,
  `chevTildeDeltaHalf_intertwines_kChevMinus`, `eqTildeDeltaHalf_intertwines_kEqPlus`,
  `eqTildeDeltaHalf_intertwines_kEqMinus`, `borelTildeDeltaHalf_intertwines`.
* `rMatrix_eq_smul_evalQuotFund_lPlusQuot`, `rMatrix21_inv_eq_smul_evalQuotFund_lMinusQuot`,
  `isScalarFreidelMailletPair_of_algHom`, `isScalarFreidelMailletPair_chevalleyLadder`,
  `isScalarFreidelMailletPair_equitableLadder`, `isScalarFreidelMailletPair_tauCetiLadder`,
  `kEqBorel`, `kEqRotX`, `kEqPlusSpinHalf`, `kEqMinusSpinHalf`, `kBorelSpinHalf`,
  `kRotXSpinHalf`, and `isScalarFreidelMailletPair_spinHalf_equitable`.

## Source correspondence

Corresponds to `main.tex`:
* Subsection 3.4 (`\label{sec:intert}`, `(3.59)`--`(3.66)`, lines 1298--1372): Sections 1--3 below.
* Subsection 3.5 (`\label{RfromL}`,
  `(3.67)`--`(3.71)`, lines 1373--1451): Section 4 below.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

/-! ### 1. First-leg representation comultiplication maps $(\rho \otimes \mathrm{id})\Delta$ and
$(\rho \otimes \mathrm{id})\Delta'$ -/

section LeftRepComul

private def scalarMatAlgHom (𝕜 H : Type*) [CommSemiring 𝕜] [Semiring H] [Algebra 𝕜 H] :
    H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) H where
  toRingHom := Matrix.scalar (Fin 2)
  commutes' c := by
    ext i j; by_cases hij : i = j <;> [subst hij; skip] <;>
      simp [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply, *]

/-- Canonical algebra homomorphism $M_2(\Bbbk) \otimes_{\Bbbk} H \to M_2(H)$ sending
$M \otimes h$ to the matrix $(M_{i,j} \cdot h)_{i,j}$. -/
def matTensorAlgHom (𝕜 H : Type*) [CommSemiring 𝕜] [Semiring H] [Algebra 𝕜 H] :
    Matrix (Fin 2) (Fin 2) 𝕜 ⊗[𝕜] H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) H :=
  Algebra.TensorProduct.lift (Algebra.ofId 𝕜 H).mapMatrix (scalarMatAlgHom 𝕜 H) fun M h ↦ by
    ext i j; simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.ofId_apply,
      scalarMatAlgHom, AlgHom.coe_mk, Matrix.scalar_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    exact Algebra.commutes (M i j) h

@[simp] theorem matTensorAlgHom_tmul {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H] [Algebra 𝕜 H]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) (h : H) (i j : Fin 2) :
    matTensorAlgHom 𝕜 H (M ⊗ₜ[𝕜] h) i j = M i j • h := by
  simp [matTensorAlgHom, scalarMatAlgHom, Matrix.scalar_apply, Matrix.mul_diagonal,
    Algebra.smul_def]

/-- Algebra homomorphism $(\rho \otimes \mathrm{id}) \circ \Delta : H \to M_2(H)$ applying a
$2 \times 2$ representation $\rho$ to the first tensor factor of $\Delta$. -/
noncomputable def leftRepComul {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H] [Bialgebra 𝕜 H]
    (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) H :=
  (matTensorAlgHom 𝕜 H).comp
    ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H)).comp (Bialgebra.comulAlgHom 𝕜 H))
theorem leftRepComul_def {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H] [Bialgebra 𝕜 H]
    (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) :
    leftRepComul ρ = (matTensorAlgHom 𝕜 H).comp
      ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H)).comp (Bialgebra.comulAlgHom 𝕜 H)) := by rfl

/-- Algebra homomorphism $(\rho \otimes \mathrm{id}) \circ \Delta' : H \to M_2(H)$ applying a
$2 \times 2$ representation $\rho$ to the first tensor factor of the opposite coproduct
$\Delta' = \sigma \circ \Delta$. -/
noncomputable def leftRepComulOp {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H] [Bialgebra 𝕜 H]
    (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) H :=
  (matTensorAlgHom 𝕜 H).comp ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H)).comp
    ((Algebra.TensorProduct.comm 𝕜 H H).toAlgHom.comp (Bialgebra.comulAlgHom 𝕜 H)))
theorem leftRepComulOp_def {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H] [Bialgebra 𝕜 H]
    (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) :
    leftRepComulOp ρ = (matTensorAlgHom 𝕜 H).comp
      ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H)).comp
        ((Algebra.TensorProduct.comm 𝕜 H H).toAlgHom.comp (Bialgebra.comulAlgHom 𝕜 H))) := by rfl

private lemma leftRepComul_of_comul_eq {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H]
    [Bialgebra 𝕜 H] (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) {x a₁ b₁ a₂ b₂ : H}
    (hx : Coalgebra.comul (R := 𝕜) x = a₁ ⊗ₜ[𝕜] b₁ + a₂ ⊗ₜ[𝕜] b₂) :
    leftRepComul ρ x = Matrix.of fun i j ↦ ρ a₁ i j • b₁ + ρ a₂ i j • b₂ := by
  ext i j; simp only [leftRepComul_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hx,
    map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Matrix.add_apply,
    matTensorAlgHom_tmul, Matrix.of_apply]
private lemma leftRepComul_of_grouplike {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H]
    [Bialgebra 𝕜 H] (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) {x a b : H}
    (hx : Coalgebra.comul (R := 𝕜) x = a ⊗ₜ[𝕜] b) :
    leftRepComul ρ x = Matrix.of fun i j ↦ ρ a i j • b := by
  ext i j; simp only [leftRepComul_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hx,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, matTensorAlgHom_tmul, Matrix.of_apply]
private lemma leftRepComulOp_of_comul_eq {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H]
    [Bialgebra 𝕜 H] (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) {x a₁ b₁ a₂ b₂ : H}
    (hx : Coalgebra.comul (R := 𝕜) x = a₁ ⊗ₜ[𝕜] b₁ + a₂ ⊗ₜ[𝕜] b₂) :
    leftRepComulOp ρ x = Matrix.of fun i j ↦ ρ b₁ i j • a₁ + ρ b₂ i j • a₂ := by
  ext i j; simp only [leftRepComulOp_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hx,
    map_add, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Matrix.add_apply, matTensorAlgHom_tmul,
    Matrix.of_apply]
private lemma leftRepComulOp_of_grouplike {𝕜 H : Type*} [CommSemiring 𝕜] [Semiring H]
    [Bialgebra 𝕜 H] (ρ : H →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) {x a b : H}
    (hx : Coalgebra.comul (R := 𝕜) x = a ⊗ₜ[𝕜] b) :
    leftRepComulOp ρ x = Matrix.of fun i j ↦ ρ b i j • a := by
  ext i j; simp only [leftRepComulOp_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hx,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, matTensorAlgHom_tmul, Matrix.of_apply]

private lemma intertwines_algebraMap {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Semiring B] [Algebra 𝕜 B] (φ ψ : A →ₐ[𝕜] B) (K : B) (c : 𝕜) :
    φ (algebraMap 𝕜 A c) * K = K * ψ (algebraMap 𝕜 A c) := by
  rw [φ.commutes, ψ.commutes, Algebra.commutes]
private lemma intertwines_add {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Semiring B] [Algebra 𝕜 B] (φ ψ : A →ₐ[𝕜] B) (K : B) {a b : A}
    (ha : φ a * K = K * ψ a) (hb : φ b * K = K * ψ b) :
    φ (a + b) * K = K * ψ (a + b) := by rw [map_add, map_add, add_mul, mul_add, ha, hb]
private lemma intertwines_mul {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [Semiring B] [Algebra 𝕜 B] (φ ψ : A →ₐ[𝕜] B) (K : B) {a b : A}
    (ha : φ a * K = K * ψ a) (hb : φ b * K = K * ψ b) :
    φ (a * b) * K = K * ψ (a * b) := by
  rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
private lemma intertwines_inv_of_mul_eq_one {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B] (φ ψ : A →ₐ[𝕜] B) (K : B) {u v : A}
    (huv : u * v = 1) (hvu : v * u = 1) (hu : φ u * K = K * ψ u) :
    φ v * K = K * ψ v := by
  have h1 : ψ u * ψ v = 1 := by rw [← map_mul, huv, map_one]
  have h2 : φ v * φ u = 1 := by rw [← map_mul, hvu, map_one]
  rw [← mul_one (φ v * K), ← h1, ← mul_assoc, mul_assoc (φ v), ← hu, ← mul_assoc (φ v), h2,
    one_mul]

private lemma mapMatrix_leftRepComulOp {𝕜 H₁ H₂ : Type*} [CommSemiring 𝕜] [Semiring H₁]
    [Bialgebra 𝕜 H₁] [Semiring H₂] [Bialgebra 𝕜 H₂] (f : H₁ →ₐc[𝕜] H₂)
    (ρ : H₂ →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) (x : H₁) :
    f.toAlgHom.mapMatrix (leftRepComulOp (ρ.comp f.toAlgHom) x) = leftRepComulOp ρ (f x) := by
  have h1 : f.toAlgHom.mapMatrix.comp ((matTensorAlgHom 𝕜 H₁).comp
      ((Algebra.TensorProduct.map (ρ.comp f.toAlgHom) (AlgHom.id 𝕜 H₁)).comp
        (Algebra.TensorProduct.comm 𝕜 H₁ H₁).toAlgHom)) =
      ((matTensorAlgHom 𝕜 H₂).comp ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H₂)).comp
        (Algebra.TensorProduct.comm 𝕜 H₂ H₂).toAlgHom)).comp
        (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom) := by ext <;> simp
  have hx := AlgHom.congr_fun h1 (Coalgebra.comul (R := 𝕜) x)
  have hc := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) x
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, BialgHom.coe_toAlgHom] at hx hc
  change f.toAlgHom.mapMatrix ((matTensorAlgHom 𝕜 H₁)
      ((Algebra.TensorProduct.map (ρ.comp f.toAlgHom) (AlgHom.id 𝕜 H₁))
        ((Algebra.TensorProduct.comm 𝕜 H₁ H₁) (Coalgebra.comul (R := 𝕜) x)))) =
    (matTensorAlgHom 𝕜 H₂) ((Algebra.TensorProduct.map ρ (AlgHom.id 𝕜 H₂))
      ((Algebra.TensorProduct.comm 𝕜 H₂ H₂) (Coalgebra.comul (R := 𝕜) (f x))))
  rwa [← hc]

end LeftRepComul

/-! ### 2. Spin-$1/2$ comultiplication actions and $\mathcal{L}^\pm|_{U'_q(\mathfrak{sl}_2)}$
intertwining -/

section UqGl2QuotIntertwining

variable {𝕜 : Type*} [Field 𝕜]

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma quotMk_comul_k₁ (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (quotMk q (k₁ q)) =
      quotMk q (k₁ q) ⊗ₜ[𝕜] quotMk q (k₁ q) := by rw [quotMk_comul, comul_k₁]; rfl
private lemma quotMk_comul_k₁Inv (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (quotMk q (k₁Inv q)) =
      quotMk q (k₁Inv q) ⊗ₜ[𝕜] quotMk q (k₁Inv q) := by rw [quotMk_comul, comul_k₁Inv]; rfl
private lemma quotMk_comul_e_sq (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (quotMk q (e q)) =
      quotMk q (e q) ⊗ₜ[𝕜] 1 + (quotMk q (k₁ q) ^ 2) ⊗ₜ[𝕜] quotMk q (e q) := by
  rw [quotMk_comul, comul_e, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp [quotMk_k₂Inv_eq_k₁, ← sq]
private lemma quotMk_comul_f_sq (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (quotMk q (f q)) =
      quotMk q (f q) ⊗ₜ[𝕜] (quotMk q (k₁Inv q) ^ 2) + 1 ⊗ₜ[𝕜] quotMk q (f q) := by
  rw [quotMk_comul, comul_f, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp [quotMk_k₂_eq_k₁Inv, ← sq]
private lemma evalQuotFund_k₁_sq {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₁ q) ^ 2) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then q⁻¹ else 0 := by
  rw [map_pow, sq, evalQuotFund_quotMk_k₁]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← hqh, sq]
private lemma evalQuotFund_k₁Inv_sq {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    evalQuotFund qh hqh hq hqd (quotMk q (k₁Inv q) ^ 2) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then q else 0 := by
  rw [map_pow, sq, evalQuotFund_quotMk_k₁Inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← hqh, sq]

/-- Spin-$1/2$ left comultiplication action on $K^{1/2}$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComul_evalQuotFund_k₁ {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComul (evalQuotFund qh hqh hq hqd) (quotMk q (k₁ q)) =
      triUpperMat (qh • quotMk q (k₁ q)) 0 (qh⁻¹ • quotMk q (k₁ q)) := by
  rw [leftRepComul_of_grouplike _ (quotMk_comul_k₁ q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on $K^{1/2}$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComulOp_evalQuotFund_k₁ {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (evalQuotFund qh hqh hq hqd) (quotMk q (k₁ q)) =
      triUpperMat (qh • quotMk q (k₁ q)) 0 (qh⁻¹ • quotMk q (k₁ q)) := by
  rw [leftRepComulOp_of_grouplike _ (quotMk_comul_k₁ q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ left comultiplication action on $K^{-1/2}$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComul_evalQuotFund_k₁Inv {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComul (evalQuotFund qh hqh hq hqd) (quotMk q (k₁Inv q)) =
      triUpperMat (qh⁻¹ • quotMk q (k₁Inv q)) 0 (qh • quotMk q (k₁Inv q)) := by
  rw [leftRepComul_of_grouplike _ (quotMk_comul_k₁Inv q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on $K^{-1/2}$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComulOp_evalQuotFund_k₁Inv {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q)
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (evalQuotFund qh hqh hq hqd) (quotMk q (k₁Inv q)) =
      triUpperMat (qh⁻¹ • quotMk q (k₁Inv q)) 0 (qh • quotMk q (k₁Inv q)) := by
  rw [leftRepComulOp_of_grouplike _ (quotMk_comul_k₁Inv q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ left comultiplication action on $E$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComul_evalQuotFund_e {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComul (evalQuotFund qh hqh hq hqd) (quotMk q (e q)) =
      triUpperMat (q • quotMk q (e q)) 1 (q⁻¹ • quotMk q (e q)) := by
  rw [leftRepComul_of_comul_eq _ (quotMk_comul_e_sq q), evalQuotFund_k₁_sq qh hqh hq hqd]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on $E$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComulOp_evalQuotFund_e {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (evalQuotFund qh hqh hq hqd) (quotMk q (e q)) =
      triUpperMat (quotMk q (e q)) (quotMk q (k₁ q) ^ 2) (quotMk q (e q)) := by
  rw [leftRepComulOp_of_comul_eq _ (quotMk_comul_e_sq q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ left comultiplication action on $F$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComul_evalQuotFund_f {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComul (evalQuotFund qh hqh hq hqd) (quotMk q (f q)) =
      triLowerMat (quotMk q (f q)) (quotMk q (k₁Inv q) ^ 2) (quotMk q (f q)) := by
  rw [leftRepComul_of_comul_eq _ (quotMk_comul_f_sq q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on $F$ in `UqGl2Quot 𝕜 q`. -/
@[simp] theorem leftRepComulOp_evalQuotFund_f {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (evalQuotFund qh hqh hq hqd) (quotMk q (f q)) =
      triLowerMat (q⁻¹ • quotMk q (f q)) 1 (q • quotMk q (f q)) := by
  rw [leftRepComulOp_of_comul_eq _ (quotMk_comul_f_sq q), evalQuotFund_k₁Inv_sq qh hqh hq hqd]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma quot_k₁_mul_e (q : 𝕜) : quotMk q (k₁ q) * quotMk q (e q) =
    q • (quotMk q (e q) * quotMk q (k₁ q)) := by rw [← map_mul, k₁_mul_e, map_smul, map_mul]
private lemma quot_k₁Inv_mul_e (q : 𝕜) : quotMk q (k₁Inv q) * quotMk q (e q) =
    q⁻¹ • (quotMk q (e q) * quotMk q (k₁Inv q)) := by
  rw [← map_mul, k₁Inv_mul_e, map_smul, map_mul]
private lemma quot_f_mul_k₁ (q : 𝕜) : quotMk q (f q) * quotMk q (k₁ q) =
    q • (quotMk q (k₁ q) * quotMk q (f q)) := by rw [← map_mul, f_mul_k₁, map_smul, map_mul]
private lemma quot_f_mul_k₁Inv (q : 𝕜) : quotMk q (f q) * quotMk q (k₁Inv q) =
    q⁻¹ • (quotMk q (k₁Inv q) * quotMk q (f q)) := by
  rw [← map_mul, f_mul_k₁Inv, map_smul, map_mul]
private lemma quot_e_mul_k₁ (q : 𝕜) : quotMk q (e q) * quotMk q (k₁ q) =
    q⁻¹ • (quotMk q (k₁ q) * quotMk q (e q)) := by rw [← map_mul, e_mul_k₁, map_smul, map_mul]
private lemma quot_k₁_mul_k₁Inv (q : 𝕜) :
    quotMk q (k₁ q) * quotMk q (k₁Inv q) = 1 := by rw [← map_mul, k₁_mul_k₁Inv, map_one]
private lemma quot_k₁Inv_mul_k₁ (q : 𝕜) :
    quotMk q (k₁Inv q) * quotMk q (k₁ q) = 1 := by rw [← map_mul, k₁Inv_mul_k₁, map_one]
private lemma quot_k₁_mul_k₁Inv_mul (q : 𝕜) (x : UqGl2Quot 𝕜 q) :
    quotMk q (k₁ q) * (quotMk q (k₁Inv q) * x) = x := by
  rw [← mul_assoc, quot_k₁_mul_k₁Inv, one_mul]
private lemma quot_k₁Inv_mul_k₁_mul (q : 𝕜) (x : UqGl2Quot 𝕜 q) :
    quotMk q (k₁Inv q) * (quotMk q (k₁ q) * x) = x := by
  rw [← mul_assoc, quot_k₁Inv_mul_k₁, one_mul]

private lemma quot_ef_comm (q : 𝕜) (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) • (quotMk q (e q) * quotMk q (f q)) =
      (q - q⁻¹) • (quotMk q (f q) * quotMk q (e q)) +
        quotMk q (k₁ q) ^ 2 - quotMk q (k₁Inv q) ^ 2 := by
  have h := congrArg (fun x ↦ (q - q⁻¹) • quotMk q x) (e_mul_f_sub_f_mul_e (𝕜 := 𝕜) (q := q))
  simp only [map_sub, map_mul, map_smul, quotMk_k₂Inv_eq_k₁, quotMk_k₂_eq_k₁Inv, ← sq,
    smul_smul, mul_inv_cancel₀ hqd, one_smul, smul_sub, sub_eq_iff_eq_add] at h
  rw [h]; abel

private lemma uqGl2Quot_intertwines {B : Type*} [Semiring B] [Algebra 𝕜 B] {q : 𝕜}
    (φ ψ : UqGl2Quot 𝕜 q →ₐ[𝕜] B) (K : B)
    (hk₁ : φ (quotMk q (k₁ q)) * K = K * ψ (quotMk q (k₁ q)))
    (he : φ (quotMk q (e q)) * K = K * ψ (quotMk q (e q)))
    (hf : φ (quotMk q (f q)) * K = K * ψ (quotMk q (f q))) (x : UqGl2Quot 𝕜 q) :
    φ x * K = K * ψ x := by
  obtain ⟨y, rfl⟩ := quotMk_surjective q x
  have hk₁Inv := intertwines_inv_of_mul_eq_one φ ψ K (quot_k₁_mul_k₁Inv q) (quot_k₁Inv_mul_k₁ q)
    hk₁
  induction y using UqGl2.induction with
  | algebraMap c => rw [(quotMk q).commutes]; exact intertwines_algebraMap φ ψ K c
  | add a b ha hb => rw [map_add]; exact intertwines_add φ ψ K ha hb
  | mul a b ha hb => rw [map_mul]; exact intertwines_mul φ ψ K ha hb
  | generator g =>
    cases g with
    | k₁ => exact hk₁ | k₁Inv => exact hk₁Inv | e => exact he | f => exact hf
    | k₂ => change φ (quotMk q (k₂ q)) * _ = _; rw [quotMk_k₂_eq_k₁Inv]; exact hk₁Inv
    | k₂Inv => change φ (quotMk q (k₂Inv q)) * _ = _; rw [quotMk_k₂Inv_eq_k₁]; exact hk₁

/-- Spin-$1/2$ comultiplication intertwining relation for
$\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)}$:
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta(x)\,\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)} =
\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)}\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$
for all $x \in U'_q(\mathfrak{sl}_2)$. -/
theorem uqGl2Quot_intertwines_lPlusQuot {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (x : UqGl2Quot 𝕜 q) :
    leftRepComul (evalQuotFund qh hqh hq hqd) x * lPlusQuot q =
      lPlusQuot q * leftRepComulOp (evalQuotFund qh hqh hq hqd) x := by
  have hqh0 : qh ≠ 0 := fun h ↦ hq (by rw [← hqh, h, zero_pow two_ne_zero])
  refine uqGl2Quot_intertwines _ _ _ ?_ ?_ ?_ x
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_k₁,
        leftRepComulOp_evalQuotFund_k₁, Fin.isValue, triUpperMat_00, triUpperMat_01,
        triUpperMat_10, triUpperMat_11, lPlusQuot_00, lPlusQuot_01, lPlusQuot_10, lPlusQuot_11,
        smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, add_zero, zero_add, smul_zero,
        smul_smul, quot_k₁_mul_k₁Inv, quot_k₁Inv_mul_k₁]
    rw [mul_assoc (quotMk q (k₁ q)) (quotMk q (f q)), quot_f_mul_k₁, mul_smul_comm, smul_smul,
      ← mul_assoc (quotMk q (k₁ q)),
      show (q - q⁻¹) * qh = qh⁻¹ * (q - q⁻¹) * q by rw [← hqh]; field_simp [hqh0]]
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_e,
        leftRepComulOp_evalQuotFund_e, Fin.isValue, triUpperMat_00, triUpperMat_01,
        triUpperMat_10, triUpperMat_11, lPlusQuot_00, lPlusQuot_01, lPlusQuot_10, lPlusQuot_11,
        smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, one_mul, add_zero, zero_add,
        smul_zero, smul_smul, quot_k₁_mul_e, quot_k₁Inv_mul_e]
    rw [← mul_assoc (quotMk q (e q)), quot_e_mul_k₁, smul_mul_assoc, smul_smul,
      mul_inv_cancel_right₀ hq, mul_assoc (quotMk q (k₁ q)), ← mul_smul_comm,
      quot_ef_comm q hqd, mul_sub, mul_add, mul_smul_comm, sq (quotMk q (k₁Inv q)),
      ← mul_assoc (quotMk q (k₁ q)) (quotMk q (k₁Inv q)), quot_k₁_mul_k₁Inv, one_mul,
      ← mul_assoc]; abel
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_f,
      leftRepComulOp_evalQuotFund_f]
    rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl
    · simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_10, lPlusQuot_00,
        lPlusQuot_01, lPlusQuot_10, mul_zero, add_zero, mul_smul_comm, mul_one]
      rw [quot_f_mul_k₁, ← add_smul, show q⁻¹ + (q - q⁻¹) = q by ring]
    · simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_11, lPlusQuot_00,
        lPlusQuot_01, zero_mul, mul_zero, add_zero, zero_add, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (quotMk q (f q)), quot_f_mul_k₁, smul_mul_assoc, mul_assoc, smul_comm]
    · simp [sq, mul_assoc, quot_k₁Inv_mul_k₁]
    · simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, lPlusQuot_01, lPlusQuot_10,
        lPlusQuot_11, zero_mul, zero_add, mul_smul_comm]
      rw [sq, mul_assoc (quotMk q (k₁Inv q)) (quotMk q (k₁Inv q)),
        ← mul_assoc (quotMk q (k₁Inv q)) (quotMk q (k₁ q)), quot_k₁Inv_mul_k₁, one_mul,
        quot_f_mul_k₁Inv, ← add_smul, show q - q⁻¹ + q⁻¹ = q by ring]

/-- Spin-$1/2$ comultiplication intertwining relation for
$\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)}$:
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta(x)\,\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)} =
\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)}\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$
for all $x \in U'_q(\mathfrak{sl}_2)$. -/
theorem uqGl2Quot_intertwines_lMinusQuot {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (x : UqGl2Quot 𝕜 q) :
    leftRepComul (evalQuotFund qh hqh hq hqd) x * lMinusQuot q =
      lMinusQuot q * leftRepComulOp (evalQuotFund qh hqh hq hqd) x := by
  have hqh0 : qh ≠ 0 := fun h ↦ hq (by rw [← hqh, h, zero_pow two_ne_zero])
  refine uqGl2Quot_intertwines _ _ _ ?_ ?_ ?_ x
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_k₁,
        leftRepComulOp_evalQuotFund_k₁, Fin.isValue, triUpperMat_00, triUpperMat_01,
        triUpperMat_10, triUpperMat_11, lMinusQuot_00, lMinusQuot_01, lMinusQuot_10,
        lMinusQuot_11, zero_mul, zero_add, mul_zero, add_zero, smul_zero, neg_zero, neg_smul,
        mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, quot_k₁_mul_k₁Inv,
        quot_k₁Inv_mul_k₁]
    rw [← mul_assoc (quotMk q (k₁ q)), quot_k₁_mul_e, smul_mul_assoc, mul_assoc (quotMk q (e q)),
      quot_k₁_mul_k₁Inv, mul_one, mul_assoc (quotMk q (e q)), quot_k₁Inv_mul_k₁, mul_one,
      smul_smul, show (q - q⁻¹) * qh⁻¹ * q = qh * (q - q⁻¹) by rw [← hqh]; field_simp [hqh0]]
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_e,
      leftRepComulOp_evalQuotFund_e]
    rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl
    · simp only [Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, lMinusQuot_00,
        lMinusQuot_01, lMinusQuot_10, smul_mul_assoc, one_mul, mul_zero, add_zero, neg_smul]
      rw [quot_k₁Inv_mul_e, ← sub_eq_add_neg, ← sub_smul, show q - (q - q⁻¹) = q⁻¹ by ring]
    · simp [sq, ← mul_assoc, quot_k₁Inv_mul_k₁]
    · simp only [Fin.isValue, triUpperMat_00, triUpperMat_10, triUpperMat_11, lMinusQuot_10,
        lMinusQuot_11, zero_mul, zero_add, mul_zero, add_zero, neg_smul, mul_neg, neg_mul,
        smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc (quotMk q (e q)) (quotMk q (k₁Inv q)), quot_k₁Inv_mul_e, mul_smul_comm,
        ← mul_assoc (quotMk q (e q)), smul_comm]
    · simp only [Fin.isValue, triUpperMat_01, triUpperMat_10, triUpperMat_11, lMinusQuot_01,
        lMinusQuot_10, lMinusQuot_11, mul_zero, zero_add, neg_smul, neg_mul, smul_mul_assoc]
      rw [sq, mul_assoc (quotMk q (e q)), ← mul_assoc (quotMk q (k₁Inv q)), quot_k₁Inv_mul_k₁,
        one_mul, quot_k₁_mul_e, ← neg_smul, ← add_smul, show -(q - q⁻¹) + q = q⁻¹ by ring]
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, leftRepComul_evalQuotFund_f,
        leftRepComulOp_evalQuotFund_f, Fin.isValue, triLowerMat_00, triLowerMat_01,
        triLowerMat_10, triLowerMat_11, lMinusQuot_00, lMinusQuot_01, lMinusQuot_10,
        lMinusQuot_11, zero_mul, mul_zero, add_zero, zero_add, smul_zero, mul_one, neg_zero,
        neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg, smul_smul,
        quot_f_mul_k₁Inv, quot_f_mul_k₁]
    have hf1 : (q⁻¹ * (q - q⁻¹)) • (quotMk q (e q) * quotMk q (k₁Inv q) * quotMk q (f q)) =
        (q - q⁻¹) • (quotMk q (e q) * quotMk q (f q) * quotMk q (k₁Inv q)) := by
      rw [mul_assoc (quotMk q (e q)) (quotMk q (k₁Inv q)), mul_comm q⁻¹, ← smul_smul,
        ← mul_smul_comm, ← quot_f_mul_k₁Inv, mul_assoc]
    rw [hf1, ← smul_mul_assoc (q - q⁻¹) (quotMk q (e q) * quotMk q (f q)),
      quot_ef_comm q hqd, sub_mul, add_mul, smul_mul_assoc,
      mul_assoc (quotMk q (f q)) (quotMk q (e q)), sq (quotMk q (k₁ q)),
      mul_assoc (quotMk q (k₁ q)) (quotMk q (k₁ q)), quot_k₁_mul_k₁Inv, mul_one]; abel

end UqGl2QuotIntertwining

/-! ### 3. Chevalley, equitable, and Borel twisted maps and $K$-operator intertwining -/

section ChevalleyIntertwining

variable {𝕜 : Type*} [Field 𝕜]

/-- Spin-$1/2$ opposite comultiplication action on `chevK q` in `Chevalley 𝕜 q`. -/
@[simp] theorem leftRepComulOp_chevalley_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (chevalleyLadderRep hq hqd 1) (chevK q) =
      triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) := by
  rw [leftRepComulOp_of_grouplike _ (chevComul_k q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on `chevKInv q` in `Chevalley 𝕜 q`. -/
@[simp] theorem leftRepComulOp_chevalley_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (chevalleyLadderRep hq hqd 1) (chevKInv q) =
      triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q) := by
  rw [leftRepComulOp_of_grouplike _ (chevComul_kInv q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Spin-$1/2$ opposite comultiplication action on `chevE q` in `Chevalley 𝕜 q`. -/
@[simp] theorem leftRepComulOp_chevalley_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (chevalleyLadderRep hq hqd 1) (chevE q) =
      triUpperMat (chevE q) (chevK q) (chevE q) := by
  rw [leftRepComulOp_of_comul_eq _ (chevComul_e q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.quantumInteger_one hqd]

/-- Spin-$1/2$ opposite comultiplication action on `chevF q` in `Chevalley 𝕜 q`. -/
@[simp] theorem leftRepComulOp_chevalley_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    leftRepComulOp (chevalleyLadderRep hq hqd 1) (chevF q) =
      triLowerMat (q⁻¹ • chevF q) 1 (q • chevF q) := by
  rw [leftRepComulOp_of_comul_eq _ (chevComul_f q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.quantumInteger_one hqd]

private lemma chevTilde_k_mul_kInv {q : 𝕜} (hq : q ≠ 0) :
    triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) *
      triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, smul_smul, hq]
private lemma chevTilde_kInv_mul_k {q : 𝕜} (hq : q ≠ 0) :
    triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q) *
      triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, smul_smul, hq]

private lemma chevTilde_k_mul_e {q : 𝕜} (hq : q ≠ 0) :
    triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) *
      triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q) =
      q ^ 2 • (triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q) *
        triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q)) := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Fin.isValue, triUpperMat_00,
      triUpperMat_01, triUpperMat_10, triUpperMat_11, mul_zero, zero_mul, smul_zero, add_zero,
      zero_add, smul_mul_assoc, mul_smul_comm, chevK_mul_chevE, smul_smul] <;>
    · congr 1; field_simp [hq]

private lemma chevTilde_k_mul_f {q : 𝕜} (hq : q ≠ 0) :
    triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) *
      triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q) =
      q⁻¹ ^ 2 • (triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q) *
        triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q)) := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Fin.isValue, triUpperMat_00,
      triUpperMat_01, triUpperMat_10, triUpperMat_11, triLowerMat_00, triLowerMat_01,
      triLowerMat_10, triLowerMat_11, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, chevK_mul_chevF, smul_smul, sq, chevK_mul_chevKInv_mul,
      mul_assoc, chevKInv_mul_chevK, mul_one] <;>
    · congr 1; field_simp [hq]

private lemma chevTilde_ef_sub {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q) *
        triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q) -
      triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q) *
        triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q) =
      (q - q⁻¹)⁻¹ • (triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) -
        triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q)) := by
  have h1 : (1 : 𝕜) = (q - q⁻¹) * (q - q⁻¹)⁻¹ := (mul_inv_cancel₀ hqd).symm
  ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl
  · simp only [Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, triLowerMat_00,
      triLowerMat_01, triLowerMat_10, mul_zero, add_zero, smul_mul_smul_comm, sq (chevKInv q),
      chevK_mul_chevKInv_mul]
    have hq1 : q ^ 2 * q⁻¹ = q := by field_simp [hq]
    rw [hq1, mul_comm q⁻¹ (q ^ 2), hq1, add_sub_right_comm, ← smul_sub, chevE_mul_chevF_sub,
      smul_smul, smul_sub]
    match_scalars <;> [ring; (rw [h1]; ring)]
  · simp only [Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_11, triLowerMat_00,
      triLowerMat_01, triLowerMat_11, zero_mul, mul_zero, zero_add, add_zero, mul_smul_comm,
      smul_mul_assoc, chevK_mul_chevF, smul_smul, sub_zero, smul_zero]
    rw [show q * q⁻¹ ^ 2 = q⁻¹ by field_simp [hq], sub_self]
  · simp only [Fin.isValue, triUpperMat_00, triUpperMat_10, triUpperMat_11, triLowerMat_10,
      triLowerMat_11, zero_mul, mul_zero, zero_add, add_zero, mul_smul_comm, smul_mul_assoc,
      sub_zero, smul_zero]
    have hke : chevKInv q ^ 2 * chevE q = q⁻¹ ^ 4 • (chevE q * chevKInv q ^ 2) := by
      rw [sq, mul_assoc, chevKInv_mul_chevE, mul_smul_comm, ← mul_assoc, chevKInv_mul_chevE,
        smul_mul_assoc, mul_assoc, ← sq, smul_smul]; congr 1; ring
    rw [hke, smul_smul, show q ^ 2 * q⁻¹ ^ 4 = q⁻¹ ^ 2 by field_simp [hq], sub_self]
  · simp only [Fin.isValue, triUpperMat_01, triUpperMat_10, triUpperMat_11, triLowerMat_01,
      triLowerMat_10, triLowerMat_11, mul_zero, zero_add, smul_mul_smul_comm, sq (chevKInv q),
      mul_assoc, chevKInv_mul_chevK, mul_one]
    have hq1 : q⁻¹ ^ 2 * q = q⁻¹ := by field_simp [hq]
    rw [hq1, mul_comm q (q⁻¹ ^ 2), hq1, sub_add_eq_sub_sub, sub_right_comm, ← smul_sub,
      chevE_mul_chevF_sub, smul_smul, smul_sub]
    match_scalars <;> [ring; (rw [h1]; ring)]

/-- The Chevalley twisted algebra homomorphism
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta :
U_q(\mathfrak{sl}_2) \to M_2(U_q(\mathfrak{sl}_2))$ on the Chevalley presentation. -/
def chevTildeDeltaHalf {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Chevalley 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  chevLift q (triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q))
    (triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q))
    (triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q))
    (triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q))
    (chevTilde_k_mul_kInv hq) (chevTilde_kInv_mul_k hq)
    (chevTilde_k_mul_e hq) (chevTilde_k_mul_f hq) (chevTilde_ef_sub hq hqd)

@[simp] theorem chevTildeDeltaHalf_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevTildeDeltaHalf hq hqd (chevE q) =
      triUpperMat (q ^ 2 • chevE q) (chevK q) (q⁻¹ ^ 2 • chevE q) := chevLift_e ..
@[simp] theorem chevTildeDeltaHalf_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevTildeDeltaHalf hq hqd (chevF q) =
      triLowerMat (q⁻¹ • chevF q) (chevKInv q ^ 2) (q • chevF q) := chevLift_f ..
@[simp] theorem chevTildeDeltaHalf_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevTildeDeltaHalf hq hqd (chevK q) =
      triUpperMat (q • chevK q) 0 (q⁻¹ • chevK q) := chevLift_k ..
@[simp] theorem chevTildeDeltaHalf_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevTildeDeltaHalf hq hqd (chevKInv q) =
      triUpperMat (q⁻¹ • chevKInv q) 0 (q • chevKInv q) := chevLift_kInv ..

/-- Explicit Chevalley relations satisfied by the $2 \times 2$ matrix images under
`chevTildeDeltaHalf`. -/
theorem chevTildeDeltaHalf_relations {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    let φ := chevTildeDeltaHalf (𝕜 := 𝕜) hq hqd
    (φ (chevK q) * φ (chevKInv q) = 1 ∧ φ (chevKInv q) * φ (chevK q) = 1) ∧
    (φ (chevK q) * φ (chevE q) * φ (chevKInv q) = q ^ 2 • φ (chevE q) ∧
      φ (chevK q) * φ (chevF q) * φ (chevKInv q) = q⁻¹ ^ 2 • φ (chevF q)) ∧
    qComm (1 : 𝕜) (φ (chevE q)) (φ (chevF q)) =
      (q - q⁻¹)⁻¹ • (φ (chevK q) - φ (chevKInv q)) := by
  intro φ; refine ⟨⟨by rw [← map_mul, chevK_mul_chevKInv, map_one],
    by rw [← map_mul, chevKInv_mul_chevK, map_one]⟩,
    ⟨by rw [← map_mul, ← map_mul, chev_k_mul_e_mul_kInv, map_smul],
      by rw [← map_mul, ← map_mul, chev_k_mul_f_mul_kInv, map_smul]⟩,
    by rw [← map_qComm, chev_qComm_e_f, map_smul, map_sub]⟩

private lemma chev_intertwines {B : Type*} [Semiring B] [Algebra 𝕜 B] {q : 𝕜}
    (φ ψ : Chevalley 𝕜 q →ₐ[𝕜] B) (K : B)
    (hk : φ (chevK q) * K = K * ψ (chevK q)) (he : φ (chevE q) * K = K * ψ (chevE q))
    (hf : φ (chevF q) * K = K * ψ (chevF q)) (x : Chevalley 𝕜 q) : φ x * K = K * ψ x := by
  have hkInv := intertwines_inv_of_mul_eq_one φ ψ K chevK_mul_chevKInv chevKInv_mul_chevK hk
  induction x using chev_induction with
  | algebraMap c => exact intertwines_algebraMap φ ψ K c
  | add a b ha hb => exact intertwines_add φ ψ K ha hb
  | mul a b ha hb => exact intertwines_mul φ ψ K ha hb
  | generator g =>
    cases g with | k => exact hk | kInv => exact hkInv | e => exact he | f => exact hf

private lemma chev_ef_comm_smul {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) • (chevE q * chevF q) =
      (q - q⁻¹) • (chevF q * chevE q) + chevK q - chevKInv q := by
  have h := chev_sub_inv_smul_qComm_e_f hqd; rw [qComm_one, smul_sub, sub_eq_iff_eq_add] at h
  rw [h]; abel

/-- Twisted spin-$1/2$ intertwining relation for the positive Chevalley $K$-operator
$\mathcal{K}_c^+$: $(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta(x)\,\mathcal{K}_c^+ =
\mathcal{K}_c^+\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$ for all
$x \in U_q(\mathfrak{sl}_2)$. -/
theorem chevTildeDeltaHalf_intertwines_kChevPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (x : Chevalley 𝕜 q) :
    chevTildeDeltaHalf hq hqd x * kChevPlus q =
      kChevPlus q * leftRepComulOp (chevalleyLadderRep hq hqd 1) x := by
  refine chev_intertwines _ _ _ ?_ ?_ ?_ x
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_k,
        leftRepComulOp_chevalley_k, Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10,
        triUpperMat_11, kChevPlus_00, kChevPlus_01, kChevPlus_10, kChevPlus_11, mul_zero,
        zero_mul, add_zero, zero_add, smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul,
        chevK_mul_chevKInv, chevKInv_mul_chevK]
    rw [mul_assoc (chevK q) (chevF q), chevF_mul_chevK, mul_smul_comm, ← mul_assoc, smul_smul]
    congr 1; field_simp [hq]
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_e,
        leftRepComulOp_chevalley_e, Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10,
        triUpperMat_11, kChevPlus_00, kChevPlus_01, kChevPlus_10, kChevPlus_11, mul_zero,
        zero_mul, add_zero, zero_add, smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul,
        chevK_mul_chevE, chevKInv_mul_chevE]
    rw [← mul_assoc (chevE q), chevE_mul_chevK, smul_mul_assoc, smul_smul,
      show (q - q⁻¹) * q ^ 2 * q⁻¹ ^ 2 = q - q⁻¹ by field_simp [hq], mul_assoc (chevK q),
      ← mul_smul_comm, chev_ef_comm_smul hqd, mul_sub, mul_add, mul_smul_comm,
      chevK_mul_chevKInv, ← mul_assoc]; abel
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_f,
      leftRepComulOp_chevalley_f]
    rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl
    · simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_10, kChevPlus_00,
        kChevPlus_01, kChevPlus_10, mul_zero, add_zero, smul_mul_assoc, mul_smul_comm, mul_one,
        chevF_mul_chevK, smul_smul]
      rw [← add_smul, show q⁻¹ + (q - q⁻¹) = q by ring, show q⁻¹ * q ^ 2 = q by field_simp [hq]]
    · simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_11, kChevPlus_00,
        kChevPlus_01, zero_mul, mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [← mul_assoc (chevF q), chevF_mul_chevK, smul_mul_assoc, mul_assoc, smul_smul]
      congr 1; field_simp [hq]
    · simp [sq, mul_assoc]
    · simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, kChevPlus_01, kChevPlus_10,
        kChevPlus_11, zero_mul, zero_add, mul_smul_comm, smul_mul_assoc, sq,
        mul_assoc (chevKInv q), chevKInv_mul_chevK_mul, chevF_mul_chevKInv]
      rw [smul_smul, show q * (q⁻¹ * q⁻¹) = q⁻¹ by field_simp [hq], ← add_smul,
        show q - q⁻¹ + q⁻¹ = q by ring]

/-- Twisted spin-$1/2$ intertwining relation for the negative Chevalley $K$-operator
$\mathcal{K}_c^-$: $(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta(x)\,\mathcal{K}_c^- =
\mathcal{K}_c^-\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$ for all
$x \in U_q(\mathfrak{sl}_2)$. -/
theorem chevTildeDeltaHalf_intertwines_kChevMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (x : Chevalley 𝕜 q) :
    chevTildeDeltaHalf hq hqd x * kChevMinus q =
      kChevMinus q * leftRepComulOp (chevalleyLadderRep hq hqd 1) x := by
  refine chev_intertwines _ _ _ ?_ ?_ ?_ x
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_k,
        leftRepComulOp_chevalley_k, Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10,
        triUpperMat_11, kChevMinus_00, kChevMinus_01, kChevMinus_10, kChevMinus_11, zero_mul,
        mul_zero, zero_add, add_zero, mul_one, one_mul, smul_zero, neg_zero, neg_smul, mul_neg,
        neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, chevK_mul_chevKInv_mul]
    rw [mul_assoc (chevKInv q), chevE_mul_chevK, mul_smul_comm, ← mul_assoc,
      chevKInv_mul_chevK_mul, smul_smul]; congr 2; field_simp [hq]
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_e,
      leftRepComulOp_chevalley_e]
    rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl
    · simp only [Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, kChevMinus_00,
        kChevMinus_01, kChevMinus_10, mul_one, one_mul, mul_zero, add_zero, neg_smul]
      rw [mul_neg, mul_smul_comm, chevK_mul_chevKInv_mul, ← sub_eq_add_neg, ← sub_smul,
        show q ^ 2 - q * (q - q⁻¹) = 1 by field_simp [hq]; ring, one_smul]
    · simp
    · simp only [Fin.isValue, triUpperMat_00, triUpperMat_10, triUpperMat_11, kChevMinus_10,
        kChevMinus_11, zero_mul, mul_zero, zero_add, add_zero, neg_smul, mul_neg, neg_mul,
        smul_mul_assoc, mul_smul_comm]
      rw [← mul_assoc (chevE q), chevE_mul_chevKInv, smul_mul_assoc, mul_assoc, smul_smul,
        smul_smul]; congr 2; field_simp [hq]
    · simp only [Fin.isValue, triUpperMat_01, triUpperMat_10, triUpperMat_11, kChevMinus_01,
        kChevMinus_10, kChevMinus_11, mul_zero, zero_add, mul_one, one_mul, neg_smul, neg_mul,
        smul_mul_assoc]
      rw [mul_assoc (chevKInv q), chevE_mul_chevK, mul_smul_comm, ← mul_assoc,
        chevKInv_mul_chevK, one_mul, smul_smul, ← neg_smul]
      match_scalars; field_simp [hq]; ring
  · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, chevTildeDeltaHalf_f,
        leftRepComulOp_chevalley_f, Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_10,
        triLowerMat_11, kChevMinus_00, kChevMinus_01, kChevMinus_10, kChevMinus_11, zero_mul,
        mul_zero, zero_add, add_zero, smul_zero, neg_zero, mul_one, one_mul, neg_smul, mul_neg,
        neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul]
    have hf1 : (q * (q - q⁻¹) * q) • (chevF q * (chevKInv q * chevE q)) =
        (q - q⁻¹) • (chevKInv q * (chevF q * chevE q)) := by
      rw [← mul_assoc (chevF q), chevF_mul_chevKInv, smul_mul_assoc, mul_assoc, smul_smul,
        mul_assoc (chevKInv q)]; congr 1; field_simp [hq]
    have hf2 : (q⁻¹ * (q * (q - q⁻¹))) • (chevKInv q * chevE q * chevF q) =
        chevKInv q * ((q - q⁻¹) • (chevE q * chevF q)) := by
      rw [mul_smul_comm, mul_assoc (chevKInv q)]; congr 1; field_simp [hq]
    rw [hf1, hf2, chev_ef_comm_smul hqd, mul_sub, mul_add, mul_smul_comm, chevKInv_mul_chevK,
      ← sq]; abel

/-- Spin-$1/2$ specialization $(\rho_{V^{(1/2)}} \otimes \mathrm{id})(\mathcal{F}) =
\mathrm{diag}(K^{1/2}, K^{-1/2})$ of the Drinfeld twist $\mathcal{F} = q^{(H \otimes H)/2}$ in
`UqGl2Quot 𝕜 q`. -/
def drinfeldTwistHalfQuot (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  triUpperMat (quotMk q (k₁ q)) 0 (quotMk q (k₁Inv q))
theorem drinfeldTwistHalfQuot_def (q : 𝕜) :
    drinfeldTwistHalfQuot q = triUpperMat (quotMk q (k₁ q)) 0 (quotMk q (k₁Inv q)) := by rfl

/-- Inverse matrix $\mathrm{diag}(K^{-1/2}, K^{1/2})$ of `drinfeldTwistHalfQuot q`. -/
def drinfeldTwistHalfQuotInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  triUpperMat (quotMk q (k₁Inv q)) 0 (quotMk q (k₁ q))
theorem drinfeldTwistHalfQuotInv_def (q : 𝕜) :
    drinfeldTwistHalfQuotInv q = triUpperMat (quotMk q (k₁Inv q)) 0 (quotMk q (k₁ q)) := by rfl

/-- Two-sided invertibility of `drinfeldTwistHalfQuot q`. -/
theorem drinfeldTwistHalfQuot_mul_inv (q : 𝕜) :
    drinfeldTwistHalfQuot q * drinfeldTwistHalfQuotInv q = 1 ∧
      drinfeldTwistHalfQuotInv q * drinfeldTwistHalfQuot q = 1 := by
  constructor <;> ext i j <;> rcases fin2_or i with rfl | rfl <;>
    rcases fin2_or j with rfl | rfl <;>
    simp [drinfeldTwistHalfQuot_def, drinfeldTwistHalfQuotInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, quot_k₁_mul_k₁Inv, quot_k₁Inv_mul_k₁]

/-- Both `lZeroMinusBar q` and `lZeroPlus q` project under `quotMk q` to
`drinfeldTwistHalfQuot q`. -/
theorem quotMk_mapMatrix_lZero (q : 𝕜) :
    (quotMk q).mapMatrix (lZeroMinusBar q) = drinfeldTwistHalfQuot q ∧
      (quotMk q).mapMatrix (lZeroPlus q) = drinfeldTwistHalfQuot q := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [drinfeldTwistHalfQuot_def, quotMk_k₂Inv_eq_k₁, quotMk_k₂_eq_k₁Inv]

private lemma uqGl2_mapMatrix_kZeroAlpha_zero (q : 𝕜) :
    (algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Drinfeld-twist factorization $\mathcal{K}_c^+ = (\rho_{V^{(1/2)}} \otimes \mathrm{id})
(\mathcal{F})\,\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)}$ in `UqGl2Quot 𝕜 q`. -/
theorem chevalleyToUqGl2Quot_mapMatrix_kChevPlus (q : 𝕜) :
    (chevalleyToUqGl2Quot q).toAlgHom.mapMatrix (kChevPlus q) =
      drinfeldTwistHalfQuot q * lPlusQuot q := by
  change (quotMk q).mapMatrix ((chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevPlus q)) = _
  rw [chevalleyToUqGl2_mapMatrix_kChevPlus, kDressedPlus_def, uqGl2_mapMatrix_kZeroAlpha_zero,
    Matrix.mul_one, map_mul, (quotMk_mapMatrix_lZero q).1, ← lPlusQuot_def]

/-- Drinfeld-twist factorization $\mathcal{K}_c^- = (\rho_{V^{(1/2)}} \otimes \mathrm{id})
(\mathcal{F})\,\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)}$ in `UqGl2Quot 𝕜 q`. -/
theorem chevalleyToUqGl2Quot_mapMatrix_kChevMinus (q : 𝕜) :
    (chevalleyToUqGl2Quot q).toAlgHom.mapMatrix (kChevMinus q) =
      drinfeldTwistHalfQuot q * lMinusQuot q := by
  change (quotMk q).mapMatrix ((chevalleyToUqGl2 q).toAlgHom.mapMatrix (kChevMinus q)) = _
  rw [chevalleyToUqGl2_mapMatrix_kChevMinus, kDressedMinus_def, uqGl2_mapMatrix_kZeroAlpha_zero,
    Matrix.mul_one, map_mul, (quotMk_mapMatrix_lZero q).2, ← lMinusQuot_def]

/-- Conjugating $(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta$ by `drinfeldTwistHalfQuot q`
recovers `chevTildeDeltaHalf` along `chevalleyToUqGl2Quot q`. -/
theorem drinfeldTwistHalfQuot_conj_leftRepComul {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (x : Chevalley 𝕜 q) :
    drinfeldTwistHalfQuot q *
        leftRepComul (evalQuotFund qh hqh hq hqd) (chevalleyToUqGl2Quot q x) *
        drinfeldTwistHalfQuotInv q =
      (chevalleyToUqGl2Quot q).toAlgHom.mapMatrix (chevTildeDeltaHalf hq hqd x) := by
  let φ := (leftRepComul (evalQuotFund qh hqh hq hqd)).comp (chevalleyToUqGl2Quot q).toAlgHom
  let ψ := (chevalleyToUqGl2Quot q).toAlgHom.mapMatrix.comp (chevTildeDeltaHalf hq hqd)
  have hint : φ x * drinfeldTwistHalfQuotInv q = drinfeldTwistHalfQuotInv q * ψ x := by
    refine chev_intertwines φ ψ _ ?_ ?_ ?_ x
    · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp [φ, ψ, quotMk_k₂Inv_eq_k₁, drinfeldTwistHalfQuotInv_def, Matrix.mul_apply,
          Fin.sum_univ_two, ← hqh, sq, mul_assoc, smul_smul, quot_k₁_mul_k₁Inv,
          quot_k₁Inv_mul_k₁_mul]
    · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp [φ, ψ, quotMk_k₂Inv_eq_k₁, drinfeldTwistHalfQuotInv_def, Matrix.mul_apply,
          Fin.sum_univ_two, quot_k₁Inv_mul_e, quot_e_mul_k₁, sq, smul_smul, quot_k₁Inv_mul_k₁_mul]
    · ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp [φ, ψ, quotMk_k₂_eq_k₁Inv, drinfeldTwistHalfQuotInv_def, Matrix.mul_apply,
          Fin.sum_univ_two, quot_f_mul_k₁Inv, quot_f_mul_k₁, sq, mul_assoc, quot_k₁_mul_k₁Inv_mul]
  change drinfeldTwistHalfQuot q * φ x * drinfeldTwistHalfQuotInv q = ψ x
  rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, (drinfeldTwistHalfQuot_mul_inv q).1,
    Matrix.one_mul]

end ChevalleyIntertwining

section EquitableIntertwining

variable {𝕜 : Type*} [Field 𝕜]

private lemma sq_sub_one_ne_zero {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : q ^ 2 - 1 ≠ 0 :=
  fun h ↦ hqd (by rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp [hq], h, zero_div])

private lemma triLower_triUpper_qcomm {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    {a b : A} (hab : (q - q⁻¹)⁻¹ • (q • (a * b) - q⁻¹ • (b * a)) = 1) :
    (q - q⁻¹)⁻¹ • (q • (triLowerMat (q • a) ((q - q⁻¹) • 1) (q⁻¹ • a) *
        triUpperMat (q⁻¹ • b) 0 (q • b)) -
      q⁻¹ • (triUpperMat (q⁻¹ • b) 0 (q • b) *
        triLowerMat (q • a) ((q - q⁻¹) • 1) (q⁻¹ • a))) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11, triUpperMat_00,
      triUpperMat_01, triUpperMat_10, triUpperMat_11, mul_zero, zero_mul, add_zero, zero_add,
      sub_self, smul_zero, smul_mul_smul_comm, mul_inv_cancel₀ hq, inv_mul_cancel₀ hq, one_smul,
      one_mul, mul_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true] <;> try exact hab
  simp only [smul_smul]; rw [show q * ((q - q⁻¹) * q⁻¹) = q⁻¹ * (q * (q - q⁻¹)) by ring,
    sub_self, smul_zero]

private lemma eqTilde_x_mul_xInv {q : 𝕜} (hq : q ≠ 0) :
    triLowerMat (q • eqX q) ((q - q⁻¹) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqX q) *
      triLowerMat (q⁻¹ • eqXInv q) (-(q - q⁻¹) • eqXInv q ^ 2) (q • eqXInv q) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, triLowerMat_00, triLowerMat_01,
      triLowerMat_10, triLowerMat_11, zero_mul, mul_zero, add_zero, zero_add, neg_zero,
      smul_mul_smul_comm, one_mul, sq, eqX_mul_eqXInv, eqX_mul_eqXInv_mul, neg_smul, mul_neg,
      mul_inv_cancel₀ hq, inv_mul_cancel₀ hq, one_smul, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  rw [mul_comm (q - q⁻¹) q⁻¹, add_neg_cancel]
private lemma eqTilde_xInv_mul_x {q : 𝕜} (hq : q ≠ 0) :
    triLowerMat (q⁻¹ • eqXInv q) (-(q - q⁻¹) • eqXInv q ^ 2) (q • eqXInv q) *
      triLowerMat (q • eqX q) ((q - q⁻¹) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqX q) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, triLowerMat_00, triLowerMat_01,
      triLowerMat_10, triLowerMat_11, zero_mul, mul_zero, add_zero, zero_add,
      smul_mul_smul_comm, mul_one, sq, mul_assoc, eqXInv_mul_eqX, neg_smul, neg_mul,
      mul_inv_cancel₀ hq, inv_mul_cancel₀ hq, one_smul, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  rw [mul_comm (q - q⁻¹) q, neg_add_cancel]

private lemma eqTilde_y_qcomm_z {q : 𝕜} (hq : q ≠ 0) :
    (q - q⁻¹)⁻¹ • (q • (triUpperMat (q⁻¹ • eqY q) 0 (q • eqY q) *
        triUpperMat (q • eqZ q) ((q⁻¹ - q) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqZ q)) -
      q⁻¹ • (triUpperMat (q • eqZ q) ((q⁻¹ - q) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqZ q) *
        triUpperMat (q⁻¹ • eqY q) 0 (q • eqY q))) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11, mul_zero,
      zero_mul, add_zero, zero_add, sub_self, smul_zero, smul_mul_smul_comm, mul_one, one_mul,
      inv_mul_cancel₀ hq, mul_inv_cancel₀ hq, one_smul, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] <;>
    try exact eqY_qcomm_eqZ (𝕜 := 𝕜) (q := q)
  simp only [smul_smul]; rw [show q * (q⁻¹ * (q⁻¹ - q)) = q⁻¹ * ((q⁻¹ - q) * q) by ring,
    sub_self, smul_zero]

private lemma eqTilde_z_qcomm_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹)⁻¹ • (q • (triUpperMat (q • eqZ q) ((q⁻¹ - q) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqZ q) *
        triLowerMat (q • eqX q) ((q - q⁻¹) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqX q)) -
      q⁻¹ • (triLowerMat (q • eqX q) ((q - q⁻¹) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqX q) *
        triUpperMat (q • eqZ q) ((q⁻¹ - q) • (1 : Equitable 𝕜 q)) (q⁻¹ • eqZ q))) = 1 := by
  have hq2 := sq_sub_one_ne_zero hq hqd
  have hinv : (q - q⁻¹)⁻¹ = q / (q ^ 2 - 1) := by
    rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp [hq], inv_div]
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11, triLowerMat_00,
      triLowerMat_01, triLowerMat_10, triLowerMat_11, zero_mul, mul_zero, zero_add, add_zero,
      smul_mul_smul_comm, one_mul, mul_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true] <;>
    first
    | (rw [eqZ_mul_eqX hq hqd, smul_add, smul_add, smul_sub, smul_add]
       simp only [smul_smul, hinv]; conv_rhs => rw [← one_smul 𝕜 (1 : Equitable 𝕜 q)]
       match_scalars <;> field_simp [hq, hq2] <;> ring)
    | (simp only [smul_smul]; rw [show q * ((q⁻¹ - q) * q⁻¹) = q⁻¹ * (q * (q⁻¹ - q)) by ring,
        sub_self, smul_zero])
    | (simp only [smul_smul]; rw [show q * (q⁻¹ * (q - q⁻¹)) = q⁻¹ * ((q - q⁻¹) * q) by ring,
        sub_self, smul_zero])

/-- The equitable twisted algebra homomorphism
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta :
U_q(\mathfrak{sl}_2) \to M_2(U_q(\mathfrak{sl}_2))$ on the equitable presentation. -/
def eqTildeDeltaHalf {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  eqLift q (triLowerMat (q • eqX q) ((q - q⁻¹) • 1) (q⁻¹ • eqX q))
    (triLowerMat (q⁻¹ • eqXInv q) (-(q - q⁻¹) • eqXInv q ^ 2) (q • eqXInv q))
    (triUpperMat (q⁻¹ • eqY q) 0 (q • eqY q))
    (triUpperMat (q • eqZ q) ((q⁻¹ - q) • 1) (q⁻¹ • eqZ q))
    (eqTilde_x_mul_xInv hq) (eqTilde_xInv_mul_x hq)
    (triLower_triUpper_qcomm hq eqX_qcomm_eqY) (eqTilde_y_qcomm_z hq) (eqTilde_z_qcomm_x hq hqd)

@[simp] theorem eqTildeDeltaHalf_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqTildeDeltaHalf hq hqd (eqX q) =
      triLowerMat (q • eqX q) ((q - q⁻¹) • 1) (q⁻¹ • eqX q) := eqLift_x ..
@[simp] theorem eqTildeDeltaHalf_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqTildeDeltaHalf hq hqd (eqXInv q) =
      triLowerMat (q⁻¹ • eqXInv q) (-(q - q⁻¹) • eqXInv q ^ 2) (q • eqXInv q) := eqLift_xInv ..
@[simp] theorem eqTildeDeltaHalf_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqTildeDeltaHalf hq hqd (eqY q) = triUpperMat (q⁻¹ • eqY q) 0 (q • eqY q) := eqLift_y ..
@[simp] theorem eqTildeDeltaHalf_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqTildeDeltaHalf hq hqd (eqZ q) =
      triUpperMat (q • eqZ q) ((q⁻¹ - q) • 1) (q⁻¹ • eqZ q) := eqLift_z ..

/-- Explicit equitable $q$-commutation and invertibility relations satisfied by the $2 \times 2$
matrix images under `eqTildeDeltaHalf`. -/
theorem eqTildeDeltaHalf_relations {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    let φ := eqTildeDeltaHalf (𝕜 := 𝕜) hq hqd
    (φ (eqX q) * φ (eqXInv q) = 1 ∧ φ (eqXInv q) * φ (eqX q) = 1) ∧
    qComm q (φ (eqX q)) (φ (eqY q)) = (q - q⁻¹) • 1 ∧
    qComm q (φ (eqY q)) (φ (eqZ q)) = (q - q⁻¹) • 1 ∧
    qComm q (φ (eqZ q)) (φ (eqX q)) = (q - q⁻¹) • 1 := by
  intro φ; have hrel := eq_qComm_eq_smul_one (𝕜 := 𝕜) hqd
  refine ⟨⟨by rw [← map_mul, eqX_mul_eqXInv, map_one],
    by rw [← map_mul, eqXInv_mul_eqX, map_one]⟩,
    by rw [← map_qComm, hrel.1, map_smul, map_one],
    by rw [← map_qComm, hrel.2.1, map_smul, map_one],
    by rw [← map_qComm, hrel.2.2, map_smul, map_one]⟩

private def chevEquitableGauge (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  triLowerMat 1 (chevKInv q) 1
private lemma chevEquitableGauge_mul_kChevPlus (q : 𝕜) :
    chevEquitableGauge q * kChevPlus q = kChevAlphaPlus q 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp [chevEquitableGauge, Matrix.mul_apply, Fin.sum_univ_two, chevKInv_mul_chevK_mul,
      add_comm]
private lemma chevEquitableGauge_mul_kChevMinus (q : 𝕜) :
    chevEquitableGauge q * kChevMinus q = kChevAlphaMinus q 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp [chevEquitableGauge, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, neg_smul]

private lemma eqTildeDeltaHalf_intertwines_gauge {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (x : Equitable 𝕜 q) :
    (equitableEquivChevalley hq hqd).toAlgHom.mapMatrix (eqTildeDeltaHalf hq hqd x) *
        chevEquitableGauge q =
      chevEquitableGauge q * chevTildeDeltaHalf hq hqd (equitableEquivChevalley hq hqd x) := by
  let ι := (equitableEquivChevalley hq hqd).toAlgHom
  let φ := ι.mapMatrix.comp (eqTildeDeltaHalf hq hqd)
  let ψ := (chevTildeDeltaHalf hq hqd).comp ι
  have hx : φ (eqX q) * chevEquitableGauge q = chevEquitableGauge q * ψ (eqX q) := by
    ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
      simp only [Fin.isValue, φ, ψ, ι, chevEquitableGauge, AlgHom.comp_apply, Matrix.mul_apply,
        Fin.sum_univ_two, AlgHom.mapMatrix_apply, Matrix.map_apply, eqTildeDeltaHalf_x,
        triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11, AlgEquiv.coe_toAlgHom,
        equitableEquivChevalley_x, chevTildeDeltaHalf_k, triUpperMat_00, triUpperMat_01,
        triUpperMat_10, triUpperMat_11, map_smul, map_one, map_zero, mul_one, one_mul, mul_zero,
        zero_mul, add_zero, zero_add, smul_zero, smul_mul_assoc, mul_smul_comm,
        chevK_mul_chevKInv, chevKInv_mul_chevK]
    match_scalars; ring
  have hxInv := intertwines_inv_of_mul_eq_one φ ψ (chevEquitableGauge q)
    eqX_mul_eqXInv eqXInv_mul_eqX hx
  induction x using eq_induction with
  | algebraMap c => exact intertwines_algebraMap φ ψ _ c
  | add a b ha hb => exact intertwines_add φ ψ _ ha hb
  | mul a b ha hb => exact intertwines_mul φ ψ _ ha hb
  | generator g =>
    cases g with
    | x => exact hx | xInv => exact hxInv
    | y =>
      change φ (eqY q) * chevEquitableGauge q = chevEquitableGauge q * ψ (eqY q)
      ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp only [Fin.isValue, φ, ψ, ι, chevEquitableGauge, AlgHom.comp_apply, Matrix.mul_apply,
          Fin.sum_univ_two, AlgHom.mapMatrix_apply, Matrix.map_apply, eqTildeDeltaHalf_y,
          triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11, triLowerMat_00,
          triLowerMat_01, triLowerMat_10, triLowerMat_11, AlgEquiv.coe_toAlgHom,
          equitableEquivChevalley_y, map_zero, map_add, map_smul, chevTildeDeltaHalf_kInv,
          chevTildeDeltaHalf_f, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, zero_mul,
          mul_zero, zero_add, add_zero, smul_zero, smul_add, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, chevF_mul_chevKInv, smul_smul, sq, mul_comm]
      match_scalars <;> field_simp [hq]; ring
    | z =>
      change φ (eqZ q) * chevEquitableGauge q = chevEquitableGauge q * ψ (eqZ q)
      ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp only [Fin.isValue, φ, ψ, ι, chevEquitableGauge, AlgHom.comp_apply,
          AlgHom.mapMatrix_apply, Matrix.map_apply, eqTildeDeltaHalf_z, AlgEquiv.coe_toAlgHom,
          equitableEquivChevalley_z, map_zero, map_one, map_sub, map_smul, map_mul,
          chevTildeDeltaHalf_kInv, chevTildeDeltaHalf_e, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.mul_apply, Fin.sum_univ_two, triUpperMat_00, triUpperMat_01, triUpperMat_10,
          triUpperMat_11, triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11,
          zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero, one_mul, mul_one,
          smul_zero, smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          chevKInv_mul_chevK, smul_smul]
      · match_scalars <;> field_simp [hq]; ring
      · rw [← neg_smul]; congr 1; field_simp [hq]; ring
      · rw [mul_assoc (chevKInv q) (chevE q) (chevKInv q), chevE_mul_chevKInv, mul_smul_comm,
          ← mul_assoc (chevKInv q) (chevKInv q) (chevE q), smul_smul]
        match_scalars <;> field_simp [hq]
      · match_scalars <;> field_simp [hq]; ring

private lemma mapMatrix_leftRepComulOp_equitable {q : 𝕜} (hq : q ≠ 0) [Fact (q - q⁻¹ ≠ 0)]
    (x : Equitable 𝕜 q) :
    (equitableEquivChevalley hq Fact.out).toAlgHom.mapMatrix
        (leftRepComulOp (equitableLadderRep hq Fact.out 1) x) =
      leftRepComulOp (chevalleyLadderRep hq Fact.out 1)
        (equitableEquivChevalley hq Fact.out x) := by
  have hrep : equitableLadderRep hq (Fact.out : q - q⁻¹ ≠ 0) 1 =
      (chevalleyLadderRep hq Fact.out 1).comp
        (equitableBialgEquivChevalley (𝕜 := 𝕜) q).toBialgHom.toAlgHom :=
    AlgHom.ext (equitableLadderRep_eq_chevalleyLadderRep_of_le_one hq Fact.out le_rfl)
  have h := mapMatrix_leftRepComulOp
    (equitableBialgEquivChevalley (𝕜 := 𝕜) q).toBialgHom
    (chevalleyLadderRep hq Fact.out 1) x
  rwa [← hrep] at h

private lemma eq_intertwines {q : 𝕜} (hq : q ≠ 0) [Fact (q - q⁻¹ ≠ 0)]
    {K : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q)} {Kc : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q)}
    (hK : (equitableEquivChevalley hq Fact.out).toAlgHom.mapMatrix K =
      chevEquitableGauge q * Kc)
    (hKc : ∀ y : Chevalley 𝕜 q, chevTildeDeltaHalf hq Fact.out y * Kc =
      Kc * leftRepComulOp (chevalleyLadderRep hq Fact.out 1) y) (x : Equitable 𝕜 q) :
    eqTildeDeltaHalf hq Fact.out x * K =
      K * leftRepComulOp (equitableLadderRep hq Fact.out 1) x := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out; let φ := equitableEquivChevalley hq hqd
  have hM : φ.toAlgHom.mapMatrix (eqTildeDeltaHalf hq hqd x * K) =
      φ.toAlgHom.mapMatrix (K * leftRepComulOp (equitableLadderRep hq hqd 1) x) := by
    rw [map_mul, map_mul, hK, mapMatrix_leftRepComulOp_equitable hq x, ← Matrix.mul_assoc,
      eqTildeDeltaHalf_intertwines_gauge hq hqd x, Matrix.mul_assoc, hKc (φ x), Matrix.mul_assoc]
  ext i j; exact φ.injective (congrFun (congrFun hM i) j)

/-- Twisted spin-$1/2$ intertwining relation for the positive equitable $K$-operator
$\mathcal{K}_e^+$: $(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta(x)\,\mathcal{K}_e^+ =
\mathcal{K}_e^+\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$ for all
$x \in U_q(\mathfrak{sl}_2)$. -/
theorem eqTildeDeltaHalf_intertwines_kEqPlus {q : 𝕜} (hq : q ≠ 0) [Fact (q - q⁻¹ ≠ 0)]
    (x : Equitable 𝕜 q) :
    eqTildeDeltaHalf hq Fact.out x * kEqPlus q =
      kEqPlus q * leftRepComulOp (equitableLadderRep hq Fact.out 1) x :=
  eq_intertwines hq (by rw [equitableEquivChevalley_mapMatrix_kEqPlus,
    chevEquitableGauge_mul_kChevPlus]) (chevTildeDeltaHalf_intertwines_kChevPlus hq Fact.out) x

/-- Twisted spin-$1/2$ intertwining relation for the negative equitable $K$-operator
$\mathcal{K}_e^-$: $(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta(x)\,\mathcal{K}_e^- =
\mathcal{K}_e^-\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\Delta'(x)$ for all
$x \in U_q(\mathfrak{sl}_2)$. -/
theorem eqTildeDeltaHalf_intertwines_kEqMinus {q : 𝕜} (hq : q ≠ 0) [Fact (q - q⁻¹ ≠ 0)]
    (x : Equitable 𝕜 q) :
    eqTildeDeltaHalf hq Fact.out x * kEqMinus q =
      kEqMinus q * leftRepComulOp (equitableLadderRep hq Fact.out 1) x :=
  eq_intertwines hq (by rw [equitableEquivChevalley_mapMatrix_kEqMinus,
    chevEquitableGauge_mul_kChevMinus]) (chevTildeDeltaHalf_intertwines_kChevMinus hq Fact.out) x

end EquitableIntertwining

section BorelIntertwining

variable {𝕜 : Type*} [Field 𝕜]

private lemma borelDeltaPrime_y_qcomm_z {q : 𝕜} (hq : q ≠ 0) :
    (q - q⁻¹)⁻¹ • (q • (triUpperMat (q • borelY q) 0 (q⁻¹ • borelY q) *
        triLowerMat (q⁻¹ • borelZ q) ((q - q⁻¹) • (1 : BorelAlg 𝕜 q)) (q • borelZ q)) -
      q⁻¹ • (triLowerMat (q⁻¹ • borelZ q) ((q - q⁻¹) • (1 : BorelAlg 𝕜 q)) (q • borelZ q) *
        triUpperMat (q • borelY q) 0 (q⁻¹ • borelY q))) = 1 := by
  ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11, triLowerMat_00,
      triLowerMat_01, triLowerMat_10, triLowerMat_11, zero_mul, mul_zero, zero_add, add_zero,
      sub_self, smul_zero, smul_mul_smul_comm, mul_inv_cancel₀ hq, inv_mul_cancel₀ hq, one_smul,
      mul_one, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true] <;> try exact borelY_qcomm_borelZ
  simp only [smul_smul]; rw [show q * (q⁻¹ * (q - q⁻¹)) = q⁻¹ * ((q - q⁻¹) * q) by ring,
    sub_self, smul_zero]

/-- Spin-$1/2$ coaction-type algebra homomorphism
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\delta'_{\mathcal{B}} :
\mathcal{B} \to M_2(\mathcal{B})$ on the non-homogeneous Borel algebra. -/
def borelDeltaPrimeHalf {q : 𝕜} (hq : q ≠ 0) :
    BorelAlg 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) (BorelAlg 𝕜 q) :=
  borelLift q (triUpperMat (q • borelY q) 0 (q⁻¹ • borelY q))
    (triLowerMat (q⁻¹ • borelZ q) ((q - q⁻¹) • 1) (q • borelZ q)) (borelDeltaPrime_y_qcomm_z hq)

@[simp] theorem borelDeltaPrimeHalf_y {q : 𝕜} (hq : q ≠ 0) :
    borelDeltaPrimeHalf hq (borelY q) =
      triUpperMat (q • borelY q) 0 (q⁻¹ • borelY q) := borelLift_y ..
@[simp] theorem borelDeltaPrimeHalf_z {q : 𝕜} (hq : q ≠ 0) :
    borelDeltaPrimeHalf hq (borelZ q) =
      triLowerMat (q⁻¹ • borelZ q) ((q - q⁻¹) • 1) (q • borelZ q) := borelLift_z ..

/-- Twisted spin-$1/2$ algebra homomorphism
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta_{\mathcal{B}} :
\mathcal{B} \to M_2(\mathcal{B})$ on the non-homogeneous Borel algebra. -/
def borelTildeDeltaHalf {q : 𝕜} (hq : q ≠ 0) :
    BorelAlg 𝕜 q →ₐ[𝕜] Matrix (Fin 2) (Fin 2) (BorelAlg 𝕜 q) :=
  borelLift q (triLowerMat (q • borelY q) ((q - q⁻¹) • 1) (q⁻¹ • borelY q))
    (triUpperMat (q⁻¹ • borelZ q) 0 (q • borelZ q))
    (triLower_triUpper_qcomm hq borelY_qcomm_borelZ)

@[simp] theorem borelTildeDeltaHalf_y {q : 𝕜} (hq : q ≠ 0) :
    borelTildeDeltaHalf hq (borelY q) =
      triLowerMat (q • borelY q) ((q - q⁻¹) • 1) (q⁻¹ • borelY q) := borelLift_y ..
@[simp] theorem borelTildeDeltaHalf_z {q : 𝕜} (hq : q ≠ 0) :
    borelTildeDeltaHalf hq (borelZ q) =
      triUpperMat (q⁻¹ • borelZ q) 0 (q • borelZ q) := borelLift_z ..

/-- The $q$-commutation relation `[Y, Z]_q = (q - q⁻¹) • 1` is preserved by
`borelDeltaPrimeHalf`. -/
theorem borelDeltaPrimeHalf_qComm {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    qComm q (borelDeltaPrimeHalf hq (borelY q)) (borelDeltaPrimeHalf hq (borelZ q)) =
      (q - q⁻¹) • 1 := by
  rw [← map_qComm, qComm_def, borelY_mul_borelZ_sub hqd, map_smul, map_one]

/-- The $q$-commutation relation `[Y, Z]_q = (q - q⁻¹) • 1` is preserved by
`borelTildeDeltaHalf`. -/
theorem borelTildeDeltaHalf_qComm {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    qComm q (borelTildeDeltaHalf hq (borelY q)) (borelTildeDeltaHalf hq (borelZ q)) =
      (q - q⁻¹) • 1 := by
  rw [← map_qComm, qComm_def, borelY_mul_borelZ_sub hqd, map_smul, map_one]

/-- Non-homogeneous Borel $K$-operator
$\mathcal{K}_{\mathcal{B}} = \begin{pmatrix} Y & Y Z - 1 \\ 1 & Z \end{pmatrix}$ in
$M_2(\mathrm{BorelAlg}\;\mathbb{k}\;q)$. -/
def borelKOperator (q : 𝕜) : Matrix (Fin 2) (Fin 2) (BorelAlg 𝕜 q) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then borelY q
    else if i = 0 ∧ j = 1 then borelY q * borelZ q - 1 else if i = 1 ∧ j = 0 then 1 else borelZ q
theorem borelKOperator_def (q : 𝕜) :
    borelKOperator q = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then borelY q
      else if i = 0 ∧ j = 1 then borelY q * borelZ q - 1
      else if i = 1 ∧ j = 0 then 1 else borelZ q := by rfl
@[simp] theorem borelKOperator_00 (q : 𝕜) : borelKOperator q 0 0 = borelY q := by rfl
@[simp] theorem borelKOperator_01 (q : 𝕜) :
    borelKOperator q 0 1 = borelY q * borelZ q - 1 := by rfl
@[simp] theorem borelKOperator_10 (q : 𝕜) : borelKOperator q 1 0 = 1 := by rfl
@[simp] theorem borelKOperator_11 (q : 𝕜) : borelKOperator q 1 1 = borelZ q := by rfl

private lemma borelZ_mul_borelY {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    borelZ q * borelY q = q ^ 2 • (borelY q * borelZ q) - (q * (q - q⁻¹)) • 1 := by
  have h := congrArg (q • ·) (borelY_mul_borelZ_sub (𝕜 := 𝕜) hqd)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, ← sq] at h
  exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm

/-- Intertwining relation for the non-homogeneous Borel $K$-operator $\mathcal{K}_{\mathcal{B}}$:
$(\rho_{V^{(1/2)}} \otimes \mathrm{id})\tilde\delta_{\mathcal{B}}(x)\,\mathcal{K}_{\mathcal{B}} =
\mathcal{K}_{\mathcal{B}}\,(\rho_{V^{(1/2)}} \otimes \mathrm{id})\delta'_{\mathcal{B}}(x)$
for all $x \in \mathcal{B}$. -/
theorem borelTildeDeltaHalf_intertwines {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (x : BorelAlg 𝕜 q) :
    borelTildeDeltaHalf hq x * borelKOperator q =
      borelKOperator q * borelDeltaPrimeHalf hq x := by
  let φ := borelTildeDeltaHalf (𝕜 := 𝕜) hq; let ψ := borelDeltaPrimeHalf (𝕜 := 𝕜) hq
  induction x using borel_induction with
  | algebraMap c => exact intertwines_algebraMap φ ψ _ c
  | add a b ha hb => exact intertwines_add φ ψ _ ha hb
  | mul a b ha hb => exact intertwines_mul φ ψ _ ha hb
  | generator g =>
    cases g with
    | y =>
      change φ (borelY q) * borelKOperator q = borelKOperator q * ψ (borelY q)
      ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_two, borelTildeDeltaHalf_y,
          borelDeltaPrimeHalf_y, Fin.isValue, triLowerMat_00, triLowerMat_01, triLowerMat_10,
          triLowerMat_11, triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11,
          borelKOperator_00, borelKOperator_01, borelKOperator_10, borelKOperator_11, zero_mul,
          mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one,
          one_mul]
      · rw [mul_assoc (borelY q) (borelZ q) (borelY q), borelZ_mul_borelY hq hqd, mul_sub,
          mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc (borelY q) (borelY q)]
        simp only [smul_sub, smul_smul]; match_scalars <;> field_simp [hq]; ring
      · rw [← add_smul, show q - q⁻¹ + q⁻¹ = q by ring]
      · rw [borelZ_mul_borelY hq hqd, smul_sub, smul_smul, smul_smul]
        match_scalars <;> field_simp [hq]; ring
    | z =>
      change φ (borelZ q) * borelKOperator q = borelKOperator q * ψ (borelZ q)
      ext i j; rcases fin2_or i with rfl | rfl <;> rcases fin2_or j with rfl | rfl <;>
        simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_two, borelTildeDeltaHalf_z,
          borelDeltaPrimeHalf_z, Fin.isValue, triUpperMat_00, triUpperMat_01, triUpperMat_10,
          triUpperMat_11, triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11,
          borelKOperator_00, borelKOperator_01, borelKOperator_10, borelKOperator_11, zero_mul,
          mul_zero, add_zero, zero_add, sub_zero, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
          smul_sub, mul_one, one_mul]
      · rw [borelZ_mul_borelY hq hqd, smul_sub, smul_smul, smul_smul]
        match_scalars <;> field_simp [hq]; ring
      · rw [← mul_assoc (borelZ q) (borelY q) (borelZ q), borelZ_mul_borelY hq hqd, sub_mul,
          smul_mul_assoc, smul_mul_assoc, one_mul]
        simp only [smul_sub, smul_smul]; match_scalars <;> field_simp [hq]; ring
      · rw [← add_smul, show q⁻¹ + (q - q⁻¹) = q by ring]

end BorelIntertwining

/-! ### 4. Constant $R$-matrices and constant $K$-matrices of $U_q(\mathfrak{sl}_2)$ -/

section ConstantKMatrices

variable {𝕜 : Type*} [Field 𝕜]

/-- Derivation of the constant $R$-matrix from the fundamental representation of
$U'_q(\mathfrak{sl}_2)$:
$R = q^{1/2}\,\rho_{V^{(1/2)}}(\mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)})$. -/
theorem rMatrix_eq_smul_evalQuotFund_lPlusQuot {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q) (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    rMatrix q = qh • blockMatrix ((evalQuotFund qh hqh hq hqd).mapMatrix (lPlusQuot q)) := by
  have hqh0 : qh ≠ 0 := fun h ↦ hq (by rw [← hqh, h, zero_pow two_ne_zero])
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, ← hqh, sq, hqh0, mul_comm]

/-- Derivation of $R_{21}^{-1}$ from the fundamental representation of $U'_q(\mathfrak{sl}_2)$:
$R_{21}^{-1} = q^{-1/2}\,\rho_{V^{(1/2)}}(\mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)})$. -/
theorem rMatrix21_inv_eq_smul_evalQuotFund_lMinusQuot {q : 𝕜} (qh : 𝕜) (hqh : qh ^ 2 = q)
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (rMatrix21 q)⁻¹ =
      qh⁻¹ • blockMatrix ((evalQuotFund qh hqh hq hqd).mapMatrix (lMinusQuot q)) := by
  have hqh0 : qh ≠ 0 := fun h ↦ hq (by rw [← hqh, h, zero_pow two_ne_zero])
  rw [rMatrix21_inv_eq hq, ← swapLeg_eq_permMatrix_mul]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, ← hqh, sq, hqh0, mul_comm]

/-- Any `𝕜`-algebra representation `ρ : A →ₐ[𝕜] Matrix ι ι 𝕜` carries an operator
Freidel--Maillet pair `(K, K')` over `A` to a constant scalar Freidel--Maillet pair on
`Fin 2 × ι`. -/
theorem isScalarFreidelMailletPair_of_algHom {A ι : Type*} [Ring A] [Algebra 𝕜 A]
    [Fintype ι] [DecidableEq ι] (ρ : A →ₐ[𝕜] Matrix ι ι 𝕜)
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix R) ((algebraMap 𝕜 A).mapMatrix R')
      K K') :
    IsScalarFreidelMailletPair R R' (blockMatrix (ρ.mapMatrix K))
      (blockMatrix (ρ.mapMatrix K')) := by
  rw [← isScalarFreidelMailletPair_blockMatrix_iff]; have hm := h.map ρ.toRingHom
  have hS (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
      ρ.toRingHom.mapMatrix ((algebraMap 𝕜 A).mapMatrix M) = (Matrix.scalar ι).mapMatrix M := by
    ext p r a b; by_cases hab : a = b <;> [subst hab; skip] <;>
      simp [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply, *]
  rwa [hS R, hS R'] at hm

private lemma isScalarFM_triple {A ι : Type*} [Ring A] [Algebra 𝕜 A] [Fintype ι] [DecidableEq ι]
    (ρ : A →ₐ[𝕜] Matrix ι ι 𝕜) {q : 𝕜} {K₁ K₂ : Matrix (Fin 2) (Fin 2) A}
    (h1 : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K₁ K₁)
    (h2 : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K₂ K₂)
    (h12 : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K₁ K₂) :
    IsScalarFreidelMailletPair (rMatrix q) (rZero q) (blockMatrix (ρ.mapMatrix K₁))
        (blockMatrix (ρ.mapMatrix K₁)) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (blockMatrix (ρ.mapMatrix K₂))
        (blockMatrix (ρ.mapMatrix K₂)) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (blockMatrix (ρ.mapMatrix K₁))
        (blockMatrix (ρ.mapMatrix K₂)) :=
  ⟨isScalarFreidelMailletPair_of_algHom ρ h1, isScalarFreidelMailletPair_of_algHom ρ h2,
    isScalarFreidelMailletPair_of_algHom ρ h12⟩

/-- For every spin $s = m / 2$ (`m : ℕ`), the $(m + 1)$-dimensional Chevalley ladder
representation produces constant scalar $K$-matrices solving the scalar Freidel--Maillet
equations. -/
theorem isScalarFreidelMailletPair_chevalleyLadder {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (m : ℕ) :
    let Kplus := blockMatrix ((chevalleyLadderRep hq hqd m).mapMatrix (kChevPlus q))
    let Kminus := blockMatrix ((chevalleyLadderRep hq hqd m).mapMatrix (kChevMinus q))
    IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kplus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kminus Kminus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kminus :=
  isScalarFM_triple _ (isFreidelMailletPair_kChevPlus hq) (isFreidelMailletPair_kChevMinus hq)
    (isFreidelMailletPair_kChevPlus_kChevMinus hq)

/-- For every spin $s = m / 2$ (`m : ℕ`), the $(m + 1)$-dimensional equitable ladder
representation produces constant scalar $K$-matrices solving the scalar Freidel--Maillet
equations. -/
theorem isScalarFreidelMailletPair_equitableLadder {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (m : ℕ) :
    let Kplus := blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kEqPlus q))
    let Kminus := blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kEqMinus q))
    IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kplus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kminus Kminus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kminus :=
  isScalarFM_triple _ (isFreidelMailletPair_kEqPlus hq hqd) (isFreidelMailletPair_kEqMinus hq hqd)
    (isFreidelMailletPair_kEqPlus_kEqMinus hq hqd)

/-- Over `ℂ`, the matrix representation associated with `TauCeti.UqSl2.LadderModule.rep q m 1`
produces constant scalar $K$-matrices solving the scalar Freidel--Maillet equations for every
`m : ℕ`. -/
theorem isScalarFreidelMailletPair_tauCetiLadder {q : ℂ} (hq : q ≠ 0) (m : ℕ) :
    let ρ := (LinearMap.toMatrixAlgEquiv (TauCeti.UqSl2.LadderModule.basis q m 1)).toAlgHom.comp
      ((@TauCeti.UqSl2.LadderModule.rep q m 1 ⟨hq⟩).comp (chevalleyEquivTauCeti q).toAlgHom)
    let Kplus := blockMatrix (ρ.mapMatrix (kChevPlus q))
    let Kminus := blockMatrix (ρ.mapMatrix (kChevMinus q))
    IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kplus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kminus Kminus ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) Kplus Kminus :=
  isScalarFM_triple _ (isFreidelMailletPair_kChevPlus hq) (isFreidelMailletPair_kChevMinus hq)
    (isFreidelMailletPair_kChevPlus_kChevMinus hq)

/-- Cyclically rotated equitable Borel $K$-operator
$\mathcal{K}_{\mathcal{B}} = \begin{pmatrix} Y & Y Z - 1 \\ 1 & Z \end{pmatrix}$ in
$M_2(\mathrm{Equitable}\;\mathbb{k}\;q)$. -/
def kEqBorel (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then eqY q
    else if i = 0 ∧ j = 1 then eqY q * eqZ q - 1 else if i = 1 ∧ j = 0 then 1 else eqZ q
theorem kEqBorel_def (q : 𝕜) :
    kEqBorel q = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then eqY q
      else if i = 0 ∧ j = 1 then eqY q * eqZ q - 1
      else if i = 1 ∧ j = 0 then 1 else eqZ q := by rfl
@[simp] theorem kEqBorel_00 (q : 𝕜) : kEqBorel q 0 0 = eqY q := by rfl
@[simp] theorem kEqBorel_01 (q : 𝕜) : kEqBorel q 0 1 = eqY q * eqZ q - 1 := by rfl
@[simp] theorem kEqBorel_10 (q : 𝕜) : kEqBorel q 1 0 = 1 := by rfl
@[simp] theorem kEqBorel_11 (q : 𝕜) : kEqBorel q 1 1 = eqZ q := by rfl

/-- Cyclically rotated lower-triangular equitable $K$-operator
$\mathcal{K}_X = \begin{pmatrix} 1 & 0 \\ X & 1 \end{pmatrix}$ in
$M_2(\mathrm{Equitable}\;\mathbb{k}\;q)$. -/
def kEqRotX (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) := triLowerMat 1 (eqX q) 1
theorem kEqRotX_def (q : 𝕜) : kEqRotX q = triLowerMat 1 (eqX q) 1 := by rfl
@[simp] theorem kEqRotX_00 (q : 𝕜) : kEqRotX q 0 0 = 1 := by rfl
@[simp] theorem kEqRotX_01 (q : 𝕜) : kEqRotX q 0 1 = 0 := by rfl
@[simp] theorem kEqRotX_10 (q : 𝕜) : kEqRotX q 1 0 = eqX q := by rfl
@[simp] theorem kEqRotX_11 (q : 𝕜) : kEqRotX q 1 1 = 1 := by rfl

/-- In the spin-$0$ (`m = 0`) Chevalley representation, both $\mathcal{K}_c^+$ and
$\mathcal{K}_c^-$ evaluate to the identity matrix. -/
theorem chevalleyLadderRep_zero_kChev {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (chevalleyLadderRep hq hqd 0).mapMatrix (kChevPlus q) = 1 ∧
      (chevalleyLadderRep hq hqd 0).mapMatrix (kChevMinus q) = 1 := by
  have h0 := chevalleyLadderRep_zero hq hqd
  constructor <;> ext i j a b <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]

/-- In the spin-$0$ (`m = 0`) equitable representation, $\mathcal{K}_e^+$, $\mathcal{K}_e^-$,
$\mathcal{K}_X$, and $\mathcal{K}_{\mathcal{B}}$ all evaluate to
$\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
theorem equitableLadderRep_zero_kMats {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableLadderRep hq hqd 0).mapMatrix (kEqPlus q) = triLowerMat 1 1 1 ∧
      (equitableLadderRep hq hqd 0).mapMatrix (kEqMinus q) = triLowerMat 1 1 1 ∧
      (equitableLadderRep hq hqd 0).mapMatrix (kEqRotX q) = triLowerMat 1 1 1 ∧
      (equitableLadderRep hq hqd 0).mapMatrix (kEqBorel q) = triLowerMat 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j a b <;> fin_cases i <;> fin_cases j <;>
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- In the spin-$1/2$ (`m = 1`) Chevalley representation,
$\rho_{V^{(1/2)}}(\mathcal{K}_c^+) = R^{(0)} R$. -/
theorem chevalleyLadderRep_one_kChevPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((chevalleyLadderRep hq hqd 1).mapMatrix (kChevPlus q)) =
      rZero q * rMatrix q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      TauCeti.quantumInteger_one hqd, mul_comm]

/-- In the spin-$1/2$ (`m = 1`) Chevalley representation,
$\rho_{V^{(1/2)}}(\mathcal{K}_c^-) = q\,R^{(0)} R_{21}^{-1}$. -/
theorem chevalleyLadderRep_one_kChevMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((chevalleyLadderRep hq hqd 1).mapMatrix (kChevMinus q)) =
      q • (rZero q * (rMatrix21 q)⁻¹) := by
  have h1 : -(q * (q - q⁻¹) * q⁻¹) = q⁻¹ - q := by field_simp [hq]; ring
  rw [rMatrix21_inv_eq hq, ← swapLeg_eq_permMatrix_mul]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      TauCeti.quantumInteger_one hqd, hq, h1]

/-- Explicit $4 \times 4$ constant $K$-matrix $\rho_{V^{(1/2)}}(\mathcal{K}_e^+)$ on
`Fin 2 × Fin 2`. -/
def kEqPlusSpinHalf (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦ if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then q
    else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then q⁻¹
    else if p = (1, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (0, 1) then 1
    else if p = (0, 1) ∧ r = (1, 0) then q⁻¹ * (q - q⁻¹)
    else if p = (1, 1) ∧ r = (1, 0) then q - q⁻¹ else 0
theorem kEqPlusSpinHalf_def (q : 𝕜) :
    kEqPlusSpinHalf q = Matrix.of fun p r ↦
      if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then q
      else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then q⁻¹
      else if p = (1, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (0, 1) then 1
      else if p = (0, 1) ∧ r = (1, 0) then q⁻¹ * (q - q⁻¹)
      else if p = (1, 1) ∧ r = (1, 0) then q - q⁻¹ else 0 := by rfl

/-- Explicit $4 \times 4$ constant $K$-matrix $\rho_{V^{(1/2)}}(\mathcal{K}_e^-)$ on
`Fin 2 × Fin 2`. -/
def kEqMinusSpinHalf (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦ if p = r then 1 else if p = (1, 0) ∧ r = (0, 0) then q⁻¹
    else if p = (1, 0) ∧ r = (0, 1) then -(q - q⁻¹) else if p = (1, 1) ∧ r = (0, 1) then q else 0
theorem kEqMinusSpinHalf_def (q : 𝕜) :
    kEqMinusSpinHalf q = Matrix.of fun p r ↦ if p = r then 1
      else if p = (1, 0) ∧ r = (0, 0) then q⁻¹ else if p = (1, 0) ∧ r = (0, 1) then -(q - q⁻¹)
      else if p = (1, 1) ∧ r = (0, 1) then q else 0 := by rfl

/-- Explicit $4 \times 4$ constant $K$-matrix $\rho_{V^{(1/2)}}(\mathcal{K}_{\mathcal{B}})$ on
`Fin 2 × Fin 2`. -/
def kBorelSpinHalf (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦ if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 0) ∧ r = (1, 0) then q⁻¹
    else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 1) ∧ r = (1, 1) then q
    else if p = (1, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (0, 1) then 1
    else if p = (0, 0) ∧ (r = (1, 0) ∨ r = (1, 1)) then q⁻¹ ^ 2 - 1
    else if p = (0, 1) ∧ (r = (1, 0) ∨ r = (1, 1)) then 1 - q⁻¹ ^ 2
    else if p = (0, 1) ∧ r = (0, 0) then q - q⁻¹ else if p = (1, 0) ∧ r = (1, 1) then q⁻¹ - q
    else 0
theorem kBorelSpinHalf_def (q : 𝕜) :
    kBorelSpinHalf q = Matrix.of fun p r ↦
      if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 0) ∧ r = (1, 0) then q⁻¹
      else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 1) ∧ r = (1, 1) then q
      else if p = (1, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (0, 1) then 1
      else if p = (0, 0) ∧ (r = (1, 0) ∨ r = (1, 1)) then q⁻¹ ^ 2 - 1
      else if p = (0, 1) ∧ (r = (1, 0) ∨ r = (1, 1)) then 1 - q⁻¹ ^ 2
      else if p = (0, 1) ∧ r = (0, 0) then q - q⁻¹ else if p = (1, 0) ∧ r = (1, 1) then q⁻¹ - q
      else 0 := by rfl

/-- Explicit $4 \times 4$ constant $K$-matrix $\rho_{V^{(1/2)}}(\mathcal{K}_X)$ on
`Fin 2 × Fin 2`. -/
def kRotXSpinHalf (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦ if p = r then 1 else if p = (1, 0) ∧ r = (0, 0) then q
    else if p = (1, 1) ∧ r = (0, 1) then q⁻¹ else 0
theorem kRotXSpinHalf_def (q : 𝕜) :
    kRotXSpinHalf q = Matrix.of fun p r ↦ if p = r then 1
      else if p = (1, 0) ∧ r = (0, 0) then q else if p = (1, 1) ∧ r = (0, 1) then q⁻¹
      else 0 := by rfl

/-- Spin-$1/2$ (`m = 1`) evaluation of $\mathcal{K}_e^+$ equals `kEqPlusSpinHalf q`. -/
theorem equitableLadderRep_one_kEqPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kEqPlus q)) = kEqPlusSpinHalf q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [kEqPlusSpinHalf_def, Matrix.mul_apply, Fin.sum_univ_two, hq]

/-- Spin-$1/2$ (`m = 1`) evaluation of $\mathcal{K}_e^-$ equals `kEqMinusSpinHalf q`. -/
theorem equitableLadderRep_one_kEqMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kEqMinus q)) = kEqMinusSpinHalf q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [kEqMinusSpinHalf_def]

/-- Spin-$1/2$ (`m = 1`) evaluation of $\mathcal{K}_{\mathcal{B}}$ equals `kBorelSpinHalf q`. -/
theorem equitableLadderRep_one_kBorel {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kEqBorel q)) = kBorelSpinHalf q := by
  have h1 : q⁻¹ * (q⁻¹ - q) = (q ^ 2)⁻¹ - 1 := by field_simp [hq]
  have h2 : (q - q⁻¹) * q⁻¹ = 1 - (q ^ 2)⁻¹ := by field_simp [hq]
  have h3 : (q - q⁻¹) * (q⁻¹ - q) + q ^ 2 - 1 = 1 - (q ^ 2)⁻¹ := by field_simp [hq]; ring
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [kBorelSpinHalf_def, Matrix.mul_apply, Fin.sum_univ_two, ← sq, h1, h2, h3]

/-- Spin-$1/2$ (`m = 1`) evaluation of $\mathcal{K}_X$ equals `kRotXSpinHalf q`. -/
theorem equitableLadderRep_one_kRotX {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kEqRotX q)) = kRotXSpinHalf q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rcases fin2_or i₁ with rfl | rfl <;> rcases fin2_or i₂ with rfl | rfl <;>
    rcases fin2_or j₁ with rfl | rfl <;> rcases fin2_or j₂ with rfl | rfl <;>
    simp [kRotXSpinHalf_def]

private def spinHalfCycleMat : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else -1
private def spinHalfCycleMatInv : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then -1 else if j = 0 then 1 else 0
private lemma spinHalfCycleMat_mul_inv :
    (spinHalfCycleMat : Matrix (Fin 2) (Fin 2) 𝕜) * spinHalfCycleMatInv = 1 ∧
      (spinHalfCycleMatInv : Matrix (Fin 2) (Fin 2) 𝕜) * spinHalfCycleMat = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinHalfCycleMat, spinHalfCycleMatInv, Matrix.mul_apply, Fin.sum_univ_two]

private def spinHalfCycleAlgHom : Matrix (Fin 2) (Fin 2) 𝕜 →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 where
  toFun M := spinHalfCycleMat * M * spinHalfCycleMatInv
  map_one' := by simp [(spinHalfCycleMat_mul_inv (𝕜 := 𝕜)).1]
  map_mul' A B := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (spinHalfCycleMatInv (𝕜 := 𝕜)),
      (spinHalfCycleMat_mul_inv (𝕜 := 𝕜)).2, Matrix.one_mul]
  map_zero' := by simp
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (spinHalfCycleMat_mul_inv (𝕜 := 𝕜)).1]

/-- All four explicit $4 \times 4$ spin-$1/2$ equitable $K$-matrices satisfy the scalar
Freidel--Maillet equations with `(rMatrix q, rZero q)`. -/
theorem isScalarFreidelMailletPair_spinHalf_equitable {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kEqPlusSpinHalf q) (kEqPlusSpinHalf q) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kEqMinusSpinHalf q) (kEqMinusSpinHalf q) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kEqPlusSpinHalf q)
        (kEqMinusSpinHalf q)) ∧
    (IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kBorelSpinHalf q) (kBorelSpinHalf q) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kRotXSpinHalf q) (kRotXSpinHalf q) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q) (kBorelSpinHalf q) (kRotXSpinHalf q)) := by
  have hEq := isScalarFreidelMailletPair_equitableLadder hq hqd 1
  rw [equitableLadderRep_one_kEqPlus hq hqd, equitableLadderRep_one_kEqMinus hq hqd] at hEq
  let ρRot := (spinHalfCycleAlgHom (𝕜 := 𝕜)).comp (equitableLadderRep hq hqd 1)
  have hXYZ : ρRot (eqX q) = equitableLadderRep hq hqd 1 (eqY q) ∧
      ρRot (eqY q) = equitableLadderRep hq hqd 1 (eqZ q) ∧
      ρRot (eqZ q) = equitableLadderRep hq hqd 1 (eqX q) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [ρRot, spinHalfCycleAlgHom, spinHalfCycleMat, spinHalfCycleMatInv, Matrix.mul_apply,
        Fin.sum_univ_two, sub_eq_add_neg, add_comm]
  have hKB : blockMatrix (ρRot.mapMatrix (kEqPlus q)) = kBorelSpinHalf q := by
    rw [← equitableLadderRep_one_kBorel hq hqd]
    congr 1; ext i j a b; fin_cases i <;> fin_cases j <;>
      simp [map_sub, map_mul, hXYZ.1, hXYZ.2.1]
  have hKX : blockMatrix (ρRot.mapMatrix (kEqMinus q)) = kRotXSpinHalf q := by
    rw [← equitableLadderRep_one_kRotX hq hqd]
    congr 1; ext i j a b; fin_cases i <;> fin_cases j <;> simp [hXYZ.2.2]
  refine ⟨hEq, ?_⟩; rw [← hKB, ← hKX]
  exact isScalarFM_triple ρRot (isFreidelMailletPair_kEqPlus hq hqd)
    (isFreidelMailletPair_kEqMinus hq hqd) (isFreidelMailletPair_kEqPlus_kEqMinus hq hqd)

end ConstantKMatrices

end Papers.arxiv_2106_11715
