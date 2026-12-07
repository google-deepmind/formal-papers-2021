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

public import Papers.arxiv_2106_11715.FreidelMailletBorel

import Mathlib.Tactic

/-!
# Hopf Algebra Rules and Quantum Determinant/Trace Casimir Formulas

This module formalizes Proposition 3.9, equation `(3.56)`, and equations `(3.57)`--`(3.58)` of
Subsection 3.3 of Pascal Baseilhac, *Freidel--Maillet type presentations of $U_q(sl_2)$*
(`arXiv:2106.11715v2`, `main.tex` lines 1240--1296) under standard
Lean axioms.

## Main declarations

* `lZeroPlusQuot`, `lZeroMinusBarQuot`, `comul_kChevPlus_eq_matMulTensor212_quot`,
  `comul_kChevMinus_eq_matMulTensor212_quot`, `comul_kChev_entries`,
  `comul_kEqPlus_eq_matMulTensor212_quot`, `comul_kEqMinus_eq_matMulTensor212_quot`,
  `comul_kEqPlus_via_phi_symm`, `comul_kEqMinus_via_phi_symm`, `comul_kEqPlus_entries`,
  `comul_kEqMinus_entries`, `counit_kChevPlus`, `counit_kChevMinus`, `counit_kEqPlus`,
  `counit_kEqMinus`, `mul_antipode_lTensor_comul_mapMatrix`,
  `mul_antipode_rTensor_comul_mapMatrix`, `kChev_antipode_compat`, `kEq_antipode_compat`:
  comultiplication, counit, and antipode compatibility on Chevalley and equitable $K$-operators.
* `qDetFM`, `qDetFM_eq_entries`, `qDetFM_kChev`, `qDetFM_kEq`,
  `equitableEquivChevalley_qDetFM_kEq`, `qTrace`, `qTrace_eq_trace_diag_mul`, `kChevMinusBisInv`,
  `kEqMinusBisInv`, `kChevMinusBis_mul_inv`, `kEqMinusBis_mul_inv`, `qTrace_kChevBis_eq_casimir`,
  `qTrace_kEqBis_eq_casimir`, `equitableEquivChevalley_qTrace_kEqBis`: Freidel--Maillet quantum
  determinant and quantum trace derivations of `chevCasimir` and `eqCasimir`.

## Source correspondence

Corresponds to `main.tex`:

* Proposition 3.9 (`\label{DeltaKcpm}`,
  lines 1240--1273) and equation `(3.56)` (`\label{aKpmsl}`, lines 1275--1281):
  `lZeroPlusQuot`, `lZeroMinusBarQuot`, `comul_kChevPlus_eq_matMulTensor212_quot`,
  `comul_kChevMinus_eq_matMulTensor212_quot`, `comul_kChev_entries`,
  `comul_kEqPlus_eq_matMulTensor212_quot`, `comul_kEqMinus_eq_matMulTensor212_quot`,
  `comul_kEqPlus_via_phi_symm`, `comul_kEqMinus_via_phi_symm`, `comul_kEqPlus_entries`,
  `comul_kEqMinus_entries`, `counit_kChevPlus`, `counit_kChevMinus`, `counit_kEqPlus`,
  `counit_kEqMinus`, `kChev_antipode_compat`, `kChev_antipode_compat_entries`,
  `kEq_antipode_compat`, `kEq_antipode_compat_entries`.
* Equations `(3.57)`--`(3.58)` (`\label{qdetFM}`, lines 1284--1295): `qDetFM`, `qDetFM_kChev`,
  `qDetFM_kEq`, `equitableEquivChevalley_qDetFM_kEq`, `qTrace`, `qTrace_eq_trace_diag_mul`,
  `kChevMinusBisInv`, `kEqMinusBisInv`, `kChevMinusBis_mul_inv`, `kEqMinusBis_mul_inv`,
  `qTrace_kChevBis_eq_casimir`, `qTrace_kEqBis_eq_casimir`,
  `equitableEquivChevalley_qTrace_kEqBis`.

## Formalization Notes

None (uses the repaired `kChevMinusBis` from `(3.51)` for `qTrace_kChevBis_eq_casimir`).
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases_hopf (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. Hopf algebra rules on Chevalley and equitable $K$-operators -/

section HopfRulesOnKOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Quotient Cartan matrix $\mathcal{L}^{0,+}|_{U'_q(\mathfrak{sl}_2)} \in
M_2(U'_q(\mathfrak{sl}_2))$. -/
def lZeroPlusQuot (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  (quotMk q).mapMatrix (lZeroPlus q)

theorem lZeroPlusQuot_def (q : 𝕜) : lZeroPlusQuot q = (quotMk q).mapMatrix (lZeroPlus q) := by rfl
@[simp] theorem lZeroPlusQuot_00 (q : 𝕜) : lZeroPlusQuot q 0 0 = quotMk q (k₁ q) := by rfl
@[simp] theorem lZeroPlusQuot_01 (q : 𝕜) : lZeroPlusQuot q 0 1 = 0 := by simp [lZeroPlusQuot_def]
@[simp] theorem lZeroPlusQuot_10 (q : 𝕜) : lZeroPlusQuot q 1 0 = 0 := by simp [lZeroPlusQuot_def]
@[simp] theorem lZeroPlusQuot_11 (q : 𝕜) : lZeroPlusQuot q 1 1 = quotMk q (k₁Inv q) := by
  simp [lZeroPlusQuot_def, quotMk_k₂_eq_k₁Inv q]

/-- Quotient swapped inverse Cartan matrix $\bar{\mathcal{L}}^{0,-}|_{U'_q(\mathfrak{sl}_2)} \in
M_2(U'_q(\mathfrak{sl}_2))$. -/
def lZeroMinusBarQuot (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  (quotMk q).mapMatrix (lZeroMinusBar q)

theorem lZeroMinusBarQuot_def (q : 𝕜) :
    lZeroMinusBarQuot q = (quotMk q).mapMatrix (lZeroMinusBar q) := by rfl
@[simp] theorem lZeroMinusBarQuot_00 (q : 𝕜) : lZeroMinusBarQuot q 0 0 = quotMk q (k₁ q) := by
  simp [lZeroMinusBarQuot_def, quotMk_k₂Inv_eq_k₁ q]
@[simp] theorem lZeroMinusBarQuot_01 (q : 𝕜) : lZeroMinusBarQuot q 0 1 = 0 := by
  simp [lZeroMinusBarQuot_def]
@[simp] theorem lZeroMinusBarQuot_10 (q : 𝕜) : lZeroMinusBarQuot q 1 0 = 0 := by
  simp [lZeroMinusBarQuot_def]
@[simp] theorem lZeroMinusBarQuot_11 (q : 𝕜) :
    lZeroMinusBarQuot q 1 1 = quotMk q (k₁Inv q) := by rfl

private lemma rTensor_algHom_injective {A B C : Type*} [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] [Ring C] [Algebra 𝕜 C] (f : A →ₐ[𝕜] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id 𝕜 C)) := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have hfun : (Algebra.TensorProduct.map f (AlgHom.id 𝕜 C)).toLinearMap =
      f.toLinearMap.rTensor C := by ext a c; rfl
  have hlin : f.toLinearMap.rTensor C x = f.toLinearMap.rTensor C y := by rwa [← hfun]
  simpa only [← LinearMap.rTensor_comp_apply, hg, LinearMap.rTensor_id, LinearMap.id_apply]
    using congrArg (g.rTensor C) hlin

private lemma comul_mapMatrix_eq_matMulTensor212_quot {H : Type*} [Ring H] [Bialgebra 𝕜 H]
    {q : 𝕜} (f : H →ₐc[𝕜] UqGl2 𝕜 q) (hf : Function.Injective f)
    {K : Matrix (Fin 2) (Fin 2) H} {L₀ L KD : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q)}
    {L₀Quot LQuot : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q)}
    (hK : f.toAlgHom.mapMatrix K = KD) (hL₀ : (quotMk q).mapMatrix L₀ = L₀Quot)
    (hL : (quotMk q).mapMatrix L = LQuot)
    (hComulD : (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q)).mapMatrix KD = matMulTensor212 L₀ KD L) :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 H) ((quotMk q).comp f.toAlgHom)).mapMatrix
        ((Coalgebra.comul (R := 𝕜)).mapMatrix K) =
      matMulTensor212 L₀Quot K LQuot := by
  have hΨ := rTensor_algHom_injective (C := UqGl2Quot 𝕜 q) f.toAlgHom hf
  ext i j; apply hΨ
  have hmap : (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id 𝕜 (UqGl2Quot 𝕜 q))).comp
      (Algebra.TensorProduct.map (AlgHom.id 𝕜 H) ((quotMk q).comp f.toAlgHom)) =
      (Algebra.TensorProduct.map (AlgHom.id 𝕜 (UqGl2 𝕜 q)) (quotMk q)).comp
        (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, AlgHom.id_comp, AlgHom.id_comp]
  have h1 : Algebra.TensorProduct.map f.toAlgHom (AlgHom.id 𝕜 (UqGl2Quot 𝕜 q))
      (((Algebra.TensorProduct.map (AlgHom.id 𝕜 H) ((quotMk q).comp f.toAlgHom)).mapMatrix
        ((Coalgebra.comul (R := 𝕜)).mapMatrix K)) i j) =
      (Algebra.TensorProduct.map (AlgHom.id 𝕜 (UqGl2 𝕜 q)) (quotMk q))
        (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q) (KD i j)) := by
    simp only [AlgHom.mapMatrix_apply, LinearMap.mapMatrix_apply, Matrix.map_apply,
      ← Bialgebra.comulAlgHom_apply]
    rw [← AlgHom.comp_apply, hmap, AlgHom.comp_apply]
    congr 1
    have hKij : f.toAlgHom (K i j) = KD i j := by
      simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hK i) j
    rw [← hKij]
    exact (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) (K i j))
  have h2 : (Algebra.TensorProduct.map (AlgHom.id 𝕜 (UqGl2 𝕜 q)) (quotMk q))
      (Bialgebra.comulAlgHom 𝕜 (UqGl2 𝕜 q) (KD i j)) =
      Algebra.TensorProduct.map f.toAlgHom (AlgHom.id 𝕜 (UqGl2Quot 𝕜 q))
        (matMulTensor212 L₀Quot K LQuot i j) := by
    have hD := congrFun (congrFun hComulD i) j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at hD
    rw [hD, matMulTensor212_apply, matMulTensor212_apply]; simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hK_ab : f.toAlgHom (K a b) = KD a b := by
      simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hK a) b
    have hL₀_ia : quotMk q (L₀ i a) = L₀Quot i a := by
      simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hL₀ i) a
    have hL_bj : quotMk q (L b j) = LQuot b j := by
      simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hL b) j
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, hK_ab, hL₀_ia, hL_bj]
  exact h1.trans h2

/-- Matrix coproduct identity on `kChevPlus q` via restriction to `UqGl2Quot 𝕜 q`. -/
theorem comul_kChevPlus_eq_matMulTensor212_quot (q : 𝕜) :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Chevalley 𝕜 q))
        (chevalleyToUqGl2Quot q).toAlgHom).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kChevPlus q)) =
    matMulTensor212 (lZeroMinusBarQuot q) (kChevPlus q) (lPlusQuot q) := by
  have hcomp : (chevalleyToUqGl2Quot q).toAlgHom =
      (quotMk q).comp (chevalleyToUqGl2 q).toAlgHom :=
    AlgHom.ext fun x ↦ chevalleyToUqGl2Quot_apply q x
  rw [hcomp]
  exact comul_mapMatrix_eq_matMulTensor212_quot (chevalleyToUqGl2 q)
    (chevalleyToUqGl2_injective q) (chevalleyToUqGl2_mapMatrix_kChevPlus q)
    (lZeroMinusBarQuot_def q).symm (lPlusQuot_def q).symm (comul_kDressedPlus q 0)

/-- Matrix coproduct identity on `kChevMinus q` via restriction to `UqGl2Quot 𝕜 q`. -/
theorem comul_kChevMinus_eq_matMulTensor212_quot (q : 𝕜) :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Chevalley 𝕜 q))
        (chevalleyToUqGl2Quot q).toAlgHom).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kChevMinus q)) =
    matMulTensor212 (lZeroPlusQuot q) (kChevMinus q) (lMinusQuot q) := by
  have hcomp : (chevalleyToUqGl2Quot q).toAlgHom =
      (quotMk q).comp (chevalleyToUqGl2 q).toAlgHom :=
    AlgHom.ext fun x ↦ chevalleyToUqGl2Quot_apply q x
  rw [hcomp]
  exact comul_mapMatrix_eq_matMulTensor212_quot (chevalleyToUqGl2 q)
    (chevalleyToUqGl2_injective q) (chevalleyToUqGl2_mapMatrix_kChevMinus q)
    (lZeroPlusQuot_def q).symm (lMinusQuot_def q).symm (comul_kDressedMinus q 0)

private lemma comul_one_tmul {H : Type*} [Ring H] [Bialgebra 𝕜 H] :
    Coalgebra.comul (R := 𝕜) (1 : H) = 1 ⊗ₜ[𝕜] 1 :=
  (Bialgebra.comulAlgHom 𝕜 H).map_one.trans Algebra.TensorProduct.one_def

/-- Explicit entrywise coproduct formulas for `kChevPlus q` and `kChevMinus q`. -/
theorem comul_kChev_entries (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (kChevPlus q 0 0) = chevK q ⊗ₜ[𝕜] chevK q ∧
    Coalgebra.comul (R := 𝕜) (kChevPlus q 0 1) =
      ((q - q⁻¹) • (chevK q * chevF q)) ⊗ₜ[𝕜] 1 +
        chevK q ⊗ₜ[𝕜] ((q - q⁻¹) • (chevK q * chevF q)) ∧
    Coalgebra.comul (R := 𝕜) (kChevPlus q 1 0) = 0 ∧
    Coalgebra.comul (R := 𝕜) (kChevPlus q 1 1) = chevKInv q ⊗ₜ[𝕜] chevKInv q ∧
    Coalgebra.comul (R := 𝕜) (kChevMinus q 0 0) = 1 ⊗ₜ[𝕜] 1 ∧
    Coalgebra.comul (R := 𝕜) (kChevMinus q 0 1) = 0 ∧
    Coalgebra.comul (R := 𝕜) (kChevMinus q 1 0) =
      (-(q * (q - q⁻¹)) • (chevKInv q * chevE q)) ⊗ₜ[𝕜] chevKInv q +
        1 ⊗ₜ[𝕜] (-(q * (q - q⁻¹)) • (chevKInv q * chevE q)) ∧
    Coalgebra.comul (R := 𝕜) (kChevMinus q 1 1) = 1 ⊗ₜ[𝕜] 1 := by
  refine ⟨chevComul_k q, ?_, map_zero _, chevComul_kInv q,
    comul_one_tmul, map_zero _, ?_, comul_one_tmul⟩
  · rw [kChevPlus_01, ← Bialgebra.comulAlgHom_apply, map_smul, map_mul]
    simp only [Bialgebra.comulAlgHom_apply, chevComul_k, chevComul_f, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, chevK_mul_chevKInv, mul_one,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  · rw [kChevMinus_10, ← Bialgebra.comulAlgHom_apply, map_smul, map_mul]
    simp only [Bialgebra.comulAlgHom_apply, chevComul_kInv, chevComul_e, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, chevKInv_mul_chevK, mul_one,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul]

/-- Matrix coproduct identity on `kEqPlus q` pushed along `id ⊗ equitableToUqGl2Quot`. -/
theorem comul_kEqPlus_eq_matMulTensor212_quot (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Equitable 𝕜 q))
        (equitableToUqGl2Quot q).toAlgHom).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kEqPlus q)) =
    matMulTensor212 (lZeroMinusBarQuot q) (kEqPlus q) (lPlusQuot q) := by
  have hcomp : (equitableToUqGl2Quot q).toAlgHom =
      (quotMk q).comp (equitableToUqGl2 q).toAlgHom :=
    AlgHom.ext fun x ↦ equitableToUqGl2Quot_apply q x
  rw [hcomp]
  exact comul_mapMatrix_eq_matMulTensor212_quot (equitableToUqGl2 q)
    (equitableToUqGl2_injective q) (equitableToUqGl2_mapMatrix_kEqPlus q)
    (lZeroMinusBarQuot_def q).symm (lPlusQuot_def q).symm (comul_kDressedPlus q 1)

/-- Matrix coproduct identity on `kEqMinus q` pushed along `id ⊗ equitableToUqGl2Quot`. -/
theorem comul_kEqMinus_eq_matMulTensor212_quot (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Equitable 𝕜 q))
        (equitableToUqGl2Quot q).toAlgHom).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kEqMinus q)) =
    matMulTensor212 (lZeroPlusQuot q) (kEqMinus q) (lMinusQuot q) := by
  have hcomp : (equitableToUqGl2Quot q).toAlgHom =
      (quotMk q).comp (equitableToUqGl2 q).toAlgHom :=
    AlgHom.ext fun x ↦ equitableToUqGl2Quot_apply q x
  rw [hcomp]
  exact comul_mapMatrix_eq_matMulTensor212_quot (equitableToUqGl2 q)
    (equitableToUqGl2_injective q) (equitableToUqGl2_mapMatrix_kEqMinus q)
    (lZeroPlusQuot_def q).symm (lMinusQuot_def q).symm (comul_kDressedMinus q 1)

/-- Explicit `equitableEquivChevalley` formulation of the coproduct of `kEqPlus q`: pushing
`Coalgebra.comul.mapMatrix (kEqPlus q)` along `id ⊗ (chevalleyToUqGl2Quot ∘ φ)` equals
`matMulTensor212 (lZeroMinusBarQuot q) (kEqPlus q) (lPlusQuot q)`. -/
theorem comul_kEqPlus_via_phi_symm (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Equitable 𝕜 q))
        ((chevalleyToUqGl2Quot q).toAlgHom.comp
          (equitableEquivChevalley (TauCeti.ne_zero_of_sub_inv_ne_zero Fact.out)
            Fact.out).toAlgHom)).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kEqPlus q)) =
    matMulTensor212 (lZeroMinusBarQuot q) (kEqPlus q) (lPlusQuot q) := by
  have heq : (chevalleyToUqGl2Quot q).toAlgHom.comp
      (equitableEquivChevalley (TauCeti.ne_zero_of_sub_inv_ne_zero Fact.out)
        Fact.out).toAlgHom = (equitableToUqGl2Quot q).toAlgHom := by
    apply eq_hom_ext <;> simp [chevalleyToUqGl2Quot_apply, quotMk_k₂_eq_k₁Inv, quotMk_k₂Inv_eq_k₁]
  rw [heq]
  exact comul_kEqPlus_eq_matMulTensor212_quot q

/-- Explicit `equitableEquivChevalley` formulation of the coproduct of `kEqMinus q`: pushing
`Coalgebra.comul.mapMatrix (kEqMinus q)` along `id ⊗ (chevalleyToUqGl2Quot ∘ φ)` equals
`matMulTensor212 (lZeroPlusQuot q) (kEqMinus q) (lMinusQuot q)`. -/
theorem comul_kEqMinus_via_phi_symm (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Algebra.TensorProduct.map (AlgHom.id 𝕜 (Equitable 𝕜 q))
        ((chevalleyToUqGl2Quot q).toAlgHom.comp
          (equitableEquivChevalley (TauCeti.ne_zero_of_sub_inv_ne_zero Fact.out)
            Fact.out).toAlgHom)).mapMatrix
      ((Coalgebra.comul (R := 𝕜)).mapMatrix (kEqMinus q)) =
    matMulTensor212 (lZeroPlusQuot q) (kEqMinus q) (lMinusQuot q) := by
  have heq : (chevalleyToUqGl2Quot q).toAlgHom.comp
      (equitableEquivChevalley (TauCeti.ne_zero_of_sub_inv_ne_zero Fact.out)
        Fact.out).toAlgHom = (equitableToUqGl2Quot q).toAlgHom := by
    apply eq_hom_ext <;> simp [chevalleyToUqGl2Quot_apply, quotMk_k₂_eq_k₁Inv, quotMk_k₂Inv_eq_k₁]
  rw [heq]
  exact comul_kEqMinus_eq_matMulTensor212_quot q

/-- Explicit entrywise coproduct formulas for `kEqPlus q` in
`Equitable 𝕜 q ⊗[𝕜] Equitable 𝕜 q`. -/
theorem comul_kEqPlus_entries (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Coalgebra.comul (R := 𝕜) (kEqPlus q 0 0) = eqX q ⊗ₜ[𝕜] eqX q ∧
    Coalgebra.comul (R := 𝕜) (kEqPlus q 0 1) =
      (eqX q * eqY q - eqX q) ⊗ₜ[𝕜] 1 + eqX q ⊗ₜ[𝕜] (eqX q * eqY q) - 1 ⊗ₜ[𝕜] 1 ∧
    Coalgebra.comul (R := 𝕜) (kEqPlus q 1 0) = 1 ⊗ₜ[𝕜] 1 ∧
    Coalgebra.comul (R := 𝕜) (kEqPlus q 1 1) = (eqY q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqY q := by
  refine ⟨eqComul_x q, ?_, comul_one_tmul, eqComul_y q⟩
  rw [kEqPlus_01, ← Bialgebra.comulAlgHom_apply, map_sub, map_mul, map_one]
  simp only [Bialgebra.comulAlgHom_apply, eqComul_x, eqComul_y, mul_add, mul_sub, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, eqX_mul_eqXInv, Algebra.TensorProduct.one_def]

/-- Explicit entrywise coproduct formulas for `kEqMinus q` in
`Equitable 𝕜 q ⊗[𝕜] Equitable 𝕜 q`. -/
theorem comul_kEqMinus_entries (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Coalgebra.comul (R := 𝕜) (kEqMinus q 0 0) = 1 ⊗ₜ[𝕜] 1 ∧
    Coalgebra.comul (R := 𝕜) (kEqMinus q 0 1) = 0 ∧
    Coalgebra.comul (R := 𝕜) (kEqMinus q 1 0) = (eqZ q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqZ q ∧
    Coalgebra.comul (R := 𝕜) (kEqMinus q 1 1) = 1 ⊗ₜ[𝕜] 1 :=
  ⟨comul_one_tmul, map_zero _, eqComul_z q, comul_one_tmul⟩

/-- Matrix counit formula $\varepsilon(\mathcal{K}_c^+) = \mathcal{K}^{0,0}$. -/
theorem counit_kChevPlus (q : 𝕜) :
    (Coalgebra.counit (R := 𝕜)).mapMatrix (kChevPlus q) = kZeroAlpha 𝕜 0 := by
  ext i j; rw [LinearMap.mapMatrix_apply, Matrix.map_apply, ← Bialgebra.counitAlgHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kChevPlus_00, kChevPlus_01, kChevPlus_10, kChevPlus_11, map_smul, map_mul]

/-- Matrix counit formula $\varepsilon(\mathcal{K}_c^-) = \mathcal{K}^{0,0}$. -/
theorem counit_kChevMinus (q : 𝕜) :
    (Coalgebra.counit (R := 𝕜)).mapMatrix (kChevMinus q) = kZeroAlpha 𝕜 0 := by
  ext i j; rw [LinearMap.mapMatrix_apply, Matrix.map_apply, ← Bialgebra.counitAlgHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kChevMinus_00, kChevMinus_01, kChevMinus_10, kChevMinus_11, map_neg, map_smul, map_mul]

/-- Matrix counit formula $\varepsilon(\mathcal{K}_e^+) = \mathcal{K}^{0,1}$. -/
theorem counit_kEqPlus (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Coalgebra.counit (R := 𝕜)).mapMatrix (kEqPlus q) = kZeroAlpha 𝕜 1 := by
  ext i j; rw [LinearMap.mapMatrix_apply, Matrix.map_apply, ← Bialgebra.counitAlgHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kEqPlus_00, kEqPlus_01, kEqPlus_10, kEqPlus_11, map_sub, map_mul]

/-- Matrix counit formula $\varepsilon(\mathcal{K}_e^-) = \mathcal{K}^{0,1}$. -/
theorem counit_kEqMinus (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (Coalgebra.counit (R := 𝕜)).mapMatrix (kEqMinus q) = kZeroAlpha 𝕜 1 := by
  ext i j; rw [LinearMap.mapMatrix_apply, Matrix.map_apply, ← Bialgebra.counitAlgHom_apply]
  fin_cases i <;> fin_cases j <;>
    simp [kEqMinus_00, kEqMinus_01, kEqMinus_10, kEqMinus_11]

/-- General left antipode compatibility $\mu \circ (\mathrm{id} \otimes S) \circ \Delta(M) =
\eta(\varepsilon(M))$ on $2 \times 2$ matrices over a Hopf algebra `H`. -/
theorem mul_antipode_lTensor_comul_mapMatrix {H : Type*} [Ring H] [HopfAlgebra 𝕜 H]
    (M : Matrix (Fin 2) (Fin 2) H) :
    (LinearMap.mul' 𝕜 H ∘ₗ (HopfAlgebra.antipode 𝕜).lTensor H ∘ₗ Coalgebra.comul).mapMatrix M =
      (algebraMap 𝕜 H).mapMatrix ((Coalgebra.counit (R := 𝕜)).mapMatrix M) := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.comp_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply]

/-- General right antipode compatibility $\mu \circ (S \otimes \mathrm{id}) \circ \Delta(M) =
\eta(\varepsilon(M))$ on $2 \times 2$ matrices over a Hopf algebra `H`. -/
theorem mul_antipode_rTensor_comul_mapMatrix {H : Type*} [Ring H] [HopfAlgebra 𝕜 H]
    (M : Matrix (Fin 2) (Fin 2) H) :
    (LinearMap.mul' 𝕜 H ∘ₗ (HopfAlgebra.antipode 𝕜).rTensor H ∘ₗ Coalgebra.comul).mapMatrix M =
      (algebraMap 𝕜 H).mapMatrix ((Coalgebra.counit (R := 𝕜)).mapMatrix M) := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply]

/-- Matrix antipode compatibility $(\mu \circ (\mathrm{id} \otimes S) \circ \Delta)
(\mathcal{K}_c^\pm) = (\mu \circ (S \otimes \mathrm{id}) \circ \Delta)(\mathcal{K}_c^\pm) =
\mathcal{K}^{0,0}$. -/
theorem kChev_antipode_compat (q : 𝕜) :
    ((LinearMap.mul' 𝕜 (Chevalley 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (Chevalley 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kChevPlus q) = (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 0) ∧
      (LinearMap.mul' 𝕜 (Chevalley 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (Chevalley 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kChevPlus q) = (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 0)) ∧
    ((LinearMap.mul' 𝕜 (Chevalley 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (Chevalley 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kChevMinus q) = (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 0) ∧
      (LinearMap.mul' 𝕜 (Chevalley 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (Chevalley 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kChevMinus q) = (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 0)) := by
  simp only [mul_antipode_lTensor_comul_mapMatrix, mul_antipode_rTensor_comul_mapMatrix,
    counit_kChevPlus, counit_kChevMinus, and_self]

/-- Entrywise antipode compatibility on `kChevPlus q` and `kChevMinus q`. -/
theorem kChev_antipode_compat_entries (q : 𝕜) (i j : Fin 2) :
    (LinearMap.mul' 𝕜 (Chevalley 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).lTensor (Chevalley 𝕜 q) (Coalgebra.comul (kChevPlus q i j))) =
      algebraMap 𝕜 (Chevalley 𝕜 q) (kZeroAlpha 𝕜 0 i j) ∧
      LinearMap.mul' 𝕜 (Chevalley 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).rTensor (Chevalley 𝕜 q) (Coalgebra.comul (kChevPlus q i j))) =
      algebraMap 𝕜 (Chevalley 𝕜 q) (kZeroAlpha 𝕜 0 i j)) ∧
    (LinearMap.mul' 𝕜 (Chevalley 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).lTensor (Chevalley 𝕜 q) (Coalgebra.comul (kChevMinus q i j))) =
      algebraMap 𝕜 (Chevalley 𝕜 q) (kZeroAlpha 𝕜 0 i j) ∧
      LinearMap.mul' 𝕜 (Chevalley 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).rTensor (Chevalley 𝕜 q) (Coalgebra.comul (kChevMinus q i j))) =
      algebraMap 𝕜 (Chevalley 𝕜 q) (kZeroAlpha 𝕜 0 i j)) := by
  rcases kChev_antipode_compat q with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨congrFun (congrFun h1 i) j, congrFun (congrFun h2 i) j⟩,
    ⟨congrFun (congrFun h3 i) j, congrFun (congrFun h4 i) j⟩⟩

/-- Matrix antipode compatibility $(\mu \circ (\mathrm{id} \otimes S) \circ \Delta)
(\mathcal{K}_e^\pm) = (\mu \circ (S \otimes \mathrm{id}) \circ \Delta)(\mathcal{K}_e^\pm) =
\mathcal{K}^{0,1}$. -/
theorem kEq_antipode_compat (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    ((LinearMap.mul' 𝕜 (Equitable 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (Equitable 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kEqPlus q) = (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 1) ∧
      (LinearMap.mul' 𝕜 (Equitable 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (Equitable 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kEqPlus q) = (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 1)) ∧
    ((LinearMap.mul' 𝕜 (Equitable 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).lTensor (Equitable 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kEqMinus q) = (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 1) ∧
      (LinearMap.mul' 𝕜 (Equitable 𝕜 q) ∘ₗ
        (HopfAlgebra.antipode 𝕜).rTensor (Equitable 𝕜 q) ∘ₗ Coalgebra.comul).mapMatrix
      (kEqMinus q) = (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (kZeroAlpha 𝕜 1)) := by
  simp only [mul_antipode_lTensor_comul_mapMatrix, mul_antipode_rTensor_comul_mapMatrix,
    counit_kEqPlus, counit_kEqMinus, and_self]

/-- Entrywise antipode compatibility on `kEqPlus q` and `kEqMinus q`. -/
theorem kEq_antipode_compat_entries (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] (i j : Fin 2) :
    (LinearMap.mul' 𝕜 (Equitable 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).lTensor (Equitable 𝕜 q) (Coalgebra.comul (kEqPlus q i j))) =
      algebraMap 𝕜 (Equitable 𝕜 q) (kZeroAlpha 𝕜 1 i j) ∧
      LinearMap.mul' 𝕜 (Equitable 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).rTensor (Equitable 𝕜 q) (Coalgebra.comul (kEqPlus q i j))) =
      algebraMap 𝕜 (Equitable 𝕜 q) (kZeroAlpha 𝕜 1 i j)) ∧
    (LinearMap.mul' 𝕜 (Equitable 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).lTensor (Equitable 𝕜 q) (Coalgebra.comul (kEqMinus q i j))) =
      algebraMap 𝕜 (Equitable 𝕜 q) (kZeroAlpha 𝕜 1 i j) ∧
      LinearMap.mul' 𝕜 (Equitable 𝕜 q)
        ((HopfAlgebra.antipode 𝕜).rTensor (Equitable 𝕜 q) (Coalgebra.comul (kEqMinus q i j))) =
      algebraMap 𝕜 (Equitable 𝕜 q) (kZeroAlpha 𝕜 1 i j)) := by
  rcases kEq_antipode_compat q with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨congrFun (congrFun h1 i) j, congrFun (congrFun h2 i) j⟩,
    ⟨congrFun (congrFun h3 i) j, congrFun (congrFun h4 i) j⟩⟩

end HopfRulesOnKOperators

/-! ### 2. Freidel--Maillet quantum determinant and quantum trace Casimir formulas -/

section QuantumDeterminantAndQuantumTrace

variable {𝕜 : Type*} [Field 𝕜]

/-- Freidel--Maillet quantum determinant
$\det_q^{FM}(K, K') = \mathrm{tr}_{12}(U_{12} K_1 R^{(0)} K'_2)$ over a `𝕜`-algebra `A`. -/
def qDetFM {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (K K' : Matrix (Fin 2) (Fin 2) A) : A :=
  tr12 ((algebraMap 𝕜 A).mapMatrix (heckeU q) * leg1 K *
    (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K')

theorem qDetFM_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (K K' : Matrix (Fin 2) (Fin 2) A) :
    qDetFM q K K' = tr12 ((algebraMap 𝕜 A).mapMatrix (heckeU q) * leg1 K *
      (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K') := by rfl

private lemma heckeU_entries (q : 𝕜) :
    heckeU q (0, 0) = 0 ∧ heckeU q (1, 1) = 0 ∧
    heckeU q (0, 1) (0, 0) = 0 ∧ heckeU q (0, 1) (0, 1) = -q ∧
    heckeU q (0, 1) (1, 0) = 1 ∧ heckeU q (0, 1) (1, 1) = 0 ∧
    heckeU q (1, 0) (0, 0) = 0 ∧ heckeU q (1, 0) (0, 1) = 1 ∧
    heckeU q (1, 0) (1, 0) = -q⁻¹ ∧ heckeU q (1, 0) (1, 1) = 0 := by
  refine ⟨?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ <;>
    (ext r; fin_cases r <;> simp)

private lemma tr12_heckeU_mul {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 ((algebraMap 𝕜 A).mapMatrix (heckeU q) * M) =
      (-q) • M (0, 1) (0, 1) + M (1, 0) (0, 1) + M (0, 1) (1, 0) +
        (-q⁻¹) • M (1, 0) (1, 0) := by
  rcases heckeU_entries q with ⟨h00, h11, h0100, h0101, h0110, h0111, h1000, h1001, h1010, h1011⟩
  have hr00 : ∀ r, heckeU q (0, 0) r = 0 := fun r ↦ congrFun h00 r
  have hr11 : ∀ r, heckeU q (1, 1) r = 0 := fun r ↦ congrFun h11 r
  rw [tr12_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, RingHom.mapMatrix_apply,
    Matrix.map_apply, hr00, hr11, h0100, h0101, h0110, h0111, h1000, h1001, h1010, h1011,
    map_zero, zero_mul, add_zero, zero_add, ← Algebra.smul_def, one_smul, zero_smul]
  abel

/-- Closed-form entry expansion of `qDetFM q K K'` when `q ≠ 0`. -/
theorem qDetFM_eq_entries {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (K K' : Matrix (Fin 2) (Fin 2) A) :
    qDetFM q K K' =
      -(K 0 0 * K' 1 1) + K 1 0 * K' 0 1 + K 0 1 * K' 1 0 - (q⁻¹ ^ 2) • (K 1 1 * K' 0 0) := by
  let M := leg1 K * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K'
  have hAssoc : (algebraMap 𝕜 A).mapMatrix (heckeU q) * leg1 K *
      (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K' =
      (algebraMap 𝕜 A).mapMatrix (heckeU q) * M := by
    dsimp only [M]; simp only [Matrix.mul_assoc]
  have hM0101 : M (0, 1) (0, 1) = q⁻¹ • (K 0 0 * K' 1 1) := by
    dsimp only [M]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Algebra.commutes, ← Algebra.smul_def]
  have hM1001 : M (1, 0) (0, 1) = K 1 0 * K' 0 1 := by
    dsimp only [M]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hM0110 : M (0, 1) (1, 0) = K 0 1 * K' 1 0 := by
    dsimp only [M]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hM1010 : M (1, 0) (1, 0) = q⁻¹ • (K 1 1 * K' 0 0) := by
    dsimp only [M]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Algebra.commutes, ← Algebra.smul_def]
  rw [qDetFM_def, hAssoc, tr12_heckeU_mul, hM0101, hM1001, hM0110, hM1010,
    smul_smul, smul_smul, neg_mul, mul_inv_cancel₀ hq, neg_one_smul, neg_mul, ← sq, neg_smul,
    ← sub_eq_add_neg]

/-- Freidel--Maillet quantum determinant on the Chevalley $K$-operators:
$\det_q^{FM}(\mathcal{K}_c^+, \mathcal{K}_c^-) = -q^{-1}(q - q^{-1})^2 \Omega_c$. -/
theorem qDetFM_kChev {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    qDetFM q (kChevPlus q) (kChevMinus q) = (-(q⁻¹ * (q - q⁻¹) ^ 2)) • chevCasimir q := by
  rw [qDetFM_eq_entries hq, kChevPlus_00, kChevPlus_01, kChevPlus_10, kChevPlus_11,
    kChevMinus_00, kChevMinus_01, kChevMinus_10, kChevMinus_11, mul_one, mul_one, zero_mul,
    add_zero]
  have hfe : ((q - q⁻¹) • (chevK q * chevF q)) *
      (-(q * (q - q⁻¹)) • (chevKInv q * chevE q)) =
      (-(q⁻¹ * (q - q⁻¹) ^ 2)) • (chevF q * chevE q) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (chevK q * chevF q),
      chev_k_mul_f_mul_kInv q, smul_mul_assoc, smul_smul]
    match_scalars; field_simp [hq]
  rw [hfe, show (-(q⁻¹ * (q - q⁻¹) ^ 2)) • chevCasimir q =
      -(q⁻¹ • ((q - q⁻¹) ^ 2 • chevCasimir q)) by rw [smul_smul, ← neg_smul],
    chev_sq_sub_inv_smul_casimir hqd, neg_smul]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq]
  abel

/-- Freidel--Maillet quantum determinant on the equitable $K$-operators:
$\det_q^{FM}(\mathcal{K}_e^+, \mathcal{K}_e^-) = -q^{-1} \Omega_e$. -/
theorem qDetFM_kEq {q : 𝕜} (hq : q ≠ 0) :
    qDetFM q (kEqPlus q) (kEqMinus q) = (-q⁻¹) • eqCasimir q := by
  rw [qDetFM_eq_entries hq, kEqPlus_00, kEqPlus_01, kEqPlus_10, kEqPlus_11,
    kEqMinus_00, kEqMinus_01, kEqMinus_10, kEqMinus_11, mul_one, mul_one, mul_zero, add_zero,
    sub_mul, one_mul, eqCasimir_def, neg_smul]
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq]
  abel

/-- Under `equitableEquivChevalley`, `qDetFM q (kEqPlus q) (kEqMinus q)` maps to
`qDetFM q (kChevPlus q) (kChevMinus q)`. -/
theorem equitableEquivChevalley_qDetFM_kEq {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (qDetFM q (kEqPlus q) (kEqMinus q)) =
      qDetFM q (kChevPlus q) (kChevMinus q) := by
  rw [qDetFM_kEq hq, qDetFM_kChev hq hqd, map_smul, equitableEquivChevalley_eqCasimir hq hqd,
    smul_smul, neg_mul]

/-- Quantum trace $\mathrm{tr}_q(M) = q M_{00} + q^{-1} M_{11}$ of a $2 \times 2$ matrix over a
`𝕜`-algebra `A`. -/
def qTrace {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (M : Matrix (Fin 2) (Fin 2) A) : A :=
  q • M 0 0 + q⁻¹ • M 1 1

theorem qTrace_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (M : Matrix (Fin 2) (Fin 2) A) :
    qTrace q M = q • M 0 0 + q⁻¹ • M 1 1 := by rfl

/-- `qTrace q M` equals the ordinary matrix trace $\mathrm{tr}(\mathrm{diag}(q, q^{-1}) M)$. -/
theorem qTrace_eq_trace_diag_mul {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) :
    qTrace q M = Matrix.trace ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal ![q, q⁻¹]) * M) := by
  rw [qTrace_def, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def]

/-- Explicit matrix inverse of the repaired modified Chevalley operator `kChevMinusBis q`. -/
def kChevMinusBisInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  triLowerMat (chevK q) ((q⁻¹ * (q - q⁻¹)) • chevE q) (chevKInv q)

theorem kChevMinusBisInv_def (q : 𝕜) :
    kChevMinusBisInv q =
      triLowerMat (chevK q) ((q⁻¹ * (q - q⁻¹)) • chevE q) (chevKInv q) := by rfl
@[simp] theorem kChevMinusBisInv_00 (q : 𝕜) : kChevMinusBisInv q 0 0 = chevK q := by rfl
@[simp] theorem kChevMinusBisInv_01 (q : 𝕜) : kChevMinusBisInv q 0 1 = 0 := by rfl
@[simp] theorem kChevMinusBisInv_10 (q : 𝕜) :
    kChevMinusBisInv q 1 0 = (q⁻¹ * (q - q⁻¹)) • chevE q := by rfl
@[simp] theorem kChevMinusBisInv_11 (q : 𝕜) : kChevMinusBisInv q 1 1 = chevKInv q := by rfl

/-- Explicit matrix inverse of the modified equitable operator `kEqMinusBis q`. -/
def kEqMinusBisInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqX q | 0, 1 => -1 | 1, 0 => 1 - eqZ q * eqX q | 1, 1 => eqZ q

theorem kEqMinusBisInv_def (q : 𝕜) : kEqMinusBisInv q = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqX q | 0, 1 => -1 | 1, 0 => 1 - eqZ q * eqX q | 1, 1 => eqZ q := by rfl
@[simp] theorem kEqMinusBisInv_00 (q : 𝕜) : kEqMinusBisInv q 0 0 = eqX q := by rfl
@[simp] theorem kEqMinusBisInv_01 (q : 𝕜) : kEqMinusBisInv q 0 1 = -1 := by rfl
@[simp] theorem kEqMinusBisInv_10 (q : 𝕜) : kEqMinusBisInv q 1 0 = 1 - eqZ q * eqX q := by rfl
@[simp] theorem kEqMinusBisInv_11 (q : 𝕜) : kEqMinusBisInv q 1 1 = eqZ q := by rfl

/-- Two-sided matrix inverse identities for `kChevMinusBis q` and `kChevMinusBisInv q`. -/
theorem kChevMinusBis_mul_inv (q : 𝕜) :
    kChevMinusBis q * kChevMinusBisInv q = 1 ∧ kChevMinusBisInv q * kChevMinusBis q = 1 := by
  have h10 : -((q * (q - q⁻¹)) • (chevE q * chevK q)) +
      (q⁻¹ * (q - q⁻¹)) • (chevK q * chevE q) = 0 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [chevK_mul_chevE, smul_smul,
        show q⁻¹ * (q - q⁻¹) * q ^ 2 = q * (q - q⁻¹) by field_simp [hq], neg_add_cancel]
  have h10' : (q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q) +
      -((q * (q - q⁻¹)) • (chevKInv q * chevE q)) = 0 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [chevE_mul_chevKInv, smul_smul,
        show q⁻¹ * (q - q⁻¹) * q ^ 2 = q * (q - q⁻¹) by field_simp [hq], add_neg_cancel]
  constructor <;> ext i j <;> rcases fin2_cases_hopf i with rfl | rfl <;>
    rcases fin2_cases_hopf j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, kChevMinusBis_00, kChevMinusBis_01,
      kChevMinusBis_10, kChevMinusBis_11, kChevMinusBisInv_00, kChevMinusBisInv_01,
      kChevMinusBisInv_10, kChevMinusBisInv_11, mul_zero, zero_mul, smul_zero, neg_zero,
      add_zero, zero_add, chevK_mul_chevKInv, chevKInv_mul_chevK, neg_smul, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, h10, h10']

/-- Two-sided matrix inverse identities for `kEqMinusBis q` and `kEqMinusBisInv q`. -/
theorem kEqMinusBis_mul_inv (q : 𝕜) :
    kEqMinusBis q * kEqMinusBisInv q = 1 ∧ kEqMinusBisInv q * kEqMinusBis q = 1 := by
  constructor <;> ext i j <;> rcases fin2_cases_hopf i with rfl | rfl <;>
    rcases fin2_cases_hopf j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, kEqMinusBis_00, kEqMinusBis_01, kEqMinusBis_10,
      kEqMinusBis_11, kEqMinusBisInv_00, kEqMinusBisInv_01, kEqMinusBisInv_10,
      kEqMinusBisInv_11] <;>
    noncomm_ring

/-- Quantum trace Casimir identity for the repaired modified Chevalley $K$-operators:
$\mathrm{tr}_q(\mathcal{K}_c^{+,\mathrm{bis}} (\mathcal{K}_c^{-,\mathrm{bis}})^{-1}) =
(q - q^{-1})^2 \Omega_c$. -/
theorem qTrace_kChevBis_eq_casimir {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    qTrace q (kChevPlusBis q * kChevMinusBisInv q) = (q - q⁻¹) ^ 2 • chevCasimir q := by
  rw [qTrace_def, chev_sq_sub_inv_smul_casimir hqd]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, kChevPlusBis_00, kChevPlusBis_01,
    kChevPlusBis_10, kChevPlusBis_11, kChevMinusBisInv_00, kChevMinusBisInv_01,
    kChevMinusBisInv_10, kChevMinusBisInv_11, one_mul, mul_zero, zero_add,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  rw [show q * (q⁻¹ * (q - q⁻¹) * (q - q⁻¹)) = (q - q⁻¹) ^ 2 by field_simp [hq]]
  abel

/-- Quantum trace Casimir identity for the modified equitable $K$-operators:
$\mathrm{tr}_q(\mathcal{K}_e^{+,\mathrm{bis}} (\mathcal{K}_e^{-,\mathrm{bis}})^{-1}) =
\Omega_e$. -/
theorem qTrace_kEqBis_eq_casimir (q : 𝕜) :
    qTrace q (kEqPlusBis q * kEqMinusBisInv q) = eqCasimir q := by
  rw [qTrace_def, (eqCasimir_cyclic q).1]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, kEqPlusBis_00, kEqPlusBis_01,
    kEqPlusBis_10, kEqPlusBis_11, kEqMinusBisInv_00, kEqMinusBisInv_01, kEqMinusBisInv_10,
    kEqMinusBisInv_11, one_mul, zero_mul, zero_add, mul_sub, mul_one, mul_assoc, smul_add,
    smul_sub]
  abel

/-- Under `equitableEquivChevalley`, `qTrace q (kEqPlusBis q * kEqMinusBisInv q)` maps to
`qTrace q (kChevPlusBis q * kChevMinusBisInv q)`. -/
theorem equitableEquivChevalley_qTrace_kEqBis {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (qTrace q (kEqPlusBis q * kEqMinusBisInv q)) =
      qTrace q (kChevPlusBis q * kChevMinusBisInv q) := by
  rw [qTrace_kEqBis_eq_casimir q, qTrace_kChevBis_eq_casimir hq hqd,
    equitableEquivChevalley_eqCasimir hq hqd]

end QuantumDeterminantAndQuantumTrace

end Papers.arxiv_2106_11715
