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
# Freidel--Maillet Type Presentations and Inverse $K$-Operators of $U_q(\mathfrak{sl}_2)$

This module formalizes Theorem 3.4, equations `(3.40)`--`(3.41)`, Remark 3.5, Proposition 3.6,
the uninverted equitable equivalence at line 1172, and the Borel $K$-operator equivalence
`(3.50)` of Subsection 3.3 of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 1078--1173 and 1201--1204) under standard Lean
axioms.

## Main declarations

* `kChevPlusMat`, `kChevMinusMat`, `fmBorelMat`, `isFreidelMailletPair_fmBorelMat_iff`,
  `isFreidelMailletPair_triLowerMat_one`, `isFreidelMailletPair_fmBorelMat_triLowerMat_iff`:
  parametric Chevalley and Borel/equitable $2 \times 2$ $K$-operator matrices and their
  entrywise Freidel--Maillet equivalences.
* `isFreidelMaillet_chevalley_iff`, `FmChevalley`, `fmChevalleyEquiv`,
  `isFreidelMaillet_equitable_uninverted_iff`, `isFreidelMaillet_equitable_iff`, `FmEquitable`,
  `fmEquitableEquiv`: equivalence between the matrix Freidel--Maillet equations and the Chevalley
  and equitable defining relations of $U_q(\mathfrak{sl}_2)$, together with explicit
  quotient-algebra presentations and `𝕜`-algebra isomorphisms.
* `IsFreidelMailletPair.swap_inv_left`, `isFreidelMailletPair_rMatrix21Inv_of_rMatrix`,
  `isFreidelMailletPair_rMatrix21Inv_kChevPlus`, `isFreidelMailletPair_rMatrix21Inv_kChevMinus`,
  `isFreidelMailletPair_rMatrix21Inv_kChevMinus_kChevPlus`,
  `isFreidelMailletPair_rMatrix21Inv_kEqPlus`, `isFreidelMailletPair_rMatrix21Inv_kEqMinus`,
  `isFreidelMailletPair_rMatrix21Inv_kEqMinus_kEqPlus`,
  `rMatrix21Inv_kChevPlus_ne_literal_rhs`, `rMatrix21Inv_kChevMinus_ne_literal_rhs`: swapped
  $R_{21}^{-1}$ Freidel--Maillet identities and counterexamples to the literal right-hand side of
  `(3.40)`.
* `kChevPlusInv`, `kChevMinusInv`, `kEqPlusInv`, `kEqMinusInv`, `kChevPlus_mul_inv`,
  `kChevMinus_mul_inv`, `kEqPlus_mul_inv`, `kEqMinus_mul_inv`, `IsFreidelMailletPair.inv_swap`,
  `isFreidelMailletPair_kChevPlusInv`, `isFreidelMailletPair_kChevMinusInv`,
  `isFreidelMailletPair_kChevMinusInv_kChevPlusInv`, `isFreidelMailletPair_kEqPlusInv`,
  `isFreidelMailletPair_kEqMinusInv`, `isFreidelMailletPair_kEqMinusInv_kEqPlusInv`: explicit
  inverse $K$-operators and their inverse Freidel--Maillet equations.

## Source correspondence

Corresponds to `main.tex`:

* Theorem 3.4 (`\label{thm:isoUslFM}`, lines 1078--1116), line 1172, and `\label{FMKKBorel}`
  (lines 1201--1204): `kChevPlusMat`, `kChevMinusMat`, `fmBorelMat`,
  `isFreidelMailletPair_fmBorelMat_iff`, `isFreidelMailletPair_triLowerMat_one`,
  `isFreidelMailletPair_fmBorelMat_triLowerMat_iff`,
  `isFreidelMaillet_equitable_uninverted_iff`, `isFreidelMaillet_equitable_iff`,
  `isFreidelMaillet_chevalley_iff`, `FmChevalley`, `fmChevalley_relations`, `fmChevLift`,
  `fmChevalleyEquiv`, `FmEquitable`, `fmEquitable_relations`, `fmEqLift`, `fmEquitableEquiv`.
* Equations `(3.40)`--`(3.41)` (`\label{RmKKpp}`, lines 1118--1125):
  `IsFreidelMailletPair.swap_inv_left`, `isFreidelMailletPair_rMatrix21Inv_of_rMatrix`,
  `isFreidelMailletPair_rMatrix21Inv_kChevPlus`, `isFreidelMailletPair_rMatrix21Inv_kChevMinus`,
  `isFreidelMailletPair_rMatrix21Inv_kChevMinus_kChevPlus`,
  `isFreidelMailletPair_rMatrix21Inv_kEqPlus`, `isFreidelMailletPair_rMatrix21Inv_kEqMinus`,
  `isFreidelMailletPair_rMatrix21Inv_kEqMinus_kEqPlus`,
  `rMatrix21Inv_kChevPlus_ne_literal_rhs`, `rMatrix21Inv_kChevMinus_ne_literal_rhs`.
* Remark 3.5 (`\label{Kopc}`, lines 1127--1147) and Proposition 3.6
  (lines 1153--1168): `IsFreidelMailletPair.inv_swap`, `kChevPlusInv`, `kChevMinusInv`,
  `kEqPlusInv`, `kEqMinusInv`, `kChevPlus_mul_inv`, `kChevMinus_mul_inv`, `kEqPlus_mul_inv`,
  `kEqMinus_mul_inv`, `isFreidelMailletPair_kChevPlusInv`, `isFreidelMailletPair_kChevMinusInv`,
  `isFreidelMailletPair_kChevMinusInv_kChevPlusInv`, `isFreidelMailletPair_kEqPlusInv`,
  `isFreidelMailletPair_kEqMinusInv`, `isFreidelMailletPair_kEqMinusInv_kEqPlusInv`.

## Formalization Notes

* Equation `(3.40)` (`\label{RmKKpp}`, `main.tex:1121--1122`): the right-hand side prints
  $(I \otimes \mathcal{K}^+) R^{(0)} (\mathcal{K}^- \otimes I) R_{21}^{-1}$ instead of
  $(I \otimes \mathcal{K}^\pm) R^{(0)} (\mathcal{K}^\pm \otimes I) R_{21}^{-1}$; disproved by
  `rMatrix21Inv_kChevPlus_ne_literal_rhs` and `rMatrix21Inv_kChevMinus_ne_literal_rhs` and
  repaired in `isFreidelMailletPair_rMatrix21Inv_kChevPlus`,
  `isFreidelMailletPair_rMatrix21Inv_kChevMinus`, `isFreidelMailletPair_rMatrix21Inv_kEqPlus`,
  and `isFreidelMailletPair_rMatrix21Inv_kEqMinus`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases_fm (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma mapMatrix_algebraMap_comp {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    φ.toRingHom.mapMatrix ((algebraMap 𝕜 A).mapMatrix M) = (algebraMap 𝕜 B).mapMatrix M := by
  ext p r; exact φ.commutes (M p r)

/-! ### 1. General algebraic transformations of Freidel--Maillet pairs -/

section GeneralAlgebraicTransformations

/-- If `IsFreidelMailletPair R R' K K'` holds over `A`, `R` has two-sided inverse `RInv`, and
`swapLeg R' = R'`, then `IsFreidelMailletPair (swapLeg RInv) R' K' K` holds. -/
theorem IsFreidelMailletPair.swap_inv_left {A : Type*} [Semiring A]
    {R RInv R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    {K K' : Matrix (Fin 2) (Fin 2) A} (h : IsFreidelMailletPair R R' K K')
    (hRR : R * RInv = 1) (hRR' : RInv * R = 1) (hR' : swapLeg R' = R') :
    IsFreidelMailletPair (swapLeg RInv) R' K' K := by
  rw [isFreidelMailletPair_iff] at h
  have hinv : leg1 K * R' * leg2 K' * RInv = RInv * leg2 K' * R' * leg1 K := by
    calc leg1 K * R' * leg2 K' * RInv
        = RInv * (R * leg1 K * R' * leg2 K') * RInv := by
          simp only [← Matrix.mul_assoc, hRR', Matrix.one_mul]
      _ = RInv * (leg2 K' * R' * leg1 K * R) * RInv := by rw [h]
      _ = RInv * leg2 K' * R' * leg1 K := by simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hswap := congrArg swapLeg hinv
  simp only [swapLeg_mul, swapLeg_leg1, swapLeg_leg2, hR'] at hswap
  exact hswap.symm

/-- General inverse-$K$-operator transformation: if `(K, K')` is a Freidel--Maillet pair for
`(R, R')` and `K`, `K'`, `R'` admit two-sided matrix inverses, then `(K'Inv, KInv)` is a
Freidel--Maillet pair for `(swapLeg R, swapLeg R'Inv)`. -/
theorem IsFreidelMailletPair.inv_swap {A : Type*} [Semiring A]
    {R R' R'Inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    {K KInv K' K'Inv : Matrix (Fin 2) (Fin 2) A} (h : IsFreidelMailletPair R R' K K')
    (hK : K * KInv = 1) (hK' : KInv * K = 1) (hK2 : K' * K'Inv = 1) (hK2' : K'Inv * K' = 1)
    (hR' : R' * R'Inv = 1) (hR'2 : R'Inv * R' = 1) :
    IsFreidelMailletPair (swapLeg R) (swapLeg R'Inv) K'Inv KInv := by
  rw [isFreidelMailletPair_iff] at h
  have h1 : leg1 K * leg1 KInv = 1 := by rw [← leg1_mul, hK, leg1_one]
  have h1' : leg1 KInv * leg1 K = 1 := by rw [← leg1_mul, hK', leg1_one]
  have h2 : leg2 K' * leg2 K'Inv = 1 := by rw [← leg2_mul, hK2, leg2_one]
  have h2' : leg2 K'Inv * leg2 K' = 1 := by rw [← leg2_mul, hK2', leg2_one]
  have hU : (leg1 K * R' * leg2 K') * (leg2 K'Inv * R'Inv * leg1 KInv) = 1 := by
    calc (leg1 K * R' * leg2 K') * (leg2 K'Inv * R'Inv * leg1 KInv)
        = leg1 K * (R' * ((leg2 K' * leg2 K'Inv) * R'Inv)) * leg1 KInv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.one_mul, hR', Matrix.mul_one, h1]
  have hV : (leg1 KInv * R'Inv * leg2 K'Inv) * (leg2 K' * R' * leg1 K) = 1 := by
    calc (leg1 KInv * R'Inv * leg2 K'Inv) * (leg2 K' * R' * leg1 K)
        = leg1 KInv * (R'Inv * ((leg2 K'Inv * leg2 K') * R' * leg1 K)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2', Matrix.one_mul, ← Matrix.mul_assoc R'Inv, hR'2, Matrix.one_mul, h1']
  have hinv : leg1 KInv * R'Inv * leg2 K'Inv * R = R * leg2 K'Inv * R'Inv * leg1 KInv := by
    calc leg1 KInv * R'Inv * leg2 K'Inv * R
        = (leg1 KInv * R'Inv * leg2 K'Inv) *
            ((R * (leg1 K * R' * leg2 K')) * (leg2 K'Inv * R'Inv * leg1 KInv)) := by
          rw [Matrix.mul_assoc R, hU, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((leg1 KInv * R'Inv * leg2 K'Inv) * (leg2 K' * R' * leg1 K)) * R *
            (leg2 K'Inv * R'Inv * leg1 KInv) := by
          rw [show R * (leg1 K * R' * leg2 K') = R * leg1 K * R' * leg2 K' by
            simp only [Matrix.mul_assoc], h]
          simp only [Matrix.mul_assoc]
      _ = R * leg2 K'Inv * R'Inv * leg1 KInv := by
          rw [hV, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hswap := congrArg swapLeg hinv
  simp only [swapLeg_mul, swapLeg_leg1, swapLeg_leg2] at hswap
  exact hswap.symm

section OverField

variable {𝕜 : Type*} [Field 𝕜]

/-- `rZero q` is invariant under `swapLeg`. -/
@[simp] theorem swapLeg_rZero (q : 𝕜) : swapLeg (rZero q) = rZero q := by
  ext p r; fin_cases p <;> fin_cases r <;> simp

/-- `rZeroInv q` is invariant under `swapLeg`. -/
@[simp] theorem swapLeg_rZeroInv (q : 𝕜) : swapLeg (rZeroInv q) = rZeroInv q := by
  ext p r; fin_cases p <;> fin_cases r <;> simp

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, `IsFreidelMailletPair` for `(rMatrix q, rZero q)`
implies the swapped-inverse relation for `((rMatrix21 q)⁻¹, rZero q)` with `K` and `K'` swapped.
-/
theorem isFreidelMailletPair_rMatrix21Inv_of_rMatrix {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K') :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K' K := by
  have hRR : (algebraMap 𝕜 A).mapMatrix (rMatrix q) *
      (algebraMap 𝕜 A).mapMatrix (rMatrixInv q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrix_mul_rMatrixInv q hq, map_one]
  have hRR' : (algebraMap 𝕜 A).mapMatrix (rMatrixInv q) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrixInv_mul_rMatrix q hq, map_one]
  have hR0 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rZero q)) =
      (algebraMap 𝕜 A).mapMatrix (rZero q) := by
    rw [RingHom.mapMatrix_apply, swapLeg_map, swapLeg_rZero]
  have hswap := h.swap_inv_left hRR hRR' hR0
  have hR21 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rMatrixInv q)) =
      (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ := by
    rw [rMatrix21_inv_eq hq, ← swapLeg_eq_permMatrix_mul, RingHom.mapMatrix_apply, swapLeg_map]
    rfl
  rwa [hR21] at hswap

/-- Swapped-inverse Freidel--Maillet equation for `(kChevPlus q, kChevPlus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kChevPlus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q)) (kChevPlus q) (kChevPlus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kChevPlus hq)

/-- Swapped-inverse Freidel--Maillet equation for `(kChevMinus q, kChevMinus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kChevMinus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q)) (kChevMinus q) (kChevMinus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kChevMinus hq)

/-- Mixed swapped-inverse Freidel--Maillet equation for `(kChevMinus q, kChevPlus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kChevMinus_kChevPlus {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q)) (kChevMinus q) (kChevPlus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kChevPlus_kChevMinus hq)

/-- Swapped-inverse Freidel--Maillet equation for `(kEqPlus q, kEqPlus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kEqPlus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kEqPlus q) (kEqPlus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kEqPlus hq hqd)

/-- Swapped-inverse Freidel--Maillet equation for `(kEqMinus q, kEqMinus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kEqMinus {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kEqMinus q) (kEqMinus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kEqMinus hq hqd)

/-- Mixed swapped-inverse Freidel--Maillet equation for `(kEqMinus q, kEqPlus q)` with
`((rMatrix21 q)⁻¹, rZero q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_rMatrix21Inv_kEqMinus_kEqPlus {q : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kEqMinus q) (kEqPlus q) :=
  isFreidelMailletPair_rMatrix21Inv_of_rMatrix hq (isFreidelMailletPair_kEqPlus_kEqMinus hq hqd)

private lemma rMatrix21Inv_ne_literal_rhs_of_entry {K : Matrix (Fin 2) (Fin 2) (Chevalley ℂ 2)}
    (hK : K 0 0 = chevK 2 ∨ K 0 0 = 1) :
    let R21Inv := (algebraMap ℂ (Chevalley ℂ 2)).mapMatrix (rMatrix21 2)⁻¹
    let R0 := (algebraMap ℂ (Chevalley ℂ 2)).mapMatrix (rZero 2)
    R21Inv * leg1 K * R0 * leg2 K ≠ leg2 (kChevPlus 2) * R0 * leg1 (kChevMinus 2) * R21Inv := by
  intro R21Inv R0 h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hd : (2 : ℂ) - 2⁻¹ ≠ 0 := by norm_num
  have hentry := congrArg (fun x ↦ chevalleyLadderRep h2 hd 1 x 0 0)
    (congrFun (congrFun h (0, 0)) (0, 0))
  rcases hK with h0 | h0 <;>
    simp only [R21Inv, R0, rMatrix21_inv_eq h2, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, permMatrix_apply,
      rMatrixInv_apply, rZero_apply, leg1_apply, leg2_apply, Prod.mk.injEq, Prod.swap_prod_mk,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, h0,
      kChevPlus_00, kChevMinus_00, Algebra.algebraMap_eq_smul_one, map_add, map_mul, map_smul,
      map_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      chevalleyLadderRep_k, chevalleyLadderK_apply, mul_zero, zero_mul, add_zero, zero_add]
      at hentry <;>
    norm_num at hentry

/-- Over `Chevalley ℂ 2`, the product `R21Inv * leg1 (kChevPlus 2) * R0 * leg2 (kChevPlus 2)` is
distinct from the mixed right-hand product `leg2 (kChevPlus 2) * R0 * leg1 (kChevMinus 2) *
R21Inv`. -/
theorem rMatrix21Inv_kChevPlus_ne_literal_rhs :
    let q : ℂ := 2
    let R21Inv := (algebraMap ℂ (Chevalley ℂ q)).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap ℂ (Chevalley ℂ q)).mapMatrix (rZero q)
    R21Inv * leg1 (kChevPlus q) * R0 * leg2 (kChevPlus q) ≠
      leg2 (kChevPlus q) * R0 * leg1 (kChevMinus q) * R21Inv :=
  rMatrix21Inv_ne_literal_rhs_of_entry (Or.inl rfl)

/-- Over `Chevalley ℂ 2`, the product `R21Inv * leg1 (kChevMinus 2) * R0 * leg2 (kChevMinus 2)`
is distinct from the mixed right-hand product `leg2 (kChevPlus 2) * R0 * leg1 (kChevMinus 2) *
R21Inv`. -/
theorem rMatrix21Inv_kChevMinus_ne_literal_rhs :
    let q : ℂ := 2
    let R21Inv := (algebraMap ℂ (Chevalley ℂ q)).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap ℂ (Chevalley ℂ q)).mapMatrix (rZero q)
    R21Inv * leg1 (kChevMinus q) * R0 * leg2 (kChevMinus q) ≠
      leg2 (kChevPlus q) * R0 * leg1 (kChevMinus q) * R21Inv :=
  rMatrix21Inv_ne_literal_rhs_of_entry (Or.inr rfl)

end OverField

end GeneralAlgebraicTransformations

/-! ### 2. Freidel--Maillet presentations of $U_q(\mathfrak{sl}_2)$ -/

section FreidelMailletPresentations

variable {𝕜 : Type*} [Field 𝕜]

private def r0Coeff (c : 𝕜) (i j : Fin 2) : 𝕜 := if i = j then 1 else c⁻¹

private lemma leg1_mul_rZero_mul_leg2_apply {A : Type*} [Ring A] [Algebra 𝕜 A] (c : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) (u v j₁ j₂ : Fin 2) :
    (leg1 X * (algebraMap 𝕜 A).mapMatrix (rZero c) * leg2 Y) (u, v) (j₁, j₂) =
      r0Coeff c j₁ v • (X u j₁ * Y v j₂) := by
  simp only [r0Coeff, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply, leg2_apply]
  rcases fin2_cases_fm u with rfl | rfl <;> rcases fin2_cases_fm v with rfl | rfl <;>
    rcases fin2_cases_fm j₁ with rfl | rfl <;> rcases fin2_cases_fm j₂ with rfl | rfl <;>
    simp [← Algebra.commutes, ← Algebra.smul_def]

private lemma leg2_mul_rZero_mul_leg1_apply {A : Type*} [Ring A] [Algebra 𝕜 A] (c : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) (i₁ i₂ u v : Fin 2) :
    (leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero c) * leg1 X) (i₁, i₂) (u, v) =
      r0Coeff c i₁ v • (Y i₂ v * X i₁ u) := by
  simp only [r0Coeff, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply, leg2_apply]
  rcases fin2_cases_fm i₁ with rfl | rfl <;> rcases fin2_cases_fm i₂ with rfl | rfl <;>
    rcases fin2_cases_fm u with rfl | rfl <;> rcases fin2_cases_fm v with rfl | rfl <;>
    simp [← Algebra.commutes, ← Algebra.smul_def]

private lemma fm_rZero_iff {A : Type*} [Ring A] [Algebra 𝕜 A] (q c : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero c)) X Y ↔
    ∀ i₁ i₂ j₁ j₂ : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2,
        (rMatrix q (i₁, i₂) (a, b) * r0Coeff c j₁ b) • (X a j₁ * Y b j₂) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (r0Coeff c i₁ b * rMatrix q (a, b) (j₁, j₂)) • (Y i₂ b * X i₁ a) := by
  have hLHS : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      ((algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 X *
        (algebraMap 𝕜 A).mapMatrix (rZero c) * leg2 Y) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (rMatrix q (i₁, i₂) (a, b) * r0Coeff c j₁ b) • (X a j₁ * Y b j₂) := fun i₁ i₂ j₁ j₂ ↦ by
    rw [show (algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 X *
        (algebraMap 𝕜 A).mapMatrix (rZero c) * leg2 Y =
        (algebraMap 𝕜 A).mapMatrix (rMatrix q) *
          (leg1 X * (algebraMap 𝕜 A).mapMatrix (rZero c) * leg2 Y) by
      simp only [Matrix.mul_assoc], Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_rZero_mul_leg2_apply,
      ← Algebra.smul_def, smul_smul]
  have hRHS : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero c) * leg1 X *
        (algebraMap 𝕜 A).mapMatrix (rMatrix q)) (i₁, i₂) (j₁, j₂) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (r0Coeff c i₁ b * rMatrix q (a, b) (j₁, j₂)) • (Y i₂ b * X i₁ a) := fun i₁ i₂ j₁ j₂ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [leg2_mul_rZero_mul_leg1_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm (rMatrix q _ _)]
  rw [isFreidelMailletPair_iff]
  refine ⟨fun h i₁ i₂ j₁ j₂ ↦ ?_, fun h ↦ ?_⟩
  · have e := congrFun (congrFun h (i₁, i₂)) (j₁, j₂); rwa [hLHS, hRHS] at e
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [hLHS, hRHS]; exact h i₁ i₂ j₁ j₂

/-- Positive Chevalley $K$-operator ansatz
$\begin{pmatrix} k & (q - q^{-1}) k f \\ 0 & k^{-1} \end{pmatrix}$ over a `𝕜`-algebra `A`. -/
def kChevPlusMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    Matrix (Fin 2) (Fin 2) A :=
  triUpperMat vk ((q - q⁻¹) • (vk * vf)) vkInv

theorem kChevPlusMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    kChevPlusMat q vk vkInv vf = triUpperMat vk ((q - q⁻¹) • (vk * vf)) vkInv := by rfl
@[simp] theorem kChevPlusMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    kChevPlusMat q vk vkInv vf 0 0 = vk := by rfl
@[simp] theorem kChevPlusMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    kChevPlusMat q vk vkInv vf 0 1 = (q - q⁻¹) • (vk * vf) := by rfl
@[simp] theorem kChevPlusMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    kChevPlusMat q vk vkInv vf 1 0 = 0 := by rfl
@[simp] theorem kChevPlusMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv vf : A) :
    kChevPlusMat q vk vkInv vf 1 1 = vkInv := by rfl

/-- `kChevPlus q` coincides with `kChevPlusMat` applied to `(chevK q, chevKInv q, chevF q)`. -/
theorem kChevPlus_eq_kChevPlusMat (q : 𝕜) :
    kChevPlus q = kChevPlusMat q (chevK q) (chevKInv q) (chevF q) := by rfl

/-- Negative Chevalley $K$-operator ansatz
$\begin{pmatrix} 1 & 0 \\ -q(q - q^{-1}) k^{-1} e & 1 \end{pmatrix}$ over a `𝕜`-algebra `A`. -/
def kChevMinusMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    Matrix (Fin 2) (Fin 2) A :=
  triLowerMat 1 (-(q * (q - q⁻¹)) • (vkInv * ve)) 1

theorem kChevMinusMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    kChevMinusMat q vkInv ve = triLowerMat 1 (-(q * (q - q⁻¹)) • (vkInv * ve)) 1 := by rfl
@[simp] theorem kChevMinusMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    kChevMinusMat q vkInv ve 0 0 = 1 := by rfl
@[simp] theorem kChevMinusMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    kChevMinusMat q vkInv ve 0 1 = 0 := by rfl
@[simp] theorem kChevMinusMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    kChevMinusMat q vkInv ve 1 0 = -(q * (q - q⁻¹)) • (vkInv * ve) := by rfl
@[simp] theorem kChevMinusMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vkInv ve : A) :
    kChevMinusMat q vkInv ve 1 1 = 1 := by rfl

/-- `kChevMinus q` coincides with `kChevMinusMat` applied to `(chevKInv q, chevE q)`. -/
theorem kChevMinus_eq_kChevMinusMat (q : 𝕜) :
    kChevMinus q = kChevMinusMat q (chevKInv q) (chevE q) := by rfl

/-- Non-triangular equitable / Borel $K$-operator ansatz
$\begin{pmatrix} u & u v - 1 \\ 1 & v \end{pmatrix}$ over a ring `A`. -/
def fmBorelMat {A : Type*} [Ring A] (u v : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u | 0, 1 => u * v - 1 | 1, 0 => 1 | 1, 1 => v

theorem fmBorelMat_def {A : Type*} [Ring A] (u v : A) :
    fmBorelMat u v = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u | 0, 1 => u * v - 1 | 1, 0 => 1 | 1, 1 => v := by rfl
@[simp] theorem fmBorelMat_00 {A : Type*} [Ring A] (u v : A) :
    fmBorelMat u v 0 0 = u := by rfl
@[simp] theorem fmBorelMat_01 {A : Type*} [Ring A] (u v : A) :
    fmBorelMat u v 0 1 = u * v - 1 := by rfl
@[simp] theorem fmBorelMat_10 {A : Type*} [Ring A] (u v : A) :
    fmBorelMat u v 1 0 = 1 := by rfl
@[simp] theorem fmBorelMat_11 {A : Type*} [Ring A] (u v : A) :
    fmBorelMat u v 1 1 = v := by rfl

/-- Ring homomorphisms commute entrywise with `Matrix.map` on `fmBorelMat`. -/
@[simp] theorem map_fmBorelMat {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (u v : A) :
    (fmBorelMat u v).map f = fmBorelMat (f u) (f v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Ring homomorphisms commute entrywise with `fmBorelMat` via `RingHom.mapMatrix`. -/
theorem mapMatrix_fmBorelMat {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (u v : A) :
    f.mapMatrix (fmBorelMat u v) = fmBorelMat (f u) (f v) := by
  simp

/-- `kEqPlus q` coincides with `fmBorelMat (eqX q) (eqY q)`. -/
theorem kEqPlus_eq_fmBorelMat (q : 𝕜) : kEqPlus q = fmBorelMat (eqX q) (eqY q) := by rfl

/-- `kEqMinus q` coincides with `triLowerMat 1 (eqZ q) 1`. -/
theorem kEqMinus_eq_triLowerMat (q : 𝕜) : kEqMinus q = triLowerMat 1 (eqZ q) 1 := by rfl

private lemma sq_sub_one_ne_zero_fm {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) : q ^ 2 - 1 ≠ 0 := fun h ↦
  hqd (by rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp, h, zero_div])

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, `fmBorelMat u v` satisfies the Freidel--Maillet
equation with `(rMatrix q, rZero q)` if and only if `qComm q u v = (q - q⁻¹) • 1`. -/
theorem isFreidelMailletPair_fmBorelMat_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (u v : A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat u v) (fmBorelMat u v) ↔
    qComm q u v = (q - q⁻¹) • (1 : A) := by
  rw [fm_rZero_iff]
  constructor
  · intro h
    have h10 := h 1 0 1 0
    simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      fmBorelMat_00, fmBorelMat_01, fmBorelMat_10, fmBorelMat_11, mul_one, one_mul,
      mul_zero, zero_mul, zero_smul, add_zero, zero_add] at h10
    rw [qComm_def, h10, smul_sub, sub_smul]; abel
  · intro huv i₁ i₂ j₁ j₂
    have hvu : v * u = q ^ 2 • (u * v) - (q * (q - q⁻¹)) • (1 : A) := by
      have h1 := congrArg (q • ·) huv
      rw [qComm_def, smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul,
        ← sq, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h1
      exact h1.symm
    have hvuv : v * (u * v) = q ^ 2 • (u * (v * v)) - (q * (q - q⁻¹)) • v := by
      rw [← mul_assoc, hvu, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, one_mul]
    rcases fin2_cases_fm i₁ with rfl | rfl <;> rcases fin2_cases_fm i₂ with rfl | rfl <;>
      rcases fin2_cases_fm j₁ with rfl | rfl <;> rcases fin2_cases_fm j₂ with rfl | rfl <;>
      simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
        fmBorelMat_00, fmBorelMat_01, fmBorelMat_10, fmBorelMat_11, mul_one, one_mul,
        mul_zero, zero_mul, zero_smul, one_smul, add_zero, zero_add]
    all_goals (try simp [hq]; done)
    all_goals
      repeat first
        | rw [mul_sub] | rw [sub_mul] | rw [mul_one] | rw [one_mul] | rw [mul_assoc]
        | rw [hvuv] | rw [hvu] | rw [mul_smul_comm] | rw [smul_sub] | rw [smul_smul]
      try (abel; done)
      match_scalars <;> field_simp [hq] <;> ring

/-- For any `w : A` and `q ≠ 0`, `triLowerMat 1 w 1` satisfies the Freidel--Maillet relation with
`(rMatrix q, rZero q)`. -/
theorem isFreidelMailletPair_triLowerMat_one {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (w : A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) (triLowerMat 1 w 1) (triLowerMat 1 w 1) := by
  rw [fm_rZero_iff]; intro i₁ i₂ j₁ j₂
  rcases fin2_cases_fm i₁ with rfl | rfl <;> rcases fin2_cases_fm i₂ with rfl | rfl <;>
    rcases fin2_cases_fm j₁ with rfl | rfl <;> rcases fin2_cases_fm j₂ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11, mul_one, one_mul,
      mul_zero, zero_mul, zero_smul, one_smul, add_zero, zero_add] <;>
    match_scalars <;> field_simp [hq] <;> ring

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, the mixed Freidel--Maillet equation for
`(fmBorelMat u v, triLowerMat 1 w 1)` holds if and only if
`qComm q v w = (q - q⁻¹) • 1 ∧ qComm q w u = (q - q⁻¹) • 1`. -/
theorem isFreidelMailletPair_fmBorelMat_triLowerMat_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (u v w : A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat u v) (triLowerMat 1 w 1) ↔
    qComm q v w = (q - q⁻¹) • (1 : A) ∧ qComm q w u = (q - q⁻¹) • (1 : A) := by
  rw [fm_rZero_iff]
  constructor
  · intro h
    have h11 := h 1 1 1 0; have h01 := h 0 1 0 0
    simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      fmBorelMat_00, fmBorelMat_01, fmBorelMat_10, fmBorelMat_11,
      triLowerMat_00, triLowerMat_10, triLowerMat_11,
      mul_one, one_mul, mul_zero, zero_mul, zero_smul, add_zero, zero_add] at h11 h01
    exact ⟨by rw [qComm_def, h11]; abel, by rw [qComm_def, ← h01]; abel⟩
  · rintro ⟨hvw, hwu⟩ i₁ i₂ j₁ j₂
    have hvw' : v * w = q⁻¹ ^ 2 • (w * v) + (q⁻¹ * (q - q⁻¹)) • (1 : A) := by
      have h1 := congrArg (q⁻¹ • ·) hvw
      rw [qComm_def, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq, one_smul,
        ← sq] at h1
      exact eq_add_of_sub_eq' h1
    have hwu' : u * w = q ^ 2 • (w * u) - (q * (q - q⁻¹)) • (1 : A) := by
      have h1 := congrArg (q • ·) hwu
      rw [qComm_def, smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul,
        ← sq] at h1
      exact eq_sub_of_add_eq (eq_add_of_sub_eq' h1).symm
    have huvw : u * (v * w) = w * (u * v) - (1 - q⁻¹ ^ 2) • v + (q⁻¹ * (q - q⁻¹)) • u := by
      rw [hvw', mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc u w v, hwu',
        sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, smul_sub, smul_smul, smul_smul,
        ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul, mul_assoc w u v]
      match_scalars <;> field_simp [hq]
    rcases fin2_cases_fm i₁ with rfl | rfl <;> rcases fin2_cases_fm i₂ with rfl | rfl <;>
      rcases fin2_cases_fm j₁ with rfl | rfl <;> rcases fin2_cases_fm j₂ with rfl | rfl <;>
      simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
        fmBorelMat_00, fmBorelMat_01, fmBorelMat_10, fmBorelMat_11,
        triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11,
        mul_one, one_mul, mul_zero, zero_mul, zero_smul, one_smul, add_zero, zero_add]
    all_goals try simp [hq]
    all_goals
      repeat first
        | rw [sub_mul] | rw [mul_sub] | rw [one_mul] | rw [mul_one] | rw [mul_assoc]
        | rw [huvw] | rw [hwu'] | rw [hvw'] | rw [smul_sub] | rw [smul_add] | rw [smul_smul]
      match_scalars <;> field_simp [hq]
    all_goals ring

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, the three Freidel--Maillet equations on
`(fmBorelMat x y, triLowerMat 1 z 1)` are equivalent to the three cyclic $q$-commutation
relations on `x, y, z`, without assuming `x` invertible. -/
theorem isFreidelMaillet_equitable_uninverted_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (x y z : A) :
    (IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat x y) (fmBorelMat x y) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (triLowerMat 1 z 1) (triLowerMat 1 z 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat x y) (triLowerMat 1 z 1)) ↔
    (qComm q x y = (q - q⁻¹) • (1 : A) ∧
      qComm q y z = (q - q⁻¹) • (1 : A) ∧
      qComm q z x = (q - q⁻¹) • (1 : A)) := by
  rw [isFreidelMailletPair_fmBorelMat_iff hq, isFreidelMailletPair_fmBorelMat_triLowerMat_iff hq]
  exact ⟨fun ⟨hxy, _, hyz, hzx⟩ ↦ ⟨hxy, hyz, hzx⟩,
    fun ⟨hxy, hyz, hzx⟩ ↦ ⟨hxy, isFreidelMailletPair_triLowerMat_one hq z, hyz, hzx⟩⟩

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, two-sided invertibility of `x` together with the three
Freidel--Maillet equations on `(fmBorelMat x y, triLowerMat 1 z 1)` is equivalent to the defining
equitable relations of $U_q(\mathfrak{sl}_2)$ on `(x, xInv, y, z)`. -/
theorem isFreidelMaillet_equitable_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (x xInv y z : A) :
    ((x * xInv = 1 ∧ xInv * x = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat x y) (fmBorelMat x y) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (triLowerMat 1 z 1) (triLowerMat 1 z 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat x y) (triLowerMat 1 z 1)) ↔
    ((x * xInv = 1 ∧ xInv * x = 1) ∧
      qComm q x y = (q - q⁻¹) • (1 : A) ∧
      qComm q y z = (q - q⁻¹) • (1 : A) ∧
      qComm q z x = (q - q⁻¹) • (1 : A)) :=
  and_congr_right' (isFreidelMaillet_equitable_uninverted_iff hq x y z)

/-- Over any `𝕜`-algebra `A` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, two-sided invertibility of `k`
together with the three Freidel--Maillet equations on
`(kChevPlusMat q k kInv f, kChevMinusMat q kInv e)` is equivalent to the Chevalley defining
relations of $U_q(\mathfrak{sl}_2)$ on `(e, f, k, kInv)`. -/
theorem isFreidelMaillet_chevalley_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (e f k kInv : A) :
    ((k * kInv = 1 ∧ kInv * k = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q))
        (kChevPlusMat q k kInv f) (kChevPlusMat q k kInv f) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q))
        (kChevMinusMat q kInv e) (kChevMinusMat q kInv e) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q))
        (kChevPlusMat q k kInv f) (kChevMinusMat q kInv e)) ↔
    ((k * kInv = 1 ∧ kInv * k = 1) ∧
      k * e * kInv = q ^ 2 • e ∧
      k * f * kInv = q⁻¹ ^ 2 • f ∧
      e * f - f * e = (q - q⁻¹)⁻¹ • (k - kInv)) := by
  have hq2 := sq_sub_one_ne_zero_fm hqd
  constructor
  · rintro ⟨⟨hk, hk'⟩, hpp, _, hpm⟩
    rw [fm_rZero_iff] at hpp hpm
    have hkf0 := hpp 0 0 0 1; have hke0 := hpm 0 1 0 0; have hef0 := hpm 0 1 1 0
    simp only [Fin.sum_univ_two, rMatrix_apply, r0Coeff, Prod.mk.injEq, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      kChevPlusMat_00, kChevPlusMat_01, kChevPlusMat_10, kChevPlusMat_11,
      kChevMinusMat_00, kChevMinusMat_10, kChevMinusMat_11,
      mul_one, one_mul, mul_zero, zero_mul, zero_smul, smul_zero, one_smul, add_zero, zero_add]
      at hkf0 hke0 hef0
    have hkf : k * f * kInv = q⁻¹ ^ 2 • f := by
      have h1 := congrArg ((q⁻¹ * (q - q⁻¹)⁻¹) • ·) hkf0
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul] at h1
      rw [show q⁻¹ * (q - q⁻¹)⁻¹ * (q * (q - q⁻¹)) = 1 by field_simp [hq, hqd, hq2],
        show q⁻¹ * (q - q⁻¹)⁻¹ * (q⁻¹ * (q - q⁻¹)) = q⁻¹ ^ 2 by field_simp [hq, hqd, hq2],
        one_smul] at h1
      calc k * f * kInv = kInv * (k * (k * f)) * kInv := by
            rw [← mul_assoc kInv k, hk', one_mul]
        _ = kInv * (q⁻¹ ^ 2 • (k * f * k)) * kInv := by rw [h1]
        _ = q⁻¹ ^ 2 • f := by
            rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc kInv, ← mul_assoc kInv, hk',
              one_mul, mul_assoc, hk, mul_one]
    have hke : k * e * kInv = q ^ 2 • e := by
      simp only [neg_smul, mul_neg, neg_mul, smul_neg, neg_inj, mul_smul_comm, smul_mul_assoc,
        smul_smul] at hke0
      have h1 := congrArg ((q - q⁻¹)⁻¹ • ·) hke0
      rw [smul_smul, smul_smul,
        show (q - q⁻¹)⁻¹ * (q⁻¹ * (q * (q - q⁻¹))) = 1 by field_simp [hq, hqd, hq2],
        show (q - q⁻¹)⁻¹ * (q * (q * (q - q⁻¹))) = q ^ 2 by field_simp [hq, hqd, hq2],
        one_smul, ← mul_assoc k kInv e, hk, one_mul] at h1
      calc k * e * kInv = k * (q ^ 2 • (kInv * e * k)) * kInv := by rw [← h1]
        _ = q ^ 2 • e := by
            rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc k, ← mul_assoc k, hk, one_mul,
              mul_assoc, hk, mul_one]
    have hek : kInv * e * k = q⁻¹ ^ 2 • e := by
      calc kInv * e * k = kInv * (q⁻¹ ^ 2 • (k * e * kInv)) * k := by
            rw [hke, smul_smul, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul]
        _ = q⁻¹ ^ 2 • e := by
            rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc kInv, ← mul_assoc kInv, hk',
              one_mul, mul_assoc, hk', mul_one]
    have hef : e * f - f * e = (q - q⁻¹)⁻¹ • (k - kInv) := by
      have hbc : ((q - q⁻¹) • (k * f)) * (-(q * (q - q⁻¹)) • (kInv * e)) =
          -(q⁻¹ * (q - q⁻¹) ^ 2) • (f * e) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (k * f), hkf, smul_mul_assoc,
          smul_smul]; match_scalars; field_simp [hq]
      have hcb : (-(q * (q - q⁻¹)) • (kInv * e)) * ((q - q⁻¹) • (k * f)) =
          -(q⁻¹ * (q - q⁻¹) ^ 2) • (e * f) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (kInv * e), hek, smul_mul_assoc,
          smul_smul]; match_scalars; field_simp [hq]
      rw [hbc, hcb] at hef0
      have hlin : (q⁻¹ * (q - q⁻¹) ^ 2) • (e * f - f * e) = ((q - q⁻¹) * q⁻¹) • (k - kInv) := by
        rw [neg_smul, neg_smul, mul_comm (q - q⁻¹) q⁻¹] at hef0
        rw [smul_sub, smul_sub, mul_comm (q - q⁻¹) q⁻¹]
        refine sub_eq_zero.mp ?_
        calc (q⁻¹ * (q - q⁻¹) ^ 2) • (e * f) - (q⁻¹ * (q - q⁻¹) ^ 2) • (f * e) -
              ((q⁻¹ * (q - q⁻¹)) • k - (q⁻¹ * (q - q⁻¹)) • kInv)
            = (-((q⁻¹ * (q - q⁻¹) ^ 2) • (f * e)) + (q⁻¹ * (q - q⁻¹)) • kInv) -
              ((q⁻¹ * (q - q⁻¹)) • k + -((q⁻¹ * (q - q⁻¹) ^ 2) • (e * f))) := by abel
          _ = 0 := sub_eq_zero.mpr hef0
      have hscale := congrArg ((q * ((q - q⁻¹) ^ 2)⁻¹) • ·) hlin
      rw [smul_smul, smul_smul,
        show q * ((q - q⁻¹) ^ 2)⁻¹ * (q⁻¹ * (q - q⁻¹) ^ 2) = 1 by field_simp [hq, hqd, hq2],
        show q * ((q - q⁻¹) ^ 2)⁻¹ * ((q - q⁻¹) * q⁻¹) = (q - q⁻¹)⁻¹ by field_simp [hq, hqd, hq2],
        one_smul] at hscale
      exact hscale
    exact ⟨⟨hk, hk'⟩, hke, hkf, hef⟩
  · rintro ⟨⟨hk, hk'⟩, hke, hkf, hef⟩
    have hke' : k * e = q ^ 2 • (e * k) := by
      rw [← mul_one (k * e), ← hk', ← mul_assoc (k * e), hke, smul_mul_assoc]
    have hkf' : k * f = q⁻¹ ^ 2 • (f * k) := by
      rw [← mul_one (k * f), ← hk', ← mul_assoc (k * f), hkf, smul_mul_assoc]
    let φ : Chevalley 𝕜 q →ₐ[𝕜] A := chevLift q e f k kInv hk hk' hke' hkf' hef
    have hφP : φ.toRingHom.mapMatrix (kChevPlus q) = kChevPlusMat q k kInv f := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
    have hφM : φ.toRingHom.mapMatrix (kChevMinus q) = kChevMinusMat q kInv e := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
    refine ⟨⟨hk, hk'⟩, ?_, ?_, ?_⟩
    · have h := (isFreidelMailletPair_kChevPlus (𝕜 := 𝕜) hq).map φ.toRingHom
      rwa [mapMatrix_algebraMap_comp, mapMatrix_algebraMap_comp, hφP] at h
    · have h := (isFreidelMailletPair_kChevMinus (𝕜 := 𝕜) hq).map φ.toRingHom
      rwa [mapMatrix_algebraMap_comp, mapMatrix_algebraMap_comp, hφM] at h
    · have h := (isFreidelMailletPair_kChevPlus_kChevMinus (𝕜 := 𝕜) hq).map φ.toRingHom
      rwa [mapMatrix_algebraMap_comp, mapMatrix_algebraMap_comp, hφP, hφM] at h

/-- Left-hand $4 \times 4$ matrix product $R K_1 R^{(0)} K'_2$ over a `𝕜`-algebra `A`. -/
def fmMatLhs {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (X Y : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  (algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 X *
    (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Y

theorem fmMatLhs_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) :
    fmMatLhs q X Y = (algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 X *
      (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Y := by rfl

/-- Right-hand $4 \times 4$ matrix product $K'_2 R^{(0)} K_1 R$ over a `𝕜`-algebra `A`. -/
def fmMatRhs {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (X Y : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 X *
    (algebraMap 𝕜 A).mapMatrix (rMatrix q)

theorem fmMatRhs_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) :
    fmMatRhs q X Y = leg2 Y * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 X *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q) := by rfl

private lemma isFreidelMailletPair_of_mkAlgHom {G B : Type*} [Ring B] [Algebra 𝕜 B]
    {q : 𝕜} (π : FreeAlgebra 𝕜 G →ₐ[𝕜] B)
    {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 G)} {X' Y' : Matrix (Fin 2) (Fin 2) B}
    (hX : π.mapMatrix X = X') (hY : π.mapMatrix Y = Y')
    (hrel : ∀ p r, π (fmMatLhs q X Y p r) = π (fmMatRhs q X Y p r)) :
    IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) X' Y' := by
  rw [isFreidelMailletPair_iff]
  have hl1 : π.toRingHom.mapMatrix (leg1 X) = leg1 X' := by
    rw [RingHom.mapMatrix_apply, ← leg1_map X _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg1 hX
  have hl2 : π.toRingHom.mapMatrix (leg2 Y) = leg2 Y' := by
    rw [RingHom.mapMatrix_apply, ← leg2_map Y _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg2 hY
  have hmat : π.toRingHom.mapMatrix (fmMatLhs q X Y) = π.toRingHom.mapMatrix (fmMatRhs q X Y) := by
    ext p r; exact hrel p r
  simpa only [fmMatLhs, fmMatRhs, map_mul, mapMatrix_algebraMap_comp, hl1, hl2] using hmat

private lemma freeAlgLift_fm_entry {G B : Type*} [Ring B] [Algebra 𝕜 B]
    (q : 𝕜) (φ : FreeAlgebra 𝕜 G →ₐ[𝕜] B)
    {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 G)} {X' Y' : Matrix (Fin 2) (Fin 2) B}
    (hX : φ.mapMatrix X = X') (hY : φ.mapMatrix Y = Y')
    (hXY : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) X' Y') (p r : Fin 2 × Fin 2) :
    φ (fmMatLhs q X Y p r) = φ (fmMatRhs q X Y p r) := by
  have hl1 : φ.toRingHom.mapMatrix (leg1 X) = leg1 X' := by
    rw [RingHom.mapMatrix_apply, ← leg1_map X _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg1 hX
  have hl2 : φ.toRingHom.mapMatrix (leg2 Y) = leg2 Y' := by
    rw [RingHom.mapMatrix_apply, ← leg2_map Y _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg2 hY
  have hML : φ.toRingHom.mapMatrix (fmMatLhs q X Y) = fmMatLhs q X' Y' := by
    simp only [fmMatLhs, map_mul, mapMatrix_algebraMap_comp, hl1, hl2]
  have hMR : φ.toRingHom.mapMatrix (fmMatRhs q X Y) = fmMatRhs q X' Y' := by
    simp only [fmMatRhs, map_mul, mapMatrix_algebraMap_comp, hl1, hl2]
  rw [isFreidelMailletPair_iff] at hXY
  exact (congrFun (congrFun hML p) r).trans
    ((congrFun (congrFun hXY p) r).trans (congrFun (congrFun hMR p) r).symm)

/-- Free positive Chevalley $K$-operator over `FreeAlgebra 𝕜 ChevalleyGen`. -/
def freeFmChevPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 ChevalleyGen) :=
  kChevPlusMat q (FreeAlgebra.ι 𝕜 .k) (FreeAlgebra.ι 𝕜 .kInv) (FreeAlgebra.ι 𝕜 .f)

theorem freeFmChevPlus_def (q : 𝕜) :
    freeFmChevPlus q =
      kChevPlusMat q (FreeAlgebra.ι 𝕜 .k) (FreeAlgebra.ι 𝕜 .kInv) (FreeAlgebra.ι 𝕜 .f) := by rfl

/-- Free negative Chevalley $K$-operator over `FreeAlgebra 𝕜 ChevalleyGen`. -/
def freeFmChevMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 ChevalleyGen) :=
  kChevMinusMat q (FreeAlgebra.ι 𝕜 .kInv) (FreeAlgebra.ι 𝕜 .e)

theorem freeFmChevMinus_def (q : 𝕜) :
    freeFmChevMinus q = kChevMinusMat q (FreeAlgebra.ι 𝕜 .kInv) (FreeAlgebra.ι 𝕜 .e) := by rfl

/-- Defining matrix Freidel--Maillet relations on the Chevalley $K$-operator ansatz over
`FreeAlgebra 𝕜 ChevalleyGen`. -/
inductive FmChevalleyRel (q : 𝕜) :
    FreeAlgebra 𝕜 ChevalleyGen → FreeAlgebra 𝕜 ChevalleyGen → Prop
  | k_mul_kInv : FmChevalleyRel q (FreeAlgebra.ι 𝕜 .k * FreeAlgebra.ι 𝕜 .kInv) 1
  | kInv_mul_k : FmChevalleyRel q (FreeAlgebra.ι 𝕜 .kInv * FreeAlgebra.ι 𝕜 .k) 1
  | fm_pp (p r : Fin 2 × Fin 2) : FmChevalleyRel q
      (fmMatLhs q (freeFmChevPlus q) (freeFmChevPlus q) p r)
      (fmMatRhs q (freeFmChevPlus q) (freeFmChevPlus q) p r)
  | fm_mm (p r : Fin 2 × Fin 2) : FmChevalleyRel q
      (fmMatLhs q (freeFmChevMinus q) (freeFmChevMinus q) p r)
      (fmMatRhs q (freeFmChevMinus q) (freeFmChevMinus q) p r)
  | fm_pm (p r : Fin 2 × Fin 2) : FmChevalleyRel q
      (fmMatLhs q (freeFmChevPlus q) (freeFmChevMinus q) p r)
      (fmMatRhs q (freeFmChevPlus q) (freeFmChevMinus q) p r)

end FreidelMailletPresentations

/-- Quotient `𝕜`-algebra presented by two-sided invertibility of `K` and the matrix
Freidel--Maillet relations on the Chevalley $K$-operator ansatz. -/
@[expose] def FmChevalley (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (FmChevalleyRel (𝕜 := 𝕜) q)

section FmChevalleyApi

variable {𝕜 : Type*} [Field 𝕜]

/-- Ring structure on `FmChevalley 𝕜 q`. -/
instance instRingFmChevalley (q : 𝕜) : Ring (FmChevalley 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (FmChevalleyRel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `FmChevalley 𝕜 q`. -/
instance instAlgebraFmChevalley (q : 𝕜) : Algebra 𝕜 (FmChevalley 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (FmChevalleyRel (𝕜 := 𝕜) q)))

/-- Canonical quotient map from `FreeAlgebra 𝕜 ChevalleyGen` to `FmChevalley 𝕜 q`. -/
def fmChevMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 ChevalleyGen →ₐ[𝕜] FmChevalley 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (FmChevalleyRel (𝕜 := 𝕜) q)

/-- Generator map for `FmChevalley 𝕜 q`. -/
def fmChevGenerator (q : 𝕜) (g : ChevalleyGen) : FmChevalley 𝕜 q :=
  fmChevMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem fmChevMkAlgHom_ι (q : 𝕜) (g : ChevalleyGen) :
    fmChevMkAlgHom q (FreeAlgebra.ι 𝕜 g) = fmChevGenerator q g := by rfl

private lemma fmChev_rel {q : 𝕜} {a b : FreeAlgebra 𝕜 ChevalleyGen}
    (h : FmChevalleyRel (𝕜 := 𝕜) q a b) : fmChevMkAlgHom q a = fmChevMkAlgHom q b :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- Generator `E` in `FmChevalley 𝕜 q`. -/
abbrev fmChevE (q : 𝕜) : FmChevalley 𝕜 q := fmChevGenerator q .e
/-- Generator `F` in `FmChevalley 𝕜 q`. -/
abbrev fmChevF (q : 𝕜) : FmChevalley 𝕜 q := fmChevGenerator q .f
/-- Generator `K` in `FmChevalley 𝕜 q`. -/
abbrev fmChevK (q : 𝕜) : FmChevalley 𝕜 q := fmChevGenerator q .k
/-- Generator `K⁻¹` in `FmChevalley 𝕜 q`. -/
abbrev fmChevKInv (q : 𝕜) : FmChevalley 𝕜 q := fmChevGenerator q .kInv

/-- Positive $K$-operator in `FmChevalley 𝕜 q`. -/
def kFmChevPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmChevalley 𝕜 q) :=
  kChevPlusMat q (fmChevK q) (fmChevKInv q) (fmChevF q)

/-- Negative $K$-operator in `FmChevalley 𝕜 q`. -/
def kFmChevMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmChevalley 𝕜 q) :=
  kChevMinusMat q (fmChevKInv q) (fmChevE q)

theorem kFmChevPlus_def (q : 𝕜) :
    kFmChevPlus q = kChevPlusMat q (fmChevK q) (fmChevKInv q) (fmChevF q) := by rfl
theorem kFmChevMinus_def (q : 𝕜) :
    kFmChevMinus q = kChevMinusMat q (fmChevKInv q) (fmChevE q) := by rfl

/-- Defining Freidel--Maillet relations in `FmChevalley 𝕜 q`. -/
theorem fmChevalley_relations (q : 𝕜) :
    (fmChevK q * fmChevKInv q = 1 ∧ fmChevKInv q * fmChevK q = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rZero q))
        (kFmChevPlus q) (kFmChevPlus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rZero q))
        (kFmChevMinus q) (kFmChevMinus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmChevalley 𝕜 q)).mapMatrix (rZero q))
        (kFmChevPlus q) (kFmChevMinus q) := by
  have hp : (fmChevMkAlgHom q).mapMatrix (freeFmChevPlus q) = kFmChevPlus q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmChevPlus, kFmChevPlus]
  have hm : (fmChevMkAlgHom q).mapMatrix (freeFmChevMinus q) = kFmChevMinus q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmChevMinus, kFmChevMinus]
  refine ⟨⟨?_, ?_⟩,
    isFreidelMailletPair_of_mkAlgHom (fmChevMkAlgHom q) hp hp
      (fun p r ↦ fmChev_rel (FmChevalleyRel.fm_pp p r)),
    isFreidelMailletPair_of_mkAlgHom (fmChevMkAlgHom q) hm hm
      (fun p r ↦ fmChev_rel (FmChevalleyRel.fm_mm p r)),
    isFreidelMailletPair_of_mkAlgHom (fmChevMkAlgHom q) hp hm
      (fun p r ↦ fmChev_rel (FmChevalleyRel.fm_pm p r))⟩
  · simpa only [map_mul, map_one, fmChevMkAlgHom_ι] using
      fmChev_rel (FmChevalleyRel.k_mul_kInv (𝕜 := 𝕜) (q := q))
  · simpa only [map_mul, map_one, fmChevMkAlgHom_ι] using
      fmChev_rel (FmChevalleyRel.kInv_mul_k (𝕜 := 𝕜) (q := q))

/-- Universal lift out of `FmChevalley 𝕜 q`. -/
def fmChevLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk : vk * vkInv = 1) (hk' : vkInv * vk = 1)
    (hpp : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q))
      (kChevPlusMat q vk vkInv vf) (kChevPlusMat q vk vkInv vf))
    (hmm : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q))
      (kChevMinusMat q vkInv ve) (kChevMinusMat q vkInv ve))
    (hpm : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q))
      (kChevPlusMat q vk vkInv vf) (kChevMinusMat q vkInv ve)) :
    FmChevalley 𝕜 q →ₐ[𝕜] B :=
  let φ : FreeAlgebra 𝕜 ChevalleyGen →ₐ[𝕜] B :=
    FreeAlgebra.lift 𝕜 (fun | .e => ve | .f => vf | .k => vk | .kInv => vkInv)
  have hp : φ.mapMatrix (freeFmChevPlus q) = kChevPlusMat q vk vkInv vf := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmChevPlus]
  have hm : φ.mapMatrix (freeFmChevMinus q) = kChevMinusMat q vkInv ve := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmChevMinus]
  RingQuot.liftAlgHom 𝕜 ⟨φ, by
    rintro _ _ h; cases h with
    | k_mul_kInv => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hk
    | kInv_mul_k => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hk'
    | fm_pp p r => exact freeAlgLift_fm_entry q φ hp hp hpp p r
    | fm_mm p r => exact freeAlgLift_fm_entry q φ hm hm hmm p r
    | fm_pm p r => exact freeAlgLift_fm_entry q φ hp hm hpm p r⟩

@[simp] theorem fmChevLift_e {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk hk' hpp hmm hpm) : fmChevLift q ve vf vk vkInv hk hk' hpp hmm hpm (fmChevE q) = ve :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmChevLift_f {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk hk' hpp hmm hpm) : fmChevLift q ve vf vk vkInv hk hk' hpp hmm hpm (fmChevF q) = vf :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmChevLift_k {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk hk' hpp hmm hpm) : fmChevLift q ve vf vk vkInv hk hk' hpp hmm hpm (fmChevK q) = vk :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmChevLift_kInv {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (ve vf vk vkInv : B)
    (hk hk' hpp hmm hpm) : fmChevLift q ve vf vk vkInv hk hk' hpp hmm hpm (fmChevKInv q) = vkInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra isomorphism between the Chevalley Freidel--Maillet presentation `FmChevalley 𝕜 q` and
`Chevalley 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
def fmChevalleyEquiv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FmChevalley 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  let fwd : FmChevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q :=
    fmChevLift q (chevE q) (chevF q) (chevK q) (chevKInv q)
      chevK_mul_chevKInv chevKInv_mul_chevK
      (by rw [← kChevPlus_eq_kChevPlusMat]; exact isFreidelMailletPair_kChevPlus hq)
      (by rw [← kChevMinus_eq_kChevMinusMat]; exact isFreidelMailletPair_kChevMinus hq)
      (by
        rw [← kChevPlus_eq_kChevPlusMat, ← kChevMinus_eq_kChevMinusMat]
        exact isFreidelMailletPair_kChevPlus_kChevMinus hq)
  let hrel := (isFreidelMaillet_chevalley_iff hq hqd
    (fmChevE q) (fmChevF q) (fmChevK q) (fmChevKInv q)).mp (fmChevalley_relations q)
  let bwd : Chevalley 𝕜 q →ₐ[𝕜] FmChevalley 𝕜 q :=
    chevLift q (fmChevE q) (fmChevF q) (fmChevK q) (fmChevKInv q) hrel.1.1 hrel.1.2
      (by rw [← mul_one (fmChevK q * fmChevE q), ← hrel.1.2,
            ← mul_assoc (fmChevK q * fmChevE q), hrel.2.1, smul_mul_assoc])
      (by rw [← mul_one (fmChevK q * fmChevF q), ← hrel.1.2,
            ← mul_assoc (fmChevK q * fmChevF q), hrel.2.2.1, smul_mul_assoc])
      hrel.2.2.2
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply chev_hom_ext
      · dsimp [fwd, bwd]; rw [chevLift_e, fmChevLift_e]
      · dsimp [fwd, bwd]; rw [chevLift_f, fmChevLift_f]
      · dsimp [fwd, bwd]; rw [chevLift_k, fmChevLift_k])
    (by
      apply RingQuot.ringQuot_ext' 𝕜; apply FreeAlgebra.hom_ext; funext g
      cases g
      · change bwd (fwd (fmChevE q)) = fmChevE q; dsimp [fwd, bwd]; rw [fmChevLift_e, chevLift_e]
      · change bwd (fwd (fmChevF q)) = fmChevF q; dsimp [fwd, bwd]; rw [fmChevLift_f, chevLift_f]
      · change bwd (fwd (fmChevK q)) = fmChevK q; dsimp [fwd, bwd]; rw [fmChevLift_k, chevLift_k]
      · change bwd (fwd (fmChevKInv q)) = fmChevKInv q; dsimp [fwd, bwd]
        rw [fmChevLift_kInv, chevLift_kInv])

@[simp] theorem fmChevalleyEquiv_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmChevalleyEquiv hq hqd (fmChevE q) = chevE q := by
  dsimp [fmChevalleyEquiv]; exact fmChevLift_e ..
@[simp] theorem fmChevalleyEquiv_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmChevalleyEquiv hq hqd (fmChevF q) = chevF q := by
  dsimp [fmChevalleyEquiv]; exact fmChevLift_f ..
@[simp] theorem fmChevalleyEquiv_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmChevalleyEquiv hq hqd (fmChevK q) = chevK q := by
  dsimp [fmChevalleyEquiv]; exact fmChevLift_k ..
@[simp] theorem fmChevalleyEquiv_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmChevalleyEquiv hq hqd (fmChevKInv q) = chevKInv q := by
  dsimp [fmChevalleyEquiv]; exact fmChevLift_kInv ..

@[simp] theorem fmChevalleyEquiv_symm_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmChevalleyEquiv hq hqd).symm (chevE q) = fmChevE q :=
  (fmChevalleyEquiv hq hqd).symm_apply_eq.mpr (fmChevalleyEquiv_e hq hqd).symm
@[simp] theorem fmChevalleyEquiv_symm_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmChevalleyEquiv hq hqd).symm (chevF q) = fmChevF q :=
  (fmChevalleyEquiv hq hqd).symm_apply_eq.mpr (fmChevalleyEquiv_f hq hqd).symm
@[simp] theorem fmChevalleyEquiv_symm_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmChevalleyEquiv hq hqd).symm (chevK q) = fmChevK q :=
  (fmChevalleyEquiv hq hqd).symm_apply_eq.mpr (fmChevalleyEquiv_k hq hqd).symm
@[simp] theorem fmChevalleyEquiv_symm_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmChevalleyEquiv hq hqd).symm (chevKInv q) = fmChevKInv q :=
  (fmChevalleyEquiv hq hqd).symm_apply_eq.mpr (fmChevalleyEquiv_kInv hq hqd).symm

/-- Free positive equitable $K$-operator over `FreeAlgebra 𝕜 EquitableGen`. -/
def freeFmEqPlus : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 EquitableGen) :=
  fmBorelMat (FreeAlgebra.ι 𝕜 .x) (FreeAlgebra.ι 𝕜 .y)

theorem freeFmEqPlus_def :
    freeFmEqPlus (𝕜 := 𝕜) = fmBorelMat (FreeAlgebra.ι 𝕜 .x) (FreeAlgebra.ι 𝕜 .y) := by rfl

/-- Free negative equitable $K$-operator over `FreeAlgebra 𝕜 EquitableGen`. -/
def freeFmEqMinus : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 EquitableGen) :=
  triLowerMat 1 (FreeAlgebra.ι 𝕜 .z) 1

theorem freeFmEqMinus_def :
    freeFmEqMinus (𝕜 := 𝕜) = triLowerMat 1 (FreeAlgebra.ι 𝕜 .z) 1 := by rfl

/-- Defining matrix Freidel--Maillet relations on the equitable $K$-operator ansatz over
`FreeAlgebra 𝕜 EquitableGen`. -/
inductive FmEquitableRel (q : 𝕜) :
    FreeAlgebra 𝕜 EquitableGen → FreeAlgebra 𝕜 EquitableGen → Prop
  | x_mul_xInv : FmEquitableRel q (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .xInv) 1
  | xInv_mul_x : FmEquitableRel q (FreeAlgebra.ι 𝕜 .xInv * FreeAlgebra.ι 𝕜 .x) 1
  | fm_pp (p r : Fin 2 × Fin 2) : FmEquitableRel q
      (fmMatLhs q (freeFmEqPlus (𝕜 := 𝕜)) (freeFmEqPlus (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmEqPlus (𝕜 := 𝕜)) (freeFmEqPlus (𝕜 := 𝕜)) p r)
  | fm_mm (p r : Fin 2 × Fin 2) : FmEquitableRel q
      (fmMatLhs q (freeFmEqMinus (𝕜 := 𝕜)) (freeFmEqMinus (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmEqMinus (𝕜 := 𝕜)) (freeFmEqMinus (𝕜 := 𝕜)) p r)
  | fm_pm (p r : Fin 2 × Fin 2) : FmEquitableRel q
      (fmMatLhs q (freeFmEqPlus (𝕜 := 𝕜)) (freeFmEqMinus (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmEqPlus (𝕜 := 𝕜)) (freeFmEqMinus (𝕜 := 𝕜)) p r)

end FmChevalleyApi

/-- Quotient `𝕜`-algebra presented by two-sided invertibility of `X` and the matrix
Freidel--Maillet relations on the equitable $K$-operator ansatz. -/
@[expose] def FmEquitable (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (FmEquitableRel (𝕜 := 𝕜) q)

section FmEquitableApi

variable {𝕜 : Type*} [Field 𝕜]

/-- Ring structure on `FmEquitable 𝕜 q`. -/
instance instRingFmEquitable (q : 𝕜) : Ring (FmEquitable 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (FmEquitableRel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `FmEquitable 𝕜 q`. -/
instance instAlgebraFmEquitable (q : 𝕜) : Algebra 𝕜 (FmEquitable 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (FmEquitableRel (𝕜 := 𝕜) q)))

/-- Canonical quotient map from `FreeAlgebra 𝕜 EquitableGen` to `FmEquitable 𝕜 q`. -/
def fmEqMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 EquitableGen →ₐ[𝕜] FmEquitable 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (FmEquitableRel (𝕜 := 𝕜) q)

/-- Generator map for `FmEquitable 𝕜 q`. -/
def fmEqGenerator (q : 𝕜) (g : EquitableGen) : FmEquitable 𝕜 q :=
  fmEqMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem fmEqMkAlgHom_ι (q : 𝕜) (g : EquitableGen) :
    fmEqMkAlgHom q (FreeAlgebra.ι 𝕜 g) = fmEqGenerator q g := by rfl

private lemma fmEq_rel {q : 𝕜} {a b : FreeAlgebra 𝕜 EquitableGen}
    (h : FmEquitableRel (𝕜 := 𝕜) q a b) : fmEqMkAlgHom q a = fmEqMkAlgHom q b :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- Generator `X` in `FmEquitable 𝕜 q`. -/
abbrev fmEqX (q : 𝕜) : FmEquitable 𝕜 q := fmEqGenerator q .x
/-- Generator `X⁻¹` in `FmEquitable 𝕜 q`. -/
abbrev fmEqXInv (q : 𝕜) : FmEquitable 𝕜 q := fmEqGenerator q .xInv
/-- Generator `Y` in `FmEquitable 𝕜 q`. -/
abbrev fmEqY (q : 𝕜) : FmEquitable 𝕜 q := fmEqGenerator q .y
/-- Generator `Z` in `FmEquitable 𝕜 q`. -/
abbrev fmEqZ (q : 𝕜) : FmEquitable 𝕜 q := fmEqGenerator q .z

/-- Positive $K$-operator in `FmEquitable 𝕜 q`. -/
def kFmEqPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmEquitable 𝕜 q) :=
  fmBorelMat (fmEqX q) (fmEqY q)

/-- Negative $K$-operator in `FmEquitable 𝕜 q`. -/
def kFmEqMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmEquitable 𝕜 q) :=
  triLowerMat 1 (fmEqZ q) 1

theorem kFmEqPlus_def (q : 𝕜) : kFmEqPlus q = fmBorelMat (fmEqX q) (fmEqY q) := by rfl
theorem kFmEqMinus_def (q : 𝕜) : kFmEqMinus q = triLowerMat 1 (fmEqZ q) 1 := by rfl

/-- Defining Freidel--Maillet relations in `FmEquitable 𝕜 q`. -/
theorem fmEquitable_relations (q : 𝕜) :
    (fmEqX q * fmEqXInv q = 1 ∧ fmEqXInv q * fmEqX q = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmEqPlus q) (kFmEqPlus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmEqMinus q) (kFmEqMinus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmEqPlus q) (kFmEqMinus q) := by
  have hp : (fmEqMkAlgHom q).mapMatrix freeFmEqPlus = kFmEqPlus q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmEqPlus, kFmEqPlus]
  have hm : (fmEqMkAlgHom q).mapMatrix freeFmEqMinus = kFmEqMinus q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmEqMinus, kFmEqMinus]
  refine ⟨⟨?_, ?_⟩,
    isFreidelMailletPair_of_mkAlgHom (fmEqMkAlgHom q) hp hp
      (fun p r ↦ fmEq_rel (FmEquitableRel.fm_pp p r)),
    isFreidelMailletPair_of_mkAlgHom (fmEqMkAlgHom q) hm hm
      (fun p r ↦ fmEq_rel (FmEquitableRel.fm_mm p r)),
    isFreidelMailletPair_of_mkAlgHom (fmEqMkAlgHom q) hp hm
      (fun p r ↦ fmEq_rel (FmEquitableRel.fm_pm p r))⟩
  · simpa only [map_mul, map_one, fmEqMkAlgHom_ι] using
      fmEq_rel (FmEquitableRel.x_mul_xInv (𝕜 := 𝕜) (q := q))
  · simpa only [map_mul, map_one, fmEqMkAlgHom_ι] using
      fmEq_rel (FmEquitableRel.xInv_mul_x (𝕜 := 𝕜) (q := q))

/-- Universal lift out of `FmEquitable 𝕜 q`. -/
def fmEqLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx : vx * vxInv = 1) (hx' : vxInv * vx = 1)
    (hpp : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (fmBorelMat vx vy) (fmBorelMat vx vy))
    (hmm : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (triLowerMat 1 vz 1) (triLowerMat 1 vz 1))
    (hpm : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (fmBorelMat vx vy) (triLowerMat 1 vz 1)) :
    FmEquitable 𝕜 q →ₐ[𝕜] B :=
  let φ : FreeAlgebra 𝕜 EquitableGen →ₐ[𝕜] B :=
    FreeAlgebra.lift 𝕜 (fun | .x => vx | .xInv => vxInv | .y => vy | .z => vz)
  have hp : φ.mapMatrix freeFmEqPlus = fmBorelMat vx vy := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmEqPlus]
  have hm : φ.mapMatrix freeFmEqMinus = triLowerMat 1 vz 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmEqMinus]
  RingQuot.liftAlgHom 𝕜 ⟨φ, by
    rintro _ _ h; cases h with
    | x_mul_xInv => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hx
    | xInv_mul_x => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hx'
    | fm_pp p r => exact freeAlgLift_fm_entry q φ hp hp hpp p r
    | fm_mm p r => exact freeAlgLift_fm_entry q φ hm hm hmm p r
    | fm_pm p r => exact freeAlgLift_fm_entry q φ hp hm hpm p r⟩

@[simp] theorem fmEqLift_x {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hpp hmm hpm) : fmEqLift q vx vxInv vy vz hx hx' hpp hmm hpm (fmEqX q) = vx :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmEqLift_xInv {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hpp hmm hpm) : fmEqLift q vx vxInv vy vz hx hx' hpp hmm hpm (fmEqXInv q) = vxInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmEqLift_y {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hpp hmm hpm) : fmEqLift q vx vxInv vy vz hx hx' hpp hmm hpm (fmEqY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmEqLift_z {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hpp hmm hpm) : fmEqLift q vx vxInv vy vz hx hx' hpp hmm hpm (fmEqZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra isomorphism between the equitable Freidel--Maillet presentation `FmEquitable 𝕜 q` and
`Equitable 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
def fmEquitableEquiv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FmEquitable 𝕜 q ≃ₐ[𝕜] Equitable 𝕜 q :=
  let fwd : FmEquitable 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
    fmEqLift q (eqX q) (eqXInv q) (eqY q) (eqZ q) eqX_mul_eqXInv eqXInv_mul_eqX
      (by rw [← kEqPlus_eq_fmBorelMat]; exact isFreidelMailletPair_kEqPlus hq hqd)
      (by rw [← kEqMinus_eq_triLowerMat]; exact isFreidelMailletPair_kEqMinus hq hqd)
      (by
        rw [← kEqPlus_eq_fmBorelMat, ← kEqMinus_eq_triLowerMat]
        exact isFreidelMailletPair_kEqPlus_kEqMinus hq hqd)
  let hrel := (isFreidelMaillet_equitable_iff hq
    (fmEqX q) (fmEqXInv q) (fmEqY q) (fmEqZ q)).mp (fmEquitable_relations q)
  let bwd : Equitable 𝕜 q →ₐ[𝕜] FmEquitable 𝕜 q :=
    eqLift q (fmEqX q) (fmEqXInv q) (fmEqY q) (fmEqZ q) hrel.1.1 hrel.1.2
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.1)
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.2.1)
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.2.2)
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply eq_hom_ext
      · dsimp [fwd, bwd]; rw [eqLift_x, fmEqLift_x]
      · dsimp [fwd, bwd]; rw [eqLift_y, fmEqLift_y]
      · dsimp [fwd, bwd]; rw [eqLift_z, fmEqLift_z])
    (by
      apply RingQuot.ringQuot_ext' 𝕜; apply FreeAlgebra.hom_ext; funext g
      cases g
      · change bwd (fwd (fmEqX q)) = fmEqX q; dsimp [fwd, bwd]; rw [fmEqLift_x, eqLift_x]
      · change bwd (fwd (fmEqXInv q)) = fmEqXInv q; dsimp [fwd, bwd]
        rw [fmEqLift_xInv, eqLift_xInv]
      · change bwd (fwd (fmEqY q)) = fmEqY q; dsimp [fwd, bwd]; rw [fmEqLift_y, eqLift_y]
      · change bwd (fwd (fmEqZ q)) = fmEqZ q; dsimp [fwd, bwd]; rw [fmEqLift_z, eqLift_z])

@[simp] theorem fmEquitableEquiv_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmEquitableEquiv hq hqd (fmEqX q) = eqX q := by
  dsimp [fmEquitableEquiv]; exact fmEqLift_x ..
@[simp] theorem fmEquitableEquiv_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmEquitableEquiv hq hqd (fmEqXInv q) = eqXInv q := by
  dsimp [fmEquitableEquiv]; exact fmEqLift_xInv ..
@[simp] theorem fmEquitableEquiv_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmEquitableEquiv hq hqd (fmEqY q) = eqY q := by
  dsimp [fmEquitableEquiv]; exact fmEqLift_y ..
@[simp] theorem fmEquitableEquiv_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmEquitableEquiv hq hqd (fmEqZ q) = eqZ q := by
  dsimp [fmEquitableEquiv]; exact fmEqLift_z ..

@[simp] theorem fmEquitableEquiv_symm_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmEquitableEquiv hq hqd).symm (eqX q) = fmEqX q :=
  (fmEquitableEquiv hq hqd).symm_apply_eq.mpr (fmEquitableEquiv_x hq hqd).symm
@[simp] theorem fmEquitableEquiv_symm_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmEquitableEquiv hq hqd).symm (eqXInv q) = fmEqXInv q :=
  (fmEquitableEquiv hq hqd).symm_apply_eq.mpr (fmEquitableEquiv_xInv hq hqd).symm
@[simp] theorem fmEquitableEquiv_symm_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmEquitableEquiv hq hqd).symm (eqY q) = fmEqY q :=
  (fmEquitableEquiv hq hqd).symm_apply_eq.mpr (fmEquitableEquiv_y hq hqd).symm
@[simp] theorem fmEquitableEquiv_symm_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmEquitableEquiv hq hqd).symm (eqZ q) = fmEqZ q :=
  (fmEquitableEquiv hq hqd).symm_apply_eq.mpr (fmEquitableEquiv_z hq hqd).symm

end FmEquitableApi

/-! ### 3. Inverse $K$-operators and inverse Freidel--Maillet relations -/

section InverseKOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Explicit matrix inverse $(\mathcal{K}_c^+)^{-1}$ of the positive Chevalley $K$-operator
`kChevPlus q`. -/
def kChevPlusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  triUpperMat (chevKInv q) (-(q - q⁻¹) • (chevF q * chevK q)) (chevK q)

theorem kChevPlusInv_def (q : 𝕜) :
    kChevPlusInv q =
      triUpperMat (chevKInv q) (-(q - q⁻¹) • (chevF q * chevK q)) (chevK q) := by rfl
@[simp] theorem kChevPlusInv_00 (q : 𝕜) : kChevPlusInv q 0 0 = chevKInv q := by rfl
@[simp] theorem kChevPlusInv_01 (q : 𝕜) :
    kChevPlusInv q 0 1 = -(q - q⁻¹) • (chevF q * chevK q) := by rfl
@[simp] theorem kChevPlusInv_10 (q : 𝕜) : kChevPlusInv q 1 0 = 0 := by rfl
@[simp] theorem kChevPlusInv_11 (q : 𝕜) : kChevPlusInv q 1 1 = chevK q := by rfl

/-- Explicit matrix inverse $(\mathcal{K}_c^-)^{-1}$ of the negative Chevalley $K$-operator
`kChevMinus q`. -/
def kChevMinusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  triLowerMat 1 ((q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q)) 1

theorem kChevMinusInv_def (q : 𝕜) :
    kChevMinusInv q =
      triLowerMat 1 ((q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q)) 1 := by rfl
@[simp] theorem kChevMinusInv_00 (q : 𝕜) : kChevMinusInv q 0 0 = 1 := by rfl
@[simp] theorem kChevMinusInv_01 (q : 𝕜) : kChevMinusInv q 0 1 = 0 := by rfl
@[simp] theorem kChevMinusInv_10 (q : 𝕜) :
    kChevMinusInv q 1 0 = (q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q) := by rfl
@[simp] theorem kChevMinusInv_11 (q : 𝕜) : kChevMinusInv q 1 1 = 1 := by rfl

/-- Explicit matrix inverse $(\mathcal{K}_e^+)^{-1}$ of the positive equitable $K$-operator
`kEqPlus q`. -/
def kEqPlusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqY q | 0, 1 => 1 - eqY q * eqX q | 1, 0 => -1 | 1, 1 => eqX q

theorem kEqPlusInv_def (q : 𝕜) : kEqPlusInv q = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqY q | 0, 1 => 1 - eqY q * eqX q | 1, 0 => -1 | 1, 1 => eqX q := by rfl
@[simp] theorem kEqPlusInv_00 (q : 𝕜) : kEqPlusInv q 0 0 = eqY q := by rfl
@[simp] theorem kEqPlusInv_01 (q : 𝕜) : kEqPlusInv q 0 1 = 1 - eqY q * eqX q := by rfl
@[simp] theorem kEqPlusInv_10 (q : 𝕜) : kEqPlusInv q 1 0 = -1 := by rfl
@[simp] theorem kEqPlusInv_11 (q : 𝕜) : kEqPlusInv q 1 1 = eqX q := by rfl

/-- Explicit matrix inverse $(\mathcal{K}_e^-)^{-1}$ of the negative equitable $K$-operator
`kEqMinus q`. -/
def kEqMinusInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  triLowerMat 1 (-eqZ q) 1

theorem kEqMinusInv_def (q : 𝕜) : kEqMinusInv q = triLowerMat 1 (-eqZ q) 1 := by rfl
@[simp] theorem kEqMinusInv_00 (q : 𝕜) : kEqMinusInv q 0 0 = 1 := by rfl
@[simp] theorem kEqMinusInv_01 (q : 𝕜) : kEqMinusInv q 0 1 = 0 := by rfl
@[simp] theorem kEqMinusInv_10 (q : 𝕜) : kEqMinusInv q 1 0 = -eqZ q := by rfl
@[simp] theorem kEqMinusInv_11 (q : 𝕜) : kEqMinusInv q 1 1 = 1 := by rfl

/-- Two-sided matrix inverse identities for `kChevPlus q` and `kChevPlusInv q`. -/
theorem kChevPlus_mul_inv (q : 𝕜) :
    kChevPlus q * kChevPlusInv q = 1 ∧ kChevPlusInv q * kChevPlus q = 1 := by
  constructor <;> ext i j <;> rcases fin2_cases_fm i with rfl | rfl <;>
    rcases fin2_cases_fm j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, kChevPlus_00, kChevPlus_01, kChevPlus_10,
      kChevPlus_11, kChevPlusInv_00, kChevPlusInv_01, kChevPlusInv_10, kChevPlusInv_11,
      mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, chevK_mul_chevKInv,
      chevKInv_mul_chevK, neg_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm] <;>
    simp only [← mul_assoc (chevKInv q) (chevK q) (chevF q), chevKInv_mul_chevK, one_mul,
      mul_assoc, chevK_mul_chevKInv, mul_one, neg_add_cancel, add_neg_cancel]

/-- Two-sided matrix inverse identities for `kChevMinus q` and `kChevMinusInv q`. -/
theorem kChevMinus_mul_inv (q : 𝕜) :
    kChevMinus q * kChevMinusInv q = 1 ∧ kChevMinusInv q * kChevMinus q = 1 := by
  have h10 : -((q * (q - q⁻¹)) • (chevKInv q * chevE q)) +
      (q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q) = 0 := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [chevE_mul_chevKInv, smul_smul,
        show q⁻¹ * (q - q⁻¹) * q ^ 2 = q * (q - q⁻¹) by field_simp [hq], neg_add_cancel]
  have h10' : (q⁻¹ * (q - q⁻¹)) • (chevE q * chevKInv q) +
      -((q * (q - q⁻¹)) • (chevKInv q * chevE q)) = 0 := by rw [add_comm, h10]
  constructor <;> ext i j <;> rcases fin2_cases_fm i with rfl | rfl <;>
    rcases fin2_cases_fm j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, kChevMinus_00, kChevMinus_01, kChevMinus_10,
      kChevMinus_11, kChevMinusInv_00, kChevMinusInv_01, kChevMinusInv_10, kChevMinusInv_11,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, neg_smul, h10, h10']

/-- Two-sided matrix inverse identities for `kEqPlus q` and `kEqPlusInv q`. -/
theorem kEqPlus_mul_inv (q : 𝕜) :
    kEqPlus q * kEqPlusInv q = 1 ∧ kEqPlusInv q * kEqPlus q = 1 := by
  constructor <;> ext i j <;> rcases fin2_cases_fm i with rfl | rfl <;>
    rcases fin2_cases_fm j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, ↓reduceIte, kEqPlus_00, kEqPlus_01, kEqPlus_10, kEqPlus_11,
      kEqPlusInv_00, kEqPlusInv_01, kEqPlusInv_10, kEqPlusInv_11] <;>
    noncomm_ring

/-- Two-sided matrix inverse identities for `kEqMinus q` and `kEqMinusInv q`. -/
theorem kEqMinus_mul_inv (q : 𝕜) :
    kEqMinus q * kEqMinusInv q = 1 ∧ kEqMinusInv q * kEqMinus q = 1 := by
  constructor <;> ext i j <;> rcases fin2_cases_fm i with rfl | rfl <;>
    rcases fin2_cases_fm j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_swap_rMatrix_rZero {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    {K KInv K' K'Inv : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K')
    (hK : K * KInv = 1) (hK' : KInv * K = 1) (hK2 : K' * K'Inv = 1) (hK2' : K'Inv * K' = 1) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) K'Inv KInv := by
  have hR' : (algebraMap 𝕜 A).mapMatrix (rZero q) *
      (algebraMap 𝕜 A).mapMatrix (rZeroInv q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rZero_mul_rZeroInv q hq, map_one]
  have hR'2 : (algebraMap 𝕜 A).mapMatrix (rZeroInv q) *
      (algebraMap 𝕜 A).mapMatrix (rZero q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rZeroInv_mul_rZero q hq, map_one]
  have hswap := h.inv_swap hK hK' hK2 hK2' hR' hR'2
  have h1 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) =
      (algebraMap 𝕜 A).mapMatrix (rMatrix21 q) := by
    rw [RingHom.mapMatrix_apply, swapLeg_map, ← rMatrix21_def]; rfl
  have h2 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) =
      (algebraMap 𝕜 A).mapMatrix (rZeroInv q) := by
    rw [RingHom.mapMatrix_apply, swapLeg_map, swapLeg_rZeroInv]
  rwa [h1, h2] at hswap

/-- Inverse Freidel--Maillet equation for `(kChevPlusInv q, kChevPlusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevPlusInv {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q)) (kChevPlusInv q) (kChevPlusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kChevPlus hq)
    (kChevPlus_mul_inv q).1 (kChevPlus_mul_inv q).2
    (kChevPlus_mul_inv q).1 (kChevPlus_mul_inv q).2

/-- Inverse Freidel--Maillet equation for `(kChevMinusInv q, kChevMinusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevMinusInv {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
      (kChevMinusInv q) (kChevMinusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kChevMinus hq)
    (kChevMinus_mul_inv q).1 (kChevMinus_mul_inv q).2
    (kChevMinus_mul_inv q).1 (kChevMinus_mul_inv q).2

/-- Mixed inverse Freidel--Maillet equation for `(kChevMinusInv q, kChevPlusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0`. -/
theorem isFreidelMailletPair_kChevMinusInv_kChevPlusInv {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
      (kChevMinusInv q) (kChevPlusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kChevPlus_kChevMinus hq)
    (kChevPlus_mul_inv q).1 (kChevPlus_mul_inv q).2
    (kChevMinus_mul_inv q).1 (kChevMinus_mul_inv q).2

/-- Inverse Freidel--Maillet equation for `(kEqPlusInv q, kEqPlusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqPlusInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqPlusInv q) (kEqPlusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kEqPlus hq hqd)
    (kEqPlus_mul_inv q).1 (kEqPlus_mul_inv q).2
    (kEqPlus_mul_inv q).1 (kEqPlus_mul_inv q).2

/-- Inverse Freidel--Maillet equation for `(kEqMinusInv q, kEqMinusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqMinusInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqMinusInv q) (kEqMinusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kEqMinus hq hqd)
    (kEqMinus_mul_inv q).1 (kEqMinus_mul_inv q).2
    (kEqMinus_mul_inv q).1 (kEqMinus_mul_inv q).2

/-- Mixed inverse Freidel--Maillet equation for `(kEqMinusInv q, kEqPlusInv q)` with
`(rMatrix21 q, rZeroInv q)` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqMinusInv_kEqPlusInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix21 q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqMinusInv q) (kEqPlusInv q) :=
  inv_swap_rMatrix_rZero hq (isFreidelMailletPair_kEqPlus_kEqMinus hq hqd)
    (kEqPlus_mul_inv q).1 (kEqPlus_mul_inv q).2
    (kEqMinus_mul_inv q).1 (kEqMinus_mul_inv q).2

end InverseKOperators

end Papers.arxiv_2106_11715
