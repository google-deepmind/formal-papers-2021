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

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2106_11715.SklyaninDeterminant

import Mathlib.Tactic

/-!
# Specialized Spectral $K$-Operators, Laurent Realization, and Spectral Sklyanin Dressing

This module formalizes the specialized spectral $K$-operators, their Laurent-polynomial tensor
realization, and the spectral Sklyanin dressing construction from Subsection 4.1
(`main.tex` lines 1670--1772) of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`) under standard Lean
axioms.

## Main declarations

* `kChevSpectral`, `kQuadSpectral`, `kEqSpectral`, `kChevPrimeSpectral`, `kQuadBorelXSpectral`,
  `kBorelXSpectral`: specialized spectral $K$-operators $\mathcal{K}_c(u)$, $\mathcal{K}_e(u)$,
  the second Chevalley specialization, and the cyclically rotated equitable operator
  $\mathcal{K}_{\mathcal{B}X}(u)$, together with their exact identification as images of
  `kSpectralGen` under `specPhiChev`, `specPhiQuad`, `specPhiEq`, `specPhiChevPrime`, and
  `specPhiEqRot`, and their spectral Freidel--Maillet equations.
* `evalLaurentAlgHom`, `evalLaurentRight`, `kChevLaurent`, `kEqLaurent`, `kBorelXLaurent`,
  `evalLaurentRight_mapMatrix_kChevLaurent`, `evalLaurentRight_mapMatrix_kEqLaurent`,
  `evalLaurentRight_mapMatrix_kBorelXLaurent`: Laurent-polynomial tensor lifts in
  $M_2(U_q(\mathfrak{sl}_2) \otimes_{\mathbb{k}} \mathbb{k}[u, u^{-1}])$ whose evaluation at any
  unit $u \in \mathbb{k}^\times$ recovers $\mathcal{K}_c(u)$, $\mathcal{K}_e(u)$, and
  $\mathcal{K}_{\mathcal{B}X}(u)$.
* `isFreidelMailletPair_spectral_dress_of_diag`, `isFreidelMailletPair_triLowerSpectral`,
  `lZeroSpectralQuot`, `kZeroEqToChev`, `kDressedSpectralQuot`,
  `isFreidelMailletPair_kDressedSpectralQuot`: abstract spectral Sklyanin dressing for diagonal
  $\mathcal{L}_0(u)$ and concrete dressed spectral $K$-operator in $U'_q(\mathfrak{sl}_2)$.
* `equitableToUqGl2Quot`, `kDressedSpectralQuot_entries`,
  `equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries`,
  `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral`,
  `mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot`, `laxAsymQuot`, `kZeroUnit`,
  `isRTTPair_laxAsymQuot`, `isFreidelMailletPair_dressed_laxAsymQuot`,
  `lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral`: explicit entry
  comparison for `(4.27)`, genuine-carrier disproof of the unshifted literal equality, and both
  exact repairs.

## Source correspondence

Corresponds to `main.tex` lines 1670--1772:

* Equations `(4.17)`--`(4.18)` (`\label{Kc}`, `main.tex:1670--1717`) and the second
  Chevalley specialization from Table 1: `kChevSpectral`, `specPhiChev_mapMatrix_kSpectralGen`,
  `isFreidelMailletPair_kChevSpectral`, `kQuadSpectral`, `kEqSpectral`,
  `quadToEquitable_mapMatrix_kQuadSpectral`, `specPhiQuad_mapMatrix_kSpectralGen`,
  `specPhiEq_mapMatrix_kSpectralGen`, `isFreidelMailletPair_kQuadSpectral`,
  `isFreidelMailletPair_kEqSpectral`, `kChevPrimeSpectral`,
  `specPhiChevPrime_mapMatrix_kSpectralGen`, `isFreidelMailletPair_kChevPrimeSpectral`.
* Equation `(4.19)` (`main.tex:1717--1722`): `evalLaurentAlgHom`, `evalLaurentRight`,
  `kChevLaurent`, `kEqLaurent`, `kBorelXLaurent`, `evalLaurentRight_mapMatrix_kChevLaurent`,
  `evalLaurentRight_mapMatrix_kEqLaurent`, `evalLaurentRight_mapMatrix_kBorelXLaurent`.
* Equation `(4.20)` (`\label{KBXu}`, `main.tex:1725--1735`): `kQuadBorelXSpectral`,
  `kBorelXSpectral`, `quadRotate_mapMatrix_kQuadSpectral`,
  `quadToEquitable_mapMatrix_kQuadBorelXSpectral`, `specPhiEqRot_mapMatrix_kSpectralGen`,
  `isFreidelMailletPair_kQuadBorelXSpectral`, `isFreidelMailletPair_kBorelXSpectral`.
* Equations `(4.21)`--`(4.27)` (`\label{YBA1}`--`\label{isoK}`, `main.tex:1737--1771`):
  `isFreidelMailletPair_spectral_dress_of_diag`, `lZeroSpectralQuot`, `kZeroEqToChev`,
  `kDressedSpectralQuot`, `isFreidelMailletPair_kZeroEqToChev`, `isRTTPair_lZeroSpectralQuot`,
  `rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxQuot`,
  `isFreidelMailletPair_kDressedSpectralQuot`, `equitableToUqGl2Quot`,
  `kDressedSpectralQuot_entries`, `equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries`,
  `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral`,
  `mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot`, `laxAsymQuot`, `kZeroUnit`,
  `isFreidelMailletPair_kZeroUnit`, `isRTTPair_laxAsymQuot`,
  `rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxAsymQuot`,
  `isFreidelMailletPair_dressed_laxAsymQuot`,
  `lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral`.

## Formalization Notes

* Equation `(4.27)` (`\label{isoK}`, `main.tex:1766--1771`): the compiled text states that
  computing $\mathcal{L}_0(u) \mathcal{K}_0^{e \to c}(u) \mathcal{L}(u)$ explicitly from `(4.5)`,
  `(4.25)`, and `(4.26)` coincides with the image of $\mathcal{K}_e(u)$ (`(4.18)`) under the
  equitable-to-Chevalley isomorphism `(2.23)`. Direct matrix multiplication shows that entry
  `(0, 0)` of $\mathcal{L}_0(u) \mathcal{K}_0^{e \to c}(u) \mathcal{L}(u)$ is $u K - u^{-1}$
  whereas entry `(0, 0)` of the image of $\mathcal{K}_e(u)$ is $u q K - u^{-1}$ (and similarly on
  entries `(1, 0)` and `(1, 1)`), proved distinct for $q \notin \{0, 1, -1\}$ and $u \ne 0$ in
  `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral`. Two exact repairs are proved:
  1. When $s^2 = q$, shifting $u \mapsto u s$, scaling by $s$, and conjugating by
     $\mathrm{diag}(1, s)$ recovers the image of $\mathcal{K}_e(u)$ on the nose
     (`mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot`).
  2. Over an arbitrary base field $\mathbb{k}$ without adjoining $q^{1/2}$, dressing the rational
     asymmetric Lax operator `laxAsymQuot` with `lZeroSpectralQuot` and `kZeroUnit` satisfies
     `(4.21)`--`(4.24)` and equals the image of $\mathcal{K}_e(u)$ on the nose
     (`lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral`).
-/

public section

open scoped TensorProduct Matrix LaurentPolynomial

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases_spec (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma algHom_map_isFreidelMailletPair {𝕜 A B : Type*} [CommSemiring 𝕜]
    [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B)
    {R R' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix R)
      ((algebraMap 𝕜 A).mapMatrix R') K K') :
    IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix R)
      ((algebraMap 𝕜 B).mapMatrix R') (φ.mapMatrix K) (φ.mapMatrix K') := by
  have hm := h.map φ.toRingHom
  have hscalar : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      φ.toRingHom.mapMatrix ((algebraMap 𝕜 A).mapMatrix M) = (algebraMap 𝕜 B).mapMatrix M :=
    fun M ↦ by ext p r; exact φ.commutes (M p r)
  have hmat : ∀ N : Matrix (Fin 2) (Fin 2) A, φ.toRingHom.mapMatrix N = φ.mapMatrix N :=
    fun _ ↦ rfl
  rwa [hscalar R, hscalar R', hmat K, hmat K'] at hm

/-! ### 1. Specialized spectral $K$-operators -/

section SpecializedSpectralKOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Chevalley spectral $K$-operator $\mathcal{K}_c(u) \in M_2(U_q(\mathfrak{sl}_2))$. -/
def kChevSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • chevK q - u⁻¹ • 1
    | 0, 1 => (q - q⁻¹) • (chevF q * chevK q)
    | 1, 0 => (q - q⁻¹) • (chevKInv q * chevE q)
    | 1, 1 => (u * q) • chevKInv q - u⁻¹ • 1

/-- Definitional unfolding of `kChevSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kChevSpectral_def (q u : 𝕜) :
    kChevSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • chevK q - u⁻¹ • 1
      | 0, 1 => (q - q⁻¹) • (chevF q * chevK q)
      | 1, 0 => (q - q⁻¹) • (chevKInv q * chevE q)
      | 1, 1 => (u * q) • chevKInv q - u⁻¹ • 1 := by rfl

/-- The `(0, 0)` entry of `kChevSpectral`. -/
@[simp] theorem kChevSpectral_00 (q u : 𝕜) :
    kChevSpectral q u 0 0 = (u * q) • chevK q - u⁻¹ • 1 := by rfl

/-- The `(0, 1)` entry of `kChevSpectral`. -/
@[simp] theorem kChevSpectral_01 (q u : 𝕜) :
    kChevSpectral q u 0 1 = (q - q⁻¹) • (chevF q * chevK q) := by rfl

/-- The `(1, 0)` entry of `kChevSpectral`. -/
@[simp] theorem kChevSpectral_10 (q u : 𝕜) :
    kChevSpectral q u 1 0 = (q - q⁻¹) • (chevKInv q * chevE q) := by rfl

/-- The `(1, 1)` entry of `kChevSpectral`. -/
@[simp] theorem kChevSpectral_11 (q u : 𝕜) :
    kChevSpectral q u 1 1 = (u * q) • chevKInv q - u⁻¹ • 1 := by rfl

/-- Image of the universal spectral $K$-operator under `specPhiChev` equals `kChevSpectral`. -/
theorem specPhiChev_mapMatrix_kSpectralGen (q u : 𝕜) :
    (specPhiChev q).mapMatrix (kSpectralGen q 0 0 1 1 u) = kChevSpectral q u := by
  rw [mapMatrix_kSpectralGen]
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp

/-- `kChevSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kChevSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevSpectral q u) (kChevSpectral q v) := by
  rw [← specPhiChev_mapMatrix_kSpectralGen, ← specPhiChev_mapMatrix_kSpectralGen]
  exact algHom_map_isFreidelMailletPair (specPhiChev q)
    (isFreidelMailletPair_kSpectralGen hq hqd hu hv)

/-- Quadratic lift of the equitable spectral $K$-operator in `UqSl2Quad 𝕜 q`. -/
def kQuadSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • quadX q - u⁻¹ • 1
    | 0, 1 => q⁻¹ • (quadY q * quadX q - 1)
    | 1, 0 => (q * u ^ 2) • 1 - quadZ q
    | 1, 1 => (u * q) • quadY q - u⁻¹ • 1

/-- Definitional unfolding of `kQuadSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kQuadSpectral_def (q u : 𝕜) :
    kQuadSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • quadX q - u⁻¹ • 1
      | 0, 1 => q⁻¹ • (quadY q * quadX q - 1)
      | 1, 0 => (q * u ^ 2) • 1 - quadZ q
      | 1, 1 => (u * q) • quadY q - u⁻¹ • 1 := by rfl

/-- The `(0, 0)` entry of `kQuadSpectral`. -/
@[simp] theorem kQuadSpectral_00 (q u : 𝕜) :
    kQuadSpectral q u 0 0 = (u * q) • quadX q - u⁻¹ • 1 := by rfl

/-- The `(0, 1)` entry of `kQuadSpectral`. -/
@[simp] theorem kQuadSpectral_01 (q u : 𝕜) :
    kQuadSpectral q u 0 1 = q⁻¹ • (quadY q * quadX q - 1) := by rfl

/-- The `(1, 0)` entry of `kQuadSpectral`. -/
@[simp] theorem kQuadSpectral_10 (q u : 𝕜) :
    kQuadSpectral q u 1 0 = (q * u ^ 2) • 1 - quadZ q := by rfl

/-- The `(1, 1)` entry of `kQuadSpectral`. -/
@[simp] theorem kQuadSpectral_11 (q u : 𝕜) :
    kQuadSpectral q u 1 1 = (u * q) • quadY q - u⁻¹ • 1 := by rfl

/-- Equitable spectral $K$-operator $\mathcal{K}_e(u) \in M_2(U_q(\mathfrak{sl}_2))$. -/
def kEqSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • eqX q - u⁻¹ • 1
    | 0, 1 => q⁻¹ • (eqY q * eqX q - 1)
    | 1, 0 => (q * u ^ 2) • 1 - eqZ q
    | 1, 1 => (u * q) • eqY q - u⁻¹ • 1

/-- Definitional unfolding of `kEqSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kEqSpectral_def (q u : 𝕜) :
    kEqSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • eqX q - u⁻¹ • 1
      | 0, 1 => q⁻¹ • (eqY q * eqX q - 1)
      | 1, 0 => (q * u ^ 2) • 1 - eqZ q
      | 1, 1 => (u * q) • eqY q - u⁻¹ • 1 := by rfl

/-- The `(0, 0)` entry of `kEqSpectral`. -/
@[simp] theorem kEqSpectral_00 (q u : 𝕜) :
    kEqSpectral q u 0 0 = (u * q) • eqX q - u⁻¹ • 1 := by rfl

/-- The `(0, 1)` entry of `kEqSpectral`. -/
@[simp] theorem kEqSpectral_01 (q u : 𝕜) :
    kEqSpectral q u 0 1 = q⁻¹ • (eqY q * eqX q - 1) := by rfl

/-- The `(1, 0)` entry of `kEqSpectral`. -/
@[simp] theorem kEqSpectral_10 (q u : 𝕜) :
    kEqSpectral q u 1 0 = (q * u ^ 2) • 1 - eqZ q := by rfl

/-- The `(1, 1)` entry of `kEqSpectral`. -/
@[simp] theorem kEqSpectral_11 (q u : 𝕜) :
    kEqSpectral q u 1 1 = (u * q) • eqY q - u⁻¹ • 1 := by rfl

/-- Mapping `kQuadSpectral` along `quadToEquitable` yields `kEqSpectral`. -/
theorem quadToEquitable_mapMatrix_kQuadSpectral (q u : 𝕜) :
    (quadToEquitable q).mapMatrix (kQuadSpectral q u) = kEqSpectral q u := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp

/-- Image of `kSpectralGen` under `specPhiQuad` equals `kQuadSpectral` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
theorem specPhiQuad_mapMatrix_kSpectralGen {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (specPhiQuad hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u) = kQuadSpectral q u := by
  rw [mapMatrix_kSpectralGen]
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;> rcases fin2_cases_spec j with rfl | rfl
  · simp
  · simp
  · simp only [Fin.isValue, kGenMat_10, specPhiQuad_z1Tilde, kQuadSpectral_10]
    have hdiv : (q - q⁻¹) * q * u ^ 2 / (q - q⁻¹) = q * u ^ 2 := by
      rw [mul_assoc, mul_div_cancel_left₀ _ hqd]
    rw [hdiv, neg_add_eq_sub]
  · simp

/-- Image of `kSpectralGen` under `specPhiEq` equals `kEqSpectral` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
theorem specPhiEq_mapMatrix_kSpectralGen {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (specPhiEq hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u) = kEqSpectral q u := by
  have hcomp : (specPhiEq hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u) =
      (quadToEquitable q).mapMatrix
        ((specPhiQuad hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u)) := by
    rw [specPhiEq_def]; rfl
  rw [hcomp, specPhiQuad_mapMatrix_kSpectralGen hq hqd, quadToEquitable_mapMatrix_kQuadSpectral]

/-- `kQuadSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kQuadSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q))
      (kQuadSpectral q u) (kQuadSpectral q v) := by
  rw [← specPhiQuad_mapMatrix_kSpectralGen hq hqd, ← specPhiQuad_mapMatrix_kSpectralGen hq hqd]
  exact algHom_map_isFreidelMailletPair (specPhiQuad hq hqd)
    (isFreidelMailletPair_kSpectralGen hq hqd hu hv)

/-- `kEqSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kEqSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q))
      (kEqSpectral q u) (kEqSpectral q v) := by
  rw [← specPhiEq_mapMatrix_kSpectralGen hq hqd, ← specPhiEq_mapMatrix_kSpectralGen hq hqd]
  exact algHom_map_isFreidelMailletPair (specPhiEq hq hqd)
    (isFreidelMailletPair_kSpectralGen hq hqd hu hv)

/-- Second Chevalley spectral $K$-operator in $M_2(U_q(\mathfrak{sl}_2))$ corresponding to the
specialization at $(k_+, k_-, \bar{\epsilon}_+, \bar{\epsilon}_-) = (1, 1, 0, 0)$. -/
def kChevPrimeSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • chevE q
    | 0, 1 => -(q - q⁻¹)⁻¹ • chevK q + (q * u ^ 2 / (q - q⁻¹)) • 1
    | 1, 0 => -(q - q⁻¹)⁻¹ • chevKInv q + (q * u ^ 2 / (q - q⁻¹)) • 1
    | 1, 1 => (u * q) • chevF q

/-- Definitional unfolding of `kChevPrimeSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kChevPrimeSpectral_def (q u : 𝕜) :
    kChevPrimeSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • chevE q
      | 0, 1 => -(q - q⁻¹)⁻¹ • chevK q + (q * u ^ 2 / (q - q⁻¹)) • 1
      | 1, 0 => -(q - q⁻¹)⁻¹ • chevKInv q + (q * u ^ 2 / (q - q⁻¹)) • 1
      | 1, 1 => (u * q) • chevF q := by rfl

/-- The `(0, 0)` entry of `kChevPrimeSpectral`. -/
@[simp] theorem kChevPrimeSpectral_00 (q u : 𝕜) :
    kChevPrimeSpectral q u 0 0 = (u * q) • chevE q := by rfl

/-- The `(0, 1)` entry of `kChevPrimeSpectral`. -/
@[simp] theorem kChevPrimeSpectral_01 (q u : 𝕜) :
    kChevPrimeSpectral q u 0 1 = -(q - q⁻¹)⁻¹ • chevK q + (q * u ^ 2 / (q - q⁻¹)) • 1 := by rfl

/-- The `(1, 0)` entry of `kChevPrimeSpectral`. -/
@[simp] theorem kChevPrimeSpectral_10 (q u : 𝕜) :
    kChevPrimeSpectral q u 1 0 = -(q - q⁻¹)⁻¹ • chevKInv q + (q * u ^ 2 / (q - q⁻¹)) • 1 := by
  rfl

/-- The `(1, 1)` entry of `kChevPrimeSpectral`. -/
@[simp] theorem kChevPrimeSpectral_11 (q u : 𝕜) :
    kChevPrimeSpectral q u 1 1 = (u * q) • chevF q := by rfl

/-- Image of `kSpectralGen` under `specPhiChevPrime` equals `kChevPrimeSpectral` when `q ≠ 0`. -/
theorem specPhiChevPrime_mapMatrix_kSpectralGen {q : 𝕜} (hq : q ≠ 0) (u : 𝕜) :
    (specPhiChevPrime hq).mapMatrix (kSpectralGen q 1 1 0 0 u) = kChevPrimeSpectral q u := by
  rw [mapMatrix_kSpectralGen]
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp

/-- `kChevPrimeSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kChevPrimeSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q))
      (kChevPrimeSpectral q u) (kChevPrimeSpectral q v) := by
  rw [← specPhiChevPrime_mapMatrix_kSpectralGen hq, ← specPhiChevPrime_mapMatrix_kSpectralGen hq]
  exact algHom_map_isFreidelMailletPair (specPhiChevPrime hq)
    (isFreidelMailletPair_kSpectralGen hq hqd hu hv)

/-- Cyclically rotated quadratic spectral $K$-operator in `UqSl2Quad 𝕜 q`. -/
def kQuadBorelXSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • quadY q - u⁻¹ • 1
    | 0, 1 => q⁻¹ • (quadZ q * quadY q - 1)
    | 1, 0 => (q * u ^ 2) • 1 - quadX q
    | 1, 1 => (u * q) • quadZ q - u⁻¹ • 1

/-- Definitional unfolding of `kQuadBorelXSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kQuadBorelXSpectral_def (q u : 𝕜) :
    kQuadBorelXSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • quadY q - u⁻¹ • 1
      | 0, 1 => q⁻¹ • (quadZ q * quadY q - 1)
      | 1, 0 => (q * u ^ 2) • 1 - quadX q
      | 1, 1 => (u * q) • quadZ q - u⁻¹ • 1 := by rfl

/-- The `(0, 0)` entry of `kQuadBorelXSpectral`. -/
@[simp] theorem kQuadBorelXSpectral_00 (q u : 𝕜) :
    kQuadBorelXSpectral q u 0 0 = (u * q) • quadY q - u⁻¹ • 1 := by rfl

/-- The `(0, 1)` entry of `kQuadBorelXSpectral`. -/
@[simp] theorem kQuadBorelXSpectral_01 (q u : 𝕜) :
    kQuadBorelXSpectral q u 0 1 = q⁻¹ • (quadZ q * quadY q - 1) := by rfl

/-- The `(1, 0)` entry of `kQuadBorelXSpectral`. -/
@[simp] theorem kQuadBorelXSpectral_10 (q u : 𝕜) :
    kQuadBorelXSpectral q u 1 0 = (q * u ^ 2) • 1 - quadX q := by rfl

/-- The `(1, 1)` entry of `kQuadBorelXSpectral`. -/
@[simp] theorem kQuadBorelXSpectral_11 (q u : 𝕜) :
    kQuadBorelXSpectral q u 1 1 = (u * q) • quadZ q - u⁻¹ • 1 := by rfl

/-- Cyclically rotated equitable spectral $K$-operator
$\mathcal{K}_{\mathcal{B}X}(u) \in M_2(U_q(\mathfrak{sl}_2))$. -/
def kBorelXSpectral (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • eqY q - u⁻¹ • 1
    | 0, 1 => q⁻¹ • (eqZ q * eqY q - 1)
    | 1, 0 => (q * u ^ 2) • 1 - eqX q
    | 1, 1 => (u * q) • eqZ q - u⁻¹ • 1

/-- Definitional unfolding of `kBorelXSpectral` as an explicit $2 \times 2$ matrix. -/
theorem kBorelXSpectral_def (q u : 𝕜) :
    kBorelXSpectral q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • eqY q - u⁻¹ • 1
      | 0, 1 => q⁻¹ • (eqZ q * eqY q - 1)
      | 1, 0 => (q * u ^ 2) • 1 - eqX q
      | 1, 1 => (u * q) • eqZ q - u⁻¹ • 1 := by rfl

/-- The `(0, 0)` entry of `kBorelXSpectral`. -/
@[simp] theorem kBorelXSpectral_00 (q u : 𝕜) :
    kBorelXSpectral q u 0 0 = (u * q) • eqY q - u⁻¹ • 1 := by rfl

/-- The `(0, 1)` entry of `kBorelXSpectral`. -/
@[simp] theorem kBorelXSpectral_01 (q u : 𝕜) :
    kBorelXSpectral q u 0 1 = q⁻¹ • (eqZ q * eqY q - 1) := by rfl

/-- The `(1, 0)` entry of `kBorelXSpectral`. -/
@[simp] theorem kBorelXSpectral_10 (q u : 𝕜) :
    kBorelXSpectral q u 1 0 = (q * u ^ 2) • 1 - eqX q := by rfl

/-- The `(1, 1)` entry of `kBorelXSpectral`. -/
@[simp] theorem kBorelXSpectral_11 (q u : 𝕜) :
    kBorelXSpectral q u 1 1 = (u * q) • eqZ q - u⁻¹ • 1 := by rfl

/-- Applying the cyclic rotation `quadRotate` to `kQuadSpectral` yields `kQuadBorelXSpectral`. -/
theorem quadRotate_mapMatrix_kQuadSpectral (q u : 𝕜) :
    (quadRotate q).toAlgHom.mapMatrix (kQuadSpectral q u) = kQuadBorelXSpectral q u := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp

/-- Mapping `kQuadBorelXSpectral` along `quadToEquitable` yields `kBorelXSpectral`. -/
theorem quadToEquitable_mapMatrix_kQuadBorelXSpectral (q u : 𝕜) :
    (quadToEquitable q).mapMatrix (kQuadBorelXSpectral q u) = kBorelXSpectral q u := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp

/-- Image of `kSpectralGen` under `specPhiEqRot` equals `kBorelXSpectral` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
theorem specPhiEqRot_mapMatrix_kSpectralGen {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (specPhiEqRot hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u) =
      kBorelXSpectral q u := by
  have hcomp : (specPhiEqRot hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u) =
      (quadToEquitable q).mapMatrix
        ((quadRotate q).toAlgHom.mapMatrix
          ((specPhiQuad hq hqd).mapMatrix (kSpectralGen q 0 (q - q⁻¹) 1 1 u))) := by
    rw [specPhiEqRot_def]; rfl
  rw [hcomp, specPhiQuad_mapMatrix_kSpectralGen hq hqd, quadRotate_mapMatrix_kQuadSpectral,
    quadToEquitable_mapMatrix_kQuadBorelXSpectral]

/-- `kQuadBorelXSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kQuadBorelXSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q))
      (kQuadBorelXSpectral q u) (kQuadBorelXSpectral q v) := by
  rw [← quadRotate_mapMatrix_kQuadSpectral, ← quadRotate_mapMatrix_kQuadSpectral]
  exact algHom_map_isFreidelMailletPair (quadRotate q).toAlgHom
    (isFreidelMailletPair_kQuadSpectral hq hqd hu hv)

/-- `kBorelXSpectral` satisfies the spectral Freidel--Maillet equation for all `u, v ≠ 0` when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kBorelXSpectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q))
      (kBorelXSpectral q u) (kBorelXSpectral q v) := by
  rw [← specPhiEqRot_mapMatrix_kSpectralGen hq hqd, ← specPhiEqRot_mapMatrix_kSpectralGen hq hqd]
  exact algHom_map_isFreidelMailletPair (specPhiEqRot hq hqd)
    (isFreidelMailletPair_kSpectralGen hq hqd hu hv)

end SpecializedSpectralKOperators

/-! ### 2. Laurent-polynomial tensor realization -/

section LaurentRealization

variable {𝕜 : Type*} [Field 𝕜]

/-- Evaluation `𝕜`-algebra homomorphism `𝕜[T;T⁻¹] →ₐ[𝕜] 𝕜` sending `T n` to `(u : 𝕜) ^ n` for a
unit `u : 𝕜ˣ`. -/
noncomputable def evalLaurentAlgHom (u : 𝕜ˣ) : LaurentPolynomial 𝕜 →ₐ[𝕜] 𝕜 :=
  { LaurentPolynomial.eval₂ (RingHom.id 𝕜) u with
    commutes' := fun r ↦ by
      rw [← LaurentPolynomial.C_eq_algebraMap]
      exact LaurentPolynomial.eval₂_C (RingHom.id 𝕜) u r }

/-- Evaluation of `evalLaurentAlgHom u` on `LaurentPolynomial.T n`. -/
@[simp] theorem evalLaurentAlgHom_T (u : 𝕜ˣ) (n : ℤ) :
    evalLaurentAlgHom u (LaurentPolynomial.T n) = (u : 𝕜) ^ n := by
  change LaurentPolynomial.eval₂ (RingHom.id 𝕜) u (LaurentPolynomial.T n) = (u : 𝕜) ^ n
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

/-- Evaluation of `evalLaurentAlgHom u` on constant Laurent polynomials `LaurentPolynomial.C c`.
-/
@[simp] theorem evalLaurentAlgHom_C (u : 𝕜ˣ) (c : 𝕜) :
    evalLaurentAlgHom u (LaurentPolynomial.C c) = c :=
  LaurentPolynomial.eval₂_C (RingHom.id 𝕜) u c

/-- Evaluation `𝕜`-algebra homomorphism `A ⊗[𝕜] 𝕜[T;T⁻¹] →ₐ[𝕜] A` evaluating the right
Laurent-polynomial tensor factor at a unit `u : 𝕜ˣ`. -/
noncomputable def evalLaurentRight {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜ˣ) :
    A ⊗[𝕜] LaurentPolynomial 𝕜 →ₐ[𝕜] A :=
  Algebra.TensorProduct.lift (AlgHom.id 𝕜 A) ((Algebra.ofId 𝕜 A).comp (evalLaurentAlgHom u))
    fun a p ↦ by
      simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_right (evalLaurentAlgHom u p) a

/-- Definitional unfolding of `evalLaurentRight` via `Algebra.TensorProduct.lift`. -/
theorem evalLaurentRight_def {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜ˣ) :
    evalLaurentRight (A := A) u =
      Algebra.TensorProduct.lift (AlgHom.id 𝕜 A) ((Algebra.ofId 𝕜 A).comp (evalLaurentAlgHom u))
        fun a p ↦ by
          simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
          exact Algebra.commute_algebraMap_right (evalLaurentAlgHom u p) a := by rfl

/-- Action of `evalLaurentRight u` on pure tensors `a ⊗ₜ f`. -/
@[simp] theorem evalLaurentRight_tmul {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜ˣ) (a : A)
    (f : LaurentPolynomial 𝕜) :
    evalLaurentRight u (a ⊗ₜ[𝕜] f) = evalLaurentAlgHom u f • a := by
  rw [evalLaurentRight_def, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, ← Algebra.commutes, Algebra.smul_def]

/-- Universal Chevalley spectral $K$-operator in
$M_2(U_q(\mathfrak{sl}_2) \otimes_{\mathbb{k}} \mathbb{k}[u, u^{-1}])$. -/
noncomputable def kChevLaurent (q : 𝕜) :
    Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q ⊗[𝕜] LaurentPolynomial 𝕜) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => chevK q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
    | 0, 1 => ((q - q⁻¹) • (chevF q * chevK q)) ⊗ₜ[𝕜] 1
    | 1, 0 => ((q - q⁻¹) • (chevKInv q * chevE q)) ⊗ₜ[𝕜] 1
    | 1, 1 => chevKInv q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)

/-- Definitional unfolding of `kChevLaurent`. -/
theorem kChevLaurent_def (q : 𝕜) :
    kChevLaurent q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => chevK q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
      | 0, 1 => ((q - q⁻¹) • (chevF q * chevK q)) ⊗ₜ[𝕜] 1
      | 1, 0 => ((q - q⁻¹) • (chevKInv q * chevE q)) ⊗ₜ[𝕜] 1
      | 1, 1 => chevKInv q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 0)` entry of `kChevLaurent`. -/
@[simp] theorem kChevLaurent_00 (q : 𝕜) :
    kChevLaurent q 0 0 = chevK q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 1)` entry of `kChevLaurent`. -/
@[simp] theorem kChevLaurent_01 (q : 𝕜) :
    kChevLaurent q 0 1 = ((q - q⁻¹) • (chevF q * chevK q)) ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 0)` entry of `kChevLaurent`. -/
@[simp] theorem kChevLaurent_10 (q : 𝕜) :
    kChevLaurent q 1 0 = ((q - q⁻¹) • (chevKInv q * chevE q)) ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 1)` entry of `kChevLaurent`. -/
@[simp] theorem kChevLaurent_11 (q : 𝕜) :
    kChevLaurent q 1 1 = chevKInv q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- Universal equitable spectral $K$-operator in
$M_2(U_q(\mathfrak{sl}_2) \otimes_{\mathbb{k}} \mathbb{k}[u, u^{-1}])$. -/
noncomputable def kEqLaurent (q : 𝕜) :
    Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q ⊗[𝕜] LaurentPolynomial 𝕜) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqX q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
    | 0, 1 => (q⁻¹ • (eqY q * eqX q - 1)) ⊗ₜ[𝕜] 1
    | 1, 0 => 1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqZ q ⊗ₜ[𝕜] 1
    | 1, 1 => eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)

/-- Definitional unfolding of `kEqLaurent`. -/
theorem kEqLaurent_def (q : 𝕜) :
    kEqLaurent q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => eqX q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
      | 0, 1 => (q⁻¹ • (eqY q * eqX q - 1)) ⊗ₜ[𝕜] 1
      | 1, 0 => 1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqZ q ⊗ₜ[𝕜] 1
      | 1, 1 => eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 0)` entry of `kEqLaurent`. -/
@[simp] theorem kEqLaurent_00 (q : 𝕜) :
    kEqLaurent q 0 0 = eqX q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 1)` entry of `kEqLaurent`. -/
@[simp] theorem kEqLaurent_01 (q : 𝕜) :
    kEqLaurent q 0 1 = (q⁻¹ • (eqY q * eqX q - 1)) ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 0)` entry of `kEqLaurent`. -/
@[simp] theorem kEqLaurent_10 (q : 𝕜) :
    kEqLaurent q 1 0 =
      1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqZ q ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 1)` entry of `kEqLaurent`. -/
@[simp] theorem kEqLaurent_11 (q : 𝕜) :
    kEqLaurent q 1 1 = eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- Universal cyclically rotated equitable spectral $K$-operator in
$M_2(U_q(\mathfrak{sl}_2) \otimes_{\mathbb{k}} \mathbb{k}[u, u^{-1}])$. -/
noncomputable def kBorelXLaurent (q : 𝕜) :
    Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q ⊗[𝕜] LaurentPolynomial 𝕜) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
    | 0, 1 => (q⁻¹ • (eqZ q * eqY q - 1)) ⊗ₜ[𝕜] 1
    | 1, 0 => 1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqX q ⊗ₜ[𝕜] 1
    | 1, 1 => eqZ q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
        1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)

/-- Definitional unfolding of `kBorelXLaurent`. -/
theorem kBorelXLaurent_def (q : 𝕜) :
    kBorelXLaurent q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1)
      | 0, 1 => (q⁻¹ • (eqZ q * eqY q - 1)) ⊗ₜ[𝕜] 1
      | 1, 0 => 1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqX q ⊗ₜ[𝕜] 1
      | 1, 1 => eqZ q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
          1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 0)` entry of `kBorelXLaurent`. -/
@[simp] theorem kBorelXLaurent_00 (q : 𝕜) :
    kBorelXLaurent q 0 0 = eqY q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- The `(0, 1)` entry of `kBorelXLaurent`. -/
@[simp] theorem kBorelXLaurent_01 (q : 𝕜) :
    kBorelXLaurent q 0 1 = (q⁻¹ • (eqZ q * eqY q - 1)) ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 0)` entry of `kBorelXLaurent`. -/
@[simp] theorem kBorelXLaurent_10 (q : 𝕜) :
    kBorelXLaurent q 1 0 =
      1 ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 2) - eqX q ⊗ₜ[𝕜] 1 := by rfl

/-- The `(1, 1)` entry of `kBorelXLaurent`. -/
@[simp] theorem kBorelXLaurent_11 (q : 𝕜) :
    kBorelXLaurent q 1 1 = eqZ q ⊗ₜ[𝕜] (LaurentPolynomial.C q * LaurentPolynomial.T 1) -
      1 ⊗ₜ[𝕜] LaurentPolynomial.T (-1) := by rfl

/-- Evaluating `kChevLaurent` at any unit `u : 𝕜ˣ` recovers `kChevSpectral q (u : 𝕜)`. -/
theorem evalLaurentRight_mapMatrix_kChevLaurent (q : 𝕜) (u : 𝕜ˣ) :
    (evalLaurentRight u).mapMatrix (kChevLaurent q) = kChevSpectral q (u : 𝕜) := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp [mul_comm q (u : 𝕜)]

/-- Evaluating `kEqLaurent` at any unit `u : 𝕜ˣ` recovers `kEqSpectral q (u : 𝕜)`. -/
theorem evalLaurentRight_mapMatrix_kEqLaurent (q : 𝕜) (u : 𝕜ˣ) :
    (evalLaurentRight u).mapMatrix (kEqLaurent q) = kEqSpectral q (u : 𝕜) := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp [mul_comm q (u : 𝕜)]

/-- Evaluating `kBorelXLaurent` at any unit `u : 𝕜ˣ` recovers `kBorelXSpectral q (u : 𝕜)`. -/
theorem evalLaurentRight_mapMatrix_kBorelXLaurent (q : 𝕜) (u : 𝕜ˣ) :
    (evalLaurentRight u).mapMatrix (kBorelXLaurent q) = kBorelXSpectral q (u : 𝕜) := by
  ext i j; rcases fin2_cases_spec i with rfl | rfl <;>
    rcases fin2_cases_spec j with rfl | rfl <;> simp [mul_comm q (u : 𝕜)]

end LaurentRealization

/-! ### 3. Spectral Sklyanin dressing, compiled discrepancy, and exact repairs -/

section SpectralSklyaninDressing

variable {𝕜 : Type*} [Field 𝕜]

private lemma swapLeg_rZero (q : 𝕜) : swapLeg (rZero q) = rZero q := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
    rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;> simp

private lemma rZero_comm_leg_of_diag {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    {D : Matrix (Fin 2) (Fin 2) A} (h01 : D 0 1 = 0) (h10 : D 1 0 = 0) :
    (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 D =
        leg1 D * (algebraMap 𝕜 A).mapMatrix (rZero q) ∧
      (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 D =
        leg2 D * (algebraMap 𝕜 A).mapMatrix (rZero q) := by
  refine ⟨?_, ?_⟩ <;> ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply] <;>
    rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
    rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
    simp [h01, h10, Algebra.commutes]

/-- Abstract spectral Sklyanin dressing theorem: if `K0` is a scalar spectral Freidel--Maillet
solution, `L` satisfies the spectral RTT relation, and `L0` is a diagonal Lax family satisfying
both the spectral RTT relation and the $R^{(0)}$ exchange relation with `L`, then the dressed
family `u ↦ L0 u * (algebraMap 𝕜 A).mapMatrix (K0 u) * L u` satisfies the spectral
Freidel--Maillet equation. -/
theorem isFreidelMailletPair_spectral_dress_of_diag {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q u v : 𝕜} {K0 : 𝕜 → Matrix (Fin 2) (Fin 2) 𝕜} {L0 L : 𝕜 → Matrix (Fin 2) (Fin 2) A}
    (hdiag : ∀ w, L0 w 0 1 = 0 ∧ L0 w 1 0 = 0)
    (hK0 : IsFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q) (K0 u) (K0 v))
    (hL : IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v))) (L u) (L v))
    (hL0 : IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v))) (L0 u) (L0 v))
    (hcross_uv : (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 (L0 u) * leg2 (L v) =
      leg2 (L v) * leg1 (L0 u) * (algebraMap 𝕜 A).mapMatrix (rZero q))
    (hcross_vu : (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 (L0 v) * leg2 (L u) =
      leg2 (L u) * leg1 (L0 v) * (algebraMap 𝕜 A).mapMatrix (rZero q)) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 A).mapMatrix (rZero q))
      (L0 u * (algebraMap 𝕜 A).mapMatrix (K0 u) * L u)
      (L0 v * (algebraMap 𝕜 A).mapMatrix (K0 v) * L v) := by
  let R0A := (algebraMap 𝕜 A).mapMatrix (rZero q)
  have hcu := rZero_comm_leg_of_diag q (hdiag u).1 (hdiag u).2
  have hcv := rZero_comm_leg_of_diag q (hdiag v).1 (hdiag v).2
  have h01 : leg1 (L0 u) * R0A * leg2 (L v) = leg2 (L v) * R0A * leg1 (L0 u) := by
    calc leg1 (L0 u) * R0A * leg2 (L v) = R0A * leg1 (L0 u) * leg2 (L v) := by rw [hcu.1]
      _ = leg2 (L v) * (leg1 (L0 u) * R0A) := by
          simpa only [R0A, Matrix.mul_assoc] using hcross_uv
      _ = leg2 (L v) * R0A * leg1 (L0 u) := by rw [← hcu.1, Matrix.mul_assoc]
  have hswapR0 : swapLeg R0A = R0A := by
    change swapLeg ((rZero q).map (algebraMap 𝕜 A)) = (rZero q).map (algebraMap 𝕜 A)
    rw [swapLeg_map, swapLeg_rZero]
  have hswap_vu : R0A * leg2 (L0 v) * leg1 (L u) = leg1 (L u) * leg2 (L0 v) * R0A := by
    simpa only [R0A, swapLeg_mul, swapLeg_leg1, swapLeg_leg2, hswapR0] using
      congrArg swapLeg hcross_vu
  have h10 : leg1 (L u) * R0A * leg2 (L0 v) = leg2 (L0 v) * R0A * leg1 (L u) := by
    calc leg1 (L u) * R0A * leg2 (L0 v) = leg1 (L u) * (leg2 (L0 v) * R0A) := by
          rw [Matrix.mul_assoc, hcv.2]
      _ = (R0A * leg2 (L0 v)) * leg1 (L u) := by
          simpa only [Matrix.mul_assoc] using hswap_vu.symm
      _ = leg2 (L0 v) * R0A * leg1 (L u) := by rw [hcv.2]
  have hsc : ∀ (S : Matrix (Fin 2) (Fin 2) 𝕜) (M : Matrix (Fin 2) (Fin 2) A),
      leg1 ((algebraMap 𝕜 A).mapMatrix S) * leg2 M =
        leg2 M * leg1 ((algebraMap 𝕜 A).mapMatrix S) ∧
      leg1 M * leg2 ((algebraMap 𝕜 A).mapMatrix S) =
        leg2 ((algebraMap 𝕜 A).mapMatrix S) * leg1 M := fun S M ↦
    ⟨leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun a b c d ↦ Algebra.commutes (S a b) (M c d),
     leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun a b c d ↦ (Algebra.commutes (S c d) (M a b)).symm⟩
  exact (hK0.map (algebraMap 𝕜 A)).dress hL hL0 h01 h10
    ⟨(hsc (K0 u) (L0 v)).1, (hsc (K0 u) (L v)).1, (hsc (K0 v) (L0 u)).2, (hsc (K0 v) (L u)).2⟩

/-- For any scalar `α : 𝕜`, the lower-triangular spectral matrix `triLowerMat u⁻¹ α u⁻¹` solves
the spectral Freidel--Maillet equation whenever `q ≠ 0`, `u ≠ 0`, and `v ≠ 0`. -/
theorem isFreidelMailletPair_triLowerSpectral {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (α : 𝕜) :
    IsFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (triLowerMat u⁻¹ α u⁻¹) (triLowerMat v⁻¹ α v⁻¹) := by
  rw [isFreidelMailletPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    rMatrixSpectral_apply, rZero_apply]
  rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
    rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
    simp only [Fin.isValue, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, triLowerMat_00, triLowerMat_01, triLowerMat_10,
      triLowerMat_11, mul_zero, zero_mul, add_zero, zero_add] <;>
    field_simp [hq, hu, hv] <;> ring

/-- Diagonal spectral Lax operator
$\mathcal{L}_0(u) = \mathrm{diag}(u K^{1/2}, u K^{-1/2}) \in M_2(U'_q(\mathfrak{sl}_2))$. -/
def lZeroSpectralQuot (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  Matrix.diagonal ![u • quotMk q (k₁ q), u • quotMk q (k₂ q)]

/-- Definitional unfolding of `lZeroSpectralQuot`. -/
theorem lZeroSpectralQuot_def (q u : 𝕜) :
    lZeroSpectralQuot q u = Matrix.diagonal ![u • quotMk q (k₁ q), u • quotMk q (k₂ q)] := by rfl

/-- The `(0, 0)` entry of `lZeroSpectralQuot`. -/
@[simp] theorem lZeroSpectralQuot_00 (q u : 𝕜) :
    lZeroSpectralQuot q u 0 0 = u • quotMk q (k₁ q) := by rfl

/-- The `(0, 1)` entry of `lZeroSpectralQuot`. -/
@[simp] theorem lZeroSpectralQuot_01 (q u : 𝕜) :
    lZeroSpectralQuot q u 0 1 = 0 := by rfl

/-- The `(1, 0)` entry of `lZeroSpectralQuot`. -/
@[simp] theorem lZeroSpectralQuot_10 (q u : 𝕜) :
    lZeroSpectralQuot q u 1 0 = 0 := by rfl

/-- The `(1, 1)` entry of `lZeroSpectralQuot`. -/
@[simp] theorem lZeroSpectralQuot_11 (q u : 𝕜) :
    lZeroSpectralQuot q u 1 1 = u • quotMk q (k₂ q) := by rfl

/-- In `UqGl2Quot 𝕜 q`, the `(1, 1)` entry of `lZeroSpectralQuot` equals `u • quotMk q (k₁Inv q)`.
-/
theorem lZeroSpectralQuot_11_eq_k₁Inv (q u : 𝕜) :
    lZeroSpectralQuot q u 1 1 = u • quotMk q (k₁Inv q) := by
  rw [lZeroSpectralQuot_11, quotMk_k₂_eq_k₁Inv]

/-- Elementary scalar spectral $K$-matrix
$\mathcal{K}_0^{e \to c}(u) = \begin{pmatrix} u^{-1} & 0 \\ q^{-1} & u^{-1} \end{pmatrix}$. -/
def kZeroEqToChev (q u : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  triLowerMat u⁻¹ q⁻¹ u⁻¹

/-- Definitional unfolding of `kZeroEqToChev`. -/
theorem kZeroEqToChev_def (q u : 𝕜) : kZeroEqToChev q u = triLowerMat u⁻¹ q⁻¹ u⁻¹ := by rfl

/-- The `(0, 0)` entry of `kZeroEqToChev`. -/
@[simp] theorem kZeroEqToChev_00 (q u : 𝕜) : kZeroEqToChev q u 0 0 = u⁻¹ := by rfl

/-- The `(0, 1)` entry of `kZeroEqToChev`. -/
@[simp] theorem kZeroEqToChev_01 (q u : 𝕜) : kZeroEqToChev q u 0 1 = 0 := by rfl

/-- The `(1, 0)` entry of `kZeroEqToChev`. -/
@[simp] theorem kZeroEqToChev_10 (q u : 𝕜) : kZeroEqToChev q u 1 0 = q⁻¹ := by rfl

/-- The `(1, 1)` entry of `kZeroEqToChev`. -/
@[simp] theorem kZeroEqToChev_11 (q u : 𝕜) : kZeroEqToChev q u 1 1 = u⁻¹ := by rfl

/-- Dressed spectral $K$-operator
$\tilde{\mathcal{K}}(u) = \mathcal{L}_0(u) \mathcal{K}_0^{e \to c}(u) \mathcal{L}(u)$ in
`UqGl2Quot 𝕜 q`. -/
def kDressedSpectralQuot (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  lZeroSpectralQuot q u * (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (kZeroEqToChev q u) *
    laxQuot q u

/-- Definitional unfolding of `kDressedSpectralQuot`. -/
theorem kDressedSpectralQuot_def (q u : 𝕜) :
    kDressedSpectralQuot q u =
      lZeroSpectralQuot q u * (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (kZeroEqToChev q u) *
        laxQuot q u := by rfl

/-- `kZeroEqToChev` solves the spectral Freidel--Maillet equation whenever `q, u, v ≠ 0`. -/
theorem isFreidelMailletPair_kZeroEqToChev {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (kZeroEqToChev q u) (kZeroEqToChev q v) :=
  isFreidelMailletPair_triLowerSpectral hq hu hv q⁻¹

/-- `lZeroSpectralQuot` satisfies the spectral RTT exchange equation for all `q, u, v : 𝕜`. -/
theorem isRTTPair_lZeroSpectralQuot (q u v : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      (lZeroSpectralQuot q u) (lZeroSpectralQuot q v) := by
  have hk12 := uqGl2Quot_cartan_mul_inv q
  rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, rMatrixSpectral_apply]
  rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
    rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
    simp only [Fin.isValue, lZeroSpectralQuot_00, lZeroSpectralQuot_01, lZeroSpectralQuot_10,
      lZeroSpectralQuot_11_eq_k₁Inv, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false,
      false_and, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, mul_zero, zero_mul, add_zero,
      zero_add, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_smul_comm, smul_smul, hk12.1,
      hk12.2] <;>
    match_scalars <;> ring

private lemma rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_of_weights {q : 𝕜} (hq : q ≠ 0) (u : 𝕜)
    (L : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q))
    (h00_k1 : quotMk q (k₁ q) * L 0 0 = L 0 0 * quotMk q (k₁ q))
    (h00_k2 : quotMk q (k₁Inv q) * L 0 0 = L 0 0 * quotMk q (k₁Inv q))
    (h11_k1 : quotMk q (k₁ q) * L 1 1 = L 1 1 * quotMk q (k₁ q))
    (h11_k2 : quotMk q (k₁Inv q) * L 1 1 = L 1 1 * quotMk q (k₁Inv q))
    (h01_k1 : quotMk q (k₁ q) * L 0 1 = q⁻¹ • (L 0 1 * quotMk q (k₁ q)))
    (h01_k2 : quotMk q (k₁Inv q) * L 0 1 = q • (L 0 1 * quotMk q (k₁Inv q)))
    (h10_k1 : quotMk q (k₁ q) * L 1 0 = q • (L 1 0 * quotMk q (k₁ q)))
    (h10_k2 : quotMk q (k₁Inv q) * L 1 0 = q⁻¹ • (L 1 0 * quotMk q (k₁Inv q))) :
    (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) * leg1 (lZeroSpectralQuot q u) * leg2 L =
      leg2 L * leg1 (lZeroSpectralQuot q u) *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply]
  rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
    rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
    simp only [Fin.isValue, lZeroSpectralQuot_00, lZeroSpectralQuot_01, lZeroSpectralQuot_10,
      lZeroSpectralQuot_11, quotMk_k₂_eq_k₁Inv, Prod.mk.injEq, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, map_one, mul_zero, zero_mul, smul_zero,
      one_mul, mul_one, add_zero, zero_add, ← Algebra.commutes q⁻¹, ← Algebra.smul_def,
      smul_mul_assoc, mul_smul_comm, h00_k1, h00_k2, h11_k1, h11_k2, h01_k1, h01_k2, h10_k1,
      h10_k2, smul_smul] <;>
    match_scalars <;> field_simp [hq]

private lemma uqGl2Quot_cartan_step_relations {q : 𝕜} (hq : q ≠ 0) :
    let K := quotMk q (k₁ q); let KInv := quotMk q (k₁Inv q)
    let E := quotMk q (e q); let F := quotMk q (f q)
    K * (F * K) = q⁻¹ • ((F * K) * K) ∧ KInv * (F * K) = q • ((F * K) * KInv) ∧
      K * (KInv * E) = q • ((KInv * E) * K) ∧ KInv * (KInv * E) = q⁻¹ • ((KInv * E) * KInv) := by
  dsimp only; have hk12 := uqGl2Quot_cartan_mul_inv q
  have hk1f : quotMk q (k₁ q) * quotMk q (f q) = q⁻¹ • (quotMk q (f q) * quotMk q (k₁ q)) := by
    rw [← map_mul, k₁_mul_f, map_smul, map_mul]
  have hk2f :
      quotMk q (k₁Inv q) * quotMk q (f q) = q • (quotMk q (f q) * quotMk q (k₁Inv q)) := by
    rw [← quotMk_k₂_eq_k₁Inv, ← map_mul, k₂_mul_f, map_smul, map_mul]
  have hek1 : quotMk q (e q) * quotMk q (k₁ q) = q⁻¹ • (quotMk q (k₁ q) * quotMk q (e q)) := by
    rw [← map_mul, e_mul_k₁, map_smul, map_mul]
  have hk2e :
      quotMk q (k₁Inv q) * quotMk q (e q) = q⁻¹ • (quotMk q (e q) * quotMk q (k₁Inv q)) := by
    rw [← quotMk_k₂_eq_k₁Inv, ← map_mul, k₂_mul_e, map_smul, map_mul]
  refine ⟨by rw [← mul_assoc, hk1f, smul_mul_assoc], ?_, ?_, ?_⟩
  · rw [← mul_assoc, hk2f, smul_mul_assoc, mul_assoc (quotMk q (f q)), hk12.2, mul_one,
      mul_assoc (quotMk q (f q)), hk12.1, mul_one]
  · rw [← mul_assoc, hk12.1, one_mul, mul_assoc (quotMk q (k₁Inv q)), hek1, mul_smul_comm,
      ← mul_assoc, hk12.2, one_mul, smul_smul, mul_inv_cancel₀ hq, one_smul]
  · calc quotMk q (k₁Inv q) * (quotMk q (k₁Inv q) * quotMk q (e q))
        = quotMk q (k₁Inv q) * (q⁻¹ • (quotMk q (e q) * quotMk q (k₁Inv q))) := by rw [hk2e]
      _ = q⁻¹ • ((quotMk q (k₁Inv q) * quotMk q (e q)) * quotMk q (k₁Inv q)) := by
          rw [mul_smul_comm, mul_assoc]

/-- Mixed $R^{(0)}$ exchange relation between `lZeroSpectralQuot` and `laxQuot` when `q ≠ 0`. -/
theorem rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxQuot {q : 𝕜} (hq : q ≠ 0) (u v : 𝕜) :
    (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) * leg1 (lZeroSpectralQuot q u) *
        leg2 (laxQuot q v) =
      leg2 (laxQuot q v) * leg1 (lZeroSpectralQuot q u) *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) := by
  have hk12 := uqGl2Quot_cartan_mul_inv q
  have hstep := uqGl2Quot_cartan_step_relations hq
  have hcomm1 : quotMk q (k₁ q) * quotMk q (k₁Inv q) = quotMk q (k₁Inv q) * quotMk q (k₁ q) :=
    hk12.1.trans hk12.2.symm
  refine rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_of_weights hq u (laxQuot q v)
    (by simp only [laxQuot_00, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hcomm1])
    (by simp only [laxQuot_00, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hcomm1])
    (by simp only [laxQuot_11, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hcomm1])
    (by simp only [laxQuot_11, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hcomm1])
    (by rw [laxQuot_01, mul_smul_comm, hstep.1, smul_mul_assoc, smul_comm])
    (by rw [laxQuot_01, mul_smul_comm, hstep.2.1, smul_mul_assoc, smul_comm])
    (by rw [laxQuot_10, mul_smul_comm, hstep.2.2.1, smul_mul_assoc, smul_comm])
    (by rw [laxQuot_10, mul_smul_comm, hstep.2.2.2, smul_mul_assoc, smul_comm])

/-- The dressed spectral $K$-operator `kDressedSpectralQuot` satisfies the spectral
Freidel--Maillet equation whenever `q, u, v ≠ 0`. -/
theorem isFreidelMailletPair_kDressedSpectralQuot {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q))
      (kDressedSpectralQuot q u) (kDressedSpectralQuot q v) :=
  isFreidelMailletPair_spectral_dress_of_diag
    (L0 := lZeroSpectralQuot q) (K0 := kZeroEqToChev q) (L := laxQuot q)
    (fun w ↦ ⟨lZeroSpectralQuot_01 q w, lZeroSpectralQuot_10 q w⟩)
    (isFreidelMailletPair_kZeroEqToChev hq hu hv) (isRTTPair_laxQuot hq hu hv)
    (isRTTPair_lZeroSpectralQuot q u v)
    (rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxQuot hq u v)
    (rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxQuot hq v u)

/-- Composite embedding of `Equitable 𝕜 q` into `UqGl2Quot 𝕜 q` via `equitableEquivChevalley` and
`chevalleyToUqGl2Quot`. -/
noncomputable def equitableToUqGl2Quot {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Equitable 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q :=
  (chevalleyToUqGl2Quot q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q).comp
    (equitableEquivChevalley hq hqd).toAlgHom

/-- Definitional unfolding of `equitableToUqGl2Quot`. -/
theorem equitableToUqGl2Quot_def {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableToUqGl2Quot hq hqd =
      (chevalleyToUqGl2Quot q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2Quot 𝕜 q).comp
        (equitableEquivChevalley hq hqd).toAlgHom := by rfl

/-- Image of `eqX` under `equitableToUqGl2Quot`. -/
@[simp] theorem equitableToUqGl2Quot_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableToUqGl2Quot hq hqd (eqX q) = chevalleyToUqGl2Quot q (chevK q) := by
  simp [equitableToUqGl2Quot_def]

/-- Image of `eqXInv` under `equitableToUqGl2Quot`. -/
@[simp] theorem equitableToUqGl2Quot_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableToUqGl2Quot hq hqd (eqXInv q) = chevalleyToUqGl2Quot q (chevKInv q) := by
  simp [equitableToUqGl2Quot_def]

/-- Image of `eqY` under `equitableToUqGl2Quot`. -/
@[simp] theorem equitableToUqGl2Quot_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableToUqGl2Quot hq hqd (eqY q) =
      chevalleyToUqGl2Quot q (chevKInv q + (q - q⁻¹) • chevF q) := by
  rw [equitableToUqGl2Quot_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    equitableEquivChevalley_y]; rfl

/-- Image of `eqZ` under `equitableToUqGl2Quot`. -/
@[simp] theorem equitableToUqGl2Quot_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableToUqGl2Quot hq hqd (eqZ q) =
      chevalleyToUqGl2Quot q (chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q)) := by
  rw [equitableToUqGl2Quot_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    equitableEquivChevalley_z]; rfl

private lemma lZeroSpectralQuot_mul_triLowerMat {q u : 𝕜} (hu : u ≠ 0) (α : 𝕜) :
    lZeroSpectralQuot q u *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (triLowerMat u⁻¹ α u⁻¹) =
      triLowerMat (quotMk q (k₁ q)) ((u * α) • quotMk q (k₁Inv q))
        (quotMk q (k₁Inv q)) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply]
  rcases fin2_cases_spec i with rfl | rfl <;> rcases fin2_cases_spec j with rfl | rfl <;>
    simp [quotMk_k₂_eq_k₁Inv, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ hu]

/-- Explicit $2 \times 2$ entries of `kDressedSpectralQuot q u` in terms of the embedded Chevalley
generators when `q ≠ 0` and `u ≠ 0`. -/
theorem kDressedSpectralQuot_entries {q u : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) :
    kDressedSpectralQuot q u 0 0 =
        u • chevalleyToUqGl2Quot q (chevK q) - u⁻¹ • 1 ∧
      kDressedSpectralQuot q u 0 1 =
        (q⁻¹ * (q - q⁻¹)) • chevalleyToUqGl2Quot q (chevF q * chevK q) ∧
      kDressedSpectralQuot q u 1 0 =
        (u ^ 2 * q⁻¹) • 1 - q⁻¹ • chevalleyToUqGl2Quot q (chevKInv q) +
          (q - q⁻¹) • chevalleyToUqGl2Quot q (chevKInv q * chevE q) ∧
      kDressedSpectralQuot q u 1 1 =
        u • chevalleyToUqGl2Quot q (chevKInv q + (q - q⁻¹) • chevF q) - u⁻¹ • 1 := by
  have hk12 := uqGl2Quot_cartan_mul_inv q
  have hstep := uqGl2Quot_cartan_step_relations hq
  have hleft : kDressedSpectralQuot q u =
      triLowerMat (quotMk q (k₁ q)) ((u * q⁻¹) • quotMk q (k₁Inv q))
        (quotMk q (k₁Inv q)) * laxQuot q u := by
    rw [kDressedSpectralQuot_def, kZeroEqToChev_def, lZeroSpectralQuot_mul_triLowerMat hu q⁻¹]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hleft, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, laxQuot_00, zero_mul, add_zero,
      mul_sub, mul_smul_comm, hk12.1, chevalleyToUqGl2Quot_k, sq]
  · rw [hleft, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, laxQuot_01, zero_mul, add_zero,
      mul_smul_comm, hstep.1, smul_smul, mul_comm (q - q⁻¹) q⁻¹, map_mul,
      chevalleyToUqGl2Quot_f, chevalleyToUqGl2Quot_k, sq, mul_assoc]
  · rw [hleft, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, laxQuot_00, laxQuot_10,
      smul_mul_assoc, mul_sub, mul_smul_comm, smul_smul, hk12.2, map_mul,
      chevalleyToUqGl2Quot_kInv, chevalleyToUqGl2Quot_e, sq, ← mul_assoc, inv_mul_cancel₀ hu,
      one_mul]
  · rw [hleft, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, laxQuot_01, laxQuot_11,
      smul_mul_assoc, mul_smul_comm, hstep.2.1, mul_assoc (quotMk q (f q)), hk12.1, mul_one,
      mul_sub, hk12.2, smul_smul, map_add, map_smul, chevalleyToUqGl2Quot_kInv,
      chevalleyToUqGl2Quot_f, sq, smul_add]
    match_scalars
    · field_simp [hq]
    · rfl
    · rfl

/-- Explicit $2 \times 2$ entries of `(equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u)`
in terms of the embedded Chevalley generators. -/
theorem equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries {q : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) 0 0 =
        (u * q) • chevalleyToUqGl2Quot q (chevK q) - u⁻¹ • 1 ∧
      (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) 0 1 =
        (q⁻¹ * (q - q⁻¹)) • chevalleyToUqGl2Quot q (chevF q * chevK q) ∧
      (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) 1 0 =
        (q * u ^ 2) • 1 - chevalleyToUqGl2Quot q (chevKInv q) +
          (q * (q - q⁻¹)) • chevalleyToUqGl2Quot q (chevKInv q * chevE q) ∧
      (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) 1 1 =
        (u * q) • chevalleyToUqGl2Quot q (chevKInv q + (q - q⁻¹) • chevF q) - u⁻¹ • 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, kEqSpectral_01, map_smul, map_sub,
      map_mul, map_one, equitableToUqGl2Quot_y, equitableToUqGl2Quot_x]
    rw [← map_mul, ← map_one (chevalleyToUqGl2Quot q), ← map_sub, add_mul, chevKInv_mul_chevK,
      smul_mul_assoc, add_sub_cancel_left, map_smul, smul_smul, map_mul]
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, kEqSpectral_10, map_sub, map_smul,
      map_one, equitableToUqGl2Quot_z, sub_add]
  · simp

/-- Genuine-carrier disproof of the unshifted literal equality: for every field `𝕜` and scalars
`q, u : 𝕜` with `q ≠ 0`, `q ≠ 1`, `q - q⁻¹ ≠ 0`, and `u ≠ 0`, `kDressedSpectralQuot q u` does not
equal `(equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u)`. -/
theorem kDressedSpectralQuot_ne_mapMatrix_kEqSpectral {q u : 𝕜} (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    kDressedSpectralQuot q u ≠ (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [(kDressedSpectralQuot_entries hq hu).1,
    (equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries hq hqd u).1] at h00
  have hchev : chevalleyToUqGl2Quot q (u • chevK q - u⁻¹ • 1) =
      chevalleyToUqGl2Quot q ((u * q) • chevK q - u⁻¹ • 1) := by
    simpa only [map_sub, map_smul, map_one] using h00
  have hinj := chevalleyToUqGl2Quot_injective q hchev
  have hk : u • chevK q = (u * q) • chevK q := sub_left_inj.mp hinj
  have hrep := congrFun (congrFun (congrArg (chevalleyLadderRep hq hqd 1) hk) 0) 0
  simp only [map_smul, chevalleyLadderRep_one_k hq hqd, Matrix.smul_apply, Matrix.of_apply,
    and_self, ↓reduceIte, smul_eq_mul] at hrep
  exact hq1 (mul_left_cancel₀ (mul_ne_zero hu hq) (hrep.symm.trans (mul_one (u * q)).symm))

/-- First exact repair: when `s ^ 2 = q` (`q ≠ 0`, `q - q⁻¹ ≠ 0`, `u ≠ 0`), shifting the spectral
parameter `u ↦ u * s`, scaling by `s`, and conjugating by `diag(1, s)` transforms
`kDressedSpectralQuot` into `(equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u)`. -/
theorem mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot {q s u : 𝕜} (hs : s ^ 2 = q)
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) =
      s • ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (Matrix.diagonal ![1, s]) *
        kDressedSpectralQuot q (u * s) *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (Matrix.diagonal ![1, s⁻¹])) := by
  have hs0 : s ≠ 0 := fun h0 ↦ hq (by rw [← hs, h0, sq, zero_mul])
  have hus : u * s ≠ 0 := mul_ne_zero hu hs0
  have hd := kDressedSpectralQuot_entries hq hus
  have he := equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries hq hqd u
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.diagonal_apply]
  rcases fin2_cases_spec i with rfl | rfl <;> rcases fin2_cases_spec j with rfl | rfl
  · simp only [Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, zero_ne_one, one_ne_zero, map_one,
      map_zero, one_mul, zero_mul, mul_one, mul_zero, add_zero]
    rw [he.1, hd.1, smul_sub, smul_smul, smul_smul]
    match_scalars
    · rw [← hs]; ring
    · field_simp [hu, hs0]
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, zero_ne_one, map_one, map_zero, one_mul, zero_mul, mul_zero,
      add_zero, zero_add, ← Algebra.commutes s⁻¹, ← Algebra.smul_def, smul_smul]
    rw [he.2.1, hd.2.1, smul_smul]
    match_scalars; field_simp [hs0]
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, one_ne_zero, map_one, map_zero, zero_mul, mul_one, mul_zero,
      zero_add, add_zero, ← Algebra.smul_def, smul_smul]
    rw [he.2.2.1, hd.2.2.1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    match_scalars <;> rw [← hs] <;> field_simp [hs0]
  · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one,
      one_ne_zero, map_zero, zero_mul, mul_zero, zero_add, ← Algebra.commutes s⁻¹,
      ← Algebra.smul_def, smul_smul]
    rw [he.2.2.2, hd.2.2.2, smul_sub, smul_smul, smul_smul]
    match_scalars
    · rw [← hs]; field_simp [hs0]
    · field_simp [hu, hs0]

/-- Rational-in-$q$ asymmetric spectral Lax operator in `UqGl2Quot 𝕜 q`, defined over any field
`𝕜` without adjoining $q^{1/2}$. -/
def laxAsymQuot (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₂ q)
    | 0, 1 => (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q))
    | 1, 0 => (q * (q - q⁻¹)) • (quotMk q (k₂ q) * quotMk q (e q))
    | 1, 1 => (u * q) • quotMk q (k₂ q) - u⁻¹ • quotMk q (k₁ q)

/-- Definitional unfolding of `laxAsymQuot`. -/
theorem laxAsymQuot_def (q u : 𝕜) :
    laxAsymQuot q u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₂ q)
      | 0, 1 => (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q))
      | 1, 0 => (q * (q - q⁻¹)) • (quotMk q (k₂ q) * quotMk q (e q))
      | 1, 1 => (u * q) • quotMk q (k₂ q) - u⁻¹ • quotMk q (k₁ q) := by rfl

/-- The `(0, 0)` entry of `laxAsymQuot`. -/
@[simp] theorem laxAsymQuot_00 (q u : 𝕜) :
    laxAsymQuot q u 0 0 = (u * q) • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₂ q) := by rfl

/-- The `(0, 1)` entry of `laxAsymQuot`. -/
@[simp] theorem laxAsymQuot_01 (q u : 𝕜) :
    laxAsymQuot q u 0 1 = (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q)) := by rfl

/-- The `(1, 0)` entry of `laxAsymQuot`. -/
@[simp] theorem laxAsymQuot_10 (q u : 𝕜) :
    laxAsymQuot q u 1 0 = (q * (q - q⁻¹)) • (quotMk q (k₂ q) * quotMk q (e q)) := by rfl

/-- The `(1, 1)` entry of `laxAsymQuot`. -/
@[simp] theorem laxAsymQuot_11 (q u : 𝕜) :
    laxAsymQuot q u 1 1 = (u * q) • quotMk q (k₂ q) - u⁻¹ • quotMk q (k₁ q) := by rfl

/-- Unit-subdiagonal scalar spectral $K$-matrix
$\begin{pmatrix} u^{-1} & 0 \\ 1 & u^{-1} \end{pmatrix}$. -/
def kZeroUnit (u : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  triLowerMat u⁻¹ (1 : 𝕜) u⁻¹

/-- Definitional unfolding of `kZeroUnit`. -/
theorem kZeroUnit_def (u : 𝕜) : kZeroUnit u = triLowerMat u⁻¹ (1 : 𝕜) u⁻¹ := by rfl

/-- The `(0, 0)` entry of `kZeroUnit`. -/
@[simp] theorem kZeroUnit_00 (u : 𝕜) : kZeroUnit u 0 0 = u⁻¹ := by rfl

/-- The `(0, 1)` entry of `kZeroUnit`. -/
@[simp] theorem kZeroUnit_01 (u : 𝕜) : kZeroUnit u 0 1 = 0 := by rfl

/-- The `(1, 0)` entry of `kZeroUnit`. -/
@[simp] theorem kZeroUnit_10 (u : 𝕜) : kZeroUnit u 1 0 = 1 := by rfl

/-- The `(1, 1)` entry of `kZeroUnit`. -/
@[simp] theorem kZeroUnit_11 (u : 𝕜) : kZeroUnit u 1 1 = u⁻¹ := by rfl

/-- `kZeroUnit` solves the spectral Freidel--Maillet equation whenever `q, u, v ≠ 0`. -/
theorem isFreidelMailletPair_kZeroUnit {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q) (kZeroUnit u) (kZeroUnit v) :=
  isFreidelMailletPair_triLowerSpectral hq hu hv 1

private lemma rtt_entry_sum_eq {A : Type*} [Ring A] [Algebra 𝕜 A] (q w : 𝕜)
    (L L' : Matrix (Fin 2) (Fin 2) A) (i₁ i₂ j₁ j₂ : Fin 2) :
    (((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q w) * leg1 L * leg2 L') (i₁, i₂) (j₁, j₂) =
        ∑ a : Fin 2, ∑ b : Fin 2, rMatrixSpectral q w (i₁, i₂) (a, b) • (L a j₁ * L' b j₂)) ∧
      ((leg2 L' * leg1 L * (algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q w)) (i₁, i₂) (j₁, j₂) =
        ∑ a : Fin 2, ∑ b : Fin 2, rMatrixSpectral q w (a, b) (j₁, j₂) • (L' i₂ b * L i₁ a)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_leg2_apply, ← Algebra.smul_def]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [leg2_mul_leg1_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← Algebra.commutes,
      ← Algebra.smul_def]

private theorem isRTTPair_laxAsymGen_of_relations {A : Type*} [Ring A] [Algebra 𝕜 A] {q u v : 𝕜}
    (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) {ve vf vkHalf vkHalfInv : A}
    (hk1 : vkHalf * vkHalfInv = 1) (hk2 : vkHalfInv * vkHalf = 1)
    (hke : vkHalf * ve = q • (ve * vkHalf)) (hkf : vkHalf * vf = q⁻¹ • (vf * vkHalf))
    (hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vkHalf ^ 2 - vkHalfInv ^ 2)) :
    let L : 𝕜 → Matrix (Fin 2) (Fin 2) A := fun w ↦
      !![(w * q) • vkHalf - w⁻¹ • vkHalfInv, (q - q⁻¹) • (vf * vkHalf);
         (q * (q - q⁻¹)) • (vkHalfInv * ve), (w * q) • vkHalfInv - w⁻¹ • vkHalf]
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v))) (L u) (L v) := by
  intro L
  have hkhi_f : vkHalfInv * vf = q • (vf * vkHalfInv) := by
    calc vkHalfInv * vf = vkHalfInv * vf * (vkHalf * vkHalfInv) := by rw [hk1, mul_one]
      _ = q • (vkHalfInv * (vkHalf * vf) * vkHalfInv) := by
        rw [hkf, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hq, one_smul]
        simp only [mul_assoc]
      _ = q • (vf * vkHalfInv) := by rw [← mul_assoc vkHalfInv, hk2, one_mul]
  have he_kh : ve * vkHalf = q⁻¹ • (vkHalf * ve) := by
    rw [hke, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have he_khi : ve * vkHalfInv = q • (vkHalfInv * ve) := by
    calc ve * vkHalfInv = (vkHalfInv * vkHalf) * ve * vkHalfInv := by rw [hk2, one_mul]
      _ = q • (vkHalfInv * (ve * vkHalf) * vkHalfInv) := by
        rw [mul_assoc vkHalfInv, hke, mul_smul_comm, smul_mul_assoc]
      _ = q • (vkHalfInv * ve) := by simp only [mul_assoc, hk1, mul_one]
  have hkh_B : vkHalf * (vf * vkHalf) = q⁻¹ • (vf * vkHalf * vkHalf) := by
    rw [← mul_assoc, hkf, smul_mul_assoc]
  have hkhi_B : vkHalfInv * (vf * vkHalf) = q • vf := by
    rw [← mul_assoc, hkhi_f, smul_mul_assoc, mul_assoc, hk2, mul_one]
  have hB_khi : (vf * vkHalf) * vkHalfInv = vf := by rw [mul_assoc, hk1, mul_one]
  have hkh_C : vkHalf * (vkHalfInv * ve) = ve := by rw [← mul_assoc, hk1, one_mul]
  have hC_kh : (vkHalfInv * ve) * vkHalf = q⁻¹ • ve := by
    rw [mul_assoc, he_kh, mul_smul_comm, ← mul_assoc, hk2, one_mul]
  have hC_khi : (vkHalfInv * ve) * vkHalfInv = q • (vkHalfInv * (vkHalfInv * ve)) := by
    rw [mul_assoc, he_khi, mul_smul_comm]
  have hBC : (vf * vkHalf) * (vkHalfInv * ve) = vf * ve := by
    rw [mul_assoc vf, ← mul_assoc vkHalf, hk1, one_mul]
  have hCB : (vkHalfInv * ve) * (vf * vkHalf) =
      vf * ve + (q - q⁻¹)⁻¹ • (vkHalf * vkHalf - vkHalfInv * vkHalfInv) := by
    have hvf_kh : vf * vkHalf = q • (vkHalf * vf) := by
      rw [hkf, smul_smul, mul_inv_cancel₀ hq, one_smul]
    have h1 : (vkHalfInv * ve) * (vf * vkHalf) = ve * vf := by
      rw [hvf_kh, mul_smul_comm, ← mul_assoc (vkHalfInv * ve), hC_kh, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ hq, one_smul]
    rw [h1]; simpa only [sq] using eq_add_of_sub_eq' hef
  rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [(rtt_entry_sum_eq q (u / v) (L u) (L v) i₁ i₂ j₁ j₂).1,
    (rtt_entry_sum_eq q (u / v) (L u) (L v) i₁ i₂ j₁ j₂).2]
  rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
  · rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
      rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
      simp only [L, Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd, Prod.mk.injEq,
        Prod.swap_prod_mk, and_self, and_false, false_and, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_zero, zero_mul, zero_smul, add_zero, zero_add, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_sub, smul_smul, hk1, hk2] <;>
      match_scalars
  · rcases fin2_cases_spec i₁ with rfl | rfl <;> rcases fin2_cases_spec i₂ with rfl | rfl <;>
      rcases fin2_cases_spec j₁ with rfl | rfl <;> rcases fin2_cases_spec j₂ with rfl | rfl <;>
      simp only [L, Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq,
        Prod.swap_prod_mk, and_self, and_false, false_and, zero_ne_one, one_ne_zero, ↓reduceIte,
        zero_smul, add_zero, zero_add] <;>
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul,
        hk1, hk2, hkh_B, hkhi_B, hB_khi, hkh_C, hC_kh, hC_khi, hBC, hCB] <;>
      match_scalars <;> field_simp [hq, hd, hu, hv] <;> ring

/-- `laxAsymQuot` satisfies the spectral RTT exchange equation whenever `q, u, v ≠ 0`. -/
theorem isRTTPair_laxAsymQuot {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      (laxAsymQuot q u) (laxAsymQuot q v) := by
  have hlax : ∀ w : 𝕜, laxAsymQuot q w =
      !![(w * q) • quotMk q (k₁ q) - w⁻¹ • quotMk q (k₁Inv q),
         (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q));
         (q * (q - q⁻¹)) • (quotMk q (k₁Inv q) * quotMk q (e q)),
         (w * q) • quotMk q (k₁Inv q) - w⁻¹ • quotMk q (k₁ q)] := fun w ↦ by
    ext i j
    rcases fin2_cases_spec i with rfl | rfl <;> rcases fin2_cases_spec j with rfl | rfl <;>
      simp [quotMk_k₂_eq_k₁Inv]
  rw [hlax u, hlax v]
  refine isRTTPair_laxAsymGen_of_relations hq hu hv (uqGl2Quot_cartan_mul_inv q).1
    (uqGl2Quot_cartan_mul_inv q).2
    (by rw [← map_mul, k₁_mul_e, map_smul, map_mul])
    (by rw [← map_mul, k₁_mul_f, map_smul, map_mul]) ?_
  rw [← map_mul, ← map_mul, ← map_sub, e_mul_f_sub_f_mul_e, map_smul, map_sub, map_mul, map_mul,
    quotMk_k₂Inv_eq_k₁, quotMk_k₂_eq_k₁Inv, sq, sq]

/-- Mixed $R^{(0)}$ exchange relation between `lZeroSpectralQuot` and `laxAsymQuot` when `q ≠ 0`.
-/
theorem rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxAsymQuot {q : 𝕜} (hq : q ≠ 0) (u v : 𝕜) :
    (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) * leg1 (lZeroSpectralQuot q u) *
        leg2 (laxAsymQuot q v) =
      leg2 (laxAsymQuot q v) * leg1 (lZeroSpectralQuot q u) *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q) := by
  have hk12 := uqGl2Quot_cartan_mul_inv q
  have hstep := uqGl2Quot_cartan_step_relations hq
  have hcomm1 : quotMk q (k₁ q) * quotMk q (k₁Inv q) = quotMk q (k₁Inv q) * quotMk q (k₁ q) :=
    hk12.1.trans hk12.2.symm
  refine rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_of_weights hq u (laxAsymQuot q v) ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · simp only [laxAsymQuot_00, quotMk_k₂_eq_k₁Inv, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, hcomm1]
  · simp only [laxAsymQuot_00, quotMk_k₂_eq_k₁Inv, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, hcomm1]
  · simp only [laxAsymQuot_11, quotMk_k₂_eq_k₁Inv, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, hcomm1]
  · simp only [laxAsymQuot_11, quotMk_k₂_eq_k₁Inv, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, hcomm1]
  · rw [laxAsymQuot_01, mul_smul_comm, hstep.1, smul_mul_assoc, smul_comm]
  · rw [laxAsymQuot_01, mul_smul_comm, hstep.2.1, smul_mul_assoc, smul_comm]
  · rw [laxAsymQuot_10, quotMk_k₂_eq_k₁Inv, mul_smul_comm, hstep.2.2.1, smul_mul_assoc, smul_comm]
  · rw [laxAsymQuot_10, quotMk_k₂_eq_k₁Inv, mul_smul_comm, hstep.2.2.2, smul_mul_assoc, smul_comm]

/-- Dressing `laxAsymQuot` with `lZeroSpectralQuot` and `kZeroUnit` produces a solution of the
spectral Freidel--Maillet equation whenever `q, u, v ≠ 0`. -/
theorem isFreidelMailletPair_dressed_laxAsymQuot {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rZero q))
      (lZeroSpectralQuot q u * (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (kZeroUnit u) *
        laxAsymQuot q u)
      (lZeroSpectralQuot q v * (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (kZeroUnit v) *
        laxAsymQuot q v) :=
  isFreidelMailletPair_spectral_dress_of_diag
    (L0 := lZeroSpectralQuot q) (K0 := kZeroUnit) (L := laxAsymQuot q)
    (fun w ↦ ⟨lZeroSpectralQuot_01 q w, lZeroSpectralQuot_10 q w⟩)
    (isFreidelMailletPair_kZeroUnit hq hu hv)
    (isRTTPair_laxAsymQuot hq hu hv)
    (isRTTPair_lZeroSpectralQuot q u v)
    (rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxAsymQuot hq u v)
    (rZero_mul_leg1_lZeroSpectralQuot_mul_leg2_laxAsymQuot hq v u)

/-- Second exact repair (over an arbitrary field `𝕜` without adjoining $q^{1/2}$): dressing
`laxAsymQuot q u` by `lZeroSpectralQuot q u` and `kZeroUnit u` equals
`(equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u)` on the nose for every `u ≠ 0`. -/
theorem lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral
    {q u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    lZeroSpectralQuot q u * (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (kZeroUnit u) *
        laxAsymQuot q u =
      (equitableToUqGl2Quot hq hqd).mapMatrix (kEqSpectral q u) := by
  have hk12 := uqGl2Quot_cartan_mul_inv q
  have hstep := uqGl2Quot_cartan_step_relations hq
  have he := equitableToUqGl2Quot_mapMatrix_kEqSpectral_entries hq hqd u
  rw [kZeroUnit_def, lZeroSpectralQuot_mul_triLowerMat hu 1, mul_one]
  ext i j
  rcases fin2_cases_spec i with rfl | rfl <;> rcases fin2_cases_spec j with rfl | rfl
  · rw [he.1, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, laxAsymQuot_00, quotMk_k₂_eq_k₁Inv,
      zero_mul, add_zero, mul_sub, mul_smul_comm, hk12.1, chevalleyToUqGl2Quot_k, sq]
  · rw [he.2.1, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_00, triLowerMat_01, laxAsymQuot_01, zero_mul, add_zero,
      mul_smul_comm, hstep.1, smul_smul, mul_comm (q - q⁻¹) q⁻¹, map_mul,
      chevalleyToUqGl2Quot_f, chevalleyToUqGl2Quot_k, sq, mul_assoc]
  · rw [he.2.2.1, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, laxAsymQuot_00, laxAsymQuot_10,
      quotMk_k₂_eq_k₁Inv, smul_mul_assoc, mul_sub, mul_smul_comm, smul_smul, inv_mul_cancel₀ hu,
      one_smul, hk12.2, map_mul, chevalleyToUqGl2Quot_kInv, chevalleyToUqGl2Quot_e, sq,
      ← mul_assoc]
    match_scalars <;> ring
  · rw [he.2.2.2, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, triLowerMat_10, triLowerMat_11, laxAsymQuot_01, laxAsymQuot_11,
      quotMk_k₂_eq_k₁Inv, smul_mul_assoc, mul_smul_comm, hstep.2.1, mul_assoc (quotMk q (f q)),
      hk12.1, mul_one, mul_sub, hk12.2, smul_smul, map_add, map_smul,
      chevalleyToUqGl2Quot_kInv, chevalleyToUqGl2Quot_f, sq, smul_add]
    match_scalars <;> ring

end SpectralSklyaninDressing

end Papers.arxiv_2106_11715
