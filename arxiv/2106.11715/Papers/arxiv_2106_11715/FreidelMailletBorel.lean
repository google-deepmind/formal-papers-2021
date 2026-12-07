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

public import Papers.arxiv_2106_11715.FreidelMaillet

import Mathlib.Tactic

/-!
# Borel Subalgebra and Modified $(R^{(0)})^{-1}$ Freidel--Maillet Presentations

This module formalizes Remark 3.7, equation `(3.50)`, and Remark 3.8 of Subsection 3.3 of
Pascal Baseilhac, *Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 1172--1229) under standard Lean axioms.

## Main declarations

* `kQuadPlus`, `kQuadMinus`, `kQuadBorel`, `kQuadRotX`, `isFreidelMaillet_kQuadRotated`,
  `kFmBorelOp`, `kFmRotXOp`, `isFreidelMaillet_rotatedEquitable_iff`, `FmRotEquitable`,
  `fmRotEquitableEquiv`: uninverted quadratic $K$-operators, cyclic rotation action, rotated
  equitable Freidel--Maillet presentation, and isomorphism with `Equitable 𝕜 q`.
* `FmBorel`, `kFmBorel`, `fmBorel_relation`, `fmBorelLift`, `fmBorelEquiv`,
  `fmBorelToEquitable`, `fmBorelToEquitable_range`: Freidel--Maillet presentation of the
  non-homogeneous Borel algebra and isomorphism with `BorelAlg 𝕜 q`.
* `pauliFlipMat`, `isFreidelMailletPair_rZeroInv_iff_pauliConj`, `kEqPlusBisMat`,
  `kEqMinusBisMat`, `kEqPlusBis`, `kEqMinusBis`, `isFreidelMaillet_equitableBis_iff`,
  `kChevPlusBisMat`, `kChevMinusBisMat`, `kChevPlusBis`, `kChevMinusBis`,
  `isFreidelMaillet_chevalleyBis_iff`, `kChevMinusBisLiteral`,
  `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral`: modified $(R^{(0)})^{-1}$
  Freidel--Maillet presentations and genuine-carrier disproof of the literal `(3.51)` entry.

## Source correspondence

Corresponds to `main.tex`:

* Line 1172 and Remark 3.7 (`\label{FMBorel1}`, lines 1174--1196): `kQuadPlus`, `kQuadMinus`,
  `kQuadBorel`, `kQuadRotX`,
  `quadRotate_mapMatrix_kQuadPlus`, `quadRotate_mapMatrix_kQuadMinus`, `isFreidelMaillet_kQuad`,
  `isFreidelMaillet_kQuadRotated`, `kFmBorelOp`, `kFmRotXOp`, `kFmBorelOp_10_mul_inv`,
  `kFmRotXOp_10_mul_inv`, `isFreidelMailletPair_kFmBorelOp`, `isFreidelMailletPair_kFmRotXOp`,
  `isFreidelMailletPair_kFmBorelOp_kFmRotXOp`, `isFreidelMaillet_rotatedEquitable_iff`,
  `FmRotEquitable`, `fmRotEquitableEquiv`.
* Equation `(3.50)` (`\label{FMKKBorel}`, lines 1199--1205): `FmBorel`, `kFmBorel`,
  `fmBorel_relation`, `fmBorelLift`, `fmBorelEquiv`, `fmBorelToEquitable`,
  `fmBorelToEquitable_range`.
* Remark 3.8 (`\label{Kopcbis}`, lines 1207--1229): `pauliFlipMat`,
  `isFreidelMailletPair_rZeroInv_iff_pauliConj`, `kEqPlusBisMat`, `kEqMinusBisMat`,
  `kEqPlusBis`, `kEqMinusBis`, `isFreidelMaillet_equitableBis_iff`, `isFreidelMaillet_kEqBis`,
  `kChevPlusBisMat`, `kChevMinusBisMat`, `kChevPlusBis`, `kChevMinusBis`,
  `isFreidelMaillet_chevalleyBis_iff`, `isFreidelMaillet_kChevBis`, `kChevMinusBisLiteral`,
  `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral`,
  `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_two`.

## Formalization Notes

* Equation `(3.51)` (`\label{Kopcbis}`, `main.tex:1215`): the `(2, 1)` entry of the modified
  Chevalley negative $K$-operator prints $-q(q - q^{-1}) K E$ instead of $-q(q - q^{-1}) E$.
  With $-q(q - q^{-1}) K E$, the mixed Freidel--Maillet equation with $(R^{(0)})^{-1}$ fails at
  entry `((0, 1), (1, 0))` for every `q ≠ 0` with `q - q⁻¹ ≠ 0`, as disproved on `Chevalley 𝕜 q`
  via `chevalleyLadderRep` in `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral` (and at
  `q = 2` over `ℂ` in `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_two`); replacing
  $K E$ by $E$ yields `isFreidelMaillet_chevalleyBis_iff` and `isFreidelMaillet_kChevBis`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma mapMatrix_algebraMap_comp_bh {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    φ.toRingHom.mapMatrix ((algebraMap 𝕜 A).mapMatrix M) = (algebraMap 𝕜 B).mapMatrix M := by
  ext p r; exact φ.commutes (M p r)

private lemma sub_one_ne_zero_bh {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    q - 1 ≠ 0 := fun h ↦ hqd (by rw [sub_eq_zero.mp h]; simp)

private lemma inv_sub_inv_inv_ne_zero_bh {𝕜 : Type*} [Field 𝕜] {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    q⁻¹ - (q⁻¹)⁻¹ ≠ 0 := by
  rw [inv_inv]; intro h; exact hqd (by rw [sub_eq_zero.mp h]; simp)

private lemma mapMatrix_fmMat_bh {𝕜 G B : Type*} [Field 𝕜] [Ring B] [Algebra 𝕜 B] (q : 𝕜)
    (φ : FreeAlgebra 𝕜 G →ₐ[𝕜] B) {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 G)}
    {X' Y' : Matrix (Fin 2) (Fin 2) B} (hX : φ.mapMatrix X = X') (hY : φ.mapMatrix Y = Y') :
    φ.toRingHom.mapMatrix (fmMatLhs q X Y) = fmMatLhs q X' Y' ∧
      φ.toRingHom.mapMatrix (fmMatRhs q X Y) = fmMatRhs q X' Y' := by
  have hl1 : φ.toRingHom.mapMatrix (leg1 X) = leg1 X' := by
    rw [← hX]; exact (leg1_map X φ (map_zero _)).symm
  have hl2 : φ.toRingHom.mapMatrix (leg2 Y) = leg2 Y' := by
    rw [← hY]; exact (leg2_map Y φ (map_zero _)).symm
  exact ⟨by simp only [fmMatLhs_def, map_mul, mapMatrix_algebraMap_comp_bh, hl1, hl2],
    by simp only [fmMatRhs_def, map_mul, mapMatrix_algebraMap_comp_bh, hl1, hl2]⟩

private lemma isFreidelMailletPair_of_mkAlgHom_bh {𝕜 G B : Type*} [Field 𝕜] [Ring B]
    [Algebra 𝕜 B] {q : 𝕜} (π : FreeAlgebra 𝕜 G →ₐ[𝕜] B)
    {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 G)} {X' Y' : Matrix (Fin 2) (Fin 2) B}
    (hX : π.mapMatrix X = X') (hY : π.mapMatrix Y = Y')
    (hrel : ∀ p r, π (fmMatLhs q X Y p r) = π (fmMatRhs q X Y p r)) :
    IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) X' Y' := by
  rcases mapMatrix_fmMat_bh q π hX hY with ⟨hL, hR⟩
  rw [isFreidelMailletPair_iff, ← fmMatLhs_def, ← fmMatRhs_def, ← hL, ← hR]
  ext p r; exact hrel p r

private lemma freeAlgLift_fm_entry_bh {𝕜 G B : Type*} [Field 𝕜] [Ring B] [Algebra 𝕜 B]
    (q : 𝕜) (φ : FreeAlgebra 𝕜 G →ₐ[𝕜] B)
    {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 G)} {X' Y' : Matrix (Fin 2) (Fin 2) B}
    (hX : φ.mapMatrix X = X') (hY : φ.mapMatrix Y = Y')
    (hXY : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) X' Y') (p r : Fin 2 × Fin 2) :
    φ (fmMatLhs q X Y p r) = φ (fmMatRhs q X Y p r) := by
  rcases mapMatrix_fmMat_bh q φ hX hY with ⟨hL, hR⟩
  rw [isFreidelMailletPair_iff, ← fmMatLhs_def, ← fmMatRhs_def] at hXY
  exact (congrFun (congrFun hL p) r).trans
    ((congrFun (congrFun hXY p) r).trans (congrFun (congrFun hR p) r).symm)

/-! ### 1. Rotated equitable and non-homogeneous Borel Freidel--Maillet presentations -/

section RotatedEquitableOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Positive uninverted equitable $K$-operator `fmBorelMat (quadX q) (quadY q)` over
`UqSl2Quad 𝕜 q`. -/
def kQuadPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) := fmBorelMat (quadX q) (quadY q)

theorem kQuadPlus_def (q : 𝕜) : kQuadPlus q = fmBorelMat (quadX q) (quadY q) := by rfl
@[simp] theorem kQuadPlus_00 (q : 𝕜) : kQuadPlus q 0 0 = quadX q := by simp [kQuadPlus_def]
@[simp] theorem kQuadPlus_01 (q : 𝕜) : kQuadPlus q 0 1 = quadX q * quadY q - 1 := by
  simp [kQuadPlus_def]
@[simp] theorem kQuadPlus_10 (q : 𝕜) : kQuadPlus q 1 0 = 1 := by simp [kQuadPlus_def]
@[simp] theorem kQuadPlus_11 (q : 𝕜) : kQuadPlus q 1 1 = quadY q := by simp [kQuadPlus_def]

/-- Negative uninverted equitable $K$-operator `triLowerMat 1 (quadZ q) 1` over
`UqSl2Quad 𝕜 q`. -/
def kQuadMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) := triLowerMat 1 (quadZ q) 1

theorem kQuadMinus_def (q : 𝕜) : kQuadMinus q = triLowerMat 1 (quadZ q) 1 := by rfl
@[simp] theorem kQuadMinus_00 (q : 𝕜) : kQuadMinus q 0 0 = 1 := by rfl
@[simp] theorem kQuadMinus_01 (q : 𝕜) : kQuadMinus q 0 1 = 0 := by rfl
@[simp] theorem kQuadMinus_10 (q : 𝕜) : kQuadMinus q 1 0 = quadZ q := by rfl
@[simp] theorem kQuadMinus_11 (q : 𝕜) : kQuadMinus q 1 1 = 1 := by rfl

/-- Rotated Borel $K$-operator $\mathcal{K}_{\mathcal{B}} = r(\mathcal{K}_e^+)$ over
`UqSl2Quad 𝕜 q`. -/
def kQuadBorel (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) := fmBorelMat (quadY q) (quadZ q)

theorem kQuadBorel_def (q : 𝕜) : kQuadBorel q = fmBorelMat (quadY q) (quadZ q) := by rfl
@[simp] theorem kQuadBorel_00 (q : 𝕜) : kQuadBorel q 0 0 = quadY q := by simp [kQuadBorel_def]
@[simp] theorem kQuadBorel_01 (q : 𝕜) : kQuadBorel q 0 1 = quadY q * quadZ q - 1 := by
  simp [kQuadBorel_def]
@[simp] theorem kQuadBorel_10 (q : 𝕜) : kQuadBorel q 1 0 = 1 := by simp [kQuadBorel_def]
@[simp] theorem kQuadBorel_11 (q : 𝕜) : kQuadBorel q 1 1 = quadZ q := by simp [kQuadBorel_def]

/-- Rotated lower-triangular $K$-operator $\mathcal{K}_X = r(\mathcal{K}_e^-)$ over
`UqSl2Quad 𝕜 q`. -/
def kQuadRotX (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqSl2Quad 𝕜 q) := triLowerMat 1 (quadX q) 1

theorem kQuadRotX_def (q : 𝕜) : kQuadRotX q = triLowerMat 1 (quadX q) 1 := by rfl
@[simp] theorem kQuadRotX_00 (q : 𝕜) : kQuadRotX q 0 0 = 1 := by rfl
@[simp] theorem kQuadRotX_01 (q : 𝕜) : kQuadRotX q 0 1 = 0 := by rfl
@[simp] theorem kQuadRotX_10 (q : 𝕜) : kQuadRotX q 1 0 = quadX q := by rfl
@[simp] theorem kQuadRotX_11 (q : 𝕜) : kQuadRotX q 1 1 = 1 := by rfl

/-- The cyclic rotation `quadRotate q` sends `kQuadPlus q` to `kQuadBorel q`. -/
theorem quadRotate_mapMatrix_kQuadPlus (q : 𝕜) :
    (quadRotate q).toAlgHom.mapMatrix (kQuadPlus q) = kQuadBorel q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The cyclic rotation `quadRotate q` sends `kQuadMinus q` to `kQuadRotX q`. -/
theorem quadRotate_mapMatrix_kQuadMinus (q : 𝕜) :
    (quadRotate q).toAlgHom.mapMatrix (kQuadMinus q) = kQuadRotX q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Expanded $q$-commutation identities in `UqSl2Quad 𝕜 q` when `q - q⁻¹ ≠ 0`. -/
theorem quad_qComm_eq_smul_one {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    qComm q (quadX q) (quadY q) = (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) ∧
      qComm q (quadY q) (quadZ q) = (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) ∧
      qComm q (quadZ q) (quadX q) = (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) :=
  ⟨(inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp (by rw [qComm_def]; exact quadX_qcomm_quadY),
   (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp (by rw [qComm_def]; exact quadY_qcomm_quadZ),
   (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp (by rw [qComm_def]; exact quadZ_qcomm_quadX)⟩

/-- All three Freidel--Maillet equations hold for `(kQuadPlus q, kQuadMinus q)` over
`UqSl2Quad 𝕜 q` without assuming `quadX q` invertible. -/
theorem isFreidelMaillet_kQuad {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadPlus q) (kQuadPlus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadMinus q) (kQuadMinus q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadPlus q) (kQuadMinus q) := by
  rw [kQuadPlus_def, kQuadMinus_def, isFreidelMaillet_equitable_uninverted_iff hq]
  exact quad_qComm_eq_smul_one hqd

/-- Applying `quadRotate q` transports the Freidel--Maillet equations from
`(kQuadPlus q, kQuadMinus q)` to `(kQuadBorel q, kQuadRotX q)` over `UqSl2Quad 𝕜 q`. -/
theorem isFreidelMaillet_kQuadRotated {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadBorel q) (kQuadBorel q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadRotX q) (kQuadRotX q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (UqSl2Quad 𝕜 q)).mapMatrix (rZero q)) (kQuadBorel q) (kQuadRotX q) := by
  rcases isFreidelMaillet_kQuad (𝕜 := 𝕜) hq hqd with ⟨hpp, hmm, hpm⟩
  have hB : (quadRotate q).toAlgHom.toRingHom.mapMatrix (kQuadPlus q) = kQuadBorel q :=
    quadRotate_mapMatrix_kQuadPlus q
  have hX : (quadRotate q).toAlgHom.toRingHom.mapMatrix (kQuadMinus q) = kQuadRotX q :=
    quadRotate_mapMatrix_kQuadMinus q
  refine ⟨?_, ?_, ?_⟩
  · have h := hpp.map (quadRotate q).toAlgHom.toRingHom
    rwa [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hB] at h
  · have h := hmm.map (quadRotate q).toAlgHom.toRingHom
    rwa [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hX] at h
  · have h := hpm.map (quadRotate q).toAlgHom.toRingHom
    rwa [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hB, hX] at h

/-- Rotated Borel $K$-operator $\mathcal{K}_{\mathcal{B}} = \mathrm{fmBorelMat}\;Y\;Z$ over
`Equitable 𝕜 q`. -/
def kFmBorelOp (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) := fmBorelMat (eqY q) (eqZ q)

theorem kFmBorelOp_def (q : 𝕜) : kFmBorelOp q = fmBorelMat (eqY q) (eqZ q) := by rfl
@[simp] theorem kFmBorelOp_00 (q : 𝕜) : kFmBorelOp q 0 0 = eqY q := by simp [kFmBorelOp_def]
@[simp] theorem kFmBorelOp_01 (q : 𝕜) : kFmBorelOp q 0 1 = eqY q * eqZ q - 1 := by
  simp [kFmBorelOp_def]
@[simp] theorem kFmBorelOp_10 (q : 𝕜) : kFmBorelOp q 1 0 = 1 := by simp [kFmBorelOp_def]
@[simp] theorem kFmBorelOp_11 (q : 𝕜) : kFmBorelOp q 1 1 = eqZ q := by simp [kFmBorelOp_def]

/-- Rotated lower-triangular $K$-operator $\mathcal{K}_X = \mathrm{triLowerMat}\;1\;X\;1$ over
`Equitable 𝕜 q`. -/
def kFmRotXOp (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) := triLowerMat 1 (eqX q) 1

theorem kFmRotXOp_def (q : 𝕜) : kFmRotXOp q = triLowerMat 1 (eqX q) 1 := by rfl
@[simp] theorem kFmRotXOp_00 (q : 𝕜) : kFmRotXOp q 0 0 = 1 := by rfl
@[simp] theorem kFmRotXOp_01 (q : 𝕜) : kFmRotXOp q 0 1 = 0 := by rfl
@[simp] theorem kFmRotXOp_10 (q : 𝕜) : kFmRotXOp q 1 0 = eqX q := by rfl
@[simp] theorem kFmRotXOp_11 (q : 𝕜) : kFmRotXOp q 1 1 = 1 := by rfl

/-- `quadToEquitable q` maps `kQuadBorel q` to `kFmBorelOp q`. -/
theorem quadToEquitable_mapMatrix_kQuadBorel (q : 𝕜) :
    (quadToEquitable q).mapMatrix (kQuadBorel q) = kFmBorelOp q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `quadToEquitable q` maps `kQuadRotX q` to `kFmRotXOp q`. -/
theorem quadToEquitable_mapMatrix_kQuadRotX (q : 𝕜) :
    (quadToEquitable q).mapMatrix (kQuadRotX q) = kFmRotXOp q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Two-sided invertibility of the `(1, 0)` entry of `kFmBorelOp q`. -/
theorem kFmBorelOp_10_mul_inv (q : 𝕜) :
    kFmBorelOp q 1 0 * 1 = 1 ∧ 1 * kFmBorelOp q 1 0 = 1 := by simp

/-- Two-sided invertibility of the `(1, 0)` entry of `kFmRotXOp q` with inverse `eqXInv q`. -/
theorem kFmRotXOp_10_mul_inv (q : 𝕜) :
    kFmRotXOp q 1 0 * eqXInv q = 1 ∧ eqXInv q * kFmRotXOp q 1 0 = 1 :=
  ⟨eqX_mul_eqXInv, eqXInv_mul_eqX⟩

/-- Diagonal Freidel--Maillet equation for `kFmBorelOp q` over `Equitable 𝕜 q`. -/
theorem isFreidelMailletPair_kFmBorelOp {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kFmBorelOp q) (kFmBorelOp q) := by
  have h := (isFreidelMaillet_kQuadRotated (𝕜 := 𝕜) hq hqd).1.map (quadToEquitable q).toRingHom
  have hB : (quadToEquitable q).toRingHom.mapMatrix (kQuadBorel q) = kFmBorelOp q :=
    quadToEquitable_mapMatrix_kQuadBorel q
  rwa [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hB] at h

/-- Diagonal Freidel--Maillet equation for `kFmRotXOp q` over `Equitable 𝕜 q`. -/
theorem isFreidelMailletPair_kFmRotXOp {q : 𝕜} (hq : q ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kFmRotXOp q) (kFmRotXOp q) := by
  rw [kFmRotXOp_def]; exact isFreidelMailletPair_triLowerMat_one hq (eqX q)

/-- Mixed Freidel--Maillet equation for `(kFmBorelOp q, kFmRotXOp q)` over `Equitable 𝕜 q`. -/
theorem isFreidelMailletPair_kFmBorelOp_kFmRotXOp {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kFmBorelOp q) (kFmRotXOp q) := by
  have h := (isFreidelMaillet_kQuadRotated (𝕜 := 𝕜) hq hqd).2.2.map (quadToEquitable q).toRingHom
  have hB : (quadToEquitable q).toRingHom.mapMatrix (kQuadBorel q) = kFmBorelOp q :=
    quadToEquitable_mapMatrix_kQuadBorel q
  have hX : (quadToEquitable q).toRingHom.mapMatrix (kQuadRotX q) = kFmRotXOp q :=
    quadToEquitable_mapMatrix_kQuadRotX q
  rwa [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hB, hX] at h

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, two-sided invertibility of `vx` together with the three
Freidel--Maillet equations on `(fmBorelMat vy vz, triLowerMat 1 vx 1)` is equivalent to the
equitable defining relations on `(vx, vxInv, vy, vz)`. -/
theorem isFreidelMaillet_rotatedEquitable_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (vx vxInv vy vz : A) :
    ((vx * vxInv = 1 ∧ vxInv * vx = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat vy vz) (fmBorelMat vy vz) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (triLowerMat 1 vx 1) (triLowerMat 1 vx 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (fmBorelMat vy vz) (triLowerMat 1 vx 1)) ↔
    ((vx * vxInv = 1 ∧ vxInv * vx = 1) ∧
      qComm q vx vy = (q - q⁻¹) • (1 : A) ∧
      qComm q vy vz = (q - q⁻¹) • (1 : A) ∧
      qComm q vz vx = (q - q⁻¹) • (1 : A)) := by
  refine and_congr_right' ((isFreidelMaillet_equitable_uninverted_iff hq vy vz vx).trans ?_)
  exact ⟨fun ⟨hyz, hzx, hxy⟩ ↦ ⟨hxy, hyz, hzx⟩, fun ⟨hxy, hyz, hzx⟩ ↦ ⟨hyz, hzx, hxy⟩⟩

/-- Free rotated Borel $K$-operator over `FreeAlgebra 𝕜 EquitableGen`. -/
def freeFmRotBorel : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 EquitableGen) :=
  fmBorelMat (FreeAlgebra.ι 𝕜 .y) (FreeAlgebra.ι 𝕜 .z)

theorem freeFmRotBorel_def :
    freeFmRotBorel (𝕜 := 𝕜) = fmBorelMat (FreeAlgebra.ι 𝕜 .y) (FreeAlgebra.ι 𝕜 .z) := by rfl

/-- Free rotated lower-triangular $K$-operator over `FreeAlgebra 𝕜 EquitableGen`. -/
def freeFmRotX : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 EquitableGen) :=
  triLowerMat 1 (FreeAlgebra.ι 𝕜 .x) 1

theorem freeFmRotX_def :
    freeFmRotX (𝕜 := 𝕜) = triLowerMat 1 (FreeAlgebra.ι 𝕜 .x) 1 := by rfl

/-- Defining matrix Freidel--Maillet relations for the rotated equitable presentation over
`FreeAlgebra 𝕜 EquitableGen`. -/
inductive FmRotEquitableRel (q : 𝕜) :
    FreeAlgebra 𝕜 EquitableGen → FreeAlgebra 𝕜 EquitableGen → Prop
  | x_mul_xInv : FmRotEquitableRel q (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .xInv) 1
  | xInv_mul_x : FmRotEquitableRel q (FreeAlgebra.ι 𝕜 .xInv * FreeAlgebra.ι 𝕜 .x) 1
  | fm_bb (p r : Fin 2 × Fin 2) : FmRotEquitableRel q
      (fmMatLhs q (freeFmRotBorel (𝕜 := 𝕜)) (freeFmRotBorel (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmRotBorel (𝕜 := 𝕜)) (freeFmRotBorel (𝕜 := 𝕜)) p r)
  | fm_xx (p r : Fin 2 × Fin 2) : FmRotEquitableRel q
      (fmMatLhs q (freeFmRotX (𝕜 := 𝕜)) (freeFmRotX (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmRotX (𝕜 := 𝕜)) (freeFmRotX (𝕜 := 𝕜)) p r)
  | fm_bx (p r : Fin 2 × Fin 2) : FmRotEquitableRel q
      (fmMatLhs q (freeFmRotBorel (𝕜 := 𝕜)) (freeFmRotX (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmRotBorel (𝕜 := 𝕜)) (freeFmRotX (𝕜 := 𝕜)) p r)

end RotatedEquitableOperators

/-- Quotient `𝕜`-algebra presented by two-sided invertibility of `X` and the rotated
Freidel--Maillet equations on $(\mathcal{K}_{\mathcal{B}}, \mathcal{K}_X)$. -/
@[expose] def FmRotEquitable (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (FmRotEquitableRel (𝕜 := 𝕜) q)

section FmRotEquitableApi

variable {𝕜 : Type*} [Field 𝕜]

/-- Ring structure on `FmRotEquitable 𝕜 q`. -/
instance instRingFmRotEquitable (q : 𝕜) : Ring (FmRotEquitable 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (FmRotEquitableRel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `FmRotEquitable 𝕜 q`. -/
instance instAlgebraFmRotEquitable (q : 𝕜) : Algebra 𝕜 (FmRotEquitable 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (FmRotEquitableRel (𝕜 := 𝕜) q)))

/-- Canonical quotient map from `FreeAlgebra 𝕜 EquitableGen` to `FmRotEquitable 𝕜 q`. -/
def fmRotEqMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 EquitableGen →ₐ[𝕜] FmRotEquitable 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (FmRotEquitableRel (𝕜 := 𝕜) q)

/-- Generator map for `FmRotEquitable 𝕜 q`. -/
def fmRotEqGenerator (q : 𝕜) (g : EquitableGen) : FmRotEquitable 𝕜 q :=
  fmRotEqMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem fmRotEqMkAlgHom_ι (q : 𝕜) (g : EquitableGen) :
    fmRotEqMkAlgHom q (FreeAlgebra.ι 𝕜 g) = fmRotEqGenerator q g := by rfl

private lemma fmRotEq_rel {q : 𝕜} {a b : FreeAlgebra 𝕜 EquitableGen}
    (h : FmRotEquitableRel (𝕜 := 𝕜) q a b) : fmRotEqMkAlgHom q a = fmRotEqMkAlgHom q b :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- Generator `X` in `FmRotEquitable 𝕜 q`. -/
abbrev fmRotEqX (q : 𝕜) : FmRotEquitable 𝕜 q := fmRotEqGenerator q .x
/-- Generator `X⁻¹` in `FmRotEquitable 𝕜 q`. -/
abbrev fmRotEqXInv (q : 𝕜) : FmRotEquitable 𝕜 q := fmRotEqGenerator q .xInv
/-- Generator `Y` in `FmRotEquitable 𝕜 q`. -/
abbrev fmRotEqY (q : 𝕜) : FmRotEquitable 𝕜 q := fmRotEqGenerator q .y
/-- Generator `Z` in `FmRotEquitable 𝕜 q`. -/
abbrev fmRotEqZ (q : 𝕜) : FmRotEquitable 𝕜 q := fmRotEqGenerator q .z

/-- Rotated Borel $K$-operator in `FmRotEquitable 𝕜 q`. -/
def kFmRotBorel (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmRotEquitable 𝕜 q) :=
  fmBorelMat (fmRotEqY q) (fmRotEqZ q)

/-- Rotated lower-triangular $K$-operator in `FmRotEquitable 𝕜 q`. -/
def kFmRotX (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmRotEquitable 𝕜 q) :=
  triLowerMat 1 (fmRotEqX q) 1

theorem kFmRotBorel_def (q : 𝕜) : kFmRotBorel q = fmBorelMat (fmRotEqY q) (fmRotEqZ q) := by rfl
theorem kFmRotX_def (q : 𝕜) : kFmRotX q = triLowerMat 1 (fmRotEqX q) 1 := by rfl

/-- Defining Freidel--Maillet relations in `FmRotEquitable 𝕜 q`. -/
theorem fmRotEquitable_relations (q : 𝕜) :
    (fmRotEqX q * fmRotEqXInv q = 1 ∧ fmRotEqXInv q * fmRotEqX q = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmRotBorel q) (kFmRotBorel q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmRotX q) (kFmRotX q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (FmRotEquitable 𝕜 q)).mapMatrix (rZero q))
        (kFmRotBorel q) (kFmRotX q) := by
  have hb : (fmRotEqMkAlgHom q).mapMatrix freeFmRotBorel = kFmRotBorel q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmRotBorel_def, kFmRotBorel_def]
  have hx : (fmRotEqMkAlgHom q).mapMatrix freeFmRotX = kFmRotX q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmRotX_def, kFmRotX_def]
  refine ⟨⟨?_, ?_⟩,
    isFreidelMailletPair_of_mkAlgHom_bh (fmRotEqMkAlgHom q) hb hb
      (fun p r ↦ fmRotEq_rel (FmRotEquitableRel.fm_bb p r)),
    isFreidelMailletPair_of_mkAlgHom_bh (fmRotEqMkAlgHom q) hx hx
      (fun p r ↦ fmRotEq_rel (FmRotEquitableRel.fm_xx p r)),
    isFreidelMailletPair_of_mkAlgHom_bh (fmRotEqMkAlgHom q) hb hx
      (fun p r ↦ fmRotEq_rel (FmRotEquitableRel.fm_bx p r))⟩
  · simpa only [map_mul, map_one, fmRotEqMkAlgHom_ι] using
      fmRotEq_rel (FmRotEquitableRel.x_mul_xInv (𝕜 := 𝕜) (q := q))
  · simpa only [map_mul, map_one, fmRotEqMkAlgHom_ι] using
      fmRotEq_rel (FmRotEquitableRel.xInv_mul_x (𝕜 := 𝕜) (q := q))

/-- Universal lift out of `FmRotEquitable 𝕜 q`. -/
def fmRotEqLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx : vx * vxInv = 1) (hx' : vxInv * vx = 1)
    (hbb : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (fmBorelMat vy vz) (fmBorelMat vy vz))
    (hxx : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (triLowerMat 1 vx 1) (triLowerMat 1 vx 1))
    (hbx : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (fmBorelMat vy vz) (triLowerMat 1 vx 1)) :
    FmRotEquitable 𝕜 q →ₐ[𝕜] B :=
  let φ : FreeAlgebra 𝕜 EquitableGen →ₐ[𝕜] B :=
    FreeAlgebra.lift 𝕜 (fun | .x => vx | .xInv => vxInv | .y => vy | .z => vz)
  have hb : φ.mapMatrix freeFmRotBorel = fmBorelMat vy vz := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmRotBorel_def]
  have hxM : φ.mapMatrix freeFmRotX = triLowerMat 1 vx 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmRotX_def]
  RingQuot.liftAlgHom 𝕜 ⟨φ, by
    rintro _ _ h; cases h with
    | x_mul_xInv => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hx
    | xInv_mul_x => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using hx'
    | fm_bb p r => exact freeAlgLift_fm_entry_bh q φ hb hb hbb p r
    | fm_xx p r => exact freeAlgLift_fm_entry_bh q φ hxM hxM hxx p r
    | fm_bx p r => exact freeAlgLift_fm_entry_bh q φ hb hxM hbx p r⟩

@[simp] theorem fmRotEqLift_x {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hbb hxx hbx) : fmRotEqLift q vx vxInv vy vz hx hx' hbb hxx hbx (fmRotEqX q) = vx :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmRotEqLift_xInv {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hbb hxx hbx) :
    fmRotEqLift q vx vxInv vy vz hx hx' hbb hxx hbx (fmRotEqXInv q) = vxInv :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmRotEqLift_y {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hbb hxx hbx) : fmRotEqLift q vx vxInv vy vz hx hx' hbb hxx hbx (fmRotEqY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmRotEqLift_z {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vxInv vy vz : B)
    (hx hx' hbb hxx hbx) : fmRotEqLift q vx vxInv vy vz hx hx' hbb hxx hbx (fmRotEqZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra isomorphism between `FmRotEquitable 𝕜 q` and `Equitable 𝕜 q`. -/
def fmRotEquitableEquiv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FmRotEquitable 𝕜 q ≃ₐ[𝕜] Equitable 𝕜 q :=
  let fwd : FmRotEquitable 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
    fmRotEqLift q (eqX q) (eqXInv q) (eqY q) (eqZ q) eqX_mul_eqXInv eqXInv_mul_eqX
      (by rw [← kFmBorelOp_def]; exact isFreidelMailletPair_kFmBorelOp hq hqd)
      (by rw [← kFmRotXOp_def]; exact isFreidelMailletPair_kFmRotXOp hq)
      (by
        rw [← kFmBorelOp_def, ← kFmRotXOp_def]
        exact isFreidelMailletPair_kFmBorelOp_kFmRotXOp hq hqd)
  let hrel := (isFreidelMaillet_rotatedEquitable_iff hq
    (fmRotEqX q) (fmRotEqXInv q) (fmRotEqY q) (fmRotEqZ q)).mp
    (by rw [← kFmRotBorel_def, ← kFmRotX_def]; exact fmRotEquitable_relations q)
  let bwd : Equitable 𝕜 q →ₐ[𝕜] FmRotEquitable 𝕜 q :=
    eqLift q (fmRotEqX q) (fmRotEqXInv q) (fmRotEqY q) (fmRotEqZ q) hrel.1.1 hrel.1.2
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.1)
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.2.1)
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hrel.2.2.2)
  AlgEquiv.ofAlgHom fwd bwd
    (by apply eq_hom_ext <;> (dsimp [fwd, bwd]; simp))
    (by
      apply RingQuot.ringQuot_ext' 𝕜; apply FreeAlgebra.hom_ext; funext g; cases g
      · change bwd (fwd (fmRotEqX q)) = fmRotEqX q; dsimp [fwd, bwd]; simp
      · change bwd (fwd (fmRotEqXInv q)) = fmRotEqXInv q; dsimp [fwd, bwd]; simp
      · change bwd (fwd (fmRotEqY q)) = fmRotEqY q; dsimp [fwd, bwd]; simp
      · change bwd (fwd (fmRotEqZ q)) = fmRotEqZ q; dsimp [fwd, bwd]; simp)

@[simp] theorem fmRotEquitableEquiv_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmRotEquitableEquiv hq hqd (fmRotEqX q) = eqX q := fmRotEqLift_x ..
@[simp] theorem fmRotEquitableEquiv_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmRotEquitableEquiv hq hqd (fmRotEqXInv q) = eqXInv q := fmRotEqLift_xInv ..
@[simp] theorem fmRotEquitableEquiv_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmRotEquitableEquiv hq hqd (fmRotEqY q) = eqY q := fmRotEqLift_y ..
@[simp] theorem fmRotEquitableEquiv_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmRotEquitableEquiv hq hqd (fmRotEqZ q) = eqZ q := fmRotEqLift_z ..

@[simp] theorem fmRotEquitableEquiv_symm_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmRotEquitableEquiv hq hqd).symm (eqX q) = fmRotEqX q :=
  (fmRotEquitableEquiv hq hqd).symm_apply_eq.mpr (fmRotEquitableEquiv_x hq hqd).symm
@[simp] theorem fmRotEquitableEquiv_symm_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmRotEquitableEquiv hq hqd).symm (eqXInv q) = fmRotEqXInv q :=
  (fmRotEquitableEquiv hq hqd).symm_apply_eq.mpr (fmRotEquitableEquiv_xInv hq hqd).symm
@[simp] theorem fmRotEquitableEquiv_symm_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmRotEquitableEquiv hq hqd).symm (eqY q) = fmRotEqY q :=
  (fmRotEquitableEquiv hq hqd).symm_apply_eq.mpr (fmRotEquitableEquiv_y hq hqd).symm
@[simp] theorem fmRotEquitableEquiv_symm_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmRotEquitableEquiv hq hqd).symm (eqZ q) = fmRotEqZ q :=
  (fmRotEquitableEquiv hq hqd).symm_apply_eq.mpr (fmRotEquitableEquiv_z hq hqd).symm

/-- Free Borel $K$-operator $\mathcal{K}_{\mathcal{B}}$ over `FreeAlgebra 𝕜 BorelGen`. -/
def freeFmBorel : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 BorelGen) :=
  fmBorelMat (FreeAlgebra.ι 𝕜 .y) (FreeAlgebra.ι 𝕜 .z)

theorem freeFmBorel_def :
    freeFmBorel (𝕜 := 𝕜) = fmBorelMat (FreeAlgebra.ι 𝕜 .y) (FreeAlgebra.ι 𝕜 .z) := by rfl

/-- Defining matrix Freidel--Maillet relation on `freeFmBorel` over `FreeAlgebra 𝕜 BorelGen`. -/
inductive FmBorelRel (q : 𝕜) :
    FreeAlgebra 𝕜 BorelGen → FreeAlgebra 𝕜 BorelGen → Prop
  | fm_bb (p r : Fin 2 × Fin 2) : FmBorelRel q
      (fmMatLhs q (freeFmBorel (𝕜 := 𝕜)) (freeFmBorel (𝕜 := 𝕜)) p r)
      (fmMatRhs q (freeFmBorel (𝕜 := 𝕜)) (freeFmBorel (𝕜 := 𝕜)) p r)

end FmRotEquitableApi

/-- Quotient `𝕜`-algebra on two generators `{Y, Z}` presented by the Freidel--Maillet matrix
equation for $\mathcal{K}_{\mathcal{B}} = \mathrm{fmBorelMat}\;Y\;Z$. -/
@[expose] def FmBorel (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (FmBorelRel (𝕜 := 𝕜) q)

section FmBorelApi

variable {𝕜 : Type*} [Field 𝕜]

/-- Ring structure on `FmBorel 𝕜 q`. -/
instance instRingFmBorel (q : 𝕜) : Ring (FmBorel 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (FmBorelRel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `FmBorel 𝕜 q`. -/
instance instAlgebraFmBorel (q : 𝕜) : Algebra 𝕜 (FmBorel 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (FmBorelRel (𝕜 := 𝕜) q)))

/-- Canonical quotient map from `FreeAlgebra 𝕜 BorelGen` to `FmBorel 𝕜 q`. -/
def fmBorelMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 BorelGen →ₐ[𝕜] FmBorel 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (FmBorelRel (𝕜 := 𝕜) q)

/-- Generator map for `FmBorel 𝕜 q`. -/
def fmBorelGenerator (q : 𝕜) (g : BorelGen) : FmBorel 𝕜 q :=
  fmBorelMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem fmBorelMkAlgHom_ι (q : 𝕜) (g : BorelGen) :
    fmBorelMkAlgHom q (FreeAlgebra.ι 𝕜 g) = fmBorelGenerator q g := by rfl

private lemma fmBorel_rel {q : 𝕜} {a b : FreeAlgebra 𝕜 BorelGen}
    (h : FmBorelRel (𝕜 := 𝕜) q a b) : fmBorelMkAlgHom q a = fmBorelMkAlgHom q b :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- Generator `Y` in `FmBorel 𝕜 q`. -/
abbrev fmBorelY (q : 𝕜) : FmBorel 𝕜 q := fmBorelGenerator q .y
/-- Generator `Z` in `FmBorel 𝕜 q`. -/
abbrev fmBorelZ (q : 𝕜) : FmBorel 𝕜 q := fmBorelGenerator q .z

/-- Generating Borel $K$-operator in `FmBorel 𝕜 q`. -/
def kFmBorel (q : 𝕜) : Matrix (Fin 2) (Fin 2) (FmBorel 𝕜 q) :=
  fmBorelMat (fmBorelY q) (fmBorelZ q)

theorem kFmBorel_def (q : 𝕜) : kFmBorel q = fmBorelMat (fmBorelY q) (fmBorelZ q) := by rfl

/-- Defining Freidel--Maillet matrix equation in `FmBorel 𝕜 q`. -/
theorem fmBorel_relation (q : 𝕜) :
    IsFreidelMailletPair ((algebraMap 𝕜 (FmBorel 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (FmBorel 𝕜 q)).mapMatrix (rZero q)) (kFmBorel q) (kFmBorel q) := by
  have hb : (fmBorelMkAlgHom q).mapMatrix freeFmBorel = kFmBorel q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [freeFmBorel_def, kFmBorel_def]
  exact isFreidelMailletPair_of_mkAlgHom_bh (fmBorelMkAlgHom q) hb hb
    (fun p r ↦ fmBorel_rel (FmBorelRel.fm_bb p r))

/-- Universal lift out of `FmBorel 𝕜 q`. -/
def fmBorelLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vy vz : B)
    (hbb : IsFreidelMailletPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 B).mapMatrix (rZero q)) (fmBorelMat vy vz) (fmBorelMat vy vz)) :
    FmBorel 𝕜 q →ₐ[𝕜] B :=
  let φ : FreeAlgebra 𝕜 BorelGen →ₐ[𝕜] B := FreeAlgebra.lift 𝕜 (fun | .y => vy | .z => vz)
  have hb : φ.mapMatrix freeFmBorel = fmBorelMat vy vz := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeFmBorel_def]
  RingQuot.liftAlgHom 𝕜 ⟨φ, fun _ _ ⟨p, r⟩ ↦ freeAlgLift_fm_entry_bh q φ hb hb hbb p r⟩

@[simp] theorem fmBorelLift_y {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vy vz : B) (hbb) :
    fmBorelLift q vy vz hbb (fmBorelY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem fmBorelLift_z {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vy vz : B) (hbb) :
    fmBorelLift q vy vz hbb (fmBorelZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra isomorphism between `FmBorel 𝕜 q` and `BorelAlg 𝕜 q`. -/
def fmBorelEquiv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FmBorel 𝕜 q ≃ₐ[𝕜] BorelAlg 𝕜 q :=
  let fwd : FmBorel 𝕜 q →ₐ[𝕜] BorelAlg 𝕜 q :=
    fmBorelLift q (borelY q) (borelZ q)
      ((isFreidelMailletPair_fmBorelMat_iff hq (borelY q) (borelZ q)).mpr
        (by rw [qComm_def]; exact borelY_mul_borelZ_sub hqd))
  let hyz : qComm q (fmBorelY q) (fmBorelZ q) = (q - q⁻¹) • (1 : FmBorel 𝕜 q) :=
    (isFreidelMailletPair_fmBorelMat_iff hq (fmBorelY q) (fmBorelZ q)).mp
      (by rw [← kFmBorel_def]; exact fmBorel_relation q)
  let bwd : BorelAlg 𝕜 q →ₐ[𝕜] FmBorel 𝕜 q :=
    borelLift q (fmBorelY q) (fmBorelZ q)
      (by rw [← qComm_def]; exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mpr hyz)
  AlgEquiv.ofAlgHom fwd bwd
    (by apply borel_hom_ext <;> (dsimp [fwd, bwd]; simp))
    (by
      apply RingQuot.ringQuot_ext' 𝕜; apply FreeAlgebra.hom_ext; funext g; cases g
      · change bwd (fwd (fmBorelY q)) = fmBorelY q; dsimp [fwd, bwd]; simp
      · change bwd (fwd (fmBorelZ q)) = fmBorelZ q; dsimp [fwd, bwd]; simp)

@[simp] theorem fmBorelEquiv_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmBorelEquiv hq hqd (fmBorelY q) = borelY q := fmBorelLift_y ..
@[simp] theorem fmBorelEquiv_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    fmBorelEquiv hq hqd (fmBorelZ q) = borelZ q := fmBorelLift_z ..

@[simp] theorem fmBorelEquiv_symm_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmBorelEquiv hq hqd).symm (borelY q) = fmBorelY q :=
  (fmBorelEquiv hq hqd).symm_apply_eq.mpr (fmBorelEquiv_y hq hqd).symm
@[simp] theorem fmBorelEquiv_symm_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmBorelEquiv hq hqd).symm (borelZ q) = fmBorelZ q :=
  (fmBorelEquiv hq hqd).symm_apply_eq.mpr (fmBorelEquiv_z hq hqd).symm

/-- Canonical homomorphism from `FmBorel 𝕜 q` into `Equitable 𝕜 q` sending `Y ↦ eqY q` and
`Z ↦ eqZ q`. -/
def fmBorelToEquitable {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    FmBorel 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
  (borelToEquitable q).comp (fmBorelEquiv hq hqd).toAlgHom

/-- The image of `FmBorel 𝕜 q` under `fmBorelToEquitable` equals `equitableBorel 𝕜 q`. -/
theorem fmBorelToEquitable_range {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (fmBorelToEquitable hq hqd).range = equitableBorel 𝕜 q := by
  rw [← borelToEquitable_range q]
  ext x
  simp only [fmBorelToEquitable, AlgHom.mem_range, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨fmBorelEquiv hq hqd a, ha⟩, fun ⟨b, hb⟩ ↦
    ⟨(fmBorelEquiv hq hqd).symm b, by simpa only [AlgEquiv.apply_symm_apply] using hb⟩⟩

end FmBorelApi

/-! ### 2. Modified $(R^{(0)})^{-1}$ Freidel--Maillet presentations -/

section ModifiedRZeroInvPresentations

variable {𝕜 : Type*} [Field 𝕜]

/-- Anti-diagonal Pauli matrix $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over a type `R`.
-/
def pauliFlipMat (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem pauliFlipMat_def (R : Type*) [Zero R] [One R] :
    pauliFlipMat R = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl
@[simp] theorem pauliFlipMat_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    pauliFlipMat R i j = if i = j then 0 else 1 := by rfl

/-- `pauliFlipMat` squares to the $2 \times 2$ identity matrix. -/
@[simp] theorem pauliFlipMat_mul_self (A : Type*) [Semiring A] :
    pauliFlipMat A * pauliFlipMat A = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliFlipMat_conj_invol {A : Type*} [Semiring A] (M : Matrix (Fin 2) (Fin 2) A) :
    pauliFlipMat A * (pauliFlipMat A * M * pauliFlipMat A) * pauliFlipMat A = M := by
  simp only [← Matrix.mul_assoc, pauliFlipMat_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, pauliFlipMat_mul_self, Matrix.mul_one]

private lemma mapMatrix_pauliFlip12 {A : Type*} [Semiring A] [Algebra 𝕜 A] :
    (algebraMap 𝕜 A).mapMatrix (leg1 (pauliFlipMat 𝕜) * leg2 (pauliFlipMat 𝕜)) =
      leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A) := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliFlip12_mul_self {A : Type*} [Semiring A] :
    (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) *
      (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) = 1 := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliFlip_rMatrix21 (c : 𝕜) :
    (leg1 (pauliFlipMat 𝕜) * leg2 (pauliFlipMat 𝕜)) * rMatrix21 c *
      (leg1 (pauliFlipMat 𝕜) * leg2 (pauliFlipMat 𝕜)) = rMatrix c := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliFlip_rZero (c : 𝕜) :
    (leg1 (pauliFlipMat 𝕜) * leg2 (pauliFlipMat 𝕜)) * rZero c *
      (leg1 (pauliFlipMat 𝕜) * leg2 (pauliFlipMat 𝕜)) = rZero c := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliFlip_leg1_conj {A : Type*} [Semiring A] (X : Matrix (Fin 2) (Fin 2) A) :
    (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) * leg1 X *
      (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) =
      leg1 (pauliFlipMat A * X * pauliFlipMat A) := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliFlip_leg2_conj {A : Type*} [Semiring A] (Y : Matrix (Fin 2) (Fin 2) A) :
    (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) * leg2 Y *
      (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) =
      leg2 (pauliFlipMat A * Y * pauliFlipMat A) := by
  ext p r; fin_cases p <;> fin_cases r <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma conj_fm_four_step {R : Type*} [Monoid R] (J R1 L1 R0 L2 R1' L1' R0' L2' : R)
    (hJ : J * J = 1) (hR1 : J * R1 * J = R1') (hL1 : J * L1 * J = L1')
    (hR0 : J * R0 * J = R0') (hL2 : J * L2 * J = L2')
    (hswap : R1 * L1 * R0 * L2 = L2 * R0 * L1 * R1) :
    R1' * L1' * R0' * L2' = L2' * R0' * L1' * R1' := by
  have hL : R1' * L1' * R0' * L2' = J * (R1 * L1 * R0 * L2) * J := by
    rw [← hR1, ← hL1, ← hR0, ← hL2]
    calc (J * R1 * J) * (J * L1 * J) * (J * R0 * J) * (J * L2 * J)
        = J * (R1 * (J * J) * L1 * (J * J) * R0 * (J * J) * L2) * J := by simp only [mul_assoc]
      _ = J * (R1 * L1 * R0 * L2) * J := by rw [hJ, mul_one, mul_one, mul_one]
  have hR : L2' * R0' * L1' * R1' = J * (L2 * R0 * L1 * R1) * J := by
    rw [← hL2, ← hR0, ← hL1, ← hR1]
    calc (J * L2 * J) * (J * R0 * J) * (J * L1 * J) * (J * R1 * J)
        = J * (L2 * (J * J) * R0 * (J * J) * L1 * (J * J) * R1) * J := by simp only [mul_assoc]
      _ = J * (L2 * R0 * L1 * R1) * J := by rw [hJ, mul_one, mul_one, mul_one]
  rw [hL, hR, hswap]

private lemma isFreidelMailletPair_pauliConj_imp {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (c : 𝕜) {X Y : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero c)) X Y) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (rZero c))
      (pauliFlipMat A * Y * pauliFlipMat A) (pauliFlipMat A * X * pauliFlipMat A) := by
  have hRR : (algebraMap 𝕜 A).mapMatrix (rMatrix q) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, ← rMatrixInv_def, rMatrix_mul_rMatrixInv q hq,
      map_one]
  have hRR' : (algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, ← rMatrixInv_def, rMatrixInv_mul_rMatrix q hq,
      map_one]
  have hR0 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rZero c)) =
      (algebraMap 𝕜 A).mapMatrix (rZero c) := by
    rw [RingHom.mapMatrix_apply, swapLeg_map, swapLeg_rZero]
  have hswap := h.swap_inv_left hRR hRR' hR0
  have hR21 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹)) =
      (algebraMap 𝕜 A).mapMatrix (rMatrix21 q⁻¹) := by
    rw [RingHom.mapMatrix_apply, swapLeg_map, ← rMatrix21_def]; rfl
  rw [hR21, isFreidelMailletPair_iff] at hswap
  have hR_conj : (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix21 q⁻¹) *
      (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) =
      (algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹) := by
    rw [← mapMatrix_pauliFlip12 (𝕜 := 𝕜), ← (algebraMap 𝕜 A).mapMatrix.map_mul,
      ← (algebraMap 𝕜 A).mapMatrix.map_mul, pauliFlip_rMatrix21]
  have hR0_conj : (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) *
      (algebraMap 𝕜 A).mapMatrix (rZero c) *
      (leg1 (pauliFlipMat A) * leg2 (pauliFlipMat A)) =
      (algebraMap 𝕜 A).mapMatrix (rZero c) := by
    rw [← mapMatrix_pauliFlip12 (𝕜 := 𝕜), ← (algebraMap 𝕜 A).mapMatrix.map_mul,
      ← (algebraMap 𝕜 A).mapMatrix.map_mul, pauliFlip_rZero]
  rw [isFreidelMailletPair_iff]
  exact conj_fm_four_step _ _ _ _ _ _ _ _ _ pauliFlip12_mul_self hR_conj
    (pauliFlip_leg1_conj Y) hR0_conj (pauliFlip_leg2_conj X) hswap

/-- Exact involutive duality between `(rMatrix q, rZeroInv q)` Freidel--Maillet pairs `(X, Y)` and
`(rMatrix q⁻¹, rZero q⁻¹)` Freidel--Maillet pairs `(J Y J, J X J)`. -/
theorem isFreidelMailletPair_rZeroInv_iff_pauliConj {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (X Y : Matrix (Fin 2) (Fin 2) A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) X Y ↔
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (rZero q⁻¹))
      (pauliFlipMat A * Y * pauliFlipMat A) (pauliFlipMat A * X * pauliFlipMat A) := by
  rw [rZeroInv_def]
  refine ⟨isFreidelMailletPair_pauliConj_imp hq q⁻¹, fun h ↦ ?_⟩
  have h' := isFreidelMailletPair_pauliConj_imp (inv_ne_zero hq) q⁻¹ h
  rw [inv_inv, pauliFlipMat_conj_invol X, pauliFlipMat_conj_invol Y] at h'
  exact h'

/-- Modified positive equitable $K$-operator ansatz `triUpperMat 1 vy 1` over a ring `A`. -/
def kEqPlusBisMat {A : Type*} [Ring A] (vy : A) : Matrix (Fin 2) (Fin 2) A := triUpperMat 1 vy 1

theorem kEqPlusBisMat_def {A : Type*} [Ring A] (vy : A) :
    kEqPlusBisMat vy = triUpperMat 1 vy 1 := by rfl
@[simp] theorem kEqPlusBisMat_00 {A : Type*} [Ring A] (vy : A) :
    kEqPlusBisMat vy 0 0 = 1 := by rfl
@[simp] theorem kEqPlusBisMat_01 {A : Type*} [Ring A] (vy : A) :
    kEqPlusBisMat vy 0 1 = vy := by rfl
@[simp] theorem kEqPlusBisMat_10 {A : Type*} [Ring A] (vy : A) :
    kEqPlusBisMat vy 1 0 = 0 := by rfl
@[simp] theorem kEqPlusBisMat_11 {A : Type*} [Ring A] (vy : A) :
    kEqPlusBisMat vy 1 1 = 1 := by rfl

/-- Modified negative equitable $K$-operator ansatz
$\begin{pmatrix} z & 1 \\ x z - 1 & x \end{pmatrix}$ over a ring `A`. -/
def kEqMinusBisMat {A : Type*} [Ring A] (vx vz : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => vz | 0, 1 => 1 | 1, 0 => vx * vz - 1 | 1, 1 => vx

theorem kEqMinusBisMat_def {A : Type*} [Ring A] (vx vz : A) :
    kEqMinusBisMat vx vz = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => vz | 0, 1 => 1 | 1, 0 => vx * vz - 1 | 1, 1 => vx := by rfl
@[simp] theorem kEqMinusBisMat_00 {A : Type*} [Ring A] (vx vz : A) :
    kEqMinusBisMat vx vz 0 0 = vz := by rfl
@[simp] theorem kEqMinusBisMat_01 {A : Type*} [Ring A] (vx vz : A) :
    kEqMinusBisMat vx vz 0 1 = 1 := by rfl
@[simp] theorem kEqMinusBisMat_10 {A : Type*} [Ring A] (vx vz : A) :
    kEqMinusBisMat vx vz 1 0 = vx * vz - 1 := by rfl
@[simp] theorem kEqMinusBisMat_11 {A : Type*} [Ring A] (vx vz : A) :
    kEqMinusBisMat vx vz 1 1 = vx := by rfl

/-- Ring homomorphisms commute entrywise with `Matrix.map` on `kEqMinusBisMat`. -/
@[simp] theorem map_kEqMinusBisMat {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (vx vz : A) :
    (kEqMinusBisMat vx vz).map f = kEqMinusBisMat (f vx) (f vz) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Modified positive equitable $K$-operator `kEqPlusBisMat (eqY q)` over `Equitable 𝕜 q`. -/
def kEqPlusBis (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) := kEqPlusBisMat (eqY q)

theorem kEqPlusBis_def (q : 𝕜) : kEqPlusBis q = kEqPlusBisMat (eqY q) := by rfl
@[simp] theorem kEqPlusBis_00 (q : 𝕜) : kEqPlusBis q 0 0 = 1 := by rfl
@[simp] theorem kEqPlusBis_01 (q : 𝕜) : kEqPlusBis q 0 1 = eqY q := by rfl
@[simp] theorem kEqPlusBis_10 (q : 𝕜) : kEqPlusBis q 1 0 = 0 := by rfl
@[simp] theorem kEqPlusBis_11 (q : 𝕜) : kEqPlusBis q 1 1 = 1 := by rfl

/-- Modified negative equitable $K$-operator `kEqMinusBisMat (eqX q) (eqZ q)` over
`Equitable 𝕜 q`. -/
def kEqMinusBis (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  kEqMinusBisMat (eqX q) (eqZ q)

theorem kEqMinusBis_def (q : 𝕜) : kEqMinusBis q = kEqMinusBisMat (eqX q) (eqZ q) := by rfl
@[simp] theorem kEqMinusBis_00 (q : 𝕜) : kEqMinusBis q 0 0 = eqZ q := by rfl
@[simp] theorem kEqMinusBis_01 (q : 𝕜) : kEqMinusBis q 0 1 = 1 := by rfl
@[simp] theorem kEqMinusBis_10 (q : 𝕜) : kEqMinusBis q 1 0 = eqX q * eqZ q - 1 := by rfl
@[simp] theorem kEqMinusBis_11 (q : 𝕜) : kEqMinusBis q 1 1 = eqX q := by rfl

/-- Two-sided invertibility of the `(1, 1)` entry of `kEqMinusBis q` with inverse `eqXInv q`. -/
theorem kEqMinusBis_11_mul_inv (q : 𝕜) :
    kEqMinusBis q 1 1 * eqXInv q = 1 ∧ eqXInv q * kEqMinusBis q 1 1 = 1 :=
  ⟨eqX_mul_eqXInv, eqXInv_mul_eqX⟩

private lemma pauliConj_triUpperMat {A : Type*} [Ring A] (a b d : A) :
    pauliFlipMat A * triUpperMat a b d * pauliFlipMat A = triLowerMat d b a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliConj_triLowerMat {A : Type*} [Ring A] (a c d : A) :
    pauliFlipMat A * triLowerMat a c d * pauliFlipMat A = triUpperMat d c a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliConj_kEqMinusBisMat {A : Type*} [Ring A] (vx vz : A) :
    pauliFlipMat A * kEqMinusBisMat vx vz * pauliFlipMat A = fmBorelMat vx vz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma qComm_inv_eq_iff {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (u v : A) :
    qComm q⁻¹ u v = (q⁻¹ - (q⁻¹)⁻¹) • (1 : A) ↔ qComm q v u = (q - q⁻¹) • (1 : A) := by
  rw [qComm_inv, inv_inv, show (q⁻¹ - q) • (1 : A) = -((q - q⁻¹) • (1 : A)) by
    rw [← neg_smul, neg_sub], neg_inj]

/-- Over any `𝕜`-algebra `A` with `q ≠ 0`, two-sided invertibility of `vx` together with the three
modified `(rMatrix q, rZeroInv q)` Freidel--Maillet equations on
`(kEqPlusBisMat vy, kEqMinusBisMat vx vz)` is equivalent to the equitable relations on
`(vx, vxInv, vy, vz)`. -/
theorem isFreidelMaillet_equitableBis_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (vx vxInv vy vz : A) :
    ((vx * vxInv = 1 ∧ vxInv * vx = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) (kEqPlusBisMat vy) (kEqPlusBisMat vy) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) (kEqMinusBisMat vx vz) (kEqMinusBisMat vx vz) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q)) (kEqPlusBisMat vy) (kEqMinusBisMat vx vz)) ↔
    ((vx * vxInv = 1 ∧ vxInv * vx = 1) ∧
      qComm q vx vy = (q - q⁻¹) • (1 : A) ∧
      qComm q vy vz = (q - q⁻¹) • (1 : A) ∧
      qComm q vz vx = (q - q⁻¹) • (1 : A)) := by
  refine and_congr_right' ?_
  rw [isFreidelMailletPair_rZeroInv_iff_pauliConj hq (kEqPlusBisMat vy) (kEqPlusBisMat vy),
    isFreidelMailletPair_rZeroInv_iff_pauliConj hq (kEqMinusBisMat vx vz) (kEqMinusBisMat vx vz),
    isFreidelMailletPair_rZeroInv_iff_pauliConj hq (kEqPlusBisMat vy) (kEqMinusBisMat vx vz),
    kEqPlusBisMat_def, pauliConj_triUpperMat, pauliConj_kEqMinusBisMat]
  have hinv := isFreidelMaillet_equitable_uninverted_iff (inv_ne_zero hq) vx vz vy
  rw [qComm_inv_eq_iff, qComm_inv_eq_iff, qComm_inv_eq_iff] at hinv
  exact ⟨fun ⟨hmm, hpp, hpm⟩ ↦ let ⟨hzx, hyz, hxy⟩ := hinv.mp ⟨hpp, hmm, hpm⟩; ⟨hxy, hyz, hzx⟩,
    fun ⟨hxy, hyz, hzx⟩ ↦ let ⟨hpp, hmm, hpm⟩ := hinv.mpr ⟨hzx, hyz, hxy⟩; ⟨hmm, hpp, hpm⟩⟩

/-- `(kEqPlusBis q, kEqMinusBis q)` satisfies all three modified `(rMatrix q, rZeroInv q)`
Freidel--Maillet equations over `Equitable 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMaillet_kEqBis {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqPlusBis q) (kEqPlusBis q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqMinusBis q) (kEqMinusBis q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZeroInv q)) (kEqPlusBis q) (kEqMinusBis q) :=
  ((isFreidelMaillet_equitableBis_iff hq (eqX q) (eqXInv q) (eqY q) (eqZ q)).mpr
    ⟨⟨eqX_mul_eqXInv, eqXInv_mul_eqX⟩, eq_qComm_eq_smul_one hqd⟩).2

/-- Repaired modified positive Chevalley $K$-operator ansatz
$\begin{pmatrix} 1 & (q - q^{-1}) f \\ 0 & 1 \end{pmatrix}$ over a `𝕜`-algebra `A`. -/
def kChevPlusBisMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    Matrix (Fin 2) (Fin 2) A :=
  triUpperMat 1 ((q - q⁻¹) • vf) 1

theorem kChevPlusBisMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    kChevPlusBisMat q vf = triUpperMat 1 ((q - q⁻¹) • vf) 1 := by rfl
@[simp] theorem kChevPlusBisMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    kChevPlusBisMat q vf 0 0 = 1 := by rfl
@[simp] theorem kChevPlusBisMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    kChevPlusBisMat q vf 0 1 = (q - q⁻¹) • vf := by rfl
@[simp] theorem kChevPlusBisMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    kChevPlusBisMat q vf 1 0 = 0 := by rfl
@[simp] theorem kChevPlusBisMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vf : A) :
    kChevPlusBisMat q vf 1 1 = 1 := by rfl

/-- Repaired modified negative Chevalley $K$-operator ansatz
$\begin{pmatrix} k^{-1} & 0 \\ -q(q - q^{-1}) e & k \end{pmatrix}$ over a `𝕜`-algebra `A`. -/
def kChevMinusBisMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    Matrix (Fin 2) (Fin 2) A :=
  triLowerMat vkInv (-(q * (q - q⁻¹)) • ve) vk

theorem kChevMinusBisMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    kChevMinusBisMat q vk vkInv ve = triLowerMat vkInv (-(q * (q - q⁻¹)) • ve) vk := by rfl
@[simp] theorem kChevMinusBisMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    kChevMinusBisMat q vk vkInv ve 0 0 = vkInv := by rfl
@[simp] theorem kChevMinusBisMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    kChevMinusBisMat q vk vkInv ve 0 1 = 0 := by rfl
@[simp] theorem kChevMinusBisMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    kChevMinusBisMat q vk vkInv ve 1 0 = -(q * (q - q⁻¹)) • ve := by rfl
@[simp] theorem kChevMinusBisMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (vk vkInv ve : A) :
    kChevMinusBisMat q vk vkInv ve 1 1 = vk := by rfl

/-- Repaired modified positive Chevalley $K$-operator over `Chevalley 𝕜 q`. -/
def kChevPlusBis (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) := kChevPlusBisMat q (chevF q)

theorem kChevPlusBis_def (q : 𝕜) : kChevPlusBis q = kChevPlusBisMat q (chevF q) := by rfl
@[simp] theorem kChevPlusBis_00 (q : 𝕜) : kChevPlusBis q 0 0 = 1 := by rfl
@[simp] theorem kChevPlusBis_01 (q : 𝕜) : kChevPlusBis q 0 1 = (q - q⁻¹) • chevF q := by rfl
@[simp] theorem kChevPlusBis_10 (q : 𝕜) : kChevPlusBis q 1 0 = 0 := by rfl
@[simp] theorem kChevPlusBis_11 (q : 𝕜) : kChevPlusBis q 1 1 = 1 := by rfl

/-- Repaired modified negative Chevalley $K$-operator
$\begin{pmatrix} K^{-1} & 0 \\ -q(q - q^{-1}) E & K \end{pmatrix}$ over `Chevalley 𝕜 q`. -/
def kChevMinusBis (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  kChevMinusBisMat q (chevK q) (chevKInv q) (chevE q)

theorem kChevMinusBis_def (q : 𝕜) :
    kChevMinusBis q = kChevMinusBisMat q (chevK q) (chevKInv q) (chevE q) := by rfl
@[simp] theorem kChevMinusBis_00 (q : 𝕜) : kChevMinusBis q 0 0 = chevKInv q := by rfl
@[simp] theorem kChevMinusBis_01 (q : 𝕜) : kChevMinusBis q 0 1 = 0 := by rfl
@[simp] theorem kChevMinusBis_10 (q : 𝕜) :
    kChevMinusBis q 1 0 = -(q * (q - q⁻¹)) • chevE q := by rfl
@[simp] theorem kChevMinusBis_11 (q : 𝕜) : kChevMinusBis q 1 1 = chevK q := by rfl

/-- Two-sided invertibility of the `(1, 1)` entry of `kChevMinusBis q` with inverse
`chevKInv q`. -/
theorem kChevMinusBis_11_mul_inv (q : 𝕜) :
    kChevMinusBis q 1 1 * chevKInv q = 1 ∧ chevKInv q * kChevMinusBis q 1 1 = 1 :=
  ⟨chevK_mul_chevKInv, chevKInv_mul_chevK⟩

/-- Over any `𝕜`-algebra `A` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, two-sided invertibility of `vk`
together with the three modified `(rMatrix q, rZeroInv q)` Freidel--Maillet equations on
`(kChevPlusBisMat q vf, kChevMinusBisMat q vk vkInv ve)` is equivalent to the Chevalley defining
relations of $U_q(\mathfrak{sl}_2)$ on `(ve, vf, vk, vkInv)`. -/
theorem isFreidelMaillet_chevalleyBis_iff {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (ve vf vk vkInv : A) :
    ((vk * vkInv = 1 ∧ vkInv * vk = 1) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q))
        (kChevPlusBisMat q vf) (kChevPlusBisMat q vf) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q))
        (kChevMinusBisMat q vk vkInv ve) (kChevMinusBisMat q vk vkInv ve) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 A).mapMatrix (rZeroInv q))
        (kChevPlusBisMat q vf) (kChevMinusBisMat q vk vkInv ve)) ↔
    ((vk * vkInv = 1 ∧ vkInv * vk = 1) ∧
      vk * ve * vkInv = q ^ 2 • ve ∧
      vk * vf * vkInv = q⁻¹ ^ 2 • vf ∧
      ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vk - vkInv)) := by
  refine and_congr_right fun ⟨hk, hk'⟩ ↦ ?_
  let e' : A := q • (vk * vf)
  let f' : A := q • (vkInv * ve)
  have hP : pauliFlipMat A * kChevPlusBisMat q vf * pauliFlipMat A =
      kChevMinusMat q⁻¹ vkInv e' := by
    rw [kChevPlusBisMat_def, pauliConj_triUpperMat, kChevMinusMat_def]; congr 1
    simp only [e', inv_inv, mul_smul_comm, smul_smul, ← mul_assoc vkInv vk, hk', one_mul]
    match_scalars; field_simp [hq]; ring
  have hM : pauliFlipMat A * kChevMinusBisMat q vk vkInv ve * pauliFlipMat A =
      kChevPlusMat q⁻¹ vk vkInv f' := by
    rw [kChevMinusBisMat_def, pauliConj_triLowerMat, kChevPlusMat_def]; congr 1
    simp only [f', inv_inv, mul_smul_comm, smul_smul, ← mul_assoc vk vkInv, hk, one_mul]
    match_scalars; ring
  rw [isFreidelMailletPair_rZeroInv_iff_pauliConj hq (kChevPlusBisMat q vf)
      (kChevPlusBisMat q vf),
    isFreidelMailletPair_rZeroInv_iff_pauliConj hq
      (kChevMinusBisMat q vk vkInv ve) (kChevMinusBisMat q vk vkInv ve),
    isFreidelMailletPair_rZeroInv_iff_pauliConj hq
      (kChevPlusBisMat q vf) (kChevMinusBisMat q vk vkInv ve), hP, hM]
  have hchev := isFreidelMaillet_chevalley_iff (inv_ne_zero hq)
    (inv_sub_inv_inv_ne_zero_bh hqd) e' f' vk vkInv
  have hke_iff : vk * e' * vkInv = q⁻¹ ^ 2 • e' ↔ vk * vf * vkInv = q⁻¹ ^ 2 • vf := by
    dsimp only [e']
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (q⁻¹ ^ 2) q, ← smul_smul]
    constructor <;> intro h
    · have h1 := congrArg (fun x ↦ vkInv * (q⁻¹ • x)) h
      simp only [smul_smul, mul_smul_comm, ← mul_assoc, hk', one_mul] at h1
      calc vk * vf * vkInv = (q⁻¹ * q) • (vk * vf * vkInv) := by rw [inv_mul_cancel₀ hq, one_smul]
        _ = (q⁻¹ * (q * q⁻¹ ^ 2)) • vf := by rw [h1, mul_assoc]
        _ = q⁻¹ ^ 2 • vf := by match_scalars; field_simp [hq]
    · rw [mul_assoc vk (vk * vf) vkInv, h, mul_smul_comm]
  have hkf_iff : vk * f' * vkInv = (q⁻¹)⁻¹ ^ 2 • f' ↔ vk * ve * vkInv = q ^ 2 • ve := by
    dsimp only [f']; rw [inv_inv]
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc vk vkInv, hk, one_mul,
      smul_smul, mul_comm (q ^ 2) q, ← smul_smul]
    constructor <;> intro h
    · have h1 := congrArg (fun x ↦ vk * (q⁻¹ • x)) h
      simp only [smul_smul, mul_smul_comm, ← mul_assoc, hk, one_mul] at h1
      calc vk * ve * vkInv = (q⁻¹ * q) • (vk * ve * vkInv) := by rw [inv_mul_cancel₀ hq, one_smul]
        _ = (q⁻¹ * (q * q ^ 2)) • ve := by rw [h1, mul_assoc]
        _ = q ^ 2 • ve := by match_scalars; field_simp [hq]
    · congr 1
      calc ve * vkInv = vkInv * (vk * ve * vkInv) := by
            rw [← mul_assoc vkInv (vk * ve), ← mul_assoc vkInv vk, hk', one_mul]
        _ = q ^ 2 • (vkInv * ve) := by rw [h, mul_smul_comm]
  have hef_iff : vk * ve * vkInv = q ^ 2 • ve → vk * vf * vkInv = q⁻¹ ^ 2 • vf →
      (e' * f' - f' * e' = (q⁻¹ - (q⁻¹)⁻¹)⁻¹ • (vk - vkInv) ↔
        ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vk - vkInv)) := fun hke hkf ↦ by
    have hef1 : e' * f' = vf * ve := by
      dsimp only [e', f']
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (vk * vf) vkInv ve, hkf,
        smul_mul_assoc, smul_smul, show q * q * q⁻¹ ^ 2 = 1 by field_simp [hq], one_smul]
    have hek : vkInv * ve * vk = q⁻¹ ^ 2 • ve := by
      calc vkInv * ve * vk = vkInv * (q⁻¹ ^ 2 • (vk * ve * vkInv)) * vk := by
            rw [hke, smul_smul, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul]
        _ = q⁻¹ ^ 2 • ve := by
            rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc vkInv, ← mul_assoc vkInv, hk',
              one_mul, mul_assoc, hk', mul_one]
    have hef2 : f' * e' = ve * vf := by
      dsimp only [e', f']
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc (vkInv * ve) vk vf, hek,
        smul_mul_assoc, smul_smul, show q * q * q⁻¹ ^ 2 = 1 by field_simp [hq], one_smul]
    rw [hef1, hef2, inv_inv, show vf * ve - ve * vf = -(ve * vf - vf * ve) by abel,
      show (q⁻¹ - q)⁻¹ = -(q - q⁻¹)⁻¹ by rw [← neg_sub, inv_neg], neg_smul, neg_inj]
  constructor
  · rintro ⟨hmm, hpp, hpm⟩
    rcases (hchev.mp ⟨⟨hk, hk'⟩, hpp, hmm, hpm⟩).2 with ⟨h1, h2, h3⟩
    have hkf := hke_iff.mp h1
    have hke := hkf_iff.mp h2
    exact ⟨hke, hkf, (hef_iff hke hkf).mp h3⟩
  · rintro ⟨hke, hkf, hef⟩
    rcases (hchev.mpr ⟨⟨hk, hk'⟩, hke_iff.mpr hkf, hkf_iff.mpr hke,
      (hef_iff hke hkf).mpr hef⟩).2 with ⟨hpp, hmm, hpm⟩
    exact ⟨hmm, hpp, hpm⟩

/-- `(kChevPlusBis q, kChevMinusBis q)` satisfies all three modified `(rMatrix q, rZeroInv q)`
Freidel--Maillet equations over `Chevalley 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMaillet_kChevBis {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
        (kChevPlusBis q) (kChevPlusBis q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
        (kChevMinusBis q) (kChevMinusBis q) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix q))
        ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
        (kChevPlusBis q) (kChevMinusBis q) :=
  ((isFreidelMaillet_chevalleyBis_iff hq hqd
    (chevE q) (chevF q) (chevK q) (chevKInv q)).mpr
    ⟨⟨chevK_mul_chevKInv, chevKInv_mul_chevK⟩, chev_k_mul_e_mul_kInv q,
      chev_k_mul_f_mul_kInv q, chevE_mul_chevF_sub⟩).2

/-- Literal printed negative Chevalley $K$-operator
$\begin{pmatrix} K^{-1} & 0 \\ -q(q - q^{-1}) K E & K \end{pmatrix}$ over `Chevalley 𝕜 q`. -/
def kChevMinusBisLiteral (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  triLowerMat (chevKInv q) (-(q * (q - q⁻¹)) • (chevK q * chevE q)) (chevK q)

theorem kChevMinusBisLiteral_def (q : 𝕜) :
    kChevMinusBisLiteral q =
      triLowerMat (chevKInv q) (-(q * (q - q⁻¹)) • (chevK q * chevE q)) (chevK q) := by rfl
@[simp] theorem kChevMinusBisLiteral_00 (q : 𝕜) :
    kChevMinusBisLiteral q 0 0 = chevKInv q := by rfl
@[simp] theorem kChevMinusBisLiteral_01 (q : 𝕜) : kChevMinusBisLiteral q 0 1 = 0 := by rfl
@[simp] theorem kChevMinusBisLiteral_10 (q : 𝕜) :
    kChevMinusBisLiteral q 1 0 = -(q * (q - q⁻¹)) • (chevK q * chevE q) := by rfl
@[simp] theorem kChevMinusBisLiteral_11 (q : 𝕜) : kChevMinusBisLiteral q 1 1 = chevK q := by rfl

/-- Over `Chevalley 𝕜 q`, for every `q ≠ 0` with `q - q⁻¹ ≠ 0`, the literal matrix
`kChevMinusBisLiteral q` with `(1, 0)` entry `-(q * (q - q⁻¹)) • (chevK q * chevE q)` fails the
mixed modified Freidel--Maillet equation with `kChevPlusBis q`. -/
theorem not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral {q : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    ¬ IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZeroInv q))
      (kChevPlusBis q) (kChevMinusBisLiteral q) := by
  intro h
  let ρ := chevalleyLadderRep hq hqd 1
  have hP : ρ.toRingHom.mapMatrix (kChevPlusBis q) =
      triUpperMat 1 ((q - q⁻¹) • ρ (chevF q)) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hM : ρ.toRingHom.mapMatrix (kChevMinusBisLiteral q) =
      triLowerMat (ρ (chevKInv q)) (-(q * (q - q⁻¹)) • (ρ (chevK q) * ρ (chevE q)))
        (ρ (chevK q)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hmap := h.map ρ.toRingHom
  rw [mapMatrix_algebraMap_comp_bh, mapMatrix_algebraMap_comp_bh, hP, hM,
    isFreidelMailletPair_iff] at hmap
  have hentry := congrArg (fun M ↦ M (0, 1) (1, 0) 0 0) hmap
  simp only [ρ, chevalleyLadderRep_one_k hq hqd, chevalleyLadderRep_one_kInv hq hqd,
    chevalleyLadderRep_one_e hq hqd, chevalleyLadderRep_one_f hq hqd] at hentry
  have hentry' : q * ((q - q⁻¹) * q⁻¹) = (q - q⁻¹) * (q * q) +
      -(q * (q - q⁻¹) * (q * (q - q⁻¹))) := by
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one] using hentry
  have hsub := sub_eq_zero.mpr hentry'
  have hne : q * ((q - q⁻¹) * q⁻¹) -
      ((q - q⁻¹) * (q * q) + -(q * (q - q⁻¹) * (q * (q - q⁻¹)))) ≠ 0 := by
    rw [show q * ((q - q⁻¹) * q⁻¹) -
        ((q - q⁻¹) * (q * q) + -(q * (q - q⁻¹) * (q * (q - q⁻¹)))) =
        q * (q - 1) * (q - q⁻¹) ^ 2 by field_simp [hq]; ring]
    exact mul_ne_zero (mul_ne_zero hq (sub_one_ne_zero_bh hqd)) (pow_ne_zero 2 hqd)
  exact absurd hsub hne

/-- Concrete disproof over `Chevalley ℂ 2` of `kChevMinusBisLiteral 2`. -/
theorem not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_two :
    ¬ IsFreidelMailletPair ((algebraMap ℂ (Chevalley ℂ 2)).mapMatrix (rMatrix 2))
      ((algebraMap ℂ (Chevalley ℂ 2)).mapMatrix (rZeroInv 2))
      (kChevPlusBis 2) (kChevMinusBisLiteral 2) :=
  not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral two_ne_zero (by norm_num)

end ModifiedRZeroInvPresentations

end Papers.arxiv_2106_11715
