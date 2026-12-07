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
public import Papers.arxiv_2106_11715.IntertwinersAndKMatrices
public import Papers.arxiv_2106_11715.SpectralSpecializations

import Mathlib.Tactic

/-!
# Non-Symmetric Spectral Decomposition and Spin-$0$, Spin-$1/2$ $K$-Matrices

This module formalizes Subsections 4.1 (`\label{simil}`--`\label{REns}`, `(4.28)`--`(4.33)`) and
4.2 (`\label{FMscalu}`--`\label{KBXmatu}`, `(4.34)`--`(4.38)`) of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 1773--1871) under standard Lean axioms.

## Main declarations

* `rMatrixNonSymm_eq_sub_rMatrix21Inv`, `rMatrixNonSymm_entries`,
  `similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral`,
  `rMatrixSpectral_eq_inv_simil_rMatrixNonSymm`, `specNSGrad`,
  `rMatrixNonSymm_yangBaxter`, `isRTTPair_rMatrixNonSymm_iff_specNSGrad`,
  `isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad`: non-symmetric $R$-matrix
  $R^{ns}(u) = u R - u^{-1} R_{21}^{-1}$, literal disproof and exact repairs of `(4.29)`,
  Yang--Baxter equation for $R^{ns}$, and similarity transport of RTT and Freidel--Maillet pairs.
* `laxNSQuot`, `laxNSQuot_ne_literal_formula`, `laxNSQuot_ne_lPlusQuot_sub_lMinusQuot`,
  `gaugeDiagQ`, `gaugeDiagQ_conj_laxNSQuot`, `isRTTPair_laxNSQuot`,
  `rMatrixNonSymm_rtt_expansion`, `isRTTPair_rMatrixNonSymm_decomp_iff`,
  `isRTTPair_rMatrixNonSymm_frtQuot_iff`: non-symmetric Lax operator decomposition, disproof and
  exact gauge repair of the compiled $\mathcal{L}^{ns}(u)$ formula, and equivalence between the
  spectral non-symmetric RTT equation and the FRT relations `(3.3)`--`(3.5)`.
* `kEqNS`, `kEqNS_eq_decomp`, `kChevNS`, `kChevNS_ne_decomp`, `gaugeDiagQ_conj_kChevNS`,
  `rMatrix_sub_rMatrix21Inv`, `rMatrix_fm_cross_eq_of_fmpm_rmkmkp`, `rMatrixNonSymm_fm_expansion`,
  `isFreidelMailletPair_rMatrixNonSymm_decomp_iff`, `isFreidelMailletNonSymm_chevalley_iff`,
  `isFreidelMailletNonSymm_equitable_iff`: equitable and gauge-repaired Chevalley decompositions
  $\mathcal{K}^{ns}(u) = u q \mathcal{K}^+ - u^{-1} \mathcal{K}^-$, derivation of `(4.33)` from
  `(3.37)` and `(3.41)`, 7-equation expansion of `(4.32)`, and Freidel--Maillet presentation
  equivalences.
* `isScalarFreidelMailletPair_spectral_of_algHom`,
  `isScalarFreidelMailletPair_chevalleyLadderSpectral`,
  `isScalarFreidelMailletPair_equitableLadderSpectral`,
  `isScalarFreidelMailletPair_tauCetiLadderSpectral`, `kEqSpectralSpinZero`,
  `finOneMatAlgEquiv`, `chevalleyLadderRep_zero_kChevSpectral`,
  `equitableLadderRep_zero_kEqSpectral`, `kChevSpectralSpinHalf`, `kEqSpectralSpinHalf`,
  `kBorelXSpectralSpinHalf`, `chevalleyLadderRep_one_kChevSpectral`,
  `equitableLadderRep_one_kEqSpectral`, `equitableLadderRep_one_kBorelXSpectral`,
  `isScalarFreidelMailletPair_spinHalf_spectral`: general ladder-representation spectral
  $K$-matrices and explicit spin-$0$ and spin-$1/2$ $K$-matrices solving `(4.34)`.

## Source correspondence

Corresponds to `main.tex` lines 1773--1871:

* Equations `(4.28)`--`(4.29)` (`\label{simil}`, `main.tex:1775--1789`):
  `rMatrixNonSymm_eq_sub_rMatrix21Inv`, `rMatrixNonSymm_entries`,
  `similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral`,
  `rMatrixSpectral_eq_inv_simil_rMatrixNonSymm`, `specNSGrad`, `rMatrixNonSymm_yangBaxter`,
  `isRTTPair_rMatrixNonSymm_iff_specNSGrad`,
  `isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad`.
* Non-symmetric Lax decomposition and FRT equivalence (`main.tex:1791--1793`):
  `laxNSQuot`, `laxNSQuot_ne_literal_formula`, `laxNSQuot_ne_lPlusQuot_sub_lMinusQuot`,
  `gaugeDiagQ`, `gaugeDiagQ_conj_laxNSQuot`, `isRTTPair_laxNSQuot`,
  `rMatrixNonSymm_rtt_expansion`, `isRTTPair_rMatrixNonSymm_decomp_iff`,
  `isRTTPair_rMatrixNonSymm_frtQuot_iff`.
* Equations `(4.30)`--`(4.33)` (`\label{REns}`, `main.tex:1794--1822`):
  `kEqNS`, `kEqNS_eq_decomp`, `kChevNS`, `kChevNS_ne_decomp`, `gaugeDiagQ_conj_kChevNS`,
  `rMatrix_sub_rMatrix21Inv`, `rMatrix_fm_cross_eq_of_fmpm_rmkmkp`, `rMatrixNonSymm_fm_expansion`,
  `isFreidelMailletPair_rMatrixNonSymm_decomp_iff`, `isFreidelMailletPair_kEqNS`,
  `isFreidelMailletPair_kChevNS`, `isFreidelMailletNonSymm_chevalley_iff`,
  `isFreidelMailletNonSymm_equitable_iff`.
* Subsection 4.2 (`\label{FMscalu}`--`\label{KBXmatu}`, `main.tex:1823--1871`):
  `isScalarFreidelMailletPair_spectral_of_algHom`,
  `isScalarFreidelMailletPair_chevalleyLadderSpectral`,
  `isScalarFreidelMailletPair_equitableLadderSpectral`,
  `isScalarFreidelMailletPair_tauCetiLadderSpectral`, `kEqSpectralSpinZero`,
  `finOneMatAlgEquiv`, `chevalleyLadderRep_zero_kChevSpectral`,
  `equitableLadderRep_zero_kEqSpectral`, `isFreidelMailletPair_kEqSpectralSpinZero`,
  `kChevSpectralSpinHalf`, `kEqSpectralSpinHalf`, `kBorelXSpectralSpinHalf`,
  `chevalleyLadderRep_one_kChevSpectral`, `equitableLadderRep_one_kEqSpectral`,
  `equitableLadderRep_one_kBorelXSpectral`, `isScalarFreidelMailletPair_spinHalf_spectral`.

## Formalization Notes

* Equation `(4.29)` (`\label{simil}`, `main.tex:1784`): the compiled text writes
  $R_{12}(u/v) = \mathcal{M}(u)_1 \mathcal{M}(v)_2 R^{ns}_{12}(u/v) \mathcal{M}(v)_2^{-1}
  \mathcal{M}(u)_1^{-1}$ with $\mathcal{M}(u) = \mathrm{diag}(u^{1/2}, u^{-1/2})$. Conjugating
  $R^{ns}_{12}(u/v)$ in that direction multiplies entry `((0, 1), (1, 0))` by $u / v$, giving
  $(u / v)^2 (q - q^{-1})$ rather than $q - q^{-1}$ whenever $(u / v)^2 \ne 1$ and
  $q - q^{-1} \ne 0$ (`similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral`). The similarity
  transformation acts in the opposite direction:
  $R^{ns}_{12}(u/v) = \mathcal{M}(u)_1 \mathcal{M}(v)_2 R_{12}(u/v) \mathcal{M}(v)_2^{-1}
  \mathcal{M}(u)_1^{-1}$ (`rMatrixNonSymm_eq_simil`), equivalently
  $R_{12}(u/v) = \mathcal{M}(u)_1^{-1} \mathcal{M}(v)_2^{-1} R^{ns}_{12}(u/v) \mathcal{M}(v)_2
  \mathcal{M}(u)_1$ (`rMatrixSpectral_eq_inv_simil_rMatrixNonSymm`).
* Compiled formula for $\mathcal{L}^{ns}(u)$ (`main.tex:1791`): the compiled text states that
  $\mathcal{L}^{ns}(u) = \mathcal{M}(u) \mathcal{L}(u) \mathcal{M}(u)^{-1}$ equals
  $u q^{1/2} \mathcal{L}^+ - u^{-1/2} q^{-1/2} \mathcal{L}^-$. In `UqGl2Quot 𝕜 q`, the diagonal
  entries of $\mathcal{M}(u) \mathcal{L}(u) \mathcal{M}(u)^{-1}$ are $u K^{\pm 1/2} -
  u^{-1} K^{\mp 1/2}$ (exponent $u^{-1}$, not $u^{-1/2}$, and no $q^{\pm 1/2}$ scalars), while
  the off-diagonal entries differ from $u \mathcal{L}^+ - u^{-1} \mathcal{L}^-$ by conjugation by
  $\mathrm{diag}(1, q)$ (`laxNSQuot_ne_literal_formula`,
  `laxNSQuot_ne_lPlusQuot_sub_lMinusQuot`). Conjugating by $\mathrm{diag}(1, q)$ yields the
  exact identity $\mathrm{diag}(1, q) \mathcal{L}^{ns}(u) \mathrm{diag}(1, q^{-1}) =
  u \mathcal{L}^+|_{U'_q(\mathfrak{sl}_2)} - u^{-1} \mathcal{L}^-|_{U'_q(\mathfrak{sl}_2)}$
  (`gaugeDiagQ_conj_laxNSQuot`), which satisfies the non-symmetric RTT equation and encodes
  the FRT relations `(3.3)`--`(3.5)`.
* Equations `(4.30)`--`(4.31)` (`main.tex:1795--1805`) for $\mathcal{K}_c(u)$: while
  $\mathcal{M}(u) \mathcal{K}_e(u) \mathcal{M}(u)^{-1} = u q \mathcal{K}_e^+ - u^{-1}
  \mathcal{K}_e^-$ holds verbatim (`kEqNS_eq_decomp`), for $\mathcal{K}_c(u)$ the matrix
  $\mathcal{M}(u) \mathcal{K}_c(u) \mathcal{M}(u)^{-1}$ differs from $u q \mathcal{K}_c^+ -
  u^{-1} \mathcal{K}_c^-$ on its off-diagonal entries by a factor of $q$ (`kChevNS_ne_decomp`,
  matching the $\mathrm{diag}(1, q)$ gauge mismatch of `(4.27)`). Conjugating by $\mathrm{diag}(1,
  q)$ recovers $(u q) \mathcal{K}_c^+ - u^{-1} \mathcal{K}_c^-$ on the nose
  (`gaugeDiagQ_conj_kChevNS`), and both forms satisfy `(4.32)`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases_dec (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fm_rMatrix21Inv_of_rMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} (hM : swapLeg M = M)
    {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) M K K') :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹) M K' K := by
  have hRR : (algebraMap 𝕜 A).mapMatrix (rMatrix q) *
      (algebraMap 𝕜 A).mapMatrix (rMatrixInv q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrix_mul_rMatrixInv q hq, map_one]
  have hRR' : (algebraMap 𝕜 A).mapMatrix (rMatrixInv q) *
      (algebraMap 𝕜 A).mapMatrix (rMatrix q) = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrixInv_mul_rMatrix q hq, map_one]
  have hswap := h.swap_inv_left hRR hRR' hM
  have hR21 : swapLeg ((algebraMap 𝕜 A).mapMatrix (rMatrixInv q)) =
      (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ := by
    rw [rMatrix21_inv_eq hq, ← swapLeg_eq_permMatrix_mul, RingHom.mapMatrix_apply, swapLeg_map]
    rfl
  rwa [hR21] at hswap

/-! ### 1. Non-symmetric spectral $R$-matrix and similarity transformation -/

section NonSymmetricRMatrix

variable {𝕜 : Type*} [Field 𝕜]

/-- Expression of `rMatrixNonSymm q u` directly in terms of `(rMatrix21 q)⁻¹` when `q ≠ 0`. -/
theorem rMatrixNonSymm_eq_sub_rMatrix21Inv {q : 𝕜} (hq : q ≠ 0) (u : 𝕜) :
    rMatrixNonSymm q u = u • rMatrix q - u⁻¹ • (rMatrix21 q)⁻¹ := by
  rw [rMatrixNonSymm_def, rMatrix21_inv_eq hq, ← swapLeg_eq_permMatrix_mul]

/-- Explicit $4 \times 4$ entries of `rMatrixNonSymm q u`. -/
theorem rMatrixNonSymm_entries (q u : 𝕜) :
    rMatrixNonSymm q u (0, 0) (0, 0) = u * q - u⁻¹ * q⁻¹ ∧
    rMatrixNonSymm q u (0, 1) (0, 1) = u - u⁻¹ ∧
    rMatrixNonSymm q u (0, 1) (1, 0) = u * (q - q⁻¹) ∧
    rMatrixNonSymm q u (1, 0) (0, 1) = u⁻¹ * (q - q⁻¹) ∧
    rMatrixNonSymm q u (1, 0) (1, 0) = u - u⁻¹ ∧
    rMatrixNonSymm q u (1, 1) (1, 1) = u * q - u⁻¹ * q⁻¹ ∧
    (∀ p r : Fin 2 × Fin 2, p ≠ r → p ≠ r.swap → rMatrixNonSymm q u p r = 0) := by
  refine ⟨by simp, by simp, by simp, ?_, by simp, by simp, fun p r hpr hps ↦ ?_⟩
  · simp; ring
  · have h01 : ¬(p = (0, 1) ∧ r = (1, 0)) := fun h ↦ hps (by rw [h.1, h.2]; rfl)
    have h10 : ¬(p.swap = (0, 1) ∧ r.swap = (1, 0)) := fun h ↦
      hps (Prod.swap_injective (by rw [h.1, h.2]; rfl))
    simp [hpr, h01, Prod.swap_injective.ne hpr, h10]

/-- Disproof of the reversed literal similarity direction: conjugating `rMatrixNonSymm q (u / v)`
by `leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf)` does not equal
`rMatrixSpectral q (u / v)` whenever `q - q⁻¹ ≠ 0` and `(u / v) ^ 2 ≠ 1`. -/
theorem similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral {q u v uHalf vHalf : 𝕜}
    (hqd : q - q⁻¹ ≠ 0) (huv : (u / v) ^ 2 ≠ 1) (huHalf : uHalf ^ 2 = u)
    (hvHalf : vHalf ^ 2 = v) :
    leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf) * rMatrixNonSymm q (u / v) *
        leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹) ≠
      rMatrixSpectral q (u / v) := by
  intro heq
  have hentry := congrFun (congrFun heq (0, 1)) (1, 0)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    similMatrix_apply, rMatrixNonSymm_apply, rMatrixSpectral_apply, rMatrix_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
    and_self, and_false, false_and, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    inv_inv, and_true] at hentry
  have hlhs : uHalf * vHalf⁻¹ * ((u / v) * (q - q⁻¹)) * vHalf⁻¹ * uHalf =
      (u / v) ^ 2 * (q - q⁻¹) := by
    rw [show uHalf * vHalf⁻¹ * ((u / v) * (q - q⁻¹)) * vHalf⁻¹ * uHalf =
      uHalf ^ 2 * (vHalf ^ 2)⁻¹ * ((u / v) * (q - q⁻¹)) by ring, huHalf, hvHalf,
      ← div_eq_mul_inv, sq]; ring
  rw [hlhs] at hentry
  rcases mul_eq_zero.mp (by rw [sub_mul, one_mul, hentry, sub_self] :
    ((u / v) ^ 2 - 1) * (q - q⁻¹) = 0) with h1 | h2
  exacts [huv (sub_eq_zero.mp h1), hqd h2]

/-- Exact inverse similarity transformation recovering `rMatrixSpectral q (u / v)` from
`rMatrixNonSymm q (u / v)`. -/
theorem rMatrixSpectral_eq_inv_simil_rMatrixNonSymm {q u v uHalf vHalf : 𝕜}
    (hq : q ≠ 0) (huHalf : uHalf ≠ 0) (hvHalf : vHalf ≠ 0) (hu : uHalf ^ 2 = u)
    (hv : vHalf ^ 2 = v) :
    rMatrixSpectral q (u / v) =
      leg1 (similMatrix uHalf⁻¹) * leg2 (similMatrix vHalf⁻¹) * rMatrixNonSymm q (u / v) *
        leg2 (similMatrix vHalf) * leg1 (similMatrix uHalf) := by
  have hL : leg1 (similMatrix uHalf⁻¹) * leg1 (similMatrix uHalf) = 1 := by
    rw [← leg1_mul, similMatrix_inv_mul uHalf huHalf, leg1_one]
  have hR : leg2 (similMatrix vHalf⁻¹) * leg2 (similMatrix vHalf) = 1 := by
    rw [← leg2_mul, similMatrix_inv_mul vHalf hvHalf, leg2_one]
  have h12 : leg1 (similMatrix uHalf⁻¹) * leg2 (similMatrix vHalf⁻¹) *
      (leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf)) = 1 := by
    rw [Matrix.mul_assoc (leg1 _), ← Matrix.mul_assoc (leg2 _),
      (leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun _ _ _ _ ↦ mul_comm _ _).symm,
      Matrix.mul_assoc, hR, Matrix.mul_one, hL]
  have h21 : leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹) *
      (leg2 (similMatrix vHalf) * leg1 (similMatrix uHalf)) = 1 := by
    rw [Matrix.mul_assoc (leg2 _), ← Matrix.mul_assoc (leg1 _),
      leg1_mul_leg2_eq_leg2_mul_leg1 _ _ fun _ _ _ _ ↦ mul_comm _ _,
      Matrix.mul_assoc, hL, Matrix.mul_one, hR]
  rw [rMatrixNonSymm_eq_simil q u v uHalf vHalf hq huHalf hvHalf hu hv]
  calc rMatrixSpectral q (u / v)
      = (leg1 (similMatrix uHalf⁻¹) * leg2 (similMatrix vHalf⁻¹)) *
          (leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf)) * rMatrixSpectral q (u / v) *
          ((leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹)) *
            (leg2 (similMatrix vHalf) * leg1 (similMatrix uHalf))) := by
        rw [h12, h21, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Square-root-free spectral grading operator conjugating `M` by `diag(u^{1/2}, u^{-1/2})`:
keeps diagonal entries unchanged, scales `(0, 1)` by `u`, and scales `(1, 0)` by `u⁻¹`. -/
def specNSGrad {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜) (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => M 0 0 | 0, 1 => u • M 0 1 | 1, 0 => u⁻¹ • M 1 0 | 1, 1 => M 1 1

/-- Definitional unfolding of `specNSGrad`. -/
theorem specNSGrad_def {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) :
    specNSGrad u M = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => M 0 0 | 0, 1 => u • M 0 1 | 1, 0 => u⁻¹ • M 1 0 | 1, 1 => M 1 1 := by rfl

@[simp] theorem specNSGrad_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) : specNSGrad u M 0 0 = M 0 0 := by rfl
@[simp] theorem specNSGrad_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) : specNSGrad u M 0 1 = u • M 0 1 := by rfl
@[simp] theorem specNSGrad_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) : specNSGrad u M 1 0 = u⁻¹ • M 1 0 := by rfl
@[simp] theorem specNSGrad_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) : specNSGrad u M 1 1 = M 1 1 := by rfl

/-- When `uHalf ^ 2 = u` and `uHalf ≠ 0`, `specNSGrad u M` equals the similarity conjugation
`similMatrix uHalf * M * similMatrix uHalf⁻¹`. -/
theorem specNSGrad_eq_similMatrix_conj {A : Type*} [Ring A] [Algebra 𝕜 A] {u uHalf : 𝕜}
    (hu0 : uHalf ≠ 0) (hu : uHalf ^ 2 = u) (M : Matrix (Fin 2) (Fin 2) A) :
    specNSGrad u M =
      (algebraMap 𝕜 A).mapMatrix (similMatrix uHalf) * M *
        (algebraMap 𝕜 A).mapMatrix (similMatrix uHalf⁻¹) := by
  subst hu; ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply,
    similMatrix_apply, Fin.isValue]
  rcases fin2_cases_dec i with rfl | rfl <;> rcases fin2_cases_dec j with rfl | rfl <;>
    simp [← Algebra.commutes, ← Algebra.smul_def, smul_smul, hu0, sq, inv_mul_cancel₀,
      mul_inv_cancel₀]

/-- Scalar-algebra homomorphisms commute with `specNSGrad`. -/
theorem mapMatrix_specNSGrad {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B]
    (φ : A →ₐ[𝕜] B) (u : 𝕜) (M : Matrix (Fin 2) (Fin 2) A) :
    φ.mapMatrix (specNSGrad u M) = specNSGrad u (φ.mapMatrix M) := by
  ext i j; rcases fin2_cases_dec i with rfl | rfl <;>
    rcases fin2_cases_dec j with rfl | rfl <;> simp

private def gradFac (u : 𝕜) (i j : Fin 2) : 𝕜 :=
  if i = j then 1 else if i = 0 then u else u⁻¹

private lemma gradFac_one (a b : Fin 2) : gradFac (1 : 𝕜) a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [gradFac]

private lemma gradFac_mul (u : 𝕜) (hu : u ≠ 0) (i k j : Fin 2) :
    gradFac u i k * gradFac u k j = gradFac u i j := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [gradFac, hu]

private lemma gradFac_ne_zero (u : 𝕜) (hu : u ≠ 0) (i j : Fin 2) : gradFac u i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp [gradFac, hu]

private lemma specNSGrad_entry {A : Type*} [Ring A] [Algebra 𝕜 A] (u : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    specNSGrad u M i j = gradFac u i j • M i j := by
  fin_cases i <;> fin_cases j <;> simp [gradFac]

private lemma rMatrixNonSymm_entry_vs_rMatrixSpectral (q u v : 𝕜) (a b c d : Fin 2) :
    rMatrixNonSymm q (u / v) (a, b) (c, d) =
      (gradFac u a c * gradFac v b d) * rMatrixSpectral q (u / v) (a, b) (c, d) := by
  rcases fin2_cases_dec a with rfl | rfl <;> rcases fin2_cases_dec b with rfl | rfl <;>
    rcases fin2_cases_dec c with rfl | rfl <;> rcases fin2_cases_dec d with rfl | rfl <;>
    simp only [gradFac, rMatrixNonSymm_apply, rMatrixSpectral_apply, rMatrix_apply,
      Prod.mk.injEq, Prod.swap_prod_mk, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
      and_false, ↓reduceIte, mul_one, mul_zero, sub_zero, sub_self, mul_inv, inv_inv, and_true,
      div_eq_mul_inv] <;> ring

private lemma rMatrixNonSymm_entry_vs_rMatrixSpectral_one (q u : 𝕜) (a b c d : Fin 2) :
    rMatrixNonSymm q u (a, b) (c, d) =
      gradFac u a c * rMatrixSpectral q u (a, b) (c, d) := by
  simpa only [div_one, gradFac_one, mul_one] using
    rMatrixNonSymm_entry_vs_rMatrixSpectral q u 1 a b c d

/-- `rMatrixNonSymm` satisfies the spectral Yang--Baxter equation when `q, u, v ≠ 0`. -/
theorem rMatrixNonSymm_yangBaxter {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    embed12 (rMatrixNonSymm q (u / v)) * embed13Pair (rMatrixNonSymm q u) *
        embed23Pair (rMatrixNonSymm q v) =
      embed23Pair (rMatrixNonSymm q v) * embed13Pair (rMatrixNonSymm q u) *
        embed12 (rMatrixNonSymm q (u / v)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  have hybe := congrFun (congrFun (rMatrixSpectral_ybe q u v hq hu hv) (a, b, c)) (d, e, f)
  have hL : (embed12 (ι := Fin 2) (rMatrixNonSymm q (u / v)) *
        embed13Pair (rMatrixNonSymm q u) * embed23Pair (rMatrixNonSymm q v))
        (a, b, c) (d, e, f) =
      (gradFac u a d * gradFac v b e) * (embed12 (ι := Fin 2) (rMatrixSpectral q (u / v)) *
        embed13Pair (rMatrixSpectral q u) * embed23Pair (rMatrixSpectral q v))
        (a, b, c) (d, e, f) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
      Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦
      Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun y₃ _ ↦ ?_
    simp only [embed12_apply, embed13Pair_apply, embed23Pair_apply]
    split_ifs with h1 h2 h3
    · rw [h2, h3, rMatrixNonSymm_entry_vs_rMatrixSpectral,
        rMatrixNonSymm_entry_vs_rMatrixSpectral_one, rMatrixNonSymm_entry_vs_rMatrixSpectral_one,
        ← gradFac_mul u hu a y₁ d, ← gradFac_mul v hv b x₂ e]; ring
    all_goals simp only [mul_zero, zero_mul]
  have hR : (embed23Pair (rMatrixNonSymm q v) * embed13Pair (rMatrixNonSymm q u) *
        embed12 (ι := Fin 2) (rMatrixNonSymm q (u / v))) (a, b, c) (d, e, f) =
      (gradFac u a d * gradFac v b e) * (embed23Pair (rMatrixSpectral q v) *
        embed13Pair (rMatrixSpectral q u) * embed12 (ι := Fin 2) (rMatrixSpectral q (u / v)))
        (a, b, c) (d, e, f) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
      Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦
      Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun y₃ _ ↦ ?_
    simp only [embed12_apply, embed13Pair_apply, embed23Pair_apply]
    split_ifs with h1 h2 h3
    · rw [← h1, h2, rMatrixNonSymm_entry_vs_rMatrixSpectral,
        rMatrixNonSymm_entry_vs_rMatrixSpectral_one, rMatrixNonSymm_entry_vs_rMatrixSpectral_one,
        ← gradFac_mul u hu a x₁ d, ← gradFac_mul v hv b x₂ e]; ring
    all_goals simp only [mul_zero, zero_mul]
  rw [hL, hR]; exact congrArg ((gradFac u a d * gradFac v b e) * ·) hybe

private lemma eq_iff_of_gradFac_smul {A : Type*} [Ring A] [Algebra 𝕜 A] {u v : 𝕜}
    (hu : u ≠ 0) (hv : v ≠ 0) {X X' Y Y' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    (hX : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      X (i₁, i₂) (j₁, j₂) = (gradFac u i₁ j₁ * gradFac v i₂ j₂) • X' (i₁, i₂) (j₁, j₂))
    (hY : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      Y (i₁, i₂) (j₁, j₂) = (gradFac u i₁ j₁ * gradFac v i₂ j₂) • Y' (i₁, i₂) (j₁, j₂)) :
    X = Y ↔ X' = Y' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hij := congrFun (congrFun h (i₁, i₂)) (j₁, j₂)
    rw [hX, hY] at hij
    exact smul_right_injective _
      (mul_ne_zero (gradFac_ne_zero u hu i₁ j₁) (gradFac_ne_zero v hv i₂ j₂)) hij
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [hX, hY, congrFun (congrFun h (i₁, i₂)) (j₁, j₂)]

private lemma sum2_gradFac_eq {A : Type*} [Ring A] [Algebra 𝕜 A] {u v : 𝕜} (hu : u ≠ 0)
    (hv : v ≠ 0) (i₁ i₂ j₁ j₂ : Fin 2) (f g : Fin 2 × Fin 2 → A)
    (hfg : ∀ a b, g (a, b) = (gradFac u i₁ a * gradFac u a j₁ *
      (gradFac v i₂ b * gradFac v b j₂)) • f (a, b)) :
    (∑ p : Fin 2 × Fin 2, g p) =
      (gradFac u i₁ j₁ * gradFac v i₂ j₂) • ∑ p : Fin 2 × Fin 2, f p := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hfg, gradFac_mul u hu, gradFac_mul v hv]

/-- Equivalence between `IsRTTPair` for `rMatrixNonSymm q (u / v)` on graded `(L, L')` and
`IsRTTPair` for `rMatrixSpectral q (u / v)` on `(L, L')` over any field `𝕜`. -/
theorem isRTTPair_rMatrixNonSymm_iff_specNSGrad {A : Type*} [Ring A] [Algebra 𝕜 A] {q u v : 𝕜}
    (hu : u ≠ 0) (hv : v ≠ 0) (L L' : Matrix (Fin 2) (Fin 2) A) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
        (specNSGrad u L) (specNSGrad v L') ↔
      IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v))) L L' := by
  rw [isRTTPair_iff, isRTTPair_iff]
  refine eq_iff_of_gradFac_smul hu hv (fun i₁ i₂ j₁ j₂ ↦ ?_) (fun i₁ i₂ j₁ j₂ ↦ ?_)
  · rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
    exact sum2_gradFac_eq hu hv i₁ i₂ j₁ j₂ _ _ fun a b ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_leg2_apply, specNSGrad_entry,
        rMatrixNonSymm_entry_vs_rMatrixSpectral, smul_mul_assoc, mul_smul_comm, ← Algebra.smul_def,
        smul_smul]; congr 1; ring
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum2_gradFac_eq hu hv i₁ i₂ j₁ j₂ _ _ fun a b ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, leg2_mul_leg1_apply, specNSGrad_entry,
        rMatrixNonSymm_entry_vs_rMatrixSpectral, smul_mul_assoc, mul_smul_comm, ← Algebra.commutes,
        ← Algebra.smul_def, smul_smul]; congr 1; ring

/-- Equivalence between `IsFreidelMailletPair` for `rMatrixNonSymm q (u / v)` on graded
`(K, K')` and `IsFreidelMailletPair` for `rMatrixSpectral q (u / v)` on `(K, K')` over any field
`𝕜`. -/
theorem isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (K K' : Matrix (Fin 2) (Fin 2) A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) (specNSGrad u K) (specNSGrad v K') ↔
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K' := by
  rw [isFreidelMailletPair_iff, isFreidelMailletPair_iff]
  refine eq_iff_of_gradFac_smul hu hv (fun i₁ i₂ j₁ j₂ ↦ ?_) (fun i₁ i₂ j₁ j₂ ↦ ?_)
  · rw [Matrix.mul_assoc _ (leg1 _), Matrix.mul_assoc _ (leg1 _ * _),
      Matrix.mul_assoc _ (leg1 K), Matrix.mul_assoc _ (leg1 K * _), Matrix.mul_apply,
      Matrix.mul_apply]
    exact sum2_gradFac_eq hu hv i₁ i₂ j₁ j₂ _ _ fun a b ↦ by
      rw [(leg1_mul_rZero_mul_leg2_apply q _ _ a b j₁ j₂).1,
        (leg1_mul_rZero_mul_leg2_apply q K K' a b j₁ j₂).1]
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rMatrixNonSymm_entry_vs_rMatrixSpectral,
        specNSGrad_entry, smul_mul_assoc, mul_smul_comm, ← Algebra.smul_def, smul_smul]
      congr 1; ring
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum2_gradFac_eq hu hv i₁ i₂ j₁ j₂ _ _ fun a b ↦ by
      rw [(leg1_mul_rZero_mul_leg2_apply q _ _ i₁ i₂ a b).2,
        (leg1_mul_rZero_mul_leg2_apply q K K' i₁ i₂ a b).2]
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rMatrixNonSymm_entry_vs_rMatrixSpectral,
        specNSGrad_entry, smul_mul_assoc, mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def,
        smul_smul]
      congr 1; ring

/-- Similarity-matrix form of non-symmetric RTT transport when `uHalf ^ 2 = u` and
`vHalf ^ 2 = v`. -/
theorem isRTTPair_rMatrixNonSymm_similMatrix {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q u v uHalf vHalf : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (hu0 : uHalf ≠ 0) (hv0 : vHalf ≠ 0)
    (huSq : uHalf ^ 2 = u) (hvSq : vHalf ^ 2 = v) (L L' : Matrix (Fin 2) (Fin 2) A) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
        ((algebraMap 𝕜 A).mapMatrix (similMatrix uHalf) * L *
          (algebraMap 𝕜 A).mapMatrix (similMatrix uHalf⁻¹))
        ((algebraMap 𝕜 A).mapMatrix (similMatrix vHalf) * L' *
          (algebraMap 𝕜 A).mapMatrix (similMatrix vHalf⁻¹)) ↔
      IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v))) L L' := by
  rw [← specNSGrad_eq_similMatrix_conj hu0 huSq, ← specNSGrad_eq_similMatrix_conj hv0 hvSq]
  exact isRTTPair_rMatrixNonSymm_iff_specNSGrad hu hv L L'

/-- Similarity-matrix form of non-symmetric Freidel--Maillet transport when `uHalf ^ 2 = u` and
`vHalf ^ 2 = v`. -/
theorem isFreidelMailletPair_rMatrixNonSymm_similMatrix {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q u v uHalf vHalf : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (hu0 : uHalf ≠ 0) (hv0 : vHalf ≠ 0)
    (huSq : uHalf ^ 2 = u) (hvSq : vHalf ^ 2 = v) (K K' : Matrix (Fin 2) (Fin 2) A) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
        ((algebraMap 𝕜 A).mapMatrix (rZero q))
        ((algebraMap 𝕜 A).mapMatrix (similMatrix uHalf) * K *
          (algebraMap 𝕜 A).mapMatrix (similMatrix uHalf⁻¹))
        ((algebraMap 𝕜 A).mapMatrix (similMatrix vHalf) * K' *
          (algebraMap 𝕜 A).mapMatrix (similMatrix vHalf⁻¹)) ↔
      IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K' := by
  rw [← specNSGrad_eq_similMatrix_conj hu0 huSq, ← specNSGrad_eq_similMatrix_conj hv0 hvSq]
  exact isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad hu hv K K'

end NonSymmetricRMatrix

/-! ### 2. Non-symmetric Lax decomposition and FRT equivalence -/

section NonSymmetricFRT

variable {𝕜 : Type*} [Field 𝕜]

/-- Constant diagonal gauge matrix $\mathrm{diag}(1, q)$ aligning the off-diagonal factors of
`laxQuot` and `kChevSpectral` with `lPlusQuot`, `lMinusQuot`, and `kChevPlus`, `kChevMinus`. -/
def gaugeDiagQ (q : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal ![1, q]

theorem gaugeDiagQ_def (q : 𝕜) : gaugeDiagQ q = Matrix.diagonal ![1, q] := by rfl

@[simp] theorem gaugeDiagQ_00 (q : 𝕜) : gaugeDiagQ q 0 0 = 1 := by rfl
@[simp] theorem gaugeDiagQ_01 (q : 𝕜) : gaugeDiagQ q 0 1 = 0 := by rfl
@[simp] theorem gaugeDiagQ_10 (q : 𝕜) : gaugeDiagQ q 1 0 = 0 := by rfl
@[simp] theorem gaugeDiagQ_11 (q : 𝕜) : gaugeDiagQ q 1 1 = q := by rfl

private lemma leg1_gaugeDiagQ_mul_leg2_comm_rMatrixNonSymm (q u : 𝕜) :
    leg1 (gaugeDiagQ q) * leg2 (gaugeDiagQ q) * rMatrixNonSymm q u =
      rMatrixNonSymm q u * (leg1 (gaugeDiagQ q) * leg2 (gaugeDiagQ q)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [leg1_mul_leg2_apply, mul_comm]

private lemma mapMatrix_comm_leg_diag {A : Type*} [Ring A] [Algebra 𝕜 A]
    (d : Fin 2 → 𝕜) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    (hM : leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d) * M =
      M * (leg1 (Matrix.diagonal d) * leg2 (Matrix.diagonal d))) :
    leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
        (algebraMap 𝕜 A).mapMatrix M =
      (algebraMap 𝕜 A).mapMatrix M *
        (leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) *
          leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d))) := by
  have hl1 : leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) =
      (algebraMap 𝕜 A).mapMatrix (leg1 (Matrix.diagonal d)) := leg1_map _ _ (map_zero _)
  have hl2 : leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal d)) =
      (algebraMap 𝕜 A).mapMatrix (leg2 (Matrix.diagonal d)) := leg2_map _ _ (map_zero _)
  rw [hl1, hl2, ← (algebraMap 𝕜 A).mapMatrix.map_mul, ← (algebraMap 𝕜 A).mapMatrix.map_mul, hM,
    (algebraMap 𝕜 A).mapMatrix.map_mul, (algebraMap 𝕜 A).mapMatrix.map_mul]

private lemma isFreidelMailletPair_conj_gaugeDiagQ {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜}
    (hq : q ≠ 0) (u : 𝕜) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    (hM : leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal ![1, q])) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal ![1, q])) * M =
      M * (leg1 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal ![1, q])) *
        leg2 ((algebraMap 𝕜 A).mapMatrix (Matrix.diagonal ![1, q]))))
    {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q u)) M K K') :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q u)) M
      ((algebraMap 𝕜 A).mapMatrix (gaugeDiagQ q) * K *
        (algebraMap 𝕜 A).mapMatrix (gaugeDiagQ q⁻¹))
      ((algebraMap 𝕜 A).mapMatrix (gaugeDiagQ q) * K' *
        (algebraMap 𝕜 A).mapMatrix (gaugeDiagQ q⁻¹)) := by
  have hc := h.conj_diag ![1, q] (fun i ↦ by fin_cases i <;> simp [hq])
    (mapMatrix_comm_leg_diag ![1, q] (by simpa only [← gaugeDiagQ_def] using
      leg1_gaugeDiagQ_mul_leg2_comm_rMatrixNonSymm q u)) hM
  rwa [show Matrix.diagonal (fun i : Fin 2 ↦ ((![1, q] : Fin 2 → 𝕜) i)⁻¹) = gaugeDiagQ q⁻¹ by
    ext i j; fin_cases i <;> fin_cases j <;> simp, ← gaugeDiagQ_def] at hc

/-- Non-symmetric quantum Lax operator $\mathcal{L}^{ns}(u) = \mathcal{M}(u) \mathcal{L}(u)
\mathcal{M}(u)^{-1}$ in $M_2(U'_q(\mathfrak{sl}_2))$. -/
def laxNSQuot (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  specNSGrad u (laxQuot q u)

theorem laxNSQuot_def (q u : 𝕜) : laxNSQuot q u = specNSGrad u (laxQuot q u) := by rfl

@[simp] theorem laxNSQuot_00 (q u : 𝕜) :
    laxNSQuot q u 0 0 = u • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₁Inv q) := by
  simp [laxNSQuot_def]
@[simp] theorem laxNSQuot_01 (q u : 𝕜) :
    laxNSQuot q u 0 1 = (u * (q - q⁻¹)) • (quotMk q (f q) * quotMk q (k₁ q)) := by
  simp [laxNSQuot_def, smul_smul]
@[simp] theorem laxNSQuot_10 (q u : 𝕜) :
    laxNSQuot q u 1 0 = (u⁻¹ * (q - q⁻¹)) • (quotMk q (k₁Inv q) * quotMk q (e q)) := by
  simp [laxNSQuot_def, smul_smul]
@[simp] theorem laxNSQuot_11 (q u : 𝕜) :
    laxNSQuot q u 1 1 = u • quotMk q (k₁Inv q) - u⁻¹ • quotMk q (k₁ q) := by
  simp [laxNSQuot_def]

/-- Conjugation expression for `laxNSQuot` when `uHalf ^ 2 = u`. -/
theorem laxNSQuot_eq_similMatrix_conj {q u uHalf : 𝕜} (hu0 : uHalf ≠ 0) (hu : uHalf ^ 2 = u) :
    laxNSQuot q u =
      (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (similMatrix uHalf) * laxQuot q u *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (similMatrix uHalf⁻¹) :=
  specNSGrad_eq_similMatrix_conj hu0 hu (laxQuot q u)

/-- Disproof of the literal `u * q^{1/2} * L⁺ - u^{-1/2} * q^{-1/2} * L⁻` formula in
`UqGl2Quot 𝕜 q`. -/
theorem laxNSQuot_ne_literal_formula {q qh u uHalf : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hqh : qh ^ 2 = q) (hu : u ≠ 0) :
    laxNSQuot q u ≠ (u * qh) • lPlusQuot q - (uHalf⁻¹ * qh⁻¹) • lMinusQuot q := by
  intro heq
  have hqh1 : qh ≠ 1 := fun h1 ↦ hqd (by rw [← hqh, h1, one_pow, inv_one, sub_self])
  have hev01 := congrFun (congrFun (congrArg (evalQuotFund qh hqh hq hqd)
    (congrFun (congrFun heq 0) 1)) 1) 0
  simp only [laxNSQuot_01, Matrix.sub_apply, Matrix.smul_apply, lPlusQuot_01, lMinusQuot_01,
    smul_zero, sub_zero, map_smul, map_mul, evalQuotFund_quotMk_f, evalQuotFund_quotMk_k₁,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, one_ne_zero, zero_ne_one,
    and_false, and_true, ↓reduceIte, mul_one, mul_zero, add_zero, smul_eq_mul] at hev01
  have hq0 : qh ≠ 0 := fun h ↦ hq (by rw [← hqh, h, sq, zero_mul])
  have hmul : u * (q - q⁻¹) * qh = u * (q - q⁻¹) * 1 := by
    rw [show u * (q - q⁻¹) * qh = u * qh * ((q - q⁻¹) * qh⁻¹) by simpa [mul_assoc] using hev01]
    field_simp [hq0]
  exact hqh1 (mul_left_cancel₀ (mul_ne_zero hu hqd) hmul)

/-- Disproof of the literal `u • lPlusQuot q - u⁻¹ • lMinusQuot q` identity before `gaugeDiagQ`
conjugation whenever `q ≠ 0`, `q - q⁻¹ ≠ 0`, and `u ≠ 0`. -/
theorem laxNSQuot_ne_lPlusQuot_sub_lMinusQuot {q u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) :
    laxNSQuot q u ≠ u • lPlusQuot q - u⁻¹ • lMinusQuot q := by
  intro heq
  have hq1 : q ≠ 1 := fun h1 ↦ hqd (by rw [h1, inv_one, sub_self])
  let kHalf : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![q, 1, q⁻¹]
  let kHalfInv : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![q⁻¹, 1, q]
  let ρ : UqGl2Quot 𝕜 q →ₐ[𝕜] Matrix (Fin 3) (Fin 3) 𝕜 :=
    uqGl2QuotLift hq (chevalleyLadderE q 2) (chevalleyLadderF q 2) kHalf kHalfInv
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [kHalf, kHalfInv, hq])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [kHalf, kHalfInv, hq])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [kHalf, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hq])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [kHalf, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hq])
      (by
        have hsq : kHalf ^ 2 = chevalleyLadderK q 2 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [kHalf, sq]
        have hsqi : kHalfInv ^ 2 = chevalleyLadderKInv q 2 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [kHalfInv, sq]
        rw [hsq, hsqi]; exact chevalleyLadderE_mul_F_sub hq hqd 2)
  have h01 := congrFun (congrFun heq 0) 1
  simp only [laxNSQuot_01, Matrix.sub_apply, Matrix.smul_apply, lPlusQuot_01, lMinusQuot_01,
    smul_zero, sub_zero, smul_smul] at h01
  have hev := congrFun (congrFun (congrArg ρ h01) 1) 0
  simp only [ρ, map_smul, map_mul, uqGl2QuotLift_f, uqGl2QuotLift_k₁, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, chevalleyLadderF_apply, Matrix.diagonal_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, kHalf, smul_eq_mul] at hev
  have hev' : u * (q - q⁻¹) * (TauCeti.quantumInteger q 1 * q) =
      u * (q - q⁻¹) * TauCeti.quantumInteger q 1 := by simpa [mul_assoc] using hev
  rw [TauCeti.quantumInteger_one hqd, one_mul] at hev'
  exact hq1 (mul_left_cancel₀ (mul_ne_zero hu hqd) hev')

/-- Exact gauge-conjugated non-symmetric Lax decomposition:
`gaugeDiagQ q * laxNSQuot q u * gaugeDiagQ q⁻¹ = u • lPlusQuot q - u⁻¹ • lMinusQuot q`. -/
theorem gaugeDiagQ_conj_laxNSQuot {q : 𝕜} (hq : q ≠ 0) (u : 𝕜) :
    (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (gaugeDiagQ q) * laxNSQuot q u *
        (algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (gaugeDiagQ q⁻¹) =
      u • lPlusQuot q - u⁻¹ • lMinusQuot q := by
  have hfk1 : quotMk q (f q) * quotMk q (k₁ q) = q • (quotMk q (k₁ q) * quotMk q (f q)) := by
    have h := congrArg (q • ·) (by rw [← map_mul, k₁_mul_f, map_smul, map_mul] :
      quotMk q (k₁ q) * quotMk q (f q) = q⁻¹ • (quotMk q (f q) * quotMk q (k₁ q)))
    simpa only [smul_smul, mul_inv_cancel₀ hq, one_smul] using h.symm
  have hk1e :
      quotMk q (k₁Inv q) * quotMk q (e q) = q⁻¹ • (quotMk q (e q) * quotMk q (k₁Inv q)) := by
    rw [← quotMk_k₂_eq_k₁Inv, ← map_mul, k₂_mul_e, map_smul, map_mul]
  ext i j
  rcases fin2_cases_dec i with rfl | rfl <;> rcases fin2_cases_dec j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply,
      gaugeDiagQ_00, gaugeDiagQ_01, gaugeDiagQ_10, gaugeDiagQ_11, map_one, map_zero, one_mul,
      zero_mul, mul_one, mul_zero, add_zero, zero_add]
  · simp [laxNSQuot_00, lPlusQuot_00, lMinusQuot_00]
  · simp only [laxNSQuot_01, lPlusQuot_01, lMinusQuot_01, Matrix.sub_apply, Matrix.smul_apply,
      smul_zero, sub_zero, ← Algebra.commutes q⁻¹, ← Algebra.smul_def, smul_smul, hfk1]
    match_scalars; field_simp [hq]
  · simp only [laxNSQuot_10, lPlusQuot_10, lMinusQuot_10, Matrix.sub_apply, Matrix.smul_apply,
      smul_zero, zero_sub, ← Algebra.smul_def, smul_smul, hk1e]
    match_scalars; field_simp [hq]
  · simp only [laxNSQuot_11, lPlusQuot_11, lMinusQuot_11, Matrix.sub_apply, Matrix.smul_apply,
      ← Algebra.commutes q⁻¹, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Both `laxNSQuot q u` and `u • lPlusQuot q - u⁻¹ • lMinusQuot q` satisfy the non-symmetric RTT
equation for `rMatrixNonSymm q (u / v)` whenever `q, u, v ≠ 0`. -/
theorem isRTTPair_laxNSQuot {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
        (laxNSQuot q u) (laxNSQuot q v) ∧
      IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
        (u • lPlusQuot q - u⁻¹ • lMinusQuot q) (v • lPlusQuot q - v⁻¹ • lMinusQuot q) := by
  have hns : IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
      (laxNSQuot q u) (laxNSQuot q v) :=
    (isRTTPair_rMatrixNonSymm_iff_specNSGrad hu hv (laxQuot q u) (laxQuot q v)).mpr
      (isRTTPair_laxQuot hq hu hv)
  refine ⟨hns, ?_⟩
  rw [← gaugeDiagQ_conj_laxNSQuot hq u, ← gaugeDiagQ_conj_laxNSQuot hq v]
  have hc := isFreidelMailletPair_conj_gaugeDiagQ hq (u / v)
    (M := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (UqGl2Quot 𝕜 q))) (by simp)
    (by simpa only [isFreidelMailletPair_iff, Matrix.mul_one, isRTTPair_iff] using hns)
  simpa only [isFreidelMailletPair_iff, Matrix.mul_one, isRTTPair_iff] using hc

/-- Difference identity $R - R_{21}^{-1} = (q - q^{-1}) P$ when $q \ne 0$. -/
theorem rMatrix_sub_rMatrix21Inv {q : 𝕜} (hq : q ≠ 0) :
    rMatrix q - (rMatrix21 q)⁻¹ = (q - q⁻¹) • permMatrix := by
  rw [rMatrix21_inv_eq hq]; exact rMatrix_sub_swap_inv q

private lemma permMatrix_conj_leg1 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (M : Matrix (Fin 2) (Fin 2) A) :
    (algebraMap 𝕜 A).mapMatrix permMatrix * leg1 M =
      leg2 M * (algebraMap 𝕜 A).mapMatrix permMatrix := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type]

private lemma permMatrix_conj_leg2 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (M : Matrix (Fin 2) (Fin 2) A) :
    (algebraMap 𝕜 A).mapMatrix permMatrix * leg2 M =
      leg1 M * (algebraMap 𝕜 A).mapMatrix permMatrix := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type]

private lemma permMatrix_comm_rZero {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) :
    (algebraMap 𝕜 A).mapMatrix permMatrix * (algebraMap 𝕜 A).mapMatrix (rZero q) =
      (algebraMap 𝕜 A).mapMatrix (rZero q) * (algebraMap 𝕜 A).mapMatrix permMatrix := by
  rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, ← (algebraMap 𝕜 A).mapMatrix.map_mul]; congr 1
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply]

private lemma mapMatrix_smul_permMatrix {A : Type*} [Ring A] [Algebra 𝕜 A] (c : 𝕜) :
    (algebraMap 𝕜 A).mapMatrix (c • permMatrix) =
      c • (algebraMap 𝕜 A).mapMatrix (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
  ext p r
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [Algebra.smul_def]

private lemma mapMatrix_rMatrixNonSymm_sub {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜}
    (hq : q ≠ 0) (u v : 𝕜) :
    (algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)) =
      (u / v) • (algebraMap 𝕜 A).mapMatrix (rMatrix q) -
        (v / u) • (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ := by
  rw [rMatrixNonSymm_eq_sub_rMatrix21Inv hq, inv_div]; ext p r; simp [map_sub, Algebra.smul_def]

private lemma rMatrix_cross_eq_of_perm_comm {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜}
    (hq : q ≠ 0) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    (hPM : (algebraMap 𝕜 A).mapMatrix permMatrix * M =
      M * (algebraMap 𝕜 A).mapMatrix permMatrix)
    {Kp Km : Matrix (Fin 2) (Fin 2) A}
    (hpm : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) M Kp Km)
    (hrm : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹) M Km Kp) :
    (algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 Km * M * leg2 Kp -
      leg2 Kp * M * leg1 Km * (algebraMap 𝕜 A).mapMatrix (rMatrix q) =
    (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ * leg1 Kp * M * leg2 Km -
      leg2 Km * M * leg1 Kp * (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ := by
  let R := (algebraMap 𝕜 A).mapMatrix (rMatrix q)
  let R21Inv := (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹
  let P := (algebraMap 𝕜 A).mapMatrix (permMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
  have hrm' : R21Inv * leg1 Km * M * leg2 Kp = leg2 Kp * M * leg1 Km * R21Inv :=
    (isFreidelMailletPair_iff _ _ _ _).mp hrm
  have hpm' : R * leg1 Kp * M * leg2 Km = leg2 Km * M * leg1 Kp * R :=
    (isFreidelMailletPair_iff _ _ _ _).mp hpm
  have hA : R = R21Inv + (q - q⁻¹) • P := by
    dsimp only [R, R21Inv, P]
    rw [← mapMatrix_smul_permMatrix, ← map_add ((algebraMap 𝕜 A).mapMatrix),
      ← rMatrix_sub_rMatrix21Inv hq]; simp
  have hB : R21Inv = R - (q - q⁻¹) • P := by
    dsimp only [R, R21Inv, P]
    rw [← mapMatrix_smul_permMatrix, ← map_sub ((algebraMap 𝕜 A).mapMatrix),
      ← rMatrix_sub_rMatrix21Inv hq]; simp
  have hL : R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R =
      (q - q⁻¹) • (P * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * P) := by
    rw [hA]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hrm', smul_sub]; abel
  have hR : R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv =
      -((q - q⁻¹) • (P * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * P)) := by
    rw [hB]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hpm', smul_sub]; abel
  have hP1 : P * leg1 Km * M * leg2 Kp = leg2 Km * M * leg1 Kp * P := by
    dsimp only [P]
    rw [permMatrix_conj_leg1, Matrix.mul_assoc (leg2 Km), hPM, ← Matrix.mul_assoc,
      Matrix.mul_assoc (leg2 Km * M), permMatrix_conj_leg2, ← Matrix.mul_assoc]
  have hP2 : leg2 Kp * M * leg1 Km * P = P * leg1 Kp * M * leg2 Km := by
    dsimp only [P]
    rw [Matrix.mul_assoc (leg2 Kp * M), ← permMatrix_conj_leg2, ← Matrix.mul_assoc,
      Matrix.mul_assoc (leg2 Kp), ← hPM, ← Matrix.mul_assoc, ← permMatrix_conj_leg1]
  rw [hL, hR, hP1, hP2, smul_sub, smul_sub, neg_sub]

private lemma laurent_fm_bilinear_expand {A : Type*} [Ring A] [Algebra 𝕜 A]
    (R R21Inv M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (Kp Km : Matrix (Fin 2) (Fin 2) A) {c u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) :
    let Rns := (u / v) • R - (v / u) • R21Inv
    let Ku := (u * c) • Kp - u⁻¹ • Km
    let Kv := (v * c) • Kp - v⁻¹ • Km
    Rns * leg1 Ku * M * leg2 Kv - leg2 Kv * M * leg1 Ku * Rns =
      u ^ 2 • (c ^ 2 • (R * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R) -
          (v⁻¹ ^ 2 * c) • (R * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R)) +
        ((-c • ((R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R) -
            (R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv)) -
          (v ^ 2 * c ^ 2) •
            (R21Inv * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R21Inv)) +
          v⁻¹ ^ 2 • (R * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R)) +
        u⁻¹ ^ 2 • ((v ^ 2 * c) •
            (R21Inv * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R21Inv) -
          (R21Inv * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R21Inv)) := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A → Matrix (Fin 2) (Fin 2) A →
      Matrix (Fin 2) (Fin 2) A → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
    fun R' X Y ↦ R' * leg1 X * M * leg2 Y - leg2 Y * M * leg1 X * R'
  change B ((u / v) • R - (v / u) • R21Inv) ((u * c) • Kp - u⁻¹ • Km)
    ((v * c) • Kp - v⁻¹ • Km) = _
  have hs1 : ∀ a₁ a₂ b d, B (a₁ - a₂) b d = B a₁ b d - B a₂ b d := fun _ _ _ _ ↦ by
    simp only [B, sub_mul, mul_sub]; abel
  have hm1 : ∀ (k : 𝕜) a b d, B (k • a) b d = k • B a b d := fun _ _ _ _ ↦ by
    simp only [B, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hs2 : ∀ a b₁ b₂ d, B a (b₁ - b₂) d = B a b₁ d - B a b₂ d := fun _ _ _ _ ↦ by
    simp only [B, leg1_sub, sub_mul, mul_sub]; abel
  have hm2 : ∀ (k : 𝕜) a b d, B a (k • b) d = k • B a b d := fun _ _ _ _ ↦ by
    simp only [B, leg1_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hs3 : ∀ a b d₁ d₂, B a b (d₁ - d₂) = B a b d₁ - B a b d₂ := fun _ _ _ _ ↦ by
    simp only [B, leg2_sub, sub_mul, mul_sub]; abel
  have hm3 : ∀ (k : 𝕜) a b d, B a b (k • d) = k • B a b d := fun _ _ _ _ ↦ by
    simp only [B, leg2_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hs1, hm1, hm1, hs2, hs2, hm2, hm2, hm2, hm2, hs3, hs3, hs3, hs3,
    hm3, hm3, hm3, hm3, hm3, hm3, hm3, hm3]
  simp only [B, smul_sub, neg_smul, smul_smul]
  rw [show (u / v) * (u * c * (v * c)) = u ^ 2 * c ^ 2 by field_simp [hu, hv],
    show (u / v) * (u * c * v⁻¹) = u ^ 2 * (v⁻¹ ^ 2 * c) by field_simp [hu, hv],
    show (u / v) * (u⁻¹ * (v * c)) = c by field_simp [hu, hv],
    show (u / v) * (u⁻¹ * v⁻¹) = v⁻¹ ^ 2 by field_simp [hu, hv],
    show (v / u) * (u * c * (v * c)) = v ^ 2 * c ^ 2 by field_simp [hu, hv],
    show (v / u) * (u * c * v⁻¹) = c by field_simp [hu, hv],
    show (v / u) * (u⁻¹ * (v * c)) = u⁻¹ ^ 2 * (v ^ 2 * c) by field_simp [hu, hv],
    show (v / u) * (u⁻¹ * v⁻¹) = u⁻¹ ^ 2 by field_simp [hu, hv]]
  abel

private lemma isFreidelMailletPair_rMatrixNonSymm_laurent_iff [Infinite 𝕜] {A : Type*} [Ring A]
    [Algebra 𝕜 A] {q c : 𝕜} (hq : q ≠ 0) (hc : c ≠ 0)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A} (hM : swapLeg M = M)
    (hPM : (algebraMap 𝕜 A).mapMatrix permMatrix * M =
      M * (algebraMap 𝕜 A).mapMatrix permMatrix) (Kp Km : Matrix (Fin 2) (Fin 2) A) :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v))) M
          ((u * c) • Kp - u⁻¹ • Km) ((v * c) • Kp - v⁻¹ • Km)) ↔
      (IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) M Kp Kp ∧
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) M Km Km ∧
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) M Kp Km) := by
  let R := (algebraMap 𝕜 A).mapMatrix (rMatrix q)
  let R21Inv := (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹
  have hexp : ∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
      (algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)) * leg1 ((u * c) • Kp - u⁻¹ • Km) *
          M * leg2 ((v * c) • Kp - v⁻¹ • Km) -
        leg2 ((v * c) • Kp - v⁻¹ • Km) * M * leg1 ((u * c) • Kp - u⁻¹ • Km) *
          (algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)) =
      u ^ 2 • (c ^ 2 • (R * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R) -
          (v⁻¹ ^ 2 * c) • (R * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R)) +
        ((-c • ((R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R) -
            (R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv)) -
          (v ^ 2 * c ^ 2) •
            (R21Inv * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R21Inv)) +
          v⁻¹ ^ 2 • (R * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R)) +
        u⁻¹ ^ 2 • ((v ^ 2 * c) •
            (R21Inv * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R21Inv) -
          (R21Inv * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R21Inv)) := fun u v hu hv ↦ by
    rw [mapMatrix_rMatrixNonSymm_sub hq]; exact laurent_fm_bilinear_expand R R21Inv M Kp Km hu hv
  constructor
  · intro h
    have hcoeff : ∀ v : 𝕜, v ≠ 0 →
        (c ^ 2 • (R * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R) -
            (v⁻¹ ^ 2 * c) • (R * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R)) = 0 ∧
          ((-c • ((R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R) -
              (R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv)) -
            (v ^ 2 * c ^ 2) •
              (R21Inv * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R21Inv)) +
            v⁻¹ ^ 2 • (R * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R)) = 0 :=
      fun v hv ↦ by
        have hz := eq_zero_of_sq_laurent_eq_zero fun u hu ↦ by
          rw [← hexp u v hu hv]
          exact sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp (h u v hu hv))
        exact ⟨hz.1, hz.2.1⟩
    obtain ⟨v₀, hv₀, hv₀sq⟩ := exists_ne_zero_and_sq_ne_one (𝕜 := 𝕜)
    have hA1 := (hcoeff 1 one_ne_zero).1; have hAv0 := (hcoeff v₀ hv₀).1
    have hdiffA : ((v₀⁻¹ ^ 2 - 1) * c) •
        (R * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R) = 0 := by
      have hs := congrArg₂ (· - ·) hA1 hAv0
      simp only [inv_one, one_pow, one_mul, sub_zero] at hs
      rw [sub_mul, one_mul, sub_smul, ← hs]; abel
    have hv₀inv : (v₀⁻¹ ^ 2 - 1 : 𝕜) ≠ 0 := fun hz ↦
      hv₀sq (by rw [← inv_inv (v₀ ^ 2), ← inv_pow, sub_eq_zero.mp hz, inv_one])
    have hpm : IsFreidelMailletPair R M Kp Km := by
      rw [isFreidelMailletPair_iff, ← sub_eq_zero]
      exact (smul_eq_zero.mp hdiffA).resolve_left (mul_ne_zero hv₀inv hc)
    have hpp : IsFreidelMailletPair R M Kp Kp := by
      rw [isFreidelMailletPair_iff, ← sub_eq_zero]
      rw [sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp hpm), smul_zero, sub_zero] at hA1
      exact (smul_eq_zero.mp hA1).resolve_left (pow_ne_zero 2 hc)
    have hmm : IsFreidelMailletPair R M Km Km := by
      rw [isFreidelMailletPair_iff, ← sub_eq_zero]
      exact (eq_zero_of_sq_laurent_eq_zero
        (x := -(c ^ 2 • (R21Inv * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R21Inv)))
        (y := -c • ((R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R) -
          (R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv)))
        (z := R * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R) fun v hv ↦ by
        rw [← (hcoeff v hv).2, smul_neg, smul_smul]; abel).2.2
    exact ⟨hpp, hmm, hpm⟩
  · rintro ⟨hpp, hmm, hpm⟩ u v hu hv
    have h21pp := fm_rMatrix21Inv_of_rMatrix hq hM hpp
    have h21mm := fm_rMatrix21Inv_of_rMatrix hq hM hmm
    have h21mp := fm_rMatrix21Inv_of_rMatrix hq hM hpm
    have hpp' : R * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp hpp)
    have hmm' : R * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp hmm)
    have hpm' : R * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp hpm)
    have h21pp' : R21Inv * leg1 Kp * M * leg2 Kp - leg2 Kp * M * leg1 Kp * R21Inv = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp h21pp)
    have h21mm' : R21Inv * leg1 Km * M * leg2 Km - leg2 Km * M * leg1 Km * R21Inv = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp h21mm)
    have h21mp' : R21Inv * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R21Inv = 0 :=
      sub_eq_zero.mpr ((isFreidelMailletPair_iff _ _ _ _).mp h21mp)
    have h7' : R * leg1 Km * M * leg2 Kp - leg2 Kp * M * leg1 Km * R -
        (R21Inv * leg1 Kp * M * leg2 Km - leg2 Km * M * leg1 Kp * R21Inv) = 0 :=
      sub_eq_zero.mpr (rMatrix_cross_eq_of_perm_comm hq hPM hpm h21mp)
    rw [isFreidelMailletPair_iff, ← sub_eq_zero, hexp u v hu hv, hpp', hmm', hpm', h21pp',
      h21mm', h21mp', h7']
    simp only [smul_zero, sub_self, add_zero]

/-- Explicit 7-monomial Laurent expansion of the non-symmetric RTT residual for
`u • Lp - u⁻¹ • Lm`. -/
theorem rMatrixNonSymm_rtt_expansion {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (Lp Lm : Matrix (Fin 2) (Fin 2) A) (u v : 𝕜) (hu : u ≠ 0) (hv : v ≠ 0) :
    let R := (algebraMap 𝕜 A).mapMatrix (rMatrix q)
    let R21Inv := (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹
    let Rns := (algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v))
    let Lu := u • Lp - u⁻¹ • Lm
    let Lv := v • Lp - v⁻¹ • Lm
    Rns * leg1 Lu * leg2 Lv - leg2 Lv * leg1 Lu * Rns =
      u ^ 2 • ((R * leg1 Lp * leg2 Lp - leg2 Lp * leg1 Lp * R) -
          v⁻¹ ^ 2 • (R * leg1 Lp * leg2 Lm - leg2 Lm * leg1 Lp * R)) +
        ((-(R * leg1 Lm * leg2 Lp - leg2 Lp * leg1 Lm * R) +
            (R21Inv * leg1 Lp * leg2 Lm - leg2 Lm * leg1 Lp * R21Inv)) -
          v ^ 2 • (R21Inv * leg1 Lp * leg2 Lp - leg2 Lp * leg1 Lp * R21Inv) +
          v⁻¹ ^ 2 • (R * leg1 Lm * leg2 Lm - leg2 Lm * leg1 Lm * R)) +
        u⁻¹ ^ 2 • (v ^ 2 • (R21Inv * leg1 Lm * leg2 Lp - leg2 Lp * leg1 Lm * R21Inv) -
          (R21Inv * leg1 Lm * leg2 Lm - leg2 Lm * leg1 Lm * R21Inv)) := by
  dsimp only; rw [mapMatrix_rMatrixNonSymm_sub hq]
  have h := laurent_fm_bilinear_expand ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
    ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹) 1 Lp Lm (c := 1) hu hv
  simp only [mul_one, one_pow, one_smul, neg_smul] at h
  rw [h]; abel

/-- Equivalence between the spectral non-symmetric RTT equation for `(u • Lp - u⁻¹ • Lm)` and the
FRT quadratic RTT relations over an infinite field `𝕜`. -/
theorem isRTTPair_rMatrixNonSymm_decomp_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (Lp Lm : Matrix (Fin 2) (Fin 2) A) :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
          (u • Lp - u⁻¹ • Lm) (v • Lp - v⁻¹ • Lm)) ↔
      (IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) Lp Lp ∧
        IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) Lm Lm ∧
        IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) Lp Lm) := by
  simpa only [isFreidelMailletPair_iff, Matrix.mul_one, mul_one, isRTTPair_iff] using
    isFreidelMailletPair_rMatrixNonSymm_laurent_iff hq (c := 1) one_ne_zero
      (M := (1 : Matrix _ _ A)) (by ext p r; fin_cases p <;> fin_cases r <;> simp)
      (by simp) Lp Lm

/-- Concrete FRT presentation equivalence for $U'_q(\mathfrak{sl}_2)$ (`FrtQuot 𝕜 q`): over an
infinite field `𝕜` with `q ≠ 0`, upper/lower matrices `Lp, Lm` with
`Lp_{ii} Lm_{ii} = Lm_{ii} Lp_{ii} = 1` and `Lp_{00} Lp_{11} = 1` factor through `FrtQuot 𝕜 q`
if and only if `u • Lp - u⁻¹ • Lm` satisfies the non-symmetric RTT equation for all `u, v ≠ 0`. -/
theorem isRTTPair_rMatrixNonSymm_frtQuot_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (v11p v12p v22p v11m v21m v22m : A)
    (h11 : v11p * v11m = 1) (h11' : v11m * v11p = 1) (h22 : v22p * v22m = 1)
    (h22' : v22m * v22p = 1) (hdet : v11p * v22p = 1) :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
          (u • triUpperMat v11p v12p v22p - u⁻¹ • triLowerMat v11m v21m v22m)
          (v • triUpperMat v11p v12p v22p - v⁻¹ • triLowerMat v11m v21m v22m)) ↔
      ∃ φ : FrtQuot 𝕜 q →ₐ[𝕜] A,
        φ (frtQuotMk q (l11p q)) = v11p ∧ φ (frtQuotMk q (l12p q)) = v12p ∧
        φ (frtQuotMk q (l22p q)) = v22p ∧ φ (frtQuotMk q (l11m q)) = v11m ∧
        φ (frtQuotMk q (l21m q)) = v21m ∧ φ (frtQuotMk q (l22m q)) = v22m := by
  rw [isRTTPair_rMatrixNonSymm_decomp_iff hq]
  refine ⟨fun ⟨hpp, hmm, hpm⟩ ↦ ⟨frtQuotLift q (frtLift q v11p v12p v22p v11m v21m v22m
    h11 h11' h22 h22' hpp hmm hpm) (by simp [frtLift_l11p, frtLift_l22p, hdet]),
    by simp [frtQuotLift_frtQuotMk, frtLift_l11p], by simp [frtQuotLift_frtQuotMk, frtLift_l12p],
    by simp [frtQuotLift_frtQuotMk, frtLift_l22p], by simp [frtQuotLift_frtQuotMk, frtLift_l11m],
    by simp [frtQuotLift_frtQuotMk, frtLift_l21m], by simp [frtQuotLift_frtQuotMk, frtLift_l22m]⟩,
    fun ⟨φ, h11p, h12p, h22p, h11m, h21m, h22m⟩ ↦ ?_⟩
  have hLp : φ.mapMatrix ((frtQuotMk q).mapMatrix (lPlusMat q)) = triUpperMat v11p v12p v22p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11p, h12p, h22p]
  have hLm : φ.mapMatrix ((frtQuotMk q).mapMatrix (lMinusMat q)) = triLowerMat v11m v21m v22m := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11m, h21m, h22m]
  have map_rtt : ∀ {X Y}, IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q)) X Y →
      IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        (φ.mapMatrix ((frtQuotMk q).mapMatrix X)) (φ.mapMatrix ((frtQuotMk q).mapMatrix Y)) :=
    fun h ↦ by
      have hm := (h.map (frtQuotMk q).toRingHom).map φ.toRingHom
      have hcomp : φ.toRingHom.mapMatrix ((frtQuotMk q).toRingHom.mapMatrix
          ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q))) =
          (algebraMap 𝕜 A).mapMatrix (rMatrix q) := by
        ext p r; simp [(frtQuotMk q).commutes, φ.commutes]
      rwa [hcomp] at hm
  rw [← hLp, ← hLm]
  exact ⟨map_rtt isRTTPair_lPlusMat, map_rtt isRTTPair_lMinusMat,
    map_rtt isRTTPair_lPlusMat_lMinusMat⟩

end NonSymmetricFRT

/-! ### 3. Non-symmetric $K$-operator decomposition and Freidel--Maillet equivalence -/

section NonSymmetricFM

variable {𝕜 : Type*} [Field 𝕜]

/-- Non-symmetric equitable spectral $K$-operator
$\mathcal{K}_e^{ns}(u) = \mathcal{M}(u) \mathcal{K}_e(u) \mathcal{M}(u)^{-1}$ in
$M_2(U_q(\mathfrak{sl}_2))$. -/
def kEqNS (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Equitable 𝕜 q) :=
  specNSGrad u (kEqSpectral q u)

theorem kEqNS_def (q u : 𝕜) : kEqNS q u = specNSGrad u (kEqSpectral q u) := by rfl

@[simp] theorem kEqNS_00 (q u : 𝕜) : kEqNS q u 0 0 = (u * q) • eqX q - u⁻¹ • 1 := by
  simp [kEqNS_def]
@[simp] theorem kEqNS_01 (q u : 𝕜) : kEqNS q u 0 1 = (u * q⁻¹) • (eqY q * eqX q - 1) := by
  simp [kEqNS_def, smul_smul]
@[simp] theorem kEqNS_10 (q u : 𝕜) : kEqNS q u 1 0 = u⁻¹ • ((q * u ^ 2) • 1 - eqZ q) := by
  simp [kEqNS_def]
@[simp] theorem kEqNS_11 (q u : 𝕜) : kEqNS q u 1 1 = (u * q) • eqY q - u⁻¹ • 1 := by
  simp [kEqNS_def]

/-- Similarity conjugation expression for `kEqNS` when `uHalf ^ 2 = u`. -/
theorem kEqNS_eq_similMatrix_conj {q u uHalf : 𝕜} (hu0 : uHalf ≠ 0) (hu : uHalf ^ 2 = u) :
    kEqNS q u =
      (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (similMatrix uHalf) * kEqSpectral q u *
        (algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (similMatrix uHalf⁻¹) :=
  specNSGrad_eq_similMatrix_conj hu0 hu (kEqSpectral q u)

/-- Exact equitable spectral decomposition
$\mathcal{K}_e^{ns}(u) = u q \mathcal{K}_e^+ - u^{-1} \mathcal{K}_e^-$ when
$q - q^{-1} \ne 0$ and $u \ne 0$. -/
theorem kEqNS_eq_decomp {q u : 𝕜} (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    kEqNS q u = (u * q) • kEqPlus q - u⁻¹ • kEqMinus q := by
  have hxy : q⁻¹ • (eqY q * eqX q - 1 : Equitable 𝕜 q) = q • (eqX q * eqY q - 1) := by
    have hrel := (eq_qComm_eq_smul_one (𝕜 := 𝕜) hqd).1
    rw [qComm_def, sub_smul] at hrel
    refine Eq.symm (sub_eq_zero.mp ?_)
    calc q • (eqX q * eqY q - 1 : Equitable 𝕜 q) - q⁻¹ • (eqY q * eqX q - 1)
        = (q • (eqX q * eqY q) - q⁻¹ • (eqY q * eqX q)) - (q • 1 - q⁻¹ • 1) := by
          simp only [smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr hrel
  ext i j; rcases fin2_cases_dec i with rfl | rfl <;> rcases fin2_cases_dec j with rfl | rfl
  · simp
  · simp only [kEqNS_01, Matrix.sub_apply, Matrix.smul_apply, kEqPlus_01, kEqMinus_01,
      smul_zero, sub_zero]
    rw [← smul_smul u q⁻¹, hxy, smul_smul]
  · simp only [kEqNS_10, smul_sub, smul_smul, Matrix.sub_apply, Matrix.smul_apply, kEqPlus_10,
      kEqMinus_10]
    rw [show u⁻¹ * (q * u ^ 2) = u * q by field_simp [hu]]
  · simp

/-- Non-symmetric Chevalley spectral $K$-operator
$\mathcal{K}_c^{ns}(u) = \mathcal{M}(u) \mathcal{K}_c(u) \mathcal{M}(u)^{-1}$ in
$M_2(U_q(\mathfrak{sl}_2))$. -/
def kChevNS (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (Chevalley 𝕜 q) :=
  specNSGrad u (kChevSpectral q u)

theorem kChevNS_def (q u : 𝕜) : kChevNS q u = specNSGrad u (kChevSpectral q u) := by rfl

@[simp] theorem kChevNS_00 (q u : 𝕜) : kChevNS q u 0 0 = (u * q) • chevK q - u⁻¹ • 1 := by
  simp [kChevNS_def]
@[simp] theorem kChevNS_01 (q u : 𝕜) :
    kChevNS q u 0 1 = (u * (q - q⁻¹)) • (chevF q * chevK q) := by
  simp [kChevNS_def, smul_smul]
@[simp] theorem kChevNS_10 (q u : 𝕜) :
    kChevNS q u 1 0 = (u⁻¹ * (q - q⁻¹)) • (chevKInv q * chevE q) := by
  simp [kChevNS_def, smul_smul]
@[simp] theorem kChevNS_11 (q u : 𝕜) :
    kChevNS q u 1 1 = (u * q) • chevKInv q - u⁻¹ • 1 := by
  simp [kChevNS_def]

/-- Similarity conjugation expression for `kChevNS` when `uHalf ^ 2 = u`. -/
theorem kChevNS_eq_similMatrix_conj {q u uHalf : 𝕜} (hu0 : uHalf ≠ 0) (hu : uHalf ^ 2 = u) :
    kChevNS q u =
      (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (similMatrix uHalf) * kChevSpectral q u *
        (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (similMatrix uHalf⁻¹) :=
  specNSGrad_eq_similMatrix_conj hu0 hu (kChevSpectral q u)

/-- Disproof of the literal `kChevNS q u = (u * q) • kChevPlus q - u⁻¹ • kChevMinus q` equality
whenever `q ≠ 0`, `q - q⁻¹ ≠ 0`, and `u ≠ 0`. -/
theorem kChevNS_ne_decomp {q u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) :
    kChevNS q u ≠ (u * q) • kChevPlus q - u⁻¹ • kChevMinus q := by
  intro heq
  have hq1 : q ≠ 1 := fun h1 ↦ hqd (by rw [h1, inv_one, sub_self])
  have h01 := congrFun (congrFun heq 0) 1
  simp only [kChevNS_01, Matrix.sub_apply, Matrix.smul_apply, kChevPlus_01, kChevMinus_01,
    smul_zero, sub_zero, smul_smul] at h01
  have hev := congrFun (congrFun (congrArg (chevalleyLadderRep hq hqd 1) h01) 1) 0
  simp only [map_smul, map_mul, chevalleyLadderRep_one_f hq hqd, chevalleyLadderRep_one_k hq hqd,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, and_false, and_true, and_self, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add, smul_eq_mul] at hev
  have hmul : u * (q - q⁻¹) * q = u * (q - q⁻¹) * 1 := by
    rw [show u * (q - q⁻¹) * q = u * q * (q - q⁻¹) * q⁻¹ by simpa [mul_assoc] using hev]
    field_simp [hq]
  exact hq1 (mul_left_cancel₀ (mul_ne_zero hu hqd) hmul)

/-- Exact gauge-conjugated non-symmetric Chevalley decomposition:
`gaugeDiagQ q * kChevNS q u * gaugeDiagQ q⁻¹ = (u * q) • kChevPlus q - u⁻¹ • kChevMinus q`. -/
theorem gaugeDiagQ_conj_kChevNS {q : 𝕜} (hq : q ≠ 0) (u : 𝕜) :
    (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (gaugeDiagQ q) * kChevNS q u *
        (algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (gaugeDiagQ q⁻¹) =
      (u * q) • kChevPlus q - u⁻¹ • kChevMinus q := by
  have hfk : chevF q * chevK q = q ^ 2 • (chevK q * chevF q) := by
    have h1 : chevK q * chevF q = q⁻¹ ^ 2 • (chevF q * chevK q) := by
      have h := congrArg (· * chevK q) (chev_k_mul_f_mul_kInv (𝕜 := 𝕜) q)
      simpa only [mul_assoc, (chev_relations (𝕜 := 𝕜) q).1.2, mul_one, smul_mul_assoc] using h
    have h2 := congrArg (q ^ 2 • ·) h1
    simpa only [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul] using h2.symm
  ext i j; rcases fin2_cases_dec i with rfl | rfl <;> rcases fin2_cases_dec j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply,
      gaugeDiagQ_00, gaugeDiagQ_01, gaugeDiagQ_10, gaugeDiagQ_11, map_one, map_zero, one_mul,
      zero_mul, mul_one, mul_zero, add_zero, zero_add]
  · simp [kChevNS_00, kChevPlus_00, kChevMinus_00]
  · simp only [kChevNS_01, kChevPlus_01, kChevMinus_01, Matrix.sub_apply, Matrix.smul_apply,
      smul_zero, sub_zero, ← Algebra.commutes q⁻¹, ← Algebra.smul_def, smul_smul, hfk]
    match_scalars; field_simp [hq]
  · simp only [kChevNS_10, kChevPlus_10, kChevMinus_10, Matrix.sub_apply, Matrix.smul_apply,
      smul_zero, zero_sub, ← Algebra.smul_def, smul_smul]
    match_scalars; ring
  · simp only [kChevNS_11, kChevPlus_11, kChevMinus_11, Matrix.sub_apply, Matrix.smul_apply,
      ← Algebra.commutes q⁻¹, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Derivation of the seventh mixed constant Freidel--Maillet equation
`R K⁻₁ R⁰ K⁺₂ - K⁺₂ R⁰ K⁻₁ R = R₂₁⁻¹ K⁺₁ R⁰ K⁻₂ - K⁻₂ R⁰ K⁺₁ R₂₁⁻¹`
from `IsFreidelMailletPair R R⁰ Kp Km` and `IsFreidelMailletPair (R₂₁⁻¹) R⁰ Km Kp` via
$R - R_{21}^{-1} = (q - q^{-1}) P$. -/
theorem rMatrix_fm_cross_eq_of_fmpm_rmkmkp {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜}
    (hq : q ≠ 0) {Kp Km : Matrix (Fin 2) (Fin 2) A}
    (hpm : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) Kp Km)
    (hrm : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹)
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) Km Kp) :
    (algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg1 Km *
        (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Kp -
      leg2 Kp * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 Km *
        (algebraMap 𝕜 A).mapMatrix (rMatrix q) =
    (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ * leg1 Kp *
        (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 Km -
      leg2 Km * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 Kp *
        (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹ :=
  rMatrix_cross_eq_of_perm_comm hq (permMatrix_comm_rZero q) hpm hrm

/-- Explicit 7-monomial Laurent expansion of the non-symmetric Freidel--Maillet residual for
`(u * q) • Kp - u⁻¹ • Km`. -/
theorem rMatrixNonSymm_fm_expansion {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (Kp Km : Matrix (Fin 2) (Fin 2) A) (u v : 𝕜) (hu : u ≠ 0) (hv : v ≠ 0) :
    let R := (algebraMap 𝕜 A).mapMatrix (rMatrix q)
    let R21Inv := (algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap 𝕜 A).mapMatrix (rZero q)
    let Rns := (algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v))
    let Ku := (u * q) • Kp - u⁻¹ • Km
    let Kv := (v * q) • Kp - v⁻¹ • Km
    Rns * leg1 Ku * R0 * leg2 Kv - leg2 Kv * R0 * leg1 Ku * Rns =
      u ^ 2 • (q ^ 2 • (R * leg1 Kp * R0 * leg2 Kp - leg2 Kp * R0 * leg1 Kp * R) -
          (v⁻¹ ^ 2 * q) • (R * leg1 Kp * R0 * leg2 Km - leg2 Km * R0 * leg1 Kp * R)) +
        ((-q • ((R * leg1 Km * R0 * leg2 Kp - leg2 Kp * R0 * leg1 Km * R) -
            (R21Inv * leg1 Kp * R0 * leg2 Km - leg2 Km * R0 * leg1 Kp * R21Inv)) -
          (v ^ 2 * q ^ 2) •
            (R21Inv * leg1 Kp * R0 * leg2 Kp - leg2 Kp * R0 * leg1 Kp * R21Inv)) +
          v⁻¹ ^ 2 • (R * leg1 Km * R0 * leg2 Km - leg2 Km * R0 * leg1 Km * R)) +
        u⁻¹ ^ 2 • ((v ^ 2 * q) •
            (R21Inv * leg1 Km * R0 * leg2 Kp - leg2 Kp * R0 * leg1 Km * R21Inv) -
          (R21Inv * leg1 Km * R0 * leg2 Km - leg2 Km * R0 * leg1 Km * R21Inv)) := by
  dsimp only; rw [mapMatrix_rMatrixNonSymm_sub hq]
  exact laurent_fm_bilinear_expand ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
    ((algebraMap 𝕜 A).mapMatrix (rMatrix21 q)⁻¹) ((algebraMap 𝕜 A).mapMatrix (rZero q))
    Kp Km (c := q) hu hv

/-- Complete equivalence between the spectral non-symmetric Freidel--Maillet equation for
`K^{ns}(u) = (u * q) • Kp - u⁻¹ • Km` and the three constant Freidel--Maillet relations for
`Kp` and `Km` over an infinite field `𝕜`. -/
theorem isFreidelMailletPair_rMatrixNonSymm_decomp_iff [Infinite 𝕜] {A : Type*} [Ring A]
    [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0) (Kp Km : Matrix (Fin 2) (Fin 2) A) :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
          ((algebraMap 𝕜 A).mapMatrix (rZero q)) ((u * q) • Kp - u⁻¹ • Km)
          ((v * q) • Kp - v⁻¹ • Km)) ↔
      (IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
          ((algebraMap 𝕜 A).mapMatrix (rZero q)) Kp Kp ∧
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
          ((algebraMap 𝕜 A).mapMatrix (rZero q)) Km Km ∧
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
          ((algebraMap 𝕜 A).mapMatrix (rZero q)) Kp Km) :=
  isFreidelMailletPair_rMatrixNonSymm_laurent_iff hq hq
    (by rw [RingHom.mapMatrix_apply, swapLeg_map]; congr 1; ext p r; fin_cases p <;>
      fin_cases r <;> simp)
    (permMatrix_comm_rZero q) Kp Km

/-- `kEqNS q u` satisfies the non-symmetric spectral Freidel--Maillet equation. -/
theorem isFreidelMailletPair_kEqNS {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
      ((algebraMap 𝕜 (Equitable 𝕜 q)).mapMatrix (rZero q)) (kEqNS q u) (kEqNS q v) :=
  (isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad hu hv (kEqSpectral q u)
      (kEqSpectral q v)).mpr (isFreidelMailletPair_kEqSpectral hq hqd hu hv)

/-- Both `kChevNS q u` and `(u * q) • kChevPlus q - u⁻¹ • kChevMinus q` satisfy the
non-symmetric spectral Freidel--Maillet equation. -/
theorem isFreidelMailletPair_kChevNS {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
        ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q)) (kChevNS q u) (kChevNS q v) ∧
      IsFreidelMailletPair ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
        ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q))
        ((u * q) • kChevPlus q - u⁻¹ • kChevMinus q)
        ((v * q) • kChevPlus q - v⁻¹ • kChevMinus q) := by
  have hfm : IsFreidelMailletPair
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rMatrixNonSymm q (u / v)))
      ((algebraMap 𝕜 (Chevalley 𝕜 q)).mapMatrix (rZero q)) (kChevNS q u) (kChevNS q v) :=
    (isFreidelMailletPair_rMatrixNonSymm_iff_specNSGrad hu hv (kChevSpectral q u)
      (kChevSpectral q v)).mpr (isFreidelMailletPair_kChevSpectral hq hqd hu hv)
  refine ⟨hfm, ?_⟩
  rw [← gaugeDiagQ_conj_kChevNS hq u, ← gaugeDiagQ_conj_kChevNS hq v]
  exact isFreidelMailletPair_conj_gaugeDiagQ hq (u / v)
    (mapMatrix_comm_leg_diag ![1, q] (leg1_diagonal_mul_leg2_diagonal_comm_rZero ![1, q] q)) hfm

/-- Non-symmetric spectral Freidel--Maillet presentation equivalence for Chevalley generators:
over an infinite field `𝕜` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, `kChevNS`-type matrices
`(u * q) • kChevPlusMat q k kInv f - u⁻¹ • kChevMinusMat q kInv e` satisfy the spectral
non-symmetric Freidel--Maillet equation for all `u, v ≠ 0` together with
`k * kInv = kInv * k = 1` if and only if `(e, f, k, kInv)` satisfy the Chevalley defining
relations of $U_q(\mathfrak{sl}_2)$. -/
theorem isFreidelMailletNonSymm_chevalley_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (e f k kInv : A) :
    ((k * kInv = 1 ∧ kInv * k = 1) ∧
      ∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
          ((algebraMap 𝕜 A).mapMatrix (rZero q))
          ((u * q) • kChevPlusMat q k kInv f - u⁻¹ • kChevMinusMat q kInv e)
          ((v * q) • kChevPlusMat q k kInv f - v⁻¹ • kChevMinusMat q kInv e)) ↔
      (k * kInv = 1 ∧ kInv * k = 1) ∧
      (k * e * kInv = q ^ 2 • e ∧ k * f * kInv = q⁻¹ ^ 2 • f) ∧
      qComm (1 : 𝕜) e f = (q - q⁻¹)⁻¹ • (k - kInv) := by
  rw [qComm_one, and_assoc (a := k * e * kInv = q ^ 2 • e),
    ← isFreidelMaillet_chevalley_iff hq hqd e f k kInv]
  exact and_congr_right fun _ ↦ isFreidelMailletPair_rMatrixNonSymm_decomp_iff hq
    (kChevPlusMat q k kInv f) (kChevMinusMat q kInv e)

/-- Non-symmetric spectral Freidel--Maillet presentation equivalence for equitable generators:
over an infinite field `𝕜` with `q ≠ 0`, `kEqNS`-type matrices
`(u * q) • fmBorelMat x y - u⁻¹ • triLowerMat 1 z 1` satisfy the spectral non-symmetric
Freidel--Maillet equation for all `u, v ≠ 0` together with `x * xInv = xInv * x = 1` if and
only if `(x, xInv, y, z)` satisfy the equitable defining relations of
$U_q(\mathfrak{sl}_2)$. -/
theorem isFreidelMailletNonSymm_equitable_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) (x xInv y z : A) :
    ((x * xInv = 1 ∧ xInv * x = 1) ∧
      ∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixNonSymm q (u / v)))
          ((algebraMap 𝕜 A).mapMatrix (rZero q))
          ((u * q) • fmBorelMat x y - u⁻¹ • triLowerMat 1 z 1)
          ((v * q) • fmBorelMat x y - v⁻¹ • triLowerMat 1 z 1)) ↔
      (x * xInv = 1 ∧ xInv * x = 1) ∧
      qComm q x y = (q - q⁻¹) • 1 ∧ qComm q y z = (q - q⁻¹) • 1 ∧
      qComm q z x = (q - q⁻¹) • 1 := by
  rw [← isFreidelMaillet_equitable_iff hq x xInv y z]
  exact and_congr_right fun _ ↦ isFreidelMailletPair_rMatrixNonSymm_decomp_iff hq
    (fmBorelMat x y) (triLowerMat 1 z 1)

end NonSymmetricFM

/-! ### 4. Spectral $K$-matrices in spin-$0$ and spin-$1/2$ representations -/

section SpectralKMatrices

variable {𝕜 : Type*} [Field 𝕜]

/-- Representation transport of any operator spectral Freidel--Maillet pair to a scalar
Freidel--Maillet pair on `Fin 2 × ι`. -/
theorem isScalarFreidelMailletPair_spectral_of_algHom {A ι : Type*} [Ring A] [Algebra 𝕜 A]
    [Fintype ι] [DecidableEq ι] (ρ : A →ₐ[𝕜] Matrix ι ι 𝕜) {q u v : 𝕜}
    {K K' : Matrix (Fin 2) (Fin 2) A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 A).mapMatrix (rZero q)) K K') :
    IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (blockMatrix (ρ.mapMatrix K)) (blockMatrix (ρ.mapMatrix K')) :=
  isScalarFreidelMailletPair_of_algHom ρ h

/-- For every `m : ℕ`, the $(m + 1)$-dimensional Chevalley ladder representation sends
`kChevSpectral q u` to a scalar spectral $K$-matrix solving the spectral Freidel--Maillet
equation. -/
theorem isScalarFreidelMailletPair_chevalleyLadderSpectral {q u v : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (m : ℕ) :
    IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (blockMatrix ((chevalleyLadderRep hq hqd m).mapMatrix (kChevSpectral q u)))
      (blockMatrix ((chevalleyLadderRep hq hqd m).mapMatrix (kChevSpectral q v))) :=
  isScalarFreidelMailletPair_spectral_of_algHom _
    (isFreidelMailletPair_kChevSpectral hq hqd hu hv)

/-- For every `m : ℕ`, the $(m + 1)$-dimensional equitable ladder representation sends both
`kEqSpectral q u` and `kBorelXSpectral q u` to scalar spectral $K$-matrices solving the spectral
Freidel--Maillet equation. -/
theorem isScalarFreidelMailletPair_equitableLadderSpectral {q u v : 𝕜} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (m : ℕ) :
    IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
        (blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kEqSpectral q u)))
        (blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kEqSpectral q v))) ∧
      IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
        (blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kBorelXSpectral q u)))
        (blockMatrix ((equitableLadderRep hq hqd m).mapMatrix (kBorelXSpectral q v))) :=
  ⟨isScalarFreidelMailletPair_spectral_of_algHom _
     (isFreidelMailletPair_kEqSpectral hq hqd hu hv),
   isScalarFreidelMailletPair_spectral_of_algHom _
     (isFreidelMailletPair_kBorelXSpectral hq hqd hu hv)⟩

/-- Over `ℂ`, `TauCeti.UqSl2.LadderModule.rep q m 1` evaluates `kChevSpectral q u` to a scalar
spectral $K$-matrix solving the spectral Freidel--Maillet equation for every `m : ℕ`. -/
theorem isScalarFreidelMailletPair_tauCetiLadderSpectral {q u v : ℂ} (hq : q ≠ 0)
    (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (m : ℕ) :
    let ρ := (LinearMap.toMatrixAlgEquiv (TauCeti.UqSl2.LadderModule.basis q m 1)).toAlgHom.comp
      ((@TauCeti.UqSl2.LadderModule.rep q m 1 ⟨hq⟩).comp (chevalleyEquivTauCeti q).toAlgHom)
    IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (blockMatrix (ρ.mapMatrix (kChevSpectral q u)))
      (blockMatrix (ρ.mapMatrix (kChevSpectral q v))) :=
  isScalarFreidelMailletPair_spectral_of_algHom _
    (isFreidelMailletPair_kChevSpectral hq hqd hu hv)

/-- Explicit $2 \times 2$ spin-$0$ equitable spectral $K$-matrix
$\begin{pmatrix} u q - u^{-1} & 0 \\ u^2 q - 1 & u q - u^{-1} \end{pmatrix}$. -/
def kEqSpectralSpinZero (q u : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  triLowerMat (u * q - u⁻¹) (q * u ^ 2 - 1) (u * q - u⁻¹)

theorem kEqSpectralSpinZero_def (q u : 𝕜) :
    kEqSpectralSpinZero q u = triLowerMat (u * q - u⁻¹) (q * u ^ 2 - 1) (u * q - u⁻¹) := by rfl

@[simp] theorem kEqSpectralSpinZero_00 (q u : 𝕜) :
    kEqSpectralSpinZero q u 0 0 = u * q - u⁻¹ := by rfl
@[simp] theorem kEqSpectralSpinZero_01 (q u : 𝕜) : kEqSpectralSpinZero q u 0 1 = 0 := by rfl
@[simp] theorem kEqSpectralSpinZero_10 (q u : 𝕜) :
    kEqSpectralSpinZero q u 1 0 = q * u ^ 2 - 1 := by rfl
@[simp] theorem kEqSpectralSpinZero_11 (q u : 𝕜) :
    kEqSpectralSpinZero q u 1 1 = u * q - u⁻¹ := by rfl

/-- Canonical `𝕜`-algebra isomorphism identifying `Matrix (Fin 1) (Fin 1) 𝕜` with `𝕜` via the
`(0, 0)` entry. -/
def finOneMatAlgEquiv (𝕜 : Type*) [CommSemiring 𝕜] : Matrix (Fin 1) (Fin 1) 𝕜 ≃ₐ[𝕜] 𝕜 where
  toFun M := M 0 0
  invFun c := Matrix.of fun _ _ ↦ c
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' _ _ := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem finOneMatAlgEquiv_apply (𝕜 : Type*) [CommSemiring 𝕜]
    (M : Matrix (Fin 1) (Fin 1) 𝕜) : finOneMatAlgEquiv 𝕜 M = M 0 0 := by rfl

@[simp] theorem finOneMatAlgEquiv_symm_apply (𝕜 : Type*) [CommSemiring 𝕜] (c : 𝕜)
    (i j : Fin 1) : (finOneMatAlgEquiv 𝕜).symm c i j = c := by rfl

/-- In the spin-$0$ Chevalley representation, `kChevSpectral q u` evaluates to the trivial scalar
multiple `(u * q - u⁻¹) • 1`. -/
theorem chevalleyLadderRep_zero_kChevSpectral {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (chevalleyLadderRep hq hqd 0).mapMatrix (kChevSpectral q u) = (u * q - u⁻¹) • 1 := by
  have h0 := chevalleyLadderRep_zero hq hqd
  ext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]

/-- In the spin-$0$ equitable representation (`Matrix (Fin 1) (Fin 1) 𝕜 ≃ₐ[𝕜] 𝕜`), both
`kEqSpectral q u` and `kBorelXSpectral q u` evaluate to `kEqSpectralSpinZero q u`. -/
theorem equitableLadderRep_zero_kEqSpectral {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    (finOneMatAlgEquiv 𝕜).toAlgHom.mapMatrix
        ((equitableLadderRep hq hqd 0).mapMatrix (kEqSpectral q u)) = kEqSpectralSpinZero q u ∧
      (finOneMatAlgEquiv 𝕜).toAlgHom.mapMatrix
        ((equitableLadderRep hq hqd 0).mapMatrix (kBorelXSpectral q u)) =
          kEqSpectralSpinZero q u := by
  have h0 := equitableLadderRep_zero hq hqd
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2.2.1, h0.2.2.2]

/-- `kEqSpectralSpinZero` solves the spectral Freidel--Maillet equation whenever `q, u, v ≠ 0`. -/
theorem isFreidelMailletPair_kEqSpectralSpinZero {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    IsFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
      (kEqSpectralSpinZero q u) (kEqSpectralSpinZero q v) := by
  rw [isFreidelMailletPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    rMatrixSpectral_apply, rZero_apply]
  rcases fin2_cases_dec i₁ with rfl | rfl <;> rcases fin2_cases_dec i₂ with rfl | rfl <;>
    rcases fin2_cases_dec j₁ with rfl | rfl <;> rcases fin2_cases_dec j₂ with rfl | rfl <;>
    simp <;> field_simp [hq, hu, hv] <;> ring

/-- Explicit $4 \times 4$ spin-$1/2$ Chevalley spectral $K$-matrix on `Fin 2 × Fin 2`. -/
def kChevSpectralSpinHalf (q u : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦
    if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
    else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
    else if p = (0, 1) ∧ r = (1, 0) then q * (q - q⁻¹)
    else if p = (1, 0) ∧ r = (0, 1) then q⁻¹ * (q - q⁻¹) else 0

theorem kChevSpectralSpinHalf_def (q u : 𝕜) :
    kChevSpectralSpinHalf q u = Matrix.of fun p r ↦
      if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
      else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
      else if p = (0, 1) ∧ r = (1, 0) then q * (q - q⁻¹)
      else if p = (1, 0) ∧ r = (0, 1) then q⁻¹ * (q - q⁻¹) else 0 := by rfl

/-- Explicit $4 \times 4$ spin-$1/2$ equitable spectral $K$-matrix on `Fin 2 × Fin 2`. -/
def kEqSpectralSpinHalf (q u : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦
    if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
    else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
    else if p = (0, 1) ∧ r = (1, 0) ∨ p = (1, 0) ∧ r = (0, 1) then q - q⁻¹
    else if p = (1, 0) ∧ r = (0, 0) then u ^ 2 * q - q⁻¹
    else if p = (1, 1) ∧ r = (0, 1) then q * (u ^ 2 - 1)
    else if p = (1, 1) ∧ r = (1, 0) then u * q * (q - q⁻¹) else 0

theorem kEqSpectralSpinHalf_def (q u : 𝕜) :
    kEqSpectralSpinHalf q u = Matrix.of fun p r ↦
      if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
      else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
      else if p = (0, 1) ∧ r = (1, 0) ∨ p = (1, 0) ∧ r = (0, 1) then q - q⁻¹
      else if p = (1, 0) ∧ r = (0, 0) then u ^ 2 * q - q⁻¹
      else if p = (1, 1) ∧ r = (0, 1) then q * (u ^ 2 - 1)
      else if p = (1, 1) ∧ r = (1, 0) then u * q * (q - q⁻¹) else 0 := by rfl

/-- Explicit $4 \times 4$ spin-$1/2$ cyclically rotated equitable spectral $K$-matrix on
`Fin 2 × Fin 2`. -/
def kBorelXSpectralSpinHalf (q u : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p r ↦
    if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
    else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
    else if p = (0, 0) ∧ (r = (1, 0) ∨ r = (1, 1)) then q⁻¹ - q
    else if p = (0, 1) ∧ (r = (1, 0) ∨ r = (1, 1)) then q - q⁻¹
    else if p = (0, 1) ∧ r = (0, 0) then u * (q ^ 2 - 1)
    else if p = (1, 0) ∧ r = (0, 0) then q * (u ^ 2 - 1)
    else if p = (1, 0) ∧ r = (1, 1) then u * (1 - q ^ 2)
    else if p = (1, 1) ∧ r = (0, 1) then q * u ^ 2 - q⁻¹ else 0

theorem kBorelXSpectralSpinHalf_def (q u : 𝕜) :
    kBorelXSpectralSpinHalf q u = Matrix.of fun p r ↦
      if p = (0, 0) ∧ r = (0, 0) ∨ p = (1, 0) ∧ r = (1, 0) then u - u⁻¹
      else if p = (0, 1) ∧ r = (0, 1) ∨ p = (1, 1) ∧ r = (1, 1) then u * q ^ 2 - u⁻¹
      else if p = (0, 0) ∧ (r = (1, 0) ∨ r = (1, 1)) then q⁻¹ - q
      else if p = (0, 1) ∧ (r = (1, 0) ∨ r = (1, 1)) then q - q⁻¹
      else if p = (0, 1) ∧ r = (0, 0) then u * (q ^ 2 - 1)
      else if p = (1, 0) ∧ r = (0, 0) then q * (u ^ 2 - 1)
      else if p = (1, 0) ∧ r = (1, 1) then u * (1 - q ^ 2)
      else if p = (1, 1) ∧ r = (0, 1) then q * u ^ 2 - q⁻¹ else 0 := by rfl

/-- Spin-$1/2$ (`m = 1`) evaluation of `kChevSpectral q u` equals `kChevSpectralSpinHalf q u`. -/
theorem chevalleyLadderRep_one_kChevSpectral {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    blockMatrix ((chevalleyLadderRep hq hqd 1).mapMatrix (kChevSpectral q u)) =
      kChevSpectralSpinHalf q u := by
  have hk := chevalleyLadderRep_one_k hq hqd; have hki := chevalleyLadderRep_one_kInv hq hqd
  have he := chevalleyLadderRep_one_e hq hqd; have hf := chevalleyLadderRep_one_f hq hqd
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_cases_dec i₁ with rfl | rfl <;> rcases fin2_cases_dec i₂ with rfl | rfl <;>
    rcases fin2_cases_dec j₁ with rfl | rfl <;> rcases fin2_cases_dec j₂ with rfl | rfl <;>
    simp [kChevSpectralSpinHalf_def, hk, hki, he, hf, Matrix.mul_apply, sq] <;> field_simp [hq]

/-- Spin-$1/2$ (`m = 1`) evaluation of `kEqSpectral q u` equals `kEqSpectralSpinHalf q u`. -/
theorem equitableLadderRep_one_kEqSpectral {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (u : 𝕜) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kEqSpectral q u)) =
      kEqSpectralSpinHalf q u := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_cases_dec i₁ with rfl | rfl <;> rcases fin2_cases_dec i₂ with rfl | rfl <;>
    rcases fin2_cases_dec j₁ with rfl | rfl <;> rcases fin2_cases_dec j₂ with rfl | rfl <;>
    simp only [Nat.reduceAdd, AlgHom.mapMatrix_apply, Fin.isValue, blockMatrix_apply,
      Matrix.map_apply, kEqSpectral_00, kEqSpectral_01, kEqSpectral_10, kEqSpectral_11,
      kEqSpectralSpinHalf_def, Matrix.of_apply, Prod.mk.injEq, map_sub, map_smul, map_mul,
      map_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      equitableLadderRep_x, equitableLadderRep_y, equitableLadderRep_z, equitableLadderX_apply,
      equitableLadderY_apply, equitableLadderZ_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, (by decide : (0 : ℕ) ≠ 2), not_false_eq_true, ↓reduceIte,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, Nat.cast_one, CharP.cast_eq_zero,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Int.reduceNeg, Int.reduceSub,
      zpow_neg, zpow_ofNat, pow_one, smul_eq_mul, and_self, and_false, false_and, or_self,
      or_true, or_false] <;>
    field_simp [hq] <;> ring

/-- Spin-$1/2$ (`m = 1`) evaluation of `kBorelXSpectral q u` equals `kBorelXSpectralSpinHalf q u`.
-/
theorem equitableLadderRep_one_kBorelXSpectral {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (u : 𝕜) :
    blockMatrix ((equitableLadderRep hq hqd 1).mapMatrix (kBorelXSpectral q u)) =
      kBorelXSpectralSpinHalf q u := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases fin2_cases_dec i₁ with rfl | rfl <;> rcases fin2_cases_dec i₂ with rfl | rfl <;>
    rcases fin2_cases_dec j₁ with rfl | rfl <;> rcases fin2_cases_dec j₂ with rfl | rfl <;>
    simp only [Nat.reduceAdd, AlgHom.mapMatrix_apply, Fin.isValue, blockMatrix_apply,
      Matrix.map_apply, kBorelXSpectral_00, kBorelXSpectral_01, kBorelXSpectral_10,
      kBorelXSpectral_11, kBorelXSpectralSpinHalf_def, Matrix.of_apply, Prod.mk.injEq, map_sub,
      map_smul, map_mul, map_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, equitableLadderRep_x, equitableLadderRep_y, equitableLadderRep_z,
      equitableLadderX_apply, equitableLadderY_apply, equitableLadderZ_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, (by decide : (0 : ℕ) ≠ 2),
      not_false_eq_true, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      Nat.cast_one, CharP.cast_eq_zero, mul_zero, mul_one, zero_add, sub_zero, zero_sub,
      Int.reduceNeg, Int.reduceSub, zpow_neg, zpow_ofNat, pow_one, smul_eq_mul, and_self,
      and_false, false_and, or_self, or_true, or_false] <;>
    field_simp [hq] <;> ring

/-- All three explicit $4 \times 4$ spin-$1/2$ spectral $K$-matrices `kChevSpectralSpinHalf`,
`kEqSpectralSpinHalf`, and `kBorelXSpectralSpinHalf` solve the scalar spectral Freidel--Maillet
equation whenever `q ≠ 0`, `q - q⁻¹ ≠ 0`, `u ≠ 0`, and `v ≠ 0`. -/
theorem isScalarFreidelMailletPair_spinHalf_spectral {q u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
        (kChevSpectralSpinHalf q u) (kChevSpectralSpinHalf q v) ∧
      IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
        (kEqSpectralSpinHalf q u) (kEqSpectralSpinHalf q v) ∧
      IsScalarFreidelMailletPair (rMatrixSpectral q (u / v)) (rZero q)
        (kBorelXSpectralSpinHalf q u) (kBorelXSpectralSpinHalf q v) := by
  have hc := isScalarFreidelMailletPair_chevalleyLadderSpectral hq hqd hu hv 1
  have he := isScalarFreidelMailletPair_equitableLadderSpectral hq hqd hu hv 1
  rw [chevalleyLadderRep_one_kChevSpectral hq hqd u,
    chevalleyLadderRep_one_kChevSpectral hq hqd v] at hc
  rw [equitableLadderRep_one_kEqSpectral hq hqd u, equitableLadderRep_one_kEqSpectral hq hqd v,
    equitableLadderRep_one_kBorelXSpectral hq hqd u,
    equitableLadderRep_one_kBorelXSpectral hq hqd v] at he
  exact ⟨hc, he.1, he.2⟩

end SpectralKMatrices

end Papers.arxiv_2106_11715
