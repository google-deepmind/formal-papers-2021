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

public import PaperLib.Algebra.QuantumGroup.UqGl2.Hopf
public import PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.Hopf

import Mathlib.Tactic

/-!
# Preliminaries: $q$-Commutators and Quantum Groups $U_q(\mathfrak{gl}_2)$, $U_q(\mathfrak{sl}_2)$

This file formalizes Notation 1.1 and Section 2 of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`,
`main.tex` lines 489--761), over an arbitrary field `𝕜` with
parameter `q : 𝕜` (and over `ℂ` when bridging to `TauCeti.UqSl2.LadderModule`).

## Main declarations

* `qComm`, `qComm_def`, `qComm_one`,
  `qComm_eq_zero_iff`, `qComm_one_eq_zero_iff`:
  the $q$-commutator `[X, Y]_q = q X Y - q⁻¹ Y X` and its basic algebraic API.
* `uqGl2_chevalley_relations`, `uqGl2_comul_generators`,
  `uqGl2_counit_generators`, `uqGl2_antipode_generators`,
  `uqGl2_omega1_eq_and_mem_center`, `uqGl2_omega2_forms`:
  Chevalley relations, Hopf structure, and central elements of $U_q(\mathfrak{gl}_2)$.
* `chev_relations`, `chev_comul_generators`,
  `chev_counit_generators`, `chev_antipode_generators`,
  `chevAut_involutive`, `chev_casimir_forms`,
  `chevalleyToUqGl2_range`, `chevalleyToUqGl2Quot_embedding`,
  `quotMk_k₁_notMem_range_chevalleyToUqGl2Quot`,
  `chevalleyToUqGl2_chevCasimir`:
  Chevalley presentation of $U_q(\mathfrak{sl}_2)$, involution, Casimir element, and repaired
  embedding into the quotient $U_q(\mathfrak{gl}_2) / \langle K_1 K_2 - 1 \rangle$.
* `chevalleyLadderK`, `chevalleyLadderKInv`,
  `chevalleyLadderE`, `chevalleyLadderF`,
  `chevalleyLadderRep`, `chevalleyLadderRep_one_k`,
  `chevalleyLadderRep_one_e`, `chevalleyLadderRep_one_f`,
  `chevalleyLadderRep_eq_toMatrix`:
  general $(m + 1)$-dimensional Chevalley ladder representation over arbitrary fields, spin-$1/2$
  matrices, and exact comparison with `TauCeti.UqSl2.LadderModule.rep` over `ℂ`.
* `eq_qComm_relations`, `equitableEquivChevalley_generators`,
  `equitableEquivChevalleyAlt_eq_trans_chevAut`,
  `chevRescale_generators`, `equitableEquivChevalleyRescaled`,
  `eq_comul_generators`, `eq_counit_generators`,
  `eq_antipode_generators`, `equitableBorel_rightCoideal`,
  `eq_casimir_eq_and_mem_center`,
  `equitableEquivChevalley_symm_chevCasimir`,
  `equitableLadderRep_one`, `equitableScaleMatrix`,
  `equitableLadderRep_eq_conj_chevalleyLadderRep`,
  `equitableLadderRep_eq_conj_toMatrix`:
  equitable presentation of $U_q(\mathfrak{sl}_2)$, Chevalley isomorphisms and rescalings, Hopf
  structure, non-homogeneous Borel right coideal subalgebra, equitable Casimir element, and
  general $(m + 1)$-dimensional equitable ladder bridges.

## Source correspondence

* Notation 1.1 (`main.tex:490--494`): `qComm` and related lemmas; for the
  symmetric quantum number `[n]_q = (q^n - q^{-n}) / (q - q⁻¹)`, we reuse
  `TauCeti.quantumInteger` directly.
* Section 2.1, Definition 2.1, equations `(2.1)`--`(2.10)`:
  `uqGl2_k₁_mul_e_mul_k₁Inv`, `uqGl2_k₁_mul_f_mul_k₁Inv`, `uqGl2_k₂_mul_e_mul_k₂Inv`,
  `uqGl2_k₂_mul_f_mul_k₂Inv`, `uqGl2_qComm_e_f`, `uqGl2_chevalley_relations`,
  `uqGl2_comul_generators`, `uqGl2_counit_generators`, `uqGl2_antipode_generators`,
  `uqGl2_omega1_eq_and_mem_center`, `uqGl2_omega2_forms`.
* Section 2.2 (Chevalley), Definition 2.2, equations `(2.11)`--`(2.20)`:
  `chev_relations`, `chev_comul_generators`, `chev_counit_generators`, `chev_antipode_generators`,
  `chevAut_involutive`, `chev_casimir_forms`, `chevalleyToUqGl2Quot_embedding`,
  `quotMk_k₁_notMem_range_chevalleyToUqGl2Quot`, `chevalleyToUqGl2_chevCasimir`,
  `chevalleyLadderRep`, `chevalleyLadderRep_one_*`, `chevalleyLadderRep_eq_toMatrix`.
* Section 2.2 (Equitable), Theorem 2.3, equations `(2.21)`--`(2.30)`:
  `eq_qComm_relations`, `equitableEquivChevalley_generators`,
  `equitableEquivChevalleyAlt_eq_trans_chevAut`, `chevRescale_generators`,
  `equitableEquivChevalleyRescaled`, `eq_comul_generators`, `eq_counit_generators`,
  `eq_antipode_generators`, `equitableBorel_rightCoideal`, `eq_casimir_eq_and_mem_center`,
  `equitableEquivChevalley_symm_chevCasimir`, `equitableLadderRep_one`,
  `equitableLadderRep_eq_conj_chevalleyLadderRep`, `equitableLadderRep_eq_conj_toMatrix`.

## Formalization Notes

* Compiled-source discrepancy at `main.tex:624`: the paper asserts that
  $U_q(\mathfrak{sl}_2)$ in the Chevalley presentation is the quotient of $U_q(\mathfrak{gl}_2)$
  by $K_1 K_2 = 1$, generated by $E, F, K = K_1 K_2^{-1}, K^{-1} = K_1^{-1} K_2$. In fact,
  in $U_q(\mathfrak{gl}_2)/\langle K_1 K_2 - 1 \rangle$ one has $K_2 = K_1^{-1}$ and hence
  $K = K_1^2$; thus the quotient is the Cartan square-root extension $U'_q(\mathfrak{sl}_2)$,
  which strictly contains the embedded $U_q(\mathfrak{sl}_2)$ whenever $\mathrm{char}(\mathbb{k})
  \ne 2$, as proved by `chevalleyToUqGl2Quot_embedding` and
  `quotMk_k₁_notMem_range_chevalleyToUqGl2Quot`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2106_11715

open QuantumGroup

/-! ### 1. Notation: the $q$-commutator -/

section Notation

variable {𝕜 : Type*} [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- The $q$-commutator `[x, y]_q = q • (x * y) - q⁻¹ • (y * x)` in a `𝕜`-algebra `A`. -/
def qComm (q : 𝕜) (x y : A) : A := q • (x * y) - q⁻¹ • (y * x)

/-- Defining formula for `qComm`. -/
theorem qComm_def (q : 𝕜) (x y : A) : qComm q x y = q • (x * y) - q⁻¹ • (y * x) := (rfl)

/-- At `q = 1`, `qComm` reduces to the ordinary commutator `x * y - y * x`. -/
@[simp] theorem qComm_one (x y : A) : qComm (1 : 𝕜) x y = x * y - y * x := by simp [qComm_def]

@[simp] theorem qComm_zero_left (q : 𝕜) (y : A) : qComm q (0 : A) y = 0 := by simp [qComm_def]
@[simp] theorem qComm_zero_right (q : 𝕜) (x : A) : qComm q x (0 : A) = 0 := by simp [qComm_def]
@[simp] theorem qComm_one_left (q : 𝕜) (y : A) : qComm q (1 : A) y = (q - q⁻¹) • y := by
  simp [qComm_def, sub_smul]
@[simp] theorem qComm_one_right (q : 𝕜) (x : A) : qComm q x (1 : A) = (q - q⁻¹) • x := by
  simp [qComm_def, sub_smul]

/-- Left additivity of `qComm`. -/
theorem qComm_add_left (q : 𝕜) (x₁ x₂ y : A) :
    qComm q (x₁ + x₂) y = qComm q x₁ y + qComm q x₂ y := by
  simp only [qComm_def, add_mul, mul_add, smul_add]; abel

/-- Right additivity of `qComm`. -/
theorem qComm_add_right (q : 𝕜) (x y₁ y₂ : A) :
    qComm q x (y₁ + y₂) = qComm q x y₁ + qComm q x y₂ := by
  simp only [qComm_def, add_mul, mul_add, smul_add]; abel

/-- Left subtraction linearity of `qComm`. -/
theorem qComm_sub_left (q : 𝕜) (x₁ x₂ y : A) :
    qComm q (x₁ - x₂) y = qComm q x₁ y - qComm q x₂ y := by
  simp only [qComm_def, sub_mul, mul_sub, smul_sub]; abel

/-- Right subtraction linearity of `qComm`. -/
theorem qComm_sub_right (q : 𝕜) (x y₁ y₂ : A) :
    qComm q x (y₁ - y₂) = qComm q x y₁ - qComm q x y₂ := by
  simp only [qComm_def, sub_mul, mul_sub, smul_sub]; abel

/-- Left negation of `qComm`. -/
theorem qComm_neg_left (q : 𝕜) (x y : A) : qComm q (-x) y = -qComm q x y := by
  simp [qComm_def, sub_eq_add_neg, add_comm]

/-- Right negation of `qComm`. -/
theorem qComm_neg_right (q : 𝕜) (x y : A) : qComm q x (-y) = -qComm q x y := by
  simp [qComm_def, sub_eq_add_neg, add_comm]

/-- Left scalar linearity of `qComm`. -/
theorem qComm_smul_left (q c : 𝕜) (x y : A) : qComm q (c • x) y = c • qComm q x y := by
  simp only [qComm_def, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm c]

/-- Right scalar linearity of `qComm`. -/
theorem qComm_smul_right (q c : 𝕜) (x y : A) : qComm q x (c • y) = c • qComm q x y := by
  simp only [qComm_def, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm c]

/-- Inverting the parameter swaps arguments and negates `qComm`. -/
theorem qComm_inv (q : 𝕜) (x y : A) : qComm q⁻¹ x y = -qComm q y x := by simp [qComm_def, inv_inv]

/-- Algebra homomorphisms intertwine `qComm`. -/
theorem map_qComm {B : Type*} [Ring B] [Algebra 𝕜 B] (f : A →ₐ[𝕜] B) (q : 𝕜) (x y : A) :
    f (qComm q x y) = qComm q (f x) (f y) := by simp [qComm_def]

/-- Vanishing characterization of `qComm`. -/
theorem qComm_eq_zero_iff (q : 𝕜) (x y : A) : qComm q x y = 0 ↔ q • (x * y) = q⁻¹ • (y * x) := by
  rw [qComm_def, sub_eq_zero]

/-- At `q = 1`, `qComm 1 x y = 0` is equivalent to `Commute x y`. -/
theorem qComm_one_eq_zero_iff (x y : A) : qComm (1 : 𝕜) x y = 0 ↔ Commute x y := by
  rw [qComm_one, sub_eq_zero, Commute, SemiconjBy]

/-- For nonzero `q`, `qComm q x y = 0` is equivalent to `q ^ 2 • (x * y) = y * x`. -/
theorem qComm_eq_zero_iff_sq {q : 𝕜} (hq : q ≠ 0) (x y : A) :
    qComm q x y = 0 ↔ q ^ 2 • (x * y) = y * x := by
  rw [qComm_eq_zero_iff]
  constructor <;> intro h
  · have hq' := congrArg (q • ·) h
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, ← sq] at hq'
  · have hq' := congrArg (q⁻¹ • ·) h
    rwa [smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hq'

/-- For `q - q⁻¹ ≠ 0`, `(q - q⁻¹)⁻¹ • qComm q x y = 1` iff `qComm q x y = (q - q⁻¹) • 1`. -/
theorem inv_sub_inv_smul_qComm_eq_one_iff {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) (x y : A) :
    (q - q⁻¹)⁻¹ • qComm q x y = 1 ↔ qComm q x y = (q - q⁻¹) • (1 : A) := by
  constructor <;> intro h
  · have h' := congrArg ((q - q⁻¹) • ·) h
    rwa [smul_smul, mul_inv_cancel₀ hqd, one_smul] at h'
  · rw [h, smul_smul, inv_mul_cancel₀ hqd, one_smul]

end Notation

/-! ### 2. The Chevalley presentation and Hopf structure of $U_q(\mathfrak{gl}_2)$ -/

section UqGl2Section

variable {𝕜 : Type*} [Field 𝕜]

/-- Conjugation of `E` by `K₁` in `UqGl2 𝕜 q`: `K₁ E K₁⁻¹ = q E`. -/
theorem uqGl2_k₁_mul_e_mul_k₁Inv (q : 𝕜) :
    UqGl2.k₁ q * UqGl2.e q * UqGl2.k₁Inv q = q • UqGl2.e q := by
  rw [UqGl2.k₁_mul_e, smul_mul_assoc, mul_assoc, UqGl2.k₁_mul_k₁Inv, mul_one]

/-- Conjugation of `F` by `K₁` in `UqGl2 𝕜 q`: `K₁ F K₁⁻¹ = q⁻¹ F`. -/
theorem uqGl2_k₁_mul_f_mul_k₁Inv (q : 𝕜) :
    UqGl2.k₁ q * UqGl2.f q * UqGl2.k₁Inv q = q⁻¹ • UqGl2.f q := by
  rw [UqGl2.k₁_mul_f, smul_mul_assoc, mul_assoc, UqGl2.k₁_mul_k₁Inv, mul_one]

/-- Conjugation of `E` by `K₂` in `UqGl2 𝕜 q`: `K₂ E K₂⁻¹ = q⁻¹ E`. -/
theorem uqGl2_k₂_mul_e_mul_k₂Inv (q : 𝕜) :
    UqGl2.k₂ q * UqGl2.e q * UqGl2.k₂Inv q = q⁻¹ • UqGl2.e q := by
  rw [UqGl2.k₂_mul_e, smul_mul_assoc, mul_assoc, UqGl2.k₂_mul_k₂Inv, mul_one]

/-- Conjugation of `F` by `K₂` in `UqGl2 𝕜 q`: `K₂ F K₂⁻¹ = q F`. -/
theorem uqGl2_k₂_mul_f_mul_k₂Inv (q : 𝕜) :
    UqGl2.k₂ q * UqGl2.f q * UqGl2.k₂Inv q = q • UqGl2.f q := by
  rw [UqGl2.k₂_mul_f, smul_mul_assoc, mul_assoc, UqGl2.k₂_mul_k₂Inv, mul_one]

/-- Ordinary commutator `[E, F]` in `UqGl2 𝕜 q` written via `qComm 1`. -/
theorem uqGl2_qComm_e_f (q : 𝕜) :
    qComm (1 : 𝕜) (UqGl2.e q) (UqGl2.f q) =
      (q - q⁻¹)⁻¹ • (UqGl2.k₁ q * UqGl2.k₂Inv q - UqGl2.k₁Inv q * UqGl2.k₂ q) := by
  rw [qComm_one, UqGl2.e_mul_f_sub_f_mul_e]

/-- Cleared-denominator commutator `(q - q⁻¹) [E, F] = K₁ K₂⁻¹ - K₁⁻¹ K₂` when `q - q⁻¹ ≠ 0`. -/
theorem uqGl2_sub_inv_smul_qComm_e_f {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) • qComm (1 : 𝕜) (UqGl2.e q) (UqGl2.f q) =
      UqGl2.k₁ q * UqGl2.k₂Inv q - UqGl2.k₁Inv q * UqGl2.k₂ q := by
  rw [uqGl2_qComm_e_f, smul_smul, mul_inv_cancel₀ hqd, one_smul]

/-- Complete Chevalley defining relations of `UqGl2 𝕜 q` in conjugation and `qComm 1` form. -/
theorem uqGl2_chevalley_relations (q : 𝕜) :
    (UqGl2.k₁ q * UqGl2.k₁Inv q = 1 ∧ UqGl2.k₁Inv q * UqGl2.k₁ q = 1) ∧
    (UqGl2.k₂ q * UqGl2.k₂Inv q = 1 ∧ UqGl2.k₂Inv q * UqGl2.k₂ q = 1) ∧
    UqGl2.k₁ q * UqGl2.k₂ q = UqGl2.k₂ q * UqGl2.k₁ q ∧
    (UqGl2.k₁ q * UqGl2.e q * UqGl2.k₁Inv q = q • UqGl2.e q ∧
      UqGl2.k₁ q * UqGl2.f q * UqGl2.k₁Inv q = q⁻¹ • UqGl2.f q) ∧
    (UqGl2.k₂ q * UqGl2.e q * UqGl2.k₂Inv q = q⁻¹ • UqGl2.e q ∧
      UqGl2.k₂ q * UqGl2.f q * UqGl2.k₂Inv q = q • UqGl2.f q) ∧
    qComm (1 : 𝕜) (UqGl2.e q) (UqGl2.f q) =
      (q - q⁻¹)⁻¹ • (UqGl2.k₁ q * UqGl2.k₂Inv q - UqGl2.k₁Inv q * UqGl2.k₂ q) :=
  ⟨⟨UqGl2.k₁_mul_k₁Inv, UqGl2.k₁Inv_mul_k₁⟩, ⟨UqGl2.k₂_mul_k₂Inv, UqGl2.k₂Inv_mul_k₂⟩,
   UqGl2.k₁_mul_k₂, ⟨uqGl2_k₁_mul_e_mul_k₁Inv q, uqGl2_k₁_mul_f_mul_k₁Inv q⟩,
   ⟨uqGl2_k₂_mul_e_mul_k₂Inv q, uqGl2_k₂_mul_f_mul_k₂Inv q⟩, uqGl2_qComm_e_f q⟩

/-- Comultiplication formulas on all generators of `UqGl2 𝕜 q`. -/
theorem uqGl2_comul_generators (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (UqGl2.e q) =
      UqGl2.e q ⊗ₜ[𝕜] 1 + (UqGl2.k₁ q * UqGl2.k₂Inv q) ⊗ₜ[𝕜] UqGl2.e q ∧
    Coalgebra.comul (R := 𝕜) (UqGl2.f q) =
      UqGl2.f q ⊗ₜ[𝕜] (UqGl2.k₁Inv q * UqGl2.k₂ q) + 1 ⊗ₜ[𝕜] UqGl2.f q ∧
    Coalgebra.comul (R := 𝕜) (UqGl2.k₁ q) = UqGl2.k₁ q ⊗ₜ[𝕜] UqGl2.k₁ q ∧
    Coalgebra.comul (R := 𝕜) (UqGl2.k₂ q) = UqGl2.k₂ q ⊗ₜ[𝕜] UqGl2.k₂ q ∧
    Coalgebra.comul (R := 𝕜) (UqGl2.k₁Inv q) = UqGl2.k₁Inv q ⊗ₜ[𝕜] UqGl2.k₁Inv q ∧
    Coalgebra.comul (R := 𝕜) (UqGl2.k₂Inv q) = UqGl2.k₂Inv q ⊗ₜ[𝕜] UqGl2.k₂Inv q :=
  ⟨UqGl2.comul_e q, UqGl2.comul_f q, UqGl2.comul_k₁ q, UqGl2.comul_k₂ q,
   UqGl2.comul_k₁Inv q, UqGl2.comul_k₂Inv q⟩

/-- Counit formulas on all generators of `UqGl2 𝕜 q`. -/
theorem uqGl2_counit_generators (q : 𝕜) :
    Coalgebra.counit (R := 𝕜) (UqGl2.e q) = 0 ∧
    Coalgebra.counit (R := 𝕜) (UqGl2.f q) = 0 ∧
    Coalgebra.counit (R := 𝕜) (UqGl2.k₁ q) = 1 ∧
    Coalgebra.counit (R := 𝕜) (UqGl2.k₂ q) = 1 ∧
    Coalgebra.counit (R := 𝕜) (UqGl2.k₁Inv q) = 1 ∧
    Coalgebra.counit (R := 𝕜) (UqGl2.k₂Inv q) = 1 :=
  ⟨UqGl2.counit_e q, UqGl2.counit_f q, UqGl2.counit_k₁ q, UqGl2.counit_k₂ q,
   UqGl2.counit_k₁Inv q, UqGl2.counit_k₂Inv q⟩

/-- Antipode formulas on all generators of `UqGl2 𝕜 q`. -/
theorem uqGl2_antipode_generators (q : 𝕜) :
    HopfAlgebra.antipode 𝕜 (UqGl2.e q) = -(UqGl2.k₁Inv q * UqGl2.k₂ q * UqGl2.e q) ∧
    HopfAlgebra.antipode 𝕜 (UqGl2.f q) = -(UqGl2.f q * UqGl2.k₁ q * UqGl2.k₂Inv q) ∧
    HopfAlgebra.antipode 𝕜 (UqGl2.k₁ q) = UqGl2.k₁Inv q ∧
    HopfAlgebra.antipode 𝕜 (UqGl2.k₂ q) = UqGl2.k₂Inv q ∧
    HopfAlgebra.antipode 𝕜 (UqGl2.k₁Inv q) = UqGl2.k₁ q ∧
    HopfAlgebra.antipode 𝕜 (UqGl2.k₂Inv q) = UqGl2.k₂ q :=
  ⟨UqGl2.antipode_e q, UqGl2.antipode_f q, UqGl2.antipode_k₁ q, UqGl2.antipode_k₂ q,
   UqGl2.antipode_k₁Inv q, UqGl2.antipode_k₂Inv q⟩

/-- The first central element `Ω₁ = K₁ K₂` of `UqGl2 𝕜 q` and its centrality. -/
theorem uqGl2_omega1_eq_and_mem_center (q : 𝕜) :
    UqGl2.omega1 q = UqGl2.k₁ q * UqGl2.k₂ q ∧
      UqGl2.omega1 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) :=
  ⟨UqGl2.omega1_def q, UqGl2.omega1_mem_center⟩

/-- Both normal-ordered forms of the quantum Casimir element `Ω₂` of `UqGl2 𝕜 q` and its
centrality. -/
theorem uqGl2_omega2_forms (q : 𝕜) :
    UqGl2.omega2 q =
      ((q - q⁻¹) ^ 2)⁻¹ • (q⁻¹ • (UqGl2.k₁ q * UqGl2.k₂Inv q) +
        q • (UqGl2.k₁Inv q * UqGl2.k₂ q)) + UqGl2.e q * UqGl2.f q ∧
    UqGl2.omega2 q =
      ((q - q⁻¹) ^ 2)⁻¹ • (q • (UqGl2.k₁ q * UqGl2.k₂Inv q) +
        q⁻¹ • (UqGl2.k₁Inv q * UqGl2.k₂ q)) + UqGl2.f q * UqGl2.e q ∧
    UqGl2.omega2 q ∈ Subalgebra.center 𝕜 (UqGl2 𝕜 q) := by
  refine ⟨?_, ?_, UqGl2.omega2_mem_center⟩
  · rw [UqGl2.omega2_eq_e_mul_f, add_comm]
  · rw [UqGl2.omega2_def, add_comm]

/-- Cleared-denominator identity for `UqGl2.omega2 q` when `q - q⁻¹ ≠ 0`. -/
theorem uqGl2_sq_sub_inv_smul_omega2 {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) ^ 2 • UqGl2.omega2 q =
      q • (UqGl2.k₁ q * UqGl2.k₂Inv q) + q⁻¹ • (UqGl2.k₁Inv q * UqGl2.k₂ q) +
        (q - q⁻¹) ^ 2 • (UqGl2.f q * UqGl2.e q) := by
  rw [UqGl2.omega2_def, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd), one_smul,
    add_comm]

end UqGl2Section

open TauCeti (IsGenericQuantumParameter quantumInteger quantumInteger_def quantumInteger_one
  quantumInteger_ne_zero)
open TauCeti.UqSl2

/-! ### 3. The Chevalley presentation of $U_q(\mathfrak{sl}_2)$ and ladder representations -/

section ChevalleySection

variable {𝕜 : Type*} [Field 𝕜]

/-- Conjugation of `E` by `K` in `Chevalley 𝕜 q`: `K E K⁻¹ = q² E`. -/
theorem chev_k_mul_e_mul_kInv (q : 𝕜) :
    chevK q * chevE q * chevKInv q = q ^ 2 • chevE q := by
  rw [chevK_mul_chevE, smul_mul_assoc, mul_assoc, chevK_mul_chevKInv, mul_one]

/-- Conjugation of `F` by `K` in `Chevalley 𝕜 q`: `K F K⁻¹ = q⁻² F`. -/
theorem chev_k_mul_f_mul_kInv (q : 𝕜) :
    chevK q * chevF q * chevKInv q = q⁻¹ ^ 2 • chevF q := by
  rw [chevK_mul_chevF, smul_mul_assoc, mul_assoc, chevK_mul_chevKInv, mul_one]

/-- Commutator `[E, F] = (q - q⁻¹)⁻¹ (K - K⁻¹)` in `Chevalley 𝕜 q` via `qComm 1`. -/
theorem chev_qComm_e_f (q : 𝕜) :
    qComm (1 : 𝕜) (chevE q) (chevF q) = (q - q⁻¹)⁻¹ • (chevK q - chevKInv q) := by
  rw [qComm_one, chevE_mul_chevF_sub]

/-- Cleared-denominator commutator `(q - q⁻¹) [E, F] = K - K⁻¹` when `q - q⁻¹ ≠ 0`. -/
theorem chev_sub_inv_smul_qComm_e_f {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) • qComm (1 : 𝕜) (chevE q) (chevF q) = chevK q - chevKInv q := by
  rw [chev_qComm_e_f, smul_smul, mul_inv_cancel₀ hqd, one_smul]

/-- Defining Chevalley relations of `Chevalley 𝕜 q` in conjugation and `qComm 1` form. -/
theorem chev_relations (q : 𝕜) :
    (chevK q * chevKInv q = 1 ∧ chevKInv q * chevK q = 1) ∧
    (chevK q * chevE q * chevKInv q = q ^ 2 • chevE q ∧
      chevK q * chevF q * chevKInv q = q⁻¹ ^ 2 • chevF q) ∧
    qComm (1 : 𝕜) (chevE q) (chevF q) = (q - q⁻¹)⁻¹ • (chevK q - chevKInv q) :=
  ⟨⟨chevK_mul_chevKInv, chevKInv_mul_chevK⟩, ⟨chev_k_mul_e_mul_kInv q, chev_k_mul_f_mul_kInv q⟩,
   chev_qComm_e_f q⟩

/-- Comultiplication formulas on all generators of `Chevalley 𝕜 q`. -/
theorem chev_comul_generators (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (chevE q) = chevE q ⊗ₜ[𝕜] 1 + chevK q ⊗ₜ[𝕜] chevE q ∧
    Coalgebra.comul (R := 𝕜) (chevF q) = chevF q ⊗ₜ[𝕜] chevKInv q + 1 ⊗ₜ[𝕜] chevF q ∧
    Coalgebra.comul (R := 𝕜) (chevK q) = chevK q ⊗ₜ[𝕜] chevK q ∧
    Coalgebra.comul (R := 𝕜) (chevKInv q) = chevKInv q ⊗ₜ[𝕜] chevKInv q :=
  ⟨chevComul_e q, chevComul_f q, chevComul_k q, chevComul_kInv q⟩

/-- Counit formulas on all generators of `Chevalley 𝕜 q`. -/
theorem chev_counit_generators (q : 𝕜) :
    Coalgebra.counit (R := 𝕜) (chevE q) = 0 ∧ Coalgebra.counit (R := 𝕜) (chevF q) = 0 ∧
    Coalgebra.counit (R := 𝕜) (chevK q) = 1 ∧ Coalgebra.counit (R := 𝕜) (chevKInv q) = 1 :=
  ⟨chevCounit_e q, chevCounit_f q, chevCounit_k q, chevCounit_kInv q⟩

/-- Antipode formulas on all generators of `Chevalley 𝕜 q`. -/
theorem chev_antipode_generators (q : 𝕜) :
    HopfAlgebra.antipode 𝕜 (chevE q) = -(chevKInv q * chevE q) ∧
    HopfAlgebra.antipode 𝕜 (chevF q) = -(chevF q * chevK q) ∧
    HopfAlgebra.antipode 𝕜 (chevK q) = chevKInv q ∧
    HopfAlgebra.antipode 𝕜 (chevKInv q) = chevK q :=
  ⟨chevAntipode_e q, chevAntipode_f q, chevAntipode_k q, chevAntipode_kInv q⟩

/-- The Chevalley automorphism `θ` is an involution on `Chevalley 𝕜 q`. -/
theorem chevAut_involutive (q : 𝕜) : Function.Involutive (chevAut (𝕜 := 𝕜) q) :=
  fun x ↦ chevAut_chevAut x

/-- Action of the Chevalley involution `θ` on generators: `E ↔ F`, `K ↔ K⁻¹`. -/
theorem chevAut_generators (q : 𝕜) :
    chevAut q (chevE q) = chevF q ∧ chevAut q (chevF q) = chevE q ∧
    chevAut q (chevK q) = chevKInv q ∧ chevAut q (chevKInv q) = chevK q :=
  ⟨chevAut_e, chevAut_f, chevAut_k, chevAut_kInv⟩

/-- Both normal-ordered forms of the quantum Casimir element `chevCasimir q` and its centrality. -/
theorem chev_casimir_forms (q : 𝕜) :
    chevCasimir q =
      ((q - q⁻¹) ^ 2)⁻¹ • (q⁻¹ • chevK q + q • chevKInv q) + chevE q * chevF q ∧
    chevCasimir q =
      ((q - q⁻¹) ^ 2)⁻¹ • (q • chevK q + q⁻¹ • chevKInv q) + chevF q * chevE q ∧
    chevCasimir q ∈ Subalgebra.center 𝕜 (Chevalley 𝕜 q) := by
  refine ⟨?_, ?_, chevCasimir_mem_center⟩
  · rw [chevCasimir_eq_e_mul_f, add_comm]
  · rw [chevCasimir_def, add_comm]

/-- Cleared-denominator identity for `chevCasimir q` when `q - q⁻¹ ≠ 0`. -/
theorem chev_sq_sub_inv_smul_casimir {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹) ^ 2 • chevCasimir q =
      q • chevK q + q⁻¹ • chevKInv q + (q - q⁻¹) ^ 2 • (chevF q * chevE q) := by
  rw [chevCasimir_def, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd), one_smul,
    add_comm]

/-- The range of `chevalleyToUqGl2 q` equals `UqGl2.sl2Subalgebra 𝕜 q`. -/
theorem chevalleyToUqGl2_range (q : 𝕜) :
    (chevalleyToUqGl2 (𝕜 := 𝕜) q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q).range =
      UqGl2.sl2Subalgebra 𝕜 q := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using chev_induction with
    | algebraMap c =>
      change (chevalleyToUqGl2 q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q)
          (algebraMap 𝕜 (Chevalley 𝕜 q) c) ∈ UqGl2.sl2Subalgebra 𝕜 q
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | generator g =>
      cases g
      · change chevalleyToUqGl2 q (chevE q) ∈ UqGl2.sl2Subalgebra 𝕜 q
        rw [chevalleyToUqGl2_e]; exact UqGl2.e_mem_sl2Subalgebra
      · change chevalleyToUqGl2 q (chevF q) ∈ UqGl2.sl2Subalgebra 𝕜 q
        rw [chevalleyToUqGl2_f]; exact UqGl2.f_mem_sl2Subalgebra
      · change chevalleyToUqGl2 q (chevK q) ∈ UqGl2.sl2Subalgebra 𝕜 q
        rw [chevalleyToUqGl2_k]; exact UqGl2.k₁_mul_k₂Inv_mem_sl2Subalgebra
      · change chevalleyToUqGl2 q (chevKInv q) ∈ UqGl2.sl2Subalgebra 𝕜 q
        rw [chevalleyToUqGl2_kInv]; exact UqGl2.k₁Inv_mul_k₂_mem_sl2Subalgebra
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · rw [UqGl2.sl2Subalgebra_def]; refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨chevE q, chevalleyToUqGl2_e q⟩
    · exact ⟨chevF q, chevalleyToUqGl2_f q⟩
    · exact ⟨chevK q, chevalleyToUqGl2_k q⟩
    · exact ⟨chevKInv q, chevalleyToUqGl2_kInv q⟩

private theorem chevalleyToUqGl2Quot_toAlgHom (q : 𝕜) :
    (chevalleyToUqGl2Quot (𝕜 := 𝕜) q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2.UqGl2Quot 𝕜 q) =
      (UqGl2.quotMk q).comp (chevalleyToUqGl2 q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q) := by
  apply chev_hom_ext <;> simp

/-- Generator evaluation of `chevalleyToUqGl2Quot q`, sending `E ↦ E`, `F ↦ F`,
`K ↦ K₁ K₂⁻¹ = K₁²`, and `K⁻¹ ↦ K₁⁻¹ K₂ = K₁⁻²`. -/
theorem chevalleyToUqGl2Quot_generators (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevE q) = UqGl2.quotMk q (UqGl2.e q) ∧
    chevalleyToUqGl2Quot q (chevF q) = UqGl2.quotMk q (UqGl2.f q) ∧
    chevalleyToUqGl2Quot q (chevK q) = UqGl2.quotMk q (UqGl2.k₁ q * UqGl2.k₂Inv q) ∧
    chevalleyToUqGl2Quot q (chevKInv q) = UqGl2.quotMk q (UqGl2.k₁Inv q * UqGl2.k₂ q) ∧
    chevalleyToUqGl2Quot q (chevK q) = UqGl2.quotMk q (UqGl2.k₁ q) ^ 2 ∧
    chevalleyToUqGl2Quot q (chevKInv q) = UqGl2.quotMk q (UqGl2.k₁Inv q) ^ 2 := by
  refine ⟨chevalleyToUqGl2Quot_e q, chevalleyToUqGl2Quot_f q, ?_, ?_,
    chevalleyToUqGl2Quot_k q, chevalleyToUqGl2Quot_kInv q⟩
  · rw [chevalleyToUqGl2Quot_apply, chevalleyToUqGl2_k]
  · rw [chevalleyToUqGl2Quot_apply, chevalleyToUqGl2_kInv]

/-- The range of `chevalleyToUqGl2Quot q` equals `(UqGl2.sl2Subalgebra 𝕜 q).map (UqGl2.quotMk q)`.
-/
theorem chevalleyToUqGl2Quot_range (q : 𝕜) :
    (chevalleyToUqGl2Quot (𝕜 := 𝕜) q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2.UqGl2Quot 𝕜 q).range =
      (UqGl2.sl2Subalgebra 𝕜 q).map (UqGl2.quotMk q) := by
  rw [chevalleyToUqGl2Quot_toAlgHom, AlgHom.range_comp, chevalleyToUqGl2_range]

/-- The Hopf homomorphism `chevalleyToUqGl2Quot q` is an injective embedding onto
`(UqGl2.sl2Subalgebra 𝕜 q).map (UqGl2.quotMk q)`. -/
theorem chevalleyToUqGl2Quot_embedding (q : 𝕜) :
    Function.Injective (chevalleyToUqGl2Quot (𝕜 := 𝕜) q) ∧
      (chevalleyToUqGl2Quot (𝕜 := 𝕜) q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2.UqGl2Quot 𝕜 q).range =
        (UqGl2.sl2Subalgebra 𝕜 q).map (UqGl2.quotMk q) :=
  ⟨chevalleyToUqGl2Quot_injective q, chevalleyToUqGl2Quot_range q⟩

/-- When `(2 : 𝕜) ≠ 0`, `K₁` in `UqGl2Quot 𝕜 q` does not lie in the image of `Chevalley 𝕜 q`
under `chevalleyToUqGl2Quot q`, witnessing that `UqGl2Quot 𝕜 q` strictly contains `Chevalley 𝕜 q`.
-/
theorem quotMk_k₁_notMem_range_chevalleyToUqGl2Quot {q : 𝕜} (h2 : (2 : 𝕜) ≠ 0) :
    UqGl2.quotMk q (UqGl2.k₁ q) ∉
      (chevalleyToUqGl2Quot (𝕜 := 𝕜) q : Chevalley 𝕜 q →ₐ[𝕜] UqGl2.UqGl2Quot 𝕜 q).range := by
  rw [chevalleyToUqGl2Quot_range]
  exact UqGl2.quotMk_k₁_notMem_map_sl2Subalgebra q h2

/-- Compatibility of the Casimir elements under `chevalleyToUqGl2`: `chevCasimir q` maps to
`UqGl2.omega2 q`. -/
theorem chevalleyToUqGl2_chevCasimir (q : 𝕜) :
    chevalleyToUqGl2 q (chevCasimir q) = UqGl2.omega2 q := by
  rw [chevCasimir_def, UqGl2.omega2_def, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    chevalleyToUqGl2_f, chevalleyToUqGl2_e, chevalleyToUqGl2_k, chevalleyToUqGl2_kInv]

/-- Compatibility of the Casimir elements under `chevalleyToUqGl2Quot`: `chevCasimir q` maps to
`UqGl2.quotMk q (UqGl2.omega2 q)`. -/
theorem chevalleyToUqGl2Quot_chevCasimir (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevCasimir q) = UqGl2.quotMk q (UqGl2.omega2 q) := by
  rw [chevalleyToUqGl2Quot_apply, chevalleyToUqGl2_chevCasimir]

section ChevalleyLadder

/-- Matrix of `K` in the `(m + 1)`-dimensional Chevalley ladder representation: diagonal
`q ^ (m - 2i)`. -/
def chevalleyLadderK (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then q ^ ((m : ℤ) - 2 * (i : ℤ)) else 0

/-- Matrix of `K⁻¹` in the `(m + 1)`-dimensional Chevalley ladder representation: diagonal
`q ^ (2i - m)`. -/
def chevalleyLadderKInv (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then q ^ (2 * (i : ℤ) - (m : ℤ)) else 0

/-- Matrix of `E` in the `(m + 1)`-dimensional Chevalley ladder representation: superdiagonal
`[m - j + 1]_q` at `(j - 1, j)`. -/
noncomputable def chevalleyLadderE (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) then quantumInteger q ((m : ℤ) - (j : ℤ) + 1) else 0

/-- Matrix of `F` in the `(m + 1)`-dimensional Chevalley ladder representation: subdiagonal
`[i]_q` at `(i, i - 1)`. -/
noncomputable def chevalleyLadderF (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then quantumInteger q (i : ℤ) else 0

@[simp] theorem chevalleyLadderK_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    chevalleyLadderK q m i j = if i = j then q ^ ((m : ℤ) - 2 * (i : ℤ)) else 0 := (rfl)
@[simp] theorem chevalleyLadderKInv_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    chevalleyLadderKInv q m i j = if i = j then q ^ (2 * (i : ℤ) - (m : ℤ)) else 0 := (rfl)
@[simp] theorem chevalleyLadderE_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    chevalleyLadderE q m i j =
      if (i : ℕ) + 1 = (j : ℕ) then quantumInteger q ((m : ℤ) - (j : ℤ) + 1) else 0 := (rfl)
@[simp] theorem chevalleyLadderF_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    chevalleyLadderF q m i j =
      if (i : ℕ) = (j : ℕ) + 1 then quantumInteger q (i : ℤ) else 0 := (rfl)

private lemma chevalleyLadderK_mul_apply (q : 𝕜) (m : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i j : Fin (m + 1)) :
    (chevalleyLadderK q m * M) i j = q ^ ((m : ℤ) - 2 * (i : ℤ)) * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

private lemma mul_chevalleyLadderK_apply (q : 𝕜) (m : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i j : Fin (m + 1)) :
    (M * chevalleyLadderK q m) i j = M i j * q ^ ((m : ℤ) - 2 * (j : ℤ)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j] <;> simp +contextual

/-- `chevalleyLadderK q m * chevalleyLadderKInv q m = 1` for `q ≠ 0`. -/
theorem chevalleyLadderK_mul_KInv {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    chevalleyLadderK q m * chevalleyLadderKInv q m = 1 := by
  ext i j
  rw [chevalleyLadderK_mul_apply, chevalleyLadderKInv_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rw [← zpow_add₀ hq, show (m : ℤ) - 2 * (i : ℤ) + (2 * (i : ℤ) - (m : ℤ)) = 0 by ring,
      zpow_zero]
  · rw [mul_zero]

/-- `chevalleyLadderKInv q m * chevalleyLadderK q m = 1` for `q ≠ 0`. -/
theorem chevalleyLadderKInv_mul_K {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    chevalleyLadderKInv q m * chevalleyLadderK q m = 1 := by
  ext i j
  rw [mul_chevalleyLadderK_apply, chevalleyLadderKInv_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rw [← zpow_add₀ hq, show 2 * (i : ℤ) - (m : ℤ) + ((m : ℤ) - 2 * (i : ℤ)) = 0 by ring,
      zpow_zero]
  · rw [zero_mul]

/-- The ladder matrices satisfy `K * E = q ^ 2 • (E * K)` for `q ≠ 0`. -/
theorem chevalleyLadderK_mul_E {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    chevalleyLadderK q m * chevalleyLadderE q m =
      q ^ 2 • (chevalleyLadderE q m * chevalleyLadderK q m) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, chevalleyLadderK_mul_apply,
    mul_chevalleyLadderK_apply, chevalleyLadderE_apply]
  split_ifs with h
  · have hi : (m : ℤ) - 2 * (i : ℤ) = 2 + ((m : ℤ) - 2 * (j : ℤ)) := by omega
    rw [hi, zpow_add₀ hq, zpow_two]; ring
  · simp

/-- The ladder matrices satisfy `K * F = q⁻¹ ^ 2 • (F * K)` for `q ≠ 0`. -/
theorem chevalleyLadderK_mul_F {q : 𝕜} (hq : q ≠ 0) (m : ℕ) :
    chevalleyLadderK q m * chevalleyLadderF q m =
      q⁻¹ ^ 2 • (chevalleyLadderF q m * chevalleyLadderK q m) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, chevalleyLadderK_mul_apply,
    mul_chevalleyLadderK_apply, chevalleyLadderF_apply]
  split_ifs with h
  · have hi : (m : ℤ) - 2 * (i : ℤ) = -2 + ((m : ℤ) - 2 * (j : ℤ)) := by omega
    rw [hi, zpow_add₀ hq, zpow_neg, zpow_two]; ring
  · simp

private lemma chevalleyLadderE_mul_F_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    (chevalleyLadderE q m * chevalleyLadderF q m) i j =
      if i = j then quantumInteger q ((m : ℤ) - (i : ℤ)) * quantumInteger q ((i : ℤ) + 1)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < m
  · let i₁ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
    rw [Finset.sum_eq_single i₁]
    · have h1 : (i : ℕ) + 1 = (i₁ : ℕ) := rfl
      simp only [chevalleyLadderE_apply, chevalleyLadderF_apply, h1, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, ← h1]
        rw [show (m : ℤ) - ↑((i : ℕ) + 1) + 1 = (m : ℤ) - (i : ℤ) by push_cast; ring,
          show (↑((i : ℕ) + 1) : ℤ) = (i : ℤ) + 1 by push_cast; ring]
      · have h2 : (i₁ : ℕ) ≠ (j : ℕ) + 1 := by
          dsimp [i₁]; intro h; exact hij (Fin.ext (by omega))
        simp [hij, h2]
    · intro k _ hki₁
      have hk : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hki₁ (Fin.ext (by dsimp [i₁]; omega))
      simp [hk]
    · simp
  · have him : (i : ℕ) = m := by omega
    rw [Finset.sum_eq_zero fun k _ ↦ by simp [show (i : ℕ) + 1 ≠ (k : ℕ) by omega]]
    split_ifs with hij
    · simp [him]
    · rfl

private lemma chevalleyLadderF_mul_E_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    (chevalleyLadderF q m * chevalleyLadderE q m) i j =
      if i = j then quantumInteger q (i : ℤ) * quantumInteger q ((m : ℤ) - (i : ℤ) + 1)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < (i : ℕ)
  · let i₀ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have h1 : (i : ℕ) = (i₀ : ℕ) + 1 := by dsimp [i₀]; omega
      simp only [chevalleyLadderF_apply, chevalleyLadderE_apply, h1, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, h1]
      · have h2 : (i₀ : ℕ) + 1 ≠ (j : ℕ) := by
          dsimp [i₀]; intro h; exact hij (Fin.ext (by omega))
        simp [hij, h2]
    · intro k _ hki₀
      have hk : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hki₀ (Fin.ext (by dsimp [i₀]; omega))
      simp [hk]
    · simp
  · have hi0 : (i : ℕ) = 0 := by omega
    rw [Finset.sum_eq_zero fun k _ ↦ by simp [show (i : ℕ) ≠ (k : ℕ) + 1 by omega]]
    split_ifs with hij
    · simp [hi0]
    · rfl

/-- The ladder matrices satisfy `E * F - F * E = (q - q⁻¹)⁻¹ • (K - K⁻¹)` for `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
theorem chevalleyLadderE_mul_F_sub {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderE q m * chevalleyLadderF q m - chevalleyLadderF q m * chevalleyLadderE q m =
      (q - q⁻¹)⁻¹ • (chevalleyLadderK q m - chevalleyLadderKInv q m) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, chevalleyLadderE_mul_F_apply,
    chevalleyLadderF_mul_E_apply, chevalleyLadderK_apply, chevalleyLadderKInv_apply]
  split_ifs with hij
  · simp only [quantumInteger_def, zpow_add₀ hq, zpow_sub₀ hq, zpow_neg, zpow_mul', zpow_ofNat]
    have hq2 : q ^ 2 - 1 ≠ 0 := fun h ↦ hqd (by
      rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp, h, zero_div])
    set a := q ^ (m : ℤ)
    set b := q ^ (i : ℤ)
    have ha : a ≠ 0 := zpow_ne_zero _ hq
    have hb : b ≠ 0 := zpow_ne_zero _ hq
    field_simp [hq, hqd, hq2, ha, hb]; ring
  · simp

/-- Cleared-denominator `qComm 1` commutator relation for the Chevalley ladder matrices when
`q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem chevalleyLadder_sub_inv_smul_qComm {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    (q - q⁻¹) • qComm (1 : 𝕜) (chevalleyLadderE q m) (chevalleyLadderF q m) =
      chevalleyLadderK q m - chevalleyLadderKInv q m := by
  rw [qComm_one, chevalleyLadderE_mul_F_sub hq hqd, smul_smul, mul_inv_cancel₀ hqd, one_smul]

/-- The `(m + 1)`-dimensional Chevalley ladder representation
`Chevalley 𝕜 q →ₐ[𝕜] Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜` for `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
noncomputable def chevalleyLadderRep {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    Chevalley 𝕜 q →ₐ[𝕜] Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  chevLift q (chevalleyLadderE q m) (chevalleyLadderF q m)
    (chevalleyLadderK q m) (chevalleyLadderKInv q m)
    (chevalleyLadderK_mul_KInv hq m) (chevalleyLadderKInv_mul_K hq m)
    (chevalleyLadderK_mul_E hq m) (chevalleyLadderK_mul_F hq m)
    (chevalleyLadderE_mul_F_sub hq hqd m)

@[simp] theorem chevalleyLadderRep_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderRep hq hqd m (chevE q) = chevalleyLadderE q m := chevLift_e ..
@[simp] theorem chevalleyLadderRep_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderRep hq hqd m (chevF q) = chevalleyLadderF q m := chevLift_f ..
@[simp] theorem chevalleyLadderRep_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderRep hq hqd m (chevK q) = chevalleyLadderK q m := chevLift_k ..
@[simp] theorem chevalleyLadderRep_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderRep hq hqd m (chevKInv q) = chevalleyLadderKInv q m := chevLift_kInv ..

/-- In spin `$0$` (`m = 0`), `chevalleyLadderRep` acts trivially on `K` and by `0` on `E, F`. -/
theorem chevalleyLadderRep_zero {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyLadderRep hq hqd 0 (chevK q) = 1 ∧ chevalleyLadderRep hq hqd 0 (chevKInv q) = 1 ∧
    chevalleyLadderRep hq hqd 0 (chevE q) = 0 ∧ chevalleyLadderRep hq hqd 0 (chevF q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Explicit spin-$1/2$ (`m = 1`) matrix of `K` in `chevalleyLadderRep`. -/
theorem chevalleyLadderRep_one_k {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyLadderRep hq hqd 1 (chevK q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then q⁻¹ else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit spin-$1/2$ (`m = 1`) matrix of `K⁻¹` in `chevalleyLadderRep`. -/
theorem chevalleyLadderRep_one_kInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyLadderRep hq hqd 1 (chevKInv q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then q else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit spin-$1/2$ (`m = 1`) matrix of `E` in `chevalleyLadderRep`. -/
theorem chevalleyLadderRep_one_e {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyLadderRep hq hqd 1 (chevE q) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quantumInteger_one hqd]

/-- Explicit spin-$1/2$ (`m = 1`) matrix of `F` in `chevalleyLadderRep`. -/
theorem chevalleyLadderRep_one_f {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyLadderRep hq hqd 1 (chevF q) = Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quantumInteger_one hqd]

/-- Over `ℂ`, `chevalleyLadderRep hq hqd m` agrees for every `m : ℕ` with the matrix representation
of `LadderModule.rep` in the ladder basis `LadderModule.basis q m 1`. -/
theorem chevalleyLadderRep_eq_toMatrix {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ) :
    chevalleyLadderRep hq hqd m =
      (LinearMap.toMatrixAlgEquiv (LadderModule.basis q m 1)).toAlgHom.comp
        ((@LadderModule.rep q m 1 ⟨hq⟩).comp (chevalleyEquivTauCeti q).toAlgHom) := by
  let _ : Fact (q ≠ 0) := ⟨hq⟩
  apply chev_hom_ext
  · ext i j
    simp only [chevalleyLadderRep_e, chevalleyLadderE_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, chevalleyEquivTauCeti_e, LinearMap.toMatrixAlgEquiv_apply,
      ← LadderModule.smul_def, LadderModule.e_smul_basis, Units.val_one, Int.cast_one, one_mul,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LadderModule.basis_repr_vec]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rw [mul_zero]
  · ext i j
    simp only [chevalleyLadderRep_f, chevalleyLadderF_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, chevalleyEquivTauCeti_f, LinearMap.toMatrixAlgEquiv_apply,
      ← LadderModule.smul_def, LadderModule.f_smul_basis, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, LadderModule.basis_repr_vec]
    split_ifs with h1 h2 h2
    · rw [show (i : ℤ) = (j : ℤ) + 1 by exact h2, mul_one]
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rw [mul_zero]
  · ext i j
    simp only [chevalleyLadderRep_k, chevalleyLadderK_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, chevalleyEquivTauCeti_k, LinearMap.toMatrixAlgEquiv_apply,
      ← LadderModule.smul_def, LadderModule.k_smul_basis, Units.val_one, Int.cast_one, one_mul,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rw [h1, mul_one]
    · exfalso; exact h2 h1.symm
    · exfalso; exact h1 h2.symm
    · rw [mul_zero]

end ChevalleyLadder

end ChevalleySection

/-! ### 4. The equitable presentation, isomorphisms, Borel coideal, and ladder bridges -/

section EquitableSection

variable {𝕜 : Type*} [Field 𝕜]

/-- The three cyclic $q$-commutation relations of `Equitable 𝕜 q` in `qComm` form. -/
theorem eq_qComm_relations (q : 𝕜) :
    (q - q⁻¹)⁻¹ • qComm q (eqX q) (eqY q) = 1 ∧
    (q - q⁻¹)⁻¹ • qComm q (eqY q) (eqZ q) = 1 ∧
    (q - q⁻¹)⁻¹ • qComm q (eqZ q) (eqX q) = 1 :=
  ⟨eqX_qcomm_eqY, eqY_qcomm_eqZ, eqZ_qcomm_eqX⟩

/-- Expanded equitable $q$-commutator relations `[X, Y]_q = [Y, Z]_q = [Z, X]_q = (q - q⁻¹) • 1`
when `q - q⁻¹ ≠ 0`. -/
theorem eq_qComm_eq_smul_one {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    qComm q (eqX q) (eqY q) = (q - q⁻¹) • 1 ∧ qComm q (eqY q) (eqZ q) = (q - q⁻¹) • 1 ∧
    qComm q (eqZ q) (eqX q) = (q - q⁻¹) • 1 :=
  ⟨eqX_mul_eqY_sub hqd, eqY_mul_eqZ_sub hqd, eqZ_mul_eqX_sub hqd⟩

/-- Forward generator formulas for `equitableEquivChevalley`. -/
theorem equitableEquivChevalley_generators {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalley hq hqd (eqX q) = chevK q ∧
    equitableEquivChevalley hq hqd (eqXInv q) = chevKInv q ∧
    equitableEquivChevalley hq hqd (eqY q) = chevKInv q + (q - q⁻¹) • chevF q ∧
    equitableEquivChevalley hq hqd (eqZ q) =
      chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q) :=
  ⟨equitableEquivChevalley_x hq hqd, equitableEquivChevalley_xInv hq hqd,
   equitableEquivChevalley_y hq hqd, equitableEquivChevalley_z hq hqd⟩

/-- Inverse generator formulas for `equitableEquivChevalley`. -/
theorem equitableEquivChevalley_symm_generators {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevK q) = eqX q ∧
    (equitableEquivChevalley hq hqd).symm (chevKInv q) = eqXInv q ∧
    (equitableEquivChevalley hq hqd).symm (chevF q) = (q - q⁻¹)⁻¹ • (eqY q - eqXInv q) ∧
    (equitableEquivChevalley hq hqd).symm (chevE q) = (q⁻¹ * (q - q⁻¹)⁻¹) • (1 - eqX q * eqZ q) :=
  ⟨equitableEquivChevalley_symm_k hq hqd, equitableEquivChevalley_symm_kInv hq hqd,
   equitableEquivChevalley_symm_f hq hqd, equitableEquivChevalley_symm_e hq hqd⟩

/-- The alternative isomorphism `equitableEquivChevalleyAlt` equals `equitableEquivChevalley`
composed with the Chevalley involution `chevAut`. -/
theorem equitableEquivChevalleyAlt_eq_trans_chevAut {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd = (equitableEquivChevalley hq hqd).trans (chevAut q) := by
  apply AlgEquiv.coe_toAlgHom_injective; apply eq_hom_ext <;> simp

/-- Generator images under `equitableEquivChevalleyAlt`. -/
theorem equitableEquivChevalleyAlt_generators {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableEquivChevalleyAlt hq hqd (eqX q) = chevKInv q ∧
    equitableEquivChevalleyAlt hq hqd (eqXInv q) = chevK q ∧
    equitableEquivChevalleyAlt hq hqd (eqY q) = chevK q + (q - q⁻¹) • chevE q ∧
    equitableEquivChevalleyAlt hq hqd (eqZ q) = chevK q - (q * (q - q⁻¹)) • (chevK q * chevF q) :=
  ⟨equitableEquivChevalleyAlt_x hq hqd, equitableEquivChevalleyAlt_xInv hq hqd,
   equitableEquivChevalleyAlt_y hq hqd, equitableEquivChevalleyAlt_z hq hqd⟩

/-- Generator images under the Chevalley rescaling automorphism `chevRescale q a ha ℓ`. -/
theorem chevRescale_generators (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevE q) =
      a • (chevE q * ((chevKUnit q ^ ℓ : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q)) ∧
    chevRescale q a ha ℓ (chevF q) =
      a⁻¹ • (((chevKUnit q ^ (-ℓ) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) * chevF q) ∧
    chevRescale q a ha ℓ (chevK q) = chevK q ∧
    chevRescale q a ha ℓ (chevKInv q) = chevKInv q :=
  ⟨chevRescale_e q a ha ℓ, chevRescale_f q a ha ℓ, chevRescale_k q a ha ℓ,
   chevRescale_kInv q a ha ℓ⟩

/-- `chevRescale` fixes the Chevalley quantum Casimir element `chevCasimir q`. -/
@[simp]
theorem chevRescale_casimir (q a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    chevRescale q a ha ℓ (chevCasimir q) = chevCasimir q := by
  rw [chevCasimir_def, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    chevRescale_f, chevRescale_e, chevRescale_k, chevRescale_kInv, smul_mul_smul_comm,
    inv_mul_cancel₀ ha, one_smul]
  have hcomm := (commute_chevKUnit_chevF_mul_chevE (q := q)).units_zpow_left (-ℓ)
  have hkl : ((chevKUnit q ^ (-ℓ) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) *
      ((chevKUnit q ^ ℓ : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  rw [mul_assoc, ← mul_assoc (chevF q), ← mul_assoc _ (chevF q * chevE q), hcomm.eq, mul_assoc, hkl,
    mul_one]

/-- Family of equitable-to-Chevalley algebra isomorphisms parameterized by `a ≠ 0` and `ℓ : ℤ`. -/
def equitableEquivChevalleyRescaled {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) : Equitable 𝕜 q ≃ₐ[𝕜] Chevalley 𝕜 q :=
  (equitableEquivChevalley hq hqd).trans (chevRescale q a ha ℓ)

@[simp] theorem equitableEquivChevalleyRescaled_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    equitableEquivChevalleyRescaled hq hqd a ha ℓ (eqX q) = chevK q := by
  rw [equitableEquivChevalleyRescaled, AlgEquiv.trans_apply, equitableEquivChevalley_x,
    chevRescale_k]

@[simp] theorem equitableEquivChevalleyRescaled_xInv {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    equitableEquivChevalleyRescaled hq hqd a ha ℓ (eqXInv q) = chevKInv q := by
  rw [equitableEquivChevalleyRescaled, AlgEquiv.trans_apply, equitableEquivChevalley_xInv,
    chevRescale_kInv]

@[simp] theorem equitableEquivChevalleyRescaled_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    equitableEquivChevalleyRescaled hq hqd a ha ℓ (eqY q) =
      chevKInv q + (q - q⁻¹) • (a⁻¹ •
        (((chevKUnit q ^ (-ℓ) : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q) * chevF q)) := by
  rw [equitableEquivChevalleyRescaled, AlgEquiv.trans_apply, equitableEquivChevalley_y, map_add,
    map_smul, chevRescale_kInv, chevRescale_f]

@[simp] theorem equitableEquivChevalleyRescaled_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    equitableEquivChevalleyRescaled hq hqd a ha ℓ (eqZ q) =
      chevKInv q - (q * (q - q⁻¹)) • (chevKInv q *
        (a • (chevE q * ((chevKUnit q ^ ℓ : (Chevalley 𝕜 q)ˣ) : Chevalley 𝕜 q)))) := by
  rw [equitableEquivChevalleyRescaled, AlgEquiv.trans_apply, equitableEquivChevalley_z, map_sub,
    map_smul, map_mul, chevRescale_kInv, chevRescale_e]

@[simp] theorem equitableEquivChevalleyRescaled_eqCasimir {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (a : 𝕜) (ha : a ≠ 0) (ℓ : ℤ) :
    equitableEquivChevalleyRescaled hq hqd a ha ℓ (eqCasimir q) =
      (q - q⁻¹) ^ 2 • chevCasimir q := by
  rw [equitableEquivChevalleyRescaled, AlgEquiv.trans_apply, equitableEquivChevalley_eqCasimir,
    map_smul, chevRescale_casimir]

/-- Comultiplication formulas on all generators of `Equitable 𝕜 q`. -/
theorem eq_comul_generators (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Coalgebra.comul (R := 𝕜) (eqX q) = eqX q ⊗ₜ[𝕜] eqX q ∧
    Coalgebra.comul (R := 𝕜) (eqXInv q) = eqXInv q ⊗ₜ[𝕜] eqXInv q ∧
    Coalgebra.comul (R := 𝕜) (eqY q) = (eqY q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqY q ∧
    Coalgebra.comul (R := 𝕜) (eqZ q) = (eqZ q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqZ q :=
  ⟨eqComul_x q, eqComul_xInv q, eqComul_y q, eqComul_z q⟩

/-- Counit formulas on all generators of `Equitable 𝕜 q`. -/
theorem eq_counit_generators (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Coalgebra.counit (R := 𝕜) (eqX q) = 1 ∧ Coalgebra.counit (R := 𝕜) (eqXInv q) = 1 ∧
    Coalgebra.counit (R := 𝕜) (eqY q) = 1 ∧ Coalgebra.counit (R := 𝕜) (eqZ q) = 1 :=
  ⟨eqCounit_x q, eqCounit_xInv q, eqCounit_y q, eqCounit_z q⟩

/-- Antipode formulas on all generators of `Equitable 𝕜 q`. -/
theorem eq_antipode_generators (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    HopfAlgebra.antipode 𝕜 (eqX q) = eqXInv q ∧
    HopfAlgebra.antipode 𝕜 (eqXInv q) = eqX q ∧
    HopfAlgebra.antipode 𝕜 (eqY q) = 1 + eqX q - eqY q * eqX q ∧
    HopfAlgebra.antipode 𝕜 (eqZ q) = 1 + eqX q - eqZ q * eqX q :=
  ⟨eqAntipode_x q, eqAntipode_xInv q, eqAntipode_y q, eqAntipode_z q⟩

/-- The non-homogeneous Borel subalgebra `equitableBorel 𝕜 q = ⟨Y, Z⟩` is the image of
`BorelAlg 𝕜 q` and is a right coideal subalgebra of `Equitable 𝕜 q`. -/
theorem equitableBorel_rightCoideal (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (borelToEquitable q).range = equitableBorel 𝕜 q ∧
    ∀ ⦃b : Equitable 𝕜 q⦄, b ∈ equitableBorel 𝕜 q →
      Coalgebra.comul (R := 𝕜) b ∈
        (Algebra.TensorProduct.map (equitableBorel 𝕜 q).val
          (AlgHom.id 𝕜 (Equitable 𝕜 q))).range :=
  ⟨borelToEquitable_range q, fun _ hb ↦ comul_mem_equitableBorel_tensor q hb⟩

/-- The equitable quantum Casimir element `eqCasimir q = q X + q⁻¹ Y + q Z - q X Y Z` and its
centrality in `Equitable 𝕜 q`. -/
theorem eq_casimir_eq_and_mem_center {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    eqCasimir q = q • eqX q + q⁻¹ • eqY q + q • eqZ q - q • (eqX q * eqY q * eqZ q) ∧
      eqCasimir q ∈ Subalgebra.center 𝕜 (Equitable 𝕜 q) :=
  ⟨eqCasimir_def q, eqCasimir_mem_center hq hqd⟩

/-- Under the inverse of `equitableEquivChevalley`, `chevCasimir q` maps to
`((q - q⁻¹) ^ 2)⁻¹ • eqCasimir q`. -/
theorem equitableEquivChevalley_symm_chevCasimir {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (equitableEquivChevalley hq hqd).symm (chevCasimir q) = ((q - q⁻¹) ^ 2)⁻¹ • eqCasimir q := by
  apply (equitableEquivChevalley hq hqd).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, equitableEquivChevalley_eqCasimir, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hqd), one_smul]

/-- Spin-$0$ (`m = 0`) equitable matrices for `X`, `X⁻¹`, `Y`, and `Z`. -/
theorem equitableLadderRep_zero {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 0 (eqX q) = 1 ∧ equitableLadderRep hq hqd 0 (eqXInv q) = 1 ∧
    equitableLadderRep hq hqd 0 (eqY q) = 1 ∧ equitableLadderRep hq hqd 0 (eqZ q) = 1 :=
  ⟨equitableLadderRep_zero_x hq hqd, equitableLadderRep_zero_xInv hq hqd,
   equitableLadderRep_zero_y hq hqd, equitableLadderRep_zero_z hq hqd⟩

/-- Spin-$1/2$ (`m = 1`) equitable matrices for `X`, `X⁻¹`, `Y`, and `Z`. -/
theorem equitableLadderRep_one {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    equitableLadderRep hq hqd 1 (eqX q) = (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q else if i = 1 ∧ j = 1 then q⁻¹ else 0) ∧
    equitableLadderRep hq hqd 1 (eqXInv q) = (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 1 then q else 0) ∧
    equitableLadderRep hq hqd 1 (eqY q) = (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 1 ∧ j = 0 then q - q⁻¹
      else if i = 1 ∧ j = 1 then q else 0) ∧
    equitableLadderRep hq hqd 1 (eqZ q) = (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then q⁻¹ else if i = 0 ∧ j = 1 then q⁻¹ - q
      else if i = 1 ∧ j = 1 then q else 0) :=
  ⟨equitableLadderRep_one_x hq hqd, equitableLadderRep_one_xInv hq hqd,
   equitableLadderRep_one_y hq hqd, equitableLadderRep_one_z hq hqd⟩

section EquitableLadderBridge

/-- Recursive diagonal rescaling coefficients relating the Chevalley ladder basis `{v₀, …, v_m}`
to the equitable `[y]_{\mathrm{col}}` basis `{u₀, …, u_m}`:
`d_0 = 1` and `d_{k+1} = d_k * q^k [m - k]_q / [k + 1]_q`. -/
noncomputable def equitableScaleCoeff (q : 𝕜) (m : ℕ) : ℕ → 𝕜
  | 0 => 1
  | k + 1 => equitableScaleCoeff q m k *
      (q ^ (k : ℤ) * quantumInteger q ((m : ℤ) - (k : ℤ)) / quantumInteger q ((k : ℤ) + 1))

@[simp] theorem equitableScaleCoeff_zero (q : 𝕜) (m : ℕ) : equitableScaleCoeff q m 0 = 1 := (rfl)
@[simp] theorem equitableScaleCoeff_succ (q : 𝕜) (m k : ℕ) :
    equitableScaleCoeff q m (k + 1) = equitableScaleCoeff q m k *
      (q ^ (k : ℤ) * quantumInteger q ((m : ℤ) - (k : ℤ)) / quantumInteger q ((k : ℤ) + 1)) :=
  (rfl)

/-- For `m ≤ 1`, every diagonal rescaling coefficient equals `1` when `q - q⁻¹ ≠ 0`. -/
theorem equitableScaleCoeff_eq_one_of_le_one {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) {m : ℕ} (hm : m ≤ 1)
    (i : Fin (m + 1)) : equitableScaleCoeff q m (i : ℕ) = 1 := by
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases hi with h0 | h1
  · simp [h0]
  · have hm1 : m = 1 := by omega
    subst hm1; simp [h1, quantumInteger_one hqd]

/-- Whenever `q ≠ 0` and `[1]_q, …, [m]_q` are nonzero, every rescaling coefficient
`equitableScaleCoeff q m i` is nonzero for `i : Fin (m + 1)`. -/
theorem equitableScaleCoeff_ne_zero {q : 𝕜} (hq : q ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m → quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0)
    (i : Fin (m + 1)) : equitableScaleCoeff q m (i : ℕ) ≠ 0 := by
  have haux : ∀ n : ℕ, n ≤ m → equitableScaleCoeff q m n ≠ 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < m := by omega
      rw [equitableScaleCoeff_succ]
      exact mul_ne_zero (ih (by omega))
        (div_ne_zero (mul_ne_zero (zpow_ne_zero _ hq) (hqi k hk).2) (hqi k hk).1)
  exact haux (i : ℕ) (Nat.le_of_lt_succ i.isLt)

/-- Diagonal change-of-basis matrix `P` mapping Chevalley ladder matrices to equitable
`[y]_{\mathrm{col}}` matrices via `P * M * P⁻¹`. -/
noncomputable def equitableScaleMatrix (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then equitableScaleCoeff q m (i : ℕ) else 0

/-- Inverse diagonal change-of-basis matrix `P⁻¹`. -/
noncomputable def equitableScaleMatrixInv (q : 𝕜) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then (equitableScaleCoeff q m (i : ℕ))⁻¹ else 0

@[simp] theorem equitableScaleMatrix_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableScaleMatrix q m i j = if i = j then equitableScaleCoeff q m (i : ℕ) else 0 := (rfl)
@[simp] theorem equitableScaleMatrixInv_apply (q : 𝕜) (m : ℕ) (i j : Fin (m + 1)) :
    equitableScaleMatrixInv q m i j = if i = j then (equitableScaleCoeff q m (i : ℕ))⁻¹ else 0 :=
  (rfl)

private lemma equitableScaleMatrix_mul_apply (q : 𝕜) (m : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i j : Fin (m + 1)) :
    (equitableScaleMatrix q m * M) i j = equitableScaleCoeff q m (i : ℕ) * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

private lemma equitableScale_conj_apply (q : 𝕜) (m : ℕ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i j : Fin (m + 1)) :
    (equitableScaleMatrix q m * M * equitableScaleMatrixInv q m) i j =
      equitableScaleCoeff q m (i : ℕ) * M i j * (equitableScaleCoeff q m (j : ℕ))⁻¹ := by
  have h : ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜,
      (N * equitableScaleMatrixInv q m) i j = N i j * (equitableScaleCoeff q m (j : ℕ))⁻¹ := by
    intro N; rw [Matrix.mul_apply, Finset.sum_eq_single j] <;> simp +contextual
  rw [h, equitableScaleMatrix_mul_apply]

/-- `equitableScaleMatrix q m * equitableScaleMatrixInv q m = 1` when coefficients are nonzero. -/
theorem equitableScaleMatrix_mul_inv {q : 𝕜} (hq : q ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0) :
    equitableScaleMatrix q m * equitableScaleMatrixInv q m = 1 := by
  ext i j; rw [equitableScaleMatrix_mul_apply, equitableScaleMatrixInv_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact mul_inv_cancel₀ (equitableScaleCoeff_ne_zero hq m hqi i)
  · exact mul_zero _

/-- `equitableScaleMatrixInv q m * equitableScaleMatrix q m = 1` when coefficients are nonzero. -/
theorem equitableScaleMatrixInv_mul {q : 𝕜} (hq : q ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0) :
    equitableScaleMatrixInv q m * equitableScaleMatrix q m = 1 := by
  ext i j
  have h1 : (equitableScaleMatrixInv q m * equitableScaleMatrix q m) i j =
      (equitableScaleCoeff q m (i : ℕ))⁻¹ * equitableScaleMatrix q m i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [h1, equitableScaleMatrix_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact inv_mul_cancel₀ (equitableScaleCoeff_ne_zero hq m hqi i)
  · exact mul_zero _

private lemma conj_chevalleyLadderRep_x {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0) :
    equitableScaleMatrix q m *
        chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd (eqX q)) *
        equitableScaleMatrixInv q m = equitableLadderRep hq hqd m (eqX q) := by
  ext i j
  rw [equitableEquivChevalley_x, chevalleyLadderRep_k, equitableScale_conj_apply,
    chevalleyLadderK_apply, equitableLadderRep_x, equitableLadderX_apply]
  split_ifs with hij
  · subst hij
    rw [mul_assoc, mul_comm (q ^ ((m : ℤ) - 2 * (i : ℤ))), ← mul_assoc,
      mul_inv_cancel₀ (equitableScaleCoeff_ne_zero hq m hqi i), one_mul]
  · simp

private lemma conj_chevalleyLadderRep_y {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0) :
    equitableScaleMatrix q m *
        chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd (eqY q)) *
        equitableScaleMatrixInv q m = equitableLadderRep hq hqd m (eqY q) := by
  ext i j
  rw [equitableEquivChevalley_y, map_add, map_smul, chevalleyLadderRep_kInv, chevalleyLadderRep_f,
    equitableScale_conj_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    chevalleyLadderKInv_apply, chevalleyLadderF_apply, equitableLadderRep_y, equitableLadderY_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, show (i : ℕ) ≠ (i : ℕ) + 1 by omega, mul_zero, add_zero]
    rw [mul_assoc, mul_comm (q ^ (2 * (i : ℤ) - (m : ℤ))), ← mul_assoc,
      mul_inv_cancel₀ (equitableScaleCoeff_ne_zero hq m hqi i), one_mul]
  · by_cases hs : (i : ℕ) = (j : ℕ) + 1
    · have hjm : (j : ℕ) < m := by omega
      have hne0 := equitableScaleCoeff_ne_zero hq m hqi j
      have hqk := (hqi (j : ℕ) hjm).1
      simp only [hij, ↓reduceIte, hs, zero_add]
      rw [equitableScaleCoeff_succ]
      have hd : equitableScaleCoeff q m (j : ℕ) *
          (q ^ (j : ℤ) * quantumInteger q ((m : ℤ) - (j : ℤ)) / quantumInteger q ((j : ℤ) + 1)) *
          ((q - q⁻¹) * quantumInteger q ↑((j : ℕ) + 1)) *
          (equitableScaleCoeff q m (j : ℕ))⁻¹ =
          q ^ (j : ℤ) * ((q - q⁻¹) * quantumInteger q ((m : ℤ) - (j : ℤ))) := by
        push_cast; field_simp [hne0, hqk]
      rw [hd, quantumInteger_def, mul_div_cancel₀ _ hqd, mul_sub, ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 2 <;> ring
    · simp [hij, hs]

private lemma conj_chevalleyLadderRep_z {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0) :
    equitableScaleMatrix q m *
        chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd (eqZ q)) *
        equitableScaleMatrixInv q m = equitableLadderRep hq hqd m (eqZ q) := by
  ext i j
  rw [equitableEquivChevalley_z, map_sub, map_smul, map_mul, chevalleyLadderRep_kInv,
    chevalleyLadderRep_e, equitableScale_conj_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, chevalleyLadderKInv_apply, equitableLadderRep_z, equitableLadderZ_apply]
  have hke : (chevalleyLadderKInv q m * chevalleyLadderE q m) i j =
      q ^ (2 * (i : ℤ) - (m : ℤ)) * chevalleyLadderE q m i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [hke, chevalleyLadderE_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, show (i : ℕ) + 1 ≠ (i : ℕ) by omega, mul_zero, sub_zero]
    rw [mul_assoc, mul_comm (q ^ (2 * (i : ℤ) - (m : ℤ))), ← mul_assoc,
      mul_inv_cancel₀ (equitableScaleCoeff_ne_zero hq m hqi i), one_mul]
  · by_cases hs : (j : ℕ) = (i : ℕ) + 1
    · have him : (i : ℕ) < m := by omega
      have hne0 := equitableScaleCoeff_ne_zero hq m hqi i
      have hqm := (hqi (i : ℕ) him).2
      have h1 : ((i : ℕ) + 1 = (j : ℕ)) := hs.symm
      simp only [hij, ↓reduceIte, h1, zero_sub]
      rw [hs, equitableScaleCoeff_succ, show (m : ℤ) - ↑((i : ℕ) + 1) + 1 = (m : ℤ) - (i : ℤ) by
        push_cast; ring]
      have hd : equitableScaleCoeff q m (i : ℕ) *
          (-(q * (q - q⁻¹) * (q ^ (2 * (i : ℤ) - (m : ℤ)) *
            quantumInteger q ((m : ℤ) - (i : ℤ))))) *
          (equitableScaleCoeff q m (i : ℕ) *
            (q ^ (i : ℤ) * quantumInteger q ((m : ℤ) - (i : ℤ)) /
              quantumInteger q ((i : ℤ) + 1)))⁻¹ =
          -(q ^ ((i : ℤ) + 1 - (m : ℤ)) * ((q - q⁻¹) * quantumInteger q ((i : ℤ) + 1))) := by
        have hpow : q * q ^ (2 * (i : ℤ) - (m : ℤ)) * (q ^ (i : ℤ))⁻¹ =
            q ^ ((i : ℤ) + 1 - (m : ℤ)) := by
          rw [← zpow_neg, mul_assoc, ← zpow_add₀ hq]
          nth_rw 1 [← zpow_one q]
          rw [← zpow_add₀ hq]; congr 1; ring
        rw [← hpow]; field_simp [hne0, hqm, zpow_ne_zero (i : ℤ) hq]
      rw [hd, quantumInteger_def, mul_div_cancel₀ _ hqd, mul_sub, ← zpow_add₀ hq, ← zpow_add₀ hq]
      have hexp1 : (i : ℤ) + 1 - (m : ℤ) + ((i : ℤ) + 1) = 2 * ↑((i : ℕ) + 1) - (m : ℤ) := by
        push_cast; ring
      have hexp2 : (i : ℤ) + 1 - (m : ℤ) + -((i : ℤ) + 1) = -(m : ℤ) := by ring
      rw [hexp1, hexp2, neg_sub]
    · have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := fun h ↦ hs h.symm
      simp [hij, hs, h1]

/-- General `(m + 1)`-dimensional bridge over any field `𝕜`: conjugation by
`equitableScaleMatrix q m` transforms `chevalleyLadderRep hq hqd m ∘ equitableEquivChevalley hq hqd`
into `equitableLadderRep hq hqd m` whenever `q ≠ 0`, `q - q⁻¹ ≠ 0`, and `[1]_q, …, [m]_q` are
nonzero. -/
theorem equitableLadderRep_eq_conj_chevalleyLadderRep {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (m : ℕ)
    (hqi : ∀ k : ℕ, k < m → quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0)
    (x : Equitable 𝕜 q) :
    equitableLadderRep hq hqd m x =
      equitableScaleMatrix q m * chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd x) *
        equitableScaleMatrixInv q m := by
  let φ : Equitable 𝕜 q →ₐ[𝕜] Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    { toFun := fun y ↦ equitableScaleMatrix q m *
        chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd y) * equitableScaleMatrixInv q m
      map_one' := by simp only [map_one, mul_one]; exact equitableScaleMatrix_mul_inv hq m hqi
      map_mul' := fun y z ↦ by
        simp only [map_mul]
        calc equitableScaleMatrix q m * (chevalleyLadderRep hq hqd m
              (equitableEquivChevalley hq hqd y) *
              chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd z)) *
              equitableScaleMatrixInv q m
            = equitableScaleMatrix q m * (chevalleyLadderRep hq hqd m
                (equitableEquivChevalley hq hqd y) * 1 *
                chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd z)) *
                equitableScaleMatrixInv q m := by simp only [mul_one]
          _ = _ := by rw [← equitableScaleMatrixInv_mul hq m hqi]; simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun y z ↦ by simp only [map_add, mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one, mul_smul_comm,
          smul_mul_assoc, mul_one, equitableScaleMatrix_mul_inv hq m hqi,
          ← Algebra.algebraMap_eq_smul_one] }
  have hfn : φ = equitableLadderRep hq hqd m := by
    apply eq_hom_ext
    · exact conj_chevalleyLadderRep_x hq hqd m hqi
    · exact conj_chevalleyLadderRep_y hq hqd m hqi
    · exact conj_chevalleyLadderRep_z hq hqd m hqi
  exact (DFunLike.congr_fun hfn x).symm

/-- For `m ≤ 1`, `equitableScaleMatrix q m = 1` when `q - q⁻¹ ≠ 0`, so `equitableLadderRep` equals
`chevalleyLadderRep ∘ equitableEquivChevalley` directly without conjugation. -/
theorem equitableLadderRep_eq_chevalleyLadderRep_of_le_one {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    {m : ℕ} (hm : m ≤ 1) (x : Equitable 𝕜 q) :
    equitableLadderRep hq hqd m x =
      chevalleyLadderRep hq hqd m (equitableEquivChevalley hq hqd x) := by
  have hqi : ∀ k : ℕ, k < m →
      quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - (k : ℤ)) ≠ 0 := by
    intro k hk
    have hk0 : k = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hk0 hm1; simp [quantumInteger_one hqd]
  have hP : equitableScaleMatrix q m = 1 := by
    ext i j; rw [equitableScaleMatrix_apply, Matrix.one_apply]
    split_ifs with hij
    · exact equitableScaleCoeff_eq_one_of_le_one hqd hm i
    · rfl
  have hPInv : equitableScaleMatrixInv q m = 1 := by
    ext i j; rw [equitableScaleMatrixInv_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [equitableScaleCoeff_eq_one_of_le_one hqd hm i, inv_one]
    · rfl
  rw [equitableLadderRep_eq_conj_chevalleyLadderRep hq hqd m hqi x, hP, hPInv, one_mul, mul_one]

/-- Over `ℂ`, for every `m : ℕ` with `[1]_q, …, [m]_q` nonzero, `equitableLadderRep hq hqd m` is
conjugate via `equitableScaleMatrix q m` to `LadderModule.rep` in `LadderModule.basis q m 1`
composed with `equitableEquivTauCeti`. -/
theorem equitableLadderRep_eq_conj_toMatrix {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (m : ℕ)
    (hqi : ∀ k : ℕ, k < m → quantumInteger q ((k : ℤ) + 1) ≠ 0 ∧ quantumInteger q ((m : ℤ) - k) ≠ 0)
    (x : Equitable ℂ q) :
    equitableLadderRep hq hqd m x =
      equitableScaleMatrix q m *
        LinearMap.toMatrixAlgEquiv (LadderModule.basis q m 1)
          ((@LadderModule.rep q m 1 ⟨hq⟩) (equitableEquivTauCeti hq hqd x)) *
        equitableScaleMatrixInv q m := by
  rw [equitableLadderRep_eq_conj_chevalleyLadderRep hq hqd m hqi x, chevalleyLadderRep_eq_toMatrix]
  rfl

/-- At a generic parameter `q : ℂ`, the nonvanishing hypothesis of
`equitableLadderRep_eq_conj_toMatrix` holds automatically for all `m : ℕ`. -/
theorem equitableLadderRep_eq_conj_toMatrix_of_generic {q : ℂ}
    (hq : IsGenericQuantumParameter q) (m : ℕ) (x : Equitable ℂ q) :
    equitableLadderRep hq.ne_zero hq.sub_inv_ne_zero m x =
      equitableScaleMatrix q m *
        LinearMap.toMatrixAlgEquiv (LadderModule.basis q m 1)
          ((@LadderModule.rep q m 1 ⟨hq.ne_zero⟩)
            (equitableEquivTauCeti hq.ne_zero hq.sub_inv_ne_zero x)) *
        equitableScaleMatrixInv q m :=
  equitableLadderRep_eq_conj_toMatrix hq.ne_zero hq.sub_inv_ne_zero m
    (fun k hk ↦ ⟨quantumInteger_ne_zero hq (by omega), quantumInteger_ne_zero hq (by omega)⟩) x

end EquitableLadderBridge

end EquitableSection

end Papers.arxiv_2106_11715
