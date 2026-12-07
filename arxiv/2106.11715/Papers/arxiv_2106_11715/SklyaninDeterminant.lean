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

public import Papers.arxiv_2106_11715.SpectralAlgebra

import Mathlib.Tactic

/-!
# Sklyanin Quantum Determinant $\Gamma(u)$ and Table 1 Specializations

This module formalizes the Sklyanin quantum determinant $\Gamma(u)$, its Laurent-polynomial
expansion into the central elements $\Gamma_0$ and $\Gamma_1$ of $\mathcal{A}$, and the three
algebra specializations $\varphi_c, \varphi_e, \varphi'_c : \mathcal{A} \to U_q(\mathfrak{sl}_2)$
(together with the cyclic rotation specialization $r \circ \varphi_e$) from Section 4
(`\label{sec4}`, `main.tex` lines 1589--1668) of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`) under standard Lean
axioms.

## Main declarations

* `gamma0`, `gamma1`, `sklyaninGamma`, `sq_mul_sklyaninGamma_eq`, `sklyaninGamma_eq`,
  `gamma0_mem_center`, `gamma1_mem_center`, `sklyaninGamma_mem_center`,
  `commute_sklyaninGamma_kSpectralGen`: Sklyanin quantum determinant $\Gamma(u)$, polynomial
  expansion, and centrality of $\Gamma_0$, $\Gamma_1$, and $\Gamma(u)$ in `SpectralAlg`.
* `quad_qcomm_raw`, `specPhiChev`, `specPhiQuad`, `specPhiEq`, `specPhiEqRot`, `specPhiChevPrime`,
  `specPhiChev_gamma0`, `specPhiChev_gamma1`, `specPhiQuad_gamma0`, `specPhiQuad_gamma1`,
  `specPhiEq_gamma0`, `specPhiEq_gamma1`, `specPhiEqRot_gamma0`, `specPhiEqRot_gamma1`,
  `specPhiChevPrime_gamma0`, `specPhiChevPrime_gamma1`: the specializations
  $\varphi_c, \varphi_e, \varphi'_c$ of Table 1, the cyclic rotation specialization
  $r \circ \varphi_e$, and the images of $\Gamma_0$ and $\Gamma_1$.

## Source correspondence

Corresponds to `main.tex` lines 1590--1668:

* `\label{gamma}`, `(4.13)`--`(4.14)`, `\label{gam1}` (`main.tex:1590--1611`):
  `gamma0`, `gamma1`, `sklyaninGamma`, `sq_mul_sklyaninGamma_eq`, `sklyaninGamma_eq`,
  `gamma0_mem_center`, `gamma1_mem_center`, `sklyaninGamma_mem_center`,
  `commute_sklyaninGamma_kSpectralGen`.
* Table 1 (`\label{table:spec}`, `main.tex:1613--1668`): `specPhiChev`, `specPhiQuad`,
  `specPhiEq`, `specPhiEqRot`, `specPhiChevPrime`, `specPhiChev_gamma0`, `specPhiChev_gamma1`,
  `specPhiEq_gamma0`, `specPhiEq_gamma1`, `specPhiEqRot_gamma0`, `specPhiEqRot_gamma1`,
  `specPhiChevPrime_gamma0`, `specPhiChevPrime_gamma1`.

## Formalization Notes

* Equation `(4.14)` (`main.tex:1599`): evaluating $\Gamma(u) =
  \mathrm{tr}_{12}(P^-_{12} (\tilde{\mathcal{K}}_g(u) \otimes \mathbb{I}) R^{(0)}
  (\mathbb{I} \otimes \tilde{\mathcal{K}}_g(u q)))$ (`(4.13)` with `(4.11)`) produces an overall
  scalar denominator $q^2 (q - q^{-1})^2$ relative to the printed polynomial right-hand side; the
  exact identity is proved in `sq_mul_sklyaninGamma_eq` and `sklyaninGamma_eq`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

/-! ### 1. Sklyanin quantum determinant $\Gamma(u)$ and centrality of $\Gamma_0, \Gamma_1$ -/

section SklyaninDeterminant

variable {𝕜 : Type*} [Field 𝕜]

/-- Quadratic central element $\Gamma_0$ of `SpectralAlg`. -/
def gamma0 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  (2 : 𝕜)⁻¹ • ((q - q⁻¹) ^ 2 •
      (specW0 q kPlus kMinus epsPlus epsMinus * specW1 q kPlus kMinus epsPlus epsMinus +
        specW1 q kPlus kMinus epsPlus epsMinus * specW0 q kPlus kMinus epsPlus epsMinus) -
    (q ^ 2 - q⁻¹ ^ 2) •
      (kPlus • specZ1Tilde q kPlus kMinus epsPlus epsMinus +
        kMinus • specZ1 q kPlus kMinus epsPlus epsMinus))

/-- Definitional unfolding of `gamma0` in terms of the generators of `SpectralAlg`. -/
theorem gamma0_def (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    gamma0 q kPlus kMinus epsPlus epsMinus =
      (2 : 𝕜)⁻¹ • ((q - q⁻¹) ^ 2 •
          (specW0 q kPlus kMinus epsPlus epsMinus * specW1 q kPlus kMinus epsPlus epsMinus +
            specW1 q kPlus kMinus epsPlus epsMinus * specW0 q kPlus kMinus epsPlus epsMinus) -
        (q ^ 2 - q⁻¹ ^ 2) •
          (kPlus • specZ1Tilde q kPlus kMinus epsPlus epsMinus +
            kMinus • specZ1 q kPlus kMinus epsPlus epsMinus)) := by rfl

/-- Quadratic central element $\Gamma_1$ of `SpectralAlg`. -/
def gamma1 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  (2 : 𝕜)⁻¹ •
    (specZ1 q kPlus kMinus epsPlus epsMinus * specZ1Tilde q kPlus kMinus epsPlus epsMinus +
      specZ1Tilde q kPlus kMinus epsPlus epsMinus * specZ1 q kPlus kMinus epsPlus epsMinus +
      (q + q⁻¹) • (epsPlus • specW1 q kPlus kMinus epsPlus epsMinus +
        epsMinus • specW0 q kPlus kMinus epsPlus epsMinus))

/-- Definitional unfolding of `gamma1` in terms of the generators of `SpectralAlg`. -/
theorem gamma1_def (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    gamma1 q kPlus kMinus epsPlus epsMinus =
      (2 : 𝕜)⁻¹ •
        (specZ1 q kPlus kMinus epsPlus epsMinus * specZ1Tilde q kPlus kMinus epsPlus epsMinus +
          specZ1Tilde q kPlus kMinus epsPlus epsMinus * specZ1 q kPlus kMinus epsPlus epsMinus +
          (q + q⁻¹) • (epsPlus • specW1 q kPlus kMinus epsPlus epsMinus +
            epsMinus • specW0 q kPlus kMinus epsPlus epsMinus)) := by rfl

/-- Sklyanin quantum determinant $\Gamma(u) = \mathrm{tr}_{12}(P^-_{12} (\tilde{\mathcal{K}}_g(u)
\otimes \mathbb{I}) R^{(0)} (\mathbb{I} \otimes \tilde{\mathcal{K}}_g(u q)))$ in `SpectralAlg`. -/
def sklyaninGamma (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  tr12 ((algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix (pMinus 𝕜) *
    leg1 (kSpectralGen q kPlus kMinus epsPlus epsMinus u) *
    (algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix (rZero q) *
    leg2 (kSpectralGen q kPlus kMinus epsPlus epsMinus (u * q)))

/-- Definitional unfolding of `sklyaninGamma` as a partial trace. -/
theorem sklyaninGamma_def (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    sklyaninGamma q kPlus kMinus epsPlus epsMinus u =
      tr12 ((algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix (pMinus 𝕜) *
        leg1 (kSpectralGen q kPlus kMinus epsPlus epsMinus u) *
        (algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix (rZero q) *
        leg2 (kSpectralGen q kPlus kMinus epsPlus epsMinus (u * q))) := by rfl

private lemma sq_mul_sklyaninGamma_gen {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0)
    (h2 : (2 : 𝕜) ≠ 0) (w0 w1 z1 z1t : A) :
    (q ^ 2 * (q - q⁻¹) ^ 2) •
        tr12 ((algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) *
          leg1 (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u) *
          (algebraMap 𝕜 A).mapMatrix (rZero q) *
          leg2 (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t (u * q))) =
      (u ^ 2 * q ^ 4) • ((2 : 𝕜)⁻¹ • ((q - q⁻¹) ^ 2 • (w0 * w1 + w1 * w0) -
          (q ^ 2 - q⁻¹ ^ 2) • (kPlus • z1t + kMinus • z1))) -
        ((q - q⁻¹) ^ 2 * q ^ 2) • ((2 : 𝕜)⁻¹ • (z1 * z1t + z1t * z1 +
          (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0))) -
        (kPlus * kMinus * u ^ 4 * q ^ 6) • 1 +
        ((q - q⁻¹) ^ 2 * epsPlus * epsMinus * u⁻¹ ^ 2) • 1 := by
  have hq2' : q ^ 2 - 1 ≠ 0 := fun hs ↦ hqd (by
    apply mul_left_cancel₀ hq
    rw [mul_sub, mul_inv_cancel₀ hq, mul_zero, ← sq, hs])
  have hq2 : -1 + q ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  let K := kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u
  let K' := kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t (u * q)
  let M := leg1 K * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K'
  have htr := two_mul_tr12_pMinus_mul (A := A) h2 M
  have hassoc : (algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) * leg1 K *
      (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K' =
      (algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) * M := by simp only [M, Matrix.mul_assoc]
  have htwo : (2 : 𝕜) • ((q ^ 2 * (q - q⁻¹) ^ 2) •
        tr12 ((algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) * M)) =
      (2 : 𝕜) • ((u ^ 2 * q ^ 4) • ((2 : 𝕜)⁻¹ • ((q - q⁻¹) ^ 2 • (w0 * w1 + w1 * w0) -
          (q ^ 2 - q⁻¹ ^ 2) • (kPlus • z1t + kMinus • z1))) -
        ((q - q⁻¹) ^ 2 * q ^ 2) • ((2 : 𝕜)⁻¹ • (z1 * z1t + z1t * z1 +
          (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0))) -
        (kPlus * kMinus * u ^ 4 * q ^ 6) • (1 : A) +
        ((q - q⁻¹) ^ 2 * epsPlus * epsMinus * u⁻¹ ^ 2) • (1 : A)) := by
    rw [smul_comm (2 : 𝕜) (q ^ 2 * (q - q⁻¹) ^ 2), Algebra.smul_def (2 : 𝕜), map_ofNat, htr]
    simp only [M, (leg1_mul_rZero_mul_leg2_apply q K K' _ _ _ _).1, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, one_smul, K, K', kGenMat_00, kGenMat_01, kGenMat_10, kGenMat_11,
      add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_sub, smul_smul, mul_inv_rev]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu, h2] <;> ring
  rw [hassoc]
  exact (smul_right_inj h2).mp htwo

/-- Exact cleared-denominator Laurent-polynomial expansion of the Sklyanin determinant in terms of
`gamma0` and `gamma1` when `q ≠ 0`, `q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem sq_mul_sklyaninGamma_eq {q kPlus kMinus epsPlus epsMinus u : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    (q ^ 2 * (q - q⁻¹) ^ 2) • sklyaninGamma q kPlus kMinus epsPlus epsMinus u =
      (u ^ 2 * q ^ 4) • gamma0 q kPlus kMinus epsPlus epsMinus -
        ((q - q⁻¹) ^ 2 * q ^ 2) • gamma1 q kPlus kMinus epsPlus epsMinus -
        (kPlus * kMinus * u ^ 4 * q ^ 6) • 1 +
        ((q - q⁻¹) ^ 2 * epsPlus * epsMinus * u⁻¹ ^ 2) • 1 := by
  rw [sklyaninGamma_def, kSpectralGen_def, kSpectralGen_def, gamma0_def, gamma1_def]
  exact sq_mul_sklyaninGamma_gen hq hqd hu h2 ..

/-- Explicit Laurent-polynomial formula for `sklyaninGamma` solved for $\Gamma(u)$ when `q ≠ 0`,
`q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem sklyaninGamma_eq {q kPlus kMinus epsPlus epsMinus u : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    sklyaninGamma q kPlus kMinus epsPlus epsMinus u =
      (q ^ 2 * (q - q⁻¹) ^ 2)⁻¹ •
        ((u ^ 2 * q ^ 4) • gamma0 q kPlus kMinus epsPlus epsMinus -
           ((q - q⁻¹) ^ 2 * q ^ 2) • gamma1 q kPlus kMinus epsPlus epsMinus -
          (kPlus * kMinus * u ^ 4 * q ^ 6) • 1 +
          ((q - q⁻¹) ^ 2 * epsPlus * epsMinus * u⁻¹ ^ 2) • 1) := by
  have hc : q ^ 2 * (q - q⁻¹) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 hqd)
  have hm := congrArg ((q ^ 2 * (q - q⁻¹) ^ 2)⁻¹ • ·) (sq_mul_sklyaninGamma_eq hq hqd hu h2
    (kPlus := kPlus) (kMinus := kMinus) (epsPlus := epsPlus) (epsMinus := epsMinus))
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm

private lemma comm_self_symm_prod {A : Type*} [Ring A] [Algebra 𝕜 A] {s₁ s₂ : 𝕜} {x y a b : A}
    (hxy : x * y - y * x = s₁ • a + s₂ • b) :
    x * (x * y + y * x) - (x * y + y * x) * x =
      s₁ • (x * a + a * x) + s₂ • (x * b + b * x) := by
  have hid : x * (x * y + y * x) - (x * y + y * x) * x =
      x * (x * y - y * x) + (x * y - y * x) * x := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel
  rw [hid, hxy]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel

private lemma comm_symm_prod_of_qsq {A : Type*} [Ring A] [Algebra 𝕜 A] {q c₁ c₂ : 𝕜}
    (hq : q ≠ 0) {x a b : A}
    (hxa : x * a = q ^ 2 • (a * x) + c₁ • 1)
    (hxb : x * b = q⁻¹ ^ 2 • (b * x) + c₂ • 1) :
    x * (a * b + b * a) - (a * b + b * a) * x =
      ((1 + q⁻¹ ^ 2) * c₁) • b + ((q ^ 2 + 1) * c₂) • a := by
  have h1 : x * (a * b) = a * b * x + (q ^ 2 * c₂) • a + c₁ • b := by
    rw [← mul_assoc, hxa, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc a x b, hxb,
      mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hq, one_pow, one_smul, mul_one, ← mul_assoc]
  have h2 : x * (b * a) = b * a * x + (q⁻¹ ^ 2 * c₁) • b + c₂ • a := by
    rw [← mul_assoc, hxb, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc b x a, hxa,
      mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hq, one_pow, one_smul, mul_one, ← mul_assoc]
  rw [mul_add, h1, h2, add_mul]
  match_scalars <;> ring

private lemma commute_generators_gamma0_core {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) {w0 w1 z1 z1t : A}
    (hw01 : w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1)
    (hw0z1 : qComm q w0 z1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q z1t w0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q w1 z1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q z1 w1 = -(kPlus * epsMinus) • 1)
    (hz1z1t : z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) :
    let H0 := (q - q⁻¹) • (w0 * w1 + w1 * w0) - (q + q⁻¹) • (kPlus • z1t + kMinus • z1)
    Commute w0 H0 ∧ Commute w1 H0 ∧ Commute z1 H0 ∧ Commute z1t H0 := by
  intro H0
  have hw10 : w1 * w0 - w0 * w1 = (-kPlus) • z1t + kMinus • z1 := by
    rw [← neg_sub, hw01, neg_sub, neg_smul, sub_eq_add_neg, add_comm]
  have hw0z1' := (mul_of_qComm_eq_neg hq hw0z1).1
  have hz1w0' := (mul_of_qComm_eq_neg hq hw0z1).2
  have hz1tw0' := (mul_of_qComm_eq_neg hq hz1tw0).1
  have hw0z1t' := (mul_of_qComm_eq_neg hq hz1tw0).2
  have hw1z1t' := (mul_of_qComm_eq_neg hq hw1z1t).1
  have hz1tw1' := (mul_of_qComm_eq_neg hq hw1z1t).2
  have hz1w1' := (mul_of_qComm_eq_neg hq hz1w1).1
  have hw1z1' := (mul_of_qComm_eq_neg hq hz1w1).2
  have hcomm_iff : ∀ g : A, Commute g H0 ↔ g * H0 - H0 * g = 0 := fun g ↦
    ⟨fun h ↦ sub_eq_zero.mpr h.eq, fun h ↦ sub_eq_zero.mp h⟩
  refine ⟨(hcomm_iff w0).mpr ?_, (hcomm_iff w1).mpr ?_, (hcomm_iff z1).mpr ?_,
    (hcomm_iff z1t).mpr ?_⟩
  · have hc := comm_self_symm_prod (a := z1t) (b := z1) (s₁ := kPlus) (s₂ := -kMinus)
      (by simpa only [neg_smul, ← sub_eq_add_neg] using hw01)
    dsimp only [H0]
    have hlin : w0 * ((q - q⁻¹) • (w0 * w1 + w1 * w0) -
          (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) -
        ((q - q⁻¹) • (w0 * w1 + w1 * w0) - (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) * w0 =
        (q - q⁻¹) • (w0 * (w0 * w1 + w1 * w0) - (w0 * w1 + w1 * w0) * w0) -
          (q + q⁻¹) • (kPlus • (w0 * z1t - z1t * w0) + kMinus • (w0 * z1 - z1 * w0)) := by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub]; abel
    rw [hlin, hc]
    simp only [hw0z1', hw0z1t', smul_add, smul_sub, smul_smul, neg_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hc := comm_self_symm_prod hw10
    dsimp only [H0]
    have hlin : w1 * ((q - q⁻¹) • (w0 * w1 + w1 * w0) -
          (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) -
        ((q - q⁻¹) • (w0 * w1 + w1 * w0) - (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) * w1 =
        (q - q⁻¹) • (w1 * (w1 * w0 + w0 * w1) - (w1 * w0 + w0 * w1) * w1) -
          (q + q⁻¹) • (kPlus • (w1 * z1t - z1t * w1) + kMinus • (w1 * z1 - z1 * w1)) := by
      rw [add_comm (w0 * w1) (w1 * w0)]
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub]; abel
    rw [hlin, hc]
    simp only [hw1z1t', hw1z1', smul_add, smul_sub, smul_smul, neg_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hc := comm_symm_prod_of_qsq hq hz1w0'
      (by simpa only [sub_eq_add_neg, ← neg_smul] using hz1w1')
    dsimp only [H0]
    have hlin : z1 * ((q - q⁻¹) • (w0 * w1 + w1 * w0) -
          (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) -
        ((q - q⁻¹) • (w0 * w1 + w1 * w0) - (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) * z1 =
        (q - q⁻¹) • (z1 * (w0 * w1 + w1 * w0) - (w0 * w1 + w1 * w0) * z1) -
          ((q + q⁻¹) * kPlus) • (z1 * z1t - z1t * z1) := by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub, smul_smul]; abel
    rw [hlin, hc, hz1z1t]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hc := comm_symm_prod_of_qsq hq hz1tw1'
      (by simpa only [sub_eq_add_neg, ← neg_smul] using hz1tw0')
    dsimp only [H0]
    have hlin : z1t * ((q - q⁻¹) • (w0 * w1 + w1 * w0) -
          (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) -
        ((q - q⁻¹) • (w0 * w1 + w1 * w0) - (q + q⁻¹) • (kPlus • z1t + kMinus • z1)) * z1t =
        (q - q⁻¹) • (z1t * (w1 * w0 + w0 * w1) - (w1 * w0 + w0 * w1) * z1t) +
          ((q + q⁻¹) * kMinus) • (z1 * z1t - z1t * z1) := by
      rw [add_comm (w0 * w1) (w1 * w0)]
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub, smul_smul]; abel
    rw [hlin, hc, hz1z1t]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> field_simp [hq] <;> ring

private lemma commute_generators_gamma1_core {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) {w0 w1 z1 z1t : A}
    (hw01 : w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1)
    (hw0z1 : qComm q w0 z1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q z1t w0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q w1 z1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q z1 w1 = -(kPlus * epsMinus) • 1)
    (hz1z1t : z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) :
    let G1 := z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)
    Commute w0 G1 ∧ Commute w1 G1 ∧ Commute z1 G1 ∧ Commute z1t G1 := by
  intro G1
  have hw0z1' := (mul_of_qComm_eq_neg hq hw0z1).1
  have hw0z1t' := (mul_of_qComm_eq_neg hq hz1tw0).2
  have hw1z1t' := (mul_of_qComm_eq_neg hq hw1z1t).1
  have hw1z1' := (mul_of_qComm_eq_neg hq hz1w1).2
  have hz1w0' := (mul_of_qComm_eq_neg hq hw0z1).2
  have hz1w1' := (mul_of_qComm_eq_neg hq hz1w1).1
  have hz1tw0' := (mul_of_qComm_eq_neg hq hz1tw0).1
  have hz1tw1' := (mul_of_qComm_eq_neg hq hw1z1t).2
  have hcomm_iff : ∀ g : A, Commute g G1 ↔ g * G1 - G1 * g = 0 := fun g ↦
    ⟨fun h ↦ sub_eq_zero.mpr h.eq, fun h ↦ sub_eq_zero.mp h⟩
  refine ⟨(hcomm_iff w0).mpr ?_, (hcomm_iff w1).mpr ?_, (hcomm_iff z1).mpr ?_,
    (hcomm_iff z1t).mpr ?_⟩
  · have hc := comm_symm_prod_of_qsq hq hw0z1t'
      (by simpa only [sub_eq_add_neg, ← neg_smul] using hw0z1')
    dsimp only [G1]
    have hlin : w0 * (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) -
        (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) * w0 =
        (w0 * (z1t * z1 + z1 * z1t) - (z1t * z1 + z1 * z1t) * w0) +
          ((q + q⁻¹) * epsPlus) • (w0 * w1 - w1 * w0) := by
      rw [add_comm (z1 * z1t) (z1t * z1)]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul]
      abel
    rw [hlin, hc, hw01]
    simp only [smul_sub, smul_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hc := comm_symm_prod_of_qsq hq hw1z1'
      (by simpa only [sub_eq_add_neg, ← neg_smul] using hw1z1t')
    dsimp only [G1]
    have hlin : w1 * (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) -
        (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) * w1 =
        (w1 * (z1 * z1t + z1t * z1) - (z1 * z1t + z1t * z1) * w1) -
          ((q + q⁻¹) * epsMinus) • (w0 * w1 - w1 * w0) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul]
      abel
    rw [hlin, hc, hw01]
    simp only [smul_sub, smul_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hc := comm_self_symm_prod (a := w1) (b := w0)
      (s₁ := (q - q⁻¹) * epsPlus) (s₂ := -((q - q⁻¹) * epsMinus))
      (by simpa only [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg] using hz1z1t)
    dsimp only [G1]
    have hlin : z1 * (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) -
        (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) * z1 =
        (z1 * (z1 * z1t + z1t * z1) - (z1 * z1t + z1t * z1) * z1) +
          (q + q⁻¹) • (epsPlus • (z1 * w1 - w1 * z1) + epsMinus • (z1 * w0 - w0 * z1)) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]; abel
    rw [hlin, hc]
    simp only [hz1w1', hz1w0', smul_add, smul_sub, smul_smul, neg_smul]
    match_scalars <;> field_simp [hq] <;> ring
  · have hz1tz1 : z1t * z1 - z1 * z1t =
        (-((q - q⁻¹) * epsPlus)) • w1 + ((q - q⁻¹) * epsMinus) • w0 := by
      rw [← neg_sub, hz1z1t, smul_sub, neg_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg,
        add_comm]
    have hc := comm_self_symm_prod hz1tz1
    dsimp only [G1]
    have hlin : z1t * (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) -
        (z1 * z1t + z1t * z1 + (q + q⁻¹) • (epsPlus • w1 + epsMinus • w0)) * z1t =
        (z1t * (z1t * z1 + z1 * z1t) - (z1t * z1 + z1 * z1t) * z1t) +
          (q + q⁻¹) • (epsPlus • (z1t * w1 - w1 * z1t) + epsMinus • (z1t * w0 - w0 * z1t)) := by
      rw [add_comm (z1 * z1t) (z1t * z1)]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]; abel
    rw [hlin, hc]
    simp only [hz1tw1', hz1tw0', smul_add, smul_sub, smul_smul, neg_smul]
    match_scalars <;> field_simp [hq] <;> ring

/-- The element `gamma0` belongs to the center of `SpectralAlg` when `q ≠ 0`. -/
theorem gamma0_mem_center {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) :
    gamma0 q kPlus kMinus epsPlus epsMinus ∈
      Subalgebra.center 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) := by
  have hcore := commute_generators_gamma0_core hq
    (specW0_mul_specW1_sub q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_w0_z1 q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_z1Tilde_w0 q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_w1_z1Tilde q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_z1_w1 q kPlus kMinus epsPlus epsMinus)
    (specZ1_mul_specZ1Tilde_sub q kPlus kMinus epsPlus epsMinus)
  have hfac : gamma0 q kPlus kMinus epsPlus epsMinus = ((2 : 𝕜)⁻¹ * (q - q⁻¹)) •
      ((q - q⁻¹) • (specW0 q kPlus kMinus epsPlus epsMinus *
          specW1 q kPlus kMinus epsPlus epsMinus +
        specW1 q kPlus kMinus epsPlus epsMinus *
          specW0 q kPlus kMinus epsPlus epsMinus) -
        (q + q⁻¹) • (kPlus • specZ1Tilde q kPlus kMinus epsPlus epsMinus +
          kMinus • specZ1 q kPlus kMinus epsPlus epsMinus)) := by
    rw [gamma0_def, smul_sub, smul_smul, smul_smul]; match_scalars <;> ring
  rw [Subalgebra.mem_center_iff]; intro a; rw [hfac]
  exact spectral_commute_of_commute_generators
    (hcore.1.smul_right _) (hcore.2.1.smul_right _)
    (hcore.2.2.1.smul_right _) (hcore.2.2.2.smul_right _) a

/-- The element `gamma1` belongs to the center of `SpectralAlg` when `q ≠ 0`. -/
theorem gamma1_mem_center {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) :
    gamma1 q kPlus kMinus epsPlus epsMinus ∈
      Subalgebra.center 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) := by
  have hcore := commute_generators_gamma1_core hq
    (specW0_mul_specW1_sub q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_w0_z1 q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_z1Tilde_w0 q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_w1_z1Tilde q kPlus kMinus epsPlus epsMinus)
    (spec_qComm_z1_w1 q kPlus kMinus epsPlus epsMinus)
    (specZ1_mul_specZ1Tilde_sub q kPlus kMinus epsPlus epsMinus)
  rw [Subalgebra.mem_center_iff]; intro a; rw [gamma1_def]
  exact spectral_commute_of_commute_generators
    (hcore.1.smul_right _) (hcore.2.1.smul_right _)
    (hcore.2.2.1.smul_right _) (hcore.2.2.2.smul_right _) a

/-- The Sklyanin quantum determinant `sklyaninGamma` lies in the center of `SpectralAlg` when
`q ≠ 0`, `q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem sklyaninGamma_mem_center {q kPlus kMinus epsPlus epsMinus u : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    sklyaninGamma q kPlus kMinus epsPlus epsMinus u ∈
      Subalgebra.center 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) := by
  rw [sklyaninGamma_eq hq hqd hu h2]
  exact Subalgebra.smul_mem _ (add_mem (sub_mem (sub_mem
    (Subalgebra.smul_mem _ (gamma0_mem_center hq) _)
    (Subalgebra.smul_mem _ (gamma1_mem_center hq) _))
    (Subalgebra.smul_mem _ (one_mem _) _))
    (Subalgebra.smul_mem _ (one_mem _) _)) _

/-- Every matrix entry of `kSpectralGen` commutes with `sklyaninGamma` when `q ≠ 0`,
`q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem commute_sklyaninGamma_kSpectralGen {q kPlus kMinus epsPlus epsMinus u : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (h2 : (2 : 𝕜) ≠ 0) (v : 𝕜) (i j : Fin 2) :
    Commute (sklyaninGamma q kPlus kMinus epsPlus epsMinus u)
      (kSpectralGen q kPlus kMinus epsPlus epsMinus v i j) :=
  (Subalgebra.mem_center_iff.mp (sklyaninGamma_mem_center hq hqd hu h2)
    (kSpectralGen q kPlus kMinus epsPlus epsMinus v i j)).symm

end SklyaninDeterminant

/-! ### 2. Algebra specializations $\varphi_c, \varphi_e, \varphi'_c : \mathcal{A} \to
U_q(\mathfrak{sl}_2)$ -/

section Table1Specializations

variable {𝕜 : Type*} [Field 𝕜]

/-- First Chevalley specialization $\varphi_c : \mathcal{A} \to U_q(\mathfrak{sl}_2)$ at
$(k_+, k_-, \bar{\epsilon}_+, \bar{\epsilon}_-) = (0, 0, 1, 1)$. -/
def specPhiChev (q : 𝕜) : SpectralAlg 𝕜 q 0 0 1 1 →ₐ[𝕜] Chevalley 𝕜 q :=
  spectralLift q 0 0 1 1
    (chevK q) (chevKInv q)
    ((q - q⁻¹) • (chevF q * chevK q)) ((q - q⁻¹) • (chevKInv q * chevE q))
    (by simp)
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [qComm_smul_right, qComm_def, ← mul_assoc, chevK_mul_chevF, smul_mul_assoc, smul_smul,
          sq, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, sub_self, smul_zero]; simp)
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [qComm_smul_left, qComm_def, chevK_mul_chevKInv_mul, mul_assoc, chevE_mul_chevK,
          mul_smul_comm, chevKInv_mul_chevK_mul, smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ hq,
          one_mul, sub_self, smul_zero]; simp)
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [qComm_smul_right, qComm_def, mul_assoc, chevE_mul_chevKInv, mul_smul_comm, smul_smul,
          sq, ← mul_assoc q⁻¹ q q, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero]; simp)
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [qComm_smul_left, qComm_def, mul_assoc, chevK_mul_chevKInv, mul_one, ← mul_assoc,
          chevKInv_mul_chevF, smul_mul_assoc, mul_assoc, chevKInv_mul_chevK, mul_one, smul_smul,
          sq, ← mul_assoc q⁻¹ q q, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero]; simp)
    (by
      rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
      · simp [hd]
      · have hq : q ≠ 0 := by rintro rfl; simp at hd
        have hfe : (chevF q * chevK q) * (chevKInv q * chevE q) = chevF q * chevE q := by
          rw [mul_assoc, chevK_mul_chevKInv_mul]
        have hef : (chevKInv q * chevE q) * (chevF q * chevK q) = chevE q * chevF q := by
          rw [chevF_mul_chevK, mul_smul_comm, mul_assoc (chevKInv q), ← mul_assoc (chevE q),
            chevE_mul_chevK, smul_mul_assoc, mul_smul_comm, mul_assoc (chevK q),
            chevKInv_mul_chevK_mul, smul_smul, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_smul]
        rw [smul_mul_smul_comm, smul_mul_smul_comm, hfe, hef, ← smul_sub, ← neg_sub (chevE q * _),
          chevE_mul_chevF_sub, smul_neg, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one,
          ← smul_neg, neg_sub, one_smul, one_smul])

/-- Image of `specW0` under `specPhiChev`. -/
@[simp] theorem specPhiChev_w0 (q : 𝕜) :
    specPhiChev q (specW0 q 0 0 1 1) = chevK q := by
  dsimp [specPhiChev]; exact spectralLift_w0 ..

/-- Image of `specW1` under `specPhiChev`. -/
@[simp] theorem specPhiChev_w1 (q : 𝕜) :
    specPhiChev q (specW1 q 0 0 1 1) = chevKInv q := by
  dsimp [specPhiChev]; exact spectralLift_w1 ..

/-- Image of `specZ1` under `specPhiChev`. -/
@[simp] theorem specPhiChev_z1 (q : 𝕜) :
    specPhiChev q (specZ1 q 0 0 1 1) = (q - q⁻¹) • (chevF q * chevK q) := by
  dsimp [specPhiChev]; exact spectralLift_z1 ..

/-- Image of `specZ1Tilde` under `specPhiChev`. -/
@[simp] theorem specPhiChev_z1Tilde (q : 𝕜) :
    specPhiChev q (specZ1Tilde q 0 0 1 1) = (q - q⁻¹) • (chevKInv q * chevE q) := by
  dsimp [specPhiChev]; exact spectralLift_z1Tilde ..

/-- Evaluation $\varphi_c(\Gamma_0) = (q - q^{-1})^2 \cdot 1$ when `(2 : 𝕜) ≠ 0`. -/
theorem specPhiChev_gamma0 (q : 𝕜) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiChev q (gamma0 q 0 0 1 1) = (q - q⁻¹) ^ 2 • 1 := by
  rw [gamma0_def, map_smul, map_sub, map_smul, map_add, map_mul, map_mul, map_smul, map_add,
    map_smul, map_smul, specPhiChev_w0, specPhiChev_w1, chevK_mul_chevKInv, chevKInv_mul_chevK]
  simp only [zero_smul, add_zero, smul_zero, sub_zero, ← two_smul 𝕜 (1 : Chevalley 𝕜 q), smul_smul]
  match_scalars; field_simp [h2]

/-- Evaluation $\varphi_c(\Gamma_1) = (q - q^{-1})^2 \Omega_c$ when `q ≠ 0`, `q - q⁻¹ ≠ 0`, and
`(2 : 𝕜) ≠ 0`. -/
theorem specPhiChev_gamma1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiChev q (gamma1 q 0 0 1 1) = (q - q⁻¹) ^ 2 • chevCasimir q := by
  have hfe : (chevF q * chevK q) * (chevKInv q * chevE q) = chevF q * chevE q := by
    rw [mul_assoc, chevK_mul_chevKInv_mul]
  have hef : (chevKInv q * chevE q) * (chevF q * chevK q) = chevE q * chevF q := by
    rw [chevF_mul_chevK, mul_smul_comm, mul_assoc (chevKInv q), ← mul_assoc (chevE q),
      chevE_mul_chevK, smul_mul_assoc, mul_smul_comm, mul_assoc (chevK q),
      chevKInv_mul_chevK_mul, smul_smul, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_smul]
  have hc1 : (q - q⁻¹) ^ 2 • chevCasimir q =
      q⁻¹ • chevK q + q • chevKInv q + (q - q⁻¹) ^ 2 • (chevE q * chevF q) := by
    rw [(chev_casimir_forms q).1, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd),
      one_smul]
  have hc2 : (q - q⁻¹) ^ 2 • chevCasimir q =
      q • chevK q + q⁻¹ • chevKInv q + (q - q⁻¹) ^ 2 • (chevF q * chevE q) :=
    chev_sq_sub_inv_smul_casimir hqd
  have htwo : (2 : 𝕜) • specPhiChev q (gamma1 q 0 0 1 1) =
      (2 : 𝕜) • ((q - q⁻¹) ^ 2 • chevCasimir q) := by
    rw [gamma1_def, map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul,
      two_smul 𝕜 ((q - q⁻¹) ^ 2 • chevCasimir q)]
    nth_rw 1 [hc1]; rw [hc2]
    simp only [map_add, map_mul, map_smul, specPhiChev_w0, specPhiChev_w1, specPhiChev_z1,
      specPhiChev_z1Tilde, one_smul, smul_mul_smul_comm, ← sq, hfe, hef]
    match_scalars <;> ring
  exact (smul_right_inj h2).mp htwo

/-- Unnormalized $q$-commutator relations among `quadX`, `quadY`, and `quadZ` in `UqSl2Quad 𝕜 q`
when `q - q⁻¹ ≠ 0`. -/
theorem quad_qcomm_raw {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    qComm q (quadX q : UqSl2Quad 𝕜 q) (quadY q) = (q - q⁻¹) • 1 ∧
      qComm q (quadY q : UqSl2Quad 𝕜 q) (quadZ q) = (q - q⁻¹) • 1 ∧
      qComm q (quadZ q : UqSl2Quad 𝕜 q) (quadX q) = (q - q⁻¹) • 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp
      (by simpa [qComm_def] using quadX_qcomm_quadY)
  · exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp
      (by simpa [qComm_def] using quadY_qcomm_quadZ)
  · exact (inv_sub_inv_smul_qComm_eq_one_iff hqd _ _).mp
      (by simpa [qComm_def] using quadZ_qcomm_quadX)

/-- Uninverted quadratic lift of the equitable specialization $\varphi_e$ into `UqSl2Quad 𝕜 q`,
enabling composition with the cyclic rotation automorphism `quadRotate`. -/
def specPhiQuad {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    SpectralAlg 𝕜 q 0 (q - q⁻¹) 1 1 →ₐ[𝕜] UqSl2Quad 𝕜 q :=
  have hraw := quad_qcomm_raw (𝕜 := 𝕜) hqd
  have hw01 : quadX q * quadY q - quadY q * quadX q =
      (0 : 𝕜) • (-quadZ q) - (q - q⁻¹) • (q⁻¹ • (quadY q * quadX q - (1 : UqSl2Quad 𝕜 q))) := by
    have hxy := hraw.1
    rw [qComm_def] at hxy
    have hxy' : quadX q * quadY q =
        q⁻¹ ^ 2 • (quadY q * quadX q) + (q⁻¹ * (q - q⁻¹)) • (1 : UqSl2Quad 𝕜 q) := by
      have hm := congrArg (q⁻¹ • ·) (eq_add_of_sub_eq' hxy)
      simpa only [smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq, add_comm] using hm
    rw [hxy']; simp only [zero_smul, zero_sub, smul_sub, smul_smul]
    match_scalars
    · field_simp [hq]; ring
    · ring
  have hw0z1 : qComm q (quadX q) (q⁻¹ • (quadY q * quadX q - (1 : UqSl2Quad 𝕜 q))) =
      -((0 : 𝕜) * 1) • 1 := by
    have hxy := hraw.1; rw [qComm_def] at hxy
    have hsub : (q • (quadX q * quadY q) - q⁻¹ • (quadY q * quadX q)) * quadX q =
        (q - q⁻¹) • quadX q := by rw [hxy, smul_mul_assoc, one_mul]
    rw [qComm_smul_right, qComm_def]
    have hexp : q • (quadX q * (quadY q * quadX q - 1)) -
        q⁻¹ • ((quadY q * quadX q - 1) * quadX q) =
        (q • (quadX q * quadY q) - q⁻¹ • (quadY q * quadX q)) * quadX q -
          (q - q⁻¹) • quadX q := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, smul_sub, smul_mul_assoc, mul_assoc, sub_smul]
      abel
    rw [hexp, hsub, sub_self, smul_zero]; simp
  have hz1tw0 : qComm q (-quadZ q) (quadX q) = -((q - q⁻¹) * 1) • (1 : UqSl2Quad 𝕜 q) := by
    rw [qComm_neg_left, hraw.2.2, mul_one, neg_smul]
  have hw1z1t : qComm q (quadY q) (-quadZ q) = -((q - q⁻¹) * 1) • (1 : UqSl2Quad 𝕜 q) := by
    rw [qComm_neg_right, hraw.2.1, mul_one, neg_smul]
  have hz1w1 : qComm q (q⁻¹ • (quadY q * quadX q - (1 : UqSl2Quad 𝕜 q))) (quadY q) =
      -((0 : 𝕜) * 1) • 1 := by
    have hxy := hraw.1; rw [qComm_def] at hxy
    have hsub : quadY q * (q • (quadX q * quadY q) - q⁻¹ • (quadY q * quadX q)) =
        (q - q⁻¹) • quadY q := by rw [hxy, mul_smul_comm, mul_one]
    rw [qComm_smul_left, qComm_def]
    have hexp : q • ((quadY q * quadX q - 1) * quadY q) -
        q⁻¹ • (quadY q * (quadY q * quadX q - 1)) =
        quadY q * (q • (quadX q * quadY q) - q⁻¹ • (quadY q * quadX q)) -
          (q - q⁻¹) • quadY q := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, smul_sub, mul_smul_comm, mul_assoc, sub_smul]
      abel
    rw [hexp, hsub, sub_self, smul_zero]; simp
  spectralLift q 0 (q - q⁻¹) 1 1
    (quadX q) (quadY q) (q⁻¹ • (quadY q * quadX q - 1)) (-quadZ q)
    hw01 hw0z1 hz1tw0 hw1z1t hz1w1
    (spectral_adwg_of_wg1_wg3 hq (Or.inr hqd) hw01 hw0z1 hz1tw0 hw1z1t hz1w1)

/-- Image of `specW0` under `specPhiQuad`. -/
@[simp] theorem specPhiQuad_w0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiQuad hq hqd (specW0 q 0 (q - q⁻¹) 1 1) = quadX q := by
  dsimp [specPhiQuad]; exact spectralLift_w0 ..

/-- Image of `specW1` under `specPhiQuad`. -/
@[simp] theorem specPhiQuad_w1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiQuad hq hqd (specW1 q 0 (q - q⁻¹) 1 1) = quadY q := by
  dsimp [specPhiQuad]; exact spectralLift_w1 ..

/-- Image of `specZ1` under `specPhiQuad`. -/
@[simp] theorem specPhiQuad_z1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiQuad hq hqd (specZ1 q 0 (q - q⁻¹) 1 1) = q⁻¹ • (quadY q * quadX q - 1) := by
  dsimp [specPhiQuad]; exact spectralLift_z1 ..

/-- Image of `specZ1Tilde` under `specPhiQuad`. -/
@[simp] theorem specPhiQuad_z1Tilde {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiQuad hq hqd (specZ1Tilde q 0 (q - q⁻¹) 1 1) = -quadZ q := by
  dsimp [specPhiQuad]; exact spectralLift_z1Tilde ..

/-- Image of `gamma0` under `specPhiQuad`. -/
theorem specPhiQuad_gamma0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiQuad hq hqd (gamma0 q 0 (q - q⁻¹) 1 1) = (q - q⁻¹) ^ 2 • 1 := by
  have hxy := (quad_qcomm_raw (𝕜 := 𝕜) hqd).1; rw [qComm_def] at hxy
  have hxy' : quadX q * quadY q =
      q⁻¹ ^ 2 • (quadY q * quadX q) + (q⁻¹ * (q - q⁻¹)) • (1 : UqSl2Quad 𝕜 q) := by
    have hm := congrArg (q⁻¹ • ·) (eq_add_of_sub_eq' hxy)
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq, add_comm] using hm
  have htwo : (2 : 𝕜) • specPhiQuad hq hqd (gamma0 q 0 (q - q⁻¹) 1 1) =
      (2 : 𝕜) • ((q - q⁻¹) ^ 2 • (1 : UqSl2Quad 𝕜 q)) := by
    rw [gamma0_def, map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]
    simp only [map_sub, map_add, map_mul, map_smul, specPhiQuad_w0, specPhiQuad_w1,
      specPhiQuad_z1, zero_smul, zero_add, hxy', smul_add, smul_sub, smul_smul]
    match_scalars <;> field_simp [hq] <;> ring
  exact (smul_right_inj h2).mp htwo

/-- Image of `gamma1` under `specPhiQuad` equals `quadCasimir q`. -/
theorem specPhiQuad_gamma1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiQuad hq hqd (gamma1 q 0 (q - q⁻¹) 1 1) = quadCasimir q := by
  have hraw := quad_qcomm_raw (𝕜 := 𝕜) hqd
  have hyx : q⁻¹ • (quadY q * quadX q * quadZ q) =
      q • (quadX q * quadY q * quadZ q) - (q - q⁻¹) • quadZ q := by
    have h := hraw.1; rw [qComm_def] at h
    have hm : q⁻¹ • (quadY q * quadX q) =
        q • (quadX q * quadY q) - (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm
    calc q⁻¹ • (quadY q * quadX q * quadZ q)
        = (q⁻¹ • (quadY q * quadX q)) * quadZ q := by rw [smul_mul_assoc]
      _ = (q • (quadX q * quadY q) - (q - q⁻¹) • 1) * quadZ q := by rw [hm]
      _ = q • (quadX q * quadY q * quadZ q) - (q - q⁻¹) • quadZ q := by
          rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hzy : q⁻¹ • (quadZ q * (quadY q * quadX q)) =
      q • (quadY q * quadZ q * quadX q) - (q - q⁻¹) • quadX q := by
    have h := hraw.2.1; rw [qComm_def] at h
    have hm : q⁻¹ • (quadZ q * quadY q) =
        q • (quadY q * quadZ q) - (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm
    calc q⁻¹ • (quadZ q * (quadY q * quadX q))
        = (q⁻¹ • (quadZ q * quadY q)) * quadX q := by rw [← mul_assoc, smul_mul_assoc]
      _ = (q • (quadY q * quadZ q) - (q - q⁻¹) • 1) * quadX q := by rw [hm]
      _ = q • (quadY q * quadZ q * quadX q) - (q - q⁻¹) • quadX q := by
          rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have htwo : (2 : 𝕜) • specPhiQuad hq hqd (gamma1 q 0 (q - q⁻¹) 1 1) =
      (2 : 𝕜) • quadCasimir q := by
    rw [gamma1_def, map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul,
      two_smul 𝕜 (quadCasimir q)]
    nth_rw 1 [quadCasimir_def]; rw [quadCasimir_cyclic]
    simp only [map_add, map_mul, map_smul, specPhiQuad_w0, specPhiQuad_w1, specPhiQuad_z1,
      specPhiQuad_z1Tilde, one_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, sub_mul,
      mul_sub, one_mul, mul_one, smul_sub, smul_neg, hyx, hzy, smul_add, neg_sub, sub_neg_eq_add]
    match_scalars <;> ring
  exact (smul_right_inj h2).mp htwo

/-- Equitable specialization $\varphi_e : \mathcal{A} \to U_q(\mathfrak{sl}_2)$ at
$(k_+, k_-, \bar{\epsilon}_+, \bar{\epsilon}_-) = (0, q - q^{-1}, 1, 1)$. -/
def specPhiEq {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    SpectralAlg 𝕜 q 0 (q - q⁻¹) 1 1 →ₐ[𝕜] Equitable 𝕜 q :=
  (quadToEquitable q).comp (specPhiQuad hq hqd)

/-- Definitional unfolding of `specPhiEq` as a composition through `UqSl2Quad`. -/
theorem specPhiEq_def {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEq hq hqd = (quadToEquitable (𝕜 := 𝕜) q).comp (specPhiQuad hq hqd) := by rfl

/-- Image of `specW0` under `specPhiEq`. -/
@[simp] theorem specPhiEq_w0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEq hq hqd (specW0 q 0 (q - q⁻¹) 1 1) = eqX q := by simp [specPhiEq_def]

/-- Image of `specW1` under `specPhiEq`. -/
@[simp] theorem specPhiEq_w1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEq hq hqd (specW1 q 0 (q - q⁻¹) 1 1) = eqY q := by simp [specPhiEq_def]

/-- Image of `specZ1` under `specPhiEq`. -/
@[simp] theorem specPhiEq_z1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEq hq hqd (specZ1 q 0 (q - q⁻¹) 1 1) = q⁻¹ • (eqY q * eqX q - 1) := by
  simp [specPhiEq_def]

/-- Image of `specZ1Tilde` under `specPhiEq`. -/
@[simp] theorem specPhiEq_z1Tilde {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEq hq hqd (specZ1Tilde q 0 (q - q⁻¹) 1 1) = -eqZ q := by simp [specPhiEq_def]

/-- Evaluation $\varphi_e(\Gamma_0) = (q - q^{-1})^2 \cdot 1$ when `q ≠ 0`, `q - q⁻¹ ≠ 0`, and
`(2 : 𝕜) ≠ 0`. -/
theorem specPhiEq_gamma0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiEq hq hqd (gamma0 q 0 (q - q⁻¹) 1 1) = (q - q⁻¹) ^ 2 • 1 := by
  rw [specPhiEq_def, AlgHom.comp_apply, specPhiQuad_gamma0 hq hqd h2, map_smul, map_one]

/-- Evaluation $\varphi_e(\Gamma_1) = \Omega_e$ when `q ≠ 0`, `q - q⁻¹ ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem specPhiEq_gamma1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiEq hq hqd (gamma1 q 0 (q - q⁻¹) 1 1) = eqCasimir q := by
  rw [specPhiEq_def, AlgHom.comp_apply, specPhiQuad_gamma1 hq hqd h2, quadToEquitable_quadCasimir]

/-- Cyclically rotated equitable specialization $r \circ \varphi_e : \mathcal{A} \to
U_q(\mathfrak{sl}_2)$, sending $(X, Y, Z) \mapsto (Y, Z, X)$ via `quadRotate`. -/
def specPhiEqRot {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    SpectralAlg 𝕜 q 0 (q - q⁻¹) 1 1 →ₐ[𝕜] Equitable 𝕜 q :=
  (quadToEquitable q).comp ((quadRotate q).toAlgHom.comp (specPhiQuad hq hqd))

/-- Definitional unfolding of `specPhiEqRot` via `quadRotate` and `specPhiQuad`. -/
theorem specPhiEqRot_def {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEqRot hq hqd =
      (quadToEquitable (𝕜 := 𝕜) q).comp ((quadRotate q).toAlgHom.comp (specPhiQuad hq hqd)) := by
  rfl

/-- Image of `specW0` under `specPhiEqRot`. -/
@[simp] theorem specPhiEqRot_w0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEqRot hq hqd (specW0 q 0 (q - q⁻¹) 1 1) = eqY q := by simp [specPhiEqRot_def]

/-- Image of `specW1` under `specPhiEqRot`. -/
@[simp] theorem specPhiEqRot_w1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEqRot hq hqd (specW1 q 0 (q - q⁻¹) 1 1) = eqZ q := by simp [specPhiEqRot_def]

/-- Image of `specZ1` under `specPhiEqRot`. -/
@[simp] theorem specPhiEqRot_z1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEqRot hq hqd (specZ1 q 0 (q - q⁻¹) 1 1) = q⁻¹ • (eqZ q * eqY q - 1) := by
  simp [specPhiEqRot_def]

/-- Image of `specZ1Tilde` under `specPhiEqRot`. -/
@[simp] theorem specPhiEqRot_z1Tilde {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    specPhiEqRot hq hqd (specZ1Tilde q 0 (q - q⁻¹) 1 1) = -eqX q := by simp [specPhiEqRot_def]

/-- Image of `gamma0` under the rotated specialization `specPhiEqRot`. -/
theorem specPhiEqRot_gamma0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiEqRot hq hqd (gamma0 q 0 (q - q⁻¹) 1 1) = (q - q⁻¹) ^ 2 • 1 := by
  rw [specPhiEqRot_def, AlgHom.comp_apply, AlgHom.comp_apply, specPhiQuad_gamma0 hq hqd h2,
    map_smul, map_one, map_smul, map_one]

/-- Image of `gamma1` under the rotated specialization `specPhiEqRot` equals `eqCasimir q`. -/
theorem specPhiEqRot_gamma1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiEqRot hq hqd (gamma1 q 0 (q - q⁻¹) 1 1) = eqCasimir q := by
  rw [specPhiEqRot_def, AlgHom.comp_apply, AlgHom.comp_apply, specPhiQuad_gamma1 hq hqd h2,
    AlgEquiv.coe_toAlgHom, quadRotate_quadCasimir, quadToEquitable_quadCasimir]

/-- Second Chevalley specialization $\varphi'_c : \mathcal{A} \to U_q(\mathfrak{sl}_2)$ at
$(k_+, k_-, \bar{\epsilon}_+, \bar{\epsilon}_-) = (1, 1, 0, 0)$ when `q ≠ 0`. -/
def specPhiChevPrime {q : 𝕜} (hq : q ≠ 0) :
    SpectralAlg 𝕜 q 1 1 0 0 →ₐ[𝕜] Chevalley 𝕜 q :=
  spectralLift q 1 1 0 0
    (chevE q) (chevF q) (-(q - q⁻¹)⁻¹ • chevK q) (-(q - q⁻¹)⁻¹ • chevKInv q)
    (by
      rw [chevE_mul_chevF_sub, one_smul, one_smul, neg_smul, neg_smul, sub_neg_eq_add,
        ← sub_eq_neg_add, ← smul_sub])
    (by
      rw [neg_smul, qComm_neg_right, qComm_smul_right, qComm_def, chevK_mul_chevE, smul_smul,
        sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero, neg_zero]; simp)
    (by
      rw [neg_smul, qComm_neg_left, qComm_smul_left, qComm_def, chevE_mul_chevKInv, smul_smul,
        sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero, neg_zero]; simp)
    (by
      rw [neg_smul, qComm_neg_right, qComm_smul_right, qComm_def, chevKInv_mul_chevF, smul_smul,
        sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero, neg_zero]; simp)
    (by
      rw [neg_smul, qComm_neg_left, qComm_smul_left, qComm_def, chevF_mul_chevK, smul_smul,
        sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero, neg_zero]; simp)
    (by
      rw [neg_smul, neg_smul, neg_mul_neg, neg_mul_neg, smul_mul_smul_comm, smul_mul_smul_comm,
        chevK_mul_chevKInv, chevKInv_mul_chevK, sub_self]; simp)

/-- Image of `specW0` under `specPhiChevPrime`. -/
@[simp] theorem specPhiChevPrime_w0 {q : 𝕜} (hq : q ≠ 0) :
    specPhiChevPrime hq (specW0 q 1 1 0 0) = chevE q := by
  dsimp [specPhiChevPrime]; exact spectralLift_w0 ..

/-- Image of `specW1` under `specPhiChevPrime`. -/
@[simp] theorem specPhiChevPrime_w1 {q : 𝕜} (hq : q ≠ 0) :
    specPhiChevPrime hq (specW1 q 1 1 0 0) = chevF q := by
  dsimp [specPhiChevPrime]; exact spectralLift_w1 ..

/-- Image of `specZ1` under `specPhiChevPrime`. -/
@[simp] theorem specPhiChevPrime_z1 {q : 𝕜} (hq : q ≠ 0) :
    specPhiChevPrime hq (specZ1 q 1 1 0 0) = -(q - q⁻¹)⁻¹ • chevK q := by
  dsimp [specPhiChevPrime]; exact spectralLift_z1 ..

/-- Image of `specZ1Tilde` under `specPhiChevPrime`. -/
@[simp] theorem specPhiChevPrime_z1Tilde {q : 𝕜} (hq : q ≠ 0) :
    specPhiChevPrime hq (specZ1Tilde q 1 1 0 0) = -(q - q⁻¹)⁻¹ • chevKInv q := by
  dsimp [specPhiChevPrime]; exact spectralLift_z1Tilde ..

/-- Evaluation $\varphi'_c(\Gamma_0) = (q - q^{-1})^2 \Omega_c$ when `q ≠ 0`, `q - q⁻¹ ≠ 0`, and
`(2 : 𝕜) ≠ 0`. -/
theorem specPhiChevPrime_gamma0 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiChevPrime hq (gamma0 q 1 1 0 0) = (q - q⁻¹) ^ 2 • chevCasimir q := by
  have hq2' : q ^ 2 - 1 ≠ 0 := fun hs ↦ hqd (by
    apply mul_left_cancel₀ hq
    rw [mul_sub, mul_inv_cancel₀ hq, mul_zero, ← sq, hs])
  have hq2 : -1 + q ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  have hc1 : (q - q⁻¹) ^ 2 • chevCasimir q =
      q⁻¹ • chevK q + q • chevKInv q + (q - q⁻¹) ^ 2 • (chevE q * chevF q) := by
    rw [(chev_casimir_forms q).1, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd),
      one_smul]
  have hc2 : (q - q⁻¹) ^ 2 • chevCasimir q =
      q • chevK q + q⁻¹ • chevKInv q + (q - q⁻¹) ^ 2 • (chevF q * chevE q) :=
    chev_sq_sub_inv_smul_casimir hqd
  have htwo : (2 : 𝕜) • specPhiChevPrime hq (gamma0 q 1 1 0 0) =
      (2 : 𝕜) • ((q - q⁻¹) ^ 2 • chevCasimir q) := by
    rw [gamma0_def, map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul,
      two_smul 𝕜 ((q - q⁻¹) ^ 2 • chevCasimir q)]
    nth_rw 1 [hc1]; rw [hc2]
    simp only [map_sub, map_add, map_mul, map_smul, specPhiChevPrime_w0, specPhiChevPrime_w1,
      specPhiChevPrime_z1, specPhiChevPrime_z1Tilde, one_smul, neg_smul, smul_add, smul_neg,
      smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2'] <;> ring
  exact (smul_right_inj h2).mp htwo

/-- Evaluation $\varphi'_c(\Gamma_1) = ((q - q^{-1})^2)^{-1} \cdot 1$ when `q ≠ 0`, `q - q⁻¹ ≠ 0`,
and `(2 : 𝕜) ≠ 0`. -/
theorem specPhiChevPrime_gamma1 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    specPhiChevPrime hq (gamma1 q 1 1 0 0) = ((q - q⁻¹) ^ 2)⁻¹ • 1 := by
  have hclear : ((2 : 𝕜) * (q - q⁻¹) ^ 2) • specPhiChevPrime hq (gamma1 q 1 1 0 0) =
      (2 : 𝕜) • (1 : Chevalley 𝕜 q) := by
    rw [mul_comm, gamma1_def, map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ h2, mul_one]
    simp only [map_add, map_mul, specPhiChevPrime_z1, specPhiChevPrime_z1Tilde, zero_smul,
      add_zero, smul_zero, neg_smul, neg_mul_neg, smul_mul_smul_comm, chevK_mul_chevKInv,
      chevKInv_mul_chevK, smul_add, smul_smul]
    match_scalars
    rw [← two_mul, ← sq, inv_pow, mul_comm 2, mul_inv_cancel₀ (pow_ne_zero 2 hqd), one_mul]
  have hc : (2 : 𝕜) * (q - q⁻¹) ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hqd)
  have hm := congrArg (((2 : 𝕜) * (q - q⁻¹) ^ 2)⁻¹ • ·) hclear
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ h2, mul_one] at hm
  exact hm

end Table1Specializations

end Papers.arxiv_2106_11715
