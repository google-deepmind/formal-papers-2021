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
# Spectral $R$-Matrix, Lax Operator $\mathcal{L}(u)$, and Quantum Determinant

This module formalizes the spectral $R$-matrix, the spectral Lax operator $\mathcal{L}(u)$ of
$U'_q(\mathfrak{sl}_2)$, its FRT presentation equivalence, and its quantum determinant from the
opening of Section 4 (`\label{sec4}`, `main.tex` lines 1453--1512)
of Pascal Baseilhac, *Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`)
under standard Lean axioms.

## Main declarations

* `exists_ne_zero_and_sq_ne_one`, `eq_zero_of_sq_laurent_eq_zero`: Laurent-polynomial coefficient
  vanishing over an infinite field.
* `rMatrixSpectral_entries`, `rMatrixSpectral_yangBaxter`, `inv_sub_inv_smul_rMatrixSpectral_one`,
  `permMatrix_mul_rMatrixSpectral_mul_permMatrix`, `rMatrixSpectral_sub_one_eq_rZero`: spectral
  $R$-matrix $R(u)$, Yang--Baxter equation, permutation recovery, leg-swap symmetry, and $R^{(0)}$
  decomposition.
* `laxGenMat`, `laxQuot`, `uqGl2Quot_cartan_mul_inv`, `uqGl2QuotLift`,
  `isRTTPair_laxGenMat_of_relations`, `isRTTPair_laxQuot`, `isRTTPair_laxGenMat_iff`: spectral Lax
  operator $\mathcal{L}(u)$ of $U'_q(\mathfrak{sl}_2)$ and complete spectral RTT presentation
  equivalence.
* `qDetLax`, `qDetLax_eq_casimir`, `qDetLax_mem_center`: quantum determinant
  $\det_q(\mathcal{L}(u))$, exact Casimir formula, and centrality in $U'_q(\mathfrak{sl}_2)$.

## Source correspondence

Corresponds to `main.tex` lines 1460--1511:

* `\label{R}`, and surrounding remarks (`main.tex:1460--1486`, `1522`):
  `rMatrixSpectral_entries`, `rMatrixSpectral_yangBaxter`, `inv_sub_inv_smul_rMatrixSpectral_one`,
  `permMatrix_mul_rMatrixSpectral_mul_permMatrix`, `rMatrixSpectral_sub_one_eq_rZero`.
* `\label{YBA00}`, `\label{Lop}` (`main.tex:1487--1503`): `laxGenMat`, `laxQuot`,
  `uqGl2Quot_cartan_mul_inv`, `uqGl2QuotLift`, `isRTTPair_laxGenMat_of_relations`,
  `isRTTPair_laxQuot`, `isRTTPair_laxGenMat_iff`.
* Equation `(4.6)` and quantum determinant discussion (`main.tex:1505--1511`): `qDetLax`,
  `qDetLax_eq_casimir`, `qDetLax_mem_center`.

## Formalization Notes

* Equation `(4.6)` (`main.tex:1509`): the compiled display writes $q u^2 + q^{-1} u^2 -
  (q - q^{-1})^2 \Omega_c$ for $\det_q(\mathcal{L}(u))$; computing
  $\mathrm{tr}_{12}(P^-_{12} \mathcal{L}_1(u) \mathcal{L}_2(u q))$ from `(4.5)` gives
  $q u^2 + q^{-1} u^{-2} - (q - q^{-1})^2 \Omega_c$, formalized in `qDetLax_eq_casimir`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### Spectral $R$-matrix, spectral Lax operator $\mathcal{L}(u)$, and quantum determinant -/

section SpectralLax

variable {𝕜 : Type*} [Field 𝕜]

/-- Over an infinite field `𝕜`, there exists a nonzero scalar `u` with `u ^ 2 ≠ 1`. -/
theorem exists_ne_zero_and_sq_ne_one [Infinite 𝕜] : ∃ u : 𝕜, u ≠ 0 ∧ u ^ 2 ≠ 1 := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset 𝕜)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  refine ⟨u, hu.1, fun h ↦ ?_⟩
  rcases sq_eq_one_iff.mp h with rfl | rfl
  exacts [hu.2.1 rfl, hu.2.2 rfl]

/-- Over an infinite field `𝕜`, if `u ^ 2 • x + y + u⁻¹ ^ 2 • z = 0` in a `𝕜`-module `M` for
every nonzero `u : 𝕜`, then `x = 0`, `y = 0`, and `z = 0`. -/
theorem eq_zero_of_sq_laurent_eq_zero [Infinite 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    {x y z : M} (h : ∀ u : 𝕜, u ≠ 0 → u ^ 2 • x + y + u⁻¹ ^ 2 • z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  classical
  obtain ⟨u₁, hu₁0, hu₁1⟩ := exists_ne_zero_and_sq_ne_one (𝕜 := 𝕜)
  obtain ⟨u₂, hu₂⟩ := Infinite.exists_notMem_finset ({0, 1, -1, u₁, -u₁} : Finset 𝕜)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₂
  rcases hu₂ with ⟨hu₂0, hu₂1, hu₂m1, hu₂u₁, hu₂mu₁⟩
  have hu₂sq1 : u₂ ^ 2 ≠ 1 := fun hs ↦ by
    rcases sq_eq_one_iff.mp hs with rfl | rfl; exacts [hu₂1 rfl, hu₂m1 rfl]
  have hneq : u₁ ^ 2 ≠ u₂ ^ 2 := fun hs ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with rfl | rfl
    exacts [hu₂u₁ rfl, hu₂mu₁ rfl]
  have h1 : x + y + z = 0 := by simpa using h 1 one_ne_zero
  have hy : y = -(x + z) := eq_neg_of_add_eq_zero_left (by rw [← h1]; abel)
  have hrel : ∀ {u : 𝕜}, u ≠ 0 → u ^ 2 ≠ 1 → z = u ^ 2 • x := fun {u} hu0 husq ↦ by
    have hu := h u hu0
    rw [hy] at hu
    have hu' : (u ^ 2 - 1) • (u ^ 2 • x - z) = 0 := by
      have hmul := congrArg (u ^ 2 • ·) hu
      simp only [smul_add, smul_neg, smul_smul, smul_zero] at hmul
      have hinv : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
      rw [hinv, one_smul] at hmul
      calc (u ^ 2 - 1) • (u ^ 2 • x - z)
          = (u ^ 2 * u ^ 2) • x + -(u ^ 2 • x + u ^ 2 • z) + z := by
            match_scalars <;> ring
        _ = 0 := hmul
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hu').resolve_left (sub_ne_zero.mpr husq))).symm
  have hdiff : (u₁ ^ 2 - u₂ ^ 2) • x = 0 := by
    rw [sub_smul, ← hrel hu₁0 hu₁1, ← hrel hu₂0 hu₂sq1, sub_self]
  have hx : x = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hneq)
  have hz : z = 0 := by rw [hrel hu₁0 hu₁1, hx, smul_zero]
  exact ⟨hx, by rw [hy, hx, hz, add_zero, neg_zero], hz⟩

/-- Explicit $4 \times 4$ entry characterization of the spectral $R$-matrix
`UqGl2.rMatrixSpectral q u`. -/
theorem rMatrixSpectral_entries (q u : 𝕜) :
    rMatrixSpectral q u (0, 0) (0, 0) = u * q - u⁻¹ * q⁻¹ ∧
    rMatrixSpectral q u (0, 1) (0, 1) = u - u⁻¹ ∧
    rMatrixSpectral q u (0, 1) (1, 0) = q - q⁻¹ ∧
    rMatrixSpectral q u (1, 0) (0, 1) = q - q⁻¹ ∧
    rMatrixSpectral q u (1, 0) (1, 0) = u - u⁻¹ ∧
    rMatrixSpectral q u (1, 1) (1, 1) = u * q - u⁻¹ * q⁻¹ ∧
    (∀ p r : Fin 2 × Fin 2, p ≠ r → p ≠ r.swap → rMatrixSpectral q u p r = 0) :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun _ _ hpr hps ↦ by simp [hpr, hps]⟩

/-- Spectral Yang--Baxter equation
$R_{12}(u/v) R_{13}(u) R_{23}(v) = R_{23}(v) R_{13}(u) R_{12}(u/v)$ when $q, u, v \ne 0$. -/
theorem rMatrixSpectral_yangBaxter {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    embed12 (rMatrixSpectral q (u / v)) * embed13Pair (rMatrixSpectral q u) *
        embed23Pair (rMatrixSpectral q v) =
      embed23Pair (rMatrixSpectral q v) * embed13Pair (rMatrixSpectral q u) *
        embed12 (rMatrixSpectral q (u / v)) :=
  rMatrixSpectral_ybe q u v hq hu hv

/-- Recovery of the permutation operator $P = R(1) / (q - q^{-1})$ when $q - q^{-1} \ne 0$. -/
theorem inv_sub_inv_smul_rMatrixSpectral_one {q : 𝕜} (hqd : q - q⁻¹ ≠ 0) :
    (q - q⁻¹)⁻¹ • rMatrixSpectral q 1 = permMatrix := by
  rw [rMatrixSpectral_one, smul_smul, inv_mul_cancel₀ hqd, one_smul]

/-- Permutation symmetry $P R(u) P = R_{21}(u) = R(u)$ of the spectral $R$-matrix. -/
theorem permMatrix_mul_rMatrixSpectral_mul_permMatrix (q u : 𝕜) :
    permMatrix * rMatrixSpectral q u * permMatrix = swapLeg (rMatrixSpectral q u) ∧
      swapLeg (rMatrixSpectral q u) = rMatrixSpectral q u :=
  ⟨(swapLeg_eq_permMatrix_mul (rMatrixSpectral q u)).symm, rMatrixSpectral_swapLeg q u⟩

/-- Exact spectral decomposition $R(u) - R(1) = (u - 1) q R^{(0)} - (u^{-1} - 1) q^{-1}
(R^{(0)})^{-1}$ when $q \ne 0$, exhibiting $R^{(0)}$ as the large-$u$ limit of
$(u q)^{-1} R(u)$. -/
theorem rMatrixSpectral_sub_one_eq_rZero {q : 𝕜} (hq : q ≠ 0) (u : 𝕜) :
    rMatrixSpectral q u - rMatrixSpectral q 1 =
      ((u - 1) * q) • rZero q - ((u⁻¹ - 1) * q⁻¹) • rZeroInv q := by
  ext p r
  fin_cases p <;> fin_cases r <;>
    simp [mul_assoc, mul_inv_cancel₀ hq, inv_mul_cancel₀ hq] <;> ring

/-- General $2 \times 2$ spectral Lax matrix associated with a quadruple `(e, f, kHalf, kHalfInv)`
in a `𝕜`-algebra `A`. -/
def laxGenMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A) (u : 𝕜) :
    Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u • kHalf - u⁻¹ • kHalfInv
    | 0, 1 => (q - q⁻¹) • (f * kHalf)
    | 1, 0 => (q - q⁻¹) • (kHalfInv * e)
    | 1, 1 => u • kHalfInv - u⁻¹ • kHalf

/-- Definitional unfolding of `laxGenMat` as an explicit $2 \times 2$ matrix. -/
theorem laxGenMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A)
    (u : 𝕜) : laxGenMat q e f kHalf kHalfInv u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u • kHalf - u⁻¹ • kHalfInv
      | 0, 1 => (q - q⁻¹) • (f * kHalf)
      | 1, 0 => (q - q⁻¹) • (kHalfInv * e)
      | 1, 1 => u • kHalfInv - u⁻¹ • kHalf := by rfl

/-- The `(0, 0)` entry of `laxGenMat`. -/
@[simp] theorem laxGenMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A)
    (u : 𝕜) : laxGenMat q e f kHalf kHalfInv u 0 0 = u • kHalf - u⁻¹ • kHalfInv := by rfl

/-- The `(0, 1)` entry of `laxGenMat`. -/
@[simp] theorem laxGenMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A)
    (u : 𝕜) : laxGenMat q e f kHalf kHalfInv u 0 1 = (q - q⁻¹) • (f * kHalf) := by rfl

/-- The `(1, 0)` entry of `laxGenMat`. -/
@[simp] theorem laxGenMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A)
    (u : 𝕜) : laxGenMat q e f kHalf kHalfInv u 1 0 = (q - q⁻¹) • (kHalfInv * e) := by rfl

/-- The `(1, 1)` entry of `laxGenMat`. -/
@[simp] theorem laxGenMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜) (e f kHalf kHalfInv : A)
    (u : 𝕜) : laxGenMat q e f kHalf kHalfInv u 1 1 = u • kHalfInv - u⁻¹ • kHalf := by rfl

/-- `AlgHom.mapMatrix` commutes with `laxGenMat`. -/
theorem mapMatrix_laxGenMat {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B]
    (φ : A →ₐ[𝕜] B) (q : 𝕜) (e f kHalf kHalfInv : A) (u : 𝕜) :
    φ.mapMatrix (laxGenMat q e f kHalf kHalfInv u) =
      laxGenMat q (φ e) (φ f) (φ kHalf) (φ kHalfInv) u := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp

/-- Quantum spectral Lax operator $\mathcal{L}(u) \in M_2(U'_q(\mathfrak{sl}_2))$, with
$K^{1/2} = \mathrm{quotMk}(K_1)$ and $K^{-1/2} = \mathrm{quotMk}(K_1^{-1})$ in `UqGl2Quot 𝕜 q`. -/
def laxQuot (q u : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2Quot 𝕜 q) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₁Inv q)
    | 0, 1 => (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q))
    | 1, 0 => (q - q⁻¹) • (quotMk q (k₁Inv q) * quotMk q (e q))
    | 1, 1 => u • quotMk q (k₁Inv q) - u⁻¹ • quotMk q (k₁ q)

/-- Definitional unfolding of `laxQuot` as an explicit $2 \times 2$ matrix. -/
theorem laxQuot_def (q u : 𝕜) : laxQuot q u = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₁Inv q)
    | 0, 1 => (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q))
    | 1, 0 => (q - q⁻¹) • (quotMk q (k₁Inv q) * quotMk q (e q))
    | 1, 1 => u • quotMk q (k₁Inv q) - u⁻¹ • quotMk q (k₁ q) := by rfl

/-- The `(0, 0)` entry of `laxQuot`. -/
@[simp] theorem laxQuot_00 (q u : 𝕜) :
    laxQuot q u 0 0 = u • quotMk q (k₁ q) - u⁻¹ • quotMk q (k₁Inv q) := by rfl

/-- The `(0, 1)` entry of `laxQuot`. -/
@[simp] theorem laxQuot_01 (q u : 𝕜) :
    laxQuot q u 0 1 = (q - q⁻¹) • (quotMk q (f q) * quotMk q (k₁ q)) := by rfl

/-- The `(1, 0)` entry of `laxQuot`. -/
@[simp] theorem laxQuot_10 (q u : 𝕜) :
    laxQuot q u 1 0 = (q - q⁻¹) • (quotMk q (k₁Inv q) * quotMk q (e q)) := by rfl

/-- The `(1, 1)` entry of `laxQuot`. -/
@[simp] theorem laxQuot_11 (q u : 𝕜) :
    laxQuot q u 1 1 = u • quotMk q (k₁Inv q) - u⁻¹ • quotMk q (k₁ q) := by rfl

/-- Identification of `laxQuot` as `laxGenMat` on the generators of `UqGl2Quot 𝕜 q`. -/
theorem laxQuot_eq_laxGenMat (q u : 𝕜) :
    laxQuot q u = laxGenMat q (quotMk q (e q)) (quotMk q (f q))
      (quotMk q (k₁ q)) (quotMk q (k₁Inv q)) u := by rfl

/-- Cartan square-root invertibility $K^{1/2} K^{-1/2} = K^{-1/2} K^{1/2} = 1$ in
`UqGl2Quot 𝕜 q`. -/
theorem uqGl2Quot_cartan_mul_inv (q : 𝕜) :
    quotMk q (k₁ q) * quotMk q (k₁Inv q) = 1 ∧ quotMk q (k₁Inv q) * quotMk q (k₁ q) = 1 :=
  ⟨by rw [← map_mul, k₁_mul_k₁Inv, map_one], by rw [← map_mul, k₁Inv_mul_k₁, map_one]⟩

private lemma rMatrixSpectral_rtt_entry_eq {A : Type*} [Ring A] [Algebra 𝕜 A] (q w : 𝕜)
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

/-- Universal property of $U'_q(\mathfrak{sl}_2)$ (`UqGl2Quot 𝕜 q`) in terms of generators
$(E, F, K^{1/2}, K^{-1/2})$ when $q \ne 0$. -/
def uqGl2QuotLift {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (ve vf vkHalf vkHalfInv : A)
    (hk1 : vkHalf * vkHalfInv = 1) (hk2 : vkHalfInv * vkHalf = 1)
    (hke : vkHalf * ve = q • (ve * vkHalf)) (hkf : vkHalf * vf = q⁻¹ • (vf * vkHalf))
    (hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vkHalf ^ 2 - vkHalfInv ^ 2)) :
    UqGl2Quot 𝕜 q →ₐ[𝕜] A :=
  quotLift q
    (UqGl2.lift q ve vf vkHalf vkHalfInv vkHalfInv vkHalf hk1 hk2 hk2 hk1 (hk1.trans hk2.symm)
      hke hkf
      (by
        calc vkHalfInv * ve = vkHalfInv * ve * (vkHalf * vkHalfInv) := by rw [hk1, mul_one]
          _ = q⁻¹ • (vkHalfInv * (vkHalf * ve) * vkHalfInv) := by
            rw [hke, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq, one_smul]
            simp only [mul_assoc]
          _ = q⁻¹ • (ve * vkHalfInv) := by rw [← mul_assoc vkHalfInv, hk2, one_mul])
      (by
        calc vkHalfInv * vf = vkHalfInv * vf * (vkHalf * vkHalfInv) := by rw [hk1, mul_one]
          _ = q • (vkHalfInv * (vkHalf * vf) * vkHalfInv) := by
            rw [hkf, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hq, one_smul]
            simp only [mul_assoc]
          _ = q • (vf * vkHalfInv) := by rw [← mul_assoc vkHalfInv, hk2, one_mul])
      (by simpa only [sq] using hef))
    (by rw [UqGl2.lift_k₁, UqGl2.lift_k₂]; exact hk1)

/-- Image of the raising generator under `uqGl2QuotLift`. -/
@[simp] theorem uqGl2QuotLift_e {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (ve vf vkHalf vkHalfInv : A) (hk1 hk2 hke hkf hef) :
    uqGl2QuotLift hq ve vf vkHalf vkHalfInv hk1 hk2 hke hkf hef (quotMk q (e q)) = ve :=
  UqGl2.lift_e ..

/-- Image of the lowering generator under `uqGl2QuotLift`. -/
@[simp] theorem uqGl2QuotLift_f {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (ve vf vkHalf vkHalfInv : A) (hk1 hk2 hke hkf hef) :
    uqGl2QuotLift hq ve vf vkHalf vkHalfInv hk1 hk2 hke hkf hef (quotMk q (f q)) = vf :=
  UqGl2.lift_f ..

/-- Image of the Cartan square-root generator under `uqGl2QuotLift`. -/
@[simp] theorem uqGl2QuotLift_k₁ {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (ve vf vkHalf vkHalfInv : A) (hk1 hk2 hke hkf hef) :
    uqGl2QuotLift hq ve vf vkHalf vkHalfInv hk1 hk2 hke hkf hef (quotMk q (k₁ q)) = vkHalf :=
  UqGl2.lift_k₁ ..

/-- Image of the inverse Cartan square-root generator under `uqGl2QuotLift`. -/
@[simp] theorem uqGl2QuotLift_k₁Inv {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜} (hq : q ≠ 0)
    (ve vf vkHalf vkHalfInv : A) (hk1 hk2 hke hkf hef) :
    uqGl2QuotLift hq ve vf vkHalf vkHalfInv hk1 hk2 hke hkf hef (quotMk q (k₁Inv q)) =
      vkHalfInv := UqGl2.lift_k₁Inv ..

/-- Forward spectral RTT exchange relation for any tuple `(e, f, kHalf, kHalfInv)` in a
`𝕜`-algebra `A` satisfying the $U'_q(\mathfrak{sl}_2)$ defining relations (`hq : q ≠ 0`). -/
theorem isRTTPair_laxGenMat_of_relations {A : Type*} [Ring A] [Algebra 𝕜 A] {q u v : 𝕜}
    (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) {ve vf vkHalf vkHalfInv : A}
    (hk1 : vkHalf * vkHalfInv = 1) (hk2 : vkHalfInv * vkHalf = 1)
    (hke : vkHalf * ve = q • (ve * vkHalf)) (hkf : vkHalf * vf = q⁻¹ • (vf * vkHalf))
    (hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vkHalf ^ 2 - vkHalfInv ^ 2)) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
      (laxGenMat q ve vf vkHalf vkHalfInv u) (laxGenMat q ve vf vkHalf vkHalfInv v) := by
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
  rw [(rMatrixSpectral_rtt_entry_eq q (u / v) _ _ i₁ i₂ j₁ j₂).1,
    (rMatrixSpectral_rtt_entry_eq q (u / v) _ _ i₁ i₂ j₁ j₂).2]
  rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
  · rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
      rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
      simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, laxGenMat_00, laxGenMat_01,
        laxGenMat_10, laxGenMat_11, hd, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false,
        false_and, zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul, mul_zero, zero_mul, add_zero,
        zero_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, hk1,
        hk2] <;>
      match_scalars
  · rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
      rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
      simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, laxGenMat_00, laxGenMat_01,
        laxGenMat_10, laxGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false,
        false_and, zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul, add_zero, zero_add] <;>
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul,
        hk1, hk2, hkh_B, hkhi_B, hB_khi, hkh_C, hC_kh, hC_khi, hBC, hCB] <;>
      match_scalars <;> field_simp [hq, hd, hu, hv] <;> ring

/-- Spectral RTT exchange relation
$R(u/v) \mathcal{L}_1(u) \mathcal{L}_2(v) = \mathcal{L}_2(v) \mathcal{L}_1(u) R(u/v)$ for
`laxQuot` in `UqGl2Quot 𝕜 q` whenever $q, u, v \ne 0$. -/
theorem isRTTPair_laxQuot {q u v : 𝕜} (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (rMatrixSpectral q (u / v)))
      (laxQuot q u) (laxQuot q v) := by
  rw [laxQuot_eq_laxGenMat, laxQuot_eq_laxGenMat]
  refine isRTTPair_laxGenMat_of_relations hq hu hv (uqGl2Quot_cartan_mul_inv q).1
    (uqGl2Quot_cartan_mul_inv q).2
    (by rw [← map_mul, k₁_mul_e, map_smul, map_mul])
    (by rw [← map_mul, k₁_mul_f, map_smul, map_mul]) ?_
  rw [← map_mul, ← map_mul, ← map_sub, e_mul_f_sub_f_mul_e, map_smul, map_sub, map_mul, map_mul,
    quotMk_k₂Inv_eq_k₁, quotMk_k₂_eq_k₁Inv, sq, sq]

/-- Complete spectral FRT presentation equivalence for $U'_q(\mathfrak{sl}_2)$: over an infinite
field `𝕜` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, a Lax matrix `laxGenMat` with invertible Cartan square
root `kHalf` satisfies the spectral RTT exchange equation for all `u, v ≠ 0` if and only if
`(e, f, kHalf, kHalfInv)` satisfy the defining relations of $U'_q(\mathfrak{sl}_2)$. -/
theorem isRTTPair_laxGenMat_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] {q : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) {ve vf vkHalf vkHalfInv : A}
    (hk1 : vkHalf * vkHalfInv = 1) (hk2 : vkHalfInv * vkHalf = 1) :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
          (laxGenMat q ve vf vkHalf vkHalfInv u) (laxGenMat q ve vf vkHalf vkHalfInv v)) ↔
      (vkHalf * ve = q • (ve * vkHalf) ∧
        vkHalf * vf = q⁻¹ • (vf * vkHalf) ∧
        ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vkHalf ^ 2 - vkHalfInv ^ 2)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hke, hkf, hef⟩ u v hu hv ↦
    isRTTPair_laxGenMat_of_relations hq hu hv hk1 hk2 hke hkf hef⟩
  let b := (q - q⁻¹) • (vf * vkHalf)
  let c := (q - q⁻¹) • (vkHalfInv * ve)
  have hf_laurent : ∀ u : 𝕜, u ≠ 0 →
      u ^ 2 • (q • (vkHalf * b) - b * vkHalf) +
        (-((q • (vkHalf * b) - b * vkHalf) + (q⁻¹ • (vkHalfInv * b) - b * vkHalfInv))) +
        u⁻¹ ^ 2 • (q⁻¹ • (vkHalfInv * b) - b * vkHalfInv) = 0 := fun u hu ↦ by
    have heq := congrFun (congrFun (isRTTPair_iff _ _ _ |>.mp (h u 1 hu one_ne_zero)) (0, 0))
      (0, 1)
    rw [(rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 0 0 1).1,
      (rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 0 0 1).2] at heq
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, laxGenMat_00, laxGenMat_01,
      laxGenMat_10, laxGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul, add_zero, zero_add, div_one, inv_one,
      one_smul] at heq
    have hsub := sub_eq_zero.mpr heq
    calc _ = (u * q - u⁻¹ * q⁻¹) • ((u • vkHalf - u⁻¹ • vkHalfInv) * b) -
          ((u - u⁻¹) • (b * (u • vkHalf - u⁻¹ • vkHalfInv)) +
            (q - q⁻¹) • ((vkHalf - vkHalfInv) * b)) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
            neg_add_rev]
          match_scalars <;> field_simp [hu] <;> ring
      _ = 0 := hsub
  have hb_rel : q • (vkHalf * b) - b * vkHalf = 0 := (eq_zero_of_sq_laurent_eq_zero hf_laurent).1
  have hkf : vkHalf * vf = q⁻¹ • (vf * vkHalf) := by
    have hb1 : (q - q⁻¹) • (q • (vkHalf * vf * vkHalf) - vf * vkHalf * vkHalf) = 0 := by
      simpa only [b, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm q, mul_assoc] using hb_rel
    have hb2 : q • (vkHalf * vf * vkHalf) = vf * vkHalf * vkHalf :=
      sub_eq_zero.mp ((smul_eq_zero.mp hb1).resolve_left hqd)
    have hb3 := congrArg (fun x ↦ q⁻¹ • (x * vkHalfInv)) hb2
    simpa only [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq, one_smul, mul_assoc, hk1,
      mul_one] using hb3
  have he_laurent : ∀ u : 𝕜, u ≠ 0 →
      u ^ 2 • (vkHalf * c - q • (c * vkHalf)) +
        (-((vkHalf * c - q • (c * vkHalf)) + (vkHalfInv * c - q⁻¹ • (c * vkHalfInv)))) +
        u⁻¹ ^ 2 • (vkHalfInv * c - q⁻¹ • (c * vkHalfInv)) = 0 := fun u hu ↦ by
    have heq := congrFun (congrFun (isRTTPair_iff _ _ _ |>.mp (h u 1 hu one_ne_zero)) (0, 1))
      (0, 0)
    rw [(rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 1 0 0).1,
      (rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 1 0 0).2] at heq
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, laxGenMat_00, laxGenMat_01,
      laxGenMat_10, laxGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul, add_zero, zero_add, div_one, inv_one,
      one_smul] at heq
    have hsub := sub_eq_zero.mpr heq
    calc _ = ((u - u⁻¹) • ((u • vkHalf - u⁻¹ • vkHalfInv) * c) +
            (q - q⁻¹) • (c * (vkHalf - vkHalfInv))) -
          (u * q - u⁻¹ * q⁻¹) • (c * (u • vkHalf - u⁻¹ • vkHalfInv)) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
            neg_add_rev]
          match_scalars <;> field_simp [hu] <;> ring
      _ = 0 := hsub
  have hc_rel : vkHalf * c - q • (c * vkHalf) = 0 := (eq_zero_of_sq_laurent_eq_zero he_laurent).1
  have hke : vkHalf * ve = q • (ve * vkHalf) := by
    have hc1 : (q - q⁻¹) • (ve - q • (vkHalfInv * ve * vkHalf)) = 0 := by
      have hkhc : vkHalf * (vkHalfInv * ve) = ve := by rw [← mul_assoc, hk1, one_mul]
      simpa only [c, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm q, hkhc,
        mul_assoc] using hc_rel
    have hc2 : ve = q • (vkHalfInv * ve * vkHalf) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hc1).resolve_left hqd)
    have hc3 := congrArg (vkHalf * ·) hc2
    simpa only [mul_smul_comm, ← mul_assoc, hk1, one_mul] using hc3
  obtain ⟨u, hu0, husq⟩ := exists_ne_zero_and_sq_ne_one (𝕜 := 𝕜)
  have hu_diff : u - u⁻¹ ≠ 0 := fun hd ↦ husq (by
    have h1 := sub_eq_zero.mp hd
    calc u ^ 2 = u * u := sq u
      _ = u * u⁻¹ := by nth_rw 2 [h1]
      _ = 1 := mul_inv_cancel₀ hu0)
  have hef_entry := congrFun (congrFun (isRTTPair_iff _ _ _ |>.mp (h u 1 hu0 one_ne_zero)) (0, 1))
    (1, 0)
  rw [(rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 1 1 0).1,
    (rMatrixSpectral_rtt_entry_eq q (u / 1) _ _ 0 1 1 0).2] at hef_entry
  simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, laxGenMat_00, laxGenMat_01,
    laxGenMat_10, laxGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
    zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul, add_zero, zero_add, div_one, inv_one,
    one_smul] at hef_entry
  have hef_u : (u - u⁻¹) • (c * b - b * c - (q - q⁻¹) • (vkHalf ^ 2 - vkHalfInv ^ 2)) = 0 := by
    have hsub := sub_eq_zero.mpr hef_entry.symm
    calc _ = ((q - q⁻¹) • ((vkHalfInv - vkHalf) * (u • vkHalf - u⁻¹ • vkHalfInv)) +
            (u - u⁻¹) • (c * b)) -
          ((u - u⁻¹) • (b * c) +
            (q - q⁻¹) • ((u • vkHalfInv - u⁻¹ • vkHalf) * (vkHalf - vkHalfInv))) := by
          simp only [b, c, sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
            smul_smul, hk1, hk2]
          match_scalars <;> ring
      _ = 0 := hsub
  have hcb_eq : c * b - b * c = (q - q⁻¹) • (vkHalf ^ 2 - vkHalfInv ^ 2) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hef_u).resolve_left hu_diff)
  have hbc_simp : b * c = (q - q⁻¹) ^ 2 • (vf * ve) := by
    simp only [b, c, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    congr 1; rw [mul_assoc vf, ← mul_assoc vkHalf, hk1, one_mul]
  have hcb_simp : c * b = (q - q⁻¹) ^ 2 • (ve * vf) := by
    have hvf_kh : vf * vkHalf = q • (vkHalf * vf) := by
      rw [hkf, smul_smul, mul_inv_cancel₀ hq, one_smul]
    have he_kh : ve * vkHalf = q⁻¹ • (vkHalf * ve) := by
      rw [hke, smul_smul, inv_mul_cancel₀ hq, one_smul]
    simp only [b, c, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    congr 1
    rw [hvf_kh, mul_smul_comm, mul_assoc vkHalfInv, ← mul_assoc ve, he_kh, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_inv_cancel₀ hq, one_smul, ← mul_assoc vkHalfInv,
      ← mul_assoc vkHalfInv, hk2, one_mul]
  have hef : ve * vf - vf * ve = (q - q⁻¹)⁻¹ • (vkHalf ^ 2 - vkHalfInv ^ 2) := by
    rw [hcb_simp, hbc_simp, ← smul_sub] at hcb_eq
    have hmul := congrArg (((q - q⁻¹) ^ 2)⁻¹ • ·) hcb_eq
    have hsc : ((q - q⁻¹) ^ 2)⁻¹ * (q - q⁻¹) = (q - q⁻¹)⁻¹ := by field_simp [hqd]
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hqd), one_smul, smul_smul, hsc] at hmul
  exact ⟨hke, hkf, hef⟩

/-- Quantum determinant
$\det_q(\mathcal{L}(u)) = \mathrm{tr}_{12}(P^-_{12} \mathcal{L}_1(u) \mathcal{L}_2(u q))$ in
`UqGl2Quot 𝕜 q`. -/
def qDetLax (q u : 𝕜) : UqGl2Quot 𝕜 q :=
  tr12 ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (pMinus 𝕜) *
    leg1 (laxQuot q u) * leg2 (laxQuot q (u * q)))

/-- Definitional unfolding of `qDetLax` as a partial trace against the antisymmetrizer `pMinus`. -/
theorem qDetLax_def (q u : 𝕜) :
    qDetLax q u = tr12 ((algebraMap 𝕜 (UqGl2Quot 𝕜 q)).mapMatrix (pMinus 𝕜) *
      leg1 (laxQuot q u) * leg2 (laxQuot q (u * q))) := by rfl

/-- Exact quantum determinant formula
$\det_q(\mathcal{L}(u)) = (q u^2 + q^{-1} u^{-2}) \cdot 1 - (q - q^{-1})^2 \Omega_c$ in
`UqGl2Quot 𝕜 q` when `q ≠ 0`, `q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem qDetLax_eq_casimir {q u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0)
    (h2 : (2 : 𝕜) ≠ 0) :
    qDetLax q u = (q * u ^ 2 + q⁻¹ * u⁻¹ ^ 2) • 1 -
      (q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q) := by
  let kh := quotMk q (k₁ q)
  let khi := quotMk q (k₁Inv q)
  let E := quotMk q (e q)
  let F := quotMk q (f q)
  have hkh : kh * khi = 1 := (uqGl2Quot_cartan_mul_inv q).1
  have hkhi : khi * kh = 1 := (uqGl2Quot_cartan_mul_inv q).2
  have hfe : (F * kh) * (khi * E) = F * E := by
    rw [mul_assoc F, ← mul_assoc kh, hkh, one_mul]
  have hef : (khi * E) * (F * kh) = E * F := by
    have hf_kh : F * kh = q • (kh * F) := by
      dsimp [kh, F]; rw [← map_mul, f_mul_k₁, map_smul, map_mul]
    have he_kh : E * kh = q⁻¹ • (kh * E) := by
      dsimp [kh, E]; rw [← map_mul, e_mul_k₁, map_smul, map_mul]
    rw [hf_kh, mul_smul_comm, mul_assoc khi, ← mul_assoc E, he_kh, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_inv_cancel₀ hq, one_smul, ← mul_assoc khi, ← mul_assoc khi, hkhi, one_mul]
  have h2tr := two_mul_tr12_pMinus_mul (A := UqGl2Quot 𝕜 q) h2
    (leg1 (laxQuot q u) * leg2 (laxQuot q (u * q)))
  rw [← Matrix.mul_assoc] at h2tr
  have htwo_lhs : (2 : 𝕜) • qDetLax q u =
      laxQuot q u 0 0 * laxQuot q (u * q) 1 1 -
        laxQuot q u 1 0 * laxQuot q (u * q) 0 1 -
        laxQuot q u 0 1 * laxQuot q (u * q) 1 0 +
        laxQuot q u 1 1 * laxQuot q (u * q) 0 0 := by
    rw [Algebra.smul_def, map_ofNat, qDetLax_def]
    simpa only [leg1_mul_leg2_apply] using h2tr
  have hcas1 : (q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q) =
      q⁻¹ • (kh * kh) + q • (khi * khi) + (q - q⁻¹) ^ 2 • (E * F) := by
    rw [(chev_casimir_forms q).1, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
      chevalleyToUqGl2Quot_e, chevalleyToUqGl2Quot_f, chevalleyToUqGl2Quot_k,
      chevalleyToUqGl2Quot_kInv, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd),
      one_smul, sq, sq]
  have hcas2 : (q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q) =
      q • (kh * kh) + q⁻¹ • (khi * khi) + (q - q⁻¹) ^ 2 • (F * E) := by
    rw [(chev_casimir_forms q).2.1, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
      chevalleyToUqGl2Quot_e, chevalleyToUqGl2Quot_f, chevalleyToUqGl2Quot_k,
      chevalleyToUqGl2Quot_kInv, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hqd),
      one_smul, sq, sq]
  have htwo_eq : (2 : 𝕜) • qDetLax q u =
      (2 : 𝕜) • ((q * u ^ 2 + q⁻¹ * u⁻¹ ^ 2) • (1 : UqGl2Quot 𝕜 q) -
        (q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q)) := by
    have htwo_cas : (2 : 𝕜) • ((q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q)) =
        (q⁻¹ • (kh * kh) + q • (khi * khi) + (q - q⁻¹) ^ 2 • (E * F)) +
          (q • (kh * kh) + q⁻¹ • (khi * khi) + (q - q⁻¹) ^ 2 • (F * E)) := by
      rw [two_smul]; exact congrArg₂ (· + ·) hcas1 hcas2
    rw [smul_sub, htwo_cas, htwo_lhs]
    simp only [laxQuot_00, laxQuot_01, laxQuot_10, laxQuot_11]
    change (u • kh - u⁻¹ • khi) * ((u * q) • khi - (u * q)⁻¹ • kh) -
        ((q - q⁻¹) • (khi * E)) * ((q - q⁻¹) • (F * kh)) -
        ((q - q⁻¹) • (F * kh)) * ((q - q⁻¹) • (khi * E)) +
        (u • khi - u⁻¹ • kh) * ((u * q) • kh - (u * q)⁻¹ • khi) = _
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, hkh, hkhi,
      hfe, hef, mul_inv_rev, ← sq]
    match_scalars <;> field_simp [hq, hu] <;> ring
  have hmul := congrArg ((2 : 𝕜)⁻¹ • ·) htwo_eq
  simpa only [smul_smul, inv_mul_cancel₀ h2, one_smul] using hmul

/-- The quantum determinant `qDetLax q u` lies in the center of `UqGl2Quot 𝕜 q` when `q ≠ 0`,
`q - q⁻¹ ≠ 0`, `u ≠ 0`, and `(2 : 𝕜) ≠ 0`. -/
theorem qDetLax_mem_center {q u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0)
    (h2 : (2 : 𝕜) ≠ 0) : qDetLax q u ∈ Subalgebra.center 𝕜 (UqGl2Quot 𝕜 q) := by
  rw [qDetLax_eq_casimir hq hqd hu h2, chevalleyToUqGl2Quot_chevCasimir]
  have homega : quotMk q (omega2 q) ∈ Subalgebra.center 𝕜 (UqGl2Quot 𝕜 q) := by
    rw [Subalgebra.mem_center_iff]; intro x
    obtain ⟨y, rfl⟩ := quotMk_surjective q x
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp omega2_mem_center y]
  exact sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ homega _)

end SpectralLax

end Papers.arxiv_2106_11715
