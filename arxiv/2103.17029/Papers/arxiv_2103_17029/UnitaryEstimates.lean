/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.UnitaryAggDefs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.NormedSpace.Smoothness
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Homogeneous DUM Differential Inequalities (`arXiv:2103.17029` §4.1, App. A)

Formalization of Lemma A.1 (`Eq. (A.1)`), Repaired Lemma A.2 (`Eq. (A.8)` with `4 κ n S(V)`
and `4 κ m S(U)`), and Repaired Lemma 4.1 (`Eq. (4.6)` with linear coefficient
`-2κ m + 4κ(n + √n)`) from Ha–Kim–Park
(*Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*,
`arXiv:2103.17029`, Section 4.1 and Appendix A).

## Main declarations

- `lemmaA_1_dmDiam_hasDerivWithinAt` (`Lemma A.1`, `Eq. (A.1)`)
- `repaired_lemmaA_2_dmSkew_hasDerivWithinAt` (Repaired `Lemma A.2`, `Eq. (A.8)`)
- `repaired_lemma4_1_dmTotalAgg_hasDerivWithinAt` (Repaired `Lemma 4.1`, `Eq. (4.6)`)

## Source correspondence

- `Lemma A.1` (`ll. 1306–1314`): `lemmaA_1_dmDiam_hasDerivWithinAt`.
- Repaired `Lemma A.2` (`ll. 1404–1412`): `repaired_lemmaA_2_dmSkew_hasDerivWithinAt`.
- Repaired `Lemma 4.1` (`ll. 773–780`, `1473–1513`):
  `repaired_lemma4_1_dmTotalAgg_hasDerivWithinAt`.

## Formalization Notes

1. `Lemma A.2` (`Eq. (A.8)`) writes `4 κ √n S(V)` and `4 κ √m S(U)` because `tr(I_n)` was
   mistakenly evaluated as `√n` instead of `n` (`main.tex` l. 1421); the sharp bound is
   `4 κ n S(V)` and `4 κ m S(U)` (and requires `0 ≤ κ`).
2. `Lemma 4.1` (`Eq. (4.6)`) inherits the `√n` vs `n` slip, printing `-2κ(m - 4√n) L` instead of
   `(-2κ m + 4κ(n + √n)) L` (whose linear coefficient is strictly positive for all `1 ≤ m ≤ n`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

section HomogeneousEstimates

private lemma norm_sub_sub_add_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

variable {N : ℕ} {n m : Type u} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma dmSkewMat_rhs_alg {α : Type*} [Ring α] [Algebra ℂ α]
    (S_ij S_ik S_kj : α) (c_ik c_ki c_kj c_jk m : ℂ) :
    -(c_ik • (1 - S_kj) - c_ki • ((1 - S_ik) * (1 - S_ij)) +
        c_kj • (1 - S_ik) - c_jk • ((1 - S_ij) * (1 - S_kj))) =
      (-2 * m) • S_ij + m • (S_ik * S_ij + S_ij * S_kj) +
        ((c_ik - m) • S_kj - (c_ki - m) • S_ik - (c_ki - m) • S_ij +
          (c_ki - m) • (S_ik * S_ij)) +
        ((c_kj - m) • S_ik - (c_jk - m) • S_kj - (c_jk - m) • S_ij +
          (c_jk - m) • (S_ij * S_kj)) +
        (c_ki - c_ik + c_jk - c_kj) • (1 : α) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_sub, smul_add, sub_smul, add_smul]
  module

private noncomputable def dmSkewRhs (U : Fin N → Matrix n n ℂ)
    (V : Fin N → Matrix m m ℂ) (κ : ℝ) (i j : Fin N) : Matrix n n ℂ :=
  (-2 * (Fintype.card m : ℝ) * κ) • dmSkewMat U i j +
    ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
      ((Fintype.card m : ℂ) • (dmSkewMat U i k * dmSkewMat U i j +
          dmSkewMat U i j * dmSkewMat U k j) +
        ((⟪V i, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
          (⟪V k, V i⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
          (⟪V k, V i⟫_ℂ - Fintype.card m) • dmSkewMat U i j +
          (⟪V k, V i⟫_ℂ - Fintype.card m) • (dmSkewMat U i k * dmSkewMat U i j)) +
        ((⟪V k, V j⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
          (⟪V j, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
          (⟪V j, V k⟫_ℂ - Fintype.card m) • dmSkewMat U i j +
          (⟪V j, V k⟫_ℂ - Fintype.card m) • (dmSkewMat U i j * dmSkewMat U k j)) +
        (⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) • (1 : Matrix n n ℂ))

private lemma hasDerivWithinAt_dmSkewMat_zeroFreq [NeZero N] {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) (i j : Fin N)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ dmSkewMat (U s) i j) (dmSkewRhs (U t) (V t) κ i j)
      (Set.Ici t) t := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hd_all := (hUV.2.2.2.2 t ht).1.mono (Set.Ici_subset_Ici.mpr ht)
  have hUi : HasDerivWithinAt (fun s ↦ U s i)
      (dumRhsU (fun _ ↦ 0) κ (U t) (V t) i) (Set.Ici t) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Matrix n n ℂ)
      i).hasFDerivAt.comp_hasDerivWithinAt t hd_all
  have hUj : HasDerivWithinAt (fun s ↦ (U s j)ᴴ)
      (dumRhsU (fun _ ↦ 0) κ (U t) (V t) j)ᴴ (Set.Ici t) t :=
    hasDerivWithinAt_conjTranspose
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Matrix n n ℂ)
        j).hasFDerivAt.comp_hasDerivWithinAt t hd_all)
  have hd_S : HasDerivWithinAt (fun s ↦ dmSkewMat (U s) i j)
      (-(dumRhsU (fun _ ↦ 0) κ (U t) (V t) i * (U t j)ᴴ +
        U t i * (dumRhsU (fun _ ↦ 0) κ (U t) (V t) j)ᴴ)) (Set.Ici t) t := by
    have hprod := (hasDerivWithinAt_const t (Set.Ici t) (1 : Matrix n n ℂ)).sub (hUi.mul hUj)
    exact hprod.congr_deriv (by simp)
  refine hd_S.congr_deriv ?_
  have hUi_mul : dumRhsU (fun _ ↦ 0) κ (U t) (V t) i * (U t j)ᴴ =
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
          ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ))) := by
    simp only [dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add,
      Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, smul_smul, Matrix.mul_assoc]
  have hUj_mul : U t i * (dumRhsU (fun _ ↦ 0) κ (U t) (V t) j)ᴴ =
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
          ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ))) := by
    simp only [dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, RCLike.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_natCast,
      inner_conj_symm, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sub, smul_smul,
      Matrix.mul_assoc]
  rw [hUi_mul, hUj_mul, ← smul_add, ← Finset.sum_add_distrib, ← smul_neg, ← Finset.sum_neg_distrib]
  have hsum_eq : ∑ k : Fin N,
      -(⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
          ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ)) +
        (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
          ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ)))) =
      (N : ℂ) • ((-2 * (Fintype.card m : ℂ)) • dmSkewMat (U t) i j) +
        ∑ k : Fin N,
          ((Fintype.card m : ℂ) • (dmSkewMat (U t) i k * dmSkewMat (U t) i j +
              dmSkewMat (U t) i j * dmSkewMat (U t) k j) +
            ((⟪V t i, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k j -
              (⟪V t k, V t i⟫_ℂ - Fintype.card m) • dmSkewMat (U t) i k -
              (⟪V t k, V t i⟫_ℂ - Fintype.card m) • dmSkewMat (U t) i j +
              (⟪V t k, V t i⟫_ℂ - Fintype.card m) • (dmSkewMat (U t) i k * dmSkewMat (U t) i j)) +
            ((⟪V t k, V t j⟫_ℂ - Fintype.card m) • dmSkewMat (U t) i k -
              (⟪V t j, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k j -
              (⟪V t j, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) i j +
              (⟪V t j, V t k⟫_ℂ - Fintype.card m) • (dmSkewMat (U t) i j * dmSkewMat (U t) k j)) +
            (⟪V t k, V t i⟫_ℂ - ⟪V t i, V t k⟫_ℂ + ⟪V t j, V t k⟫_ℂ - ⟪V t k, V t j⟫_ℂ) •
              (1 : Matrix n n ℂ)) := by
    have hcard : (N : ℂ) • ((-2 * (Fintype.card m : ℂ)) • dmSkewMat (U t) i j) =
        ∑ _k : Fin N, (-2 * (Fintype.card m : ℂ)) • dmSkewMat (U t) i j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hG : ∀ a b, U t a * (U t b)ᴴ = 1 - dmSkewMat (U t) a b := fun a b ↦ by
      simp [dmSkewMat_def]
    rw [hG k j, hG i k, hG i j, ← add_sub_assoc, dmSkewMat_rhs_alg]; abel
  rw [hsum_eq, smul_add, smul_smul, mul_assoc (κ : ℂ), inv_mul_cancel₀ hN, mul_one]
  simp only [dmSkewRhs]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

omit [DecidableEq m] in
private lemma dmSkewRhs_zero_norm_le [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : Fin N → Matrix n n ℂ} {V : Fin N → Matrix m m ℂ}
    (hS0 : ∀ a b, dmSkewMat U a b = 0) (i j : Fin N) :
    ‖dmSkewRhs U V κ i j‖ ≤ 4 * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew V := by
  have h1 : dmSkewRhs U V κ i j =
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) • (1 : Matrix n n ℂ) := by
    simp [dmSkewRhs, hS0]
  rw [h1]
  have hk : ∀ k : Fin N,
      ‖(⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) • (1 : Matrix n n ℂ)‖ ≤
        4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V := fun k ↦ by
    rw [norm_smul, Matrix.frobenius_norm_one]
    have hsplit : ⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ =
        ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ) - ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ) -
          ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ) + ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ) := by
      ring
    have hbd : ∀ a b : Fin N, ‖(Fintype.card m : ℂ) - ⟪V a, V b⟫_ℂ‖ ≤ dmSkew V := fun a b ↦
      Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V p.1, V p.2⟫_ℂ‖)
        (Finset.mem_univ (a, b))
    have hnorm :
        ‖⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ‖ ≤ 4 * dmSkew V := by
      rw [hsplit]
      linarith [norm_sub_sub_add_le ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ)
        ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ) ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ)
        ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ), hbd i k, hbd k i, hbd j k, hbd k j]
    nlinarith [Real.sqrt_nonneg (Fintype.card n : ℝ)]
  exact (norm_smul_inv_card_sum_le κ hκ _ _ hk).trans_eq (by ring)

private lemma re_natCast_mul (k : ℕ) (z : ℂ) : ((k : ℂ) * z).re = k * z.re := by simp

private lemma re_trace_sub_sub_add_mul {α : Type*} [Fintype α]
    (A B C D E : Matrix α α ℂ) :
    ((A - B - C + D) * E).trace.re =
      (A * E).trace.re - (B * E).trace.re - (C * E).trace.re + (D * E).trace.re := by
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re]

omit [DecidableEq m] in
private lemma re_trace_dmSkewRhs_mul_conjTranspose_le [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : Fin N → Matrix n n ℂ} {V : Fin N → Matrix m m ℂ}
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup n ℂ) (i j : Fin N) :
    ((dmSkewRhs U V κ i j * (dmSkewMat U i j)ᴴ).trace).re ≤
      -2 * (Fintype.card m : ℝ) * κ * ‖dmSkewMat U i j‖ ^ 2 +
        (Fintype.card m : ℝ) * κ * dmDiam U ^ 4 +
        6 * κ * dmSkew V * dmDiam U ^ 2 +
        2 * κ * dmSkew V * dmDiam U ^ 3 +
        4 * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hS_le : ∀ a b, ‖dmSkewMat U a b‖ ≤ dmDiam U := fun a b ↦ by
    rw [norm_dmSkewMat_eq_norm_sub hU a b]
    exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖) (Finset.mem_univ (a, b))
  have hc_le : ∀ a b, ‖(Fintype.card m : ℂ) - ⟪V a, V b⟫_ℂ‖ ≤ dmSkew V := fun a b ↦
    Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V p.1, V p.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hD_nn : 0 ≤ dmDiam U := (norm_nonneg _).trans (hS_le i j)
  have hSV_nn : 0 ≤ dmSkew V := (norm_nonneg _).trans (hc_le i j)
  have hSij_le : ‖dmSkewMat U i j‖ ≤ dmDiam U := hS_le i j
  let Sij := dmSkewMat U i j
  have htr_self : (Sij * Sijᴴ).trace = ((‖Sij‖ ^ 2 : ℝ) : ℂ) := by
    calc (Sij * Sijᴴ).trace = ((Sijᴴ)ᴴ * Sijᴴ).trace := by rw [Matrix.conjTranspose_conjTranspose]
      _ = ⟪Sijᴴ, Sijᴴ⟫_ℂ := (Matrix.frobenius_inner_eq_trace_conjTranspose_mul Sijᴴ Sijᴴ).symm
      _ = ((‖Sijᴴ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      _ = ((‖Sij‖ ^ 2 : ℝ) : ℂ) := by rw [Matrix.frobenius_norm_conjTranspose]
  have hcoeff_re : ((κ : ℂ) * (N : ℂ)⁻¹).re = κ * (N : ℝ)⁻¹ := by simp
  have hcoeff_im : ((κ : ℂ) * (N : ℂ)⁻¹).im = 0 := by simp
  let term : Fin N → Matrix n n ℂ := fun k ↦
    (Fintype.card m : ℂ) • (dmSkewMat U i k * Sij + Sij * dmSkewMat U k j) +
      ((⟪V i, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
        (⟪V k, V i⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
        (⟪V k, V i⟫_ℂ - Fintype.card m) • Sij +
        (⟪V k, V i⟫_ℂ - Fintype.card m) • (dmSkewMat U i k * Sij)) +
      ((⟪V k, V j⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
        (⟪V j, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
        (⟪V j, V k⟫_ℂ - Fintype.card m) • Sij +
        (⟪V j, V k⟫_ℂ - Fintype.card m) • (Sij * dmSkewMat U k j)) +
      (⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) • (1 : Matrix n n ℂ)
  have hsplit_lhs : ((dmSkewRhs U V κ i j * Sijᴴ).trace).re =
      (-2 * (Fintype.card m : ℝ) * κ) * ‖Sij‖ ^ 2 +
        κ * (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re := by
    rw [dmSkewRhs, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sum_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
      Complex.add_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, Complex.mul_re,
      hcoeff_re, hcoeff_im, zero_mul, sub_zero, Complex.re_sum, htr_self, Complex.ofReal_re]
  have hk_le : ∀ k : Fin N, (term k * Sijᴴ).trace.re ≤
      (Fintype.card m : ℝ) * dmDiam U ^ 4 + 6 * dmSkew V * dmDiam U ^ 2 +
        2 * dmSkew V * dmDiam U ^ 3 +
        4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U := fun k ↦ by
    have hI1 : (((Fintype.card m : ℂ) • (dmSkewMat U i k * Sij + Sij * dmSkewMat U k j)) *
        Sijᴴ).trace.re ≤ (Fintype.card m : ℝ) * dmDiam U ^ 4 := by
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        re_natCast_mul, Complex.add_re]
      have ha : ((dmSkewMat U i k * Sij * Sijᴴ).trace).re =
          (1 / 2 : ℝ) * ‖dmSkewMat U i k * Sij‖ ^ 2 :=
        re_trace_mul_conjTranspose_left_eq _ _ <| by
          rw [dmSkewMat_conjTranspose]; exact dmSkewMat_add_conjTranspose hU k i
      have hb : ((Sij * dmSkewMat U k j * Sijᴴ).trace).re =
          (1 / 2 : ℝ) * ‖Sij * dmSkewMat U k j‖ ^ 2 :=
        re_trace_mul_conjTranspose_right_eq _ _ <| by
          rw [dmSkewMat_conjTranspose]; exact dmSkewMat_add_conjTranspose hU k j
      have ha_le : ‖dmSkewMat U i k * Sij‖ ^ 2 ≤ dmDiam U ^ 4 := by
        calc ‖dmSkewMat U i k * Sij‖ ^ 2 ≤ (‖dmSkewMat U i k‖ * ‖Sij‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2
          _ ≤ (dmDiam U * dmDiam U) ^ 2 := by gcongr; exact hS_le i k
          _ = dmDiam U ^ 4 := by ring
      have hb_le : ‖Sij * dmSkewMat U k j‖ ^ 2 ≤ dmDiam U ^ 4 := by
        calc ‖Sij * dmSkewMat U k j‖ ^ 2 ≤ (‖Sij‖ * ‖dmSkewMat U k j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2
          _ ≤ (dmDiam U * dmDiam U) ^ 2 := by gcongr; exact hS_le k j
          _ = dmDiam U ^ 4 := by ring
      rw [ha, hb]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
    have hterm2 : ∀ (c : ℂ) (X : Matrix n n ℂ),
        ‖c‖ ≤ dmSkew V → ‖X‖ ≤ dmDiam U → ((c • X * Sijᴴ).trace).re ≤ dmSkew V * dmDiam U ^ 2 :=
      fun c X hc hX ↦ by
        refine (Complex.re_le_norm _).trans ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        calc ‖c‖ * ‖(X * Sijᴴ).trace‖ ≤ ‖c‖ * (‖X‖ * ‖Sijᴴ‖) :=
              mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
          _ = ‖c‖ * (‖X‖ * ‖Sij‖) := by rw [Matrix.frobenius_norm_conjTranspose]
          _ ≤ dmSkew V * (dmDiam U * dmDiam U) := by gcongr
          _ = dmSkew V * dmDiam U ^ 2 := by ring
    have hterm3 : ∀ (c : ℂ) (X Y : Matrix n n ℂ),
        ‖c‖ ≤ dmSkew V → ‖X‖ ≤ dmDiam U → ‖Y‖ ≤ dmDiam U →
        ((c • (X * Y) * Sijᴴ).trace).re ≤ dmSkew V * dmDiam U ^ 3 :=
      fun c X Y hc hX hY ↦ by
        refine (Complex.re_le_norm _).trans ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        calc ‖c‖ * ‖(X * Y * Sijᴴ).trace‖ ≤ ‖c‖ * (‖X * Y‖ * ‖Sijᴴ‖) :=
              mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
          _ ≤ ‖c‖ * ((‖X‖ * ‖Y‖) * ‖Sij‖) := by
              rw [Matrix.frobenius_norm_conjTranspose]
              gcongr; exact Matrix.frobenius_norm_mul X Y
          _ ≤ dmSkew V * ((dmDiam U * dmDiam U) * dmDiam U) := by gcongr
          _ = dmSkew V * dmDiam U ^ 3 := by ring
    have hterm2_neg : ∀ (c : ℂ) (X : Matrix n n ℂ),
        ‖c‖ ≤ dmSkew V → ‖X‖ ≤ dmDiam U →
        -(c • X * Sijᴴ).trace.re ≤ dmSkew V * dmDiam U ^ 2 := fun c X hc hX ↦ by
      have h := hterm2 (-c) X (by rwa [norm_neg]) hX
      simpa [neg_smul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] using h
    have hc_diff : ∀ a b, ‖⟪V a, V b⟫_ℂ - Fintype.card m‖ ≤ dmSkew V := fun a b ↦ by
      rw [norm_sub_rev]; exact hc_le a b
    have hI2 : ((((⟪V i, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
          (⟪V k, V i⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
          (⟪V k, V i⟫_ℂ - Fintype.card m) • Sij +
          (⟪V k, V i⟫_ℂ - Fintype.card m) • (dmSkewMat U i k * Sij)) * Sijᴴ).trace).re ≤
        3 * dmSkew V * dmDiam U ^ 2 + dmSkew V * dmDiam U ^ 3 := by
      rw [re_trace_sub_sub_add_mul]
      linarith [hterm2 _ _ (hc_diff i k) (hS_le k j), hterm2_neg _ _ (hc_diff k i) (hS_le i k),
        hterm2_neg _ _ (hc_diff k i) hSij_le, hterm3 _ _ _ (hc_diff k i) (hS_le i k) hSij_le]
    have hI3 : ((((⟪V k, V j⟫_ℂ - Fintype.card m) • dmSkewMat U i k -
          (⟪V j, V k⟫_ℂ - Fintype.card m) • dmSkewMat U k j -
          (⟪V j, V k⟫_ℂ - Fintype.card m) • Sij +
          (⟪V j, V k⟫_ℂ - Fintype.card m) • (Sij * dmSkewMat U k j)) * Sijᴴ).trace).re ≤
        3 * dmSkew V * dmDiam U ^ 2 + dmSkew V * dmDiam U ^ 3 := by
      rw [re_trace_sub_sub_add_mul]
      linarith [hterm2 _ _ (hc_diff k j) (hS_le i k), hterm2_neg _ _ (hc_diff j k) (hS_le k j),
        hterm2_neg _ _ (hc_diff j k) hSij_le, hterm3 _ _ _ (hc_diff j k) hSij_le (hS_le k j)]
    have hI5 : (((⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) •
        (1 : Matrix n n ℂ) * Sijᴴ).trace).re ≤
        4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U := by
      refine (Complex.re_le_norm _).trans ?_
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
      have hsplit : ⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ =
          ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ) - ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ) -
            ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ) + ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ) := by
        ring
      have hnorm_c :
          ‖⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ‖ ≤ 4 * dmSkew V := by
        rw [hsplit]
        linarith [norm_sub_sub_add_le ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ)
          ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ) ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ)
          ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ), hc_le i k, hc_le k i, hc_le j k, hc_le k j]
      have htr_Sij : ‖(Sijᴴ).trace‖ ≤ Real.sqrt (Fintype.card n : ℝ) * dmDiam U := by
        refine (traceCLM_norm_le Sijᴴ).trans ?_
        rw [Matrix.frobenius_norm_conjTranspose]
        exact mul_le_mul_of_nonneg_left hSij_le (Real.sqrt_nonneg _)
      calc ‖⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ‖ * ‖(Sijᴴ).trace‖
          ≤ (4 * dmSkew V) * (Real.sqrt (Fintype.card n : ℝ) * dmDiam U) :=
            mul_le_mul hnorm_c htr_Sij (norm_nonneg _) (by positivity)
        _ = 4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U := by ring
    dsimp only [term]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
    linarith
  have havg : (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re ≤
      (Fintype.card m : ℝ) * dmDiam U ^ 4 + 6 * dmSkew V * dmDiam U ^ 2 +
        2 * dmSkew V * dmDiam U ^ 3 +
        4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U :=
    avg_sum_le_of_forall_le _ _ hk_le
  have hmul_bd : κ * (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re ≤
      κ * ((Fintype.card m : ℝ) * dmDiam U ^ 4 + 6 * dmSkew V * dmDiam U ^ 2 +
        2 * dmSkew V * dmDiam U ^ 3 +
        4 * Real.sqrt (Fintype.card n : ℝ) * dmSkew V * dmDiam U) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left havg hκ
  rw [hsplit_lhs]; linarith

private lemma isDUMSol_swap_zeroFreq {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) :
    IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ V U :=
  ⟨hUV.2.1, hUV.1, hUV.2.2.2.1, hUV.2.2.1,
    fun t ht ↦ ⟨(hUV.2.2.2.2 t ht).2, (hUV.2.2.2.2 t ht).1⟩⟩

private lemma dmDiamU_rightDeriv_bound [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dR : ℝ, HasDerivWithinAt (fun s ↦ dmDiam (U s)) dR (Set.Ici t) t ∧
      dR ≤ -2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) +
        (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 3 +
        6 * κ * dmSkew (V t) * dmDiam (U t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        4 * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) := by
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun (p : Fin N × Fin N) s ↦ toFrobEuc (dmSkewMat (U s) p.1 p.2))
    (f' := fun (p : Fin N × Fin N) s ↦ toFrobEuc (dmSkewRhs (U s) (V s) κ p.1 p.2))
    (fun p ↦ hasDerivWithinAt_toFrobEuc (hasDerivWithinAt_dmSkewMat_zeroFreq hUV p.1 p.2 ht))
  have hcongr : ∀ s ∈ Set.Ici t,
      dmDiam (U s) = Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ‖toFrobEuc (dmSkewMat (U s) p.1 p.2)‖ := fun s hs ↦ by
    simp only [dmDiam_def]; congr 1; ext p
    rw [norm_toFrobEuc]
    exact (norm_dmSkewMat_eq_norm_sub
      (fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV (ht.trans hs) a).1) p.1 p.2).symm
  refine ⟨dR, hdR.congr hcongr (hcongr t le_rfl), hdR_le _ fun p hp ↦ ?_⟩
  have hp_norm : ‖dmSkewMat (U t) p.1 p.2‖ = dmDiam (U t) := by
    rw [← norm_toFrobEuc]; exact hp.symm.trans (hcongr t le_rfl).symm
  have hD_nn : 0 ≤ dmDiam (U t) := hp_norm ▸ norm_nonneg _
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hS0 : ∀ a b, dmSkewMat (U t) a b = 0 := fun a b ↦ by
      rw [← norm_eq_zero]
      have hle : ‖dmSkewMat (U t) a b‖ ≤ dmDiam (U t) := by
        rw [norm_dmSkewMat_eq_norm_sub hmemU a b]
        exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖) (Finset.mem_univ (a, b))
      linarith [norm_nonneg (dmSkewMat (U t) a b)]
    have hE0 : toFrobEuc (dmSkewMat (U t) p.1 p.2) = 0 := by
      rw [← norm_eq_zero, norm_toFrobEuc, hS0 p.1 p.2, norm_zero]
    rw [hE0, NormedSpace.normTangentPos_zero_left, norm_toFrobEuc, ← hD0]
    simpa [← hD0] using dmSkewRhs_zero_norm_le hκ hS0 p.1 p.2
  · have hSne : toFrobEuc (dmSkewMat (U t) p.1 p.2) ≠ 0 := by
      intro h0
      have h0n := congrArg norm h0
      rw [norm_toFrobEuc, norm_zero] at h0n
      linarith
    have htan : NormedSpace.normTangentPos (toFrobEuc (dmSkewMat (U t) p.1 p.2))
          (toFrobEuc (dmSkewRhs (U t) (V t) κ p.1 p.2)) =
        ⟪toFrobEuc (dmSkewMat (U t) p.1 p.2),
          toFrobEuc (dmSkewRhs (U t) (V t) κ p.1 p.2)⟫_ℝ /
          ‖toFrobEuc (dmSkewMat (U t) p.1 p.2)‖ :=
      ODE.normTangentPos_eq_inner_div_norm hSne _
    rw [htan, norm_toFrobEuc, hp_norm, div_le_iff₀ hD_pos, real_inner_toFrobEuc]
    have htr := re_trace_dmSkewRhs_mul_conjTranspose_le (V := V t) hκ hmemU p.1 p.2
    rw [hp_norm] at htr
    linarith

/-- `Lemma A.1` (`Eq. (A.1)`): right-hand derivative bounds for `D(U)` and `D(V)` along
zero-frequency DUM solutions when `0 ≤ κ`. -/
theorem lemmaA_1_dmDiam_hasDerivWithinAt [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∃ dU : ℝ, HasDerivWithinAt (fun s ↦ dmDiam (U s)) dU (Set.Ici t) t ∧
      dU ≤ -2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) +
        (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 3 +
        6 * κ * dmSkew (V t) * dmDiam (U t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        4 * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t)) ∧
    (∃ dV : ℝ, HasDerivWithinAt (fun s ↦ dmDiam (V s)) dV (Set.Ici t) t ∧
      dV ≤ -2 * (Fintype.card n : ℝ) * κ * dmDiam (V t) +
        (Fintype.card n : ℝ) * κ * dmDiam (V t) ^ 3 +
        6 * κ * dmSkew (U t) * dmDiam (V t) +
        2 * κ * dmSkew (U t) * dmDiam (V t) ^ 2 +
        4 * κ * Real.sqrt (Fintype.card m : ℝ) * dmSkew (U t)) :=
  ⟨dmDiamU_rightDeriv_bound hκ hUV ht,
    dmDiamU_rightDeriv_bound hκ (isDUMSol_swap_zeroFreq hUV) ht⟩

private noncomputable def dmSkewRemTerm
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (i j k : Fin N) : ℂ :=
  (Fintype.card m : ℂ) * (dmSkewMat U j k * dmSkewMat U j i +
      dmSkewMat U j i * dmSkewMat U k i).trace +
    ((⟪V j, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U k⟫_ℂ) -
      (⟪V k, V j⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U k, U j⟫_ℂ) -
      (⟪V k, V j⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U j⟫_ℂ) +
      (⟪V k, V j⟫_ℂ - Fintype.card m) * (dmSkewMat U j k * dmSkewMat U j i).trace) +
    ((⟪V k, V i⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U k, U j⟫_ℂ) -
      (⟪V i, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U k⟫_ℂ) -
      (⟪V i, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U j⟫_ℂ) +
      (⟪V i, V k⟫_ℂ - Fintype.card m) * (dmSkewMat U j i * dmSkewMat U k i).trace) +
    (⟪V k, V j⟫_ℂ - ⟪V j, V k⟫_ℂ + ⟪V i, V k⟫_ℂ - ⟪V k, V i⟫_ℂ) * (Fintype.card n : ℂ)

omit [DecidableEq m] in
private lemma dmSkewRemTerm_norm_le [NeZero N]
    {U : Fin N → Matrix n n ℂ} {V : Fin N → Matrix m m ℂ}
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup n ℂ) (i j k : Fin N) :
    ‖dmSkewRemTerm U V i j k‖ ≤
      2 * (Fintype.card m : ℝ) * dmDiam U ^ 2 + 6 * dmSkew U * dmSkew V +
        2 * dmSkew V * dmDiam U ^ 2 + 4 * (Fintype.card n : ℝ) * dmSkew V := by
  have hS_le : ∀ a b, ‖dmSkewMat U a b‖ ≤ dmDiam U := fun a b ↦ by
    rw [norm_dmSkewMat_eq_norm_sub hU a b]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U q.1 - U q.2‖) (Finset.mem_univ (a, b))
  have hp_le : ∀ a b, ‖(Fintype.card n : ℂ) - ⟪U a, U b⟫_ℂ‖ ≤ dmSkew U := fun a b ↦
    Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card n : ℂ) - ⟪U q.1, U q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hc_le : ∀ a b, ‖(Fintype.card m : ℂ) - ⟪V a, V b⟫_ℂ‖ ≤ dmSkew V := fun a b ↦
    Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V q.1, V q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hc_diff : ∀ a b, ‖⟪V a, V b⟫_ℂ - Fintype.card m‖ ≤ dmSkew V := fun a b ↦ by
    rw [norm_sub_rev]; exact hc_le a b
  have hD_nn : 0 ≤ dmDiam U := (norm_nonneg _).trans (hS_le 0 0)
  have hSV_nn : 0 ≤ dmSkew V := (norm_nonneg _).trans (hc_le 0 0)
  have ha1 : ‖(Fintype.card m : ℂ) * (dmSkewMat U j k * dmSkewMat U j i +
      dmSkewMat U j i * dmSkewMat U k i).trace‖ ≤
      2 * (Fintype.card m : ℝ) * dmDiam U ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, Matrix.trace_add]
    have ht1 : ‖(dmSkewMat U j k * dmSkewMat U j i).trace‖ ≤ dmDiam U ^ 2 := by
      calc _ ≤ ‖dmSkewMat U j k‖ * ‖dmSkewMat U j i‖ := norm_trace_mul_le _ _
        _ ≤ dmDiam U * dmDiam U := mul_le_mul (hS_le _ _) (hS_le _ _) (norm_nonneg _) hD_nn
        _ = dmDiam U ^ 2 := by ring
    have ht2 : ‖(dmSkewMat U j i * dmSkewMat U k i).trace‖ ≤ dmDiam U ^ 2 := by
      calc _ ≤ ‖dmSkewMat U j i‖ * ‖dmSkewMat U k i‖ := norm_trace_mul_le _ _
        _ ≤ dmDiam U * dmDiam U := mul_le_mul (hS_le _ _) (hS_le _ _) (norm_nonneg _) hD_nn
        _ = dmDiam U ^ 2 := by ring
    have hsum : ‖(dmSkewMat U j k * dmSkewMat U j i).trace +
        (dmSkewMat U j i * dmSkewMat U k i).trace‖ ≤ 2 * dmDiam U ^ 2 := by
      linarith [norm_add_le (dmSkewMat U j k * dmSkewMat U j i).trace
        (dmSkewMat U j i * dmSkewMat U k i).trace]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
  have hcp : ∀ (c q : ℂ), ‖c‖ ≤ dmSkew V → ‖q‖ ≤ dmSkew U →
      ‖c * q‖ ≤ dmSkew U * dmSkew V := fun c q hc hq ↦ by
    rw [norm_mul]; exact (mul_le_mul hc hq (norm_nonneg _) hSV_nn).trans_eq (mul_comm _ _)
  have hcs : ∀ (c : ℂ) (X Y : Matrix n n ℂ),
      ‖c‖ ≤ dmSkew V → ‖X‖ ≤ dmDiam U → ‖Y‖ ≤ dmDiam U →
      ‖c * (X * Y).trace‖ ≤ dmSkew V * dmDiam U ^ 2 := fun c X Y hc hX hY ↦ by
    rw [norm_mul]
    calc ‖c‖ * ‖(X * Y).trace‖ ≤ ‖c‖ * (‖X‖ * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
      _ ≤ dmSkew V * (dmDiam U * dmDiam U) := by gcongr
      _ = dmSkew V * dmDiam U ^ 2 := by ring
  have ha2 : ‖(⟪V j, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U k⟫_ℂ) -
        (⟪V k, V j⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U k, U j⟫_ℂ) -
        (⟪V k, V j⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U j⟫_ℂ) +
        (⟪V k, V j⟫_ℂ - Fintype.card m) * (dmSkewMat U j k * dmSkewMat U j i).trace‖ ≤
      3 * dmSkew U * dmSkew V + dmSkew V * dmDiam U ^ 2 := by
    refine (norm_sub_sub_add_le _ _ _ _).trans ?_
    linarith [hcp _ _ (hc_diff j k) (hp_le i k), hcp _ _ (hc_diff k j) (hp_le k j),
      hcp _ _ (hc_diff k j) (hp_le i j),
      hcs _ _ _ (hc_diff k j) (hS_le j k) (hS_le j i)]
  have ha3 : ‖(⟪V k, V i⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U k, U j⟫_ℂ) -
        (⟪V i, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U k⟫_ℂ) -
        (⟪V i, V k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U i, U j⟫_ℂ) +
        (⟪V i, V k⟫_ℂ - Fintype.card m) * (dmSkewMat U j i * dmSkewMat U k i).trace‖ ≤
      3 * dmSkew U * dmSkew V + dmSkew V * dmDiam U ^ 2 := by
    refine (norm_sub_sub_add_le _ _ _ _).trans ?_
    linarith [hcp _ _ (hc_diff k i) (hp_le k j), hcp _ _ (hc_diff i k) (hp_le i k),
      hcp _ _ (hc_diff i k) (hp_le i j),
      hcs _ _ _ (hc_diff i k) (hS_le j i) (hS_le k i)]
  have ha4 : ‖(⟪V k, V j⟫_ℂ - ⟪V j, V k⟫_ℂ + ⟪V i, V k⟫_ℂ - ⟪V k, V i⟫_ℂ) *
      (Fintype.card n : ℂ)‖ ≤ 4 * (Fintype.card n : ℝ) * dmSkew V := by
    rw [norm_mul, Complex.norm_natCast]
    have hsplit : ⟪V k, V j⟫_ℂ - ⟪V j, V k⟫_ℂ + ⟪V i, V k⟫_ℂ - ⟪V k, V i⟫_ℂ =
        ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ) - ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ) -
          ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ) + ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ) := by
      ring
    have hnorm_c : ‖⟪V k, V j⟫_ℂ - ⟪V j, V k⟫_ℂ + ⟪V i, V k⟫_ℂ - ⟪V k, V i⟫_ℂ‖ ≤
        4 * dmSkew V := by
      rw [hsplit]
      linarith [norm_sub_sub_add_le ((Fintype.card m : ℂ) - ⟪V j, V k⟫_ℂ)
        ((Fintype.card m : ℂ) - ⟪V k, V j⟫_ℂ) ((Fintype.card m : ℂ) - ⟪V i, V k⟫_ℂ)
        ((Fintype.card m : ℂ) - ⟪V k, V i⟫_ℂ), hc_le j k, hc_le k j, hc_le i k, hc_le k i]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
  dsimp only [dmSkewRemTerm]
  refine (norm_add4_le _ _ _ _).trans ?_
  linarith [ha1, ha2, ha3, ha4]

private lemma dmSkewU_rightDeriv_bound [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dR : ℝ, HasDerivWithinAt (fun s ↦ dmSkew (U s)) dR (Set.Ici t) t ∧
      dR ≤ -2 * (Fintype.card m : ℝ) * κ * dmSkew (U t) +
        2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 2 +
        6 * κ * dmSkew (U t) * dmSkew (V t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        4 * κ * (Fintype.card n : ℝ) * dmSkew (V t) := by
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  have hd_each : ∀ p : Fin N × Fin N,
      HasDerivWithinAt (fun s ↦ (Fintype.card n : ℂ) - ⟪U s p.1, U s p.2⟫_ℂ)
        ((dmSkewRhs (U t) (V t) κ p.2 p.1).trace) (Set.Ici t) t := fun p ↦ by
    have h1 := hasDerivWithinAt_trace (hasDerivWithinAt_dmSkewMat_zeroFreq hUV p.2 p.1 ht)
    exact h1.congr (fun s _ ↦ (trace_dmSkewMat (U s) p.2 p.1).symm)
      (trace_dmSkewMat (U t) p.2 p.1).symm
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun (p : Fin N × Fin N) s ↦ (Fintype.card n : ℂ) - ⟪U s p.1, U s p.2⟫_ℂ)
    (f' := fun (p : Fin N × Fin N) s ↦ (dmSkewRhs (U s) (V s) κ p.2 p.1).trace)
    hd_each
  refine ⟨dR, hdR, hdR_le _ fun p hp ↦ ?_⟩
  let rem : ℂ := ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, dmSkewRemTerm (U t) (V t) p.1 p.2 k
  have htr_split : (dmSkewRhs (U t) (V t) κ p.2 p.1).trace =
      (-2 * (Fintype.card m : ℝ) * κ) • ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) + rem := by
    simp only [dmSkewRhs, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub,
      Matrix.trace_one, trace_dmSkewMat, smul_eq_mul, rem, dmSkewRemTerm]
  have hrem_bd : ‖rem‖ ≤
      2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 2 +
        6 * κ * dmSkew (U t) * dmSkew (V t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        4 * κ * (Fintype.card n : ℝ) * dmSkew (V t) :=
    (norm_smul_inv_card_sum_le κ hκ _ _ fun k ↦ dmSkewRemTerm_norm_le hmemU p.1 p.2 k).trans_eq
      (by ring)
  rw [htr_split]
  have htan := normTangentPos_add_smul_self_le (-2 * (Fintype.card m : ℝ) * κ)
    ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) rem
  rw [← hp, ← dmSkew_def] at htan
  linarith

/-- Repaired `Lemma A.2` (`Eq. (A.8)`): right-hand derivative bounds for `S(U)` and `S(V)`
along zero-frequency DUM solutions when `0 ≤ κ`, with sharp `4 κ |n| S(V)` and `4 κ |m| S(U)`
linear cross-coupling coefficients (repairing `4 κ √|n|` and `4 κ √|m|` in the source). -/
theorem repaired_lemmaA_2_dmSkew_hasDerivWithinAt [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    (∃ dSU : ℝ, HasDerivWithinAt (fun s ↦ dmSkew (U s)) dSU (Set.Ici t) t ∧
      dSU ≤ -2 * (Fintype.card m : ℝ) * κ * dmSkew (U t) +
        2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 2 +
        6 * κ * dmSkew (U t) * dmSkew (V t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        4 * κ * (Fintype.card n : ℝ) * dmSkew (V t)) ∧
    (∃ dSV : ℝ, HasDerivWithinAt (fun s ↦ dmSkew (V s)) dSV (Set.Ici t) t ∧
      dSV ≤ -2 * (Fintype.card n : ℝ) * κ * dmSkew (V t) +
        2 * (Fintype.card n : ℝ) * κ * dmDiam (V t) ^ 2 +
        6 * κ * dmSkew (U t) * dmSkew (V t) +
        2 * κ * dmSkew (U t) * dmDiam (V t) ^ 2 +
        4 * κ * (Fintype.card m : ℝ) * dmSkew (U t)) := by
  refine ⟨dmSkewU_rightDeriv_bound hκ hUV ht, ?_⟩
  obtain ⟨dSV, hdSV, hle⟩ := dmSkewU_rightDeriv_bound hκ (isDUMSol_swap_zeroFreq hUV) ht
  refine ⟨dSV, hdSV, hle.trans_eq (by ring)⟩

private lemma lemma4_1_real_poly_bound {κ mr nr DU DV SU SV : ℝ}
    (hκ : 0 ≤ κ) (hmr : 0 ≤ mr) (hmn : mr ≤ nr)
    (hDU : 0 ≤ DU) (hDV : 0 ≤ DV) (hSU : 0 ≤ SU) (hSV : 0 ≤ SV) :
    let L := DU + DV + SU + SV
    (-2 * mr * κ * DU + mr * κ * DU ^ 3 + 6 * κ * SV * DU + 2 * κ * SV * DU ^ 2 +
      4 * κ * Real.sqrt nr * SV) +
    (-2 * nr * κ * DV + nr * κ * DV ^ 3 + 6 * κ * SU * DV + 2 * κ * SU * DV ^ 2 +
      4 * κ * Real.sqrt mr * SU) +
    (-2 * mr * κ * SU + 2 * mr * κ * DU ^ 2 + 6 * κ * SU * SV + 2 * κ * SV * DU ^ 2 +
      4 * κ * nr * SV) +
    (-2 * nr * κ * SV + 2 * nr * κ * DV ^ 2 + 6 * κ * SU * SV + 2 * κ * SU * DV ^ 2 +
      4 * κ * mr * SU) ≤
    (-2 * κ * mr + 4 * κ * (nr + Real.sqrt nr)) * L +
      κ * (4 * nr + 9) * L ^ 2 + κ * (2 * nr + 8 / 3) * L ^ 3 := by
  intro L
  have hnr : 0 ≤ nr := hmr.trans hmn
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  have hsqrt_mn : Real.sqrt mr ≤ Real.sqrt nr := Real.sqrt_le_sqrt hmn
  have hsq4 : DU ^ 2 + DV ^ 2 + SU ^ 2 + SV ^ 2 ≤ L ^ 2 := by
    have h1 : 0 ≤ DU * DV + DU * SU + DU * SV + DV * SU + DV * SV + SU * SV := by positivity
    dsimp [L]; linarith [show L ^ 2 = (DU + DV + SU + SV) ^ 2 from rfl]
  have hI31 : DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2 ≤ L ^ 3 + 2 * L ^ 2 := by
    have hL_ge : DU + DV ≤ L := by dsimp [L]; linarith
    have h1 : DU ^ 3 + DV ^ 3 ≤ (DU + DV) ^ 3 := by
      have hcross : 0 ≤ 3 * DU * DV * (DU + DV) := by positivity
      have hid : (DU + DV) ^ 3 = DU ^ 3 + DV ^ 3 + 3 * DU * DV * (DU + DV) := by ring
      linarith
    have h2 : (DU + DV) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) hL_ge 3
    have h3 : DU ^ 2 + DV ^ 2 ≤ L ^ 2 := by linarith [sq_nonneg SU, sq_nonneg SV]
    linarith
  have hI32 : DU * SV + DV * SU + 2 * SU * SV ≤ (3 / 2 : ℝ) * L ^ 2 := by
    have h1 : 0 ≤ (DU - SV) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (DV - SU) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (SU - SV) ^ 2 := sq_nonneg _
    have hid : 2 * (DU * SV + DV * SU + 2 * SU * SV) =
        (DU ^ 2 + DV ^ 2 + 3 * SU ^ 2 + 3 * SV ^ 2) -
          ((DU - SV) ^ 2 + (DV - SU) ^ 2 + 2 * (SU - SV) ^ 2) := by ring
    linarith [sq_nonneg DU, sq_nonneg DV]
  have hI33 : DU ^ 2 * SV + DV ^ 2 * SU ≤ (2 / 3 : ℝ) * L ^ 3 := by
    have hy1 : 0 ≤ (DU - SV) ^ 2 * (2 * DU + SV) := mul_nonneg (sq_nonneg _) (by linarith)
    have hy2 : 0 ≤ (DV - SU) ^ 2 * (2 * DV + SU) := mul_nonneg (sq_nonneg _) (by linarith)
    have hid_y : 3 * (DU ^ 2 * SV + DV ^ 2 * SU) =
        2 * (DU ^ 3 + DV ^ 3) + (SU ^ 3 + SV ^ 3) -
          ((DU - SV) ^ 2 * (2 * DU + SV) + (DV - SU) ^ 2 * (2 * DV + SU)) := by ring
    have h12 : DU ^ 3 + DV ^ 3 ≤ (DU + DV) ^ 3 := by
      have h : 0 ≤ 3 * DU * DV * (DU + DV) := by positivity
      have hid : (DU + DV) ^ 3 = DU ^ 3 + DV ^ 3 + 3 * DU * DV * (DU + DV) := by ring
      linarith
    have h34 : SU ^ 3 + SV ^ 3 ≤ (SU + SV) ^ 3 := by
      have h : 0 ≤ 3 * SU * SV * (SU + SV) := by positivity
      have hid : (SU + SV) ^ 3 = SU ^ 3 + SV ^ 3 + 3 * SU * SV * (SU + SV) := by ring
      linarith
    have h1234 : (DU + DV) ^ 3 + (SU + SV) ^ 3 ≤ L ^ 3 := by
      have h : 0 ≤ 3 * (DU + DV) * (SU + SV) * (DU + DV + SU + SV) := by positivity
      have hid : L ^ 3 = (DU + DV) ^ 3 + (SU + SV) ^ 3 +
          3 * (DU + DV) * (SU + SV) * (DU + DV + SU + SV) := by dsimp [L]; ring
      linarith
    linarith [pow_nonneg (add_nonneg hSU hSV) 3]
  have hlin : -2 * mr * κ * DU - 2 * nr * κ * DV - 2 * mr * κ * SU - 2 * nr * κ * SV +
      4 * κ * Real.sqrt nr * SV + 4 * κ * Real.sqrt mr * SU +
      4 * κ * nr * SV + 4 * κ * mr * SU ≤
      (-2 * κ * mr + 4 * κ * (nr + Real.sqrt nr)) * L := by
    have hm1 : mr * (κ * DV) ≤ nr * (κ * DV) := mul_le_mul_of_nonneg_right hmn (by positivity)
    have hm2 : mr * (κ * SV) ≤ nr * (κ * SV) := mul_le_mul_of_nonneg_right hmn (by positivity)
    have hs1 : Real.sqrt mr * (κ * SU) ≤ Real.sqrt nr * (κ * SU) :=
      mul_le_mul_of_nonneg_right hsqrt_mn (by positivity)
    have hs2 : mr * (κ * SU) ≤ nr * (κ * SU) := mul_le_mul_of_nonneg_right hmn (by positivity)
    have hnn : 0 ≤ 4 * κ * (nr + Real.sqrt nr) * (DU + DV) := by positivity
    dsimp [L]; linarith
  have hcub : mr * (κ * (DU ^ 3 + 2 * DU ^ 2)) ≤ nr * (κ * (DU ^ 3 + 2 * DU ^ 2)) :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have hinner : nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) +
      6 * (DU * SV + DV * SU + 2 * SU * SV) + 4 * (DU ^ 2 * SV + DV ^ 2 * SU) ≤
      (4 * nr + 9) * L ^ 2 + (2 * nr + 8 / 3) * L ^ 3 := by
    have hnr_mul : nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) ≤
        nr * L ^ 3 + 2 * nr * L ^ 2 := by
      calc nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) ≤ nr * (L ^ 3 + 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hI31 hnr
        _ = nr * L ^ 3 + 2 * nr * L ^ 2 := by ring
    have hnr_double : nr * L ^ 3 + 2 * nr * L ^ 2 ≤ 2 * nr * L ^ 3 + 4 * nr * L ^ 2 := by
      have h1 : 0 ≤ nr * L ^ 3 := mul_nonneg hnr (pow_nonneg hL_nn 3)
      have h2 : 0 ≤ nr * L ^ 2 := mul_nonneg hnr (pow_nonneg hL_nn 2)
      linarith
    linarith
  have hpoly : κ * (nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) +
      6 * (DU * SV + DV * SU + 2 * SU * SV) + 4 * (DU ^ 2 * SV + DV ^ 2 * SU)) ≤
      κ * (4 * nr + 9) * L ^ 2 + κ * (2 * nr + 8 / 3) * L ^ 3 := by
    calc κ * _ ≤ κ * ((4 * nr + 9) * L ^ 2 + (2 * nr + 8 / 3) * L ^ 3) :=
          mul_le_mul_of_nonneg_left hinner hκ
      _ = _ := by ring
  linarith

/-- Repaired `Lemma 4.1` (`Eq. (4.6)`): under `0 ≤ κ` and `|m| ≤ |n|`, the total aggregation
functional `L(t) = dmTotalAgg (U t) (V t)` admits a right-hand derivative `dL` satisfying
`dL ≤ (-2 κ |m| + 4 κ (|n| + √|n|)) L + κ (4 |n| + 9) L^2 + κ (2 |n| + 8 / 3) L^3`. -/
theorem repaired_lemma4_1_dmTotalAgg_hasDerivWithinAt [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ (-2 * κ * (Fintype.card m : ℝ) +
          4 * κ * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ))) *
          dmTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dmTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dmTotalAgg (U t) (V t) ^ 3 := by
  obtain ⟨⟨dDU, hdDU, hDU_le⟩, ⟨dDV, hdDV, hDV_le⟩⟩ :=
    lemmaA_1_dmDiam_hasDerivWithinAt hκ hUV ht
  obtain ⟨⟨dSU, hdSU, hSU_le⟩, ⟨dSV, hdSV, hSV_le⟩⟩ :=
    repaired_lemmaA_2_dmSkew_hasDerivWithinAt hκ hUV ht
  refine ⟨dDU + dDV + dSU + dSV, ((hdDU.add hdDV).add hdSU).add hdSV, ?_⟩
  have hDU_nn : 0 ≤ dmDiam (U t) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hDV_nn : 0 ≤ dmDiam (V t) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSU_nn : 0 ≤ dmSkew (U t) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSV_nn : 0 ≤ dmSkew (V t) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hpoly := lemma4_1_real_poly_bound hκ (Nat.cast_nonneg (Fintype.card m))
    (Nat.cast_le.mpr hmn) hDU_nn hDV_nn hSU_nn hSV_nn
  dsimp only [dmTotalAgg_def] at hpoly ⊢
  linarith

end HomogeneousEstimates

end Papers.arxiv_2103_17029
