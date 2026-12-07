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
public import Papers.arxiv_2103_17029.UnitaryEstimates

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.NormedSpace.Smoothness
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Heterogeneous DUM Total-Aggregation Differential Inequalities (`arXiv:2103.17029` §4.2)

Formalization of the heterogeneous skew-deviation ODE and total-aggregation differential
inequalities (repaired `Eq. (4.14)` and the symmetric-inner-product specialization used for
Appendix C DSOM) in Ha–Kim–Park (*Existence and emergent dynamics of quadratically separable
states to the Lohe tensor model*, `arXiv:2103.17029`, Section 4.2 and Appendix C.2).

## Main declarations

- `dumSkewCoupling`, `dumSkewFullRhs`, `hasDerivWithinAt_dmSkewMat_hetero`, `isDUMSol_swap`
- `re_trace_I_comm_mul_conjTranspose_eq_zero`
- `repaired_hetero_dmTotalAgg_hasDerivWithinAt`, `symm_hetero_dmTotalAgg_hasDerivWithinAt_slack`,
  `symm_hetero_dmTotalAgg_hasDerivWithinAt`

## Source correspondence

- Repaired `Eq. (4.14)` (`main.tex` l. 908): `repaired_hetero_dmTotalAgg_hasDerivWithinAt`.
- `Eq. (C.11)_1` (`main.tex` l. 1895): `symm_hetero_dmTotalAgg_hasDerivWithinAt`.

## Formalization Notes

- `Eq. (4.14)` inherits the `√n` vs `n` slip from `Lemma 4.1`, writing `-2κ(m - 4√n) L` instead
  of `(-2κ m + 4κ(n + √n)) L`, and uses `‖·‖_∞` instead of Frobenius frequency diameter `D_F`.
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

section HeterogeneousEstimates

private lemma norm_sub_sub_add_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma im_trace_hermitian_mul_eq_zero {α : Type*} [Fintype α]
    {K Y : Matrix α α ℂ} (hK : Kᴴ = K) (hY : Yᴴ = Y) : ((K * Y).trace).im = 0 := by
  have hconj : star (K * Y).trace = (K * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hK, hY, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Vanishing real trace `Re tr (i (X Hj - Hi X) Xᴴ) = 0` for Hermitian `Hi`, `Hj`. -/
theorem re_trace_I_comm_mul_conjTranspose_eq_zero {α : Type*} [Fintype α]
    {Hi Hj : Matrix α α ℂ} (hHi : Hiᴴ = Hi) (hHj : Hjᴴ = Hj) (X : Matrix α α ℂ) :
    ((Complex.I • (X * Hj - Hi * X) * Xᴴ).trace).re = 0 := by
  have h1 : (X * Hj * Xᴴ).trace = (Hj * (Xᴴ * X)).trace := by
    rw [Matrix.mul_assoc X Hj Xᴴ, Matrix.trace_mul_comm X (Hj * Xᴴ), Matrix.mul_assoc]
  have h2 : (Hi * X * Xᴴ).trace = (Hi * (X * Xᴴ)).trace := by rw [Matrix.mul_assoc]
  have him1 : ((X * Hj * Xᴴ).trace).im = 0 := by
    rw [h1]; exact im_trace_hermitian_mul_eq_zero hHj
      (by simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  have him2 : ((Hi * X * Xᴴ).trace).im = 0 := by
    rw [h2]; exact im_trace_hermitian_mul_eq_zero hHi
      (by simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.sub_im, him1, him2, sub_zero, neg_zero]

private lemma dumSkew_rhs_alg {α : Type*} [Ring α] [Algebra ℂ α]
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

private lemma dumSkew_free_alg {α : Type*} [Ring α] [Algebra ℂ α] (Hi Hj S_ij : α) :
    -(-(Complex.I • (Hi * (1 - S_ij))) + Complex.I • ((1 - S_ij) * Hj)) =
      Complex.I • (Hi - Hj) + Complex.I • (S_ij * Hj - Hi * S_ij) := by
  rw [mul_sub, sub_mul, mul_one, one_mul, smul_sub, smul_sub, smul_sub, smul_sub]
  abel

variable {N : ℕ} {n m : Type u} [Fintype n] [Fintype m] [DecidableEq n]

/-- Coupling right-hand side of `d/dt S_{i j}` along a DUM trajectory. -/
noncomputable def dumSkewCoupling (U : Fin N → Matrix n n ℂ)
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

theorem dumSkewCoupling_def (U : Fin N → Matrix n n ℂ)
    (V : Fin N → Matrix m m ℂ) (κ : ℝ) (i j : Fin N) :
    dumSkewCoupling U V κ i j =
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
            (⟪V k, V i⟫_ℂ - ⟪V i, V k⟫_ℂ + ⟪V j, V k⟫_ℂ - ⟪V k, V j⟫_ℂ) •
              (1 : Matrix n n ℂ)) := by rfl

/-- Full heterogeneous right-hand side of `d/dt S_{i j}` along a DUM trajectory. -/
noncomputable def dumSkewFullRhs (H : Fin N → Matrix n n ℂ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (κ : ℝ) (i j : Fin N) :
    Matrix n n ℂ :=
  Complex.I • (H i - H j) + Complex.I • (dmSkewMat U i j * H j - H i * dmSkewMat U i j) +
    dumSkewCoupling U V κ i j

theorem dumSkewFullRhs_def (H : Fin N → Matrix n n ℂ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (κ : ℝ) (i j : Fin N) :
    dumSkewFullRhs H U V κ i j =
      Complex.I • (H i - H j) + Complex.I • (dmSkewMat U i j * H j - H i * dmSkewMat U i j) +
        dumSkewCoupling U V κ i j := by rfl

variable [DecidableEq m]

/-- Right-hand derivative identity for `dmSkewMat (U s) i j` along a heterogeneous DUM solution. -/
theorem hasDerivWithinAt_dmSkewMat_hetero [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (i j : Fin N) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ dmSkewMat (U s) i j) (dumSkewFullRhs H (U t) (V t) κ i j)
      (Set.Ici t) t := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hd_all := (hUV.2.2.2.2 t ht).1.mono (Set.Ici_subset_Ici.mpr ht)
  have hUi : HasDerivWithinAt (fun s ↦ U s i) (dumRhsU H κ (U t) (V t) i) (Set.Ici t) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Matrix n n ℂ)
      i).hasFDerivAt.comp_hasDerivWithinAt t hd_all
  have hUj : HasDerivWithinAt (fun s ↦ (U s j)ᴴ) (dumRhsU H κ (U t) (V t) j)ᴴ (Set.Ici t) t :=
    hasDerivWithinAt_conjTranspose
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Matrix n n ℂ)
        j).hasFDerivAt.comp_hasDerivWithinAt t hd_all)
  have hd_S : HasDerivWithinAt (fun s ↦ dmSkewMat (U s) i j)
      (-(dumRhsU H κ (U t) (V t) i * (U t j)ᴴ +
        U t i * (dumRhsU H κ (U t) (V t) j)ᴴ)) (Set.Ici t) t := by
    have hprod := (hasDerivWithinAt_const t (Set.Ici t) (1 : Matrix n n ℂ)).sub (hUi.mul hUj)
    exact hprod.congr (fun s _ ↦ (dmSkewMat_def (U s) i j).symm)
      (dmSkewMat_def (U t) i j).symm |>.congr_deriv (by simp)
  refine hd_S.congr_deriv ?_
  have hGrel : ∀ a b, U t a * (U t b)ᴴ = 1 - dmSkewMat (U t) a b := fun a b ↦ by
    rw [dmSkewMat_def]; abel
  have hUi_mul : dumRhsU H κ (U t) (V t) i * (U t j)ᴴ =
      -(Complex.I • (H i * (1 - dmSkewMat (U t) i j))) +
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
          ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ))) := by
    rw [dumRhsU_def, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_assoc (H i) (U t i) (U t j)ᴴ]
    nth_rw 1 [hGrel i j]
    congr 1
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc (U t i * (U t k)ᴴ) (U t i) (U t j)ᴴ]
  have hUj_mul : U t i * (dumRhsU H κ (U t) (V t) j)ᴴ =
      Complex.I • ((1 - dmSkewMat (U t) i j) * H j) +
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
          ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ))) := by
    rw [dumRhsU_def, Matrix.conjTranspose_add, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hUV.1 j, RCLike.star_def,
      Complex.conj_I, neg_smul, neg_neg, Matrix.mul_add, Matrix.mul_smul,
      ← Matrix.mul_assoc (U t i) (U t j)ᴴ (H j)]
    nth_rw 1 [hGrel i j]
    congr 1
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, RCLike.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_natCast,
      inner_conj_symm, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sub, smul_smul,
      Matrix.mul_assoc]
  have hfree := dumSkew_free_alg (H i) (H j) (dmSkewMat (U t) i j)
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
    rw [hGrel k j, hGrel i k, hGrel i j, ← add_sub_assoc, dumSkew_rhs_alg]; abel
  have hcoup : -(((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
          ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ))) +
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
          ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ)))) =
      dumSkewCoupling (U t) (V t) κ i j := by
    rw [← smul_add, ← Finset.sum_add_distrib, ← smul_neg, ← Finset.sum_neg_distrib,
      hsum_eq, smul_add, smul_smul, mul_assoc (κ : ℂ), inv_mul_cancel₀ hN, mul_one]
    simp only [dumSkewCoupling]
    congr 1
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [hUi_mul, hUj_mul]
  have hsplit : -((-(Complex.I • (H i * (1 - dmSkewMat (U t) i j))) +
        ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
            ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ)))) +
      (Complex.I • ((1 - dmSkewMat (U t) i j) * H j) +
        ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
            ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ))))) =
      -(-(Complex.I • (H i * (1 - dmSkewMat (U t) i j))) +
          Complex.I • ((1 - dmSkewMat (U t) i j) * H j)) +
      -(((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪V t i, V t k⟫_ℂ • (U t k * (U t j)ᴴ) -
            ⟪V t k, V t i⟫_ℂ • ((U t i * (U t k)ᴴ) * (U t i * (U t j)ᴴ))) +
        ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪V t k, V t j⟫_ℂ • (U t i * (U t k)ᴴ) -
            ⟪V t j, V t k⟫_ℂ • ((U t i * (U t j)ᴴ) * (U t k * (U t j)ᴴ)))) := by abel
  rw [hsplit, hfree, hcoup, dumSkewFullRhs]

/-- Factor-swap symmetry `(U, V) ↦ (V, U)` for `IsDUMSol`. -/
theorem isDUMSol_swap {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) : IsDUMSol G H κ V U :=
  ⟨hUV.2.1, hUV.1, hUV.2.2.2.1, hUV.2.2.1,
    fun t ht ↦ ⟨(hUV.2.2.2.2 t ht).2, (hUV.2.2.2.2 t ht).1⟩⟩

/-! ### 1. Heterogeneous Total Aggregation Bounds (`Eq. (4.14)` and Symmetric Form) -/

omit [DecidableEq n] [DecidableEq m] in
private lemma re_trace_sub_sub_add_mul {α : Type*} [Fintype α]
    (A B C D E : Matrix α α ℂ) :
    ((A - B - C + D) * E).trace.re =
      (A * E).trace.re - (B * E).trace.re - (C * E).trace.re + (D * E).trace.re := by
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re]

private lemma dumDiamU_hetero_param_bound [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hasym : ∀ a b c d : Fin N,
      ‖⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ‖ ≤
        η * dmSkew (V t)) :
    ∃ dR : ℝ, HasDerivWithinAt (fun s ↦ dmDiam (U s)) dR (Set.Ici t) t ∧
      dR ≤ dmFreqDiam H - 2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) +
        (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 3 +
        6 * κ * dmSkew (V t) * dmDiam (U t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        η * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) := by
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun (p : Fin N × Fin N) s ↦ toFrobEuc (dmSkewMat (U s) p.1 p.2))
    (f' := fun (p : Fin N × Fin N) s ↦ toFrobEuc (dumSkewFullRhs H (U s) (V s) κ p.1 p.2))
    (fun p ↦ hasDerivWithinAt_toFrobEuc (hasDerivWithinAt_dmSkewMat_hetero hUV p.1 p.2 ht))
  have hcongr : ∀ s ∈ Set.Ici t,
      dmDiam (U s) = Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ‖toFrobEuc (dmSkewMat (U s) p.1 p.2)‖ := fun s hs ↦ by
    rw [dmDiam_def]; congr 1; ext p
    rw [norm_toFrobEuc]
    exact (norm_dmSkewMat_eq_norm_sub
      (fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV (ht.trans hs) a).1) p.1 p.2).symm
  refine ⟨dR, hdR.congr hcongr (hcongr t le_rfl), hdR_le _ fun p hp ↦ ?_⟩
  have hp_norm : ‖dmSkewMat (U t) p.1 p.2‖ = dmDiam (U t) := by
    rw [← norm_toFrobEuc]; exact hp.symm.trans (hcongr t le_rfl).symm
  have hH_le : ‖H p.1 - H p.2‖ ≤ dmFreqDiam H := by
    rw [dmFreqDiam_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖H q.1 - H q.2‖) (Finset.mem_univ p)
  have hS_le : ∀ a b, ‖dmSkewMat (U t) a b‖ ≤ dmDiam (U t) := fun a b ↦ by
    rw [norm_dmSkewMat_eq_norm_sub hmemU a b, dmDiam_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖) (Finset.mem_univ (a, b))
  have hc_le : ∀ a b, ‖(Fintype.card m : ℂ) - ⟪V t a, V t b⟫_ℂ‖ ≤ dmSkew (V t) := fun a b ↦ by
    rw [dmSkew_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V t q.1, V t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hD_nn : 0 ≤ dmDiam (U t) := hp_norm ▸ norm_nonneg _
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hS0 : ∀ a b, dmSkewMat (U t) a b = 0 := fun a b ↦ by
      rw [← norm_eq_zero]
      linarith [hS_le a b, norm_nonneg (dmSkewMat (U t) a b)]
    have hE0 : toFrobEuc (dmSkewMat (U t) p.1 p.2) = 0 := by
      rw [← norm_eq_zero, norm_toFrobEuc, hS0 p.1 p.2, norm_zero]
    rw [hE0, NormedSpace.normTangentPos_zero_left, norm_toFrobEuc, ← hD0]
    have hfull : dumSkewFullRhs H (U t) (V t) κ p.1 p.2 =
        Complex.I • (H p.1 - H p.2) +
          ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
            (⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
              ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) • (1 : Matrix n n ℂ) := by
      simp [dumSkewFullRhs, dumSkewCoupling, hS0]
    rw [hfull]
    have h1 : ‖Complex.I • (H p.1 - H p.2)‖ ≤ dmFreqDiam H := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hH_le
    have h2 : ‖((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
          ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) • (1 : Matrix n n ℂ)‖ ≤
        η * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) := by
      refine (norm_smul_inv_card_sum_le κ hκ _
        (η * dmSkew (V t) * Real.sqrt (Fintype.card n : ℝ)) fun k ↦ ?_).trans_eq (by ring)
      rw [norm_smul, Matrix.frobenius_norm_one]
      exact mul_le_mul_of_nonneg_right (hasym k p.1 p.2 k) (Real.sqrt_nonneg _)
    linarith [norm_add_le (Complex.I • (H p.1 - H p.2))
      (((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
          ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) • (1 : Matrix n n ℂ))]
  · have hSne : toFrobEuc (dmSkewMat (U t) p.1 p.2) ≠ 0 := by
      intro h0
      have h0n := congrArg norm h0
      rw [norm_toFrobEuc, norm_zero] at h0n; linarith
    rw [ODE.normTangentPos_eq_inner_div_norm hSne, norm_toFrobEuc, hp_norm,
      div_le_iff₀ hD_pos, real_inner_toFrobEuc]
    let Sij := dmSkewMat (U t) p.1 p.2
    have hSij_le : ‖Sij‖ ≤ dmDiam (U t) := hS_le p.1 p.2
    have hfree1 : ((Complex.I • (H p.1 - H p.2) * Sijᴴ).trace).re ≤
        dmFreqDiam H * dmDiam (U t) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖((H p.1 - H p.2) * Sijᴴ).trace‖ ≤ ‖H p.1 - H p.2‖ * ‖Sijᴴ‖ := norm_trace_mul_le _ _
        _ = ‖H p.1 - H p.2‖ * ‖Sij‖ := by rw [Matrix.frobenius_norm_conjTranspose]
        _ ≤ dmFreqDiam H * dmDiam (U t) :=
            mul_le_mul hH_le hSij_le (norm_nonneg _) ((norm_nonneg _).trans hH_le)
    have hfree2 : ((Complex.I • (Sij * H p.2 - H p.1 * Sij) * Sijᴴ).trace).re = 0 :=
      re_trace_I_comm_mul_conjTranspose_eq_zero (hUV.1 p.1) (hUV.1 p.2) Sij
    have htr_self : (Sij * Sijᴴ).trace = ((‖Sij‖ ^ 2 : ℝ) : ℂ) := by
      calc (Sij * Sijᴴ).trace = ((Sijᴴ)ᴴ * Sijᴴ).trace := by rw [Matrix.conjTranspose_conjTranspose]
        _ = ⟪Sijᴴ, Sijᴴ⟫_ℂ := (Matrix.frobenius_inner_eq_trace_conjTranspose_mul Sijᴴ Sijᴴ).symm
        _ = ((‖Sijᴴ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        _ = ((‖Sij‖ ^ 2 : ℝ) : ℂ) := by rw [Matrix.frobenius_norm_conjTranspose]
    let term : Fin N → Matrix n n ℂ := fun k ↦
      (Fintype.card m : ℂ) • (dmSkewMat (U t) p.1 k * Sij + Sij * dmSkewMat (U t) k p.2) +
        ((⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
          (⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
          (⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • Sij +
          (⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • (dmSkewMat (U t) p.1 k * Sij)) +
        ((⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
          (⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
          (⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • Sij +
          (⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • (Sij * dmSkewMat (U t) k p.2)) +
        (⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
          ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) • (1 : Matrix n n ℂ)
    have hcoup_split : ((dumSkewCoupling (U t) (V t) κ p.1 p.2 * Sijᴴ).trace).re =
        (-2 * (Fintype.card m : ℝ) * κ) * ‖Sij‖ ^ 2 +
          κ * (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re := by
      rw [dumSkewCoupling, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have hp1 : (((-2 * (Fintype.card m : ℝ) * κ) • Sij * Sijᴴ).trace).re =
          (-2 * (Fintype.card m : ℝ) * κ) * ‖Sij‖ ^ 2 := by
        rw [Matrix.smul_mul, Matrix.trace_smul, htr_self, Complex.smul_re, smul_eq_mul,
          Complex.ofReal_re]
      have hp2 : ((((κ : ℂ) * (N : ℂ)⁻¹) • (∑ k : Fin N, term k) * Sijᴴ).trace).re =
          κ * (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re := by
        have hcoef : (κ : ℂ) * (N : ℂ)⁻¹ = ((κ * (N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoef, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
      exact congrArg₂ (· + ·) hp1 hp2
    have hSV_nn : 0 ≤ dmSkew (V t) := (norm_nonneg _).trans (hc_le 0 0)
    have hk_le : ∀ k : Fin N, (term k * Sijᴴ).trace.re ≤
        (Fintype.card m : ℝ) * dmDiam (U t) ^ 4 + 6 * dmSkew (V t) * dmDiam (U t) ^ 2 +
          2 * dmSkew (V t) * dmDiam (U t) ^ 3 +
          η * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) * dmDiam (U t) := fun k ↦ by
      have hI1 : (((Fintype.card m : ℂ) •
            (dmSkewMat (U t) p.1 k * Sij + Sij * dmSkewMat (U t) k p.2)) * Sijᴴ).trace.re ≤
          (Fintype.card m : ℝ) * dmDiam (U t) ^ 4 := by
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
        have ha : ((dmSkewMat (U t) p.1 k * Sij * Sijᴴ).trace).re =
            (1 / 2 : ℝ) * ‖dmSkewMat (U t) p.1 k * Sij‖ ^ 2 :=
          re_trace_mul_conjTranspose_left_eq _ _ <| by
            rw [dmSkewMat_conjTranspose]; exact dmSkewMat_add_conjTranspose hmemU k p.1
        have hb : ((Sij * dmSkewMat (U t) k p.2 * Sijᴴ).trace).re =
            (1 / 2 : ℝ) * ‖Sij * dmSkewMat (U t) k p.2‖ ^ 2 :=
          re_trace_mul_conjTranspose_right_eq _ _ <| by
            rw [dmSkewMat_conjTranspose]; exact dmSkewMat_add_conjTranspose hmemU k p.2
        have ha_le : ‖dmSkewMat (U t) p.1 k * Sij‖ ^ 2 ≤ dmDiam (U t) ^ 4 := by
          calc ‖dmSkewMat (U t) p.1 k * Sij‖ ^ 2 ≤ (‖dmSkewMat (U t) p.1 k‖ * ‖Sij‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2
            _ ≤ (dmDiam (U t) * dmDiam (U t)) ^ 2 := by gcongr; exact hS_le p.1 k
            _ = dmDiam (U t) ^ 4 := by ring
        have hb_le : ‖Sij * dmSkewMat (U t) k p.2‖ ^ 2 ≤ dmDiam (U t) ^ 4 := by
          calc ‖Sij * dmSkewMat (U t) k p.2‖ ^ 2 ≤ (‖Sij‖ * ‖dmSkewMat (U t) k p.2‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) 2
            _ ≤ (dmDiam (U t) * dmDiam (U t)) ^ 2 := by gcongr; exact hS_le k p.2
            _ = dmDiam (U t) ^ 4 := by ring
        have hcast : (((Fintype.card m : ℂ) * ((dmSkewMat (U t) p.1 k * Sij * Sijᴴ).trace +
            (Sij * dmSkewMat (U t) k p.2 * Sijᴴ).trace)).re) =
            (Fintype.card m : ℝ) * (((dmSkewMat (U t) p.1 k * Sij * Sijᴴ).trace).re +
              ((Sij * dmSkewMat (U t) k p.2 * Sijᴴ).trace).re) := by simp [Complex.add_re]
        rw [hcast, ha, hb]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
      have hterm2 : ∀ (c : ℂ) (X : Matrix n n ℂ),
          ‖c‖ ≤ dmSkew (V t) → ‖X‖ ≤ dmDiam (U t) →
          ((c • X * Sijᴴ).trace).re ≤ dmSkew (V t) * dmDiam (U t) ^ 2 := fun c X hc hX ↦ by
        refine (Complex.re_le_norm _).trans ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        calc ‖c‖ * ‖(X * Sijᴴ).trace‖ ≤ ‖c‖ * (‖X‖ * ‖Sijᴴ‖) :=
              mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
          _ = ‖c‖ * (‖X‖ * ‖Sij‖) := by rw [Matrix.frobenius_norm_conjTranspose]
          _ ≤ dmSkew (V t) * (dmDiam (U t) * dmDiam (U t)) := by gcongr
          _ = dmSkew (V t) * dmDiam (U t) ^ 2 := by ring
      have hterm2_neg : ∀ (c : ℂ) (X : Matrix n n ℂ),
          ‖c‖ ≤ dmSkew (V t) → ‖X‖ ≤ dmDiam (U t) →
          -(c • X * Sijᴴ).trace.re ≤ dmSkew (V t) * dmDiam (U t) ^ 2 := fun c X hc hX ↦ by
        simpa [neg_smul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] using
          hterm2 (-c) X (by rwa [norm_neg]) hX
      have hterm3 : ∀ (c : ℂ) (X Y : Matrix n n ℂ),
          ‖c‖ ≤ dmSkew (V t) → ‖X‖ ≤ dmDiam (U t) → ‖Y‖ ≤ dmDiam (U t) →
          ((c • (X * Y) * Sijᴴ).trace).re ≤ dmSkew (V t) * dmDiam (U t) ^ 3 :=
        fun c X Y hc hX hY ↦ by
          refine (Complex.re_le_norm _).trans ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
          calc ‖c‖ * ‖(X * Y * Sijᴴ).trace‖ ≤ ‖c‖ * (‖X * Y‖ * ‖Sijᴴ‖) :=
                mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
            _ ≤ ‖c‖ * ((‖X‖ * ‖Y‖) * ‖Sij‖) := by
                rw [Matrix.frobenius_norm_conjTranspose]; gcongr
                exact Matrix.frobenius_norm_mul X Y
            _ ≤ dmSkew (V t) * ((dmDiam (U t) * dmDiam (U t)) * dmDiam (U t)) := by gcongr
            _ = dmSkew (V t) * dmDiam (U t) ^ 3 := by ring
      have hc_diff : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ dmSkew (V t) := fun a b ↦ by
        rw [norm_sub_rev]; exact hc_le a b
      have hI2 := re_trace_sub_sub_add_mul
        ((⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2)
        ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k)
        ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • Sij)
        ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • (dmSkewMat (U t) p.1 k * Sij)) Sijᴴ
      have hI3 := re_trace_sub_sub_add_mul
        ((⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k)
        ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2)
        ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • Sij)
        ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • (Sij * dmSkewMat (U t) k p.2)) Sijᴴ
      have hI5 : (((⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
          ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) • (1 : Matrix n n ℂ) * Sijᴴ).trace).re ≤
          η * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) * dmDiam (U t) := by
        refine (Complex.re_le_norm _).trans ?_
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        have htr_Sij : ‖(Sijᴴ).trace‖ ≤ Real.sqrt (Fintype.card n : ℝ) * dmDiam (U t) := by
          refine (traceCLM_norm_le Sijᴴ).trans ?_
          rw [Matrix.frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_left hSij_le (Real.sqrt_nonneg _)
        calc _ ≤ (η * dmSkew (V t)) * (Real.sqrt (Fintype.card n : ℝ) * dmDiam (U t)) :=
              mul_le_mul (hasym k p.1 p.2 k) htr_Sij (norm_nonneg _) (by positivity)
          _ = η * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) * dmDiam (U t) := by ring
      dsimp only [term]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
      linarith [hterm2 _ _ (hc_diff p.1 k) (hS_le k p.2),
        hterm2_neg _ _ (hc_diff k p.1) (hS_le p.1 k), hterm2_neg _ _ (hc_diff k p.1) hSij_le,
        hterm3 _ _ _ (hc_diff k p.1) (hS_le p.1 k) hSij_le,
        hterm2 _ _ (hc_diff k p.2) (hS_le p.1 k), hterm2_neg _ _ (hc_diff p.2 k) (hS_le k p.2),
        hterm2_neg _ _ (hc_diff p.2 k) hSij_le,
        hterm3 _ _ _ (hc_diff p.2 k) hSij_le (hS_le k p.2)]
    have havg : κ * (N : ℝ)⁻¹ * ∑ k : Fin N, (term k * Sijᴴ).trace.re ≤
        κ * ((Fintype.card m : ℝ) * dmDiam (U t) ^ 4 + 6 * dmSkew (V t) * dmDiam (U t) ^ 2 +
          2 * dmSkew (V t) * dmDiam (U t) ^ 3 +
          η * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) * dmDiam (U t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (avg_sum_le_of_forall_le _ _ hk_le) hκ
    change ((dumSkewFullRhs H (U t) (V t) κ p.1 p.2 * Sijᴴ).trace).re ≤ _
    rw [dumSkewFullRhs, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, hfree2, add_zero, hcoup_split]
    have hp_sq : ‖Sij‖ ^ 2 = dmDiam (U t) ^ 2 := by dsimp [Sij]; rw [hp_norm]
    rw [hp_sq]
    have hring : dmFreqDiam H * dmDiam (U t) +
        ((-2 * (Fintype.card m : ℝ) * κ) * dmDiam (U t) ^ 2 +
          κ * ((Fintype.card m : ℝ) * dmDiam (U t) ^ 4 + 6 * dmSkew (V t) * dmDiam (U t) ^ 2 +
            2 * dmSkew (V t) * dmDiam (U t) ^ 3 +
            η * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t) * dmDiam (U t))) =
        (dmFreqDiam H - 2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) +
          (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 3 +
          6 * κ * dmSkew (V t) * dmDiam (U t) +
          2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
          η * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkew (V t)) * dmDiam (U t) := by ring
    linarith

private lemma dumSkewU_hetero_param_bound [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ η : ℝ}
    (hκ : 0 ≤ κ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hasym : ∀ a b c d : Fin N,
      ‖⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ‖ ≤
        η * dmSkew (V t)) :
    ∃ dR : ℝ, HasDerivWithinAt (fun s ↦ dmSkew (U s)) dR (Set.Ici t) t ∧
      dR ≤ 3 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H -
        2 * (Fintype.card m : ℝ) * κ * dmSkew (U t) +
        2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 2 +
        6 * κ * dmSkew (U t) * dmSkew (V t) +
        2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
        η * κ * (Fintype.card n : ℝ) * dmSkew (V t) := by
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  have hd_each : ∀ p : Fin N × Fin N,
      HasDerivWithinAt (fun s ↦ (Fintype.card n : ℂ) - ⟪U s p.1, U s p.2⟫_ℂ)
        ((dumSkewFullRhs H (U t) (V t) κ p.2 p.1).trace) (Set.Ici t) t := fun p ↦ by
    have h1 := hasDerivWithinAt_trace (hasDerivWithinAt_dmSkewMat_hetero hUV p.2 p.1 ht)
    exact h1.congr (fun s _ ↦ (trace_dmSkewMat (U s) p.2 p.1).symm)
      (trace_dmSkewMat (U t) p.2 p.1).symm
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun (p : Fin N × Fin N) s ↦ (Fintype.card n : ℂ) - ⟪U s p.1, U s p.2⟫_ℂ)
    (f' := fun (p : Fin N × Fin N) s ↦ (dumSkewFullRhs H (U s) (V s) κ p.2 p.1).trace)
    hd_each
  refine ⟨dR, hdR, hdR_le _ fun p hp ↦ ?_⟩
  have hS_le : ∀ a b, ‖dmSkewMat (U t) a b‖ ≤ dmDiam (U t) := fun a b ↦ by
    rw [norm_dmSkewMat_eq_norm_sub hmemU a b, dmDiam_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖) (Finset.mem_univ (a, b))
  have hp_le : ∀ a b, ‖(Fintype.card n : ℂ) - ⟪U t a, U t b⟫_ℂ‖ ≤ dmSkew (U t) := fun a b ↦ by
    rw [dmSkew_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card n : ℂ) - ⟪U t q.1, U t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hc_diff : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ dmSkew (V t) := fun a b ↦ by
    rw [norm_sub_rev, dmSkew_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V t q.1, V t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  let hterm : Fin N → ℂ := fun k ↦
    (Fintype.card m : ℂ) * (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1 +
        dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace +
      ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t k⟫_ℂ) -
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t k, U t p.2⟫_ℂ) -
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) +
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) *
          (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace) +
      ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t k, U t p.2⟫_ℂ) -
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t k⟫_ℂ) -
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) +
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) *
          (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace) +
      (⟪V t k, V t p.2⟫_ℂ - ⟪V t p.2, V t k⟫_ℂ +
        ⟪V t p.1, V t k⟫_ℂ - ⟪V t k, V t p.1⟫_ℂ) * (Fintype.card n : ℂ)
  let freeTr : ℂ := Complex.I * (H p.2 - H p.1).trace +
    Complex.I * (dmSkewMat (U t) p.2 p.1 * (H p.1 - H p.2)).trace
  let rem : ℂ := freeTr + ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, hterm k
  have htr_split : (dumSkewFullRhs H (U t) (V t) κ p.2 p.1).trace =
      (-2 * (Fintype.card m : ℝ) * κ) • ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) + rem := by
    have hcomm_tr : (dmSkewMat (U t) p.2 p.1 * H p.1 - H p.2 * dmSkewMat (U t) p.2 p.1).trace =
        (dmSkewMat (U t) p.2 p.1 * (H p.1 - H p.2)).trace := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm (H p.2) (dmSkewMat (U t) p.2 p.1),
        ← Matrix.trace_sub, Matrix.mul_sub]
    simp only [dumSkewFullRhs, dumSkewCoupling, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_one, trace_dmSkewMat, smul_eq_mul,
      hcomm_tr, rem, freeTr, hterm]
    ring
  have hfree_bd : ‖freeTr‖ ≤ 3 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H := by
    have hH21 : ‖H p.2 - H p.1‖ ≤ dmFreqDiam H := by
      rw [dmFreqDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖H q.1 - H q.2‖)
        (Finset.mem_univ (p.2, p.1))
    have hH12 : ‖H p.1 - H p.2‖ ≤ dmFreqDiam H := by rw [norm_sub_rev]; exact hH21
    have hf1 : ‖Complex.I * (H p.2 - H p.1).trace‖ ≤
        Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (traceCLM_norm_le _).trans
        (mul_le_mul_of_nonneg_left hH21 (Real.sqrt_nonneg _))
    have hf2 : ‖Complex.I * (dmSkewMat (U t) p.2 p.1 * (H p.1 - H p.2)).trace‖ ≤
        2 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖(dmSkewMat (U t) p.2 p.1 * (H p.1 - H p.2)).trace‖
          ≤ ‖dmSkewMat (U t) p.2 p.1‖ * ‖H p.1 - H p.2‖ := norm_trace_mul_le _ _
        _ ≤ (2 * Real.sqrt (Fintype.card n : ℝ)) * dmFreqDiam H :=
            mul_le_mul (norm_dmSkewMat_le_two_sqrt_card hmemU p.2 p.1) hH12
              (norm_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H := by ring
    dsimp [freeTr]
    linarith [norm_add_le (Complex.I * (H p.2 - H p.1).trace)
      (Complex.I * (dmSkewMat (U t) p.2 p.1 * (H p.1 - H p.2)).trace)]
  have hD_nn : 0 ≤ dmDiam (U t) := (norm_nonneg _).trans (hS_le 0 0)
  have hSV_nn : 0 ≤ dmSkew (V t) := (norm_nonneg _).trans (hc_diff 0 0)
  have hterm_bd : ∀ k : Fin N, ‖hterm k‖ ≤
      2 * (Fintype.card m : ℝ) * dmDiam (U t) ^ 2 + 6 * dmSkew (U t) * dmSkew (V t) +
        2 * dmSkew (V t) * dmDiam (U t) ^ 2 + η * (Fintype.card n : ℝ) * dmSkew (V t) := fun k ↦ by
    have ha1 : ‖(Fintype.card m : ℂ) * (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1 +
        dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace‖ ≤
        2 * (Fintype.card m : ℝ) * dmDiam (U t) ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, Matrix.trace_add]
      have ht1 : ‖(dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace‖ ≤ dmDiam (U t) ^ 2 :=
        (norm_trace_mul_le _ _).trans
          ((mul_le_mul (hS_le _ _) (hS_le _ _) (norm_nonneg _) hD_nn).trans_eq (by ring))
      have ht2 : ‖(dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace‖ ≤ dmDiam (U t) ^ 2 :=
        (norm_trace_mul_le _ _).trans
          ((mul_le_mul (hS_le _ _) (hS_le _ _) (norm_nonneg _) hD_nn).trans_eq (by ring))
      have hsum := (norm_add_le (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace
        (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace).trans (add_le_add ht1 ht2)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
    have hcp : ∀ (c q : ℂ), ‖c‖ ≤ dmSkew (V t) → ‖q‖ ≤ dmSkew (U t) →
        ‖c * q‖ ≤ dmSkew (U t) * dmSkew (V t) := fun c q hc hq ↦ by
      rw [norm_mul]; exact (mul_le_mul hc hq (norm_nonneg _) hSV_nn).trans_eq (mul_comm _ _)
    have hcs : ∀ (c : ℂ) (X Y : Matrix n n ℂ),
        ‖c‖ ≤ dmSkew (V t) → ‖X‖ ≤ dmDiam (U t) → ‖Y‖ ≤ dmDiam (U t) →
        ‖c * (X * Y).trace‖ ≤ dmSkew (V t) * dmDiam (U t) ^ 2 := fun c X Y hc hX hY ↦ by
      rw [norm_mul]
      calc ‖c‖ * ‖(X * Y).trace‖ ≤ ‖c‖ * (‖X‖ * ‖Y‖) :=
            mul_le_mul_of_nonneg_left (norm_trace_mul_le _ _) (norm_nonneg c)
        _ ≤ dmSkew (V t) * (dmDiam (U t) * dmDiam (U t)) := by gcongr
        _ = dmSkew (V t) * dmDiam (U t) ^ 2 := by ring
    have ha2 : ‖(⟪V t p.2, V t k⟫_ℂ - Fintype.card m) *
          ((Fintype.card n : ℂ) - ⟪U t p.1, U t k⟫_ℂ) -
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t k, U t p.2⟫_ℂ) -
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) +
        (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) *
          (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace‖ ≤
        3 * dmSkew (U t) * dmSkew (V t) + dmSkew (V t) * dmDiam (U t) ^ 2 := by
      refine (norm_sub_sub_add_le _ _ _ _).trans ?_
      linarith [hcp _ _ (hc_diff p.2 k) (hp_le p.1 k), hcp _ _ (hc_diff k p.2) (hp_le k p.2),
        hcp _ _ (hc_diff k p.2) (hp_le p.1 p.2),
        hcs _ _ _ (hc_diff k p.2) (hS_le p.2 k) (hS_le p.2 p.1)]
    have ha3 : ‖(⟪V t k, V t p.1⟫_ℂ - Fintype.card m) *
          ((Fintype.card n : ℂ) - ⟪U t k, U t p.2⟫_ℂ) -
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t k⟫_ℂ) -
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) * ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) +
        (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) *
          (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace‖ ≤
        3 * dmSkew (U t) * dmSkew (V t) + dmSkew (V t) * dmDiam (U t) ^ 2 := by
      refine (norm_sub_sub_add_le _ _ _ _).trans ?_
      linarith [hcp _ _ (hc_diff k p.1) (hp_le k p.2), hcp _ _ (hc_diff p.1 k) (hp_le p.1 k),
        hcp _ _ (hc_diff p.1 k) (hp_le p.1 p.2),
        hcs _ _ _ (hc_diff p.1 k) (hS_le p.2 p.1) (hS_le k p.1)]
    have ha4 : ‖(⟪V t k, V t p.2⟫_ℂ - ⟪V t p.2, V t k⟫_ℂ +
        ⟪V t p.1, V t k⟫_ℂ - ⟪V t k, V t p.1⟫_ℂ) * (Fintype.card n : ℂ)‖ ≤
        η * (Fintype.card n : ℝ) * dmSkew (V t) := by
      rw [norm_mul, Complex.norm_natCast]
      nlinarith [hasym k p.2 p.1 k, Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    dsimp only [hterm]
    refine (norm_add4_le _ _ _ _).trans ?_
    linarith
  have hcoup_bd := norm_smul_inv_card_sum_le κ hκ hterm _ hterm_bd
  have hrem_bd : ‖rem‖ ≤ 3 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H +
      2 * (Fintype.card m : ℝ) * κ * dmDiam (U t) ^ 2 +
      6 * κ * dmSkew (U t) * dmSkew (V t) +
      2 * κ * dmSkew (V t) * dmDiam (U t) ^ 2 +
      η * κ * (Fintype.card n : ℝ) * dmSkew (V t) := by
    calc ‖rem‖ ≤ ‖freeTr‖ + ‖((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, hterm k‖ :=
          norm_add_le freeTr (((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, hterm k)
      _ ≤ _ := by linarith
  rw [htr_split]
  have htan := normTangentPos_add_smul_self_le (-2 * (Fintype.card m : ℝ) * κ)
    ((Fintype.card n : ℂ) - ⟪U t p.1, U t p.2⟫_ℂ) rem
  rw [← hp, ← dmSkew_def] at htan
  linarith

private lemma four_asym_le_dmSkew [NeZero N] {α : Type*} [Fintype α]
    (W : Fin N → Matrix α α ℂ) (a b c d : Fin N) :
    ‖⟪W a, W b⟫_ℂ - ⟪W b, W a⟫_ℂ + ⟪W c, W d⟫_ℂ - ⟪W d, W c⟫_ℂ‖ ≤ 4 * dmSkew W := by
  have hsplit : ⟪W a, W b⟫_ℂ - ⟪W b, W a⟫_ℂ + ⟪W c, W d⟫_ℂ - ⟪W d, W c⟫_ℂ =
      ((Fintype.card α : ℂ) - ⟪W b, W a⟫_ℂ) - ((Fintype.card α : ℂ) - ⟪W a, W b⟫_ℂ) -
        ((Fintype.card α : ℂ) - ⟪W c, W d⟫_ℂ) + ((Fintype.card α : ℂ) - ⟪W d, W c⟫_ℂ) := by ring
  have hbd : ∀ x y, ‖(Fintype.card α : ℂ) - ⟪W x, W y⟫_ℂ‖ ≤ dmSkew W := fun x y ↦ by
    rw [dmSkew_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖(Fintype.card α : ℂ) - ⟪W q.1, W q.2⟫_ℂ‖)
      (Finset.mem_univ (x, y))
  rw [hsplit]
  linarith [norm_sub_sub_add_le ((Fintype.card α : ℂ) - ⟪W b, W a⟫_ℂ)
    ((Fintype.card α : ℂ) - ⟪W a, W b⟫_ℂ) ((Fintype.card α : ℂ) - ⟪W c, W d⟫_ℂ)
    ((Fintype.card α : ℂ) - ⟪W d, W c⟫_ℂ), hbd b a, hbd a b, hbd c d, hbd d c]

private lemma hetero_total_poly_bound_slack {κ η mr nr DU DV SU SV : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hmr : 0 ≤ mr) (hmn : mr ≤ nr)
    (hDU : 0 ≤ DU) (hDV : 0 ≤ DV) (hSU : 0 ≤ SU) (hSV : 0 ≤ SV) :
    let L := DU + DV + SU + SV
    (-2 * mr * κ * DU + mr * κ * DU ^ 3 + 6 * κ * SV * DU + 2 * κ * SV * DU ^ 2 +
      η * κ * Real.sqrt nr * SV) +
    (-2 * nr * κ * DV + nr * κ * DV ^ 3 + 6 * κ * SU * DV + 2 * κ * SU * DV ^ 2 +
      η * κ * Real.sqrt mr * SU) +
    (-2 * mr * κ * SU + 2 * mr * κ * DU ^ 2 + 6 * κ * SU * SV + 2 * κ * SV * DU ^ 2 +
      η * κ * nr * SV) +
    (-2 * nr * κ * SV + 2 * nr * κ * DV ^ 2 + 6 * κ * SU * SV + 2 * κ * SU * DV ^ 2 +
      η * κ * mr * SU) + 2 * κ * nr * (SU + SV) ^ 2 ≤
    (-2 * κ * mr + η * κ * (nr + Real.sqrt nr)) * L +
      κ * (4 * nr + 9) * L ^ 2 + κ * (2 * nr + 8 / 3) * L ^ 3 := by
  intro L
  have hnr : 0 ≤ nr := hmr.trans hmn
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  have hsqrt_mn : Real.sqrt mr ≤ Real.sqrt nr := Real.sqrt_le_sqrt hmn
  have hI31 : DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2 + 2 * (SU + SV) ^ 2 ≤
      L ^ 3 + 2 * L ^ 2 := by
    have hL_ge : DU + DV ≤ L := by dsimp [L]; linarith
    have h1 : DU ^ 3 + DV ^ 3 ≤ (DU + DV) ^ 3 := by
      have hcross : 0 ≤ 3 * DU * DV * (DU + DV) := by positivity
      have hid : (DU + DV) ^ 3 = DU ^ 3 + DV ^ 3 + 3 * DU * DV * (DU + DV) := by ring
      linarith
    have h2 : (DU + DV) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) hL_ge 3
    have hid_sq : L ^ 2 = DU ^ 2 + DV ^ 2 + (SU + SV) ^ 2 +
        2 * DU * DV + 2 * (DU + DV) * (SU + SV) := by dsimp [L]; ring
    have hcross_sq : 0 ≤ 2 * DU * DV + 2 * (DU + DV) * (SU + SV) := by positivity
    linarith
  have hI32 : DU * SV + DV * SU + 2 * SU * SV ≤ (3 / 2 : ℝ) * L ^ 2 := by
    have hid : 2 * (DU * SV + DV * SU + 2 * SU * SV) =
        (DU ^ 2 + DV ^ 2 + 3 * SU ^ 2 + 3 * SV ^ 2) -
          ((DU - SV) ^ 2 + (DV - SU) ^ 2 + 2 * (SU - SV) ^ 2) := by ring
    have hsq4 : DU ^ 2 + DV ^ 2 + SU ^ 2 + SV ^ 2 ≤ L ^ 2 := by
      have h1 : 0 ≤ DU * DV + DU * SU + DU * SV + DV * SU + DV * SV + SU * SV := by positivity
      have hid2 : L ^ 2 = DU ^ 2 + DV ^ 2 + SU ^ 2 + SV ^ 2 +
          2 * (DU * DV + DU * SU + DU * SV + DV * SU + DV * SV + SU * SV) := by dsimp [L]; ring
      linarith
    linarith [sq_nonneg (DU - SV), sq_nonneg (DV - SU), sq_nonneg (SU - SV),
      sq_nonneg DU, sq_nonneg DV]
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
      η * κ * Real.sqrt nr * SV + η * κ * Real.sqrt mr * SU +
      η * κ * nr * SV + η * κ * mr * SU ≤
      (-2 * κ * mr + η * κ * (nr + Real.sqrt nr)) * L := by
    have hm1 : mr * (κ * DV) ≤ nr * (κ * DV) := mul_le_mul_of_nonneg_right hmn (by positivity)
    have hm2 : mr * (κ * SV) ≤ nr * (κ * SV) := mul_le_mul_of_nonneg_right hmn (by positivity)
    have hs1 : Real.sqrt mr * (η * κ * SU) ≤ Real.sqrt nr * (η * κ * SU) :=
      mul_le_mul_of_nonneg_right hsqrt_mn (by positivity)
    have hs2 : mr * (η * κ * SU) ≤ nr * (η * κ * SU) :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    have hnn : 0 ≤ η * κ * (nr + Real.sqrt nr) * (DU + DV) := by positivity
    dsimp [L]; linarith
  have hcub : mr * (κ * (DU ^ 3 + 2 * DU ^ 2)) ≤ nr * (κ * (DU ^ 3 + 2 * DU ^ 2)) :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have hinner : nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) + 2 * nr * (SU + SV) ^ 2 +
      6 * (DU * SV + DV * SU + 2 * SU * SV) + 4 * (DU ^ 2 * SV + DV ^ 2 * SU) ≤
      (4 * nr + 9) * L ^ 2 + (2 * nr + 8 / 3) * L ^ 3 := by
    have hnr_mul := mul_le_mul_of_nonneg_left hI31 hnr
    have h1 : 0 ≤ nr * L ^ 3 := mul_nonneg hnr (pow_nonneg hL_nn 3)
    have h2 : 0 ≤ nr * L ^ 2 := mul_nonneg hnr (pow_nonneg hL_nn 2)
    linarith
  have hpoly : κ * (nr * (DU ^ 3 + 2 * DU ^ 2 + DV ^ 3 + 2 * DV ^ 2) + 2 * nr * (SU + SV) ^ 2 +
      6 * (DU * SV + DV * SU + 2 * SU * SV) + 4 * (DU ^ 2 * SV + DV ^ 2 * SU)) ≤
      κ * (4 * nr + 9) * L ^ 2 + κ * (2 * nr + 8 / 3) * L ^ 3 := by
    calc κ * _ ≤ κ * ((4 * nr + 9) * L ^ 2 + (2 * nr + 8 / 3) * L ^ 3) :=
          mul_le_mul_of_nonneg_left hinner hκ
      _ = _ := by ring
  linarith

private lemma hetero_total_poly_bound {κ η mr nr DU DV SU SV : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hmr : 0 ≤ mr) (hmn : mr ≤ nr)
    (hDU : 0 ≤ DU) (hDV : 0 ≤ DV) (hSU : 0 ≤ SU) (hSV : 0 ≤ SV) :
    let L := DU + DV + SU + SV
    (-2 * mr * κ * DU + mr * κ * DU ^ 3 + 6 * κ * SV * DU + 2 * κ * SV * DU ^ 2 +
      η * κ * Real.sqrt nr * SV) +
    (-2 * nr * κ * DV + nr * κ * DV ^ 3 + 6 * κ * SU * DV + 2 * κ * SU * DV ^ 2 +
      η * κ * Real.sqrt mr * SU) +
    (-2 * mr * κ * SU + 2 * mr * κ * DU ^ 2 + 6 * κ * SU * SV + 2 * κ * SV * DU ^ 2 +
      η * κ * nr * SV) +
    (-2 * nr * κ * SV + 2 * nr * κ * DV ^ 2 + 6 * κ * SU * SV + 2 * κ * SU * DV ^ 2 +
      η * κ * mr * SU) ≤
    (-2 * κ * mr + η * κ * (nr + Real.sqrt nr)) * L +
      κ * (4 * nr + 9) * L ^ 2 + κ * (2 * nr + 8 / 3) * L ^ 3 := by
  have hs := hetero_total_poly_bound_slack hκ hη hmr hmn hDU hDV hSU hSV
  have hnr : 0 ≤ nr := hmr.trans hmn
  have hslack_nn : 0 ≤ 2 * κ * nr * (SU + SV) ^ 2 := by positivity
  linarith

/-- Repaired `Eq. (4.14)`: right-hand derivative bound for `L(t) = dmTotalAgg (U t) (V t)`
along heterogeneous DUM solutions (`0 ≤ κ`, `|m| ≤ |n|`, `D_F(G) ≤ D_F(H)`). -/
theorem repaired_hetero_dmTotalAgg_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n) (hFG : dmFreqDiam G ≤ dmFreqDiam H)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dmFreqDiam H +
        (-2 * κ * (Fintype.card m : ℝ) +
          4 * κ * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ))) *
          dmTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dmTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dmTotalAgg (U t) (V t) ^ 3 := by
  obtain ⟨dDU, hdDU, hDU_le⟩ := dumDiamU_hetero_param_bound hκ (by norm_num : (0 : ℝ) ≤ 4)
    hUV ht (four_asym_le_dmSkew (V t))
  obtain ⟨dDV, hdDV, hDV_le⟩ := dumDiamU_hetero_param_bound hκ (by norm_num : (0 : ℝ) ≤ 4)
    (isDUMSol_swap hUV) ht (four_asym_le_dmSkew (U t))
  obtain ⟨dSU, hdSU, hSU_le⟩ := dumSkewU_hetero_param_bound hκ
    hUV ht (four_asym_le_dmSkew (V t))
  obtain ⟨dSV, hdSV, hSV_le⟩ := dumSkewU_hetero_param_bound hκ
    (isDUMSol_swap hUV) ht (four_asym_le_dmSkew (U t))
  refine ⟨dDU + dDV + dSU + dSV,
    (((hdDU.add hdDV).add hdSU).add hdSV).congr (fun s _ ↦ (dmTotalAgg_def (U s) (V s)).symm)
      (dmTotalAgg_def (U t) (V t)).symm, ?_⟩
  have hDU_nn : 0 ≤ dmDiam (U t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hDV_nn : 0 ≤ dmDiam (V t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSU_nn : 0 ≤ dmSkew (U t) := by
    rw [dmSkew_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSV_nn : 0 ≤ dmSkew (V t) := by
    rw [dmSkew_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hDH_nn : 0 ≤ dmFreqDiam H := by
    rw [dmFreqDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hsqrt_le : Real.sqrt (Fintype.card m : ℝ) ≤ Real.sqrt (Fintype.card n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)
  have hfreq : dmFreqDiam H + dmFreqDiam G +
      3 * Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H +
      3 * Real.sqrt (Fintype.card m : ℝ) * dmFreqDiam G ≤
      2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dmFreqDiam H := by
    have hDG_nn : 0 ≤ dmFreqDiam G := by
      rw [dmFreqDiam_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
    have hmul : Real.sqrt (Fintype.card m : ℝ) * dmFreqDiam G ≤
        Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H :=
      mul_le_mul hsqrt_le hFG hDG_nn (Real.sqrt_nonneg _)
    linarith
  have hpoly := hetero_total_poly_bound hκ (by norm_num : (0 : ℝ) ≤ 4)
    (Nat.cast_nonneg (Fintype.card m)) (Nat.cast_le.mpr hmn) hDU_nn hDV_nn hSU_nn hSV_nn
  rw [dmTotalAgg_def]
  linarith

/-- Symmetric-inner-product specialization of `repaired_hetero_dmTotalAgg_hasDerivWithinAt`
retaining the quadratic slack `-2 κ |n| (S(U) + S(V))^2`. -/
theorem symm_hetero_dmTotalAgg_hasDerivWithinAt_slack [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n) (hFG : dmFreqDiam G ≤ dmFreqDiam H)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hUsym : ∀ a b, ⟪U t a, U t b⟫_ℂ = ⟪U t b, U t a⟫_ℂ)
    (hVsym : ∀ a b, ⟪V t a, V t b⟫_ℂ = ⟪V t b, V t a⟫_ℂ) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dmFreqDiam H -
        2 * κ * (Fintype.card m : ℝ) * dmTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dmTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dmTotalAgg (U t) (V t) ^ 3 -
        2 * κ * (Fintype.card n : ℝ) * (dmSkew (U t) + dmSkew (V t)) ^ 2 := by
  have hasymU : ∀ a b c d : Fin N,
      ‖⟪U t a, U t b⟫_ℂ - ⟪U t b, U t a⟫_ℂ + ⟪U t c, U t d⟫_ℂ - ⟪U t d, U t c⟫_ℂ‖ ≤
        0 * dmSkew (U t) := fun a b c d ↦ by simp [hUsym a b, hUsym c d]
  have hasymV : ∀ a b c d : Fin N,
      ‖⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ‖ ≤
        0 * dmSkew (V t) := fun a b c d ↦ by simp [hVsym a b, hVsym c d]
  obtain ⟨dDU, hdDU, hDU_le⟩ := dumDiamU_hetero_param_bound hκ le_rfl hUV ht hasymV
  obtain ⟨dDV, hdDV, hDV_le⟩ := dumDiamU_hetero_param_bound hκ le_rfl (isDUMSol_swap hUV) ht hasymU
  obtain ⟨dSU, hdSU, hSU_le⟩ := dumSkewU_hetero_param_bound hκ hUV ht hasymV
  obtain ⟨dSV, hdSV, hSV_le⟩ := dumSkewU_hetero_param_bound hκ (isDUMSol_swap hUV) ht hasymU
  refine ⟨dDU + dDV + dSU + dSV,
    (((hdDU.add hdDV).add hdSU).add hdSV).congr (fun s _ ↦ (dmTotalAgg_def (U s) (V s)).symm)
      (dmTotalAgg_def (U t) (V t)).symm, ?_⟩
  have hDU_nn : 0 ≤ dmDiam (U t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hDV_nn : 0 ≤ dmDiam (V t) := by
    rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSU_nn : 0 ≤ dmSkew (U t) := by
    rw [dmSkew_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hSV_nn : 0 ≤ dmSkew (V t) := by
    rw [dmSkew_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hDG_nn : 0 ≤ dmFreqDiam G := by
    rw [dmFreqDiam_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
  have hmul : Real.sqrt (Fintype.card m : ℝ) * dmFreqDiam G ≤
      Real.sqrt (Fintype.card n : ℝ) * dmFreqDiam H :=
    mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn)) hFG hDG_nn (Real.sqrt_nonneg _)
  have hpoly := hetero_total_poly_bound_slack hκ le_rfl
    (Nat.cast_nonneg (Fintype.card m)) (Nat.cast_le.mpr hmn) hDU_nn hDV_nn hSU_nn hSV_nn
  rw [dmTotalAgg_def]
  linarith

/-- Symmetric-inner-product specialization of `repaired_hetero_dmTotalAgg_hasDerivWithinAt`
(eliminating `4κ(|n| + √|n|)` when `⟪U t a, U t b⟫_ℂ` and `⟪V t a, V t b⟫_ℂ` are symmetric, as on
real orthogonal ensembles). -/
theorem symm_hetero_dmTotalAgg_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n) (hFG : dmFreqDiam G ≤ dmFreqDiam H)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hUsym : ∀ a b, ⟪U t a, U t b⟫_ℂ = ⟪U t b, U t a⟫_ℂ)
    (hVsym : ∀ a b, ⟪V t a, V t b⟫_ℂ = ⟪V t b, V t a⟫_ℂ) :
    ∃ dL : ℝ, HasDerivWithinAt (fun s ↦ dmTotalAgg (U s) (V s)) dL (Set.Ici t) t ∧
      dL ≤ 2 * (1 + 3 * Real.sqrt (Fintype.card n : ℝ)) * dmFreqDiam H -
        2 * κ * (Fintype.card m : ℝ) * dmTotalAgg (U t) (V t) +
        κ * (4 * (Fintype.card n : ℝ) + 9) * dmTotalAgg (U t) (V t) ^ 2 +
        κ * (2 * (Fintype.card n : ℝ) + 8 / 3) * dmTotalAgg (U t) (V t) ^ 3 := by
  obtain ⟨dL, hdL, hle⟩ :=
    symm_hetero_dmTotalAgg_hasDerivWithinAt_slack hκ hmn hFG hUV ht hUsym hVsym
  have hslack_nn : 0 ≤ 2 * κ * (Fintype.card n : ℝ) * (dmSkew (U t) + dmSkew (V t)) ^ 2 := by
    positivity
  exact ⟨dL, hdL, by linarith⟩

end HeterogeneousEstimates

end Papers.arxiv_2103_17029
