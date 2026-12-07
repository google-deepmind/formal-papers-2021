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
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.UnitaryAggDefs
public import Papers.arxiv_2103_17029.UnitaryHeteroEstimates

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.NormedSpace.Smoothness
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Two-Solution Relative DUM Inequalities, Velocity Bounds & Phase-Locked Ansatz (`arXiv:2103.17029`)

Formalization of Appendix B and Section 4.2 two-solution relative functional differential
inequalities (Repaired `Lemma B.1`, Repaired `Lemma B.2`, Repaired `Lemma 4.2`, plus the
symmetric-inner-product specialization for DSOM), normalized velocity synchronization bounds
(`Eq. (4.22)`), and the rotating-frame Lohe phase-locked state characterization (repaired
Remark 4.3).

## Main declarations

- `repaired_lemmaB_1_dmDiff_hasDerivWithinAt`, `repaired_lemmaB_2_dmSkewDiff_hasDerivWithinAt`
- `repaired_lemma4_2_dmRelAgg_hasDerivWithinAt`, `symm_dmRelAgg_hasDerivWithinAt`
- `dumNormVelU`, `dumNormVelV`, `norm_dumRhs_mul_conjTranspose_sub_le`, `norm_dumNormVel_sub_le`
- `IsLohePhaseLockedAnsatz`, `isDUMSol_rotatingFrame_iff_phaseLocked`

## Source correspondence

- Repaired `Lemma B.1` (`ll. 1561–1571`): `repaired_lemmaB_1_dmDiff_hasDerivWithinAt`.
- Repaired `Lemma B.2` (`ll. 1662–1672`): `repaired_lemmaB_2_dmSkewDiff_hasDerivWithinAt`.
- Repaired `Lemma 4.2` (`ll. 866–875`): `repaired_lemma4_2_dmRelAgg_hasDerivWithinAt`.
- `Eq. (4.22)` (`ll. 1014–1033`): `norm_dumNormVel_sub_le`.
- Repaired Remark 4.3 (`ll. 1103–1115`): `isDUMSol_rotatingFrame_iff_phaseLocked`.

## Formalization notes

1. `Lemma B.1` (`Eq. (B.1)`) omits `κ` on the last three terms and writes `L` in place of
   `M = max(L, L̃)` (counterexample in `ErrataEstimates.lean`).
2. `Lemma B.2` (`Eq. (B.4)`) omits `m` and `κ` on `4 L d`, writes `D(H)` instead of `D(G)` in
   the `V`-equation, writes `√n` instead of `n = tr(I_n)`, uses `‖·‖_∞` instead of Frobenius
   diameter `D_F`, and writes `L` instead of `M = max(L, L̃)`
   (counterexample in `ErrataEstimates.lean`).
3. `Lemma 4.2` (`Eq. (4.12)`) inherits the `√n` vs `n`, `4n + 22` vs `8n + 18`, `‖·‖_∞` vs `D_F`,
   and `L` vs `M = max(L, L̃)` discrepancies (counterexample in `ErrataEstimates.lean`).
4. `Remark 4.3` prints `V_j^∞` / `U_j^∞` in place of `V_i^∞` / `U_i^∞` and swaps the
   inner-product order under `i` multiplication (counterexample in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

section RelativeEstimates

private lemma norm_sub_sub_add_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  by linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_mul_sub_mul_le {α : Type*} [Fintype α] (A B C D : Matrix α α ℂ) :
    ‖A * B - C * D‖ ≤ ‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖ := by
  have hid : A * B - C * D = A * (B - D) + (A - C) * D := by noncomm_ring
  rw [hid]
  exact (norm_add_le _ _).trans
    (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))

private lemma norm_trace_mul_sub_mul_le {α : Type*} [Fintype α] (A B C D : Matrix α α ℂ) :
    ‖(A * B - C * D).trace‖ ≤ ‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖ := by
  have hid : A * B - C * D = A * (B - D) + (A - C) * D := by noncomm_ring
  rw [hid, Matrix.trace_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_trace_mul_le _ _) (norm_trace_mul_le _ _))

private lemma norm_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : ℂ) (x y : E) : ‖a • x - b • y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖ := by
  have hid : a • x - b • y = a • (x - y) + (a - b) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]

variable {N : ℕ} {n m : Type u} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma dmDiam_nonneg' [NeZero N] {α : Type*} [Fintype α] (W : Fin N → Matrix α α ℂ) :
    0 ≤ dmDiam W := by
  rw [dmDiam_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)

private lemma dmSkew_nonneg' [NeZero N] {α : Type*} [Fintype α] (W : Fin N → Matrix α α ℂ) :
    0 ≤ dmSkew W := by
  rw [dmSkew_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)

private lemma dmTotalAgg_nonneg' [NeZero N] {α β : Type u} [Fintype α] [Fintype β]
    (U : Fin N → Matrix α α ℂ) (V : Fin N → Matrix β β ℂ) : 0 ≤ dmTotalAgg U V := by
  rw [dmTotalAgg_def]
  linarith [dmDiam_nonneg' U, dmDiam_nonneg' V, dmSkew_nonneg' U, dmSkew_nonneg' V]

private lemma dmDiam_le_dmTotalAgg' [NeZero N] {α β : Type u} [Fintype α] [Fintype β]
    (U : Fin N → Matrix α α ℂ) (V : Fin N → Matrix β β ℂ) : dmDiam U ≤ dmTotalAgg U V := by
  rw [dmTotalAgg_def]
  linarith [dmDiam_nonneg' V, dmSkew_nonneg' U, dmSkew_nonneg' V]

private lemma dmSkew_le_dmTotalAgg' [NeZero N] {α β : Type u} [Fintype α] [Fintype β]
    (U : Fin N → Matrix α α ℂ) (V : Fin N → Matrix β β ℂ) : dmSkew V ≤ dmTotalAgg U V := by
  rw [dmTotalAgg_def]
  linarith [dmDiam_nonneg' U, dmDiam_nonneg' V, dmSkew_nonneg' U]

private lemma dmSkew_fst_le_dmTotalAgg' [NeZero N] {α β : Type u} [Fintype α] [Fintype β]
    (U : Fin N → Matrix α α ℂ) (V : Fin N → Matrix β β ℂ) : dmSkew U ≤ dmTotalAgg U V := by
  rw [dmTotalAgg_def]
  linarith [dmDiam_nonneg' U, dmDiam_nonneg' V, dmSkew_nonneg' V]

private lemma dmDiff_nonneg' [NeZero N] {α : Type*} [Fintype α]
    (U Utilde : Fin N → Matrix α α ℂ) : 0 ≤ dmDiff U Utilde := by
  rw [dmDiff_def]; exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)

private lemma dmSkewDiff_nonneg' [NeZero N] {α : Type*} [Fintype α]
    (U Utilde : Fin N → Matrix α α ℂ) : 0 ≤ dmSkewDiff U Utilde := by
  rw [dmSkewDiff_def]
  exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)

private lemma dmFreqDiam_nonneg' [NeZero N] {α : Type*} [Fintype α] (H : Fin N → Matrix α α ℂ) :
    0 ≤ dmFreqDiam H := by
  rw [dmFreqDiam_def]
  exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)

private lemma dmDiffU_param_bound [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ η : ℝ}
    (hκ : 0 ≤ κ)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hasym : ∀ a b c d : Fin N,
      ‖(⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ) -
        (⟪Vtilde t a, Vtilde t b⟫_ℂ - ⟪Vtilde t b, Vtilde t a⟫_ℂ +
          ⟪Vtilde t c, Vtilde t d⟫_ℂ - ⟪Vtilde t d, Vtilde t c⟫_ℂ)‖ ≤
        η * dmSkewDiff (V t) (Vtilde t)) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    ∃ ddU : ℝ, HasDerivWithinAt (fun s ↦ dmDiff (U s) (Utilde s)) ddU (Set.Ici t) t ∧
      ddU ≤ -2 * (Fintype.card m : ℝ) * κ * dmDiff (U t) (Utilde t) +
        4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
        6 * κ * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        2 * κ * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        η * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := by
  intro M
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  have hmemUt : ∀ a, Utilde t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUVt ht a).1
  let Δ : Fin N × Fin N → ℝ → Matrix n n ℂ := fun p s ↦
    dmSkewMat (U s) p.1 p.2 - dmSkewMat (Utilde s) p.1 p.2
  let Δ' : Fin N × Fin N → ℝ → Matrix n n ℂ := fun p s ↦
    dumSkewFullRhs H (U s) (V s) κ p.1 p.2 - dumSkewFullRhs H (Utilde s) (Vtilde s) κ p.1 p.2
  have hd_each : ∀ p : Fin N × Fin N,
      HasDerivWithinAt (fun s ↦ toFrobEuc (Δ p s)) (toFrobEuc (Δ' p t)) (Set.Ici t) t :=
    fun p ↦ by
      have hd := (hasDerivWithinAt_dmSkewMat_hetero hUV p.1 p.2 ht).sub
        (hasDerivWithinAt_dmSkewMat_hetero hUVt p.1 p.2 ht)
      exact (hasDerivWithinAt_toFrobEuc hd).congr_deriv rfl
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun p s ↦ toFrobEuc (Δ p s)) (f' := fun p s ↦ toFrobEuc (Δ' p s)) hd_each
  have hcongr : ∀ s ∈ Set.Ici t,
      dmDiff (U s) (Utilde s) = Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ‖toFrobEuc (Δ p s)‖ := fun s _ ↦ by
    rw [dmDiff_def]; congr 1; ext p
    rw [norm_toFrobEuc]; dsimp [Δ]
    rw [dmSkewMat_def, dmSkewMat_def, sub_sub_sub_cancel_left, norm_sub_rev]
  refine ⟨dR, hdR.congr hcongr (hcongr t le_rfl), hdR_le _ fun p hp ↦ ?_⟩
  have hΔ_le : ∀ a b, ‖Δ (a, b) t‖ ≤ dmDiff (U t) (Utilde t) := fun a b ↦ by
    dsimp [Δ]; rw [dmSkewMat_def, dmSkewMat_def, sub_sub_sub_cancel_left, norm_sub_rev, dmDiff_def]
    exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ ‖U t q.1 * (U t q.2)ᴴ - Utilde t q.1 * (Utilde t q.2)ᴴ‖)
      (Finset.mem_univ (a, b))
  have hc_diff_le : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - ⟪Vtilde t a, Vtilde t b⟫_ℂ‖ ≤
      dmSkewDiff (V t) (Vtilde t) := fun a b ↦ by
    rw [dmSkewDiff_def]
    exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ ‖⟪V t q.1, V t q.2⟫_ℂ - ⟪Vtilde t q.1, Vtilde t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hDU_M : ∀ a b, ‖dmSkewMat (U t) a b‖ ≤ M := fun a b ↦ by
    have h1 : ‖dmSkewMat (U t) a b‖ ≤ dmDiam (U t) := by
      rw [norm_dmSkewMat_eq_norm_sub hmemU a b, dmDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖) (Finset.mem_univ (a, b))
    exact h1.trans ((dmDiam_le_dmTotalAgg' (U t) (V t)).trans (le_max_left _ _))
  have hDUt_M : ∀ a b, ‖dmSkewMat (Utilde t) a b‖ ≤ M := fun a b ↦ by
    have h1 : ‖dmSkewMat (Utilde t) a b‖ ≤ dmDiam (Utilde t) := by
      rw [norm_dmSkewMat_eq_norm_sub hmemUt a b, dmDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖Utilde t q.1 - Utilde t q.2‖)
        (Finset.mem_univ (a, b))
    exact h1.trans ((dmDiam_le_dmTotalAgg' (Utilde t) (Vtilde t)).trans (le_max_right _ _))
  have hSV_M : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ M := fun a b ↦ by
    have h1 : ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ dmSkew (V t) := by
      rw [norm_sub_rev, dmSkew_def]
      exact Finset.le_sup'
        (fun q : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V t q.1, V t q.2⟫_ℂ‖)
        (Finset.mem_univ (a, b))
    exact h1.trans ((dmSkew_le_dmTotalAgg' (U t) (V t)).trans (le_max_left _ _))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hDU_M 0 0)
  have hd_nn : 0 ≤ dmDiff (U t) (Utilde t) := (norm_nonneg _).trans (hΔ_le 0 0)
  have hSdiff_nn : 0 ≤ dmSkewDiff (V t) (Vtilde t) := (norm_nonneg _).trans (hc_diff_le 0 0)
  let kTerm : Fin N → Matrix n n ℂ := fun k ↦
    ((Fintype.card m : ℂ) • (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2 +
        dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2) -
      (Fintype.card m : ℂ) • (dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2 +
        dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2)) +
    (((⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
        (⟪Vtilde t p.1, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.2) -
      ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
        (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 k) -
      ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 p.2 -
        (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 p.2) +
      ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) •
          (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2) -
        (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) •
          (dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2))) +
    (((⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
        (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 k) -
      ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
        (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.2) -
      ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 p.2 -
        (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 p.2) +
      ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) •
          (dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2) -
        (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) •
          (dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2))) +
    ((⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
        ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) -
      (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - ⟪Vtilde t p.1, Vtilde t k⟫_ℂ +
        ⟪Vtilde t p.2, Vtilde t k⟫_ℂ - ⟪Vtilde t k, Vtilde t p.2⟫_ℂ)) • (1 : Matrix n n ℂ)
  have hΔ'_eq : Δ' p t = Complex.I • (Δ p t * H p.2 - H p.1 * Δ p t) +
      (-2 * (Fintype.card m : ℝ) * κ) • Δ p t +
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, kTerm k := by
    have hsplit : ∀ (X Y₁ Y₂ Z₁ Z₂ : Matrix n n ℂ),
        (X + Y₁ + Z₁) - (X + Y₂ + Z₂) = (Y₁ - Y₂) + (Z₁ - Z₂) := fun _ _ _ _ _ ↦ by abel
    have hsplit2 : ∀ (L₁ L₂ S₁ S₂ : Matrix n n ℂ),
        (L₁ + S₁) - (L₂ + S₂) = (L₁ - L₂) + (S₁ - S₂) := fun _ _ _ _ ↦ by abel
    have hadd4 : ∀ (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Matrix n n ℂ),
        (a₁ + a₂ + a₃ + a₄) - (b₁ + b₂ + b₃ + b₄) =
          (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) :=
      fun _ _ _ _ _ _ _ _ ↦ by abel
    have hsub4 : ∀ (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Matrix n n ℂ),
        (a₁ - a₂ - a₃ + a₄) - (b₁ - b₂ - b₃ + b₄) =
          (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) + (a₄ - b₄) :=
      fun _ _ _ _ _ _ _ _ ↦ by abel
    dsimp only [Δ', Δ, kTerm]
    rw [dumSkewFullRhs_def, dumSkewFullRhs_def, hsplit,
      dumSkewCoupling_def, dumSkewCoupling_def, hsplit2,
      ← add_assoc, ← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib,
      Matrix.sub_mul, Matrix.mul_sub]
    congr 1; · congr 1; congr 1; abel
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by rw [hadd4, hsub4, hsub4, ← sub_smul]
  have hk_bd : ∀ k : Fin N, ‖kTerm k‖ ≤
      4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) +
        6 * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        2 * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        η * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := fun k ↦ by
    have hprod_bd : ∀ a₁ b₁ a₂ b₂,
        ‖dmSkewMat (U t) a₁ b₁ * dmSkewMat (U t) a₂ b₂ -
          dmSkewMat (Utilde t) a₁ b₁ * dmSkewMat (Utilde t) a₂ b₂‖ ≤
          2 * M * dmDiff (U t) (Utilde t) := fun a₁ b₁ a₂ b₂ ↦ by
      calc _ ≤ ‖dmSkewMat (U t) a₁ b₁‖ * ‖Δ (a₂, b₂) t‖ +
            ‖Δ (a₁, b₁) t‖ * ‖dmSkewMat (Utilde t) a₂ b₂‖ := norm_mul_sub_mul_le _ _ _ _
        _ ≤ M * dmDiff (U t) (Utilde t) + dmDiff (U t) (Utilde t) * M :=
            add_le_add (mul_le_mul (hDU_M _ _) (hΔ_le _ _) (norm_nonneg _) hM_nn)
              (mul_le_mul (hΔ_le _ _) (hDUt_M _ _) (norm_nonneg _) hd_nn)
        _ = 2 * M * dmDiff (U t) (Utilde t) := by ring
    have h41 : ‖(Fintype.card m : ℂ) • (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2 +
          dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2) -
        (Fintype.card m : ℂ) • (dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2 +
          dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2)‖ ≤
        4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) := by
      rw [← smul_sub, norm_smul, Complex.norm_natCast]
      have hsub : (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2 +
            dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2) -
          (dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2 +
            dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2) =
          (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2 -
            dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2) +
          (dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2 -
            dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2) := by abel
      rw [hsub]
      have hle := (norm_add_le _ _).trans (add_le_add (hprod_bd p.1 k p.1 p.2)
        (hprod_bd p.1 p.2 k p.2))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
    have hlin_c : ∀ a b x y,
        ‖(⟪V t a, V t b⟫_ℂ - Fintype.card m) • dmSkewMat (U t) x y -
          (⟪Vtilde t a, Vtilde t b⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) x y‖ ≤
        M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) := fun a b x y ↦ by
      refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      calc _ ≤ M * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t) * M :=
            add_le_add (mul_le_mul (hSV_M a b) (hΔ_le x y) (norm_nonneg _) hM_nn)
              (mul_le_mul (hc_diff_le a b) (hDUt_M x y) (norm_nonneg _) hSdiff_nn)
        _ = M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) := by ring
    have hquad_c : ∀ a b x₁ y₁ x₂ y₂,
        ‖(⟪V t a, V t b⟫_ℂ - Fintype.card m) •
            (dmSkewMat (U t) x₁ y₁ * dmSkewMat (U t) x₂ y₂) -
          (⟪Vtilde t a, Vtilde t b⟫_ℂ - Fintype.card m) •
            (dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂)‖ ≤
        M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) :=
      fun a b x₁ y₁ x₂ y₂ ↦ by
        refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
        rw [sub_sub_sub_cancel_right]
        have hSt2 : ‖dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂‖ ≤ M ^ 2 :=
          (Matrix.frobenius_norm_mul _ _).trans
            ((mul_le_mul (hDUt_M _ _) (hDUt_M _ _) (norm_nonneg _) hM_nn).trans_eq (by ring))
        have h1 : ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ *
            ‖dmSkewMat (U t) x₁ y₁ * dmSkewMat (U t) x₂ y₂ -
              dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂‖ ≤
            M * (2 * M * dmDiff (U t) (Utilde t)) :=
          mul_le_mul (hSV_M a b) (hprod_bd x₁ y₁ x₂ y₂) (norm_nonneg _) hM_nn
        have h2 : ‖⟪V t a, V t b⟫_ℂ - ⟪Vtilde t a, Vtilde t b⟫_ℂ‖ *
            ‖dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂‖ ≤
            dmSkewDiff (V t) (Vtilde t) * M ^ 2 :=
          mul_le_mul (hc_diff_le a b) hSt2 (norm_nonneg _) hSdiff_nn
        nlinarith
    have h43 : ‖((⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
            (⟪Vtilde t p.1, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.2) -
          ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
            (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 k) -
          ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 p.2 -
            (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 p.2) +
          ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) •
              (dmSkewMat (U t) p.1 k * dmSkewMat (U t) p.1 p.2) -
            (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) •
              (dmSkewMat (Utilde t) p.1 k * dmSkewMat (Utilde t) p.1 p.2))‖ ≤
        3 * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) :=
      (norm_sub_sub_add_le _ _ _ _).trans
        (by linarith [hlin_c p.1 k k p.2, hlin_c k p.1 p.1 k, hlin_c k p.1 p.1 p.2,
          hquad_c k p.1 p.1 k p.1 p.2])
    have h44 : ‖((⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 k -
            (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 k) -
          ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.2 -
            (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.2) -
          ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.1 p.2 -
            (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.1 p.2) +
          ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) •
              (dmSkewMat (U t) p.1 p.2 * dmSkewMat (U t) k p.2) -
            (⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) •
              (dmSkewMat (Utilde t) p.1 p.2 * dmSkewMat (Utilde t) k p.2))‖ ≤
        3 * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) :=
      (norm_sub_sub_add_le _ _ _ _).trans
        (by linarith [hlin_c k p.2 p.1 k, hlin_c p.2 k k p.2, hlin_c p.2 k p.1 p.2,
          hquad_c p.2 k p.1 p.2 k p.2])
    have h45 : ‖((⟪V t k, V t p.1⟫_ℂ - ⟪V t p.1, V t k⟫_ℂ +
          ⟪V t p.2, V t k⟫_ℂ - ⟪V t k, V t p.2⟫_ℂ) -
        (⟪Vtilde t k, Vtilde t p.1⟫_ℂ - ⟪Vtilde t p.1, Vtilde t k⟫_ℂ +
          ⟪Vtilde t p.2, Vtilde t k⟫_ℂ - ⟪Vtilde t k, Vtilde t p.2⟫_ℂ)) •
        (1 : Matrix n n ℂ)‖ ≤
        η * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := by
      rw [norm_smul, Matrix.frobenius_norm_one]
      exact (mul_le_mul_of_nonneg_right (hasym k p.1 p.2 k) (Real.sqrt_nonneg _)).trans_eq (by ring)
    dsimp only [kTerm]
    refine (norm_add4_le _ _ _ _).trans ?_
    linarith
  have hcoup_bd := norm_smul_inv_card_sum_le κ hκ kTerm _ hk_bd
  have hp_norm : ‖Δ p t‖ = dmDiff (U t) (Utilde t) := by
    rw [← norm_toFrobEuc]; exact hp.symm.trans (hcongr t le_rfl).symm
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · have hΔ0 : Δ p t = 0 := by
      rw [← norm_eq_zero, hp_norm]; exact hd0.symm
    have hE0 : toFrobEuc (Δ p t) = 0 := by
      rw [← norm_eq_zero, norm_toFrobEuc, hΔ0, norm_zero]
    rw [hE0, NormedSpace.normTangentPos_zero_left, norm_toFrobEuc, hΔ'_eq, hΔ0]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add]
    have hcoup_bd' := hcoup_bd.trans_eq (by ring :
      κ * (4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) +
        6 * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        2 * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        η * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t)) =
      4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
        6 * κ * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        2 * κ * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        η * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t))
    rw [← hd0] at hcoup_bd' ⊢
    linarith
  · have hSne : toFrobEuc (Δ p t) ≠ 0 := by
      intro h0; have h0n := congrArg norm h0
      rw [norm_toFrobEuc, norm_zero, hp_norm] at h0n; linarith
    rw [ODE.normTangentPos_eq_inner_div_norm hSne, norm_toFrobEuc, hp_norm,
      div_le_iff₀ hd_pos, real_inner_toFrobEuc, hΔ'_eq,
      Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re,
      re_trace_I_comm_mul_conjTranspose_eq_zero (hUV.1 p.1) (hUV.1 p.2) (Δ p t), zero_add]
    have htr_self : ((-2 * (Fintype.card m : ℝ) * κ) • Δ p t * (Δ p t)ᴴ).trace.re =
        (-2 * (Fintype.card m : ℝ) * κ) * dmDiff (U t) (Utilde t) ^ 2 := by
      have h1 : (Δ p t * (Δ p t)ᴴ).trace = ((‖Δ p t‖ ^ 2 : ℝ) : ℂ) := by
        calc (Δ p t * (Δ p t)ᴴ).trace = (((Δ p t)ᴴ)ᴴ * (Δ p t)ᴴ).trace := by
              rw [Matrix.conjTranspose_conjTranspose]
          _ = ⟪(Δ p t)ᴴ, (Δ p t)ᴴ⟫_ℂ :=
              (Matrix.frobenius_inner_eq_trace_conjTranspose_mul _ _).symm
          _ = ((‖(Δ p t)ᴴ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
          _ = ((‖Δ p t‖ ^ 2 : ℝ) : ℂ) := by rw [Matrix.frobenius_norm_conjTranspose]
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, h1,
        Complex.ofReal_re, hp_norm]
    have hcoup_re : ((((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, kTerm k) * (Δ p t)ᴴ).trace.re ≤
        (κ * (4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) +
          6 * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          2 * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          η * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t))) *
          dmDiff (U t) (Utilde t) := by
      refine (Complex.re_le_norm _).trans ((norm_trace_mul_le _ _).trans ?_)
      rw [Matrix.frobenius_norm_conjTranspose, hp_norm]
      exact mul_le_mul_of_nonneg_right hcoup_bd hd_pos.le
    rw [htr_self]; nlinarith

private lemma dmSkewDiffU_param_bound [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ η : ℝ}
    (hκ : 0 ≤ κ)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hasym : ∀ a b c d : Fin N,
      ‖(⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ) -
        (⟪Vtilde t a, Vtilde t b⟫_ℂ - ⟪Vtilde t b, Vtilde t a⟫_ℂ +
          ⟪Vtilde t c, Vtilde t d⟫_ℂ - ⟪Vtilde t d, Vtilde t c⟫_ℂ)‖ ≤
        η * dmSkewDiff (V t) (Vtilde t)) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    ∃ dSU : ℝ, HasDerivWithinAt (fun s ↦ dmSkewDiff (U s) (Utilde s)) dSU (Set.Ici t) t ∧
      dSU ≤ -2 * (Fintype.card m : ℝ) * κ * dmSkewDiff (U t) (Utilde t) +
        4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
        dmFreqDiam H * dmDiff (U t) (Utilde t) +
        6 * κ * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        8 * κ * M ^ 2 * dmDiff (U t) (Utilde t) +
        2 * κ * M ^ 2 * dmSkewDiff (V t) (Vtilde t) +
        η * κ * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := by
  intro M
  have hmemU : ∀ a, U t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUV ht a).1
  have hmemUt : ∀ a, Utilde t a ∈ Matrix.unitaryGroup n ℂ :=
    fun a ↦ (mem_unitaryGroup_of_isDUMSol hUVt ht a).1
  have hd_each : ∀ p : Fin N × Fin N,
      HasDerivWithinAt (fun s ↦ ⟪Utilde s p.1, Utilde s p.2⟫_ℂ - ⟪U s p.1, U s p.2⟫_ℂ)
        ((dumSkewFullRhs H (U t) (V t) κ p.2 p.1 -
          dumSkewFullRhs H (Utilde t) (Vtilde t) κ p.2 p.1).trace) (Set.Ici t) t := fun p ↦ by
    have hsub := (hasDerivWithinAt_dmSkewMat_hetero hUV p.2 p.1 ht).sub
      (hasDerivWithinAt_dmSkewMat_hetero hUVt p.2 p.1 ht)
    have htr := hasDerivWithinAt_trace hsub
    refine htr.congr (fun s _ ↦ ?_) ?_
    · dsimp only [Pi.sub_apply]; rw [Matrix.trace_sub, trace_dmSkewMat, trace_dmSkewMat]; ring
    · dsimp only [Pi.sub_apply]; rw [Matrix.trace_sub, trace_dmSkewMat, trace_dmSkewMat]; ring
  obtain ⟨dR, hdR, hdR_le⟩ := hasDerivWithinAt_sup'_norm_Ici
    (f := fun (p : Fin N × Fin N) s ↦ ⟪Utilde s p.1, Utilde s p.2⟫_ℂ - ⟪U s p.1, U s p.2⟫_ℂ)
    (f' := fun (p : Fin N × Fin N) s ↦
      (dumSkewFullRhs H (U s) (V s) κ p.2 p.1 -
        dumSkewFullRhs H (Utilde s) (Vtilde s) κ p.2 p.1).trace) hd_each
  have hcongr : ∀ s ∈ Set.Ici t,
      dmSkewDiff (U s) (Utilde s) = Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ‖⟪Utilde s p.1, Utilde s p.2⟫_ℂ - ⟪U s p.1, U s p.2⟫_ℂ‖ :=
    fun s _ ↦ by
      rw [dmSkewDiff_def]; congr 1; ext p; exact norm_sub_rev _ _
  refine ⟨dR, hdR.congr hcongr (hcongr t le_rfl), hdR_le _ fun p hp ↦ ?_⟩
  let ΔS : Fin N → Fin N → Matrix n n ℂ := fun a b ↦
    dmSkewMat (U t) a b - dmSkewMat (Utilde t) a b
  have hΔ_le : ∀ a b, ‖ΔS a b‖ ≤ dmDiff (U t) (Utilde t) := fun a b ↦ by
    dsimp [ΔS]; rw [dmSkewMat_def, dmSkewMat_def, sub_sub_sub_cancel_left, norm_sub_rev, dmDiff_def]
    exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ ‖U t q.1 * (U t q.2)ᴴ - Utilde t q.1 * (Utilde t q.2)ᴴ‖)
      (Finset.mem_univ (a, b))
  have hd_diff_le : ∀ a b, ‖⟪U t a, U t b⟫_ℂ - ⟪Utilde t a, Utilde t b⟫_ℂ‖ ≤
      dmSkewDiff (U t) (Utilde t) := fun a b ↦ by
    rw [dmSkewDiff_def]
    exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ ‖⟪U t q.1, U t q.2⟫_ℂ - ⟪Utilde t q.1, Utilde t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hc_diff_le : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - ⟪Vtilde t a, Vtilde t b⟫_ℂ‖ ≤
      dmSkewDiff (V t) (Vtilde t) := fun a b ↦ by
    rw [dmSkewDiff_def]
    exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ ‖⟪V t q.1, V t q.2⟫_ℂ - ⟪Vtilde t q.1, Vtilde t q.2⟫_ℂ‖)
      (Finset.mem_univ (a, b))
  have hDU_M : ∀ a b, ‖dmSkewMat (U t) a b‖ ≤ M := fun a b ↦ by
    have h1 : ‖dmSkewMat (U t) a b‖ ≤ dmDiam (U t) := by
      rw [norm_dmSkewMat_eq_norm_sub hmemU a b, dmDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖U t q.1 - U t q.2‖) (Finset.mem_univ (a, b))
    exact h1.trans ((dmDiam_le_dmTotalAgg' (U t) (V t)).trans (le_max_left _ _))
  have hDUt_M : ∀ a b, ‖dmSkewMat (Utilde t) a b‖ ≤ M := fun a b ↦ by
    have h1 : ‖dmSkewMat (Utilde t) a b‖ ≤ dmDiam (Utilde t) := by
      rw [norm_dmSkewMat_eq_norm_sub hmemUt a b, dmDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖Utilde t q.1 - Utilde t q.2‖)
        (Finset.mem_univ (a, b))
    exact h1.trans ((dmDiam_le_dmTotalAgg' (Utilde t) (Vtilde t)).trans (le_max_right _ _))
  have hSU_M : ∀ a b, ‖(Fintype.card n : ℂ) - ⟪Utilde t a, Utilde t b⟫_ℂ‖ ≤ M := fun a b ↦ by
    have h1 : ‖(Fintype.card n : ℂ) - ⟪Utilde t a, Utilde t b⟫_ℂ‖ ≤ dmSkew (Utilde t) := by
      rw [dmSkew_def]
      exact Finset.le_sup'
        (fun q : Fin N × Fin N ↦ ‖(Fintype.card n : ℂ) - ⟪Utilde t q.1, Utilde t q.2⟫_ℂ‖)
        (Finset.mem_univ (a, b))
    exact h1.trans ((dmSkew_fst_le_dmTotalAgg' (Utilde t) (Vtilde t)).trans (le_max_right _ _))
  have hSV_M : ∀ a b, ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ M := fun a b ↦ by
    have h1 : ‖⟪V t a, V t b⟫_ℂ - Fintype.card m‖ ≤ dmSkew (V t) := by
      rw [norm_sub_rev, dmSkew_def]
      exact Finset.le_sup'
        (fun q : Fin N × Fin N ↦ ‖(Fintype.card m : ℂ) - ⟪V t q.1, V t q.2⟫_ℂ‖)
        (Finset.mem_univ (a, b))
    exact h1.trans ((dmSkew_le_dmTotalAgg' (U t) (V t)).trans (le_max_left _ _))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hDU_M 0 0)
  have hd_nn : 0 ≤ dmDiff (U t) (Utilde t) := (norm_nonneg _).trans (hΔ_le 0 0)
  have hsU_nn : 0 ≤ dmSkewDiff (U t) (Utilde t) := (norm_nonneg _).trans (hd_diff_le 0 0)
  have hsV_nn : 0 ≤ dmSkewDiff (V t) (Vtilde t) := (norm_nonneg _).trans (hc_diff_le 0 0)
  let qU : Fin N → Fin N → ℂ := fun a b ↦ (Fintype.card n : ℂ) - ⟪U t a, U t b⟫_ℂ
  let qUt : Fin N → Fin N → ℂ := fun a b ↦ (Fintype.card n : ℂ) - ⟪Utilde t a, Utilde t b⟫_ℂ
  let cV : Fin N → Fin N → ℂ := fun a b ↦ ⟪V t a, V t b⟫_ℂ - Fintype.card m
  let cVt : Fin N → Fin N → ℂ := fun a b ↦ ⟪Vtilde t a, Vtilde t b⟫_ℂ - Fintype.card m
  let trTerm : Fin N → ℂ := fun k ↦
    (Fintype.card m : ℂ) *
      ((dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1 -
          dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1).trace +
        (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1 -
          dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1).trace) +
    ((cV p.2 k * qU p.1 k - cVt p.2 k * qUt p.1 k) -
      (cV k p.2 * qU k p.2 - cVt k p.2 * qUt k p.2) -
      (cV k p.2 * qU p.1 p.2 - cVt k p.2 * qUt p.1 p.2) +
      (cV k p.2 * (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace -
        cVt k p.2 * (dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1).trace)) +
    ((cV k p.1 * qU k p.2 - cVt k p.1 * qUt k p.2) -
      (cV p.1 k * qU p.1 k - cVt p.1 k * qUt p.1 k) -
      (cV p.1 k * qU p.1 p.2 - cVt p.1 k * qUt p.1 p.2) +
      (cV p.1 k * (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace -
        cVt p.1 k * (dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1).trace)) +
    ((⟪V t k, V t p.2⟫_ℂ - ⟪V t p.2, V t k⟫_ℂ +
        ⟪V t p.1, V t k⟫_ℂ - ⟪V t k, V t p.1⟫_ℂ) -
      (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - ⟪Vtilde t p.2, Vtilde t k⟫_ℂ +
        ⟪Vtilde t p.1, Vtilde t k⟫_ℂ - ⟪Vtilde t k, Vtilde t p.1⟫_ℂ)) * (Fintype.card n : ℂ)
  let freeTr : ℂ := Complex.I * (ΔS p.2 p.1 * (H p.1 - H p.2)).trace
  let rem : ℂ := freeTr + ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, trTerm k
  have htr_split : (dumSkewFullRhs H (U t) (V t) κ p.2 p.1 -
        dumSkewFullRhs H (Utilde t) (Vtilde t) κ p.2 p.1).trace =
      (-2 * (Fintype.card m : ℝ) * κ) • (⟪Utilde t p.1, Utilde t p.2⟫_ℂ - ⟪U t p.1, U t p.2⟫_ℂ) +
        rem := by
    have hcomm : ∀ S : Matrix n n ℂ,
        (S * H p.1 - H p.2 * S).trace = (S * (H p.1 - H p.2)).trace := fun S ↦ by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm (H p.2) S, ← Matrix.trace_sub, Matrix.mul_sub]
    have hsplit : ∀ (X Y₁ Y₂ Z₁ Z₂ : Matrix n n ℂ),
        (X + Y₁ + Z₁) - (X + Y₂ + Z₂) = (Y₁ - Y₂) + (Z₁ - Z₂) := fun _ _ _ _ _ ↦ by abel
    have hsplit2 : ∀ (L₁ L₂ S₁ S₂ : Matrix n n ℂ),
        (L₁ + S₁) - (L₂ + S₂) = (L₁ - L₂) + (S₁ - S₂) := fun _ _ _ _ ↦ by abel
    rw [dumSkewFullRhs_def, dumSkewFullRhs_def, hsplit,
      dumSkewCoupling_def, dumSkewCoupling_def, hsplit2,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, hcomm, hcomm,
      Matrix.trace_smul, Matrix.trace_smul, trace_dmSkewMat, trace_dmSkewMat,
      ← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib,
      Matrix.trace_smul, Matrix.trace_sum]
    dsimp only [rem, freeTr, ΔS]
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have hsum_eq : ∑ k : Fin N, (((Fintype.card m : ℂ) •
          (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1 +
            dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1) +
        ((⟪V t p.2, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.1 -
          (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.2 k -
          (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.2 p.1 +
          (⟪V t k, V t p.2⟫_ℂ - Fintype.card m) •
            (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1)) +
        ((⟪V t k, V t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.2 k -
          (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) k p.1 -
          (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) • dmSkewMat (U t) p.2 p.1 +
          (⟪V t p.1, V t k⟫_ℂ - Fintype.card m) •
            (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1)) +
        (⟪V t k, V t p.2⟫_ℂ - ⟪V t p.2, V t k⟫_ℂ +
          ⟪V t p.1, V t k⟫_ℂ - ⟪V t k, V t p.1⟫_ℂ) • (1 : Matrix n n ℂ)) -
      ((Fintype.card m : ℂ) •
          (dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1 +
            dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1) +
        ((⟪Vtilde t p.2, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.1 -
          (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.2 k -
          (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.2 p.1 +
          (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - Fintype.card m) •
            (dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1)) +
        ((⟪Vtilde t k, Vtilde t p.1⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.2 k -
          (⟪Vtilde t p.1, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) k p.1 -
          (⟪Vtilde t p.1, Vtilde t k⟫_ℂ - Fintype.card m) • dmSkewMat (Utilde t) p.2 p.1 +
          (⟪Vtilde t p.1, Vtilde t k⟫_ℂ - Fintype.card m) •
            (dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1)) +
        (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - ⟪Vtilde t p.2, Vtilde t k⟫_ℂ +
          ⟪Vtilde t p.1, Vtilde t k⟫_ℂ - ⟪Vtilde t k, Vtilde t p.1⟫_ℂ) •
            (1 : Matrix n n ℂ))).trace = ∑ k : Fin N, trTerm k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [trTerm, qU, qUt, cV, cVt]
      simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        trace_dmSkewMat, smul_eq_mul]
      ring
    rw [hsum_eq]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  have hfree_bd : ‖freeTr‖ ≤ dmFreqDiam H * dmDiff (U t) (Utilde t) := by
    dsimp [freeTr]
    rw [norm_mul, Complex.norm_I, one_mul]
    have hH : ‖H p.1 - H p.2‖ ≤ dmFreqDiam H := by
      rw [dmFreqDiam_def]
      exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖H q.1 - H q.2‖) (Finset.mem_univ p)
    calc ‖(ΔS p.2 p.1 * (H p.1 - H p.2)).trace‖
        ≤ ‖ΔS p.2 p.1‖ * ‖H p.1 - H p.2‖ := norm_trace_mul_le _ _
      _ ≤ dmDiff (U t) (Utilde t) * dmFreqDiam H :=
          mul_le_mul (hΔ_le p.2 p.1) hH (norm_nonneg _) hd_nn
      _ = dmFreqDiam H * dmDiff (U t) (Utilde t) := mul_comm _ _
  have htrTerm_bd : ∀ k : Fin N, ‖trTerm k‖ ≤
      4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) +
        6 * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        8 * M ^ 2 * dmDiff (U t) (Utilde t) +
        2 * M ^ 2 * dmSkewDiff (V t) (Vtilde t) +
        η * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := fun k ↦ by
    have htr_prod : ∀ a₁ b₁ a₂ b₂,
        ‖(dmSkewMat (U t) a₁ b₁ * dmSkewMat (U t) a₂ b₂ -
          dmSkewMat (Utilde t) a₁ b₁ * dmSkewMat (Utilde t) a₂ b₂).trace‖ ≤
          2 * M * dmDiff (U t) (Utilde t) := fun a₁ b₁ a₂ b₂ ↦ by
      calc _ ≤ ‖dmSkewMat (U t) a₁ b₁‖ * ‖ΔS a₂ b₂‖ +
            ‖ΔS a₁ b₁‖ * ‖dmSkewMat (Utilde t) a₂ b₂‖ := norm_trace_mul_sub_mul_le _ _ _ _
        _ ≤ M * dmDiff (U t) (Utilde t) + dmDiff (U t) (Utilde t) * M :=
            add_le_add (mul_le_mul (hDU_M _ _) (hΔ_le _ _) (norm_nonneg _) hM_nn)
              (mul_le_mul (hΔ_le _ _) (hDUt_M _ _) (norm_nonneg _) hd_nn)
        _ = 2 * M * dmDiff (U t) (Utilde t) := by ring
    have ha1 : ‖(Fintype.card m : ℂ) *
        ((dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1 -
            dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1).trace +
          (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1 -
            dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1).trace)‖ ≤
        4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) := by
      rw [norm_mul, Complex.norm_natCast]
      have hs := (norm_add_le _ _).trans
        (add_le_add (htr_prod p.2 k p.2 p.1) (htr_prod p.2 p.1 k p.1))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m)]
    have hcq : ∀ a b x y, ‖cV a b * qU x y - cVt a b * qUt x y‖ ≤
        M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) := fun a b x y ↦ by
      have hid : cV a b * qU x y - cVt a b * qUt x y =
          cV a b * (qU x y - qUt x y) + (cV a b - cVt a b) * qUt x y := by ring
      have hq_sub : ‖qU x y - qUt x y‖ ≤ dmSkewDiff (U t) (Utilde t) := by
        dsimp [qU, qUt]; rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hd_diff_le x y
      have hc_sub : ‖cV a b - cVt a b‖ ≤ dmSkewDiff (V t) (Vtilde t) := by
        dsimp [cV, cVt]; rw [sub_sub_sub_cancel_right]; exact hc_diff_le a b
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ M * dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t) * M :=
            add_le_add (mul_le_mul (hSV_M a b) hq_sub (norm_nonneg _) hM_nn)
              (mul_le_mul hc_sub (hSU_M x y) (norm_nonneg _) hsV_nn)
        _ = M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) := by ring
    have hquad : ∀ a b x₁ y₁ x₂ y₂,
        ‖cV a b * (dmSkewMat (U t) x₁ y₁ * dmSkewMat (U t) x₂ y₂).trace -
          cVt a b * (dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂).trace‖ ≤
        4 * M ^ 2 * dmDiff (U t) (Utilde t) + M ^ 2 * dmSkewDiff (V t) (Vtilde t) :=
      fun a b x₁ y₁ x₂ y₂ ↦ by
        have hid : cV a b * (dmSkewMat (U t) x₁ y₁ * dmSkewMat (U t) x₂ y₂).trace -
            cVt a b * (dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂).trace =
          cV a b * (dmSkewMat (U t) x₁ y₁ * dmSkewMat (U t) x₂ y₂ -
              dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂).trace +
            (cV a b - cVt a b) *
              (dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂).trace := by
          rw [Matrix.trace_sub]; ring
        have hc_sub : ‖cV a b - cVt a b‖ ≤ dmSkewDiff (V t) (Vtilde t) := by
          dsimp [cV, cVt]; rw [sub_sub_sub_cancel_right]; exact hc_diff_le a b
        have hSt2 : ‖(dmSkewMat (Utilde t) x₁ y₁ * dmSkewMat (Utilde t) x₂ y₂).trace‖ ≤ M ^ 2 :=
          (norm_trace_mul_le _ _).trans
            ((mul_le_mul (hDUt_M _ _) (hDUt_M _ _) (norm_nonneg _) hM_nn).trans_eq (by ring))
        rw [hid]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul (hSV_M a b) (htr_prod x₁ y₁ x₂ y₂) (norm_nonneg _) hM_nn
        have h2 := mul_le_mul hc_sub hSt2 (norm_nonneg _) hsV_nn
        nlinarith [mul_nonneg (sq_nonneg M) hd_nn]
    have ha2 : ‖(cV p.2 k * qU p.1 k - cVt p.2 k * qUt p.1 k) -
          (cV k p.2 * qU k p.2 - cVt k p.2 * qUt k p.2) -
          (cV k p.2 * qU p.1 p.2 - cVt k p.2 * qUt p.1 p.2) +
          (cV k p.2 * (dmSkewMat (U t) p.2 k * dmSkewMat (U t) p.2 p.1).trace -
            cVt k p.2 * (dmSkewMat (Utilde t) p.2 k * dmSkewMat (Utilde t) p.2 p.1).trace)‖ ≤
        3 * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          4 * M ^ 2 * dmDiff (U t) (Utilde t) + M ^ 2 * dmSkewDiff (V t) (Vtilde t) :=
      (norm_sub_sub_add_le _ _ _ _).trans
        (by linarith [hcq p.2 k p.1 k, hcq k p.2 k p.2, hcq k p.2 p.1 p.2,
          hquad k p.2 p.2 k p.2 p.1])
    have ha3 : ‖(cV k p.1 * qU k p.2 - cVt k p.1 * qUt k p.2) -
          (cV p.1 k * qU p.1 k - cVt p.1 k * qUt p.1 k) -
          (cV p.1 k * qU p.1 p.2 - cVt p.1 k * qUt p.1 p.2) +
          (cV p.1 k * (dmSkewMat (U t) p.2 p.1 * dmSkewMat (U t) k p.1).trace -
            cVt p.1 k * (dmSkewMat (Utilde t) p.2 p.1 * dmSkewMat (Utilde t) k p.1).trace)‖ ≤
        3 * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
          4 * M ^ 2 * dmDiff (U t) (Utilde t) + M ^ 2 * dmSkewDiff (V t) (Vtilde t) :=
      (norm_sub_sub_add_le _ _ _ _).trans
        (by linarith [hcq k p.1 k p.2, hcq p.1 k p.1 k, hcq p.1 k p.1 p.2,
          hquad p.1 k p.2 p.1 k p.1])
    have ha4 : ‖((⟪V t k, V t p.2⟫_ℂ - ⟪V t p.2, V t k⟫_ℂ +
          ⟪V t p.1, V t k⟫_ℂ - ⟪V t k, V t p.1⟫_ℂ) -
        (⟪Vtilde t k, Vtilde t p.2⟫_ℂ - ⟪Vtilde t p.2, Vtilde t k⟫_ℂ +
          ⟪Vtilde t p.1, Vtilde t k⟫_ℂ - ⟪Vtilde t k, Vtilde t p.1⟫_ℂ)) *
        (Fintype.card n : ℂ)‖ ≤
        η * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := by
      rw [norm_mul, Complex.norm_natCast]
      nlinarith [hasym k p.2 p.1 k, Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    dsimp only [trTerm]
    refine (norm_add4_le _ _ _ _).trans ?_
    linarith
  have hcoup_bd := norm_smul_inv_card_sum_le κ hκ trTerm _ htrTerm_bd
  have hrem_bd : ‖rem‖ ≤ dmFreqDiam H * dmDiff (U t) (Utilde t) +
      4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
      6 * κ * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
      8 * κ * M ^ 2 * dmDiff (U t) (Utilde t) +
      2 * κ * M ^ 2 * dmSkewDiff (V t) (Vtilde t) +
      η * κ * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t) := by
    calc ‖rem‖ ≤ ‖freeTr‖ + ‖((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N, trTerm k‖ := norm_add_le _ _
      _ ≤ dmFreqDiam H * dmDiff (U t) (Utilde t) +
          κ * (4 * (Fintype.card m : ℝ) * M * dmDiff (U t) (Utilde t) +
            6 * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
            8 * M ^ 2 * dmDiff (U t) (Utilde t) +
            2 * M ^ 2 * dmSkewDiff (V t) (Vtilde t) +
            η * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t)) := add_le_add hfree_bd hcoup_bd
      _ = _ := by ring
  rw [htr_split]
  have htan := normTangentPos_add_smul_self_le (-2 * (Fintype.card m : ℝ) * κ)
    (⟪Utilde t p.1, Utilde t p.2⟫_ℂ - ⟪U t p.1, U t p.2⟫_ℂ) rem
  have hp_eq : ‖⟪Utilde t p.1, Utilde t p.2⟫_ℂ - ⟪U t p.1, U t p.2⟫_ℂ‖ =
      dmSkewDiff (U t) (Utilde t) := hp.symm.trans (hcongr t le_rfl).symm
  rw [hp_eq] at htan
  linarith

omit [DecidableEq n] [DecidableEq m] in
private lemma four_asym_diff_le_dmSkewDiff [NeZero N] {α : Type*} [Fintype α]
    (W Wtilde : Fin N → Matrix α α ℂ) (a b c d : Fin N) :
    ‖(⟪W a, W b⟫_ℂ - ⟪W b, W a⟫_ℂ + ⟪W c, W d⟫_ℂ - ⟪W d, W c⟫_ℂ) -
      (⟪Wtilde a, Wtilde b⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ +
        ⟪Wtilde c, Wtilde d⟫_ℂ - ⟪Wtilde d, Wtilde c⟫_ℂ)‖ ≤
      4 * dmSkewDiff W Wtilde := by
  have hsplit : (⟪W a, W b⟫_ℂ - ⟪W b, W a⟫_ℂ + ⟪W c, W d⟫_ℂ - ⟪W d, W c⟫_ℂ) -
      (⟪Wtilde a, Wtilde b⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ +
        ⟪Wtilde c, Wtilde d⟫_ℂ - ⟪Wtilde d, Wtilde c⟫_ℂ) =
      (⟪W a, W b⟫_ℂ - ⟪Wtilde a, Wtilde b⟫_ℂ) -
        (⟪W b, W a⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ) +
        (⟪W c, W d⟫_ℂ - ⟪Wtilde c, Wtilde d⟫_ℂ) -
        (⟪W d, W c⟫_ℂ - ⟪Wtilde d, Wtilde c⟫_ℂ) := by ring
  have hbd : ∀ x y, ‖⟪W x, W y⟫_ℂ - ⟪Wtilde x, Wtilde y⟫_ℂ‖ ≤ dmSkewDiff W Wtilde := fun x y ↦ by
    rw [dmSkewDiff_def]
    exact Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖⟪W q.1, W q.2⟫_ℂ - ⟪Wtilde q.1, Wtilde q.2⟫_ℂ‖)
      (Finset.mem_univ (x, y))
  rw [hsplit]
  have h1 := norm_sub_le
    ((⟪W a, W b⟫_ℂ - ⟪Wtilde a, Wtilde b⟫_ℂ) - (⟪W b, W a⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ) +
      (⟪W c, W d⟫_ℂ - ⟪Wtilde c, Wtilde d⟫_ℂ))
    (⟪W d, W c⟫_ℂ - ⟪Wtilde d, Wtilde c⟫_ℂ)
  have h2 := norm_add_le
    ((⟪W a, W b⟫_ℂ - ⟪Wtilde a, Wtilde b⟫_ℂ) - (⟪W b, W a⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ))
    (⟪W c, W d⟫_ℂ - ⟪Wtilde c, Wtilde d⟫_ℂ)
  have h3 := norm_sub_le
    (⟪W a, W b⟫_ℂ - ⟪Wtilde a, Wtilde b⟫_ℂ) (⟪W b, W a⟫_ℂ - ⟪Wtilde b, Wtilde a⟫_ℂ)
  linarith [hbd a b, hbd b a, hbd c d, hbd d c]

/-- Repaired `Lemma B.1` (`Eq. (B.1)`): right-hand derivative bounds for `d(U, Ũ)` and
`d(V, Ṽ)` along two heterogeneous DUM solutions (`0 ≤ κ`), with `M = max(L, L̃)` and `κ`
retained on all coupling terms. -/
theorem repaired_lemmaB_1_dmDiff_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    (∃ ddU : ℝ, HasDerivWithinAt (fun s ↦ dmDiff (U s) (Utilde s)) ddU (Set.Ici t) t ∧
      ddU ≤ -2 * (Fintype.card m : ℝ) * κ * dmDiff (U t) (Utilde t) +
        4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
        6 * κ * M * (dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        2 * κ * M ^ 2 * (4 * dmDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        4 * κ * Real.sqrt (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t)) ∧
    (∃ ddV : ℝ, HasDerivWithinAt (fun s ↦ dmDiff (V s) (Vtilde s)) ddV (Set.Ici t) t ∧
      ddV ≤ -2 * (Fintype.card n : ℝ) * κ * dmDiff (V t) (Vtilde t) +
        4 * (Fintype.card n : ℝ) * κ * M * dmDiff (V t) (Vtilde t) +
        6 * κ * M * (dmDiff (V t) (Vtilde t) + dmSkewDiff (U t) (Utilde t)) +
        2 * κ * M ^ 2 * (4 * dmDiff (V t) (Vtilde t) + dmSkewDiff (U t) (Utilde t)) +
        4 * κ * Real.sqrt (Fintype.card m : ℝ) * dmSkewDiff (U t) (Utilde t)) := by
  intro M
  refine ⟨dmDiffU_param_bound hκ hUV hUVt ht
    (four_asym_diff_le_dmSkewDiff (V t) (Vtilde t)), ?_⟩
  obtain ⟨ddV, hddV, hle⟩ := dmDiffU_param_bound hκ
    (isDUMSol_swap hUV) (isDUMSol_swap hUVt) ht (four_asym_diff_le_dmSkewDiff (U t) (Utilde t))
  have hM_swap : max (dmTotalAgg (V t) (U t)) (dmTotalAgg (Vtilde t) (Utilde t)) = M := by
    dsimp [M]; rw [dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def]
    congr 1 <;> ring
  rw [hM_swap] at hle
  exact ⟨ddV, hddV, hle⟩

/-- Repaired `Lemma B.2` (`Eq. (B.4)`): right-hand derivative bounds for `S(U, Ũ)` and
`S(V, Ṽ)` along two heterogeneous DUM solutions (`0 ≤ κ`), with `M = max(L, L̃)`, Frobenius
frequency diameters `D_F(H)`, `D_F(G)`, and sharp `4 |m| κ M` / `4 |n| κ` coefficients. -/
theorem repaired_lemmaB_2_dmSkewDiff_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    (∃ dSU : ℝ, HasDerivWithinAt (fun s ↦ dmSkewDiff (U s) (Utilde s)) dSU (Set.Ici t) t ∧
      dSU ≤ -2 * (Fintype.card m : ℝ) * κ * dmSkewDiff (U t) (Utilde t) +
        4 * (Fintype.card m : ℝ) * κ * M * dmDiff (U t) (Utilde t) +
        dmFreqDiam H * dmDiff (U t) (Utilde t) +
        6 * κ * M * (dmSkewDiff (U t) (Utilde t) + dmSkewDiff (V t) (Vtilde t)) +
        8 * κ * M ^ 2 * dmDiff (U t) (Utilde t) +
        2 * κ * M ^ 2 * dmSkewDiff (V t) (Vtilde t) +
        4 * κ * (Fintype.card n : ℝ) * dmSkewDiff (V t) (Vtilde t)) ∧
    (∃ dSV : ℝ, HasDerivWithinAt (fun s ↦ dmSkewDiff (V s) (Vtilde s)) dSV (Set.Ici t) t ∧
      dSV ≤ -2 * (Fintype.card n : ℝ) * κ * dmSkewDiff (V t) (Vtilde t) +
        4 * (Fintype.card n : ℝ) * κ * M * dmDiff (V t) (Vtilde t) +
        dmFreqDiam G * dmDiff (V t) (Vtilde t) +
        6 * κ * M * (dmSkewDiff (V t) (Vtilde t) + dmSkewDiff (U t) (Utilde t)) +
        8 * κ * M ^ 2 * dmDiff (V t) (Vtilde t) +
        2 * κ * M ^ 2 * dmSkewDiff (U t) (Utilde t) +
        4 * κ * (Fintype.card m : ℝ) * dmSkewDiff (U t) (Utilde t)) := by
  intro M
  refine ⟨dmSkewDiffU_param_bound hκ hUV hUVt ht
    (four_asym_diff_le_dmSkewDiff (V t) (Vtilde t)), ?_⟩
  obtain ⟨dSV, hdSV, hle⟩ := dmSkewDiffU_param_bound hκ
    (isDUMSol_swap hUV) (isDUMSol_swap hUVt) ht (four_asym_diff_le_dmSkewDiff (U t) (Utilde t))
  have hM_swap : max (dmTotalAgg (V t) (U t)) (dmTotalAgg (Vtilde t) (Utilde t)) = M := by
    dsimp [M]; rw [dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def]
    congr 1 <;> ring
  rw [hM_swap] at hle
  exact ⟨dSV, hdSV, hle⟩

omit [DecidableEq n] [DecidableEq m] in
private lemma lemma4_2_poly_bound {κ η mr nr DH DG M dU dV sU sV : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hmr : 0 ≤ mr) (hmn : mr ≤ nr)
    (hDH : 0 ≤ DH) (hM : 0 ≤ M)
    (hdU : 0 ≤ dU) (hdV : 0 ≤ dV) (hsU : 0 ≤ sU) (hsV : 0 ≤ sV) :
    let F := dU + dV + sU + sV
    (-2 * mr * κ * dU + 4 * mr * κ * M * dU + 6 * κ * M * (dU + sV) +
      2 * κ * M ^ 2 * (4 * dU + sV) + η * κ * Real.sqrt nr * sV) +
    (-2 * nr * κ * dV + 4 * nr * κ * M * dV + 6 * κ * M * (dV + sU) +
      2 * κ * M ^ 2 * (4 * dV + sU) + η * κ * Real.sqrt mr * sU) +
    (-2 * mr * κ * sU + 4 * mr * κ * M * dU + DH * dU + 6 * κ * M * (sU + sV) +
      8 * κ * M ^ 2 * dU + 2 * κ * M ^ 2 * sV + η * κ * nr * sV) +
    (-2 * nr * κ * sV + 4 * nr * κ * M * dV + DG * dV + 6 * κ * M * (sV + sU) +
      8 * κ * M ^ 2 * dV + 2 * κ * M ^ 2 * sU + η * κ * mr * sU) ≤
    (-2 * mr * κ + η * κ * (nr + Real.sqrt nr) + max DH DG) * F +
      κ * (8 * nr + 18) * M * F + 20 * κ * M ^ 2 * F := by
  intro F
  have hnr : 0 ≤ nr := hmr.trans hmn
  have hsqrt_mn : Real.sqrt mr ≤ Real.sqrt nr := Real.sqrt_le_sqrt hmn
  have hmax_nn : 0 ≤ max DH DG := hDH.trans (le_max_left _ _)
  have hm_dV : mr * (κ * dV) ≤ nr * (κ * dV) := mul_le_mul_of_nonneg_right hmn (by positivity)
  have hm_sV : mr * (κ * sV) ≤ nr * (κ * sV) := mul_le_mul_of_nonneg_right hmn (by positivity)
  have hm_MdU : mr * (κ * M * dU) ≤ nr * (κ * M * dU) :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have hs_sU1 : Real.sqrt mr * (η * κ * sU) ≤ Real.sqrt nr * (η * κ * sU) :=
    mul_le_mul_of_nonneg_right hsqrt_mn (by positivity)
  have hs_sU2 : mr * (η * κ * sU) ≤ nr * (η * κ * sU) :=
    mul_le_mul_of_nonneg_right hmn (by positivity)
  have hDH_le : DH * dU ≤ max DH DG * dU := mul_le_mul_of_nonneg_right (le_max_left _ _) hdU
  have hDG_le : DG * dV ≤ max DH DG * dV := mul_le_mul_of_nonneg_right (le_max_right _ _) hdV
  have hmax_s : 0 ≤ max DH DG * (sU + sV) := by positivity
  have hη_d : 0 ≤ η * κ * (nr + Real.sqrt nr) * (dU + dV) := by positivity
  have hM1_pad : 0 ≤ 12 * κ * M * (dU + dV) + 8 * nr * κ * M * (sU + sV) := by positivity
  have hM2_pad : 0 ≤ 4 * κ * M ^ 2 * (dU + dV) + 16 * κ * M ^ 2 * (sU + sV) := by positivity
  dsimp [F]
  linarith

/-- Repaired `Lemma 4.2` (`Eq. (4.12)`): right-hand derivative bound for the two-solution
aggregation functional `F(t) = dmRelAgg (U t) (Utilde t) (V t) (Vtilde t)` along heterogeneous DUM
solutions (`0 ≤ κ`, `|m| ≤ |n|`), with `M = max(L, L̃)` and sharp `(8|n| + 18)` / `4(|n| + √|n|)`
coefficients. -/
theorem repaired_lemma4_2_dmRelAgg_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    let F := dmRelAgg (U t) (Utilde t) (V t) (Vtilde t)
    ∃ dF : ℝ,
      HasDerivWithinAt (fun s ↦ dmRelAgg (U s) (Utilde s) (V s) (Vtilde s)) dF (Set.Ici t) t ∧
      dF ≤ (-2 * (Fintype.card m : ℝ) * κ +
          4 * κ * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) +
          max (dmFreqDiam H) (dmFreqDiam G)) * F +
        κ * (8 * (Fintype.card n : ℝ) + 18) * M * F +
        20 * κ * M ^ 2 * F := by
  intro M F
  obtain ⟨⟨ddU, hddU, hdU_le⟩, ⟨ddV, hddV, hdV_le⟩⟩ :=
    repaired_lemmaB_1_dmDiff_hasDerivWithinAt hκ hUV hUVt ht
  obtain ⟨⟨dSU, hdSU, hsU_le⟩, ⟨dSV, hdSV, hsV_le⟩⟩ :=
    repaired_lemmaB_2_dmSkewDiff_hasDerivWithinAt hκ hUV hUVt ht
  refine ⟨ddU + ddV + dSU + dSV,
    (((hddU.add hddV).add hdSU).add hdSV).congr
      (fun s _ ↦ (dmRelAgg_def (U s) (Utilde s) (V s) (Vtilde s)).symm)
      (dmRelAgg_def (U t) (Utilde t) (V t) (Vtilde t)).symm, ?_⟩
  have hM_nn : 0 ≤ M := (dmTotalAgg_nonneg' (U t) (V t)).trans (le_max_left _ _)
  have hpoly := lemma4_2_poly_bound (DG := dmFreqDiam G) hκ (by norm_num : (0 : ℝ) ≤ 4)
    (Nat.cast_nonneg (Fintype.card m)) (Nat.cast_le.mpr hmn)
    (dmFreqDiam_nonneg' H) hM_nn (dmDiff_nonneg' (U t) (Utilde t))
    (dmDiff_nonneg' (V t) (Vtilde t)) (dmSkewDiff_nonneg' (U t) (Utilde t))
    (dmSkewDiff_nonneg' (V t) (Vtilde t))
  dsimp [F]
  rw [dmRelAgg_def]
  linarith

/-- Symmetric-inner-product specialization of `repaired_lemma4_2_dmRelAgg_hasDerivWithinAt`
(for real orthogonal ensembles where `⟪W a, W b⟫_ℂ = ⟪W b, W a⟫_ℂ`, eliminating the
`4 κ (|n| + √|n|)` term). -/
theorem symm_dmRelAgg_hasDerivWithinAt [NeZero N]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hmn : Fintype.card m ≤ Fintype.card n)
    {U Utilde : ℝ → Fin N → Matrix n n ℂ} {V Vtilde : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) (hUVt : IsDUMSol H G κ Utilde Vtilde)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hUsym : ∀ a b, ⟪U t a, U t b⟫_ℂ = ⟪U t b, U t a⟫_ℂ)
    (hUtsym : ∀ a b, ⟪Utilde t a, Utilde t b⟫_ℂ = ⟪Utilde t b, Utilde t a⟫_ℂ)
    (hVsym : ∀ a b, ⟪V t a, V t b⟫_ℂ = ⟪V t b, V t a⟫_ℂ)
    (hVtsym : ∀ a b, ⟪Vtilde t a, Vtilde t b⟫_ℂ = ⟪Vtilde t b, Vtilde t a⟫_ℂ) :
    let M := max (dmTotalAgg (U t) (V t)) (dmTotalAgg (Utilde t) (Vtilde t))
    let F := dmRelAgg (U t) (Utilde t) (V t) (Vtilde t)
    ∃ dF : ℝ,
      HasDerivWithinAt (fun s ↦ dmRelAgg (U s) (Utilde s) (V s) (Vtilde s)) dF (Set.Ici t) t ∧
      dF ≤ (-2 * (Fintype.card m : ℝ) * κ + max (dmFreqDiam H) (dmFreqDiam G)) * F +
        κ * (8 * (Fintype.card n : ℝ) + 18) * M * F +
        20 * κ * M ^ 2 * F := by
  intro M F
  have hasymU : ∀ a b c d : Fin N,
      ‖(⟪U t a, U t b⟫_ℂ - ⟪U t b, U t a⟫_ℂ + ⟪U t c, U t d⟫_ℂ - ⟪U t d, U t c⟫_ℂ) -
        (⟪Utilde t a, Utilde t b⟫_ℂ - ⟪Utilde t b, Utilde t a⟫_ℂ +
          ⟪Utilde t c, Utilde t d⟫_ℂ - ⟪Utilde t d, Utilde t c⟫_ℂ)‖ ≤
        0 * dmSkewDiff (U t) (Utilde t) :=
    fun a b c d ↦ by simp [hUsym a b, hUsym c d, hUtsym a b, hUtsym c d]
  have hasymV : ∀ a b c d : Fin N,
      ‖(⟪V t a, V t b⟫_ℂ - ⟪V t b, V t a⟫_ℂ + ⟪V t c, V t d⟫_ℂ - ⟪V t d, V t c⟫_ℂ) -
        (⟪Vtilde t a, Vtilde t b⟫_ℂ - ⟪Vtilde t b, Vtilde t a⟫_ℂ +
          ⟪Vtilde t c, Vtilde t d⟫_ℂ - ⟪Vtilde t d, Vtilde t c⟫_ℂ)‖ ≤
        0 * dmSkewDiff (V t) (Vtilde t) :=
    fun a b c d ↦ by simp [hVsym a b, hVsym c d, hVtsym a b, hVtsym c d]
  obtain ⟨ddU, hddU, hdU_le⟩ := dmDiffU_param_bound hκ hUV hUVt ht hasymV
  obtain ⟨ddV, hddV, hdV_le⟩ := dmDiffU_param_bound hκ
    (isDUMSol_swap hUV) (isDUMSol_swap hUVt) ht hasymU
  obtain ⟨dSU, hdSU, hsU_le⟩ := dmSkewDiffU_param_bound hκ hUV hUVt ht hasymV
  obtain ⟨dSV, hdSV, hsV_le⟩ := dmSkewDiffU_param_bound hκ
    (isDUMSol_swap hUV) (isDUMSol_swap hUVt) ht hasymU
  have hM_swap : max (dmTotalAgg (V t) (U t)) (dmTotalAgg (Vtilde t) (Utilde t)) = M := by
    dsimp [M]; rw [dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def, dmTotalAgg_def]
    congr 1 <;> ring
  rw [hM_swap] at hdV_le hsV_le
  refine ⟨ddU + ddV + dSU + dSV,
    (((hddU.add hddV).add hdSU).add hdSV).congr
      (fun s _ ↦ (dmRelAgg_def (U s) (Utilde s) (V s) (Vtilde s)).symm)
      (dmRelAgg_def (U t) (Utilde t) (V t) (Vtilde t)).symm, ?_⟩
  have hM_nn : 0 ≤ M := (dmTotalAgg_nonneg' (U t) (V t)).trans (le_max_left _ _)
  have hpoly := lemma4_2_poly_bound (DG := dmFreqDiam G) hκ le_rfl
    (Nat.cast_nonneg (Fintype.card m)) (Nat.cast_le.mpr hmn)
    (dmFreqDiam_nonneg' H) hM_nn (dmDiff_nonneg' (U t) (Utilde t))
    (dmDiff_nonneg' (V t) (Vtilde t)) (dmSkewDiff_nonneg' (U t) (Utilde t))
    (dmSkewDiff_nonneg' (V t) (Vtilde t))
  dsimp [F]
  rw [dmRelAgg_def]
  linarith

/-! ### Velocity Synchronization (`Eq. (4.22)`) and Phase-Locked Ansatz (`Remark 4.3`) -/

omit [DecidableEq n] [DecidableEq m] in
/-- Normalized right-invariant velocity `i U̇_j U_jᴴ` (`Eq. (4.22)`). -/
noncomputable def dumNormVelU (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) : Matrix n n ℂ :=
  Complex.I • (dumRhsU H κ U V j * (U j)ᴴ)

omit [DecidableEq n] [DecidableEq m] in
theorem dumNormVelU_def (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumNormVelU H κ U V j = Complex.I • (dumRhsU H κ U V j * (U j)ᴴ) := by rfl

omit [DecidableEq n] [DecidableEq m] in
/-- Normalized right-invariant velocity `i V̇_j V_jᴴ` (`Eq. (4.22)`). -/
noncomputable def dumNormVelV (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) : Matrix m m ℂ :=
  Complex.I • (dumRhsV G κ U V j * (V j)ᴴ)

omit [DecidableEq n] [DecidableEq m] in
theorem dumNormVelV_def (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumNormVelV G κ U V j = Complex.I • (dumRhsV G κ U V j * (V j)ᴴ) := by rfl

omit [DecidableEq n] [DecidableEq m] in
private lemma sqrt_natCast_le_natCast (d : ℕ) : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (d : ℝ) := Real.sqrt_sq (by positivity)

/-- Pointwise right-invariant velocity bound `‖U̇_j U_jᴴ - Ũ̇_j Ũ_jᴴ‖_F ≤ 2 κ (|m| + |n|) F`. -/
theorem norm_dumRhs_mul_conjTranspose_sub_le [NeZero N]
    (H : Fin N → Matrix n n ℂ) {κ : ℝ} (hκ : 0 ≤ κ)
    {U Utilde : Fin N → Matrix n n ℂ} {V Vtilde : Fin N → Matrix m m ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup n ℂ)
    (hUt : ∀ i, Utilde i ∈ Matrix.unitaryGroup n ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup m ℂ) (j : Fin N) :
    ‖dumRhsU H κ U V j * (U j)ᴴ - dumRhsU H κ Utilde Vtilde j * (Utilde j)ᴴ‖ ≤
      2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) * dmRelAgg U Utilde V Vtilde := by
  have hUj : U j * (U j)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU j)
  have hUtj : Utilde j * (Utilde j)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hUt j)
  have hexp : ∀ (W : Fin N → Matrix n n ℂ) (Z : Fin N → Matrix m m ℂ),
      W j * (W j)ᴴ = 1 →
      dumRhsU H κ W Z j * (W j)ᴴ = -(Complex.I • H j) +
        ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Z j, Z k⟫_ℂ • (W k * (W j)ᴴ) - ⟪Z k, Z j⟫_ℂ • (W j * (W k)ᴴ)) :=
    fun W Z hWj ↦ by
      rw [dumRhsU_def, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, hWj,
        Matrix.mul_one, smul_smul, Matrix.smul_mul, Matrix.sum_mul]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (W j * (W k)ᴴ),
        hWj, Matrix.mul_one]
  rw [hexp U V hUj, hexp Utilde Vtilde hUtj]
  have hcancel : (-(Complex.I • H j) + ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ))) -
      (-(Complex.I • H j) + ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪Vtilde j, Vtilde k⟫_ℂ • (Utilde k * (Utilde j)ᴴ) -
          ⟪Vtilde k, Vtilde j⟫_ℂ • (Utilde j * (Utilde k)ᴴ))) =
      ((κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
        ((⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ) - ⟪Vtilde j, Vtilde k⟫_ℂ • (Utilde k * (Utilde j)ᴴ)) -
          (⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ) -
            ⟪Vtilde k, Vtilde j⟫_ℂ • (Utilde j * (Utilde k)ᴴ))) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by abel
  rw [hcancel]
  have hV_inner : ∀ a b, ‖⟪V a, V b⟫_ℂ‖ ≤ (Fintype.card m : ℝ) := fun a b ↦ by
    classical
    refine (norm_inner_le_norm _ _).trans ?_
    have hsq : (‖V a‖ * ‖V b‖) ^ 2 = (Fintype.card m : ℝ) ^ 2 := by
      rw [mul_pow, unitary_norm_sq (hV a), unitary_norm_sq (hV b), sq]
    exact ((sq_eq_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq).le
  have hUt_rel : ∀ x y, ‖Utilde x * (Utilde y)ᴴ‖ ≤ (Fintype.card n : ℝ) := fun x y ↦ by
    have hmem_rel : Utilde x * (Utilde y)ᴴ ∈ Matrix.unitaryGroup n ℂ :=
      mul_mem (hUt x) (Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hUt y)))
    have h1 : ‖Utilde x * (Utilde y)ᴴ‖ = Real.sqrt (Fintype.card n : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [unitary_norm_sq hmem_rel, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [h1]; exact sqrt_natCast_le_natCast _
  have hterm : ∀ a b x y : Fin N,
      ‖⟪V a, V b⟫_ℂ • (U x * (U y)ᴴ) - ⟪Vtilde a, Vtilde b⟫_ℂ • (Utilde x * (Utilde y)ᴴ)‖ ≤
        ((Fintype.card m : ℝ) + Fintype.card n) * dmRelAgg U Utilde V Vtilde :=
    fun a b x y ↦ by
      have hdU : ‖U x * (U y)ᴴ - Utilde x * (Utilde y)ᴴ‖ ≤ dmDiff U Utilde := by
        rw [dmDiff_def]
        exact Finset.le_sup'
          (fun q : Fin N × Fin N ↦ ‖U q.1 * (U q.2)ᴴ - Utilde q.1 * (Utilde q.2)ᴴ‖)
          (Finset.mem_univ (x, y))
      have hsV : ‖⟪V a, V b⟫_ℂ - ⟪Vtilde a, Vtilde b⟫_ℂ‖ ≤ dmSkewDiff V Vtilde := by
        rw [dmSkewDiff_def]
        exact Finset.le_sup'
          (fun q : Fin N × Fin N ↦ ‖⟪V q.1, V q.2⟫_ℂ - ⟪Vtilde q.1, Vtilde q.2⟫_ℂ‖)
          (Finset.mem_univ (a, b))
      have hdV_nn : 0 ≤ dmDiff V Vtilde := by
        rw [dmDiff_def]
        exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
      have hsU_nn : 0 ≤ dmSkewDiff U Utilde := by
        rw [dmSkewDiff_def]
        exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin N), 0)) (norm_nonneg _)
      have hdU_nn : 0 ≤ dmDiff U Utilde := (norm_nonneg _).trans hdU
      have hsV_nn : 0 ≤ dmSkewDiff V Vtilde := (norm_nonneg _).trans hsV
      refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
      have h1 := mul_le_mul (hV_inner a b) hdU (norm_nonneg _) (Nat.cast_nonneg _)
      have h2 := mul_le_mul hsV (hUt_rel x y) (norm_nonneg _) hsV_nn
      rw [dmRelAgg_def]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card m),
        Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
  refine (norm_smul_inv_card_sum_le κ hκ _
    (2 * ((Fintype.card m : ℝ) + Fintype.card n) * dmRelAgg U Utilde V Vtilde) fun k ↦ ?_).trans_eq
    (by ring)
  exact (norm_sub_le _ _).trans (by linarith [hterm j k k j, hterm k j j k])

/-- `Eq. (4.22)`: normalized velocity synchronization bounds
`‖i U̇_j U_jᴴ - i Ũ̇_j Ũ_jᴴ‖_F ≤ 2 κ (|m| + |n|) F` and
`‖i V̇_j V_jᴴ - i Ṽ̇_j Ṽ_jᴴ‖_F ≤ 2 κ (|m| + |n|) F`. -/
theorem norm_dumNormVel_sub_le [NeZero N]
    (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) {κ : ℝ} (hκ : 0 ≤ κ)
    {U Utilde : Fin N → Matrix n n ℂ} {V Vtilde : Fin N → Matrix m m ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup n ℂ)
    (hUt : ∀ i, Utilde i ∈ Matrix.unitaryGroup n ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup m ℂ)
    (hVt : ∀ i, Vtilde i ∈ Matrix.unitaryGroup m ℂ) (j : Fin N) :
    ‖dumNormVelU H κ U V j - dumNormVelU H κ Utilde Vtilde j‖ ≤
      2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) * dmRelAgg U Utilde V Vtilde ∧
    ‖dumNormVelV G κ U V j - dumNormVelV G κ Utilde Vtilde j‖ ≤
      2 * κ * ((Fintype.card m : ℝ) + Fintype.card n) * dmRelAgg U Utilde V Vtilde := by
  constructor
  · rw [dumNormVelU_def, dumNormVelU_def, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    exact norm_dumRhs_mul_conjTranspose_sub_le H hκ hU hUt hV j
  · rw [dumNormVelV_def, dumNormVelV_def, dumRhsV_def, dumRhsV_def,
      ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    refine (norm_dumRhs_mul_conjTranspose_sub_le G hκ hV hVt hU j).trans_eq ?_
    rw [dmRelAgg_def, dmRelAgg_def]
    ring

private lemma frobeniusCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

attribute [local instance] frobeniusCompleteSpace in
private lemma exp_neg_I_smul_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {Γ : Matrix α α ℂ} (hΓ : Γᴴ = Γ) (t : ℝ) :
    NormedSpace.exp (t • (-(Complex.I • Γ))) ∈ Matrix.unitaryGroup α ℂ := by
  have hskew : (t • (-(Complex.I • Γ)))ᴴ = -(t • (-(Complex.I • Γ))) := by
    rw [Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I, hΓ,
      neg_smul, neg_neg, ← smul_neg, neg_neg]
  have hexp_conj : (NormedSpace.exp (t • (-(Complex.I • Γ))))ᴴ =
      NormedSpace.exp (-(t • (-(Complex.I • Γ)))) := by
    rw [← Matrix.exp_conjTranspose, hskew]
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose, hexp_conj]
  exact Matrix.exp_neg_mul_exp _

/-- Repaired `Remark 4.3`: algebraic characterization of Lohe rotating-frame
phase-locked profiles `(Uinf_i e^{-i Γ_U t}, Vinf_i e^{-i Γ_V t})`. -/
def IsLohePhaseLockedAnsatz
    (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (Uinf : Fin N → Matrix n n ℂ) (Vinf : Fin N → Matrix m m ℂ)
    (ΓU : Matrix n n ℂ) (ΓV : Matrix m m ℂ) : Prop :=
  (∀ i, Uinf i ∈ Matrix.unitaryGroup n ℂ) ∧
  (∀ i, Vinf i ∈ Matrix.unitaryGroup m ℂ) ∧
  ΓUᴴ = ΓU ∧ ΓVᴴ = ΓV ∧
  (∀ i, Uinf i * ΓU * (Uinf i)ᴴ = H i +
    (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
      (⟪Vinf i, Vinf k⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
        ⟪Vinf k, Vinf i⟫_ℂ • (Uinf i * (Uinf k)ᴴ))) ∧
  (∀ i, Vinf i * ΓV * (Vinf i)ᴴ = G i +
    (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
      (⟪Uinf i, Uinf k⟫_ℂ • (Vinf k * (Vinf i)ᴴ) -
        ⟪Uinf k, Uinf i⟫_ℂ • (Vinf i * (Vinf k)ᴴ)))

theorem isLohePhaseLockedAnsatz_iff
    (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (Uinf : Fin N → Matrix n n ℂ) (Vinf : Fin N → Matrix m m ℂ)
    (ΓU : Matrix n n ℂ) (ΓV : Matrix m m ℂ) :
    IsLohePhaseLockedAnsatz H G κ Uinf Vinf ΓU ΓV ↔
      (∀ i, Uinf i ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ i, Vinf i ∈ Matrix.unitaryGroup m ℂ) ∧
      ΓUᴴ = ΓU ∧ ΓVᴴ = ΓV ∧
      (∀ i, Uinf i * ΓU * (Uinf i)ᴴ = H i +
        (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Vinf i, Vinf k⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
            ⟪Vinf k, Vinf i⟫_ℂ • (Uinf i * (Uinf k)ᴴ))) ∧
      (∀ i, Vinf i * ΓV * (Vinf i)ᴴ = G i +
        (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Uinf i, Uinf k⟫_ℂ • (Vinf k * (Vinf i)ᴴ) -
            ⟪Uinf k, Uinf i⟫_ℂ • (Vinf i * (Vinf k)ᴴ))) := by rfl

attribute [local instance] frobeniusCompleteSpace in
private lemma dumRhsU_mul_right_unitary (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (Uinf : Fin N → Matrix n n ℂ) (Vinf : Fin N → Matrix m m ℂ)
    {EU : Matrix n n ℂ} (hEU : EU ∈ Matrix.unitaryGroup n ℂ)
    {EV : Matrix m m ℂ} (hEV : EV ∈ Matrix.unitaryGroup m ℂ) (i : Fin N) :
    dumRhsU H κ (fun k ↦ Uinf k * EU) (fun k ↦ Vinf k * EV) i =
      dumRhsU H κ Uinf Vinf i * EU := by
  have hEU_unit : EU * EUᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hEU
  have hEV_unit : EV * EVᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hEV
  have hinner : ∀ a b, ⟪Vinf a * EV, Vinf b * EV⟫_ℂ = ⟪Vinf a, Vinf b⟫_ℂ := fun a b ↦ by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.trace_mul_comm EVᴴ ((Vinf a)ᴴ * (Vinf b * EV)),
      ← Matrix.mul_assoc, Matrix.mul_assoc ((Vinf a)ᴴ * Vinf b) EV EVᴴ, hEV_unit, Matrix.mul_one]
  rw [dumRhsU_def, dumRhsU_def, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_assoc (H i) (Uinf i) EU, Matrix.smul_mul, Matrix.smul_mul, Matrix.sum_mul]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hinner i k, hinner k i, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
  congr 2
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (Uinf i) EU (EUᴴ * (Uinf k)ᴴ),
    ← Matrix.mul_assoc EU EUᴴ (Uinf k)ᴴ, hEU_unit, Matrix.one_mul,
    Matrix.mul_assoc (Uinf i * (Uinf k)ᴴ) (Uinf i) EU]

attribute [local instance] frobeniusCompleteSpace in
omit [DecidableEq m] in
private lemma alg_rotFrame_iff
    (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    {Uinf : Fin N → Matrix n n ℂ} (hUinf : ∀ i, Uinf i ∈ Matrix.unitaryGroup n ℂ)
    (Vinf : Fin N → Matrix m m ℂ) (ΓU : Matrix n n ℂ) (i : Fin N) :
    Uinf i * (-(Complex.I • ΓU)) = dumRhsU H κ Uinf Vinf i ↔
      Uinf i * ΓU * (Uinf i)ᴴ = H i +
        (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Vinf i, Vinf k⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
            ⟪Vinf k, Vinf i⟫_ℂ • (Uinf i * (Uinf k)ᴴ)) := by
  have hUi_r : Uinf i * (Uinf i)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hUinf i)
  have hUi_l : (Uinf i)ᴴ * Uinf i = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hUinf i)
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · intro heq
    have hmul := congrArg (fun X ↦ Complex.I • (X * (Uinf i)ᴴ)) heq
    have hlhs : Complex.I • ((Uinf i * (-(Complex.I • ΓU))) * (Uinf i)ᴴ) =
        Uinf i * ΓU * (Uinf i)ᴴ := by
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, smul_neg,
        smul_smul, hII, neg_smul, one_smul, neg_neg]
    have hrhs : Complex.I • (dumRhsU H κ Uinf Vinf i * (Uinf i)ᴴ) =
        H i + (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Vinf i, Vinf k⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
            ⟪Vinf k, Vinf i⟫_ℂ • (Uinf i * (Uinf k)ᴴ)) := by
      rw [dumRhsU_def, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.mul_assoc (H i) (Uinf i) (Uinf i)ᴴ, hUi_r, Matrix.mul_one,
        smul_add, smul_neg, smul_smul, hII, neg_smul, one_smul, neg_neg,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.sum_mul, smul_smul, smul_smul, mul_assoc]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc (Uinf i * (Uinf k)ᴴ) (Uinf i) (Uinf i)ᴴ, hUi_r, Matrix.mul_one]
    rwa [hlhs, hrhs] at hmul
  · intro heq
    have hmul := congrArg (fun X ↦ (-Complex.I) • (X * Uinf i)) heq
    have hlhs : (-Complex.I) • ((Uinf i * ΓU * (Uinf i)ᴴ) * Uinf i) =
        Uinf i * (-(Complex.I • ΓU)) := by
      rw [Matrix.mul_assoc (Uinf i * ΓU) (Uinf i)ᴴ (Uinf i), hUi_l, Matrix.mul_one,
        Matrix.mul_neg, Matrix.mul_smul, neg_smul]
    have hrhs : (-Complex.I) • ((H i + (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) • ∑ k : Fin N,
          (⟪Vinf i, Vinf k⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
            ⟪Vinf k, Vinf i⟫_ℂ • (Uinf i * (Uinf k)ᴴ))) * Uinf i) =
        dumRhsU H κ Uinf Vinf i := by
      rw [dumRhsU_def, Matrix.add_mul, smul_add, neg_smul, Matrix.smul_mul, smul_smul]
      have hcoef : (-Complex.I) * (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹) = (κ : ℂ) * (N : ℂ)⁻¹ := by
        calc (-Complex.I) * (Complex.I * (κ : ℂ) * (N : ℂ)⁻¹)
            = -(Complex.I * Complex.I) * ((κ : ℂ) * (N : ℂ)⁻¹) := by ring
          _ = (κ : ℂ) * (N : ℂ)⁻¹ := by rw [hII, neg_neg, one_mul]
      rw [hcoef, Matrix.sum_mul, smul_smul]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc (Uinf k) (Uinf i)ᴴ (Uinf i), hUi_l, Matrix.mul_one]
    rwa [hlhs, hrhs] at hmul

attribute [local instance] frobeniusCompleteSpace in
/-- Repaired `Remark 4.3`: for Hermitian `(H, G)` and `(Γ_U, Γ_V)` and unitary
profiles `(Uinf, Vinf)`, the rotating-frame trajectory `(Uinf_i e^{-i Γ_U t}, Vinf_i e^{-i Γ_V t})`
solves the DUM system `Eq. (4.1)` on `[0, ∞)` if and only if `IsLohePhaseLockedAnsatz` holds. -/
theorem isDUMSol_rotatingFrame_iff_phaseLocked
    {H : Fin N → Matrix n n ℂ} (hH : ∀ i, (H i)ᴴ = H i)
    {G : Fin N → Matrix m m ℂ} (hG : ∀ i, (G i)ᴴ = G i) (κ : ℝ)
    {Uinf : Fin N → Matrix n n ℂ} (hUinf : ∀ i, Uinf i ∈ Matrix.unitaryGroup n ℂ)
    {Vinf : Fin N → Matrix m m ℂ} (hVinf : ∀ i, Vinf i ∈ Matrix.unitaryGroup m ℂ)
    {ΓU : Matrix n n ℂ} (hΓU : ΓUᴴ = ΓU)
    {ΓV : Matrix m m ℂ} (hΓV : ΓVᴴ = ΓV) :
    IsDUMSol H G κ
        (fun t i ↦ Uinf i * NormedSpace.exp (t • (-(Complex.I • ΓU))))
        (fun t i ↦ Vinf i * NormedSpace.exp (t • (-(Complex.I • ΓV)))) ↔
      IsLohePhaseLockedAnsatz H G κ Uinf Vinf ΓU ΓV := by
  let EU : ℝ → Matrix n n ℂ := fun t ↦ NormedSpace.exp (t • (-(Complex.I • ΓU)))
  let EV : ℝ → Matrix m m ℂ := fun t ↦ NormedSpace.exp (t • (-(Complex.I • ΓV)))
  have hEU0 : EU 0 = 1 := by dsimp [EU]; rw [zero_smul, NormedSpace.exp_zero]
  have hEV0 : EV 0 = 1 := by dsimp [EV]; rw [zero_smul, NormedSpace.exp_zero]
  have hdU_rot : ∀ (t : ℝ) (i : Fin N),
      HasDerivWithinAt (fun s ↦ Uinf i * EU s)
        ((Uinf i * (-(Complex.I • ΓU))) * EU t) (Set.Ici 0) t := fun t i ↦ by
    have hexp := hasDerivAt_exp_smul_const' (-(Complex.I • ΓU)) t
    have hmul := (hasDerivAt_const t (Uinf i)).mul hexp
    refine hmul.hasDerivWithinAt.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]; rfl
  have hdV_rot : ∀ (t : ℝ) (i : Fin N),
      HasDerivWithinAt (fun s ↦ Vinf i * EV s)
        ((Vinf i * (-(Complex.I • ΓV))) * EV t) (Set.Ici 0) t := fun t i ↦ by
    have hexp := hasDerivAt_exp_smul_const' (-(Complex.I • ΓV)) t
    have hmul := (hasDerivAt_const t (Vinf i)).mul hexp
    refine hmul.hasDerivWithinAt.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]; rfl
  rw [isDUMSol_iff, isLohePhaseLockedAnsatz_iff]
  constructor
  · rintro ⟨_, _, _, _, hderiv⟩
    refine ⟨hUinf, hVinf, hΓU, hΓV, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← alg_rotFrame_iff H κ hUinf Vinf ΓU i]
      have hd1 := hasDerivWithinAt_pi.mp (hderiv 0 le_rfl).1 i
      have hd2 := hdU_rot 0 i
      have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 0 le_rfl) hd2 hd1
      simpa [hEU0, hEV0] using heq
    · rw [← alg_rotFrame_iff G κ hVinf Uinf ΓV i]
      have hd1 := hasDerivWithinAt_pi.mp (hderiv 0 le_rfl).2 i
      have hd2 := hdV_rot 0 i
      have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 0 le_rfl) hd2 hd1
      rw [dumRhsV_def] at heq
      simpa [hEU0, hEV0] using heq
  · rintro ⟨_, _, _, _, hplU, hplV⟩
    refine ⟨hH, hG,
      fun j ↦ by rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]; exact hUinf j,
      fun j ↦ by rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]; exact hVinf j,
      fun t ht ↦ ⟨hasDerivWithinAt_pi.mpr fun i ↦ ?_, hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩⟩
    · have halg := (alg_rotFrame_iff H κ hUinf Vinf ΓU i).mpr (hplU i)
      refine (hdU_rot t i).congr_deriv ?_
      rw [halg, ← dumRhsU_mul_right_unitary H κ Uinf Vinf
        (exp_neg_I_smul_mem_unitaryGroup hΓU t) (exp_neg_I_smul_mem_unitaryGroup hΓV t) i]
    · have halg := (alg_rotFrame_iff G κ hVinf Uinf ΓV i).mpr (hplV i)
      refine (hdV_rot t i).congr_deriv ?_
      rw [dumRhsV_def, halg, ← dumRhsU_mul_right_unitary G κ Vinf Uinf
        (exp_neg_I_smul_mem_unitaryGroup hΓV t) (exp_neg_I_smul_mem_unitaryGroup hΓU t) i]

end RelativeEstimates

end Papers.arxiv_2103_17029
