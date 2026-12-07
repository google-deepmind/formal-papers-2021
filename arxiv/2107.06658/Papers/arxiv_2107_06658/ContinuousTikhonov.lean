module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.RandomFeatureCov

import Mathlib.Analysis.RCLike.Basic

/-!
# Continuous-Time Tikhonov-Regularized Linear Inverse Problem (`arXiv:2107.06658`)

Formalizes Section 5.1.1 (`\label{ssec:ImpMarkCont}`, `\label{eq:J_rfrc}`, `\label{eq:lip}`)
and Section 8.5 (Appendix) (`\label{sec:ipderivation}`) of Matthew E. Levine and Andrew M. Stuart,
*A Framework for Machine Learning of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`):
exact quadratic expansion of `𝒥_T(C)`, normal-equation characterization `(Z + λ I) C*ᵀ = Y`,
and existence and uniqueness of the global minimizer `C* = ((Z + λ I)⁻¹ Y)ᵀ`.

## Main declarations

* `Papers.arxiv_2107_06658.tikhonovLoss`: continuous-time Tikhonov objective `\label{eq:J_rfrc}`.
* `Papers.arxiv_2107_06658.tikhonovLoss_add_sub`: exact quadratic expansion around `C`.
* `Papers.arxiv_2107_06658.isGlobalMin_tikhonovLoss_iff`: normal-equation characterization
  `(Z + λ I) C*ᵀ = Y` (`\label{eq:lip}`).
* `Papers.arxiv_2107_06658.existsUnique_globalMinimizer_tikhonovLoss`: unique global minimizer.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.1.1 (`\label{eq:J_rfrc}`, `\label{eq:lip}`) & Section 8.5 (Appendix)
  (`\label{sec:ipderivation}`): `tikhonovLoss`, `tikhonovLoss_add_sub`,
  `isGlobalMin_tikhonovLoss_iff`, `existsUnique_globalMinimizer_tikhonovLoss`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section ContinuousTikhonov

variable {dx D : ℕ}

/-- Continuous-time Tikhonov-regularized random-feature objective
`𝒥_T(C) = (2T)⁻¹ ∫₀ᵀ ‖y(t) - C φ(t)‖₂² dt + (λ / 2) ‖C‖_F²`
where `y(t) = ẋ(t) - f₀(x(t)) = m†(x(t))` (`\label{eq:J_rfrc}`, Section 8.5 (Appendix)). -/
def tikhonovLoss (φ : ℝ → EuclideanSpace ℝ (Fin D)) (y : ℝ → EuclideanSpace ℝ (Fin dx))
    (T lam : ℝ) (C : Matrix (Fin dx) (Fin D) ℝ) : ℝ :=
  (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖y t - C.toEuclideanLin (φ t)‖ ^ 2) +
    (lam / 2) * frobeniusNormSq C

/-- Definitional unfolding of `tikhonovLoss`. -/
theorem tikhonovLoss_def (φ : ℝ → EuclideanSpace ℝ (Fin D)) (y : ℝ → EuclideanSpace ℝ (Fin dx))
    (T lam : ℝ) (C : Matrix (Fin dx) (Fin D) ℝ) :
    tikhonovLoss φ y T lam C =
      (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖y t - C.toEuclideanLin (φ t)‖ ^ 2) +
        (lam / 2) * frobeniusNormSq C :=
  rfl

/-- Trace / Frobenius expansion of `T⁻¹ ∫₀ᵀ ‖C φ(t)‖² dt = ⟨C Z, C⟩_F`. -/
private theorem inv_mul_integral_norm_sq_toEuclideanLin {φ : ℝ → EuclideanSpace ℝ (Fin D)}
    {T : ℝ} (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T)) (C : Matrix (Fin dx) (Fin D) ℝ) :
    T⁻¹ * (∫ t in (0 : ℝ)..T, ‖C.toEuclideanLin (φ t)‖ ^ 2) =
      frobeniusInner (C * rfCovMatrix φ T) C := by
  have hint_prod (j k : Fin D) :
      IntervalIntegrable (fun t ↦ (φ t).ofLp j * (φ t).ofLp k) volume 0 T := by
    have hcj : ContinuousOn (fun t ↦ (φ t).ofLp j) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) j).comp_continuousOn hφ
    have hck : ContinuousOn (fun t ↦ (φ t).ofLp k) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) k).comp_continuousOn hφ
    exact (hcj.mul hck).intervalIntegrable
  have hnorm (t : ℝ) : ‖C.toEuclideanLin (φ t)‖ ^ 2 =
      ∑ i : Fin dx, ∑ j : Fin D, ∑ k : Fin D,
        (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hnorm]
  have hint1 (i : Fin dx) (j : Fin D) :
      IntervalIntegrable (fun t ↦ ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k))
        volume 0 T := by
    have heq : (fun t ↦ ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) =
        ∑ k : Fin D, fun t ↦ (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k) := by
      ext t; simp
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ (hint_prod j k).const_mul _
  have hint2 (i : Fin dx) :
      IntervalIntegrable
        (fun t ↦ ∑ j : Fin D, ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k))
        volume 0 T := by
    have heq : (fun t ↦ ∑ j : Fin D, ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) =
        ∑ j : Fin D, fun t ↦ ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k) := by
      ext t; simp
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint1 i j
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦
    ∑ j : Fin D, ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) fun i _ ↦ hint2 i]
  have hstep1 (i : Fin dx) :
      (∫ t in (0 : ℝ)..T, ∑ j : Fin D, ∑ k : Fin D,
          (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) =
        ∑ j : Fin D, ∑ k : Fin D,
          (C i j * C i k) * ∫ t in (0 : ℝ)..T, (φ t).ofLp j * (φ t).ofLp k := by
    rw [intervalIntegral.integral_finsetSum (f := fun j t ↦
      ∑ k : Fin D, (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) fun j _ ↦ hint1 i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun k t ↦
      (C i j * C i k) * ((φ t).ofLp j * (φ t).ofLp k)) fun k _ ↦ (hint_prod j k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hstep1]
  rw [frobeniusInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  simp only [Matrix.mul_apply, rfCovMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper: `T⁻¹ ∫₀ᵀ ⟪y(t), C φ(t)⟫ dt = ⟨C, Yᵀ⟩_F`. -/
private theorem inv_mul_integral_inner_toEuclideanLin {φ : ℝ → EuclideanSpace ℝ (Fin D)}
    {y : ℝ → EuclideanSpace ℝ (Fin dx)} {T : ℝ} (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (C : Matrix (Fin dx) (Fin D) ℝ) :
    T⁻¹ * (∫ t in (0 : ℝ)..T, ⟪y t, C.toEuclideanLin (φ t)⟫_ℝ) =
      frobeniusInner C (rfCrossMatrix φ y T)ᵀ := by
  have hint_prod (j : Fin D) (i : Fin dx) :
      IntervalIntegrable (fun t ↦ (φ t).ofLp j * (y t).ofLp i) volume 0 T := by
    have hcj : ContinuousOn (fun t ↦ (φ t).ofLp j) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) j).comp_continuousOn hφ
    have hci : ContinuousOn (fun t ↦ (y t).ofLp i) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (PiLp.continuous_apply 2 (fun _ : Fin dx ↦ ℝ) i).comp_continuousOn hy
    exact (hcj.mul hci).intervalIntegrable
  have hinner (t : ℝ) : ⟪y t, C.toEuclideanLin (φ t)⟫_ℝ =
      ∑ i : Fin dx, ∑ j : Fin D, C i j * ((φ t).ofLp j * (y t).ofLp i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]
  have hint1 (i : Fin dx) :
      IntervalIntegrable (fun t ↦ ∑ j : Fin D, C i j * ((φ t).ofLp j * (y t).ofLp i))
        volume 0 T := by
    have heq : (fun t ↦ ∑ j : Fin D, C i j * ((φ t).ofLp j * (y t).ofLp i)) =
        ∑ j : Fin D, fun t ↦ C i j * ((φ t).ofLp j * (y t).ofLp i) := by
      ext t; simp
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint_prod j i).const_mul _
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦
    ∑ j : Fin D, C i j * ((φ t).ofLp j * (y t).ofLp i)) fun i _ ↦ hint1 i]
  have hstep (i : Fin dx) :
      (∫ t in (0 : ℝ)..T, ∑ j : Fin D, C i j * ((φ t).ofLp j * (y t).ofLp i)) =
        ∑ j : Fin D, C i j * ∫ t in (0 : ℝ)..T, (φ t).ofLp j * (y t).ofLp i := by
    rw [intervalIntegral.integral_finsetSum (f := fun j t ↦
      C i j * ((φ t).ofLp j * (y t).ofLp i)) fun j _ ↦ (hint_prod j i).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hstep]
  rw [frobeniusInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply, rfCrossMatrix_apply]
  ring

/-- **Exact quadratic expansion of the continuous-time Tikhonov objective** (Section 8.5,
Appendix): for any `C, H ∈ ℝ^{dx × D}`, expanding `𝒥_T(C + H) - 𝒥_T(C)` isolates the
first-order variational term `⟨C (Z + λ I) - Yᵀ, H⟩_F` and the nonnegative quadratic form
`(1/2) (⟨H Z, H⟩_F + λ ‖H‖_F²)`. -/
theorem tikhonovLoss_add_sub {φ : ℝ → EuclideanSpace ℝ (Fin D)}
    {y : ℝ → EuclideanSpace ℝ (Fin dx)} {T lam : ℝ} (hT : 0 < T)
    (hφ : ContinuousOn φ (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (C H : Matrix (Fin dx) (Fin D) ℝ) :
    tikhonovLoss φ y T lam (C + H) - tikhonovLoss φ y T lam C =
      frobeniusInner (C * (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) -
        (rfCrossMatrix φ y T)ᵀ) H +
      (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖H.toEuclideanLin (φ t)‖ ^ 2) +
      (lam / 2) * frobeniusNormSq H := by
  have hCφ : ContinuousOn (fun t ↦ C.toEuclideanLin (φ t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact C.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hφ
  have hHφ : ContinuousOn (fun t ↦ H.toEuclideanLin (φ t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact H.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hφ
  have hy' : ContinuousOn y (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hint1 : IntervalIntegrable (fun t ↦ ‖y t - (C + H).toEuclideanLin (φ t)‖ ^ 2) volume 0 T :=
    ((hy'.sub (hCφ.add hHφ)).norm.pow 2).intervalIntegrable.congr fun t _ ↦ by
      simp [Matrix.toEuclideanLin, map_add]
  have hint2 : IntervalIntegrable (fun t ↦ ‖y t - C.toEuclideanLin (φ t)‖ ^ 2) volume 0 T :=
    ((hy'.sub hCφ).norm.pow 2).intervalIntegrable
  have hdiff_pt (t : ℝ) :
      ‖y t - (C + H).toEuclideanLin (φ t)‖ ^ 2 - ‖y t - C.toEuclideanLin (φ t)‖ ^ 2 =
        (2 * ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ -
          2 * ⟪y t, H.toEuclideanLin (φ t)⟫_ℝ) + ‖H.toEuclideanLin (φ t)‖ ^ 2 := by
    have hlin : (C + H).toEuclideanLin (φ t) = C.toEuclideanLin (φ t) + H.toEuclideanLin (φ t) := by
      simp [Matrix.toEuclideanLin]
    rw [hlin, sub_add_eq_sub_sub, norm_sub_sq_real, inner_sub_left]
    ring
  have hCC_int : IntervalIntegrable (fun t ↦ ‖C.toEuclideanLin (φ t)‖ ^ 2) volume 0 T :=
    (hCφ.norm.pow 2).intervalIntegrable
  have hCH_int : IntervalIntegrable
      (fun t ↦ ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) volume 0 T :=
    (hCφ.inner hHφ).intervalIntegrable
  have hyH_int : IntervalIntegrable (fun t ↦ ⟪y t, H.toEuclideanLin (φ t)⟫_ℝ) volume 0 T :=
    (hy'.inner hHφ).intervalIntegrable
  have hHH_int : IntervalIntegrable (fun t ↦ ‖H.toEuclideanLin (φ t)‖ ^ 2) volume 0 T :=
    (hHφ.norm.pow 2).intervalIntegrable
  have hsub_int :
      (∫ t in (0 : ℝ)..T, ‖y t - (C + H).toEuclideanLin (φ t)‖ ^ 2) -
        (∫ t in (0 : ℝ)..T, ‖y t - C.toEuclideanLin (φ t)‖ ^ 2) =
      2 * (∫ t in (0 : ℝ)..T, ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) -
        2 * (∫ t in (0 : ℝ)..T, ⟪y t, H.toEuclideanLin (φ t)⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, ‖H.toEuclideanLin (φ t)‖ ^ 2) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    simp_rw [hdiff_pt]
    rw [intervalIntegral.integral_add ((hCH_int.const_mul 2).sub (hyH_int.const_mul 2)) hHH_int,
      intervalIntegral.integral_sub (hCH_int.const_mul 2) (hyH_int.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hCH_frob : T⁻¹ * (∫ t in (0 : ℝ)..T, ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) =
      frobeniusInner (C * rfCovMatrix φ T) H := by
    have h1 := inv_mul_integral_norm_sq_toEuclideanLin hT.le hφ (C + H)
    have h2 := inv_mul_integral_norm_sq_toEuclideanLin hT.le hφ C
    have h3 := inv_mul_integral_norm_sq_toEuclideanLin hT.le hφ H
    have hlin_sq (t : ℝ) : ‖(C + H).toEuclideanLin (φ t)‖ ^ 2 =
        (‖C.toEuclideanLin (φ t)‖ ^ 2 +
          2 * ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) +
          ‖H.toEuclideanLin (φ t)‖ ^ 2 := by
      have hlin : (C + H).toEuclideanLin (φ t) =
          C.toEuclideanLin (φ t) + H.toEuclideanLin (φ t) := by
        simp [Matrix.toEuclideanLin]
      rw [hlin, norm_add_sq_real]
    simp_rw [hlin_sq] at h1
    rw [intervalIntegral.integral_add (hCC_int.add (hCH_int.const_mul 2)) hHH_int,
      intervalIntegral.integral_add hCC_int (hCH_int.const_mul 2),
      intervalIntegral.integral_const_mul] at h1
    have hsymm : frobeniusInner (H * rfCovMatrix φ T) C =
        frobeniusInner (C * rfCovMatrix φ T) H := by
      simp only [frobeniusInner_def, Matrix.mul_apply]
      have hZ := rfCovMatrix_transpose φ T
      calc
        ∑ i : Fin dx, ∑ j : Fin D, (∑ k : Fin D, H i k * rfCovMatrix φ T k j) * C i j
            = ∑ i : Fin dx, ∑ j : Fin D, ∑ k : Fin D, H i k * rfCovMatrix φ T k j * C i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul ..
        _ = ∑ i : Fin dx, ∑ k : Fin D, ∑ j : Fin D, H i k * rfCovMatrix φ T k j * C i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin dx, ∑ k : Fin D, (∑ j : Fin D, C i j * rfCovMatrix φ T j k) * H i k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hkj : rfCovMatrix φ T k j = rfCovMatrix φ T j k := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hZ j) k
          rw [hkj]; ring
    have hfrob_expand : frobeniusInner ((C + H) * rfCovMatrix φ T) (C + H) =
        frobeniusInner (C * rfCovMatrix φ T) C + 2 * frobeniusInner (C * rfCovMatrix φ T) H +
          frobeniusInner (H * rfCovMatrix φ T) H := by
      rw [Matrix.add_mul, ← hsymm]
      simp only [frobeniusInner_def, Matrix.add_apply]
      calc
        ∑ i : Fin dx, ∑ j : Fin D,
            ((C * rfCovMatrix φ T) i j + (H * rfCovMatrix φ T) i j) * (C i j + H i j)
            = ∑ i : Fin dx, ∑ j : Fin D,
                (((C * rfCovMatrix φ T) i j * C i j + (H * rfCovMatrix φ T) i j * H i j) +
                  ((C * rfCovMatrix φ T) i j * H i j + (H * rfCovMatrix φ T) i j * C i j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin dx, ∑ j : Fin D, (C * rfCovMatrix φ T) i j * C i j) +
              (∑ i : Fin dx, ∑ j : Fin D, (H * rfCovMatrix φ T) i j * H i j) +
              ((∑ i : Fin dx, ∑ j : Fin D, (C * rfCovMatrix φ T) i j * H i j) +
                (∑ i : Fin dx, ∑ j : Fin D, (H * rfCovMatrix φ T) i j * C i j)) := by
          simp only [Finset.sum_add_distrib]
        _ = _ := by
          have hEq : (∑ i : Fin dx, ∑ j : Fin D, (H * rfCovMatrix φ T) i j * C i j) =
              ∑ i : Fin dx, ∑ j : Fin D, (C * rfCovMatrix φ T) i j * H i j := hsymm
          linarith
    rw [hfrob_expand, ← h2, ← h3] at h1
    linarith
  have hyH_frob := inv_mul_integral_inner_toEuclideanLin hT.le hφ hy H
  have hnorm_frob := frobeniusNormSq_add_sub C H
  have hlin_frob :
      frobeniusInner (C * (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) -
        (rfCrossMatrix φ y T)ᵀ) H =
      frobeniusInner (C * rfCovMatrix φ T) H + lam * frobeniusInner C H -
        frobeniusInner H (rfCrossMatrix φ y T)ᵀ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    simp only [frobeniusInner_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc
      ∑ i : Fin dx, ∑ j : Fin D,
          ((C * rfCovMatrix φ T) i j + lam * C i j - (rfCrossMatrix φ y T)ᵀ i j) * H i j
          = ∑ i : Fin dx, ∑ j : Fin D,
              (((C * rfCovMatrix φ T) i j * H i j + lam * (C i j * H i j)) -
                H i j * (rfCrossMatrix φ y T)ᵀ i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin dx, ∑ j : Fin D, (C * rfCovMatrix φ T) i j * H i j) +
            lam * (∑ i : Fin dx, ∑ j : Fin D, C i j * H i j) -
            (∑ i : Fin dx, ∑ j : Fin D, H i j * (rfCrossMatrix φ y T)ᵀ i j) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [tikhonovLoss_def, tikhonovLoss_def]
  have h2T : (2 * T)⁻¹ = (2 : ℝ)⁻¹ * T⁻¹ := by rw [mul_inv]
  calc
    (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖y t - (C + H).toEuclideanLin (φ t)‖ ^ 2) +
        lam / 2 * frobeniusNormSq (C + H) -
        ((2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖y t - C.toEuclideanLin (φ t)‖ ^ 2) +
          lam / 2 * frobeniusNormSq C)
        = (2 * T)⁻¹ * ((∫ t in (0 : ℝ)..T, ‖y t - (C + H).toEuclideanLin (φ t)‖ ^ 2) -
            (∫ t in (0 : ℝ)..T, ‖y t - C.toEuclideanLin (φ t)‖ ^ 2)) +
          lam / 2 * (frobeniusNormSq (C + H) - frobeniusNormSq C) := by ring
    _ = (2 * T)⁻¹ * (2 * (∫ t in (0 : ℝ)..T, ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) -
            2 * (∫ t in (0 : ℝ)..T, ⟪y t, H.toEuclideanLin (φ t)⟫_ℝ) +
            (∫ t in (0 : ℝ)..T, ‖H.toEuclideanLin (φ t)‖ ^ 2)) +
          lam / 2 * (2 * frobeniusInner C H + frobeniusNormSq H) := by
      rw [hsub_int, hnorm_frob]
    _ = T⁻¹ * (∫ t in (0 : ℝ)..T, ⟪C.toEuclideanLin (φ t), H.toEuclideanLin (φ t)⟫_ℝ) -
          T⁻¹ * (∫ t in (0 : ℝ)..T, ⟪y t, H.toEuclideanLin (φ t)⟫_ℝ) +
          lam * frobeniusInner C H +
          (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖H.toEuclideanLin (φ t)‖ ^ 2) +
          lam / 2 * frobeniusNormSq H := by
      rw [h2T]; ring
    _ = _ := by
      rw [hCH_frob, hyH_frob, hlin_frob]; ring

/-- **Normal-equation characterization of global optimality for `tikhonovLoss`**
(Section 5.1.1 `\label{eq:lip}` and Section 8.5 (Appendix) `\label{sec:ipderivation}`):
for `T > 0`, `λ > 0`, and continuous `φ, y` on `[0, T]`, a matrix `C* ∈ ℝ^{dx × D}` is a global
minimizer of `tikhonovLoss φ y T lam` if and only if `(Z + λ I) C*ᵀ = Y`. -/
theorem isGlobalMin_tikhonovLoss_iff {φ : ℝ → EuclideanSpace ℝ (Fin D)}
    {y : ℝ → EuclideanSpace ℝ (Fin dx)} {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hφ : ContinuousOn φ (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (Cstar : Matrix (Fin dx) (Fin D) ℝ) :
    (∀ C : Matrix (Fin dx) (Fin D) ℝ,
        tikhonovLoss φ y T lam Cstar ≤ tikhonovLoss φ y T lam C) ↔
      (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) * Cstarᵀ =
        rfCrossMatrix φ y T := by
  let G := Cstar * (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) -
    (rfCrossMatrix φ y T)ᵀ
  have hG_iff : G = 0 ↔
      (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) * Cstarᵀ =
        rfCrossMatrix φ y T := by
    rw [show G = 0 ↔ Cstar * (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) =
        (rfCrossMatrix φ y T)ᵀ from sub_eq_zero]
    constructor
    · intro h
      have ht := congrArg Matrix.transpose h
      simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, rfCovMatrix_transpose, Matrix.transpose_transpose] at ht
      exact ht
    · intro h
      have ht := congrArg Matrix.transpose h
      simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, rfCovMatrix_transpose, Matrix.transpose_transpose] at ht
      exact ht
  rw [← hG_iff]
  constructor
  · intro hmin
    by_contra hGne
    have hGpos : 0 < frobeniusNormSq G :=
      lt_of_le_of_ne (frobeniusNormSq_nonneg G) (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hGne))
    set Q := (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ‖G.toEuclideanLin (φ t)‖ ^ 2) +
      (lam / 2) * frobeniusNormSq G with hQ_def
    have hQpos : 0 < Q :=
      lt_of_lt_of_le (mul_pos (half_pos hlam) hGpos)
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (by positivity))
          (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)))
    let s : ℝ := -(frobeniusNormSq G) / (2 * Q)
    have hsub := tikhonovLoss_add_sub (lam := lam) hT hφ hy Cstar (s • G)
    have hle : 0 ≤ tikhonovLoss φ y T lam (Cstar + s • G) - tikhonovLoss φ y T lam Cstar :=
      sub_nonneg.mpr (hmin (Cstar + s • G))
    rw [hsub] at hle
    have hlin_s : frobeniusInner G (s • G) = s * frobeniusNormSq G := by
      simp only [frobeniusInner_def, frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq_s : frobeniusNormSq (s • G) = s ^ 2 * frobeniusNormSq G := by
      simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_s : (∫ t in (0 : ℝ)..T, ‖(s • G).toEuclideanLin (φ t)‖ ^ 2) =
        s ^ 2 * ∫ t in (0 : ℝ)..T, ‖G.toEuclideanLin (φ t)‖ ^ 2 := by
      have hpt (t : ℝ) : ‖(s • G).toEuclideanLin (φ t)‖ ^ 2 =
          s ^ 2 * ‖G.toEuclideanLin (φ t)‖ ^ 2 := by
        have hsm : (s • G).toEuclideanLin (φ t) = s • G.toEuclideanLin (φ t) := by
          simp [Matrix.toEuclideanLin]
        rw [hsm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [hlin_s, hsq_s, hint_s] at hle
    have hneg : s * frobeniusNormSq G +
        (2 * T)⁻¹ * (s ^ 2 * ∫ t in (0 : ℝ)..T, ‖G.toEuclideanLin (φ t)‖ ^ 2) +
        lam / 2 * (s ^ 2 * frobeniusNormSq G) = -(frobeniusNormSq G) ^ 2 / (4 * Q) := by
      have hQeq : (2 * T)⁻¹ * (s ^ 2 * ∫ t in (0 : ℝ)..T, ‖G.toEuclideanLin (φ t)‖ ^ 2) +
          lam / 2 * (s ^ 2 * frobeniusNormSq G) = s ^ 2 * Q := by
        rw [hQ_def]; ring
      have hQne : Q ≠ 0 := hQpos.ne'
      calc
        s * frobeniusNormSq G +
            (2 * T)⁻¹ * (s ^ 2 * ∫ t in (0 : ℝ)..T, ‖G.toEuclideanLin (φ t)‖ ^ 2) +
            lam / 2 * (s ^ 2 * frobeniusNormSq G)
            = s * frobeniusNormSq G + s ^ 2 * Q := by linarith [hQeq]
        _ = -(frobeniusNormSq G) ^ 2 / (4 * Q) := by
          dsimp only [s]; field_simp; ring
    rw [hneg] at hle
    have hlt : -(frobeniusNormSq G) ^ 2 / (4 * Q) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hGpos)) (by positivity)
    exact not_lt_of_ge hle hlt
  · intro hG0 C
    have hsub := tikhonovLoss_add_sub (lam := lam) hT hφ hy Cstar (C - Cstar)
    rw [add_sub_cancel] at hsub
    have hzero : frobeniusInner G (C - Cstar) = 0 := by
      rw [hG0]; simp [frobeniusInner_def]
    have hnn1 : 0 ≤ (2 * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖(C - Cstar).toEuclideanLin (φ t)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ lam / 2 * frobeniusNormSq (C - Cstar) :=
      mul_nonneg (by positivity) (frobeniusNormSq_nonneg _)
    have hdiff_nn : 0 ≤ tikhonovLoss φ y T lam C - tikhonovLoss φ y T lam Cstar := by
      rw [hsub]; change 0 ≤ frobeniusInner G (C - Cstar) + _ + _; rw [hzero]; linarith
    linarith

/-- **Existence and uniqueness of the global minimizer of the continuous-time Tikhonov objective**
(Section 5.1.1 `\label{eq:lip}` and Section 8.5 (Appendix) `\label{sec:ipderivation}`):
for `T > 0`, `λ > 0`, and continuous `φ, y` on `[0, T]`, there is a unique global minimizer
`C* ∈ ℝ^{dx × D}` of `tikhonovLoss φ y T lam`, given explicitly by
`C* = ((Z + λ I)⁻¹ Y)ᵀ` and uniquely characterized by `(Z + λ I) C*ᵀ = Y`. -/
theorem existsUnique_globalMinimizer_tikhonovLoss {φ : ℝ → EuclideanSpace ℝ (Fin D)}
    {y : ℝ → EuclideanSpace ℝ (Fin dx)} {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hφ : ContinuousOn φ (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    ∃! Cstar : Matrix (Fin dx) (Fin D) ℝ,
      (∀ C : Matrix (Fin dx) (Fin D) ℝ,
        tikhonovLoss φ y T lam Cstar ≤ tikhonovLoss φ y T lam C) ∧
      (rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) * Cstarᵀ =
        rfCrossMatrix φ y T := by
  let M := rfCovMatrix φ T + lam • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hM : M.PosDef := posDef_rfCovMatrix_add_smul_one hT hlam hφ
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  let Cstar : Matrix (Fin dx) (Fin D) ℝ := (M⁻¹ * rfCrossMatrix φ y T)ᵀ
  have hnorm : M * Cstarᵀ = rfCrossMatrix φ y T := by
    simp only [Cstar, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
  refine ⟨Cstar, ⟨(isGlobalMin_tikhonovLoss_iff hT hlam hφ hy Cstar).mpr hnorm, hnorm⟩, ?_⟩
  rintro C ⟨_, hC⟩
  have hMC : M * Cᵀ = M * Cstarᵀ := hC.trans hnorm.symm
  have htr : Cᵀ = Cstarᵀ := by
    have := congrArg (fun X ↦ M⁻¹ * X) hMC
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul] using this
  simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose htr

end ContinuousTikhonov

end Papers.arxiv_2107_06658
