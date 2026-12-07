module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.RetractionTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Uniform Retraction Taylor and Gradient-Consistency Bounds

Combines `local_c3_retraction_taylor` and `local_grad_expRetraction_quad_bound` from
`RetractionTaylor` with uniform metric-distortion and Levi-Civita connection bounds along
`expRetraction` on a compact iterate region to establish `local_c3_retraction_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

section RetractionBounds

private lemma fderiv_negGrad_eq_negHess_plus_conn {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)}
    (hθ_pd : IsReformulatedParam θ.1)
    (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ) :
    let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
    let G : Ω → Ω := fun p ↦ -riemGradPenalized ρ β ζ Ψ x p.1 p.2
    let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
    fderiv ℝ G θ (ξS, ξη) =
      (fun l ↦ -h.1 l, fun r ↦ -h.2 r) +
        (fun l ↦ (1 / 2 : ℝ) •
          (ξS l * (θ.1 l)⁻¹ * (G θ).1 l + (G θ).1 l * (θ.1 l)⁻¹ * ξS l), 0) := by
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  let F : Ω → Ω := fun p ↦ riemGradPenalized ρ β ζ Ψ x p.1 p.2
  let G : Ω → Ω := fun p ↦ -riemGradPenalized ρ β ζ Ψ x p.1 p.2
  have hlc := riemHessPenalized_eq_leviCivita hK ρ β ζ Ψ x hθ_pd θ.2 ξS ξη
  have hF_diff : DifferentiableAt ℝ F θ :=
    (contDiffAt_riemGradPenalized hK ρ β ζ Ψ x (θ := θ) hθ_pd).differentiableAt (by decide)
  have hG_fderiv_eq : fderiv ℝ G θ = -fderiv ℝ F θ :=
    hF_diff.hasFDerivAt.neg.fderiv
  have hDG_apply : fderiv ℝ G θ (ξS, ξη) = -(fderiv ℝ F θ (ξS, ξη)) := by
    rw [hG_fderiv_eq]; exact neg_apply _ _
  let π₁ := ContinuousLinearMap.fst ℝ
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (K - 1) → ℝ)
  let π₂ := ContinuousLinearMap.snd ℝ
    (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (K - 1) → ℝ)
  have hproj1 : ∀ l : Fin K,
      fderiv ℝ (fun p : Ω ↦ (F p).1 l) θ (ξS, ξη) =
      (fderiv ℝ F θ (ξS, ξη)).1 l := by
    intro l
    let πl := ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) l
    have hc := (πl.comp π₁).hasFDerivAt.comp θ hF_diff.hasFDerivAt
    exact DFunLike.congr_fun hc.fderiv (ξS, ξη)
  have hproj2 : ∀ r : Fin (K - 1),
      fderiv ℝ (fun p : Ω ↦ (F p).2 r) θ (ξS, ξη) =
      (fderiv ℝ F θ (ξS, ξη)).2 r := by
    intro r
    let πr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K - 1) ↦ ℝ) r
    have hc := (πr.comp π₂).hasFDerivAt.comp θ hF_diff.hasFDerivAt
    exact DFunLike.congr_fun hc.fderiv (ξS, ξη)
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · rw [Prod.fst_add, Pi.add_apply]
    dsimp only
    have h1 : (fderiv ℝ G θ (ξS, ξη)).1 l = -(fderiv ℝ F θ (ξS, ξη)).1 l := by
      rw [hDG_apply]; rfl
    have hG_orig : (G θ).1 l = -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l := rfl
    rw [h1, ← hproj1 l, hlc.1 l, hG_orig]
    dsimp only [F]
    ext a b
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_mul, Matrix.mul_neg, smul_eq_mul]
    ring
  · rw [Prod.snd_add, Pi.add_apply]
    dsimp only [F]
    rw [Pi.zero_apply, add_zero]
    have h2 : (fderiv ℝ G θ (ξS, ξη)).2 r = -(fderiv ℝ F θ (ξS, ξη)).2 r := by
      rw [hDG_apply]; rfl
    rw [h2, ← hproj2 r, hlc.2 r]

private lemma metric_distortion_along_expRetraction {d K : ℕ}
    {C_l B_S B_η C_inv C_exp c_n : ℝ}
    (hcn_pos : 0 < c_n) (hCinv_pos : 0 < C_inv) (hCexp_ge1 : 1 ≤ C_exp)
    (hBexp : ∀ B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, ‖B‖ ≤ C_inv →
      ‖NormedSpace.exp B‖ ≤ C_exp)
    (hinv_le_Cinv : ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
      ∀ j : Fin K, ‖(θ.1 j)⁻¹‖ ≤ C_inv)
    (hnorm_equiv_low : ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
      ∀ (uS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (uη : Fin (K - 1) → ℝ),
        IsTangentVec uS → c_n * ‖(uS, uη)‖ ≤ riemNorm θ.1 uS uη)
    {θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)}
    (hθ : θ ∈ rtrIterateRegion d K C_l B_S B_η)
    (hθ_pd : IsReformulatedParam θ.1)
    {ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {ξη : Fin (K - 1) → ℝ}
    (hξS : IsTangentVec ξS) (hnorm_cn : riemNorm θ.1 ξS ξη < c_n)
    (wS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (wη : Fin (K - 1) → ℝ)
    (hwS : IsTangentVec wS) :
    let γ := expRetraction θ.1 θ.2 ξS ξη
    let C_met := ((K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2)) / c_n ^ 3 + 1
    riemNorm γ.1 wS wη ≤ (1 + C_met * riemNorm θ.1 ξS ξη) * riemNorm θ.1 wS wη := by
  let γ := expRetraction θ.1 θ.2 ξS ξη
  have hCexp_pos : 0 < C_exp := lt_of_lt_of_le zero_lt_one hCexp_ge1
  set C_met : ℝ :=
    ((K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2)) / c_n ^ 3 + 1
  have hCmet_pos : 0 < C_met := by positivity
  have hξ_le_one : ‖(ξS, ξη)‖ ≤ 1 := by
    have h1 := hnorm_equiv_low θ hθ ξS ξη hξS
    have h2 : c_n * ‖(ξS, ξη)‖ < c_n * 1 := by
      rw [mul_one]; exact lt_of_le_of_lt h1 hnorm_cn
    exact ((mul_lt_mul_iff_of_pos_left hcn_pos).mp h2).le
  have hstep_j : ∀ j : Fin K,
      ((γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j -
        (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace ≤
        ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
          ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
    intro j
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (θ.1 j)⁻¹ * ξS j
    have hA_norm : ‖A‖ ≤ C_inv * ‖(ξS, ξη)‖ :=
      le_trans (norm_mul_le _ _)
        (mul_le_mul (hinv_le_Cinv θ hθ j)
          (le_trans (norm_le_pi_norm ξS j) (le_max_left _ _))
          (norm_nonneg _) hCinv_pos.le)
    have hA_le1 : ‖A‖ ≤ C_inv := by
      nlinarith [hA_norm, hξ_le_one, hCinv_pos]
    have hE_diff : ‖NormedSpace.exp (-A) - 1‖ ≤ C_exp * ‖A‖ := by
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ ↦ NormedSpace.exp (t • (-A)))
        (f' := fun t : ℝ ↦ NormedSpace.exp (t • (-A)) * (-A))
        (fun t _ ↦ (hasDerivAt_exp_smul_matrix (-A) t).hasDerivWithinAt)
        (fun t ht ↦ by
          have htA_le : ‖t • (-A)‖ ≤ C_inv := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg ht.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) hA_le1
          exact le_trans (norm_mul_le _ _) (by
            rw [norm_neg]
            exact mul_le_mul_of_nonneg_right (hBexp (t • (-A)) htA_le) (norm_nonneg _)))
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      simpa [one_smul, zero_smul, NormedSpace.exp_zero] using hmvt
    have hγj_inv : (γ.1 j)⁻¹ = NormedSpace.exp (-A) * (θ.1 j)⁻¹ := by
      have hγj_eq : γ.1 j = θ.1 j * NormedSpace.exp A := by
        simp [γ, expRetraction_def, A]
      rw [hγj_eq, Matrix.mul_inv_rev, Matrix.exp_neg]
    have hinv_diff : ‖(γ.1 j)⁻¹ - (θ.1 j)⁻¹‖ ≤ C_exp * C_inv ^ 2 * ‖(ξS, ξη)‖ := by
      have hsub : (γ.1 j)⁻¹ - (θ.1 j)⁻¹ = (NormedSpace.exp (-A) - 1) * (θ.1 j)⁻¹ := by
        rw [hγj_inv, sub_mul, Matrix.one_mul]
      rw [hsub]
      calc ‖(NormedSpace.exp (-A) - 1) * (θ.1 j)⁻¹‖
          ≤ ‖NormedSpace.exp (-A) - 1‖ * ‖(θ.1 j)⁻¹‖ := norm_mul_le _ _
        _ ≤ (C_exp * (C_inv * ‖(ξS, ξη)‖)) * C_inv :=
            mul_le_mul (le_trans hE_diff (mul_le_mul_of_nonneg_left hA_norm hCexp_pos.le))
              (hinv_le_Cinv θ hθ j) (norm_nonneg _) (by positivity)
        _ = C_exp * C_inv ^ 2 * ‖(ξS, ξη)‖ := by ring
    have hγinv_norm : ‖(γ.1 j)⁻¹‖ ≤ C_exp * C_inv := by
      rw [hγj_inv]
      have hE_norm : ‖NormedSpace.exp (-A)‖ ≤ C_exp := hBexp (-A) (by rwa [norm_neg])
      exact le_trans (norm_mul_le _ _)
        (mul_le_mul hE_norm (hinv_le_Cinv θ hθ j) (norm_nonneg _) hCexp_pos.le)
    have hwj : ‖wS j‖ ≤ ‖(wS, wη)‖ := le_trans (norm_le_pi_norm wS j) (le_max_left _ _)
    have hmat_split :
        (γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j - (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j =
        ((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j * (γ.1 j)⁻¹ * wS j +
          (θ.1 j)⁻¹ * wS j * ((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j := by
      simp only [sub_mul, mul_sub]; abel
    have hmat_norm :
        ‖(γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j - (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j‖ ≤
          2 * C_inv ^ 3 * C_exp ^ 2 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
      rw [hmat_split]
      have ht1 : ‖((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j * (γ.1 j)⁻¹ * wS j‖ ≤
          C_inv ^ 3 * C_exp ^ 2 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
        calc ‖((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j * (γ.1 j)⁻¹ * wS j‖
            ≤ ‖((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j * (γ.1 j)⁻¹‖ * ‖wS j‖ := norm_mul_le _ _
          _ ≤ (‖((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j‖ * ‖(γ.1 j)⁻¹‖) * ‖wS j‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((‖(γ.1 j)⁻¹ - (θ.1 j)⁻¹‖ * ‖wS j‖) * ‖(γ.1 j)⁻¹‖) * ‖wS j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (((C_exp * C_inv ^ 2 * ‖(ξS, ξη)‖) * ‖(wS, wη)‖) *
                (C_exp * C_inv)) * ‖(wS, wη)‖ := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hinv_diff hwj (norm_nonneg _)
                (by positivity)) hγinv_norm (norm_nonneg _) (by positivity)) hwj
                (norm_nonneg _) (by positivity)
          _ = C_inv ^ 3 * C_exp ^ 2 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by ring
      have ht2 : ‖(θ.1 j)⁻¹ * wS j * ((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j‖ ≤
          C_inv ^ 3 * C_exp ^ 2 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
        calc ‖(θ.1 j)⁻¹ * wS j * ((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j‖
            ≤ ‖(θ.1 j)⁻¹ * wS j * ((γ.1 j)⁻¹ - (θ.1 j)⁻¹)‖ * ‖wS j‖ := norm_mul_le _ _
          _ ≤ (‖(θ.1 j)⁻¹ * wS j‖ * ‖(γ.1 j)⁻¹ - (θ.1 j)⁻¹‖) * ‖wS j‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((‖(θ.1 j)⁻¹‖ * ‖wS j‖) * ‖(γ.1 j)⁻¹ - (θ.1 j)⁻¹‖) * ‖wS j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ ((C_inv * ‖(wS, wη)‖) * (C_exp * C_inv ^ 2 * ‖(ξS, ξη)‖)) * ‖(wS, wη)‖ := by
              refine mul_le_mul (mul_le_mul (mul_le_mul (hinv_le_Cinv θ hθ j) hwj
                (norm_nonneg _) hCinv_pos.le) hinv_diff (norm_nonneg _) (by positivity)) hwj
                (norm_nonneg _) (by positivity)
          _ ≤ C_inv ^ 3 * C_exp ^ 2 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
              have hnn : 0 ≤ C_inv ^ 3 * ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by positivity
              nlinarith [sq_nonneg (C_exp - 1)]
      linarith [norm_add_le
        (((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j * (γ.1 j)⁻¹ * wS j)
        ((θ.1 j)⁻¹ * wS j * ((γ.1 j)⁻¹ - (θ.1 j)⁻¹) * wS j)]
    set D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j - (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ a : Fin (d + 1), D a a
        ≤ ∑ _a : Fin (d + 1), ‖D‖ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hrow : (D *ᵥ Pi.single a (1 : ℝ)) a = D a a := by simp [Matrix.mulVec]
          rw [← hrow]
          have h1 : |(D *ᵥ Pi.single a (1 : ℝ)) a| ≤ ‖D *ᵥ Pi.single a (1 : ℝ)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (D *ᵥ Pi.single a (1 : ℝ)) a
          have h2 := Matrix.linfty_opNorm_mulVec D (Pi.single a (1 : ℝ))
          rw [Pi.norm_single, norm_one, mul_one] at h2
          exact le_trans (le_abs_self _) (le_trans h1 h2)
      _ = ((d + 1 : ℕ) : ℝ) * ‖D‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
            ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hmat_norm
            (show (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by positivity)
          linarith only [h1]
  have hsum_diff :
      ∑ j : Fin K, ((γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j).trace ≤
        (∑ j : Fin K, ((θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace) +
          (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
            ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
    calc ∑ j : Fin K, ((γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j).trace
        = (∑ j : Fin K, ((θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace) +
            ∑ j : Fin K,
              ((γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j -
                (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.trace_sub]; ring
      _ ≤ (∑ j : Fin K, ((θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace) +
            (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
              ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
          refine add_le_add le_rfl ?_
          calc ∑ j : Fin K,
                ((γ.1 j)⁻¹ * wS j * (γ.1 j)⁻¹ * wS j -
                  (θ.1 j)⁻¹ * wS j * (θ.1 j)⁻¹ * wS j).trace
              ≤ ∑ _j : Fin K, ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
                  ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hstep_j j
            _ = (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
                  ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hinner_diff : riemInner γ.1 wS wS wη wη ≤
      riemInner θ.1 wS wS wη wη +
        (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
          ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by
    simp only [riemInner_def, spdInner_def]
    linarith [hsum_diff]
  have hcn_cube : c_n ^ 3 * (‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2) ≤
      riemNorm θ.1 ξS ξη * riemNorm θ.1 wS wη ^ 2 := by
    have h1 := hnorm_equiv_low θ hθ ξS ξη hξS
    have h2 := hnorm_equiv_low θ hθ wS wη hwS
    have hnn_w : 0 ≤ riemNorm θ.1 wS wη := by rw [riemNorm_def]; exact Real.sqrt_nonneg _
    have h2_sq : c_n ^ 2 * ‖(wS, wη)‖ ^ 2 ≤ riemNorm θ.1 wS wη ^ 2 := by
      calc c_n ^ 2 * ‖(wS, wη)‖ ^ 2 = (c_n * ‖(wS, wη)‖) ^ 2 := by ring
        _ ≤ riemNorm θ.1 wS wη ^ 2 := sq_le_sq.mpr (by
            rwa [abs_of_nonneg (mul_nonneg hcn_pos.le (norm_nonneg _)), abs_of_nonneg hnn_w])
    calc c_n ^ 3 * (‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2)
        = (c_n * ‖(ξS, ξη)‖) * (c_n ^ 2 * ‖(wS, wη)‖ ^ 2) := by ring
      _ ≤ riemNorm θ.1 ξS ξη * riemNorm θ.1 wS wη ^ 2 :=
          mul_le_mul h1 h2_sq (by positivity) (by rw [riemNorm_def]; exact Real.sqrt_nonneg _)
  have hmet_bound :
      (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
        ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 ≤
      C_met * riemNorm θ.1 ξS ξη * riemNorm θ.1 wS wη ^ 2 := by
    have hcn_ne : c_n ^ 3 ≠ 0 := (pow_pos hcn_pos 3).ne'
    dsimp only [C_met]
    have hdiv :
        (((K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2)) / c_n ^ 3) *
          (c_n ^ 3 * (‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2)) =
        (K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2) *
          ‖(ξS, ξη)‖ * ‖(wS, wη)‖ ^ 2 := by field_simp [hcn_ne]
    have hcoeff_nn :
        0 ≤ ((K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2)) / c_n ^ 3 :=
      by positivity
    have hmul := mul_le_mul_of_nonneg_left hcn_cube hcoeff_nn
    have hnn : 0 ≤ riemNorm θ.1 ξS ξη * riemNorm θ.1 wS wη ^ 2 :=
      mul_nonneg (by rw [riemNorm_def]; exact Real.sqrt_nonneg _) (sq_nonneg _)
    nlinarith only [hdiv, hmul, hnn]
  have hsq_le : riemInner γ.1 wS wS wη wη ≤
      ((1 + C_met * riemNorm θ.1 ξS ξη) * riemNorm θ.1 wS wη) ^ 2 := by
    have hbase : riemInner θ.1 wS wS wη wη = riemNorm θ.1 wS wη ^ 2 :=
      (Real.sq_sqrt (riemInner_nonneg hθ_pd hwS wη)).symm
    have hnn1 : 0 ≤ C_met * riemNorm θ.1 ξS ξη :=
      mul_nonneg hCmet_pos.le (by rw [riemNorm_def]; exact Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ riemNorm θ.1 wS wη ^ 2 := sq_nonneg _
    nlinarith only [hinner_diff, hmet_bound, hbase, hnn1, hnn2,
      sq_nonneg (C_met * riemNorm θ.1 ξS ξη)]
  simp only [riemNorm_def]
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Uniform third-order Taylor remainder bound for $f \circ R_\theta$ and local gradient-Hessian
consistency bound along the exponential retraction on a compact iterate region
`rtrIterateRegion d K C_l B_S B_η`. -/
theorem local_c3_retraction_bounds {d K m : ℕ} (hK : 1 ≤ K)
    (ρ β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hΨ : Ψ.PosDef)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {C_l B_S B_η : ℝ} (hCl_pos : 0 < C_l) :
    ∃ (r_loc L₃ C_lip C_grad : ℝ), 0 < r_loc ∧ 0 < L₃ ∧ 0 < C_lip ∧ 0 < C_grad ∧
      ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
        ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS → riemNorm θ.1 ξS ξη < r_loc →
          let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
          let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
          let fCur := -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
          let ms := rtrQuadModel fCur θ.1 (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) ξS
            (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) ξη
          let nextCand := expRetraction θ.1 θ.2 ξS ξη
          let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
          let gNext := riemGradPenalized ρ β ζ Ψ x nextCand.1 nextCand.2
          |fNext - ms| ≤ L₃ * riemNorm θ.1 ξS ξη ^ 3 ∧
          riemNorm nextCand.1 (fun l ↦ -gNext.1 l) (fun r ↦ -gNext.2 r) ≤
            C_lip * (riemNorm θ.1 (fun l ↦ -g.1 l - h.1 l) (fun r ↦ -g.2 r - h.2 r) +
              C_grad * (riemNorm θ.1 ξS ξη ^ 2 +
                riemNorm θ.1 ξS ξη * riemNorm θ.1 (fun l ↦ -g.1 l) (fun r ↦ -g.2 r))) := by
  have : NeZero K := ⟨by omega⟩
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  let K₀ := rtrIterateRegion d K C_l B_S B_η
  rcases K₀.eq_empty_or_nonempty with hK₀_empty | _
  · refine ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, fun θ hθ ↦ ?_⟩
    change θ ∈ K₀ at hθ; rw [hK₀_empty] at hθ; cases hθ
  have hK₀_compact : IsCompact K₀ := isCompact_rtrIterateRegion d K C_l B_S B_η
  obtain ⟨r_tay, L₃, hrtay_pos, hL₃_pos, htaylor⟩ :=
    local_c3_retraction_taylor hK ρ β ζ Ψ x (C_l := C_l) (B_S := B_S) (B_η := B_η) hCl_pos
  obtain ⟨r_grad, MG_max, hrgrad_pos, hMG_nonneg, hgrad_quad⟩ :=
    local_grad_expRetraction_quad_bound hK ρ β ζ Ψ x
      (C_l := C_l) (B_S := B_S) (B_η := B_η) hCl_pos
  obtain ⟨c_n, C_n, hcn_pos, hCn_pos, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  let G : Ω → Ω := fun p ↦ -riemGradPenalized ρ β ζ Ψ x p.1 p.2
  let invNormFn : Ω → ℝ := fun θ ↦ ∑ j : Fin K, ‖(θ.1 j)⁻¹‖
  have hinv_cont_j : ∀ j : Fin K, ContinuousOn (fun θ : Ω ↦ ‖(θ.1 j)⁻¹‖) K₀ := by
    intro j θ hθ
    have hpd := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
    have hS_j : ContDiffAt ℝ 3 (fun p : Ω ↦ p.1 j) θ :=
      (contDiff_apply ℝ (fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j).contDiffAt.comp
        θ contDiffAt_fst
    exact ((contDiffAt_matrix_inv_of_posDef (hpd j)).comp θ hS_j
      ).continuousAt.norm.continuousWithinAt
  have hinv_cont : ContinuousOn invNormFn K₀ := by
    have hgen : ∀ s : Finset (Fin K), ContinuousOn (fun θ : Ω ↦ ∑ j ∈ s, ‖(θ.1 j)⁻¹‖) K₀ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have heq : (fun θ : Ω ↦ ∑ j ∈ insert a s, ‖(θ.1 j)⁻¹‖) =
            fun θ ↦ ‖(θ.1 a)⁻¹‖ + ∑ j ∈ s, ‖(θ.1 j)⁻¹‖ := by
          funext θ; exact Finset.sum_insert ha
        rw [heq]
        exact (hinv_cont_j a).add ih
    exact hgen Finset.univ
  set C_inv : ℝ := max (sSup (invNormFn '' K₀)) 1
  have hCinv_pos : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinv_le_Cinv : ∀ θ ∈ K₀, ∀ j : Fin K, ‖(θ.1 j)⁻¹‖ ≤ C_inv := by
    intro θ hθ j
    have hbdd : BddAbove (invNormFn '' K₀) :=
      (hK₀_compact.image_of_continuousOn hinv_cont).bddAbove
    have hj_le : ‖(θ.1 j)⁻¹‖ ≤ invNormFn θ := by
      dsimp only [invNormFn]
      exact Finset.single_le_sum (f := fun l : Fin K ↦ ‖(θ.1 l)⁻¹‖)
        (fun l _ ↦ norm_nonneg _) (Finset.mem_univ j)
    exact le_trans hj_le (le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hθ)) (le_max_left _ _))
  have hexp_cont : Continuous (fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
      ‖(NormedSpace.exp A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖) :=
    (AnalyticOnNhd.continuous (fun A _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) A)).norm
  obtain ⟨C_exp_raw, hCexp_raw⟩ :=
    ((isCompact_closedBall (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) C_inv).image_of_continuousOn
      hexp_cont.continuousOn).bddAbove
  set C_exp : ℝ := max C_exp_raw 1
  have hCexp_ge1 : 1 ≤ C_exp := le_max_right _ _
  have hBexp : ∀ B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, ‖B‖ ≤ C_inv →
      ‖NormedSpace.exp B‖ ≤ C_exp := by
    intro B hB
    have hmem : B ∈ Metric.closedBall (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) C_inv := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hCexp_raw (Set.mem_image_of_mem _ hmem)) (le_max_left _ _)
  set C_met : ℝ :=
    ((K : ℝ) * ((d + 1 : ℕ) : ℝ) * (2 * C_inv ^ 3 * C_exp ^ 2)) / c_n ^ 3 + 1
  have hCmet_pos : 0 < C_met := by positivity
  set C_lip : ℝ := 1 + C_met
  have hClip_pos : 0 < C_lip := by positivity
  set C_grad : ℝ := C_n * ((MG_max + C_inv) / c_n ^ 2) + 1
  have hCgrad_pos : 0 < C_grad := by positivity
  set r_loc : ℝ := min (min r_tay r_grad) (min c_n 1)
  have hrloc_pos : 0 < r_loc :=
    lt_min (lt_min hrtay_pos hrgrad_pos) (lt_min hcn_pos zero_lt_one)
  refine ⟨r_loc, L₃, C_lip, C_grad, hrloc_pos, hL₃_pos, hClip_pos, hCgrad_pos, ?_⟩
  intro θ hθ ξS ξη hξS hnorm_lt
  have hθ_pd : IsReformulatedParam θ.1 := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
  have hnorm_tay : riemNorm θ.1 ξS ξη < r_tay :=
    lt_of_lt_of_le hnorm_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hnorm_grad : riemNorm θ.1 ξS ξη < r_grad :=
    lt_of_lt_of_le hnorm_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hnorm_cn : riemNorm θ.1 ξS ξη < c_n :=
    lt_of_lt_of_le hnorm_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hnorm_one : riemNorm θ.1 ξS ξη ≤ 1 :=
    (lt_of_lt_of_le hnorm_lt (le_trans (min_le_right _ _) (min_le_right _ _))).le
  have hcubic := htaylor θ hθ ξS ξη hξS hnorm_tay
  have hG_mvt := hgrad_quad θ hθ ξS ξη hξS hnorm_grad
  let γ := expRetraction θ.1 θ.2 ξS ξη
  have hγ_pd : IsReformulatedParam γ.1 := posDef_expRetraction hθ_pd θ.2 hξS ξη
  let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
  let negH : Ω := (fun l ↦ -h.1 l, fun r ↦ -h.2 r)
  let Γterm : Ω := (fun l ↦ (1 / 2 : ℝ) • (ξS l * (θ.1 l)⁻¹ * (G θ).1 l +
    (G θ).1 l * (θ.1 l)⁻¹ * ξS l), 0)
  have hH_lc : fderiv ℝ G θ (ξS, ξη) = negH + Γterm :=
    fderiv_negGrad_eq_negHess_plus_conn hK ρ β ζ Ψ x hθ_pd ξS ξη
  have hΓ_norm : ‖Γterm‖ ≤ C_inv * ‖(ξS, ξη)‖ * ‖G θ‖ := by
    dsimp only [Γterm]
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro l
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have h1 := norm_add_le (ξS l * (θ.1 l)⁻¹ * (G θ).1 l) ((G θ).1 l * (θ.1 l)⁻¹ * ξS l)
    have hm1 : ‖ξS l * (θ.1 l)⁻¹ * (G θ).1 l‖ ≤ ‖(ξS, ξη)‖ * C_inv * ‖G θ‖ := by
      calc ‖ξS l * (θ.1 l)⁻¹ * (G θ).1 l‖
          ≤ ‖ξS l * (θ.1 l)⁻¹‖ * ‖(G θ).1 l‖ := norm_mul_le _ _
        _ ≤ (‖ξS l‖ * ‖(θ.1 l)⁻¹‖) * ‖(G θ).1 l‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖(ξS, ξη)‖ * C_inv) * ‖G θ‖ :=
            mul_le_mul (mul_le_mul (le_trans (norm_le_pi_norm ξS l) (le_max_left _ _))
              (hinv_le_Cinv θ hθ l) (norm_nonneg _) (norm_nonneg _))
              (le_trans (norm_le_pi_norm (G θ).1 l) (le_max_left _ _))
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCinv_pos.le)
    have hm2 : ‖(G θ).1 l * (θ.1 l)⁻¹ * ξS l‖ ≤ ‖(ξS, ξη)‖ * C_inv * ‖G θ‖ := by
      calc ‖(G θ).1 l * (θ.1 l)⁻¹ * ξS l‖
          ≤ ‖(G θ).1 l * (θ.1 l)⁻¹‖ * ‖ξS l‖ := norm_mul_le _ _
        _ ≤ (‖(G θ).1 l‖ * ‖(θ.1 l)⁻¹‖) * ‖ξS l‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖G θ‖ * C_inv) * ‖(ξS, ξη)‖ :=
            mul_le_mul (mul_le_mul (le_trans (norm_le_pi_norm (G θ).1 l) (le_max_left _ _))
              (hinv_le_Cinv θ hθ l) (norm_nonneg _) (norm_nonneg _))
              (le_trans (norm_le_pi_norm ξS l) (le_max_left _ _))
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCinv_pos.le)
        _ = ‖(ξS, ξη)‖ * C_inv * ‖G θ‖ := by ring
    linarith
  have hnorm_ret_le :
      ∀ (wS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (wη : Fin (K - 1) → ℝ),
        IsTangentVec wS →
        riemNorm γ.1 wS wη ≤ (1 + C_met * riemNorm θ.1 ξS ξη) * riemNorm θ.1 wS wη :=
    fun wS wη hwS ↦
      metric_distortion_along_expRetraction hcn_pos hCinv_pos hCexp_ge1 hBexp hinv_le_Cinv
        (fun p hp uS uη huS ↦ (hnorm_equiv p hp uS uη huS).1)
        hθ hθ_pd hξS hnorm_cn wS wη hwS
  refine ⟨hcubic, ?_⟩
  have hΨ_symm : Ψ.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hΨ.1
  have hGγ_tan : IsTangentVec (G γ).1 := fun j ↦
    (isTangentVec_riemGradPenalized ρ β ζ hΨ_symm x hγ_pd γ.2 j).neg
  have hGθ_tan : IsTangentVec (G θ).1 := fun j ↦
    (isTangentVec_riemGradPenalized ρ β ζ hΨ_symm x hθ_pd θ.2 j).neg
  have hH_tan : IsTangentVec negH.1 := fun j ↦
    (isTangentVec_riemHessPenalized β ζ hΨ_symm x hθ_pd θ.2 hξS ξη j).neg
  have hstep1 := hnorm_ret_le (G γ).1 (G γ).2 hGγ_tan
  have hsum_tan : IsTangentVec (G θ + negH).1 :=
    fun j ↦ (hGθ_tan j).add (hH_tan j)
  have hdiff_tan : IsTangentVec (G γ - (G θ + negH)).1 :=
    fun j ↦ (hGγ_tan j).sub ((hGθ_tan j).add (hH_tan j))
  have htri_riem : riemNorm θ.1 (G γ).1 (G γ).2 ≤
      riemNorm θ.1 (G θ + negH).1 (G θ + negH).2 +
        riemNorm θ.1 (G γ - (G θ + negH)).1 (G γ - (G θ + negH)).2 := by
    have hsum1 : (G θ + negH).1 + (G γ - (G θ + negH)).1 = (G γ).1 := by
      ext l a b
      change (G θ + negH).1 l a b + ((G γ).1 l a b - (G θ + negH).1 l a b) = (G γ).1 l a b
      ring
    have hsum2 : (G θ + negH).2 + (G γ - (G θ + negH)).2 = (G γ).2 := by
      ext r; change (G θ + negH).2 r + ((G γ).2 r - (G θ + negH).2 r) = (G γ).2 r
      ring
    have h1 := riemNorm_add_le hθ_pd hsum_tan hdiff_tan
      (G θ + negH).2 (G γ - (G θ + negH)).2
    rwa [hsum1, hsum2] at h1
  have hdiff_riem : riemNorm θ.1 (G γ - (G θ + negH)).1 (G γ - (G θ + negH)).2 ≤
      C_n * ‖G γ - (G θ + negH)‖ := (hnorm_equiv θ hθ _ _ hdiff_tan).2
  have hdiff_amb : ‖G γ - (G θ + negH)‖ ≤
      MG_max * ‖(ξS, ξη)‖ ^ 2 + C_inv * ‖(ξS, ξη)‖ * ‖G θ‖ := by
    have hsplit : G γ - (G θ + negH) = (G γ - (G θ + fderiv ℝ G θ (ξS, ξη))) + Γterm := by
      rw [hH_lc]; abel
    rw [hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add hG_mvt hΓ_norm)
  have h1_factor : 1 + C_met * riemNorm θ.1 ξS ξη ≤ 1 + C_met :=
    add_le_add le_rfl (mul_le_of_le_one_right hCmet_pos.le hnorm_one)
  have hnn_ξ : 0 ≤ riemNorm θ.1 ξS ξη := by rw [riemNorm_def]; exact Real.sqrt_nonneg _
  have hcn_sq : c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2 ≤ riemNorm θ.1 ξS ξη ^ 2 := by
    calc c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2 = (c_n * ‖(ξS, ξη)‖) ^ 2 := by ring
      _ ≤ riemNorm θ.1 ξS ξη ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (mul_nonneg hcn_pos.le (norm_nonneg _)), abs_of_nonneg hnn_ξ]
          exact (hnorm_equiv θ hθ ξS ξη hξS).1
  have hcn_sq2 : c_n ^ 2 * (‖(ξS, ξη)‖ * ‖G θ‖) ≤
      riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2 := by
    have hnn_G : 0 ≤ riemNorm θ.1 (G θ).1 (G θ).2 := by
      rw [riemNorm_def]; exact Real.sqrt_nonneg _
    calc c_n ^ 2 * (‖(ξS, ξη)‖ * ‖G θ‖)
        = (c_n * ‖(ξS, ξη)‖) * (c_n * ‖G θ‖) := by ring
      _ ≤ riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2 :=
          mul_le_mul (hnorm_equiv θ hθ ξS ξη hξS).1
            (hnorm_equiv θ hθ (G θ).1 (G θ).2 hGθ_tan).1
            (mul_nonneg hcn_pos.le (norm_nonneg (G θ))) hnn_ξ
  have hcn_sq_ne : c_n ^ 2 ≠ 0 := (sq_pos_of_pos hcn_pos).ne'
  have hrem_le : C_n * (MG_max * ‖(ξS, ξη)‖ ^ 2 + C_inv * ‖(ξS, ξη)‖ * ‖G θ‖) ≤
      C_grad * (riemNorm θ.1 ξS ξη ^ 2 +
        riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) := by
    have hsum_nn : 0 ≤ MG_max + C_inv := add_nonneg hMG_nonneg hCinv_pos.le
    have hdiv : ((MG_max + C_inv) / c_n ^ 2) *
        (c_n ^ 2 * (‖(ξS, ξη)‖ ^ 2 + ‖(ξS, ξη)‖ * ‖G θ‖)) =
        (MG_max + C_inv) * (‖(ξS, ξη)‖ ^ 2 + ‖(ξS, ξη)‖ * ‖G θ‖) := by field_simp [hcn_sq_ne]
    have hsum_ord : c_n ^ 2 * (‖(ξS, ξη)‖ ^ 2 + ‖(ξS, ξη)‖ * ‖G θ‖) ≤
        riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2 := by
      rw [mul_add]; exact add_le_add hcn_sq hcn_sq2
    have h1 : MG_max * ‖(ξS, ξη)‖ ^ 2 + C_inv * ‖(ξS, ξη)‖ * ‖G θ‖ ≤
        ((MG_max + C_inv) / c_n ^ 2) *
          (riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) := by
      calc MG_max * ‖(ξS, ξη)‖ ^ 2 + C_inv * ‖(ξS, ξη)‖ * ‖G θ‖
          ≤ (MG_max + C_inv) * (‖(ξS, ξη)‖ ^ 2 + ‖(ξS, ξη)‖ * ‖G θ‖) := by
            have h1' : 0 ≤ C_inv * ‖(ξS, ξη)‖ ^ 2 := by positivity
            have h2' : 0 ≤ MG_max * (‖(ξS, ξη)‖ * ‖G θ‖) := by positivity
            linarith
        _ = ((MG_max + C_inv) / c_n ^ 2) *
              (c_n ^ 2 * (‖(ξS, ξη)‖ ^ 2 + ‖(ξS, ξη)‖ * ‖G θ‖)) := hdiv.symm
        _ ≤ ((MG_max + C_inv) / c_n ^ 2) *
              (riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) :=
            mul_le_mul_of_nonneg_left hsum_ord (div_nonneg hsum_nn (sq_nonneg c_n))
    have hcoeff_le : C_n * ((MG_max + C_inv) / c_n ^ 2) ≤ C_grad := by
      dsimp only [C_grad]; linarith
    have hsq_nn :
        0 ≤ riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc C_n * (MG_max * ‖(ξS, ξη)‖ ^ 2 + C_inv * ‖(ξS, ξη)‖ * ‖G θ‖)
        ≤ C_n * (((MG_max + C_inv) / c_n ^ 2) *
            (riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2)) :=
          mul_le_mul_of_nonneg_left h1 hCn_pos.le
      _ = (C_n * ((MG_max + C_inv) / c_n ^ 2)) *
            (riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) := by
          ring
      _ ≤ C_grad *
            (riemNorm θ.1 ξS ξη ^ 2 + riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) :=
          mul_le_mul_of_nonneg_right hcoeff_le hsq_nn
  have hlin_eq : (G θ + negH).1 = (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l -
      (riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) := by
    ext l a b
    change -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l a b +
        -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l a b =
      -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l a b -
        (riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l a b
    exact (sub_eq_add_neg _ _).symm
  have hlin_eq2 : (G θ + negH).2 = (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r -
      (riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) := by
    ext r
    change -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r +
        -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r =
      -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r -
        (riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r
    exact (sub_eq_add_neg _ _).symm
  have hinner_bound : riemNorm θ.1 (G γ).1 (G γ).2 ≤
      riemNorm θ.1 (G θ + negH).1 (G θ + negH).2 +
        C_grad * (riemNorm θ.1 ξS ξη ^ 2 +
          riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2) :=
    le_trans htri_riem (add_le_add le_rfl
      (le_trans hdiff_riem (le_trans (mul_le_mul_of_nonneg_left hdiff_amb hCn_pos.le) hrem_le)))
  have hmul_lip : (1 + C_met * riemNorm θ.1 ξS ξη) * riemNorm θ.1 (G γ).1 (G γ).2 ≤
      C_lip * (riemNorm θ.1 (G θ + negH).1 (G θ + negH).2 +
        C_grad * (riemNorm θ.1 ξS ξη ^ 2 +
          riemNorm θ.1 ξS ξη * riemNorm θ.1 (G θ).1 (G θ).2)) := by
    have h1 : (1 + C_met * riemNorm θ.1 ξS ξη) * riemNorm θ.1 (G γ).1 (G γ).2 ≤
        C_lip * riemNorm θ.1 (G γ).1 (G γ).2 :=
      mul_le_mul_of_nonneg_right h1_factor (by rw [riemNorm_def]; exact Real.sqrt_nonneg _)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hinner_bound hClip_pos.le)
  have hfin := le_trans hstep1 hmul_lip
  rw [hlin_eq, hlin_eq2] at hfin
  exact hfin

end RetractionBounds

end Papers.arxiv_2104_14957
