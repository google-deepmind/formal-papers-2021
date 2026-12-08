module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.HardyBessel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Baouendi–Grushin Regularity and Cutoff Integration by Parts

Helper regularity lemmas across `{ξ = 0}` and coordinate-wise cutoff integration by parts for
the Baouendi–Grushin operator `\mathcal{L}_\gamma` on `ℝ^k × ℝ^l` for all `γ > 0`.
-/

public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient RealInnerProductSpace

private def xiNormSq (k l : ℕ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  ∑ i : Fin k, x (Fin.castAdd l i) ^ 2

private lemma xiNormSq_fderiv {k l : ℕ} (x : EuclideanSpace ℝ (Fin (k + l))) :
    HasFDerivAt (xiNormSq k l)
      (∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x := by
  have hsum : ∀ i : Fin k,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ y (Fin.castAdd l i) ^ 2)
        ((2 * x (Fin.castAdd l i)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x :=
    fun i ↦ by
      simpa [pow_two] using (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).hasFDerivAt.pow 2
  convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hsum i using 1
  ext y
  simp [xiNormSq]

private lemma xiNormSq_continuous (k l : ℕ) : Continuous (xiNormSq k l) := by
  unfold xiNormSq; fun_prop

private lemma xiNormSq_contDiff (k l : ℕ) : ContDiff ℝ 1 (xiNormSq k l) :=
  ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).contDiff.pow 2

private lemma xiNormSq_nonneg {k l : ℕ} (y : EuclideanSpace ℝ (Fin (k + l))) :
    0 ≤ xiNormSq k l y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma xiNormSq_const_along_zeta {k l : ℕ} (x : EuclideanSpace ℝ (Fin (k + l)))
    (j : Fin l) (t : ℝ) :
    xiNormSq k l (x + t • EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) = xiNormSq k l x := by
  simp only [xiNormSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : Fin.castAdd l i ≠ Fin.natAdd k j := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this; omega
  simp [PiLp.add_apply, PiLp.smul_apply, hne]

private lemma fderiv_coord_eq_inner_gradient' {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp

private lemma fderiv_coord_zero_of_const_along' {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hg : DifferentiableAt ℝ g x)
    (hconst : ∀ t : ℝ, g (x + t • EuclideanSpace.single i (1 : ℝ)) = g x) :
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  have h1 : HasDerivAt (g ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) 0 :=
    hfd.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (g ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ)) 0 0 := by
    have heq : (g ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ)) = fun _ ↦ g x :=
      funext hconst
    rw [heq]
    exact hasDerivAt_const (0 : ℝ) (g x)
  exact h1.unique h2

/-- Fréchet derivative of `y ↦ |ξ|^2γ * ξ_i` everywhere on `ℝ^k × ℝ^l` for `γ > 0`. -/
theorem hasFDerivAt_bgXiNormSq_rpow_mul_coord {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (i : Fin k) (x : EuclideanSpace ℝ (Fin (k + l))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
        (∑ i' : Fin k, y (Fin.castAdd l i') ^ 2) ^ γ * y (Fin.castAdd l i))
      (if 0 < ∑ i' : Fin k, x (Fin.castAdd l i') ^ 2 then
        (γ * (∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ (γ - 1) * x (Fin.castAdd l i)) •
          (∑ i' : Fin k, (2 * x (Fin.castAdd l i')) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
          (∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)
      else 0) x := by
  change HasFDerivAt (fun y ↦ xiNormSq k l y ^ γ * y (Fin.castAdd l i))
    (if 0 < xiNormSq k l x then
      (γ * xiNormSq k l x ^ (γ - 1) * x (Fin.castAdd l i)) •
        (∑ i' : Fin k, (2 * x (Fin.castAdd l i')) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
        xiNormSq k l x ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)
    else 0) x
  by_cases hξ : 0 < xiNormSq k l x
  · simp only [hξ, ↓reduceIte]
    have h1 : HasFDerivAt (fun y ↦ xiNormSq k l y ^ γ)
        ((γ * xiNormSq k l x ^ (γ - 1)) •
          ∑ i' : Fin k, (2 * x (Fin.castAdd l i')) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) x :=
      (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hξ.ne')).comp_hasFDerivAt x (xiNormSq_fderiv x)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ y (Fin.castAdd l i))
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).hasFDerivAt
    refine (h1.fun_mul h2).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [hξ, ↓reduceIte]
    have hξ0 : xiNormSq k l x = 0 := le_antisymm (not_lt.mp hξ) (xiNormSq_nonneg x)
    have hx_zero : ∀ i' : Fin k, x (Fin.castAdd l i') = 0 := fun i' ↦ by
      have hsq0 : x (Fin.castAdd l i') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hξ0 i' (Finset.mem_univ i')
      exact sq_eq_zero_iff.mp hsq0
    rw [hasFDerivAt_iff_tendsto]
    have hbound : ∀ y : EuclideanSpace ℝ (Fin (k + l)),
        ‖y - x‖⁻¹ * ‖xiNormSq k l y ^ γ * y (Fin.castAdd l i) -
            xiNormSq k l x ^ γ * x (Fin.castAdd l i) - 0‖ ≤
          ‖y - x‖ ^ (2 * γ) := by
      intro y
      rw [hx_zero i, mul_zero, sub_zero, sub_zero]
      by_cases hyx : y = x
      · subst hyx
        simp [hx_zero i, Real.zero_rpow (by linarith : 2 * γ ≠ 0)]
      · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have hξ_le : xiNormSq k l y ≤ ‖y - x‖ ^ 2 := by
          have h1 : xiNormSq k l y =
              ∑ i' : Fin k, (y (Fin.castAdd l i') - x (Fin.castAdd l i')) ^ 2 := by
            simp [xiNormSq, hx_zero]
          have h2 : ∑ i' : Fin k, (y (Fin.castAdd l i') - x (Fin.castAdd l i')) ^ 2 ≤
              ∑ p : Fin (k + l), (y p - x p) ^ 2 := by
            rw [Fin.sum_univ_add]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have h3 : ∑ p : Fin (k + l), (y p - x p) ^ 2 = ‖y - x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
          linarith
        have hy_le : |y (Fin.castAdd l i)| ≤ ‖y - x‖ := by
          rw [← sub_zero (y (Fin.castAdd l i)), ← hx_zero i]
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (y - x) (Fin.castAdd l i)
        have hprod_le : ‖xiNormSq k l y ^ γ * y (Fin.castAdd l i)‖ ≤
            (‖y - x‖ ^ 2) ^ γ * ‖y - x‖ := by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (xiNormSq_nonneg y) _)]
          exact mul_le_mul (Real.rpow_le_rpow (xiNormSq_nonneg y) hξ_le hγ.le) hy_le
            (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)
        have hpow_eq : (‖y - x‖ ^ 2) ^ γ * ‖y - x‖ = ‖y - x‖ ^ (2 * γ) * ‖y - x‖ := by
          rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1
        calc ‖y - x‖⁻¹ * ‖xiNormSq k l y ^ γ * y (Fin.castAdd l i)‖
            ≤ ‖y - x‖⁻¹ * (‖y - x‖ ^ (2 * γ) * ‖y - x‖) := by
              gcongr; exact hprod_le.trans_eq hpow_eq
          _ = ‖y - x‖ ^ (2 * γ) := by
              rw [mul_left_comm, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖ ^ (2 * γ)) (𝓝 x)
        (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (2 * γ)) 0 :=
        Real.continuousAt_rpow_const 0 (2 * γ) (Or.inr (by linarith))
      have ht0 : Tendsto (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖) (𝓝 x) (𝓝 0) := by
        have : Continuous (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖) := by fun_prop
        simpa using this.tendsto x
      simpa [Function.comp_def, Real.zero_rpow (by linarith : 2 * γ ≠ 0)] using hc.tendsto.comp ht0
    exact squeeze_zero (fun _ ↦ by positivity) hbound htend

/-- Global `C^1` regularity of `x ↦ |ξ|^{2γ} ξ_i` across `{ξ = 0}` for all `γ > 0`. -/
theorem contDiff_bgXiNormSq_rpow_mul_coord {k l : ℕ} {γ : ℝ} (hγ : 0 < γ) (i : Fin k) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
      (∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ * x (Fin.castAdd l i)) := by
  let D : EuclideanSpace ℝ (Fin (k + l)) → (EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] ℝ) :=
    fun x ↦ if 0 < xiNormSq k l x then
      (γ * xiNormSq k l x ^ (γ - 1) * x (Fin.castAdd l i)) •
        (∑ i' : Fin k, (2 * x (Fin.castAdd l i')) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
        xiNormSq k l x ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)
    else 0
  have hD_fd : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
      xiNormSq k l y ^ γ * y (Fin.castAdd l i)) (D x) x :=
    fun x ↦ hasFDerivAt_bgXiNormSq_rpow_mul_coord hγ i x
  have hξ_cont : Continuous (xiNormSq k l) := xiNormSq_continuous k l
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hξ : 0 < xiNormSq k l x
    · let D_pos : EuclideanSpace ℝ (Fin (k + l)) → (EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] ℝ) :=
        fun y ↦ (γ * xiNormSq k l y ^ (γ - 1) * y (Fin.castAdd l i)) •
          (∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
          xiNormSq k l y ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)
      have hev : D =ᶠ[𝓝 x] D_pos := by
        filter_upwards [(hξ_cont.isOpen_preimage _ isOpen_Ioi).mem_nhds hξ] with y hy
        dsimp [D, D_pos]
        split_ifs with hlt
        · rfl
        · exact absurd (Set.mem_Ioi.mp hy) hlt
      have hc_pos : ContinuousAt D_pos x := by
        have h1 : ContinuousAt (fun y ↦ xiNormSq k l y ^ (γ - 1)) x :=
          hξ_cont.continuousAt.rpow_const (Or.inl hξ.ne')
        have h2 : ContinuousAt (fun y ↦ xiNormSq k l y ^ γ) x :=
          hξ_cont.continuousAt.rpow_const (Or.inl hξ.ne')
        have h3 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
            ∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) x := by
          have hc3 : Continuous (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
              ∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
                EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) := by fun_prop
          exact hc3.continuousAt
        have h4 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
            γ * xiNormSq k l y ^ (γ - 1) * y (Fin.castAdd l i)) x :=
          ((continuousAt_const.mul h1).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).continuous.continuousAt)
        exact (h4.smul h3).add (h2.smul continuousAt_const)
      exact hc_pos.congr hev.symm
    · have hξ0 : xiNormSq k l x = 0 := le_antisymm (not_lt.mp hξ) (xiNormSq_nonneg x)
      have hDx0 : D x = 0 := by dsimp [D]; simp [hξ]
      rw [ContinuousAt, hDx0, tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ y : EuclideanSpace ℝ (Fin (k + l)),
          ‖D y‖ ≤ (2 * (k : ℝ) * γ + 1) * xiNormSq k l y ^ γ := by
        intro y
        by_cases hy : 0 < xiNormSq k l y
        · dsimp [D]
          simp only [hy, ↓reduceIte]
          have hcoord_le : ∀ i' : Fin k, |y (Fin.castAdd l i')| ≤ xiNormSq k l y ^ (1 / 2 : ℝ) :=
            fun i' ↦ by
              have hsq : y (Fin.castAdd l i') ^ 2 ≤ xiNormSq k l y :=
                Finset.single_le_sum (fun j _ ↦ sq_nonneg (y (Fin.castAdd l j)))
                  (Finset.mem_univ i')
              rw [← Real.sqrt_eq_rpow]
              exact Real.abs_le_sqrt hsq
          have hproj_le : ∀ i' : Fin k,
              ‖EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖ ≤ (1 : ℝ) := fun i' ↦
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v (Fin.castAdd l i')
          have hsum_le : ‖∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖ ≤
              2 * (k : ℝ) * xiNormSq k l y ^ (1 / 2 : ℝ) := by
            calc ‖∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
                  EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖
                ≤ ∑ i' : Fin k, ‖(2 * y (Fin.castAdd l i')) •
                    EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖ := norm_sum_le _ _
              _ ≤ ∑ _i' : Fin k, 2 * xiNormSq k l y ^ (1 / 2 : ℝ) := by
                  refine Finset.sum_le_sum fun i' _ ↦ ?_
                  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
                  calc 2 * |y (Fin.castAdd l i')| *
                        ‖EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖
                      ≤ 2 * xiNormSq k l y ^ (1 / 2 : ℝ) * 1 :=
                        mul_le_mul (mul_le_mul_of_nonneg_left (hcoord_le i') zero_le_two)
                          (hproj_le i') (norm_nonneg _) (by positivity)
                    _ = 2 * xiNormSq k l y ^ (1 / 2 : ℝ) := mul_one _
              _ = 2 * (k : ℝ) * xiNormSq k l y ^ (1 / 2 : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hpow_eq : xiNormSq k l y ^ (γ - 1) * xiNormSq k l y ^ (1 / 2 : ℝ) *
              xiNormSq k l y ^ (1 / 2 : ℝ) = xiNormSq k l y ^ γ := by
            rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
          have ht1 : ‖(γ * xiNormSq k l y ^ (γ - 1) * y (Fin.castAdd l i)) •
              (∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
                EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i'))‖ ≤
              2 * (k : ℝ) * γ * xiNormSq k l y ^ γ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ,
              abs_of_pos (Real.rpow_pos_of_pos hy _)]
            calc γ * xiNormSq k l y ^ (γ - 1) * |y (Fin.castAdd l i)| *
                  ‖∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
                    EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')‖
                ≤ γ * xiNormSq k l y ^ (γ - 1) * xiNormSq k l y ^ (1 / 2 : ℝ) *
                    (2 * (k : ℝ) * xiNormSq k l y ^ (1 / 2 : ℝ)) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (hcoord_le i) (by positivity))
                    hsum_le (norm_nonneg _) (by positivity)
              _ = 2 * (k : ℝ) * γ * (xiNormSq k l y ^ (γ - 1) *
                    xiNormSq k l y ^ (1 / 2 : ℝ) * xiNormSq k l y ^ (1 / 2 : ℝ)) := by ring
              _ = 2 * (k : ℝ) * γ * xiNormSq k l y ^ γ := by rw [hpow_eq]
          have ht2 : ‖xiNormSq k l y ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)‖ ≤
              xiNormSq k l y ^ γ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy _)]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hproj_le i)
              (Real.rpow_nonneg hy.le _)
          calc ‖(γ * xiNormSq k l y ^ (γ - 1) * y (Fin.castAdd l i)) •
                (∑ i' : Fin k, (2 * y (Fin.castAdd l i')) •
                  EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
                xiNormSq k l y ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)‖
              ≤ _ := norm_add_le _ _
            _ ≤ 2 * (k : ℝ) * γ * xiNormSq k l y ^ γ + xiNormSq k l y ^ γ := add_le_add ht1 ht2
            _ = (2 * (k : ℝ) * γ + 1) * xiNormSq k l y ^ γ := by ring
        · dsimp [D]
          simp only [hy, ↓reduceIte, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (xiNormSq_nonneg y) _)
      have htend : Tendsto (fun y ↦ (2 * (k : ℝ) * γ + 1) * xiNormSq k l y ^ γ) (𝓝 x) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ t ^ γ) 0 :=
          Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)
        have hcomp : Tendsto (fun y ↦ xiNormSq k l y ^ γ) (𝓝 x) (𝓝 0) := by
          simpa [Function.comp_def, hξ0, Real.zero_rpow hγ.ne'] using
            hc.tendsto.comp (hξ0 ▸ hξ_cont.continuousAt.tendsto)
        simpa using tendsto_const_nhds.mul hcomp
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ⟨D x, hD_fd x⟩, ?_⟩
  have hfun : (fderiv ℝ fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
      (∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ * x (Fin.castAdd l i)) = D :=
    funext fun x ↦ (hD_fd x).fderiv
  rwa [hfun]

/-- Fréchet derivative of `y ↦ |ξ|^{2(γ + 1)}` everywhere on `ℝ^k × ℝ^l` for `γ > 0`. -/
theorem hasFDerivAt_bgXiNormSq_rpow_add_one {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin (k + l))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
        (∑ i : Fin k, y (Fin.castAdd l i) ^ 2) ^ (γ + 1))
      (∑ i : Fin k, (2 * (γ + 1) * ((∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ *
          x (Fin.castAdd l i))) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x := by
  change HasFDerivAt (fun y ↦ xiNormSq k l y ^ (γ + 1))
    (∑ i : Fin k, (2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) •
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x
  by_cases hξ : 0 < xiNormSq k l x
  · have h1 := (Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hξ.ne')).comp_hasFDerivAt x
      (xiNormSq_fderiv x)
    rw [add_sub_cancel_right] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hξ0 : xiNormSq k l x = 0 := le_antisymm (not_lt.mp hξ) (xiNormSq_nonneg x)
    have hx_zero : ∀ i' : Fin k, x (Fin.castAdd l i') = 0 := fun i' ↦ by
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg (x (Fin.castAdd l j))).mp hξ0 i' (Finset.mem_univ i')
      exact sq_eq_zero_iff.mp hsq0
    have hDx0 : (∑ i : Fin k, (2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) •
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hx_zero i]
    rw [hDx0, hasFDerivAt_iff_tendsto]
    have hbound : ∀ y : EuclideanSpace ℝ (Fin (k + l)),
        ‖y - x‖⁻¹ * ‖xiNormSq k l y ^ (γ + 1) - xiNormSq k l x ^ (γ + 1) - 0‖ ≤
          ‖y - x‖ ^ (2 * γ + 1) := by
      intro y
      rw [hξ0, Real.zero_rpow (by linarith), sub_zero, sub_zero]
      by_cases hyx : y = x
      · subst hyx
        simp [hξ0, Real.zero_rpow (by linarith : γ + 1 ≠ 0),
          Real.zero_rpow (by linarith : 2 * γ + 1 ≠ 0)]
      · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have hξ_le : xiNormSq k l y ≤ ‖y - x‖ ^ 2 := by
          have h1 : xiNormSq k l y =
              ∑ i' : Fin k, (y (Fin.castAdd l i') - x (Fin.castAdd l i')) ^ 2 := by
            simp [xiNormSq, hx_zero]
          have h2 : ∑ i' : Fin k, (y (Fin.castAdd l i') - x (Fin.castAdd l i')) ^ 2 ≤
              ∑ p : Fin (k + l), (y p - x p) ^ 2 := by
            rw [Fin.sum_univ_add]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have h3 : ∑ p : Fin (k + l), (y p - x p) ^ 2 = ‖y - x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
          linarith
        have hpow_le : ‖xiNormSq k l y ^ (γ + 1)‖ ≤ (‖y - x‖ ^ 2) ^ (γ + 1) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (xiNormSq_nonneg y) _)]
          exact Real.rpow_le_rpow (xiNormSq_nonneg y) hξ_le (by linarith)
        have hpow_eq : (‖y - x‖ ^ 2) ^ (γ + 1) = ‖y - x‖ ^ (2 * γ + 1) * ‖y - x‖ := by
          rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_add_one hnorm_pos.ne']
          congr 1; push_cast; ring
        calc ‖y - x‖⁻¹ * ‖xiNormSq k l y ^ (γ + 1)‖
            ≤ ‖y - x‖⁻¹ * (‖y - x‖ ^ (2 * γ + 1) * ‖y - x‖) := by
              gcongr; exact hpow_le.trans_eq hpow_eq
          _ = ‖y - x‖ ^ (2 * γ + 1) := by
              rw [mul_left_comm, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖ ^ (2 * γ + 1)) (𝓝 x)
        (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (2 * γ + 1)) 0 :=
        Real.continuousAt_rpow_const 0 (2 * γ + 1) (Or.inr (by linarith))
      have ht0 : Tendsto (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖) (𝓝 x) (𝓝 0) := by
        have : Continuous (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ ‖y - x‖) := by fun_prop
        simpa using this.tendsto x
      simpa [Function.comp_def, Real.zero_rpow (by linarith : 2 * γ + 1 ≠ 0)] using
        hc.tendsto.comp ht0
    exact squeeze_zero (fun _ ↦ by positivity) hbound htend

/-- Global `C^2` regularity of `x ↦ |ξ|^{2(γ + 1)}` across `{ξ = 0}` for all `γ > 0`. -/
theorem contDiff_bgXiNormSq_rpow_add_one {k l : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
      (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1)) := by
  let D : EuclideanSpace ℝ (Fin (k + l)) → (EuclideanSpace ℝ (Fin (k + l)) →L[ℝ] ℝ) :=
    fun x ↦ ∑ i : Fin k, (2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) •
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)
  have hD_fd : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
      xiNormSq k l y ^ (γ + 1)) (D x) x :=
    fun x ↦ hasFDerivAt_bgXiNormSq_rpow_add_one hγ x
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ ⟨D x, hD_fd x⟩, by simp, ?_⟩
  have hfun : (fderiv ℝ fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
      (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1)) = D :=
    funext fun x ↦ (hD_fd x).fderiv
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_const.mul (contDiff_bgXiNormSq_rpow_mul_coord hγ i)).smul contDiff_const

/-- Coordinate-wise cutoff integration by parts across `{ξ = 0}` for Baouendi–Grushin fluxes
whose `ζ`-components factor as `|ξ|^{2γ} G_ζ(x)` with `C^1` coefficients `V_ξ, G_ζ`. -/
theorem setIntegral_inner_gradient_bg_split
    {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {μ : Measure (EuclideanSpace ℝ (Fin (k + l)))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + l)))}
    {V_xi : Fin k → EuclideanSpace ℝ (Fin (k + l)) → ℝ}
    {G_zeta : Fin l → EuclideanSpace ℝ (Fin (k + l)) → ℝ}
    {F : EuclideanSpace ℝ (Fin (k + l)) → EuclideanSpace ℝ (Fin (k + l))}
    (hV_cd : ∀ i : Fin k, ContDiffOn ℝ 1 (V_xi i) Ω)
    (hG_cd : ∀ j : Fin l, ContDiffOn ℝ 1 (G_zeta j) Ω)
    (hF_xi : ∀ i : Fin k, ∀ x ∈ Ω, F x (Fin.castAdd l i) = V_xi i x)
    (hF_zeta : ∀ j : Fin l, ∀ x ∈ Ω,
      F x (Fin.natAdd k j) = (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ * G_zeta j x)
    (φ : 𝓓^{1}(Ω, ℝ)) :
    ∫ x in (Ω : Set _), ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ ∂μ =
      -∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ := by
  let Kφ : Set (EuclideanSpace ℝ (Fin (k + l))) := tsupport (φ : _ → ℝ)
  have hKφ : IsCompact Kφ := φ.hasCompactSupport.isCompact
  obtain ⟨χ, hχ, -, hχ1, _, hχΩ⟩ :=
    hKφ.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen φ.tsupport_subset
  have hχ_cd1 : ContDiffOn ℝ 1 χ Ω := (hχ.of_le (by simp)).contDiffOn
  have hgrad_proj : ∀ p : Fin (k + l),
      Continuous (fun x ↦ gradient (φ : _ → ℝ) x p) := fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp (φ.contDiff.continuous_gradient one_ne_zero)
  have hF_cont_Ω : ContinuousOn F Ω := by
    have hcoord : ContinuousOn (fun x ↦ fun p : Fin (k + l) ↦ F x p) Ω := by
      rw [continuousOn_pi]
      intro p
      by_cases hp : (p : ℕ) < k
      · let i : Fin k := ⟨p, hp⟩
        have hpi : p = Fin.castAdd l i := by ext; rfl
        rw [hpi]
        exact (hV_cd i).continuousOn.congr fun x hx ↦ hF_xi i x hx
      · let j : Fin l := ⟨(p : ℕ) - k, by omega⟩
        have hpj : p = Fin.natAdd k j := by ext; simp [j]; omega
        rw [hpj]
        have hcont_pow : Continuous (fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
            xiNormSq k l x ^ γ) :=
          (xiNormSq_continuous k l).rpow_const fun _ ↦ Or.inr hγ.le
        exact (hcont_pow.continuousOn.mul (hG_cd j).continuousOn).congr fun x hx ↦
          hF_zeta j x hx
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (k + l) ↦ ℝ)).symm.continuous.comp_continuousOn hcoord
  have hterm_xi_int1 : ∀ i : Fin k,
      Integrable (fun x ↦ gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i))
        (μ.restrict Ω) := fun i ↦ by
    have hsupp : Function.support (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i)) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnx])
    have hcont : ContinuousOn (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i)) Kφ :=
      (hgrad_proj (Fin.castAdd l i)).continuousOn.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).continuous.comp_continuousOn
          hF_cont_Ω).mono φ.tsupport_subset)
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hterm_xi_int2 : ∀ i : Fin k,
      Integrable (fun x ↦ (φ : _ → ℝ) x *
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1))
        (μ.restrict Ω) := fun i ↦ by
    have hsupp : Function.support (fun x ↦ (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    have hcont : ContinuousOn (fun x ↦ (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) Kφ :=
      (φ.contDiff.continuous.continuousOn).mul
        ((((hV_cd i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
          continuousOn_const).mono φ.tsupport_subset)
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hibp_xi : ∀ i : Fin k,
      ∫ x in (Ω : Set _), gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i) ∂μ =
        -∫ x in (Ω : Set _), (φ : _ → ℝ) x *
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) ∂μ := by
    intro i
    let H : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦ (φ : _ → ℝ) x * (χ x * V_xi i x)
    have hχV_cd : ContDiff ℝ 1 (fun x ↦ χ x * V_xi i x) :=
      (hV_cd i).contDiff_smul_of_tsupport_subset Ω.isOpen hχ_cd1 hχΩ
    have hH_cd : ContDiff ℝ 1 H := φ.contDiff.mul hχV_cd
    have hH_supp : HasCompactSupport H := φ.hasCompactSupport.mul_right
    have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ) hH_cd hH_supp
      (EuclideanSpace.single (Fin.castAdd l i) 1)
    have hH_deriv : ∀ x,
        fderiv ℝ H x (EuclideanSpace.single (Fin.castAdd l i) 1) =
          gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i) +
          (φ : _ → ℝ) x * fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) := by
      intro x
      by_cases hx : x ∈ Kφ
      · have hxΩ : x ∈ Ω := φ.tsupport_subset hx
        have hnear : (fun y ↦ χ y * V_xi i y) =ᶠ[𝓝 x] V_xi i :=
          (hχ1 x hx).mono fun y hy ↦ by simp [hy]
        have h1 : fderiv ℝ H x =
            (φ : _ → ℝ) x • fderiv ℝ (fun y ↦ χ y * V_xi i y) x +
              (χ x * V_xi i x) • fderiv ℝ (φ : _ → ℝ) x :=
          fderiv_fun_mul (φ.contDiff.differentiable one_ne_zero x)
            (hχV_cd.differentiable one_ne_zero x)
        rw [h1]
        have hχx : χ x * V_xi i x = V_xi i x := hnear.eq_of_nhds
        simp only [add_apply, smul_apply, smul_eq_mul, hnear.fderiv_eq,
          fderiv_coord_eq_inner_gradient']
        rw [hχx, ← hF_xi i x hxΩ]
        ring
      · have hφ0 : (φ : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgrad0 : gradient (φ : _ → ℝ) x = 0 := TauCeti.gradient_of_notMem_tsupport hx
        have hnear : H =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds hx] with y hy
          simp [H, image_eq_zero_of_notMem_tsupport hy]
        rw [hnear.fderiv_eq, fderiv_const_apply]
        simp [hφ0, hgrad0]
    have hsupp1 : Function.support (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i)) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnx])
    have hsupp2 : Function.support (fun x ↦ (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    have hint1_all : Integrable (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i)) μ :=
      (integrableOn_iff_integrable_of_support_subset hsupp1).mp
        ((hterm_xi_int1 i).mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
    have hint2_all : Integrable (fun x ↦ (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) μ :=
      (integrableOn_iff_integrable_of_support_subset hsupp2).mp
        ((hterm_xi_int2 i).mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
    have hset1 : ∫ x in (Ω : Set _),
        gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i) ∂μ =
        ∫ x, gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnx : x ∉ Kφ := fun h ↦ hx (φ.tsupport_subset h)
        simp [TauCeti.gradient_of_notMem_tsupport hnx]
    have hset2 : ∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) ∂μ =
        ∫ x, (φ : _ → ℝ) x *
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnx : x ∉ Kφ := fun h ↦ hx (φ.tsupport_subset h)
        simp [image_eq_zero_of_notMem_tsupport hnx]
    simp_rw [hH_deriv] at h0
    rw [integral_add hint1_all hint2_all] at h0
    rw [hset1, hset2]
    linarith
  have hterm_zeta_int1 : ∀ j : Fin l,
      Integrable (fun x ↦ gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j))
        (μ.restrict Ω) := fun j ↦ by
    have hsupp : Function.support (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnx])
    have hcont : ContinuousOn (fun x ↦
        gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) Kφ :=
      (hgrad_proj (Fin.natAdd k j)).continuousOn.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).continuous.comp_continuousOn
          hF_cont_Ω).mono φ.tsupport_subset)
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hterm_zeta_int2 : ∀ j : Fin l,
      Integrable (fun x ↦ (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)))
        (μ.restrict Ω) := fun j ↦ by
    have hsupp : Function.support (fun x ↦ (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
        fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ⊆ Kφ := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    have hcont_pow : Continuous (fun x : EuclideanSpace ℝ (Fin (k + l)) ↦ xiNormSq k l x ^ γ) :=
      (xiNormSq_continuous k l).rpow_const fun _ ↦ Or.inr hγ.le
    have hcont : ContinuousOn (fun x ↦ (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
        fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) Kφ :=
      (φ.contDiff.continuous.continuousOn).mul
        (hcont_pow.continuousOn.mul
          ((((hG_cd j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
            continuousOn_const).mono φ.tsupport_subset))
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hibp_zeta : ∀ j : Fin l,
      ∫ x in (Ω : Set _), gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j) ∂μ =
        -∫ x in (Ω : Set _), (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ := by
    intro j
    let η : ℕ → EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun m x ↦
      Real.smoothTransition (((m : ℝ) + 1) * xiNormSq k l x - 1)
    have hη_cd : ∀ m, ContDiff ℝ 1 (η m) := fun m ↦
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (xiNormSq_contDiff k l)).sub contDiff_const)
    have hη_01 : ∀ m x, 0 ≤ η m x ∧ η m x ≤ 1 := fun m x ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hη_rpow_cd : ∀ m, ContDiff ℝ 1 (fun x ↦ η m x * xiNormSq k l x ^ γ) := fun m ↦ by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hξ : xiNormSq k l x < 1 / ((m : ℝ) + 1)
      · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (k + l)) |
            xiNormSq k l y < 1 / ((m : ℝ) + 1)} :=
          (xiNormSq_continuous k l).isOpen_preimage _ isOpen_Iio
        have heq : (fun y ↦ η m y * xiNormSq k l y ^ γ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hξ] with y hy
          have hle0 : ((m : ℝ) + 1) * xiNormSq k l y - 1 ≤ 0 := by
            have := mul_le_mul_of_nonneg_left hy.le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
            have h1 : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := by
              field_simp
            linarith
          simp [η, Real.smoothTransition.zero_of_nonpos hle0]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · have hξ_pos : 0 < xiNormSq k l x := by
          have := not_lt.mp hξ
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        have hpow_cd : ContDiffAt ℝ 1 (fun y ↦ xiNormSq k l y ^ γ) x :=
          (Real.contDiffAt_rpow_const_of_ne hξ_pos.ne').comp x (xiNormSq_contDiff k l).contDiffAt
        exact (hη_cd m).contDiffAt.mul hpow_cd
    have hstep : ∀ m : ℕ,
        ∫ x in (Ω : Set _),
            η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) ∂μ =
          -∫ x in (Ω : Set _), η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ∂μ := by
      intro m
      let H : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦
        (φ : _ → ℝ) x * (χ x * ((η m x * xiNormSq k l x ^ γ) * G_zeta j x))
      have hχG_cd : ContDiff ℝ 1 (fun x ↦ χ x * ((η m x * xiNormSq k l x ^ γ) * G_zeta j x)) :=
        ((hη_rpow_cd m).contDiffOn.mul (hG_cd j)).contDiff_smul_of_tsupport_subset Ω.isOpen
          hχ_cd1 hχΩ
      have hH_cd : ContDiff ℝ 1 H := φ.contDiff.mul hχG_cd
      have hH_supp : HasCompactSupport H := φ.hasCompactSupport.mul_right
      have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ) hH_cd hH_supp
        (EuclideanSpace.single (Fin.natAdd k j) 1)
      have hH_deriv : ∀ x,
          fderiv ℝ H x (EuclideanSpace.single (Fin.natAdd k j) 1) =
            η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) +
            η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
              fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) := by
        intro x
        by_cases hx : x ∈ Kφ
        · have hxΩ : x ∈ Ω := φ.tsupport_subset hx
          have hnear1 : (fun y ↦ χ y * ((η m y * xiNormSq k l y ^ γ) * G_zeta j y)) =ᶠ[𝓝 x]
              fun y ↦ (η m y * xiNormSq k l y ^ γ) * G_zeta j y :=
            (hχ1 x hx).mono fun y hy ↦ by simp [hy]
          have hη_rpow_diff : DifferentiableAt ℝ (fun y ↦ η m y * xiNormSq k l y ^ γ) x :=
            (hη_rpow_cd m).differentiable one_ne_zero x
          have hG_diff : DifferentiableAt ℝ (G_zeta j) x :=
            ((hG_cd j).differentiableOn one_ne_zero x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
          have hconst_d : fderiv ℝ (fun y ↦ η m y * xiNormSq k l y ^ γ) x
              (EuclideanSpace.single (Fin.natAdd k j) 1) = 0 :=
            fderiv_coord_zero_of_const_along' (Fin.natAdd k j) hη_rpow_diff fun t ↦ by
              dsimp [η]
              rw [xiNormSq_const_along_zeta]
          have hprod_d : fderiv ℝ (fun y ↦ (η m y * xiNormSq k l y ^ γ) * G_zeta j y) x
              (EuclideanSpace.single (Fin.natAdd k j) 1) =
              (η m x * xiNormSq k l x ^ γ) *
                fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1) := by
            rw [fderiv_fun_mul hη_rpow_diff hG_diff]
            simp [hconst_d]
          have h1 : fderiv ℝ H x =
              (φ : _ → ℝ) x • fderiv ℝ (fun y ↦
                χ y * ((η m y * xiNormSq k l y ^ γ) * G_zeta j y)) x +
                (χ x * ((η m x * xiNormSq k l x ^ γ) * G_zeta j x)) • fderiv ℝ (φ : _ → ℝ) x :=
            fderiv_fun_mul (φ.contDiff.differentiable one_ne_zero x)
              (hχG_cd.differentiable one_ne_zero x)
          rw [h1]
          have hχx : χ x * ((η m x * xiNormSq k l x ^ γ) * G_zeta j x) =
              (η m x * xiNormSq k l x ^ γ) * G_zeta j x := hnear1.eq_of_nhds
          simp only [add_apply, smul_apply, smul_eq_mul, hnear1.fderiv_eq, hprod_d,
            fderiv_coord_eq_inner_gradient']
          have hFz := hF_zeta j x hxΩ
          change F x (Fin.natAdd k j) = xiNormSq k l x ^ γ * G_zeta j x at hFz
          rw [hχx, hFz]
          ring
        · have hφ0 : (φ : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
          have hgrad0 : gradient (φ : _ → ℝ) x = 0 := TauCeti.gradient_of_notMem_tsupport hx
          have hnear : H =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds hx] with y hy
            simp [H, image_eq_zero_of_notMem_tsupport hy]
          rw [hnear.fderiv_eq, fderiv_const_apply]
          simp [hφ0, hgrad0]
      have hsupp1 : Function.support (fun x ↦
          η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j))) ⊆ Kφ :=
        fun x hx ↦ by
          rw [Function.mem_support, ne_eq] at hx
          by_contra hnx
          exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnx])
      have hsupp2 : Function.support (fun x ↦ η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)))) ⊆ Kφ :=
        fun x hx ↦ by
          rw [Function.mem_support, ne_eq] at hx
          by_contra hnx
          exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
      have hint1_res : Integrable (fun x ↦
          η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)))
          (μ.restrict Ω) :=
        (hterm_zeta_int1 j).bdd_mul ((hη_cd m).continuous.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
            exact (hη_01 m x).2)
      have hint2_res : Integrable (fun x ↦ η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))))
          (μ.restrict Ω) :=
        (hterm_zeta_int2 j).bdd_mul ((hη_cd m).continuous.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
            exact (hη_01 m x).2)
      have hint1_all : Integrable (fun x ↦
          η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j))) μ :=
        (integrableOn_iff_integrable_of_support_subset hsupp1).mp
          (hint1_res.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
      have hint2_all : Integrable (fun x ↦ η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)))) μ :=
        (integrableOn_iff_integrable_of_support_subset hsupp2).mp
          (hint2_res.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
      have hset1 : ∫ x in (Ω : Set _),
          η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) ∂μ =
          ∫ x, η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hnx : x ∉ Kφ := fun h ↦ hx (φ.tsupport_subset h)
          simp [TauCeti.gradient_of_notMem_tsupport hnx]
      have hset2 : ∫ x in (Ω : Set _), η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ∂μ =
          ∫ x, η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hnx : x ∉ Kφ := fun h ↦ hx (φ.tsupport_subset h)
          simp [image_eq_zero_of_notMem_tsupport hnx]
      simp_rw [hH_deriv] at h0
      rw [integral_add hint1_all hint2_all] at h0
      rw [hset1, hset2]
      linarith
    have hη_lim : ∀ x ∈ Ω,
        Tendsto (fun m : ℕ ↦ η m x * xiNormSq k l x ^ γ) atTop (𝓝 (xiNormSq k l x ^ γ)) := by
      intro x _
      by_cases hξ : 0 < xiNormSq k l x
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < xiNormSq k l x / 2)
        have hev : ∀ᶠ m : ℕ in atTop, η m x * xiNormSq k l x ^ γ = xiNormSq k l x ^ γ := by
          refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
          have h1 : 2 / ((m : ℝ) + 1) ≤ xiNormSq k l x := by
            have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
            have hle2 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
            linarith [hN.le, hle, hle2]
          have h2 : 1 ≤ ((m : ℝ) + 1) * xiNormSq k l x - 1 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have := mul_le_mul_of_nonneg_left h1 hm_pos.le
            have hmul : ((m : ℝ) + 1) * (2 / ((m : ℝ) + 1)) = 2 := by field_simp
            linarith
          simp [η, Real.smoothTransition.one_of_one_le h2]
        exact tendsto_const_nhds.congr' (Filter.Eventually.mono hev fun _ h ↦ h.symm)
      · have hξ0 : xiNormSq k l x = 0 := le_antisymm (not_lt.mp hξ) (xiNormSq_nonneg x)
        simp [hξ0, Real.zero_rpow hγ.ne']
    have hLHS_lim : Tendsto (fun m : ℕ ↦
        ∫ x in (Ω : Set _),
          η m x * (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) ∂μ)
        atTop (𝓝 (∫ x in (Ω : Set _),
          gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)‖)
        (fun m ↦ ((hterm_zeta_int1 j).bdd_mul (hη_cd m).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
            exact (hη_01 m x).2)).aestronglyMeasurable)
        (hterm_zeta_int1 j).norm ?_ ?_
      · intro m
        refine ae_of_all _ fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_01 m x).2
      · refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hxΩ ↦ ?_)
        have hFz : F x (Fin.natAdd k j) = xiNormSq k l x ^ γ * G_zeta j x := hF_zeta j x hxΩ
        have hlim := (tendsto_const_nhds (x := gradient (φ : _ → ℝ) x (Fin.natAdd k j) *
          G_zeta j x)).mul (hη_lim x hxΩ)
        have hlim' : Tendsto (fun m : ℕ ↦
            (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * G_zeta j x) *
              (η m x * xiNormSq k l x ^ γ))
            atTop (𝓝 (gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j))) := by
          rw [hFz]
          simpa [mul_assoc, mul_left_comm, mul_comm] using hlim
        refine hlim'.congr' (Eventually.of_forall fun m ↦ ?_)
        dsimp; rw [hFz]; ring
    have hRHS_lim : Tendsto (fun m : ℕ ↦
        -∫ x in (Ω : Set _), η m x * ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ∂μ)
        atTop (𝓝 (-∫ x in (Ω : Set _), (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ)) := by
      refine Tendsto.neg (tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖(φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))‖)
        (fun m ↦ ((hterm_zeta_int2 j).bdd_mul (hη_cd m).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
            exact (hη_01 m x).2)).aestronglyMeasurable)
        (hterm_zeta_int2 j).norm ?_ ?_)
      · intro m
        refine ae_of_all _ fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hη_01 m x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_01 m x).2
      · refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hxΩ ↦ ?_)
        have hlim := (tendsto_const_nhds (x := (φ : _ → ℝ) x *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))).mul (hη_lim x hxΩ)
        have hlim' : Tendsto (fun m : ℕ ↦
            ((φ : _ → ℝ) x * fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) *
              (η m x * xiNormSq k l x ^ γ))
            atTop (𝓝 ((φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
              fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)))) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hlim
        refine hlim'.congr' (Eventually.of_forall fun m ↦ ?_)
        dsimp; ring
    exact tendsto_nhds_unique (hLHS_lim.congr' (Eventually.of_forall hstep)) hRHS_lim
  have hL_split : ∫ x in (Ω : Set _), ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ ∂μ =
      (∑ i : Fin k, ∫ x in (Ω : Set _),
          gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i) ∂μ) +
        (∑ j : Fin l, ∫ x in (Ω : Set _),
          gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j) ∂μ) := by
    have hinner : ∀ x, ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ =
        (∑ i : Fin k, gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i)) +
          (∑ j : Fin l, gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j)) := by
      intro x
      rw [PiLp.inner_apply, Fin.sum_univ_add]
      simp only [RCLike.inner_apply, conj_trivial]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hinner]
    have hint_s1 : Integrable (fun x ↦
        ∑ i : Fin k, gradient (φ : _ → ℝ) x (Fin.castAdd l i) * F x (Fin.castAdd l i))
        (μ.restrict Ω) := integrable_finsetSum _ fun i _ ↦ hterm_xi_int1 i
    have hint_s2 : Integrable (fun x ↦
        ∑ j : Fin l, gradient (φ : _ → ℝ) x (Fin.natAdd k j) * F x (Fin.natAdd k j))
        (μ.restrict Ω) := integrable_finsetSum _ fun j _ ↦ hterm_zeta_int1 j
    rw [integral_add hint_s1 hint_s2,
      integral_finsetSum _ fun i _ ↦ hterm_xi_int1 i,
      integral_finsetSum _ fun j _ ↦ hterm_zeta_int1 j]
  have hR_split : -∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ =
      (∑ i : Fin k, -∫ x in (Ω : Set _), (φ : _ → ℝ) x *
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) ∂μ) +
        (∑ j : Fin l, -∫ x in (Ω : Set _), (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ) := by
    have hmul : ∀ x, (φ : _ → ℝ) x *
        (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) =
        (∑ i : Fin k, (φ : _ → ℝ) x *
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) +
        (∑ j : Fin l, (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) := fun x ↦ by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hmul]
    have hint_s1 : Integrable (fun x ↦ ∑ i : Fin k, (φ : _ → ℝ) x *
        fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1)) (μ.restrict Ω) :=
      integrable_finsetSum _ fun i _ ↦ hterm_xi_int2 i
    have hint_s2 : Integrable (fun x ↦ ∑ j : Fin l, (φ : _ → ℝ) x * (xiNormSq k l x ^ γ *
        fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) (μ.restrict Ω) :=
      integrable_finsetSum _ fun j _ ↦ hterm_zeta_int2 j
    rw [integral_add hint_s1 hint_s2,
      integral_finsetSum _ fun i _ ↦ hterm_xi_int2 i,
      integral_finsetSum _ fun j _ ↦ hterm_zeta_int2 j]
    simp only [neg_add, Finset.sum_neg_distrib]
  dsimp only [xiNormSq] at hR_split
  rw [hL_split, hR_split]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ hibp_xi i
  · exact Finset.sum_congr rfl fun j _ ↦ hibp_zeta j

/-- Explicit gradient of the Baouendi–Grushin gauge `d_γ(x)` on `{x | 0 < |ξ|^{2(γ+1)} + |ζ|^2}`
valid across `{ξ = 0, ζ ≠ 0}` for all `γ > 0`. -/
theorem gradient_bgGauge_rpow_eq {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin (k + l))}
    (hρ_pos : 0 < (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
      ∑ j : Fin l, x (Fin.natAdd k j) ^ 2) :
    gradient (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
        ((∑ i : Fin k, y (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
          ∑ j : Fin l, y (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1)))) x =
      (1 / (2 * (γ + 1)) *
          ((∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
            ∑ j : Fin l, x (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1)) - 1)) •
        (∑ i : Fin k, (2 * (γ + 1) * ((∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ *
            x (Fin.castAdd l i))) • EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ) +
          ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
            EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) := by
  have hζ_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
      ∑ j : Fin l, y (Fin.natAdd k j) ^ 2)
      (∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x := by
    have hsum : ∀ j : Fin l,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ y (Fin.natAdd k j) ^ 2)
          ((2 * x (Fin.natAdd k j)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x :=
      fun j ↦ by
        simpa [pow_two] using (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).hasFDerivAt.pow 2
    convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hsum j using 1
    ext y
    simp
  have hρ_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
        (∑ i : Fin k, y (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
          ∑ j : Fin l, y (Fin.natAdd k j) ^ 2)
      (∑ i : Fin k, (2 * (γ + 1) * ((∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ *
          x (Fin.castAdd l i))) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i) +
        ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x :=
    (hasFDerivAt_bgXiNormSq_rpow_add_one hγ x).add hζ_fd
  have hd_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦
        ((∑ i : Fin k, y (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
          ∑ j : Fin l, y (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1))))
      ((1 / (2 * (γ + 1)) *
          ((∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
            ∑ j : Fin l, x (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1)) - 1)) •
        (∑ i : Fin k, (2 * (γ + 1) * ((∑ i' : Fin k, x (Fin.castAdd l i') ^ 2) ^ γ *
            x (Fin.castAdd l i))) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i) +
          ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := 1 / (2 * (γ + 1)))
      (Or.inl hρ_pos.ne')).comp_hasFDerivAt x hρ_fd
  rw [gradient, hd_fd.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (k + l)))).injective
  ext w
  simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
    map_smul, map_add, map_sum, smul_add, smul_apply, add_apply,
    FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, smul_eq_mul,
    starRingEnd_apply, star_trivial, PiLp.inner_apply, RCLike.inner_apply]
  congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    simp [Finset.sum_ite_eq']

/-- Core proof of the Baouendi–Grushin weighted `L^2` Hardy inequality on any open domain
`Ω ⊆ {x | r₀ < d_γ(x)}` for all `γ > 0`, without excluding `{ξ = 0}`. -/
theorem hardy_bessel_baouendiGrushin_core {k l : ℕ} {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (hQ : 2 < (k : ℝ) + (γ + 1) * l)
    {μ : Measure (EuclideanSpace ℝ (Fin (k + l)))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + l)))}
    {W_rad H_rad : ℝ → ℝ}
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad t) s /
        (s ^ ((k : ℝ) + (γ + 1) * l - 1) * W_rad s)) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad t) s /
        (s ^ ((k : ℝ) + (γ + 1) * l - 1) * W_rad s) ≤ 1 / 2)
    (A : EuclideanSpace ℝ (Fin (k + l)) → Matrix (Fin (k + l)) (Fin (k + l)) ℝ)
    (d : EuclideanSpace ℝ (Fin (k + l)) → ℝ)
    (gradSqC : (EuclideanSpace ℝ (Fin (k + l)) → ℂ) → EuclideanSpace ℝ (Fin (k + l)) → ℝ)
    (hA_def : ∀ x p q, A x p q = if p = q then
      (if (p : ℕ) < k then (1 : ℝ) else
        (γ + 1) ^ 2 * (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ) else 0)
    (hd_def : ∀ x, d x = ((∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
      ∑ j : Fin l, x (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1))))
    (hA_psd : ∀ x, (A x).PosSemidef)
    (hgn_eq : ∀ u' : 𝓓^{1}(Ω, ℂ), ∀ x,
      matrixGradNorm A (u' : _ → ℂ) x ^ (2 : ℝ) = gradSqC (u' : _ → ℂ) x)
    (hgrad_sqC_cont : ∀ u' : 𝓓^{1}(Ω, ℂ), Continuous (gradSqC (u' : _ → ℂ)))
    (hgrad_sqC_supp0 : ∀ (u' : 𝓓^{1}(Ω, ℂ)) x,
      x ∉ tsupport (u' : _ → ℂ) → gradSqC (u' : _ → ℂ) x = 0)
    (hpsi : ∀ x, 0 < (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) →
      matrixGradNormReal A d x ^ (2 : ℝ) =
        (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ * d x ^ (-2 * γ))
    (hfund : ∀ z, 0 < (∑ i : Fin k, z (Fin.castAdd l i) ^ 2) →
      matrixPLaplacian A 2 (fun y ↦ d y ^ (2 - ((k : ℝ) + (γ + 1) * l))) z = 0)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < d x) (u : 𝓓^{1}(Ω, ℂ)) :
    ∫ x in (Ω : Set _),
        ((∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ * d x ^ (-2 * γ)) * H_rad (d x) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (d x) * gradSqC (u : _ → ℂ) x ∂μ := by
  let Q : ℝ := (k : ℝ) + (γ + 1) * l
  let ζNormSq : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun y ↦ ∑ j : Fin l, y (Fin.natAdd k j) ^ 2
  let ρ : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun y ↦ xiNormSq k l y ^ (γ + 1) + ζNormSq y
  have hξ_nn : ∀ y, 0 ≤ xiNormSq k l y := xiNormSq_nonneg
  have hζ_nn : ∀ y, 0 ≤ ζNormSq y := fun y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ add_nonneg (Real.rpow_nonneg (hξ_nn y) _) (hζ_nn y)
  have hξ_cd1 : ContDiff ℝ 1 (xiNormSq k l) := xiNormSq_contDiff k l
  have hd_fun : d = fun y ↦ ρ y ^ (1 / (2 * (γ + 1))) := funext hd_def
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by
    by_contra hle
    have hρ0 : ρ x = 0 := le_antisymm (not_lt.mp hle) (hρ_nn x)
    have hd0 : d x = 0 := by
      rw [hd_fun]; dsimp only; rw [hρ0, Real.zero_rpow (by positivity)]
    linarith [hr₀_dom x hx]
  have hρ_cd2 : ContDiff ℝ 2 ρ :=
    (contDiff_bgXiNormSq_rpow_add_one hγ).add
      (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).contDiff.pow 2)
  let Φ : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦ d x ^ (2 - Q)
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω := by
    rw [Ω.isOpen.contDiffOn_iff]
    intro x hx
    have hcomp : ContDiffAt ℝ 2 ((fun t : ℝ ↦ t ^ ((2 - Q) / (2 * (γ + 1)))) ∘ ρ) x :=
      (Real.contDiffAt_rpow_const_of_ne (hρ_pos x hx).ne').comp x hρ_cd2.contDiffAt
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp [Φ]; rw [hd_fun]; dsimp only; rw [← Real.rpow_mul (hρ_nn y)]; congr 1; ring
  have hd_cd2 : ContDiffOn ℝ 2 d Ω := by
    rw [hd_fun, Ω.isOpen.contDiffOn_iff]
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (hρ_pos x hx).ne').comp x hρ_cd2.contDiffAt
  have hd_cd1 : ContDiffOn ℝ 1 d Ω := hd_cd2.of_le (by norm_num)
  have hΦ_pos : ∀ x ∈ Ω, 0 < Φ x := fun x hx ↦ by
    dsimp [Φ]; rw [hd_fun]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hρ_pos x hx) _) _
  have hd_eq : ∀ x ∈ Ω, quasiNorm 2 Q Φ x = d x := fun x hx ↦ by
    rw [quasiNorm_of_pos (hΦ_pos x hx)]
    dsimp [Φ]; rw [hd_fun]; dsimp only
    rw [← Real.rpow_mul (hρ_nn x), ← Real.rpow_mul (hρ_nn x)]
    have h2Q : 2 - Q ≠ 0 := by linarith
    have hexp : (2 - Q) * ((2 - 1) / (2 - Q)) = 1 := by field_simp; ring
    congr 1
    calc (1 / (2 * (γ + 1)) * (2 - Q)) * ((2 - 1) / (2 - Q))
        = (1 / (2 * (γ + 1))) * ((2 - Q) * ((2 - 1) / (2 - Q))) := by ring
      _ = 1 / (2 * (γ + 1)) := by rw [hexp, mul_one]
  let a : ℝ → ℝ := fun s ↦ s ^ (Q - 1) * W_rad s
  let b : ℝ → ℝ := fun s ↦ s ^ (Q - 1) * H_rad s
  have ha_cont : ContinuousOn a (Set.Ici r₀) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs).ne').mul hW_cont
  have ha_pos : ∀ s ∈ Set.Ici r₀, 0 < a s := fun s hs ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hr₀ hs) _) (hW_pos s hs)
  have hb_cont : ContinuousOn b (Set.Ici r₀) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs).ne').mul hH_cont
  have hb_pos : ∀ s ∈ Set.Ici r₀, 0 < b s := fun s hs ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hr₀ hs) _) (hH_pos s hs)
  obtain ⟨y, _, hy_c1, _, hy_pos, hflux_diff, hode⟩ :=
    exists_positive_halfLinear_sol_of_agarwalBohnerLi (by norm_num : (1 : ℝ) < 2)
      ha_cont ha_pos hb_cont hb_pos hH_int
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_int)
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_le)
  let v : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦ y (d x)
  have hv_cd : ContDiffOn ℝ 1 v Ω := hy_c1.comp hd_cd1 hr₀_dom
  have hv_pos : ∀ x ∈ Ω, 0 < v x := fun x hx ↦ (hy_pos (d x) (hr₀_dom x hx)).1
  let K : Set (EuclideanSpace ℝ (Fin (k + l))) := tsupport (u : _ → ℂ)
  have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
  have hK_sub : K ⊆ Ω := u.tsupport_subset
  let φFun : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦ ‖u x‖ ^ 2 / v x
  have hnorm_cd : ContDiffOn ℝ 1 (fun x ↦ ‖u x‖ ^ (2 : ℝ)) Ω :=
    (contDiffOn_norm_rpow (by norm_num : (1 : ℝ) < 2) Ω.isOpen u.contDiff.contDiffOn).1
  have hφ_cd : ContDiff ℝ 1 φFun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hnorm2 : ContDiffOn ℝ 1 (fun z ↦ ‖u z‖ ^ 2) Ω := by
        simpa only [Real.rpow_two] using hnorm_cd
      exact (hnorm2.div hv_cd fun z hz ↦ (hv_pos z hz).ne').contDiffAt (Ω.isOpen.mem_nhds hx)
    · have hnx : x ∈ Kᶜ := fun h ↦ hx (hK_sub h)
      have heq : φFun =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : _ → ℂ)).isOpen_compl.mem_nhds hnx] with z hz
        simp [φFun, image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hφ_supp : tsupport φFun ⊆ K := by
    refine closure_minimal (Set.Subset.trans ?_ subset_closure) (isClosed_tsupport (u : _ → ℂ))
    intro z hz
    rw [Function.mem_support, ne_eq] at hz
    by_contra hnz
    exact hz (by simp [φFun, Function.notMem_support.mp hnz])
  let φ : 𝓓^{1}(Ω, ℝ) :=
    ⟨φFun, hφ_cd, u.hasCompactSupport.mono' ((subset_tsupport _).trans hφ_supp),
      hφ_supp.trans hK_sub⟩
  let F : EuclideanSpace ℝ (Fin (k + l)) → EuclideanSpace ℝ (Fin (k + l)) :=
    matrixWeightedFlux A (fun z ↦ W_rad (d z)) 2 v
  let g : ℝ → ℝ := fun r ↦ r ^ (Q - 1) * W_rad r * deriv y r
  have hg_cd : ContDiffOn ℝ 1 g (Set.Ioi r₀) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨by simpa [a, g, show (2 : ℝ) - 1 = 1 by norm_num] using hflux_diff,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hderiv_eq : EqOn (deriv g) (fun r ↦ -(r ^ (Q - 1) * H_rad r * y r)) (Set.Ioi r₀) :=
      fun r hr ↦ by
        have hode_r := hode r hr
        simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hode_r
        dsimp [g, a, b] at hode_r ⊢; linarith
    exact ((((continuousOn_id.rpow_const fun r hr ↦
      Or.inl (lt_trans hr₀ hr).ne').mul (hH_cont.mono Set.Ioi_subset_Ici_self)).mul
        hy_c1.continuousOn).neg).congr hderiv_eq
  let c₁ : EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun x ↦
    (g (d x) * d x ^ (-(Q - 1))) * (1 / (2 * (γ + 1))) * ρ x ^ (1 / (2 * (γ + 1)) - 1)
  have hc₁_cd : ContDiffOn ℝ 1 c₁ Ω := by
    have hgd := hg_cd.comp hd_cd1 hr₀_dom
    have hdrpow : ContDiffOn ℝ 1 (fun x ↦ d x ^ (-(Q - 1))) Ω :=
      hd_cd1.rpow_const_of_ne fun x hx ↦ (lt_trans hr₀ (hr₀_dom x hx)).ne'
    have hρrpow : ContDiffOn ℝ 1 (fun x ↦ ρ x ^ (1 / (2 * (γ + 1)) - 1)) Ω :=
      (hρ_cd2.of_le (by norm_num)).contDiffOn.rpow_const_of_ne fun x hx ↦
        (hρ_pos x hx).ne'
    exact ((hgd.mul hdrpow).mul contDiffOn_const).mul hρrpow
  have hgrad_d : ∀ x ∈ Ω, gradient d x =
      (1 / (2 * (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1)) •
        (∑ i : Fin k, (2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) •
            EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ) +
          ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
            EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)) := fun x hx ↦ by
    rw [hd_fun]; exact gradient_bgGauge_rpow_eq hγ (hρ_pos x hx)
  let V_xi : Fin k → EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun i x ↦
    (2 * (γ + 1) * c₁ x) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))
  let G_zeta : Fin l → EuclideanSpace ℝ (Fin (k + l)) → ℝ := fun j x ↦
    2 * (γ + 1) ^ 2 * c₁ x * x (Fin.natAdd k j)
  have hV_xi_cd : ∀ i : Fin k, ContDiffOn ℝ 1 (V_xi i) Ω := fun i ↦
    (contDiffOn_const.mul hc₁_cd).mul (contDiff_bgXiNormSq_rpow_mul_coord hγ i).contDiffOn
  have hG_zeta_cd : ∀ j : Fin l, ContDiffOn ℝ 1 (G_zeta j) Ω := fun j ↦
    (contDiffOn_const.mul hc₁_cd).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).contDiff.contDiffOn
  have hA_mul : ∀ x (w : EuclideanSpace ℝ (Fin (k + l))) (p : Fin (k + l)),
      matrixApply (A x) w p =
        (if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * xiNormSq k l x ^ γ) * w p := fun x w p ↦ by
    rw [matrixApply_apply, Matrix.mulVec, dotProduct]
    simp [hA_def, xiNormSq]
  have hF_prep : ∀ x ∈ Ω, W_rad (d x) * deriv y (d x) = g (d x) * d x ^ (-(Q - 1)) ∧
      gradient v x = deriv y (d x) • gradient d x := fun x hx ↦ by
    have hdx_pos : 0 < d x := lt_trans hr₀ (hr₀_dom x hx)
    have hyd : HasDerivAt y (deriv y (d x)) (d x) :=
      ((hy_c1.differentiableOn one_ne_zero (d x) (hr₀_dom x hx)).differentiableAt
        (isOpen_Ioi.mem_nhds (hr₀_dom x hx))).hasDerivAt
    have hdd : DifferentiableAt ℝ d x :=
      (hd_cd1.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
    refine ⟨?_, ?_⟩
    · dsimp [g]
      have hpow : d x ^ (Q - 1) * d x ^ (-(Q - 1)) = 1 := by
        rw [← Real.rpow_add hdx_pos, add_neg_cancel, Real.rpow_zero]
      calc W_rad (d x) * deriv y (d x)
          = (d x ^ (Q - 1) * d x ^ (-(Q - 1))) * (W_rad (d x) * deriv y (d x)) := by
            rw [hpow, one_mul]
        _ = (d x ^ (Q - 1) * W_rad (d x) * deriv y (d x)) * d x ^ (-(Q - 1)) := by ring
    · have hv_fd := hyd.comp_hasFDerivAt x hdd.hasFDerivAt
      change HasFDerivAt v _ x at hv_fd
      rw [gradient, hv_fd.fderiv, map_smul]; rfl
  have hgrad_d_xi : ∀ x ∈ Ω, ∀ i : Fin k, gradient d x (Fin.castAdd l i) =
      (1 / (2 * (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1)) *
        (2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) := fun x hx i ↦ by
    have h1 : gradient d x (Fin.castAdd l i) =
        ⟪gradient d x, EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply]; simp
    rw [h1, hgrad_d x hx, inner_smul_left, inner_add_left, sum_inner, sum_inner]
    have hzero : ∀ j : Fin l, Fin.natAdd k j ≠ Fin.castAdd l i := fun j heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    have hsum1 : ∑ i' : Fin k, ⟪(2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i'))) •
        EuclideanSpace.single (Fin.castAdd l i') (1 : ℝ),
        EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)⟫_ℝ =
        2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i)) := by
      simp_rw [inner_smul_left, PiLp.inner_apply]
      simp [Fin.castAdd_inj, Finset.sum_ite_eq']
    have hsum2 : ∑ j : Fin l, ⟪(2 * x (Fin.natAdd k j)) •
        EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ),
        EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ)⟫_ℝ = 0 := by
      simp_rw [inner_smul_left, PiLp.inner_apply]
      simp [hzero]
    rw [hsum1, hsum2, add_zero, starRingEnd_apply, star_trivial]
  have hgrad_d_zeta : ∀ x ∈ Ω, ∀ j : Fin l, gradient d x (Fin.natAdd k j) =
      (1 / (2 * (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1)) * (2 * x (Fin.natAdd k j)) :=
    fun x hx j ↦ by
      have h1 : gradient d x (Fin.natAdd k j) =
          ⟪gradient d x, EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)⟫_ℝ := by
        rw [PiLp.inner_apply]; simp
      rw [h1, hgrad_d x hx, inner_smul_left, inner_add_left, sum_inner, sum_inner]
      have hzero : ∀ i : Fin k, Fin.castAdd l i ≠ Fin.natAdd k j := fun i heq ↦ by
        have := congrArg Fin.val heq; simp at this; omega
      have hsum1 : ∑ i : Fin k, ⟪(2 * (γ + 1) * (xiNormSq k l x ^ γ * x (Fin.castAdd l i))) •
          EuclideanSpace.single (Fin.castAdd l i) (1 : ℝ),
          EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)⟫_ℝ = 0 := by
        simp_rw [inner_smul_left, PiLp.inner_apply]
        simp [hzero]
      have hsum2 : ∑ j' : Fin l, ⟪(2 * x (Fin.natAdd k j')) •
          EuclideanSpace.single (Fin.natAdd k j') (1 : ℝ),
          EuclideanSpace.single (Fin.natAdd k j) (1 : ℝ)⟫_ℝ =
          2 * x (Fin.natAdd k j) := by
        simp_rw [inner_smul_left, PiLp.inner_apply]
        simp [Fin.natAdd_inj, Finset.sum_ite_eq']
      rw [hsum1, hsum2, zero_add, starRingEnd_apply, star_trivial]
  have hF_coord_xi : ∀ i : Fin k, ∀ x ∈ Ω, F x (Fin.castAdd l i) = V_xi i x := fun i x hx ↦ by
    obtain ⟨hW_mul, hgrad_v⟩ := hF_prep x hx
    dsimp only [F, V_xi]
    rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, mul_one, PiLp.smul_apply, smul_eq_mul,
      hA_mul, hgrad_v]
    have hlt : (Fin.castAdd l i : ℕ) < k := by simp
    simp only [hlt, ↓reduceIte, one_mul]
    have hgv_coord : (deriv y (d x) • gradient d x).ofLp (Fin.castAdd l i) =
        deriv y (d x) * gradient d x (Fin.castAdd l i) := by
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hgv_coord, hgrad_d_xi x hx]
    dsimp only [c₁]; rw [← hW_mul]; ring
  have hF_coord_zeta : ∀ j : Fin l, ∀ x ∈ Ω,
      F x (Fin.natAdd k j) = (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ * G_zeta j x :=
    fun j x hx ↦ by
      obtain ⟨hW_mul, hgrad_v⟩ := hF_prep x hx
      dsimp only [F, G_zeta]
      rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, mul_one, PiLp.smul_apply,
        smul_eq_mul, hA_mul, hgrad_v]
      have hnotlt : ¬((Fin.natAdd k j : ℕ) < k) := by simp
      simp only [hnotlt, ↓reduceIte]
      have hgv_coord : (deriv y (d x) • gradient d x).ofLp (Fin.natAdd k j) =
          deriv y (d x) * gradient d x (Fin.natAdd k j) := by
        simp [PiLp.smul_apply, smul_eq_mul]
      rw [hgv_coord, hgrad_d_zeta x hx]
      dsimp only [c₁, xiNormSq]; rw [← hW_mul]; ring
  have hdiv := setIntegral_inner_gradient_bg_split (μ := μ) hγ hV_xi_cd hG_zeta_cd hF_coord_xi
    hF_coord_zeta φ
  have hpde : ∀ x ∈ Ω,
      (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
        ∑ j : Fin l, xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) +
        (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) * v x = 0 := by
    intro x hx
    by_cases hξ : 0 < xiNormSq k l x
    · let Ω' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + l))) :=
        ⟨(Ω : Set _) ∩ {z | 0 < xiNormSq k l z},
          Ω.isOpen.inter (hξ_cd1.continuous.isOpen_preimage _ isOpen_Ioi)⟩
      have hfluxΦ_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) 2 Φ) Ω' := by
        refine contDiffOn_matrixWeightedFlux_two (fun p q ↦ ?_) contDiffOn_const
          (hΦ_cd2.mono Set.inter_subset_left) Ω'.isOpen
        by_cases hpq : p = q
        · subst hpq
          have heq : (fun x ↦ A x p p) = fun x ↦
              if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * xiNormSq k l x ^ γ := by
            ext z; simp [hA_def, xiNormSq]
          rw [heq]
          split_ifs
          · exact contDiffOn_const
          · exact contDiffOn_const.mul (hξ_cd1.contDiffOn.rpow_const_of_ne fun z hz ↦ hz.2.ne')
        · have heq : (fun z ↦ A z p q) = 0 := by ext z; simp [hA_def, hpq]
          rw [heq]; exact contDiffOn_const
      have hfluxΦ_div : ∀ z ∈ Ω', matrixPLaplacian A 2 Φ z = 0 := fun z hz ↦ hfund z hz.2
      obtain ⟨_, _, _, hred⟩ := vecDiv_matrixWeightedFlux_comp_quasiNorm (Ω := Ω')
        (by norm_num : (1 : ℝ) < 2) hQ hr₀.le (fun z _ ↦ hA_psd z)
        ((hΦ_cd2.of_le (by norm_num)).mono Set.inter_subset_left) (fun z hz ↦ hΦ_pos z hz.1)
        hfluxΦ_cd hfluxΦ_div (hH_cont.mono Set.Ioi_subset_Ici_self) hy_c1
        (fun r hr ↦ (hy_pos r hr).1) (fun r hr ↦ (hy_pos r hr).2)
        (by simpa [a, show (2 : ℝ) - 1 = 1 by norm_num] using hflux_diff)
        (fun r hr ↦ by simpa [a, b, show (2 : ℝ) - 1 = 1 by norm_num] using hode r hr)
        (fun z hz ↦ by rw [hd_eq z hz.1]; exact hr₀_dom z hz.1)
      have hred_x := hred x ⟨hx, hξ⟩
      have hd_near : quasiNorm 2 Q Φ =ᶠ[𝓝 x] d :=
        Eventually.mono (Ω.isOpen.mem_nhds hx) fun z hz ↦ hd_eq z hz
      have hF_near : matrixWeightedFlux A (fun z ↦ W_rad (quasiNorm 2 Q Φ z)) 2
          (fun z ↦ y (quasiNorm 2 Q Φ z)) =ᶠ[𝓝 x] F :=
        Eventually.mono (Ω.isOpen.mem_nhds hx) fun z hz ↦ by
          have hz_n : quasiNorm 2 Q Φ =ᶠ[𝓝 z] d :=
            Eventually.mono (Ω.isOpen.mem_nhds hz) fun w hw ↦ hd_eq w hw
          have hgz : gradient (fun w ↦ y (quasiNorm 2 Q Φ w)) z = gradient v z := by
            have hcomp : (fun w ↦ y (quasiNorm 2 Q Φ w)) =ᶠ[𝓝 z] v := hz_n.fun_comp y
            rw [gradient, hcomp.fderiv_eq]; rfl
          simp only [F, matrixWeightedFlux_apply, hd_eq z hz, hgz, sub_self, Real.rpow_zero,
            mul_one]
      have hvec_eq : vecDiv F x =
          ∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1) := by
        rw [vecDiv_apply, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnear : (fun z ↦ F z (Fin.castAdd l i)) =ᶠ[𝓝 x] V_xi i :=
            Eventually.mono (Ω.isOpen.mem_nhds hx) fun z hz ↦ hF_coord_xi i z hz
          rw [hnear.fderiv_eq]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnear : (fun z ↦ F z (Fin.natAdd k j)) =ᶠ[𝓝 x]
              fun z ↦ xiNormSq k l z ^ γ * G_zeta j z :=
            Eventually.mono (Ω.isOpen.mem_nhds hx) fun z hz ↦ hF_coord_zeta j z hz
          have hpow_cd : ContDiffAt ℝ 1 (fun z ↦ xiNormSq k l z ^ γ) x :=
            (Real.contDiffAt_rpow_const_of_ne hξ.ne').comp x hξ_cd1.contDiffAt
          have hG_diff : DifferentiableAt ℝ (G_zeta j) x :=
            ((hG_zeta_cd j).differentiableOn one_ne_zero x hx).differentiableAt
              (Ω.isOpen.mem_nhds hx)
          have hconst : fderiv ℝ (fun z ↦ xiNormSq k l z ^ γ) x
              (EuclideanSpace.single (Fin.natAdd k j) 1) = 0 :=
            fderiv_coord_zero_of_const_along' (Fin.natAdd k j)
              (hpow_cd.differentiableAt one_ne_zero) fun t ↦ by
                rw [xiNormSq_const_along_zeta]
          rw [hnear.fderiv_eq, fderiv_fun_mul (hpow_cd.differentiableAt one_ne_zero) hG_diff]
          simp [hconst]
      have hgn_sq : matrixGradNormReal A (quasiNorm 2 Q Φ) x ^ (2 : ℝ) =
          xiNormSq k l x ^ γ * d x ^ (-2 * γ) := by
        have hgn_eq : matrixGradNormReal A (quasiNorm 2 Q Φ) x = matrixGradNormReal A d x := by
          simp only [matrixGradNormReal_apply, matrixGradNormSqReal_apply, matrixGradInner_apply,
            gradient, hd_near.fderiv_eq]
        rw [hgn_eq]; simpa [xiNormSq] using hpsi x hξ
      have hd_x : quasiNorm 2 (↑k + (γ + 1) * ↑l) Φ x = d x := hd_eq x hx
      rw [vecDiv_congr_nhds hF_near, hvec_eq, hd_x, hgn_sq] at hred_x
      simpa [v, hd_x, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc] using hred_x
    · have hξ0 : xiNormSq k l x = 0 := le_antisymm (not_lt.mp hξ) (hξ_nn x)
      have hc1_diff : DifferentiableAt ℝ (fun z ↦ 2 * (γ + 1) * c₁ z) x :=
        ((contDiffOn_const.mul hc₁_cd).differentiableOn one_ne_zero x hx).differentiableAt
          (Ω.isOpen.mem_nhds hx)
      have hxi_term : ∀ i : Fin k,
          fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) = 0 := fun i ↦ by
        have hgi := hasFDerivAt_bgXiNormSq_rpow_mul_coord hγ i x
        have hξ' : ¬ 0 < ∑ i', x.ofLp (Fin.castAdd l i') ^ 2 := hξ
        simp only [hξ', ↓reduceIte] at hgi
        have hmul := hc1_diff.hasFDerivAt.fun_mul hgi
        change HasFDerivAt (V_xi i) _ x at hmul
        have hsum0 : (∑ i' : Fin k, x.ofLp (Fin.castAdd l i') ^ 2) = 0 := hξ0
        rw [hmul.fderiv]
        simp [hsum0, Real.zero_rpow hγ.ne']
      simp [hxi_term, hξ0, Real.zero_rpow hγ.ne']
  have hLHS_int : Integrable (fun x ↦ (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) *
      ‖(u : _ → ℂ) x‖ ^ 2) (μ.restrict Ω) := by
    have hcont : ContinuousOn (fun x ↦ (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) *
        ‖(u : _ → ℂ) x‖ ^ 2) K := by
      have hc1 : ContinuousOn (fun x ↦ xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) Ω :=
        (((hξ_cd1.continuous.rpow_const fun _ ↦ Or.inr hγ.le).continuousOn).mul
          (hd_cd1.continuousOn.rpow_const fun z hz ↦ Or.inl (lt_trans hr₀ (hr₀_dom z hz)).ne')).mul
          (hH_cont.comp hd_cd1.continuousOn fun z hz ↦ (hr₀_dom z hz).le)
      exact (hc1.mono hK_sub).mul (u.contDiff.continuous.norm.pow 2).continuousOn
    have hsupp : Function.support (fun x ↦
        (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) * ‖(u : _ → ℂ) x‖ ^ 2) ⊆ K :=
      fun x hx ↦ by
        rw [Function.mem_support, ne_eq] at hx
        by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK_comp.measurableSet, Set.inter_eq_self_of_subset_left hK_sub]
    exact hcont.integrableOn_compact hK_comp
  have hRHS_int : Integrable (fun x ↦ W_rad (d x) * gradSqC (u : _ → ℂ) x) (μ.restrict Ω) := by
    have hsupp : Function.support (fun x ↦ W_rad (d x) * gradSqC (u : _ → ℂ) x) ⊆ K :=
      fun x hx ↦ by
        rw [Function.mem_support, ne_eq] at hx
        by_contra hnx; exact hx (by simp [hgrad_sqC_supp0 u x hnx])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK_comp.measurableSet, Set.inter_eq_self_of_subset_left hK_sub]
    exact (((hW_cont.comp hd_cd1.continuousOn fun z hz ↦ (hr₀_dom z hz).le).mul
      (hgrad_sqC_cont u).continuousOn).mono hK_sub).integrableOn_compact hK_comp
  have hinner_int : Integrable (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) (μ.restrict Ω) := by
    have hKφ : IsCompact (tsupport (φ : _ → ℝ)) := φ.hasCompactSupport.isCompact
    have hF_cont : ContinuousOn F Ω := by
      have hcoord : ContinuousOn (fun x ↦ fun p : Fin (k + l) ↦ F x p) Ω := by
        rw [continuousOn_pi]
        intro p
        by_cases hp : (p : ℕ) < k
        · let i : Fin k := ⟨p, hp⟩
          have hpi : p = Fin.castAdd l i := by ext; rfl
          rw [hpi]
          exact (hV_xi_cd i).continuousOn.congr fun x hx ↦ hF_coord_xi i x hx
        · let j : Fin l := ⟨(p : ℕ) - k, by omega⟩
          have hpj : p = Fin.natAdd k j := by ext; simp [j]; omega
          rw [hpj]
          have hc_pow : Continuous (fun x : EuclideanSpace ℝ (Fin (k + l)) ↦
              xiNormSq k l x ^ γ) := hξ_cd1.continuous.rpow_const fun _ ↦ Or.inr hγ.le
          exact (hc_pow.continuousOn.mul (hG_zeta_cd j).continuousOn).congr fun x hx ↦
            hF_coord_zeta j x hx
      exact (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (k + l) ↦ ℝ)).symm.continuous.comp_continuousOn hcoord
    have hcont : ContinuousOn (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ)
        (tsupport (φ : _ → ℝ)) :=
      ((φ.contDiff.continuous_gradient one_ne_zero).continuousOn.mono φ.tsupport_subset).inner
        (hF_cont.mono φ.tsupport_subset)
    have hsupp : Function.support (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn; exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hdiv_int : Integrable (fun x ↦ (φ : _ → ℝ) x *
      (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
        ∑ j : Fin l, xiNormSq k l x ^ γ *
          fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) (μ.restrict Ω) := by
    have hKφ : IsCompact (tsupport (φ : _ → ℝ)) := φ.hasCompactSupport.isCompact
    have hsum_cont : ∀ {m : ℕ} (F' : Fin m → EuclideanSpace ℝ (Fin (k + l)) → ℝ),
        (∀ a : Fin m, ContinuousOn (F' a) Ω) →
        ContinuousOn (fun x ↦ ∑ a : Fin m, F' a x) Ω := by
      intro m F' hF'
      have : ∀ t : Finset (Fin m), ContinuousOn (fun x ↦ ∑ a ∈ t, F' a x) Ω := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hF' a).add ih
      exact this Finset.univ
    have hcont_sum : ContinuousOn (fun x ↦
        ∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) Ω := by
      refine (hsum_cont _ fun i ↦ ?_).add (hsum_cont _ fun j ↦ ?_)
      · exact ((hV_xi_cd i).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
          continuousOn_const
      · exact (hξ_cd1.continuous.rpow_const fun _ ↦ Or.inr hγ.le).continuousOn.mul
          (((hG_zeta_cd j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
            continuousOn_const)
    have hcont := (φ.contDiff.continuous.continuousOn).mul (hcont_sum.mono φ.tsupport_subset)
    have hsupp : Function.support (fun x ↦ (φ : _ → ℝ) x *
        (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1))) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have h1 : 0 ≤ ∫ x in (Ω : Set _), (W_rad (d x) * gradSqC (u : _ → ℂ) x -
      ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) ∂μ := by
    refine setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hv_diff : DifferentiableAt ℝ v x :=
      (hv_cd.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hpic := piconeFirstR_nonneg (by norm_num : (1 : ℝ) < 2) Ω.isOpen u.contDiff.contDiffOn
      hv_diff hx (hA_psd x) (hv_pos x hx)
    have heq : W_rad (d x) * piconeFirstR A 2 (u : _ → ℂ) v x =
        W_rad (d x) * gradSqC (u : _ → ℂ) x - ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ := by
      have hφ_eq : (fun y ↦ ‖(u : _ → ℂ) y‖ ^ 2 / v y) = (φ : _ → ℝ) := rfl
      rw [piconeFirstR_apply, ← hgn_eq u x, inner_gradient_matrixWeightedFlux]
      simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sub_self,
        Real.rpow_zero, mul_one, hφ_eq]
      ring
    rw [← heq]
    exact mul_nonneg (hW_pos (d x) (hr₀_dom x hx).le).le hpic
  have h2 : ∫ x in (Ω : Set _), (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) *
      ‖(u : _ → ℂ) x‖ ^ 2 ∂μ ≤
      -∫ x in (Ω : Set _), (φ : _ → ℝ) x *
        (∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) ∂μ := by
    rw [← integral_neg]
    refine integral_mono_ae hLHS_int hdiv_int.neg ?_
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hv_ne : v x ≠ 0 := (hv_pos x hx).ne'
    have hcalc : (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) * ‖(u : _ → ℂ) x‖ ^ 2 =
        (φ : _ → ℝ) x * ((xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) * v x) := by
      change _ = (‖(u : _ → ℂ) x‖ ^ 2 / v x) * _; field_simp
    have hle : (xiNormSq k l x ^ γ * d x ^ (-2 * γ) * H_rad (d x)) * v x =
        -(∑ i : Fin k, fderiv ℝ (V_xi i) x (EuclideanSpace.single (Fin.castAdd l i) 1) +
          ∑ j : Fin l, xiNormSq k l x ^ γ *
            fderiv ℝ (G_zeta j) x (EuclideanSpace.single (Fin.natAdd k j) 1)) := by
      linarith [hpde x hx]
    dsimp only
    rw [hcalc, hle, mul_neg]
  dsimp only [xiNormSq] at hdiv h2
  rw [integral_sub hRHS_int hinner_int, hdiv] at h1
  linarith

end Papers.arxiv_2101_07008
