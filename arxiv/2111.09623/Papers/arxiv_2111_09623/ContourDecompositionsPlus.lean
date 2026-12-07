module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselSumsPolar
public import Papers.arxiv_2111_09623.ContourRepresentations
public import Papers.arxiv_2111_09623.LaplaceMathieuBase
public import Papers.arxiv_2111_09623.VerticalContourLimit

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Papers.arxiv_2111_09623.BesselSumHolomorphy
import Papers.arxiv_2111_09623.SectorHolomorphy

/-!
# Contour Decomposition for $S_\mu^+(a; \lambda)$ ($0 < \mu < 1$)

This module completes the contour decomposition (``, Section 3) of the non-alternating
Mathieu-exponential series $S_\mu^+(a; \lambda)$ for $0 < \mu < 1$ and $\lambda > 0$:

1. For positive real $a = x > 0$, `mathieuExpSeriesPlus_eq_real` and
   `mathieuExpSeriesPlus_eq_polar_real` combine the rectangle residue evaluation
   `rect_residue_contourKernel.2`, the Cauchy vertical-ray rotation `cauchy_vertical_ray_eq.1`
   for $J_\mu(x; \lambda)$, and the $\varepsilon \to 0^+$ limit
   `tendsto_neg_verticalPhaseKernel_re_integral`.
2. For complex $a \in \Sigma_{\pi / 2} = \{a \in \mathbb{C} : |\arg a| < \pi / 2\}$,
   `mathieuExpSeriesPlus_eq` extends the decomposition by analytic continuation using the
   holomorphic two-branch Bessel sum `besselSumPlusHol`.

## Main declarations

* `Papers.arxiv_2111_09623.mathieuExpSeriesPlus_eq_real`,
  `Papers.arxiv_2111_09623.mathieuExpSeriesPlus_eq_polar_real`,
  `Papers.arxiv_2111_09623.mathieuExpSeriesPlus_eq`: exact decomposition of
  $S_\mu^+(a; \lambda)$ for $0 < \mu < 1$ and $\lambda > 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (``,
  lines 289–356).

## Formalization Notes

* Section 3 (``, lines 345–356): the polar expression $\hat{T}_\mu(a; \lambda)$ fails
  for non-real $a \in \Sigma_{\pi / 2}$, and is repaired across all of $\Sigma_{\pi / 2}$ by
  `besselSumPlusHol` (`mathieuExpSeriesPlus_eq`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma contourKernelPlus_conj {μ x lam u y : ℝ} (hu : 0 < u) :
    contourKernelPlus μ x lam ((u : ℂ) + (-y : ℂ) * Complex.I) =
      star (contourKernelPlus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  set t : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have ht_re : 0 < t.re := by simp [t, hu]
  have hstar_t : (u : ℂ) + (-y : ℂ) * Complex.I = starRingEnd ℂ t := by
    simp only [t, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hsp : t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane ht_re
  have harg : (t ^ 2 + (x : ℂ) ^ 2).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hsp
  have hpow_conj : ((starRingEnd ℂ t) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) =
      starRingEnd ℂ ((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := by
    have hbase : (starRingEnd ℂ t) ^ 2 + (x : ℂ) ^ 2 = starRingEnd ℂ (t ^ 2 + (x : ℂ) ^ 2) := by
      simp only [map_add, map_pow, Complex.conj_ofReal]
    rw [hbase, Complex.conj_cpow _ _ harg, Complex.conj_ofReal]
  have hexp_conj : Complex.exp (-(lam : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (Complex.exp (-(lam : ℂ) * t)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  have hsin_conj : Complex.sin ((Real.pi : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (Complex.sin ((Real.pi : ℂ) * t)) := by
    rw [← Complex.sin_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  have hcos_conj : Complex.cos ((Real.pi : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (Complex.cos ((Real.pi : ℂ) * t)) := by
    rw [← Complex.cos_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  rw [hstar_t, contourKernelPlus_def, contourKernelPlus_def, hexp_conj, hsin_conj, hcos_conj,
    hpow_conj]
  change _ = starRingEnd ℂ _
  rw [map_div₀, map_mul, map_mul]

private lemma contourKernelPlus_eq_neg_I_mul_laplace_add_verticalPhaseKernel {μ x lam : ℝ}
    {t : ℂ} (hsin : Complex.sin ((Real.pi : ℂ) * t) ≠ 0) :
    contourKernelPlus μ x lam t =
      -Complex.I * laplaceIntegrand x lam μ t + verticalPhaseKernel 1 μ x lam t := by
  have hcos_split : Complex.cos ((Real.pi : ℂ) * t) =
      -Complex.I * Complex.sin ((Real.pi : ℂ) * t) +
        Complex.exp (Complex.I * (Real.pi : ℂ) * t) := by
    have hexp := Complex.exp_mul_I ((Real.pi : ℂ) * t)
    rw [show (Real.pi : ℂ) * t * Complex.I = Complex.I * (Real.pi : ℂ) * t by ring] at hexp
    calc Complex.cos ((Real.pi : ℂ) * t)
        = (Complex.cos ((Real.pi : ℂ) * t) + Complex.sin ((Real.pi : ℂ) * t) * Complex.I) -
            Complex.I * Complex.sin ((Real.pi : ℂ) * t) := by ring
      _ = Complex.exp (Complex.I * (Real.pi : ℂ) * t) -
            Complex.I * Complex.sin ((Real.pi : ℂ) * t) := by rw [← hexp]
      _ = -Complex.I * Complex.sin ((Real.pi : ℂ) * t) +
            Complex.exp (Complex.I * (Real.pi : ℂ) * t) := by ring
  rw [contourKernelPlus_def, hcos_split, laplaceIntegrand_def, verticalPhaseKernel_def,
    contourKernelMinus_def, Nat.cast_one, one_mul]
  field_simp [hsin]

private lemma not_int_sin_ne_zero {u : ℝ} (hu_not_int : ∀ n : ℤ, u ≠ (n : ℝ)) (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (sin_pi_mul_eq_zero_iff _).mp h0
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.intCast_re] at hre
  exact hu_not_int n hre

private lemma integrableOn_Ioi_verticalPhaseKernel_one {μ x lam u : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam) (hu : 0 < u) (hu_not_int : ∀ n : ℤ, u ≠ (n : ℝ)) :
    IntegrableOn (fun y : ℝ ↦ verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I))
      (Ioi 0) := by
  have hk := (integrable_vertical_contourKernelMinus (x := x) hμ0 hlam hu
    hu_not_int).integrableOn (s := Ioi 0)
  refine hk.norm.mono' ?_ ?_
  · refine ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((1 : ℂ) * Complex.I * (Real.pi : ℂ) *
          ((u : ℂ) + (y : ℂ) * Complex.I))).continuousOn.aestronglyMeasurable
        measurableSet_Ioi |>.mul hk.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ by simp [verticalPhaseKernel_def])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [verticalPhaseKernel_def, Nat.cast_one, norm_mul, Complex.norm_exp]
    have hre : ((1 : ℂ) * Complex.I * (Real.pi : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).re =
        -(Real.pi * y) := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hy.le)))

private lemma intervalIntegral_contourKernelPlus_eq {μ x lam u M : ℝ} (hu : 0 < u)
    (hu_not_int : ∀ n : ℤ, u ≠ (n : ℝ)) :
    (1 / 2 : ℂ) * ∫ y in (-M)..M,
        contourKernelPlus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I) =
      -((Complex.I * ∫ y in (0 : ℝ)..M,
          laplaceIntegrand x lam μ ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℂ) +
        ((∫ y in (0 : ℝ)..M,
          verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℂ) := by
  let L : ℝ → ℂ := fun y ↦ laplaceIntegrand x lam μ ((u : ℂ) + (y : ℂ) * Complex.I)
  let V : ℝ → ℂ := fun y ↦ verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)
  let f : ℝ → ℂ := fun y ↦ contourKernelPlus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)
  have hf_cont : Continuous f := by
    refine ContinuousOn.comp_continuous differentiableOn_contourKernelPlus.continuousOn
      (by fun_prop) fun y ↦ ⟨by simp [hu], not_int_sin_ne_zero hu_not_int y⟩
  have hL_cont : Continuous L := by
    refine ContinuousOn.comp_continuous differentiableOn_laplaceIntegrand.continuousOn
      (by fun_prop) fun y ↦ by simp [hu]
  have hV_cont : Continuous V := by
    refine Continuous.mul (by fun_prop)
      (ContinuousOn.comp_continuous differentiableOn_contourKernelMinus.continuousOn
        (by fun_prop) fun y ↦ ⟨by simp [hu], not_int_sin_ne_zero hu_not_int y⟩)
  have hf_eq_Icc : f = fun y ↦ -Complex.I * L y + V y := by
    ext y; exact contourKernelPlus_eq_neg_I_mul_laplace_add_verticalPhaseKernel
      (not_int_sin_ne_zero hu_not_int y)
  have hsplit : ∫ y in (-M)..M, f y = (∫ y in (-M)..0, f y) + ∫ y in (0 : ℝ)..M, f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-M) 0) (hf_cont.intervalIntegrable 0 M)).symm
  have hneg : ∫ y in (-M)..0, f y = star (∫ y in (0 : ℝ)..M, f y) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -M) (b := (0 : ℝ)) (fun y ↦ f (-y))
    simp only [neg_zero, neg_neg] at hcomp
    have hcongr : ∫ y in (0 : ℝ)..M, f (-y) =
        ∫ y in (0 : ℝ)..M, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      change f (-y) = star (f y)
      simpa [f] using contourKernelPlus_conj (μ := μ) (x := x) (lam := lam) hu (y := y)
    have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (hf_cont.intervalIntegrable (μ := volume) 0 M)
    change ∫ y in (0 : ℝ)..M, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f y) =
      star (∫ y in (0 : ℝ)..M, f y) at hcomm
    rw [hcomp, hcongr, hcomm]
  have hsum_symm : (1 / 2 : ℂ) * ∫ y in (-M)..M, f y = ((∫ y in (0 : ℝ)..M, f y).re : ℂ) := by
    rw [hsplit, hneg, show star (∫ y in (0 : ℝ)..M, f y) =
        starRingEnd ℂ (∫ y in (0 : ℝ)..M, f y) from rfl, add_comm, Complex.add_conj,
      Complex.ofReal_mul]
    push_cast; ring
  have hf_int_0M : ∫ y in (0 : ℝ)..M, f y =
      -Complex.I * (∫ y in (0 : ℝ)..M, L y) + ∫ y in (0 : ℝ)..M, V y := by
    have hL_int : IntervalIntegrable (fun y : ℝ ↦ -Complex.I * L y) volume 0 M :=
      (continuous_const.mul hL_cont).intervalIntegrable 0 M
    have hV_int : IntervalIntegrable V volume 0 M := hV_cont.intervalIntegrable 0 M
    rw [hf_eq_Icc, intervalIntegral.integral_add hL_int hV_int,
      intervalIntegral.integral_const_mul]
  have hre_split : (∫ y in (0 : ℝ)..M, f y).re =
      -(Complex.I * ∫ y in (0 : ℝ)..M, L y).re + (∫ y in (0 : ℝ)..M, V y).re := by
    rw [hf_int_0M, Complex.add_re]
    have h1 : (-Complex.I * ∫ y in (0 : ℝ)..M, L y).re =
        -(Complex.I * ∫ y in (0 : ℝ)..M, L y).re := by
      rw [neg_mul, Complex.neg_re]
    rw [h1]
  rw [hsum_symm, hre_split]
  push_cast; rfl

private lemma tendsto_laplaceIntegrand_Ioi_atTop {μ x lam : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ioi ((N : ℝ) + 1 / 2), laplaceIntegrand x lam μ (t : ℂ))
      atTop (𝓝 0) := by
  have hx_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hint_0 := integrableOn_laplaceMathieuIntegral μ hlam hx_sec
  have hrewrite : ∀ N : ℕ,
      ∫ t in Ioi ((N : ℝ) + 1 / 2), laplaceIntegrand x lam μ (t : ℂ) =
        ∫ t in Ioi (0 : ℝ), (Ioi ((N : ℝ) + 1 / 2)).indicator
          (fun s : ℝ ↦ laplaceIntegrand x lam μ (s : ℂ)) t := by
    intro N
    have hsub : Ioi (0 : ℝ) ∩ Ioi ((N : ℝ) + 1 / 2) = Ioi ((N : ℝ) + 1 / 2) :=
      inter_eq_self_of_subset_right (Ioi_subset_Ioi (by positivity))
    rw [setIntegral_indicator measurableSet_Ioi, hsub]
  simp_rw [hrewrite]
  have hzero : (0 : ℂ) = ∫ _ in Ioi (0 : ℝ), (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ ‖Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖)
    ?_ ?_ hint_0.norm ?_
  · refine Eventually.of_forall fun N ↦ ?_
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact differentiableOn_laplaceIntegrand.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦ by simp [ht]
  · refine Eventually.of_forall fun N ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    by_cases ht : (N : ℝ) + 1 / 2 < t
    · rw [indicator_of_mem ht, laplaceIntegrand_def, add_comm]
    · rw [indicator_of_notMem ht, norm_zero]; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    obtain ⟨M, hM⟩ := exists_nat_gt t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hnot : ¬ (N : ℝ) + 1 / 2 < t := by
      have hle : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
      linarith
    rw [indicator_of_notMem hnot]

private lemma tendsto_verticalPhaseKernel_one_Ioi_atTop {μ x lam : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 < lam) :
    Tendsto (fun N : ℕ ↦
        ∫ y in Ioi (0 : ℝ), (verticalPhaseKernel 1 μ x lam
          ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re)
      atTop (𝓝 0) := by
  have h_not_int_N : ∀ (N : ℕ) (n : ℤ), (N : ℝ) + 1 / 2 ≠ (n : ℝ) := fun N n h ↦ by
    have h2 : 2 * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
    have h2_int : (2 * (N : ℤ) + 1) = 2 * n := by exact_mod_cast h2
    omega
  let C₀ : ℝ := 2 * ∫ y in Ioi (0 : ℝ), Real.exp (-Real.pi * y)
  have hdom_pi : IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.pi * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 0
  have hexp_tend : Tendsto (fun N : ℕ ↦ C₀ * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0)
        tendsto_natCast_atTop_atTop)).const_mul C₀
  refine squeeze_zero_norm' ?_ hexp_tend
  filter_upwards [eventually_ge_atTop 1] with N (hN : 1 ≤ N)
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hint_N := integrableOn_Ioi_verticalPhaseKernel_one (x := x) hμ0 hlam.le
    (by positivity : 0 < (N : ℝ) + 1 / 2) (h_not_int_N N)
  have hre_int := Complex.reCLM.integrable_comp hint_N
  have hpt : ∀ y ∈ Ioi (0 : ℝ),
      ‖(verticalPhaseKernel 1 μ x lam
          ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re‖ ≤
        (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * y) := by
    intro y (hy : 0 < y)
    set t : ℂ := (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have ht_re : t.re = (N : ℝ) + 1 / 2 := by simp [t]
    have ht_im : t.im = y := by simp [t]
    have hexp_phase : ‖Complex.exp ((1 : ℂ) * Complex.I * (Real.pi : ℂ) * t)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : ((1 : ℂ) * Complex.I * (Real.pi : ℂ) * t).re = -(Real.pi * y) := by
        simp [Complex.mul_re, ht_im]
      rw [hre]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hy.le))
    have hsin_norm : Real.cosh (Real.pi * y) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
      have harg : (Real.pi : ℂ) * t =
          ((Real.pi : ℂ) * (N : ℂ) + (Real.pi : ℂ) / 2) +
            (Real.pi : ℂ) * (y : ℂ) * Complex.I := by
        dsimp [t]; push_cast; ring
      have hcos_n : Complex.cos ((Real.pi : ℂ) * (N : ℂ)) = (-1 : ℂ) ^ N := by
        rw [show (Real.pi : ℂ) * (N : ℂ) = (((N : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, Real.cos_nat_mul_pi, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_one]
      have hsin_eq : Complex.sin ((Real.pi : ℂ) * t) =
          (-1 : ℂ) ^ N * Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) := by
        rw [harg, Complex.sin_add, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two,
          hcos_n, show Complex.sin ((Real.pi : ℂ) * (N : ℂ)) = 0 by
            rw [mul_comm]; exact Complex.sin_nat_mul_pi N, neg_zero, zero_mul, add_zero,
          Complex.cos_mul_I]
      rw [hsin_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        show (Real.pi : ℂ) * (y : ℂ) = ((Real.pi * y : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hcosh_lb : (1 / 2 : ℝ) * Real.exp (Real.pi * y) ≤ Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * y))]
    have hpow_le : ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ 1 := by
      refine (norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
        (by rw [ht_re]; linarith)).trans ?_
      have ht_norm : 1 ≤ ‖t‖ := by
        calc (1 : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith
          _ = t.re := ht_re.symm
          _ ≤ ‖t‖ := Complex.re_le_norm t
      exact Real.rpow_le_one_of_one_le_of_nonpos (by rw [ht_re]; nlinarith) (by linarith)
    have hexp_le : ‖Complex.exp (-(lam : ℂ) * t)‖ ≤ Real.exp (-lam * (N : ℝ)) := by
      rw [Complex.norm_exp, show (-(lam : ℂ) * t).re = -lam * t.re by simp, ht_re]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsin_inv : ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * y) := by
      rw [norm_inv, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      refine inv_le_of_inv_le₀ (by positivity) ?_
      have h2 : (2 / Real.exp (Real.pi * y))⁻¹ = (1 / 2 : ℝ) * Real.exp (Real.pi * y) := by
        rw [inv_div]; ring
      linarith
    have hker_bd : ‖contourKernelMinus μ x lam t‖ ≤
        (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * y) := by
      rw [contourKernelMinus_def, div_eq_mul_inv, mul_inv, mul_comm
        (Complex.sin ((Real.pi : ℂ) * t))⁻¹ _, ← mul_assoc, norm_mul, norm_mul]
      calc ‖Complex.exp (-(lam : ℂ) * t)‖ * ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ *
              ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖
          ≤ Real.exp (-lam * (N : ℝ)) * 1 * (2 * Real.exp (-Real.pi * y)) := by gcongr
        _ = (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * y) := by ring
    refine (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans ?_)
    rw [verticalPhaseKernel_def, Nat.cast_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp_phase).trans hker_bd
  calc ‖∫ y in Ioi (0 : ℝ), (verticalPhaseKernel 1 μ x lam
          ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re‖
      ≤ ∫ y in Ioi (0 : ℝ), ‖(verticalPhaseKernel 1 μ x lam
          ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioi (0 : ℝ), (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * y) :=
        setIntegral_mono_on hre_int.norm (hdom_pi.const_mul _) measurableSet_Ioi hpt
    _ = C₀ * Real.exp (-lam * (N : ℝ)) := by
        rw [integral_const_mul]; dsimp [C₀]; ring

private lemma vertical_line_plus_eq {μ x lam ε : ℝ} (hμ0 : 0 < μ) (hlam : 0 < lam)
    (hx : 0 < x) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∑' k : ℕ, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) =
      ((∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ) -
        ((∫ y in Ioi (0 : ℝ),
          (verticalPhaseKernel 1 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
  have ha_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have h_not_int_eps : ∀ n : ℤ, ε ≠ (n : ℝ) := fun n h ↦ by
    have hn1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
    linarith
  have h_not_int_N : ∀ (N : ℕ) (n : ℤ), (N : ℝ) + 1 / 2 ≠ (n : ℝ) := fun N n h ↦ by
    have h2 : 2 * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
    have h2_int : (2 * (N : ℤ) + 1) = 2 * n := by exact_mod_cast h2
    omega
  have h_line_limit : ∀ {u : ℝ}, 0 < u → (∀ n : ℤ, u ≠ (n : ℝ)) →
      Tendsto (fun M : ℝ ↦ (1 / 2 : ℂ) * ∫ y in (-M)..M,
          contourKernelPlus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I))
        atTop
        (𝓝 (-((∫ t in Ioi u, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ) +
          ((∫ y in Ioi (0 : ℝ),
            (verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ))) := by
    intro u hu hu_not_int
    have hV_int := integrableOn_Ioi_verticalPhaseKernel_one (x := x) hμ0 hlam.le hu hu_not_int
    have hL_re : Tendsto (fun M : ℝ ↦
        ((Complex.I * ∫ y in (0 : ℝ)..M,
          laplaceIntegrand x lam μ ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℂ))
        atTop (𝓝 ((∫ t in Ioi u, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ)) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp
        (cauchy_vertical_ray_eq hμ0 hlam hu).1
    have hV_tend : Tendsto (fun M : ℝ ↦
        ((∫ y in (0 : ℝ)..M,
          verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℂ))
        atTop (𝓝 ((∫ y in Ioi (0 : ℝ),
          (verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ)) := by
      have h1 := intervalIntegral_tendsto_integral_Ioi 0 hV_int tendsto_id
      have h2 := (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp h1
      have hcomm : (∫ y in Ioi (0 : ℝ),
          verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re =
          ∫ y in Ioi (0 : ℝ),
            (verticalPhaseKernel 1 μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)).re := by
        simpa [← Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hV_int).symm
      simpa only [Function.comp_def, id_eq, hcomm] using h2
    refine (hL_re.neg.add hV_tend).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
    exact (intervalIntegral_contourKernelPlus_eq hu hu_not_int).symm
  have h_stepN : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) =
        ((∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ) -
          ((∫ y in Ioi (0 : ℝ),
            (verticalPhaseKernel 1 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) -
          ((∫ t in Ioi ((N : ℝ) + 1 / 2), laplaceIntegrand x lam μ (t : ℂ)).re : ℂ) +
          ((∫ y in Ioi (0 : ℝ), (verticalPhaseKernel 1 μ x lam
            ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    intro N
    have hbot : Tendsto (fun M : ℝ ↦ (1 / (2 * Complex.I)) *
        ∫ u in ε..((N : ℝ) + 1 / 2),
          contourKernelPlus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have h1 := (tendsto_horiz_contourKernel (x := x) hμ0 hlam.le hε0 hε1 (Or.inr rfl) N).2
      simpa [neg_one_mul] using h1.const_mul (1 / (2 * Complex.I))
    have htop : Tendsto (fun M : ℝ ↦ (1 / (2 * Complex.I)) *
        ∫ u in ε..((N : ℝ) + 1 / 2),
          contourKernelPlus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have h1 := (tendsto_horiz_contourKernel (x := x) hμ0 hlam.le hε0 hε1 (Or.inl rfl) N).2
      simpa [one_mul] using h1.const_mul (1 / (2 * Complex.I))
    have hvN := h_line_limit (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < (N : ℝ) + 1 / 2)
      (h_not_int_N N)
    have hveps := h_line_limit hε0 h_not_int_eps
    have hlim_rhs := ((hbot.sub htop).add hvN).sub hveps
    have hev_eq : ∀ᶠ M : ℝ in atTop,
        (1 / (2 * Complex.I)) * (∫ u in ε..((N : ℝ) + 1 / 2),
            contourKernelPlus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
          (1 / (2 * Complex.I)) * (∫ u in ε..((N : ℝ) + 1 / 2),
            contourKernelPlus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
          (1 / 2 : ℂ) * (∫ y in (-M)..M, contourKernelPlus μ x lam
            ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (1 / 2 : ℂ) * (∫ y in (-M)..M,
            contourKernelPlus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
      have hr := (rect_residue_contourKernel (μ := μ) (x := x) (lam := lam) hε0 hε1 hx hM N).2
      have hr_div := congrArg ((1 / (2 * Complex.I)) * ·) hr
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hhalf_I : (1 / (2 * Complex.I)) * Complex.I = (1 / 2 : ℂ) := by
        field_simp [Complex.I_ne_zero]
      have hnorm : (1 / (2 * Complex.I)) * (2 * Complex.I *
          ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) =
          ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1) := by
        field_simp [h2I]
      rw [hnorm] at hr_div
      rw [← hr_div]
      simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      have hsplit1 : (1 / (2 * Complex.I)) *
          ((∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelPlus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
            (∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelPlus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-M)..M,
              contourKernelPlus μ x lam (((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-M)..M,
              contourKernelPlus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I))) =
          (1 / (2 * Complex.I)) * (∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelPlus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
            (1 / (2 * Complex.I)) * (∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelPlus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
            ((1 / (2 * Complex.I)) * Complex.I) * (∫ y in (-M)..M,
              contourKernelPlus μ x lam (((N : ℂ) + 1 / 2) + (y : ℂ) * Complex.I)) -
            ((1 / (2 * Complex.I)) * Complex.I) * (∫ y in (-M)..M,
              contourKernelPlus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)) := by ring
      rw [hsplit1, hhalf_I]
    have heq := tendsto_nhds_unique (hlim_rhs.congr' hev_eq) tendsto_const_nhds
    simp only [sub_self, zero_add] at heq
    linear_combination -heq
  have hsum_tend : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1))
      atTop (𝓝 (∑' k : ℕ, mathieuExpTermPlus μ (x : ℂ) lam (k + 1))) :=
    ((summable_mathieuExpTermPlus (μ := μ) hlam ha_sec).comp_injective
      (add_left_injective 1)).hasSum.tendsto_sum_nat
  have hL_N : Tendsto (fun N : ℕ ↦
      ((∫ t in Ioi ((N : ℝ) + 1 / 2), laplaceIntegrand x lam μ (t : ℂ)).re : ℂ))
      atTop (𝓝 0) := by
    have h1 := (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp
      (tendsto_laplaceIntegrand_Ioi_atTop (μ := μ) hlam hx)
    simpa [Function.comp_def] using h1
  have hV_N : Tendsto (fun N : ℕ ↦ ((∫ y in Ioi (0 : ℝ), (verticalPhaseKernel 1 μ x lam
      ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_verticalPhaseKernel_one_Ioi_atTop (x := x) hμ0 hlam)
    simpa [Function.comp_def] using h1
  have hrhs_tend := ((tendsto_const_nhds.sub hL_N).add hV_N).congr fun N ↦ (h_stepN N).symm
  simpa using tendsto_nhds_unique hsum_tend hrhs_tend

private lemma tendsto_laplaceIntegrand_Ioi_nhdsGT_zero {μ x lam : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) :
    Tendsto (fun ε : ℝ ↦ ((∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ))
      (𝓝[>] 0) (𝓝 (laplaceMathieuIntegral μ (x : ℂ) lam)) := by
  have hx_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hint_0 := integrableOn_laplaceMathieuIntegral μ hlam hx_sec
  have hrewrite : ∀ {ε : ℝ}, 0 < ε →
      ∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ) =
        ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator
          (fun s : ℝ ↦ Complex.exp (-(lam : ℂ) * (s : ℂ)) /
            ((s : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) t := by
    intro ε hε
    have hsub : Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε := inter_eq_self_of_subset_right (Ioi_subset_Ioi hε.le)
    rw [setIntegral_indicator measurableSet_Ioi, hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [laplaceIntegrand_def]
  have h_dom : Tendsto (fun ε : ℝ ↦ ∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ))
      (𝓝[>] 0) (𝓝 (laplaceMathieuIntegral μ (x : ℂ) lam)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator
        (fun s : ℝ ↦ Complex.exp (-(lam : ℂ) * (s : ℂ)) /
          ((s : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) t)
        (𝓝[>] 0) (𝓝 (laplaceMathieuIntegral μ (x : ℂ) lam)) := by
      rw [laplaceMathieuIntegral_def]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ ‖Complex.exp (-(lam : ℂ) * (t : ℂ)) /
          ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖)
        ?_ ?_ hint_0.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact hint_0.aestronglyMeasurable.indicator measurableSet_Ioi
      · filter_upwards [self_mem_nhdsWithin] with ε _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        by_cases ht : ε < t
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, norm_zero]; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        rw [indicator_of_mem hε.2]
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun _ hε ↦ (hrewrite hε).symm)
  have hJ_real : ((laplaceMathieuIntegral μ (x : ℂ) lam).re : ℂ) =
      laplaceMathieuIntegral μ (x : ℂ) lam := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) /
        ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-lam * t) / (t ^ 2 + x ^ 2) ^ μ : ℝ) : ℂ) := by
      ext t
      have hpos : 0 < t ^ 2 + x ^ 2 := by positivity
      rw [show -(lam : ℂ) * (t : ℂ) = ((-lam * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp,
        show (t : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((t ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le, Complex.ofReal_div]
    rw [laplaceMathieuIntegral_def, hcongr, integral_complex_ofReal, Complex.ofReal_re]
  have h_re := (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp
    h_dom
  simpa [Function.comp_def, hJ_real] using h_re

/-- Contour decomposition `` for $S_\mu^+(x; \lambda)$ on positive reals $x > 0$
when $0 < \mu < 1$ and $\lambda > 0$ (using the holomorphic two-branch sum `besselSumPlusHol`). -/
theorem mathieuExpSeriesPlus_eq_real {μ x lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    mathieuExpSeriesPlus μ (x : ℂ) lam =
      1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ (x : ℂ) lam +
        branchIntegralPlus μ (x : ℂ) lam + besselSumPlusHol μ (x : ℂ) lam := by
  have ha_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑' k : ℕ, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) =
        ((∫ t in Ioi ε, laplaceIntegrand x lam μ (t : ℂ)).re : ℂ) -
          ((∫ y in Ioi (0 : ℝ),
            (verticalPhaseKernel 1 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact vertical_line_plus_eq hμ0 hlam hx hε.1 hε.2
  have hlim : Tendsto (fun _ : ℝ ↦ ∑' k : ℕ, mathieuExpTermPlus μ (x : ℂ) lam (k + 1))
      (𝓝[>] 0) (𝓝 (laplaceMathieuIntegral μ (x : ℂ) lam +
        (-(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) +
          branchIntegralPlus μ (x : ℂ) lam + besselSumPlusHol μ (x : ℂ) lam))) := by
    have hV := tendsto_neg_verticalPhaseKernel_re_integral (Or.inr rfl) hμ0 hμ1 hx hlam
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hV
    have hsum := (tendsto_laplaceIntegrand_Ioi_nhdsGT_zero (μ := μ) hlam hx).add hV
    refine hsum.congr' ?_
    exact hev.mono fun ε h ↦ by
      rw [h]
      push_cast; ring
  have htail : (∑' k : ℕ, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) =
      laplaceMathieuIntegral μ (x : ℂ) lam +
        (-(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) +
          branchIntegralPlus μ (x : ℂ) lam + besselSumPlusHol μ (x : ℂ) lam) :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  rw [mathieuExpSeriesPlus_def, (summable_mathieuExpTermPlus hlam ha_sec).tsum_eq_zero_add,
    mathieuExpTermPlus_zero_right, sq_cpow_eq_cpow_two_mul ha_sec μ, htail]
  have hx_pow_ne : (x : ℂ) ^ ((2 * μ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ absurd h.1 (Complex.ofReal_ne_zero.mpr hx.ne')
  field_simp [hx_pow_ne]; ring

/-- Polar contour decomposition `` for $S_\mu^+(x; \lambda)$ on positive reals $x > 0$
when $0 < \mu < 1$ and $\lambda > 0$. -/
theorem mathieuExpSeriesPlus_eq_polar_real {μ x lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    mathieuExpSeriesPlus μ (x : ℂ) lam =
      1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ (x : ℂ) lam +
        branchIntegralPlus μ (x : ℂ) lam + besselSumPlusPolar μ (x : ℂ) lam := by
  rw [mathieuExpSeriesPlus_eq_real hμ0 hμ1 hlam hx,
    besselSumPlusHol_ofReal_eq_polar hμ0 hμ1 hx lam]

/-- Sectorial contour decomposition (`` repaired) for $S_\mu^+(a; \lambda)$ across the
entire open right half-plane $\Sigma_{\pi / 2} = \{a \in \mathbb{C} : |\arg a| < \pi / 2\}$ for
$0 < \mu < 1$ and $\lambda > 0$. -/
theorem mathieuExpSeriesPlus_eq {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesPlus μ a lam =
      1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ a lam +
        branchIntegralPlus μ a lam + besselSumPlusHol μ a lam := by
  let S : Set ℂ := Complex.openSector (Real.pi / 2)
  have hS_open : IsOpen S := Complex.isOpen_openSector (Real.pi / 2)
  have hS_pre : IsPreconnected S := Complex.isPreconnected_openSector (Real.pi / 2)
  have hL_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ mathieuExpSeriesPlus μ w lam) S :=
    (differentiableOn_mathieuExpSeriesPlus (μ := μ) hlam).analyticOnNhd hS_open
  have hpow_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 / (2 * w ^ ((2 * μ : ℝ) : ℂ))) S := by
    intro w hw
    have hw_sp : w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) hw
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_sp
    have hpow_ne : w ^ ((2 * μ : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hw_ne h.1
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_sp))
      (mul_ne_zero two_ne_zero hpow_ne)
  have hR_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ 1 / (2 * w ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ w lam +
        branchIntegralPlus μ w lam + besselSumPlusHol μ w lam) S :=
    ((hpow_ana.add (analyticOnNhd_laplaceMathieuIntegral μ hlam)).add
      (analyticOnNhd_branchIntegralPlus hμ1 lam)).add
      (analyticOnNhd_besselSumPlusHol μ lam)
  let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), mathieuExpSeriesPlus μ w lam =
      1 / (2 * w ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ w lam +
        branchIntegralPlus μ w lam + besselSumPlusHol μ w lam := by
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
        exact (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa using tendsto_const_nhds.add hinv)
      · filter_upwards with n h1
        have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦
      mathieuExpSeriesPlus_eq_real hμ0 hμ1 hlam (by positivity))
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hS_pre
    (Complex.ofReal_mem_openSector zero_lt_one (by positivity)) hfreq ha

end Papers.arxiv_2111_09623

end
