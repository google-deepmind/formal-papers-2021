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

public import Papers.arxiv_2111_09623.BesselSumHolomorphy
public import Papers.arxiv_2111_09623.ContourRepresentations
public import Papers.arxiv_2111_09623.SectorHolomorphy

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2111_09623.PoissonBessel

/-!
# Shared Imaginary-Axis Contour Limit for Real Parameters

This module proves in Lean with standard Lean axioms the shared $\varepsilon \to 0^+$
imaginary-axis contour limit along $\mathrm{Re}\,t = \varepsilon$ on $(0, \infty)$ for both
$S_\mu^-(x; \lambda)$ ($d = 0$) and $S_\mu^+(x; \lambda)$ ($d = 1$) when $0 < \mu < 1$,
$x > 0$, and $\lambda > 0$.

## Main declarations

* `Papers.arxiv_2111_09623.verticalPhaseKernel`,
  `Papers.arxiv_2111_09623.verticalPhaseKernel_def`: phase-weighted Hankel kernel
  $e^{i d \pi t}\,\mathrm{contourKernelMinus}(\mu, x, \lambda, t)$.
* `Papers.arxiv_2111_09623.tendsto_neg_verticalPhaseKernel_re_integral`:
  the $\varepsilon \to 0^+$ limit decomposing the upper imaginary-axis integral into the $n = 0$
  residue $-\frac{1}{2x^{2\mu}}$, the branch-point integral $H_\mu^\pm(x; \lambda)$, and the
  two-branch Bessel sum $T_{\mu,\mathrm{hol}} / \hat{T}_{\mu,\mathrm{hol}}$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 2 (lines 145–150,
  202–207, 253–265) and Section 3 (lines 291–309, 336–344).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-- Phase-weighted Hankel kernel $e^{i d \pi t}\,\mathrm{contourKernelMinus}(\mu, x, \lambda, t)$
for $d \in \{0, 1\}$, used on $y > 0$ for both $S_\mu^-$ ($d = 0$) and $S_\mu^+$ ($d = 1$). -/
@[expose] def verticalPhaseKernel (d : ℕ) (μ x lam : ℝ) (t : ℂ) : ℂ :=
  Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * t) * contourKernelMinus μ x lam t

/-- Unfolding formula for `verticalPhaseKernel`. -/
theorem verticalPhaseKernel_def (d : ℕ) (μ x lam : ℝ) (t : ℂ) :
    verticalPhaseKernel d μ x lam t =
      Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * t) * contourKernelMinus μ x lam t :=
  rfl

private lemma re_one_div_ofReal_mul_add_I {r ε y : ℝ} :
    ((1 : ℂ) / ((r : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))).re =
      (ε / (ε ^ 2 + y ^ 2)) * r⁻¹ := by
  rw [one_div, mul_inv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.inv_re,
    Complex.normSq_apply]
  simp [sq]; ring

private lemma norm_sq_add_ofReal_sq_ge_sub {ε x y : ℝ} :
    |x ^ 2 - y ^ 2| ≤ ‖((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2‖ := by
  have hsq : (x ^ 2 - y ^ 2) ^ 2 ≤
      ‖((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    have hdiff : (ε * ε - y * y + x * x) * (ε * ε - y * y + x * x) +
        (ε * y + y * ε) * (ε * y + y * ε) - (x * x - y * y) * (x * x - y * y) =
        (ε * ε) * (ε * ε) + 2 * (ε * ε) * (x * x + y * y) := by ring
    linarith [mul_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg ε)) zero_le_one,
      mul_nonneg (sq_nonneg ε) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      show ε * ε = ε ^ 2 by ring]
  have hnorm_sq : |x ^ 2 - y ^ 2| ^ 2 = (x ^ 2 - y ^ 2) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (x ^ 2 - y ^ 2), norm_nonneg (((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 +
    (x : ℂ) ^ 2)]

private lemma tendsto_cpow_vertical_lt {μ x y : ℝ} (hyx : y < x) (hy0 : 0 < y) :
    Tendsto (fun ε : ℝ ↦ (((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))
      (𝓝[>] 0) (𝓝 (((x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ)) := by
  have hpos : 0 < x ^ 2 - y ^ 2 := by nlinarith
  have hsp : ((x ^ 2 - y ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  have ht_base : Tendsto
      (fun ε : ℝ ↦ ((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 ((x ^ 2 - y ^ 2 : ℝ) : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ ((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) := by
      fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcont : ContinuousAt (fun z : ℂ ↦ z ^ (μ : ℂ)) ((x ^ 2 - y ^ 2 : ℝ) : ℂ) :=
    ((hasDerivAt_id ((x ^ 2 - y ^ 2 : ℝ) : ℂ)).cpow_const (c := (μ : ℂ)) hsp).continuousAt
  refine (hcont.tendsto.comp ht_base).trans_eq (congrArg 𝓝 ?_)
  exact (Complex.ofReal_cpow hpos.le μ).symm

private lemma arg_eq_pi_add_arg_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w.arg = Real.pi + (-w).arg := by
  linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

private lemma tendsto_cpow_vertical_gt {μ x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Tendsto (fun ε : ℝ ↦ (((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ))) := by
  have hy0 : 0 < y := hx.trans hxy
  have hpos : 0 < y ^ 2 - x ^ 2 := by nlinarith
  have hsp : ((y ^ 2 - x ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  let w : ℝ → ℂ := fun ε ↦ ((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2
  have hw_im : ∀ ε : ℝ, 0 < ε → 0 < (w ε).im := fun ε hε ↦ by
    have him : (w ε).im = 2 * ε * y := by
      simp [w, sq, Complex.mul_im]; ring
    rw [him]; positivity
  have hw_tend : Tendsto (fun ε : ℝ ↦ -w ε) (𝓝[>] 0) (𝓝 ((y ^ 2 - x ^ 2 : ℝ) : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ -w ε) := by dsimp [w]; fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    dsimp [w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have harg_nw : Tendsto (fun ε : ℝ ↦ (-w ε).arg) (𝓝[>] 0)
      (𝓝 ((y ^ 2 - x ^ 2 : ℝ) : ℂ).arg) :=
    (Complex.continuousAt_arg hsp).tendsto.comp hw_tend
  have harg_zero : ((y ^ 2 - x ^ 2 : ℝ) : ℂ).arg = 0 :=
    Complex.arg_ofReal_of_nonneg hpos.le
  rw [harg_zero] at harg_nw
  have harg_w : Tendsto (fun ε : ℝ ↦ (w ε).arg) (𝓝[>] 0) (𝓝 Real.pi) := by
    have h1 := (tendsto_const_nhds (x := Real.pi)).add harg_nw
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (arg_eq_pi_add_arg_neg_of_im_pos (hw_im ε hε)).symm
  have hnorm_w : Tendsto (fun ε : ℝ ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 (y ^ 2 - x ^ 2)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ‖-w ε‖) (𝓝[>] 0) (𝓝 ‖((y ^ 2 - x ^ 2 : ℝ) : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp hw_tend
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1
    simpa only [norm_neg] using h1
  have hrpow_w : Tendsto (fun ε : ℝ ↦ ((‖w ε‖ ^ μ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)) := by
    have hc := (Real.continuousAt_rpow_const (y ^ 2 - x ^ 2) μ (Or.inl hpos.ne')).tendsto.comp
      hnorm_w
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hexp_w : Tendsto (fun ε : ℝ ↦ Complex.exp (Complex.I * ((w ε).arg : ℂ) * (μ : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)))) := by
    have hc : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (μ : ℂ))) := by fun_prop
    exact hc.continuousAt.tendsto.comp harg_w
  refine (hexp_w.mul hrpow_w).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hw_sp : w ε ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (hw_im ε hε).ne')
  have hw_ne : w ε ≠ 0 := Complex.slitPlane_ne_zero hw_sp
  rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.re_add_im (Complex.log (w ε)),
    Complex.log_re, Complex.log_im, add_mul, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), mul_comm]
  congr 2; ring

private lemma pole_real_integral_eval {ε δ₀ x μ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∫ y in Ioo (0 : ℝ) δ₀,
      ((1 : ℂ) / ((Real.pi : ℂ) * ((x ^ (2 * μ) : ℝ) : ℂ) *
        ((ε : ℂ) + (y : ℂ) * Complex.I))).re =
      Real.arctan (δ₀ / ε) / (Real.pi * x ^ (2 * μ)) := by
  have hpt : ∀ y : ℝ,
      ((1 : ℂ) / ((Real.pi : ℂ) * ((x ^ (2 * μ) : ℝ) : ℂ) *
        ((ε : ℂ) + (y : ℂ) * Complex.I))).re =
        (ε / (ε ^ 2 + y ^ 2)) * (Real.pi * x ^ (2 * μ))⁻¹ := fun y ↦ by
    rw [← Complex.ofReal_mul, re_one_div_ofReal_mul_add_I]
  simp_rw [hpt, integral_mul_const]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ₀.le]
  have hd : ∀ y ∈ uIcc (0 : ℝ) δ₀,
      HasDerivAt (fun t : ℝ ↦ Real.arctan (t / ε)) (ε / (ε ^ 2 + y ^ 2)) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_id' y).div_const ε).arctan
    refine h1.congr_deriv ?_
    field_simp [hε.ne']
  have hint : IntervalIntegrable (fun y : ℝ ↦ ε / (ε ^ 2 + y ^ 2)) volume 0 δ₀ :=
    (ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_pow 2)) fun y _ ↦
      (by positivity : 0 < ε ^ 2 + y ^ 2).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, zero_div, Real.arctan_zero, sub_zero,
    ← div_eq_mul_inv]

private lemma uniform_small_interval_bound {d : ℕ} {μ x lam δ₀ ε₀ : ℝ}
    (hμ0 : 0 < μ) (hlam : 0 < lam) (hx : 0 < x)
    (hδ₀_1 : δ₀ ≤ 1 / 4) (hδ₀_x : δ₀ ≤ x / 2)
    (hε₀_1 : ε₀ ≤ 1 / 16) (hε₀_x : ε₀ ≤ x / 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε y : ℝ}, 0 < ε → ε < ε₀ → 0 < y → y < δ₀ →
      ‖verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I) -
          (1 : ℂ) / ((Real.pi : ℂ) * ((x ^ (2 * μ) : ℝ) : ℂ) *
            ((ε : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M := by
  let R₀ : ℝ := 5 / 16
  have hsin_lb : ∀ {ε y : ℝ}, 0 < ε → ε < ε₀ → 0 < y → y < δ₀ →
      (Real.pi / 4) * ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ :=
    fun hε0 hε1 _ _ ↦ quarter_pi_mul_norm_le_norm_sin_pi_mul hε0 (hε1.le.trans hε₀_1)
  have hz_norm_le : ∀ {ε y : ℝ}, 0 < ε → ε < ε₀ → 0 < y → y < δ₀ →
      ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ ≤ 5 / 16 := by
    intro ε y hε0 hε1 hy0 hy1
    have htri := norm_add_le (ε : ℂ) ((y : ℂ) * Complex.I)
    have hn : ‖(ε : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ = ε + y := by
      simp [Complex.norm_real, abs_of_pos hε0, abs_of_pos hy0]
    rw [hn] at htri
    linarith
  have hw_re_lb : ∀ {ε y : ℝ}, 0 < ε → ε < ε₀ → 0 < y → y < δ₀ →
      (3 / 4 : ℝ) * x ^ 2 ≤ (((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2).re := by
    intro ε y _ _ hy0 hy1
    have hre : (((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2).re =
        x ^ 2 + ε ^ 2 - y ^ 2 := by
      simp [sq, Complex.mul_re]; ring
    rw [hre]
    nlinarith [sq_nonneg ε, show y ^ 2 ≤ (x / 2) ^ 2 by nlinarith]
  let c_low : ℝ := (3 / 4 : ℝ) * x ^ 2
  have hc_low : 0 < c_low := by positivity
  let M₁ : ℝ := (4 / Real.pi) * ((lam + (d : ℝ) * Real.pi) *
    Real.exp ((lam + (d : ℝ) * Real.pi) * R₀)) * c_low ^ (-μ)
  let M₂ : ℝ := (4 / Real.pi) * (|μ| * (2 * R₀) * c_low ^ (-(μ + 1)))
  let M₃ : ℝ := (2 * Real.pi ^ 2 / Real.pi) * (Real.cosh (Real.pi * R₀)) * x ^ (-2 * μ)
  refine ⟨M₁ + M₂ + M₃, by positivity, ?_⟩
  intro ε y hε0 hε1 hy0 hy1
  set z : ℂ := (ε : ℂ) + (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hzR := hz_norm_le hε0 hε1 hy0 hy1
  have hsin_ge := hsin_lb hε0 hε1 hy0 hy1
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsin_ge
    linarith [mul_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)) hz_norm_pos]
  have hre_z2 : c_low ≤ (z ^ 2 + (x : ℂ) ^ 2).re := hw_re_lb hε0 hε1 hy0 hy1
  have hpow_ne : (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    have hsp : z ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hc_low.trans_le hre_z2))
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  have hpow_x_ne : ((x ^ (2 * μ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsplit : verticalPhaseKernel d μ x lam z -
      (1 : ℂ) / ((Real.pi : ℂ) * ((x ^ (2 * μ) : ℝ) : ℂ) * z) =
      (Complex.exp (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z) - 1) /
          (Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) +
        (((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ)) /
          Complex.sin ((Real.pi : ℂ) * z) +
        ((x ^ (-2 * μ) : ℝ) : ℂ) *
          (((Real.pi : ℂ) * z - Complex.sin ((Real.pi : ℂ) * z)) /
            ((Real.pi : ℂ) * z * Complex.sin ((Real.pi : ℂ) * z))) := by
    have hinv_x : (((x ^ (2 * μ) : ℝ) : ℂ))⁻¹ = ((x ^ (-(2 * μ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Real.rpow_neg hx.le]
    rw [verticalPhaseKernel, contourKernelMinus_def, mul_div_assoc', ← Complex.exp_add]
    have hexp_eq : (d : ℂ) * Complex.I * (Real.pi : ℂ) * z + -(lam : ℂ) * z =
        ((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z := by ring
    rw [hexp_eq]
    field_simp [hsin_ne, hpow_ne, hpow_x_ne, hpi_ne, hz_ne]
    rw [← hinv_x]
    field_simp [hpow_x_ne]
    ring
  have hT1 : ‖(Complex.exp (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z) - 1) /
      (Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))‖ ≤ M₁ := by
    have hcoeff_norm : ‖(d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)‖ ≤
        lam + (d : ℝ) * Real.pi := by
      have h1 := norm_sub_le ((d : ℂ) * Complex.I * (Real.pi : ℂ)) (lam : ℂ)
      have h2 : ‖(d : ℂ) * Complex.I * (Real.pi : ℂ)‖ = (d : ℝ) * Real.pi := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      have h3 : ‖(lam : ℂ)‖ = lam := by simp [Complex.norm_real, abs_of_pos hlam]
      linarith
    have hexp_n : ‖Complex.exp (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z) - 1‖ ≤
        (lam + (d : ℝ) * Real.pi) * Real.exp ((lam + (d : ℝ) * Real.pi) * R₀) * ‖z‖ := by
      have hb := norm_exp_sub_one_le (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z)
      have hprod : ‖((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z‖ ≤
          (lam + (d : ℝ) * Real.pi) * ‖z‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcoeff_norm (norm_nonneg z)
      have hprod_R : ‖((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z‖ ≤
          (lam + (d : ℝ) * Real.pi) * R₀ :=
        hprod.trans (mul_le_mul_of_nonneg_left hzR (by positivity))
      have he : Real.exp ‖((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z‖ ≤
          Real.exp ((lam + (d : ℝ) * Real.pi) * R₀) := Real.exp_le_exp.mpr hprod_R
      have hfin := mul_le_mul hprod he (Real.exp_pos _).le (by positivity)
      exact hb.trans (hfin.trans_eq (by ring))
    have hpow_ge : c_low ^ μ ≤ ‖(z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖ := by
      rw [Complex.norm_cpow_real]
      exact Real.rpow_le_rpow hc_low.le (hre_z2.trans (Complex.re_le_norm _)) hμ0.le
    have hden_ge : (Real.pi / 4 * ‖z‖) * c_low ^ μ ≤
        ‖Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖ := by
      rw [norm_mul]; exact mul_le_mul hsin_ge hpow_ge (by positivity) (by positivity)
    rw [norm_div]
    have hq := div_le_div₀ (by positivity) hexp_n (by positivity) hden_ge
    have heq : ((lam + (d : ℝ) * Real.pi) * Real.exp ((lam + (d : ℝ) * Real.pi) * R₀) * ‖z‖) /
        ((Real.pi / 4 * ‖z‖) * c_low ^ μ) = M₁ := by
      dsimp [M₁]
      rw [Real.rpow_neg hc_low.le]
      field_simp [Real.pi_ne_zero, hz_norm_pos.ne', (Real.rpow_pos_of_pos hc_low μ).ne']
    exact hq.trans_eq heq
  have hT2 : ‖(((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ)) /
      Complex.sin ((Real.pi : ℂ) * z)‖ ≤ M₂ := by
    have hftc : ∫ s in (0 : ℝ)..1,
        (-(μ : ℂ) * z ^ 2 * ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2) ^ (-((μ + 1 : ℝ) : ℂ))) =
        ((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ) := by
      have hs_sp : ∀ s ∈ uIcc (0 : ℝ) 1, (s : ℂ) * z ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hre_s : ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2).re = x ^ 2 + s * (ε ^ 2 - y ^ 2) := by
          simp [z, sq, Complex.mul_re]; ring
        have hpos : 0 < x ^ 2 + s * (ε ^ 2 - y ^ 2) := by
          have h1 : -(x / 2) ^ 2 ≤ ε ^ 2 - y ^ 2 := by nlinarith [sq_nonneg ε]
          nlinarith [hs.1, hs.2, sq_nonneg (x / 2)]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (hre_s ▸ hpos))
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ ((u : ℂ) * z ^ 2 + (x : ℂ) ^ 2) ^ (-(μ : ℂ)))
            (-(μ : ℂ) * z ^ 2 * ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2) ^ (-((μ + 1 : ℝ) : ℂ))) s := by
        intro s hs
        have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z ^ 2 + (x : ℂ) ^ 2) (z ^ 2) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z ^ 2)).add_const
            ((x : ℂ) ^ 2)
        have hcp := ((hasDerivAt_id ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2)).cpow_const
          (c := -(μ : ℂ)) (hs_sp s hs)).comp s hlin
        refine hcp.congr_deriv ?_
        rw [id_eq, show -(μ : ℂ) - 1 = -((μ + 1 : ℝ) : ℂ) by push_cast; ring]
        ring
      have hint : IntervalIntegrable (fun s : ℝ ↦
          -(μ : ℂ) * z ^ 2 * ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2) ^ (-((μ + 1 : ℝ) : ℂ)))
          volume 0 1 := by
        refine (ContinuousOn.mul continuousOn_const ?_).intervalIntegrable
        intro s hs
        have hcont_lin : Continuous (fun u : ℝ ↦ (u : ℂ) * z ^ 2 + (x : ℂ) ^ 2) := by fun_prop
        have hcp : ContinuousAt (fun w : ℂ ↦ w ^ (-((μ + 1 : ℝ) : ℂ)))
            ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2) :=
          ((hasDerivAt_id ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2)).cpow_const (hs_sp s hs)).continuousAt
        exact (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-((μ + 1 : ℝ) : ℂ)))
          (f := fun u : ℝ ↦ (u : ℂ) * z ^ 2 + (x : ℂ) ^ 2) hcp
          (hcont_lin.continuousAt (x := s))).continuousWithinAt
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      refine hev.trans ?_
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_add]
      rw [Complex.cpow_neg, ← Complex.ofReal_neg,
        show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
        Nat.cast_ofNat]
      congr 2; ring_nf
    have hdiff_bd : ‖((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ)‖ ≤
        |μ| * ‖z‖ ^ 2 * c_low ^ (-(μ + 1)) := by
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := |μ| * ‖z‖ ^ 2 * c_low ^ (-(μ + 1))) fun s hs ↦ ?_).trans
        (by simp only [sub_zero, abs_one, mul_one, le_refl])
      rw [uIoc_of_le zero_le_one] at hs
      have hre_s : c_low ≤ ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2).re := by
        have hre_eq : ((s : ℂ) * z ^ 2 + (x : ℂ) ^ 2).re = x ^ 2 + s * (ε ^ 2 - y ^ 2) := by
          simp [z, sq, Complex.mul_re]; ring
        rw [hre_eq]
        have h1 : -(x / 2) ^ 2 ≤ ε ^ 2 - y ^ 2 := by nlinarith [sq_nonneg ε]
        dsimp [c_low]; nlinarith [hs.1, hs.2]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        ← Complex.ofReal_neg, Complex.norm_cpow_real]
      have hpow_le : ‖(s : ℂ) * z ^ 2 + (x : ℂ) ^ 2‖ ^ (-(μ + 1)) ≤ c_low ^ (-(μ + 1)) :=
        Real.rpow_le_rpow_of_nonpos hc_low (hre_s.trans (Complex.re_le_norm _)) (by linarith)
      gcongr
    have hq := div_le_div₀ (by positivity) hdiff_bd (by positivity) hsin_ge
    have h1 : (|μ| * ‖z‖ ^ 2 * c_low ^ (-(μ + 1))) / (Real.pi / 4 * ‖z‖) =
        (4 / Real.pi) * (|μ| * ‖z‖ * c_low ^ (-(μ + 1))) := by
      field_simp [Real.pi_ne_zero, hz_norm_pos.ne']
    have h2 : (4 / Real.pi) * (|μ| * ‖z‖ * c_low ^ (-(μ + 1))) ≤ M₂ := by
      have hz2R : ‖z‖ ≤ 2 * R₀ := by dsimp [R₀]; linarith
      dsimp [M₂]; gcongr
    rw [norm_div]
    exact hq.trans (h1.symm ▸ h2)
  have hT3 : ‖((x ^ (-2 * μ) : ℝ) : ℂ) *
      (((Real.pi : ℂ) * z - Complex.sin ((Real.pi : ℂ) * z)) /
        ((Real.pi : ℂ) * z * Complex.sin ((Real.pi : ℂ) * z)))‖ ≤ M₃ := by
    have hs1 : ‖(Real.pi : ℂ) * z - Complex.sin ((Real.pi : ℂ) * z)‖ ≤
        (1 / 2 : ℝ) * (Real.pi * ‖z‖) ^ 3 * Real.cosh (Real.pi * R₀) := by
      rw [norm_sub_rev]
      have hb := norm_sin_sub_id_le ((Real.pi : ℂ) * z)
      have hn : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [hn] at hb
      have hcosh : Real.cosh (Real.pi * ‖z‖) ≤ Real.cosh (Real.pi * R₀) :=
        Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hzR Real.pi_pos.le)
      exact hb.trans (by gcongr)
    have hden_ge : (Real.pi * ‖z‖) * (Real.pi / 4 * ‖z‖) ≤
        ‖(Real.pi : ℂ) * z * Complex.sin ((Real.pi : ℂ) * z)‖ := by
      rw [norm_mul, show ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]]
      exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), norm_div]
    have hq := div_le_div₀ (by positivity) hs1 (by positivity) hden_ge
    have h1 : x ^ (-2 * μ) * (((1 / 2 : ℝ) * (Real.pi * ‖z‖) ^ 3 * Real.cosh (Real.pi * R₀)) /
        ((Real.pi * ‖z‖) * (Real.pi / 4 * ‖z‖))) =
        (2 * Real.pi ^ 2 / Real.pi) * Real.cosh (Real.pi * R₀) * x ^ (-2 * μ) * ‖z‖ := by
      field_simp [Real.pi_ne_zero, hz_norm_pos.ne']; ring
    have h2 : (2 * Real.pi ^ 2 / Real.pi) * Real.cosh (Real.pi * R₀) * x ^ (-2 * μ) * ‖z‖ ≤
        M₃ := by
      dsimp [M₃]
      have hR1 : R₀ ≤ 1 := by norm_num [R₀]
      exact mul_le_of_le_one_right (by positivity) (hzR.trans hR1)
    exact (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hx.le _)).trans (h1.symm ▸ h2)
  rw [hsplit]
  have h1 := norm_add_le
    ((Complex.exp (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z) - 1) /
      (Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) +
      (((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * z))
    (((x ^ (-2 * μ) : ℝ) : ℂ) *
      (((Real.pi : ℂ) * z - Complex.sin ((Real.pi : ℂ) * z)) /
        ((Real.pi : ℂ) * z * Complex.sin ((Real.pi : ℂ) * z))))
  have h2 := norm_add_le
    ((Complex.exp (((d : ℂ) * Complex.I * (Real.pi : ℂ) - (lam : ℂ)) * z) - 1) /
      (Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)))
    ((((z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ - ((x ^ (-2 * μ) : ℝ) : ℂ)) /
      Complex.sin ((Real.pi : ℂ) * z))
  linarith

private lemma branch_integrand_re_lt_limit {d : ℕ}
    {μ x lam y : ℝ} (hy0 : 0 < y) (hyx : y < x) :
    Tendsto (fun ε : ℝ ↦
        (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re)
      (𝓝[>] 0)
      (𝓝 (-(Real.exp (-(d : ℝ) * Real.pi * y) *
          (Real.sin (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ))) := by
  have hpos : 0 < x ^ 2 - y ^ 2 := by nlinarith
  have hsh_pos : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy0)
  have hpow_pos : 0 < (x ^ 2 - y ^ 2) ^ μ := Real.rpow_pos_of_pos hpos μ
  have hden_ne : Complex.I * (Real.sinh (Real.pi * y) : ℂ) *
      (((x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsh_pos.ne'))
      (Complex.ofReal_ne_zero.mpr hpow_pos.ne')
  have ht_exp : Tendsto (fun ε : ℝ ↦
      Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0)
      (𝓝 (Complex.exp
        (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)))) := by
    have hc : Continuous (fun ε : ℝ ↦
        Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))) := by fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, zero_add]
    calc (d : ℂ) * Complex.I * (Real.pi : ℂ) * ((y : ℂ) * Complex.I) +
          -(lam : ℂ) * ((y : ℂ) * Complex.I)
        = (d : ℂ) * (Real.pi : ℂ) * (y : ℂ) * Complex.I ^ 2 -
            Complex.I * (lam : ℂ) * (y : ℂ) := by ring
      _ = -(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ) := by
          rw [Complex.I_sq]; ring
  have ht_sin : Tendsto (fun ε : ℝ ↦
      Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sinh (Real.pi * y) : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦
        Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))) := by fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    simp only [Complex.ofReal_zero, zero_add]
    rw [show (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
    ring
  have ht_den := ht_sin.mul (tendsto_cpow_vertical_lt (μ := μ) hyx hy0)
  have ht_all : Tendsto (fun ε : ℝ ↦
      verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
        (Complex.I * (Real.sinh (Real.pi * y) : ℂ) * (((x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ)))) := by
    refine (ht_exp.div ht_den hden_ne).congr fun ε ↦ ?_
    dsimp [verticalPhaseKernel, contourKernelMinus_def]; ring
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht_all
  refine hre.trans_eq (congrArg 𝓝 ?_)
  have hexp_split : Complex.exp
      (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) =
      ((Real.exp (-(d : ℝ) * Real.pi * y) : ℝ) : ℂ) *
        (((Real.cos (lam * y) : ℝ) : ℂ) - Complex.I * ((Real.sin (lam * y) : ℝ) : ℂ)) := by
    rw [sub_eq_add_neg, Complex.exp_add, show -(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) =
        ((-(d : ℝ) * Real.pi * y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      show -(Complex.I * (lam : ℂ) * (y : ℂ)) = (-((lam * y : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hval : Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
      (Complex.I * (Real.sinh (Real.pi * y) : ℂ) * (((x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ)) =
      ((-(Real.exp (-(d : ℝ) * Real.pi * y) *
          (Real.sin (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ) : ℝ) : ℂ) -
        Complex.I * ((Real.exp (-(d : ℝ) * Real.pi * y) *
          (Real.cos (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ) := by
    rw [hexp_split]
    have h1 : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
    have h2 : (((x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpow_pos.ne'
    push_cast
    field_simp [h1, h2, Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hval, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma branch_integrand_re_gt_limit {d : ℕ}
    {μ x lam y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Tendsto (fun ε : ℝ ↦
        (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re)
      (𝓝[>] 0)
      (𝓝 (-(Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
            ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))).re)) := by
  have hpos : 0 < y ^ 2 - x ^ 2 := by nlinarith
  have hy0 : 0 < y := hx.trans hxy
  have hsh_pos : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy0)
  have hpow_pos : 0 < (y ^ 2 - x ^ 2) ^ μ := Real.rpow_pos_of_pos hpos μ
  have hden_ne : Complex.I * (Real.sinh (Real.pi * y) : ℂ) *
      (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsh_pos.ne'))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hpow_pos.ne'))
  have ht_exp : Tendsto (fun ε : ℝ ↦
      Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0)
      (𝓝 (Complex.exp
        (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)))) := by
    have hc : Continuous (fun ε : ℝ ↦
        Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))) := by fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, zero_add]
    calc (d : ℂ) * Complex.I * (Real.pi : ℂ) * ((y : ℂ) * Complex.I) +
          -(lam : ℂ) * ((y : ℂ) * Complex.I)
        = (d : ℂ) * (Real.pi : ℂ) * (y : ℂ) * Complex.I ^ 2 -
            Complex.I * (lam : ℂ) * (y : ℂ) := by ring
      _ = -(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ) := by
          rw [Complex.I_sq]; ring
  have ht_sin : Tendsto (fun ε : ℝ ↦
      Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sinh (Real.pi * y) : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦
        Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))) := by fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
    simp only [Complex.ofReal_zero, zero_add]
    rw [show (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, Complex.ofReal_sinh]
    ring
  have ht_den := ht_sin.mul (tendsto_cpow_vertical_gt (μ := μ) hx hxy)
  have ht_all : Tendsto (fun ε : ℝ ↦
      verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
        (Complex.I * (Real.sinh (Real.pi * y) : ℂ) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ))))) := by
    refine (ht_exp.div ht_den hden_ne).congr fun ε ↦ ?_
    dsimp [verticalPhaseKernel, contourKernelMinus_def]; ring
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht_all
  refine hre.trans_eq (congrArg 𝓝 ?_)
  rw [← Complex.neg_re]
  congr 1
  have hI_inv : (Complex.I)⁻¹ = -Complex.I := by simp
  have hexp_inv : (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)))⁻¹ =
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have h1 : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
  have h2 : (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpow_pos.ne'
  have heq_I : -(Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))) =
      (Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)))⁻¹ := by
    rw [mul_inv, hI_inv, hexp_inv]; ring
  calc (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
          (Complex.I * (Real.sinh (Real.pi * y) : ℂ) *
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ))))
      = (Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)))⁻¹ *
          (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
            ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ))) := by
        field_simp [h1, h2, Complex.I_ne_zero, Complex.exp_ne_zero _]
    _ = -(Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
            ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))) := by
        rw [← heq_I]; ring

private lemma integrableOn_x_sq_sub_y_sq_rpow_neg {μ x : ℝ} (hμ1 : μ < 1) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ (x ^ 2 - y ^ 2) ^ (-μ)) (Ioo 0 x) := by
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) (Ioo 0 1) := by
    have hint1 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using h1.symm.comp_sub_left 1
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ))
        (volume.restrict (Ioo 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦
        Or.inl (by dsimp; nlinarith [ht.1, ht.2])
    refine (hint1.const_mul (max 1 (2 ^ (-μ)))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hadd_pos : 0 < 1 + t := by linarith [ht.1]
    have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hfac : (1 - t ^ 2) ^ (-μ) = (1 + t) ^ (-μ) * (1 - t) ^ (-μ) := by
      rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd_pos.le hsub_pos.le]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _), hfac]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
    rcases le_or_gt 0 (-μ) with hneg | hneg
    · exact (Real.rpow_le_rpow hadd_pos.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
        (Real.rpow_zero _)).trans (le_max_left _ _)
  have hint_u : IntegrableOn (fun y : ℝ ↦ (1 - (x⁻¹ * y) ^ 2) ^ (-μ)) (Ioo 0 x) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_sub
    have h2 := h1.comp_mul_left (c := x⁻¹)
    rwa [zero_div, div_inv_eq_mul, one_mul] at h2
  refine IntegrableOn.congr_fun (hint_u.const_mul (x ^ (-2 * μ)))
    (fun y hy ↦ ?_) measurableSet_Ioo
  have h1y : 0 < 1 - (x⁻¹ * y) ^ 2 := by
    have hy0 : 0 < y / x := div_pos hy.1 hx
    have hy1 : y / x < 1 := (div_lt_one hx).mpr hy.2
    rw [← div_eq_inv_mul]; nlinarith
  have heq : x ^ 2 - y ^ 2 = x ^ 2 * (1 - (x⁻¹ * y) ^ 2) := by
    field_simp [hx.ne']
  rw [heq, Real.mul_rpow (sq_nonneg x) h1y.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
    Nat.cast_ofNat]
  congr 1; ring

private lemma integrableOn_exp_neg_pi_div_y_sq_sub_x_sq {μ x : ℝ} (hμ1 : μ < 1) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.pi * y) / (y ^ 2 - x ^ 2) ^ μ) (Ioi x) := by
  have hb := (integrableOn_exp_neg_mul_sq_sub_one_rpow (X := ((Real.pi * x : ℝ) : ℂ)) hμ1
    (by simp [Real.pi_pos, hx])).norm
  have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ)
      (Ioi 1) := by
    refine IntegrableOn.congr_fun hb (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    have hpos : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      show (-((Real.pi * x : ℝ) : ℂ) * (t : ℂ)).re = -(Real.pi * x * t) by simp]
  have hcomp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(Real.pi * x * (x⁻¹ * y))) /
      ((x⁻¹ * y) ^ 2 - 1) ^ μ) (Ioi x) := by
    have hiff := integrableOn_Ioi_comp_mul_left_iff
      (f := fun t : ℝ ↦ Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) x (inv_pos.mpr hx)
    rw [inv_mul_cancel₀ hx.ne'] at hiff
    exact hiff.mpr hreal
  refine IntegrableOn.congr_fun (hcomp.const_mul (x ^ (-2 * μ)))
    (fun y (hy : x < y) ↦ ?_) measurableSet_Ioi
  have h1y : 0 < (x⁻¹ * y) ^ 2 - 1 := by
    have hy1 : 1 < x⁻¹ * y := by rw [← div_eq_inv_mul]; exact (one_lt_div hx).mpr hy
    nlinarith
  have heq : y ^ 2 - x ^ 2 = x ^ 2 * ((x⁻¹ * y) ^ 2 - 1) := by field_simp [hx.ne']
  have hpi : -(Real.pi * x * (x⁻¹ * y)) = -Real.pi * y := by field_simp [hx.ne']
  rw [heq, Real.mul_rpow (sq_nonneg x) h1y.le, hpi, ← Real.rpow_natCast x 2,
    ← Real.rpow_mul hx.le, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
    ← Real.rpow_neg hx.le, show -(2 * μ) = -2 * μ by ring]
  ring

private lemma branchIntegral_ofReal_eq_Ioo_y {d : ℕ} (hd : d = 0 ∨ d = 1)
    {μ x lam : ℝ} (hx : 0 < x) :
    (if d = 0 then branchIntegralMinus μ (x : ℂ) lam else branchIntegralPlus μ (x : ℂ) lam) =
      (((∫ y in Ioo (0 : ℝ) x, Real.exp (-(d : ℝ) * Real.pi * y) *
          (Real.sin (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ : ℝ) : ℂ)) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (-(d : ℝ) * Real.pi * y) *
    (Real.sin (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ
  have hch_iv : ∫ t in (0 : ℝ)..1, f (x * t) = x⁻¹ * ∫ y in (0 : ℝ)..x, f y := by
    simpa [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1) hx.ne'
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hch_iv
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, f (x * t) =
      x ^ (-2 * μ) * ∫ t in Ioo (0 : ℝ) 1, Real.exp (-(d : ℝ) * Real.pi * x * t) *
        (Real.sin (lam * x * t) / Real.sinh (Real.pi * x * t)) / (1 - t ^ 2) ^ μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only [f]
    rw [show x ^ 2 - (x * t) ^ 2 = x ^ 2 * (1 - t ^ 2) by ring,
      Real.mul_rpow (sq_nonneg x) h1t.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
      Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hx.le]
    have hre : -(d : ℝ) * Real.pi * (x * t) = -(d : ℝ) * Real.pi * x * t := by ring
    have h1 : lam * (x * t) = lam * x * t := by ring
    have h2 : Real.pi * (x * t) = Real.pi * x * t := by ring
    rw [hre, h1, h2, show -(2 * μ) = -2 * μ by ring]; ring
  have hmul := congrArg (x * ·) hch_iv
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hcongr, ← mul_assoc,
    show x * x ^ (-2 * μ) = x ^ (1 - 2 * μ) by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring] at hmul
  rcases hd with rfl | rfl
  · simp only [↓reduceIte, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul] at hmul ⊢
    rw [branchIntegralMinus_ofReal μ hx lam]
    dsimp [f] at hmul
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul] at hmul
    rw [hmul]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_one] at hmul ⊢
    rw [branchIntegralPlus_ofReal μ hx lam]
    dsimp [f] at hmul
    simp only [Nat.cast_one, neg_one_mul] at hmul ⊢
    rw [hmul]

private lemma besselSumHol_ofReal_eq_Ioi_y {d : ℕ} (hd : d = 0 ∨ d = 1)
    {μ x lam : ℝ} (hμ1 : μ < 1) (hx : 0 < x) :
    (if d = 0 then besselSumMinusHol μ (x : ℂ) lam else besselSumPlusHol μ (x : ℂ) lam) =
      (((∫ y in Ioi x, (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
            ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))).re : ℝ) : ℂ)) := by
  have hch := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
        ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))).re) 1 hx
  rw [mul_one, smul_eq_mul] at hch
  have hcongr : ∫ t in Ioi (1 : ℝ),
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * ((x * t : ℝ) : ℂ) -
              Complex.I * (lam : ℂ) * ((x * t : ℝ) : ℂ)) /
            ((Real.sinh (Real.pi * (x * t)) : ℂ) *
              ((((x * t) ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))).re =
      x ^ (-2 * μ) * ∫ t in Ioi (1 : ℝ),
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))).re := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have h1t : 0 < t ^ 2 - 1 := by nlinarith
    have hden : ((x * t) ^ 2 - x ^ 2) ^ μ = x ^ (2 * μ) * (t ^ 2 - 1) ^ μ := by
      rw [show (x * t) ^ 2 - x ^ 2 = x ^ 2 * (t ^ 2 - 1) by ring,
        Real.mul_rpow (sq_nonneg x) h1t.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      congr 1
    have hexp_eq : -(d : ℂ) * (Real.pi : ℂ) * ((x * t : ℝ) : ℂ) -
          Complex.I * (lam : ℂ) * ((x * t : ℝ) : ℂ) =
        -((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [hexp_eq, hden, Complex.ofReal_mul]
    have hsplit_c : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
            (x : ℂ) * (t : ℂ)) /
          ((Real.sinh (Real.pi * (x * t)) : ℂ) *
            (((x ^ (2 * μ) : ℝ) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))) =
        ((x ^ (-2 * μ) : ℝ) : ℂ) *
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
                (x : ℂ) * (t : ℂ)) /
              ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))) := by
      have hx2_ne : ((x ^ (2 * μ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
      have hxneg_eq : ((x ^ (-2 * μ) : ℝ) : ℂ) = (((x ^ (2 * μ) : ℝ) : ℂ))⁻¹ := by
        rw [← Complex.ofReal_inv, ← Real.rpow_neg hx.le, neg_mul]
      rw [hxneg_eq, mul_assoc Real.pi x t]
      field_simp [hx2_ne]
    rw [hsplit_c, Complex.re_ofReal_mul]
  have hmul := congrArg (x * ·) hch
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hcongr, ← mul_assoc,
    show x * x ^ (-2 * μ) = x ^ (1 - 2 * μ) by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring] at hmul
  have hint_c : IntegrableOn
      (fun t : ℝ ↦
        Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))
      (Ioi 1) := by
    have hdom := integrableOn_exp_neg_mul_sq_sub_one_rpow (X := ((Real.pi * x : ℝ) : ℂ)) hμ1
      (by simp [Real.pi_pos, hx])
    let c_x : ℝ := (1 - Real.exp (-2 * Real.pi * x)) / 2
    have hcx_pos : 0 < c_x := by
      dsimp [c_x]
      have : Real.exp (-2 * Real.pi * x) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hx])
      linarith
    refine (hdom.norm.const_mul c_x⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun t (ht : 1 < t) ↦ ?_)
      · exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
            (x : ℂ) * (t : ℂ))).continuousOn
      · exact (Complex.continuous_ofReal.comp
            (Real.continuous_sinh.comp (by fun_prop))).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
              Or.inl (by dsimp; nlinarith)))
      · have hsh : Real.sinh (Real.pi * x * t) ≠ 0 :=
          (Real.sinh_pos_iff.mpr (by positivity)).ne'
        have hp : (t ^ 2 - 1) ^ μ ≠ 0 := (Real.rpow_pos_of_pos (by nlinarith) μ).ne'
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsh) (Complex.ofReal_ne_zero.mpr hp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hsh_lb : c_x * Real.exp (Real.pi * x * t) ≤ Real.sinh (Real.pi * x * t) := by
        have he : Real.exp (-2 * Real.pi * x * t) ≤ Real.exp (-2 * Real.pi * x) := by
          have hpx : 0 < Real.pi * x := mul_pos Real.pi_pos hx
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hsh_eq : Real.sinh (Real.pi * x * t) =
            ((1 - Real.exp (-2 * Real.pi * x * t)) / 2) * Real.exp (Real.pi * x * t) := by
          rw [Real.sinh_eq]
          have h1 : Real.exp (-(Real.pi * x * t)) =
              Real.exp (-2 * Real.pi * x * t) * Real.exp (Real.pi * x * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1]; ring
        rw [hsh_eq]
        exact mul_le_mul_of_nonneg_right (by dsimp [c_x]; linarith) (Real.exp_pos _).le
      have hsh_pos : 0 < Real.sinh (Real.pi * x * t) := Real.sinh_pos_iff.mpr (by positivity)
      have hpos : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
      have hpref : ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
        simp [Complex.norm_exp]
      have hexp_norm : ‖Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
          (x : ℂ) * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.mpr ?_
        have hre : (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)).re =
            -(d : ℝ) * Real.pi * x * t := by simp [Complex.mul_re]
        rw [hre]
        have hnn : 0 ≤ (d : ℝ) * Real.pi * x * t := by positivity
        linarith
      have hrhs : c_x⁻¹ * ‖Complex.exp (-((Real.pi * x : ℝ) : ℂ) * (t : ℂ)) /
          (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)‖ =
          c_x⁻¹ * (Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) := by
        rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          show (-((Real.pi * x : ℝ) : ℂ) * (t : ℂ)).re = -(Real.pi * x * t) by simp]
      rw [norm_mul, hpref, one_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hsh_pos.le, Real.norm_of_nonneg hpos.le, hrhs]
      have hq : ‖Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
            (x : ℂ) * (t : ℂ))‖ / (Real.sinh (Real.pi * x * t) * (t ^ 2 - 1) ^ μ) ≤
          1 / ((c_x * Real.exp (Real.pi * x * t)) * (t ^ 2 - 1) ^ μ) :=
        div_le_div₀ (by positivity) hexp_norm (by positivity)
          (mul_le_mul_of_nonneg_right hsh_lb hpos.le)
      have hinv : 1 / ((c_x * Real.exp (Real.pi * x * t)) * (t ^ 2 - 1) ^ μ) =
          c_x⁻¹ * (Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) := by
        rw [Real.exp_neg]; field_simp [hcx_pos.ne', (Real.exp_pos (Real.pi * x * t)).ne',
          hpos.ne']
      exact hq.trans_eq hinv
  have hre_comm : x ^ (1 - 2 * μ) * ∫ t in Ioi (1 : ℝ),
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))).re =
      (2 * (((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          ∫ t in Ioi (1 : ℝ),
            Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
                (x : ℂ) * (t : ℂ)) /
              (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))).re := by
    have hint_div : ∫ t in Ioi (1 : ℝ),
          Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) =
        (1 / 2 : ℂ) * ∫ t in Ioi (1 : ℝ),
          Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)) /
            ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hmul2 : 2 * (((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          ((1 / 2 : ℂ) * ∫ t in Ioi (1 : ℝ),
            Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
                (x : ℂ) * (t : ℂ)) /
              ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))) =
        ((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
          ∫ t in Ioi (1 : ℝ),
            Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
                  (x : ℂ) * (t : ℂ)) /
                ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))) := by
      have hid := (integral_const_mul
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)))
        (fun t : ℝ ↦
          Complex.exp (-((d : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            ((Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))
        (μ := volume.restrict (Ioi (1 : ℝ)))).symm
      rw [← hid]
      ring
    rw [hint_div, hmul2, Complex.re_ofReal_mul]
    congr 1
    simp_rw [← Complex.reCLM_apply]
    exact Complex.reCLM.integral_comp_comm hint_c
  rcases hd with rfl | rfl
  · simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add] at hmul hre_comm ⊢
    rw [besselSumMinusHol_ofReal_eq_integral hμ1 hx lam]
    have hcongr_inl :
        (∫ t in Ioi (1 : ℝ),
          Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))) =
        ∫ t in Ioi (1 : ℝ),
          Complex.exp (-(Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [hcongr_inl, ← hre_comm, ← hmul]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_one, one_mul] at hmul hre_comm ⊢
    rw [besselSumPlusHol_ofReal_eq_integral hμ1 hx lam, ← hre_comm, ← hmul]

/-- Shared $\varepsilon \to 0^+$ contour limit along $\mathrm{Re}\,t = \varepsilon$ on $(0, \infty)$
for $d = 0$ ($S_\mu^-$) and $d = 1$ ($S_\mu^+$) when $0 < \mu < 1$, $\lambda > 0$, $x > 0$. -/
theorem tendsto_neg_verticalPhaseKernel_re_integral {d : ℕ} (hd : d = 0 ∨ d = 1)
    {μ x lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : 0 < x) (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
        (-(∫ y in Ioi (0 : ℝ),
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (-(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) +
        (if d = 0 then branchIntegralMinus μ (x : ℂ) lam else branchIntegralPlus μ (x : ℂ) lam) +
        (if d = 0 then besselSumMinusHol μ (x : ℂ) lam else besselSumPlusHol μ (x : ℂ) lam))) := by
  let δ₀ : ℝ := min (1 / 4) (x / 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_1 : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_x : δ₀ ≤ x / 2 := min_le_right _ _
  have hδ₀_lt_x : δ₀ < x := by linarith
  let ε₀ : ℝ := min (1 / 16) (x / 4)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_1 : ε₀ ≤ 1 / 16 := min_le_left _ _
  have hε₀_x : ε₀ ≤ x / 4 := min_le_right _ _
  have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_1.trans (by norm_num)
  have hint_ker : ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      IntegrableOn (fun y : ℝ ↦
        (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) (Ioi 0) := by
    intro ε hε0 hε1
    have hnot_int : ∀ n : ℤ, ε ≠ (n : ℝ) := fun n h ↦ by
      have hn1 : n < 1 := by exact_mod_cast (by linarith [hε1.trans_le hε₀_half] : (n : ℝ) < 1)
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
      linarith
    have hk := (integrable_vertical_contourKernelMinus (x := x) hμ0 hlam.le hε0
      hnot_int).integrableOn (s := Ioi 0)
    refine Complex.reCLM.integrable_comp ?_
    refine hk.norm.mono' ?_ ?_
    · refine ((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
            ((ε : ℂ) + (y : ℂ) * Complex.I))).continuousOn.aestronglyMeasurable
          measurableSet_Ioi |>.mul hk.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      dsimp [verticalPhaseKernel]; rw [norm_mul, Complex.norm_exp]
      have hre : ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
          ((ε : ℂ) + (y : ℂ) * Complex.I)).re = -(d : ℝ) * Real.pi * y := by
        simp [Complex.mul_re]
      rw [hre]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr <|
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) Real.pi_pos.le)
            hy.le)
  let P : ℝ → ℝ → ℝ := fun ε y ↦
    ((1 : ℂ) / ((Real.pi : ℂ) * ((x ^ (2 * μ) : ℝ) : ℂ) *
      ((ε : ℂ) + (y : ℂ) * Complex.I))).re
  have hint_P : ∀ {ε : ℝ}, 0 < ε → IntegrableOn (P ε) (Ioo 0 δ₀) := fun {ε} hε ↦ by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    refine Complex.continuous_re.comp_continuousOn ?_
    refine continuousOn_const.div ?_ fun y _ ↦ ?_
    · fun_prop
    · refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne')) ?_
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hsplit_int : ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∫ y in Ioi (0 : ℝ), (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ y in Ioo (0 : ℝ) δ₀, P ε y) +
        (∫ y in Ioo (0 : ℝ) δ₀,
          ((verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re - P ε y)) +
        (∫ y in Ioo δ₀ x,
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) +
        (∫ y in Ioi x,
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) := by
    intro ε hε0 hε1
    have hi := hint_ker hε0 hε1
    have h1 : ∫ y in Ioi (0 : ℝ),
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ y in Ioo (0 : ℝ) δ₀,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) +
          (∫ y in Ioi δ₀,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) := by
      have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hδ₀_pos.le))
      rw [Ioc_union_Ioi_eq_Ioi hδ₀_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu
      exact hu
    have h2 : ∫ y in Ioi δ₀,
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ y in Ioo δ₀ x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) +
          (∫ y in Ioi x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) := by
      have hiδ := hi.mono_set (Ioi_subset_Ioi hδ₀_pos.le)
      have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hiδ.mono_set Ioc_subset_Ioi_self) (hiδ.mono_set (Ioi_subset_Ioi hδ₀_lt_x.le))
      rw [Ioc_union_Ioi_eq_Ioi hδ₀_lt_x.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu
      exact hu
    have h0_sub : ∫ y in Ioo (0 : ℝ) δ₀,
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ y in Ioo (0 : ℝ) δ₀, P ε y) +
          (∫ y in Ioo (0 : ℝ) δ₀,
            ((verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re - P ε y)) := by
      have hi0 := hi.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) δ₀ ⊆ Ioi 0)
      have hip := hint_P hε0
      have hsub := integral_sub hi0 hip
      linarith [hsub]
    rw [h1, h2, h0_sub]; ring
  have hP_lim : Tendsto (fun ε : ℝ ↦ ∫ y in Ioo (0 : ℝ) δ₀, P ε y) (𝓝[>] 0)
      (𝓝 (1 / (2 * x ^ (2 * μ)))) := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∫ y in Ioo (0 : ℝ) δ₀, P ε y = Real.arctan (δ₀ / ε) / (Real.pi * x ^ (2 * μ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact pole_real_integral_eval hε hδ₀_pos
    have hdiv_tend : Tendsto (fun ε : ℝ ↦ δ₀ / ε) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ₀_pos
    have hat_tend : Tendsto (fun ε : ℝ ↦ Real.arctan (δ₀ / ε) / (Real.pi * x ^ (2 * μ)))
        (𝓝[>] 0) (𝓝 ((Real.pi / 2) / (Real.pi * x ^ (2 * μ)))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv_tend).div_const _
    have hval : (Real.pi / 2) / (Real.pi * x ^ (2 * μ)) = 1 / (2 * x ^ (2 * μ)) := by
      field_simp [Real.pi_ne_zero]
    rw [hval] at hat_tend
    exact hat_tend.congr' (hev.mono fun _ h ↦ h.symm)
  obtain ⟨M, _, hM_bd⟩ := uniform_small_interval_bound (d := d) hμ0 hlam hx
    hδ₀_1 hδ₀_x hε₀_1 hε₀_x
  let limLow : ℝ → ℝ := fun y ↦
    -(Real.exp (-(d : ℝ) * Real.pi * y) *
      (Real.sin (lam * y) / Real.sinh (Real.pi * y)) / (x ^ 2 - y ^ 2) ^ μ)
  have hpiece1 : Tendsto (fun ε : ℝ ↦ ∫ y in Ioo (0 : ℝ) δ₀,
        ((verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re - P ε y))
      (𝓝[>] 0) (𝓝 (∫ y in Ioo (0 : ℝ) δ₀, limLow y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      exact ((hint_ker hε.1 hε.2).mono_set Ioo_subset_Ioi_self |>.sub
        (hint_P hε.1)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hM_bd hε.1 hε.2 hy.1 hy.2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have h1 := branch_integrand_re_lt_limit (d := d) (μ := μ) (lam := lam) hy.1
        (hy.2.trans hδ₀_lt_x)
      have hP0 : Tendsto (fun ε : ℝ ↦ P ε y) (𝓝[>] 0) (𝓝 0) := by
        have hP_eq : ∀ ε : ℝ, 0 < ε →
            P ε y = ε / (Real.pi * x ^ (2 * μ) * (ε ^ 2 + y ^ 2)) := fun ε _ ↦ by
          dsimp [P]
          rw [← Complex.ofReal_mul, re_one_div_ofReal_mul_add_I,
            div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (ε ^ 2 + y ^ 2), ← div_eq_mul_inv]
        have hcont : ContinuousAt
            (fun ε : ℝ ↦ ε / (Real.pi * x ^ (2 * μ) * (ε ^ 2 + y ^ 2))) 0 :=
          continuousAt_id.div
            (continuousAt_const.mul ((continuousAt_id.pow 2).add continuousAt_const))
            (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Real.rpow_pos_of_pos hx _).ne')
              (by have : 0 < y := hy.1; positivity))
        have h0 : Tendsto (fun ε : ℝ ↦ ε / (Real.pi * x ^ (2 * μ) * (ε ^ 2 + y ^ 2)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact h0.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ (hP_eq ε hε).symm)
      simpa [limLow] using h1.sub hP0
  have hpiece2 : Tendsto (fun ε : ℝ ↦ ∫ y in Ioo δ₀ x,
        (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (∫ y in Ioo δ₀ x, limLow y)) := by
    let C₂ : ℝ := (Real.sinh (Real.pi * δ₀))⁻¹
    have hsh_pos : 0 < Real.sinh (Real.pi * δ₀) := Real.sinh_pos_iff.mpr (by positivity)
    have hdom2 : IntegrableOn (fun y : ℝ ↦ C₂ * (x ^ 2 - y ^ 2) ^ (-μ)) (Ioo δ₀ x) :=
      ((integrableOn_x_sq_sub_y_sq_rpow_neg hμ1 hx).mono_set
        (Ioo_subset_Ioo_left hδ₀_pos.le)).const_mul C₂
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ C₂ * (x ^ 2 - y ^ 2) ^ (-μ)) ?_ ?_ hdom2 ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      exact ((hint_ker hε.1 hε.2).mono_set (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi hδ₀_pos.le))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy0 : 0 < y := hδ₀_pos.trans hy.1
      have hpow_pos : 0 < x ^ 2 - y ^ 2 := by nlinarith [hy.2]
      have hexp1 : ‖Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
          ((ε : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
        have hre : ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
            ((ε : ℂ) + (y : ℂ) * Complex.I)).re = -(d : ℝ) * Real.pi * y := by
          simp [Complex.mul_re]
        rw [hre]
        have : 0 ≤ (d : ℝ) * Real.pi * y := by positivity
        linarith
      have hexp2 : ‖Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
        have hre : (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)).re = -lam * ε := by simp
        rw [hre]; nlinarith [hε.1]
      have hsin_lb : Real.sinh (Real.pi * δ₀) ≤
          ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ := by
        have h1 : Real.sinh (Real.pi * δ₀) ≤ Real.sinh (Real.pi * y) :=
          Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hy.1.le Real.pi_pos.le)
        have h2 : Real.sinh (Real.pi * y) ≤
            Real.sinh (Real.pi * |((ε : ℂ) + (y : ℂ) * Complex.I).im|) := by
          have him : |((ε : ℂ) + (y : ℂ) * Complex.I).im| = y := by
            simp [abs_of_pos hy0]
          rw [him]
        exact (h1.trans h2).trans (sinh_pi_mul_abs_im_le_norm_sin_pi_mul _)
      have hpow_ge : x ^ 2 - y ^ 2 ≤ ‖((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2‖ := by
        have h1 := norm_sq_add_ofReal_sq_ge_sub (ε := ε) (x := x) (y := y)
        rwa [abs_of_pos hpow_pos] at h1
      have hpow_norm_pos :
          0 < ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖ := by
        rw [Complex.norm_cpow_real]
        exact Real.rpow_pos_of_pos (hpow_pos.trans_le hpow_ge) μ
      have hpow_le : ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖⁻¹ ≤
          (x ^ 2 - y ^ 2) ^ (-μ) := by
        rw [Complex.norm_cpow_real, ← Real.rpow_neg (norm_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos hpow_pos hpow_ge (by linarith)
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      dsimp [verticalPhaseKernel, contourKernelMinus_def]
      rw [norm_mul, norm_div, norm_mul]
      calc ‖Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
              ((ε : ℂ) + (y : ℂ) * Complex.I))‖ *
            (‖Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ /
              (‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ *
                ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖))
          ≤ 1 * (1 / (Real.sinh (Real.pi * δ₀) *
                ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖)) := by
            refine mul_le_mul hexp1 ?_ (by positivity) zero_le_one
            exact div_le_div₀ zero_le_one hexp2 (mul_pos hsh_pos hpow_norm_pos)
              (mul_le_mul_of_nonneg_right hsin_lb hpow_norm_pos.le)
        _ = C₂ * ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖⁻¹ := by
            dsimp [C₂]; rw [one_mul, one_div, mul_inv, mul_comm]
        _ ≤ C₂ * (x ^ 2 - y ^ 2) ^ (-μ) :=
            mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hsh_pos.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact branch_integrand_re_lt_limit (d := d) (μ := μ) (lam := lam) (hδ₀_pos.trans hy.1) hy.2
  let limHigh : ℝ → ℝ := fun y ↦
    -(Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * (y : ℂ) - Complex.I * (lam : ℂ) * (y : ℂ)) /
        ((Real.sinh (Real.pi * y) : ℂ) * (((y ^ 2 - x ^ 2) ^ μ : ℝ) : ℂ)))).re
  have hpiece3 : Tendsto (fun ε : ℝ ↦ ∫ y in Ioi x,
        (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (∫ y in Ioi x, limHigh y)) := by
    let c_x : ℝ := (1 - Real.exp (-2 * Real.pi * x)) / 2
    have hcx_pos : 0 < c_x := by
      dsimp [c_x]
      have : Real.exp (-2 * Real.pi * x) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hx])
      linarith
    have hdom3 : IntegrableOn
        (fun y : ℝ ↦ c_x⁻¹ * (Real.exp (-Real.pi * y) / (y ^ 2 - x ^ 2) ^ μ)) (Ioi x) :=
      (integrableOn_exp_neg_pi_div_y_sq_sub_x_sq hμ1 hx).const_mul c_x⁻¹
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ c_x⁻¹ * (Real.exp (-Real.pi * y) / (y ^ 2 - x ^ 2) ^ μ)) ?_ ?_ hdom3 ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      exact ((hint_ker hε.1 hε.2).mono_set (Ioi_subset_Ioi hx.le)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : x < y)
      have hy0 : 0 < y := hx.trans hy
      have hpow_pos : 0 < y ^ 2 - x ^ 2 := by nlinarith
      have hexp1 : ‖Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
          ((ε : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
        have hre : ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
            ((ε : ℂ) + (y : ℂ) * Complex.I)).re = -(d : ℝ) * Real.pi * y := by
          simp [Complex.mul_re]
        rw [hre]
        have : 0 ≤ (d : ℝ) * Real.pi * y := by positivity
        linarith
      have hexp2 : ‖Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
        have hre : (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)).re = -lam * ε := by simp
        rw [hre]; nlinarith [hε.1]
      have hsh_lb : c_x * Real.exp (Real.pi * y) ≤
          ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ := by
        have he : Real.exp (-2 * Real.pi * y) ≤ Real.exp (-2 * Real.pi * x) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hsh_eq : Real.sinh (Real.pi * y) =
            ((1 - Real.exp (-2 * Real.pi * y)) / 2) * Real.exp (Real.pi * y) := by
          rw [Real.sinh_eq]
          have h1 : Real.exp (-(Real.pi * y)) =
              Real.exp (-2 * Real.pi * y) * Real.exp (Real.pi * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1]; ring
        have h1 : c_x * Real.exp (Real.pi * y) ≤ Real.sinh (Real.pi * y) := by
          rw [hsh_eq]
          exact mul_le_mul_of_nonneg_right (by dsimp [c_x]; linarith) (Real.exp_pos _).le
        have h2 : Real.sinh (Real.pi * y) ≤
            ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ := by
          have him : |((ε : ℂ) + (y : ℂ) * Complex.I).im| = y := by
            simp [abs_of_pos hy0]
          simpa only [him] using
            sinh_pi_mul_abs_im_le_norm_sin_pi_mul ((ε : ℂ) + (y : ℂ) * Complex.I)
        exact h1.trans h2
      have hpow_ge : y ^ 2 - x ^ 2 ≤ ‖((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2‖ := by
        have h1 := norm_sq_add_ofReal_sq_ge_sub (ε := ε) (x := x) (y := y)
        rwa [abs_of_neg (by nlinarith : x ^ 2 - y ^ 2 < 0), neg_sub] at h1
      have hpow_norm_pos :
          0 < ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖ := by
        rw [Complex.norm_cpow_real]
        exact Real.rpow_pos_of_pos (hpow_pos.trans_le hpow_ge) μ
      have hpow_le : ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖⁻¹ ≤
          ((y ^ 2 - x ^ 2) ^ μ)⁻¹ := by
        rw [Complex.norm_cpow_real]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpow_pos μ)
          (Real.rpow_le_rpow hpow_pos.le hpow_ge hμ0.le)
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      dsimp [verticalPhaseKernel, contourKernelMinus_def]
      rw [norm_mul, norm_div, norm_mul]
      calc ‖Complex.exp ((d : ℂ) * Complex.I * (Real.pi : ℂ) *
              ((ε : ℂ) + (y : ℂ) * Complex.I))‖ *
            (‖Complex.exp (-(lam : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ /
              (‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ *
                ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖))
          ≤ 1 * (1 / ((c_x * Real.exp (Real.pi * y)) *
                ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖)) := by
            refine mul_le_mul hexp1 ?_ (by positivity) zero_le_one
            exact div_le_div₀ zero_le_one hexp2
              (mul_pos (mul_pos hcx_pos (Real.exp_pos _)) hpow_norm_pos)
              (mul_le_mul_of_nonneg_right hsh_lb hpow_norm_pos.le)
        _ = c_x⁻¹ * (Real.exp (-Real.pi * y) *
              ‖(((ε : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)‖⁻¹) := by
            rw [one_mul, one_div, mul_inv, mul_inv, neg_mul, Real.exp_neg]; ring
        _ ≤ c_x⁻¹ * (Real.exp (-Real.pi * y) * ((y ^ 2 - x ^ 2) ^ μ)⁻¹) := by
            gcongr
        _ = c_x⁻¹ * (Real.exp (-Real.pi * y) / (y ^ 2 - x ^ 2) ^ μ) := by
            rw [div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : x < y)
      exact branch_integrand_re_gt_limit (d := d) (μ := μ) (lam := lam) hx hy
  have hlimLow_int : IntegrableOn limLow (Ioo 0 x) := by
    have hcont : ContinuousOn limLow (Ioo 0 x) := by
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div ?_ ?_ fun y hy ↦ (Real.rpow_pos_of_pos (by nlinarith [hy.1, hy.2])
        μ).ne'
      · refine ((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul ?_
        exact (Real.continuous_sin.comp (by fun_prop)).continuousOn.div
          (Real.continuous_sinh.comp (by fun_prop)).continuousOn fun y hy ↦
          (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy.1)).ne'
      · exact ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun y hy ↦
          Or.inl (by dsimp; nlinarith [hy.1, hy.2]))
    refine ((integrableOn_x_sq_sub_y_sq_rpow_neg hμ1 hx).const_mul (lam / Real.pi)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hpow_pos : 0 < (x ^ 2 - y ^ 2) ^ μ := Real.rpow_pos_of_pos (by nlinarith [hy.1, hy.2]) μ
    have hsh_ge : Real.pi * y ≤ Real.sinh (Real.pi * y) :=
      Real.self_le_sinh_iff.mpr (mul_pos Real.pi_pos hy.1).le
    have hexp_le : Real.exp (-(d : ℝ) * Real.pi * y) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) Real.pi_pos.le)
        hy.1.le
    have hsin_le : |Real.sin (lam * y)| ≤ lam * y := by
      simpa [abs_of_pos (mul_pos hlam hy.1)] using Real.abs_sin_le_abs (x := lam * y)
    have hquot : |Real.sin (lam * y) / Real.sinh (Real.pi * y)| ≤ lam / Real.pi := by
      rw [abs_div, abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy.1))]
      refine (div_le_div₀ (mul_pos hlam hy.1).le hsin_le
        (mul_pos Real.pi_pos hy.1) hsh_ge).trans_eq ?_
      field_simp [Real.pi_ne_zero, hy.1.ne']
    rw [Real.norm_eq_abs]
    dsimp [limLow]
    rw [abs_neg, abs_div, abs_of_pos hpow_pos, abs_mul,
      abs_of_pos (Real.exp_pos _), div_eq_mul_inv, Real.rpow_neg (by nlinarith [hy.1, hy.2])]
    have hprod : Real.exp (-(d : ℝ) * Real.pi * y) *
        |Real.sin (lam * y) / Real.sinh (Real.pi * y)| ≤ 1 * (lam / Real.pi) :=
      mul_le_mul hexp_le hquot (abs_nonneg _) zero_le_one
    rw [one_mul] at hprod
    exact mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hpow_pos.le)
  have hmerge : (∫ y in Ioo (0 : ℝ) δ₀, limLow y) + (∫ y in Ioo δ₀ x, limLow y) =
      ∫ y in Ioo (0 : ℝ) x, limLow y := by
    have hsub1 : IntegrableOn limLow (Ioc 0 δ₀) :=
      (hlimLow_int.mono_set (Ioo_subset_Ioo_right hδ₀_lt_x.le)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hsub2 : IntegrableOn limLow (Ioc δ₀ x) :=
      (hlimLow_int.mono_set (Ioo_subset_Ioo_left hδ₀_pos.le)).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_set (t := Ioc 0 x) Ioo_ae_eq_Ioc,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hsub1 hsub2,
      Ioc_union_Ioc_eq_Ioc hδ₀_pos.le hδ₀_lt_x.le]
  have hsum_real : Tendsto (fun ε : ℝ ↦
        -(∫ y in Ioo (0 : ℝ) δ₀, P ε y) -
          (∫ y in Ioo (0 : ℝ) δ₀,
            ((verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re - P ε y)) -
          (∫ y in Ioo δ₀ x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) -
          (∫ y in Ioi x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re))
      (𝓝[>] 0)
      (𝓝 (-(1 / (2 * x ^ (2 * μ))) + (∫ y in Ioo (0 : ℝ) x, -limLow y) +
        (∫ y in Ioi x, -limHigh y))) := by
    have hlim := (((hP_lim.neg.sub hpiece1).sub hpiece2).sub hpiece3)
    have hn1 : (∫ y in Ioo (0 : ℝ) x, -limLow y) = -∫ y in Ioo (0 : ℝ) x, limLow y :=
      integral_neg _
    have hn2 : (∫ y in Ioi x, -limHigh y) = -∫ y in Ioi x, limHigh y := integral_neg _
    refine hlim.trans_eq (congrArg 𝓝 ?_)
    linarith [hmerge, hn1, hn2]
  have hev_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -(∫ y in Ioi (0 : ℝ),
          (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) =
        -(∫ y in Ioo (0 : ℝ) δ₀, P ε y) -
          (∫ y in Ioo (0 : ℝ) δ₀,
            ((verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re - P ε y)) -
          (∫ y in Ioo δ₀ x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) -
          (∫ y in Ioi x,
            (verticalPhaseKernel d μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    rw [hsplit_int hε.1 hε.2]; ring
  have hlim_real := hsum_real.congr' (hev_eq.mono fun _ h ↦ h.symm)
  have hlim_complex := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  refine (hlim_complex.congr fun _ ↦ Complex.ofReal_neg _).trans_eq (congrArg 𝓝 ?_)
  push_cast
  have h1 : -(1 / (2 * ((x ^ (2 * μ) : ℝ) : ℂ))) =
      -(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) := by
    rw [← Complex.ofReal_cpow hx.le]
  have h2 : (((∫ y in Ioo (0 : ℝ) x, -limLow y : ℝ) : ℂ)) =
      if d = 0 then branchIntegralMinus μ (x : ℂ) lam else branchIntegralPlus μ (x : ℂ) lam := by
    rw [branchIntegral_ofReal_eq_Ioo_y hd hx]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    dsimp [limLow]; ring
  have h3 : (((∫ y in Ioi x, -limHigh y : ℝ) : ℂ)) =
      if d = 0 then besselSumMinusHol μ (x : ℂ) lam else besselSumPlusHol μ (x : ℂ) lam := by
    rw [besselSumHol_ofReal_eq_Ioi_y hd hμ1 hx]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp [limHigh]; ring
  rw [h1, h2, h3]
  push_cast; rfl

end Papers.arxiv_2111_09623

end
