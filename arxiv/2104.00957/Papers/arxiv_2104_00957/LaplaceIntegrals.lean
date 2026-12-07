module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "A note on some infinite sums of
   Hurwitz zeta functions", arXiv:2104.00957, https://arxiv.org/abs/2104.00957. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2104_00957.HurwitzZeta

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laplace Integrals and Pochhammer Binomial Expansion

This module formalizes in Lean with standard Lean axioms the complex Gamma Laplace integral, the
repaired Laplace integral representation Eq. (1.1) for $\zeta(s, \alpha)$ with domain
divergence witnesses on $0 < \mathrm{Re}(s) \le 1$, the binomial expansion Eq. (1.3) using
`ascPochhammer`, and the alternating Hurwitz Laplace integral Eq. (3.5) from R. B. Paris,
*"A note on some infinite sums of Hurwitz zeta functions"*, arXiv:2104.00957v2.

## Main declarations

- `Papers.arxiv_2104_00957.integrableOn_cpow_mul_exp_neg_Ioi`,
  `Papers.arxiv_2104_00957.integral_cpow_mul_exp_neg_Ioi`: complex Laplace integral
  $\int_0^\infty x^{s-1} e^{-wx}\,dx = \Gamma(s) w^{-s}$ for $\mathrm{Re}(s), \mathrm{Re}(w) > 0$.
- `Papers.arxiv_2104_00957.integrableOn_hurwitzKernel`,
  `Papers.arxiv_2104_00957.hurwitzZeta_eq_integral`: repaired Laplace integral representation for
  $\mathrm{Re}(s) > 1$ and $\mathrm{Re}(\alpha) > 0$, plus divergence witnesses
  `not_integrableOn_hurwitzKernel_of_re_le_one` and `lintegral_hurwitzKernel_half_one_eq_top` on
  $0 < \mathrm{Re}(s) \le 1$.
- `Papers.arxiv_2104_00957.ascPochhammer_eval_eq_gamma_div`,
  `Papers.arxiv_2104_00957.hasSum_one_sub_cpow_neg`: rising Pochhammer Gamma identity and
  binomial series Eq. (1.3) for $(1 - z)^{-\alpha}$ ($\|z\| < 1$).
- `Papers.arxiv_2104_00957.integrableOn_hurwitzAltKernel`,
  `Papers.arxiv_2104_00957.hurwitzAltIntegral_eq`: alternating Laplace integral Eq. (3.5) for
  $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\alpha) > 0$.

## Source correspondence

- Section 1, Eq. (1.1) (`\label{e11}`, `main.tex` line 76): `integrableOn_hurwitzKernel`,
  `hurwitzZeta_eq_integral`, `not_integrableOn_hurwitzKernel_of_re_le_one`, and
  `lintegral_hurwitzKernel_half_one_eq_top`.
- Section 1, Eq. (1.3) (`\label{e15}`, `main.tex` lines 84–86): `ascPochhammer_eval_eq_gamma_div`,
  `ascPochhammer_natCast_succ_div_factorial`, `hasSum_one_sub_cpow_neg`,
  `one_sub_cpow_neg_eq_tsum` (with $(1)_n = n!$ given by `ascPochhammer_eval_one`).
- Section 3, Eq. (3.5) (`\label{e300}`, `main.tex` line 220): `integrableOn_hurwitzAltKernel`,
  `hurwitzAltIntegral_eq`.

## Formalization notes

- Section 1, Eq. (1.1) (`\label{e11}`, `main.tex` line 76, `arXiv:2104.00957v2`): states
  $\zeta(s, \alpha) = \frac{1}{\Gamma(s)} \int_0^\infty
  \frac{x^{s-1} e^{-\alpha x}}{1 - e^{-x}}\,dx$ under $\mathrm{Re}(s) > 0$,
  $\mathrm{Re}(\alpha) > 0$. Since $1 - e^{-x} \sim x$ as $x \to 0^+$, the integrand has order
  $x^{\mathrm{Re}(s) - 2}$ near $0$ and diverges whenever $0 < \mathrm{Re}(s) \le 1$ (cf. NIST DLMF
  25.11.25, requiring $\mathrm{Re}(s) > 1$). Repaired with `1 < s.re` in
  `integrableOn_hurwitzKernel` and `hurwitzZeta_eq_integral`, with divergence witnesses
  `not_integrableOn_hurwitzKernel_of_re_le_one` and `lintegral_hurwitzKernel_half_one_eq_top`.
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2104_00957

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by
    linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
      Nat.cast_nonneg (α := ℝ) n]

private lemma one_sub_cexp_neg_ne_zero {x : ℝ} (hx : 0 < x) :
    1 - Complex.exp (-(x : ℂ)) ≠ 0 := by
  rw [show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; rfl]
  exact ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (z s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne s 0 with rfl | hs <;> simp [zero_cpow, *]
  · have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0,
      cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
      Complex.ofReal_log hr.le, add_mul]

/-! ### Complex Gamma Laplace Integral and Eq. (1.1) -/

/-- Integrability of $x \mapsto x^{s-1} e^{-wx}$ on $(0, \infty)$ for
$\mathrm{Re}(s), \mathrm{Re}(w) > 0$. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ)))
      (Ioi (0 : ℝ)) := fun x hx ↦
    (((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
      continuous_ofReal.continuousAt).continuousWithinAt).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousWithinAt
  refine Integrable.mono' (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hw)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, Complex.norm_exp,
    show (-w * (x : ℂ)).re = -(w.re * x) by simp]

/-- Complex Laplace integral $\int_0^\infty x^{s-1} e^{-wx}\,dx = \Gamma(s) w^{-s}$ for
$\mathrm{Re}(s) > 0$ and $\mathrm{Re}(w) > 0$. -/
theorem integral_cpow_mul_exp_neg_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ)) =
      Complex.Gamma s * w ^ (-s) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hdiffL : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ)))
      {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀; change 0 < z₀.re at hz₀
    set r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
    let F : ℂ → ℝ → ℂ := fun z x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) ^ s * Complex.exp (-z * (x : ℂ))
    have hball : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
    have hre_ball : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
      have h1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [dist_eq_norm] using hz)
      have h2 := (abs_lt.mp h1).1; dsimp [r] at h2 ⊢; linarith
    have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
      filter_upwards [hball] with z hz
      exact (integrableOn_cpow_mul_exp_neg_Ioi hs (hr.trans (hre_ball z hz))).aestronglyMeasurable
    have hF'meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) := by
      refine ((integrableOn_cpow_mul_exp_neg_Ioi (by simp; linarith : 0 < (s + 1).re)
        hz₀).neg.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      dsimp [F']; rw [add_sub_cancel_right]; ring
    have hbound : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ Metric.ball z₀ r, ‖F' z x‖ ≤ x ^ s.re * Real.exp (-(r * x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
      dsimp [F']
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        show (-z * (x : ℂ)).re = -z.re * x by simp]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hre_ball z hz, mem_Ioi.mp hx]))
        (Real.rpow_nonneg hx.le _)
    have hbound_int : Integrable (fun x : ℝ ↦ x ^ s.re * Real.exp (-(r * x)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h2 : Integrable (fun t : ℝ ↦ t ^ (s.re + 1 - 1) * Real.exp (-(r * t)))
          (volume.restrict (Ioi (0 : ℝ))) :=
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re + 1) (by linarith) hr
      simpa [add_sub_cancel_right] using h2
    have hderiv : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · x) (F' z x) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (x : ℂ)
      refine (hd1.cexp.const_mul ((x : ℂ) ^ (s - 1))).congr_deriv ?_; dsimp [F']
      have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
        nth_rw 2 [← cpow_one (x : ℂ)]
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'), sub_add_cancel]
      linear_combination -Complex.exp (-z * (x : ℂ)) * hpow
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas
      (integrableOn_cpow_mul_exp_neg_Ioi hs hz₀) hF'meas hbound hbound_int
      hderiv).2.differentiableAt.differentiableWithinAt
  have hdiffR : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma s * z ^ (-s)) {z : ℂ | 0 < z.re} :=
    fun _ hz ↦ ((DifferentiableAt.cpow_const differentiableAt_id
      (Complex.mem_slitPlane_iff.mpr (.inl hz))).const_mul _).differentiableWithinAt
  have hreal : ∀ u : ℝ, 0 < u →
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ) * (x : ℂ))) =
        Complex.Gamma s * (u : ℂ) ^ (-s) := fun u hu ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by ring_nf :
        EqOn _ (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) * (t : ℂ)))) _),
      Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hu, mul_comm]; congr 1
    rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hu.le]; exact Real.pi_ne_zero.symm),
      cpow_neg]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ))) =
        Complex.Gamma s * z ^ (-s) := by
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hn : (fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1)‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
            ext n; rw [norm_div, norm_one,
              show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact hn ▸ tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      · refine Eventually.of_forall fun n ↦ ?_
        rw [mem_compl_singleton_iff]; intro h
        exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
          (by linear_combination h : (1 : ℂ) / ((n : ℂ) + 1) = 0)
    intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually hev)
    refine hN N le_rfl ?_
    rw [show ((1 : ℂ) + 1 / ((N : ℂ) + 1)) = ((1 + 1 / ((N : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl]
    exact hreal _ (by positivity)
  exact (hdiffL.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hdiffR.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) hfreq hw

/-- Normalized Laplace integral $\frac{1}{\Gamma(s)} \int_0^\infty x^{s-1} e^{-wx}\,dx = w^{-s}$
for $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(w) > 0$. -/
theorem one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    (1 / Complex.Gamma s) *
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ))) =
      1 / w ^ s := by
  rw [integral_cpow_mul_exp_neg_Ioi hs hw, cpow_neg, one_div, one_div,
    inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos hs)]

private lemma summable_of_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n)
    (hne : (∑' n : ℕ, ENNReal.ofReal (g n)) ≠ ⊤) : Summable g := by
  refine summable_of_sum_range_le hg (c := (∑' n : ℕ, ENNReal.ofReal (g n)).toReal) fun N ↦ ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg n]
  exact sum_le_tsum (Finset.range N)

/-- Fubini/Tonelli integrability criterion for infinite series of $\mathbb{C}$-valued functions
whose $L^1$ norms are summable. -/
theorem integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : ℕ → α → ℂ) (hF_int : ∀ n : ℕ, Integrable (F n) μ)
    (hF_sum : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ)) :
    Integrable (fun x ↦ ∑' n : ℕ, F n x) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun n ↦ (hF_int n).1, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ x, ‖∑' n : ℕ, F n x‖ₑ ≤ ∑' n : ℕ, ‖F n x‖ₑ := fun x ↦ by
    by_cases hs : Summable (fun n : ℕ ↦ ‖F n x‖)
    · calc ‖∑' n : ℕ, F n x‖ₑ = ENNReal.ofReal ‖∑' n : ℕ, F n x‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' n : ℕ, ‖F n x‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
        _ = ∑' n : ℕ, ENNReal.ofReal ‖F n x‖ :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs
        _ = ∑' n : ℕ, ‖F n x‖ₑ := tsum_congr fun _ ↦ ofReal_norm _
    · simp_rw [← ofReal_norm]
      rw [not_ne_iff.mp fun hne ↦ hs (summable_of_tsum_ofReal_ne_top (fun _ ↦ norm_nonneg _) hne)]
      exact le_top
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have heq : ∀ n : ℕ, (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
    fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
  simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ integral_nonneg fun x ↦ norm_nonneg (F n x)) hF_sum]
  exact ENNReal.ofReal_lt_top

private lemma hurwitzKernelTerm_integrable_and_sum {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    (∀ n : ℕ, Integrable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ)))
      (volume.restrict (Ioi (0 : ℝ)))) ∧
    Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ))‖) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  refine ⟨fun n ↦ integrableOn_cpow_mul_exp_neg_Ioi hs0
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]), ?_⟩
  have hnorm : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ))‖) =
      Real.Gamma s.re * ((n : ℝ) + α.re) ^ (-s.re) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : EqOn (fun x : ℝ ↦ ‖(x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ))‖)
        (fun x : ℝ ↦ x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + α.re) * x))) (Ioi (0 : ℝ)) := by
      intro x hx; dsimp only
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, Complex.norm_exp,
        show (-((n : ℂ) + α) * (x : ℂ)).re = -(((n : ℝ) + α.re) * x) by simp; ring]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div,
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
  simp_rw [hnorm]; exact (summable_rpow_neg_shift hα hs).mul_left _

private lemma hurwitzKernel_geom_hasSum {s α : ℂ} {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ)))
      ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))) := by
  have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, neg_re, ofReal_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hmul := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
    ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)))
  rw [← div_eq_mul_inv] at hmul
  exact hmul.congr_fun fun n ↦ by
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring

/-- Integrability of the Hurwitz zeta Laplace kernel
$x \mapsto x^{s-1} e^{-\alpha x} / (1 - e^{-x})$ on $(0, \infty)$ for $\mathrm{Re}(s) > 1$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem integrableOn_hurwitzKernel {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := by
  obtain ⟨hF_int, hF_sum⟩ := hurwitzKernelTerm_integrable_and_sum hs hα
  refine (integrable_tsum_of_summable_integral_norm _ hF_int hF_sum).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (hurwitzKernel_geom_hasSum (s := s) (α := α) hx).tsum_eq

/-- Repaired Eq. (1.1): $\zeta(s, \alpha) = \frac{1}{\Gamma(s)} \int_0^\infty
\frac{x^{s-1} e^{-\alpha x}}{1 - e^{-x}}\,dx$ for $\mathrm{Re}(s) > 1$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzZeta_eq_integral {s α : ℂ} (hs : 1 < s.re) (hα : 0 < α.re) :
    hurwitzZeta s α = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) := by
  obtain ⟨hF_int, hF_sum⟩ := hurwitzKernelTerm_integrable_and_sum hs hα
  have hpw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))))
      (fun x : ℝ ↦ ∑' n : ℕ, (x : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + α) * (x : ℂ)))
      (Ioi (0 : ℝ)) := fun _ hx ↦ (hurwitzKernel_geom_hasSum (s := s) (α := α) hx).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    hurwitzZeta_eq_tsum hs (ne_neg_natCast_of_re_pos hα), ← tsum_mul_left]
  exact tsum_congr fun n ↦ (one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi
    (zero_lt_one.trans hs) (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])).symm

/-- Non-integrability of the Hurwitz Laplace kernel on $(0, \infty)$ whenever
$0 < \mathrm{Re}(s) \le 1$ and $a > 0$. -/
theorem not_integrableOn_hurwitzKernel_of_re_le_one {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := by
  suffices htop : ∫⁻ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖ₑ = ⊤ from fun hint ↦ htop.not_lt hint.2
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖ₑ =
      ∑' n : ℕ, ENNReal.ofReal (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a) * x))) := fun x hx ↦ by
    have hxpos : 0 < x := mem_Ioi.mp hx
    have hexp_pos : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))
    rw [← ofReal_norm, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re,
      Complex.norm_exp, show (-(a : ℂ) * (x : ℂ)).re = -(a * x) by simp,
      show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
    have hm := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hxpos))).mul_left
      (x ^ (s.re - 1) * Real.exp (-(a * x)))
    rw [← div_eq_mul_inv] at hm
    have hgeom : HasSum (fun n : ℕ ↦ x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a) * x)))
        (x ^ (s.re - 1) * Real.exp (-(a * x)) / (1 - Real.exp (-x))) :=
      hm.congr_fun fun n ↦ by rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
    rw [← hgeom.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_nonneg _)) hgeom.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_tsum fun _ ↦ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
  have hterm : ∀ n : ℕ,
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a) * x)))) =
        ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) + a) ^ (-s.re)) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hpos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_nonneg _)),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div,
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
  simp_rw [hterm]
  by_contra hne
  have hsum_real := summable_of_tsum_ofReal_ne_top
    (fun _ ↦ mul_nonneg (Real.Gamma_pos_of_pos hs0).le (Real.rpow_nonneg (by positivity) _)) hne
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) + a) ^ (-s.re)) := by
    simpa [inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hs0).ne'] using
      hsum_real.mul_left (Real.Gamma s.re)⁻¹
  obtain ⟨M, hM⟩ := exists_nat_gt a
  have hdiv : ¬ Summable (fun n : ℕ ↦ 1 / ((n + M : ℕ) : ℝ) ^ s.re) := by
    rw [summable_nat_add_iff M (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re),
      Real.summable_one_div_nat_rpow]; linarith
  refine hdiv (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_rpow)
  have hpos1 : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos2 : 0 < ((n + M : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right n (Nat.pos_of_ne_zero fun h0 ↦ by
      simp [h0] at hM; linarith)
  rw [one_div, ← Real.rpow_neg hpos2.le]
  exact Real.rpow_le_rpow_of_nonpos hpos1
    (show (n : ℝ) + a ≤ ((n + M : ℕ) : ℝ) by push_cast; linarith) (by linarith)

/-- Concrete divergence witness at $s = 1/2$, $\alpha = 1$. -/
theorem lintegral_hurwitzKernel_half_one_eq_top :
    ∫⁻ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))‖ₑ = ⊤ := by
  by_contra hne
  have hcont : ContinuousOn (fun x : ℝ ↦
      (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := fun x hx ↦
    ContinuousWithinAt.div
      ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
        continuous_ofReal.continuousAt).continuousWithinAt).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousWithinAt)
      (continuous_const.sub (Complex.continuous_exp.comp continuous_ofReal.neg)).continuousWithinAt
      (one_sub_cexp_neg_ne_zero hx)
  have hnot := not_integrableOn_hurwitzKernel_of_re_le_one
    (s := 1 / 2) (by norm_num) (by norm_num) (a := 1) zero_lt_one
  rw [ofReal_one] at hnot
  exact hnot ⟨hcont.aestronglyMeasurable measurableSet_Ioi, lt_top_iff_ne_top.mpr hne⟩

/-! ### Section 1 Eq. (1.3): Rising Pochhammer Identities and Binomial Expansion -/

/-- Gamma quotient representation $(\alpha)_n = \Gamma(\alpha + n) / \Gamma(\alpha)$ whenever
$\alpha \neq 0, -1, -2, \ldots$. -/
theorem ascPochhammer_eval_eq_gamma_div {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) (n : ℕ) :
    (ascPochhammer ℂ n).eval α = Complex.Gamma (α + (n : ℂ)) / Complex.Gamma α := by
  have hΓ0 : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  induction n with
  | zero => simp [div_self hΓ0]
  | succ n ih =>
    have hαn : α + (n : ℂ) ≠ 0 := fun h ↦ hα n (by linear_combination h)
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hαn]
    field_simp [hΓ0]

/-- Binomial-coefficient specialization $\frac{(m + 1)_n}{n!} = \binom{n + m}{m}$ for natural
numbers $m, n \in \mathbb{N}$. -/
theorem ascPochhammer_natCast_succ_div_factorial (m n : ℕ) :
    (ascPochhammer ℂ n).eval ((m + 1 : ℕ) : ℂ) / (n.factorial : ℂ) = ((n + m).choose m : ℂ) := by
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hne, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_descFactorial,
    show m + 1 + n - 1 = n + m by omega, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_comm, Nat.choose_symm_add]

/-- Binomial series Eq. (1.3): $(1 - z)^{-\alpha} = \sum_{n=0}^{\infty} \frac{(\alpha)_n}{n!}
z^n$ for every $\alpha \in \mathbb{C}$ and $\|z\| < 1$. -/
theorem hasSum_one_sub_cpow_neg (α : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval α / (n.factorial : ℂ)) * z ^ n)
      ((1 - z) ^ (-α)) := by
  rw [cpow_neg]
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hz
  have hfp := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α).hasSum hz_ball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div] at hfp
  refine hfp.congr_fun fun n ↦ ?_
  rw [← Ring.multichoose_eq]
  have hfact := Ring.factorial_nsmul_multichoose_eq_ascPochhammer α n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at hfact
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [(eq_div_iff hne).mpr (by linear_combination hfact :
    Ring.multichoose α n * (n.factorial : ℂ) = (ascPochhammer ℂ n).eval α)]

/-- Topological sum form of Eq. (1.3): $(1 - z)^{-\alpha} = \sum_{n=0}^{\infty}
\frac{(\alpha)_n}{n!} z^n$ for $\|z\| < 1$. -/
theorem one_sub_cpow_neg_eq_tsum (α : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) ^ (-α) = ∑' n : ℕ, ((ascPochhammer ℂ n).eval α / (n.factorial : ℂ)) * z ^ n :=
  (hasSum_one_sub_cpow_neg α hz).tsum_eq.symm

/-! ### Section 3 Eq. (3.5): Alternating Hurwitz Laplace Integral Identity -/

private lemma hurwitzAlt_geom_hasSum {s α : ℂ} {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
        Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ))))
      ((x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) / (1 + Complex.exp (-(x : ℂ)))) := by
  have hexp_lt : ‖Complex.exp (-2 * (x : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, show (-2 * (x : ℂ)).re = -2 * x by simp]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
    ((x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) * Complex.exp (-α * (x : ℂ)))
  have hp1_ne : 1 + Complex.exp (-(x : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre : (1 + Complex.exp (-(x : ℂ))).re = 1 + Real.exp (-x) := by
      rw [add_re, one_re, show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl, exp_ofReal_re]
    linarith [show (1 + Complex.exp (-(x : ℂ))).re = 0 by rw [h0, zero_re], Real.exp_pos (-x)]
  have h2_eq : 1 - Complex.exp (-2 * (x : ℂ)) =
      (1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(x : ℂ))) := by
    rw [show Complex.exp (-2 * (x : ℂ)) = Complex.exp (-(x : ℂ)) ^ 2 by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]; ring
  rw [show (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) * Complex.exp (-α * (x : ℂ)) *
      (1 - Complex.exp (-2 * (x : ℂ)))⁻¹ =
      (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) / (1 + Complex.exp (-(x : ℂ))) by
    rw [h2_eq]; field_simp [one_sub_cexp_neg_ne_zero hx, hp1_ne]] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [← Complex.exp_nat_mul, mul_assoc (_ * _), ← Complex.exp_add]; congr 2; ring

private lemma hurwitzAltTerm_split (s α : ℂ) (n : ℕ) (x : ℝ) :
    (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
        Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ))) =
      (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + α) * (x : ℂ)) -
        (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + 1 + α) * (x : ℂ)) := by
  rw [mul_sub, mul_one, sub_mul, mul_assoc ((x : ℂ) ^ (s - 1)), ← Complex.exp_add]
  congr 1 <;> [congr 2; congr 2] <;> ring

private lemma hurwitzAltTerm_integrable_and_sum {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    (∀ n : ℕ, Integrable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
        Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ))))
      (volume.restrict (Ioi (0 : ℝ)))) ∧
    Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
        Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ)))‖) := by
  let G : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
      Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ)))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    rw [show G n = fun x : ℝ ↦
      (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + α) * (x : ℂ)) -
        (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + 1 + α) * (x : ℂ)) from
      funext (hurwitzAltTerm_split s α n)]
    exact (integrableOn_cpow_mul_exp_neg_Ioi hs
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])).sub
      (integrableOn_cpow_mul_exp_neg_Ioi hs
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]))
  refine ⟨hG_int, Summable.of_nonneg_of_le
    (fun n ↦ integral_nonneg fun x ↦ norm_nonneg (G n x)) (fun n ↦ ?_)
    ((summable_rpow_neg_shift (half_pos hα) (by linarith : 1 < s.re + 1)).mul_left
      (Real.Gamma (s.re + 1)))⟩
  have hpos_n : 0 < 2 * (n : ℝ) + α.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : 0 < s.re + 1 := by linarith
  have hle_pt : ∀ x ∈ Ioi (0 : ℝ), ‖G n x‖ ≤
      x ^ ((s.re + 1) - 1) * Real.exp (-((2 * (n : ℝ) + α.re) * x)) := fun x hx ↦ by
    have hxpos : 0 < x := mem_Ioi.mp hx
    have hexp_pos : 0 ≤ 1 - Real.exp (-x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hxpos.le))
    dsimp [G]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re,
      show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hexp_pos, Complex.norm_exp,
      show (-((2 * (n : ℂ) + α) * (x : ℂ))).re = -((2 * (n : ℝ) + α.re) * x) by simp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-x)] : 1 - Real.exp (-x) ≤ x)
      (Real.rpow_nonneg hxpos.le _)) (Real.exp_nonneg _)).trans_eq ?_
    congr 1; nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxpos]; ring_nf
  have hpos_h : 0 < (n : ℝ) + α.re / 2 := by positivity
  refine ((setIntegral_mono_on (hG_int n).norm
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs1 hpos_n) measurableSet_Ioi hle_pt).trans_eq
    ?_).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hpos_h
        (show (n : ℝ) + α.re / 2 ≤ 2 * (n : ℝ) + α.re by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith))
      (Real.Gamma_pos_of_pos hs1).le)
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs1 hpos_n, one_div,
    Real.inv_rpow hpos_n.le, ← Real.rpow_neg hpos_n.le, mul_comm]

/-- Integrability of the alternating Hurwitz Laplace kernel
$x \mapsto x^{s-1} e^{-\alpha x} / (1 + e^{-x})$ on $(0, \infty)$ for all $\mathrm{Re}(s) > 0$
and $\mathrm{Re}(\alpha) > 0$. -/
theorem integrableOn_hurwitzAltKernel {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
      (1 + Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := by
  obtain ⟨hG_int, hG_sum⟩ := hurwitzAltTerm_integrable_and_sum hs hα
  refine (integrable_tsum_of_summable_integral_norm _ hG_int hG_sum).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (hurwitzAlt_geom_hasSum (s := s) (α := α) hx).tsum_eq

/-- Alternating Laplace integral identity Eq. (3.5):
$\frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-\alpha x}}{1 + e^{-x}}\,dx =
2^{-s}\{\zeta(s, \alpha/2) - \zeta(s, \alpha/2 + 1/2)\}$ for $\mathrm{Re}(s) > 0$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzAltIntegral_eq {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    (1 / Complex.Gamma s) *
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 + Complex.exp (-(x : ℂ)))) =
      (2 : ℂ) ^ (-s) * (hurwitzZeta s (α / 2) - hurwitzZeta s (α / 2 + 1 / 2)) := by
  obtain ⟨hG_int, hG_sum⟩ := hurwitzAltTerm_integrable_and_sum hs hα
  let G : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * (1 - Complex.exp (-(x : ℂ))) *
      Complex.exp (-((2 * (n : ℂ) + α) * (x : ℂ)))
  have hpw : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 + Complex.exp (-(x : ℂ))))
      (fun x : ℝ ↦ ∑' n : ℕ, G n x) (Ioi (0 : ℝ)) :=
    fun x hx ↦ (hurwitzAlt_geom_hasSum (s := s) (α := α) hx).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / Complex.Gamma s) * (∫ x in Ioi (0 : ℝ), G n x) =
      (2 : ℂ) ^ (-s) *
        (1 / ((n : ℂ) + α / 2) ^ s - 1 / ((n : ℂ) + (α / 2 + 1 / 2)) ^ s) := fun n ↦ by
    have hsplit : EqOn (G n)
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + α) * (x : ℂ)) -
          (x : ℂ) ^ (s - 1) * Complex.exp (-(2 * (n : ℂ) + 1 + α) * (x : ℂ))) (Ioi (0 : ℝ)) :=
      fun x _ ↦ hurwitzAltTerm_split s α n x
    have hi1 := integrableOn_cpow_mul_exp_neg_Ioi hs
      (show 0 < (2 * (n : ℂ) + α).re by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hi2 := integrableOn_cpow_mul_exp_neg_Ioi hs
      (show 0 < (2 * (n : ℂ) + 1 + α).re by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hi1 hi2, mul_sub,
      one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi hs
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]),
      one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi hs
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]),
      show (2 * (n : ℂ) + α) = ((2 : ℝ) : ℂ) * ((n : ℂ) + α / 2) by push_cast; ring,
      show (2 * (n : ℂ) + 1 + α) = ((2 : ℝ) : ℂ) * ((n : ℂ) + (α / 2 + 1 / 2)) by push_cast; ring,
      ofReal_mul_cpow two_pos, ofReal_mul_cpow two_pos, ofReal_ofNat]
    simp only [one_div, cpow_neg, mul_inv, mul_sub]
  rw [tsum_congr hterm, tsum_mul_left]
  have hre1 : 0 < (α / 2).re := by
    rw [show α / 2 = α * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]; linarith
  have hre2 : 0 < (α / 2 + 1 / 2).re := by
    rw [show α / 2 + 1 / 2 = (α + 1) * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      re_mul_ofReal, add_re, one_re]; linarith
  rw [(hasSum_hurwitzZeta_sub hs hre1 hre2).tsum_eq]

end Papers.arxiv_2104_00957
