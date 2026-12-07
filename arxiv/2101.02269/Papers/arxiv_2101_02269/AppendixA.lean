module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CirclePolyaSzego
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2101_02269.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A: Periodic Green's Function for $\alpha = 2$ and Hyperbolic Cosecant Integral

Formalizes Appendix A of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the fractional
KdV equation on the periodic domain via Mittag-Leffler's function* (`arXiv:2101.02269v2`), under
standard Lean axioms:

- **Closed-form solution for $\alpha = 2$ (`GreenFunction.tex` Eqs. A.4–A.8)**:
  - `greenAlphaTwoClosedForm` and `greenPeriodic_two_eq_closedForm`: for all $c > 0$ and
    $x \in [-\pi, \pi]$,
    $$G_{\mathbb{T}}(c, 2, x)
      = \frac{\cosh(\sqrt{c}(\pi - |x|))}{2\sqrt{c}\sinh(\sqrt{c}\pi)};$$
  - `greenPeriodic_two_zero` (Eq. A.4:
    $G_{\mathbb{T}}(0) = \frac{\coth(\sqrt{c}\pi)}{2\sqrt{c}}$),
    `greenPeriodic_two_eq_initial_value` (Eq. A.5), and `greenPeriodic_two_pi` (Eq. A.8 with
    $\sqrt{c}$ restored in the denominator:
    $G_{\mathbb{T}}(\pi) = \frac{1}{2\sqrt{c}\sinh(\sqrt{c}\pi)}
      = \frac{\mathrm{csch}(\sqrt{c}\pi)}{2\sqrt{c}}$), alongside `not_eq_A8_as_printed`
    (Statement discrepancy (Eq. A.8): printed formula discrepancy omitting $\sqrt{c}$);
  - `greenPeriodic_two_ode_off_zero` (classical ODE $(c - \partial_x^2) G_{\mathbb{T}} = 0$ on
    $(-\pi, 0)$ and $(0, \pi)$, Eq. A.1), `greenPeriodic_two_jump_at_zero` (jump condition
    $G_{\mathbb{T}}'(0^+) - G_{\mathbb{T}}'(0^-) = -1$, Eq. A.3), `hasDerivAt_greenPeriodic_two_Ioo`
    (Eq. A.7), and `rem_appendix_a_smooth_at_pi` (Remark A.1: $G_{\mathbb{T}}'(\pi) = 0$).
- **Proposition A.1 (`prop_appendix_a`, `\label{prop-appendix-a}`)**: smoothness on $(0, \pi)$,
  strict positivity $G_{\mathbb{T}}(x) > 0$ on $[-\pi, \pi]$, and strict monotonicity
  $G_{\mathbb{T}}'(x) < 0$ on $(0, \pi)$ for every $c > 0$.
- **Prudnikov–Brychkov–Marichev Vol. 1, 2.5.46(7) (`integral_exp_mul_cos_div_one_add_exp_sq`)**:
  $$\int_0^\infty \frac{\mathrm{e}^t \cos(\omega t)}{(1 + \mathrm{e}^t)^2}\,\mathrm{d}t
    = \frac{\pi}{2} \omega \mathrm{csch}(\pi \omega) \qquad (\omega > 0),$$
  proved directly from the Fourier expansion of $G_{\mathbb{T}}(\omega^2, 2, \pi)$ via integration
  by parts and paired geometric series, supplying the exact table evaluation used in the proof of
  Proposition 4.1 (`GreenFunction.tex` L502).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

local instance instFactTwoPiPosAppendixA : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### Closed-Form Formula for $G_{\mathbb{T}}(c, 2, x)$ (`GreenFunction.tex` Eq. A.6) -/

/-- Even $2\pi$-periodic closed-form expression for the periodic Green's function at $\alpha = 2$:
$$K_c(x) = \frac{\cosh(\sqrt{c}\,(\pi - \arccos(\cos x)))}{2\sqrt{c}\,\sinh(\sqrt{c}\,\pi)}$$
(`GreenFunction.tex` Eq. A.6). -/
def greenAlphaTwoClosedForm (c x : ℝ) : ℝ :=
  Real.cosh (Real.sqrt c * (Real.pi - Real.arccos (Real.cos x))) /
    (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))

/-- Unfolding formula for `greenAlphaTwoClosedForm`. -/
theorem greenAlphaTwoClosedForm_def (c x : ℝ) :
    greenAlphaTwoClosedForm c x =
      Real.cosh (Real.sqrt c * (Real.pi - Real.arccos (Real.cos x))) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) :=
  (rfl)

private lemma greenAlphaTwoClosedForm_continuous (c : ℝ) :
    Continuous (greenAlphaTwoClosedForm c) := by
  unfold greenAlphaTwoClosedForm
  fun_prop

private lemma greenAlphaTwoClosedForm_periodic (c : ℝ) :
    Function.Periodic (greenAlphaTwoClosedForm c) (2 * Real.pi) := by
  intro x
  simp only [greenAlphaTwoClosedForm, Real.cos_add_two_pi]

private lemma greenAlphaTwoClosedForm_even (c x : ℝ) :
    greenAlphaTwoClosedForm c (-x) = greenAlphaTwoClosedForm c x := by
  simp only [greenAlphaTwoClosedForm, Real.cos_neg]

private lemma arccos_cos_eq_abs_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.arccos (Real.cos x) = |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, Real.arccos_cos h hx.2]
  · rw [abs_of_neg h, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hx.1])]

private lemma integral_cosh_pi_sub_mul_cos_two {ω : ℝ} (hω : 0 < ω) (n : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cosh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x)) =
      ω * Real.sinh (ω * Real.pi) / (ω ^ 2 + (n : ℝ) ^ 2) := by
  have hden : ω ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (-ω * Real.sinh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x) +
      (n : ℝ) * Real.cosh (ω * (Real.pi - x)) * Real.sin ((n : ℝ) * x)) /
      (ω ^ 2 + (n : ℝ) ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.cosh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ ω * (Real.pi - t)) (-ω) x := by
      simpa using ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).const_mul ω
    have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have hnum := (((hd1.sinh.const_mul (-ω)).mul hd2.cos).add
      ((hd1.cosh.const_mul (n : ℝ)).mul hd2.sin)).div_const (ω ^ 2 + (n : ℝ) ^ 2)
    refine hnum.congr_deriv ?_
    field_simp [hden]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
  dsimp only [F]
  simp only [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, zero_mul,
    Real.sin_int_mul_pi, add_zero, sub_zero, Real.cos_zero, Real.sin_zero]
  ring

private lemma fourier_two_pi_coe (n : ℤ) (x : ℝ) :
    @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourierCoeff_greenAlphaTwoClosedForm {c : ℝ} (hc : 0 < c) (n : ℤ) :
    fourierCoeff (MeasureTheory.periodicLiftComplex
      (greenAlphaTwoClosedForm_continuous c) (greenAlphaTwoClosedForm_periodic c)) n =
      (((2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) := by
  set G := MeasureTheory.periodicLiftComplex
    (greenAlphaTwoClosedForm_continuous c) (greenAlphaTwoClosedForm_periodic c)
  rw [fourierCoeff_eq_intervalIntegral G n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_eq : (∫ x in (-Real.pi)..Real.pi,
      @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
        G (x : AddCircle (2 * Real.pi))) =
      (((∫ x in (-Real.pi)..Real.pi,
          greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((∫ x in (-Real.pi)..Real.pi,
          greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
    have hcongr : ∀ x : ℝ,
        @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
          G (x : AddCircle (2 * Real.pi)) =
        (((greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
      intro x
      rw [MeasureTheory.periodicLiftComplex_coe, fourier_two_pi_coe (-n) x, smul_eq_mul]
      have hexp : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) =
          (Real.cos ((n : ℝ) * x) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * x) : ℂ) := by
        have harg : Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) =
            -(((((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        apply inv_eq_of_mul_eq_one_right
        have hsc : (Real.cos ((n : ℝ) * x) : ℂ) ^ 2 + (Real.sin ((n : ℝ) * x) : ℂ) ^ 2 = 1 := by
          norm_cast; exact Real.cos_sq_add_sin_sq _
        linear_combination hsc - (Real.sin ((n : ℝ) * x) : ℂ) ^ 2 * Complex.I_sq
      rw [hexp]; push_cast; ring
    have hcont1 : Continuous fun x : ℝ ↦
        ((greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((greenAlphaTwoClosedForm_continuous c).mul (by fun_prop))
    have hcont2 : Continuous fun x : ℝ ↦
        Complex.I * ((greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) :=
      continuous_const.mul
        (Complex.continuous_ofReal.comp ((greenAlphaTwoClosedForm_continuous c).mul (by fun_prop)))
    rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hsin0 : (∫ x in (-Real.pi)..Real.pi,
      greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x)) = 0 := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x))
      (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at h1
    have hodd : ∀ x : ℝ,
        greenAlphaTwoClosedForm c (-x) * Real.sin ((n : ℝ) * (-x)) =
          -(greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x)) := by
      intro x
      rw [greenAlphaTwoClosedForm_even, mul_neg, Real.sin_neg, mul_neg]
    have h2 : (∫ x in (-Real.pi)..Real.pi,
        greenAlphaTwoClosedForm c (-x) * Real.sin ((n : ℝ) * (-x))) =
        -(∫ x in (-Real.pi)..Real.pi,
          greenAlphaTwoClosedForm c x * Real.sin ((n : ℝ) * x)) := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    linarith
  have hcos_val : (∫ x in (-Real.pi)..Real.pi,
      greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x)) = (c + (n : ℝ) ^ 2)⁻¹ := by
    have hcont_rc : Continuous fun x : ℝ ↦
        greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x) :=
      (greenAlphaTwoClosedForm_continuous c).mul (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont_rc.intervalIntegrable (-Real.pi) 0)
      (hcont_rc.intervalIntegrable 0 Real.pi)]
    have hleft : (∫ x in (-Real.pi)..0,
        greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x)) =
        ∫ x in (0 : ℝ)..Real.pi, greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x))
        (a := 0) (b := Real.pi)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [greenAlphaTwoClosedForm_even, mul_neg, Real.cos_neg]
    rw [hleft, ← two_mul]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsh : Real.sinh (Real.sqrt c * Real.pi) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)).ne'
    have hcongr0 : (∫ x in (0 : ℝ)..Real.pi,
        greenAlphaTwoClosedForm c x * Real.cos ((n : ℝ) * x)) =
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))⁻¹ *
          ∫ x in (0 : ℝ)..Real.pi,
            Real.cosh (Real.sqrt c * (Real.pi - x)) * Real.cos ((n : ℝ) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [greenAlphaTwoClosedForm_def, Real.arccos_cos hx.1 hx.2]
      ring
    rw [hcongr0, integral_cosh_pi_sub_mul_cos_two hsc n, Real.sq_sqrt hc.le]
    have hc_den : c + (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hsc.ne', hsh, hc_den]
  rw [hint_eq, hsin0, hcos_val, Complex.real_smul]
  push_cast
  simp only [mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- **Exact closed form of $G_{\mathbb{T}}(c, 2, x)$ on $\mathbb{R}$ and on $[-\pi, \pi]$**
(`GreenFunction.tex` Eq. A.6): for every $c > 0$, `greenPeriodic c 2` equals
`greenAlphaTwoClosedForm c` everywhere, and on $[-\pi, \pi]$
$$G_{\mathbb{T}}(c, 2, x) = \frac{\cosh(\sqrt{c}\,(\pi - |x|))}{2\sqrt{c}\,\sinh(\sqrt{c}\,\pi)}.$$
-/
theorem greenPeriodic_two_eq_closedForm {c : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, greenPeriodic c 2 x = greenAlphaTwoClosedForm c x) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      greenPeriodic c 2 x =
        Real.cosh (Real.sqrt c * (Real.pi - |x|)) /
          (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) := by
  have hall : ∀ x : ℝ, greenPeriodic c 2 x = greenAlphaTwoClosedForm c x := by
    intro x
    set K := MeasureTheory.periodicLiftComplex
      (greenAlphaTwoClosedForm_continuous c) (greenAlphaTwoClosedForm_periodic c)
    have hsum_coeff : Summable (fourierCoeff K) := by
      refine Summable.of_norm ?_
      have h1 : Summable fun n : ℤ ↦ ‖Real.cos ((n : ℝ) * 0) / (c + |(n : ℝ)| ^ (2 : ℝ))‖ :=
        (summable_greenTerm_int hc one_lt_two 0).norm
      refine (h1.mul_left (2 * Real.pi)⁻¹).congr fun n ↦ ?_
      rw [fourierCoeff_greenAlphaTwoClosedForm hc n, mul_zero, Real.cos_zero, Real.rpow_two,
        sq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      field_simp [Real.pi_ne_zero]
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff
      (x : AddCircle (2 * Real.pi))
    have hre := Complex.reCLM.hasSum hpt
    have hsum_cos : HasSum
        (fun n : ℤ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * Real.cos ((n : ℝ) * x))
        (greenAlphaTwoClosedForm c x) := by
      refine (hre.congr_fun fun n ↦ ?_).trans_eq ?_
      · symm
        change (fourierCoeff K n * @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi))).re = _
        rw [fourierCoeff_greenAlphaTwoClosedForm hc n, fourier_two_pi_coe n x]
        have hexp_re :
            (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).re = Real.cos ((n : ℝ) * x) := by
          have harg : Complex.I * (n : ℂ) * (x : ℂ) = ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]
      · simp [K]
    rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc one_lt_two x).2.1, ← hsum_cos.tsum_eq,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Real.rpow_two, sq_abs]
    have hc_den : c + (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hc_den]
  refine ⟨hall, fun x hx ↦ ?_⟩
  rw [hall x, greenAlphaTwoClosedForm_def, arccos_cos_eq_abs_of_mem_Icc hx]

/-- Value of $G_{\mathbb{T}}(c, 2, 0)$ (`GreenFunction.tex` Eq. A.4):
$$G_{\mathbb{T}}(c, 2, 0) = \frac{\coth(\sqrt{c}\,\pi)}{2\sqrt{c}}.$$ -/
theorem greenPeriodic_two_zero {c : ℝ} (hc : 0 < c) :
    greenPeriodic c 2 0 = Real.coth (Real.sqrt c * Real.pi) / (2 * Real.sqrt c) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  rw [(greenPeriodic_two_eq_closedForm hc).2 0 h0, abs_zero, sub_zero, Real.coth_def]
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsh : Real.sinh (Real.sqrt c * Real.pi) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hc) Real.pi_pos)).ne'
  field_simp [hsc, hsh]

/-- Initial-value representation of $G_{\mathbb{T}}(c, 2, x)$ on $[-\pi, \pi]$
(`GreenFunction.tex` Eq. A.5):
$$G_{\mathbb{T}}(c, 2, x) = G_{\mathbb{T}}(c, 2, 0)\cosh(\sqrt{c}\,x)
  + \left(-\frac{1}{2}\right)\frac{\sinh(\sqrt{c}\,|x|)}{\sqrt{c}}.$$ -/
theorem greenPeriodic_two_eq_initial_value {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    greenPeriodic c 2 x =
      greenPeriodic c 2 0 * Real.cosh (Real.sqrt c * x) +
        (-1 / 2) * (Real.sinh (Real.sqrt c * |x|) / Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : Real.sinh (Real.sqrt c * Real.pi) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)).ne'
  have hcosh_x : Real.cosh (Real.sqrt c * x) = Real.cosh (Real.sqrt c * |x|) := by
    rw [← Real.cosh_abs (Real.sqrt c * x), abs_mul, abs_of_pos hsc]
  have h1 :
      Real.cosh (Real.sqrt c * Real.pi) / Real.sinh (Real.sqrt c * Real.pi) /
          (2 * Real.sqrt c) * Real.cosh (Real.sqrt c * |x|) =
        Real.cosh (Real.sqrt c * Real.pi) * Real.cosh (Real.sqrt c * |x|) /
          (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by
    rw [div_div, mul_comm (Real.sinh (Real.sqrt c * Real.pi)) (2 * Real.sqrt c),
      div_mul_eq_mul_div]
  have h2 :
      (-1 / 2) * (Real.sinh (Real.sqrt c * |x|) / Real.sqrt c) =
        -(Real.sinh (Real.sqrt c * Real.pi) * Real.sinh (Real.sqrt c * |x|) /
          (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) := by
    rw [mul_comm (2 * Real.sqrt c) (Real.sinh (Real.sqrt c * Real.pi)),
      mul_div_mul_left _ _ hsh, div_mul_div_comm]
    ring
  rw [(greenPeriodic_two_eq_closedForm hc).2 x hx, greenPeriodic_two_zero hc, Real.coth_def,
    hcosh_x, mul_sub, Real.cosh_sub, sub_div, ← h1, sub_eq_add_neg, ← h2]

/-- Value of $G_{\mathbb{T}}(c, 2, \pi)$ (`GreenFunction.tex` Eq. A.8, with $\sqrt{c}$ restored
in the denominator):
$$G_{\mathbb{T}}(c, 2, \pi) = \frac{1}{2\sqrt{c}\,\sinh(\sqrt{c}\,\pi)}
  = \frac{\mathrm{csch}(\sqrt{c}\,\pi)}{2\sqrt{c}} > 0.$$ -/
theorem greenPeriodic_two_pi {c : ℝ} (hc : 0 < c) :
    greenPeriodic c 2 Real.pi = 1 / (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) ∧
    greenPeriodic c 2 Real.pi = Real.csch (Real.sqrt c * Real.pi) / (2 * Real.sqrt c) ∧
    0 < greenPeriodic c 2 Real.pi := by
  have hpi : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  have h1 : greenPeriodic c 2 Real.pi =
      1 / (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by
    rw [(greenPeriodic_two_eq_closedForm hc).2 Real.pi hpi, abs_of_pos Real.pi_pos, sub_self,
      mul_zero, Real.cosh_zero]
  have h2 : greenPeriodic c 2 Real.pi =
      Real.csch (Real.sqrt c * Real.pi) / (2 * Real.sqrt c) := by
    rw [h1, Real.csch_def]
    field_simp [hsc.ne', hsh.ne']
  exact ⟨h1, h2, by rw [h1]; positivity⟩

/-- **Statement discrepancy (Eq. A.8)** (`GreenFunction.tex` L763): Printed formula discrepancy
in which $G_{\mathbb{T}}(c, 2, \pi) = \frac{1}{2 \sinh(\sqrt{c}\,\pi)}$ omits $\sqrt{c}$ in the
denominator and does not hold for general $c > 0$; at $c = 4$, `greenPeriodic_two_pi` gives
$G_{\mathbb{T}}(4, 2, \pi) = \frac{1}{4 \sinh(2\pi)} \neq \frac{1}{2 \sinh(2\pi)}$. -/
theorem not_eq_A8_as_printed :
    ¬ (∀ c > 0, greenPeriodic c 2 Real.pi = 1 / (2 * Real.sinh (Real.sqrt c * Real.pi))) := by
  intro h
  have h4 := h 4 (by norm_num)
  have htrue := (greenPeriodic_two_pi (c := 4) (by norm_num)).1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at h4 htrue
  have hsh_pos : 0 < Real.sinh (2 * Real.pi) := Real.sinh_pos_iff.mpr (by positivity)
  have heq : 1 / (4 * Real.sinh (2 * Real.pi)) = 1 / (2 * Real.sinh (2 * Real.pi)) := by
    linear_combination -htrue + h4
  rw [div_eq_div_iff (by positivity) (by positivity)] at heq
  linarith

/-! ### Derivative, Classical ODE, Jump Condition, and Proposition A.1 -/

/-- Exact first derivative of $G_{\mathbb{T}}(c, 2, x)$ on $(0, \pi)$ (`GreenFunction.tex` Eq. A.7):
$$G_{\mathbb{T}}'(c, 2, x) = -\frac{\sinh(\sqrt{c}\,(\pi - x))}{2\sinh(\sqrt{c}\,\pi)} < 0.$$ -/
theorem hasDerivAt_greenPeriodic_two_Ioo {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (greenPeriodic c 2)
      (-Real.sinh (Real.sqrt c * (Real.pi - x)) / (2 * Real.sinh (Real.sqrt c * Real.pi))) x ∧
    deriv (greenPeriodic c 2) x < 0 := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  have hd_inner : HasDerivAt (fun y : ℝ ↦ Real.sqrt c * (Real.pi - y)) (-Real.sqrt c) x := by
    simpa using ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).const_mul (Real.sqrt c)
  have hd_model : HasDerivAt
      (fun y : ℝ ↦ Real.cosh (Real.sqrt c * (Real.pi - y)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)))
      (-Real.sinh (Real.sqrt c * (Real.pi - x)) / (2 * Real.sinh (Real.sqrt c * Real.pi))) x := by
    refine (hd_inner.cosh.div_const
      (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_
    field_simp [hsc.ne', hsh.ne']
  have hev : greenPeriodic c 2 =ᶠ[𝓝 x] fun y : ℝ ↦
      Real.cosh (Real.sqrt c * (Real.pi - y)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [(greenPeriodic_two_eq_closedForm hc).2 y ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩,
      abs_of_pos hy.1]
  have hd := hd_model.congr_of_eventuallyEq hev
  have hneg : -Real.sinh (Real.sqrt c * (Real.pi - x)) /
      (2 * Real.sinh (Real.sqrt c * Real.pi)) < 0 := by
    have hnum_pos : 0 < Real.sinh (Real.sqrt c * (Real.pi - x)) :=
      Real.sinh_pos_iff.mpr (mul_pos hsc (sub_pos.mpr hx.2))
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) (by positivity)
  exact ⟨hd, by rw [hd.deriv]; exact hneg⟩

/-- Classical homogeneous ODE $(c - \partial_x^2) G_{\mathbb{T}}(c, 2, x) = 0$ away from the
impulse point $x = 0$, i.e. for all $x \in (-\pi, 0) \cup (0, \pi)$ (`GreenFunction.tex` Eq. A.1).
-/
theorem greenPeriodic_two_ode_off_zero {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) :
    c * greenPeriodic c 2 x - deriv (deriv (greenPeriodic c 2)) x = 0 := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  rcases hx with hx_neg | hx_pos
  · have hd2 : HasDerivAt (deriv (greenPeriodic c 2))
        (c * greenPeriodic c 2 x) x := by
      have hd1_eq : deriv (greenPeriodic c 2) =ᶠ[𝓝 x] fun y : ℝ ↦
          Real.sinh (Real.sqrt c * (Real.pi + y)) / (2 * Real.sinh (Real.sqrt c * Real.pi)) := by
        filter_upwards [Ioo_mem_nhds hx_neg.1 hx_neg.2] with y hy
        have hy_pos : -y ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hev : greenPeriodic c 2 =ᶠ[𝓝 y] fun z : ℝ ↦
            Real.cosh (Real.sqrt c * (Real.pi + z)) /
              (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          rw [(greenPeriodic_two_eq_closedForm hc).2 z ⟨hz.1.le, by linarith [hz.2, Real.pi_pos]⟩,
            abs_of_neg hz.2, sub_neg_eq_add]
        have hd_in : HasDerivAt (fun z : ℝ ↦ Real.sqrt c * (Real.pi + z)) (Real.sqrt c) y := by
          simpa using ((hasDerivAt_const y Real.pi).add (hasDerivAt_id y)).const_mul (Real.sqrt c)
        have hd_z : HasDerivAt
            (fun z : ℝ ↦ Real.cosh (Real.sqrt c * (Real.pi + z)) /
              (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)))
            (Real.sinh (Real.sqrt c * (Real.pi + y)) /
              (2 * Real.sinh (Real.sqrt c * Real.pi))) y :=
          (hd_in.cosh.div_const
            (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv
            (by field_simp [hsc.ne', hsh.ne'])
        exact (hd_z.congr_of_eventuallyEq hev).deriv
      have hd_in : HasDerivAt (fun y : ℝ ↦ Real.sqrt c * (Real.pi + y)) (Real.sqrt c) x := by
        simpa using ((hasDerivAt_const x Real.pi).add (hasDerivAt_id x)).const_mul (Real.sqrt c)
      refine ((hd_in.sinh.div_const
        (2 * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_).congr_of_eventuallyEq hd1_eq
      have hx_mem : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨hx_neg.1.le, by linarith [hx_neg.2, Real.pi_pos]⟩
      rw [(greenPeriodic_two_eq_closedForm hc).2 x hx_mem,
        abs_of_neg hx_neg.2, sub_neg_eq_add]
      field_simp [hsc.ne', hsh.ne']
      rw [Real.sq_sqrt hc.le]
    rw [hd2.deriv, sub_self]
  · have hd2 : HasDerivAt (deriv (greenPeriodic c 2)) (c * greenPeriodic c 2 x) x := by
      have hd1_eq : deriv (greenPeriodic c 2) =ᶠ[𝓝 x] fun y : ℝ ↦
          -Real.sinh (Real.sqrt c * (Real.pi - y)) / (2 * Real.sinh (Real.sqrt c * Real.pi)) := by
        filter_upwards [Ioo_mem_nhds hx_pos.1 hx_pos.2] with y hy
        exact (hasDerivAt_greenPeriodic_two_Ioo hc hy).1.deriv
      have hd_in : HasDerivAt (fun y : ℝ ↦ Real.sqrt c * (Real.pi - y)) (-Real.sqrt c) x := by
        simpa using ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).const_mul (Real.sqrt c)
      refine (((hd_in.sinh.neg).div_const
        (2 * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_).congr_of_eventuallyEq hd1_eq
      have hx_mem : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [hx_pos.1, Real.pi_pos], hx_pos.2.le⟩
      rw [(greenPeriodic_two_eq_closedForm hc).2 x hx_mem,
        abs_of_pos hx_pos.1]
      field_simp [hsc.ne', hsh.ne']
      rw [Real.sq_sqrt hc.le]
    rw [hd2.deriv, sub_self]

/-- Jump condition of the first derivative at the Dirac impulse point $x = 0$ (`GreenFunction.tex`
Eq. A.3): $G_{\mathbb{T}}'(0^+) = -1/2$, $G_{\mathbb{T}}'(0^-) = 1/2$, and
$G_{\mathbb{T}}'(0^+) - G_{\mathbb{T}}'(0^-) = -1$. -/
theorem greenPeriodic_two_jump_at_zero {c : ℝ} (hc : 0 < c) :
    HasDerivWithinAt (greenPeriodic c 2) (-1 / 2) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (greenPeriodic c 2) (1 / 2) (Set.Iic 0) 0 ∧
    derivWithin (greenPeriodic c 2) (Set.Ici 0) 0 -
      derivWithin (greenPeriodic c 2) (Set.Iic 0) 0 = -1 := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  have hd_right_m : HasDerivAt
      (fun y : ℝ ↦ Real.cosh (Real.sqrt c * (Real.pi - y)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) (-1 / 2) 0 := by
    have hd_in : HasDerivAt (fun y : ℝ ↦ Real.sqrt c * (Real.pi - y)) (-Real.sqrt c) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) Real.pi).sub (hasDerivAt_id 0)).const_mul (Real.sqrt c)
    refine (hd_in.cosh.div_const
      (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_
    rw [sub_zero]
    field_simp [hsc.ne', hsh.ne']
  have hd_left_m : HasDerivAt
      (fun y : ℝ ↦ Real.cosh (Real.sqrt c * (Real.pi + y)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) (1 / 2) 0 := by
    have hd_in : HasDerivAt (fun y : ℝ ↦ Real.sqrt c * (Real.pi + y)) (Real.sqrt c) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) Real.pi).add (hasDerivAt_id 0)).const_mul (Real.sqrt c)
    refine (hd_in.cosh.div_const
      (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_
    rw [add_zero]
    field_simp [hsc.ne', hsh.ne']
  have hr : HasDerivWithinAt (greenPeriodic c 2) (-1 / 2) (Set.Ici 0) 0 := by
    refine hd_right_m.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos),
      self_mem_nhdsWithin] with y hy1 hy0
    have hy_mem : y ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, mem_Ici.mp hy0], hy1.le⟩
    rw [(greenPeriodic_two_eq_closedForm hc).2 y hy_mem, abs_of_nonneg hy0]
  have hl : HasDerivWithinAt (greenPeriodic c 2) (1 / 2) (Set.Iic 0) 0 := by
    refine hd_left_m.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_neg_of_pos Real.pi_pos)),
      self_mem_nhdsWithin] with y hy1 hy0
    have hy_mem : y ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨hy1.le, by linarith [Real.pi_pos, mem_Iic.mp hy0]⟩
    rw [(greenPeriodic_two_eq_closedForm hc).2 y hy_mem,
      abs_of_nonpos hy0, sub_neg_eq_add]
  refine ⟨hr, hl, ?_⟩
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici 0), hl.derivWithin (uniqueDiffWithinAt_Iic 0)]
  norm_num

/-- **Remark A.1 (`GreenFunction.tex` p. 1526)**: $G_{\mathbb{T}}(c, 2, x)$ is smooth across
$x = \pm \pi$ with zero derivative $G_{\mathbb{T}}'(\pi) = 0$. -/
theorem rem_appendix_a_smooth_at_pi {c : ℝ} (hc : 0 < c) :
    ContDiffAt ℝ (⊤ : ℕ∞) (greenPeriodic c 2) Real.pi ∧
    HasDerivAt (greenPeriodic c 2) 0 Real.pi := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  -- Near x = π (on (0, 2π)), arccos(cos x) = π - |x - π|, and cosh(√c * (x - π)) is smooth!
  have hev : greenPeriodic c 2 =ᶠ[𝓝 Real.pi] fun x : ℝ ↦
      Real.cosh (Real.sqrt c * (x - Real.pi)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by
    filter_upwards [Ioo_mem_nhds Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi)]
      with x hx
    rw [(greenPeriodic_two_eq_closedForm hc).1 x, greenAlphaTwoClosedForm_def]
    rcases le_or_gt x Real.pi with hle | hgt
    · rw [Real.arccos_cos hx.1.le hle,
        show Real.sqrt c * (x - Real.pi) = -(Real.sqrt c * (Real.pi - x)) by ring, Real.cosh_neg]
    · have h2pi_sub : 2 * Real.pi - x ∈ Set.Icc 0 Real.pi := ⟨by linarith [hx.2], by linarith⟩
      have hcos : Real.cos x = Real.cos (2 * Real.pi - x) := by
        rw [show 2 * Real.pi - x = -x + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
      rw [hcos, Real.arccos_cos h2pi_sub.1 h2pi_sub.2,
        show Real.pi - (2 * Real.pi - x) = x - Real.pi by ring]
  have hsmooth_m : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      Real.cosh (Real.sqrt c * (x - Real.pi)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi)) := by fun_prop
  have hd_m : HasDerivAt
      (fun x : ℝ ↦ Real.cosh (Real.sqrt c * (x - Real.pi)) /
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) 0 Real.pi := by
    have hd_in : HasDerivAt (fun x : ℝ ↦ Real.sqrt c * (x - Real.pi)) (Real.sqrt c) Real.pi := by
      simpa using ((hasDerivAt_id Real.pi).sub (hasDerivAt_const Real.pi Real.pi)).const_mul
        (Real.sqrt c)
    refine (hd_in.cosh.div_const
      (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))).congr_deriv ?_
    rw [sub_self, mul_zero, Real.sinh_zero, zero_mul, zero_div]
  exact ⟨hsmooth_m.contDiffAt.congr_of_eventuallyEq hev, hd_m.congr_of_eventuallyEq hev⟩

/-- **Proposition A.1 (`\label{prop-appendix-a}`)**: for every $c > 0$ and $\alpha = 2$,
$G_{\mathbb{T}}(c, 2, \cdot)$ is continuous on $[-\pi, \pi]$, smooth on $(0, \pi)$, even and
$2\pi$-periodic, strictly positive on $[-\pi, \pi]$, and satisfies $G_{\mathbb{T}}'(c, 2, x) < 0$
for all $x \in (0, \pi)$. -/
theorem prop_appendix_a {c : ℝ} (hc : 0 < c) :
    ContinuousOn (greenPeriodic c 2) (Set.Icc (-Real.pi) Real.pi) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (greenPeriodic c 2) (Set.Ioo 0 Real.pi) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 < greenPeriodic c 2 x) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, deriv (greenPeriodic c 2) x < 0) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sinh (Real.sqrt c * Real.pi) :=
    Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)
  refine ⟨(continuous_greenPeriodic_of_one_lt hc one_lt_two).continuousOn, ?_, ?_, ?_⟩
  · have hsmooth_m : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : ℝ ↦ Real.cosh (Real.sqrt c * (Real.pi - y)) /
          (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))) (Set.Ioo 0 Real.pi) := by
      fun_prop
    refine hsmooth_m.congr fun x hx ↦ ?_
    rw [(greenPeriodic_two_eq_closedForm hc).2 x ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩,
      abs_of_pos hx.1]
  · intro x hx
    rw [(greenPeriodic_two_eq_closedForm hc).2 x hx]
    exact div_pos (Real.cosh_pos _) (by positivity)
  · intro x hx
    exact (hasDerivAt_greenPeriodic_two_Ioo hc hx).2

/-! ### Prudnikov–Brychkov–Marichev 2.5.46(7) (`GreenFunction.tex` p. 1516, L502) -/

private lemma integral_exp_neg_mul_sin_Ioi {k : ℝ} (hk : 0 < k) (ω : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(k * t)) * Real.sin (ω * t)) = ω / (k ^ 2 + ω ^ 2) := by
  have hden : k ^ 2 + ω ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦
    Real.exp (-(k * t)) * (-k * Real.sin (ω * t) - ω * Real.cos (ω * t)) / (k ^ 2 + ω ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-(k * t)) * Real.sin (ω * t)) t := by
    intro t _
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(k * u))) (-k * Real.exp (-(k * t))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(k * u)) (-k) t :=
        ((hasDerivAt_id t).const_mul k).neg.congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hd_arg : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hd_trig : HasDerivAt (fun u : ℝ ↦ -k * Real.sin (ω * u) - ω * Real.cos (ω * u))
        (-k * (Real.cos (ω * t) * ω) - ω * (-Real.sin (ω * t) * ω)) t :=
      (hd_arg.sin.const_mul (-k)).sub (hd_arg.cos.const_mul ω)
    refine ((hd_exp.mul hd_trig).div_const (k ^ 2 + ω ^ 2)).congr_deriv ?_
    field_simp [hden]; ring
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(k * t)) * Real.sin (ω * t)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -k) (by linarith) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ ((k + |ω|) / (k ^ 2 + ω ^ 2)) * Real.exp (-k * t)) ?_ ?_
    · exact Eventually.of_forall fun t ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : 0 < k ^ 2 + ω ^ 2), ← neg_mul]
        have htri : |-k * Real.sin (ω * t) - ω * Real.cos (ω * t)| ≤ k + |ω| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos hk, abs_mul]
          nlinarith [Real.abs_sin_le_one (ω * t), Real.abs_cos_le_one (ω * t), abs_nonneg ω]
        calc Real.exp (-k * t) * |-k * Real.sin (ω * t) - ω * Real.cos (ω * t)| / (k ^ 2 + ω ^ 2)
            ≤ Real.exp (-k * t) * (k + |ω|) / (k ^ 2 + ω ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le) (by positivity)
          _ = ((k + |ω|) / (k ^ 2 + ω ^ 2)) * Real.exp (-k * t) := by ring
    · have h0 := (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -k < 0) tendsto_id)).const_mul
        ((k + |ω|) / (k ^ 2 + ω ^ 2))
      rw [mul_zero] at h0
      exact h0.congr fun _ ↦ rfl
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by dsimp [F]; fun_prop)) hderiv hint hlim
  dsimp only [F] at hftc
  simp only [mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one,
    zero_sub] at hftc
  rw [hftc]; ring

/-- **Hyperbolic cosecant Fourier transform (Prudnikov–Brychkov–Marichev Vol. 1, 2.5.46(7))**:
for every $\omega > 0$,
$$\int_0^\infty \frac{\mathrm{e}^t \cos(\omega t)}{(1 + \mathrm{e}^t)^2}\,\mathrm{d}t
  = \frac{\pi}{2} \omega \mathrm{csch}(\pi \omega)$$
(`GreenFunction.tex` p. 1516, L502). -/
theorem integral_exp_mul_cos_div_one_add_exp_sq {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun t : ℝ ↦ Real.exp t * Real.cos (ω * t) / (1 + Real.exp t) ^ 2) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp t * Real.cos (ω * t) / (1 + Real.exp t) ^ 2) =
      (Real.pi / 2) * ω * Real.csch (Real.pi * ω) := by
  have hint_cos : IntegrableOn
      (fun t : ℝ ↦ Real.exp t * Real.cos (ω * t) / (1 + Real.exp t) ^ 2) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos t),
      abs_of_pos (by positivity : 0 < (1 + Real.exp t) ^ 2)]
    have hden_ge : Real.exp t ^ 2 ≤ (1 + Real.exp t) ^ 2 := by nlinarith [Real.exp_pos t]
    calc Real.exp t * |Real.cos (ω * t)| / (1 + Real.exp t) ^ 2
        ≤ Real.exp t / Real.exp t ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_of_le_one_right (Real.exp_pos t).le (Real.abs_cos_le_one _))
            (by positivity) hden_ge
      _ = Real.exp (-t) := by
          rw [Real.exp_neg]
          field_simp [(Real.exp_pos t).ne']
  refine ⟨hint_cos, ?_⟩
  -- Step 1: Integration by parts via d/dt (-cos(ω t) / (1 + e^t))
  have hint_sin : IntegrableOn (fun t : ℝ ↦ ω * Real.sin (ω * t) / (1 + Real.exp t))
      (Set.Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul ω).mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ ↦ by positivity)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hω,
      abs_of_pos (by positivity : 0 < 1 + Real.exp t)]
    calc ω * |Real.sin (ω * t)| / (1 + Real.exp t)
        ≤ ω / Real.exp t :=
          div_le_div₀ hω.le (mul_le_of_le_one_right hω.le (Real.abs_sin_le_one _))
            (Real.exp_pos t) (by linarith)
      _ = ω * Real.exp (-t) := by rw [Real.exp_neg, div_eq_mul_inv]
  have hibp : (∫ t in Set.Ioi (0 : ℝ),
      (Real.exp t * Real.cos (ω * t) / (1 + Real.exp t) ^ 2 +
        ω * Real.sin (ω * t) / (1 + Real.exp t))) = 1 / 2 := by
    let B : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) / (1 + Real.exp t)
    have hB_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt B
          (Real.exp t * Real.cos (ω * t) / (1 + Real.exp t) ^ 2 +
            ω * Real.sin (ω * t) / (1 + Real.exp t)) t := by
      intro t _
      have hden_ne : 1 + Real.exp t ≠ 0 := by positivity
      have hd_num : HasDerivAt (fun u : ℝ ↦ -Real.cos (ω * u)) (ω * Real.sin (ω * t)) t :=
        ((((hasDerivAt_id t).const_mul ω).cos).neg).congr_deriv (by dsimp only [id]; ring)
      have hd_den : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).congr_deriv (zero_add _)
      refine (hd_num.div hd_den hden_ne).congr_deriv ?_
      field_simp [hden_ne]; ring
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-t)) ?_ ?_
      · exact Eventually.of_forall fun t ↦ by
          dsimp only [B]
          rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 + Real.exp t),
            Real.exp_neg, ← one_div]
          exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (Real.exp_pos t) (by linarith)
      · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (Continuous.continuousWithinAt
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity))
      hB_deriv (hint_cos.add hint_sin) hB_lim
    change _ = 0 - (-Real.cos (ω * 0) / (1 + Real.exp 0)) at hftc
    rw [mul_zero, Real.cos_zero, Real.exp_zero] at hftc
    linarith
  -- Step 2: Paired geometric expansion of ω sin(ω t) / (1 + e^t) on (0, ∞)
  let Pm : ℕ → ℝ → ℝ := fun m t ↦
    (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) - Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t))) *
      (ω * Real.sin (ω * t))
  have hPm_int : ∀ m : ℕ, IntegrableOn (Pm m) (Set.Ioi 0) := by
    intro m
    have h1 : IntegrableOn
        (fun t : ℝ ↦ ω * (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) * Real.sin (ω * t)))
        (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -((2 * m + 1 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).const_mul ω).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω.le
    have h2 : IntegrableOn
        (fun t : ℝ ↦ ω * (Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)) * Real.sin (ω * t)))
        (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -((2 * m + 2 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).const_mul ω).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω.le
    exact (h1.sub h2).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply, Pm]; ring) measurableSet_Ioi
  have hPm_norm_sum : Summable fun m : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖Pm m t‖ := by
    have hdom_sum : Summable fun m : ℕ ↦ ω / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h0 := (Real.summable_nat_pow_inv.mpr one_lt_two)
      have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left ω
      refine h1.congr fun m ↦ ?_
      push_cast; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hdom_sum
    have hexp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)))
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -((2 * m + 1 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hexp2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)))
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -((2 * m + 2 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hmono_int : (∫ t in Set.Ioi (0 : ℝ), ‖Pm m t‖) ≤
        ω * ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) -
            Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t))) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hPm_int m).norm ((hexp1.sub hexp2).const_mul ω)
        measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hdiff_nn : 0 ≤ Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) -
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)) := by
        refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
        have : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      dsimp only [Pm]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn, abs_mul, abs_of_pos hω]
      calc (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) -
            Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t))) * (ω * |Real.sin (ω * t)|)
          ≤ (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) -
              Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t))) * ω :=
            mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hω.le (Real.abs_sin_le_one _)) hdiff_nn
        _ = ω * (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) -
              Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t))) := mul_comm _ _
    have hint_exp : ∀ k : ℕ, 0 < k →
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((k : ℝ) * t))) = 1 / (k : ℝ) := by
      intro k hk
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h := integral_exp_mul_Ioi (a := -(k : ℝ)) (by linarith) 0
      simp only [mul_zero, Real.exp_zero] at h
      rw [neg_div_neg_eq] at h
      refine Eq.trans ?_ h
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [integral_sub hexp1 hexp2, hint_exp (2 * m + 1) (by omega),
      hint_exp (2 * m + 2) (by omega)] at hmono_int
    have hfrac : 1 / ((2 * m + 1 : ℕ) : ℝ) - 1 / ((2 * m + 2 : ℕ) : ℝ) ≤
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hd1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hd2 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
      have hd3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
      push_cast; nlinarith
    calc (∫ t in Set.Ioi (0 : ℝ), ‖Pm m t‖)
        ≤ ω * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          hmono_int.trans (mul_le_mul_of_nonneg_left hfrac hω.le)
      _ = ω / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
  have htsum_int := hasSum_integral_of_summable_integral_norm hPm_int hPm_norm_sum
  have hpt_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' m : ℕ, Pm m t) = ω * Real.sin (ω * t) / (1 + Real.exp t) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hq_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hq_lt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrew : (fun m : ℕ ↦ Pm m t) = fun m : ℕ ↦
        ((Real.exp (-t) - Real.exp (-2 * t)) * (ω * Real.sin (ω * t))) *
          (Real.exp (-2 * t)) ^ m := by
      ext m
      dsimp only [Pm]
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp (-t) * Real.exp ((m : ℝ) * (-2 * t)) =
          Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : Real.exp (-2 * t) * Real.exp ((m : ℝ) * (-2 * t)) =
          Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc _ = (Real.exp (-t) * Real.exp ((m : ℝ) * (-2 * t)) -
                Real.exp (-2 * t) * Real.exp ((m : ℝ) * (-2 * t))) * (ω * Real.sin (ω * t)) := by
              rw [h1, h2]
        _ = _ := by ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    set e := Real.exp (-t)
    have he2 : Real.exp (-2 * t) = e ^ 2 := by
      dsimp only [e]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have het : Real.exp t = e⁻¹ := by
      dsimp only [e]; rw [Real.exp_neg, inv_inv]
    have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he_pos : 0 < e := Real.exp_pos _
    have h1_sub_e : 1 - e ^ 2 ≠ 0 := by nlinarith
    have h1_add_e : 1 + e ≠ 0 := by positivity
    rw [he2, het]
    simp only [inv_eq_one_div]
    field_simp [he_pos.ne', h1_sub_e, h1_add_e]
    ring
  have hPm_eval : ∀ m : ℕ, (∫ t in Set.Ioi (0 : ℝ), Pm m t) =
      ω ^ 2 / (((2 * m + 1 : ℕ) : ℝ) ^ 2 + ω ^ 2) -
        ω ^ 2 / (((2 * m + 2 : ℕ) : ℝ) ^ 2 + ω ^ 2) := by
    intro m
    have h1 : IntegrableOn
        (fun t : ℝ ↦ ω * (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) * Real.sin (ω * t)))
        (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -((2 * m + 1 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).const_mul ω).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω.le
    have h2 : IntegrableOn
        (fun t : ℝ ↦ ω * (Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)) * Real.sin (ω * t)))
        (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -((2 * m + 2 : ℕ) : ℝ))
        (neg_neg_of_pos (by positivity)) 0).const_mul ω).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω.le
    have hrew : Pm m = fun t ↦
        ω * (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * t)) * Real.sin (ω * t)) -
          ω * (Real.exp (-(((2 * m + 2 : ℕ) : ℝ) * t)) * Real.sin (ω * t)) := by
      ext t; dsimp only [Pm]; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_sin_Ioi (by positivity) ω,
      integral_exp_neg_mul_sin_Ioi (by positivity) ω]
    ring
  -- Step 3: Identify ∑' m, ∫ Pm m with -∑' n, (-1)^(n+1) * ω^2 / (ω^2 + (n+1)^2) via G_T(ω^2, 2, π)
  have hc_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
  have hg_pi := (hasSum_and_tendsto_greenPeriodic_of_one_lt hc_pos one_lt_two Real.pi).2.2
  have hg_val := (greenPeriodic_two_pi hc_pos).2.1
  rw [Real.sqrt_sq hω.le] at hg_val
  let an : ℕ → ℝ := fun n ↦
    Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi) / (ω ^ 2 + ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))
  have han_sum : Summable an := by
    refine Summable.of_norm_bounded (summable_inv_add_rpow_succ hc_pos one_lt_two) fun n ↦ ?_
    dsimp only [an]
    have hden_pos : 0 < ω ^ 2 + ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
  have hev_sum : Summable fun m : ℕ ↦ an (2 * m) :=
    han_sum.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hod_sum : Summable fun m : ℕ ↦ an (2 * m + 1) :=
    han_sum.comp_injective fun _ _ h ↦ by omega
  have hpair_eq : ∀ m : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), Pm m t) = -(ω ^ 2 * (an (2 * m) + an (2 * m + 1))) := by
    intro m
    rw [hPm_eval m]
    dsimp only [an]
    have hc1 : Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      have h : (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = (m : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [h, add_comm, Real.cos_periodic.nat_mul m Real.pi, Real.cos_pi]
    have hc2 : Real.cos (((2 * m + 1 + 1 : ℕ) : ℝ) * Real.pi) = 1 := by
      have h : (((2 * m + 1 + 1 : ℕ) : ℝ) * Real.pi) = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) + 0 := by
        push_cast; ring
      rw [h, add_comm, Real.cos_periodic.nat_mul (m + 1) 0, Real.cos_zero]
    rw [hc1, hc2, Real.rpow_two, Real.rpow_two]
    have halign : ((2 * m + 1 + 1 : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := rfl
    rw [halign]
    ring
  have hsin_val : (∫ t in Set.Ioi (0 : ℝ), ω * Real.sin (ω * t) / (1 + Real.exp t)) =
      -(ω ^ 2 * ∑' n : ℕ, an n) := by
    have hint_eq := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt_sum
    rw [← hint_eq, ← htsum_int.tsum_eq]
    simp_rw [hpair_eq]
    rw [tsum_neg, tsum_mul_left, hev_sum.tsum_add hod_sum, tsum_even_add_odd hev_sum hod_sum]
  rw [integral_add hint_cos hint_sin] at hibp
  have htsum_an : ∑' n : ℕ, an n =
      Real.pi * Real.csch (Real.pi * ω) / (2 * ω) - 1 / (2 * ω ^ 2) := by
    have heq : (1 / (2 * Real.pi)) * (1 / ω ^ 2 + 2 * ∑' n : ℕ, an n) =
        Real.csch (ω * Real.pi) / (2 * ω) := by
      rw [← hg_val, hg_pi]
    rw [mul_comm Real.pi ω]
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp [Real.pi_ne_zero, hω_ne] at heq ⊢
    linarith
  rw [hsin_val, htsum_an] at hibp
  have hω_ne : ω ≠ 0 := hω.ne'
  have hrel : ω ^ 2 * (Real.pi * Real.csch (Real.pi * ω) / (2 * ω) - 1 / (2 * ω ^ 2)) =
      (Real.pi / 2) * ω * Real.csch (Real.pi * ω) - 1 / 2 := by
    field_simp [hω_ne]
  linarith

end Papers.arxiv_2101_02269
