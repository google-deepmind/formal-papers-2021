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

public import Papers.arxiv_2101_02269.Defs

import PaperLib.Analysis.Sobolev.CirclePolyaSzego
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_02269.AppendixA

/-!
# Appendix B (Base): Exact Closed Form, ODE, and Endpoint Formulas at $\alpha = 4$

Formalizes the foundational closed-form and differential-equation results of Appendix B
(`GreenFunction.tex` L786–850) of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the
fractional KdV equation on the periodic domain via Mittag-Leffler's function*
(`arXiv:2101.02269v2`), under standard Lean axioms:

- `alphaFourScale` $a = (c / 4)^{1/4}$, `greenAlphaFourProfile` $g_a(x)$,
  `greenAlphaFourClosedForm`, and `cosh_sub_cos_pos`;
- `greenPeriodic_four_eq_closedForm` (Eq. B.5 `\label{G4exact}`), proved via an exact fourth-order
  Wronskian Fourier integral and pointwise Fourier inversion;
- `hasDerivAt_greenPeriodic_four_Ioo` (Eq. B.4 `\label{G4exact-der}`), boundary conditions and
  fourth-order ODE `greenPeriodic_four_ode_and_bc` (Eqs. B.1–B.2), and endpoint values
  `greenPeriodic_four_zero_and_pi` (Eqs. B.6–B.7);
- `not_eq_B6_B7_as_printed`: disproof of the printed intermediate $n^2$-denominator series in both
  Eq. (B.6) at $x = 0$ and Eq. (B.7) at $x = \pi$ for $a = 1$ ($c = 4$).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

local instance instFactTwoPiPosAppendixBBase : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### Closed-Form Representation of $G_{\mathbb{T}}(c, 4, x)$ (`GreenFunction.tex` Eq. B.5) -/

/-- Fourth-order wave-speed scale parameter $a = (c / 4)^{1/4}$ satisfying $c = 4 a^4$ for $c > 0$
(`GreenFunction.tex` p. 1528). -/
def alphaFourScale (c : ℝ) : ℝ :=
  (c / 4) ^ ((1 : ℝ) / 4)

/-- Unfolding formula for `alphaFourScale`. -/
theorem alphaFourScale_def (c : ℝ) :
    alphaFourScale c = (c / 4) ^ ((1 : ℝ) / 4) :=
  (rfl)

/-- For $c > 0$, $a = (c / 4)^{1/4} > 0$ and $4 a^4 = c$. -/
theorem alphaFourScale_pos_and_pow {c : ℝ} (hc : 0 < c) :
    0 < alphaFourScale c ∧ 4 * (alphaFourScale c) ^ 4 = c := by
  have hc4 : 0 < c / 4 := by positivity
  refine ⟨Real.rpow_pos_of_pos hc4 _, ?_⟩
  rw [alphaFourScale_def, ← Real.rpow_natCast ((c / 4) ^ ((1 : ℝ) / 4)) 4,
    ← Real.rpow_mul hc4.le]
  norm_num
  ring

/-- Profile numerator $g_a(u)$ of the periodic Green's function at $\alpha = 4$ on $[0, \pi]$:
$$g_a(u) = \sinh(au)\cos(a(2\pi - u)) + \cosh(au)\sin(a(2\pi - u))
  + \sin(au)\cosh(a(2\pi - u)) + \cos(au)\sinh(a(2\pi - u))$$
(`GreenFunction.tex` Eq. B.5). -/
def greenAlphaFourProfile (a u : ℝ) : ℝ :=
  Real.sinh (a * u) * Real.cos (a * (2 * Real.pi - u)) +
    Real.cosh (a * u) * Real.sin (a * (2 * Real.pi - u)) +
    Real.sin (a * u) * Real.cosh (a * (2 * Real.pi - u)) +
    Real.cos (a * u) * Real.sinh (a * (2 * Real.pi - u))

/-- Unfolding formula for `greenAlphaFourProfile`. -/
theorem greenAlphaFourProfile_def (a u : ℝ) :
    greenAlphaFourProfile a u =
      Real.sinh (a * u) * Real.cos (a * (2 * Real.pi - u)) +
        Real.cosh (a * u) * Real.sin (a * (2 * Real.pi - u)) +
        Real.sin (a * u) * Real.cosh (a * (2 * Real.pi - u)) +
        Real.cos (a * u) * Real.sinh (a * (2 * Real.pi - u)) :=
  (rfl)

/-- Even $2\pi$-periodic closed-form expression for $G_{\mathbb{T}}(c, 4, x)$ on all of
$\mathbb{R}$ (`GreenFunction.tex` Eq. B.5). -/
def greenAlphaFourClosedForm (c x : ℝ) : ℝ :=
  let a := alphaFourScale c
  greenAlphaFourProfile a (Real.arccos (Real.cos x)) /
    (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)))

/-- Unfolding formula for `greenAlphaFourClosedForm`. -/
theorem greenAlphaFourClosedForm_def (c x : ℝ) :
    greenAlphaFourClosedForm c x =
      greenAlphaFourProfile (alphaFourScale c) (Real.arccos (Real.cos x)) /
        (8 * (alphaFourScale c) ^ 3 *
          (Real.cosh (2 * Real.pi * alphaFourScale c) -
            Real.cos (2 * Real.pi * alphaFourScale c))) :=
  (rfl)

/-- Strict positivity $\cosh u - \cos u > 0$ for all $u \neq 0$. -/
theorem cosh_sub_cos_pos {u : ℝ} (hu : u ≠ 0) :
    0 < Real.cosh u - Real.cos u := by
  have h1 : 1 < Real.cosh u := by
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hexp_ne : Real.exp u ≠ 1 := by
      intro h
      exact hu (Real.exp_injective (by rwa [Real.exp_zero]))
    have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne)
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdiv : (Real.exp u + Real.exp (-u)) / 2 - 1 =
        (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
      field_simp [hexp_pos.ne']
      linarith
    linarith [div_pos hsq (mul_pos two_pos hexp_pos)]
  linarith [Real.cos_le_one u]

private lemma greenAlphaFourClosedForm_continuous (c : ℝ) :
    Continuous (greenAlphaFourClosedForm c) := by
  unfold greenAlphaFourClosedForm greenAlphaFourProfile
  fun_prop

private lemma greenAlphaFourClosedForm_periodic (c : ℝ) :
    Function.Periodic (greenAlphaFourClosedForm c) (2 * Real.pi) := by
  intro x
  simp only [greenAlphaFourClosedForm, Real.cos_add_two_pi]

private lemma greenAlphaFourClosedForm_even (c x : ℝ) :
    greenAlphaFourClosedForm c (-x) = greenAlphaFourClosedForm c x := by
  simp only [greenAlphaFourClosedForm, Real.cos_neg]

/-! #### Exact Derivatives and Fourth-Order Wronskian Fourier Integral -/

private def profileD1 (a u : ℝ) : ℝ :=
  2 * a * (Real.sinh (a * u) * Real.sin (a * (2 * Real.pi - u)) -
    Real.sin (a * u) * Real.sinh (a * (2 * Real.pi - u)))

private def profileD2 (a u : ℝ) : ℝ :=
  2 * a ^ 2 *
    (Real.cosh (a * u) * Real.sin (a * (2 * Real.pi - u)) -
      Real.sinh (a * u) * Real.cos (a * (2 * Real.pi - u)) -
      Real.cos (a * u) * Real.sinh (a * (2 * Real.pi - u)) +
      Real.sin (a * u) * Real.cosh (a * (2 * Real.pi - u)))

private def profileD3 (a u : ℝ) : ℝ :=
  4 * a ^ 3 *
    (Real.cos (a * u) * Real.cosh (a * (2 * Real.pi - u)) -
      Real.cosh (a * u) * Real.cos (a * (2 * Real.pi - u)))

private lemma hasDerivAt_greenAlphaFourProfile (a u : ℝ) :
    HasDerivAt (greenAlphaFourProfile a) (profileD1 a u) u ∧
    HasDerivAt (profileD1 a) (profileD2 a u) u ∧
    HasDerivAt (profileD2 a) (profileD3 a u) u ∧
    HasDerivAt (profileD3 a) (-4 * a ^ 4 * greenAlphaFourProfile a u) u := by
  have hu1 : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
    simpa using (hasDerivAt_id u).const_mul a
  have hu2 : HasDerivAt (fun t : ℝ ↦ a * (2 * Real.pi - t)) (-a) u := by
    simpa using ((hasDerivAt_const u (2 * Real.pi)).sub (hasDerivAt_id u)).const_mul a
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold greenAlphaFourProfile profileD1
    refine ((((hu1.sinh.mul hu2.cos).add (hu1.cosh.mul hu2.sin)).add
      (hu1.sin.mul hu2.cosh)).add (hu1.cos.mul hu2.sinh)).congr_deriv ?_
    ring
  · unfold profileD1 profileD2
    refine (((hu1.sinh.mul hu2.sin).sub (hu1.sin.mul hu2.sinh)).const_mul (2 * a)).congr_deriv ?_
    ring
  · unfold profileD2 profileD3
    refine (((((hu1.cosh.mul hu2.sin).sub (hu1.sinh.mul hu2.cos)).sub
      (hu1.cos.mul hu2.sinh)).add (hu1.sin.mul hu2.cosh)).const_mul (2 * a ^ 2)).congr_deriv ?_
    ring
  · unfold profileD3 greenAlphaFourProfile
    refine (((hu1.cos.mul hu2.cosh).sub (hu1.cosh.mul hu2.cos)).const_mul
      (4 * a ^ 3)).congr_deriv ?_
    ring

private lemma integral_greenAlphaFourProfile_mul_cos {a : ℝ} (ha : 0 < a) (n : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, greenAlphaFourProfile a x * Real.cos ((n : ℝ) * x)) =
      4 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) /
        (4 * a ^ 4 + (n : ℝ) ^ 4) := by
  have hden : 4 * a ^ 4 + (n : ℝ) ^ 4 ≠ 0 := by positivity
  let W : ℝ → ℝ := fun x ↦
    (-profileD3 a x * Real.cos ((n : ℝ) * x) -
      (n : ℝ) * profileD2 a x * Real.sin ((n : ℝ) * x) +
      (n : ℝ) ^ 2 * profileD1 a x * Real.cos ((n : ℝ) * x) +
      (n : ℝ) ^ 3 * greenAlphaFourProfile a x * Real.sin ((n : ℝ) * x)) /
      (4 * a ^ 4 + (n : ℝ) ^ 4)
  have hW : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt W (greenAlphaFourProfile a x * Real.cos ((n : ℝ) * x)) x := by
    intro x _
    obtain ⟨hd0, hd1, hd2, hd3⟩ := hasDerivAt_greenAlphaFourProfile a x
    have hnx : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have hnum := (((((hd3.neg.mul hnx.cos).sub
      ((hd2.const_mul (n : ℝ)).mul hnx.sin)).add
      ((hd1.const_mul ((n : ℝ) ^ 2)).mul hnx.cos)).add
      ((hd0.const_mul ((n : ℝ) ^ 3)).mul hnx.sin))).div_const (4 * a ^ 4 + (n : ℝ) ^ 4)
    refine hnum.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [hden]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW
    ((by unfold greenAlphaFourProfile; fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
  dsimp only [W, profileD1, profileD3]
  have h2pi_sub_pi : a * (2 * Real.pi - Real.pi) = a * Real.pi := by ring
  have h2pi_sub_0 : a * (2 * Real.pi - 0) = 2 * Real.pi * a := by ring
  rw [h2pi_sub_pi, h2pi_sub_0]
  simp only [Real.sin_int_mul_pi, mul_zero, Real.sinh_zero, Real.sin_zero, Real.cos_zero,
    Real.cosh_zero, sub_self, zero_mul, add_zero, one_mul, sub_zero]
  ring

private lemma fourier_two_pi_coe_four (n : ℤ) (x : ℝ) :
    @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourierCoeff_greenAlphaFourClosedForm {c : ℝ} (hc : 0 < c) (n : ℤ) :
    fourierCoeff (MeasureTheory.periodicLiftComplex
      (greenAlphaFourClosedForm_continuous c) (greenAlphaFourClosedForm_periodic c)) n =
      (((2 * Real.pi * (c + (n : ℝ) ^ 4))⁻¹ : ℝ) : ℂ) := by
  set G := MeasureTheory.periodicLiftComplex
    (greenAlphaFourClosedForm_continuous c) (greenAlphaFourClosedForm_periodic c)
  rw [fourierCoeff_eq_intervalIntegral G n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hint_eq : (∫ x in (-Real.pi)..Real.pi,
      @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
        G (x : AddCircle (2 * Real.pi))) =
      (((∫ x in (-Real.pi)..Real.pi,
          greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((∫ x in (-Real.pi)..Real.pi,
          greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
    have hcongr : ∀ x : ℝ,
        @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
          G (x : AddCircle (2 * Real.pi)) =
        (((greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
      intro x
      rw [MeasureTheory.periodicLiftComplex_coe, fourier_two_pi_coe_four (-n) x, smul_eq_mul]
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
        ((greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((greenAlphaFourClosedForm_continuous c).mul (by fun_prop))
    have hcont2 : Continuous fun x : ℝ ↦
        Complex.I * ((greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) :=
      continuous_const.mul
        (Complex.continuous_ofReal.comp ((greenAlphaFourClosedForm_continuous c).mul (by fun_prop)))
    rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hsin0 : (∫ x in (-Real.pi)..Real.pi,
      greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x)) = 0 := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x))
      (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at h1
    have hodd : ∀ x : ℝ,
        greenAlphaFourClosedForm c (-x) * Real.sin ((n : ℝ) * (-x)) =
          -(greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x)) := by
      intro x
      rw [greenAlphaFourClosedForm_even, mul_neg, Real.sin_neg, mul_neg]
    have h2 : (∫ x in (-Real.pi)..Real.pi,
        greenAlphaFourClosedForm c (-x) * Real.sin ((n : ℝ) * (-x))) =
        -(∫ x in (-Real.pi)..Real.pi,
          greenAlphaFourClosedForm c x * Real.sin ((n : ℝ) * x)) := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    linarith
  have hcos_val : (∫ x in (-Real.pi)..Real.pi,
      greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x)) = (c + (n : ℝ) ^ 4)⁻¹ := by
    have hcont_rc : Continuous fun x : ℝ ↦
        greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x) :=
      (greenAlphaFourClosedForm_continuous c).mul (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont_rc.intervalIntegrable (-Real.pi) 0)
      (hcont_rc.intervalIntegrable 0 Real.pi)]
    have hleft : (∫ x in (-Real.pi)..0,
        greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x)) =
        ∫ x in (0 : ℝ)..Real.pi, greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x))
        (a := 0) (b := Real.pi)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [greenAlphaFourClosedForm_even, mul_neg, Real.cos_neg]
    rw [hleft, ← two_mul]
    obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc
    set a := alphaFourScale c
    have hcc : Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a) ≠ 0 :=
      (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne').ne'
    have hcongr0 : (∫ x in (0 : ℝ)..Real.pi,
        greenAlphaFourClosedForm c x * Real.cos ((n : ℝ) * x)) =
        (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)))⁻¹ *
          ∫ x in (0 : ℝ)..Real.pi,
            greenAlphaFourProfile a x * Real.cos ((n : ℝ) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [greenAlphaFourClosedForm_def, Real.arccos_cos hx.1 hx.2]
      ring
    rw [hcongr0, integral_greenAlphaFourProfile_mul_cos ha_pos n, ha_pow]
    set K := Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)
    have hc_den : c + (n : ℝ) ^ 4 ≠ 0 := by positivity
    field_simp [ha_pos.ne', hcc, hc_den]
    norm_num
  rw [hint_eq, hsin0, hcos_val, Complex.real_smul]
  push_cast
  simp only [mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- **Exact closed form of $G_{\mathbb{T}}(c, 4, x)$ on $\mathbb{R}$ and on $[0, \pi]$**
(`GreenFunction.tex` Eq. B.5 `\label{G4exact}`): for every $c > 0$, `greenPeriodic c 4` equals
`greenAlphaFourClosedForm c` everywhere on $\mathbb{R}$, and on $[0, \pi]$
$$G_{\mathbb{T}}(c, 4, x) = \frac{g_a(x)}{8 a^3 (\cosh(2\pi a) - \cos(2\pi a))},
  \qquad a = (c / 4)^{1/4}.$$ -/
theorem greenPeriodic_four_eq_closedForm {c : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, greenPeriodic c 4 x = greenAlphaFourClosedForm c x) ∧
    (∀ x ∈ Set.Icc 0 Real.pi,
      greenPeriodic c 4 x =
        greenAlphaFourProfile (alphaFourScale c) x /
          (8 * (alphaFourScale c) ^ 3 *
            (Real.cosh (2 * Real.pi * alphaFourScale c) -
              Real.cos (2 * Real.pi * alphaFourScale c)))) := by
  have hall : ∀ x : ℝ, greenPeriodic c 4 x = greenAlphaFourClosedForm c x := by
    intro x
    set K := MeasureTheory.periodicLiftComplex
      (greenAlphaFourClosedForm_continuous c) (greenAlphaFourClosedForm_periodic c)
    have hsum_coeff : Summable (fourierCoeff K) := by
      refine Summable.of_norm ?_
      have h1 : Summable fun n : ℤ ↦ ‖Real.cos ((n : ℝ) * 0) / (c + |(n : ℝ)| ^ (4 : ℝ))‖ :=
        (summable_greenTerm_int hc (by norm_num : (1 : ℝ) < 4) 0).norm
      refine (h1.mul_left (2 * Real.pi)⁻¹).congr fun n ↦ ?_
      have hn4 : |(n : ℝ)| ^ (4 : ℝ) = (n : ℝ) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc |(n : ℝ)| ^ 4 = (|(n : ℝ)| ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 4 := by rw [sq_abs]; ring
      rw [fourierCoeff_greenAlphaFourClosedForm hc n, mul_zero, Real.cos_zero, hn4,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      field_simp [Real.pi_ne_zero]
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff
      (x : AddCircle (2 * Real.pi))
    have hre := Complex.reCLM.hasSum hpt
    have hsum_cos : HasSum
        (fun n : ℤ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 4))⁻¹ * Real.cos ((n : ℝ) * x))
        (greenAlphaFourClosedForm c x) := by
      refine (hre.congr_fun fun n ↦ ?_).trans_eq ?_
      · symm
        change (fourierCoeff K n * @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi))).re = _
        rw [fourierCoeff_greenAlphaFourClosedForm hc n, fourier_two_pi_coe_four n x]
        have hexp_re :
            (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).re = Real.cos ((n : ℝ) * x) := by
          have harg : Complex.I * (n : ℂ) * (x : ℂ) = ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]
      · simp [K]
    rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc (by norm_num : (1 : ℝ) < 4) x).2.1,
      ← hsum_cos.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hn4 : |(n : ℝ)| ^ (4 : ℝ) = (n : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc |(n : ℝ)| ^ 4 = (|(n : ℝ)| ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 4 := by rw [sq_abs]; ring
    rw [hn4]
    have hc_den : c + (n : ℝ) ^ 4 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hc_den]
  refine ⟨hall, fun x hx ↦ ?_⟩
  rw [hall x, greenAlphaFourClosedForm_def, Real.arccos_cos hx.1 hx.2]

/-- **Exact derivative of $G_{\mathbb{T}}(c, 4, x)$ on $(0, \pi)$** (`GreenFunction.tex` Eq. B.4
`\label{G4exact-der}`):
$$G_{\mathbb{T}}'(c, 4, x) = \frac{\sinh(ax)\sin(a(2\pi - x)) - \sin(ax)\sinh(a(2\pi - x))}{
  4 a^2 (\cosh(2\pi a) - \cos(2\pi a))}.$$ -/
theorem hasDerivAt_greenPeriodic_four_Ioo {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (greenPeriodic c 4)
      ((Real.sinh (alphaFourScale c * x) * Real.sin (alphaFourScale c * (2 * Real.pi - x)) -
        Real.sin (alphaFourScale c * x) * Real.sinh (alphaFourScale c * (2 * Real.pi - x))) /
        (4 * (alphaFourScale c) ^ 2 *
          (Real.cosh (2 * Real.pi * alphaFourScale c) -
            Real.cos (2 * Real.pi * alphaFourScale c)))) x := by
  obtain ⟨ha_pos, _⟩ := alphaFourScale_pos_and_pow hc
  set a := alphaFourScale c
  have hden : 8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) ≠ 0 :=
    mul_ne_zero (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne').ne'
  have hloc : greenPeriodic c 4 =ᶠ[𝓝 x] fun y : ℝ ↦
      greenAlphaFourProfile a y /
        (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (greenPeriodic_four_eq_closedForm hc).2 y ⟨hy.1.le, hy.2.le⟩
  have hd := ((hasDerivAt_greenAlphaFourProfile a x).1.div_const
    (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)))).congr_of_eventuallyEq
    hloc
  refine hd.congr_deriv ?_
  dsimp only [profileD1]
  have hcc : Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a) ≠ 0 :=
    (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne').ne'
  field_simp [ha_pos.ne', hcc]
  ring

/-- **Fourth-order ODE and boundary conditions on $(0, \pi)$** (`GreenFunction.tex` Eqs. B.1–B.2):
the smooth profile representing $G_{\mathbb{T}}(c, 4, \cdot)$ on $[0, \pi]$ satisfies
$F''''(x) + c F(x) = 0$ everywhere with $F'(0) = 0$, $F'(\pi) = 0$, $F'''(\pi) = 0$, and
$F'''(0) = 1 / 2$ (hence the third-derivative jump $F'''(0^+) - (-F'''(0^+)) = 1$). -/
theorem greenPeriodic_four_ode_and_bc {c : ℝ} (hc : 0 < c) :
    let a := alphaFourScale c
    let D := 8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))
    let F : ℝ → ℝ := fun x ↦ greenAlphaFourProfile a x / D
    (∀ x ∈ Set.Icc 0 Real.pi, greenPeriodic c 4 x = F x) ∧
    (∀ x : ℝ, iteratedDeriv 4 F x + c * F x = 0) ∧
    deriv F 0 = 0 ∧ deriv F Real.pi = 0 ∧
    iteratedDeriv 3 F Real.pi = 0 ∧ iteratedDeriv 3 F 0 = 1 / 2 := by
  obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc
  dsimp only
  set a := alphaFourScale c
  set K := Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)
  set D := 8 * a ^ 3 * K
  have hcc_pos : 0 < K :=
    cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne'
  let F : ℝ → ℝ := fun x ↦ greenAlphaFourProfile a x / D
  have hd1 : deriv F = fun x ↦ profileD1 a x / D :=
    funext fun x ↦ ((hasDerivAt_greenAlphaFourProfile a x).1.div_const D).deriv
  have hd2 : deriv (deriv F) = fun x ↦ profileD2 a x / D := by
    rw [hd1]; exact funext fun x ↦ ((hasDerivAt_greenAlphaFourProfile a x).2.1.div_const D).deriv
  have hd3 : iteratedDeriv 3 F = fun x ↦ profileD3 a x / D := by
    ext x
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd2]
    exact ((hasDerivAt_greenAlphaFourProfile a x).2.2.1.div_const D).deriv
  have hd4 : iteratedDeriv 4 F = fun x ↦ (-4 * a ^ 4 * greenAlphaFourProfile a x) / D := by
    ext x
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3]
    exact ((hasDerivAt_greenAlphaFourProfile a x).2.2.2.div_const D).deriv
  refine ⟨(greenPeriodic_four_eq_closedForm hc).2, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [congrFun hd4 x, ← ha_pow]; ring
  · rw [congrFun hd1 0]; dsimp only [profileD1]
    simp [Real.sinh_zero, Real.sin_zero]
  · rw [congrFun hd1 Real.pi]; dsimp only [profileD1]
    rw [show a * (2 * Real.pi - Real.pi) = a * Real.pi by ring]; ring
  · rw [congrFun hd3 Real.pi]; dsimp only [profileD3]
    rw [show a * (2 * Real.pi - Real.pi) = a * Real.pi by ring]; ring
  · rw [congrFun hd3 0]; dsimp only [profileD3, D]
    rw [mul_zero, Real.cos_zero, Real.cosh_zero, one_mul, one_mul,
      show a * (2 * Real.pi - 0) = 2 * Real.pi * a by ring]
    change 4 * a ^ 3 * K / (8 * a ^ 3 * K) = 1 / 2
    field_simp [ha_pos.ne', hcc_pos.ne']
    ring

/-- **Endpoint values $G_{\mathbb{T}}(c, 4, 0)$ and $G_{\mathbb{T}}(c, 4, \pi)$**
(`GreenFunction.tex` Eqs. B.6–B.7, noting the typographical exponent `n^2` for `n^4` in the
intermediate series display):
$$G_{\mathbb{T}}(c, 4, 0)
  = \frac{\sinh(2\pi a) + \sin(2\pi a)}{8 a^3 (\cosh(2\pi a) - \cos(2\pi a))},$$
$$G_{\mathbb{T}}(c, 4, \pi) = \frac{\sinh(\pi a)\cos(\pi a) + \sin(\pi a)\cosh(\pi a)}{
    4 a^3 (\cosh(2\pi a) - \cos(2\pi a))}.$$ -/
theorem greenPeriodic_four_zero_and_pi {c : ℝ} (hc : 0 < c) :
    let a := alphaFourScale c
    greenPeriodic c 4 0 =
      (Real.sinh (2 * Real.pi * a) + Real.sin (2 * Real.pi * a)) /
        (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) ∧
    greenPeriodic c 4 Real.pi =
      (Real.sinh (Real.pi * a) * Real.cos (Real.pi * a) +
        Real.sin (Real.pi * a) * Real.cosh (Real.pi * a)) /
        (4 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) := by
  obtain ⟨ha_pos, _⟩ := alphaFourScale_pos_and_pow hc
  dsimp only
  set a := alphaFourScale c
  set K := Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)
  have hcc : K ≠ 0 :=
    (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne').ne'
  refine ⟨?_, ?_⟩
  · rw [(greenPeriodic_four_eq_closedForm hc).2 0 ⟨le_rfl, Real.pi_pos.le⟩,
      greenAlphaFourProfile_def]
    rw [mul_zero, Real.sinh_zero, Real.cosh_zero, Real.sin_zero, Real.cos_zero,
      show a * (2 * Real.pi - 0) = 2 * Real.pi * a by ring]
    ring
  · rw [(greenPeriodic_four_eq_closedForm hc).2 Real.pi ⟨Real.pi_pos.le, le_rfl⟩,
      greenAlphaFourProfile_def]
    rw [show alphaFourScale c = a from rfl]
    change _ / (8 * a ^ 3 * K) = _ / (4 * a ^ 3 * K)
    rw [show a * (2 * Real.pi - Real.pi) = Real.pi * a by ring, mul_comm a Real.pi]
    field_simp [ha_pos.ne', hcc]
    ring

/-- **Printed formula discrepancy in Eqs. (B.6)–(B.7) (`GreenFunction.tex` L843, 847)**:
the intermediate Fourier series displays write `4 * a^4 + n^2` instead of `4 * a^4 + n^4`
(Eq. 1.4 at $\alpha = 4$); at $a = 1$ ($c = 4$), the printed $n^2$-series strictly exceeds
$G_{\mathbb{T}}(4, 4, 0)$ at $x = 0$ and is strictly positive at $x = \pi$ whereas
$G_{\mathbb{T}}(4, 4, \pi) < 0$. -/
theorem not_eq_B6_B7_as_printed :
    greenPeriodic (4 * (1 : ℝ) ^ 4) 4 0 ≠
      (1 / (2 * Real.pi)) * ∑' n : ℤ, 1 / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) ∧
    greenPeriodic (4 * (1 : ℝ) ^ 4) 4 Real.pi ≠
      (1 / (2 * Real.pi)) * ∑' n : ℤ, (-1 : ℝ) ^ n / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) := by
  have h4 : (4 : ℝ) * (1 : ℝ) ^ 4 = 4 := by norm_num
  have hsc : alphaFourScale 4 = 1 := by rw [alphaFourScale_def]; norm_num
  refine ⟨?_, ?_⟩
  · have hG0 : greenPeriodic (4 * (1 : ℝ) ^ 4) 4 0 < 1 / 7 := by
      rw [h4, (greenPeriodic_four_zero_and_pi (by norm_num : (0 : ℝ) < 4)).1, hsc]
      simp only [mul_one, one_pow, Real.sin_two_pi, add_zero, Real.cos_two_pi]
      have hexp : (16 : ℝ) < Real.exp (2 * Real.pi) := by
        have h1 : (4 : ℝ) < Real.exp Real.pi := by
          linarith [Real.pi_gt_three, Real.add_one_le_exp Real.pi]
        rw [two_mul, Real.exp_add, ← sq]; nlinarith
      have hch : 8 < Real.cosh (2 * Real.pi) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi))]
      have hsh : Real.sinh (2 * Real.pi) < Real.cosh (2 * Real.pi) := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi))]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hf : Summable fun n : ℤ ↦ 1 / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) := by
      refine (summable_greenTerm_int (by norm_num : (0 : ℝ) < 4)
        (by norm_num : (1 : ℝ) < 2) 0).congr fun n ↦ ?_
      rw [mul_zero, Real.cos_zero, Real.rpow_two, sq_abs]; norm_num
    have hpart : (9 : ℝ) / 10 ≤ ∑' n : ℤ, 1 / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) := by
      have hle := hf.sum_le_tsum (Finset.Icc (-2 : ℤ) 2) fun _ _ ↦ by positivity
      have hev : (∑ n ∈ Finset.Icc (-2 : ℤ) 2, 1 / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2)) = 9 / 10 := by
        have hset : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
        rw [hset]; norm_num
      linarith
    have hser : (1 : ℝ) / 7 <
        (1 / (2 * Real.pi)) * ∑' n : ℤ, 1 / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ Real.two_pi_pos]
      nlinarith [Real.pi_lt_d2]
    linarith
  · have hGpi : greenPeriodic (4 * (1 : ℝ) ^ 4) 4 Real.pi < 0 := by
      rw [h4, (greenPeriodic_four_zero_and_pi (by norm_num : (0 : ℝ) < 4)).2, hsc]
      simp only [mul_one, one_pow, Real.cos_pi, mul_neg_one, Real.sin_pi, zero_mul, add_zero]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos))
        (mul_pos (by norm_num) (cosh_sub_cos_pos Real.two_pi_pos.ne'))
    have hser_pi : 0 <
        (1 / (2 * Real.pi)) * ∑' n : ℤ, (-1 : ℝ) ^ n / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) := by
      have h2pi := (hasSum_and_tendsto_greenPeriodic_of_one_lt
        (by norm_num : (0 : ℝ) < 4) one_lt_two Real.pi).2.1
      have heq : (1 / (2 * Real.pi)) *
          ∑' n : ℤ, (-1 : ℝ) ^ n / (4 * (1 : ℝ) ^ 4 + (n : ℝ) ^ 2) =
          greenPeriodic 4 2 Real.pi := by
        rw [h2pi]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [Real.cos_int_mul_pi n, Real.rpow_two, sq_abs, h4]
      rw [heq]
      exact (greenPeriodic_two_pi (by norm_num : (0 : ℝ) < 4)).2.2
    exact ne_of_lt (hGpi.trans hser_pi)

end Papers.arxiv_2101_02269
