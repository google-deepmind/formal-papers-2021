module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2103_08356.OperatorFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burgers–KPZ Shear Interface Growth with Space-Periodic Initial Condition

Formalizes Section 5.2 and Appendix B of Berx and Indekeu (`arXiv:2103.08356v4`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Gaussian–trigonometric convolution identities for the one-dimensional heat kernel.
- The combined Burgers–KPZ nonlinear PDE $u_t - D u_{xx} + \alpha u u_x + \beta u_x^2 = 0$ with
  sinusoidal initial condition $f(x) = \sin x$, together with its zeroth, first, and second BLUES
  approximants $u^{(0)}, u^{(1)}, u^{(2)}$ and Fourier coefficients $a_0,\dots,a_4$,
  $b_0,\dots,b_4$.

## Source correspondence

- Section 5.2 (`sec:interface`, "Space-periodic initial condition"), equations `(666)`, `(672)`,
  `(722)`–`(798)` in `BLUESPDE21JulyResub.tex`.
- Appendix B (`app:fourier`, "Fourier coefficients for the space-periodic interface contour"),
  equations `(911)`–`(976)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

- In Appendix B equation `(911)`, the printed polynomial factor $(3 + \mathrm{e}^{-2Dt})$ in
  $a_0(t)$ is a typographical transposition of $(1 + 3\mathrm{e}^{-2Dt})$; the exact convolution
  integral gives $(1 + 3\mathrm{e}^{-2Dt})$, which yields $\lim_{t\to\infty} c_0(t) = 25/96 \approx
  0.2604$ at $D = \alpha = 1, \beta = -1$ in agreement with equation `(820)`.
-/

namespace Papers.arxiv_2103_08356

open Filter MeasureTheory Topology intervalIntegral

@[expose] public section

/-! ### Gaussian–trigonometric heat-kernel convolution identities -/

private lemma integral_exp_neg_div_mul_cexp {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a : ℝ) :
    ∫ z : ℝ, ((Real.exp (-z ^ 2 / (4 * D * τ)) : ℝ) : ℂ) *
      Complex.exp (((a * z : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (4 * Real.pi * D * τ) * Real.exp (-a ^ 2 * D * τ) : ℝ) : ℂ) := by
  have h4 : 0 < 4 * D * τ := by positivity
  have hpi : 0 < 4 * Real.pi * D * τ := by positivity
  let b : ℂ := ((1 / (4 * D * τ) : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  rw [show (∫ z : ℝ, ((Real.exp (-z ^ 2 / (4 * D * τ)) : ℝ) : ℂ) *
        Complex.exp (((a * z : ℝ) : ℂ) * Complex.I)) =
      ∫ z : ℝ, Complex.exp (Complex.I * (a : ℂ) * (z : ℂ)) * Complex.exp (-b * (z : ℂ) ^ 2) by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [b]; rw [mul_comm, Complex.ofReal_exp]; congr 1 <;> [congr 1; congr 1] <;>
        [push_cast; push_cast] <;> ring,
    fourierIntegral_gaussian hb (a : ℂ),
    show ((Real.pi : ℂ) / b) = ((4 * Real.pi * D * τ : ℝ) : ℂ) by
      simp only [b]; push_cast; field_simp,
    show (((4 * Real.pi * D * τ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        ((Real.sqrt (4 * Real.pi * D * τ) : ℝ) : ℂ) by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (le_of_lt hpi), ← Real.sqrt_eq_rpow],
    show -(a : ℂ) ^ 2 / (4 * b) = ((-a ^ 2 * D * τ : ℝ) : ℂ) by
      simp only [b]; push_cast; field_simp,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma integrable_exp_neg_div_mul_cexp {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a : ℝ) :
    Integrable (fun z : ℝ ↦ ((Real.exp (-z ^ 2 / (4 * D * τ)) : ℝ) : ℂ) *
      Complex.exp (((a * z : ℝ) : ℂ) * Complex.I)) := by
  have h4 : 0 < 4 * D * τ := by positivity
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * D * τ))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_of_eq (by ring_nf)

private lemma integrable_exp_neg_div_mul_trig {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_le : ∀ z, |g z| ≤ 1) :
    Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * D * τ)) * g z) := by
  have h4 : 0 < 4 * D * τ := by positivity
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * D * τ))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-z ^ 2 / (4 * D * τ)) * |g z|
      ≤ Real.exp (-z ^ 2 / (4 * D * τ)) * 1 :=
        mul_le_mul_of_nonneg_left (hg_le z) (Real.exp_nonneg _)
    _ = Real.exp (-(1 / (4 * D * τ)) * z ^ 2) := by ring_nf

private lemma integral_exp_neg_div_mul_cos {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a : ℝ) :
    ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) =
      Real.sqrt (4 * Real.pi * D * τ) * Real.exp (-a ^ 2 * D * τ) := by
  have h : Complex.reCLM (∫ z : ℝ, ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
      ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I) =
      Real.sqrt (4 * Real.pi * D * τ) * Real.exp (-a ^ 2 * D * τ) := by
    have heq : (fun z : ℝ ↦ ((Real.exp (-z ^ 2 / (4 * D * τ)) : ℝ) : ℂ) *
        Complex.exp (((a * z : ℝ) : ℂ) * Complex.I)) =
        fun z : ℝ ↦ ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
          ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I := by
      ext z; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
    rw [← heq]
    exact congrArg Complex.re (integral_exp_neg_div_mul_cexp hD hτ a)
  have hint : Integrable (fun z : ℝ ↦
      ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
        ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I) := by
    convert integrable_exp_neg_div_mul_cexp hD hτ a using 1
    ext z; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [← Complex.reCLM.integral_comp_comm hint] at h
  refine Eq.trans ?_ h
  congr 1; ext z
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma integral_exp_neg_div_mul_sin {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a : ℝ) :
    ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) = 0 := by
  have h : Complex.imCLM (∫ z : ℝ, ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
      ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I) = 0 := by
    have heq : (fun z : ℝ ↦ ((Real.exp (-z ^ 2 / (4 * D * τ)) : ℝ) : ℂ) *
        Complex.exp (((a * z : ℝ) : ℂ) * Complex.I)) =
        fun z : ℝ ↦ ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
          ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I := by
      ext z; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
    rw [← heq]
    exact congrArg Complex.im (integral_exp_neg_div_mul_cexp hD hτ a)
  have hint : Integrable (fun z : ℝ ↦
      ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z) : ℝ) : ℂ) +
        ((Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z) : ℝ) : ℂ) * Complex.I) := by
    convert integrable_exp_neg_div_mul_cexp hD hτ a using 1
    ext z; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [← Complex.imCLM.integral_comp_comm hint] at h
  refine Eq.trans ?_ h
  congr 1; ext z
  simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Spatial convolution of the one-dimensional heat kernel with $\cos(a y)$ for $D > 0$ and
$\tau > 0$. -/
theorem integral_heatKernel1D_mul_cos {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a x : ℝ) :
    ∫ y : ℝ, heatKernel1D D (x - y) τ * Real.cos (a * y) =
      Real.exp (-a ^ 2 * D * τ) * Real.cos (a * x) := by
  have hpi : 0 < 4 * Real.pi * D * τ := by positivity
  have hsq_ne : Real.sqrt (4 * Real.pi * D * τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hshift : (∫ y : ℝ, heatKernel1D D (x - y) τ * Real.cos (a * y)) =
      ∫ z : ℝ, heatKernel1D D z τ * Real.cos (a * (x + z)) := by
    rw [← integral_add_left_eq_self (fun y : ℝ ↦ heatKernel1D D (x - y) τ * Real.cos (a * y)) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [heatKernel1D_apply]; ring_nf
  rw [hshift]
  have hsplit : (∫ z : ℝ, heatKernel1D D z τ * Real.cos (a * (x + z))) =
      (Real.cos (a * x) * (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z)) -
        Real.sin (a * x) * (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z))) /
        Real.sqrt (4 * Real.pi * D * τ) := by
    have hcos := integrable_exp_neg_div_mul_trig hD hτ (fun z ↦ Real.cos (a * z))
      (by fun_prop) fun _ ↦ Real.abs_cos_le_one _
    have hsin := integrable_exp_neg_div_mul_trig hD hτ (fun z ↦ Real.sin (a * z))
      (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (hcos.const_mul _) (hsin.const_mul _),
      ← MeasureTheory.integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [heatKernel1D_apply]
    rw [show a * (x + z) = a * x + a * z by ring, Real.cos_add]; ring
  rw [hsplit, integral_exp_neg_div_mul_cos hD hτ a, integral_exp_neg_div_mul_sin hD hτ a]
  field_simp; ring

/-- Spatial convolution of the one-dimensional heat kernel with $\sin(a y)$ for $D > 0$ and
$\tau > 0$. -/
theorem integral_heatKernel1D_mul_sin {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (a x : ℝ) :
    ∫ y : ℝ, heatKernel1D D (x - y) τ * Real.sin (a * y) =
      Real.exp (-a ^ 2 * D * τ) * Real.sin (a * x) := by
  have hpi : 0 < 4 * Real.pi * D * τ := by positivity
  have hsq_ne : Real.sqrt (4 * Real.pi * D * τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hshift : (∫ y : ℝ, heatKernel1D D (x - y) τ * Real.sin (a * y)) =
      ∫ z : ℝ, heatKernel1D D z τ * Real.sin (a * (x + z)) := by
    rw [← integral_add_left_eq_self (fun y : ℝ ↦ heatKernel1D D (x - y) τ * Real.sin (a * y)) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [heatKernel1D_apply]; ring_nf
  rw [hshift]
  have hsplit : (∫ z : ℝ, heatKernel1D D z τ * Real.sin (a * (x + z))) =
      (Real.sin (a * x) * (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.cos (a * z)) +
        Real.cos (a * x) * (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * τ)) * Real.sin (a * z))) /
        Real.sqrt (4 * Real.pi * D * τ) := by
    have hcos := integrable_exp_neg_div_mul_trig hD hτ (fun z ↦ Real.cos (a * z))
      (by fun_prop) fun _ ↦ Real.abs_cos_le_one _
    have hsin := integrable_exp_neg_div_mul_trig hD hτ (fun z ↦ Real.sin (a * z))
      (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hcos.const_mul _) (hsin.const_mul _),
      ← MeasureTheory.integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [heatKernel1D_apply]
    rw [show a * (x + z) = a * x + a * z by ring, Real.sin_add]; ring
  rw [hsplit, integral_exp_neg_div_mul_cos hD hτ a, integral_exp_neg_div_mul_sin hD hτ a]
  field_simp; ring

private lemma integrable_heatKernel1D_mul_trig {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (x : ℝ)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_le : ∀ y, |g y| ≤ 1) :
    Integrable (fun y : ℝ ↦ heatKernel1D D (x - y) τ * g y) := by
  have hpi : 0 < 4 * Real.pi * D * τ := by positivity
  have h4 : 0 < 4 * D * τ := by positivity
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * D * τ))).comp_sub_right
    x).const_mul (1 / Real.sqrt (4 * Real.pi * D * τ))).mono'
    (by simp only [heatKernel1D_apply]; fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [heatKernel1D_apply, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hpi)]
  calc Real.exp (-(x - y) ^ 2 / (4 * D * τ)) / Real.sqrt (4 * Real.pi * D * τ) * |g y|
      ≤ Real.exp (-(x - y) ^ 2 / (4 * D * τ)) / Real.sqrt (4 * Real.pi * D * τ) * 1 :=
        mul_le_mul_of_nonneg_left (hg_le y) (by positivity)
    _ = 1 / Real.sqrt (4 * Real.pi * D * τ) * Real.exp (-(1 / (4 * D * τ)) * (y - x) ^ 2) := by
        ring_nf

private noncomputable def trigPoly4 (c0 c1 s1 c2 s2 c3 s3 c4 s4 x : ℝ) : ℝ :=
  c0 + c1 * Real.cos x + s1 * Real.sin x + c2 * Real.cos (2 * x) + s2 * Real.sin (2 * x) +
    c3 * Real.cos (3 * x) + s3 * Real.sin (3 * x) + c4 * Real.cos (4 * x) + s4 * Real.sin (4 * x)

private lemma integral_heatKernel1D_mul_trigPoly4 {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (c0 c1 s1 c2 s2 c3 s3 c4 s4 x : ℝ) :
    ∫ y : ℝ, heatKernel1D D (x - y) τ * trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 y =
      trigPoly4 c0 (c1 * Real.exp (-D * τ)) (s1 * Real.exp (-D * τ))
        (c2 * Real.exp (-4 * D * τ)) (s2 * Real.exp (-4 * D * τ))
        (c3 * Real.exp (-9 * D * τ)) (s3 * Real.exp (-9 * D * τ))
        (c4 * Real.exp (-16 * D * τ)) (s4 * Real.exp (-16 * D * τ)) x := by
  have hrew : (∫ y : ℝ, heatKernel1D D (x - y) τ * trigPoly4 c0 c1 s1 c2 s2 c3 s3 c4 s4 y) =
      ∫ y : ℝ, (c0 * heatKernel1D D (x - y) τ +
        c1 * (heatKernel1D D (x - y) τ * Real.cos (1 * y)) +
        s1 * (heatKernel1D D (x - y) τ * Real.sin (1 * y)) +
        c2 * (heatKernel1D D (x - y) τ * Real.cos (2 * y)) +
        s2 * (heatKernel1D D (x - y) τ * Real.sin (2 * y)) +
        c3 * (heatKernel1D D (x - y) τ * Real.cos (3 * y)) +
        s3 * (heatKernel1D D (x - y) τ * Real.sin (3 * y)) +
        c4 * (heatKernel1D D (x - y) τ * Real.cos (4 * y)) +
        s4 * (heatKernel1D D (x - y) τ * Real.sin (4 * y))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [trigPoly4]; simp only [one_mul]; ring
  rw [hrew]
  repeat rw [MeasureTheory.integral_add]
  · simp only [MeasureTheory.integral_const_mul, integral_heatKernel1D hD hτ x,
      integral_heatKernel1D_mul_cos hD hτ _ x, integral_heatKernel1D_mul_sin hD hτ _ x]
    dsimp only [trigPoly4]; ring_nf
  all_goals
    have hintC (a : ℝ) := integrable_heatKernel1D_mul_trig hD hτ x (fun y ↦ Real.cos (a * y))
      (by fun_prop) fun _ ↦ Real.abs_cos_le_one _
    have hintS (a : ℝ) := integrable_heatKernel1D_mul_trig hD hτ x (fun y ↦ Real.sin (a * y))
      (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
    have h0 := (by simpa using hintC 0 : Integrable (fun y ↦ heatKernel1D D (x - y) τ)).const_mul c0
    have hc1 := (hintC 1).const_mul c1; have hs1 := (hintS 1).const_mul s1
    have hc2 := (hintC 2).const_mul c2; have hs2 := (hintS 2).const_mul s2
    have hc3 := (hintC 3).const_mul c3; have hs3 := (hintS 3).const_mul s3
    have hc4 := (hintC 4).const_mul c4; have hs4 := (hintS 4).const_mul s4
    first
      | exact h0 | exact hc1 | exact hs1 | exact hc2 | exact hs2
      | exact hc3 | exact hs3 | exact hc4 | exact hs4
      | exact h0.add hc1 | exact (h0.add hc1).add hs1
      | exact ((h0.add hc1).add hs1).add hc2 | exact (((h0.add hc1).add hs1).add hc2).add hs2
      | exact ((((h0.add hc1).add hs1).add hc2).add hs2).add hc3
      | exact (((((h0.add hc1).add hs1).add hc2).add hs2).add hc3).add hs3
      | exact ((((((h0.add hc1).add hs1).add hc2).add hs2).add hc3).add hs3).add hc4

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.sin (k * z)) (k * Real.cos (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun z ↦ Real.cos (k * z)) (-k * Real.sin (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)

private lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (c * s) = (Real.exp (c * t) - 1) / c := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (c * τ) / c) (Real.exp (c * s)) s := by
    intro s _; convert (hasDerivAt_exp_mul c s).div_const c using 1; field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

/-! ### Burgers–KPZ Shear PDE and Periodic BLUES Approximants $u^{(0)}, u^{(1)}$ -/

/-- Combined Burgers–KPZ nonlinear PDE operator
$\mathcal{N}_{t,x} u = u_t - D u_{xx} + \alpha u u_x + \beta u_x^2$. -/
noncomputable def burgersKpzPDE (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
    β * (deriv (fun z ↦ u z t) x) ^ 2

theorem burgersKpzPDE_def (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersKpzPDE D α β u x t = linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
      β * (deriv (fun z ↦ u z t) x) ^ 2 := rfl

@[simp] theorem burgersKpzPDE_apply (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersKpzPDE D α β u x t = linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
      β * (deriv (fun z ↦ u z t) x) ^ 2 := rfl

/-- Residual operator $\mathcal{R}_x u = -\alpha u u_x - \beta u_x^2$ splitting the Burgers–KPZ
equation around the linear heat operator $\mathcal{L}_{t,x} = \partial_t - D \partial_{xx}$. -/
noncomputable def burgersKpzResidual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -α * u x t * deriv (fun z ↦ u z t) x - β * (deriv (fun z ↦ u z t) x) ^ 2

theorem burgersKpzResidual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersKpzResidual α β u x t =
      -α * u x t * deriv (fun z ↦ u z t) x - β * (deriv (fun z ↦ u z t) x) ^ 2 := rfl

@[simp] theorem burgersKpzResidual_apply (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersKpzResidual α β u x t =
      -α * u x t * deriv (fun z ↦ u z t) x - β * (deriv (fun z ↦ u z t) x) ^ 2 := rfl

/-- Zeroth BLUES approximant $u^{(0)}(x,t) = \mathrm{e}^{-Dt}\sin x$ for initial datum
$f(x) = \sin x$. -/
noncomputable def periodicBluesZero (D x t : ℝ) : ℝ := Real.exp (-D * t) * Real.sin x

theorem periodicBluesZero_def (D x t : ℝ) :
    periodicBluesZero D x t = Real.exp (-D * t) * Real.sin x := rfl

@[simp] theorem periodicBluesZero_apply (D x t : ℝ) :
    periodicBluesZero D x t = Real.exp (-D * t) * Real.sin x := rfl

/-- Spatial heat-kernel convolution of $f(x) = \sin x$ reproduces $u^{(0)}(x,t)$. -/
theorem bluesSpatialConv_heatKernel1D_sin {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    bluesSpatialConv (heatKernel1D D) Real.sin x t = periodicBluesZero D x t := by
  rw [bluesSpatialConv_apply, periodicBluesZero_apply]
  simpa only [one_mul, one_pow, neg_mul] using integral_heatKernel1D_mul_sin hD ht 1 x

/-- Residual $\mathcal{R}_x u^{(0)}(x,t)$ evaluated on the zeroth periodic approximant. -/
theorem burgersKpzResidual_periodicBluesZero (D α β x t : ℝ) :
    burgersKpzResidual α β (periodicBluesZero D) x t =
      -(Real.exp (-2 * D * t) / 2) * (α * Real.sin (2 * x) + β * Real.cos (2 * x) + β) := by
  rw [burgersKpzResidual_apply]
  have hdx : HasDerivAt (fun z ↦ periodicBluesZero D z t) (Real.exp (-D * t) * Real.cos x) x := by
    simpa [periodicBluesZero_apply] using (Real.hasDerivAt_sin x).const_mul (Real.exp (-D * t))
  rw [hdx.deriv, periodicBluesZero_apply, Real.sin_two_mul x, Real.cos_two_mul x]
  have hexp : Real.exp (-D * t) * Real.exp (-D * t) = Real.exp (-2 * D * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -α * (Real.exp (-D * t) * Real.sin x) * (Real.exp (-D * t) * Real.cos x) -
        β * (Real.exp (-D * t) * Real.cos x) ^ 2
      = -(Real.exp (-D * t) * Real.exp (-D * t)) *
          (α * Real.sin x * Real.cos x + β * Real.cos x ^ 2) := by ring
    _ = -(Real.exp (-2 * D * t) / 2) *
          (α * (2 * Real.sin x * Real.cos x) + β * (2 * Real.cos x ^ 2 - 1) + β) := by
        rw [hexp]; ring

/-- First BLUES approximant $u^{(1)}(x,t)$ for the periodic Burgers–KPZ shear equation. -/
noncomputable def periodicBluesOne (D α β x t : ℝ) : ℝ :=
  Real.exp (-D * t) * Real.sin x +
    (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D)) *
      (α * Real.sin (2 * x) + β * Real.cos (2 * x) + β * Real.exp (2 * D * t))

theorem periodicBluesOne_def (D α β x t : ℝ) :
    periodicBluesOne D α β x t = Real.exp (-D * t) * Real.sin x +
      (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D)) *
        (α * Real.sin (2 * x) + β * Real.cos (2 * x) + β * Real.exp (2 * D * t)) := rfl

@[simp] theorem periodicBluesOne_apply (D α β x t : ℝ) :
    periodicBluesOne D α β x t = Real.exp (-D * t) * Real.sin x +
      (Real.exp (-2 * D * t) * (Real.exp (-2 * D * t) - 1) / (4 * D)) *
        (α * Real.sin (2 * x) + β * Real.cos (2 * x) + β * Real.exp (2 * D * t)) := rfl

/-- One BLUES iteration step applied to $u^{(0)}$ produces $u^{(1)}(x,t)$ for $D > 0$ and
$t > 0$. -/
theorem bluesStep_periodicBluesZero {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (α β x : ℝ) :
    bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) (periodicBluesZero D) x t =
      periodicBluesOne D α β x t := by
  have hDne : D ≠ 0 := ne_of_gt hD
  rw [bluesStep_apply, bluesSpatialConv_heatKernel1D_sin hD ht x,
    periodicBluesZero_apply, bluesSpaceTimeConv_apply, periodicBluesOne_apply]
  congr 1
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
      (∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
        burgersKpzResidual α β (periodicBluesZero D) y s) =
      (-β * Real.cos (2 * x) / 2 - α * Real.sin (2 * x) / 2) *
        Real.exp (-4 * D * t) * Real.exp (2 * D * s) + (-β / 2) * Real.exp (-2 * D * s) := by
    rw [Set.uIoc_of_le (le_of_lt ht)]
    filter_upwards [Ioo_ae_eq_Ioc] with s hs hmem
    have hts : 0 < t - s := sub_pos.mpr (hs.mpr hmem).2
    have hrew : (∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
        burgersKpzResidual α β (periodicBluesZero D) y s) =
        ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          trigPoly4 (-(Real.exp (-2 * D * s) / 2) * β) 0 0
            (-(Real.exp (-2 * D * s) / 2) * β) (-(Real.exp (-2 * D * s) / 2) * α) 0 0 0 0 y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [burgersKpzResidual_periodicBluesZero]; simp only [trigPoly4]; ring
    rw [hrew, integral_heatKernel1D_mul_trigPoly4 hD hts]; simp only [trigPoly4, zero_mul, add_zero]
    have hexp : Real.exp (-2 * D * s) * Real.exp (-4 * D * (t - s)) =
        Real.exp (-4 * D * t) * Real.exp (2 * D * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (-(β / 2) * Real.cos (2 * x) - (α / 2) * Real.sin (2 * x)) * hexp
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul (by linarith) t, integral_exp_mul (by linarith) t]
  have he1 : Real.exp (-4 * D * t) * Real.exp (2 * D * t) = Real.exp (-2 * D * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-2 * D * t) * Real.exp (-2 * D * t) = Real.exp (-4 * D * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-2 * D * t) * Real.exp (2 * D * t) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp; simp only [neg_mul] at he1 he2 he3 ⊢
  linear_combination (-β * Real.cos (2 * x) * 4 - α * Real.sin (2 * x) * 4) * he1 -
    (α * Real.sin (2 * x) * 4 + β * Real.cos (2 * x) * 4) * he2 +
    (β * 4 - β * 4 * Real.exp (-(2 * D * t))) * he3

/-! ### Fourier Coefficients and Second BLUES Approximant $u^{(2)}$ -/

/-- Complex $p$-th Fourier coefficient $c_p(t) = \frac{1}{2\pi}\int_{-\pi}^{\pi} u(x,t)
\mathrm{e}^{-ipx}\,dx$. -/
noncomputable def fourierComplexCoeff (p : ℤ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ x in (-Real.pi)..Real.pi, (u x t : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))

theorem fourierComplexCoeff_def (p : ℤ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierComplexCoeff p u t = (1 / (2 * Real.pi : ℂ)) *
      ∫ x in (-Real.pi)..Real.pi, (u x t : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) := rfl

@[simp] theorem fourierComplexCoeff_apply (p : ℤ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierComplexCoeff p u t = (1 / (2 * Real.pi : ℂ)) *
      ∫ x in (-Real.pi)..Real.pi, (u x t : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) := rfl

/-- Real cosine $p$-th Fourier coefficient $a_p(t) = \frac{1}{\pi}\int_{-\pi}^{\pi} u(x,t)
\cos(px)\,dx$. -/
noncomputable def fourierCosCoeff (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.cos ((p : ℝ) * x)

theorem fourierCosCoeff_def (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierCosCoeff p u t =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.cos ((p : ℝ) * x) := rfl

@[simp] theorem fourierCosCoeff_apply (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierCosCoeff p u t =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.cos ((p : ℝ) * x) := rfl

/-- Real sine $p$-th Fourier coefficient $b_p(t) = \frac{1}{\pi}\int_{-\pi}^{\pi} u(x,t)
\sin(px)\,dx$. -/
noncomputable def fourierSinCoeff (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.sin ((p : ℝ) * x)

theorem fourierSinCoeff_def (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierSinCoeff p u t =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.sin ((p : ℝ) * x) := rfl

@[simp] theorem fourierSinCoeff_apply (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    fourierSinCoeff p u t =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, u x t * Real.sin ((p : ℝ) * x) := rfl

/-- Relation $c_p(t) = (a_p(t) - i b_p(t))/2$ between complex and real Fourier coefficients for
any $L^1([-\pi, \pi])$ profile $u(\cdot, t)$. -/
theorem fourierComplexCoeff_eq (p : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ)
    (hu : IntervalIntegrable (fun x ↦ u x t) volume (-Real.pi) Real.pi) :
    fourierComplexCoeff (p : ℤ) u t =
      ((fourierCosCoeff p u t : ℂ) - Complex.I * (fourierSinCoeff p u t : ℂ)) / 2 := by
  rw [fourierComplexCoeff_apply, fourierCosCoeff_apply, fourierSinCoeff_apply]
  have hcos_int : IntervalIntegrable (fun x ↦ u x t * Real.cos ((p : ℝ) * x))
      volume (-Real.pi) Real.pi := hu.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hsin_int : IntervalIntegrable (fun x ↦ u x t * Real.sin ((p : ℝ) * x))
      volume (-Real.pi) Real.pi := hu.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have h1 : IntervalIntegrable (fun x : ℝ ↦ ((u x t * Real.cos ((p : ℝ) * x) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    ⟨Complex.ofRealCLM.integrable_comp hcos_int.1, Complex.ofRealCLM.integrable_comp hcos_int.2⟩
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ Complex.I * ((u x t * Real.sin ((p : ℝ) * x) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    ⟨(Complex.ofRealCLM.integrable_comp hsin_int.1).const_mul _,
      (Complex.ofRealCLM.integrable_comp hsin_int.2).const_mul _⟩
  have hint : (∫ x in (-Real.pi)..Real.pi,
      (u x t : ℂ) * Complex.exp (-Complex.I * ((p : ℕ) : ℤ) * (x : ℂ))) =
      ((∫ x in (-Real.pi)..Real.pi, u x t * Real.cos ((p : ℝ) * x) : ℝ) : ℂ) -
        Complex.I * ((∫ x in (-Real.pi)..Real.pi, u x t * Real.sin ((p : ℝ) * x) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have heul : (-Complex.I * ((p : ℕ) : ℤ) * (x : ℂ)) =
        (((-((p : ℝ) * x)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heul, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hint]; push_cast; ring

/-- Zeroth cosine Fourier coefficient $a_0(t)$ of the second BLUES approximant. -/
noncomputable def a0Blues (D α β t : ℝ) : ℝ :=
  -β * (1 - Real.exp (-2 * D * t)) / (2 * D) -
    β * (α ^ 2 + β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 * (1 + 3 * Real.exp (-2 * D * t)) /
      (96 * D ^ 3)

theorem a0Blues_def (D α β t : ℝ) :
    a0Blues D α β t = -β * (1 - Real.exp (-2 * D * t)) / (2 * D) -
      β * (α ^ 2 + β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 * (1 + 3 * Real.exp (-2 * D * t)) /
        (96 * D ^ 3) := rfl

@[simp] theorem a0Blues_apply (D α β t : ℝ) :
    a0Blues D α β t = -β * (1 - Real.exp (-2 * D * t)) / (2 * D) -
      β * (α ^ 2 + β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 * (1 + 3 * Real.exp (-2 * D * t)) /
        (96 * D ^ 3) := rfl

/-- First cosine Fourier coefficient $a_1(t)$ of the second BLUES approximant. -/
noncomputable def a1Blues (D α β t : ℝ) : ℝ :=
  -α * β * (Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
      (32 * D ^ 2) + α * β * Real.exp (-D * t) * t / (4 * D)

theorem a1Blues_def (D α β t : ℝ) :
    a1Blues D α β t =
      -α * β * (Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
          (32 * D ^ 2) + α * β * Real.exp (-D * t) * t / (4 * D) := rfl

@[simp] theorem a1Blues_apply (D α β t : ℝ) :
    a1Blues D α β t =
      -α * β * (Real.exp (-D * t) + 2 * Real.exp (-3 * D * t) - 3 * Real.exp (-5 * D * t)) /
          (32 * D ^ 2) + α * β * Real.exp (-D * t) * t / (4 * D) := rfl

/-- Second cosine Fourier coefficient $a_2(t)$ of the second BLUES approximant. -/
noncomputable def a2Blues (D α β t : ℝ) : ℝ :=
  -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) -
    α ^ 2 * β * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) +
    α ^ 2 * β * Real.exp (-4 * D * t) * t / (4 * D ^ 2)

theorem a2Blues_def (D α β t : ℝ) :
    a2Blues D α β t =
      -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) -
        α ^ 2 * β * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) +
        α ^ 2 * β * Real.exp (-4 * D * t) * t / (4 * D ^ 2) := rfl

@[simp] theorem a2Blues_apply (D α β t : ℝ) :
    a2Blues D α β t =
      -β * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) -
        α ^ 2 * β * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) +
        α ^ 2 * β * Real.exp (-4 * D * t) * t / (4 * D ^ 2) := rfl

/-- Third cosine Fourier coefficient $a_3(t)$ of the second BLUES approximant. -/
noncomputable def a3Blues (D α β t : ℝ) : ℝ :=
  7 * α * β * (1 - Real.exp (-2 * D * t)) ^ 2 *
    (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2)

theorem a3Blues_def (D α β t : ℝ) :
    a3Blues D α β t =
      7 * α * β * (1 - Real.exp (-2 * D * t)) ^ 2 *
        (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2) := rfl

@[simp] theorem a3Blues_apply (D α β t : ℝ) :
    a3Blues D α β t =
      7 * α * β * (1 - Real.exp (-2 * D * t)) ^ 2 *
        (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2) := rfl

/-- Fourth cosine Fourier coefficient $a_4(t)$ of the second BLUES approximant. -/
noncomputable def a4Blues (D α β t : ℝ) : ℝ :=
  β * (β ^ 2 - 2 * α ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
    15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (960 * D ^ 3)

theorem a4Blues_def (D α β t : ℝ) :
    a4Blues D α β t =
      β * (β ^ 2 - 2 * α ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
        15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (960 * D ^ 3) := rfl

@[simp] theorem a4Blues_apply (D α β t : ℝ) :
    a4Blues D α β t =
      β * (β ^ 2 - 2 * α ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
        15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (960 * D ^ 3) := rfl

/-- Factored form of $a_4(t)$ matching Appendix B equation `(943)`. -/
theorem a4Blues_eq_factored (D α β t : ℝ) :
    a4Blues D α β t =
      β * (β ^ 2 - 2 * α ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 *
        (10 * Real.exp (-4 * D * t) + 6 * Real.exp (-6 * D * t) +
          3 * Real.exp (-8 * D * t) + Real.exp (-10 * D * t)) / (960 * D ^ 3) := by
  have hexp : ∀ n : ℕ, Real.exp (-(n : ℝ) * D * t) = Real.exp (-D * t) ^ n := fun n ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-2 * D * t) = Real.exp (-D * t) ^ 2 := by simpa using hexp 2
  have h4 : Real.exp (-4 * D * t) = Real.exp (-D * t) ^ 4 := by simpa using hexp 4
  have h6 : Real.exp (-6 * D * t) = Real.exp (-D * t) ^ 6 := by simpa using hexp 6
  have h8 : Real.exp (-8 * D * t) = Real.exp (-D * t) ^ 8 := by simpa using hexp 8
  have h10 : Real.exp (-10 * D * t) = Real.exp (-D * t) ^ 10 := by simpa using hexp 10
  have h16 : Real.exp (-16 * D * t) = Real.exp (-D * t) ^ 16 := by simpa using hexp 16
  rw [a4Blues_apply, h2, h4, h6, h8, h10, h16]; ring

/-- Zeroth sine Fourier coefficient $b_0(t) = 0$ of the second BLUES approximant. -/
def b0Blues : ℝ := 0

theorem b0Blues_def : b0Blues = 0 := rfl

@[simp] theorem b0Blues_apply : b0Blues = 0 := rfl

/-- First sine Fourier coefficient $b_1(t)$ of the second BLUES approximant. -/
noncomputable def b1Blues (D α β t : ℝ) : ℝ :=
  Real.exp (-D * t) - (α ^ 2 + 4 * β ^ 2) *
    (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (32 * D ^ 2)

theorem b1Blues_def (D α β t : ℝ) :
    b1Blues D α β t = Real.exp (-D * t) - (α ^ 2 + 4 * β ^ 2) *
      (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
        (32 * D ^ 2) := rfl

@[simp] theorem b1Blues_apply (D α β t : ℝ) :
    b1Blues D α β t = Real.exp (-D * t) - (α ^ 2 + 4 * β ^ 2) *
      (Real.exp (-D * t) - 2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) /
        (32 * D ^ 2) := rfl

/-- Second sine Fourier coefficient $b_2(t)$ of the second BLUES approximant. -/
noncomputable def b2Blues (D α β t : ℝ) : ℝ :=
  -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) +
    α * β ^ 2 * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) -
    α * β ^ 2 * Real.exp (-4 * D * t) * t / (4 * D ^ 2)

theorem b2Blues_def (D α β t : ℝ) :
    b2Blues D α β t = -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) +
      α * β ^ 2 * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) -
      α * β ^ 2 * Real.exp (-4 * D * t) * t / (4 * D ^ 2) := rfl

@[simp] theorem b2Blues_apply (D α β t : ℝ) :
    b2Blues D α β t = -α * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (4 * D) +
      α * β ^ 2 * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (16 * D ^ 3) -
      α * β ^ 2 * Real.exp (-4 * D * t) * t / (4 * D ^ 2) := rfl

/-- Third sine Fourier coefficient $b_3(t)$ of the second BLUES approximant. -/
noncomputable def b3Blues (D α β t : ℝ) : ℝ :=
  (3 * α ^ 2 - 4 * β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 2 *
    (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2)

theorem b3Blues_def (D α β t : ℝ) :
    b3Blues D α β t = (3 * α ^ 2 - 4 * β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 2 *
      (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2) := rfl

@[simp] theorem b3Blues_apply (D α β t : ℝ) :
    b3Blues D α β t = (3 * α ^ 2 - 4 * β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 2 *
      (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (96 * D ^ 2) := rfl

/-- Fourth sine Fourier coefficient $b_4(t)$ of the second BLUES approximant. -/
noncomputable def b4Blues (D α β t : ℝ) : ℝ :=
  -α * (α ^ 2 - 5 * β ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
    15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (1920 * D ^ 3)

theorem b4Blues_def (D α β t : ℝ) :
    b4Blues D α β t =
      -α * (α ^ 2 - 5 * β ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
        15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (1920 * D ^ 3) := rfl

@[simp] theorem b4Blues_apply (D α β t : ℝ) :
    b4Blues D α β t =
      -α * (α ^ 2 - 5 * β ^ 2) * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
        15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (1920 * D ^ 3) := rfl

/-- Factored form of $b_4(t)$ matching Appendix B equation `(975)`. -/
theorem b4Blues_eq_factored (D α β t : ℝ) :
    b4Blues D α β t =
      -α * (α ^ 2 - 5 * β ^ 2) * (1 - Real.exp (-2 * D * t)) ^ 3 *
        (10 * Real.exp (-4 * D * t) + 6 * Real.exp (-6 * D * t) +
          3 * Real.exp (-8 * D * t) + Real.exp (-10 * D * t)) / (1920 * D ^ 3) := by
  have hexp : ∀ n : ℕ, Real.exp (-(n : ℝ) * D * t) = Real.exp (-D * t) ^ n := fun n ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-2 * D * t) = Real.exp (-D * t) ^ 2 := by simpa using hexp 2
  have h4 : Real.exp (-4 * D * t) = Real.exp (-D * t) ^ 4 := by simpa using hexp 4
  have h6 : Real.exp (-6 * D * t) = Real.exp (-D * t) ^ 6 := by simpa using hexp 6
  have h8 : Real.exp (-8 * D * t) = Real.exp (-D * t) ^ 8 := by simpa using hexp 8
  have h10 : Real.exp (-10 * D * t) = Real.exp (-D * t) ^ 10 := by simpa using hexp 10
  have h16 : Real.exp (-16 * D * t) = Real.exp (-D * t) ^ 16 := by simpa using hexp 16
  rw [b4Blues_apply, h2, h4, h6, h8, h10, h16]; ring

/-- Second BLUES approximant $u^{(2)}(x,t)$ expanded in cosine and sine harmonics up to order
four. -/
noncomputable def periodicBluesTwo (D α β x t : ℝ) : ℝ :=
  a0Blues D α β t / 2 +
    (a1Blues D α β t * Real.cos x + b1Blues D α β t * Real.sin x) +
    (a2Blues D α β t * Real.cos (2 * x) + b2Blues D α β t * Real.sin (2 * x)) +
    (a3Blues D α β t * Real.cos (3 * x) + b3Blues D α β t * Real.sin (3 * x)) +
    (a4Blues D α β t * Real.cos (4 * x) + b4Blues D α β t * Real.sin (4 * x))

theorem periodicBluesTwo_def (D α β x t : ℝ) :
    periodicBluesTwo D α β x t = a0Blues D α β t / 2 +
      (a1Blues D α β t * Real.cos x + b1Blues D α β t * Real.sin x) +
      (a2Blues D α β t * Real.cos (2 * x) + b2Blues D α β t * Real.sin (2 * x)) +
      (a3Blues D α β t * Real.cos (3 * x) + b3Blues D α β t * Real.sin (3 * x)) +
      (a4Blues D α β t * Real.cos (4 * x) + b4Blues D α β t * Real.sin (4 * x)) := rfl

@[simp] theorem periodicBluesTwo_apply (D α β x t : ℝ) :
    periodicBluesTwo D α β x t = a0Blues D α β t / 2 +
      (a1Blues D α β t * Real.cos x + b1Blues D α β t * Real.sin x) +
      (a2Blues D α β t * Real.cos (2 * x) + b2Blues D α β t * Real.sin (2 * x)) +
      (a3Blues D α β t * Real.cos (3 * x) + b3Blues D α β t * Real.sin (3 * x)) +
      (a4Blues D α β t * Real.cos (4 * x) + b4Blues D α β t * Real.sin (4 * x)) := rfl

private lemma burgersKpzResidual_periodicBluesOne (D α β y s : ℝ) :
    let E := Real.exp (-D * s);
    let C := Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D);
    let K := C * (β * Real.exp (2 * D * s));
    burgersKpzResidual α β (periodicBluesOne D α β) y s =
      trigPoly4 (-(β / 2) * E ^ 2 - 2 * β * (α ^ 2 + β ^ 2) * C ^ 2)
        (-(3 / 2) * α * β * E * C - α * E * K) ((1 / 2) * (α ^ 2 + 4 * β ^ 2) * E * C)
        (-(β / 2) * E ^ 2 - 2 * α ^ 2 * K * C) (-(α / 2) * E ^ 2 + 2 * α * β * K * C)
        (-(7 / 2) * α * β * E * C) (-(1 / 2) * (3 * α ^ 2 - 4 * β ^ 2) * E * C)
        (2 * β * (β ^ 2 - 2 * α ^ 2) * C ^ 2) (-α * (α ^ 2 - 5 * β ^ 2) * C ^ 2) y := by
  intro E C K; rw [burgersKpzResidual_apply]
  have hdx : HasDerivAt (fun z ↦ periodicBluesOne D α β z s)
      (E * Real.cos y + C * (2 * α * Real.cos (2 * y) - 2 * β * Real.sin (2 * y))) y := by
    have h0 := (Real.hasDerivAt_sin y).const_mul E
    have h2s : HasDerivAt (fun z ↦ α * Real.sin (2 * z)) (2 * α * Real.cos (2 * y)) y := by
      convert (hasDerivAt_sin_mul 2 y).const_mul α using 1; ring
    have h2c : HasDerivAt (fun z ↦ β * Real.cos (2 * z)) (-2 * β * Real.sin (2 * y)) y := by
      convert (hasDerivAt_cos_mul 2 y).const_mul β using 1; ring
    have hsum : HasDerivAt (fun z ↦ α * Real.sin (2 * z) + β * Real.cos (2 * z) +
        β * Real.exp (2 * D * s)) (2 * α * Real.cos (2 * y) - 2 * β * Real.sin (2 * y)) y := by
      simpa [sub_eq_add_neg] using (h2s.add h2c).add_const (β * Real.exp (2 * D * s))
    convert h0.add (hsum.const_mul C) using 1; ext z; simp [periodicBluesOne_apply, E, C]
  rw [hdx.deriv]
  have h1 : periodicBluesOne D α β y s =
      E * Real.sin y + C * (α * Real.sin (2 * y) + β * Real.cos (2 * y)) + K := by
    simp only [periodicBluesOne_apply, E, C, K]; ring
  rw [h1]; dsimp only [trigPoly4]
  rw [show Real.sin (4 * y) = Real.sin (2 * (2 * y)) by ring_nf,
    show Real.cos (4 * y) = Real.cos (2 * (2 * y)) by ring_nf,
    Real.sin_two_mul (2 * y), Real.cos_two_mul (2 * y),
    Real.sin_three_mul y, Real.cos_three_mul y, Real.sin_two_mul y, Real.cos_two_mul y]
  have hs2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq y)
  rw [show Real.sin y ^ 3 = Real.sin y * Real.sin y ^ 2 by ring, hs2]; ring_nf; rw [hs2]; ring

private lemma exp_neg_nat_D (n : ℕ) (D s : ℝ) :
    Real.exp (-(n : ℝ) * D * s) = Real.exp (-D * s) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_neg_two_D (D s : ℝ) : Real.exp (-2 * D * s) = Real.exp (-D * s) ^ 2 := by
  simpa using exp_neg_nat_D 2 D s
private lemma exp_neg_three_D (D s : ℝ) : Real.exp (-3 * D * s) = Real.exp (-D * s) ^ 3 := by
  simpa using exp_neg_nat_D 3 D s
private lemma exp_neg_four_D (D s : ℝ) : Real.exp (-4 * D * s) = Real.exp (-D * s) ^ 4 := by
  simpa using exp_neg_nat_D 4 D s
private lemma exp_neg_five_D (D s : ℝ) : Real.exp (-5 * D * s) = Real.exp (-D * s) ^ 5 := by
  simpa using exp_neg_nat_D 5 D s
private lemma exp_neg_six_D (D s : ℝ) : Real.exp (-6 * D * s) = Real.exp (-D * s) ^ 6 := by
  simpa using exp_neg_nat_D 6 D s
private lemma exp_neg_eight_D (D s : ℝ) : Real.exp (-8 * D * s) = Real.exp (-D * s) ^ 8 := by
  simpa using exp_neg_nat_D 8 D s
private lemma exp_neg_nine_D (D s : ℝ) : Real.exp (-9 * D * s) = Real.exp (-D * s) ^ 9 := by
  simpa using exp_neg_nat_D 9 D s
private lemma exp_neg_sixteen_D (D s : ℝ) : Real.exp (-16 * D * s) = Real.exp (-D * s) ^ 16 := by
  simpa using exp_neg_nat_D 16 D s

private lemma hasDerivAt_exp_neg_D (c D s : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-c * D * τ)) (-c * D * Real.exp (-c * D * s)) s :=
  hasDerivAt_exp_mul (-c * D) s

private lemma duhamel_mode_integral (p D : ℝ) (F r : ℝ → ℝ) (t : ℝ) (hF0 : F 0 = 0)
    (hFderiv : ∀ s, HasDerivAt F (r s - p ^ 2 * D * F s) s) (hr_cont : Continuous r) :
    ∫ s in (0 : ℝ)..t, r s * Real.exp (-p ^ 2 * D * (t - s)) = F t := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (-p ^ 2 * D * (t - τ)) * F τ)
        (r s * Real.exp (-p ^ 2 * D * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun τ ↦ -p ^ 2 * D * (t - τ)) (p ^ 2 * D) s := by
      refine (((hasDerivAt_id s).const_sub t).const_mul (-p ^ 2 * D)).congr_deriv ?_; ring
    refine (((Real.hasDerivAt_exp _).comp s h1).mul (hFderiv s)).congr_deriv ?_; simp; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (hr_cont.mul (by fun_prop)) 0 t)]
  simp [hF0]

private lemma integral_exp_duhamel {D : ℝ} (hD : 0 < D) (k p : ℝ) (hk : k ≠ p ^ 2) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-k * D * s) * Real.exp (-p ^ 2 * D * (t - s)) =
      (Real.exp (-p ^ 2 * D * t) - Real.exp (-k * D * t)) / ((k - p ^ 2) * D) := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hne : (k - p ^ 2) * D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hk) hDne
  refine duhamel_mode_integral p D
    (fun τ ↦ (Real.exp (-p ^ 2 * D * τ) - Real.exp (-k * D * τ)) / ((k - p ^ 2) * D))
    (fun s ↦ Real.exp (-k * D * s)) t (by simp) (fun s ↦ ?_) (by fun_prop)
  refine (((hasDerivAt_exp_neg_D (p ^ 2) D s).sub (hasDerivAt_exp_neg_D k D s)).div_const
    ((k - p ^ 2) * D)).congr_deriv ?_; field_simp; ring

private lemma integral_exp_duhamel_eq (D p t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-p ^ 2 * D * s) * Real.exp (-p ^ 2 * D * (t - s)) =
      Real.exp (-p ^ 2 * D * t) * t := by
  refine duhamel_mode_integral p D (fun τ ↦ Real.exp (-p ^ 2 * D * τ) * τ)
    (fun s ↦ Real.exp (-p ^ 2 * D * s)) t (by simp) (fun s ↦ ?_) (by fun_prop)
  refine ((hasDerivAt_exp_neg_D (p ^ 2) D s).mul (hasDerivAt_id s)).congr_deriv ?_
  simp only [id_eq]; ring

private lemma integral_mode_a0 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    ∫ s in (0 : ℝ)..t, (-(β / 2) * Real.exp (-D * s) ^ 2 -
      2 * β * (α ^ 2 + β ^ 2) *
        (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
      Real.exp (-0 ^ 2 * D * (t - s)) = a0Blues D α β t / 2 := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s, (-(β / 2) * Real.exp (-D * s) ^ 2 - 2 * β * (α ^ 2 + β ^ 2) *
      (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
      Real.exp (-0 ^ 2 * D * (t - s)) =
      (-(β / 2)) * (Real.exp (-2 * D * s) * Real.exp (-0 ^ 2 * D * (t - s))) +
      (-(β * (α ^ 2 + β ^ 2) / (8 * D ^ 2))) *
        (Real.exp (-4 * D * s) * Real.exp (-0 ^ 2 * D * (t - s))) +
      (β * (α ^ 2 + β ^ 2) / (4 * D ^ 2)) *
        (Real.exp (-6 * D * s) * Real.exp (-0 ^ 2 * D * (t - s))) +
      (-(β * (α ^ 2 + β ^ 2) / (8 * D ^ 2))) *
        (Real.exp (-8 * D * s) * Real.exp (-0 ^ 2 * D * (t - s))) := by
    intro s; rw [exp_neg_two_D, exp_neg_four_D, exp_neg_six_D, exp_neg_eight_D]; field_simp; ring
  simp_rw [hrew]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,
      integral_exp_duhamel hD 2 0 (by norm_num) t, integral_exp_duhamel hD 4 0 (by norm_num) t,
      integral_exp_duhamel hD 6 0 (by norm_num) t, integral_exp_duhamel hD 8 0 (by norm_num) t]
    dsimp only [a0Blues]
    rw [show (-0 ^ 2 * D * t : ℝ) = 0 by ring, Real.exp_zero,
      exp_neg_two_D, exp_neg_four_D, exp_neg_six_D, exp_neg_eight_D]
    field_simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 t

private lemma integral_mode_a1 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-(3 / 2) * α * β * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) -
        α * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s)))) *
        Real.exp (-D * (t - s))) =
      a1Blues D α β t := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s,
      (-(3 / 2) * α * β * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) -
        α * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s)))) *
        Real.exp (-D * (t - s)) =
      (α * β / (4 * D)) * (Real.exp (-1 ^ 2 * D * s) * Real.exp (-1 ^ 2 * D * (t - s))) +
      (α * β / (8 * D)) * (Real.exp (-3 * D * s) * Real.exp (-1 ^ 2 * D * (t - s))) +
      (-(3 * α * β / (8 * D))) * (Real.exp (-5 * D * s) * Real.exp (-1 ^ 2 * D * (t - s))) := by
    intro s
    have hp2 : Real.exp (2 * D * s) = (Real.exp (-D * s) ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← exp_neg_two_D, ← Real.exp_add]; simp)
    rw [show (-1 ^ 2 * D * s : ℝ) = -D * s by ring,
      show (-1 ^ 2 * D * (t - s) : ℝ) = -D * (t - s) by ring,
      exp_neg_two_D, exp_neg_three_D, exp_neg_five_D, hp2]; field_simp; ring
  simp_rw [hrew]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_exp_duhamel_eq D 1 t,
      integral_exp_duhamel hD 3 1 (by norm_num) t, integral_exp_duhamel hD 5 1 (by norm_num) t]
    dsimp only [a1Blues]
    rw [show (-1 ^ 2 * D * t : ℝ) = -D * t by ring]; field_simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 t

private lemma integral_mode_b1 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      ((1 / 2) * (α ^ 2 + 4 * β ^ 2) * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-D * (t - s))) =
      b1Blues D α β t - Real.exp (-D * t) := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s,
      ((1 / 2) * (α ^ 2 + 4 * β ^ 2) * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-D * (t - s)) =
      (-((α ^ 2 + 4 * β ^ 2) / (8 * D))) *
        (Real.exp (-3 * D * s) * Real.exp (-1 ^ 2 * D * (t - s))) +
      ((α ^ 2 + 4 * β ^ 2) / (8 * D)) *
        (Real.exp (-5 * D * s) * Real.exp (-1 ^ 2 * D * (t - s))) := by
    intro s
    rw [show (-1 ^ 2 * D * (t - s) : ℝ) = -D * (t - s) by ring,
      exp_neg_two_D, exp_neg_three_D, exp_neg_five_D]; field_simp; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_duhamel hD 3 1 (by norm_num) t, integral_exp_duhamel hD 5 1 (by norm_num) t]
  dsimp only [b1Blues]; rw [show (-1 ^ 2 * D * t : ℝ) = -D * t by ring]; field_simp; ring

private lemma integral_mode_E2_KC_2 {D : ℝ} (hD : 0 < D) (c0 c1 β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (c0 * Real.exp (-D * s) ^ 2 +
        c1 * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s))) =
      c0 * (Real.exp (-2 * D * t) - Real.exp (-4 * D * t)) / (2 * D) +
      c1 * β * (Real.exp (-2 * D * t) - Real.exp (-6 * D * t)) / (32 * D ^ 3) -
      c1 * β * Real.exp (-4 * D * t) * t / (8 * D ^ 2) := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s,
      (c0 * Real.exp (-D * s) ^ 2 +
        c1 * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s)) =
      (c0 + c1 * β / (16 * D ^ 2)) * (Real.exp (-2 * D * s) * Real.exp (-2 ^ 2 * D * (t - s))) +
      (-(c1 * β / (8 * D ^ 2))) * (Real.exp (-2 ^ 2 * D * s) * Real.exp (-2 ^ 2 * D * (t - s))) +
      (c1 * β / (16 * D ^ 2)) * (Real.exp (-6 * D * s) * Real.exp (-2 ^ 2 * D * (t - s))) := by
    intro s
    have hp2 : Real.exp (2 * D * s) = (Real.exp (-D * s) ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← exp_neg_two_D, ← Real.exp_add]; simp)
    have he4' : Real.exp (-2 ^ 2 * D * s) = Real.exp (-D * s) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [show (-2 ^ 2 * D * (t - s) : ℝ) = -4 * D * (t - s) by ring,
      he4', exp_neg_two_D, exp_neg_six_D, hp2]
    field_simp; ring
  simp_rw [hrew]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,
      integral_exp_duhamel hD 2 2 (by norm_num) t, integral_exp_duhamel_eq D 2 t,
      integral_exp_duhamel hD 6 2 (by norm_num) t]
    rw [show (-2 ^ 2 * D * t : ℝ) = -4 * D * t by ring]; field_simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 t

private lemma integral_mode_a2 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-(β / 2) * Real.exp (-D * s) ^ 2 -
        2 * α ^ 2 * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s))) =
      a2Blues D α β t := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have h := integral_mode_E2_KC_2 hD (-(β / 2)) (-2 * α ^ 2) β t
  have heq : (∫ s in (0 : ℝ)..t,
      (-(β / 2) * Real.exp (-D * s) ^ 2 -
        2 * α ^ 2 * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s))) =
      ∫ s in (0 : ℝ)..t,
        (-(β / 2) * Real.exp (-D * s) ^ 2 +
          -2 * α ^ 2 * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
              (β * Real.exp (2 * D * s))) *
            (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
          Real.exp (-4 * D * (t - s)) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [heq, h]; dsimp only [a2Blues]; field_simp; ring

private lemma integral_mode_b2 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-(α / 2) * Real.exp (-D * s) ^ 2 +
        2 * α * β * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s))) =
      b2Blues D α β t := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have h := integral_mode_E2_KC_2 hD (-(α / 2)) (2 * α * β) β t
  have heq : (∫ s in (0 : ℝ)..t,
      (-(α / 2) * Real.exp (-D * s) ^ 2 +
        2 * α * β * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
            (β * Real.exp (2 * D * s))) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-4 * D * (t - s))) =
      ∫ s in (0 : ℝ)..t,
        (-(α / 2) * Real.exp (-D * s) ^ 2 +
          2 * α * β * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D) *
              (β * Real.exp (2 * D * s))) *
            (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
          Real.exp (-4 * D * (t - s)) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [heq, h]; dsimp only [b2Blues]; field_simp; ring

private lemma integral_mode_EC_3 {D : ℝ} (hD : 0 < D) (c t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (c * Real.exp (-D * s) * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-9 * D * (t - s))) =
      -c * (1 - Real.exp (-2 * D * t)) ^ 2 *
        (2 * Real.exp (-3 * D * t) + Real.exp (-5 * D * t)) / (48 * D ^ 2) := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s,
      (c * Real.exp (-D * s) * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-9 * D * (t - s)) =
      (-(c / (4 * D))) * (Real.exp (-3 * D * s) * Real.exp (-3 ^ 2 * D * (t - s))) +
      (c / (4 * D)) * (Real.exp (-5 * D * s) * Real.exp (-3 ^ 2 * D * (t - s))) := by
    intro s; rw [show (-3 ^ 2 * D * (t - s) : ℝ) = -9 * D * (t - s) by ring,
      exp_neg_two_D, exp_neg_three_D, exp_neg_five_D]; field_simp; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_duhamel hD 3 3 (by norm_num) t, integral_exp_duhamel hD 5 3 (by norm_num) t]
  rw [show (-3 ^ 2 * D * t : ℝ) = -9 * D * t by ring,
    exp_neg_two_D, exp_neg_three_D, exp_neg_five_D, exp_neg_nine_D]; field_simp; ring

private lemma integral_mode_a3 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-(7 / 2) * α * β * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-9 * D * (t - s))) = a3Blues D α β t := by
  rw [integral_mode_EC_3 hD]; dsimp only [a3Blues]; ring

private lemma integral_mode_b3 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-(1 / 2) * (3 * α ^ 2 - 4 * β ^ 2) * Real.exp (-D * s) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D))) *
        Real.exp (-9 * D * (t - s))) =
      b3Blues D α β t := by
  rw [integral_mode_EC_3 hD]; dsimp only [b3Blues]; ring

private lemma integral_mode_C2_4 {D : ℝ} (hD : 0 < D) (c t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (c * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
        Real.exp (-16 * D * (t - s))) =
      c * (10 * Real.exp (-4 * D * t) - 24 * Real.exp (-6 * D * t) +
        15 * Real.exp (-8 * D * t) - Real.exp (-16 * D * t)) / (1920 * D ^ 3) := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have hrew : ∀ s,
      (c * (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
        Real.exp (-16 * D * (t - s)) =
      (c / (16 * D ^ 2)) * (Real.exp (-4 * D * s) * Real.exp (-4 ^ 2 * D * (t - s))) +
      (-(c / (8 * D ^ 2))) * (Real.exp (-6 * D * s) * Real.exp (-4 ^ 2 * D * (t - s))) +
      (c / (16 * D ^ 2)) * (Real.exp (-8 * D * s) * Real.exp (-4 ^ 2 * D * (t - s))) := by
    intro s; rw [show (-4 ^ 2 * D * (t - s) : ℝ) = -16 * D * (t - s) by ring,
      exp_neg_two_D, exp_neg_four_D, exp_neg_six_D, exp_neg_eight_D]
    field_simp; ring
  simp_rw [hrew]
  repeat rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,
      integral_exp_duhamel hD 4 4 (by norm_num) t, integral_exp_duhamel hD 6 4 (by norm_num) t,
      integral_exp_duhamel hD 8 4 (by norm_num) t]
    rw [show (-4 ^ 2 * D * t : ℝ) = -16 * D * t by ring,
      exp_neg_four_D, exp_neg_six_D, exp_neg_eight_D, exp_neg_sixteen_D]; field_simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 t

private lemma integral_mode_a4 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (2 * β * (β ^ 2 - 2 * α ^ 2) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
        Real.exp (-16 * D * (t - s))) =
      a4Blues D α β t := by
  rw [integral_mode_C2_4 hD]; dsimp only [a4Blues]; ring

private lemma integral_mode_b4 {D : ℝ} (hD : 0 < D) (α β t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-α * (α ^ 2 - 5 * β ^ 2) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
        Real.exp (-16 * D * (t - s))) =
      b4Blues D α β t := by
  rw [integral_mode_C2_4 hD]; dsimp only [b4Blues]

/-- One BLUES iteration step applied to $u^{(1)}$ produces the second BLUES approximant
$u^{(2)}(x,t)$ for $D > 0$ and $t > 0$. -/
theorem bluesStep_periodicBluesOne {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (α β x : ℝ) :
    bluesStep (heatKernel1D D) Real.sin (burgersKpzResidual α β) (periodicBluesOne D α β) x t =
      periodicBluesTwo D α β x t := by
  rw [bluesStep_apply, bluesSpatialConv_heatKernel1D_sin hD ht x,
    periodicBluesZero_apply, bluesSpaceTimeConv_apply, periodicBluesTwo_apply,
    intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le (le_of_lt ht)]
      filter_upwards [Ioo_ae_eq_Ioc] with s hs hmem
      have hts : 0 < t - s := sub_pos.mpr (hs.mpr hmem).2
      rw [show (∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          burgersKpzResidual α β (periodicBluesOne D α β) y s) =
          ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
            (let E := Real.exp (-D * s);
            let C := Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D);
            let K := C * (β * Real.exp (2 * D * s));
            trigPoly4 (-(β / 2) * E ^ 2 - 2 * β * (α ^ 2 + β ^ 2) * C ^ 2)
              (-(3 / 2) * α * β * E * C - α * E * K) ((1 / 2) * (α ^ 2 + 4 * β ^ 2) * E * C)
              (-(β / 2) * E ^ 2 - 2 * α ^ 2 * K * C) (-(α / 2) * E ^ 2 + 2 * α * β * K * C)
              (-(7 / 2) * α * β * E * C) (-(1 / 2) * (3 * α ^ 2 - 4 * β ^ 2) * E * C)
              (2 * β * (β ^ 2 - 2 * α ^ 2) * C ^ 2) (-α * (α ^ 2 - 5 * β ^ 2) * C ^ 2) y) by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp only; rw [burgersKpzResidual_periodicBluesOne],
        integral_heatKernel1D_mul_trigPoly4 hD hts])]
  dsimp only [trigPoly4]
  repeat rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      show (∫ s in (0 : ℝ)..t,
        (-(β / 2) * Real.exp (-D * s) ^ 2 - 2 * β * (α ^ 2 + β ^ 2) *
          (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2)) =
        ∫ s in (0 : ℝ)..t,
          (-(β / 2) * Real.exp (-D * s) ^ 2 - 2 * β * (α ^ 2 + β ^ 2) *
            (Real.exp (-2 * D * s) * (Real.exp (-2 * D * s) - 1) / (4 * D)) ^ 2) *
          Real.exp (-0 ^ 2 * D * (t - s)) by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp,
      integral_mode_a0 hD α β t, integral_mode_a1 hD α β t, integral_mode_b1 hD α β t,
      integral_mode_a2 hD α β t, integral_mode_b2 hD α β t, integral_mode_a3 hD α β t,
      integral_mode_b3 hD α β t, integral_mode_a4 hD α β t, integral_mode_b4 hD α β t]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) 0 t

end

end Papers.arxiv_2103_08356
