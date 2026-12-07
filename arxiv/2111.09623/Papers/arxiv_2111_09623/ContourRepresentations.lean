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

public import Papers.arxiv_2111_09623.Defs
public import Papers.arxiv_2111_09623.BesselSums
public import Papers.arxiv_2111_09623.BesselSumsPolar
public import Papers.arxiv_2111_09623.LaplaceMathieuBase
public import Papers.arxiv_2111_09623.LaplaceMathieuStruve

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2111_09623.PoissonBessel
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Contour Kernels, Residue Reductions, and Vertical-Ray Identities

This module formalizes in Lean with standard Lean axioms the trigonometric and hyperbolic sector
estimates, the Hankel-loop contour kernels `contourKernelMinus` and `contourKernelPlus`, the
rectangle residue evaluation `rect_residue_contourKernel`, the vertical-line contour reduction
`vertical_line_minus_eq`, and the Cauchy vertical-ray reduction `cauchy_vertical_ray_eq` for
$J_\mu(x; \lambda)$ when $a = x > 0$.

## Main declarations

* `Papers.arxiv_2111_09623.sq_cpow_eq_cpow_two_mul`,
  `Papers.arxiv_2111_09623.one_div_two_mul_sq_cpow`: slit-plane power identities on
  $\Sigma_{\pi / 2}$.
* `Papers.arxiv_2111_09623.contourKernelMinus`, `Papers.arxiv_2111_09623.contourKernelPlus`,
  `Papers.arxiv_2111_09623.laplaceIntegrand`: contour integrands and differentiability/norm
  estimates on $\{t \in \mathbb{C} : \mathrm{Re}\,t > 0\}$.
* `Papers.arxiv_2111_09623.rect_residue_contourKernel`,
  `Papers.arxiv_2111_09623.vertical_line_minus_eq`,
  `Papers.arxiv_2111_09623.cauchy_vertical_ray_eq`: rectangle residue evaluation and vertical
  integration line limits for real $a = x > 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 2 (``,
  lines 145–150), Section 3 (lines 289–299).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real Interval

namespace Papers.arxiv_2111_09623

/-! ### 1. Slit-Plane Power Identity and Trigonometric / Hyperbolic Bounds -/

/-- On the open right half-plane sector $|\arg a| < \pi / 2$, the principal-branch power
$(a^2)^\mu$ equals $a^{2\mu}$ for every real $\mu$. -/
theorem sq_cpow_eq_cpow_two_mul {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) (μ : ℝ) :
    (a ^ 2) ^ (μ : ℂ) = a ^ ((2 * μ : ℝ) : ℂ) := by
  obtain ⟨_, harg⟩ := Complex.mem_openSector_iff.mp ha
  rw [abs_lt] at harg
  rw [← Complex.cpow_natCast a 2, ← Complex.cpow_mul (μ : ℂ)]
  · congr 1; push_cast; ring
  · simp [Complex.log_im]; linarith
  · simp [Complex.log_im]; linarith

/-- Reciprocal form of `sq_cpow_eq_cpow_two_mul` for the $n = 0$ residue contribution
$1 / (2 a^{2\mu})$ in `` and ``. -/
theorem one_div_two_mul_sq_cpow {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) (μ : ℝ) :
    1 / (2 * (a ^ 2) ^ (μ : ℂ)) = 1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) := by
  rw [sq_cpow_eq_cpow_two_mul ha μ]

/-- Lower bound $|\sinh(\mathrm{Re}\,z)| \le \|\sinh z\|$ for $z \in \mathbb{C}$. -/
lemma abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  have h2 : (2 : ℝ) * |Real.sinh z.re| ≤ 2 * ‖Complex.sinh z‖ := by
    rw [Real.sinh_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_div_cancel₀ _ two_ne_zero]
    have hcs : (2 : ℂ) * Complex.sinh z = Complex.exp z - Complex.exp (-z) := by
      rw [Complex.sinh]; ring
    calc |Real.exp z.re - Real.exp (-z.re)|
        = |‖Complex.exp z‖ - ‖Complex.exp (-z)‖| := by simp [Complex.norm_exp]
      _ ≤ ‖Complex.exp z - Complex.exp (-z)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(2 : ℂ) * Complex.sinh z‖ := by rw [hcs]
      _ = 2 * ‖Complex.sinh z‖ := by simp
  linarith

private lemma norm_cosh_le_cosh_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have h2 : 2 * ‖Complex.cosh z‖ ≤ 2 * Real.cosh z.re := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
    have hcs : (2 : ℂ) * Complex.cosh z = Complex.exp z + Complex.exp (-z) := by
      rw [Complex.cosh]; ring
    calc 2 * ‖Complex.cosh z‖
        = ‖(2 : ℂ) * Complex.cosh z‖ := by simp
      _ = ‖Complex.exp z + Complex.exp (-z)‖ := by rw [hcs]
      _ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
      _ = Real.exp z.re + Real.exp (-z.re) := by simp [Complex.norm_exp]
  linarith

private lemma abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have hsin : Complex.sin z = -Complex.I * Complex.sinh (z * Complex.I) := by
    rw [Complex.sinh_mul_I]; ring_nf; rw [Complex.I_sq]; ring
  have hre : (z * Complex.I).re = -z.im := by simp
  calc |Real.sinh z.im|
      = |Real.sinh (-z.im)| := by rw [Real.sinh_neg, abs_neg]
    _ = |Real.sinh (z * Complex.I).re| := by rw [hre]
    _ ≤ ‖Complex.sinh (z * Complex.I)‖ := abs_sinh_re_le_norm_sinh _
    _ = ‖Complex.sin z‖ := by rw [hsin, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- Upper bound $\|\cos z\| \le \cosh(\mathrm{Im}\,z)$ for $z \in \mathbb{C}$. -/
lemma norm_cos_le_cosh_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have hcos : Complex.cos z = Complex.cosh (z * Complex.I) := by rw [Complex.cosh_mul_I]
  have hre : (z * Complex.I).re = -z.im := by simp
  calc ‖Complex.cos z‖
      = ‖Complex.cosh (z * Complex.I)‖ := by rw [hcos]
    _ ≤ Real.cosh (z * Complex.I).re := norm_cosh_le_cosh_re _
    _ = Real.cosh z.im := by rw [hre, Real.cosh_neg]

private lemma real_cosh_mono_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y := by
  set a : ℝ := |x|
  set b : ℝ := |y|
  have ha0 : 0 ≤ a := abs_nonneg x
  have hb0 : 0 ≤ b := abs_nonneg y
  have hcx : Real.cosh x = Real.cosh a := by
    rcases le_or_gt 0 x with hx | hx
    · simp [a, abs_of_nonneg hx]
    · simp [a, abs_of_neg hx, Real.cosh_neg]
  have hcy : Real.cosh y = Real.cosh b := by
    rcases le_or_gt 0 y with hy | hy
    · simp [b, abs_of_nonneg hy]
    · simp [b, abs_of_neg hy, Real.cosh_neg]
  have he1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h
  have he2 : Real.exp (-(a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod1 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod2 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfact : (Real.exp a - Real.exp b) * (1 - Real.exp (-(a + b))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [hcx, hcy, Real.cosh_eq, Real.cosh_eq]
  nlinarith

private lemma half_abs_le_abs_sinh (y : ℝ) : (1 / 2 : ℝ) * |y| ≤ |Real.sinh y| := by
  rcases le_or_gt 0 y with hy | hy
  · have hs : 0 ≤ Real.sinh y := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ y)]
    rw [abs_of_nonneg hy, abs_of_nonneg hs, Real.sinh_eq]
    linarith [Real.add_one_le_exp y, Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
  · have hs : Real.sinh y ≤ 0 := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : y ≤ -y)]
    rw [abs_of_neg hy, abs_of_nonpos hs, Real.sinh_eq]
    linarith [Real.add_one_le_exp (-y), Real.exp_le_one_iff.mpr (by linarith : y ≤ 0)]

/-- Upper bound $\|\sin z\| \le \|z\| \cosh \|z\|$ for $z \in \mathbb{C}$. -/
lemma norm_sin_le_norm_mul_cosh (z : ℂ) : ‖Complex.sin z‖ ≤ ‖z‖ * Real.cosh ‖z‖ := by
  have hftc : ∫ t in (0 : ℝ)..1, z * Complex.cos ((t : ℂ) * z) = Complex.sin z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.sin ((s : ℂ) * z)) (z * Complex.cos ((t : ℂ) * z)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).congr_deriv (by simp)
      have h2 := (Complex.hasDerivAt_sin ((t : ℂ) * z)).comp t h1
      exact h2.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ z * Complex.cos ((t : ℂ) * z)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ z * Complex.cos ((t : ℂ) * z)).intervalIntegrable 0 1
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← hftc]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖z * Complex.cos ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.cosh ‖z‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_cos_le_cosh_im _).trans ?_) (norm_nonneg z)
    refine real_cosh_mono_of_abs_le ?_
    rw [abs_of_nonneg (norm_nonneg z)]
    calc |((t : ℂ) * z).im| ≤ ‖(t : ℂ) * z‖ := Complex.abs_im_le_norm _
      _ = |t| * ‖z‖ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by rw [abs_of_pos ht.1]; exact ht.2) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Upper bound $\|\sinh z\| \le \|z\| \cosh \|z\|$ for $z \in \mathbb{C}$. -/
lemma norm_sinh_le_norm_mul_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ ‖z‖ * Real.cosh ‖z‖ := by
  have hsinh : Complex.sinh z = -Complex.I * Complex.sin (z * Complex.I) := by
    rw [Complex.sin_mul_I]; ring_nf; rw [Complex.I_sq]; ring
  calc ‖Complex.sinh z‖
      = ‖Complex.sin (z * Complex.I)‖ := by rw [hsinh, norm_mul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ ‖z * Complex.I‖ * Real.cosh ‖z * Complex.I‖ := norm_sin_le_norm_mul_cosh _
    _ = ‖z‖ * Real.cosh ‖z‖ := by simp

/-- Upper bound $\|\sin z - z\| \le \frac{1}{2}\|z\|^3 \cosh \|z\|$ for $z \in \mathbb{C}$. -/
lemma norm_sin_sub_id_le (z : ℂ) :
    ‖Complex.sin z - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 3 * Real.cosh ‖z‖ := by
  have hcos_sub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖Complex.cos ((t : ℂ) * z) - 1‖ ≤ t * (‖z‖ ^ 2 * Real.cosh ‖z‖) := by
    intro t ht0 ht1
    have hftc : ∫ s in (0 : ℝ)..t, -z * Complex.sin ((s : ℂ) * z) =
        Complex.cos ((t : ℂ) * z) - 1 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ Complex.cos ((u : ℂ) * z))
            (-z * Complex.sin ((s : ℂ) * z)) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z s :=
          ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z).congr_deriv (by simp)
        have h2 := (Complex.hasDerivAt_cos ((s : ℂ) * z)).comp s h1
        exact h2.congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s : ℝ ↦ -z * Complex.sin ((s : ℂ) * z)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ ↦ -z * Complex.sin ((s : ℂ) * z)).intervalIntegrable 0 t
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [← hftc]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) t,
        ‖-z * Complex.sin ((s : ℂ) * z)‖ ≤ ‖z‖ ^ 2 * Real.cosh ‖z‖ := by
      intro s hs
      rw [uIoc_of_le ht0] at hs
      rw [norm_mul, norm_neg]
      have hsn : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
        exact mul_le_of_le_one_left (norm_nonneg z) (hs.2.trans ht1)
      calc ‖z‖ * ‖Complex.sin ((s : ℂ) * z)‖
          ≤ ‖z‖ * (‖(s : ℂ) * z‖ * Real.cosh ‖(s : ℂ) * z‖) :=
            mul_le_mul_of_nonneg_left (norm_sin_le_norm_mul_cosh _) (norm_nonneg z)
        _ ≤ ‖z‖ * (‖z‖ * Real.cosh ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsn
                (real_cosh_mono_of_abs_le (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hsn))
                (Real.cosh_pos _).le (norm_nonneg z)) (norm_nonneg z)
        _ = ‖z‖ ^ 2 * Real.cosh ‖z‖ := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr ht0), sub_zero, mul_comm] at hint_le
  have hftc2 : ∫ t in (0 : ℝ)..1, z * (Complex.cos ((t : ℂ) * z) - 1) = Complex.sin z - z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.sin ((s : ℂ) * z) - (s : ℂ) * z)
          (z * (Complex.cos ((t : ℂ) * z) - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).congr_deriv (by simp)
      have h2 := ((Complex.hasDerivAt_sin ((t : ℂ) * z)).comp t h1).sub h1
      exact h2.congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ z * (Complex.cos ((t : ℂ) * z) - 1)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        z * (Complex.cos ((t : ℂ) * z) - 1)).intervalIntegrable 0 1
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← hftc2]
  have hint1 :
      IntervalIntegrable
        (fun t : ℝ ↦ ‖z * (Complex.cos ((t : ℂ) * z) - 1)‖) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      ‖z * (Complex.cos ((t : ℂ) * z) - 1)‖).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * (‖z‖ ^ 3 * Real.cosh ‖z‖)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  calc ‖∫ t in (0 : ℝ)..1, z * (Complex.cos ((t : ℂ) * z) - 1)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖z * (Complex.cos ((t : ℂ) * z) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, t * (‖z‖ ^ 3 * Real.cosh ‖z‖) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
        rw [norm_mul]
        calc ‖z‖ * ‖Complex.cos ((t : ℂ) * z) - 1‖
            ≤ ‖z‖ * (t * (‖z‖ ^ 2 * Real.cosh ‖z‖)) :=
              mul_le_mul_of_nonneg_left (hcos_sub t ht.1 ht.2) (norm_nonneg z)
          _ = t * (‖z‖ ^ 3 * Real.cosh ‖z‖) := by ring
    _ = (1 / 2 : ℝ) * ‖z‖ ^ 3 * Real.cosh ‖z‖ := by
        rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring

/-- Upper bound $\|e^z - 1\| \le \|z\| e^{\|z\|}$ for $z \in \mathbb{C}$. -/
lemma norm_exp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hftc : ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) = Complex.exp z - 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).congr_deriv (by simp)
      have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * z)).comp t h1
      exact h2.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z)).intervalIntegrable 0 1
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← hftc]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = |t| * ‖z‖ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by rw [abs_of_pos ht.1]; exact ht.2) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Uniform lower bound $\frac{\pi}{4}\|\varepsilon + i y\| \le \|\sin(\pi(\varepsilon + i y))\|$
for $0 < \varepsilon \le 1 / 16$ and $y \in \mathbb{R}$. -/
lemma quarter_pi_mul_norm_le_norm_sin_pi_mul {ε y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    (Real.pi / 4) * ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I))‖ := by
  set z : ℂ := (ε : ℂ) + (y : ℂ) * Complex.I
  have hz_norm_sq : ‖z‖ ^ 2 = ε ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
  rcases le_or_gt ε |y| with hy | hy
  · have hnorm_le : ‖z‖ ≤ 2 * |y| := by
      have hsq : ‖z‖ ^ 2 ≤ (2 * |y|) ^ 2 := by
        rw [hz_norm_sq]; nlinarith [sq_abs y, abs_nonneg y]
      nlinarith [norm_nonneg z, abs_nonneg y]
    have him : ((Real.pi : ℂ) * z).im = Real.pi * y := by simp [z]
    calc (Real.pi / 4) * ‖z‖
        ≤ (Real.pi / 4) * (2 * |y|) := by gcongr
      _ = (1 / 2 : ℝ) * |Real.pi * y| := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring
      _ ≤ |Real.sinh (Real.pi * y)| := half_abs_le_abs_sinh _
      _ = |Real.sinh ((Real.pi : ℂ) * z).im| := by rw [him]
      _ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := abs_sinh_im_le_norm_sin _
  · have hnorm_le : ‖z‖ ≤ 2 * ε := by
      have hsq : ‖z‖ ^ 2 ≤ (2 * ε) ^ 2 := by
        rw [hz_norm_sq]; nlinarith [sq_abs y, abs_nonneg y]
      nlinarith [norm_nonneg z]
    set w : ℂ := (Real.pi : ℂ) * z
    have hw_norm : ‖w‖ = Real.pi * ‖z‖ := by
      simp [w, Complex.norm_real, abs_of_pos Real.pi_pos]
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hw_lt : ‖w‖ ≤ 1 / 2 := by
      rw [hw_norm]; nlinarith [norm_nonneg z]
    have hcosh_le : Real.cosh ‖w‖ ≤ 3 := by
      have h1 : Real.cosh ‖w‖ ≤ Real.cosh 1 :=
        real_cosh_mono_of_abs_le
          (by rw [abs_of_nonneg (norm_nonneg w), abs_of_pos zero_lt_one]; linarith)
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hlin : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-1 / 2 : ℝ)]
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; congr 1; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexp2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      rw [Real.cosh_eq, Real.cosh_eq] at h1
      rw [Real.cosh_eq]; linarith
    have hdiff : ‖Complex.sin w - w‖ ≤ (1 / 2) * ‖w‖ := by
      have h1 := norm_sin_sub_id_le w
      have hw2 : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
      calc ‖Complex.sin w - w‖
          ≤ (1 / 2) * ‖w‖ ^ 3 * Real.cosh ‖w‖ := h1
        _ = (1 / 2) * (‖w‖ ^ 2 * Real.cosh ‖w‖) * ‖w‖ := by ring
        _ ≤ (1 / 2) * ((1 / 4) * 3) * ‖w‖ := by gcongr
        _ ≤ (1 / 2) * ‖w‖ := by nlinarith [norm_nonneg w]
    have htri : ‖w‖ ≤ ‖Complex.sin w‖ + ‖Complex.sin w - w‖ := by
      calc ‖w‖ = ‖Complex.sin w - (Complex.sin w - w)‖ := by ring_nf
        _ ≤ ‖Complex.sin w‖ + ‖Complex.sin w - w‖ := norm_sub_le _ _
    rw [hw_norm] at htri hdiff
    nlinarith [Real.pi_pos, norm_nonneg z]

/-- Lower bound $\sinh(\pi |\mathrm{Im}\,z|) \le \|\sin(\pi z)\|$ for $z \in \mathbb{C}$. -/
lemma sinh_pi_mul_abs_im_le_norm_sin_pi_mul (z : ℂ) :
    Real.sinh (Real.pi * |z.im|) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
  have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
  have habs : Real.sinh (Real.pi * |z.im|) = |Real.sinh (Real.pi * z.im)| := by
    rcases le_or_gt 0 z.im with hy | hy
    · have hs : 0 ≤ Real.sinh (Real.pi * z.im) := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] :
          -(Real.pi * z.im) ≤ Real.pi * z.im)]
      rw [abs_of_nonneg hy, abs_of_nonneg hs]
    · have hs : Real.sinh (Real.pi * z.im) ≤ 0 := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] :
          Real.pi * z.im ≤ -(Real.pi * z.im))]
      rw [abs_of_neg hy, abs_of_nonpos hs, ← Real.sinh_neg, mul_neg]
  rw [habs, ← him]
  exact abs_sinh_im_le_norm_sin _

/-- Lower bound $\frac{1}{4} e^y \le \sinh y$ for $y \ge 1$. -/
lemma quarter_exp_le_sinh {y : ℝ} (hy : 1 ≤ y) :
    (1 / 4 : ℝ) * Real.exp y ≤ Real.sinh y := by
  have he1 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have he2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]; linarith

/-! ### 2. Rectangle Residue Evaluation and Vertical-Line Reduction for Real $a = x > 0$ -/

/-- Hankel contour kernel $\frac{e^{-\lambda t}}{\sin(\pi t) (t^2 + x^2)^\mu}$ for
$S_\mu^-(x; \lambda)$ (``). -/
@[expose] def contourKernelMinus (μ x lam : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(lam : ℂ) * t) /
    (Complex.sin ((Real.pi : ℂ) * t) * (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))

/-- Unfolding formula for `contourKernelMinus`. -/
theorem contourKernelMinus_def (μ x lam : ℝ) (t : ℂ) :
    contourKernelMinus μ x lam t =
      Complex.exp (-(lam : ℂ) * t) /
        (Complex.sin ((Real.pi : ℂ) * t) * (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := rfl

/-- Hankel contour kernel $\frac{\cos(\pi t) e^{-\lambda t}}{\sin(\pi t) (t^2 + x^2)^\mu}$ for
$S_\mu^+(x; \lambda)$ (Section 3). -/
@[expose] def contourKernelPlus (μ x lam : ℝ) (t : ℂ) : ℂ :=
  Complex.cos ((Real.pi : ℂ) * t) * Complex.exp (-(lam : ℂ) * t) /
    (Complex.sin ((Real.pi : ℂ) * t) * (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))

/-- Unfolding formula for `contourKernelPlus`. -/
theorem contourKernelPlus_def (μ x lam : ℝ) (t : ℂ) :
    contourKernelPlus μ x lam t =
      Complex.cos ((Real.pi : ℂ) * t) * Complex.exp (-(lam : ℂ) * t) /
        (Complex.sin ((Real.pi : ℂ) * t) * (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := rfl

/-- For $\mathrm{Re}\,t > 0$ and $x \in \mathbb{R}$, $t^2 + x^2$ lies in `Complex.slitPlane`. -/
lemma sq_add_ofReal_sq_mem_slitPlane {x : ℝ} {t : ℂ} (ht : 0 < t.re) :
    t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := by
  have h := norm_sq_add_sq_mem_slitPlane ht x
  rwa [add_comm] at h

/-- Characterization of zeros of $\sin(\pi t)$ as integers $t \in \mathbb{Z}$. -/
lemma sin_pi_mul_eq_zero_iff (t : ℂ) :
    Complex.sin ((Real.pi : ℂ) * t) = 0 ↔ ∃ n : ℤ, t = (n : ℂ) := by
  rw [Complex.sin_eq_zero_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ hpi
    linear_combination hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩

/-- Complex differentiability of `contourKernelMinus` on the right half-plane minus $\mathbb{Z}$. -/
lemma differentiableOn_contourKernelMinus {μ x lam : ℝ} :
    DifferentiableOn ℂ (contourKernelMinus μ x lam)
      ({t : ℂ | 0 < t.re} \ {t : ℂ | Complex.sin ((Real.pi : ℂ) * t) = 0}) := by
  intro t ht
  have hsp : t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane ht.1
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := ht.2
  have hpow_ne : (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-(lam : ℂ) * z)) t :=
    (differentiableAt_id.const_mul _).cexp
  have hden : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) t :=
    (differentiableAt_id.const_mul _).csin.mul
      (((differentiableAt_id.pow 2).add_const _).cpow_const hsp)
  exact (hnum.div hden (mul_ne_zero hsin_ne hpow_ne)).differentiableWithinAt

/-- Complex differentiability of `contourKernelPlus` on the right half-plane minus $\mathbb{Z}$. -/
lemma differentiableOn_contourKernelPlus {μ x lam : ℝ} :
    DifferentiableOn ℂ (contourKernelPlus μ x lam)
      ({t : ℂ | 0 < t.re} \ {t : ℂ | Complex.sin ((Real.pi : ℂ) * t) = 0}) := by
  intro t ht
  have hsp : t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane ht.1
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := ht.2
  have hpow_ne : (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z) * Complex.exp (-(lam : ℂ) * z)) t :=
    (differentiableAt_id.const_mul _).ccos.mul ((differentiableAt_id.const_mul _).cexp)
  have hden : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z) * (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) t :=
    (differentiableAt_id.const_mul _).csin.mul
      (((differentiableAt_id.pow 2).add_const _).cpow_const hsp)
  exact (hnum.div hden (mul_ne_zero hsin_ne hpow_ne)).differentiableWithinAt

private lemma complex_cos_pi_mul_natCast (n : ℕ) :
    Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show (Real.pi : ℂ) * (n : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Real.cos_nat_mul_pi, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]

private lemma tendsto_sub_div_sin_pi_mul (n : ℕ) :
    Tendsto (fun z : ℂ ↦ (z - (n : ℂ)) / Complex.sin ((Real.pi : ℂ) * z))
      (𝓝[≠] (n : ℂ)) (𝓝 ((-1 : ℂ) ^ n / (Real.pi : ℂ))) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos_n : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n :=
    complex_cos_pi_mul_natCast n
  have hsin_n : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
    rw [mul_comm, Complex.sin_nat_mul_pi]
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z))
      ((Real.pi : ℂ) * (-1 : ℂ) ^ n) (n : ℂ) := by
    have h1 := ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * (n : ℂ))).comp (n : ℂ)
      ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)))
    refine h1.congr_deriv ?_
    rw [hcos_n]; ring
  have hslope := hd.tendsto_slope_zero
  have hsub_tend : Tendsto (fun z : ℂ ↦ z - (n : ℂ)) (𝓝[≠] (n : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_sub_right (n : ℂ)).tendsto (n : ℂ)).mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [sub_self]))
      (by
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ (n : ℂ))
        exact sub_ne_zero.mpr hz)
  have hne1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hne2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hlim_inv : ((Real.pi : ℂ) * (-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n / (Real.pi : ℂ) := by
    rw [div_eq_mul_inv, mul_inv, mul_comm]
    congr 1
    exact inv_eq_of_mul_eq_one_right hne2
  have hinv_tend := hlim_inv ▸ (hslope.comp hsub_tend).inv₀ (mul_ne_zero hpi_ne hne1)
  refine hinv_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  dsimp only [Function.comp_apply, slope_def_field]
  rw [add_sub_cancel, hsin_n, sub_zero, smul_eq_mul, mul_inv, inv_inv, mul_comm,
    div_eq_mul_inv, mul_comm]

private lemma meromorphicAt_and_residue_contourKernelMinus {μ x lam : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 1 ≤ n) :
    MeromorphicAt (contourKernelMinus μ x lam) (n : ℂ) ∧
      TauCeti.Contour.residue (contourKernelMinus μ x lam) (n : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermMinus μ (x : ℂ) lam n := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hsp : (n : ℂ) ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane :=
    natCast_sq_add_sq_mem_slitPlane ha_sec n
  have hpow_ne : ((n : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  let g : ℂ → ℂ := fun z ↦
    Complex.exp (-(lam : ℂ) * z) / (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)
  have hg_diff : DifferentiableAt ℂ g (n : ℂ) :=
    ((differentiableAt_id.const_mul _).cexp).div
      (((differentiableAt_id.pow 2).add_const _).cpow_const hsp) hpow_ne
  have htend : Tendsto (fun z : ℂ ↦ (z - (n : ℂ)) * contourKernelMinus μ x lam z)
      (𝓝[≠] (n : ℂ)) (𝓝 ((1 / (Real.pi : ℂ)) * mathieuExpTermMinus μ (x : ℂ) lam n)) := by
    have hprod := (tendsto_sub_div_sin_pi_mul n).mul
      (hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hlim_eq : ((-1 : ℂ) ^ n / (Real.pi : ℂ)) * g (n : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermMinus μ (x : ℂ) lam n := by
      dsimp only [g]; rw [mathieuExpTermMinus_def]; ring
    rw [hlim_eq] at hprod
    refine hprod.congr fun z ↦ ?_
    dsimp only [contourKernelMinus, g]; ring
  have hd_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), DifferentiableAt ℂ (contourKernelMinus μ x lam) z := by
    have hsin_ne_ev : ∀ᶠ z in 𝓝[≠] (n : ℂ), Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      have hcont := (tendsto_sub_div_sin_pi_mul n).eventually_ne
        (div_ne_zero (pow_ne_zero n (by norm_num)) hpi_ne)
      filter_upwards [hcont] with z hz hsin0
      apply hz; rw [hsin0, div_zero]
    have hre_ev : ∀ᶠ z in 𝓝[≠] (n : ℂ), 0 < z.re := by
      have hpos : (0 : ℝ) < (n : ℂ).re := by
        simp only [Complex.natCast_re, Nat.cast_pos]; exact hn
      exact nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {z : ℂ | Complex.sin ((Real.pi : ℂ) * z) = 0}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff
        (isClosed_eq (Complex.continuous_sin.comp (continuous_const.mul continuous_id))
          continuous_const)
    filter_upwards [hre_ev, hsin_ne_ev] with z hz_re hz_sin
    exact (differentiableOn_contourKernelMinus z ⟨hz_re, hz_sin⟩).differentiableAt
      (hopen.mem_nhds ⟨hz_re, hz_sin⟩)
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd_nhds htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

private lemma meromorphicAt_and_residue_contourKernelPlus {μ x lam : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 1 ≤ n) :
    MeromorphicAt (contourKernelPlus μ x lam) (n : ℂ) ∧
      TauCeti.Contour.residue (contourKernelPlus μ x lam) (n : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermPlus μ (x : ℂ) lam n := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hsp : (n : ℂ) ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane :=
    natCast_sq_add_sq_mem_slitPlane ha_sec n
  have hpow_ne : ((n : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  let g : ℂ → ℂ := fun z ↦
    Complex.cos ((Real.pi : ℂ) * z) * Complex.exp (-(lam : ℂ) * z) / (z ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)
  have hg_diff : DifferentiableAt ℂ g (n : ℂ) :=
    ((differentiableAt_id.const_mul _).ccos.mul ((differentiableAt_id.const_mul _).cexp)).div
      (((differentiableAt_id.pow 2).add_const _).cpow_const hsp) hpow_ne
  have hcos_n : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n :=
    complex_cos_pi_mul_natCast n
  have htend : Tendsto (fun z : ℂ ↦ (z - (n : ℂ)) * contourKernelPlus μ x lam z)
      (𝓝[≠] (n : ℂ)) (𝓝 ((1 / (Real.pi : ℂ)) * mathieuExpTermPlus μ (x : ℂ) lam n)) := by
    have hprod := (tendsto_sub_div_sin_pi_mul n).mul
      (hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hlim_eq : ((-1 : ℂ) ^ n / (Real.pi : ℂ)) * g (n : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermPlus μ (x : ℂ) lam n := by
      dsimp only [g]
      rw [hcos_n, mathieuExpTermPlus_def]
      have hne2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc ((-1 : ℂ) ^ n / (Real.pi : ℂ)) *
              ((-1 : ℂ) ^ n * Complex.exp (-(lam : ℂ) * (n : ℂ)) /
                ((n : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (1 / (Real.pi : ℂ)) *
              (Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := by
            ring
        _ = (1 / (Real.pi : ℂ)) *
              (Complex.exp (-(lam : ℂ) * (n : ℂ)) / ((n : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := by
            rw [hne2, one_mul]
    rw [hlim_eq] at hprod
    refine hprod.congr fun z ↦ ?_
    dsimp only [contourKernelPlus, g]; ring
  have hd_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), DifferentiableAt ℂ (contourKernelPlus μ x lam) z := by
    have hsin_ne_ev : ∀ᶠ z in 𝓝[≠] (n : ℂ), Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      have hcont := (tendsto_sub_div_sin_pi_mul n).eventually_ne
        (div_ne_zero (pow_ne_zero n (by norm_num)) hpi_ne)
      filter_upwards [hcont] with z hz hsin0
      apply hz; rw [hsin0, div_zero]
    have hre_ev : ∀ᶠ z in 𝓝[≠] (n : ℂ), 0 < z.re := by
      have hpos : (0 : ℝ) < (n : ℂ).re := by
        simp only [Complex.natCast_re, Nat.cast_pos]; exact hn
      exact nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {z : ℂ | Complex.sin ((Real.pi : ℂ) * z) = 0}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff
        (isClosed_eq (Complex.continuous_sin.comp (continuous_const.mul continuous_id))
          continuous_const)
    filter_upwards [hre_ev, hsin_ne_ev] with z hz_re hz_sin
    exact (differentiableOn_contourKernelPlus z ⟨hz_re, hz_sin⟩).differentiableAt
      (hopen.mem_nhds ⟨hz_re, hz_sin⟩)
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd_nhds htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

/-- Rectangle residue evaluation for `contourKernelMinus` and `contourKernelPlus` enclosing poles
at $t = 1, \ldots, N$. -/
lemma rect_residue_contourKernel {μ x lam ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx : 0 < x) (hM : 1 < M) (N : ℕ) :
    ((∫ u : ℝ in ε..((N : ℝ) + 1 / 2),
          contourKernelMinus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
        (∫ u : ℝ in ε..((N : ℝ) + 1 / 2),
          contourKernelMinus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-M)..M,
          contourKernelMinus μ x lam (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-M)..M,
          contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)) =
      2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermMinus μ (x : ℂ) lam (k + 1)) ∧
    ((∫ u : ℝ in ε..((N : ℝ) + 1 / 2),
          contourKernelPlus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
        (∫ u : ℝ in ε..((N : ℝ) + 1 / 2),
          contourKernelPlus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-M)..M,
          contourKernelPlus μ x lam (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-M)..M,
          contourKernelPlus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)) =
      2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1)) := by
  let z₀ : ℂ := (ε : ℂ) + (-M : ℂ) * Complex.I
  let w₀ : ℂ := (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (M : ℂ) * Complex.I
  have hz₀_re : z₀.re = ε := by simp [z₀]
  have hz₀_im : z₀.im = -M := by simp [z₀]
  have hw₀_re : w₀.re = (N : ℝ) + 1 / 2 := by simp [w₀]
  have hw₀_im : w₀.im = M := by simp [w₀]
  let S : Finset ℂ := (Finset.range N).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))
  let Ω : Set ℂ := Ioo (ε / 2) ((N : ℝ) + 3 / 4) ×ℂ univ
  have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_univ
  have hΩ_star : StarConvex ℝ (((N : ℝ) + 1 / 2 : ℝ) : ℂ) Ω := by
    intro w hw a b ha hb hab
    rw [Complex.mem_reProdIm] at hw ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine ⟨convex_Ioo (ε / 2) ((N : ℝ) + 3 / 4) ?_ hw.1 ha hb hab, trivial⟩
    simp only [mem_Ioo]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by linarith⟩
  have hS_rect : ∀ s ∈ S, s ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range] at hk
    rw [Complex.mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    · simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
      have hle : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
      linarith
    · simp; linarith
    · simp; linarith
  have hS_Ω : ∀ s ∈ S, s ∈ Ω := by
    intro s hs
    have hr := hS_rect s hs
    rw [Complex.mem_reProdIm, hz₀_re, hw₀_re] at hr
    rw [Complex.mem_reProdIm]
    exact ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, trivial⟩
  have hrect_Ω : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∈ Ω := by
    intro t _
    have hm := Complex.rectBoundary_mem_rectangle (z := z₀) (w := w₀) t
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N]), hz₀_re, hw₀_re] at hm
    rw [Complex.mem_reProdIm]
    exact ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, trivial⟩
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (↑S : Set ℂ) := by
    intro t _ htS
    have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
    have hint : Complex.rectBoundary z₀ w₀ t ∈ interior (Complex.Rectangle z₀ w₀) := by
      rw [Complex.interior_rectangle (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)]
      exact hS_rect _ (Finset.mem_coe.mp htS)
    exact disjoint_left.1 disjoint_interior_frontier hint hfr
  have hΩ_off_sub : Ω \ (↑S : Set ℂ) ⊆
      {t : ℂ | 0 < t.re} \ {t : ℂ | Complex.sin ((Real.pi : ℂ) * t) = 0} := by
    intro t ht
    rw [Set.mem_sdiff, Complex.mem_reProdIm, mem_Ioo] at ht
    refine ⟨(half_pos hε0).trans ht.1.1.1, fun hsin0 ↦ ht.2 ?_⟩
    obtain ⟨n, hn⟩ := (sin_pi_mul_eq_zero_iff t).mp hsin0
    subst hn
    simp only [Complex.intCast_re, mem_univ, and_true] at ht
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℝ) < (n : ℝ) := (half_pos hε0).trans ht.1.1
      exact_mod_cast this
    have hn_lt : n < (N : ℤ) + 1 := by
      have : (n : ℝ) < (N : ℝ) + 3 / 4 := ht.1.2
      exact_mod_cast (by linarith : (n : ℝ) < (N : ℝ) + 1)
    lift n to ℕ using (by omega)
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq]; norm_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinj : Set.InjOn (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) ↑(Finset.range N) := fun a _ b _ h ↦ by
    have := Nat.cast_injective (R := ℂ) h; omega
  have hwind_sum_minus :
      2 * (Real.pi : ℂ) * Complex.I *
          ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue (contourKernelMinus μ x lam) s =
        2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermMinus μ (x : ℂ) lam (k + 1) := by
    rw [Finset.sum_image hinj]
    have hterm : ∀ k ∈ Finset.range N,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ((k + 1 : ℕ) : ℂ) *
          TauCeti.Contour.residue (contourKernelMinus μ x lam) ((k + 1 : ℕ) : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermMinus μ (x : ℂ) lam (k + 1) := by
      intro k hk
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
        (hS_rect _ (Finset.mem_image_of_mem _ hk)), one_mul,
        (meromorphicAt_and_residue_contourKernelMinus hx (by omega : 1 ≤ k + 1)).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp [hpi_ne]
  have hwind_sum_plus :
      2 * (Real.pi : ℂ) * Complex.I *
          ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue (contourKernelPlus μ x lam) s =
        2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermPlus μ (x : ℂ) lam (k + 1) := by
    rw [Finset.sum_image hinj]
    have hterm : ∀ k ∈ Finset.range N,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ((k + 1 : ℕ) : ℂ) *
          TauCeti.Contour.residue (contourKernelPlus μ x lam) ((k + 1 : ℕ) : ℂ) =
        (1 / (Real.pi : ℂ)) * mathieuExpTermPlus μ (x : ℂ) lam (k + 1) := by
      intro k hk
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
        (hS_rect _ (Finset.mem_image_of_mem _ hk)), one_mul,
        (meromorphicAt_and_residue_contourKernelPlus hx (by omega : 1 ≤ k + 1)).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp [hpi_ne]
  have hfr_off : frontier (Complex.Rectangle z₀ w₀) ⊆ Ω \ (↑S : Set ℂ) := by
    rw [← Complex.image_rectBoundary]
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num)] at hrect_Ω hoff
    exact ⟨hrect_Ω t ht, hoff t ht⟩
  have hclosed : Complex.rectBoundary z₀ w₀ 0 = Complex.rectBoundary z₀ w₀ 4 :=
    (Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm
  constructor
  · have hres := TauCeti.Contour.classicalResidueTheorem_starConvex hΩ_star hΩ_open
      (differentiableOn_contourKernelMinus.mono hΩ_off_sub)
      (fun s hs _ ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
        exact (meromorphicAt_and_residue_contourKernelMinus (μ := μ) (lam := lam) hx (by omega)).1)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀) hrect_Ω hclosed hoff
    rw [Complex.integral_rectBoundary
      ((differentiableOn_contourKernelMinus.mono hΩ_off_sub).continuousOn.mono hfr_off),
      hz₀_re, hw₀_re, hz₀_im, hw₀_im, smul_eq_mul, smul_eq_mul] at hres
    simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using hres.trans hwind_sum_minus
  · have hres := TauCeti.Contour.classicalResidueTheorem_starConvex hΩ_star hΩ_open
      (differentiableOn_contourKernelPlus.mono hΩ_off_sub)
      (fun s hs _ ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
        exact (meromorphicAt_and_residue_contourKernelPlus (μ := μ) (lam := lam) hx (by omega)).1)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀) hrect_Ω hclosed hoff
    rw [Complex.integral_rectBoundary
      ((differentiableOn_contourKernelPlus.mono hΩ_off_sub).continuousOn.mono hfr_off),
      hz₀_re, hw₀_re, hz₀_im, hw₀_im, smul_eq_mul, smul_eq_mul] at hres
    simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using hres.trans hwind_sum_plus

/-- Reciprocal slit-plane bound $\|(t^2 + x^2)^{-\mu}\| \le (\mathrm{Re}\,t \cdot \|t\|)^{-\mu}$
for $\mu > 0$, $\mathrm{Re}\,t > 0$, and $x \in \mathbb{R}$. -/
lemma norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos {μ x : ℝ} (hμ0 : 0 < μ)
    {t : ℂ} (ht : 0 < t.re) :
    ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ (t.re * ‖t‖) ^ (-μ) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at ht
  have hlow_pos : 0 < t.re * ‖t‖ := mul_pos ht htn
  have hlow : t.re * ‖t‖ ≤ ‖t ^ 2 + (x : ℂ) ^ 2‖ := by
    simpa [add_comm] using re_mul_norm_le_norm_sq_add_sq t x
  have hne : t ^ 2 + (x : ℂ) ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero (sq_add_ofReal_sq_mem_slitPlane ht)
  rw [norm_inv, Complex.norm_cpow_real, ← Real.rpow_neg (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)

/-- Exponential tail bound for `contourKernelMinus` when $|\mathrm{Im}\,t| \ge 1$. -/
lemma norm_contourKernelMinus_le_of_abs_im_ge_one {μ x lam : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam) {t : ℂ} (ht_re : 0 < t.re) (ht_im : 1 ≤ |t.im|) :
    ‖contourKernelMinus μ x lam t‖ ≤
      4 * (t.re * ‖t‖) ^ (-μ) * Real.exp (-Real.pi * |t.im|) := by
  have hpi_im : 1 ≤ Real.pi * |t.im| := by nlinarith [Real.pi_gt_three]
  have hsin_lb : (1 / 4 : ℝ) * Real.exp (Real.pi * |t.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * t)‖ :=
    (quarter_exp_le_sinh hpi_im).trans (sinh_pi_mul_abs_im_le_norm_sin_pi_mul t)
  have hexp_le : ‖Complex.exp (-(lam : ℂ) * t)‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-(lam : ℂ) * t).re = -lam * t.re by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow_le := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0 ht_re
  rw [contourKernelMinus, div_eq_mul_inv, mul_inv, mul_comm
    (Complex.sin ((Real.pi : ℂ) * t))⁻¹ _, ← mul_assoc, norm_mul, norm_mul]
  have hsin_inv : ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
      4 * Real.exp (-Real.pi * |t.im|) := by
    rw [norm_inv, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    have h4 : (4 / Real.exp (Real.pi * |t.im|))⁻¹ =
        (1 / 4 : ℝ) * Real.exp (Real.pi * |t.im|) := by
      rw [inv_div]; ring
    linarith
  calc ‖Complex.exp (-(lam : ℂ) * t)‖ * ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ *
          ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖
      ≤ 1 * (t.re * ‖t‖) ^ (-μ) * (4 * Real.exp (-Real.pi * |t.im|)) := by gcongr
    _ = 4 * (t.re * ‖t‖) ^ (-μ) * Real.exp (-Real.pi * |t.im|) := by ring

/-- Uniform bound for `contourKernelPlus` when $|\mathrm{Im}\,t| \ge 1$. -/
lemma norm_contourKernelPlus_le_of_abs_im_ge_one {μ x lam : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam) {t : ℂ} (ht_re : 0 < t.re) (ht_im : 1 ≤ |t.im|) :
    ‖contourKernelPlus μ x lam t‖ ≤ 4 * (t.re * ‖t‖) ^ (-μ) := by
  have hpi_im : 1 ≤ Real.pi * |t.im| := by nlinarith [Real.pi_gt_three]
  have hsin_lb : (1 / 4 : ℝ) * Real.exp (Real.pi * |t.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * t)‖ :=
    (quarter_exp_le_sinh hpi_im).trans (sinh_pi_mul_abs_im_le_norm_sin_pi_mul t)
  have hcos_ub : ‖Complex.cos ((Real.pi : ℂ) * t)‖ ≤ Real.exp (Real.pi * |t.im|) := by
    have him : ((Real.pi : ℂ) * t).im = Real.pi * t.im := by simp
    refine (norm_cos_le_cosh_im _).trans ?_
    rw [him, Real.cosh_eq]
    have h1 : Real.exp (Real.pi * t.im) ≤ Real.exp (Real.pi * |t.im|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi * t.im)) ≤ Real.exp (Real.pi * |t.im|) :=
      Real.exp_le_exp.mpr (by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
    linarith
  have hexp_le : ‖Complex.exp (-(lam : ℂ) * t)‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-(lam : ℂ) * t).re = -lam * t.re by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow_le := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0 ht_re
  rw [contourKernelPlus, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]
  have hsin_inv : ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
      4 * Real.exp (-Real.pi * |t.im|) := by
    rw [norm_inv, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    have h4 : (4 / Real.exp (Real.pi * |t.im|))⁻¹ =
        (1 / 4 : ℝ) * Real.exp (Real.pi * |t.im|) := by
      rw [inv_div]; ring
    linarith
  calc ‖Complex.cos ((Real.pi : ℂ) * t)‖ * ‖Complex.exp (-(lam : ℂ) * t)‖ *
          (‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
            ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖)
      ≤ Real.exp (Real.pi * |t.im|) * 1 *
          ((4 * Real.exp (-Real.pi * |t.im|)) * (t.re * ‖t‖) ^ (-μ)) := by gcongr
    _ = 4 * (t.re * ‖t‖) ^ (-μ) *
          (Real.exp (Real.pi * |t.im|) * Real.exp (-Real.pi * |t.im|)) := by ring
    _ = 4 * (t.re * ‖t‖) ^ (-μ) := by
          rw [← Real.exp_add, show Real.pi * |t.im| + -Real.pi * |t.im| = 0 by ring,
            Real.exp_zero, mul_one]

/-- Integrability of $y \mapsto e^{-\pi |y|}$ on $\mathbb{R}$. -/
lemma integrable_exp_neg_pi_mul_abs :
    Integrable (fun y : ℝ ↦ Real.exp (-Real.pi * |y|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (Real.pi * y)) (Iio 0) := by
      have h2 := integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 0
      simpa [neg_mul] using h2.comp_neg
    have h1' : IntegrableOn (fun y : ℝ ↦ Real.exp (Real.pi * y)) (Iic 0) :=
      (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr h1
    refine h1'.congr_fun (fun y (hy : y ≤ 0) ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hy]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 0).congr_fun
      (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hy]

/-- Integrability of `contourKernelMinus` along a vertical line $\mathrm{Re}\,t = u > 0$
avoiding integers. -/
lemma integrable_vertical_contourKernelMinus {μ x lam u : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam) (hu : 0 < u) (hu_not_int : ∀ n : ℤ, u ≠ (n : ℝ)) :
    Integrable (fun y : ℝ ↦ contourKernelMinus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  have hcont : Continuous
      (fun y : ℝ ↦ contourKernelMinus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)) := by
    refine ContinuousOn.comp_continuous differentiableOn_contourKernelMinus.continuousOn
      (by fun_prop) fun y ↦ ⟨by simp [hu], fun hsin0 ↦ ?_⟩
    obtain ⟨n, hn⟩ := (sin_pi_mul_eq_zero_iff _).mp hsin0
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.intCast_re] at hre
    exact hu_not_int n hre
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.norm.continuousOn (s := Icc (-1) 1))
  let C : ℝ := max (max M₀ 0) (4 * u ^ (-μ))
  have hC_pos : 0 ≤ C := (le_max_right M₀ 0).trans (le_max_left (max M₀ 0) (4 * u ^ (-μ)))
  refine ((integrable_exp_neg_pi_mul_abs.const_mul (C * Real.exp Real.pi))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rcases le_or_gt |y| 1 with hy1 | hy1
  · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1
    have h1 : ‖contourKernelMinus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C :=
      (norm_norm _).symm.trans_le
        ((hM₀ y hy_mem).trans ((le_max_left M₀ 0).trans (le_max_left (max M₀ 0) (4 * u ^ (-μ)))))
    have h2 : 1 ≤ Real.exp Real.pi * Real.exp (-Real.pi * |y|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc ‖contourKernelMinus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * 1 := by linarith
      _ ≤ C * (Real.exp Real.pi * Real.exp (-Real.pi * |y|)) :=
          mul_le_mul_of_nonneg_left h2 hC_pos
      _ = C * Real.exp Real.pi * Real.exp (-Real.pi * |y|) := by ring
  · set t : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have ht_re : t.re = u := by simp [t]
    have ht_im : t.im = y := by simp [t]
    have ht_norm : 1 ≤ ‖t‖ := by
      calc (1 : ℝ) ≤ |y| := hy1.le
        _ = |t.im| := by rw [ht_im]
        _ ≤ ‖t‖ := Complex.abs_im_le_norm t
    have hbd := norm_contourKernelMinus_le_of_abs_im_ge_one (x := x) hμ0 hlam
      (by rw [ht_re]; exact hu) (by rw [ht_im]; exact hy1.le)
    rw [ht_re, ht_im] at hbd
    have hpow : (u * ‖t‖) ^ (-μ) ≤ u ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos hu (le_mul_of_one_le_right hu.le ht_norm) (by linarith)
    have hexp1 : 1 ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
    have h4C : 4 * u ^ (-μ) ≤ C := le_max_right (max M₀ 0) (4 * u ^ (-μ))
    have hexp_one : Real.exp (-Real.pi * |y|) ≤ 1 * Real.exp (-Real.pi * |y|) := by linarith
    calc ‖contourKernelMinus μ x lam t‖
        ≤ 4 * (u * ‖t‖) ^ (-μ) * Real.exp (-Real.pi * |y|) := hbd
      _ ≤ 4 * u ^ (-μ) * Real.exp (-Real.pi * |y|) := by gcongr
      _ ≤ C * (1 * Real.exp (-Real.pi * |y|)) := by gcongr
      _ ≤ C * (Real.exp Real.pi * Real.exp (-Real.pi * |y|)) := by gcongr
      _ = C * Real.exp Real.pi * Real.exp (-Real.pi * |y|) := by ring

/-- Vanishing of horizontal rectangle sides for `contourKernelMinus` and `contourKernelPlus`
as $M \to \infty$. -/
lemma tendsto_horiz_contourKernel {μ x lam ε s : ℝ} (hμ0 : 0 < μ) (hlam : 0 ≤ lam)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hs : s = 1 ∨ s = -1) (N : ℕ) :
    Tendsto (fun M : ℝ ↦ ∫ u in ε..((N : ℝ) + 1 / 2),
        contourKernelMinus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) ∧
      Tendsto (fun M : ℝ ↦ ∫ u in ε..((N : ℝ) + 1 / 2),
        contourKernelPlus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hle_end : ε ≤ (N : ℝ) + 1 / 2 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  let L : ℝ := ((N : ℝ) + 1 / 2) - ε
  have hL : 0 ≤ L := sub_nonneg.mpr hle_end
  let C : ℝ := L * (4 * ε ^ (-μ))
  have hC : 0 ≤ C := by positivity
  have hrpow_tend : Tendsto (fun M : ℝ ↦ C * M ^ (-μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ (M ^ μ)⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop hμ0).inv_tendsto_atTop
    simpa [C] using (h1.const_mul C).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
      rw [← Real.rpow_neg (by linarith : 0 ≤ M)])
  have hbd_both : ∀ M : ℝ, 1 ≤ M →
      ‖∫ u in ε..((N : ℝ) + 1 / 2),
          contourKernelMinus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)‖ ≤
        C * M ^ (-μ) ∧
      ‖∫ u in ε..((N : ℝ) + 1 / 2),
          contourKernelPlus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)‖ ≤
        C * M ^ (-μ) := by
    intro M hM
    have hpt : ∀ u ∈ uIoc ε ((N : ℝ) + 1 / 2),
        ‖contourKernelMinus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)‖ ≤
          4 * ε ^ (-μ) * M ^ (-μ) ∧
        ‖contourKernelPlus μ x lam ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)‖ ≤
          4 * ε ^ (-μ) * M ^ (-μ) := by
      intro u hu
      rw [uIoc_of_le hle_end] at hu
      set t : ℂ := (u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I
      have ht_re : t.re = u := by simp [t]
      have ht_im : t.im = s * M := by simp [t]
      have ht_absim : |t.im| = M := by
        rw [ht_im, abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)]
      have ht_norm : M ≤ ‖t‖ := by
        calc M = |t.im| := ht_absim.symm
          _ ≤ ‖t‖ := Complex.abs_im_le_norm t
      have hu_pos : 0 < u := hε0.trans hu.1
      have hpow : (u * ‖t‖) ^ (-μ) ≤ ε ^ (-μ) * M ^ (-μ) := by
        calc (u * ‖t‖) ^ (-μ) ≤ (ε * M) ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (mul_le_mul hu.1.le ht_norm (by linarith) hu_pos.le) (by linarith)
          _ = ε ^ (-μ) * M ^ (-μ) := Real.mul_rpow hε0.le (by linarith)
      have hm1 := norm_contourKernelMinus_le_of_abs_im_ge_one (x := x) hμ0 hlam
        (by rw [ht_re]; exact hu_pos) (by rw [ht_absim]; exact hM)
      have hp1 := norm_contourKernelPlus_le_of_abs_im_ge_one (x := x) hμ0 hlam
        (by rw [ht_re]; exact hu_pos) (by rw [ht_absim]; exact hM)
      rw [ht_re, ht_absim] at hm1
      rw [ht_re] at hp1
      have hexp_le : Real.exp (-Real.pi * M) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      constructor
      · calc ‖contourKernelMinus μ x lam t‖
            ≤ 4 * (u * ‖t‖) ^ (-μ) * Real.exp (-Real.pi * M) := hm1
          _ ≤ 4 * (ε ^ (-μ) * M ^ (-μ)) * 1 := by gcongr
          _ = 4 * ε ^ (-μ) * M ^ (-μ) := by ring
      · calc ‖contourKernelPlus μ x lam t‖
            ≤ 4 * (u * ‖t‖) ^ (-μ) := hp1
          _ ≤ 4 * (ε ^ (-μ) * M ^ (-μ)) := by gcongr
          _ = 4 * ε ^ (-μ) * M ^ (-μ) := by ring
    constructor
    · have hi := intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ (hpt u hu).1
      rw [abs_of_nonneg (sub_nonneg.mpr hle_end)] at hi
      exact hi.trans_eq (by dsimp [C, L]; ring)
    · have hi := intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ (hpt u hu).2
      rw [abs_of_nonneg (sub_nonneg.mpr hle_end)] at hi
      exact hi.trans_eq (by dsimp [C, L]; ring)
  constructor
  · refine squeeze_zero_norm' ?_ hrpow_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    exact (hbd_both M hM).1
  · refine squeeze_zero_norm' ?_ hrpow_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    exact (hbd_both M hM).2

/-- Vertical-line contour identity $\sum_{k=0}^\infty S_{\mu,\mathrm{term}}^-(x, \lambda, k+1)
= -\frac{1}{2} \int_{-\infty}^\infty
  \mathrm{contourKernelMinus}(\mu, x, \lambda, \varepsilon + iy)\,dy$
for $0 < \varepsilon < 1 / 2$, $\mu > 0$, $\lambda > 0$, and $x > 0$. -/
theorem vertical_line_minus_eq {μ x lam ε : ℝ} (hμ0 : 0 < μ) (hlam : 0 < lam)
    (hx : 0 < x) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∑' k : ℕ, mathieuExpTermMinus μ (x : ℂ) lam (k + 1)) =
      -(1 / 2 : ℂ) * ∫ y : ℝ, contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I) := by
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
  have hint_eps := integrable_vertical_contourKernelMinus (x := x) hμ0 hlam.le hε0 h_not_int_eps
  have h_stepM : ∀ N : ℕ,
      Complex.I *
          (∫ y : ℝ,
            contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ, contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)) =
      2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermMinus μ (x : ℂ) lam (k + 1) := by
    intro N
    have hint_N := integrable_vertical_contourKernelMinus (x := x) hμ0 hlam.le
      (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < (N : ℝ) + 1 / 2) (h_not_int_N N)
    have hbot : Tendsto (fun M : ℝ ↦ ∫ u in ε..((N : ℝ) + 1 / 2),
        contourKernelMinus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using
        (tendsto_horiz_contourKernel (x := x) hμ0 hlam.le hε0 hε1 (Or.inr rfl) N).1
    have htop : Tendsto (fun M : ℝ ↦ ∫ u in ε..((N : ℝ) + 1 / 2),
        contourKernelMinus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [one_mul] using
        (tendsto_horiz_contourKernel (x := x) hμ0 hlam.le hε0 hε1 (Or.inl rfl) N).1
    have hvN := (intervalIntegral_tendsto_integral hint_N
      tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
    have hveps := (intervalIntegral_tendsto_integral hint_eps
      tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
    have hlim_lhs := ((hbot.sub htop).add hvN).sub hveps
    simp only [sub_self, zero_add] at hlim_lhs
    have hev_eq : ∀ᶠ M : ℝ in atTop,
        ((∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelMinus μ x lam ((u : ℂ) + (-M : ℂ) * Complex.I)) -
            (∫ u in ε..((N : ℝ) + 1 / 2),
              contourKernelMinus μ x lam ((u : ℂ) + (M : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-M)..M,
              contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-M)..M,
              contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I))) =
          2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermMinus μ (x : ℂ) lam (k + 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
      have hr := (rect_residue_contourKernel (μ := μ) (x := x) (lam := lam) hε0 hε1 hx hM N).1
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one] using hr
    exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) tendsto_const_nhds
  have h_right_vanish : Tendsto (fun N : ℕ ↦
      ∫ y : ℝ, contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    let C₀ : ℝ := 2 * ∫ y : ℝ, Real.exp (-Real.pi * |y|)
    have hC₀_nonneg : 0 ≤ C₀ := by
      have : 0 ≤ ∫ y : ℝ, Real.exp (-Real.pi * |y|) :=
        integral_nonneg fun y ↦ (Real.exp_pos _).le
      positivity
    have hexp_tend : Tendsto (fun N : ℕ ↦ C₀ * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0)
          tendsto_natCast_atTop_atTop)).const_mul C₀
    refine squeeze_zero_norm' ?_ hexp_tend
    filter_upwards [eventually_ge_atTop 1] with N (hN : 1 ≤ N)
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hint_N := integrable_vertical_contourKernelMinus (x := x) hμ0 hlam.le
      (by linarith : 0 < (N : ℝ) + 1 / 2) (h_not_int_N N)
    have hpt : ∀ y : ℝ,
        ‖contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * |y|) := by
      intro y
      set t : ℂ := (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have ht_re : t.re = (N : ℝ) + 1 / 2 := by simp [t]
      have ht_im : t.im = y := by simp [t]
      have ht_norm : 1 ≤ ‖t‖ := by
        calc (1 : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith
          _ = t.re := ht_re.symm
          _ ≤ ‖t‖ := Complex.re_le_norm t
      have hsin_eq : Complex.sin ((Real.pi : ℂ) * t) =
          (-1 : ℂ) ^ N * Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) := by
        have harg : (Real.pi : ℂ) * t =
            ((Real.pi : ℂ) * (N : ℂ) + (Real.pi : ℂ) / 2) +
              (Real.pi : ℂ) * (y : ℂ) * Complex.I := by
          dsimp [t]; push_cast; ring
        rw [harg, Complex.sin_add, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two,
          complex_cos_pi_mul_natCast, show Complex.sin ((Real.pi : ℂ) * (N : ℂ)) = 0 by
            rw [mul_comm]; exact Complex.sin_nat_mul_pi N, neg_zero, zero_mul, add_zero,
          Complex.cos_mul_I]
      have hsin_norm : Real.cosh (Real.pi * y) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
        rw [hsin_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          show (Real.pi : ℂ) * (y : ℂ) = ((Real.pi * y : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
      have hcosh_lb : (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) ≤ Real.cosh (Real.pi * y) := by
        rw [Real.cosh_eq]
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(Real.pi * y))]
        · rw [abs_of_neg hy, mul_neg]; linarith [Real.exp_pos (Real.pi * y)]
      have hpow_le : ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ 1 := by
        refine (norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
          (by rw [ht_re]; linarith)).trans ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by rw [ht_re]; nlinarith) (by linarith)
      have hexp_le : ‖Complex.exp (-(lam : ℂ) * t)‖ ≤ Real.exp (-lam * (N : ℝ)) := by
        rw [Complex.norm_exp, show (-(lam : ℂ) * t).re = -lam * t.re by simp, ht_re]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [contourKernelMinus, div_eq_mul_inv, mul_inv, mul_comm
        (Complex.sin ((Real.pi : ℂ) * t))⁻¹ _, ← mul_assoc, norm_mul, norm_mul]
      have hsin_inv : ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |y|) := by
        rw [norm_inv, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
        refine inv_le_of_inv_le₀ (by positivity) ?_
        have h2 : (2 / Real.exp (Real.pi * |y|))⁻¹ =
            (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) := by
          rw [inv_div]; ring
        linarith
      calc ‖Complex.exp (-(lam : ℂ) * t)‖ * ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖ *
              ‖(Complex.sin ((Real.pi : ℂ) * t))⁻¹‖
          ≤ Real.exp (-lam * (N : ℝ)) * 1 * (2 * Real.exp (-Real.pi * |y|)) := by gcongr
        _ = (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * |y|) := by ring
    calc ‖∫ y : ℝ,
            contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ,
            ‖contourKernelMinus μ x lam ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (2 * Real.exp (-lam * (N : ℝ))) * Real.exp (-Real.pi * |y|) :=
          integral_mono hint_N.norm (integrable_exp_neg_pi_mul_abs.const_mul _) hpt
      _ = C₀ * Real.exp (-lam * (N : ℝ)) := by
          rw [integral_const_mul]; dsimp [C₀]; ring
  have hsum_tend : Tendsto
      (fun N : ℕ ↦ 2 * Complex.I * ∑ k ∈ Finset.range N, mathieuExpTermMinus μ (x : ℂ) lam (k + 1))
      atTop (𝓝 (2 * Complex.I * ∑' k : ℕ, mathieuExpTermMinus μ (x : ℂ) lam (k + 1))) := by
    have hs := ((summable_mathieuExpTermMinus (μ := μ) hlam ha_sec).comp_injective
      (add_left_injective 1)).hasSum.tendsto_sum_nat
    exact hs.const_mul (2 * Complex.I)
  have h_lhs_tend := ((h_right_vanish.const_mul Complex.I).sub tendsto_const_nhds).congr h_stepM
  rw [mul_zero, zero_sub] at h_lhs_tend
  have heq_2I := tendsto_nhds_unique h_lhs_tend hsum_tend
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I
  linear_combination -heq_2I

/-- Complex Laplace integrand $e^{-\lambda t} / (t^2 + x^2)^\mu$ on $\mathrm{Re}\,t > 0$. -/
@[expose] def laplaceIntegrand (x lam μ : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(lam : ℂ) * t) / (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)

/-- Unfolding formula for `laplaceIntegrand`. -/
theorem laplaceIntegrand_def (x lam μ : ℝ) (t : ℂ) :
    laplaceIntegrand x lam μ t =
      Complex.exp (-(lam : ℂ) * t) / (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) := rfl

/-- Complex differentiability of `laplaceIntegrand` on
$\{t \in \mathbb{C} : \mathrm{Re}\,t > 0\}$. -/
lemma differentiableOn_laplaceIntegrand {x lam μ : ℝ} :
    DifferentiableOn ℂ (laplaceIntegrand x lam μ) {t : ℂ | 0 < t.re} := by
  intro t ht
  have hsp : t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane ht
  have hpow_ne : (t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]
    exact Complex.exp_ne_zero _
  exact ((differentiableAt_id.const_mul _).cexp.div
    (((differentiableAt_id.pow 2).add_const ((x : ℂ) ^ 2)).cpow_const hsp)
    hpow_ne).differentiableWithinAt

/-- Cauchy contour rotation equating vertical-ray integrals of `laplaceIntegrand` along
$u_0 \pm i[0, \infty)$ to
$\pm \int_{u_0}^\infty \mathrm{laplaceIntegrand}(x, \lambda, \mu, u)\,du$. -/
theorem cauchy_vertical_ray_eq {μ x lam u₀ : ℝ} (hμ0 : 0 < μ) (hlam : 0 < lam)
    (hu₀ : 0 < u₀) :
    Tendsto (fun M : ℝ ↦ Complex.I * ∫ y in (0 : ℝ)..M,
        laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ u in Ioi u₀, laplaceIntegrand x lam μ (u : ℂ))) ∧
    Tendsto (fun M : ℝ ↦ Complex.I * ∫ y in (-M)..0,
        laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (-(∫ u in Ioi u₀, laplaceIntegrand x lam μ (u : ℂ)))) := by
  have hint_line : ∀ c : ℝ, IntegrableOn
      (fun u : ℝ ↦ laplaceIntegrand x lam μ ((u : ℂ) + (c : ℂ) * Complex.I)) (Ioi u₀) := by
    intro c
    have hcont : ContinuousOn
        (fun u : ℝ ↦ laplaceIntegrand x lam μ ((u : ℂ) + (c : ℂ) * Complex.I)) (Ioi u₀) :=
      differentiableOn_laplaceIntegrand.continuousOn.comp
        (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) + (c : ℂ) * Complex.I).continuousOn
        fun u (hu : u₀ < u) ↦ by simp [hu₀.trans hu]
    refine ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) u₀).const_mul
      ((u₀ * u₀) ^ (-μ))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
    set t : ℂ := (u : ℂ) + (c : ℂ) * Complex.I
    have ht_re : t.re = u := by simp [t]
    have ht_norm : u₀ ≤ ‖t‖ := by
      calc u₀ ≤ u := hu.le
        _ = t.re := ht_re.symm
        _ ≤ ‖t‖ := Complex.re_le_norm t
    have hpow : (u * ‖t‖) ^ (-μ) ≤ (u₀ * u₀) ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul hu.le ht_norm hu₀.le (hu₀.trans hu).le) (by linarith)
    have hbd := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
      (by rw [ht_re]; exact hu₀.trans hu)
    rw [ht_re] at hbd
    rw [laplaceIntegrand, div_eq_mul_inv, norm_mul, Complex.norm_exp,
      (by simp [t] : (-(lam : ℂ) * t).re = -lam * u), mul_comm ((u₀ * u₀) ^ (-μ))]
    exact mul_le_mul_of_nonneg_left (hbd.trans hpow) (Real.exp_pos _).le
  have hrect_M : ∀ M : ℝ, 0 < M →
      Complex.I * (∫ y in (0 : ℝ)..M, laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ u in Ioi u₀, laplaceIntegrand x lam μ (u : ℂ)) -
          (∫ u in Ioi u₀, laplaceIntegrand x lam μ ((u : ℂ) + (M : ℂ) * Complex.I)) ∧
      Complex.I * (∫ y in (-M)..0, laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ u in Ioi u₀, laplaceIntegrand x lam μ ((u : ℂ) + (-M : ℂ) * Complex.I)) -
          (∫ u in Ioi u₀, laplaceIntegrand x lam μ (u : ℂ)) := by
    intro M hM
    have hR_cauchy : ∀ R : ℝ, u₀ < R →
        ((∫ u in u₀..R, laplaceIntegrand x lam μ (u : ℂ)) -
            (∫ u in u₀..R, laplaceIntegrand x lam μ ((u : ℂ) + (M : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (0 : ℝ)..M,
              laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..M,
              laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I)) = 0) ∧
        ((∫ u in u₀..R, laplaceIntegrand x lam μ ((u : ℂ) + (-M : ℂ) * Complex.I)) -
            (∫ u in u₀..R, laplaceIntegrand x lam μ (u : ℂ)) +
            Complex.I * (∫ y in (-M)..0,
              laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-M)..0,
              laplaceIntegrand x lam μ ((u₀ : ℂ) + (y : ℂ) * Complex.I)) = 0) := by
      intro R hR
      let Ω : Set ℂ := Ioo (u₀ / 2) (R + 1) ×ℂ univ
      have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_univ
      have hΩ_star : StarConvex ℝ (R : ℂ) Ω := by
        intro w hw a b ha hb hab
        rw [Complex.mem_reProdIm] at hw ⊢
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        refine ⟨convex_Ioo (u₀ / 2) (R + 1) ?_ hw.1 ha hb hab, trivial⟩
        simp only [mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      have hΩ_sub : Ω ⊆ {t : ℂ | 0 < t.re} := by
        intro t ht
        rw [Complex.mem_reProdIm, mem_Ioo] at ht
        exact (half_pos hu₀).trans ht.1.1
      constructor
      · let z₁ : ℂ := (u₀ : ℂ)
        let w₁ : ℂ := (R : ℂ) + (M : ℂ) * Complex.I
        have hz₁_re : z₁.re = u₀ := by simp [z₁]
        have hw₁_re : w₁.re = R := by simp [w₁]
        have hz₁_im : z₁.im = 0 := by simp [z₁]
        have hw₁_im : w₁.im = M := by simp [w₁]
        have hmem₁ : ∀ t, Complex.rectBoundary z₁ w₁ t ∈ Ω := fun t ↦ by
          have hm := Complex.rectBoundary_mem_rectangle (z := z₁) (w := w₁) t
          rw [Complex.Rectangle, Complex.mem_reProdIm,
            uIcc_of_le (by rw [hz₁_re, hw₁_re]; linarith), hz₁_re, hw₁_re] at hm
          rw [Complex.mem_reProdIm]
          exact ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, trivial⟩
        have hc := TauCeti.Contour.cauchyTheorem_starConvex hΩ_star hΩ_open
          ((differentiableOn_laplaceIntegrand (x := x) (lam := lam) (μ := μ)).mono hΩ_sub)
          (Complex.isPiecewiseC1On_rectBoundary z₁ w₁) (fun t _ ↦ hmem₁ t)
          ((Complex.rectBoundary_zero z₁ w₁).trans (Complex.rectBoundary_four z₁ w₁).symm)
        rw [Complex.integral_rectBoundary
          (((differentiableOn_laplaceIntegrand (x := x) (lam := lam) (μ := μ)).mono
            hΩ_sub).continuousOn.mono fun t ht ↦ by
            rw [← Complex.image_rectBoundary] at ht
            obtain ⟨s, _, rfl⟩ := ht
            exact hmem₁ s),
          hz₁_re, hw₁_re, hz₁_im, hw₁_im, smul_eq_mul, smul_eq_mul] at hc
        simpa [z₁, w₁] using hc
      · let z₂ : ℂ := (u₀ : ℂ) + (-M : ℂ) * Complex.I
        let w₂ : ℂ := (R : ℂ)
        have hz₂_re : z₂.re = u₀ := by simp [z₂]
        have hw₂_re : w₂.re = R := by simp [w₂]
        have hz₂_im : z₂.im = -M := by simp [z₂]
        have hw₂_im : w₂.im = 0 := by simp [w₂]
        have hmem₂ : ∀ t, Complex.rectBoundary z₂ w₂ t ∈ Ω := fun t ↦ by
          have hm := Complex.rectBoundary_mem_rectangle (z := z₂) (w := w₂) t
          rw [Complex.Rectangle, Complex.mem_reProdIm,
            uIcc_of_le (by rw [hz₂_re, hw₂_re]; linarith), hz₂_re, hw₂_re] at hm
          rw [Complex.mem_reProdIm]
          exact ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, trivial⟩
        have hc := TauCeti.Contour.cauchyTheorem_starConvex hΩ_star hΩ_open
          ((differentiableOn_laplaceIntegrand (x := x) (lam := lam) (μ := μ)).mono hΩ_sub)
          (Complex.isPiecewiseC1On_rectBoundary z₂ w₂) (fun t _ ↦ hmem₂ t)
          ((Complex.rectBoundary_zero z₂ w₂).trans (Complex.rectBoundary_four z₂ w₂).symm)
        rw [Complex.integral_rectBoundary
          (((differentiableOn_laplaceIntegrand (x := x) (lam := lam) (μ := μ)).mono
            hΩ_sub).continuousOn.mono fun t ht ↦ by
            rw [← Complex.image_rectBoundary] at ht
            obtain ⟨s, _, rfl⟩ := ht
            exact hmem₂ s),
          hz₂_re, hw₂_re, hz₂_im, hw₂_im, smul_eq_mul, smul_eq_mul] at hc
        simpa [z₂, w₂] using hc
    have hright_pos : Tendsto (fun R : ℝ ↦
        ∫ y in (0 : ℝ)..M, laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have hexp_t : Tendsto (fun R : ℝ ↦ M * Real.exp (-lam * R)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0) tendsto_id)).const_mul M
      refine squeeze_zero_norm' ?_ hexp_t
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR1 : 1 ≤ R)
      have hbd : ∀ y ∈ uIoc (0 : ℝ) M,
          ‖laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-lam * R) := by
        intro y _
        set t : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
        have ht_re : t.re = R := by simp [t]
        have ht_norm : 1 ≤ ‖t‖ := by
          calc (1 : ℝ) ≤ R := hR1
            _ = t.re := ht_re.symm
            _ ≤ ‖t‖ := Complex.re_le_norm t
        have hpow : (R * ‖t‖) ^ (-μ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
        have hbd0 := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
          (by rw [ht_re]; linarith)
        rw [ht_re] at hbd0
        rw [laplaceIntegrand, div_eq_mul_inv, norm_mul, Complex.norm_exp,
          (by simp [t] : (-(lam : ℂ) * t).re = -lam * R)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hbd0.trans hpow)
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_nonneg hM.le, mul_comm] at hi
      exact hi
    have hright_neg : Tendsto (fun R : ℝ ↦
        ∫ y in (-M)..0, laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have hexp_t : Tendsto (fun R : ℝ ↦ M * Real.exp (-lam * R)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith : -lam < 0) tendsto_id)).const_mul M
      refine squeeze_zero_norm' ?_ hexp_t
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR1 : 1 ≤ R)
      have hbd : ∀ y ∈ uIoc (-M) (0 : ℝ),
          ‖laplaceIntegrand x lam μ ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-lam * R) := by
        intro y _
        set t : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
        have ht_re : t.re = R := by simp [t]
        have ht_norm : 1 ≤ ‖t‖ := by
          calc (1 : ℝ) ≤ R := hR1
            _ = t.re := ht_re.symm
            _ ≤ ‖t‖ := Complex.re_le_norm t
        have hpow : (R * ‖t‖) ^ (-μ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
        have hbd0 := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
          (by rw [ht_re]; linarith)
        rw [ht_re] at hbd0
        rw [laplaceIntegrand, div_eq_mul_inv, norm_mul, Complex.norm_exp,
          (by simp [t] : (-(lam : ℂ) * t).re = -lam * R)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hbd0.trans hpow)
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [zero_sub, neg_neg, abs_of_nonneg hM.le, mul_comm] at hi
      exact hi
    have h0_line : Tendsto (fun R : ℝ ↦ ∫ u in u₀..R, laplaceIntegrand x lam μ (u : ℂ))
        atTop (𝓝 (∫ u in Ioi u₀, laplaceIntegrand x lam μ (u : ℂ))) := by
      have h0' := intervalIntegral_tendsto_integral_Ioi u₀ (hint_line 0) tendsto_id
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, id_eq] using h0'
    have hM_line : Tendsto (fun R : ℝ ↦ ∫ u in u₀..R,
        laplaceIntegrand x lam μ ((u : ℂ) + (M : ℂ) * Complex.I))
        atTop (𝓝 (∫ u in Ioi u₀, laplaceIntegrand x lam μ ((u : ℂ) + (M : ℂ) * Complex.I))) := by
      simpa only [id_eq] using intervalIntegral_tendsto_integral_Ioi u₀ (hint_line M) tendsto_id
    have hmM_line : Tendsto (fun R : ℝ ↦ ∫ u in u₀..R,
        laplaceIntegrand x lam μ ((u : ℂ) + (-M : ℂ) * Complex.I))
        atTop (𝓝 (∫ u in Ioi u₀, laplaceIntegrand x lam μ ((u : ℂ) + (-M : ℂ) * Complex.I))) := by
      simpa only [id_eq, Complex.ofReal_neg] using
        intervalIntegral_tendsto_integral_Ioi u₀ (hint_line (-M)) tendsto_id
    constructor
    · have hlim1 := (((h0_line.sub hM_line).add (hright_pos.const_mul Complex.I)).sub
        tendsto_const_nhds).congr' (by
          filter_upwards [eventually_gt_atTop u₀] with R hR
          exact (hR_cauchy R hR).1)
      have heq1 := tendsto_nhds_unique hlim1 tendsto_const_nhds
      rw [mul_zero, add_zero] at heq1
      linear_combination -heq1
    · have hlim2 := (((hmM_line.sub h0_line).add (hright_neg.const_mul Complex.I)).sub
        tendsto_const_nhds).congr' (by
          filter_upwards [eventually_gt_atTop u₀] with R hR
          exact (hR_cauchy R hR).2)
      have heq2 := tendsto_nhds_unique hlim2 tendsto_const_nhds
      rw [mul_zero, add_zero] at heq2
      linear_combination -heq2
  have h_dom_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun M : ℝ ↦ ∫ u in Ioi u₀,
          laplaceIntegrand x lam μ ((u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hzero_int : (0 : ℂ) = ∫ _ in Ioi u₀, (0 : ℂ) := by simp
    rw [hzero_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ u₀ ^ (-μ) * Real.exp (-lam * u)) ?_ ?_
      ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) u₀).const_mul _) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with M _
      exact (hint_line (s * M)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with M (hM1 : 1 ≤ M)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
      set t : ℂ := (u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I
      have ht_re : t.re = u := by simp [t]
      have ht_norm : M ≤ ‖t‖ := by
        calc M = |s * M| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)]
          _ = |t.im| := by simp [t]
          _ ≤ ‖t‖ := Complex.abs_im_le_norm t
      have hpow : (u * ‖t‖) ^ (-μ) ≤ u₀ ^ (-μ) := by
        have h1 : (u * ‖t‖) ^ (-μ) ≤ (u₀ * M) ^ (-μ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul hu.le ht_norm (by linarith) (hu₀.trans hu).le) (by linarith)
        have h2 : (u₀ * M) ^ (-μ) ≤ u₀ ^ (-μ) :=
          Real.rpow_le_rpow_of_nonpos hu₀ (le_mul_of_one_le_right hu₀.le hM1) (by linarith)
        exact h1.trans h2
      have hbd := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
        (by rw [ht_re]; exact hu₀.trans hu)
      rw [ht_re] at hbd
      rw [laplaceIntegrand, div_eq_mul_inv, norm_mul, Complex.norm_exp,
        (by simp [t] : (-(lam : ℂ) * t).re = -lam * u), mul_comm (u₀ ^ (-μ))]
      exact mul_le_mul_of_nonneg_left (hbd.trans hpow) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u₀ < u)
      have hlim_M : Tendsto (fun M : ℝ ↦ u₀ ^ (-μ) * Real.exp (-lam * u) * M ^ (-μ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℝ ↦ u₀ ^ (-μ) * Real.exp (-lam * u) * (M ^ μ)⁻¹)
            atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_atTop hμ0).inv_tendsto_atTop).const_mul
            (u₀ ^ (-μ) * Real.exp (-lam * u))
        refine h1.congr' (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
          rw [Real.rpow_neg (by linarith : 0 ≤ M)])
      refine squeeze_zero_norm' ?_ hlim_M
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with M (hM1 : 1 ≤ M)
      set t : ℂ := (u : ℂ) + ((s * M : ℝ) : ℂ) * Complex.I
      have ht_re : t.re = u := by simp [t]
      have ht_norm : M ≤ ‖t‖ := by
        calc M = |s * M| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)]
          _ = |t.im| := by simp [t]
          _ ≤ ‖t‖ := Complex.abs_im_le_norm t
      have hpow : (u * ‖t‖) ^ (-μ) ≤ u₀ ^ (-μ) * M ^ (-μ) := by
        calc (u * ‖t‖) ^ (-μ) ≤ (u₀ * M) ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (mul_le_mul hu.le ht_norm (by linarith) (hu₀.trans hu).le) (by linarith)
          _ = u₀ ^ (-μ) * M ^ (-μ) := Real.mul_rpow hu₀.le (by linarith)
      have hbd := norm_inv_sq_add_ofReal_sq_cpow_le_of_re_pos (x := x) hμ0
        (by rw [ht_re]; exact hu₀.trans hu)
      rw [ht_re] at hbd
      rw [laplaceIntegrand, div_eq_mul_inv, norm_mul, Complex.norm_exp,
        (by simp [t] : (-(lam : ℂ) * t).re = -lam * u)]
      calc Real.exp (-lam * u) * ‖((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹‖
          ≤ Real.exp (-lam * u) * (u₀ ^ (-μ) * M ^ (-μ)) :=
            mul_le_mul_of_nonneg_left (hbd.trans hpow) (Real.exp_pos _).le
        _ = u₀ ^ (-μ) * Real.exp (-lam * u) * M ^ (-μ) := by ring
  constructor
  · have hlim := (tendsto_const_nhds.sub (h_dom_horiz 1 (Or.inl rfl))).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      simpa [one_mul] using (hrect_M M hM).1.symm)
    rwa [sub_zero] at hlim
  · have hlim := ((h_dom_horiz (-1) (Or.inr rfl)).sub tendsto_const_nhds).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      simpa [neg_one_mul] using (hrect_M M hM).2.symm)
    rwa [zero_sub] at hlim

end Papers.arxiv_2111_09623

end
