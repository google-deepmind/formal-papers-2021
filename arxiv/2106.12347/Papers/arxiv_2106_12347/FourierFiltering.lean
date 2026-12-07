module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier Filtering and Ortiz Cosine-Series Approximation in Scan-Based IGA

This module formalizes Section 2.2 ("Occurrence of features") of Divi, Verhoosel, Auricchio,
Reali, and van Brummelen, *Topology-preserving Scan-based Immersed Isogeometric Analysis*
(`arXiv:2106.12347`, `chapters/image_segmentation.tex`), developing
the Gaussian smoothing kernel, B-spline convolution variance and smoothing width, boxcar feature
filtering in Fourier space, the Ortiz midpoint cosine-series approximation to $\mathrm{sinc}$ and
spatial Gaussian level sets, the single-term ($m = 1$) central peak formula, and the Figure 4
detectability threshold theorems at $g_{\mathrm{crit}} = 1/2$.

## Main declarations

* `ImageSegmentation.gaussianKernel`, `ImageSegmentation.integrable_gaussianKernel`,
  `ImageSegmentation.integral_gaussianKernel_eq_one`,
  `ImageSegmentation.fourier_gaussianKernel`: the 1D Gaussian smoothing kernel (Eq. (7)),
  $L^1$ integrability, unit mass, and its Fourier transform (Eq. (10)).
* `ImageSegmentation.bsplineSmoothingWidth`, `ImageSegmentation.probMean`,
  `ImageSegmentation.probVar`, `ImageSegmentation.unifBSplineDensity`,
  `ImageSegmentation.probVar_unifBSplineDensity`,
  `ImageSegmentation.probVar_twoPassBSplineKernel`: B-spline smoothing width $\sigma$ (Eq. (8))
  derived rigorously from `BSpline.basis`, convolution additivity of variance, and the two-pass
  degree-$k$ B-spline smoothing kernel variance $(k + 1) h^2 / 6$.
* `ImageSegmentation.boxcarFeature`, `ImageSegmentation.integrable_boxcarFeature`,
  `ImageSegmentation.fourier_boxcarFeature`,
  `ImageSegmentation.fourier_boxcarFeature_convolution_gaussianKernel`: 1D boxcar feature
  indicator, its $\mathrm{sinc}$ Fourier transform (Eq. (11)), and the filtered level-set
  spectrum via `Real.fourier_mul_convolution_eq` (Eqs. (9), (12)).
* `ImageSegmentation.ortizNode`, `ImageSegmentation.ortizCosSum`,
  `ImageSegmentation.two_mul_sin_mul_ortizCosSum`, `ImageSegmentation.ortizCosSum_eq_sin_div`,
  `ImageSegmentation.tendsto_ortizCosSum_eq_sinc`, `ImageSegmentation.ortizLevelSet`,
  `ImageSegmentation.tendsto_ortizLevelSet_eq_convolution`: Ortiz midpoint nodes, exact finite
  cosine-sum telescoping and convergence to $\mathrm{sinc}(\pi \ell \xi)$ (Eq. (13)), and
  convergence of the spatial Gaussian sum to the convolution `boxcarFeature ℓ ⋆ gaussianKernel σ`
  (Eq. (14)).
* `ImageSegmentation.approxLevelSetFirstTerm`, `ImageSegmentation.approxLevelSetMax`,
  `ImageSegmentation.approxLevelSetMax_le_smallRatio_bound`,
  `ImageSegmentation.approxLevelSetFirstTerm_eq_ortizLevelSet_one`, and the Figure 4 threshold
  theorems (`ImageSegmentation.one_half_lt_approxLevelSetMax_lHat_two`,
  `ImageSegmentation.one_half_lt_approxLevelSetMax_two_one`,
  `ImageSegmentation.approxLevelSetMax_lt_one_half_of_three_le_lHat_one`,
  `ImageSegmentation.approxLevelSetMax_lt_one_half_of_two_le_lHat_half`,
  `ImageSegmentation.figure4_mesh_halving_restoration`): single-term approximation (Eq. (15)),
  central peak (Eq. (16)), exact specialization from `ortizLevelSet` at $m = 1$, and rigorous
  detectability classification at $g_{\mathrm{crit}} = 1/2$.

## Source correspondence

`chapters/image_segmentation.tex`,
Section 2.2:
* Eqs. (6)–(7): `ImageSegmentation.gaussianKernel`,
  `ImageSegmentation.integral_gaussianKernel_eq_one`.
* Eq. (8): `ImageSegmentation.bsplineSmoothingWidth`,
  `ImageSegmentation.unifBSplineDensity`, `ImageSegmentation.probVar_unifBSplineDensity`,
  `ImageSegmentation.probVar_twoPassBSplineKernel`.
* Eqs. (9)–(12):
  `ImageSegmentation.fourier_gaussianKernel`, `ImageSegmentation.boxcarFeature`,
  `ImageSegmentation.fourier_boxcarFeature`,
  `ImageSegmentation.fourier_boxcarFeature_convolution_gaussianKernel`.
* Eqs. (13)–(14): `ImageSegmentation.ortizNode`,
  `ImageSegmentation.ortizCosSum`, `ImageSegmentation.ortizCosSum_eq_sin_div`,
  `ImageSegmentation.tendsto_ortizCosSum_eq_sinc`, `ImageSegmentation.ortizLevelSet`,
  `ImageSegmentation.tendsto_ortizLevelSet_eq_convolution`.
* Eqs. (15)–(16) and Figure 4: `ImageSegmentation.approxLevelSetFirstTerm`,
  `ImageSegmentation.approxLevelSetMax`,
  `ImageSegmentation.approxLevelSetFirstTerm_eq_ortizLevelSet_one`, and the Figure 4 threshold
  theorems.
* Formalization notes on paper conventions:
  - Eqs. (11)–(13) use the normalized sinc function $\mathrm{sinc}(t) = \sin(\pi t) / (\pi t)$
    (with value $1$ at $0$), whereas Mathlib's `Real.sinc` is unnormalized ($\sin t / t$), so the
    paper's $\mathrm{sinc}(\ell \xi)$ is `Real.sinc (Real.pi * ℓ * ξ)`.
  - Eq. (12) prints `F(\omega)` on the left-hand side while using frequency variable `\xi` on the
    right-hand side (unlike Eqs. (9)–(11), which use `\xi`); we standardize on `ξ`.
  - Eqs. (14)–(16) implicitly assume physical positivity (`0 < h`, `0 ≤ ℓ`, `0 ≤ lHat`), which we
    state explicitly in `approxLevelSetFirstTerm_eq_ortizLevelSet_one` and
    `approxLevelSetMax_le_smallRatio_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12347.ImageSegmentation

open Complex MeasureTheory Filter Set
open scoped BigOperators Convolution FourierTransform Real Topology

/-! ### 1. Gaussian Smoothing Kernel and Its Fourier Transform -/

/-- One-dimensional Gaussian smoothing kernel $\kappa(x) = \frac{1}{\sigma \sqrt{2\pi}}
\exp\!\left(-\frac{x^2}{2\sigma^2}\right)$, evaluating to `0` at `σ = 0`. -/
@[expose] noncomputable def gaussianKernel (σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2))

/-- Definitional formula for `ImageSegmentation.gaussianKernel`. -/
theorem gaussianKernel_def (σ x : ℝ) :
    gaussianKernel σ x = (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- At zero smoothing width `σ = 0`, `ImageSegmentation.gaussianKernel` vanishes identically. -/
@[simp, grind =]
theorem gaussianKernel_zero_width (x : ℝ) : gaussianKernel 0 x = 0 := by
  simp [gaussianKernel_def]

/-- `ImageSegmentation.gaussianKernel` is an even function of `x`. -/
@[simp, grind =]
theorem gaussianKernel_neg (σ x : ℝ) : gaussianKernel σ (-x) = gaussianKernel σ x := by
  simp [gaussianKernel_def]

/-- Nonnegativity of `ImageSegmentation.gaussianKernel` for `0 ≤ σ`. -/
theorem gaussianKernel_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) : 0 ≤ gaussianKernel σ x := by
  rw [gaussianKernel_def]; positivity

/-- Strict positivity of `ImageSegmentation.gaussianKernel` for `0 < σ`. -/
theorem gaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussianKernel σ x := by
  rw [gaussianKernel_def]; positivity

/-- Continuity of `ImageSegmentation.gaussianKernel σ` on `ℝ`. -/
@[fun_prop]
theorem continuous_gaussianKernel (σ : ℝ) : Continuous (gaussianKernel σ) := by
  rw [show gaussianKernel σ = fun x ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) from
    funext (gaussianKernel_def σ)]
  fun_prop

private lemma gaussianKernel_eq_scaled_sq (σ : ℝ) :
    gaussianKernel σ = fun x : ℝ ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 * σ ^ 2)⁻¹) * x ^ 2) := by
  ext x; rw [gaussianKernel_def]; congr 2; ring

/-- Lebesgue integrability of `ImageSegmentation.gaussianKernel σ` on `ℝ`. -/
theorem integrable_gaussianKernel (σ : ℝ) : Integrable (gaussianKernel σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [show gaussianKernel 0 = 0 from funext gaussianKernel_zero_width]
    exact integrable_zero ℝ ℝ volume
  · rw [gaussianKernel_eq_scaled_sq σ]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < (2 * σ ^ 2)⁻¹)).const_mul _

/-- Unit mass of `ImageSegmentation.gaussianKernel σ` for `0 < σ`. -/
theorem integral_gaussianKernel_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, gaussianKernel σ x = 1 := by
  rw [gaussianKernel_eq_scaled_sq σ, integral_const_mul, integral_gaussian ((2 * σ ^ 2)⁻¹)]
  have hsqrt : Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = σ * Real.sqrt (2 * Real.pi) := by
    rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = σ ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsqrt, inv_mul_cancel₀ (by positivity)]

/-- Fourier transform of `ImageSegmentation.gaussianKernel σ` (`0 < σ`) under Mathlib's
normalization:
`𝓕 (fun x ↦ (gaussianKernel σ x : ℂ)) ξ = Complex.exp (-(2 * Real.pi ^ 2 * ξ ^ 2 * σ ^ 2))`. -/
theorem fourier_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (gaussianKernel σ x : ℂ)) ξ =
      Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * (σ : ℂ) ^ 2)) := by
  set c : ℝ := (σ * Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)
  have hfun : (fun x : ℝ ↦ (gaussianKernel σ x : ℂ)) = fun x : ℝ ↦ (c : ℂ) * g (c • x) := by
    ext x
    rw [gaussianKernel_def, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1; dsimp [g, c]
    have hre : -(x ^ 2) / (2 * σ ^ 2) = -Real.pi * ((σ * Real.sqrt (2 * Real.pi))⁻¹ * x) ^ 2 := by
      rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ.ne', Real.pi_ne_zero]
    rw [hre]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  have hfg := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) (c⁻¹ • ξ)
  rw [mul_one, div_one, one_cpow, div_self one_ne_zero, one_mul] at hfg
  change 𝓕 g (c⁻¹ • ξ) = Complex.exp (-(Real.pi : ℂ) * ((c⁻¹ • ξ : ℝ) : ℂ) ^ 2) at hfg
  have hcmul : 𝓕 (fun x : ℝ ↦ (c : ℂ) * g (c • x)) ξ =
      (c : ℂ) * 𝓕 (fun x : ℝ ↦ g (c • x)) ξ := by
    simp_rw [Real.fourier_eq', smul_eq_mul, mul_left_comm _ (c : ℂ), integral_const_mul]
  rw [hfun, hcmul, TauCeti.fourier_comp_smul g c ξ, Module.finrank_self, pow_one,
    Complex.real_smul, abs_of_pos hc_pos, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul, hfg]
  congr 1; dsimp [c]; rw [inv_inv]; push_cast
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  calc -(Real.pi : ℂ) * (((σ : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) * (ξ : ℂ)) ^ 2
      = -(Real.pi : ℂ) * (σ : ℂ) ^ 2 * (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 * (ξ : ℂ) ^ 2 := by
        ring
    _ = -(2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * (σ : ℂ) ^ 2) := by rw [hsq]; ring

/-! ### 2. B-Spline Convolution Variance and Smoothing Width -/

/-- Effective Gaussian smoothing width $\sigma = h \sqrt{(k + 1) / 6}$ for degree-$k$ B-splines
with uniform basis mesh size $h$. -/
@[expose] noncomputable def bsplineSmoothingWidth (k : ℕ) (h : ℝ) : ℝ :=
  h * Real.sqrt (((k : ℝ) + 1) / 6)

/-- Definitional formula for `ImageSegmentation.bsplineSmoothingWidth`. -/
theorem bsplineSmoothingWidth_def (k : ℕ) (h : ℝ) :
    bsplineSmoothingWidth k h = h * Real.sqrt (((k : ℝ) + 1) / 6) := rfl

/-- At mesh size `h = 0`, `ImageSegmentation.bsplineSmoothingWidth` vanishes. -/
@[simp, grind =]
theorem bsplineSmoothingWidth_zero (k : ℕ) : bsplineSmoothingWidth k 0 = 0 := by
  simp [bsplineSmoothingWidth_def]

/-- Nonnegativity of `ImageSegmentation.bsplineSmoothingWidth` for `0 ≤ h`. -/
theorem bsplineSmoothingWidth_nonneg (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ bsplineSmoothingWidth k h := by
  rw [bsplineSmoothingWidth_def]; positivity

/-- Positivity of `ImageSegmentation.bsplineSmoothingWidth` for `0 < h`. -/
theorem bsplineSmoothingWidth_pos (k : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < bsplineSmoothingWidth k h := by
  rw [bsplineSmoothingWidth_def]; positivity

/-- Exact squared smoothing width `(bsplineSmoothingWidth k h) ^ 2 = (k + 1) * h ^ 2 / 6`. -/
theorem bsplineSmoothingWidth_sq (k : ℕ) (h : ℝ) :
    bsplineSmoothingWidth k h ^ 2 = ((k : ℝ) + 1) * h ^ 2 / 6 := by
  rw [bsplineSmoothingWidth_def, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- First moment (mean) of a density `f : ℝ → ℝ`: `∫ x, x * f x`. -/
@[expose] noncomputable def probMean (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, x * f x

/-- Definitional formula for `ImageSegmentation.probMean`. -/
theorem probMean_def (f : ℝ → ℝ) : probMean f = ∫ x : ℝ, x * f x := rfl

/-- Second central moment (variance) of a density `f : ℝ → ℝ`: `∫ x, (x - probMean f) ^ 2 * f x`.
-/
@[expose] noncomputable def probVar (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, (x - probMean f) ^ 2 * f x

/-- Definitional formula for `ImageSegmentation.probVar`. -/
theorem probVar_def (f : ℝ → ℝ) : probVar f = ∫ x : ℝ, (x - probMean f) ^ 2 * f x := rfl

private lemma integral_convolution_eq_one {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ x : ℝ, f x = 1) (hg1 : ∫ x : ℝ, g x = 1) :
    ∫ x : ℝ, (f ⋆ g) x = 1 := by
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg]; simp [hf1, hg1]

/-- Mean of a convolution of two densities with unit mass is the sum of their means. -/
theorem probMean_convolution {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf_m1 : Integrable (fun x ↦ x * f x)) (hg_m1 : Integrable (fun x ↦ x * g x))
    (hf_conv : ∀ x : ℝ, Integrable (fun y : ℝ ↦ (y * f y) * g (x - y)))
    (hg_conv : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f y * ((x - y) * g (x - y))))
    (hf1 : ∫ x : ℝ, f x = 1) (hg1 : ∫ x : ℝ, g x = 1) :
    probMean (f ⋆ g) = probMean f + probMean g := by
  have hpt : (fun x : ℝ ↦ x * (f ⋆ g) x) = ((fun y ↦ y * f y) ⋆ g) + (f ⋆ (fun y ↦ y * g y)) := by
    ext x
    simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_add (hf_conv x) (hg_conv x), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  rw [probMean_def, hpt]
  change ∫ x : ℝ, (((fun y ↦ y * f y) ⋆ g) x + (f ⋆ (fun y ↦ y * g y)) x) = probMean f + probMean g
  rw [integral_add (hf_m1.integrable_convolution _ hg) (hf.integrable_convolution _ hg_m1),
    integral_convolution _ hf_m1 hg, integral_convolution _ hf hg_m1]
  simp [probMean_def, hf1, hg1]

/-- Variance of a convolution of two densities with unit mass is the sum of their variances. -/
theorem probVar_convolution {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf_m1 : Integrable (fun x ↦ x * f x)) (hg_m1 : Integrable (fun x ↦ x * g x))
    (hf_m2 : Integrable (fun x ↦ x ^ 2 * f x)) (hg_m2 : Integrable (fun x ↦ x ^ 2 * g x))
    (hf_conv : ∀ x : ℝ, Integrable (fun y : ℝ ↦ (y * f y) * g (x - y)))
    (hg_conv : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f y * ((x - y) * g (x - y))))
    (hfg_c20 : ∀ x : ℝ, Integrable (fun y : ℝ ↦ ((y - probMean f) ^ 2 * f y) * g (x - y)))
    (hfg_c11 : ∀ x : ℝ, Integrable (fun y : ℝ ↦
      ((y - probMean f) * f y) * (((x - y) - probMean g) * g (x - y))))
    (hfg_c02 : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f y * (((x - y) - probMean g) ^ 2 * g (x - y))))
    (hf1 : ∫ x : ℝ, f x = 1) (hg1 : ∫ x : ℝ, g x = 1) :
    probVar (f ⋆ g) = probVar f + probVar g := by
  let μf := probMean f
  let μg := probMean g
  have hmean := probMean_convolution hf hg hf_m1 hg_m1 hf_conv hg_conv hf1 hg1
  have hsub1 : ∀ {u : ℝ → ℝ} (hu : Integrable u) (hu1 : Integrable (fun x ↦ x * u x)) (μ : ℝ),
      Integrable (fun y ↦ (y - μ) * u y) := fun {u} hu hu1 μ ↦ by
    have heq : (fun y ↦ (y - μ) * u y) = (fun y ↦ y * u y) - fun y ↦ μ * u y := by
      ext y; rw [Pi.sub_apply, sub_mul]
    rw [heq]; exact hu1.sub (hu.const_mul μ)
  have hsub2 : ∀ {u : ℝ → ℝ} (hu : Integrable u) (hu1 : Integrable (fun x ↦ x * u x))
      (hu2 : Integrable (fun x ↦ x ^ 2 * u x)) (μ : ℝ),
      Integrable (fun y ↦ (y - μ) ^ 2 * u y) := fun {u} hu hu1 hu2 μ ↦ by
    have heq : (fun y ↦ (y - μ) ^ 2 * u y) =
        fun y ↦ y ^ 2 * u y - (2 * μ) * (y * u y) + μ ^ 2 * u y := by ext y; ring
    rw [heq]; exact (hu2.sub (hu1.const_mul (2 * μ))).add (hu.const_mul (μ ^ 2))
  have hf_c1 := hsub1 hf hf_m1 μf
  have hg_c1 := hsub1 hg hg_m1 μg
  have hf_c2 := hsub2 hf hf_m1 hf_m2 μf
  have hg_c2 := hsub2 hg hg_m1 hg_m2 μg
  have hpt : (fun x : ℝ ↦ (x - (μf + μg)) ^ 2 * (f ⋆ g) x) = fun x ↦
      (((fun y ↦ (y - μf) ^ 2 * f y) ⋆ g) x +
        2 * (((fun y ↦ (y - μf) * f y) ⋆ (fun y ↦ (y - μg) * g y)) x)) +
        ((f ⋆ (fun y ↦ (y - μg) ^ 2 * g y)) x) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hc20 : Integrable (fun y : ℝ ↦ ((y - μf) ^ 2 * f y) * g (x - y)) := hfg_c20 x
    have hc11 : Integrable (fun y : ℝ ↦ 2 * (((y - μf) * f y) * ((x - y - μg) * g (x - y)))) :=
      (hfg_c11 x).const_mul 2
    have hc2011 : Integrable (fun y : ℝ ↦
        (y - μf) ^ 2 * f y * g (x - y) +
          2 * ((y - μf) * f y * ((x - y - μg) * g (x - y)))) := hc20.add hc11
    have hc02 : Integrable (fun y : ℝ ↦ f y * ((x - y - μg) ^ 2 * g (x - y))) := hfg_c02 x
    have hsum : (fun y : ℝ ↦ (x - (μf + μg)) ^ 2 * (f y * g (x - y))) = fun y ↦
        ((y - μf) ^ 2 * f y * g (x - y) +
          2 * ((y - μf) * f y * ((x - y - μg) * g (x - y)))) +
          f y * ((x - y - μg) ^ 2 * g (x - y)) := funext fun y ↦ by ring
    rw [← integral_const_mul, integral_congr_ae (.of_forall (congrFun hsum)),
      integral_add hc2011 hc02, integral_add hc20 hc11, integral_const_mul]
  have hint_c1 : ∀ {u : ℝ → ℝ} (hu : Integrable u) (hu1 : Integrable (fun x ↦ x * u x))
      (h1 : ∫ x, u x = 1), ∫ y : ℝ, (y - probMean u) * u y = 0 := fun {u} hu hu1 h1 ↦ by
    simp_rw [sub_mul]; rw [integral_sub hu1 (hu.const_mul _), integral_const_mul, h1, mul_one]
    exact sub_self _
  have hi1 : Integrable ((fun y ↦ (y - μf) ^ 2 * f y) ⋆ g) :=
    hf_c2.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hi2 : Integrable (fun x ↦
      2 * ((fun y ↦ (y - μf) * f y) ⋆ (fun y ↦ (y - μg) * g y)) x) :=
    (hf_c1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_c1).const_mul 2
  have hi12 : Integrable (fun x ↦ ((fun y ↦ (y - μf) ^ 2 * f y) ⋆ g) x +
      2 * ((fun y ↦ (y - μf) * f y) ⋆ (fun y ↦ (y - μg) * g y)) x) := hi1.add hi2
  have hi3 : Integrable (f ⋆ (fun y ↦ (y - μg) ^ 2 * g y)) :=
    hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_c2
  rw [probVar_def, hmean, hpt, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_convolution _ hf_c2 hg, integral_convolution _ hf_c1 hg_c1,
    integral_convolution _ hf hg_c2]
  simp [probVar_def, hf1, hg1, hint_c1 hf hf_m1 hf1, hint_c1 hg hg_m1 hg1, μf, μg]

/-- Normalized uniform degree-`k` Cox–de Boor B-spline density on uniform knots `j ↦ h * j`:
`h⁻¹ * BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0 x`. -/
@[expose] noncomputable def unifBSplineDensity (k : ℕ) (h x : ℝ) : ℝ :=
  h⁻¹ * BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0 x

/-- Definitional formula for `ImageSegmentation.unifBSplineDensity`. -/
theorem unifBSplineDensity_def (k : ℕ) (h x : ℝ) :
    unifBSplineDensity k h x = h⁻¹ * BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0 x := rfl

/-- At step `h = 0`, `ImageSegmentation.unifBSplineDensity` vanishes identically. -/
@[simp, grind =]
theorem unifBSplineDensity_zero_step (k : ℕ) (x : ℝ) : unifBSplineDensity k 0 x = 0 := by
  simp [unifBSplineDensity_def]

/-- Degree-`0` `ImageSegmentation.unifBSplineDensity` is the uniform `[0, h)` density `h⁻¹`. -/
theorem unifBSplineDensity_zero_degree (h x : ℝ) :
    unifBSplineDensity 0 h x = if 0 ≤ x ∧ x < h then h⁻¹ else 0 := by
  rw [unifBSplineDensity_def, BSpline.basis_zero_apply]
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
  split_ifs <;> simp

private lemma monotone_unifKnot (h : ℝ) (hh : 0 ≤ h) : Monotone (fun j : ℕ ↦ h * (j : ℝ)) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hh

/-- Nonnegativity of `ImageSegmentation.unifBSplineDensity` for `0 ≤ h`. -/
theorem unifBSplineDensity_nonneg (k : ℕ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ unifBSplineDensity k h x := by
  rw [unifBSplineDensity_def]
  exact mul_nonneg (inv_nonneg.mpr hh) (BSpline.basis_nonneg (monotone_unifKnot h hh) k 0 x)

private lemma basis_unifKnot_eq_rescale (k i : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k i x =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k i (x / h) := by
  induction k generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have heq : (h * (i : ℝ) ≤ x ∧ x < h * ((i + 1 : ℕ) : ℝ)) ↔
        ((i : ℝ) ≤ x / h ∧ x / h < ((i + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm (i : ℝ) h, mul_comm ((i + 1 : ℕ) : ℝ) h]
    push_cast at heq; simp only [Nat.cast_add, Nat.cast_one]
    rw [ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  | succ k ih =>
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih i, ih (i + 1)]
    have h1 : h * ((i + k + 1 : ℕ) : ℝ) = h * (i : ℝ) ↔ ((i + k + 1 : ℕ) : ℝ) = (i : ℝ) :=
      mul_right_inj' hh.ne'
    have h2 : h * ((i + k + 2 : ℕ) : ℝ) = h * ((i + 1 : ℕ) : ℝ) ↔
        ((i + k + 2 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) := mul_right_inj' hh.ne'
    simp only [h1, h2]; congr 1 <;> split_ifs <;> try rfl
    · congr 1; field_simp [hh.ne']
    · congr 1; field_simp [hh.ne']

/-- Rescaling identity expressing `ImageSegmentation.unifBSplineDensity` in terms of the unit-step
Cox–de Boor B-spline `BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k 0`. -/
theorem unifBSplineDensity_eq_rescale (k : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    unifBSplineDensity k h x = h⁻¹ * BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k 0 (x / h) := by
  rw [unifBSplineDensity_def, basis_unifKnot_eq_rescale k 0 hh x]

private lemma basis_natCast_shift (k i : ℕ) (x : ℝ) :
    BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k (i + 1) x =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k i (x - 1) := by
  induction k generalizing i with
  | zero =>
    rw [BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have heq : (((i + 1 : ℕ) : ℝ) ≤ x ∧ x < ((i + 1 + 1 : ℕ) : ℝ)) ↔
        ((i : ℝ) ≤ x - 1 ∧ x - 1 < ((i + 1 : ℕ) : ℝ)) := by
      push_cast; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    push_cast at heq; simp only [Nat.cast_add, Nat.cast_one]
    rw [ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  | succ k ih =>
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih i, ih (i + 1)]
    have hne1 : ((i + 1 + k + 1 : ℕ) : ℝ) ≠ ((i + 1 : ℕ) : ℝ) := fun h ↦
      (by omega : i + 1 + k + 1 ≠ i + 1) (Nat.cast_injective h)
    have hne2 : ((i + 1 + k + 2 : ℕ) : ℝ) ≠ ((i + 1 + 1 : ℕ) : ℝ) := fun h ↦
      (by omega : i + 1 + k + 2 ≠ i + 1 + 1) (Nat.cast_injective h)
    have hne3 : ((i + k + 1 : ℕ) : ℝ) ≠ (i : ℝ) := fun h ↦
      (by omega : i + k + 1 ≠ i) (Nat.cast_injective h)
    have hne4 : ((i + k + 2 : ℕ) : ℝ) ≠ ((i + 1 : ℕ) : ℝ) := fun h ↦
      (by omega : i + k + 2 ≠ i + 1) (Nat.cast_injective h)
    simp only [hne1, hne2, hne3, hne4, ↓reduceIte]; push_cast; ring

private lemma basis_natCast_one_eq_tent (x : ℝ) :
    BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 1 0 x = max 0 (1 - |x - 1|) := by
  rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
  have h10 : ((0 + 0 + 1 : ℕ) : ℝ) ≠ ((0 : ℕ) : ℝ) := by norm_num
  have h21 : ((0 + 0 + 2 : ℕ) : ℝ) ≠ ((0 + 1 : ℕ) : ℝ) := by norm_num
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10), ite_eq_right_iff.mpr (fun h ↦ absurd h h21)]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, sub_zero, div_one]
  norm_num only
  by_cases h1 : 0 ≤ x ∧ x < 1 <;> by_cases h2 : 1 ≤ x ∧ x < 2
  · exfalso; linarith [h1.2, h2.1]
  · simp only [h1, h2, and_self, ↓reduceIte]
    rw [abs_of_nonpos (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]; ring
  · simp only [h1, h2, and_self, ↓reduceIte]
    rw [abs_of_nonneg (by linarith [h2.1]), max_eq_right (by linarith [h2.2])]; ring
  · simp only [h1, h2, ↓reduceIte]
    have hnot1 : x < 0 ∨ 2 ≤ x := by
      by_contra h; push Not at h
      rcases lt_or_ge x 1 with hx1 | hx1
      · exact h1 ⟨h.1, hx1⟩
      · exact h2 ⟨hx1, h.2⟩
    rcases hnot1 with hx0 | hx2
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring

private lemma continuous_basis_natCast_succ (k : ℕ) :
    Continuous (BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 1) 0) := by
  induction k with
  | zero =>
    rw [show BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 1 0 = fun x ↦ max 0 (1 - |x - 1|) from
      funext basis_natCast_one_eq_tent]
    fun_prop
  | succ k ih =>
    have hfun : BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 2) 0 = fun x ↦
        (x / ((k + 2 : ℕ) : ℝ)) * BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 1) 0 x +
          (((k + 3 : ℕ) : ℝ) - x) / ((k + 2 : ℕ) : ℝ) *
            BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 1) 0 (x - 1) := by
      ext x; rw [BSpline.basis_succ_apply, basis_natCast_shift]
      have hne1 : ((0 + (k + 1) + 1 : ℕ) : ℝ) ≠ ((0 : ℕ) : ℝ) := fun h ↦
        (by omega : 0 + (k + 1) + 1 ≠ 0) (Nat.cast_injective h)
      have hne2 : ((0 + (k + 1) + 2 : ℕ) : ℝ) ≠ ((0 + 1 : ℕ) : ℝ) := fun h ↦
        (by omega : 0 + (k + 1) + 2 ≠ 0 + 1) (Nat.cast_injective h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      push_cast; ring
    rw [hfun]
    exact (((continuous_id.div_const _).mul ih).add
      (((continuous_const.sub continuous_id).div_const _).mul
        (ih.comp (continuous_id.sub continuous_const))))

private lemma basis_natCast_succ_eq_conv (k : ℕ) (x : ℝ) :
    BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 1) 0 x =
      (BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 0 0 ⋆ BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k 0) x := by
  let B := fun p y ↦ BSpline.basis (fun j : ℕ ↦ (j : ℝ)) p 0 y
  have hk_mono : Monotone (fun j : ℕ ↦ (j : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr h
  have hconv_eq : ∀ p y, (B 0 ⋆ B p) y = ∫ u in (y - 1)..y, B p u := fun p y ↦ by
    rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsplit : (fun t : ℝ ↦ B 0 t * B p (y - t)) =
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun t ↦ B p (y - t)) := by
      ext t; simp only [B, BSpline.basis_zero_apply, Nat.cast_zero, zero_add, Nat.cast_one,
        Set.indicator_apply, Set.mem_Ico]; split_ifs <;> ring
    rw [hsplit, integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun u ↦ B p u) y]; ring_nf
  rcases k with _ | k
  · change B 1 x = (B 0 ⋆ B 0) x
    rw [hconv_eq 0 x, show B 1 x = max 0 (1 - |x - 1|) from basis_natCast_one_eq_tent x]
    have hsub : (fun u : ℝ ↦ B 0 u) = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
      ext u; simp [B, BSpline.basis_zero_apply, Set.indicator_apply, Set.mem_Ico]
    rw [hsub, intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_indicator measurableSet_Ico,
      setIntegral_congr_set (EventuallyEqSet.inter (by rfl) Ioo_ae_eq_Ico.symm), Set.Ioo_inter_Ioo,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hmin : min x 1 = x := min_eq_left (by linarith)
      have hmax : max (x - 1) 0 = 0 := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonpos (by linarith),
        max_eq_left (by linarith : 1 - -(x - 1) ≤ 0),
        max_eq_right (by linarith : x - 0 ≤ 0)]
    · rcases le_or_gt x 1 with hx1 | hx1
      · have hmin : min x 1 = x := min_eq_left (by linarith)
        have hmax : max (x - 1) 0 = 0 := max_eq_right (by linarith)
        rw [hmin, hmax, abs_of_nonpos (by linarith),
          max_eq_right (by linarith : (0 : ℝ) ≤ 1 - -(x - 1)),
          max_eq_left (by linarith : (0 : ℝ) ≤ x - 0)]; ring
      · rcases le_or_gt x 2 with hx2 | hx2
        · have hmin : min x 1 = 1 := min_eq_right (by linarith)
          have hmax : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
          rw [hmin, hmax, abs_of_nonneg (by linarith),
            max_eq_right (by linarith : (0 : ℝ) ≤ 1 - (x - 1)),
            max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (x - 1))]
        · have hmin : min x 1 = 1 := min_eq_right (by linarith)
          have hmax : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
          rw [hmin, hmax, abs_of_nonneg (by linarith),
            max_eq_left (by linarith : 1 - (x - 1) ≤ 0),
            max_eq_right (by linarith : 1 - (x - 1) ≤ 0)]
  · let F : ℝ → ℝ := fun y ↦ (B 0 ⋆ B (k + 1)) y
    have hF_eq : ∀ y, F y = ∫ u in (y - 1)..y, B (k + 1) u := hconv_eq (k + 1)
    have hBk_cont : Continuous (B (k + 1)) := continuous_basis_natCast_succ k
    have hF_deriv : ∀ y : ℝ, HasDerivAt F (B (k + 1) y - B (k + 1) (y - 1)) y := fun y ↦ by
      have h0 : F = (fun z ↦ ∫ u in (0 : ℝ)..z, B (k + 1) u) -
          fun z ↦ ∫ u in (0 : ℝ)..(z - 1), B (k + 1) u := by
        ext z; rw [Pi.sub_apply, hF_eq z, ← intervalIntegral.integral_add_adjacent_intervals
          (hBk_cont.intervalIntegrable 0 (z - 1)) (hBk_cont.intervalIntegrable (z - 1) z)]; ring
      rw [h0]
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hBk_cont.intervalIntegrable 0 y)
        (hBk_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hBk_cont.continuousAt
      have hd2 : HasDerivAt (fun z ↦ ∫ u in (0 : ℝ)..(z - 1), B (k + 1) u)
          (B (k + 1) (y - 1)) y := by
        simpa [Function.comp_def] using (intervalIntegral.integral_hasDerivAt_right
          (hBk_cont.intervalIntegrable 0 (y - 1))
          (hBk_cont.stronglyMeasurableAtFilter volume (𝓝 (y - 1)))
          hBk_cont.continuousAt).comp y ((hasDerivAt_id y).sub_const 1)
      exact hd1.sub hd2
    have hB_deriv : ∀ y : ℝ,
        HasDerivWithinAt (B (k + 2)) (B (k + 1) y - B (k + 1) (y - 1)) (Set.Ici y) y := fun y ↦ by
      have hshift : (B (k + 2)) = BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) (k + 2) 1 := by
        ext z
        simpa [B] using (BSpline.zBasis_eq_basis_shift (fun j : ℤ ↦ (j : ℝ)) 1 (k + 2) 0 z).symm
      have hzd := BSpline.hasDerivWithinAt_Ici_zBasis_succ
        (fun _ _ h ↦ Int.cast_le.mpr h) (k + 1) 1 y
      rw [← hshift] at hzd
      have hval : BSpline.zBasisDeriv (fun j : ℤ ↦ (j : ℝ)) (k + 1) 1 y =
          B (k + 1) y - B (k + 1) (y - 1) := by
        rw [BSpline.zBasisDeriv_apply]
        have h1 : BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) (k + 1) 1 y = B (k + 1) y := by
          simpa [B] using BSpline.zBasis_eq_basis_shift (fun j : ℤ ↦ (j : ℝ)) 1 (k + 1) 0 y
        have h2 : BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) (k + 1) (1 + 1) y = B (k + 1) (y - 1) := by
          simpa [B, basis_natCast_shift] using
            BSpline.zBasis_eq_basis_shift (fun j : ℤ ↦ (j : ℝ)) 1 (k + 1) 1 y
        rw [h1, h2,
          show ((1 + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - ((1 - 1 : ℤ) : ℝ) = (k + 1 : ℝ) + 1 by
            push_cast; ring,
          show ((1 + ((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) = (k + 1 : ℝ) + 1 by
            push_cast; ring,
          show ((k + 1 : ℕ) : ℝ) + 1 = (k + 1 : ℝ) + 1 by push_cast; rfl,
          div_self (by positivity), one_mul, one_mul]
      rwa [hval] at hzd
    let a : ℝ := min (-1) x
    have ha_neg : a < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hFa : F a = 0 := by
      have hzero : ∀ u ∈ Set.uIcc (a - 1) a, B (k + 1) u = 0 := fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact BSpline.basis_eq_zero_of_lt hk_mono (by linarith [hu.2, ha_neg])
      rw [hF_eq a, intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hBa : B (k + 2) a = 0 := BSpline.basis_eq_zero_of_lt hk_mono (by simpa using ha_neg)
    exact eq_of_has_deriv_right_eq (a := a) (b := x) (fun y _ ↦ hB_deriv y)
      (fun y _ ↦ (hF_deriv y).hasDerivWithinAt)
      (continuous_basis_natCast_succ (k + 1)).continuousOn
      (fun y _ ↦ (hF_deriv y).continuousAt.continuousWithinAt)
      (by rw [hBa, hFa]) x ⟨min_le_right _ _, le_rfl⟩

/-- Exact convolution recursion for uniform B-spline densities: for every degree `k : ℕ` and
mesh size `0 < h`, `unifBSplineDensity (k + 1) h = unifBSplineDensity 0 h ⋆ unifBSplineDensity k h`.
-/
theorem unifBSplineDensity_succ_eq_convolution (k : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    unifBSplineDensity (k + 1) h x = (unifBSplineDensity 0 h ⋆ unifBSplineDensity k h) x := by
  rw [unifBSplineDensity_eq_rescale (k + 1) hh x, basis_natCast_succ_eq_conv k (x / h),
    convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub : ∀ t : ℝ, unifBSplineDensity 0 h t * unifBSplineDensity k h (x - t) =
      h⁻¹ * (h⁻¹ * (BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 0 0 (h⁻¹ * t) *
        BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k 0 (h⁻¹ * x - h⁻¹ * t))) := fun t ↦ by
    rw [unifBSplineDensity_eq_rescale 0 hh t, unifBSplineDensity_eq_rescale k hh (x - t),
      show t / h = h⁻¹ * t by ring, show (x - t) / h = h⁻¹ * x - h⁻¹ * t by ring]
    ring
  simp_rw [hsub, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) 0 0 u *
        BSpline.basis (fun j : ℕ ↦ (j : ℝ)) k 0 (h⁻¹ * x - u)) h⁻¹
  simp only [inv_inv, smul_eq_mul] at hcomp
  rw [abs_of_pos hh] at hcomp
  rw [hcomp, show x / h = h⁻¹ * x by ring]
  field_simp [hh.ne']

private lemma measurable_basis_unif (k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0) := by
  induction k with
  | zero =>
    rw [show BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) 0 0 =
        Set.indicator (Set.Ico 0 h) (fun _ ↦ (1 : ℝ)) by
      ext x; rw [BSpline.basis_zero_apply]; simp [Set.indicator_apply, Set.mem_Ico]]
    exact measurable_const.indicator measurableSet_Ico
  | succ k _ =>
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · rw [show BSpline.basis (fun j : ℕ ↦ (0 : ℝ) * (j : ℝ)) (k + 1) 0 = 0 from
        funext fun x ↦ BSpline.basis_eq_zero_of_eq (monotone_unifKnot 0 le_rfl) (by simp) x]
      exact measurable_zero
    · rw [show BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) (k + 1) 0 =
          fun x ↦ BSpline.basis (fun j : ℕ ↦ (j : ℝ)) (k + 1) 0 (x / h) from
        funext (basis_unifKnot_eq_rescale (k + 1) 0 hh_pos)]
      exact (continuous_basis_natCast_succ k).measurable.comp (measurable_id.div_const h)

private lemma integrable_pow_mul_unifBSplineDensity (k r : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : ℝ ↦ x ^ r * unifBSplineDensity k h x) := by
  have hk_mono := monotone_unifKnot h hh.le
  let R : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsupp : Function.support (fun x : ℝ ↦ x ^ r * unifBSplineDensity k h x) ⊆ Set.Icc 0 R := by
    intro x hx; rw [Function.mem_support] at hx
    have hb : BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0 x ≠ 0 := fun h0 ↦
      hx (by rw [unifBSplineDensity_def, h0, mul_zero, mul_zero])
    have hmem := BSpline.mem_Ico_of_basis_ne_zero hk_mono hb
    simp only [Nat.cast_zero, mul_zero, zero_add] at hmem
    exact ⟨hmem.1, by linarith [hmem.2, show R = h * ((k + 1 : ℕ) : ℝ) from mul_comm _ _]⟩
  have hm : Measurable (fun x : ℝ ↦ x ^ r * unifBSplineDensity k h x) :=
    (measurable_id.pow_const r).mul ((measurable_basis_unif k hh.le).const_mul h⁻¹)
  have hion : IntegrableOn (fun x : ℝ ↦ x ^ r * unifBSplineDensity k h x) (Set.Icc 0 R) :=
    IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable.restrict
      (R ^ r * h⁻¹) (ae_restrict_mem measurableSet_Icc |>.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1,
          abs_of_nonneg (unifBSplineDensity_nonneg k hh.le x), unifBSplineDensity_def]
        exact mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 r)
          (mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (BSpline.basis_le_one hk_mono k 0 x))
          (mul_nonneg (inv_nonneg.mpr hh.le) (BSpline.basis_nonneg hk_mono k 0 x))
          (pow_nonneg hR r))
  rw [← Set.indicator_eq_self.mpr hsupp]
  exact hion.integrable_indicator measurableSet_Icc

private lemma bdd_pow_mul_unifBSplineDensity (k r : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, ∀ x : ℝ, |x ^ r * unifBSplineDensity k h x| ≤ C := by
  have hk_mono := monotone_unifKnot h hh.le
  let R : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R ^ r * h⁻¹, fun x ↦ ?_⟩
  by_cases hb : BSpline.basis (fun j : ℕ ↦ h * (j : ℝ)) k 0 x = 0
  · rw [unifBSplineDensity_def, hb, mul_zero, mul_zero, abs_zero]
    exact mul_nonneg (pow_nonneg hR r) (inv_nonneg.mpr hh.le)
  · have hmem := BSpline.mem_Ico_of_basis_ne_zero hk_mono hb
    simp only [Nat.cast_zero, mul_zero, zero_add] at hmem
    rw [abs_mul, abs_pow, abs_of_nonneg hmem.1,
      abs_of_nonneg (unifBSplineDensity_nonneg k hh.le x), unifBSplineDensity_def]
    exact mul_le_mul (pow_le_pow_left₀ hmem.1
        (by linarith [hmem.2, show R = h * ((k + 1 : ℕ) : ℝ) from mul_comm _ _]) r)
      (mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (BSpline.basis_le_one hk_mono k 0 x))
      (mul_nonneg (inv_nonneg.mpr hh.le) (BSpline.basis_nonneg hk_mono k 0 x))
      (pow_nonneg hR r)

private lemma integrable_conv_slice {f g : ℝ → ℝ} (hf : Integrable f) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ y : ℝ, |g y| ≤ C) (x : ℝ) :
    Integrable (fun y : ℝ ↦ f y * g (x - y)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have h := hf.bdd_mul
    (hg_meas.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (x - y))
  simpa [mul_comm] using h

private lemma unif_moments_conv {k₁ k₂ : ℕ} {h : ℝ} (hh : 0 < h)
    (hm1 : ∫ x, unifBSplineDensity k₁ h x = 1) (hm2 : ∫ x, unifBSplineDensity k₂ h x = 1) :
    probMean (unifBSplineDensity k₁ h ⋆ unifBSplineDensity k₂ h) =
        probMean (unifBSplineDensity k₁ h) + probMean (unifBSplineDensity k₂ h) ∧
      probVar (unifBSplineDensity k₁ h ⋆ unifBSplineDensity k₂ h) =
        probVar (unifBSplineDensity k₁ h) + probVar (unifBSplineDensity k₂ h) := by
  have hi : ∀ p r, Integrable (fun x ↦ x ^ r * unifBSplineDensity p h x) :=
    fun p r ↦ integrable_pow_mul_unifBSplineDensity p r hh
  have hb : ∀ p r, ∃ C, ∀ x, |x ^ r * unifBSplineDensity p h x| ≤ C :=
    fun p r ↦ bdd_pow_mul_unifBSplineDensity p r hh
  have hm : ∀ p, Measurable (unifBSplineDensity p h) :=
    fun p ↦ (measurable_basis_unif p hh.le).const_mul h⁻¹
  have hi0 : ∀ p, Integrable (unifBSplineDensity p h) := fun p ↦ by simpa using hi p 0
  have hi1 : ∀ p, Integrable (fun x ↦ x * unifBSplineDensity p h x) := fun p ↦ by
    simpa using hi p 1
  have hb0 : ∀ p, ∃ C, ∀ x, |unifBSplineDensity p h x| ≤ C := fun p ↦ by simpa using hb p 0
  have hb1 : ∀ p, ∃ C, ∀ x, |x * unifBSplineDensity p h x| ≤ C := fun p ↦ by simpa using hb p 1
  let μ₁ := probMean (unifBSplineDensity k₁ h)
  let μ₂ := probMean (unifBSplineDensity k₂ h)
  have hfc1 : Integrable (fun y ↦ (y - μ₁) * unifBSplineDensity k₁ h y) := by
    rw [show (fun y ↦ (y - μ₁) * unifBSplineDensity k₁ h y) =
        (fun y ↦ y * unifBSplineDensity k₁ h y) - fun y ↦ μ₁ * unifBSplineDensity k₁ h y from
      funext fun y ↦ by rw [Pi.sub_apply, sub_mul]]
    exact (hi1 k₁).sub ((hi0 k₁).const_mul _)
  have hfc2 : Integrable (fun y ↦ (y - μ₁) ^ 2 * unifBSplineDensity k₁ h y) := by
    rw [show (fun y ↦ (y - μ₁) ^ 2 * unifBSplineDensity k₁ h y) =
        fun y ↦ y ^ 2 * unifBSplineDensity k₁ h y - 2 * μ₁ * (y * unifBSplineDensity k₁ h y) +
          μ₁ ^ 2 * unifBSplineDensity k₁ h y from funext fun y ↦ by ring]
    exact ((hi k₁ 2).sub ((hi1 k₁).const_mul _)).add ((hi0 k₁).const_mul _)
  have hbc1 : ∃ C, ∀ y, |(y - μ₂) * unifBSplineDensity k₂ h y| ≤ C := by
    obtain ⟨C1, hC1⟩ := hb1 k₂; obtain ⟨C0, hC0⟩ := hb0 k₂
    refine ⟨C1 + |μ₂| * C0, fun y ↦ ?_⟩
    calc |(y - μ₂) * unifBSplineDensity k₂ h y|
        = |y * unifBSplineDensity k₂ h y - μ₂ * unifBSplineDensity k₂ h y| := by ring_nf
      _ ≤ |y * unifBSplineDensity k₂ h y| + |μ₂| * |unifBSplineDensity k₂ h y| := by
          simpa [abs_mul] using abs_sub (y * unifBSplineDensity k₂ h y)
            (μ₂ * unifBSplineDensity k₂ h y)
      _ ≤ C1 + |μ₂| * C0 := by gcongr; exacts [hC1 y, hC0 y]
  have hbc2 : ∃ C, ∀ y, |(y - μ₂) ^ 2 * unifBSplineDensity k₂ h y| ≤ C := by
    obtain ⟨C2, hC2⟩ := hb k₂ 2; obtain ⟨C1, hC1⟩ := hb1 k₂; obtain ⟨C0, hC0⟩ := hb0 k₂
    refine ⟨C2 + 2 * |μ₂| * C1 + μ₂ ^ 2 * C0, fun y ↦ ?_⟩
    calc |(y - μ₂) ^ 2 * unifBSplineDensity k₂ h y|
        = |(y ^ 2 * unifBSplineDensity k₂ h y - 2 * μ₂ * (y * unifBSplineDensity k₂ h y)) +
            μ₂ ^ 2 * unifBSplineDensity k₂ h y| := by ring_nf
      _ ≤ |y ^ 2 * unifBSplineDensity k₂ h y| + 2 * |μ₂| * |y * unifBSplineDensity k₂ h y| +
            μ₂ ^ 2 * |unifBSplineDensity k₂ h y| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
          · rw [abs_mul (2 * μ₂), abs_mul 2 μ₂, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          · rw [abs_mul, abs_sq]
      _ ≤ C2 + 2 * |μ₂| * C1 + μ₂ ^ 2 * C0 := by gcongr; exacts [hC2 y, hC1 y, hC0 y]
  refine ⟨probMean_convolution (hi0 k₁) (hi0 k₂) (hi1 k₁) (hi1 k₂)
      (fun x ↦ integrable_conv_slice (hi1 k₁) (hm k₂) (hb0 k₂) x)
      (fun x ↦ integrable_conv_slice (hi0 k₁) (measurable_id.mul (hm k₂)) (hb1 k₂) x) hm1 hm2,
    probVar_convolution (hi0 k₁) (hi0 k₂) (hi1 k₁) (hi1 k₂) (hi k₁ 2) (hi k₂ 2)
      (fun x ↦ integrable_conv_slice (hi1 k₁) (hm k₂) (hb0 k₂) x)
      (fun x ↦ integrable_conv_slice (hi0 k₁) (measurable_id.mul (hm k₂)) (hb1 k₂) x)
      (fun x ↦ integrable_conv_slice hfc2 (hm k₂) (hb0 k₂) x)
      (fun x ↦ integrable_conv_slice hfc1 ((measurable_id.sub_const _).mul (hm k₂)) hbc1 x)
      (fun x ↦ integrable_conv_slice (hi0 k₁)
        (((measurable_id.sub_const _).pow_const 2).mul (hm k₂)) hbc2 x) hm1 hm2⟩

/-- Exact mass, mean, and variance of `ImageSegmentation.unifBSplineDensity 0 h` (`0 < h`):
mass `1`, mean `h / 2`, and variance `h ^ 2 / 12`. -/
theorem unifBSplineDensity_zero_moments {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, unifBSplineDensity 0 h x = 1) ∧
    (probMean (unifBSplineDensity 0 h) = h / 2) ∧
    (probVar (unifBSplineDensity 0 h) = h ^ 2 / 12) := by
  have hind : ∀ p : ℝ → ℝ, (fun x : ℝ ↦ p x * unifBSplineDensity 0 h x) =
      Set.indicator (Set.Ico 0 h) (fun x ↦ h⁻¹ * p x) := fun p ↦ by
    ext x
    by_cases hx : 0 ≤ x ∧ x < h
    · simp [unifBSplineDensity_zero_degree, Set.mem_Ico, hx, mul_comm]
    · simp [unifBSplineDensity_zero_degree, Set.mem_Ico, hx]
  have hmass : ∫ x : ℝ, unifBSplineDensity 0 h x = 1 := by
    have h0 := hind (fun _ ↦ 1); simp only [one_mul, mul_one] at h0
    rw [h0, integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_inv_cancel₀ hh.ne']
  have hmean : probMean (unifBSplineDensity 0 h) = h / 2 := by
    rw [probMean_def, hind (fun x ↦ x), integral_indicator measurableSet_Ico,
      setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_const_mul, integral_id]
    field_simp [hh.ne']; ring
  have hvar : probVar (unifBSplineDensity 0 h) = h ^ 2 / 12 := by
    rw [probVar_def, hmean, hind (fun x ↦ (x - h / 2) ^ 2),
      integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (h / 2), integral_pow]
    field_simp [hh.ne']; ring
  exact ⟨hmass, hmean, hvar⟩

/-- Exact moments of the degree-`k` uniform B-spline density (`0 < h`):
mass `1`, mean `(k + 1) * h / 2`, and variance `(k + 1) * h ^ 2 / 12`. -/
theorem probVar_unifBSplineDensity (k : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, unifBSplineDensity k h x = 1) ∧
    (probMean (unifBSplineDensity k h) = ((k : ℝ) + 1) * h / 2) ∧
    (probVar (unifBSplineDensity k h) = ((k : ℝ) + 1) * h ^ 2 / 12) := by
  induction k with
  | zero => simpa using unifBSplineDensity_zero_moments hh
  | succ k ih =>
    obtain ⟨hm_k, hmu_k, hvar_k⟩ := ih
    obtain ⟨hm_0, hmu_0, hvar_0⟩ := unifBSplineDensity_zero_moments hh
    have hconv : unifBSplineDensity (k + 1) h = unifBSplineDensity 0 h ⋆ unifBSplineDensity k h :=
      funext (unifBSplineDensity_succ_eq_convolution k hh)
    have hmom := unif_moments_conv hh hm_0 hm_k
    refine ⟨?_, ?_, ?_⟩
    · rw [hconv]
      exact integral_convolution_eq_one
        (by simpa using integrable_pow_mul_unifBSplineDensity 0 0 hh)
        (by simpa using integrable_pow_mul_unifBSplineDensity k 0 hh) hm_0 hm_k
    · rw [hconv, hmom.1, hmu_0, hmu_k]; push_cast; ring
    · rw [hconv, hmom.2, hvar_0, hvar_k]; push_cast; ring

/-- **Exact two-pass B-spline smoothing kernel variance**: convolving two degree-`k`
uniform B-spline densities produces variance `2 * ((k + 1) * h^2 / 12)` =
`bsplineSmoothingWidth k h ^ 2`. -/
theorem probVar_twoPassBSplineKernel (k : ℕ) {h : ℝ} (hh : 0 < h) :
    probVar (unifBSplineDensity k h ⋆ unifBSplineDensity k h) = bsplineSmoothingWidth k h ^ 2 := by
  obtain ⟨hm_k, _, hvar_k⟩ := probVar_unifBSplineDensity k hh
  rw [(unif_moments_conv hh hm_k hm_k).2, hvar_k, bsplineSmoothingWidth_sq]; ring

/-! ### 3. 1D Boxcar Feature and Fourier Convolution Identity -/

/-- Idealized 1D boxcar feature grayscale function $g(x) = 1$ if $|x| < \ell/2$
and $0$ otherwise. -/
@[expose] noncomputable def boxcarFeature (ℓ x : ℝ) : ℝ :=
  if |x| < ℓ / 2 then 1 else 0

/-- Definitional formula for `ImageSegmentation.boxcarFeature`. -/
theorem boxcarFeature_def (ℓ x : ℝ) :
    boxcarFeature ℓ x = if |x| < ℓ / 2 then 1 else 0 := rfl

/-- `ImageSegmentation.boxcarFeature` is an even function of `x`. -/
@[simp, grind =]
theorem boxcarFeature_neg (ℓ x : ℝ) : boxcarFeature ℓ (-x) = boxcarFeature ℓ x := by
  simp [boxcarFeature_def]

/-- Nonnegativity of `ImageSegmentation.boxcarFeature`. -/
theorem boxcarFeature_nonneg (ℓ x : ℝ) : 0 ≤ boxcarFeature ℓ x := by
  rw [boxcarFeature_def]; split_ifs <;> norm_num

/-- Upper bound `≤ 1` for `ImageSegmentation.boxcarFeature`. -/
theorem boxcarFeature_le_one (ℓ x : ℝ) : boxcarFeature ℓ x ≤ 1 := by
  rw [boxcarFeature_def]; split_ifs <;> norm_num

/-- `ImageSegmentation.boxcarFeature ℓ` is the indicator of `Set.Ioo (-(ℓ / 2)) (ℓ / 2)`. -/
theorem boxcarFeature_eq_indicator (ℓ : ℝ) :
    boxcarFeature ℓ = Set.indicator (Set.Ioo (-(ℓ / 2)) (ℓ / 2)) (fun _ ↦ (1 : ℝ)) := by
  ext x
  by_cases hx : |x| < ℓ / 2
  · simp [boxcarFeature_def, Set.mem_Ioo, abs_lt.mp hx, hx]
  · have hnot : ¬(-(ℓ / 2) < x ∧ x < ℓ / 2) := fun h ↦ hx (abs_lt.mpr h)
    simp [boxcarFeature_def, Set.mem_Ioo, hnot, hx]

/-- Lebesgue integrability of `ImageSegmentation.boxcarFeature ℓ` on `ℝ`. -/
theorem integrable_boxcarFeature (ℓ : ℝ) : Integrable (boxcarFeature ℓ) := by
  rw [boxcarFeature_eq_indicator]
  exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator
    measurableSet_Ioo

/-- Exact mass `∫ x, boxcarFeature ℓ x = ℓ` for `0 ≤ ℓ`. -/
theorem integral_boxcarFeature {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∫ x : ℝ, boxcarFeature ℓ x = ℓ := by
  rw [boxcarFeature_eq_indicator, integral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
  ring

/-- **Fourier transform of the 1D boxcar feature**:
for `0 ≤ ℓ`, `𝓕 (fun x ↦ (boxcarFeature ℓ x : ℂ)) ξ = ((ℓ * Real.sinc (Real.pi * ℓ * ξ) : ℝ) : ℂ)`.
-/
theorem fourier_boxcarFeature {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (boxcarFeature ℓ x : ℂ)) ξ =
      ((ℓ * Real.sinc (Real.pi * ℓ * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hind : (fun x : ℝ ↦
        Complex.exp (((-2 * Real.pi * (inner ℝ x ξ : ℝ) : ℝ) : ℂ) * Complex.I) •
          (boxcarFeature ℓ x : ℂ)) =
      Set.indicator (Set.Ioo (-(ℓ / 2)) (ℓ / 2)) (fun x : ℝ ↦
        Complex.exp ((-(2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I) * (x : ℂ))) := by
    ext x; rw [boxcarFeature_eq_indicator, Set.indicator_apply, Set.indicator_apply]
    split_ifs with hx
    · simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Complex.ofReal_one, mul_one]
      congr 1; push_cast; ring
    · simp
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_pos
  · simp
  · by_cases hξ : ξ = 0
    · subst hξ; simp [Real.sinc_zero]
    · let c : ℂ := -(2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I
      have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, hξ, Complex.I_ne_zero]
      rw [integral_exp_mul_complex hc,
        Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hℓ_pos.ne') hξ)]
      have htop : c * ((ℓ / 2 : ℝ) : ℂ) = (((-(Real.pi * ℓ * ξ) : ℝ) : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      have hbot : c * ((-(ℓ / 2 : ℝ) : ℝ) : ℂ) = ((Real.pi * ℓ * ξ : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [htop, hbot, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_mul]
      rw [show (Real.cos (Real.pi * ℓ * ξ) + -(Real.sin (Real.pi * ℓ * ξ) : ℂ) * Complex.I) -
            (Real.cos (Real.pi * ℓ * ξ) + (Real.sin (Real.pi * ℓ * ξ) : ℂ) * Complex.I) =
          -(2 * (Real.sin (Real.pi * ℓ * ξ) : ℂ) * Complex.I) by ring]
      dsimp [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_pos.ne'
      field_simp [hpi, hξc, hℓc, Complex.I_ne_zero]

/-- Spatial integral representation of the boxcar-Gaussian convolution
`(boxcarFeature ℓ ⋆ gaussianKernel σ) x` for `0 ≤ ℓ`. -/
theorem boxcarFeature_convolution_gaussianKernel_eq_intervalIntegral {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (σ x : ℝ) :
    (boxcarFeature ℓ ⋆ gaussianKernel σ) x =
      ∫ t in (-(ℓ / 2))..(ℓ / 2), gaussianKernel σ (x - t) := by
  rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hind : (fun t : ℝ ↦ boxcarFeature ℓ t * gaussianKernel σ (x - t)) =
      Set.indicator (Set.Ioo (-(ℓ / 2)) (ℓ / 2)) (fun t ↦ gaussianKernel σ (x - t)) := by
    ext t; rw [boxcarFeature_eq_indicator, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> ring
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- **Filtered level-set Fourier spectrum**:
by `Real.fourier_mul_convolution_eq`, for `0 ≤ ℓ` and `0 < σ`,
`𝓕 (fun x ↦ ((boxcarFeature ℓ ⋆ gaussianKernel σ) x : ℂ)) ξ` equals
`ℓ * Real.sinc (Real.pi * ℓ * ξ) * Complex.exp (-(2 * Real.pi ^ 2 * ξ ^ 2 * σ ^ 2))`. -/
theorem fourier_boxcarFeature_convolution_gaussianKernel {ℓ σ : ℝ} (hℓ : 0 ≤ ℓ) (hσ : 0 < σ)
    (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((boxcarFeature ℓ ⋆ gaussianKernel σ) x : ℂ)) ξ =
      (ℓ : ℂ) * (Real.sinc (Real.pi * ℓ * ξ) : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * (σ : ℂ) ^ 2)) := by
  have hfun : (fun x : ℝ ↦ ((boxcarFeature ℓ ⋆ gaussianKernel σ) x : ℂ)) =
      (fun x : ℝ ↦ (boxcarFeature ℓ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ ↦ (gaussianKernel σ x : ℂ)) := by
    ext x; rw [convolution_def, convolution_mul]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hint : Integrable (fun t : ℝ ↦ boxcarFeature ℓ t * gaussianKernel σ (x - t)) := by
      have hbd : ∀ t : ℝ, ‖gaussianKernel σ (x - t)‖ ≤ (σ * Real.sqrt (2 * Real.pi))⁻¹ := fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianKernel_nonneg hσ.le (x - t)),
          gaussianKernel_def]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have h := (integrable_boxcarFeature ℓ).bdd_mul
        ((continuous_gaussianKernel σ).comp
          ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ hbd t)
      simpa [mul_comm] using h
    have hcomp := Complex.ofRealCLM.integral_comp_comm hint
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hcomp.symm
  rw [hfun]
  have hconv : 𝓕 ((fun x : ℝ ↦ (boxcarFeature ℓ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ ↦ (gaussianKernel σ x : ℂ))) ξ =
      𝓕 (fun x : ℝ ↦ (boxcarFeature ℓ x : ℂ)) ξ *
        𝓕 (fun x : ℝ ↦ (gaussianKernel σ x : ℂ)) ξ := by
    convert Real.fourier_mul_convolution_eq (R := ℂ) (E := ℝ)
      (by convert (integrable_boxcarFeature ℓ).ofReal)
      (by convert (integrable_gaussianKernel σ).ofReal) ξ
  rw [hconv, fourier_boxcarFeature hℓ ξ, fourier_gaussianKernel hσ ξ]
  simp [Complex.ofReal_mul]

/-! ### 4. Ortiz Cosine Series and Spatial Gaussian Limit -/

/-- Midpoint quadrature node $\mu(m, n) = \frac{(2n - 1)\ell}{4m}$ for $n \in \{1, \dots, m\}$.
-/
@[expose] noncomputable def ortizNode (ℓ : ℝ) (m n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 1) * ℓ / (4 * (m : ℝ))

/-- Definitional formula for `ImageSegmentation.ortizNode`. -/
theorem ortizNode_def (ℓ : ℝ) (m n : ℕ) :
    ortizNode ℓ m n = (2 * (n : ℝ) - 1) * ℓ / (4 * (m : ℝ)) := rfl

/-- At `m = 0`, `ImageSegmentation.ortizNode` vanishes by real division convention. -/
@[simp, grind =]
theorem ortizNode_zero_steps (ℓ : ℝ) (n : ℕ) : ortizNode ℓ 0 n = 0 := by
  simp [ortizNode_def]

/-- At feature width `ℓ = 0`, `ImageSegmentation.ortizNode` vanishes identically. -/
@[simp, grind =]
theorem ortizNode_zero_length (m n : ℕ) : ortizNode 0 m n = 0 := by
  simp [ortizNode_def]

/-- For `0 ≤ ℓ` and `1 ≤ n ≤ m`, `ortizNode ℓ m n ∈ Set.Icc 0 (ℓ / 2)`. -/
theorem ortizNode_mem_Icc {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    ortizNode ℓ m n ∈ Set.Icc 0 (ℓ / 2) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hn1.trans hnm))
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnmr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  rw [ortizNode_def, Set.mem_Icc]
  refine ⟨div_nonneg (mul_nonneg (by linarith) hℓ) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith

/-- Ortiz $m$-term midpoint cosine sum approximating $\mathrm{sinc}(\pi \ell \xi)$:
`(1 / m) * ∑ j ∈ Finset.range m, Real.cos (2 * ortizNode ℓ m (j + 1) * Real.pi * ξ)`. -/
@[expose] noncomputable def ortizCosSum (ℓ ξ : ℝ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, Real.cos (2 * ortizNode ℓ m (j + 1) * Real.pi * ξ)

/-- Definitional formula for `ImageSegmentation.ortizCosSum`. -/
theorem ortizCosSum_def (ℓ ξ : ℝ) (m : ℕ) :
    ortizCosSum ℓ ξ m =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, Real.cos (2 * ortizNode ℓ m (j + 1) * Real.pi * ξ) :=
  rfl

/-- At `m = 0`, `ImageSegmentation.ortizCosSum` vanishes. -/
@[simp, grind =]
theorem ortizCosSum_zero (ℓ ξ : ℝ) : ortizCosSum ℓ ξ 0 = 0 := by
  simp [ortizCosSum_def]

/-- `Finset.Icc 1 m` indexing equivalence for `ImageSegmentation.ortizCosSum`. -/
theorem ortizCosSum_eq_sum_Icc (ℓ ξ : ℝ) (m : ℕ) :
    ortizCosSum ℓ ξ m =
      (1 / (m : ℝ)) * ∑ n ∈ Finset.Icc 1 m, Real.cos (2 * ortizNode ℓ m n * Real.pi * ξ) := by
  rw [ortizCosSum_def]; congr 1
  have hset : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by ext n; simp
  rw [hset, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [add_comm]

/-- Division-free telescoping identity for `ImageSegmentation.ortizCosSum`: for every `m ≠ 0`,
`2 * m * Real.sin (Real.pi * ℓ * ξ / (2 * m)) * ortizCosSum ℓ ξ m = Real.sin (Real.pi * ℓ * ξ)`. -/
theorem two_mul_sin_mul_ortizCosSum (ℓ ξ : ℝ) {m : ℕ} (hm : m ≠ 0) :
    2 * (m : ℝ) * Real.sin (Real.pi * ℓ * ξ / (2 * (m : ℝ))) * ortizCosSum ℓ ξ m =
      Real.sin (Real.pi * ℓ * ξ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let a : ℝ := Real.pi * ℓ * ξ / (m : ℝ)
  let b : ℝ := Real.pi * ℓ * ξ / (2 * (m : ℝ))
  have harg : ∀ j : ℕ, 2 * ortizNode ℓ m (j + 1) * Real.pi * ξ = a * (j : ℝ) + b := fun j ↦ by
    rw [ortizNode_def]; dsimp [a, b]; push_cast; field_simp [hm0]; ring
  rw [ortizCosSum_def]; simp_rw [harg]
  have hcancel : 2 * (m : ℝ) * Real.sin b * ((1 / (m : ℝ)) *
        ∑ j ∈ Finset.range m, Real.cos (a * (j : ℝ) + b)) =
      2 * (Real.sin (a / 2) * ∑ j ∈ Finset.range m, Real.cos (a * (j : ℝ) + b)) := by
    rw [show a / 2 = b by dsimp [a, b]; ring]; field_simp [hm0]
  rw [hcancel, Real.sin_mul_sum_cos m a b,
    show ((m : ℝ) * a / 2) = Real.pi * ℓ * ξ / 2 by dsimp [a]; field_simp [hm0],
    show (((m : ℝ) - 1) * a / 2 + b) = Real.pi * ℓ * ξ / 2 by dsimp [a, b]; field_simp [hm0]; ring,
    ← mul_assoc, ← Real.sin_two_mul]
  congr 1; ring

/-- **Exact finite Ortiz cosine-sum formula**: for `m ≠ 0` and
`Real.sin (Real.pi * ℓ * ξ / (2 * m)) ≠ 0`,
`ortizCosSum ℓ ξ m = Real.sin (Real.pi * ℓ * ξ) / (2 * m * Real.sin (Real.pi * ℓ * ξ / (2 * m)))`.
-/
theorem ortizCosSum_eq_sin_div {ℓ ξ : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hsin : Real.sin (Real.pi * ℓ * ξ / (2 * (m : ℝ))) ≠ 0) :
    ortizCosSum ℓ ξ m =
      Real.sin (Real.pi * ℓ * ξ) / (2 * (m : ℝ) * Real.sin (Real.pi * ℓ * ξ / (2 * (m : ℝ)))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hden : 2 * (m : ℝ) * Real.sin (Real.pi * ℓ * ξ / (2 * (m : ℝ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hm0) hsin
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact two_mul_sin_mul_ortizCosSum ℓ ξ hm)

/-- **Convergence of the Ortiz cosine sum to `sinc`**:
`ortizCosSum ℓ ξ m → Real.sinc (Real.pi * ℓ * ξ)` as `m → ∞`. -/
theorem tendsto_ortizCosSum_eq_sinc (ℓ ξ : ℝ) :
    Filter.Tendsto (ortizCosSum ℓ ξ) Filter.atTop (nhds (Real.sinc (Real.pi * ℓ * ξ))) := by
  set θ : ℝ := Real.pi * ℓ * ξ
  by_cases hθ : θ = 0
  · have h1 : ∀ m : ℕ, 1 ≤ m → ortizCosSum ℓ ξ m = 1 := fun m hm ↦ by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
      have harg : ∀ j ∈ Finset.range m,
          Real.cos (2 * ortizNode ℓ m (j + 1) * Real.pi * ξ) = 1 := fun j _ ↦ by
        rw [ortizNode_def]
        rw [show 2 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * ℓ / (4 * (m : ℝ))) * Real.pi * ξ =
            (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * (m : ℝ)) * θ by dsimp [θ]; ring,
          hθ, mul_zero, Real.cos_zero]
      rw [ortizCosSum_def, Finset.sum_congr rfl harg, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hm0]
    rw [show Real.sinc θ = 1 by rw [hθ, Real.sinc_zero]]
    exact tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun m hm ↦ (h1 m hm).symm)
  · have htend_arg : Filter.Tendsto (fun m : ℕ ↦ θ / (2 * (m : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)
    have htend_sinc : Filter.Tendsto (fun m : ℕ ↦ Real.sinc (θ / (2 * (m : ℝ))))
        Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.sinc_zero] using
        Real.continuous_sinc.continuousAt.tendsto.comp htend_arg
    have hdiv : Filter.Tendsto (fun m : ℕ ↦ Real.sinc θ / Real.sinc (θ / (2 * (m : ℝ))))
        Filter.atTop (nhds (Real.sinc θ)) := by
      simpa [Pi.div_def] using
        (tendsto_const_nhds (x := Real.sinc θ)).div htend_sinc one_ne_zero
    have hev_nz : ∀ᶠ m : ℕ in Filter.atTop, Real.sinc (θ / (2 * (m : ℝ))) ≠ 0 :=
      htend_sinc.eventually_ne one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hev_nz] with m hm hsnz
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have h2m : 2 * (m : ℝ) * Real.sin (θ / (2 * (m : ℝ))) =
        θ * Real.sinc (θ / (2 * (m : ℝ))) := by
      rw [Real.sinc_of_ne_zero (div_ne_zero hθ (mul_ne_zero two_ne_zero hm0))]
      field_simp [hm0, hθ]
    have hid := two_mul_sin_mul_ortizCosSum ℓ ξ hm_ne
    change 2 * (m : ℝ) * Real.sin (θ / (2 * (m : ℝ))) * ortizCosSum ℓ ξ m = Real.sin θ at hid
    rw [h2m] at hid
    rw [Real.sinc_of_ne_zero hθ]
    field_simp [hθ, hsnz]; linarith

/-- Spatial $m$-term symmetric Gaussian sum approximating the smoothed boxcar level set:
`ortizLevelSet σ ℓ m x` averages `gaussianKernel σ (x - μ)` and `gaussianKernel σ (x + μ)` over
the midpoint nodes `μ = ortizNode ℓ m (j + 1)`. -/
@[expose] noncomputable def ortizLevelSet (σ ℓ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (ℓ / (σ * Real.sqrt (2 * Real.pi))) * ((1 / (2 * (m : ℝ))) *
    ∑ j ∈ Finset.range m,
      (Real.exp (-((x - ortizNode ℓ m (j + 1)) ^ 2) / (2 * σ ^ 2)) +
       Real.exp (-((x + ortizNode ℓ m (j + 1)) ^ 2) / (2 * σ ^ 2))))

/-- Definitional formula for `ImageSegmentation.ortizLevelSet`. -/
theorem ortizLevelSet_def (σ ℓ : ℝ) (m : ℕ) (x : ℝ) :
    ortizLevelSet σ ℓ m x =
      (ℓ / (σ * Real.sqrt (2 * Real.pi))) * ((1 / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.range m,
          (Real.exp (-((x - ortizNode ℓ m (j + 1)) ^ 2) / (2 * σ ^ 2)) +
           Real.exp (-((x + ortizNode ℓ m (j + 1)) ^ 2) / (2 * σ ^ 2)))) := rfl

/-- At `m = 0`, `ImageSegmentation.ortizLevelSet` vanishes. -/
@[simp, grind =]
theorem ortizLevelSet_zero_steps (σ ℓ x : ℝ) : ortizLevelSet σ ℓ 0 x = 0 := by
  simp [ortizLevelSet_def]

/-- At `σ = 0`, `ImageSegmentation.ortizLevelSet` vanishes. -/
@[simp, grind =]
theorem ortizLevelSet_zero_width (ℓ : ℝ) (m : ℕ) (x : ℝ) : ortizLevelSet 0 ℓ m x = 0 := by
  simp [ortizLevelSet_def]

/-- `ImageSegmentation.ortizLevelSet` is an even function of `x`. -/
@[simp, grind =]
theorem ortizLevelSet_neg (σ ℓ : ℝ) (m : ℕ) (x : ℝ) :
    ortizLevelSet σ ℓ m (-x) = ortizLevelSet σ ℓ m x := by
  rw [ortizLevelSet_def, ortizLevelSet_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (Real.exp _)]
  congr 1 <;> congr 1 <;> ring

/-- Representation of `ImageSegmentation.ortizLevelSet` as a symmetric midpoint quadrature sum of
`ImageSegmentation.gaussianKernel`. -/
theorem ortizLevelSet_eq_sum_gaussianKernel (σ ℓ : ℝ) (m : ℕ) (x : ℝ) :
    ortizLevelSet σ ℓ m x =
      (ℓ / (2 * (m : ℝ))) * ∑ j ∈ Finset.range m,
        (gaussianKernel σ (x - ortizNode ℓ m (j + 1)) +
         gaussianKernel σ (x + ortizNode ℓ m (j + 1))) := by
  rw [ortizLevelSet_def]
  simp_rw [gaussianKernel_def, ← mul_add, ← Finset.mul_sum]
  ring

private lemma tendsto_midpointSum_zero_to_b {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    Filter.Tendsto (fun m : ℕ ↦
        (b / (m : ℝ)) * ∑ j ∈ Finset.range m,
          f (((2 * ((j + 1 : ℕ) : ℝ) - 1) * b) / (2 * (m : ℝ))))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..b, f t)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · rw [Metric.tendsto_atTop]; intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * b)) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (b / δ)
    refine ⟨max M 1, fun m hm ↦ ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M 1) hm)
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hstep_lt : b / (m : ℝ) < δ := by
      have hmM : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hm
      have hbδ : b / δ < (m : ℝ) := lt_of_lt_of_le hM hmM
      rwa [div_lt_iff₀ hδ_pos, ← div_lt_iff₀' hm_real] at hbδ
    let x : ℕ → ℝ := fun k ↦ (k : ℝ) * (b / (m : ℝ))
    have hpart : ∀ j < m, 0 ≤ x j ∧ x j ≤ x (j + 1) ∧ x (j + 1) ≤ b := fun j hj ↦ by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
      refine ⟨by positivity, by dsimp [x]; push_cast; nlinarith [div_nonneg hb_pos.le hm_real.le],
        by dsimp [x]; calc ((j + 1 : ℕ) : ℝ) * (b / (m : ℝ))
            ≤ (m : ℝ) * (b / (m : ℝ)) := mul_le_mul_of_nonneg_right hj1 (by positivity)
          _ = b := mul_div_cancel₀ _ hm_real.ne'⟩
    have hsplit_int : ∫ t in (0 : ℝ)..b, f t =
        ∑ j ∈ Finset.range m, ∫ t in x j..x (j + 1), f t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := m)
        fun j hj ↦ (hf.mono (by
          obtain ⟨h1, h2, h3⟩ := hpart j hj
          rw [Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3)).intervalIntegrable
      rw [show x 0 = 0 by simp [x],
        show x m = b by simp only [x]; exact mul_div_cancel₀ _ hm_real.ne'] at h
      exact h.symm
    let mid : ℕ → ℝ := fun j ↦ ((2 * ((j + 1 : ℕ) : ℝ) - 1) * b) / (2 * (m : ℝ))
    have hmid_mem : ∀ j < m, mid j ∈ Set.Icc (x j) (x (j + 1)) := fun j hj ↦ by
      dsimp [mid, x]
      rw [show ((2 * ((j + 1 : ℕ) : ℝ) - 1) * b) / (2 * (m : ℝ)) =
          ((j : ℝ) + 1 / 2) * (b / (m : ℝ)) by push_cast; field_simp [hm_real.ne']; ring]
      refine ⟨by nlinarith [div_nonneg hb_pos.le hm_real.le], ?_⟩
      push_cast; nlinarith [div_nonneg hb_pos.le hm_real.le]
    have hpanel : ∀ j ∈ Finset.range m,
        |(b / (m : ℝ)) * f (mid j) - ∫ t in x j..x (j + 1), f t| ≤
          (b / (m : ℝ)) * (ε / (2 * b)) := fun j hj ↦ by
      have hjlt := Finset.mem_range.mp hj
      obtain ⟨h1, h2, h3⟩ := hpart j hjlt
      have hm_icc := hmid_mem j hjlt
      have hint_j : IntervalIntegrable f volume (x j) (x (j + 1)) :=
        (hf.mono (by rw [Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3)).intervalIntegrable
      have hwidth : x (j + 1) - x j = b / (m : ℝ) := by dsimp [x]; push_cast; ring
      have hconst : (b / (m : ℝ)) * f (mid j) = ∫ _ in x j..x (j + 1), f (mid j) := by
        rw [intervalIntegral.integral_const, hwidth, smul_eq_mul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_j]
      refine (intervalIntegral.abs_integral_le_integral_abs h2).trans ?_
      have hle_bnd : ∀ t ∈ Set.Icc (x j) (x (j + 1)), |f (mid j) - f t| ≤ ε / (2 * b) := by
        intro t ht
        have hdist : dist (mid j) t < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hm_icc.1, hm_icc.2, hwidth, hstep_lt]
        exact (hδ (mid j) (Set.Icc_subset_Icc h1 h3 hm_icc) t
          (Set.Icc_subset_Icc h1 h3 ht) hdist).le
      refine (intervalIntegral.integral_mono_on h2 (intervalIntegrable_const.sub hint_j).abs
        intervalIntegrable_const hle_bnd).trans_eq ?_
      rw [intervalIntegral.integral_const, hwidth, smul_eq_mul]
    rw [Real.dist_eq, hsplit_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpanel)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (m : ℝ) * ((b / (m : ℝ)) * (ε / (2 * b)))
        = ε / 2 := by field_simp [hm_real.ne', hb_pos.ne']
      _ < ε := half_lt_self hε

/-- **Convergence of the spatial Ortiz Gaussian sum to the convolution**:
for any `σ : ℝ`, `0 ≤ ℓ`, and `x : ℝ`,
`ortizLevelSet σ ℓ m x → (boxcarFeature ℓ ⋆ gaussianKernel σ) x` as `m → ∞`. -/
theorem tendsto_ortizLevelSet_eq_convolution (σ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ortizLevelSet σ ℓ m x) Filter.atTop
      (nhds ((boxcarFeature ℓ ⋆ gaussianKernel σ) x)) := by
  rw [boxcarFeature_convolution_gaussianKernel_eq_intervalIntegral hℓ]
  rcases eq_or_ne σ 0 with rfl | _
  · have hzero : ∫ t in (-(ℓ / 2))..(ℓ / 2), gaussianKernel 0 (x - t) = 0 := by
      simp [gaussianKernel_zero_width]
    rw [hzero]; simp [ortizLevelSet_zero_width]
  · let g : ℝ → ℝ := fun t ↦ gaussianKernel σ (x - t) + gaussianKernel σ (x + t)
    have hg_cont : Continuous g :=
      ((continuous_gaussianKernel σ).comp (continuous_const.sub continuous_id)).add
        ((continuous_gaussianKernel σ).comp (continuous_const.add continuous_id))
    have hint1 : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ gaussianKernel σ (x - t)) volume a b :=
      fun a b ↦ ((continuous_gaussianKernel σ).comp
        (continuous_const.sub continuous_id)).intervalIntegrable a b
    have hint2 : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ gaussianKernel σ (x + t)) volume a b :=
      fun a b ↦ ((continuous_gaussianKernel σ).comp
        (continuous_const.add continuous_id)).intervalIntegrable a b
    have hint_sym : ∫ t in (-(ℓ / 2))..(ℓ / 2), gaussianKernel σ (x - t) =
        ∫ t in (0 : ℝ)..(ℓ / 2), g t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint1 (-(ℓ / 2)) 0) (hint1 0 (ℓ / 2))]
      have hleft := intervalIntegral.integral_comp_neg (f := fun t ↦ gaussianKernel σ (x - t))
        (a := (0 : ℝ)) (b := ℓ / 2)
      simp only [neg_zero, sub_neg_eq_add] at hleft
      rw [← hleft, add_comm, intervalIntegral.integral_add (hint1 0 (ℓ / 2)) (hint2 0 (ℓ / 2))]
    rw [hint_sym]
    refine (tendsto_midpointSum_zero_to_b (f := g) (by linarith) hg_cont.continuousOn).congr
      fun m ↦ ?_
    rw [ortizLevelSet_eq_sum_gaussianKernel, show ℓ / (2 * (m : ℝ)) = (ℓ / 2) / (m : ℝ) by ring]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnode : ortizNode ℓ m (j + 1) =
        ((2 * ((j + 1 : ℕ) : ℝ) - 1) * (ℓ / 2)) / (2 * (m : ℝ)) := by
      rw [ortizNode_def]; ring
    simp [g, hnode]

/-! ### 5. Single-Term Approximation, Central Peak, and Figure 4 Thresholds -/

/-- Single-term ($m = 1$) dimensionless level-set approximation $\hat{f}_1(\hat{x})$
in normalized coordinates $\hat{x} = x / h$ and $\hat{\ell} = \ell / h$. -/
@[expose] noncomputable def approxLevelSetFirstTerm (k : ℕ) (lHat xHat : ℝ) : ℝ :=
  Real.sqrt (3 * lHat ^ 2 / (4 * Real.pi * ((k : ℝ) + 1))) *
    (Real.exp (-3 * (4 * xHat - lHat) ^ 2 / (16 * ((k : ℝ) + 1))) +
     Real.exp (-3 * (4 * xHat + lHat) ^ 2 / (16 * ((k : ℝ) + 1))))

/-- Definitional formula for `ImageSegmentation.approxLevelSetFirstTerm`. -/
theorem approxLevelSetFirstTerm_def (k : ℕ) (lHat xHat : ℝ) :
    approxLevelSetFirstTerm k lHat xHat =
      Real.sqrt (3 * lHat ^ 2 / (4 * Real.pi * ((k : ℝ) + 1))) *
        (Real.exp (-3 * (4 * xHat - lHat) ^ 2 / (16 * ((k : ℝ) + 1))) +
         Real.exp (-3 * (4 * xHat + lHat) ^ 2 / (16 * ((k : ℝ) + 1)))) := rfl

/-- `ImageSegmentation.approxLevelSetFirstTerm` is an even function of `xHat`. -/
@[simp, grind =]
theorem approxLevelSetFirstTerm_neg (k : ℕ) (lHat xHat : ℝ) :
    approxLevelSetFirstTerm k lHat (-xHat) = approxLevelSetFirstTerm k lHat xHat := by
  rw [approxLevelSetFirstTerm_def, approxLevelSetFirstTerm_def]; congr 1
  rw [add_comm (Real.exp _)]; congr 1 <;> congr 1 <;> ring

/-- Nonnegativity of `ImageSegmentation.approxLevelSetFirstTerm`. -/
theorem approxLevelSetFirstTerm_nonneg (k : ℕ) (lHat xHat : ℝ) :
    0 ≤ approxLevelSetFirstTerm k lHat xHat := by
  rw [approxLevelSetFirstTerm_def]; positivity

/-- Central peak value $\hat{f}_1(0)$ of the single-term level-set approximation. -/
@[expose] noncomputable def approxLevelSetMax (k : ℕ) (lHat : ℝ) : ℝ :=
  Real.sqrt (3 * lHat ^ 2 / (Real.pi * ((k : ℝ) + 1))) *
    Real.exp (-3 * lHat ^ 2 / (16 * ((k : ℝ) + 1)))

/-- Definitional formula for `ImageSegmentation.approxLevelSetMax`. -/
theorem approxLevelSetMax_def (k : ℕ) (lHat : ℝ) :
    approxLevelSetMax k lHat =
      Real.sqrt (3 * lHat ^ 2 / (Real.pi * ((k : ℝ) + 1))) *
        Real.exp (-3 * lHat ^ 2 / (16 * ((k : ℝ) + 1))) := rfl

/-- Evaluation at the center $\hat{x} = 0$:
`approxLevelSetFirstTerm k lHat 0 = approxLevelSetMax k lHat`. -/
@[simp, grind =]
theorem approxLevelSetFirstTerm_zero (k : ℕ) (lHat : ℝ) :
    approxLevelSetFirstTerm k lHat 0 = approxLevelSetMax k lHat := by
  rw [approxLevelSetFirstTerm_def, approxLevelSetMax_def]
  have hexp : Real.exp (-3 * (4 * (0 : ℝ) - lHat) ^ 2 / (16 * ((k : ℝ) + 1))) +
      Real.exp (-3 * (4 * (0 : ℝ) + lHat) ^ 2 / (16 * ((k : ℝ) + 1))) =
      2 * Real.exp (-3 * lHat ^ 2 / (16 * ((k : ℝ) + 1))) := by
    rw [show -3 * (4 * (0 : ℝ) - lHat) ^ 2 / (16 * ((k : ℝ) + 1)) =
        -3 * lHat ^ 2 / (16 * ((k : ℝ) + 1)) by ring,
      show -3 * (4 * (0 : ℝ) + lHat) ^ 2 / (16 * ((k : ℝ) + 1)) =
        -3 * lHat ^ 2 / (16 * ((k : ℝ) + 1)) by ring, two_mul]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hexp, ← mul_assoc, mul_comm (Real.sqrt _) 2]; congr 1
  rw [← h4, ← Real.sqrt_mul (by norm_num)]
  congr 1; field_simp [Real.pi_ne_zero]

/-- Nonnegativity of `ImageSegmentation.approxLevelSetMax`. -/
theorem approxLevelSetMax_nonneg (k : ℕ) (lHat : ℝ) : 0 ≤ approxLevelSetMax k lHat := by
  rw [approxLevelSetMax_def]; positivity

/-- Positivity of `ImageSegmentation.approxLevelSetMax` for nonzero `lHat`. -/
theorem approxLevelSetMax_pos (k : ℕ) {lHat : ℝ} (hl : lHat ≠ 0) :
    0 < approxLevelSetMax k lHat := by
  rw [approxLevelSetMax_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

/-- Small-ratio linear upper bound on the single-term central peak: for `0 ≤ lHat`,
`approxLevelSetMax k lHat ≤ lHat * Real.sqrt (3 / (Real.pi * ((k : ℝ) + 1)))`. -/
theorem approxLevelSetMax_le_smallRatio_bound (k : ℕ) {lHat : ℝ} (hl : 0 ≤ lHat) :
    approxLevelSetMax k lHat ≤ lHat * Real.sqrt (3 / (Real.pi * ((k : ℝ) + 1))) := by
  rw [approxLevelSetMax_def,
    show Real.sqrt (3 * lHat ^ 2 / (Real.pi * ((k : ℝ) + 1))) =
      lHat * Real.sqrt (3 / (Real.pi * ((k : ℝ) + 1))) by
    rw [show 3 * lHat ^ 2 / (Real.pi * ((k : ℝ) + 1)) =
        lHat ^ 2 * (3 / (Real.pi * ((k : ℝ) + 1))) by ring,
      Real.sqrt_mul (sq_nonneg lHat), Real.sqrt_sq hl]]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (by positivity)

/-- **Exact equivalence between `approxLevelSetFirstTerm` and the $m = 1$ Ortiz spatial sum**:
for `0 < h` and `0 ≤ ℓ`,
`approxLevelSetFirstTerm k (ℓ / h) (x / h) = ortizLevelSet (bsplineSmoothingWidth k h) ℓ 1 x`. -/
theorem approxLevelSetFirstTerm_eq_ortizLevelSet_one (k : ℕ) {h ℓ : ℝ} (hh : 0 < h) (hℓ : 0 ≤ ℓ)
    (x : ℝ) :
    approxLevelSetFirstTerm k (ℓ / h) (x / h) =
      ortizLevelSet (bsplineSmoothingWidth k h) ℓ 1 x := by
  rw [approxLevelSetFirstTerm_def, ortizLevelSet_def]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpre : Real.sqrt (3 * (ℓ / h) ^ 2 / (4 * Real.pi * ((k : ℝ) + 1))) =
      (ℓ / (bsplineSmoothingWidth k h * Real.sqrt (2 * Real.pi))) * (1 / (2 * ((1 : ℕ) : ℝ))) := by
    have hσ : bsplineSmoothingWidth k h * Real.sqrt (2 * Real.pi) =
        h * Real.sqrt (Real.pi * ((k : ℝ) + 1) / 3) := by
      rw [bsplineSmoothingWidth_def, mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
    rw [hσ]
    have hpos_r : 0 ≤ (ℓ / (h * Real.sqrt (Real.pi * ((k : ℝ) + 1) / 3))) *
        (1 / (2 * ((1 : ℕ) : ℝ))) := by positivity
    rw [← Real.sqrt_sq hpos_r]; congr 1
    rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hh.ne', hkpos.ne', hpi.ne']; ring
  have hexp1 : -3 * (4 * (x / h) - ℓ / h) ^ 2 / (16 * ((k : ℝ) + 1)) =
      -((x - ortizNode ℓ 1 (0 + 1)) ^ 2) / (2 * bsplineSmoothingWidth k h ^ 2) := by
    rw [bsplineSmoothingWidth_sq, ortizNode_def]; norm_num; field_simp [hh.ne', hkpos.ne']; ring
  have hexp2 : -3 * (4 * (x / h) + ℓ / h) ^ 2 / (16 * ((k : ℝ) + 1)) =
      -((x + ortizNode ℓ 1 (0 + 1)) ^ 2) / (2 * bsplineSmoothingWidth k h ^ 2) := by
    rw [bsplineSmoothingWidth_sq, ortizNode_def]; norm_num; field_simp [hh.ne', hkpos.ne']; ring
  simp only [Finset.range_one, Finset.sum_singleton, zero_add]
  rw [hpre, hexp1, hexp2, mul_assoc]

/-! #### Figure 4 Detectability Thresholds at $g_{\mathrm{crit}} = 1/2$ -/

private lemma one_half_lt_sqrt_mul_exp_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hsq : (1 / 4 : ℝ) < a * (1 - b) ^ 2) :
    1 / 2 < Real.sqrt a * Real.exp (-b) := by
  have hexp : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  have hprod : 1 / 2 < Real.sqrt a * (1 - b) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_sq (sub_nonneg.mpr hb), ← Real.sqrt_mul ha]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg a))

/-- **Super-mesh feature-width regime ($\hat{\ell} = 2$)**: for B-spline degrees
$k \in \{2, 3, 4\}$, the single-term central peak `approxLevelSetMax k 2` exceeds the
segmentation threshold $g_{\mathrm{crit}} = 1/2$. -/
theorem one_half_lt_approxLevelSetMax_lHat_two {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    1 / 2 < approxLevelSetMax k 2 := by
  rw [approxLevelSetMax_def]
  have hk_le : (k : ℝ) + 1 ≤ 5 := by exact_mod_cast Nat.succ_le_succ hk4
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk2
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have ha : (3 / 5 : ℝ) < 3 * (2 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos Real.pi_pos (by positivity))]
    nlinarith [Real.pi_pos]
  rw [show -3 * (2 : ℝ) ^ 2 / (16 * ((k : ℝ) + 1)) = -(3 / (4 * ((k : ℝ) + 1))) by
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring]
  have hb_le : 3 / (4 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine one_half_lt_sqrt_mul_exp_of_sq (by positivity) (by linarith) ?_
  have h1b : (3 / 4 : ℝ) ≤ 1 - 3 / (4 * ((k : ℝ) + 1)) := by linarith
  have hsq : (9 / 16 : ℝ) ≤ (1 - 3 / (4 * ((k : ℝ) + 1))) ^ 2 := by nlinarith
  nlinarith

/-- **Unit feature-to-mesh regime ($\hat{\ell} = 1$, $k = 2$)**: quadratic B-splines preserve
central-peak detection `approxLevelSetMax 2 1` above $g_{\mathrm{crit}} = 1/2$. -/
theorem one_half_lt_approxLevelSetMax_two_one : 1 / 2 < approxLevelSetMax 2 1 := by
  rw [approxLevelSetMax_def]
  rw [show 3 * (1 : ℝ) ^ 2 / (Real.pi * ((2 : ℕ) + 1)) = 1 / Real.pi by
      push_cast; field_simp [Real.pi_ne_zero]; ring,
    show -3 * (1 : ℝ) ^ 2 / (16 * ((2 : ℕ) + 1)) = -(1 / 16 : ℝ) by norm_num]
  refine one_half_lt_sqrt_mul_exp_of_sq (by positivity) (by norm_num) ?_
  have hinv : (1 / 3.15 : ℝ) < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d2
  nlinarith

/-- **Unit feature-to-mesh attenuation ($\hat{\ell} = 1$, $k \ge 3$)**: cubic, quartic, and all
higher-degree B-splines attenuate `approxLevelSetMax k 1` below $g_{\mathrm{crit}} = 1/2$. -/
theorem approxLevelSetMax_lt_one_half_of_three_le_lHat_one {k : ℕ} (hk : 3 ≤ k) :
    approxLevelSetMax k 1 < 1 / 2 := by
  rw [approxLevelSetMax_def]
  have hk_ge : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hlt : 3 * (1 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (mul_pos Real.pi_pos (by positivity)) (by norm_num)]; nlinarith
  have hsqrt : Real.sqrt (3 * (1 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1))) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hexp : Real.exp (-3 * (1 : ℝ) ^ 2 / (16 * ((k : ℝ) + 1))) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  nlinarith [Real.exp_pos (-3 * (1 : ℝ) ^ 2 / (16 * ((k : ℝ) + 1))),
    Real.sqrt_nonneg (3 * (1 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)))]

/-- **Sub-mesh feature-width attenuation ($\hat{\ell} = 1/2$, $k \ge 2$)**: at sub-mesh feature
width, all quadratic and higher-degree B-splines attenuate `approxLevelSetMax k (1 / 2)` below
$g_{\mathrm{crit}} = 1/2$. -/
theorem approxLevelSetMax_lt_one_half_of_two_le_lHat_half {k : ℕ} (hk : 2 ≤ k) :
    approxLevelSetMax k (1 / 2) < 1 / 2 := by
  rw [approxLevelSetMax_def]
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hlt : 3 * (1 / 2 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (mul_pos Real.pi_pos (by positivity)) (by norm_num)]; nlinarith
  have hsqrt : Real.sqrt (3 * (1 / 2 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1))) < 1 / 2 := by
    have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (3 * (1 / 2 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)))
        < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 1 / 2 := hhalf
  have hexp : Real.exp (-3 * (1 / 2 : ℝ) ^ 2 / (16 * ((k : ℝ) + 1))) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  nlinarith [Real.exp_pos (-3 * (1 / 2 : ℝ) ^ 2 / (16 * ((k : ℝ) + 1))),
    Real.sqrt_nonneg (3 * (1 / 2 : ℝ) ^ 2 / (Real.pi * ((k : ℝ) + 1)))]

/-- **Local mesh-halving resolution theorem**: for a single-voxel feature $\ell = h / 2$
($0 < h$), quadratic ($k = 2$) B-splines miss the feature at mesh size $h$
($\hat{f}_1(0) < 1/2$), recover it above $g_{\mathrm{crit}} = 1/2$ upon halving the mesh to
$h / 2$, while cubic and higher-degree ($k \ge 3$) B-splines remain below threshold. -/
theorem figure4_mesh_halving_restoration {h : ℝ} (hh : 0 < h) (k : ℕ) (hk : 3 ≤ k) :
    let ℓ := h / 2
    approxLevelSetMax 2 (ℓ / h) < 1 / 2 ∧
      1 / 2 < approxLevelSetMax 2 (ℓ / (h / 2)) ∧
      approxLevelSetMax k (ℓ / (h / 2)) < 1 / 2 := by
  intro ℓ
  have h1 : ℓ / h = 1 / 2 := by dsimp [ℓ]; field_simp [hh.ne']
  have h2 : ℓ / (h / 2) = 1 := by dsimp [ℓ]; exact div_self (by positivity)
  rw [h1, h2]
  exact ⟨approxLevelSetMax_lt_one_half_of_two_le_lHat_half (by decide),
    one_half_lt_approxLevelSetMax_two_one,
    approxLevelSetMax_lt_one_half_of_three_le_lHat_one hk⟩

end Papers.arxiv_2106_12347.ImageSegmentation

