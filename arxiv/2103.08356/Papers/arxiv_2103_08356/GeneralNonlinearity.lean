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

public import Papers.arxiv_2103_08356.OperatorFramework
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.RCLike.Sqrt

import PaperLib.MeasureTheory.Integral.HomogeneousMoments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Diffusion Equation with Power-Law Nonlinearity $u^m u_x^n$

Formalizes Section 4 (`sec:general`) of Berx and Indekeu (`arXiv:2103.08356v4`):

1. **PDE, Gaussian initial datum, and zeroth BLUES approximant**: the nonlinear diffusion equation
   $u_t - D u_{xx} - u^m u_x^n = 0$ with Gaussian initial profile
   $f(x) = \mathrm{e}^{-x^2/(2\sigma^2)} / \sqrt{2\pi\sigma^2}$, spreading variance
   $\Sigma^2(t) = \sigma^2 + 2Dt$, spatial heat-kernel convolution
   $u^{(0)}(x,t) = (G(\cdot,t) \ast f)(x)$, and verification that $\mathcal{L}_{t,x} u^{(0)} = 0$.
2. **Residual and first-order Duhamel reduction**: evaluation of
   $\mathcal{R}_x u^{(0)} = (u^{(0)})^m (u_x^{(0)})^n$ and reduction of the first-order space-time
   Duhamel integral $u^{(1)} - u^{(0)} = B \ast \mathcal{R}_x u^{(0)}$ to the shifted Gaussian
   moment $\Xi(\alpha(t,s), c(t,s)x, n)$.
3. **Closed-form shifted Gaussian moments**: binomial moment expansion and equivalence with
   Kummer's confluent hypergeometric function $_1F_1$ (`Complex.kummerM`) for even and odd $n$,
   with physicist's Hermite polynomials $H_n$ (`Polynomial.physicistsHermite`), and explicit
   low-degree specializations.

## Main declarations

- `generalNonlinPDE`, `gaussianIC`, `spreadVarSq`, `generalBluesZero`: PDE operator, initial
  datum, spreading variance $\Sigma^2(t)$, and zeroth approximant $u^{(0)}(x,t)$.
- `bluesSpatialConv_heatKernel1D_gaussianIC`, `generalBluesZero_pde`: exact Gaussian evolution of
  $u^{(0)}$ and linear heat-equation verification.
- `generalResidual`, `generalResidual_bluesZero`: nonlinear residual $\mathcal{R}_x u^{(0)}$.
- `generalShiftVarSq`, `generalShiftCoeff`, `generalQuadRate`, `shiftedGaussianMoment`,
  `bluesSpaceTimeConv_generalResidual`: space-time Duhamel reduction to $\Xi$.
- `shiftedGaussianMoment_eq_sum`, `shiftedGaussianMoment_two_mul`,
  `shiftedGaussianMoment_two_mul_add_one`, `shiftedGaussianMoment_eq_physicistsHermite`:
  hypergeometric ($_1F_1$) and Hermite ($H_n$) closed forms for $\Xi$.
- `kummerM_zero_param`, `kummerM_neg_one_param`, `physicistsHermite_eval_one`,
  `physicistsHermite_eval_two`, `shiftedGaussianMoment_zero`, `shiftedGaussianMoment_one`,
  `shiftedGaussianMoment_two`: special-value identities.

## Source correspondence

- `sec:general`, equations `(544)`–`(616)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

- In equation `(596)` (`eq:lambda`) for odd-order shifted Gaussian moments $\Xi$, the printed
  factor $\sqrt{\alpha c^2 x^2} = |cx|\sqrt{\alpha}$ omits the sign of $cx$ for $x < 0$; the exact
  moment identity (`shiftedGaussianMoment_two_mul_add_one`) carries $cx\sqrt{\alpha}$.
-/

namespace Polynomial

open scoped Nat

@[expose] public noncomputable def physicistsHermite (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((-1 : ℤ) ^ m * ((2 * m - 1)‼ : ℤ) * (n.choose (2 * m) : ℤ) *
      (2 : ℤ) ^ (n - m)) * Polynomial.X ^ (n - 2 * m)

private lemma aeval_physicistsHermite_eq_sum_range {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (physicistsHermite n) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ m * ((2 * m - 1)‼ : R) * (n.choose (2 * m) : R) * (2 : R) ^ (n - m) *
          x ^ (n - 2 * m) := by
  simp only [physicistsHermite, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_ofNat, Polynomial.aeval_X]

private lemma aeval_physicistsHermite_one {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (physicistsHermite 1) = 2 * x := by
  rw [aeval_physicistsHermite_eq_sum_range, show 1 / 2 + 1 = 1 by norm_num,
    Finset.sum_range_one]
  simp [Nat.doubleFactorial]

private lemma aeval_physicistsHermite_two {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (physicistsHermite 2) = 4 * x ^ 2 - 2 := by
  rw [aeval_physicistsHermite_eq_sum_range, show 2 / 2 + 1 = 2 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.doubleFactorial]
  norm_num
  ring

end Polynomial

namespace Papers.arxiv_2103_08356

open MeasureTheory intervalIntegral
open scoped Nat

@[expose] public section

/-! ### 1. PDE, Gaussian Initial Condition, and Zeroth BLUES Approximant -/

/-- Nonlinear diffusion operator $\mathcal{N}_{t,x} u = u_t - D u_{xx} - u^m u_x^n$ with
diffusivity $D > 0$ and nonnegative integer exponents $m, n$. -/
noncomputable def generalNonlinPDE (D : ℝ) (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearHeatOp D u x t - (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n

theorem generalNonlinPDE_def (D : ℝ) (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    generalNonlinPDE D m n u x t =
      linearHeatOp D u x t - (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n :=
  rfl

@[simp]
theorem generalNonlinPDE_apply (D : ℝ) (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    generalNonlinPDE D m n u x t =
      linearHeatOp D u x t - (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n :=
  rfl

/-- Normalized Gaussian initial condition
$f(x) = \mathrm{e}^{-x^2/(2\sigma^2)} / \sqrt{2\pi\sigma^2}$ of standard deviation $\sigma > 0$. -/
noncomputable def gaussianIC (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)

theorem gaussianIC_def (σ x : ℝ) :
    gaussianIC σ x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2) :=
  rfl

@[simp]
theorem gaussianIC_apply (σ x : ℝ) :
    gaussianIC σ x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2) :=
  rfl

/-- Time-dependent spreading variance $\Sigma^2(t) = \sigma^2 + 2Dt$. -/
def spreadVarSq (σ D t : ℝ) : ℝ :=
  σ ^ 2 + 2 * D * t

theorem spreadVarSq_def (σ D t : ℝ) :
    spreadVarSq σ D t = σ ^ 2 + 2 * D * t :=
  rfl

@[simp]
theorem spreadVarSq_apply (σ D t : ℝ) :
    spreadVarSq σ D t = σ ^ 2 + 2 * D * t :=
  rfl

/-- Zeroth BLUES approximant $u^{(0)}(x,t) = \mathrm{e}^{-x^2/(2\Sigma^2(t))} /
\sqrt{2\pi\Sigma^2(t)}$ solving the linear heat equation with Gaussian initial datum. -/
noncomputable def generalBluesZero (σ D x t : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (2 * Real.pi * spreadVarSq σ D t)

theorem generalBluesZero_def (σ D x t : ℝ) :
    generalBluesZero σ D x t =
      Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (2 * Real.pi * spreadVarSq σ D t) :=
  rfl

@[simp]
theorem generalBluesZero_apply (σ D x t : ℝ) :
    generalBluesZero σ D x t =
      Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (2 * Real.pi * spreadVarSq σ D t) :=
  rfl

private lemma spreadVarSq_pos {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t) :
    0 < spreadVarSq σ D t := by
  rw [spreadVarSq_apply]
  positivity

/-- Spatial convolution of the one-dimensional heat kernel with the Gaussian initial datum
$f(x) = \mathrm{e}^{-x^2/(2\sigma^2)} / \sqrt{2\pi\sigma^2}$ reproduces the spreading Gaussian
$u^{(0)}(x,t) = \mathrm{e}^{-x^2/(2\Sigma^2(t))} / \sqrt{2\pi\Sigma^2(t)}$. -/
theorem bluesSpatialConv_heatKernel1D_gaussianIC {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (ht : 0 < t) (x : ℝ) :
    bluesSpatialConv (heatKernel1D D) (gaussianIC σ) x t = generalBluesZero σ D x t := by
  have hS : 0 < spreadVarSq σ D t := spreadVarSq_pos hσ hD ht
  have hSne : spreadVarSq σ D t ≠ 0 := hS.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  have hDne : D ≠ 0 := hD.ne'
  have htne : t ≠ 0 := ht.ne'
  set β : ℝ := spreadVarSq σ D t / (4 * D * t * σ ^ 2)
  set μ : ℝ := σ ^ 2 / spreadVarSq σ D t * x
  have hβ : 0 < β := by dsimp [β]; positivity
  have hexp_eq : ∀ y : ℝ,
      Real.exp (-(x - y) ^ 2 / (4 * D * t)) * Real.exp (-y ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) * Real.exp (-β * (y - μ) ^ 2) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [β, μ]
    field_simp [hSne, hσne, hDne, htne]
    ring
  rw [bluesSpatialConv_apply]
  simp only [heatKernel1D_apply, gaussianIC_apply, div_mul_div_comm, MeasureTheory.integral_div]
  have hcongr : (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * D * t)) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) =
      Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) * ∫ z : ℝ, Real.exp (-β * z ^ 2) := by
    have h1 : (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * D * t)) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) =
        ∫ y : ℝ, Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) * Real.exp (-β * (y - μ) ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall hexp_eq)
    rw [h1, MeasureTheory.integral_const_mul,
      integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-β * z ^ 2)) μ]
  rw [hcongr, integral_gaussian β, generalBluesZero_apply]
  have hsqrt_id :
      Real.sqrt (Real.pi / β) /
          (Real.sqrt (4 * Real.pi * D * t) * Real.sqrt (2 * Real.pi * σ ^ 2)) =
        1 / Real.sqrt (2 * Real.pi * spreadVarSq σ D t) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity), one_div, ← Real.sqrt_inv]
    congr 1
    dsimp [β]
    field_simp [hSne, hσne, hDne, htne]
  rw [mul_div_assoc, hsqrt_id, mul_one_div]

private lemma hasDerivAt_generalBluesZero_space {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (y : ℝ) :
    HasDerivAt (fun z ↦ generalBluesZero σ D z t)
      ((-y / spreadVarSq σ D t) * generalBluesZero σ D y t) y := by
  have hS : 0 < spreadVarSq σ D t := spreadVarSq_pos hσ hD ht
  have hSne : spreadVarSq σ D t ≠ 0 := hS.ne'
  have h1 : HasDerivAt (fun z ↦ -z ^ 2 / (2 * spreadVarSq σ D t))
      (-y / spreadVarSq σ D t) y := by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    convert hp.const_mul (-1 / (2 * spreadVarSq σ D t)) using 1
    · ext z
      ring
    · field_simp [hSne]
  have hexp : HasDerivAt (fun z ↦ Real.exp (-z ^ 2 / (2 * spreadVarSq σ D t)))
      (Real.exp (-y ^ 2 / (2 * spreadVarSq σ D t)) * (-y / spreadVarSq σ D t)) y :=
    (Real.hasDerivAt_exp _).comp y h1
  convert hexp.div_const (Real.sqrt (2 * Real.pi * spreadVarSq σ D t)) using 1
  · ext z
    simp [generalBluesZero_apply]
  · rw [generalBluesZero_apply]
    ring

/-- The zeroth BLUES approximant $u^{(0)}$ solves the one-dimensional linear heat equation
$\mathcal{L}_{t,x} u^{(0)} = 0$ for $\sigma > 0$, $D > 0$, and $t > 0$. -/
theorem generalBluesZero_pde {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    linearHeatOp D (generalBluesZero σ D) x t = 0 := by
  have hS : 0 < spreadVarSq σ D t := spreadVarSq_pos hσ hD ht
  have hSne : spreadVarSq σ D t ≠ 0 := hS.ne'
  have hpi : 0 < 2 * Real.pi * spreadVarSq σ D t := by positivity
  have hsq_ne : Real.sqrt (2 * Real.pi * spreadVarSq σ D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hdt : HasDerivAt (fun s ↦ generalBluesZero σ D x s)
      ((D * x ^ 2 / (spreadVarSq σ D t) ^ 2 - D / spreadVarSq σ D t) *
        generalBluesZero σ D x t) t := by
    have hSderiv : HasDerivAt (fun s ↦ spreadVarSq σ D s) (2 * D) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ σ ^ 2 + 2 * D * s) (0 + 2 * D * 1) t :=
        (hasDerivAt_const t (σ ^ 2)).add ((hasDerivAt_id t).const_mul (2 * D))
      convert h1 using 1
      · ext s
        simp [spreadVarSq_apply]
      · ring
    have hinv : HasDerivAt (fun s ↦ (spreadVarSq σ D s)⁻¹)
        (-(2 * D) / (spreadVarSq σ D t) ^ 2) t := by
      convert HasDerivAt.inv hSderiv hSne using 1
    have harg : HasDerivAt (fun s ↦ -x ^ 2 / (2 * spreadVarSq σ D s))
        (D * x ^ 2 / (spreadVarSq σ D t) ^ 2) t := by
      convert hinv.const_mul (-x ^ 2 / 2) using 1
      · ext s
        ring
      · field_simp [hSne]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-x ^ 2 / (2 * spreadVarSq σ D s)))
        (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) *
          (D * x ^ 2 / (spreadVarSq σ D t) ^ 2)) t :=
      (Real.hasDerivAt_exp _).comp t harg
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.pi * spreadVarSq σ D s))
        ((2 * Real.pi * (2 * D)) / (2 * Real.sqrt (2 * Real.pi * spreadVarSq σ D t))) t :=
      HasDerivAt.sqrt (hSderiv.const_mul (2 * Real.pi)) hpi.ne'
    convert hexp.div hsqrt hsq_ne using 1
    · ext s
      simp [generalBluesZero_apply]
    · rw [generalBluesZero_apply]
      have hsq_sq : Real.sqrt (2 * Real.pi * spreadVarSq σ D t) ^ 2 =
          2 * Real.pi * spreadVarSq σ D t :=
        Real.sq_sqrt hpi.le
      field_simp [hsq_ne, hSne]
      ring_nf at hsq_sq ⊢
      rw [hsq_sq]
      ring
  have hdx_eq : (fun y ↦ deriv (fun z ↦ generalBluesZero σ D z t) y) =
      fun y ↦ (-y / spreadVarSq σ D t) * generalBluesZero σ D y t := by
    ext y
    exact (hasDerivAt_generalBluesZero_space hσ hD ht y).deriv
  have hdx2 : HasDerivAt (fun y ↦ (-y / spreadVarSq σ D t) * generalBluesZero σ D y t)
      ((x ^ 2 / (spreadVarSq σ D t) ^ 2 - 1 / spreadVarSq σ D t) *
        generalBluesZero σ D x t) x := by
    have hlin : HasDerivAt (fun y ↦ -y / spreadVarSq σ D t) (-1 / spreadVarSq σ D t) x := by
      convert (hasDerivAt_id x).const_mul (-1 / spreadVarSq σ D t) using 1
      · ext y
        simp only [id_eq]
        ring
      · simp
    convert hlin.mul (hasDerivAt_generalBluesZero_space hσ hD ht x) using 1
    field_simp [hSne]
    ring
  rw [linearHeatOp_apply, hdt.deriv, hdx_eq, hdx2.deriv]
  field_simp [hSne]
  ring

/-! ### 2. Nonlinear Residual and First-Order Duhamel Reduction -/

/-- Nonlinear residual $\mathcal{R}_x u = u^m u_x^n$ for the general power-law nonlinearity. -/
noncomputable def generalResidual (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n

theorem generalResidual_def (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    generalResidual m n u x t = (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n :=
  rfl

@[simp]
theorem generalResidual_apply (m n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    generalResidual m n u x t = (u x t) ^ m * (deriv (fun z ↦ u z t) x) ^ n :=
  rfl

/-- Closed-form evaluation of the residual $\mathcal{R}_x u^{(0)}(x,t) = (u^{(0)})^m (u_x^{(0)})^n$
on the zeroth Gaussian approximant. -/
theorem generalResidual_bluesZero {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (m n : ℕ) (x : ℝ) :
    generalResidual m n (generalBluesZero σ D) x t =
      (-1 : ℝ) ^ n * (x ^ n * Real.exp (-((m + n : ℝ) * x ^ 2) / (2 * spreadVarSq σ D t)) /
        ((2 * Real.pi) ^ ((m + n : ℝ) / 2) * Real.sqrt (spreadVarSq σ D t) ^ (m + 3 * n))) := by
  have hS : 0 < spreadVarSq σ D t := spreadVarSq_pos hσ hD ht
  have hSne : spreadVarSq σ D t ≠ 0 := hS.ne'
  have hsqS : Real.sqrt (spreadVarSq σ D t) ^ 2 = spreadVarSq σ D t := Real.sq_sqrt hS.le
  have hsqS_ne : Real.sqrt (spreadVarSq σ D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pi_pos)
  rw [generalResidual_apply, (hasDerivAt_generalBluesZero_space hσ hD ht x).deriv,
    generalBluesZero_apply, Real.sqrt_mul (by positivity)]
  simp only [div_pow, mul_pow, neg_eq_neg_one_mul x]
  have h2pi_pow :
      Real.sqrt (2 * Real.pi) ^ m * Real.sqrt (2 * Real.pi) ^ n =
        (2 * Real.pi) ^ ((m + n : ℝ) / 2) := by
    rw [← pow_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]
    congr 1
    push_cast
    ring
  have hS_pow :
      Real.sqrt (spreadVarSq σ D t) ^ m *
          (spreadVarSq σ D t ^ n * Real.sqrt (spreadVarSq σ D t) ^ n) =
        Real.sqrt (spreadVarSq σ D t) ^ (m + 3 * n) := by
    calc Real.sqrt (spreadVarSq σ D t) ^ m *
            (spreadVarSq σ D t ^ n * Real.sqrt (spreadVarSq σ D t) ^ n)
        = Real.sqrt (spreadVarSq σ D t) ^ m *
            ((Real.sqrt (spreadVarSq σ D t) ^ 2) ^ n * Real.sqrt (spreadVarSq σ D t) ^ n) := by
              rw [hsqS]
      _ = Real.sqrt (spreadVarSq σ D t) ^ (m + 3 * n) := by
              rw [← pow_mul, ← pow_add, ← pow_add]
              congr 1
              omega
  have hexp_arg :
      (m : ℝ) * (-x ^ 2 / (2 * spreadVarSq σ D t)) +
          (n : ℝ) * (-x ^ 2 / (2 * spreadVarSq σ D t)) =
        -((m + n : ℝ) * x ^ 2) / (2 * spreadVarSq σ D t) := by
    field_simp [hSne]
    ring
  calc (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) ^ m /
          (Real.sqrt (2 * Real.pi) ^ m * Real.sqrt (spreadVarSq σ D t) ^ m)) *
        ((-1 : ℝ) ^ n * x ^ n / spreadVarSq σ D t ^ n *
          (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) ^ n /
            (Real.sqrt (2 * Real.pi) ^ n * Real.sqrt (spreadVarSq σ D t) ^ n)))
      = (-1 : ℝ) ^ n * (x ^ n *
          (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) ^ m *
            Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) ^ n) /
          ((Real.sqrt (2 * Real.pi) ^ m * Real.sqrt (2 * Real.pi) ^ n) *
            (Real.sqrt (spreadVarSq σ D t) ^ m *
              (spreadVarSq σ D t ^ n * Real.sqrt (spreadVarSq σ D t) ^ n)))) := by ring
    _ = (-1 : ℝ) ^ n * (x ^ n * Real.exp (-((m + n : ℝ) * x ^ 2) / (2 * spreadVarSq σ D t)) /
          ((2 * Real.pi) ^ ((m + n : ℝ) / 2) *
            Real.sqrt (spreadVarSq σ D t) ^ (m + 3 * n))) := by
          rw [h2pi_pow, hS_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hexp_arg]

/-- Effective variance $S^2(t,s) = 2D(t - s) + \Sigma^2(s)/(m + n)$ appearing in the first-order
BLUES Duhamel integral. -/
noncomputable def generalShiftVarSq (σ D : ℝ) (m n : ℕ) (t s : ℝ) : ℝ :=
  2 * D * (t - s) + spreadVarSq σ D s / (m + n : ℝ)

theorem generalShiftVarSq_def (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalShiftVarSq σ D m n t s = 2 * D * (t - s) + spreadVarSq σ D s / (m + n : ℝ) :=
  rfl

@[simp]
theorem generalShiftVarSq_apply (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalShiftVarSq σ D m n t s = 2 * D * (t - s) + spreadVarSq σ D s / (m + n : ℝ) :=
  rfl

/-- Spatial shift coefficient $c(t,s) = \Sigma^2(s) / ((m + n) S^2(t,s))$. -/
noncomputable def generalShiftCoeff (σ D : ℝ) (m n : ℕ) (t s : ℝ) : ℝ :=
  spreadVarSq σ D s / ((m + n : ℝ) * generalShiftVarSq σ D m n t s)

theorem generalShiftCoeff_def (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalShiftCoeff σ D m n t s =
      spreadVarSq σ D s / ((m + n : ℝ) * generalShiftVarSq σ D m n t s) :=
  rfl

@[simp]
theorem generalShiftCoeff_apply (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalShiftCoeff σ D m n t s =
      spreadVarSq σ D s / ((m + n : ℝ) * generalShiftVarSq σ D m n t s) :=
  rfl

/-- Quadratic Gaussian decay rate $\alpha(t,s) = (m + n) S^2(t,s) / (4D(t - s)\Sigma^2(s))$. -/
noncomputable def generalQuadRate (σ D : ℝ) (m n : ℕ) (t s : ℝ) : ℝ :=
  (m + n : ℝ) * generalShiftVarSq σ D m n t s / (4 * D * (t - s) * spreadVarSq σ D s)

theorem generalQuadRate_def (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalQuadRate σ D m n t s =
      (m + n : ℝ) * generalShiftVarSq σ D m n t s / (4 * D * (t - s) * spreadVarSq σ D s) :=
  rfl

@[simp]
theorem generalQuadRate_apply (σ D : ℝ) (m n : ℕ) (t s : ℝ) :
    generalQuadRate σ D m n t s =
      (m + n : ℝ) * generalShiftVarSq σ D m n t s / (4 * D * (t - s) * spreadVarSq σ D s) :=
  rfl

/-- Shifted Gaussian monomial moment $\Xi(\alpha, \mu, n) = \int_{\mathbb{R}} y^n
\mathrm{e}^{-\alpha(y - \mu)^2}\,dy$. -/
noncomputable def shiftedGaussianMoment (α μ : ℝ) (n : ℕ) : ℝ :=
  ∫ y : ℝ, y ^ n * Real.exp (-α * (y - μ) ^ 2)

theorem shiftedGaussianMoment_def (α μ : ℝ) (n : ℕ) :
    shiftedGaussianMoment α μ n = ∫ y : ℝ, y ^ n * Real.exp (-α * (y - μ) ^ 2) :=
  rfl

@[simp]
theorem shiftedGaussianMoment_apply (α μ : ℝ) (n : ℕ) :
    shiftedGaussianMoment α μ n = ∫ y : ℝ, y ^ n * Real.exp (-α * (y - μ) ^ 2) :=
  rfl

/-- Space-time Duhamel convolution of the heat kernel with $\mathcal{R}_x u^{(0)}$ reduced to the
one-dimensional time integral of the shifted Gaussian moment $\Xi(\alpha(t,s), c(t,s)x, n)$
for $m + n \ge 1$. -/
theorem bluesSpaceTimeConv_generalResidual {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    {m n : ℕ} (hmn : 1 ≤ m + n) (x : ℝ) :
    bluesSpaceTimeConv (heatKernel1D D) (generalResidual m n (generalBluesZero σ D)) x t =
      ((-1 : ℝ) ^ n / (2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2)) *
        ∫ s in (0 : ℝ)..t,
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s)) /
            (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n))) *
          shiftedGaussianMoment (generalQuadRate σ D m n t s)
            (generalShiftCoeff σ D m n t s * x) n := by
  have hmn_pos : (0 : ℝ) < (m + n : ℝ) := by exact_mod_cast hmn
  have hmn_ne : (m + n : ℝ) ≠ 0 := hmn_pos.ne'
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [bluesSpaceTimeConv_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le ht.le]
  have hae : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  filter_upwards [hae] with s hst hs
  have hs0 : 0 < s := hs.1
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  have hS : 0 < spreadVarSq σ D s := spreadVarSq_pos hσ hD hs0
  have hSne : spreadVarSq σ D s ≠ 0 := hS.ne'
  have hDne : D ≠ 0 := hD.ne'
  have hts_ne : t - s ≠ 0 := hts.ne'
  have hSvar : 0 < generalShiftVarSq σ D m n t s := by
    rw [generalShiftVarSq_apply]
    positivity
  have hSvar_ne : generalShiftVarSq σ D m n t s ≠ 0 := hSvar.ne'
  have hexp_y : ∀ y : ℝ,
      Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) *
          Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) =
        Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s)) *
          Real.exp (-generalQuadRate σ D m n t s *
            (y - generalShiftCoeff σ D m n t s * x) ^ 2) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [generalQuadRate_apply, generalShiftCoeff_apply, generalShiftVarSq_apply]
    field_simp [hmn_ne, hSne, hDne, hts_ne, hSvar_ne]
    ring
  have h2pi_comb :
      Real.sqrt (4 * Real.pi * D * (t - s)) * (2 * Real.pi) ^ ((m + n : ℝ) / 2) =
        (2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) * Real.sqrt (2 * D * (t - s)) := by
    have hsplit : 4 * Real.pi * D * (t - s) = (2 * Real.pi) * (2 * D * (t - s)) := by ring
    rw [hsplit, Real.sqrt_mul h2pi_pos.le, Real.sqrt_eq_rpow (2 * Real.pi),
      mul_right_comm ((2 * Real.pi) ^ (1 / 2 : ℝ)), ← Real.rpow_add h2pi_pos]
    congr 2
    ring
  have hrew : (fun y : ℝ ↦ heatKernel1D D (x - y) (t - s) *
        generalResidual m n (generalBluesZero σ D) y s) =
      fun y : ℝ ↦
        (((-1 : ℝ) ^ n * Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s))) /
          ((2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) *
            (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))) *
        (y ^ n * Real.exp (-generalQuadRate σ D m n t s *
          (y - generalShiftCoeff σ D m n t s * x) ^ 2)) := by
    ext y
    rw [heatKernel1D_apply, generalResidual_bluesZero hσ hD hs0 m n y]
    calc (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) /
            Real.sqrt (4 * Real.pi * D * (t - s))) *
          ((-1 : ℝ) ^ n *
            (y ^ n * Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) /
              ((2 * Real.pi) ^ ((m + n : ℝ) / 2) *
                Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n))))
        = ((-1 : ℝ) ^ n * y ^ n *
            (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) *
              Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)))) /
            ((Real.sqrt (4 * Real.pi * D * (t - s)) * (2 * Real.pi) ^ ((m + n : ℝ) / 2)) *
              Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)) := by ring
      _ = (((-1 : ℝ) ^ n * Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s))) /
            ((2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) *
              (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))) *
          (y ^ n * Real.exp (-generalQuadRate σ D m n t s *
            (y - generalShiftCoeff σ D m n t s * x) ^ 2)) := by
            rw [hexp_y, h2pi_comb]
            ring
  rw [hrew, MeasureTheory.integral_const_mul, shiftedGaussianMoment_apply]
  ring

/-! ### 3. Closed-Form Evaluation of Shifted Gaussian Moments -/

private lemma integrable_pow_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ j * Real.exp (-α * x ^ 2)) := by
  have hj : (-1 : ℝ) < (j : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpos : Integrable (fun x : ℝ ↦ x ^ (j : ℝ) * Real.exp (-α * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hα hj
  have hneg : Integrable (fun x : ℝ ↦ (-x) ^ (j : ℝ) * Real.exp (-α * (-x) ^ 2)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hpos
  refine (hpos.norm.add hneg.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 x with hx | hx
  · have hle : |x| ^ j * Real.exp (-α * x ^ 2) ≤ ‖x ^ (j : ℝ) * Real.exp (-α * x ^ 2)‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx _),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hx, Real.rpow_natCast]
    exact hle.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx.le
    have hle : |x| ^ j * Real.exp (-α * x ^ 2) ≤
        ‖(-x) ^ (j : ℝ) * Real.exp (-α * (-x) ^ 2)‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnx _),
        abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_of_neg hx, neg_sq]
    exact hle.trans (le_add_of_nonneg_left (norm_nonneg _))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z : ℝ ↦ ∑ i ∈ s, f i z) ∧
      (∫ z : ℝ, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z : ℝ, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨MeasureTheory.integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]
        exact ha_int.add hs_int
      · simp only [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add ha_int hs_int, hs_eq]

private lemma integral_pow_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (∫ z : ℝ, z ^ j * Real.exp (-α * z ^ 2)) =
      if Even j then α ^ (-((j + 1 : ℝ) / 2)) * Real.Gamma ((j + 1 : ℝ) / 2) else 0 := by
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq_ne : Real.sqrt α ≠ 0 := hsq_pos.ne'
  have hcomp :
      (∫ z : ℝ, z ^ j * Real.exp (-α * z ^ 2)) =
        (Real.sqrt α)⁻¹ ^ (j + 1) * ∫ u : ℝ, u ^ j * Real.exp (-|u| ^ (2 : ℝ)) := by
    have h1 := Measure.integral_comp_div
      (fun u : ℝ ↦ u ^ j * Real.exp (-|u| ^ (2 : ℝ))) (Real.sqrt α)⁻¹
    rw [abs_of_pos (inv_pos.mpr hsq_pos), smul_eq_mul] at h1
    have h2 :
        (∫ z : ℝ, (z / (Real.sqrt α)⁻¹) ^ j * Real.exp (-|z / (Real.sqrt α)⁻¹| ^ (2 : ℝ))) =
          (Real.sqrt α) ^ j * ∫ z : ℝ, z ^ j * Real.exp (-α * z ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hdiv : z / (Real.sqrt α)⁻¹ = Real.sqrt α * z := by
        rw [div_inv_eq_mul, mul_comm]
      have hsq : (Real.sqrt α * z) ^ 2 = α * z ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le]
      rw [hdiv, Real.rpow_two, sq_abs, hsq, mul_pow, neg_mul]
      ring
    rw [h2] at h1
    calc (∫ z : ℝ, z ^ j * Real.exp (-α * z ^ 2))
        = (Real.sqrt α)⁻¹ ^ j *
            ((Real.sqrt α) ^ j * ∫ z : ℝ, z ^ j * Real.exp (-α * z ^ 2)) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq_ne, one_pow, one_mul]
      _ = (Real.sqrt α)⁻¹ ^ (j + 1) * ∫ u : ℝ, u ^ j * Real.exp (-|u| ^ (2 : ℝ)) := by
              rw [h1, pow_succ]
              ring
  rw [hcomp]
  rcases Nat.even_or_odd j with hev | hodd
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
      MeasureTheory.integral_pow_mul_exp_neg_rpow_abs_eq_of_even zero_lt_two hev]
    have hpow : (Real.sqrt α)⁻¹ ^ (j + 1) = α ^ (-((j + 1 : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
      congr 1
      push_cast
      ring
    rw [hpow, add_comm (1 : ℝ) (j : ℝ)]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)),
      MeasureTheory.integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd hodd (2 : ℝ), mul_zero]

/-- Binomial moment expansion of the shifted Gaussian integral $\Xi(\alpha, \mu, n)$ for
$\alpha > 0$:
$$\Xi(\alpha, \mu, n) = \sum_{m=0}^{\lfloor n/2 \rfloor} \binom{n}{2m}\mu^{n-2m}
  \alpha^{-(2m+1)/2}\Gamma\!\left(m + \frac{1}{2}\right).$$ -/
theorem shiftedGaussianMoment_eq_sum {α : ℝ} (hα : 0 < α) (μ : ℝ) (n : ℕ) :
    shiftedGaussianMoment α μ n =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * m) : ℝ) * μ ^ (n - 2 * m) *
          α ^ (-((2 * m + 1 : ℝ) / 2)) * Real.Gamma ((2 * m + 1 : ℝ) / 2) := by
  rw [shiftedGaussianMoment_apply,
    ← integral_add_right_eq_self (fun y : ℝ ↦ y ^ n * Real.exp (-α * (y - μ) ^ 2)) μ]
  have hexpand :
      (fun z : ℝ ↦ (z + μ) ^ n * Real.exp (-α * (z + μ - μ) ^ 2)) =
        fun z : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * μ ^ (n - j)) * (z ^ j * Real.exp (-α * z ^ 2)) := by
    ext z
    rw [add_sub_cancel_right, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, (integral_finset_sum_fun _ _ (fun j _ ↦
    (integrable_pow_mul_exp_neg_mul_sq hα j).const_mul _)).2]
  simp_rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_mul_sq hα]
  have himg :
      (Finset.range (n / 2 + 1)).image (fun m : ℕ ↦ 2 * m) ⊆ Finset.range (n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm ⊢
    omega
  rw [← Finset.sum_subset himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h)]
    push_cast
    ring
  · intro j hj hnot
    rw [Finset.mem_range] at hj
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
    · exfalso
      exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), two_mul m⟩)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), mul_zero]

private lemma ascPochhammer_eval_neg_nat_eq_zero {k n : ℕ} (hkn : k < n) :
    (ascPochhammer ℂ n).eval (-(k : ℂ)) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  induction d with
  | zero =>
      rw [ascPochhammer_succ_eval]
      simp
  | succ d ih =>
      rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, ascPochhammer_succ_eval,
        ih (by omega)]
      ring

private lemma kummerM_neg_nat_eq_sum (k : ℕ) (b z : ℂ) :
    Complex.kummerM (-(k : ℂ)) b z =
      ∑ r ∈ Finset.range (k + 1),
        (ascPochhammer ℂ r).eval (-(k : ℂ)) /
          ((ascPochhammer ℂ r).eval b * (r ! : ℂ)) * z ^ r := by
  rw [Complex.kummerM_def, tsum_eq_sum (s := Finset.range (k + 1))]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [ascPochhammer_eval_neg_nat_eq_zero (by omega)]
  simp

private lemma ascPochhammer_eval_neg_nat {k r : ℕ} (hrk : r ≤ k) :
    (ascPochhammer ℂ r).eval (-(k : ℂ)) * ((k - r)! : ℂ) = (-1 : ℂ) ^ r * (k ! : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hrk' : r ≤ k := Nat.le_of_succ_le hrk
      have hksub : k - r = (k - (r + 1)) + 1 := by omega
      have hstep :
          (-(k : ℂ) + (r : ℂ)) * ((k - (r + 1))! : ℂ) = -((k - r)! : ℂ) := by
        have hcast : ((k - r : ℕ) : ℂ) = (k : ℂ) - (r : ℂ) := by
          rw [Nat.cast_sub hrk']
        rw [hksub, Nat.factorial_succ, Nat.cast_mul, ← hksub, hcast]
        ring
      rw [ascPochhammer_succ_eval, mul_assoc, hstep, mul_neg, ih hrk', pow_succ]
      ring

private lemma ascPochhammer_eval_one_half (r : ℕ) :
    (ascPochhammer ℂ r).eval (1 / 2 : ℂ) * ((4 : ℂ) ^ r * (r ! : ℂ)) = ((2 * r)! : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [ascPochhammer_succ_eval, show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
        Nat.factorial_succ (2 * r + 1), Nat.factorial_succ (2 * r), Nat.factorial_succ r,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, pow_succ (4 : ℂ) r]
      push_cast
      calc ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (1 / 2 + (r : ℂ))) *
            ((4 ^ r * 4) * (((r : ℂ) + 1) * (r ! : ℂ)))
          = ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * ((4 : ℂ) ^ r * (r ! : ℂ))) *
              ((2 * (r : ℂ) + 1) * (2 * ((r : ℂ) + 1))) := by ring
        _ = ((2 * r)! : ℂ) * ((2 * (r : ℂ) + 1) * (2 * ((r : ℂ) + 1))) := by rw [ih]
        _ = (2 * (r : ℂ) + 1 + 1) * ((2 * (r : ℂ) + 1) * ((2 * r)! : ℂ)) := by ring

private lemma ascPochhammer_eval_three_halves (r : ℕ) :
    (ascPochhammer ℂ r).eval (3 / 2 : ℂ) =
      (2 * (r : ℂ) + 1) * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) := by
  open Polynomial in
  have h1 : (ascPochhammer ℂ (r + 1)).eval (1 / 2 : ℂ) =
      (1 / 2 : ℂ) * (ascPochhammer ℂ r).eval (3 / 2 : ℂ) := by
    have hpoly : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
    rw [ascPochhammer_succ_left, eval_mul, eval_X, hpoly, ascPochhammer_eval_comp]
    norm_num
  have h2 := ascPochhammer_eval_one_half (r + 1)
  rw [h1, show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ (2 * r + 1),
    Nat.factorial_succ (2 * r), Nat.factorial_succ r, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    pow_succ (4 : ℂ) r] at h2
  push_cast at h2 ⊢
  rw [← ascPochhammer_eval_one_half r] at h2
  have hden : (2 : ℂ) * ((r : ℂ) + 1) * ((4 : ℂ) ^ r * (r ! : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by norm_cast))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr r.factorial_ne_zero))
  apply mul_left_cancel₀ hden
  linear_combination h2

private lemma ascPochhammer_eval_one_half_ne_zero (r : ℕ) :
    (ascPochhammer ℂ r).eval (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  have h := ascPochhammer_eval_one_half r
  rw [h0, zero_mul] at h
  exact Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero h.symm

private lemma ascPochhammer_eval_three_halves_ne_zero (r : ℕ) :
    (ascPochhammer ℂ r).eval (3 / 2 : ℂ) ≠ 0 := by
  rw [ascPochhammer_eval_three_halves]
  exact mul_ne_zero (by norm_cast) (ascPochhammer_eval_one_half_ne_zero r)

private lemma gamma_two_mul_add_one_div_two_mul (k : ℕ) :
    Real.Gamma ((2 * k + 1 : ℝ) / 2) * ((4 : ℝ) ^ k * (k ! : ℝ)) =
      ((2 * k)! : ℝ) * Real.sqrt Real.pi := by
  rw [show ((2 * k + 1 : ℝ) / 2) = (k : ℝ) + 1 / 2 by ring, Real.Gamma_nat_add_half]
  have h2kf : (2 * k)! = (2 * k)‼ * (2 * k - 1)‼ := by
    cases k with
    | zero => simp
    | succ j => simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
  have hnat : ((2 * k)! : ℝ) = ((2 : ℝ) ^ k * (k ! : ℝ)) * ((2 * k - 1)‼ : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) h2kf
    rw [Nat.doubleFactorial_two_mul] at h
    push_cast at h
    exact h
  rw [hnat]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [h4k]
  field_simp [h2k]

private lemma even_kummer_coeff_eq {k r : ℕ} (hrk : r ≤ k) :
    ((2 * k).choose (2 * r) : ℂ) * (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) =
      (-1 : ℂ) ^ r * (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
        ((ascPochhammer ℂ r).eval (-(k : ℂ)) /
          ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ))) := by
  have hG1 :
      (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) *
          ((4 : ℂ) ^ (k - r) * ((k - r)! : ℂ)) =
        ((2 * (k - r))! : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast gamma_two_mul_add_one_div_two_mul (k - r)
  have hG2 :
      (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) * ((4 : ℂ) ^ k * (k ! : ℂ)) =
        ((2 * k)! : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast gamma_two_mul_add_one_div_two_mul k
  have hch :
      ((2 * k).choose (2 * r) : ℂ) * (((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ)) =
        ((2 * k)! : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * r ≤ 2 * k))
    rw [show 2 * k - 2 * r = 2 * (k - r) by omega] at h
    push_cast at h
    linear_combination h
  have h4k : (4 : ℂ) ^ k = (4 : ℂ) ^ r * (4 : ℂ) ^ (k - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrk]
  have hneg_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have hden :
      ((4 : ℂ) ^ (k - r) * ((k - r)! : ℂ)) * ((4 : ℂ) ^ k * (k ! : ℂ)) *
          ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) *
          ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (k - r).factorial_ne_zero)
    · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    · exact Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero
    · exact Nat.cast_ne_zero.mpr (2 * (k - r)).factorial_ne_zero
    · exact mul_ne_zero (ascPochhammer_eval_one_half_ne_zero r)
        (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
  apply mul_right_cancel₀ hden
  have hpoch1 := ascPochhammer_eval_neg_nat hrk
  have hpoch2 := ascPochhammer_eval_one_half r
  have hp2_ne : (ascPochhammer ℂ r).eval (1 / 2 : ℂ) ≠ 0 :=
    ascPochhammer_eval_one_half_ne_zero r
  have hrf_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h4r_ne : (4 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv4 : (4 : ℂ) ^ k / (4 : ℂ) ^ r = (4 : ℂ) ^ (k - r) := by
    rw [h4k, mul_div_cancel_left₀ _ h4r_ne]
  calc ((2 * k).choose (2 * r) : ℂ) * (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) *
        (((4 : ℂ) ^ (k - r) * ((k - r)! : ℂ)) * ((4 : ℂ) ^ k * (k ! : ℂ)) *
          ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) *
          ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ)))
      = (((2 * k).choose (2 * r) : ℂ) * (((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ))) *
          ((Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) *
            ((4 : ℂ) ^ (k - r) * ((k - r)! : ℂ))) *
          ((4 : ℂ) ^ k * (k ! : ℂ)) *
          ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * ((4 : ℂ) ^ r * (r ! : ℂ))) / (4 : ℂ) ^ r := by
            field_simp [h4r_ne]
    _ = ((2 * k)! : ℂ) * (((2 * (k - r))! : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          ((4 : ℂ) ^ k * (k ! : ℂ)) * ((2 * r)! : ℂ) / (4 : ℂ) ^ r := by
            rw [hch, hG1, hpoch2]
    _ = (-1 : ℂ) ^ r * ((Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) * ((4 : ℂ) ^ k * (k ! : ℂ))) *
          ((ascPochhammer ℂ r).eval (-(k : ℂ)) * ((k - r)! : ℂ)) *
          ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) * ((4 : ℂ) ^ k / (4 : ℂ) ^ r) := by
            rw [hG2, hpoch1]
            have h1 : (-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * (k ! : ℂ)) = (k ! : ℂ) := by
              linear_combination (k ! : ℂ) * hneg_sq
            calc ((2 * k)! : ℂ) * (((2 * (k - r))! : ℂ) * (Real.sqrt Real.pi : ℂ)) *
                  ((4 : ℂ) ^ k * (k ! : ℂ)) * ((2 * r)! : ℂ) / (4 : ℂ) ^ r
                = ((2 * k)! : ℂ) * (Real.sqrt Real.pi : ℂ) *
                    ((-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * (k ! : ℂ))) *
                    ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) * ((4 : ℂ) ^ k / (4 : ℂ) ^ r) := by
                      rw [h1]
                      field_simp [h4r_ne]
              _ = _ := by ring
    _ = (-1 : ℂ) ^ r * (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
          ((ascPochhammer ℂ r).eval (-(k : ℂ)) /
            ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ))) *
        (((4 : ℂ) ^ (k - r) * ((k - r)! : ℂ)) * ((4 : ℂ) ^ k * (k ! : ℂ)) *
          ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) *
          ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ))) := by
            rw [hdiv4]
            field_simp [hp2_ne, hrf_ne]

private lemma odd_kummer_coeff_eq {k r : ℕ} (hrk : r ≤ k) :
    ((2 * k + 1).choose (2 * r + 1) : ℂ) * (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) =
      (-1 : ℂ) ^ r * (2 * k + 1 : ℂ) * (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
        ((ascPochhammer ℂ r).eval (-(k : ℂ)) /
          ((ascPochhammer ℂ r).eval (3 / 2 : ℂ) * (r ! : ℂ))) := by
  have hch_rel :
      (2 * (r : ℂ) + 1) * ((2 * k + 1).choose (2 * r + 1) : ℂ) =
        (2 * (k : ℂ) + 1) * ((2 * k).choose (2 * r) : ℂ) := by
    have h1 := congrArg (Nat.cast (R := ℂ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * r + 1 ≤ 2 * k + 1))
    have h2 := congrArg (Nat.cast (R := ℂ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * r ≤ 2 * k))
    rw [show 2 * k + 1 - (2 * r + 1) = 2 * (k - r) by omega, Nat.factorial_succ,
      Nat.factorial_succ] at h1
    rw [show 2 * k - 2 * r = 2 * (k - r) by omega] at h2
    push_cast at h1 h2
    have hden : ((2 * r)! : ℂ) * ((2 * (k - r))! : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (2 * (k - r)).factorial_ne_zero)
    apply mul_right_cancel₀ hden
    linear_combination h1 - (2 * (k : ℂ) + 1) * h2
  have h2r1 : (2 * (r : ℂ) + 1) ≠ 0 := by norm_cast
  have hev := congrArg ((2 * (k : ℂ) + 1) / (2 * (r : ℂ) + 1) * ·) (even_kummer_coeff_eq hrk)
  rw [ascPochhammer_eval_three_halves]
  calc ((2 * k + 1).choose (2 * r + 1) : ℂ) * (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ)
      = ((2 * (r : ℂ) + 1) * ((2 * k + 1).choose (2 * r + 1) : ℂ)) / (2 * (r : ℂ) + 1) *
          (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ) := by
            rw [mul_div_cancel_left₀ _ h2r1]
    _ = (2 * (k : ℂ) + 1) / (2 * (r : ℂ) + 1) *
          (((2 * k).choose (2 * r) : ℂ) * (Real.Gamma ((2 * (k - r) + 1 : ℝ) / 2) : ℂ)) := by
            rw [hch_rel]
            ring
    _ = (2 * (k : ℂ) + 1) / (2 * (r : ℂ) + 1) *
          ((-1 : ℂ) ^ r * (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
            ((ascPochhammer ℂ r).eval (-(k : ℂ)) /
              ((ascPochhammer ℂ r).eval (1 / 2 : ℂ) * (r ! : ℂ)))) := hev
    _ = (-1 : ℂ) ^ r * (2 * k + 1 : ℂ) * (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
          ((ascPochhammer ℂ r).eval (-(k : ℂ)) /
            (((2 * (r : ℂ) + 1) * (ascPochhammer ℂ r).eval (1 / 2 : ℂ)) * (r ! : ℂ))) := by
            field_simp [h2r1]

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    Complex.ofReal_re, Complex.ofReal_im, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, sub_self,
    zero_div, Real.sqrt_zero]
  simp

/-- Even-order shifted Gaussian moment in terms of Kummer's confluent hypergeometric function
$_1F_1$:
$$\Xi(\alpha, \mu, 2k) = \alpha^{-(2k+1)/2}\Gamma\!\left(\frac{2k+1}{2}\right)
  {}_1F_1\!\left(-k; \frac{1}{2}; -\alpha\mu^2\right).$$ -/
theorem shiftedGaussianMoment_two_mul {α : ℝ} (hα : 0 < α) (μ : ℝ) (k : ℕ) :
    (shiftedGaussianMoment α μ (2 * k) : ℂ) =
      (α : ℂ) ^ ((-((2 * k + 1 : ℝ) / 2) : ℝ) : ℂ) *
        (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
        Complex.kummerM (-(k : ℂ)) (1 / 2 : ℂ) (-(α : ℂ) * (μ : ℂ) ^ 2) := by
  rw [shiftedGaussianMoment_eq_sum hα μ (2 * k), kummerM_neg_nat_eq_sum,
    show 2 * k / 2 = k by omega]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : k + 1 - 1 - r = k - r := by omega
  have h2sub : 2 * k - 2 * (k - r) = 2 * r := by omega
  have hchoose_nat : (2 * k).choose (2 * (k - r)) = (2 * k).choose (2 * r) := by
    rw [← Nat.choose_symm (by omega : 2 * (k - r) ≤ 2 * k),
      show 2 * k - 2 * (k - r) = 2 * r by omega]
  have hαreal :
      α ^ (-((2 * ((k - r : ℕ) : ℝ) + 1) / 2)) =
        α ^ (-((2 * (k : ℝ) + 1) / 2)) * α ^ (r : ℝ) := by
    rw [← Real.rpow_add hα]
    congr 1
    rw [Nat.cast_sub hrk]
    ring
  have hαpow :
      ((α ^ (-((2 * ((k - r : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ) =
        (α : ℂ) ^ ((-((2 * k + 1 : ℝ) / 2) : ℝ) : ℂ) * (α : ℂ) ^ r := by
    rw [hαreal, Complex.ofReal_mul, Complex.ofReal_cpow hα.le, Complex.ofReal_cpow hα.le,
      Complex.ofReal_natCast, Complex.cpow_natCast]
  rw [hsub, h2sub, hchoose_nat, hαpow, neg_mul, neg_pow, mul_pow, ← pow_mul, mul_comm 2 r]
  push_cast
  have hcoeff := even_kummer_coeff_eq hrk
  calc ((2 * k).choose (r * 2) : ℂ) * (μ : ℂ) ^ (r * 2) *
        ((α : ℂ) ^ (-((2 * (k : ℂ) + 1) / 2)) * (α : ℂ) ^ r) *
        (Real.Gamma ((2 * ((k - r : ℕ) : ℝ) + 1) / 2) : ℂ)
      = (((2 * k).choose (2 * r) : ℂ) *
            (Real.Gamma ((2 * ((k - r : ℕ) : ℝ) + 1) / 2) : ℂ)) *
          ((μ : ℂ) ^ (r * 2) * (α : ℂ) ^ (-((2 * (k : ℂ) + 1) / 2)) *
            (α : ℂ) ^ r) := by
          rw [mul_comm 2 r]
          ring
    _ = _ := by
          rw [Nat.cast_sub hrk, hcoeff]
          ring

/-- Odd-order shifted Gaussian moment in terms of Kummer's confluent hypergeometric function
$_1F_1$:
$$\Xi(\alpha, \mu, 2k+1) = \alpha^{-(2k+2)/2} (2k+1)\mu\sqrt{\alpha}\,
  \Gamma\!\left(\frac{2k+1}{2}\right) {}_1F_1\!\left(-k; \frac{3}{2}; -\alpha\mu^2\right).$$ -/
theorem shiftedGaussianMoment_two_mul_add_one {α : ℝ} (hα : 0 < α) (μ : ℝ) (k : ℕ) :
    (shiftedGaussianMoment α μ (2 * k + 1) : ℂ) =
      (α : ℂ) ^ ((-((2 * k + 2 : ℝ) / 2) : ℝ) : ℂ) *
        ((2 * k + 1 : ℂ) * (μ : ℂ) * Complex.sqrt (α : ℂ) *
          (Real.Gamma ((2 * k + 1 : ℝ) / 2) : ℂ) *
          Complex.kummerM (-(k : ℂ)) (3 / 2 : ℂ) (-(α : ℂ) * (μ : ℂ) ^ 2)) := by
  rw [shiftedGaussianMoment_eq_sum hα μ (2 * k + 1), kummerM_neg_nat_eq_sum,
    show (2 * k + 1) / 2 = k by omega]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : k + 1 - 1 - r = k - r := by omega
  have h2sub : 2 * k + 1 - 2 * (k - r) = 2 * r + 1 := by omega
  have hchoose_nat : (2 * k + 1).choose (2 * (k - r)) = (2 * k + 1).choose (2 * r + 1) := by
    rw [← Nat.choose_symm (by omega : 2 * (k - r) ≤ 2 * k + 1),
      show 2 * k + 1 - 2 * (k - r) = 2 * r + 1 by omega]
  have hαreal :
      α ^ (-((2 * ((k - r : ℕ) : ℝ) + 1) / 2)) =
        α ^ (-((2 * (k : ℝ) + 2) / 2)) * Real.sqrt α * α ^ (r : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα, ← Real.rpow_add hα]
    congr 1
    rw [Nat.cast_sub hrk]
    ring
  have hαpow :
      ((α ^ (-((2 * ((k - r : ℕ) : ℝ) + 1) / 2)) : ℝ) : ℂ) =
        (α : ℂ) ^ ((-((2 * k + 2 : ℝ) / 2) : ℝ) : ℂ) * Complex.sqrt (α : ℂ) *
          (α : ℂ) ^ r := by
    rw [hαreal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hα.le,
      Complex.ofReal_cpow hα.le, Complex.ofReal_natCast, Complex.cpow_natCast,
      complex_sqrt_ofReal_of_nonneg hα.le]
  rw [hsub, h2sub, hchoose_nat, hαpow, neg_mul, neg_pow, mul_pow, ← pow_mul, mul_comm 2 r,
    pow_succ]
  push_cast
  have hcoeff := odd_kummer_coeff_eq hrk
  calc ((2 * k + 1).choose (r * 2 + 1) : ℂ) * ((μ : ℂ) ^ (r * 2) * (μ : ℂ)) *
        ((α : ℂ) ^ (-((2 * (k : ℂ) + 2) / 2)) * Complex.sqrt (α : ℂ) *
          (α : ℂ) ^ r) *
        (Real.Gamma ((2 * ((k - r : ℕ) : ℝ) + 1) / 2) : ℂ)
      = (((2 * k + 1).choose (2 * r + 1) : ℂ) *
            (Real.Gamma ((2 * ((k - r : ℕ) : ℝ) + 1) / 2) : ℂ)) *
          (((μ : ℂ) ^ (r * 2) * (μ : ℂ)) *
            ((α : ℂ) ^ (-((2 * (k : ℂ) + 2) / 2)) * Complex.sqrt (α : ℂ) *
              (α : ℂ) ^ r)) := by
          rw [mul_comm 2 r]
          ring
    _ = _ := by
          rw [Nat.cast_sub hrk, hcoeff]
          ring

/-- Closed-form representation of $\Xi(\alpha, \mu, n)$ in terms of the physicist's Hermite
polynomial $H_n$ (`Polynomial.physicistsHermite`):
$$\Xi(\alpha, \mu, n) = \left(\frac{-\mathrm{i}}{2}\right)^n \sqrt{\frac{\pi}{\alpha^{n+1}}}
  H_n(\mathrm{i}\sqrt{\alpha}\,\mu).$$ -/
theorem shiftedGaussianMoment_eq_physicistsHermite {α : ℝ} (hα : 0 < α) (μ : ℝ) (n : ℕ) :
    (shiftedGaussianMoment α μ n : ℂ) =
      (-Complex.I / 2) ^ n * Complex.sqrt ((Real.pi : ℂ) / (α : ℂ) ^ (n + 1)) *
        Polynomial.aeval (Complex.I * Complex.sqrt (α : ℂ) * (μ : ℂ))
          (Polynomial.physicistsHermite n) := by
  have hsqα_ne : (Real.sqrt α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hsqrt_α : Complex.sqrt (α : ℂ) = (Real.sqrt α : ℂ) :=
    complex_sqrt_ofReal_of_nonneg hα.le
  have hsqrt_pi :
      Complex.sqrt ((Real.pi : ℂ) / (α : ℂ) ^ (n + 1)) =
        (Real.sqrt Real.pi : ℂ) / (Real.sqrt α : ℂ) ^ (n + 1) := by
    have hcast : (Real.pi : ℂ) / (α : ℂ) ^ (n + 1) = ((Real.pi / α ^ (n + 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hsqrt_pow : Real.sqrt (α ^ (n + 1)) = (Real.sqrt α) ^ (n + 1) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hα.le, ← Real.rpow_mul hα.le, mul_comm]
    rw [hcast, complex_sqrt_ofReal_of_nonneg (by positivity),
      Real.sqrt_div Real.pi_pos.le, hsqrt_pow]
    push_cast
    rfl
  rw [shiftedGaussianMoment_eq_sum hα μ n, Polynomial.aeval_physicistsHermite_eq_sum_range,
    hsqrt_pi, hsqrt_α]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : 2 * m ≤ n := by
    rw [Finset.mem_range] at hm
    omega
  have hmn : m ≤ n := by omega
  have hI_pow :
      (-1 : ℂ) ^ n * Complex.I ^ n * (-1 : ℂ) ^ m * Complex.I ^ (n - 2 * m) = 1 := by
    have h1 : (-1 : ℂ) ^ m * Complex.I ^ (n - 2 * m) = Complex.I ^ n := by
      rw [← Complex.I_sq, ← pow_mul, ← pow_add, Nat.add_sub_of_le hm2]
    calc (-1 : ℂ) ^ n * Complex.I ^ n * (-1 : ℂ) ^ m * Complex.I ^ (n - 2 * m)
        = (-1 : ℂ) ^ n * (Complex.I ^ n * Complex.I ^ n) := by
            rw [← h1]
            ring
      _ = (-1 : ℂ) ^ n * (Complex.I ^ 2) ^ n := by
            rw [← pow_add, ← two_mul, pow_mul]
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ n := by rw [Complex.I_sq, ← mul_pow]
      _ = 1 := by norm_num
  have h2_pow : ((2 : ℂ) ^ n)⁻¹ * (2 : ℂ) ^ (n - m) = ((2 : ℂ) ^ m)⁻¹ := by
    have hsplit : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hsplit]
    field_simp [h2_ne]
  have hα_pow :
      ((Real.sqrt α : ℂ) ^ (n + 1))⁻¹ * (Real.sqrt α : ℂ) ^ (n - 2 * m) =
        ((α ^ (-((2 * (m : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
    have hsplit : (Real.sqrt α : ℂ) ^ (n + 1) =
        (Real.sqrt α : ℂ) ^ (2 * m + 1) * (Real.sqrt α : ℂ) ^ (n - 2 * m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsqα_ne), mul_one,
      ← Complex.ofReal_pow (Real.sqrt α) (2 * m + 1), ← Complex.ofReal_inv,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα.le, ← Real.rpow_neg hα.le]
    congr 2
    push_cast
    ring
  have hGamma_cast :
      (Real.Gamma ((2 * (m : ℝ) + 1) / 2) : ℂ) =
        ((2 * m - 1)‼ : ℂ) * (Real.sqrt Real.pi : ℂ) * ((2 : ℂ) ^ m)⁻¹ := by
    have hG := Real.Gamma_nat_add_half m
    rw [show (m : ℝ) + 1 / 2 = (2 * (m : ℝ) + 1) / 2 by ring] at hG
    have hGC := congrArg Complex.ofReal hG
    push_cast at hGC
    rw [hGC, div_eq_mul_inv]
  have hnegI :
      (-Complex.I / 2) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n * ((2 : ℂ) ^ n)⁻¹ := by
    rw [div_eq_mul_inv, neg_mul, neg_pow, mul_pow, inv_pow, ← mul_assoc]
  rw [hGamma_cast, hnegI, mul_pow, mul_pow]
  calc (n.choose (2 * m) : ℂ) * (μ : ℂ) ^ (n - 2 * m) *
        ((α ^ (-((2 * (m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        (((2 * m - 1)‼ : ℂ) * (Real.sqrt Real.pi : ℂ) * ((2 : ℂ) ^ m)⁻¹)
      = ((-1 : ℂ) ^ n * Complex.I ^ n * (-1 : ℂ) ^ m * Complex.I ^ (n - 2 * m)) *
          (((2 : ℂ) ^ n)⁻¹ * (2 : ℂ) ^ (n - m)) *
          (((Real.sqrt α : ℂ) ^ (n + 1))⁻¹ * (Real.sqrt α : ℂ) ^ (n - 2 * m)) *
          (Real.sqrt Real.pi : ℂ) * ((2 * m - 1)‼ : ℂ) * (n.choose (2 * m) : ℂ) *
          (μ : ℂ) ^ (n - 2 * m) := by
            rw [hI_pow, h2_pow, hα_pow]
            ring
    _ = (-1 : ℂ) ^ n * Complex.I ^ n * ((2 : ℂ) ^ n)⁻¹ *
          ((Real.sqrt Real.pi : ℂ) * ((Real.sqrt α : ℂ) ^ (n + 1))⁻¹) *
          ((-1 : ℂ) ^ m * ((2 * m - 1)‼ : ℂ) * (n.choose (2 * m) : ℂ) * (2 : ℂ) ^ (n - m) *
            (Complex.I ^ (n - 2 * m) * (Real.sqrt α : ℂ) ^ (n - 2 * m) *
              (μ : ℂ) ^ (n - 2 * m))) := by
            ring

/-- Special value $_1F_1(0; b; z) = 1$. -/
theorem kummerM_zero_param (b z : ℂ) : Complex.kummerM 0 b z = 1 :=
  Complex.kummerM_zero_left b z

/-- Special value $_1F_1(-1; b; z) = 1 - z / b$ for $b \ne 0$. -/
theorem kummerM_neg_one_param {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    Complex.kummerM (-1) b z = 1 - z / b := by
  have h1 : (-(1 : ℕ) : ℂ) = -1 := by norm_num
  rw [← h1, kummerM_neg_nat_eq_sum 1 b z, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
    Nat.factorial_one, Nat.cast_one, pow_one, mul_one, one_mul]
  field_simp [hb]
  ring

/-- Special value $H_1(z) = 2z$ for the first physicist's Hermite polynomial. -/
theorem physicistsHermite_eval_one (z : ℂ) :
    Polynomial.aeval z (Polynomial.physicistsHermite 1) = 2 * z :=
  Polynomial.aeval_physicistsHermite_one z

/-- Special value $H_2(z) = 4z^2 - 2$ for the second physicist's Hermite polynomial. -/
theorem physicistsHermite_eval_two (z : ℂ) :
    Polynomial.aeval z (Polynomial.physicistsHermite 2) = 4 * z ^ 2 - 2 :=
  Polynomial.aeval_physicistsHermite_two z

/-- Zeroth shifted Gaussian moment $\Xi(\alpha, \mu, 0) = \sqrt{\pi / \alpha}$ for $\alpha > 0$. -/
theorem shiftedGaussianMoment_zero {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    shiftedGaussianMoment α μ 0 = Real.sqrt (Real.pi / α) := by
  rw [shiftedGaussianMoment_eq_sum hα μ 0]
  simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, one_mul, mul_zero, CharP.cast_eq_zero, Nat.sub_zero, pow_zero]
  rw [Real.Gamma_one_half_eq, Real.rpow_neg hα.le,
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, div_eq_inv_mul]

/-- First shifted Gaussian moment $\Xi(\alpha, \mu, 1) = \mu \sqrt{\pi / \alpha}$ for
$\alpha > 0$. -/
theorem shiftedGaussianMoment_one {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    shiftedGaussianMoment α μ 1 = μ * Real.sqrt (Real.pi / α) := by
  rw [shiftedGaussianMoment_eq_sum hα μ 1]
  simp only [show 1 / 2 = 0 by omega, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, pow_one, CharP.cast_eq_zero]
  rw [Real.Gamma_one_half_eq, Real.rpow_neg hα.le,
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
  ring

/-- Second shifted Gaussian moment
$\Xi(\alpha, \mu, 2) = (\mu^2 + 1 / (2\alpha)) \sqrt{\pi / \alpha}$ for $\alpha > 0$. -/
theorem shiftedGaussianMoment_two {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    shiftedGaussianMoment α μ 2 = (μ ^ 2 + 1 / (2 * α)) * Real.sqrt (Real.pi / α) := by
  rw [shiftedGaussianMoment_eq_sum hα μ 2, show 2 / 2 + 1 = 2 by omega,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero,
    CharP.cast_eq_zero, mul_one, Nat.choose_self, tsub_self, pow_zero]
  norm_num
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_neg hα.le, Real.rpow_neg hα.le,
    show (1 / 2 + 1 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hα, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
  have hsq : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hαne : α ≠ 0 := hα.ne'
  field_simp [hsq, hαne]

end

end Papers.arxiv_2103_08356
