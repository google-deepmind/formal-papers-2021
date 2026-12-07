module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiawei Li and Zhongmin Qian, "The vortex dynamics in incompressible viscous turbulent flows",
arXiv:2101.00375 (v1), https://arxiv.org/abs/2101.00375. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2101_00375.SimilarityRescaling

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Qian–Zheng Transition Kernels and Scale-Invariant Vorticity Time

Formalization of the Qian–Zheng 1D transition kernel asymptotics and scale-invariant vorticity
breakdown/creation time in Section 4 of Jiawei Li and Zhongmin Qian, *"The vortex dynamics in
incompressible viscous turbulent flows"* (`arXiv:2101.00375v2`), proved under standard Lean
axioms.

## Main declarations and source correspondence
* Section 4, lines 454–491 — `stdNormalCdf`, `stdNormalTail`, `stdNormalCdf_add_tail`,
  `stdNormalTail_zero`, `qianZhengKernel1D`, `qianZhengKernel1D_eq_gaussian_add_tail`,
  `strictMono_qianZhengKernel1D`, `rescaledKernel1D`, `rescaledKernel1D_eq`,
  `rescaledKernel1D_neg_lt_pos`, `rescaledKernel1D_refutes_swapped_order`,
  `rescaledKernel1D_refutes_linear_sigma_prefactor`, `rescaledKernel1D_gaussian_exponent`,
  `tendsto_rescaledKernel1D_neg_zero`, `tendsto_rescaledKernel1D_pos_sub_gaussian_gt`,
  `tendsto_rescaledKernel1D_pos_sub_gaussian_lt`, `rescaledKernel1D_pos_tail_eq_half`.
* Section 4, lines 493–523 — `constStrainVorticityFlow`, `constStrainVorticityFlow_pde`,
  `constStrainVorticityFlow_const_vel_witness`, `norm_exp_smul_sub_one_add_le`,
  `breakdownDimlessTime`, `breakdownPhysicalTime`, `breakdownPhysicalTime_eq`,
  `threeD_decay_exponent_eq`.

## Formalization Notes
* Section 4, line 461 writes $\sigma^3 \prod_{i=1}^3 p^\sigma(\sigma\xi_i, t-\tau, \sigma x_i) \le
  \Gamma(\tau, \bm{\xi}, t, \bm{x}) \le \sigma^3 \prod_{i=1}^3 p^{-\sigma}(\sigma\xi_i, t-\tau,
  \sigma x_i)$. Because $\beta \mapsto p^\beta(x, t, y)$ is strictly increasing for $t > 0$
  (`strictMono_qianZhengKernel1D`), for every $\sigma > 0$ and $\delta > 0$ one has
  $f_-(\sigma, \xi, \delta, x) = \sigma p^{-\sigma}(\sigma\xi, \delta, \sigma x) <
  \sigma p^\sigma(\sigma\xi, \delta, \sigma x) = f_+(\sigma, \xi, \delta, x)$
  (`rescaledKernel1D_neg_lt_pos`, witnessed at $\sigma = 1, \delta = 1, \xi = 0, x = 0$ by
  `rescaledKernel1D_refutes_swapped_order`), so the lower and upper bounds have the opposite signs
  $p^{-\sigma}$ and $p^\sigma$.
* Section 4, line 467 defines $f_\pm(\sigma, \xi, \delta, x) \equiv \sigma
  p^{\pm\sigma}(\sigma\xi, \delta, \sigma x)$ and writes $\pm\sigma\Psi(\dots)$ in place of
  $\pm\sigma^2\Psi(\dots)$ (which propagates to $\pm\sigma$ on lines 473–490 and $\sigma$ on
  lines 512–516); `rescaledKernel1D_eq` establishes the exact prefactor $\pm\sigma^2$ and
  `rescaledKernel1D_refutes_linear_sigma_prefactor` refutes the $\pm\sigma$ prefactor at
  $\sigma = 2, \delta = 1, \xi = 0, x = 0$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Set
open TauCeti.PDE
open scoped ContDiff Gradient Laplacian Matrix Matrix.Norms.Operator RealInnerProductSpace
open scoped Topology

/-! ### Private vector-calculus and analysis helpers -/

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma spatialConvection_coord_sum (a b : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    spatialConvection a b x i = ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]

private lemma laplacian_eq_sum_fderiv_single {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) x (single j 1) := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma laplacian_vec_coord {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Δ F x i = Δ (fun y ↦ F y i) x :=
  ((hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm

private lemma integrable_stdGaussian : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  exact h.congr (ae_of_all _ fun z ↦ by ring_nf)

private lemma integrable_id_mul_stdGaussian :
    Integrable (fun z : ℝ ↦ z * Real.exp (-z ^ 2 / 2)) := by
  have hdom : Integrable (fun z : ℝ ↦ Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  have habs : |z| ≤ Real.exp |z| := (Real.add_one_le_exp |z|).trans' (by linarith)
  calc |z| * Real.exp (-z ^ 2 / 2)
      ≤ Real.exp |z| * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = Real.exp (|z| - z ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (1 + -(1 / 4 : ℝ) * z ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (|z| - 2) ^ 2 := sq_nonneg _
        have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
        linarith

private lemma hasDerivAt_neg_sq_div_two {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun w ↦ -f w ^ 2 / 2) (-f x * f') x := by
  convert ((hf.pow 2).fun_neg).div_const 2 using 1; ring

private lemma tendsto_pow_mul_exp_neg_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ σ ^ n * Real.exp (-c * σ ^ 2)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun σ : ℝ ↦ c⁻¹ ^ n * ((c * σ) ^ n * Real.exp (-(c * σ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop hc)).const_mul (c⁻¹ ^ n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
    exact mul_nonneg (pow_nonneg (by linarith) n) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
    have hsq : σ ≤ σ ^ 2 := by nlinarith
    have hexp : Real.exp (-c * σ ^ 2) ≤ Real.exp (-(c * σ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow : σ ^ n = c⁻¹ ^ n * (c * σ) ^ n := by
      rw [← mul_pow, inv_mul_cancel_left₀ hc.ne']
    calc σ ^ n * Real.exp (-c * σ ^ 2)
        ≤ σ ^ n * Real.exp (-(c * σ)) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg (by linarith) n)
      _ = c⁻¹ ^ n * ((c * σ) ^ n * Real.exp (-(c * σ))) := by rw [hpow]; ring

/-! ### 3. Qian–Zheng 1D transition kernel and small-$\delta$, large-$\sigma$ asymptotics -/

section QianZhengKernel

/-- Standard normal cumulative distribution function
$\Phi(a) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^a e^{-z^2 / 2}\,dz$. -/
def stdNormalCdf (a : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Iic a, Real.exp (-z ^ 2 / 2)
lemma stdNormalCdf_def (a : ℝ) :
    stdNormalCdf a = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Iic a, Real.exp (-z ^ 2 / 2) := rfl
@[simp, grind =] lemma stdNormalCdf_apply (a : ℝ) :
    stdNormalCdf a = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Iic a, Real.exp (-z ^ 2 / 2) := rfl

/-- Standard normal upper tail function $\Psi(a) = 1 - \Phi(a)$. -/
def stdNormalTail (a : ℝ) : ℝ := 1 - stdNormalCdf a
lemma stdNormalTail_def (a : ℝ) : stdNormalTail a = 1 - stdNormalCdf a := rfl
@[simp, grind =] lemma stdNormalTail_apply (a : ℝ) : stdNormalTail a = 1 - stdNormalCdf a := rfl

/-- Partition of unity $\Phi(a) + \Psi(a) = 1$. -/
theorem stdNormalCdf_add_tail (a : ℝ) : stdNormalCdf a + stdNormalTail a = 1 :=
  add_sub_cancel _ _

private lemma stdNormalTail_eq_integral_Ioi (a : ℝ) :
    stdNormalTail a = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Ioi a, Real.exp (-z ^ 2 / 2) := by
  have htot : (∫ z : ℝ, Real.exp (-z ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    have hg := integral_gaussian (1 / 2 : ℝ)
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi] at hg
    convert hg using 2 with z; ring_nf
  have hsplit := integral_add_compl (measurableSet_Iic (a := a)) integrable_stdGaussian
  rw [compl_Iic, htot] at hsplit
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [stdNormalTail_def, stdNormalCdf_def]
  calc 1 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Iic a, Real.exp (-z ^ 2 / 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (2 * Real.pi) - ∫ z in Iic a, Real.exp (-z ^ 2 / 2)) := by
        rw [mul_sub, inv_mul_cancel₀ hsqrt]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Ioi a, Real.exp (-z ^ 2 / 2) := by
        congr 1; linarith

/-- Half-mass symmetry $\Psi(0) = \frac{1}{2}$ at the origin. -/
theorem stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  rw [stdNormalTail_eq_integral_Ioi]
  have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi] at hg
  have heq : (∫ z in Ioi (0 : ℝ), Real.exp (-z ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / 2 := by
    convert hg using 2 with z; ring_nf
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [heq]; field_simp [hsqrt]

private lemma stdNormalTail_pos (a : ℝ) : 0 < stdNormalTail a := by
  rw [stdNormalTail_eq_integral_Ioi]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le)
    integrable_stdGaussian.integrableOn]
  have hsupp : Function.support (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)) ∩ Ioi a = Ioi a := by
    ext z; simp [(Real.exp_pos _).ne']
  rw [Measure.restrict_apply' measurableSet_Ioi, hsupp, Real.volume_Ioi]
  simp

private lemma stdNormalTail_neg_eq (a : ℝ) : stdNormalTail (-a) = 1 - stdNormalTail a := by
  rw [stdNormalTail_def, stdNormalCdf_def, stdNormalTail_eq_integral_Ioi]
  congr 2
  have hneg := (integral_comp_neg_Ioi a (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2))).symm
  simp only [neg_sq] at hneg
  exact hneg

private lemma stdNormalTail_le_mills {a : ℝ} (ha : 0 < a) :
    stdNormalTail a ≤ (Real.sqrt (2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (-a ^ 2 / 2) := by
  rw [stdNormalTail_eq_integral_Ioi]
  have hderiv : ∀ z ∈ Ici a,
      HasDerivAt (fun w : ℝ ↦ -a⁻¹ * Real.exp (-w ^ 2 / 2))
        ((z / a) * Real.exp (-z ^ 2 / 2)) z := fun z _ ↦ by
    have hd2 : HasDerivAt (fun w : ℝ ↦ -a⁻¹ * Real.exp (-w ^ 2 / 2))
        (-a⁻¹ * (Real.exp (-z ^ 2 / 2) * (-z * 1))) z :=
      ((hasDerivAt_neg_sq_div_two (hasDerivAt_id z)).exp).const_mul (-a⁻¹)
    convert hd2 using 1; ring
  have hint_dom : Integrable (fun z : ℝ ↦ (z / a) * Real.exp (-z ^ 2 / 2)) := by
    have heq : (fun z : ℝ ↦ (z / a) * Real.exp (-z ^ 2 / 2)) =
        fun z : ℝ ↦ a⁻¹ * (z * Real.exp (-z ^ 2 / 2)) :=
      funext fun z ↦ by ring
    rw [heq]; exact integrable_id_mul_stdGaussian.const_mul a⁻¹
  have htend : Tendsto (fun w : ℝ ↦ -a⁻¹ * Real.exp (-w ^ 2 / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun w : ℝ ↦ w ^ 0 * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) atTop (𝓝 0) :=
      tendsto_pow_mul_exp_neg_sq 0 (by norm_num)
    have h0' : Tendsto (fun w : ℝ ↦ Real.exp (-w ^ 2 / 2)) atTop (𝓝 0) :=
      h0.congr fun w ↦ by simp only [pow_zero, one_mul]; ring_nf
    simpa [mul_zero] using h0'.const_mul (-a⁻¹)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_dom.integrableOn htend
  have hle : (∫ z in Ioi a, Real.exp (-z ^ 2 / 2)) ≤
      ∫ z in Ioi a, (z / a) * Real.exp (-z ^ 2 / 2) := by
    refine setIntegral_mono_on integrable_stdGaussian.integrableOn hint_dom.integrableOn
      measurableSet_Ioi fun z hz ↦ ?_
    have hz' : a < z := hz
    have h1 : 1 ≤ z / a := (one_le_div ha).mpr hz'.le
    calc Real.exp (-z ^ 2 / 2) = 1 * Real.exp (-z ^ 2 / 2) := (one_mul _).symm
      _ ≤ (z / a) * Real.exp (-z ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [hftc, show (0 : ℝ) - -a⁻¹ * Real.exp (-a ^ 2 / 2) =
    a⁻¹ * Real.exp (-a ^ 2 / 2) by ring] at hle
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z in Ioi a, Real.exp (-z ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (a⁻¹ * Real.exp (-a ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (-a ^ 2 / 2) := by ring

private lemma hasDerivAt_stdNormalTail (a : ℝ) :
    HasDerivAt stdNormalTail (-((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2))) a := by
  have hint_eq : ∀ x : ℝ, (∫ z in Iic x, Real.exp (-z ^ 2 / 2)) =
      (∫ z in Iic (0 : ℝ), Real.exp (-z ^ 2 / 2)) +
        ∫ z in (0 : ℝ)..x, Real.exp (-z ^ 2 / 2) := by
    intro x
    rcases le_total 0 x with hx | hx
    · have hu : Iic (0 : ℝ) ∪ Ioc 0 x = Iic x := Iic_union_Ioc_eq_Iic hx
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := Iic_disjoint_Ioc le_rfl
      rw [← hu, setIntegral_union hdisj measurableSet_Ioc integrable_stdGaussian.integrableOn
        integrable_stdGaussian.integrableOn, intervalIntegral.integral_of_le hx]
    · have hu : Iic x ∪ Ioc x 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic hx
      have hdisj : Disjoint (Iic x) (Ioc x 0) := Iic_disjoint_Ioc le_rfl
      have h0 := setIntegral_union hdisj measurableSet_Ioc integrable_stdGaussian.integrableOn
        integrable_stdGaussian.integrableOn
      rw [hu] at h0
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      linarith
  have hd_ivl : HasDerivAt (fun x : ℝ ↦ ∫ z in (0 : ℝ)..x, Real.exp (-z ^ 2 / 2))
      (Real.exp (-a ^ 2 / 2)) a :=
    intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) 0 a)
      ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2 / 2)).stronglyMeasurableAtFilter _ _)
      (by fun_prop)
  have hd_cdf : HasDerivAt stdNormalCdf
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2)) a := by
    have hfn : stdNormalCdf = fun x ↦
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ((∫ z in Iic (0 : ℝ), Real.exp (-z ^ 2 / 2)) +
            ∫ z in (0 : ℝ)..x, Real.exp (-z ^ 2 / 2)) :=
      funext fun x ↦ by rw [stdNormalCdf_def, hint_eq]
    rw [hfn]
    exact (hd_ivl.const_add _).const_mul _
  rw [show stdNormalTail = fun x ↦ 1 - stdNormalCdf x from rfl]
  exact hd_cdf.const_sub 1

/-- Qian–Zheng 1D transition kernel
$p^\beta(x, t, y) = \frac{1}{\sqrt{2\pi t}} \int_{|x - y|/\sqrt{t}}^\infty z
e^{-(z - \beta\sqrt{t})^2 / 2}\,dz$. -/
def qianZhengKernel1D (β x t y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ *
    ∫ z in Ioi (|x - y| / Real.sqrt t), z * Real.exp (-(z - β * Real.sqrt t) ^ 2 / 2)
lemma qianZhengKernel1D_def (β x t y : ℝ) :
    qianZhengKernel1D β x t y = (Real.sqrt (2 * Real.pi * t))⁻¹ *
      ∫ z in Ioi (|x - y| / Real.sqrt t), z * Real.exp (-(z - β * Real.sqrt t) ^ 2 / 2) := rfl
@[simp, grind =] lemma qianZhengKernel1D_apply (β x t y : ℝ) :
    qianZhengKernel1D β x t y = (Real.sqrt (2 * Real.pi * t))⁻¹ *
      ∫ z in Ioi (|x - y| / Real.sqrt t), z * Real.exp (-(z - β * Real.sqrt t) ^ 2 / 2) := rfl

/-- **Gaussian plus tail closed form of $p^\beta(x, t, y)$.** For $t > 0$,
$p^\beta(x, t, y) = e^{-\frac{\beta^2}{2}t + \beta|x-y|} \frac{1}{\sqrt{2\pi t}}
e^{-\frac{|x-y|^2}{2t}} + \beta \Psi\left(\frac{|x-y| - \beta t}{\sqrt{t}}\right)$. -/
theorem qianZhengKernel1D_eq_gaussian_add_tail {t : ℝ} (ht : 0 < t) (β x y : ℝ) :
    qianZhengKernel1D β x t y =
      Real.exp (-(β ^ 2 / 2) * t + β * |x - y|) * (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-|x - y| ^ 2 / (2 * t)) +
      β * stdNormalTail ((|x - y| - β * t) / Real.sqrt t) := by
  let a : ℝ := |x - y| / Real.sqrt t
  let b : ℝ := β * Real.sqrt t
  have hshift_gauss : Integrable (fun z : ℝ ↦ Real.exp (-(z - b) ^ 2 / 2)) :=
    integrable_stdGaussian.comp_sub_right b
  have hshift_lin : Integrable (fun z : ℝ ↦ (z - b) * Real.exp (-(z - b) ^ 2 / 2)) :=
    integrable_id_mul_stdGaussian.comp_sub_right b
  have hsplit_fn : ∀ z : ℝ, z * Real.exp (-(z - b) ^ 2 / 2) =
      (z - b) * Real.exp (-(z - b) ^ 2 / 2) + b * Real.exp (-(z - b) ^ 2 / 2) :=
    fun z ↦ by ring
  have hint1 : (∫ z in Ioi a, (z - b) * Real.exp (-(z - b) ^ 2 / 2)) =
      Real.exp (-(a - b) ^ 2 / 2) := by
    have hderiv : ∀ z ∈ Ici a,
        HasDerivAt (fun w : ℝ ↦ -Real.exp (-(w - b) ^ 2 / 2))
          ((z - b) * Real.exp (-(z - b) ^ 2 / 2)) z := fun z _ ↦ by
      have hd1 : HasDerivAt (fun w : ℝ ↦ -(w - b) ^ 2 / 2) (-(z - b) * 1) z :=
        hasDerivAt_neg_sq_div_two ((hasDerivAt_id z).sub_const b)
      convert (hd1.exp).fun_neg using 1; ring
    have htend : Tendsto (fun w : ℝ ↦ -Real.exp (-(w - b) ^ 2 / 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun w : ℝ ↦ w ^ 0 * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) atTop (𝓝 0) :=
        tendsto_pow_mul_exp_neg_sq 0 (by norm_num)
      have h0' : Tendsto (fun w : ℝ ↦ Real.exp (-w ^ 2 / 2)) atTop (𝓝 0) :=
        h0.congr fun w ↦ by simp only [pow_zero, one_mul]; ring_nf
      have h1 := h0'.comp (Filter.tendsto_atTop_add_const_right atTop (-b) tendsto_id)
      simpa [sub_eq_add_neg] using h1.neg
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hshift_lin.integrableOn htend
  have hint2 : (∫ z in Ioi a, b * Real.exp (-(z - b) ^ 2 / 2)) =
      b * (Real.sqrt (2 * Real.pi) * stdNormalTail (a - b)) := by
    rw [integral_const_mul]
    have htr : (∫ z in Ioi a, Real.exp (-(z - b) ^ 2 / 2)) =
        ∫ w in Ioi (a - b), Real.exp (-w ^ 2 / 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_right_eq_self (fun w ↦ (Ioi (a - b)).indicator
          (fun z ↦ Real.exp (-z ^ 2 / 2)) w) b]
      congr 1 with z
      simp [Set.indicator_apply, sub_lt_iff_lt_add']
    rw [htr, stdNormalTail_eq_integral_Ioi,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [qianZhengKernel1D_def]
  change (Real.sqrt (2 * Real.pi * t))⁻¹ *
    ∫ z in Ioi a, z * Real.exp (-(z - b) ^ 2 / 2) = _
  simp_rw [hsplit_fn]
  rw [integral_add hshift_lin.integrableOn (hshift_gauss.const_mul b).integrableOn,
    hint1, hint2, mul_add]
  have hsqrt_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_prod : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have hab : a - b = (|x - y| - β * t) / Real.sqrt t := by
    simp only [a, b]; field_simp [hsqrt_t]; rw [Real.sq_sqrt ht.le]; ring
  have hexp_eq : -(a - b) ^ 2 / 2 =
      (-(β ^ 2 / 2) * t + β * |x - y|) + (-|x - y| ^ 2 / (2 * t)) := by
    rw [hab, div_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']; ring
  congr 1
  · rw [hexp_eq, Real.exp_add]; ring
  · rw [hab, hsqrt_prod]; simp only [b]; field_simp [hsqrt_2pi, hsqrt_t]

/-- **Strict monotonicity of $p^\beta(x, t, y)$ in $\beta$.** For every $t > 0$ and $x, y \in
\mathbb{R}$, $\beta \mapsto p^\beta(x, t, y)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_qianZhengKernel1D {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    StrictMono (fun β ↦ qianZhengKernel1D β x t y) := by
  have hsqrt_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_prod : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have hfn : (fun β : ℝ ↦ qianZhengKernel1D β x t y) = fun β ↦
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-((|x - y| - β * t) / Real.sqrt t) ^ 2 / 2) +
      β * stdNormalTail ((|x - y| - β * t) / Real.sqrt t) := by
    ext β
    rw [qianZhengKernel1D_eq_gaussian_add_tail ht, mul_comm (Real.exp _) _, mul_assoc,
      ← Real.exp_add]
    congr 2; congr 1
    rw [div_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']; ring
  rw [hfn]
  refine strictMono_of_hasDerivAt_pos (f' := fun β ↦
      stdNormalTail ((|x - y| - β * t) / Real.sqrt t) +
      (|x - y| / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-((|x - y| - β * t) / Real.sqrt t) ^ 2 / 2)) (fun β ↦ ?_) (fun β ↦ ?_)
  · let u : ℝ → ℝ := fun β ↦ (|x - y| - β * t) / Real.sqrt t
    have hu : HasDerivAt u (-Real.sqrt t) β := by
      have h1 : HasDerivAt (fun r : ℝ ↦ |x - y| - r * t) (-t) β := by
        simpa using ((hasDerivAt_id β).mul_const t).const_sub |x - y|
      convert h1.div_const (Real.sqrt t) using 1
      field_simp [hsqrt_t]; rw [Real.sq_sqrt ht.le]
    have hd1 : HasDerivAt (fun r ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-u r ^ 2 / 2))
        ((Real.sqrt (2 * Real.pi * t))⁻¹ *
          (Real.exp (-u β ^ 2 / 2) * (-u β * (-Real.sqrt t)))) β :=
      ((hasDerivAt_neg_sq_div_two hu).exp).const_mul _
    have hd2 : HasDerivAt (fun r ↦ r * stdNormalTail (u r))
        (1 * stdNormalTail (u β) +
          β * (-((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u β ^ 2 / 2)) * (-Real.sqrt t))) β :=
      (hasDerivAt_id β).mul ((hasDerivAt_stdNormalTail (u β)).comp β hu)
    convert hd1.add hd2 using 1
    have hu_val : -u β * (-Real.sqrt t) = |x - y| - β * t := by
      simp only [u]; field_simp [hsqrt_t]
    rw [hu_val, hsqrt_prod]; simp only [u]
    generalize (|x - y| - β * t) / Real.sqrt t = v
    field_simp [hsqrt_2pi, hsqrt_t]; ring_nf; rw [Real.sq_sqrt ht.le]; ring
  · have h1 := stdNormalTail_pos ((|x - y| - β * t) / Real.sqrt t)
    have h2 : 0 ≤ (|x - y| / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-((|x - y| - β * t) / Real.sqrt t) ^ 2 / 2) := by positivity
    linarith

/-- Rescaled 1D Qian–Zheng kernel
$f_\pm(\sigma, \xi, \delta, x) = \sigma p^{\pm\sigma}(\sigma\xi, \delta, \sigma x)$. -/
def rescaledKernel1D (sign σ ξ δ x : ℝ) : ℝ :=
  σ * qianZhengKernel1D (sign * σ) (σ * ξ) δ (σ * x)
lemma rescaledKernel1D_def (sign σ ξ δ x : ℝ) :
    rescaledKernel1D sign σ ξ δ x = σ * qianZhengKernel1D (sign * σ) (σ * ξ) δ (σ * x) := rfl
@[simp, grind =] lemma rescaledKernel1D_apply (sign σ ξ δ x : ℝ) :
    rescaledKernel1D sign σ ξ δ x = σ * qianZhengKernel1D (sign * σ) (σ * ξ) δ (σ * x) := rfl

/-- **Exact closed form of $f_\pm(\sigma, \xi, \delta, x)$ (repairing line 467).** For
$\mathrm{sign}^2 = 1$ ($\mathrm{sign} = \pm 1$), $\sigma > 0$, and $\delta > 0$,
$f_\pm(\sigma, \xi, \delta, x) = e^{-\frac{\sigma^2}{2}\delta \pm \sigma^2|x - \xi|}
\frac{1}{\sqrt{2\pi\delta\sigma^{-2}}} e^{-\frac{|x - \xi|^2}{2\delta\sigma^{-2}}} \pm
\sigma^2 \Psi\left(\frac{|x - \xi| \mp \delta}{\sqrt{\delta\sigma^{-2}}}\right)$. -/
theorem rescaledKernel1D_eq {sign σ ξ δ x : ℝ} (hsign : sign ^ 2 = 1) (hσ : 0 < σ) (hδ : 0 < δ) :
    rescaledKernel1D sign σ ξ δ x =
      Real.exp (-(σ ^ 2 / 2) * δ + sign * σ ^ 2 * |x - ξ|) *
        (Real.sqrt (2 * Real.pi * (δ * σ⁻¹ ^ 2)))⁻¹ *
        Real.exp (-|x - ξ| ^ 2 / (2 * (δ * σ⁻¹ ^ 2))) +
      (sign * σ ^ 2) * stdNormalTail ((|x - ξ| - sign * δ) / Real.sqrt (δ * σ⁻¹ ^ 2)) := by
  rw [rescaledKernel1D_def, qianZhengKernel1D_eq_gaussian_add_tail hδ]
  have habs : |σ * ξ - σ * x| = σ * |x - ξ| := by
    rw [← mul_sub, abs_mul, abs_of_pos hσ, abs_sub_comm]
  have hsqrt1 : Real.sqrt (2 * Real.pi * (δ * σ⁻¹ ^ 2)) =
      Real.sqrt (2 * Real.pi * δ) * σ⁻¹ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
  have hsqrt2 : Real.sqrt (δ * σ⁻¹ ^ 2) = Real.sqrt δ * σ⁻¹ := by
    rw [Real.sqrt_mul hδ.le, Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
  rw [habs, hsqrt1, hsqrt2, mul_add]
  congr 1
  · have he1 : -((sign * σ) ^ 2 / 2) * δ + sign * σ * (σ * |x - ξ|) =
        -(σ ^ 2 / 2) * δ + sign * σ ^ 2 * |x - ξ| := by
      rw [mul_pow, hsign, one_mul]; ring
    have he2 : -(σ * |x - ξ|) ^ 2 / (2 * δ) = -|x - ξ| ^ 2 / (2 * (δ * σ⁻¹ ^ 2)) := by
      field_simp [hσ.ne', hδ.ne']
    rw [he1, he2]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * δ)).ne']
  · have harg : (σ * |x - ξ| - sign * σ * δ) / Real.sqrt δ =
        (|x - ξ| - sign * δ) / (Real.sqrt δ * σ⁻¹) := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hδ).ne']
    rw [harg]; ring

/-- **Ordering of $f_-$ and $f_+$ (repairing swapped signs on line 461).** For all $\sigma > 0$,
$\delta > 0$, and $\xi, x \in \mathbb{R}$, $f_-(\sigma, \xi, \delta, x) <
f_+(\sigma, \xi, \delta, x)$. -/
theorem rescaledKernel1D_neg_lt_pos {σ ξ δ x : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    rescaledKernel1D (-1) σ ξ δ x < rescaledKernel1D 1 σ ξ δ x := by
  rw [rescaledKernel1D_def, rescaledKernel1D_def]
  exact mul_lt_mul_of_pos_left
    (strictMono_qianZhengKernel1D hδ (σ * ξ) (σ * x) (by linarith)) hσ

/-- **Counterexample to the swapped kernel ordering on line 461.** At $\sigma = 1$, $\delta = 1$,
$\xi = 0$, and $x = 0$, one has $\neg (f_+(1, 0, 1, 0) \le f_-(1, 0, 1, 0))$, refuting the paper's
inequality $p^\sigma \le \Gamma \le p^{-\sigma}$ on line 461. -/
theorem rescaledKernel1D_refutes_swapped_order :
    ¬ (rescaledKernel1D 1 1 0 1 0 ≤ rescaledKernel1D (-1) 1 0 1 0) :=
  not_le.mpr (rescaledKernel1D_neg_lt_pos zero_lt_one zero_lt_one)

/-- **Counterexample to the linear $\pm\sigma$ tail prefactor on line 467.** At $\sigma = 2$,
$\delta = 1$, $\xi = 0$, and $x = 0$, $f_+(2, 0, 1, 0)$ does not equal the Gaussian density term
plus $2\Psi(-2)$ (since the true tail prefactor is $\sigma^2 = 4 \neq 2$ and $\Psi(-2) > 0$),
refuting line 467's $\pm\sigma\Psi$ prefactor. -/
theorem rescaledKernel1D_refutes_linear_sigma_prefactor :
    rescaledKernel1D 1 2 0 1 0 ≠
      Real.exp (-(2 ^ 2 / 2) * 1 + 1 * 2 ^ 2 * |(0 : ℝ) - 0|) *
        (Real.sqrt (2 * Real.pi * (1 * (2 : ℝ)⁻¹ ^ 2)))⁻¹ *
        Real.exp (-|(0 : ℝ) - 0| ^ 2 / (2 * (1 * (2 : ℝ)⁻¹ ^ 2))) +
      2 * stdNormalTail ((|(0 : ℝ) - 0| - 1 * 1) / Real.sqrt (1 * (2 : ℝ)⁻¹ ^ 2)) := by
  rw [rescaledKernel1D_eq (by norm_num) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)]
  have hpos := stdNormalTail_pos ((|(0 : ℝ) - 0| - 1 * 1) / Real.sqrt (1 * (2 : ℝ)⁻¹ ^ 2))
  intro h
  linarith

/-- **Gaussian exponent square-completion identity.** When $\mathrm{sign}^2 = 1$,
$-\frac{\sigma^2}{2}\delta + \mathrm{sign}\,\sigma^2 |x - \xi| -
\frac{|x - \xi|^2}{2\delta\sigma^{-2}} = -\frac{\sigma^2(|x - \xi| - \mathrm{sign}\,\delta)^2}
{2\delta}$. -/
theorem rescaledKernel1D_gaussian_exponent {sign σ ξ δ x : ℝ} (hsign : sign ^ 2 = 1)
    (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    -(σ ^ 2 / 2) * δ + sign * σ ^ 2 * |x - ξ| - |x - ξ| ^ 2 / (2 * (δ * σ⁻¹ ^ 2)) =
      -(σ ^ 2 * (|x - ξ| - sign * δ) ^ 2) / (2 * δ) := by
  have h1 : |x - ξ| ^ 2 / (2 * (δ * σ⁻¹ ^ 2)) = σ ^ 2 * |x - ξ| ^ 2 / (2 * δ) := by
    field_simp [hσ, hδ]
  rw [h1]
  have hnum : -(σ ^ 2 * (|x - ξ| - sign * δ) ^ 2) =
      -(σ ^ 2 * |x - ξ| ^ 2 - 2 * sign * σ ^ 2 * |x - ξ| * δ + σ ^ 2 * δ ^ 2 * sign ^ 2) := by
    ring
  rw [hnum, hsign, mul_one]; field_simp [hδ]; ring

private lemma rescaledKernel1D_eq_centered {sign σ ξ δ x : ℝ} (hsign : sign ^ 2 = 1)
    (hσ : 0 < σ) (hδ : 0 < δ) :
    rescaledKernel1D sign σ ξ δ x =
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - sign * δ) ^ 2) / (2 * δ)) +
      (sign * σ ^ 2) * stdNormalTail (σ * (|x - ξ| - sign * δ) / Real.sqrt δ) := by
  rw [rescaledKernel1D_eq hsign hσ hδ]
  have hsqrt1 : (Real.sqrt (2 * Real.pi * (δ * σ⁻¹ ^ 2)))⁻¹ =
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hσ.le),
      mul_inv, inv_inv]
  have hsqrt2 : (|x - ξ| - sign * δ) / Real.sqrt (δ * σ⁻¹ ^ 2) =
      σ * (|x - ξ| - sign * δ) / Real.sqrt δ := by
    rw [Real.sqrt_mul hδ.le, Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hδ).ne']
  rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add, neg_div, ← sub_eq_add_neg,
    rescaledKernel1D_gaussian_exponent hsign hσ.ne' hδ.ne', hsqrt1, hsqrt2]

private lemma tendsto_sq_mul_stdNormalTail_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ σ ^ 2 * stdNormalTail (a * σ)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun σ : ℝ ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ * a⁻¹) * (σ ^ 1 * Real.exp (-(a ^ 2 / 2) * σ ^ 2)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_mul_exp_neg_sq 1 (by positivity : 0 < a ^ 2 / 2)).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * a⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun σ ↦ mul_nonneg (sq_nonneg σ) (stdNormalTail_pos _).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hm := stdNormalTail_le_mills (mul_pos ha hσ)
  calc σ ^ 2 * stdNormalTail (a * σ)
      ≤ σ ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (a * σ)⁻¹ * Real.exp (-(a * σ) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg σ)
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * a⁻¹) * (σ ^ 1 * Real.exp (-(a ^ 2 / 2) * σ ^ 2)) := by
        field_simp [ha.ne', hσ.ne']

/-- **Large-$\sigma$ vanishing of $f_-(\sigma, \xi, \delta, x)$.** For every $\delta > 0$ and
$\xi, x \in \mathbb{R}$, $f_-(\sigma, \xi, \delta, x) \to 0$ as $\sigma \to +\infty$. -/
theorem tendsto_rescaledKernel1D_neg_zero {δ : ℝ} (hδ : 0 < δ) (ξ x : ℝ) :
    Tendsto (fun σ ↦ rescaledKernel1D (-1) σ ξ δ x) atTop (𝓝 0) := by
  have hev : (fun σ ↦ rescaledKernel1D (-1) σ ξ δ x) =ᶠ[atTop] fun σ ↦
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| + δ) ^ 2) / (2 * δ)) -
      σ ^ 2 * stdNormalTail (((|x - ξ| + δ) / Real.sqrt δ) * σ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [rescaledKernel1D_eq_centered (by norm_num) hσ hδ]; ring_nf
  rw [tendsto_congr' hev]
  have hc : 0 < |x - ξ| + δ := by linarith [abs_nonneg (x - ξ)]
  have h1 : Tendsto (fun σ : ℝ ↦ (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
      Real.exp (-(σ ^ 2 * (|x - ξ| + δ) ^ 2) / (2 * δ))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_sq 1
      (by positivity : 0 < (|x - ξ| + δ) ^ 2 / (2 * δ))).const_mul
      (Real.sqrt (2 * Real.pi * δ))⁻¹
    simpa [mul_zero] using h0.congr fun σ ↦ by simp only [pow_one]; ring_nf
  have h2 := tendsto_sq_mul_stdNormalTail_pos
    (div_pos hc (Real.sqrt_pos.mpr hδ))
  simpa using h1.sub h2

/-- **Large-$\sigma$ tail vanishing of $f_+(\sigma, \xi, \delta, x)$ outside $|x - \xi| > \delta$.**
For $\delta > 0$ and $|x - \xi| > \delta$, subtracting the Gaussian density from
$f_+(\sigma, \xi, \delta, x)$ converges to $0$ as $\sigma \to +\infty$. -/
theorem tendsto_rescaledKernel1D_pos_sub_gaussian_gt {δ ξ x : ℝ}
    (hδ : 0 < δ) (hgt : δ < |x - ξ|) :
    Tendsto (fun σ ↦ rescaledKernel1D 1 σ ξ δ x -
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - δ) ^ 2) / (2 * δ))) atTop (𝓝 0) := by
  have hev : (fun σ ↦ rescaledKernel1D 1 σ ξ δ x -
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - δ) ^ 2) / (2 * δ))) =ᶠ[atTop]
      fun σ ↦ σ ^ 2 * stdNormalTail (((|x - ξ| - δ) / Real.sqrt δ) * σ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [rescaledKernel1D_eq_centered (by norm_num) hσ hδ]; ring_nf
  rw [tendsto_congr' hev]
  exact tendsto_sq_mul_stdNormalTail_pos
    (div_pos (sub_pos.mpr hgt) (Real.sqrt_pos.mpr hδ))

/-- **Large-$\sigma$ step-function asymptotics of $f_+(\sigma, \xi, \delta, x)$ inside
$|x - \xi| < \delta$ (repairing the power $\sigma^2$).** For $\delta > 0$ and $|x - \xi| < \delta$,
$f_+(\sigma, \xi, \delta, x) - G_+(\sigma, \xi, \delta, x) - \sigma^2 \to 0$ as
$\sigma \to +\infty$. -/
theorem tendsto_rescaledKernel1D_pos_sub_gaussian_lt {δ ξ x : ℝ}
    (hδ : 0 < δ) (hlt : |x - ξ| < δ) :
    Tendsto (fun σ ↦ rescaledKernel1D 1 σ ξ δ x -
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - δ) ^ 2) / (2 * δ)) - σ ^ 2) atTop (𝓝 0) := by
  have ha : 0 < (δ - |x - ξ|) / Real.sqrt δ :=
    div_pos (sub_pos.mpr hlt) (Real.sqrt_pos.mpr hδ)
  have hev : (fun σ ↦ rescaledKernel1D 1 σ ξ δ x -
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - δ) ^ 2) / (2 * δ)) - σ ^ 2) =ᶠ[atTop]
      fun σ ↦ -(σ ^ 2 * stdNormalTail (((δ - |x - ξ|) / Real.sqrt δ) * σ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [rescaledKernel1D_eq_centered (by norm_num) hσ hδ]
    simp only [one_mul]
    have hneg_arg : σ * (|x - ξ| - δ) / Real.sqrt δ =
        -(((δ - |x - ξ|) / Real.sqrt δ) * σ) := by ring
    rw [hneg_arg, stdNormalTail_neg_eq]; ring
  rw [tendsto_congr' hev]
  simpa using (tendsto_sq_mul_stdNormalTail_pos ha).neg

/-- **Boundary value of $f_+(\sigma, \xi, \delta, x)$ on $|x - \xi| = \delta$ (repairing the
power $\sigma^2$).** For $\sigma > 0$, $\delta > 0$, and $|x - \xi| = \delta$, the tail term
equals $\frac{1}{2}\sigma^2$. -/
theorem rescaledKernel1D_pos_tail_eq_half {σ ξ δ x : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (heq : |x - ξ| = δ) :
    rescaledKernel1D 1 σ ξ δ x -
      (Real.sqrt (2 * Real.pi * δ))⁻¹ * σ *
        Real.exp (-(σ ^ 2 * (|x - ξ| - δ) ^ 2) / (2 * δ)) =
      (1 / 2 : ℝ) * σ ^ 2 := by
  rw [rescaledKernel1D_eq_centered (by norm_num) hσ hδ, heq]
  simp only [one_mul, sub_self, mul_zero, zero_div, stdNormalTail_zero]; ring

end QianZhengKernel

/-! ### 4. Constant-strain vorticity flow and scale-invariant breakdown/creation time -/

section ConstantStrainAndTimeScale

/-- Matrix-exponential vorticity flow
$\bm{\theta}(\bm{x}, t) = e^{(t - \tau)\bm{\varGamma}} \int_{\mathbb{R}^3}
\Gamma(\tau, \bm{\xi}, t, \bm{x}) \bm{\theta}_0(\bm{\xi})\,d\bm{\xi}$
for a constant rate-of-strain matrix $\bm{\varGamma}$ and scalar fundamental solution $K$. -/
def constStrainVorticityFlow (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (K : ℝ → Vec3 → ℝ → Vec3 → ℝ) (θ₀ : Vec3 → Vec3) (τ : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  matVec3 (NormedSpace.exp ((t - τ) • Γ)) (∫ ξ : Vec3, K τ ξ t x • θ₀ ξ)
lemma constStrainVorticityFlow_def (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (K : ℝ → Vec3 → ℝ → Vec3 → ℝ) (θ₀ : Vec3 → Vec3) (τ : ℝ) (x : Vec3) (t : ℝ) :
    constStrainVorticityFlow Γ K θ₀ τ x t =
      matVec3 (NormedSpace.exp ((t - τ) • Γ)) (∫ ξ : Vec3, K τ ξ t x • θ₀ ξ) := rfl
@[simp, grind =] lemma constStrainVorticityFlow_apply (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (K : ℝ → Vec3 → ℝ → Vec3 → ℝ) (θ₀ : Vec3 → Vec3) (τ : ℝ) (x : Vec3) (t : ℝ) :
    constStrainVorticityFlow Γ K θ₀ τ x t =
      matVec3 (NormedSpace.exp ((t - τ) • Γ)) (∫ ξ : Vec3, K τ ξ t x • θ₀ ξ) := rfl

/-- **Matrix-exponential conjugation for constant-strain vorticity transport.** Whenever the
integrated transport semigroup $w(x, t) = \int K(\tau, \xi, t, x)\,\theta_0(\xi)\,d\xi$ is
smooth and solves $(\partial_t + \varphi \cdot \nabla - \nu_0 \Delta) w = 0$, the conjugated
field $\bm{\theta}(\bm{x}, t) = e^{(t - \tau)\bm{\varGamma}} w(\bm{x}, t)$ solves the
linearized vorticity equation $(\partial_t + \bm{\varphi} \cdot \nabla - \nu_0 \Delta)\bm{\theta}
= \bm{\varGamma}\bm{\theta}$. -/
theorem constStrainVorticityFlow_pde (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (K : ℝ → Vec3 → ℝ → Vec3 → ℝ) (θ₀ : Vec3 → Vec3) (φ : Vec3 → ℝ → Vec3)
    (ν₀ τ : ℝ) {x : Vec3} {t : ℝ}
    (hw_space : ContDiff ℝ 2 (fun y ↦ ∫ ξ : Vec3, K τ ξ t y • θ₀ ξ))
    (hw_time : DifferentiableAt ℝ (fun s ↦ ∫ ξ : Vec3, K τ ξ s x • θ₀ ξ) t)
    (hw_pde : deriv (fun s ↦ ∫ ξ : Vec3, K τ ξ s x • θ₀ ξ) t +
      spatialConvection (fun y ↦ φ y t) (fun y ↦ ∫ ξ : Vec3, K τ ξ t y • θ₀ ξ) x -
      ν₀ • Δ (fun y ↦ ∫ ξ : Vec3, K τ ξ t y • θ₀ ξ) x = 0) :
    let θ := constStrainVorticityFlow Γ K θ₀ τ
    deriv (fun s ↦ θ x s) t +
      spatialConvection (fun y ↦ φ y t) (fun y ↦ θ y t) x -
      ν₀ • Δ (fun y ↦ θ y t) x =
      matVec3 Γ (θ x t) := by
  intro θ
  let w : Vec3 → ℝ → Vec3 := fun y s ↦ ∫ ξ : Vec3, K τ ξ s y • θ₀ ξ
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ NormedSpace.exp ((s - τ) • Γ)
  have hE_entry : ∀ i j : Fin 3, HasDerivAt (fun s ↦ E s i j) ((Γ * E t) i j) t := by
    intro i j
    let proj_ij : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h1 := proj_ij.hasFDerivAt.comp_hasDerivAt (t - τ) (hasDerivAt_exp_smul_const' Γ (t - τ))
    convert h1.comp t ((hasDerivAt_id t).sub_const τ) using 1
    · rfl
    · exact (mul_one _).symm
  have hdt_θ : deriv (fun s ↦ θ x s) t =
      matVec3 Γ (θ x t) + matVec3 (E t) (deriv (fun s ↦ w x s) t) := by
    have hcomp : ∀ i : Fin 3, HasDerivAt (fun s ↦ θ x s i)
        (matVec3 Γ (θ x t) i + matVec3 (E t) (deriv (fun s ↦ w x s) t) i) t := by
      intro i
      have hfn : (fun s ↦ θ x s i) = fun s ↦ ∑ j : Fin 3, E s i j * w x s j :=
        funext fun s ↦ matVec3_apply (E s) (w x s) i
      have hw_j : ∀ j : Fin 3, HasDerivAt (fun s ↦ w x s j) (deriv (fun s ↦ w x s) t j) t :=
        fun j ↦ ((proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw_time.hasDerivAt)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hE_entry i j).mul (hw_j j)
      rw [hfn]
      convert hsum using 1
      simp only [matVec3_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [θ, constStrainVorticityFlow_def, matVec3_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hvec := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hcomp i).smul_const (single i (1 : ℝ))
    have hlhs : (fun s ↦ ∑ i : Fin 3, θ x s i • single i (1 : ℝ)) = fun s ↦ θ x s := by
      ext s k; simp [Pi.single_apply]
    have hrhs : (∑ i : Fin 3, (matVec3 Γ (θ x t) i +
        matVec3 (E t) (deriv (fun s ↦ w x s) t) i) • single i (1 : ℝ)) =
        matVec3 Γ (θ x t) + matVec3 (E t) (deriv (fun s ↦ w x s) t) := by
      ext k; simp [Pi.single_apply]
    rw [hlhs, hrhs] at hvec; exact hvec.deriv
  have hconv_θ : spatialConvection (fun y ↦ φ y t) (fun y ↦ θ y t) x =
      matVec3 (E t) (spatialConvection (fun y ↦ φ y t) (fun y ↦ w y t) x) := by
    have hw_diff : Differentiable ℝ (fun y ↦ w y t) := hw_space.differentiable (by norm_num)
    ext i
    rw [spatialConvection_coord_sum, matVec3_apply]
    simp_rw [spatialConvection_coord_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfn_i : (fun y ↦ θ y t i) = fun y ↦ ∑ j : Fin 3, E t i j * w y t j :=
      funext fun y ↦ matVec3_apply (E t) (w y t) i
    have hw_d : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ w y t j) x :=
      fun j ↦ (proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp x (hw_diff x)
    have hhd : HasFDerivAt (fun y ↦ θ y t i)
        (∑ j : Fin 3, E t i j • fderiv ℝ (fun y ↦ w y t j) x) x := by
      rw [hfn_i]; exact HasFDerivAt.fun_sum fun j _ ↦ (hw_d j).hasFDerivAt.const_mul (E t i j)
    rw [hhd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlap_θ : Δ (fun y ↦ θ y t) x = matVec3 (E t) (Δ (fun y ↦ w y t) x) := by
    have hθ_cd : ContDiff ℝ 2 (fun y ↦ θ y t) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ ?_)
      have hfn_i : (fun y ↦ θ y t i) = fun y ↦ ∑ j : Fin 3, E t i j * w y t j :=
        funext fun y ↦ matVec3_apply (E t) (w y t) i
      change ContDiff ℝ 2 (fun y ↦ θ y t i)
      rw [hfn_i]
      exact ContDiff.sum fun j _ ↦
        contDiff_const.mul ((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hw_space)
    ext i
    have hθ_i : ContDiffAt ℝ 2 (fun y ↦ θ y t i) x :=
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hθ_cd).contDiffAt
    have hlap_w : ∀ j : Fin 3, Δ (fun y ↦ w y t) x j =
        ∑ k : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ w y t j) z (single k 1)) x (single k 1) :=
      fun j ↦ (laplacian_vec_coord hw_space j).trans (laplacian_eq_sum_fderiv_single
        (((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hw_space).contDiffAt))
    rw [laplacian_vec_coord hθ_cd i, laplacian_eq_sum_fderiv_single hθ_i, matVec3_apply]
    simp_rw [hlap_w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1st : (fun y ↦ fderiv ℝ (fun z ↦ θ z t i) y (single k 1)) =
        fun y ↦ ∑ j : Fin 3, E t i j * fderiv ℝ (fun z ↦ w z t j) y (single k 1) := by
      ext y
      have hfn_i : (fun z ↦ θ z t i) = fun z ↦ ∑ j : Fin 3, E t i j * w z t j :=
        funext fun z ↦ matVec3_apply (E t) (w z t) i
      have hw_d : ∀ j : Fin 3, DifferentiableAt ℝ (fun z ↦ w z t j) y :=
        fun j ↦ (proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp y
          ((hw_space.differentiable (by norm_num)) y)
      have hhd : HasFDerivAt (fun z ↦ θ z t i)
          (∑ j : Fin 3, E t i j • fderiv ℝ (fun z ↦ w z t j) y) y := by
        rw [hfn_i]; exact HasFDerivAt.fun_sum fun j _ ↦ (hw_d j).hasFDerivAt.const_mul (E t i j)
      rw [hhd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hD_d : ∀ j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z t j) y (single k 1)) x := fun j ↦
      ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hw_space).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
    have hhd2 : HasFDerivAt
        (fun y ↦ ∑ j : Fin 3, E t i j * fderiv ℝ (fun z ↦ w z t j) y (single k 1))
        (∑ j : Fin 3, E t i j • fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z t j) y (single k 1)) x)
        x :=
      HasFDerivAt.fun_sum fun j _ ↦ (hD_d j).hasFDerivAt.const_mul (E t i j)
    rw [h1st, hhd2.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  ext i
  have hpi : ∀ j : Fin 3, (deriv (fun s ↦ w x s) t) j +
      (spatialConvection (fun y ↦ φ y t) (fun y ↦ w y t) x) j -
      ν₀ * (Δ (fun y ↦ w y t) x) j = 0 := fun j ↦ congr_arg (fun v : Vec3 ↦ v j) hw_pde
  rw [hdt_θ, hconv_θ, hlap_θ]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, matVec3_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc Γ i j * (θ x t) j + E t i j * (deriv (fun s ↦ w x s) t) j +
        E t i j * (spatialConvection (fun y ↦ φ y t) (fun y ↦ w y t) x) j -
        ν₀ * (E t i j * (Δ (fun y ↦ w y t) x) j)
      = Γ i j * (θ x t) j + E t i j * ((deriv (fun s ↦ w x s) t) j +
          (spatialConvection (fun y ↦ φ y t) (fun y ↦ w y t) x) j -
          ν₀ * (Δ (fun y ↦ w y t) x) j) := by ring
    _ = Γ i j * (θ x t) j := by rw [hpi j, mul_zero, add_zero]

private lemma integral_constVelFundamentalSol_left {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (y : Vec3) :
    ∫ ξ : Vec3, constVelFundamentalSol 1 σ ξ δ y = 1 := by
  have heq : (fun ξ : Vec3 ↦ constVelFundamentalSol 1 σ ξ δ y) =
      fun ξ : Vec3 ↦ constVelFundamentalSol (-1) σ y δ ξ := by
    ext ξ; simp only [constVelFundamentalSol_def]
    have hv : σ • (y - ξ) - (1 * σ * δ) • driftOneVec =
        -(σ • (ξ - y) - (-1 * σ * δ) • driftOneVec) := by module
    rw [hv, norm_neg]
  rw [heq, integral_constVelFundamentalSol_eq_one hσ hδ y]

/-- **Intended-domain witness for `constStrainVorticityFlow_pde`.** For the constant-velocity
solution $\bm{\varphi} = (1, 1, 1)$ with fundamental solution $\Gamma_+$, uniform initial
vorticity $\theta_0(\xi) = v_0$ integrates to $w(x, t) = v_0$ for all $t > \tau$, giving the
exact exponential vortex-stretching flow $\bm{\theta}(\bm{x}, t) = e^{(t - \tau)\bm{\varGamma}}
v_0$. -/
theorem constStrainVorticityFlow_const_vel_witness (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    {σ τ t : ℝ} (hσ : 0 < σ) (hτ : τ < t) (v₀ x : Vec3) :
    let K := fun s ξ r y ↦ constVelFundamentalSol 1 σ ξ (r - s) y
    constStrainVorticityFlow Γ K (fun _ ↦ v₀) τ x t =
      matVec3 (NormedSpace.exp ((t - τ) • Γ)) v₀ ∧
    deriv (fun s ↦ constStrainVorticityFlow Γ K (fun _ ↦ v₀) τ x s) t +
      spatialConvection (fun _ ↦ driftOneVec)
        (fun y ↦ constStrainVorticityFlow Γ K (fun _ ↦ v₀) τ y t) x -
      (2 * σ ^ 2)⁻¹ • Δ (fun y ↦ constStrainVorticityFlow Γ K (fun _ ↦ v₀) τ y t) x =
      matVec3 Γ (constStrainVorticityFlow Γ K (fun _ ↦ v₀) τ x t) := by
  intro K
  have hunit : ∀ (y : Vec3) {s : ℝ}, τ < s →
      (∫ ξ : Vec3, K τ ξ s y • v₀) = v₀ := fun y s hs ↦ by
    rw [integral_smul_const, integral_constVelFundamentalSol_left hσ (sub_pos.mpr hs) y, one_smul]
  refine ⟨by rw [constStrainVorticityFlow_def, hunit x hτ], ?_⟩
  have hev_t : (fun s ↦ ∫ ξ : Vec3, K τ ξ s x • v₀) =ᶠ[𝓝 t] fun _ ↦ v₀ :=
    (eventually_gt_nhds hτ).mono fun s hs ↦ hunit x hs
  have hfn_y : (fun y ↦ ∫ ξ : Vec3, K τ ξ t y • v₀) = fun _ ↦ v₀ :=
    funext fun y ↦ hunit y hτ
  refine constStrainVorticityFlow_pde Γ K (fun _ ↦ v₀) (fun _ _ ↦ driftOneVec)
    (2 * σ ^ 2)⁻¹ τ ?_ ?_ ?_
  · rw [hfn_y]; exact contDiff_const
  · exact (differentiableAt_const v₀).congr_of_eventuallyEq hev_t
  · rw [hev_t.deriv_eq, deriv_const, zero_add, hfn_y]
    have hconv0 : spatialConvection (fun _ ↦ driftOneVec) (fun _ ↦ v₀) x = 0 := by
      ext i; rw [spatialConvection_coord_sum]; simp
    have hlap0 : Δ (fun _ : Vec3 ↦ v₀) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]; simp
    rw [hconv0, hlap0, smul_zero, sub_self]

/-- **First-order Taylor linearization bound for $e^{\delta\bm{\varGamma}} \approx \bm{I} +
\delta\bm{\varGamma}$ (line 503).** For every $3 \times 3$ matrix $\bm{\varGamma}$ and $\delta
\in \mathbb{R}$,
$\|e^{\delta\bm{\varGamma}} - (\bm{I} + \delta\bm{\varGamma})\| \le
\frac{1}{2}(|\delta|\,\|\bm{\varGamma}\|)^2 e^{|\delta|\,\|\bm{\varGamma}\|}$. -/
theorem norm_exp_smul_sub_one_add_le (Γ : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    ‖NormedSpace.exp (δ • Γ) - (1 + δ • Γ)‖ ≤
      (1 / 2 : ℝ) * (|δ| * ‖Γ‖) ^ 2 * Real.exp (|δ| * ‖Γ‖) := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := δ • Γ
  let f : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n ↦ ((Nat.factorial n : ℝ))⁻¹ • X ^ n
  have hexp : HasSum f (NormedSpace.exp X) := NormedSpace.exp_series_hasSum_exp' X
  have htail : HasSum (fun n ↦ f (n + 2)) (NormedSpace.exp X - (1 + X)) := by
    rw [hasSum_nat_add_iff 2]
    convert hexp using 1
    simp [Finset.sum_range_succ, f]
  have hnorm_X : ‖X‖ = |δ| * ‖Γ‖ := by simp [X, norm_smul]
  have hterm_le : ∀ n : ℕ,
      ‖f (n + 2)‖ ≤ ((1 / 2 : ℝ) * ‖X‖ ^ 2) * (((Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ n) := by
    intro n
    have hfac : (2 : ℝ) * (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by
      have hnat : 2 * Nat.factorial n ≤ Nat.factorial (n + 2) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      exact_mod_cast hnat
    have hinv : ((Nat.factorial (n + 2) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * (Nat.factorial n : ℝ)⁻¹ := by
      rw [one_div, ← mul_inv]; exact inv_anti₀ (by positivity) hfac
    calc ‖f (n + 2)‖ = ‖((Nat.factorial (n + 2) : ℝ))⁻¹ • X ^ (n + 2)‖ := rfl
      _ ≤ ((Nat.factorial (n + 2) : ℝ))⁻¹ * ‖X ^ (n + 2)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((Nat.factorial (n + 2) : ℝ))⁻¹ * ‖X‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' X (by omega)) (by positivity)
      _ ≤ ((1 / 2 : ℝ) * (Nat.factorial n : ℝ)⁻¹) * (‖X‖ ^ 2 * ‖X‖ ^ n) := by
          rw [pow_add, mul_comm (‖X‖ ^ n) (‖X‖ ^ 2)]
          exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ((1 / 2 : ℝ) * ‖X‖ ^ 2) * (((Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ n) := by ring
  have hsum_real : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ n) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  have hsum_tail_norm : Summable (fun n : ℕ ↦ ‖f (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum_real.summable.mul_left _)
  calc ‖NormedSpace.exp (δ • Γ) - (1 + δ • Γ)‖ = ‖∑' n : ℕ, f (n + 2)‖ := by rw [← htail.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n + 2)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) * ‖X‖ ^ 2) * (((Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ n) :=
        hsum_tail_norm.tsum_le_tsum hterm_le (hsum_real.summable.mul_left _)
    _ = ((1 / 2 : ℝ) * ‖X‖ ^ 2) * ∑' n : ℕ, ((Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ n := tsum_mul_left
    _ = (1 / 2 : ℝ) * (|δ| * ‖Γ‖) ^ 2 * Real.exp (|δ| * ‖Γ‖) := by rw [hsum_real.tsum_eq, hnorm_X]

/-- Dimensionless characteristic vorticity breakdown/creation time scale
$\delta_* = 2 / \mathrm{Re}$. -/
def breakdownDimlessTime (U L ν : ℝ) : ℝ := 2 / reynoldsNumber U L ν
lemma breakdownDimlessTime_def (U L ν : ℝ) :
    breakdownDimlessTime U L ν = 2 / reynoldsNumber U L ν := rfl
@[simp, grind =] lemma breakdownDimlessTime_apply (U L ν : ℝ) :
    breakdownDimlessTime U L ν = 2 / reynoldsNumber U L ν := rfl

/-- Physical characteristic vorticity breakdown/creation time scale
$\kappa \delta_* = (L / U)(2 / \mathrm{Re})$. -/
def breakdownPhysicalTime (U L ν : ℝ) : ℝ := charTimeScale L U * breakdownDimlessTime U L ν
lemma breakdownPhysicalTime_def (U L ν : ℝ) :
    breakdownPhysicalTime U L ν = charTimeScale L U * breakdownDimlessTime U L ν := rfl
@[simp, grind =] lemma breakdownPhysicalTime_apply (U L ν : ℝ) :
    breakdownPhysicalTime U L ν = charTimeScale L U * breakdownDimlessTime U L ν := rfl

/-- **Scale invariance of the physical vorticity breakdown/creation time (lines 520–521).**
$\kappa \delta_* = \frac{L}{U}\frac{2}{\mathrm{Re}} = \frac{2\nu}{U^2}$, independent of the
macroscopic length scale $L$. -/
theorem breakdownPhysicalTime_eq {U L ν : ℝ} (hU : U ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0) :
    breakdownPhysicalTime U L ν = 2 * ν / U ^ 2 := by
  rw [breakdownPhysicalTime_def, charTimeScale_def, breakdownDimlessTime_def, reynoldsNumber_def]
  field_simp [hU, hL, hν]

/-- **Three-dimensional decay exponent identity (lines 511–521).** With
$\sigma^2 = \mathrm{Re} / 2$, the 3D decay exponent $3(\sigma^2 / 2)\delta$ equals
$\frac{3}{4} \frac{U^2}{\nu} (\kappa\delta)$, showing rapid destruction of initial vorticity
when $\kappa\delta \gg 2\nu / U^2$. -/
theorem threeD_decay_exponent_eq {U L ν σ δ : ℝ} (hU : U ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0)
    (hσ : σ ^ 2 = reynoldsNumber U L ν / 2) :
    3 * (σ ^ 2 / 2) * δ = (3 / 4 : ℝ) * (U ^ 2 / ν) * (charTimeScale L U * δ) := by
  rw [hσ, reynoldsNumber_def, charTimeScale_def]; field_simp [hU, hL, hν]; ring

end ConstantStrainAndTimeScale

end Papers.arxiv_2101_00375
end
