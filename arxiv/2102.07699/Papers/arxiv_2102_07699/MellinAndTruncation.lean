module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Angular Logarithmic Kernel Sign Changes and Local Truncation Estimates

This module establishes the symmetries, small-$s$ Mellin cosine asymptotics, rational
representation, sign-change structure, and local integral lower bounds for the angular logarithmic
kernel $L_{\theta,\tau}(t)$ from Michelen and Sahasrabudhe (`arXiv:2102.07699`,
*Discrete Analysis* 2022:13), proved under standard Lean axioms:

1. Angle parity $L_{-\theta,\tau}(t) = L_{\theta,\tau}(t)$, inversion symmetry
   $L_{\theta,\tau}(1/t) = L_{\theta,\tau}(t)$, and the small-$s$ cosine limit
   $\lim_{s \to 0^+} \frac{\pi}{s\sin(\pi s)} (2\cos(s(\pi-\theta)) - \cos(s(\tau-\theta+\pi))
   - \cos(s(\tau+\theta-\pi))) = \tau^2$.
2. The rational representation $B_{\theta,\tau}(t) - A_{\theta,\tau}(t) =
   (1 - 2t\cos\theta + t^2)^2$ and $L_{\theta,\tau}(t) =
   \frac{1}{2}\log(1 - A_{\theta,\tau}(t)/B_{\theta,\tau}(t))$ for $\theta \in (0, \pi]$.
3. The sign-change threshold $\lambda(\theta, \tau) > 1$ for $\theta \in (\tau, \pi/2)$ and global
   non-negativity for $\theta \in [\pi/2, \pi]$, quadratic lower bounds on $-A_{\theta,\tau}(t)$,
   and both asymptotic and explicit local integral lower bounds on $[1 - \varepsilon, 1]$.

## Main declarations

* `Papers.arxiv_2102_07699.logKernelAngle_neg`, `Papers.arxiv_2102_07699.logKernelAngle_abs`,
  and `Papers.arxiv_2102_07699.logKernelAngle_inv` — angle parity and inversion symmetry of
  $L_{\theta,\tau}(t)$.
* `Papers.arxiv_2102_07699.tendsto_mellinCosCombination_nhdsGT_zero` — small-$s$ Mellin cosine
  limit equal to $\tau^2$.
* `Papers.arxiv_2102_07699.polyB_sub_polyA` and
  `Papers.arxiv_2102_07699.logKernelAngle_eq_half_log` — rational representation of
  $L_{\theta,\tau}(t)$.
* `Papers.arxiv_2102_07699.lem_sign_change` — single sign-change threshold for
  $\theta \in (\tau, \pi/2)$ and global non-negativity for $\theta \in [\pi/2, \pi]$.
* `Papers.arxiv_2102_07699.obs_bound_on_A` and
  `Papers.arxiv_2102_07699.obs_bound_on_A_explicit` — asymptotic and explicit quadratic lower
  bounds on $-A_{\theta,\tau}(t)$ for $|\theta| \in [\pi/4, \pi]$.
* `Papers.arxiv_2102_07699.lem_small_log_bound_quad`,
  `Papers.arxiv_2102_07699.lem_small_log_bound`, and
  `Papers.arxiv_2102_07699.lem_small_log_bound_explicit` — asymptotic $\varepsilon \tau^2 / 2^9$
  and explicit $\tau \le 1/2$ lower bounds for the local integral over $[1 - \varepsilon, 1]$.

## Source correspondence

Formalizes the small-$s$ cosine limit in Lemma 15 (Section 5), the symmetry part of Observation 20
(Section 6), Lemma 22, Observation 30, and Lemma 23 (Section 6 & Appendix B) of Michelen and
Sahasrabudhe, *Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Angle Parity, Inversion Symmetry, and Small-$s$ Mellin Cosine Limit -/

private lemma norm_one_sub_exp_neg (α t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * (t : ℂ)‖ =
      ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖ := by
  rw [← Complex.norm_conj]
  congr 1
  rw [Complex.ofReal_neg]
  simp only [map_sub, map_one, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, neg_mul, mul_neg, neg_neg]

/-- Evenness of the angular logarithmic kernel in the angle variable:
$L_{-\theta,\tau}(t) = L_{\theta,\tau}(t)$. -/
theorem logKernelAngle_neg (θ τ t : ℝ) :
    logKernelAngle (-θ) τ t = logKernelAngle θ τ t := by
  rw [logKernelAngle_def, logKernelAngle_def, norm_one_sub_exp_neg θ t, neg_neg]
  ring

/-- Invariance of the angular logarithmic kernel under replacing $\theta$ by $|\theta|$. -/
theorem logKernelAngle_abs (θ τ t : ℝ) :
    logKernelAngle |θ| τ t = logKernelAngle θ τ t := by
  rcases le_total 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
  · rw [abs_of_nonpos hθ, logKernelAngle_neg]

private lemma norm_one_sub_exp_mul_inv (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * ((t⁻¹ : ℝ) : ℂ)‖ =
      t⁻¹ * ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖ := by
  have hexp_prod :
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * -(α : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfactor :
      (1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * ((t⁻¹ : ℝ) : ℂ) =
        ((t⁻¹ : ℝ) : ℂ) * (-Complex.exp (Complex.I * (α : ℂ))) *
          ((1 : ℂ) - Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) * (t : ℂ)) := by
    rw [Complex.ofReal_inv, Complex.ofReal_neg]
    calc
      (1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)⁻¹
          = (t : ℂ) * (t : ℂ)⁻¹ - (t : ℂ)⁻¹ * Complex.exp (Complex.I * (α : ℂ)) := by
            rw [mul_inv_cancel₀ ht_ne]; ring
      _ = (t : ℂ)⁻¹ * (-Complex.exp (Complex.I * (α : ℂ))) *
            ((1 : ℂ) - Complex.exp (Complex.I * -(α : ℂ)) * (t : ℂ)) := by
            linear_combination -(t : ℂ)⁻¹ * (t : ℂ) * hexp_prod
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    norm_neg, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show (α : ℂ) * Complex.I = Complex.I * (α : ℂ) by ring, norm_one_sub_exp_neg]

/-- Inversion symmetry $L_{\theta,\tau}(t^{-1}) = L_{\theta,\tau}(t)$ for all $t > 0$. -/
theorem logKernelAngle_inv (θ τ : ℝ) {t : ℝ} (ht : 0 < t) :
    logKernelAngle θ τ t⁻¹ = logKernelAngle θ τ t := by
  by_cases ht1 : t = 1
  · simp [ht1]
  have hne : ∀ α : ℝ, (1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ) ≠ 0 := by
    intro α h0
    have heq := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_one, norm_mul, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le] at hnorm
    exact ht1 hnorm.symm
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hlog_term : ∀ α : ℝ,
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * ((t⁻¹ : ℝ) : ℂ)‖ =
        Real.log (t⁻¹) + Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖ := by
    intro α
    rw [norm_one_sub_exp_mul_inv α ht,
      Real.log_mul hinv_pos.ne' (norm_ne_zero_iff.mpr (hne α))]
  simp only [logKernelAngle_def, hlog_term]
  ring

private lemma tendsto_sin_div_self_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simpa [slope_def_field, div_eq_inv_mul] using hderiv

private lemma one_sub_cos_eq_two_sin_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have hcos : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  have hsc := Real.sin_sq_add_cos_sq (x / 2)
  rw [hcos, Real.cos_two_mul]
  linarith

private lemma tendsto_one_sub_cos_div_sq_nhdsGT_zero (a : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.cos (a * s)) / s ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, Real.cos_zero, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact tendsto_const_nhds
  · have hlin : Tendsto (fun s : ℝ ↦ a * s / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun s : ℝ ↦ a * s / 2) 0 := by fun_prop
        have htend : Tendsto (fun s : ℝ ↦ a * s / 2) (𝓝 0) (𝓝 0) := by
          simpa using hcont.tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact div_ne_zero (mul_ne_zero ha (ne_of_gt hs)) two_ne_zero
    have hquot := tendsto_sin_div_self_nhdsNE_zero.comp hlin
    have hsq : Tendsto (fun s : ℝ ↦ (a ^ 2 / 2) * (Real.sin (a * s / 2) / (a * s / 2)) ^ 2)
        (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
      simpa using (tendsto_const_nhds (x := a ^ 2 / 2)).mul (hquot.pow 2)
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs
    rw [one_sub_cos_eq_two_sin_sq]
    field_simp [ha, hs_ne]

/-- Small-$s$ limit of the Mellin cosine combination:
$$\lim_{s \to 0^+} \frac{\pi}{s \sin(\pi s)}
\bigl(2\cos(s(\pi - \theta)) - \cos(s(\tau - \theta + \pi)) - \cos(s(\tau + \theta - \pi))\bigr)
= \tau^2.$$ -/
theorem tendsto_mellinCosCombination_nhdsGT_zero (θ τ : ℝ) :
    Tendsto
      (fun s : ℝ ↦
        (Real.pi / (s * Real.sin (Real.pi * s))) *
          (2 * Real.cos (s * (Real.pi - θ))
            - Real.cos (s * (τ - θ + Real.pi))
            - Real.cos (s * (τ + θ - Real.pi))))
      (𝓝[>] 0) (𝓝 (τ ^ 2)) := by
  have hpi_lin : Tendsto (fun s : ℝ ↦ Real.pi * s) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℝ ↦ Real.pi * s) 0 := by fun_prop
      have htend : Tendsto (fun s : ℝ ↦ Real.pi * s) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero Real.pi_ne_zero (ne_of_gt hs)
  have hsin_pi : Tendsto (fun s : ℝ ↦ Real.sin (Real.pi * s) / (Real.pi * s)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div_self_nhdsNE_zero.comp hpi_lin
  have hpref : Tendsto (fun s : ℝ ↦ (Real.pi * s) / Real.sin (Real.pi * s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hsin_pi.inv₀ one_ne_zero
  have hA := tendsto_one_sub_cos_div_sq_nhdsGT_zero (Real.pi - θ)
  have hB := tendsto_one_sub_cos_div_sq_nhdsGT_zero (τ - θ + Real.pi)
  have hC := tendsto_one_sub_cos_div_sq_nhdsGT_zero (τ + θ - Real.pi)
  have hcomb :
      Tendsto
        (fun s : ℝ ↦
          ((1 - Real.cos ((τ - θ + Real.pi) * s)) / s ^ 2) +
            ((1 - Real.cos ((τ + θ - Real.pi) * s)) / s ^ 2) -
            2 * ((1 - Real.cos ((Real.pi - θ) * s)) / s ^ 2))
        (𝓝[>] 0)
        (𝓝 ((τ - θ + Real.pi) ^ 2 / 2 + (τ + θ - Real.pi) ^ 2 / 2 -
          2 * ((Real.pi - θ) ^ 2 / 2))) :=
    (hB.add hC).sub (hA.const_mul 2)
  have hlim_eq :
      (τ - θ + Real.pi) ^ 2 / 2 + (τ + θ - Real.pi) ^ 2 / 2 - 2 * ((Real.pi - θ) ^ 2 / 2) =
        τ ^ 2 := by ring
  rw [hlim_eq] at hcomb
  have hprod :
      Tendsto
        (fun s : ℝ ↦
          ((Real.pi * s) / Real.sin (Real.pi * s)) *
            (((1 - Real.cos ((τ - θ + Real.pi) * s)) / s ^ 2) +
              ((1 - Real.cos ((τ + θ - Real.pi) * s)) / s ^ 2) -
              2 * ((1 - Real.cos ((Real.pi - θ) * s)) / s ^ 2)))
        (𝓝[>] 0) (𝓝 (1 * τ ^ 2)) :=
    hpref.mul hcomb
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hmul_comm :
      Real.cos (s * (Real.pi - θ)) = Real.cos ((Real.pi - θ) * s) ∧
      Real.cos (s * (τ - θ + Real.pi)) = Real.cos ((τ - θ + Real.pi) * s) ∧
      Real.cos (s * (τ + θ - Real.pi)) = Real.cos ((τ + θ - Real.pi) * s) :=
    ⟨by ring_nf, by ring_nf, by ring_nf⟩
  rw [hmul_comm.1, hmul_comm.2.1, hmul_comm.2.2]
  field_simp [hs_ne]
  ring

/-! ### Rational Representation, Sign-Change Structure, and Local Integral Bounds -/

/-- Algebraic identity $B_{\theta,\tau}(t) - A_{\theta,\tau}(t) = (1 - 2t\cos\theta + t^2)^2$. -/
theorem polyB_sub_polyA (θ τ t : ℝ) :
    polyB θ τ t - polyA θ τ t = (1 - 2 * t * Real.cos θ + t ^ 2) ^ 2 := by
  simp only [polyB_def, polyA_def]
  rw [Real.cos_add, Real.cos_sub]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsc2 : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  calc
    (1 - 2 * t * (Real.cos θ * Real.cos τ - Real.sin θ * Real.sin τ) + t ^ 2) *
          (1 - 2 * t * (Real.cos θ * Real.cos τ + Real.sin θ * Real.sin τ) + t ^ 2) -
        (4 * (1 - Real.cos τ) * Real.cos θ * t - 4 * Real.sin τ ^ 2 * t ^ 2 +
          4 * (1 - Real.cos τ) * Real.cos θ * t ^ 3)
        = (1 - 2 * t * Real.cos θ + t ^ 2) ^ 2 +
            4 * t ^ 2 * (-(Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) * Real.sin τ ^ 2 +
              (Real.sin τ ^ 2 + Real.cos τ ^ 2 - 1) * Real.cos θ ^ 2) := by ring_nf
    _ = (1 - 2 * t * Real.cos θ + t ^ 2) ^ 2 := by
          rw [hsc, hsc2]
          ring

private lemma norm_sq_one_sub_exp_mul (α t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖ ^ 2 =
      1 - 2 * t * Real.cos α + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,
    show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring]
  have hre : ((1 : ℂ) - Complex.exp ((α : ℂ) * Complex.I) * (t : ℂ)).re = 1 - t * Real.cos α := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    ring
  have him : ((1 : ℂ) - Complex.exp ((α : ℂ) * Complex.I) * (t : ℂ)).im = -(t * Real.sin α) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_sub, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him]
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  calc
    (1 - t * Real.cos α) * (1 - t * Real.cos α) + -(t * Real.sin α) * -(t * Real.sin α)
        = 1 - 2 * t * Real.cos α + t ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
    _ = 1 - 2 * t * Real.cos α + t ^ 2 := by rw [hsc, mul_one]

private lemma cos_lt_one_of_pos_of_lt_two_pi (β : ℝ) (hβ0 : 0 < β) (hβ2π : β < 2 * Real.pi) :
    Real.cos β < 1 := by
  rcases le_total β Real.pi with hβπ | hβπ
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hβπ hβ0
  · have h2 : Real.cos β = Real.cos (2 * Real.pi - β) := (Real.cos_two_pi_sub β).symm
    rw [h2]
    have h1 : 2 * Real.pi - β ≤ Real.pi := by linarith
    have h3 : 0 < 2 * Real.pi - β := by linarith
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h3

/-- Rational representation of $L_{\theta,\tau}(t)$ for $\tau \in (0, \pi)$,
$\theta \in (0, \pi]$, and $t > 0$ with $\theta \neq \tau$ or $t \neq 1$:
$L_{\theta,\tau}(t) = \frac{1}{2} \log(1 - A_{\theta,\tau}(t) / B_{\theta,\tau}(t))$
with $B_{\theta,\tau}(t) > 0$. -/
theorem logKernelAngle_eq_half_log {τ θ t : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (hθ0 : 0 < θ) (hθ_hi : θ ≤ Real.pi) (ht : 0 < t) (hne_deg : θ ≠ τ ∨ t ≠ 1) :
    0 < polyB θ τ t ∧
      logKernelAngle θ τ t = (1 / 2) * Real.log (1 - polyA θ τ t / polyB θ τ t) := by
  have hne_angle : ∀ α : ℝ, 0 < |α| → |α| < 2 * Real.pi →
      (1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ) ≠ 0 := by
    intro α hα0 hα2π h0
    have heq := sub_eq_zero.mp h0
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring] at hre him
    simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    have hsin0 : Real.sin α = 0 := (mul_eq_zero.mp him.symm).resolve_right ht.ne'
    have hcos_ge : 0 < Real.cos α * t := by linarith
    have hcos_pos : 0 < Real.cos α := pos_of_mul_pos_left hcos_ge ht.le
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    rw [hsin0] at hsc
    have hcos1 : Real.cos α = 1 := by nlinarith
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hlt := cos_lt_one_of_pos_of_lt_two_pi (-α) (by linarith) (by linarith [abs_lt.mp hα2π])
      rw [Real.cos_neg] at hlt
      linarith
    · simp at hα0
    · have hlt := cos_lt_one_of_pos_of_lt_two_pi α hα_pos (abs_lt.mp hα2π).2
      linarith
  have hne1 : (1 : ℂ) - Complex.exp (Complex.I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ) ≠ 0 :=
    hne_angle (θ + τ) (abs_pos.mpr (by linarith)) (by rw [abs_of_pos (by linarith)]; linarith)
  have hne2 : (1 : ℂ) - Complex.exp (Complex.I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ) ≠ 0 := by
    by_cases hθτ : θ = τ
    · subst hθτ
      have ht1 : t ≠ 1 := hne_deg.resolve_left (fun h ↦ h rfl)
      simp only [neg_add_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      intro h0
      have heq := sub_eq_zero.mp h0
      exact ht1 (Complex.ofReal_injective heq.symm)
    · refine hne_angle (-θ + τ) (abs_pos.mpr (by intro h0; apply hθτ; linarith)) ?_
      rw [abs_lt]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne0 : (1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ) ≠ 0 :=
    hne_angle θ (abs_pos.mpr hθ0.ne') (by rw [abs_of_pos hθ0]; linarith [Real.pi_pos])
  have hB_eq :
      polyB θ τ t =
        ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ)‖ ^ 2 *
          ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ)‖ ^ 2 := by
    simp only [polyB_def, norm_sq_one_sub_exp_mul]
    have hcos_neg : Real.cos (-θ + τ) = Real.cos (θ - τ) := by
      rw [show -θ + τ = -(θ - τ) by ring, Real.cos_neg]
    rw [hcos_neg]
  have hB_pos : 0 < polyB θ τ t := by
    rw [hB_eq]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne1))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne2))
  have hBA_eq :
      polyB θ τ t - polyA θ τ t =
        (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ ^ 2) ^ 2 := by
    rw [polyB_sub_polyA, norm_sq_one_sub_exp_mul]
  refine ⟨hB_pos, ?_⟩
  have h1_sub : 1 - polyA θ τ t / polyB θ τ t =
      (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ ^ 2) ^ 2 / polyB θ τ t := by
    rw [one_sub_div hB_pos.ne', hBA_eq]
  rw [h1_sub, logKernelAngle_def,
    Real.log_div (pow_ne_zero 2 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne0)).ne') hB_pos.ne',
    hB_eq, Real.log_mul (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne1)).ne'
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne2)).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Lemma 22 (Section 6): sign-change classification of
$L_{\theta,\tau}(t)$ on $(0, \infty)$ for $\tau \in (0, \pi)$.
1. If $\theta \in (\tau, \pi/2)$, there exists $\lambda > 1$ such that $L_{\theta,\tau}(t) \geq 0$
   for all $t \in [1, \lambda]$ and $L_{\theta,\tau}(t) \leq 0$ for all $t \geq \lambda$.
2. If $\theta \in [\pi/2, \pi]$, then $L_{\theta,\tau}(t) \geq 0$ for all $t > 0$. -/
theorem lem_sign_change {τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi) :
    (∀ θ : ℝ, τ < θ → θ < Real.pi / 2 →
      ∃ lam : ℝ, 1 < lam ∧
        (∀ t : ℝ, t ∈ Set.Icc 1 lam → 0 ≤ logKernelAngle θ τ t) ∧
        (∀ t : ℝ, lam ≤ t → logKernelAngle θ τ t ≤ 0)) ∧
    (∀ θ : ℝ, Real.pi / 2 ≤ θ → θ ≤ Real.pi →
      ∀ t : ℝ, 0 < t → 0 ≤ logKernelAngle θ τ t) := by
  constructor
  · intro θ hθ_lo hθ_hi
    have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
    have hcos_θ_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩
    have hcos_lt : Real.cos θ < Real.cos τ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hτ0.le hθπ.le hθ_lo
    have hcos_τ_lt_one : Real.cos τ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hτπ.le hτ0
    have h1_sub_cos_pos : 0 < 1 - Real.cos τ := by linarith
    set μ : ℝ := Real.sin τ ^ 2 / ((1 - Real.cos τ) * Real.cos θ)
    have hμ_gt_two : 2 < μ := by
      have hsin_sq : Real.sin τ ^ 2 = (1 - Real.cos τ) * (1 + Real.cos τ) := by
        have h1 := Real.sin_sq_add_cos_sq τ
        linarith
      have hμ_eq : μ = (1 + Real.cos τ) / Real.cos θ := by
        simp only [μ]
        rw [hsin_sq]
        field_simp [h1_sub_cos_pos.ne', hcos_θ_pos.ne']
      rw [hμ_eq, lt_div_iff₀ hcos_θ_pos]
      linarith
    set Δ : ℝ := Real.sqrt (μ ^ 2 - 4)
    have hΔ_sq : Δ ^ 2 = μ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by nlinarith)
    set lam : ℝ := (μ + Δ) / 2
    have hlam_gt_one : 1 < lam := by simp only [lam]; linarith
    have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt_one
    have hvieta : lam + lam⁻¹ = μ := by
      have hdiff_prod : (μ + Δ) * (μ - Δ) = 4 := by
        calc
          (μ + Δ) * (μ - Δ) = μ ^ 2 - Δ ^ 2 := by ring
          _ = μ ^ 2 - (μ ^ 2 - 4) := by rw [hΔ_sq]
          _ = 4 := by ring
      have hne_sub : μ - Δ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdiff_prod
        norm_num at hdiff_prod
      have hinv : lam⁻¹ = (μ - Δ) / 2 := by
        rw [inv_eq_iff_eq_inv]
        simp only [lam]
        rw [inv_div]
        apply (div_eq_div_iff (by norm_num) hne_sub).mpr
        linarith
      rw [hinv]
      simp only [lam]
      ring
    have hlam_prod : lam * lam⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have hA_factor : ∀ t : ℝ,
        polyA θ τ t = 4 * (1 - Real.cos τ) * Real.cos θ * t * (t - lam) * (t - lam⁻¹) := by
      intro t
      have hμ_mul : 4 * (1 - Real.cos τ) * Real.cos θ * μ = 4 * Real.sin τ ^ 2 := by
        simp only [μ]
        field_simp [h1_sub_cos_pos.ne', hcos_θ_pos.ne']
      simp only [polyA_def]
      calc
        4 * (1 - Real.cos τ) * Real.cos θ * t - 4 * Real.sin τ ^ 2 * t ^ 2 +
              4 * (1 - Real.cos τ) * Real.cos θ * t ^ 3
            = 4 * (1 - Real.cos τ) * Real.cos θ * t * (t ^ 2 - μ * t + 1) := by
                rw [← hμ_mul]; ring
        _ = 4 * (1 - Real.cos τ) * Real.cos θ * t * (t - lam) * (t - lam⁻¹) := by
                rw [← hvieta, ← hlam_prod]; ring
    refine ⟨lam, hlam_gt_one, ?_, ?_⟩
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      obtain ⟨hB_pos, hlog_eq⟩ :=
        logKernelAngle_eq_half_log hτ0 hτπ (lt_trans hτ0 hθ_lo) hθπ.le ht_pos (Or.inl hθ_lo.ne')
      rw [hlog_eq]
      refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
      have hA_nonpos : polyA θ τ t ≤ 0 := by
        rw [hA_factor]
        have hpref : 0 ≤ 4 * (1 - Real.cos τ) * Real.cos θ * t := by positivity
        have ht_lam : t - lam ≤ 0 := sub_nonpos.mpr ht.2
        have ht_inv : 0 ≤ t - lam⁻¹ := sub_nonneg.mpr (le_trans hlam_inv_lt.le ht.1)
        nlinarith [mul_nonneg hpref ht_inv]
      have hdiv_nonpos : polyA θ τ t / polyB θ τ t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hA_nonpos hB_pos.le
      linarith
    · intro t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one (lt_of_lt_of_le hlam_gt_one ht)
      obtain ⟨hB_pos, hlog_eq⟩ :=
        logKernelAngle_eq_half_log hτ0 hτπ (lt_trans hτ0 hθ_lo) hθπ.le ht_pos (Or.inl hθ_lo.ne')
      rw [hlog_eq]
      have hA_nonneg : 0 ≤ polyA θ τ t := by
        rw [hA_factor]
        have hpref : 0 ≤ 4 * (1 - Real.cos τ) * Real.cos θ * t := by positivity
        have ht_lam : 0 ≤ t - lam := sub_nonneg.mpr ht
        have ht_inv : 0 ≤ t - lam⁻¹ :=
          sub_nonneg.mpr (le_trans hlam_inv_lt.le (le_trans hlam_gt_one.le ht))
        exact mul_nonneg (mul_nonneg hpref ht_lam) ht_inv
      have hBA_pos : 0 < polyB θ τ t - polyA θ τ t := by
        rw [polyB_sub_polyA]
        refine sq_pos_of_ne_zero ?_
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθπ
        have hquad : 0 < (t - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by positivity
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        linarith
      have harg_pos : 0 < 1 - polyA θ τ t / polyB θ τ t := by
        rw [one_sub_div hB_pos.ne']
        exact div_pos hBA_pos hB_pos
      have harg_le_one : 1 - polyA θ τ t / polyB θ τ t ≤ 1 := by
        have hdiv_nonneg : 0 ≤ polyA θ τ t / polyB θ τ t := div_nonneg hA_nonneg hB_pos.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos harg_pos.le harg_le_one)
  · intro θ hθ_lo hθ_hi t ht
    have hθ_pos : 0 < θ := lt_of_lt_of_le (half_pos Real.pi_pos) hθ_lo
    by_cases hdeg : θ = τ ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hdeg
      simp only [logKernelAngle_def, Complex.ofReal_one, mul_one, neg_add_cancel,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero, Real.log_zero,
        sub_zero]
      have hcos_θ_nonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo (by linarith [Real.pi_pos])
      have hnorm1 : 2 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
        have h1 := norm_sq_one_sub_exp_mul θ 1
        simp only [Complex.ofReal_one, mul_one] at h1
        linarith
      have hnorm2 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + θ : ℝ) : ℂ))‖ ≤ 2 := by
        calc
          ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + θ : ℝ) : ℂ))‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * ((θ + θ : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by
                rw [norm_one,
                  show Complex.I * ((θ + θ : ℝ) : ℂ) = ((θ + θ : ℝ) : ℂ) * Complex.I by ring,
                  Complex.norm_exp_ofReal_mul_I]
                norm_num
      have hnorm2_ne : (1 : ℂ) - Complex.exp (Complex.I * ((θ + θ : ℝ) : ℂ)) ≠ 0 := by
        intro h0
        have heq := sub_eq_zero.mp h0
        have hre := congrArg Complex.re heq
        rw [show Complex.I * ((θ + θ : ℝ) : ℂ) = ((θ + θ : ℝ) : ℂ) * Complex.I by ring,
          Complex.one_re, Complex.exp_ofReal_mul_I_re] at hre
        have hlt := cos_lt_one_of_pos_of_lt_two_pi (θ + θ) (by linarith) (by linarith)
        linarith
      have hlog_le : Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + θ : ℝ) : ℂ))‖ ≤
          Real.log (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) :=
        Real.log_le_log (norm_pos_iff.mpr hnorm2_ne) (le_trans hnorm2 hnorm1)
      rw [Real.log_pow] at hlog_le
      norm_num at hlog_le
      rw [← Complex.ofReal_add] at hlog_le
      linarith
    · have hne_deg : θ ≠ τ ∨ t ≠ 1 := not_and_or.mp hdeg
      obtain ⟨hB_pos, hlog_eq⟩ := logKernelAngle_eq_half_log hτ0 hτπ hθ_pos hθ_hi ht hne_deg
      rw [hlog_eq]
      refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
      have hcos_τ_lt : Real.cos τ < 1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hτπ.le hτ0
      have hcos_θ_nonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo (by linarith [Real.pi_pos])
      have hA_nonpos : polyA θ τ t ≤ 0 := by
        simp only [polyA_def]
        have hterm1 : 4 * (1 - Real.cos τ) * Real.cos θ * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_θ_nonpos) ht.le
        have hterm3 : 4 * (1 - Real.cos τ) * Real.cos θ * t ^ 3 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_θ_nonpos) (pow_nonneg ht.le 3)
        have hterm2 : 0 ≤ 4 * Real.sin τ ^ 2 * t ^ 2 := by positivity
        linarith
      have hdiv_nonpos : polyA θ τ t / polyB θ τ t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hA_nonpos hB_pos.le
      linarith

private lemma neg_polyA_ge_sq_of_le_one_fifth {τ θ t : ℝ} (hτ0 : 0 < τ) (hτ5 : τ ≤ 1 / 5)
    (hθ_lo : Real.pi / 4 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    (ht_lo : 1 ≤ t) (ht_hi : t ≤ 2) :
    τ ^ 2 ≤ -polyA θ τ t := by
  have hcos_θ_le : Real.cos θ ≤ 71 / 100 := by
    rw [← Real.cos_abs]
    have hcos_mono : Real.cos |θ| ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_hi hθ_lo
    have hcos_pi4 : Real.cos (Real.pi / 4) ≤ 71 / 100 := by
      rw [Real.cos_pi_div_four, div_le_div_iff₀ two_pos (by norm_num)]
      have hsqrt : Real.sqrt 2 ≤ 71 / 50 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    exact le_trans hcos_mono hcos_pi4
  have hsin_τ : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (τ / 2)
  have hcos_τ : 1 - Real.cos τ = 2 * Real.sin (τ / 2) ^ 2 := one_sub_cos_eq_two_sin_sq τ
  have hfactor :
      -polyA θ τ t =
        8 * Real.sin (τ / 2) ^ 2 *
          (t * (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ)) := by
    simp only [polyA_def]
    rw [hsin_τ, hcos_τ]
    ring
  have hτ2_pos : 0 < τ / 2 := half_pos hτ0
  have hτ2_le : τ / 2 ≤ 1 / 10 := by linarith
  have hsin_half_ge : (49 / 100) * τ ≤ Real.sin (τ / 2) := by
    have hcube : τ / 2 - (τ / 2) ^ 3 / 6 < Real.sin (τ / 2) := Real.sin_gt_sub_cube hτ2_pos
    have hpow : (τ / 2) ^ 3 ≤ (1 / 100) * (τ / 2) := by
      calc
        (τ / 2) ^ 3 = (τ / 2) * (τ / 2) ^ 2 := by ring
        _ ≤ (τ / 2) * (1 / 10) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ2_pos.le hτ2_le 2) hτ2_pos.le
        _ = (1 / 100) * (τ / 2) := by ring
    linarith
  have hsin_sq_ge : (6 / 25) * τ ^ 2 ≤ Real.sin (τ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin_half_ge 2
    nlinarith [sq_nonneg τ]
  have hcos_half_ge : 199 / 200 ≤ Real.cos (τ / 2) := by
    have h1 : 1 - (τ / 2) ^ 2 / 2 ≤ Real.cos (τ / 2) := Real.one_sub_sq_div_two_le_cos
    have h2 : (τ / 2) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hτ2_pos.le hτ2_le 2
    linarith
  have hcos_half_sq : 99 / 100 ≤ Real.cos (τ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hcos_half_ge 2
    linarith
  have hinner_ge : 56 / 100 ≤ t * (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ) := by
    have h1 : 2 * t * (99 / 100) ≤ 2 * t * Real.cos (τ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hcos_half_sq (by linarith)
    have h2 : (1 + t ^ 2) * Real.cos θ ≤ (1 + t ^ 2) * (71 / 100) :=
      mul_le_mul_of_nonneg_left hcos_θ_le (by positivity)
    have h3 : t * (2 * t * (99 / 100) - (1 + t ^ 2) * (71 / 100)) ≤
        t * (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hid : t * (2 * t * (99 / 100) - (1 + t ^ 2) * (71 / 100)) =
        (26 * t + 30 + (t - 1) * (2 - t) * (71 * t + 15)) / 100 := by ring
    have hpoly_nn : 0 ≤ (t - 1) * (2 - t) * (71 * t + 15) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  rw [hfactor]
  have hprod : 8 * ((6 / 25) * τ ^ 2) * (56 / 100) ≤
      8 * Real.sin (τ / 2) ^ 2 *
        (t * (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ)) := by
    refine mul_le_mul ?_ hinner_ge (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left hsin_sq_ge (by norm_num)
  nlinarith [sq_nonneg τ]

/-- Explicit quadratic lower bound $-A_{\theta,\tau}(t) \geq \frac{1}{4}\tau^2$ for all
$\tau \in (0, 1/2]$, $|\theta| \in [\pi/4, \pi]$, and $t \in [1, 3/2]$. -/
theorem obs_bound_on_A_explicit {τ θ t : ℝ} (hτ0 : 0 < τ) (hτ_half : τ ≤ 1 / 2)
    (hθ_lo : Real.pi / 4 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    (ht_lo : 1 ≤ t) (ht_hi : t ≤ 3 / 2) :
    (1 / 4) * τ ^ 2 ≤ -polyA θ τ t := by
  have hcos_θ_le : Real.cos θ ≤ 3 / 4 := by
    rw [← Real.cos_abs]
    have hcos_mono : Real.cos |θ| ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ_hi hθ_lo
    have hcos_pi4 : Real.cos (Real.pi / 4) ≤ 3 / 4 := by
      rw [Real.cos_pi_div_four, div_le_div_iff₀ two_pos (by norm_num)]
      have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    exact le_trans hcos_mono hcos_pi4
  have hsin_τ : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (τ / 2)
  have hcos_τ : 1 - Real.cos τ = 2 * Real.sin (τ / 2) ^ 2 := one_sub_cos_eq_two_sin_sq τ
  have hfactor :
      -polyA θ τ t =
        8 * t * Real.sin (τ / 2) ^ 2 *
          (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ) := by
    simp only [polyA_def]
    rw [hsin_τ, hcos_τ]
    ring
  have hτ2_pos : 0 < τ / 2 := half_pos hτ0
  have hτ2_le : τ / 2 ≤ 1 / 4 := by linarith
  have hsin_half_ge : (23 / 48) * τ ≤ Real.sin (τ / 2) := by
    have hcube : τ / 2 - (τ / 2) ^ 3 / 6 < Real.sin (τ / 2) := Real.sin_gt_sub_cube hτ2_pos
    have hpow : (τ / 2) ^ 3 ≤ (1 / 16) * (τ / 2) := by
      calc
        (τ / 2) ^ 3 = (τ / 2) * (τ / 2) ^ 2 := by ring
        _ ≤ (τ / 2) * (1 / 4) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ2_pos.le hτ2_le 2) hτ2_pos.le
        _ = (1 / 16) * (τ / 2) := by ring
    linarith
  have hsin_sq_ge : (1 / 5) * τ ^ 2 ≤ Real.sin (τ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin_half_ge 2
    nlinarith [sq_nonneg τ]
  have hcos_half_ge : 31 / 32 ≤ Real.cos (τ / 2) := by
    have h1 : 1 - (τ / 2) ^ 2 / 2 ≤ Real.cos (τ / 2) := Real.one_sub_sq_div_two_le_cos
    have h2 : (τ / 2) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hτ2_pos.le hτ2_le 2
    linarith
  have hcos_half_sq : 15 / 16 ≤ Real.cos (τ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hcos_half_ge 2
    linarith
  have hinner_ge : 3 / 16 ≤ 2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ := by
    have h1 : 2 * t * (15 / 16) ≤ 2 * t * Real.cos (τ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hcos_half_sq (by linarith)
    have h2 : (1 + t ^ 2) * Real.cos θ ≤ (1 + t ^ 2) * (3 / 4) :=
      mul_le_mul_of_nonneg_left hcos_θ_le (by positivity)
    have hquad : 3 / 16 ≤ 2 * t * (15 / 16) - (1 + t ^ 2) * (3 / 4) := by nlinarith
    linarith
  rw [hfactor]
  have h8t : 8 ≤ 8 * t := by linarith
  have hprod1 : 8 * ((1 / 5) * τ ^ 2) ≤ 8 * t * Real.sin (τ / 2) ^ 2 :=
    mul_le_mul h8t hsin_sq_ge (by positivity) (by linarith)
  have hprod2 : (8 * ((1 / 5) * τ ^ 2)) * (3 / 16) ≤
      8 * t * Real.sin (τ / 2) ^ 2 * (2 * t * Real.cos (τ / 2) ^ 2 - (1 + t ^ 2) * Real.cos θ) :=
    mul_le_mul hprod1 hinner_ge (by norm_num) (by positivity)
  nlinarith [sq_nonneg τ]

/-- Observation 30 (Appendix B): asymptotic quadratic lower bound
$-A_{\theta,\tau}(t) \geq \tau^2 (1 - C\tau^2)$ on $t \in [1, 3/2]$ for all $\tau \in (0, \pi)$
and $|\theta| \in [\pi/4, \pi]$. -/
theorem obs_bound_on_A :
    ∃ C : ℝ, 0 < C ∧
      ∀ {τ θ t : ℝ}, 0 < τ → τ < Real.pi →
        Real.pi / 4 ≤ |θ| → |θ| ≤ Real.pi →
        1 ≤ t → t ≤ 3 / 2 →
        τ ^ 2 * (1 - C * τ ^ 2) ≤ -polyA θ τ t := by
  refine ⟨25000, by norm_num, ?_⟩
  intro τ θ t hτ0 _ hθ_lo hθ_hi ht_lo ht_hi
  rcases le_or_gt τ (1 / 5) with hτ5 | hτ5
  · have h1 := neg_polyA_ge_sq_of_le_one_fifth hτ0 hτ5 hθ_lo hθ_hi ht_lo (by linarith)
    nlinarith [sq_nonneg τ]
  · have hA_upper : polyA θ τ t ≤ 39 := by
      rw [polyA_def]
      have h1 : 1 - Real.cos τ ≤ 2 := by linarith [Real.neg_one_le_cos τ]
      have h2 : 0 ≤ 1 - Real.cos τ := by linarith [Real.cos_le_one τ]
      have h3 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have ht3 : t ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ (by linarith) ht_hi 3
      have h4 : 0 < t + t ^ 3 := by positivity
      have h4_hi : t + t ^ 3 ≤ 39 / 8 := by linarith
      have h5 : 0 ≤ 4 * Real.sin τ ^ 2 * t ^ 2 := by positivity
      have h6 : (1 - Real.cos τ) * Real.cos θ * (t + t ^ 3) ≤ 2 * (39 / 8) := by
        by_cases hc : 0 ≤ Real.cos θ
        · have hc_prod : (1 - Real.cos τ) * Real.cos θ ≤ 2 * 1 :=
            mul_le_mul h1 h3 hc (by norm_num)
          nlinarith
        · have hc_nonpos : (1 - Real.cos τ) * Real.cos θ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h2 (le_of_lt (not_le.mp hc))
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc_nonpos h4.le) (by norm_num)
      linarith
    have hτ_sq_gt : (1 / 25 : ℝ) < τ ^ 2 := by nlinarith
    have hτ_pow4 : 1 < 625 * (τ ^ 2) ^ 2 := by nlinarith
    nlinarith

private lemma continuousOn_logKernelAngle_Icc {τ θ ε : ℝ} (hτ0 : 0 < τ) (hτ_lt : τ < θ)
    (hθ_hi : θ ≤ Real.pi) (hε_half : ε < 1 / 2) :
    ContinuousOn (logKernelAngle θ τ) (Set.Icc (1 - ε) 1) := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hcont_term : ∀ α : ℝ, 0 < |α| → |α| < 2 * Real.pi →
      ContinuousOn
        (fun t : ℝ ↦ Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ)) * (t : ℂ)‖)
        (Set.Icc (1 - ε) 1) := by
    intro α hα0 hα2π
    refine Real.continuousOn_log.comp (by fun_prop) ?_
    intro t ht hnorm0
    have ht_pos : 0 < t := lt_of_lt_of_le h1mε_pos ht.1
    have heq := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring] at hre him
    simp only [Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    have hsin0 : Real.sin α = 0 := (mul_eq_zero.mp him.symm).resolve_right ht_pos.ne'
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    rw [hsin0] at hsc
    have hcos_sq : Real.cos α ^ 2 = 1 := by linarith
    have hre_sq : (Real.cos α * t) ^ 2 = 1 := by rw [← hre]; norm_num
    have ht_sq : t ^ 2 = 1 := by
      calc
        t ^ 2 = Real.cos α ^ 2 * t ^ 2 := by rw [hcos_sq, one_mul]
        _ = (Real.cos α * t) ^ 2 := by ring
        _ = 1 := hre_sq
    have ht_eq1 : t = 1 := by nlinarith [ht_pos]
    subst ht_eq1
    simp only [mul_one] at hre
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hlt :=
        cos_lt_one_of_pos_of_lt_two_pi (-α) (by linarith) (by linarith [abs_lt.mp hα2π])
      rw [Real.cos_neg] at hlt
      linarith
    · simp at hα0
    · have hlt := cos_lt_one_of_pos_of_lt_two_pi α hα_pos (abs_lt.mp hα2π).2
      linarith
  have heq_fn : logKernelAngle θ τ =
      fun t : ℝ ↦ 2 * Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖
        - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ)‖
        - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ)‖ := by
    ext t; exact logKernelAngle_def θ τ t
  rw [heq_fn]
  have hθ_pos : 0 < θ := lt_trans hτ0 hτ_lt
  exact
    (((hcont_term θ (abs_pos.mpr hθ_pos.ne')
      (by rw [abs_of_pos hθ_pos]; linarith [Real.pi_pos])).const_mul 2).sub
      (hcont_term (θ + τ) (abs_pos.mpr (by linarith))
        (by rw [abs_of_pos (by linarith)]; linarith [Real.pi_pos]))).sub
    (hcont_term (-θ + τ) (abs_pos.mpr (by linarith))
      (by rw [abs_of_neg (by linarith)]; linarith [Real.pi_pos]))

private lemma half_log_one_add_ge {y c : ℝ} (hy0 : 0 ≤ y) (hyc : c ≤ y) (hc_hi : c ≤ 1) :
    c / 4 ≤ (1 / 2) * Real.log (1 + y) := by
  by_cases hy1 : y ≤ 1
  · have hlog_lin : y / 2 ≤ Real.log (1 + y) := by
      have hlog_direct := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + y))
      rw [Real.log_inv] at hlog_direct
      have hfrac : y / 2 ≤ 1 - (1 + y)⁻¹ := by
        have hne : 1 + y ≠ 0 := by linarith
        rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right (by linarith : 0 < 1 + y)]
        calc
          (y / 2 + (1 + y)⁻¹) * (1 + y) = y * (1 + y) / 2 + 1 := by field_simp [hne]
          _ ≤ 1 * (1 + y) := by nlinarith
      linarith
    linarith
  · push Not at hy1
    have h2 : Real.log 2 ≤ Real.log (1 + y) := Real.log_le_log two_pos (by linarith)
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at hinv
      linarith
    linarith

private lemma integral_logKernelAngle_Ioc_ge_of_le_one_fifth {τ θ ε : ℝ}
    (hτ0 : 0 < τ) (hτ5 : τ ≤ 1 / 5) (hθ_lo : Real.pi / 4 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ε * τ ^ 2 / 512 ≤ ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t := by
  have hτπ : τ < Real.pi := by linarith [Real.pi_gt_three]
  have hθ_gt_τ : τ < |θ| := by linarith [Real.pi_gt_three]
  have hcont : ContinuousOn (logKernelAngle |θ| τ) (Set.Icc (1 - ε) 1) :=
    continuousOn_logKernelAngle_Icc hτ0 hθ_gt_τ hθ_hi hε_half
  have hint : IntervalIntegrable (logKernelAngle |θ| τ) volume (1 - ε) 1 :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hpointwise : ∀ t ∈ Set.Icc (1 - ε) 1, τ ^ 2 / 512 ≤ logKernelAngle |θ| τ t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hinv_lo : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht.2
    have hinv_hi : t⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ht_pos two_pos]
      linarith [ht.1]
    have hA_bound : τ ^ 2 ≤ -polyA |θ| τ t⁻¹ :=
      neg_polyA_ge_sq_of_le_one_fifth hτ0 hτ5 (by rw [abs_abs]; exact hθ_lo)
        (by rw [abs_abs]; exact hθ_hi) hinv_lo hinv_hi
    have hB_bound : polyB |θ| τ t⁻¹ ≤ 81 := by
      rw [polyB_def]
      have h1 : 1 - 2 * t⁻¹ * Real.cos (|θ| + τ) + t⁻¹ ^ 2 ≤ (1 + t⁻¹) ^ 2 := by
        nlinarith [Real.neg_one_le_cos (|θ| + τ)]
      have h2 : 1 - 2 * t⁻¹ * Real.cos (|θ| - τ) + t⁻¹ ^ 2 ≤ (1 + t⁻¹) ^ 2 := by
        nlinarith [Real.neg_one_le_cos (|θ| - τ)]
      have h1_nn : 0 ≤ 1 - 2 * t⁻¹ * Real.cos (|θ| + τ) + t⁻¹ ^ 2 := by
        nlinarith [Real.cos_le_one (|θ| + τ), sq_nonneg (t⁻¹ - 1)]
      have h3 : (1 + t⁻¹) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    obtain ⟨hB_pos, hlog_eq⟩ :=
      logKernelAngle_eq_half_log hτ0 hτπ (lt_trans hτ0 hθ_gt_τ) hθ_hi (inv_pos.mpr ht_pos)
        (Or.inl hθ_gt_τ.ne')
    rw [← logKernelAngle_inv |θ| τ ht_pos, hlog_eq]
    set y : ℝ := (-polyA |θ| τ t⁻¹) / polyB |θ| τ t⁻¹
    have hy_ge : τ ^ 2 / 81 ≤ y :=
      div_le_div₀ (le_trans (by positivity) hA_bound) hA_bound hB_pos hB_bound
    have h1_eq : 1 - polyA |θ| τ t⁻¹ / polyB |θ| τ t⁻¹ = 1 + y := by simp only [y]; ring
    rw [h1_eq]
    have hlog := half_log_one_add_ge (le_trans (by positivity) hy_ge) hy_ge (by nlinarith)
    nlinarith [sq_nonneg τ]
  have hconst := intervalIntegral.integral_mono_on (a := 1 - ε) (b := 1) (by linarith)
    intervalIntegrable_const hint hpointwise
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le (by linarith)]
    at hconst
  have heq_abs : (∫ t in Set.Ioc (1 - ε) 1, logKernelAngle |θ| τ t) =
      ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ logKernelAngle_abs θ τ t
  rw [heq_abs] at hconst
  linarith

/-- Explicit-error local integral lower bound on $(1 - \varepsilon, 1]$: for all $\tau > 0$,
$|\theta| \in [\pi/4, \pi]$, $s \ge -1$, and $\varepsilon \in (0, 1/2)$ with
$L_{\theta,\tau}(t) \geq 0$ on $(1, (1 - \varepsilon)^{-1})$,
$$\int_{1-\varepsilon}^1 L_{\theta,\tau}(t) t^{-(s+1)}\,dt \geq
\frac{\varepsilon\tau^2}{512}(1 - 25\tau^2).$$ -/
theorem lem_small_log_bound_quad {τ θ s ε : ℝ} (hτ0 : 0 < τ)
    (hθ_lo : Real.pi / 4 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    (hs : -1 ≤ s) (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hnonneg_upper : ∀ t : ℝ, t ∈ Set.Ioo 1 ((1 - ε)⁻¹) → 0 ≤ logKernelAngle θ τ t) :
    (ε * τ ^ 2 / 512) * (1 - 25 * τ ^ 2) ≤
      ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  rcases le_or_gt τ (1 / 5) with hτ5 | hτ5
  · have hθ_gt_τ : τ < |θ| := by linarith [Real.pi_gt_three]
    have hcont : ContinuousOn (logKernelAngle |θ| τ) (Set.Icc (1 - ε) 1) :=
      continuousOn_logKernelAngle_Icc hτ0 hθ_gt_τ hθ_hi hε_half
    have hcont_θ : ContinuousOn (logKernelAngle θ τ) (Set.Icc (1 - ε) 1) :=
      hcont.congr fun t _ ↦ (logKernelAngle_abs θ τ t).symm
    have hint1 : IntervalIntegrable (logKernelAngle θ τ) volume (1 - ε) 1 :=
      hcont_θ.intervalIntegrable_of_Icc (by linarith)
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ logKernelAngle θ τ t * t ^ (-(s + 1))) volume (1 - ε) 1 := by
      refine hint1.mul_continuousOn ?_
      refine ContinuousOn.rpow_const (fun t _ ↦ continuousAt_id.continuousWithinAt) ?_
      intro t ht
      left
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (lt_of_lt_of_le h1mε_pos ht.1).ne'
    have hdrop :
        (∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t) ≤
          ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint2)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans h1mε_pos ht.1
      have hnn : 0 ≤ logKernelAngle θ τ t := by
        rw [← logKernelAngle_inv θ τ ht_pos]
        exact hnonneg_upper t⁻¹ ⟨(one_lt_inv₀ ht_pos).mpr ht.2, inv_strictAnti₀ h1mε_pos ht.1⟩
      have hpow : 1 ≤ t ^ (-(s + 1)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht.2.le (by linarith)
      nlinarith
    have hsmall := integral_logKernelAngle_Ioc_ge_of_le_one_fifth hτ0 hτ5 hθ_lo hθ_hi hε0 hε_half
    have hle : (ε * τ ^ 2 / 512) * (1 - 25 * τ ^ 2) ≤ ε * τ ^ 2 / 512 := by
      have h1 : 0 ≤ ε * τ ^ 2 / 512 := by positivity
      have h2 : 1 - 25 * τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ]
      nlinarith
    exact le_trans (le_trans hle hsmall) hdrop
  · have hneg : (ε * τ ^ 2 / 512) * (1 - 25 * τ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
    have hnn_int : 0 ≤ ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans h1mε_pos ht.1
      have hnn : 0 ≤ logKernelAngle θ τ t := by
        rw [← logKernelAngle_inv θ τ ht_pos]
        exact hnonneg_upper t⁻¹ ⟨(one_lt_inv₀ ht_pos).mpr ht.2, inv_strictAnti₀ h1mε_pos ht.1⟩
      exact mul_nonneg hnn (Real.rpow_nonneg ht_pos.le _)
    exact le_trans hneg hnn_int

/-- Lemma 23 (Section 6): local integral lower bound on
$(1 - \varepsilon, 1]$. There exists a function $f : \mathbb{R} \to \mathbb{R}$ with
$\lim_{\tau \to 0^+} f(\tau) = 0$ such that for all $\tau \in (0, \pi)$,
$|\theta| \in [\pi/4, \pi]$, $s \geq -1$, and $\varepsilon \in (0, 1/2)$ with
$L_{\theta,\tau}(t) \geq 0$ on $(1, (1 - \varepsilon)^{-1})$,
$$\int_{1-\varepsilon}^1 L_{\theta,\tau}(t) t^{-(s+1)}\,dt \geq
\frac{\varepsilon\tau^2}{2^9}(1 + f(\tau)).$$ -/
theorem lem_small_log_bound :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ {τ θ s ε : ℝ}, 0 < τ → τ < Real.pi →
        Real.pi / 4 ≤ |θ| → |θ| ≤ Real.pi →
        -1 ≤ s → 0 < ε → ε < 1 / 2 →
        (∀ t : ℝ, t ∈ Set.Ioo 1 ((1 - ε)⁻¹) → 0 ≤ logKernelAngle θ τ t) →
        (ε * τ ^ 2 / 512) * (1 + f τ) ≤
          ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
  refine ⟨fun τ : ℝ ↦ -25 * τ ^ 2, ?_, ?_⟩
  · have hcont : ContinuousAt (fun τ : ℝ ↦ -25 * τ ^ 2) 0 := by fun_prop
    have htend : Tendsto (fun τ : ℝ ↦ -25 * τ ^ 2) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  · intro τ θ s ε hτ0 _ hθ_lo hθ_hi hs hε0 hε_half hnonneg_upper
    simpa [sub_eq_add_neg] using
      lem_small_log_bound_quad hτ0 hθ_lo hθ_hi hs hε0 hε_half hnonneg_upper

/-- Explicit local integral lower bound for all $\tau \in (0, 1/2]$, $|\theta| \in [\pi/4, \pi]$,
$s \geq -1$, and $\varepsilon \in (0, 1/2)$ whenever $L_{\theta,\tau}(t) \geq 0$ on
$(1, (1 - \varepsilon)^{-1})$:
$$\int_{1-\varepsilon}^1 L_{\theta,\tau}(t) t^{-(s+1)}\,dt \geq
\frac{\varepsilon\tau^2}{4096}.$$ -/
theorem lem_small_log_bound_explicit {τ θ s ε : ℝ} (hτ0 : 0 < τ) (hτ_half : τ ≤ 1 / 2)
    (hθ_lo : Real.pi / 4 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi)
    (hs : -1 ≤ s) (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hnonneg_upper : ∀ t : ℝ, t ∈ Set.Ioo 1 ((1 - ε)⁻¹) → 0 ≤ logKernelAngle θ τ t) :
    ε * τ ^ 2 / 4096 ≤
      ∫ t in Set.Ioc (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
  have hτπ : τ < Real.pi := by linarith [Real.pi_gt_three]
  have hθ_gt_τ : τ < |θ| := by linarith [Real.pi_gt_three]
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hcont_abs : ContinuousOn (logKernelAngle |θ| τ) (Set.Icc (1 - ε) 1) :=
    continuousOn_logKernelAngle_Icc hτ0 hθ_gt_τ hθ_hi hε_half
  have hcont : ContinuousOn (logKernelAngle θ τ) (Set.Icc (1 - ε) 1) :=
    hcont_abs.congr fun t _ ↦ (logKernelAngle_abs θ τ t).symm
  have hint1 : IntervalIntegrable (logKernelAngle θ τ) volume (1 - ε) 1 :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ logKernelAngle θ τ t * t ^ (-(s + 1))) volume (1 - ε) 1 := by
    refine hint1.mul_continuousOn ?_
    refine ContinuousOn.rpow_const (fun t _ ↦ continuousAt_id.continuousWithinAt) ?_
    intro t ht
    left
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (lt_of_lt_of_le h1mε_pos ht.1).ne'
  have hdrop :
      (∫ t in Set.Ioo (1 - ε) 1, logKernelAngle θ τ t) ≤
        ∫ t in Set.Ioo (1 - ε) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint2)
      measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans h1mε_pos ht.1
    have hnn : 0 ≤ logKernelAngle θ τ t := by
      rw [← logKernelAngle_inv θ τ ht_pos]
      exact hnonneg_upper t⁻¹ ⟨(one_lt_inv₀ ht_pos).mpr ht.2, inv_strictAnti₀ h1mε_pos ht.1⟩
    have hpow : 1 ≤ t ^ (-(s + 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht.2.le (by linarith)
    nlinarith
  have hpointwise : ∀ t ∈ Set.Icc (1 - ε / 2) 1, τ ^ 2 / 2048 ≤ logKernelAngle θ τ t := by
    intro t ht
    rw [← logKernelAngle_abs θ τ t]
    have ht_pos : 0 < t := by linarith [ht.1]
    have hinv_lo : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht.2
    have hinv_hi : t⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ ht_pos (by norm_num)]
      linarith [ht.1]
    have hA_bound : (1 / 4) * τ ^ 2 ≤ -polyA |θ| τ t⁻¹ :=
      obs_bound_on_A_explicit hτ0 hτ_half (by rw [abs_abs]; exact hθ_lo)
        (by rw [abs_abs]; exact hθ_hi) hinv_lo hinv_hi
    have hB_bound : polyB |θ| τ t⁻¹ ≤ 128 := by
      rw [polyB_def]
      have h1 : 1 - 2 * t⁻¹ * Real.cos (|θ| + τ) + t⁻¹ ^ 2 ≤ (1 + t⁻¹) ^ 2 := by
        nlinarith [Real.neg_one_le_cos (|θ| + τ)]
      have h2 : 1 - 2 * t⁻¹ * Real.cos (|θ| - τ) + t⁻¹ ^ 2 ≤ (1 + t⁻¹) ^ 2 := by
        nlinarith [Real.neg_one_le_cos (|θ| - τ)]
      have h1_nn : 0 ≤ 1 - 2 * t⁻¹ * Real.cos (|θ| + τ) + t⁻¹ ^ 2 := by
        nlinarith [Real.cos_le_one (|θ| + τ), sq_nonneg (t⁻¹ - 1)]
      have h3 : (1 + t⁻¹) ^ 2 ≤ (5 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    obtain ⟨hB_pos, hlog_eq⟩ :=
      logKernelAngle_eq_half_log hτ0 hτπ (lt_trans hτ0 hθ_gt_τ) hθ_hi (inv_pos.mpr ht_pos)
        (Or.inl hθ_gt_τ.ne')
    rw [← logKernelAngle_inv |θ| τ ht_pos, hlog_eq]
    set y : ℝ := (-polyA |θ| τ t⁻¹) / polyB |θ| τ t⁻¹
    have hy_ge : τ ^ 2 / 512 ≤ y := by
      calc
        τ ^ 2 / 512 = ((1 / 4) * τ ^ 2) / 128 := by ring
        _ ≤ (-polyA |θ| τ t⁻¹) / polyB |θ| τ t⁻¹ :=
              div_le_div₀ (le_trans (by positivity) hA_bound) hA_bound hB_pos hB_bound
    have h1_eq : 1 - polyA |θ| τ t⁻¹ / polyB |θ| τ t⁻¹ = 1 + y := by simp only [y]; ring
    rw [h1_eq]
    have hlog := half_log_one_add_ge (le_trans (by positivity) hy_ge) hy_ge (by nlinarith)
    linarith
  have hmid_mem : (1 - ε / 2) ∈ Set.uIcc (1 - ε) 1 := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hsplit :
      (∫ t in (1 - ε)..(1 - ε / 2), logKernelAngle θ τ t) +
        (∫ t in (1 - ε / 2)..1, logKernelAngle θ τ t) =
      ∫ t in (1 - ε)..1, logKernelAngle θ τ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint1.mono_set (Set.uIcc_subset_uIcc_left hmid_mem))
      (hint1.mono_set (Set.uIcc_subset_uIcc_right hmid_mem))
  have hleft_nn : 0 ≤ ∫ t in (1 - ε)..(1 - ε / 2), logKernelAngle θ τ t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans h1mε_pos ht.1
    rw [← logKernelAngle_inv θ τ ht_pos]
    exact hnonneg_upper t⁻¹ ⟨(one_lt_inv₀ ht_pos).mpr (by linarith [ht.2]),
      inv_strictAnti₀ h1mε_pos ht.1⟩
  have hright_ge : ε * τ ^ 2 / 4096 ≤ ∫ t in (1 - ε / 2)..1, logKernelAngle θ τ t := by
    have hconst := intervalIntegral.integral_mono_on (a := 1 - ε / 2) (b := 1) (by linarith)
      intervalIntegrable_const
      (hint1.mono_set (Set.uIcc_subset_uIcc_right hmid_mem))
      hpointwise
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    linarith
  have hfull_eq :
      (∫ t in (1 - ε)..1, logKernelAngle θ τ t) =
        ∫ t in Set.Ioo (1 - ε) 1, logKernelAngle θ τ t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hfull_eq] at hsplit
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  linarith

end Papers.arxiv_2102_07699

end

end
