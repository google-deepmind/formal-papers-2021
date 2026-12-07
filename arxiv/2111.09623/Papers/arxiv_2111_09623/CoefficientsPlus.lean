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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2111_09623.CoefficientsBase

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Papers.arxiv_2111_09623.Coefficients

/-!
# Non-Alternating Asymptotic Moment Coefficients $\hat{B}_k(\lambda)$

This module defines and develops in Lean with standard axioms the non-alternating asymptotic moment
coefficients $\hat{B}_k(\lambda)$ governing the large-$a$ Poincaré expansion of
$H_\mu^+(a; \lambda)$ and $S_\mu^+(a; \lambda)$:
$$\hat{B}_k(\lambda) = (-1)^k \int_0^\infty \tau^{2k} e^{-\pi \tau}
\frac{\sin(\lambda \tau)}{\sinh(\pi \tau)}\,\mathrm{d}\tau
= 2^{-2k-1}\Bigl\{\Bigl(\frac{\mathrm{d}^{2k}}{\mathrm{d}x^{2k}} \coth x\Bigr)_{x=\lambda/2} -
\frac{(2k)!}{(\lambda/2)^{2k+1}}\Bigr\}.$$

## Main declarations

* `Papers.arxiv_2111_09623.asympCoeffPlus`, `Papers.arxiv_2111_09623.asympCoeffPlus_def`,
  `Papers.arxiv_2111_09623.asympCoeffPlus_eq_integral`,
  `Papers.arxiv_2111_09623.integrableOn_pow_mul_exp_neg_pi_mul_sin_div_sinh_Ioi`,
  `Papers.arxiv_2111_09623.integrableOn_asympCoeffPlus`.
* `Papers.arxiv_2111_09623.hasSum_exp_sub_integral_zero`,
  `Papers.arxiv_2111_09623.tsum_pow_even_mul_exp_sub_integral`,
  `Papers.arxiv_2111_09623.hasSum_pow_even_mul_exp_eq_asympCoeffPlus`.
* `Papers.arxiv_2111_09623.asympCoeffPlus_eq_hurwitzZetaComplex`,
  `Papers.arxiv_2111_09623.asympCoeffPlus_eq_polygamma`,
  `Papers.arxiv_2111_09623.asympCoeffPlus_eq_iteratedDeriv_coth`.
* Explicit closed forms `Papers.arxiv_2111_09623.asympCoeffPlus_zero` through
  `Papers.arxiv_2111_09623.asympCoeffPlus_four`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (lines 313–329):
  definition, integral, Hurwitz-zeta, polygamma, and $\coth$-derivative representations of
  $\hat{B}_k(\lambda)$ and closed forms for $k = 0, 1, 2, 3, 4$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace Papers.arxiv_2111_09623

/-! ### 1. Definition and Integrability of $\hat{B}_k(\lambda)$ -/

/-- Asymptotic moment coefficient $\hat{B}_k(\lambda)$ for the non-alternating Mathieu-exponential
series $S_\mu^+(a; \lambda)$, defined on canonical real integrals as
$\hat{B}_k(\lambda) = (-1)^k \int_0^\infty \tau^{2k} e^{-\pi \tau}
\frac{\sin(\lambda \tau)}{\sinh(\pi \tau)}\,\mathrm{d}\tau$. -/
def asympCoeffPlus (lam : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k *
    ∫ τ in Ioi (0 : ℝ),
      τ ^ (2 * k) * Real.exp (-(Real.pi * τ)) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ))

/-- Definitional unfolding of `asympCoeffPlus`. -/
theorem asympCoeffPlus_def (lam : ℝ) (k : ℕ) :
    asympCoeffPlus lam k =
      (-1 : ℝ) ^ k *
        ∫ τ in Ioi (0 : ℝ),
          τ ^ (2 * k) * Real.exp (-(Real.pi * τ)) *
            (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) := by
  rfl

/-- Integral identity
`(-1)^k * asympCoeffPlus lam k = ∫_0^∞ τ^{2k} e^{-π τ} sin(λ τ)/sinh(π τ) dτ`. -/
theorem asympCoeffPlus_eq_integral (lam : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * asympCoeffPlus lam k =
      ∫ τ in Ioi (0 : ℝ),
        τ ^ (2 * k) * Real.exp (-(Real.pi * τ)) *
          (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) := by
  rw [asympCoeffPlus_def, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Absolute integrability of $\tau^m e^{-\pi \tau} \frac{\sin(\lambda \tau)}{\sinh(\pi \tau)}$
on $(0, \infty)$ for every $m \in \mathbb{N}$ and $\lambda \in \mathbb{R}$. -/
theorem integrableOn_pow_mul_exp_neg_pi_mul_sin_div_sinh_Ioi (lam : ℝ) (m : ℕ) :
    IntegrableOn (fun τ : ℝ ↦
        τ ^ m * Real.exp (-(Real.pi * τ)) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioi 0) := by
  have hint := (integrableOn_pow_mul_sin_div_sinh_Ioi lam m).norm
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  have hexp : Real.exp (-(Real.pi * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have heq : τ ^ m * Real.exp (-(Real.pi * τ)) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)) =
      Real.exp (-(Real.pi * τ)) * (τ ^ m * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ))) := by
    ring
  rw [heq, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

/-- Integrability of the integrand defining `asympCoeffPlus`. -/
theorem integrableOn_asympCoeffPlus (lam : ℝ) (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦
        τ ^ (2 * k) * Real.exp (-(Real.pi * τ)) * (Real.sin (lam * τ) / Real.sinh (Real.pi * τ)))
      (Ioi 0) :=
  integrableOn_pow_mul_exp_neg_pi_mul_sin_div_sinh_Ioi lam (2 * k)

/-! ### 2. Evaluation of $\hat{B}_0(\lambda)$ and Geometric Moment Sums -/

private lemma contDiffAt_coth {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    ContDiffAt ℝ m Real.coth x := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  exact (Real.contDiff_cosh.contDiffAt.div Real.contDiff_sinh.contDiffAt hsh).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Real.coth_def t).symm)

private lemma contDiffOn_coth_Ioi (m : ℕ) :
    ContDiffOn ℝ m Real.coth (Ioi 0) := fun _ hx ↦
  (contDiffAt_coth (mem_Ioi.mp hx).ne' m).contDiffWithinAt

private lemma contDiffAt_complex_coth {z : ℂ} (hz : Complex.sinh z ≠ 0) (m : ℕ) :
    ContDiffAt ℂ m Complex.coth z :=
  (Complex.contDiff_cosh.contDiffAt.div Complex.contDiff_sinh.contDiffAt hz).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (Complex.coth_def w).symm)

private lemma complex_sinh_ne_zero_of_re_ne_zero {z : ℂ} (hre : z.re ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h0
  have hn : ‖Complex.exp z‖ = ‖Complex.exp (-z)‖ := by
    rw [Complex.sinh, div_eq_zero_iff] at h0
    rcases h0 with h | h
    · rw [sub_eq_zero.mp h]
    · exact absurd h two_ne_zero
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_eq_exp] at hn
  exact hre (by linarith)

private lemma complex_sinh_ne_zero_of_im_mem_Ioo {z : ℂ}
    (hz : z.im ∈ Ioo 0 Real.pi) : Complex.sinh z ≠ 0 := by
  intro h0
  have him : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
    rw [Complex.sinh, Complex.div_ofNat_im, Complex.sub_im, Complex.exp_im, Complex.exp_im,
      Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.cosh_eq]; ring
  rw [h0, Complex.zero_im] at him
  linarith [mul_pos (Real.cosh_pos z.re) (Real.sin_pos_of_mem_Ioo hz)]

private lemma complex_cosh_eq_coth_mul_sinh_check (y : ℝ) :
    Complex.cot ((Real.pi : ℂ) * (Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)))) =
      -Complex.I * ((Real.coth (y / 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : (Real.pi : ℂ) * (Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))) =
      (((y / 2 : ℝ) : ℂ)) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.coth_def, Complex.ofReal_div]
  by_cases hsh : Real.sinh (y / 2) = 0
  · simp [hsh]
  · have hshC : ((Real.sinh (y / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
    field_simp [hshC]; rw [Complex.I_sq]; ring

/-- Exact evaluation of $\hat{B}_0(\lambda)$: for every $\lambda \ne 0$,
$\hat{B}_0(\lambda) = \frac{1}{2}\bigl(\coth\frac{\lambda}{2} - \frac{2}{\lambda}\bigr)$. -/
theorem asympCoeffPlus_zero {lam : ℝ} (hlam : lam ≠ 0) :
    asympCoeffPlus lam 0 = 1 / 2 * (Real.coth (lam / 2) - 2 / lam) := by
  have hodd : asympCoeffPlus (-lam) 0 = -asympCoeffPlus lam 0 := by
    simp only [asympCoeffPlus_def, pow_zero, one_mul, neg_mul, Real.sin_neg, neg_div,
      mul_neg, integral_neg]
  suffices hpos : ∀ {y : ℝ}, 0 < y →
      asympCoeffPlus y 0 = 1 / 2 * (Real.coth (y / 2) - 2 / y) by
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · have hp := hpos (neg_pos.mpr hlt)
      have hc : Real.coth ((-lam) / 2) = -Real.coth (lam / 2) := by
        rw [neg_div, Real.coth_neg]
      linarith [show (2 : ℝ) / (-lam) = -(2 / lam) by ring]
    · exact absurd rfl hlam
    · exact hpos hgt
  intro y hy
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℕ → ℝ → ℝ := fun n τ ↦
    2 * Real.sin (y * τ) * Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))
  have hG_int (n : ℕ) : Integrable (G n) μ := by
    have hr : 0 < ((2 * n + 2 : ℕ) : ℝ) * Real.pi := by positivity
    have h1 : IntegrableOn
        (fun τ : ℝ ↦ 2 * Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent zero_lt_one
      have hcomp : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ)) *
            (((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ) ^ ((1 : ℝ) - 1)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 : ℝ) - 1)) (c := 0) hr).mpr (by simpa using hg)
      have hcomp' : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ)))
          (Ioi 0) := by simpa using hcomp
      exact hcomp'.const_mul 2
    refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    change |G n τ| ≤ 2 * Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_sin_le_one (y * τ), Real.exp_pos (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))]
  have hG_norm_int (n : ℕ) :
      ∫ τ, ‖G n τ‖ ∂μ ≤ 2 * y / (((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    have hr : 0 < ((2 * n + 2 : ℕ) : ℝ) * Real.pi := by positivity
    have hmaj_int : IntegrableOn
        (fun τ : ℝ ↦ (2 * y) * (τ ^ ((2 : ℝ) - 1) *
          Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ)))) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent two_pos
      have hcomp : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ)) *
            (((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ) ^ ((2 : ℝ) - 1)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((2 : ℝ) - 1)) (c := 0) hr).mpr (by simpa using hg)
      refine IntegrableOn.congr_fun (hcomp.const_mul (2 * y / (((2 * n + 2 : ℕ) : ℝ) * Real.pi)))
        (fun τ _ ↦ ?_) measurableSet_Ioi
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      field_simp [hr.ne']
    have hle : ∀ᵐ τ ∂μ, ‖G n τ‖ ≤ (2 * y) * (τ ^ ((2 : ℝ) - 1) *
        Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      change |G n τ| ≤ _
      dsimp [G]
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two,
        abs_of_pos (Real.exp_pos _), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hsin : |Real.sin (y * τ)| ≤ y * τ := by
        calc |Real.sin (y * τ)| ≤ |y * τ| := Real.abs_sin_le_abs
          _ = y * τ := abs_of_pos (mul_pos hy hτ)
      nlinarith [Real.exp_pos (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))]
    calc ∫ τ, ‖G n τ‖ ∂μ
        ≤ ∫ τ, (2 * y) * (τ ^ ((2 : ℝ) - 1) *
            Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi * τ))) ∂μ :=
          integral_mono_ae (hG_int n).norm hmaj_int hle
      _ = (2 * y) * ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
            Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi) * τ) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring_nf
      _ = 2 * y / (((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
          have hint_eq :
              ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
                  Real.exp (-(((2 * n + 2 : ℕ) : ℝ) * Real.pi) * τ) =
                ∫ τ in Ioi (0 : ℝ), τ ^ ((2 : ℝ) - 1) *
                  Real.exp (-((((2 * n + 2 : ℕ) : ℝ) * Real.pi) * τ)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_; ring_nf
          rw [hint_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hr,
            show Real.Gamma 2 = 1 by
              rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp,
            one_div, Real.inv_rpow hr.le, Real.rpow_two]; ring
  have hsum_norm : Summable fun n : ℕ ↦ ∫ τ, ‖G n τ‖ ∂μ := by
    have hmaj : Summable fun n : ℕ ↦ (2 * y / Real.pi ^ 2) * (1 / ((n : ℝ) ^ (2 : ℝ))) :=
      (Real.summable_one_div_nat_rpow.mpr one_lt_two).mul_left _
    rw [← summable_nat_add_iff 1] at hmaj ⊢
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (hG_norm_int (n + 1)).trans ?_
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hsq_le : (((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 ≤
        (((2 * (n + 1) + 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hn_le 2) (sq_nonneg _)
    rw [Real.rpow_two]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le).trans_eq (by ring)
  have hdom := hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hpoint : ∀ᵐ τ ∂μ, ∑' n : ℕ, G n τ =
      Real.exp (-(Real.pi * τ)) * (Real.sin (y * τ) / Real.sinh (Real.pi * τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hpτ : 0 < Real.pi * τ := mul_pos Real.pi_pos hτ
    have hnorm : ‖Real.exp (-2 * Real.pi * τ)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      (2 * Real.sin (y * τ) * Real.exp (-2 * Real.pi * τ))
    have hG_sum : HasSum (fun n : ℕ ↦ G n τ)
        (2 * Real.sin (y * τ) * Real.exp (-2 * Real.pi * τ) *
          (1 - Real.exp (-2 * Real.pi * τ))⁻¹) := by
      refine hg.congr_fun fun n ↦ ?_
      dsimp [G]
      rw [mul_assoc (2 * Real.sin (y * τ)), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hG_sum.tsum_eq, Real.sinh_eq]
    have h1_ne : 1 - Real.exp (-2 * Real.pi * τ) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith : -2 * Real.pi * τ < 0)).ne'
    have hsh_ne : Real.exp (Real.pi * τ) - Real.exp (-(Real.pi * τ)) ≠ 0 := by
      have := Real.sinh_pos_iff.mpr hpτ; rw [Real.sinh_eq] at this; linarith
    have hexp2 : Real.exp (-2 * Real.pi * τ) = (Real.exp (Real.pi * τ))⁻¹ ^ 2 := by
      rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [Real.exp_neg, hexp2]
    field_simp [(Real.exp_pos (Real.pi * τ)).ne', h1_ne, hsh_ne]
  have hterm (n : ℕ) : ∫ τ, G n τ ∂μ =
      2 * y / ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) := by
    let r : ℝ := ((2 * n + 2 : ℕ) : ℝ) * Real.pi
    have hr : 0 < r := by positivity
    have hc := Complex.integral_cexp_neg_mul_rpow_Ioi (a := 1) zero_lt_one
      (w := (r : ℂ) - Complex.I * (y : ℂ)) (by simp [hr])
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, Complex.Gamma_one,
      Complex.cpow_one] at hc
    have hc_im := congrArg Complex.im hc
    have hinv_im : (1 / ((r : ℂ) - Complex.I * (y : ℂ))).im = y / (r ^ 2 + y ^ 2) := by
      have hzw : ((r : ℂ) - Complex.I * (y : ℂ)) * ((r : ℂ) + Complex.I * (y : ℂ)) =
          (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
        calc ((r : ℂ) - Complex.I * (y : ℂ)) * ((r : ℂ) + Complex.I * (y : ℂ))
            = (r : ℂ) ^ 2 - (Complex.I * Complex.I) * (y : ℂ) ^ 2 := by ring
          _ = (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) := by rw [Complex.I_mul_I]; push_cast; ring
      have hne_denom : (((r ^ 2 + y ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hne_z : (r : ℂ) - Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hzw; exact hne_denom hzw.symm
      have hdiv : 1 / ((r : ℂ) - Complex.I * (y : ℂ)) =
          (((r ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) * ((r : ℂ) + Complex.I * (y : ℂ)) := by
        rw [Complex.ofReal_inv, inv_mul_eq_div, div_eq_div_iff hne_z hne_denom, one_mul,
          mul_comm, hzw]
      rw [hdiv, Complex.im_ofReal_mul]
      simp [div_eq_inv_mul, mul_comm]
    have hint_c : Integrable (fun τ : ℝ ↦ Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)))
        μ := by
      have hreal : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(r * τ))) (Ioi 0) := by
        have hg := Real.GammaIntegral_convergent zero_lt_one
        have hcomp : IntegrableOn
            (fun τ : ℝ ↦ Real.exp (-(r * τ)) * (r * τ) ^ ((1 : ℝ) - 1)) (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff
            (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 : ℝ) - 1))
            (c := 0) hr).mpr (by simpa using hg)
        simpa using hcomp
      refine hreal.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    have him_comm : (∫ τ : ℝ, Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)) ∂μ).im =
        ∫ τ : ℝ, (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_c).symm
    change (∫ τ : ℝ, Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ)) ∂μ).im = _ at hc_im
    rw [him_comm] at hc_im
    have him_pt (τ : ℝ) :
        (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im =
          Real.sin (y * τ) * Real.exp (-(r * τ)) := by
      have hexp : -((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ) =
          ((-(r * τ) : ℝ) : ℂ) + (((y * τ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.im_ofReal_mul]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      ring
    change ∫ τ, 2 * Real.sin (y * τ) * Real.exp (-(r * τ)) ∂μ = 2 * y / (r ^ 2 + y ^ 2)
    simp_rw [mul_assoc 2 (Real.sin _) _, integral_const_mul, ← him_pt]
    change 2 * ∫ τ, (Complex.exp (-((r : ℂ) - Complex.I * (y : ℂ)) * (τ : ℂ))).im ∂μ = _
    rw [hc_im, hinv_im]; ring
  let z₀ : ℂ := Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ))
  have hz₀_re : z₀.re = 0 := by
    dsimp [z₀]
    rw [show Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)) =
      (((y / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hz₀_im : 0 < z₀.im := by
    dsimp [z₀]
    rw [show Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)) =
      (((y / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
    positivity
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz₀_im; exact lt_irrefl 0 hz₀_im
  have hz₀_reg : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have him := congrArg Complex.im hm; simp at him; linarith
  have hz₀_int : ∀ n : ℤ, z₀ ≠ (n : ℂ) := fun n hn ↦ by
    have him := congrArg Complex.im hn; simp at him; linarith
  have h1z₀_reg : ∀ m : ℕ, 1 + z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [Complex.add_re, Complex.one_re, hz₀_re, add_zero, Complex.neg_re, Complex.natCast_re]
      at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1mz₀_reg : ∀ m : ℕ, 1 - z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [Complex.sub_re, Complex.one_re, hz₀_re, sub_zero, Complex.neg_re, Complex.natCast_re]
      at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiff_gauss :=
    (((Complex.summable_gaussSeries (1 + z₀)).hasSum).sub
      (Complex.summable_gaussSeries (1 - z₀)).hasSum).mul_left (1 / (2 * Complex.I * (Real.pi : ℂ)))
  have hdigamma_diff :
      (1 / (2 * Complex.I * (Real.pi : ℂ))) *
        ((∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ)))) -
          (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))))) =
      (((1 / 2 * (Real.coth (y / 2) - 2 / y) : ℝ)) : ℂ) := by
    have he1 := Complex.digamma_eq_gaussSeries h1mz₀_reg
    have he2 := Complex.digamma_eq_gaussSeries h1z₀_reg
    have hsub :
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ)))) -
          (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ)))) =
        Complex.digamma (1 + z₀) - Complex.digamma (1 - z₀) := by
      have h1 : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))) =
          Complex.digamma (1 - z₀) + (Real.eulerMascheroniConstant : ℂ) := by
        linear_combination he1.symm
      have h2 : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ))) =
          Complex.digamma (1 + z₀) + (Real.eulerMascheroniConstant : ℂ) := by
        linear_combination he2.symm
      rw [h1, h2]; ring
    have hadd1 := Complex.digamma_apply_add_one z₀ hz₀_reg
    have hrefl := Complex.digamma_one_sub hz₀_int
    rw [add_comm z₀ 1] at hadd1
    rw [hsub, hadd1, hrefl, one_div]
    have hcot := complex_cosh_eq_coth_mul_sinh_check y
    change Complex.cot ((Real.pi : ℂ) * z₀) = -Complex.I * ((Real.coth (y / 2) : ℝ) : ℂ) at hcot
    have hid : Complex.digamma z₀ + z₀⁻¹ - (Complex.digamma z₀ +
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z₀)) =
        1 / z₀ - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z₀) := by
      rw [one_div]; ring
    rw [hid, hcot]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    dsimp [z₀]
    push_cast
    field_simp [hpi, hyC, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [hdigamma_diff] at hdiff_gauss
  have hre_gauss := Complex.hasSum_re hdiff_gauss
  rw [Complex.ofReal_re] at hre_gauss
  have hgauss_term (n : ℕ) :
      ((1 / (2 * Complex.I * (Real.pi : ℂ))) *
        ((1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ))) -
          (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))))).re =
      2 * y / ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) := by
    suffices hcomplex :
        (1 / (2 * Complex.I * (Real.pi : ℂ))) *
          ((1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ))) -
            (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ)))) =
        (((2 * y / ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2) : ℝ)) : ℂ) by
      rw [hcomplex, Complex.ofReal_re]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz1 : (1 + z₀) + (n : ℂ) =
        (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) / (2 * (Real.pi : ℂ)) := by
      dsimp [z₀]; push_cast; field_simp [hpi]; ring
    have hz2 : (1 - z₀) + (n : ℂ) =
        (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ)) / (2 * (Real.pi : ℂ)) := by
      dsimp [z₀]; push_cast; field_simp [hpi]; ring
    have hprod :
        (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) *
          (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ)) =
        (((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      calc (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) *
            (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ))
          = (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 -
              (Complex.I * Complex.I) * (y : ℂ) ^ 2 := by ring
        _ = (((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
    have hden_ne : (((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hf1_ne : ((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod; exact hden_ne hprod.symm
    have hf2_ne : ((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod; exact hden_ne hprod.symm
    have hdiff_sub :
        (1 / ((n : ℂ) + 1) - 1 / ((1 + z₀) + (n : ℂ))) -
          (1 / ((n : ℂ) + 1) - 1 / ((1 - z₀) + (n : ℂ))) =
        1 / ((1 - z₀) + (n : ℂ)) - 1 / ((1 + z₀) + (n : ℂ)) := by ring
    have hprod' :
        (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) - Complex.I * (y : ℂ)) *
          (((2 * n + 2 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (y : ℂ)) =
        (((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hprod]
    rw [hdiff_sub, hz1, hz2, one_div_div, one_div_div, div_sub_div _ _ hf2_ne hf1_ne, hprod']
    push_cast
    field_simp [hpi, Complex.I_ne_zero, hden_ne]
    ring_nf
  have hsum_terms :
      HasSum (fun n : ℕ ↦ ∫ τ, G n τ ∂μ) (1 / 2 * (Real.coth (y / 2) - 2 / y)) :=
    hre_gauss.congr_fun fun n ↦ (hterm n).trans (hgauss_term n).symm
  rw [asympCoeffPlus_def]
  simp only [mul_zero, pow_zero, one_mul]
  change ∫ τ, Real.exp (-(Real.pi * τ)) * (Real.sin (y * τ) / Real.sinh (Real.pi * τ)) ∂μ = _
  rw [← integral_congr_ae hpoint]
  exact hdom.unique hsum_terms

/-- Non-alternating geometric moment sum of order $0$: for every $\lambda > 0$,
$\sum_{n=0}^\infty e^{-\lambda n} = \frac{1}{\lambda} + \frac{1}{2} + \hat{B}_0(\lambda)$. -/
theorem hasSum_exp_sub_integral_zero {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam * (n : ℝ)))
      (1 / lam + 1 / 2 + asympCoeffPlus lam 0) := by
  have hnorm : ‖Real.exp (-lam)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  have hg := hasSum_geometric_of_norm_lt_one hnorm
  have hval : (1 - Real.exp (-lam))⁻¹ = 1 / lam + 1 / 2 + asympCoeffPlus lam 0 := by
    rw [asympCoeffPlus_zero hlam.ne', Real.coth_def, Real.sinh_eq, Real.cosh_eq]
    set u : ℝ := Real.exp (lam / 2)
    have hu : 0 < u := Real.exp_pos (lam / 2)
    have hm : Real.exp (-(lam / 2)) = u⁻¹ := Real.exp_neg (lam / 2)
    have h2 : Real.exp (-lam) = (u⁻¹) ^ 2 := by
      rw [← hm, sq, ← Real.exp_add]; congr 1; ring
    have h1_ne : 1 - Real.exp (-lam) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
    have hsh_ne : u - u⁻¹ ≠ 0 := by
      have := Real.sinh_pos_iff.mpr (half_pos hlam); rw [Real.sinh_eq] at this; linarith [hm]
    have hu2 : u ^ 2 - 1 ≠ 0 := by
      intro h0
      have : u = 1 := by nlinarith [hu]
      have : u - u⁻¹ = 0 := by rw [this, inv_one, sub_self]
      exact hsh_ne this
    rw [hm, h2, inv_eq_one_div]
    field_simp [hlam.ne', h1_ne, hsh_ne, hu.ne', hu2]
    ring
  rw [← hval]
  refine hg.congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-! ### 3. Hurwitz Zeta, Polygamma, and $\coth$-Derivative Representations for $k \ge 1$ -/

/-- Hurwitz zeta representation of $\hat{B}_k(\lambda)$ (`[GR (3.552.1)]`): for $k \ge 1$ and
$\lambda \in \mathbb{R}$,
$\hat{B}_k(\lambda) = \frac{i (-1)^{k - 1} (2k)!}{(2\pi)^{2k+1}}
\Bigl\{\zeta\bigl(2k + 1, 1 - \frac{i\lambda}{2\pi}\bigr) -
\zeta\bigl(2k + 1, 1 + \frac{i\lambda}{2\pi}\bigr)\Bigr\}$. -/
theorem asympCoeffPlus_eq_hurwitzZetaComplex {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    (asympCoeffPlus lam k : ℂ) =
      (Complex.I * (-1 : ℂ) ^ (k - 1) * ((2 * k).factorial : ℂ) /
          (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
        (hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) := by
  have h1 := integral_cexp_div_sinh_mul_pow_Ioi hk lam (-1)
  have h2 := integral_cexp_div_sinh_mul_pow_Ioi hk lam 1
  have hint_pos (sgn : ℝ) :
      IntegrableOn (fun w : ℝ ↦
          Complex.exp (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k))
        (Ioi 0) := by
    let α : ℝ := (2 * k : ℕ) + 1
    have hb01 : IntegrableOn (fun w : ℝ ↦
        Complex.exp (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
          Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k)) (Ioc 0 1) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w ⟨hw0, hw1⟩
      have hre : (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))).re =
          -w := by
        have h1 : -(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)) =
            ((-w : ℝ) : ℂ) + (((-w * (sgn * lam / Real.pi) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          add_zero]
      rw [norm_mul, norm_div, Complex.norm_exp, hre, ← Complex.ofReal_sinh, Complex.norm_real,
        Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hw0).le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hw0.le]
      have hexp1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hw_le : w ^ (2 * k) ≤ w := by
        calc w ^ (2 * k) = w * w ^ (2 * k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
          _ ≤ w * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hw0.le hw1) hw0.le
          _ = w := mul_one w
      calc Real.exp (-w) / Real.sinh w * w ^ (2 * k)
          ≤ 1 / Real.sinh w * w := mul_le_mul (div_le_div_of_nonneg_right hexp1
            (Real.sinh_pos_iff.mpr hw0).le) hw_le (by positivity) (by positivity)
        _ = w / Real.sinh w := by ring
        _ ≤ 1 := div_le_one_of_le₀ (Real.self_le_sinh_iff.mpr hw0.le)
            (Real.sinh_pos_iff.mpr hw0).le
    have hb1 : IntegrableOn (fun w : ℝ ↦
        Complex.exp (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
          Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k)) (Ioi 1) := by
      let C : ℝ := 2 / (1 - Real.exp (-2))
      have h1e : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hg : IntegrableOn (fun w : ℝ ↦ C * (w ^ (α - 1) * Real.exp (-w))) (Ioi 1) :=
        (IntegrableOn.congr_fun
          ((Real.GammaIntegral_convergent (by dsimp [α]; positivity : 0 < α)).const_mul C)
          (fun w _ ↦ by ring) measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one)
      refine hg.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      have hw0 : 0 < w := zero_lt_one.trans hw
      have hre : (-(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))).re =
          -w := by
        have h1 : -(w : ℂ) * (1 + (sgn : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)) =
            ((-w : ℝ) : ℂ) + (((-w * (sgn * lam / Real.pi) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          add_zero]
      have hsh_ge : Real.exp w * (1 - Real.exp (-2)) / 2 ≤ Real.sinh w := by
        rw [Real.sinh_eq]
        have hle2 : Real.exp (-2 * w) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        have hid : Real.exp w * Real.exp (-2 * w) = Real.exp (-w) := by
          rw [← Real.exp_add]; congr 1; ring
        have hm := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos w).le
        rw [hid] at hm; linarith
      have hexp1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [norm_mul, norm_div, Complex.norm_exp, hre, ← Complex.ofReal_sinh, Complex.norm_real,
        Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hw0).le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hw0.le]
      have hrpow : w ^ (α - 1) = w ^ (2 * k) := by
        dsimp [α]; rw [add_sub_cancel_right, Real.rpow_natCast]
      calc Real.exp (-w) / Real.sinh w * w ^ (2 * k)
          ≤ 1 / (Real.exp w * (1 - Real.exp (-2)) / 2) * w ^ (2 * k) :=
            mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one hexp1
              (div_pos (mul_pos (Real.exp_pos w) h1e) two_pos) hsh_ge) (pow_nonneg hw0.le _)
        _ = C * (w ^ (α - 1) * Real.exp (-w)) := by
            dsimp [C]; rw [hrpow, Real.exp_neg w]
            field_simp [(Real.exp_pos w).ne', h1e.ne']
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hb01.union hb1
  have hsub_int : (1 / (2 * Complex.I)) * (
      (∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k)) -
      (∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k))) =
      ((Real.pi : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * (asympCoeffPlus lam k : ℂ))) := by
    rw [← integral_sub (hint_pos (-1)) (hint_pos 1)]
    have hpt : ∀ w ∈ Ioi (0 : ℝ),
        Complex.exp (-(w : ℂ) * (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
          Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k) -
        Complex.exp (-(w : ℂ) * (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
          Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k) =
        (2 * Complex.I) * (((w ^ (2 * k) * Real.exp (-w) *
          (Real.sin (lam / Real.pi * w) / Real.sinh w) : ℝ)) : ℂ) := by
      intro w _
      have hsin_eq :
          Complex.exp (-(w : ℂ) * (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) -
            Complex.exp (-(w : ℂ) * (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) =
          2 * Complex.I * ((Real.exp (-w) * Real.sin (lam / Real.pi * w) : ℝ) : ℂ) := by
        have he1 : -(w : ℂ) * (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)) =
            ((-w : ℝ) : ℂ) + (((lam / Real.pi * w : ℝ)) : ℂ) * Complex.I := by
          push_cast; ring
        have he2 : -(w : ℂ) * (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ)) =
            ((-w : ℝ) : ℂ) + (((-(lam / Real.pi * w) : ℝ)) : ℂ) * Complex.I := by
          push_cast; ring
        rw [he1, he2, Complex.exp_add_mul_I, Complex.exp_add_mul_I,
          ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [← sub_mul, ← sub_div, hsin_eq, ← Complex.ofReal_sinh]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      ← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_mul]
    have hofReal : (∫ a in Ioi (0 : ℝ),
        (((a ^ (2 * k) * Real.exp (-a) *
          (Real.sin (lam / Real.pi * a) / Real.sinh a) : ℝ)) : ℂ)) =
        (((∫ a in Ioi (0 : ℝ),
          a ^ (2 * k) * Real.exp (-a) *
            (Real.sin (lam / Real.pi * a) / Real.sinh a) : ℝ)) : ℂ) :=
      integral_ofReal
    rw [hofReal]
    have hcomp_pi := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun w : ℝ ↦
        w ^ (2 * k) * Real.exp (-w) * (Real.sin (lam / Real.pi * w) / Real.sinh w))
      0 Real.pi_pos
    simp only [mul_zero, smul_eq_mul] at hcomp_pi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcongr_real :
        ∫ τ in Ioi (0 : ℝ),
            (Real.pi * τ) ^ (2 * k) * Real.exp (-(Real.pi * τ)) *
              (Real.sin (lam / Real.pi * (Real.pi * τ)) / Real.sinh (Real.pi * τ)) =
          Real.pi ^ (2 * k) * ((-1 : ℝ) ^ k * asympCoeffPlus lam k) := by
      rw [asympCoeffPlus_eq_integral, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [mul_pow, show lam / Real.pi * (Real.pi * τ) = lam * τ by field_simp [hpi_ne]]; ring
    rw [hcongr_real] at hcomp_pi
    have hint_w :
        ∫ w in Ioi (0 : ℝ),
            w ^ (2 * k) * Real.exp (-w) * (Real.sin (lam / Real.pi * w) / Real.sinh w) =
          Real.pi ^ (2 * k + 1) * ((-1 : ℝ) ^ k * asympCoeffPlus lam k) := by
      have hmul_pi : Real.pi * (Real.pi ^ (2 * k) * ((-1 : ℝ) ^ k * asympCoeffPlus lam k)) =
          ∫ w in Ioi (0 : ℝ),
            w ^ (2 * k) * Real.exp (-w) * (Real.sin (lam / Real.pi * w) / Real.sinh w) := by
        rw [hcomp_pi, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
      rw [← hmul_pi, pow_succ']; ring
    rw [hint_w]; push_cast; rfl
  have hdiff := congrArg₂ (· - ·) h1 h2
  rw [← mul_sub, ← mul_sub] at hdiff
  have hleft : (1 / (2 * Complex.I)) * (
      (∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k)) -
      (∫ w in Ioi (0 : ℝ),
          Complex.exp (-(w : ℂ) * (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (Real.pi : ℂ))) /
            Complex.sinh (w : ℂ) * (w : ℂ) ^ (2 * k))) =
      (-Complex.I * ((2 * k).factorial : ℂ) / (2 : ℂ) ^ (2 * k + 1)) *
        (hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) := hdiff
  rw [hsub_int] at hleft
  have harg1 : 1 + ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
      1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by push_cast; ring
  have harg2 : 1 + ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
      1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [harg1, harg2] at hleft
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_pow : (Real.pi : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hpi
  have h2_pow : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hk_sign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - 1) = -1 := by
    have hpow : k + (k - 1) = 2 * k - 1 := by omega
    rw [← pow_add, hpow]
    have hodd : Odd (2 * k - 1) := by refine ⟨k - 1, by omega⟩
    exact hodd.neg_one_pow
  have hmul := congrArg ((-1 : ℂ) ^ k * ·) hleft
  rw [mul_left_comm ((-1 : ℂ) ^ k) ((Real.pi : ℂ) ^ (2 * k + 1)),
    ← mul_assoc ((-1 : ℂ) ^ k) ((-1 : ℂ) ^ k), ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul] at hmul
  have hB : (asympCoeffPlus lam k : ℂ) =
      (-1 : ℂ) ^ k * (-Complex.I * ((2 * k).factorial : ℂ) / (2 : ℂ) ^ (2 * k + 1)) *
        (hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          hurwitzZetaComplex (2 * (k : ℂ) + 1)
            (1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) /
        (Real.pi : ℂ) ^ (2 * k + 1) := by
    rw [eq_div_iff hpi_pow, mul_comm, hmul, mul_assoc]
  rw [hB, mul_pow (2 : ℂ) (Real.pi : ℂ)]
  have hsign2 : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [hsign2]
  field_simp [hpi_pow, h2_pow]

/-- Polygamma representation of $\hat{B}_k(\lambda)$: for integer $k \ge 1$ and
$\lambda \in \mathbb{R}$,
$\hat{B}_k(\lambda) = \frac{i (-1)^{k - 1}}{(2\pi)^{2k+1}}
\Bigl\{\psi^{(2k)}\bigl(1 + \frac{i\lambda}{2\pi}\bigr) -
\psi^{(2k)}\bigl(1 - \frac{i\lambda}{2\pi}\bigr)\Bigr\}$. -/
theorem asympCoeffPlus_eq_polygamma {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    (asympCoeffPlus lam k : ℂ) =
      (Complex.I * (-1 : ℂ) ^ (k - 1) / (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
        (Complex.polygamma (2 * k) (1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
          Complex.polygamma (2 * k) (1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)))) := by
  have hz1 : ∀ n : ℕ, (1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) + (n : ℂ) ≠ 0 := by
    intro n h0
    have hre := congrArg Complex.re h0
    have him : (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
      rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
        (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, him, sub_zero,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz2 : ∀ n : ℕ, (1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) + (n : ℂ) ≠ 0 := by
    intro n h0
    have hre := congrArg Complex.re h0
    have him : (Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))).re = 0 := by
      rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
        (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simp only [Complex.add_re, Complex.one_re, him, add_zero, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [asympCoeffPlus_eq_hurwitzZetaComplex hk lam, hurwitzZetaComplex_odd_eq_polygamma hk hz1,
    hurwitzZetaComplex_odd_eq_polygamma hk hz2]
  have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  field_simp [hfac, h2pi]; ring

private lemma complex_sinh_ne_zero_of_re_ne_zero_or_im_Ioo {z : ℂ}
    (h : z.re ≠ 0 ∨ (z ≠ 0 ∧ z.im ∈ Ioo (-Real.pi) Real.pi)) : Complex.sinh z ≠ 0 := by
  intro h0
  have hre : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
    rw [Complex.sinh, Complex.div_ofNat_re, Complex.sub_re, Complex.exp_re z,
      Complex.exp_re (-z), Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.sinh_eq]; ring
  have him : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
    rw [Complex.sinh, Complex.div_ofNat_im, Complex.sub_im, Complex.exp_im z,
      Complex.exp_im (-z), Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.cosh_eq]; ring
  rw [h0, Complex.zero_re] at hre
  rw [h0, Complex.zero_im] at him
  have hch_pos : 0 < Real.cosh z.re := Real.cosh_pos z.re
  have hsin0 : Real.sin z.im = 0 := by nlinarith
  have hcos_ne : Real.cos z.im ≠ 0 := fun hc ↦ by
    have := Real.sin_sq_add_cos_sq z.im; rw [hsin0, hc] at this; norm_num at this
  have hsh0 : Real.sinh z.re = 0 := by
    rcases mul_eq_zero.mp hre.symm with h1 | h2
    · exact h1
    · exact absurd h2 hcos_ne
  have hzre0 : z.re = 0 := Real.sinh_eq_zero.mp hsh0
  rcases h with hz_re | ⟨hz0, hzim⟩
  · exact hz_re hzre0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk0 : k = 0 := by
      have : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
        constructor <;> nlinarith [Real.pi_pos, hzim.1, hzim.2, hk]
      have : (-1 : ℤ) < k ∧ k < 1 := by exact_mod_cast this
      omega
    subst hk0
    have hzim0 : z.im = 0 := by simpa using hk.symm
    exact hz0 (Complex.ext hzre0 hzim0)

private lemma iteratedDeriv_real_coth_eq_complex :
    ∀ m : ℕ, ∀ x : ℝ, x ≠ 0 →
      ((iteratedDeriv m Real.coth x : ℝ) : ℂ) = iteratedDeriv m Complex.coth (x : ℂ) := by
  intro m
  induction m with
  | zero => intro x _; simp [Complex.coth_ofReal]
  | succ m ih =>
    intro x hx
    have hdiff_c : DifferentiableAt ℂ (iteratedDeriv m Complex.coth) (x : ℂ) := by
      let strip : Set ℂ := {z : ℂ | z ≠ 0 ∧ z.im ∈ Ioo (-Real.pi) Real.pi}
      have hop : IsOpen strip :=
        isOpen_ne.inter (isOpen_Ioo.preimage Complex.continuous_im)
      have hsh : ∀ z ∈ strip, Complex.sinh z ≠ 0 := fun z hz ↦
        complex_sinh_ne_zero_of_re_ne_zero_or_im_Ioo (Or.inr hz)
      have hc : ContDiffOn ℂ (m + 1 : ℕ) Complex.coth strip := fun z hz ↦
        (contDiffAt_complex_coth (hsh z hz) (m + 1)).contDiffWithinAt
      have hx_mem : (x : ℂ) ∈ strip := ⟨Complex.ofReal_ne_zero.mpr hx, by simp [Real.pi_pos]⟩
      have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
        exact_mod_cast Nat.lt_succ_self m) hop.uniqueDiffOn
      have hd_at := hd_on.differentiableAt (hop.mem_nhds hx_mem)
      refine hd_at.congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hx_mem] with w hw
      exact (iteratedDerivWithin_of_isOpen hop hw).symm
    have hc_real := hdiff_c.hasDerivAt.comp_ofReal
    have hr_diff : DifferentiableAt ℝ (iteratedDeriv m Real.coth) x := by
      rcases lt_or_gt_of_ne hx with hxlt | hxgt
      · have hc : ContDiffOn ℝ (m + 1 : ℕ) Real.coth (Iio 0) := fun t ht ↦
          (contDiffAt_coth (mem_Iio.mp ht).ne (m + 1)).contDiffWithinAt
        have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
          exact_mod_cast Nat.lt_succ_self m) isOpen_Iio.uniqueDiffOn
        refine (hd_on.differentiableAt (isOpen_Iio.mem_nhds hxlt)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds hxlt] with t ht
        exact (iteratedDerivWithin_of_isOpen isOpen_Iio ht).symm
      · have hc : ContDiffOn ℝ (m + 1 : ℕ) Real.coth (Ioi 0) :=
          contDiffOn_coth_Ioi (m + 1)
        have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
          exact_mod_cast Nat.lt_succ_self m) isOpen_Ioi.uniqueDiffOn
        refine (hd_on.differentiableAt (isOpen_Ioi.mem_nhds hxgt)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hxgt] with t ht
        exact (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).symm
    have hr_real := hr_diff.hasDerivAt.ofReal_comp
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    refine (hr_real.congr_of_eventuallyEq ?_).unique hc_real
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact (ih t ht).symm

private lemma polygamma_diff_imag_plus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≠ 0) :
    Complex.polygamma (2 * k) (1 + Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) -
        Complex.polygamma (2 * k) (1 - Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))) =
      (-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1) *
        (((iteratedDeriv (2 * k) Real.coth (lam / 2) : ℝ) : ℂ) -
          (2 * k).factorial / ((lam / 2 : ℝ) : ℂ) ^ (2 * k + 1)) := by
  let z₀ : ℂ := Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ))
  have hz₀_ne : z₀ ≠ 0 := by
    dsimp [z₀]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hz₀_re : z₀.re = 0 := by
    dsimp [z₀]
    rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
      (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hz₀_im : z₀.im ≠ 0 := by
    dsimp [z₀]
    rw [show Complex.I * (lam : ℂ) / (2 * (Real.pi : ℂ)) =
      (((lam / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.ofReal_re]
    exact div_ne_zero hlam (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hz₀_reg : ∀ n : ℕ, z₀ + (n : ℂ) ≠ 0 := fun n hn ↦ by
    have him := congrArg Complex.im hn; simp [hz₀_im] at him
  have hz₀_int : ∀ n : ℤ, z₀ ≠ (n : ℂ) := fun n hn ↦ by
    have him := congrArg Complex.im hn; simp [hz₀_im] at him
  have hadd := Complex.polygamma_add_one (m := 2 * k) (by omega) hz₀_reg
  have href := polygamma_even_one_sub_sub k hz₀_int
  have hsub : Complex.polygamma (2 * k) (1 + z₀) - Complex.polygamma (2 * k) (1 - z₀) =
      ((2 * k).factorial : ℂ) / z₀ ^ (2 * k + 1) -
        (Real.pi : ℂ) * iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.cot ((Real.pi : ℂ) * w)) z₀ := by
    have hev : (-1 : ℂ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    rw [add_comm z₀ 1] at hadd
    rw [hadd, hev, one_mul]
    linear_combination -href
  change Complex.polygamma (2 * k) (1 + z₀) - Complex.polygamma (2 * k) (1 - z₀) = _
  rw [hsub]
  let U : Set ℂ := {w : ℂ | w.im ≠ 0 ∧ w.re ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage Complex.continuous_im).inter
      (isOpen_Ioo.preimage Complex.continuous_re)
  have hz₀_U : z₀ ∈ U := ⟨hz₀_im, by simp [hz₀_re]; norm_num⟩
  have heq_cot : (fun w : ℂ ↦ Complex.cot ((Real.pi : ℂ) * w)) =ᶠ[𝓝 z₀]
      (fun w : ℂ ↦ -Complex.I * Complex.coth (-Complex.I * (Real.pi : ℂ) * w)) := by
    filter_upwards [hU_open.mem_nhds hz₀_U] with w hw
    have harg : (Real.pi : ℂ) * w = ((-Complex.I * (Real.pi : ℂ) * w) * Complex.I) := by
      calc (Real.pi : ℂ) * w = -(Complex.I * Complex.I) * (Real.pi : ℂ) * w := by
            rw [Complex.I_mul_I]; ring
        _ = (-Complex.I * (Real.pi : ℂ) * w) * Complex.I := by ring
    rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I, Complex.coth_def]
    have hsh_ne : Complex.sinh (-Complex.I * (Real.pi : ℂ) * w) ≠ 0 :=
      complex_sinh_ne_zero_of_re_ne_zero_or_im_Ioo (Or.inl (by
        have h1 : (-Complex.I * (Real.pi : ℂ) * w).re = Real.pi * w.im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [h1]; exact mul_ne_zero Real.pi_ne_zero hw.1))
    field_simp [hsh_ne]; rw [Complex.I_sq]; ring
  rw [heq_cot.iteratedDeriv_eq (2 * k), iteratedDeriv_const_mul_field]
  have hchain : ∀ m : ℕ, ∀ w ∈ U,
      iteratedDeriv m (fun v : ℂ ↦ Complex.coth (-Complex.I * (Real.pi : ℂ) * v)) w =
        (-Complex.I * (Real.pi : ℂ)) ^ m *
          iteratedDeriv m Complex.coth (-Complex.I * (Real.pi : ℂ) * w) := by
    intro m
    induction m with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      let strip : Set ℂ := {u : ℂ | u.re ≠ 0 ∧ u.im ∈ Ioo (-Real.pi) Real.pi}
      have hop_strip : IsOpen strip :=
        (isOpen_ne.preimage Complex.continuous_re).inter
          (isOpen_Ioo.preimage Complex.continuous_im)
      have hu_mem : ∀ v ∈ U, -Complex.I * (Real.pi : ℂ) * v ∈ strip := by
        intro v ⟨hv_im, hv_re⟩
        refine ⟨?_, ?_⟩
        · have : (-Complex.I * (Real.pi : ℂ) * v).re = Real.pi * v.im := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [this]; exact mul_ne_zero Real.pi_ne_zero hv_im
        · have : (-Complex.I * (Real.pi : ℂ) * v).im = -Real.pi * v.re := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [this]; constructor <;> nlinarith [Real.pi_pos, hv_re.1, hv_re.2]
      have hsh_strip : ∀ u ∈ strip, Complex.sinh u ≠ 0 := fun u ⟨hu_re, _⟩ ↦
        complex_sinh_ne_zero_of_re_ne_zero_or_im_Ioo (Or.inl hu_re)
      have hdiff_m : DifferentiableAt ℂ (iteratedDeriv m Complex.coth)
          (-Complex.I * (Real.pi : ℂ) * w) := by
        have hc : ContDiffOn ℂ (m + 1 : ℕ) Complex.coth strip := fun u hu ↦
          (contDiffAt_complex_coth (hsh_strip u hu) (m + 1)).contDiffWithinAt
        have hd_on := hc.differentiableOn_iteratedDerivWithin (m := m) (by
          exact_mod_cast Nat.lt_succ_self m) hop_strip.uniqueDiffOn
        have hd_at := hd_on.differentiableAt (hop_strip.mem_nhds (hu_mem w hw))
        refine hd_at.congr_of_eventuallyEq ?_
        filter_upwards [hop_strip.mem_nhds (hu_mem w hw)] with u hu
        exact (iteratedDerivWithin_of_isOpen hop_strip hu).symm
      have haff : HasDerivAt (fun v : ℂ ↦ -Complex.I * (Real.pi : ℂ) * v)
          (-Complex.I * (Real.pi : ℂ)) w := by
        simpa using (hasDerivAt_id' w).const_mul (-Complex.I * (Real.pi : ℂ))
      have hd_comp :=
        ((hdiff_m.hasDerivAt.comp w haff).const_mul ((-Complex.I * (Real.pi : ℂ)) ^ m))
      have hev : (iteratedDeriv m fun v : ℂ ↦ Complex.coth (-Complex.I * (Real.pi : ℂ) * v)) =ᶠ[𝓝 w]
          (fun v : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
            iteratedDeriv m Complex.coth (-Complex.I * (Real.pi : ℂ) * v)) := by
        filter_upwards [hU_open.mem_nhds hw] with v hv
        exact ih v hv
      have hcomp_eq : (fun v : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
          iteratedDeriv m Complex.coth (-Complex.I * (Real.pi : ℂ) * v)) =
          (fun y : ℂ ↦ (-Complex.I * (Real.pi : ℂ)) ^ m *
            (iteratedDeriv m Complex.coth ∘
              fun v : ℂ ↦ -Complex.I * (Real.pi : ℂ) * v) y) := rfl
      rw [iteratedDeriv_succ, hev.deriv_eq, hcomp_eq, hd_comp.deriv, iteratedDeriv_succ, pow_succ]
      ring
  rw [hchain (2 * k) z₀ hz₀_U]
  have harg_z₀ : -Complex.I * (Real.pi : ℂ) * z₀ = ((lam / 2 : ℝ) : ℂ) := by
    dsimp [z₀]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
    ring_nf; rw [Complex.I_sq]; ring
  rw [harg_z₀,
    ← iteratedDeriv_real_coth_eq_complex (2 * k) (lam / 2) (div_ne_zero hlam two_ne_zero),
    mul_pow, pow_mul (-Complex.I), show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
  have hz₀_pow : z₀ ^ (2 * k + 1) =
      (-1 : ℂ) ^ k * Complex.I * (((lam / 2 : ℝ) : ℂ) / (Real.pi : ℂ)) ^ (2 * k + 1) := by
    have hz₀_eq : z₀ = Complex.I * (((lam / 2 : ℝ) : ℂ) / (Real.pi : ℂ)) := by
      dsimp [z₀]; push_cast; ring
    rw [hz₀_eq, mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
  rw [hz₀_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlam2 : (((lam / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hlam two_ne_zero)
  have hsign : (-1 : ℂ) ^ (k * 2) = 1 := by
    rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  rw [div_pow]
  field_simp [hpi, hlam2, Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq, hsign]; ring

/-- Derivative representation of $\hat{B}_k(\lambda)$: for every $k \in \mathbb{N}$ and
$\lambda \ne 0$,
$\hat{B}_k(\lambda) = \frac{1}{2^{2k+1}} \Bigl\{\bigl(\frac{\mathrm{d}^{2k}}{\mathrm{d}x^{2k}}
\coth x\bigr)_{x=\lambda/2} - \frac{(2k)!}{(\lambda/2)^{2k+1}}\Bigr\}$. -/
theorem asympCoeffPlus_eq_iteratedDeriv_coth {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    asympCoeffPlus lam k =
      1 / (2 : ℝ) ^ (2 * k + 1) *
        (iteratedDeriv (2 * k) Real.coth (lam / 2) -
          ((2 * k).factorial : ℝ) / (lam / 2) ^ (2 * k + 1)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [asympCoeffPlus_zero hlam]
    simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, pow_one,
      iteratedDeriv_zero, one_div]
    ring
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hc := asympCoeffPlus_eq_polygamma hk lam
    rw [polygamma_diff_imag_plus hk hlam] at hc
    have hsign_k : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ k = -1 := by
      have : (k - 1) + k = 2 * k - 1 := by omega
      rw [← pow_add, this]
      exact Odd.neg_one_pow ⟨k - 1, by omega⟩
    have hrhs :
        (Complex.I * (-1 : ℂ) ^ (k - 1) / (2 * (Real.pi : ℂ)) ^ (2 * k + 1)) *
          ((-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1) *
            (((iteratedDeriv (2 * k) Real.coth (lam / 2) : ℝ) : ℂ) -
              (2 * k).factorial / ((lam / 2 : ℝ) : ℂ) ^ (2 * k + 1))) =
          ((1 / (2 : ℝ) ^ (2 * k + 1) *
            (iteratedDeriv (2 * k) Real.coth (lam / 2) -
              ((2 * k).factorial : ℝ) / (lam / 2) ^ (2 * k + 1)) : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ^ (2 * k + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h2 : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [mul_pow (2 : ℂ) (Real.pi : ℂ)]
      have hpref : (Complex.I * (-1 : ℂ) ^ (k - 1) /
          ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1))) *
          ((-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1)) =
          1 / (2 : ℂ) ^ (2 * k + 1) := by
        calc (Complex.I * (-1 : ℂ) ^ (k - 1) /
              ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1))) *
              ((-1 : ℂ) ^ k * Complex.I * (Real.pi : ℂ) ^ (2 * k + 1))
            = (Complex.I * Complex.I) * ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ k) *
                (Real.pi : ℂ) ^ (2 * k + 1) /
                ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1)) := by ring
          _ = (Real.pi : ℂ) ^ (2 * k + 1) /
                ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1)) := by
              rw [Complex.I_mul_I, hsign_k]; ring
          _ = 1 / (2 : ℂ) ^ (2 * k + 1) := by field_simp [hpi, h2]
      rw [← mul_assoc, hpref]
      push_cast
      rfl
    rw [hrhs] at hc
    exact Complex.ofReal_injective hc

private lemma hasSum_pow_mul_exp_eq_iteratedDeriv_coth :
    ∀ m : ℕ, 1 ≤ m → ∀ {lam : ℝ}, 0 < lam →
      HasSum (fun n : ℕ ↦ (-(n : ℝ)) ^ m * Real.exp (-lam * (n : ℝ)))
        ((1 / 2 : ℝ) ^ (m + 1) * iteratedDeriv m Real.coth (lam / 2)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ j ih =>
    intro lam hlam
    let a := lam / 2
    have ha : 0 < a := half_pos hlam
    rcases eq_or_ne j 0 with rfl | hj
    · let g : ℕ → ℝ → ℝ := fun n y ↦ Real.exp (-y * (n : ℝ))
      let g' : ℕ → ℝ → ℝ := fun n y ↦ (-(n : ℝ)) * Real.exp (-y * (n : ℝ))
      let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 1 * Real.exp (-a * (n : ℝ))
      have hu : Summable u := Real.summable_pow_mul_exp_neg_nat_mul 1 ha
      have hg_deriv : ∀ n y, y ∈ Ioi a → HasDerivAt (g n) (g' n y) y := by
        intro n y _
        exact (((hasDerivAt_id' y).neg.mul_const (n : ℝ)).exp).congr_deriv (by dsimp [g']; ring)
      have hg_bound : ∀ n y, y ∈ Ioi a → ‖g' n y‖ ≤ u n := by
        intro n y hy
        change |g' n y| ≤ u n
        dsimp [g', u]
        rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
          abs_of_pos (Real.exp_pos _), pow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) n]))
          (Nat.cast_nonneg n)
      have hlam_mem : lam ∈ Ioi a := by change lam / 2 < lam; linarith
      have hg0 : Summable fun n ↦ g n lam := (hasSum_exp_sub_integral_zero hlam).summable
      have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
        hg_deriv hg_bound hlam_mem hg0 hlam_mem
      have hd_rhs : HasDerivAt (fun y : ℝ ↦ 1 / 2 + 1 / 2 * Real.coth (y / 2))
          ((1 / 2 : ℝ) ^ 2 * iteratedDeriv 1 Real.coth (lam / 2)) lam := by
        have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) lam := by
          simpa using (hasDerivAt_id' lam).div_const 2
        have ht : HasDerivAt Real.coth (deriv Real.coth (lam / 2)) (lam / 2) :=
          (Real.hasDerivAt_coth (half_pos hlam).ne').congr_deriv
            (Real.deriv_coth (half_pos hlam).ne').symm
        refine (((ht.comp lam hlin).const_mul (1 / 2)).const_add (1 / 2)).congr_deriv ?_
        rw [iteratedDeriv_one]; ring
      have heq_on : (fun y : ℝ ↦ ∑' n, g n y) =ᶠ[𝓝 lam]
          (fun y : ℝ ↦ 1 / 2 + 1 / 2 * Real.coth (y / 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hlam] with y hy
        rw [(hasSum_exp_sub_integral_zero hy).tsum_eq, asympCoeffPlus_zero hy.ne']
        ring
      have hval := (hd_tsum.congr_of_eventuallyEq heq_on.symm).unique hd_rhs
      have hsum_g' : Summable fun n ↦ g' n lam :=
        .of_norm_bounded hu fun n ↦ hg_bound n lam hlam_mem
      rw [← hval]
      exact hsum_g'.hasSum.congr_fun fun n ↦ by dsimp [g']; rw [pow_one]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have ih_j := fun {y : ℝ} (hy : 0 < y) ↦ ih hj1 hy
      let g : ℕ → ℝ → ℝ := fun n y ↦ (-(n : ℝ)) ^ j * Real.exp (-y * (n : ℝ))
      let g' : ℕ → ℝ → ℝ := fun n y ↦ (-(n : ℝ)) ^ (j + 1) * Real.exp (-y * (n : ℝ))
      let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (j + 1) * Real.exp (-a * (n : ℝ))
      have hu : Summable u := Real.summable_pow_mul_exp_neg_nat_mul (j + 1) ha
      have hg_deriv : ∀ n y, y ∈ Ioi a → HasDerivAt (g n) (g' n y) y := by
        intro n y _
        exact ((((hasDerivAt_id' y).neg.mul_const (n : ℝ)).exp).const_mul
          ((-(n : ℝ)) ^ j)).congr_deriv (by dsimp [g']; rw [pow_succ]; ring)
      have hg_bound : ∀ n y, y ∈ Ioi a → ‖g' n y‖ ≤ u n := by
        intro n y hy
        change |g' n y| ≤ u n
        dsimp [g', u]
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) n]))
          (pow_nonneg (Nat.cast_nonneg n) _)
      have hlam_mem : lam ∈ Ioi a := by change lam / 2 < lam; linarith
      have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
        hg_deriv hg_bound hlam_mem (ih_j hlam).summable hlam_mem
      have hd_rhs : HasDerivAt
          (fun y : ℝ ↦ (1 / 2 : ℝ) ^ (j + 1) * iteratedDeriv j Real.coth (y / 2))
          ((1 / 2 : ℝ) ^ (j + 2) * iteratedDeriv (j + 1) Real.coth (lam / 2)) lam := by
        have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) lam := by
          simpa using (hasDerivAt_id' lam).div_const 2
        have ht : DifferentiableAt ℝ (iteratedDeriv j Real.coth) (lam / 2) := by
          have hc := contDiffOn_coth_Ioi (j + 1)
          have hd_on := hc.differentiableOn_iteratedDerivWithin (m := j) (by
            exact_mod_cast Nat.lt_succ_self j) isOpen_Ioi.uniqueDiffOn
          refine (hd_on.differentiableAt (isOpen_Ioi.mem_nhds ha)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds ha] with y hy
          exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm
        refine ((ht.hasDerivAt.comp lam hlin).const_mul ((1 / 2 : ℝ) ^ (j + 1))).congr_deriv ?_
        rw [iteratedDeriv_succ, pow_succ ((1 / 2 : ℝ)) (j + 1)]; ring
      have heq_on : (fun y : ℝ ↦ ∑' n, g n y) =ᶠ[𝓝 lam]
          (fun y : ℝ ↦ (1 / 2 : ℝ) ^ (j + 1) * iteratedDeriv j Real.coth (y / 2)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hlam] with y hy
        exact (ih_j hy).tsum_eq
      have hval := (hd_tsum.congr_of_eventuallyEq heq_on.symm).unique hd_rhs
      have hsum_g' : Summable fun n ↦ g' n lam :=
        .of_norm_bounded hu fun n ↦ hg_bound n lam hlam_mem
      rw [← hval]
      exact hsum_g'.hasSum

/-- Non-alternating exponential-moment sum of order $2k$: for every $k \ge 1$ and $\lambda > 0$,
$\sum_{n=0}^\infty n^{2k} e^{-\lambda n} = \frac{(2k)!}{\lambda^{2k+1}} + \hat{B}_k(\lambda)$. -/
theorem hasSum_pow_even_mul_exp_eq_asympCoeffPlus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)))
      (((2 * k).factorial : ℝ) / lam ^ (2 * k + 1) + asympCoeffPlus lam k) := by
  have hs := hasSum_pow_mul_exp_eq_iteratedDeriv_coth (2 * k) (by omega) hlam
  have hs' : HasSum (fun n : ℕ ↦ (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ)))
      ((1 / 2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.coth (lam / 2)) := by
    refine hs.congr_fun fun n ↦ ?_
    rw [show (-(n : ℝ)) ^ (2 * k) = (n : ℝ) ^ (2 * k) by rw [pow_mul, neg_sq, ← pow_mul]]
  have hrhs : (1 / 2 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k) Real.coth (lam / 2) =
      ((2 * k).factorial : ℝ) / lam ^ (2 * k + 1) + asympCoeffPlus lam k := by
    rw [asympCoeffPlus_eq_iteratedDeriv_coth hlam.ne', one_div_pow, one_div]
    rw [div_pow]; field_simp [hlam.ne']; ring
  rwa [← hrhs]

/-- Exact Euler-Maclaurin excess identity for geometric moments: for $k \ge 1$ and $\lambda > 0$,
$\sum_{n=0}^\infty n^{2k} e^{-\lambda n} - \int_0^\infty t^{2k} e^{-\lambda t}\,\mathrm{d}t =
\hat{B}_k(\lambda)$. -/
theorem tsum_pow_even_mul_exp_sub_integral {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, (n : ℝ) ^ (2 * k) * Real.exp (-lam * (n : ℝ))) -
        (∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-lam * t)) =
      asympCoeffPlus lam k := by
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-lam * t) =
      ((2 * k).factorial : ℝ) / lam ^ (2 * k + 1) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1) hlam
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-lam * t) =
        ∫ t in Ioi (0 : ℝ), t ^ ((((2 * k : ℕ) : ℝ) + 1) - 1) * Real.exp (-(lam * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
    rw [hcongr, h1, Real.Gamma_nat_eq_factorial,
      show (((2 * k : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div, inv_pow]
    ring
  rw [hint, (hasSum_pow_even_mul_exp_eq_asympCoeffPlus hk hlam).tsum_eq]
  ring

/-! ### 4. Explicit Closed Forms for $\hat{B}_0(\lambda), \dots, \hat{B}_4(\lambda)$ -/

private lemma hasDerivAt_coth_poly_step
    (f : ℝ → ℝ) (f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (b : ℕ) (hb : 1 ≤ b)
    {x : ℝ} (hx : x ≠ 0) (P Q : Polynomial ℝ)
    (hP : ∀ t, f t = P.eval (Real.cosh t))
    (hQ : ∀ t, f' t = Q.eval (Real.cosh t) * Real.sinh t) :
    HasDerivAt (fun t : ℝ ↦ f t / Real.sinh t ^ b)
      (((Q.eval (Real.cosh x) * (Real.cosh x ^ 2 - 1) -
          (b : ℝ) * Real.cosh x * P.eval (Real.cosh x))) / Real.sinh x ^ (b + 1)) x := by
  have hsh_ne : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ b)
      ((b : ℝ) * Real.sinh x ^ (b - 1) * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).pow b
  have hd := (hf x).div hd_den (pow_ne_zero b hsh_ne)
  refine hd.congr_deriv ?_
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hpow_b : Real.sinh x ^ b = Real.sinh x ^ (b - 1) * Real.sinh x := by
    conv_lhs => rw [← hb1, pow_succ]
  have hpow_b1 : Real.sinh x ^ (b + 1) = Real.sinh x ^ b * Real.sinh x := pow_succ _ _
  have hid : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq x
  rw [hP x, hQ x]
  field_simp [hsh_ne]
  rw [hpow_b1, hpow_b]
  calc (Q.eval (Real.cosh x) * Real.sinh x * (Real.sinh x ^ (b - 1) * Real.sinh x) -
          P.eval (Real.cosh x) * (b : ℝ) * Real.sinh x ^ (b - 1) * Real.cosh x) *
        (Real.sinh x ^ (b - 1) * Real.sinh x * Real.sinh x)
      = (Real.sinh x ^ (b - 1) * Real.sinh x) ^ 2 *
          (Q.eval (Real.cosh x) * Real.sinh x ^ 2 -
            P.eval (Real.cosh x) * (b : ℝ) * Real.cosh x) := by ring
    _ = (Real.sinh x ^ (b - 1) * Real.sinh x) ^ 2 *
          (Q.eval (Real.cosh x) * (Real.cosh x ^ 2 - 1) -
            P.eval (Real.cosh x) * (b : ℝ) * Real.cosh x) := by rw [hid]

private lemma hasDerivAt_cosh_poly (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (Real.cosh t))
      (P.derivative.eval (Real.cosh x) * Real.sinh x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ (p + q).eval (Real.cosh t)) =
        (fun t : ℝ ↦ p.eval (Real.cosh t) + q.eval (Real.cosh t)) := by
      ext t; simp [Polynomial.eval_add]
    rw [heq]
    exact (hp.add hq).congr_deriv (by rw [Polynomial.derivative_add, Polynomial.eval_add, add_mul])
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hasDerivAt_const]
    · have hp := ((Real.hasDerivAt_cosh x).pow n).const_mul a
      refine hp.congr_deriv ?_
      ring

private lemma hasDerivAt_poly_cosh_div_sinh_pow (P : Polynomial ℝ) (b : ℕ) (hb : 1 ≤ b)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ P.eval (Real.cosh t) / Real.sinh t ^ b)
      (((Polynomial.X ^ 2 - 1) * P.derivative - (b : ℝ) • Polynomial.X * P).eval (Real.cosh x) /
        Real.sinh x ^ (b + 1)) x := by
  have hd := hasDerivAt_coth_poly_step (fun t ↦ P.eval (Real.cosh t))
    (fun t ↦ P.derivative.eval (Real.cosh t) * Real.sinh t) (hasDerivAt_cosh_poly P)
    b hb hx P P.derivative (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]
  ring

private def cothDerivPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | m + 1 =>
      (Polynomial.X ^ 2 - 1) * (cothDerivPoly m).derivative -
        ((m + 1 : ℕ) : ℝ) • Polynomial.X * cothDerivPoly m

private lemma iteratedDeriv_coth_eq_poly (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv m Real.coth x =
      (cothDerivPoly m).eval (Real.cosh x) / Real.sinh x ^ (m + 1) := by
  induction m generalizing x with
  | zero => simp [cothDerivPoly, Real.coth_def]
  | succ m ih =>
    have hev : iteratedDeriv m Real.coth =ᶠ[𝓝 x]
        fun t : ℝ ↦ (cothDerivPoly m).eval (Real.cosh t) / Real.sinh t ^ (m + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq,
      (hasDerivAt_poly_cosh_div_sinh_pow (cothDerivPoly m) (m + 1) (by omega) hx).deriv]
    rfl

private lemma eval_cothDerivPoly_step (m : ℕ) (P : Polynomial ℝ)
    (hP : ∀ s : ℝ, (cothDerivPoly m).eval s = P.eval s) :
    ∀ s : ℝ, (cothDerivPoly (m + 1)).eval s =
      (s ^ 2 - 1) * P.derivative.eval s - ((m + 1 : ℕ) : ℝ) * s * P.eval s := by
  have heq : cothDerivPoly m = P := Polynomial.funext fun s ↦ hP s
  intro s
  simp only [cothDerivPoly, heq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]

private lemma cothDerivPoly_eval_1 (s : ℝ) :
    (cothDerivPoly 1).eval s = (-Polynomial.C (1 : ℝ)).eval s := by
  have := eval_cothDerivPoly_step 0 Polynomial.X (fun t ↦ by simp [cothDerivPoly]) s
  simp only [Polynomial.derivative_X, Polynomial.eval_one, mul_one,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C] at this ⊢
  rw [this]; push_cast; ring

private lemma cothDerivPoly_eval_2 (s : ℝ) :
    (cothDerivPoly 2).eval s = (Polynomial.C (2 : ℝ) * Polynomial.X).eval s := by
  have := eval_cothDerivPoly_step 1 (-Polynomial.C (1 : ℝ)) cothDerivPoly_eval_1 s
  simp only [Polynomial.derivative_neg, Polynomial.derivative_C, neg_zero,
    Polynomial.eval_zero, mul_zero, zero_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this ⊢
  rw [this]; push_cast; ring

private lemma cothDerivPoly_eval_3 (s : ℝ) :
    (cothDerivPoly 3).eval s =
      (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (2 : ℝ))).eval s := by
  have := eval_cothDerivPoly_step 2 (Polynomial.C (2 : ℝ) * Polynomial.X) cothDerivPoly_eval_2 s
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma cothDerivPoly_eval_4 (s : ℝ) :
    (cothDerivPoly 4).eval s =
      (Polynomial.C (16 : ℝ) * Polynomial.X + Polynomial.C (8 : ℝ) * Polynomial.X ^ 3).eval s := by
  have := eval_cothDerivPoly_step 3
    (-(Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (2 : ℝ))) cothDerivPoly_eval_3 s
  simp only [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma cothDerivPoly_eval_5 (s : ℝ) :
    (cothDerivPoly 5).eval s =
      (-(Polynomial.C (88 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℝ) * Polynomial.X ^ 4 +
        Polynomial.C (16 : ℝ))).eval s := by
  have := eval_cothDerivPoly_step 4
    (Polynomial.C (16 : ℝ) * Polynomial.X + Polynomial.C (8 : ℝ) * Polynomial.X ^ 3)
    cothDerivPoly_eval_4 s
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    mul_one, Polynomial.derivative_X_pow, Polynomial.eval_neg, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at this ⊢
  rw [this]; push_cast; ring

private lemma cothDerivPoly_eval_6 (s : ℝ) :
    (cothDerivPoly 6).eval s =
      (Polynomial.C (272 : ℝ) * Polynomial.X + Polynomial.C (416 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (32 : ℝ) * Polynomial.X ^ 5).eval s := by
  have := eval_cothDerivPoly_step 5
    (-(Polynomial.C (88 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (16 : ℝ) * Polynomial.X ^ 4 +
      Polynomial.C (16 : ℝ))) cothDerivPoly_eval_5 s
  simp only [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at this ⊢
  rw [this]; norm_num; ring

private lemma cothDerivPoly_eval_7 (s : ℝ) :
    (cothDerivPoly 7).eval s =
      (-(Polynomial.C (1824 : ℝ) * Polynomial.X ^ 4 + Polynomial.C (2880 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (64 : ℝ) * Polynomial.X ^ 6 + Polynomial.C (272 : ℝ))).eval s := by
  have := eval_cothDerivPoly_step 6
    (Polynomial.C (272 : ℝ) * Polynomial.X + Polynomial.C (416 : ℝ) * Polynomial.X ^ 3 +
      Polynomial.C (32 : ℝ) * Polynomial.X ^ 5) cothDerivPoly_eval_6 s
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    mul_one, Polynomial.derivative_X_pow, Polynomial.eval_neg, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at this ⊢
  rw [this]; norm_num; ring

private lemma cothDerivPoly_eval_8 (s : ℝ) :
    (cothDerivPoly 8).eval s =
      (Polynomial.C (7936 : ℝ) * Polynomial.X + Polynomial.C (24576 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (7680 : ℝ) * Polynomial.X ^ 5 +
        Polynomial.C (128 : ℝ) * Polynomial.X ^ 7).eval s := by
  have := eval_cothDerivPoly_step 7
    (-(Polynomial.C (1824 : ℝ) * Polynomial.X ^ 4 + Polynomial.C (2880 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (64 : ℝ) * Polynomial.X ^ 6 + Polynomial.C (272 : ℝ))) cothDerivPoly_eval_7 s
  simp only [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at this ⊢
  rw [this]; norm_num; ring

/-- Explicit closed form of $\hat{B}_1(\lambda)$ for $\lambda \ne 0$: with $x = \lambda / 2$,
$\hat{B}_1(\lambda) = \frac{1}{4}\bigl(\frac{\cosh x}{\sinh^3 x} - \frac{1}{x^3}\bigr)$. -/
theorem asympCoeffPlus_one {lam : ℝ} (hlam : lam ≠ 0) :
    asympCoeffPlus lam 1 =
      (1 / 4 : ℝ) * (Real.cosh (lam / 2) / Real.sinh (lam / 2) ^ 3 - 1 / (lam / 2) ^ 3) := by
  rw [asympCoeffPlus_eq_iteratedDeriv_coth hlam,
    iteratedDeriv_coth_eq_poly 2 (div_ne_zero hlam two_ne_zero), cothDerivPoly_eval_2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num [Nat.factorial]; ring

/-- Explicit closed form of $\hat{B}_2(\lambda)$ for $\lambda \ne 0$: with $x = \lambda / 2$,
$\hat{B}_2(\lambda) = \frac{1}{4}\bigl(\frac{\cosh x}{\sinh^5 x}(2 + \cosh^2 x) -
\frac{3}{x^5}\bigr)$. -/
theorem asympCoeffPlus_two {lam : ℝ} (hlam : lam ≠ 0) :
    asympCoeffPlus lam 2 =
      (1 / 4 : ℝ) * (Real.cosh (lam / 2) / Real.sinh (lam / 2) ^ 5 *
        (2 + Real.cosh (lam / 2) ^ 2) - 3 / (lam / 2) ^ 5) := by
  rw [asympCoeffPlus_eq_iteratedDeriv_coth hlam,
    iteratedDeriv_coth_eq_poly 4 (div_ne_zero hlam two_ne_zero), cothDerivPoly_eval_4]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  norm_num [Nat.factorial]; ring

/-- Explicit closed form of $\hat{B}_3(\lambda)$ for $\lambda \ne 0$: with $x = \lambda / 2$,
$\hat{B}_3(\lambda) = \frac{1}{8}\bigl(\frac{\cosh x}{\sinh^7 x}(17 + 26\cosh^2 x +
2\cosh^4 x) - \frac{45}{x^7}\bigr)$. -/
theorem asympCoeffPlus_three {lam : ℝ} (hlam : lam ≠ 0) :
    asympCoeffPlus lam 3 =
      (1 / 8 : ℝ) * (Real.cosh (lam / 2) / Real.sinh (lam / 2) ^ 7 *
        (17 + 26 * Real.cosh (lam / 2) ^ 2 + 2 * Real.cosh (lam / 2) ^ 4) -
        45 / (lam / 2) ^ 7) := by
  rw [asympCoeffPlus_eq_iteratedDeriv_coth hlam,
    iteratedDeriv_coth_eq_poly 6 (div_ne_zero hlam two_ne_zero), cothDerivPoly_eval_6]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  norm_num [Nat.factorial]; ring

/-- Explicit closed form of $\hat{B}_4(\lambda)$ for $\lambda \ne 0$: with $x = \lambda / 2$,
$\hat{B}_4(\lambda) = \frac{1}{4}\bigl(\frac{\cosh x}{\sinh^9 x}(62 + 192\cosh^2 x +
60\cosh^4 x + \cosh^6 x) - \frac{315}{x^9}\bigr)$. -/
theorem asympCoeffPlus_four {lam : ℝ} (hlam : lam ≠ 0) :
    asympCoeffPlus lam 4 =
      (1 / 4 : ℝ) * (Real.cosh (lam / 2) / Real.sinh (lam / 2) ^ 9 *
        (62 + 192 * Real.cosh (lam / 2) ^ 2 + 60 * Real.cosh (lam / 2) ^ 4 +
          Real.cosh (lam / 2) ^ 6) - 315 / (lam / 2) ^ 9) := by
  rw [asympCoeffPlus_eq_iteratedDeriv_coth hlam,
    iteratedDeriv_coth_eq_poly 8 (div_ne_zero hlam two_ne_zero), cothDerivPoly_eval_8]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  norm_num [Nat.factorial]; ring

end Papers.arxiv_2111_09623

end
