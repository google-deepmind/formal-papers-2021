module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_01352.SandwichModel
public import Papers.arxiv_2107_01352.Transforms

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kac--Murdock--Szegő Spectral Symbol, Limiting Measure, and Closed-Form $\chi$-Transform

Formalization of the exponential-decay autocorrelation $\chi$-transform of Section IV.C of Z. Burda
and A. Jarosz, *"Cleaning large-dimensional covariance matrices for correlated samples"*
(`arXiv:2107.01352`, DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms:
1. Auxiliary hyperbolic parameter $\gamma(\tau) = \coth(1 / \tau)$, Poisson-kernel representation
   of the Szegő spectral symbol $g_\tau(\theta) = (\gamma(\tau) - \sqrt{\gamma(\tau)^2 - 1}
   \cos\theta)^{-1}$, and exact Fourier-cosine autocorrelation recovery
   $(2\pi)^{-1} \int_0^{2\pi} g_\tau(\theta) \cos(k\theta)\,d\theta = e^{-k / \tau}$.
2. Limiting KMS spectral probability measure `kmsSpectralMeasure`, compact support bounds, unit
   mean `measureMoment_kmsSpectralMeasure_one`, and `hasCompactNonzeroMean_kmsSpectralMeasure`.
3. Literal closed-form formula `expDecayChiLiteral` (Eq. (54)) and origin-analytic
   continuation `expDecayChi`, agreement on the right half-plane $\mathrm{Re}\,z > 0$, analytic
   continuation of $\psi_{\rho_{\mathrm{KMS}}}$ via identity theorem on balls, and exact equality
   `eventually_chiTransform_kmsSpectralMeasure` near $0$.

## Main declarations

* `Papers.arxiv_2107_01352.kmsGamma`, `Papers.arxiv_2107_01352.kmsGamma_two_div_log_two`,
  `Papers.arxiv_2107_01352.kmsSymbol`, `Papers.arxiv_2107_01352.integral_kmsSymbol_mul_cos`.
* `Papers.arxiv_2107_01352.kmsSpectralMeasure`,
  `Papers.arxiv_2107_01352.measureMoment_kmsSpectralMeasure_one`,
  `Papers.arxiv_2107_01352.hasCompactNonzeroMean_kmsSpectralMeasure`.
* `Papers.arxiv_2107_01352.expDecayChiLiteral`, `Papers.arxiv_2107_01352.expDecayChi`,
  `Papers.arxiv_2107_01352.expDecayChi_eq_expDecayChiLiteral_of_re_pos`,
  `Papers.arxiv_2107_01352.eventually_chiTransform_kmsSpectralMeasure`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), lines 408–420
(Eq. (54)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_01352

/-- Auxiliary parameter $\gamma(\tau) = \coth(1 / \tau) = \cosh(1 / \tau) / \sinh(1 / \tau)$. -/
def kmsGamma (τ : ℝ) : ℝ := Real.cosh (1 / τ) / Real.sinh (1 / τ)

/-- Definitional unfolding of `kmsGamma`. -/
theorem kmsGamma_def (τ : ℝ) : kmsGamma τ = Real.cosh (1 / τ) / Real.sinh (1 / τ) := by
  rw [kmsGamma]

/-- Rational exponential expression `kmsGamma τ = (1 + e^{-2/τ}) / (1 - e^{-2/τ})` for `0 < τ`. -/
theorem kmsGamma_eq_one_add_sq_div {τ : ℝ} (hτ : 0 < τ) :
    kmsGamma τ = (1 + Real.exp (-1 / τ) ^ 2) / (1 - Real.exp (-1 / τ) ^ 2) := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 1 - r ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - r ^ 2).ne'
  rw [kmsGamma_def, Real.cosh_eq, Real.sinh_eq,
    show Real.exp (1 / τ) = r⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
    show Real.exp (-(1 / τ)) = r by rw [show -(1 / τ) = -1 / τ by ring]]
  field_simp [hr_pos.ne', h1r]; exact div_self hr_pos.ne'

/-- Strict lower bound `1 < kmsGamma τ` for `0 < τ`. -/
theorem one_lt_kmsGamma {τ : ℝ} (hτ : 0 < τ) : 1 < kmsGamma τ := by
  rw [kmsGamma_eq_one_add_sq_div hτ]; obtain ⟨hr_pos, _⟩ := exp_neg_inv_mem_Ioo hτ
  rw [one_lt_div (by nlinarith)]; linarith [sq_pos_of_pos hr_pos]

/-- Hyperbolic identity `kmsGamma τ ^ 2 - 1 = 1 / sinh(1 / τ) ^ 2` for `0 < τ`. -/
theorem kmsGamma_sq_sub_one {τ : ℝ} (hτ : 0 < τ) :
    kmsGamma τ ^ 2 - 1 = 1 / Real.sinh (1 / τ) ^ 2 := by
  have hs : Real.sinh (1 / τ) ≠ 0 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by have := one_div_pos.mpr hτ; linarith : -(1 / τ) < 1 / τ)]
  rw [kmsGamma_def]; have hid := Real.cosh_sq_sub_sinh_sq (1 / τ); field_simp [hs]; linarith

/-- Explicit square root `Real.sqrt (kmsGamma τ ^ 2 - 1) = 2 e^{-1/τ} / (1 - e^{-2/τ})`. -/
theorem sqrt_kmsGamma_sq_sub_one {τ : ℝ} (hτ : 0 < τ) :
    Real.sqrt (kmsGamma τ ^ 2 - 1) = (2 * Real.exp (-1 / τ)) / (1 - Real.exp (-1 / τ) ^ 2) := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  rw [show kmsGamma τ ^ 2 - 1 = ((2 * r) / (1 - r ^ 2)) ^ 2 by
    rw [kmsGamma_eq_one_add_sq_div hτ]
    change ((1 + r ^ 2) / (1 - r ^ 2)) ^ 2 - 1 = ((2 * r) / (1 - r ^ 2)) ^ 2
    field_simp [h1r.ne']; ring, Real.sqrt_sq (div_nonneg (by positivity) h1r.le)]

/-- Strict positivity of the benchmark autocorrelation time $\tau = 2 / \log 2$. -/
theorem two_div_log_two_pos : (0 : ℝ) < 2 / Real.log 2 :=
  div_pos two_pos (Real.log_pos one_lt_two)

/-- Exact evaluation `kmsGamma (2 / Real.log 2) = 3` (since $e^{-2 / \tau} = 1 / 2$). -/
theorem kmsGamma_two_div_log_two : kmsGamma (2 / Real.log 2) = 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [kmsGamma_eq_one_add_sq_div two_div_log_two_pos]
  have hexp : Real.exp (-1 / (2 / Real.log 2)) ^ 2 = 1 / 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1 / (2 / Real.log 2)) = -Real.log 2 by
      field_simp [hlog.ne']; ring, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hexp]; norm_num

/-- KMS Szegő spectral symbol
$g_\tau(\theta) = \big(\gamma(\tau) - \sqrt{\gamma(\tau)^2 - 1}\cos\theta\big)^{-1}$. -/
def kmsSymbol (τ θ : ℝ) : ℝ := (kmsGamma τ - Real.sqrt (kmsGamma τ ^ 2 - 1) * Real.cos θ)⁻¹

/-- Definitional unfolding of `kmsSymbol`. -/
theorem kmsSymbol_def (τ θ : ℝ) :
    kmsSymbol τ θ = (kmsGamma τ - Real.sqrt (kmsGamma τ ^ 2 - 1) * Real.cos θ)⁻¹ := by
  rw [kmsSymbol]

/-- Poisson-kernel representation of `kmsSymbol τ θ` for `0 < τ`. -/
theorem kmsSymbol_eq_poissonKernel {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    kmsSymbol τ θ = (1 - Real.exp (-1 / τ) ^ 2) /
      (1 - 2 * Real.exp (-1 / τ) * Real.cos θ + Real.exp (-1 / τ) ^ 2) := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 1 - r ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - r ^ 2).ne'
  rw [kmsSymbol_def, sqrt_kmsGamma_sq_sub_one hτ, kmsGamma_eq_one_add_sq_div hτ]
  change ((1 + r ^ 2) / (1 - r ^ 2) - (2 * r) / (1 - r ^ 2) * Real.cos θ)⁻¹ =
    (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
  rw [show (1 + r ^ 2) / (1 - r ^ 2) - (2 * r) / (1 - r ^ 2) * Real.cos θ =
      (1 - 2 * r * Real.cos θ + r ^ 2) / (1 - r ^ 2) by field_simp [h1r]; ring, inv_div]

/-- Strict positivity of `kmsSymbol τ θ` for `0 < τ`. -/
theorem kmsSymbol_pos {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) : 0 < kmsSymbol τ θ := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  rw [kmsSymbol_eq_poissonKernel hτ θ]
  exact div_pos (by nlinarith)
    (by nlinarith [sq_nonneg (1 - r), mul_nonneg hr_pos.le (sub_nonneg.mpr (Real.cos_le_one θ))])

/-- Spectral interval bounds on `kmsSymbol τ θ` for `0 < τ`. -/
theorem kmsSymbol_mem_Icc {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    kmsSymbol τ θ ∈ Set.Icc ((1 - Real.exp (-1 / τ)) / (1 + Real.exp (-1 / τ)))
      ((1 + Real.exp (-1 / τ)) / (1 - Real.exp (-1 / τ))) := by
  set r := Real.exp (-1 / τ); obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt; have h1pr : 0 < 1 + r := by linarith
  have hden_lo : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith [Real.cos_le_one θ]
  have hden_hi : 1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r) ^ 2 := by
    nlinarith [Real.neg_one_le_cos θ]
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h1r) hden_lo
  rw [kmsSymbol_eq_poissonKernel hτ θ]
  exact ⟨(div_le_div_iff₀ h1pr hden_pos).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hden_hi h1r.le]),
    (div_le_div_iff₀ hden_pos h1r).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hden_lo h1pr.le])⟩

/-- Continuity of `kmsSymbol τ` for `0 < τ`. -/
theorem continuous_kmsSymbol {τ : ℝ} (hτ : 0 < τ) : Continuous (kmsSymbol τ) := by
  rw [show kmsSymbol τ = fun θ ↦ (1 - Real.exp (-1 / τ) ^ 2) /
      (1 - 2 * Real.exp (-1 / τ) * Real.cos θ + Real.exp (-1 / τ) ^ 2) from
    funext (kmsSymbol_eq_poissonKernel hτ)]
  refine continuous_const.div (by fun_prop) fun θ ↦ ?_
  obtain ⟨_, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr_lt), Real.cos_le_one θ]

/-- Measurability of `kmsSymbol τ`. -/
theorem measurable_kmsSymbol (τ : ℝ) : Measurable (kmsSymbol τ) := by
  change Measurable fun θ ↦ (kmsGamma τ - Real.sqrt (kmsGamma τ ^ 2 - 1) * Real.cos θ)⁻¹
  exact (measurable_const.sub (measurable_const.mul Real.continuous_cos.measurable)).inv

private lemma intervalIntegral_cos_int_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ :=
      fun θ _ ↦ by
        have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ
          (by simpa using (hasDerivAt_id θ).const_mul (n : ℝ))).div_const (n : ℝ)
        simpa [Function.comp_def, mul_div_cancel_right₀ _ hn_ne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)).intervalIntegrable 0 _),
      show Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 by
        rw [show (n : ℝ) * (2 * Real.pi) = (((2 * n : ℤ) : ℝ)) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi (2 * n)]
    simp

private lemma intervalIntegral_cos_nat_mul_cos (a b : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((a : ℝ) * θ) * Real.cos ((b : ℝ) * θ) =
      if a = b then (if a = 0 then 2 * Real.pi else Real.pi) else 0 := by
  simp_rw [fun θ ↦ show Real.cos ((a : ℝ) * θ) * Real.cos ((b : ℝ) * θ) = 2⁻¹ *
      (Real.cos ((((a : ℤ) + b : ℤ) : ℝ) * θ) + Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * θ)) by
    have h1 := Real.two_mul_cos_mul_cos ((a : ℝ) * θ) ((b : ℝ) * θ)
    rw [show (a : ℝ) * θ + (b : ℝ) * θ = (((a : ℤ) + b : ℤ) : ℝ) * θ by push_cast; ring,
      show (a : ℝ) * θ - (b : ℝ) * θ = (((a : ℤ) - b : ℤ) : ℝ) * θ by push_cast; ring] at h1
    linarith]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos ((((a : ℤ) + b : ℤ) : ℝ) * θ)).intervalIntegrable 0 _)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos ((((a : ℤ) - b : ℤ) : ℝ) * θ)).intervalIntegrable 0 _),
    intervalIntegral_cos_int_mul ((a : ℤ) + b), intervalIntegral_cos_int_mul ((a : ℤ) - b)]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, sub_self]
    by_cases ha0 : a = 0
    · subst ha0; simp; ring
    · simp [ha0, show (a : ℤ) + a ≠ 0 by omega]
  · simp [hab, show (a : ℤ) + b ≠ 0 by omega, show (a : ℤ) - b ≠ 0 by omega]

private lemma poissonKernel_complex_id {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ - 1 +
      star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 - star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))⁻¹ =
      (((1 - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2) - 1 : ℝ) : ℂ) := by
  let w : ℂ := (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  change (1 - w)⁻¹ - 1 + star w * (1 - star w)⁻¹ = _
  have hw_norm : ‖w‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_lt : ‖w‖ < 1 := hw_norm ▸ hs1
  have hsw_lt : ‖star w‖ < 1 := by simpa [norm_star] using hw_lt
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
  have hsw1 : 1 - star w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hsw_lt; exact lt_irrefl 1 hsw_lt
  have hws : w * star w = ((s ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hw_norm]; push_cast; ring
  have hwadd : w + star w = ((2 * s * Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.star_def, show w = ((s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl,
      Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.ofReal_cos]; ring
  rw [sub_add_eq_add_sub, show (1 - w)⁻¹ + star w * (1 - star w)⁻¹ =
      (1 - w * star w) / ((1 - w) * (1 - star w)) by field_simp [hw1, hsw1]; ring,
    show (1 - w) * (1 - star w) = ((1 - 2 * s * Real.cos θ + s ^ 2 : ℝ) : ℂ) by
      calc (1 - w) * (1 - star w) = 1 - (w + star w) + w * star w := by ring
        _ = _ := by rw [hwadd, hws]; push_cast; ring, hws]
  push_cast; ring

private lemma poisson_term_re (s θ : ℝ) (m : ℕ) :
    (((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) +
        (star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ (m + 1)).re =
      2 * s ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
  have hw_pow : ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) =
      ((s ^ (m + 1) : ℝ) : ℂ) * Complex.exp (((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [Complex.add_re, (star_pow ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (m + 1)).symm,
    Complex.star_def, Complex.conj_re, hw_pow, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, sub_zero,
    Complex.sin_ofReal_im, Complex.I_im, zero_mul, add_zero, mul_one]; ring

private lemma hasSum_re_geom_pair {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦ (w ^ (m + 1)).re + ((star w) ^ (m + 1)).re)
      (((1 - w)⁻¹ - 1).re + (star w * (1 - star w)⁻¹).re) := by
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hw; exact lt_irrefl 1 hw
  have h1_c : HasSum (fun m : ℕ ↦ w ^ (m + 1)) ((1 - w)⁻¹ - 1) := by
    have h := (hasSum_geometric_of_norm_lt_one hw).mul_left w
    rw [show w * (1 - w)⁻¹ = (1 - w)⁻¹ - 1 by field_simp [hw1]; ring] at h
    exact h.congr_fun fun m ↦ by rw [pow_succ']
  have h2_c : HasSum (fun m : ℕ ↦ (star w) ^ (m + 1)) (star w * (1 - star w)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one (by simpa [norm_star] using hw)).mul_left (star w)).congr_fun
      fun m ↦ by rw [pow_succ']
  exact (h1_c.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous).add
    (h2_c.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous)

private lemma hasSum_poissonKernel_sub_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * s ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))
      ((1 - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2) - 1) := by
  have hre := hasSum_re_geom_pair (w := (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) <| by
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [show (fun m : ℕ ↦ (((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1)).re +
        ((star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ (m + 1)).re) =
        fun m ↦ 2 * s ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) from
      funext fun m ↦ by rw [← Complex.add_re, poisson_term_re s θ m],
    show (((1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ - 1).re +
        (star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (1 - star ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))⁻¹).re) =
        (1 - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2) - 1 from by
      rw [← Complex.add_re, poissonKernel_complex_id hs0 hs1 θ, Complex.ofReal_re]] at hre
  exact hre

private lemma integral_poissonKernel_mul_cos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((1 - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2)) * Real.cos ((k : ℝ) * θ) = s ^ k := by
  let P : ℝ → ℝ := fun θ ↦ (1 - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2)
  have hP_cont : Continuous P := continuous_const.div (by fun_prop) fun θ ↦
    (by nlinarith [Real.cos_le_one θ, sq_pos_of_pos (sub_pos.mpr hs1)] :
      1 - 2 * s * Real.cos θ + s ^ 2 ≠ 0)
  let F : ℕ → ℝ → ℝ := fun m θ ↦
    2 * s ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ)
  have hs_sum : Summable (fun m : ℕ ↦ 2 * s ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hs0 hs1).mul_right s).mul_left 2 |>.congr fun m ↦ by ring
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := F) (f := fun θ ↦ (P θ - 1) * Real.cos ((k : ℝ) * θ)) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (bound := fun m _ ↦ 2 * s ^ (m + 1))
    (fun m ↦ (by fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (pow_nonneg hs0 (m + 1))]
      simpa [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
    (ae_of_all _ fun _ _ ↦ hs_sum) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hasSum_poissonKernel_sub_one hs0 hs1 θ).mul_right _)
  have hterm_int (m : ℕ) : (∫ θ in (0 : ℝ)..(2 * Real.pi), F m θ) =
      if m + 1 = k then 2 * Real.pi * s ^ k else 0 := by
    simp_rw [F, mul_assoc (2 * s ^ (m + 1))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul_cos (m + 1) k]
    by_cases hmk : m + 1 = k
    · subst hmk; simp; ring
    · simp [hmk]
  have hsum_lhs : (∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F m θ) =
      if k = 0 then 0 else 2 * Real.pi * s ^ k := by
    simp_rw [hterm_int]
    rcases k with _ | k₀
    · simp
    · simp [Nat.add_right_cancel_iff]
  have hrhs_split : (∫ θ in (0 : ℝ)..(2 * Real.pi), (P θ - 1) * Real.cos ((k : ℝ) * θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * Real.cos ((k : ℝ) * θ)) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) := by
    simp_rw [sub_mul, one_mul]
    exact intervalIntegral.integral_sub ((hP_cont.mul (by fun_prop)).intervalIntegrable 0 _)
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)).intervalIntegrable 0 _)
  have heq := hint_sum.tsum_eq.symm.trans hsum_lhs
  rw [hrhs_split, show (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ)) =
    if k = 0 then 2 * Real.pi else 0 by simpa using intervalIntegral_cos_int_mul (k : ℤ)] at heq
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.cast_zero, ↓reduceIte, pow_zero] at heq ⊢
    rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * Real.cos (0 * θ) = 2 * Real.pi by linarith,
      inv_mul_cancel₀ hpi_ne]
  · simp only [hk0, ↓reduceIte, sub_zero] at heq
    change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * Real.cos ((k : ℝ) * θ) = s ^ k
    rw [heq]; field_simp [hpi_ne]

/-- **Exact Fourier-cosine autocorrelation recovery**:
$(2\pi)^{-1} \int_0^{2\pi} g_\tau(\theta) \cos(k\theta)\,d\theta = e^{-k / \tau}$. -/
theorem integral_kmsSymbol_mul_cos {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), kmsSymbol τ θ * Real.cos ((k : ℝ) * θ) =
      expDecayAutocorr τ k := by
  obtain ⟨hr_pos, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ; simp_rw [kmsSymbol_eq_poissonKernel hτ]
  rw [integral_poissonKernel_mul_cos hr_pos.le hr_lt k]; exact (expDecayAutocorr_eq_pow τ k).symm

/-- Limiting KMS spectral probability measure on $\mathbb{R}$. -/
def kmsSpectralMeasure (τ : ℝ) : Measure ℝ :=
  ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))).map (kmsSymbol τ)

/-- Definitional unfolding of `kmsSpectralMeasure`. -/
theorem kmsSpectralMeasure_def (τ : ℝ) : kmsSpectralMeasure τ =
    ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))).map
      (kmsSymbol τ) := by rw [kmsSpectralMeasure]

/-- `kmsSpectralMeasure τ` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_kmsSpectralMeasure (τ : ℝ) :
    IsProbabilityMeasure (kmsSpectralMeasure τ) :=
  ⟨by rw [kmsSpectralMeasure_def, Measure.map_apply (measurable_kmsSymbol τ) MeasurableSet.univ,
    Set.preimage_univ, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]⟩

private lemma kmsSpectralMeasure_support_subset {τ : ℝ} (hτ : 0 < τ) :
    (kmsSpectralMeasure τ).support ⊆
      Set.Icc (-((1 + Real.exp (-1 / τ)) / (1 - Real.exp (-1 / τ))))
        ((1 + Real.exp (-1 / τ)) / (1 - Real.exp (-1 / τ))) := by
  obtain ⟨_, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ; set r := Real.exp (-1 / τ)
  set R : ℝ := (1 + r) / (1 - r)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1pr : 0 < 1 + r := by linarith [Real.exp_pos (-1 / τ)]
  intro x hx; by_contra hnot
  have hopen : IsOpen ((Set.Icc (-R) R)ᶜ) := isClosed_Icc.isOpen_compl
  have hnull : kmsSpectralMeasure τ ((Set.Icc (-R) R)ᶜ) = 0 := by
    rw [kmsSpectralMeasure_def, Measure.map_apply (measurable_kmsSymbol τ) hopen.measurableSet,
      smul_apply, Measure.restrict_apply (hopen.measurableSet.preimage (measurable_kmsSymbol τ))]
    rw [show (kmsSymbol τ ⁻¹' (Set.Icc (-R) R)ᶜ) ∩ Set.Ioc 0 (2 * Real.pi) = ∅ from
      Set.eq_empty_of_forall_notMem fun θ ⟨hmem_not, _⟩ ↦ by
        have hmem := kmsSymbol_mem_Icc hτ θ
        exact hmem_not ⟨(by linarith [div_pos h1r h1pr, div_pos h1pr h1r] :
          -R ≤ (1 - r) / (1 + r)).trans hmem.1, hmem.2⟩, measure_empty, smul_zero]
  exact (Measure.notMem_support_iff.mpr (Filter.eventually_smallSets.mpr
    ⟨(Set.Icc (-R) R)ᶜ, hopen.mem_nhds hnot, fun _ ht ↦ measure_mono_null ht hnull⟩)) hx

/-- Change-of-variables formula for complex integration against `kmsSpectralMeasure τ`. -/
theorem integral_kmsSpectralMeasure (τ : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (kmsSpectralMeasure τ)) : ∫ x, f x ∂(kmsSpectralMeasure τ) =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (kmsSymbol τ θ) := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [kmsSpectralMeasure_def, integral_map (measurable_kmsSymbol τ).aemeasurable
    (by simpa [kmsSpectralMeasure_def] using hf), integral_smul_measure,
    intervalIntegral.integral_of_le hpi, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi]

/-- Unit first moment `measureMoment (kmsSpectralMeasure τ) 1 = 1` for `0 < τ`. -/
theorem measureMoment_kmsSpectralMeasure_one {τ : ℝ} (hτ : 0 < τ) :
    measureMoment (kmsSpectralMeasure τ) 1 = 1 := by
  rw [measureMoment_def]; simp_rw [pow_one]; have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [kmsSpectralMeasure_def, integral_map (f := fun x : ℝ ↦ x)
    (measurable_kmsSymbol τ).aemeasurable measurable_id.aestronglyMeasurable,
    integral_smul_measure, ← intervalIntegral.integral_of_le hpi, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpi, smul_eq_mul]
  simpa [expDecayAutocorr_zero] using integral_kmsSymbol_mul_cos hτ 0

/-- `kmsSpectralMeasure τ` satisfies `HasCompactNonzeroMean` for `0 < τ`. -/
theorem hasCompactNonzeroMean_kmsSpectralMeasure {τ : ℝ} (hτ : 0 < τ) :
    HasCompactNonzeroMean (kmsSpectralMeasure τ) := by
  rw [hasCompactNonzeroMean_iff]; obtain ⟨_, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  refine ⟨inferInstance, ⟨_, div_nonneg (by linarith [Real.exp_pos (-1 / τ)])
    (sub_pos.mpr hr_lt).le, kmsSpectralMeasure_support_subset hτ⟩, ?_⟩
  rw [measureMoment_kmsSpectralMeasure_one hτ]; exact one_ne_zero

/-- Literal closed-form $\chi$-transform formula (Eq. (54))
$\chi_{\mathrm{KMS}}^{\mathrm{lit}}(z) = \big(\gamma + \sqrt{\gamma^2 - 1 + 1/z^2}\big)^{-1}$. -/
def expDecayChiLiteral (τ : ℝ) (z : ℂ) : ℂ :=
  ((kmsGamma τ : ℂ) + ((kmsGamma τ : ℂ) ^ 2 - 1 + 1 / z ^ 2) ^ (1 / 2 : ℂ))⁻¹

/-- Definitional unfolding of `expDecayChiLiteral`. -/
theorem expDecayChiLiteral_def (τ : ℝ) (z : ℂ) : expDecayChiLiteral τ z =
    ((kmsGamma τ : ℂ) + ((kmsGamma τ : ℂ) ^ 2 - 1 + 1 / z ^ 2) ^ (1 / 2 : ℂ))⁻¹ := by
  rw [expDecayChiLiteral]

/-- Origin-analytic continuation of the KMS $\chi$-transform:
$\chi_{\mathrm{KMS}}(z) = \frac{z}{\gamma z + \sqrt{1 + (\gamma^2 - 1) z^2}}$. -/
def expDecayChi (τ : ℝ) (z : ℂ) : ℂ :=
  z / ((kmsGamma τ : ℂ) * z + (1 + ((kmsGamma τ : ℂ) ^ 2 - 1) * z ^ 2) ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `expDecayChi`. -/
theorem expDecayChi_def (τ : ℝ) (z : ℂ) : expDecayChi τ z =
    z / ((kmsGamma τ : ℂ) * z + (1 + ((kmsGamma τ : ℂ) ^ 2 - 1) * z ^ 2) ^ (1 / 2 : ℂ)) := by
  rw [expDecayChi]

@[simp, grind =]
theorem expDecayChi_zero (τ : ℝ) : expDecayChi τ 0 = 0 := by simp [expDecayChi_def]

private lemma re_cpow_half_pos {u : ℂ} (hu : u ∈ Complex.slitPlane) : 0 < (u ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu),
    show Complex.log u * (1 / 2 : ℂ) =
      ((Real.log ‖u‖ / 2 : ℝ) : ℂ) + (((Complex.arg u / 2 : ℝ) : ℂ) * Complex.I) by
      apply Complex.ext <;> [simp [Complex.log_re]; simp [Complex.log_im]] <;> ring,
    Complex.exp_add, Complex.exp_mul_I]
  have harg : |Complex.arg u| < Real.pi := abs_lt.mpr ⟨Complex.neg_pi_lt_arg u,
    (Complex.arg_le_pi u).lt_of_ne fun h ↦ by
      rcases Complex.mem_slitPlane_iff.mp hu with hre | him
      · linarith [(Complex.arg_eq_pi_iff.mp h).1]
      · exact him (Complex.arg_eq_pi_iff.mp h).2⟩
  rw [← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
  exact mul_pos (by rw [Complex.ofReal_re]; exact Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩)

private lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2 : ℂ)) = Complex.log u by push_cast; ring,
      Complex.exp_log hu]

private lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (hsq : a ^ 2 = b ^ 2) (ha : 0 < a.re)
    (hb : 0 < b.re) : a = b := by
  rcases mul_eq_zero.mp (by linear_combination hsq : (a - b) * (a + b) = 0) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso; have hre : a.re + b.re = 0 := by simpa using congrArg Complex.re hadd
    linarith

/-- Agreement on the right half-plane $\mathrm{Re}\,z > 0$: `expDecayChi τ z` coincides with
`expDecayChiLiteral τ z`. -/
theorem expDecayChi_eq_expDecayChiLiteral_of_re_pos {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : 0 < z.re) :
    expDecayChi τ z = expDecayChiLiteral τ z := by
  have hc_pos : 0 < kmsGamma τ ^ 2 - 1 := by have := one_lt_kmsGamma hτ; nlinarith
  let c : ℂ := (kmsGamma τ : ℂ) ^ 2 - 1; have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hinv_re : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hz_ne)
  have hu₁ : 1 + c * z ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr <| by
    by_cases hzim : z.im = 0
    · left; rw [show z = (z.re : ℂ) from Complex.ext rfl hzim]; simp [c, sq]
      nlinarith [sq_nonneg z.re]
    · right; have him : (1 + c * z ^ 2).im = 2 * (kmsGamma τ ^ 2 - 1) * z.re * z.im := by
        simp [c, sq, Complex.add_im, Complex.mul_im]; ring
      rw [him]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc_pos.ne') hz.ne') hzim
  have hu₂ : c + 1 / z ^ 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr <| by
    by_cases him : (z⁻¹).im = 0
    · left; rw [one_div, ← inv_pow, show z⁻¹ = ((z⁻¹).re : ℂ) from Complex.ext rfl him]
      simp [c, sq]; nlinarith [one_lt_kmsGamma hτ, sq_nonneg (z⁻¹).re]
    · right; have him2 : (c + 1 / z ^ 2).im = 2 * (z⁻¹).re * (z⁻¹).im := by
        rw [one_div, ← inv_pow]; simp [c, sq, Complex.add_im, Complex.mul_im]; ring
      rw [him2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hinv_re.ne') him
  let s₁ := (1 + c * z ^ 2) ^ (1 / 2 : ℂ); let s₂ := (c + 1 / z ^ 2) ^ (1 / 2 : ℂ)
  have hs₁_re : 0 < s₁.re := re_cpow_half_pos hu₁
  have hs₁_im_mul : 0 ≤ z.im * s₁.im := by
    have him1 := congrArg Complex.im (cpow_half_sq (1 + c * z ^ 2))
    have hL : (s₁ ^ 2).im = 2 * s₁.re * s₁.im := by rw [sq, Complex.mul_im]; ring
    have hR : (1 + c * z ^ 2).im = 2 * (kmsGamma τ ^ 2 - 1) * z.re * z.im := by
      simp [c, sq, Complex.add_im, Complex.mul_im]; ring
    rw [show s₁.im = ((kmsGamma τ ^ 2 - 1) * z.re / s₁.re) * z.im by
      field_simp [hs₁_re.ne']; linarith]
    exact (mul_nonneg (div_nonneg (mul_nonneg hc_pos.le hz.le) hs₁_re.le) (sq_nonneg z.im)).trans_eq
      (by ring)
  have hA_re : 0 < (z⁻¹ * s₁).re := by
    rw [Complex.inv_def, mul_assoc, mul_comm (((Complex.normSq z)⁻¹ : ℝ) : ℂ) s₁, ← mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show ((starRingEnd ℂ) z * s₁).re = z.re * s₁.re + z.im * s₁.im by simp [Complex.mul_re]]
    exact mul_pos (by linarith [mul_pos hz hs₁_re]) (inv_pos.mpr (Complex.normSq_pos.mpr hz_ne))
  have hA_eq : z⁻¹ * s₁ = s₂ := eq_of_sq_eq_of_re_pos
    (by rw [mul_pow, cpow_half_sq, cpow_half_sq, mul_add, mul_one]; field_simp [hz_ne]; ring)
    hA_re (re_cpow_half_pos hu₂)
  rw [expDecayChi_def, expDecayChiLiteral_def]
  change z / ((kmsGamma τ : ℂ) * z + s₁) = ((kmsGamma τ : ℂ) + s₂)⁻¹
  rw [← hA_eq, div_eq_inv_mul,
    show (kmsGamma τ : ℂ) * z + s₁ = z * ((kmsGamma τ : ℂ) + z⁻¹ * s₁) by
      rw [mul_add, mul_comm (kmsGamma τ : ℂ) z, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul],
    mul_inv, mul_comm z⁻¹, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]

private lemma psiTransform_kmsSpectralMeasure_ofReal {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hx : |x| < (1 - Real.exp (-1 / τ)) / (1 + Real.exp (-1 / τ))) :
    psiTransform (kmsSpectralMeasure τ) (x : ℂ) =
      (x : ℂ) / (1 - 2 * (kmsGamma τ : ℂ) * (x : ℂ) + (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  set r := Real.exp (-1 / τ); obtain ⟨_, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [Real.exp_pos (-1 / τ)]
  let R₀ : ℝ := (1 - r) / (1 + r); have hR₀_pos : 0 < R₀ := (abs_nonneg x).trans_lt hx
  let A : ℝ := kmsGamma τ - x; let B : ℝ := Real.sqrt (kmsGamma τ ^ 2 - 1)
  have hR₀_eq : R₀ = kmsGamma τ - B := by
    dsimp [B, R₀]; rw [sqrt_kmsGamma_sq_sub_one hτ, kmsGamma_eq_one_add_sq_div hτ]
    change (1 - r) / (1 + r) = (1 + r ^ 2) / (1 - r ^ 2) - (2 * r) / (1 - r ^ 2)
    field_simp [h1r2.ne', (by linarith [Real.exp_pos (-1 / τ)] : 1 + r ≠ 0)]; ring
  have hB_pos : 0 < B := by dsimp [B]; rw [sqrt_kmsGamma_sq_sub_one hτ]; positivity
  have hAB : B < A := by dsimp [A]; linarith [(abs_lt.mp hx).2, hR₀_eq]
  have hAB_sq : A ^ 2 - B ^ 2 = 1 - 2 * kmsGamma τ * x + x ^ 2 := by
    have hB_sq : B ^ 2 = kmsGamma τ ^ 2 - 1 :=
      Real.sq_sqrt (by have := one_lt_kmsGamma hτ; nlinarith)
    dsimp [A]; linarith [hB_sq, show (kmsGamma τ - x) ^ 2 =
      kmsGamma τ ^ 2 - 2 * kmsGamma τ * x + x ^ 2 by ring]
  have halg_int (θ : ℝ) :
      (x * kmsSymbol τ θ) / (1 - x * kmsSymbol τ θ) = x * (A - B * Real.cos θ)⁻¹ := by
    have hBc : B * Real.cos θ ≤ B := mul_le_of_le_one_right hB_pos.le (Real.cos_le_one θ)
    have hne : kmsGamma τ - B * Real.cos θ ≠ 0 := by linarith [hR₀_eq, hR₀_pos]
    have hden2 : A - B * Real.cos θ ≠ 0 := by linarith [hAB]
    rw [kmsSymbol_def]; change (x * (kmsGamma τ - B * Real.cos θ)⁻¹) /
      (1 - x * (kmsGamma τ - B * Real.cos θ)⁻¹) = x * (A - B * Real.cos θ)⁻¹
    rw [div_eq_iff (fun h ↦ hden2 <| by
      have h1 := congrArg (· * (kmsGamma τ - B * Real.cos θ)) h
      rw [zero_mul, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h1
      dsimp [A]; linarith)]
    calc x * (kmsGamma τ - B * Real.cos θ)⁻¹
        = x * (A - B * Real.cos θ)⁻¹ * ((A - B * Real.cos θ) * (kmsGamma τ - B * Real.cos θ)⁻¹) :=
          by rw [mul_assoc, ← mul_assoc (A - B * Real.cos θ)⁻¹, inv_mul_cancel₀ hden2, one_mul]
      _ = x * (A - B * Real.cos θ)⁻¹ * (1 - x * (kmsGamma τ - B * Real.cos θ)⁻¹) := by
          congr 1; dsimp [A]; rw [sub_right_comm, sub_mul, mul_inv_cancel₀ hne]
  let s₀ : ℝ := (A - Real.sqrt (A ^ 2 - B ^ 2)) / B
  have hs₀_pos : 0 < s₀ := div_pos
    (sub_pos.mpr (Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith [hB_pos]))) hB_pos
  have hs₀_lt : s₀ < 1 := by
    rw [div_lt_one hB_pos, sub_lt_iff_lt_add']
    linarith [Real.lt_sqrt_of_sq_lt (by nlinarith [hB_pos, hAB] : (A - B) ^ 2 < A ^ 2 - B ^ 2)]
  have hpk_eq (θ : ℝ) : Real.sqrt (A ^ 2 - B ^ 2) * (A - B * Real.cos θ)⁻¹ =
      (1 - s₀ ^ 2) / (1 - 2 * s₀ * Real.cos θ + s₀ ^ 2) := by
    have hsqrt_eq : Real.sqrt (A ^ 2 - B ^ 2) = A - B * s₀ := by
      have := mul_div_cancel₀ (A - Real.sqrt (A ^ 2 - B ^ 2)) hB_pos.ne'; dsimp [s₀]; linarith
    have hsq_rel : B * (1 + s₀ ^ 2) = 2 * A * s₀ := sub_eq_zero.mp ((mul_eq_zero.mp (by
      have hsq' : A ^ 2 - B ^ 2 = (A - B * s₀) ^ 2 :=
        (Real.sq_sqrt (by nlinarith [hB_pos, hAB])).symm.trans (by rw [hsqrt_eq])
      linarith : B * (B * (1 + s₀ ^ 2) - 2 * A * s₀) = 0)).resolve_left hB_pos.ne')
    have h1ms : B * (1 - s₀ ^ 2) = 2 * s₀ * Real.sqrt (A ^ 2 - B ^ 2) := by rw [hsqrt_eq]; linarith
    have hden_pk : B * (1 - 2 * s₀ * Real.cos θ + s₀ ^ 2) = 2 * s₀ * (A - B * Real.cos θ) := by
      linarith
    have hBc : B * Real.cos θ ≤ B := mul_le_of_le_one_right hB_pos.le (Real.cos_le_one θ)
    rw [← div_eq_mul_inv, div_eq_div_iff (by linarith)
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hs₀_lt), Real.cos_le_one θ])]
    exact mul_left_cancel₀ hB_pos.ne' (by
      calc B * (Real.sqrt (A ^ 2 - B ^ 2) * (1 - 2 * s₀ * Real.cos θ + s₀ ^ 2))
          = Real.sqrt (A ^ 2 - B ^ 2) * (2 * s₀ * (A - B * Real.cos θ)) := by
              rw [← mul_assoc, mul_comm B, mul_assoc, hden_pk]
        _ = (2 * s₀ * Real.sqrt (A ^ 2 - B ^ 2)) * (A - B * Real.cos θ) := by ring
        _ = B * ((1 - s₀ ^ 2) * (A - B * Real.cos θ)) := by rw [← h1ms]; ring)
  have hint_real : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (A - B * Real.cos θ)⁻¹ =
      (Real.sqrt (A ^ 2 - B ^ 2))⁻¹ := by
    have h1 := integral_poissonKernel_mul_cos hs₀_pos.le hs₀_lt 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, pow_zero] at h1
    simp_rw [← hpk_eq, intervalIntegral.integral_const_mul] at h1
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hmeas_c : AEStronglyMeasurable
      (fun y : ℝ ↦ ((x : ℂ) * (y : ℂ)) / (1 - (x : ℂ) * (y : ℂ))) (kmsSpectralMeasure τ) :=
    ((measurable_const.mul Complex.continuous_ofReal.measurable).div (measurable_const.sub
      (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hcast : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((x : ℂ) * (kmsSymbol τ θ : ℂ)) / (1 - (x : ℂ) * (kmsSymbol τ θ : ℂ))) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), (x * kmsSymbol τ θ) / (1 - x * kmsSymbol τ θ) : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    exact intervalIntegral.integral_ofReal
  rw [psiTransform_def, integral_kmsSpectralMeasure τ hmeas_c, hcast, Complex.real_smul,
    ← Complex.ofReal_mul]
  simp_rw [halg_int, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, mul_comm (2 * Real.pi)⁻¹ x, mul_assoc, hint_real,
    show ((1 - 2 * (kmsGamma τ : ℂ) * (x : ℂ) + (x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
      (Real.sqrt (A ^ 2 - B ^ 2) : ℂ) by
      rw [show (1 - 2 * (kmsGamma τ : ℂ) * (x : ℂ) + (x : ℂ) ^ 2 : ℂ) = ((A ^ 2 - B ^ 2 : ℝ) : ℂ)
          by rw [hAB_sq]; push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by nlinarith [hB_pos, hAB]), Real.sqrt_eq_rpow]]
  push_cast; ring

private lemma eventually_psiTransform_kmsSpectralMeasure {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), psiTransform (kmsSpectralMeasure τ) z =
      z / (1 - 2 * (kmsGamma τ : ℂ) * z + z ^ 2) ^ (1 / 2 : ℂ) := by
  let ρ := kmsSpectralMeasure τ; set r := Real.exp (-1 / τ)
  obtain ⟨_, hr_lt⟩ := exp_neg_inv_mem_Ioo hτ
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have h1pr : 0 < 1 + r := by linarith [Real.exp_pos (-1 / τ)]
  let R₀ : ℝ := (1 - r) / (1 + r); let R : ℝ := (1 + r) / (1 - r)
  have hR_nn : 0 ≤ R := (div_pos h1pr h1r).le
  have hRR₀ : R₀ * R = 1 := by dsimp [R₀, R]; field_simp [h1r.ne', h1pr.ne']
  have hsupp : ρ.support ⊆ Set.Icc (-R) R := kmsSpectralMeasure_support_subset hτ
  have hae : ∀ᵐ x : ℝ ∂ρ, |x| ≤ R := by
    filter_upwards [Measure.support_mem_ae (μ := ρ)] with x hx; exact abs_le.mpr (hsupp hx)
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (measureMoment ρ n : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hmom (n : ℕ) : ‖c n‖ ≤ R ^ n := by
    rcases n with _ | k
    · simp [c]
    · simp only [c, Nat.succ_ne_zero, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        measureMoment_def]
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae (Integrable.of_bound
        (by fun_prop) (R ^ (k + 1)) (hae.mono fun x hx ↦ by
          simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx (k + 1)))
        (integrable_const _) (hae.mono fun x hx ↦ by
          simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx (k + 1))).trans_eq (by simp))
  let r' : ℝ≥0 := ⟨R₀ / 2, by have : 0 < R₀ := div_pos h1r h1pr; linarith⟩
  have hp_rad : (r' : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm <| Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, mul_pow]
      exact mul_le_mul_of_nonneg_right (hmom n) (pow_nonneg r'.2 n))
    (summable_geometric_of_lt_one (by positivity) (show R * (r' : ℝ) < 1 by
      change R * (R₀ / 2) < 1; rw [mul_div_assoc', mul_comm R R₀, hRR₀]; norm_num))
  have hp_eq : Set.EqOn (psiTransform ρ) p.sum (Metric.ball 0 (R₀ / 2)) := by
    intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
    have hzR : ‖z‖ * R < 1 := by
      have := mul_le_mul_of_nonneg_right hz.le hR_nn
      have h2 : (R₀ / 2) * R = 1 / 2 := by rw [div_mul_eq_mul_div, hRR₀]
      linarith
    have hsum_p : p.sum z = ∑' k : ℕ, (measureMoment ρ (k + 1) : ℂ) * z ^ (k + 1) := by
      change (∑' n : ℕ, p n fun _ ↦ z) = _
      simp_rw [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      rw [Summable.tsum_eq_zero_add]
      · simp [c]
      · refine Summable.of_norm_bounded (g := fun n ↦ R ^ n * ‖z‖ ^ n) ?_ fun n ↦ ?_
        · simp_rw [← mul_pow]; exact summable_geometric_of_lt_one (by positivity)
            (show R * ‖z‖ < 1 by rw [mul_comm]; exact hzR)
        · rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (hmom n) (pow_nonneg (norm_nonneg z) _)
    exact (psiTransform_eq_tsum hsupp hzR).trans hsum_p.symm
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
    ((by fun_prop : ContinuousAt (fun z : ℂ ↦ (1 - 2 * (kmsGamma τ : ℂ) * z + z ^ 2).re)
      0).eventually (lt_mem_nhds (show (0 : ℝ) < _ by simp)))
  let δ : ℝ := min (R₀ / 2) ε
  have hδ_pos : 0 < δ := lt_min (by have : 0 < R₀ := div_pos h1r h1pr; linarith) hε_pos
  have hana_psi : AnalyticOnNhd ℂ (psiTransform ρ) (Metric.ball 0 δ) :=
    (analyticOnNhd_congr Metric.isOpen_ball (hp_eq.mono
      (Metric.ball_subset_ball (min_le_left _ _)))).mpr (p.analyticOnNhd.mono fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right]
        refine lt_of_lt_of_le ?_ hp_rad
        rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
        exact hz.trans_le (min_le_left _ _))
  let f₂ : ℂ → ℂ := fun z ↦ z / (1 - 2 * (kmsGamma τ : ℂ) * z + z ^ 2) ^ (1 / 2 : ℂ)
  have hpoly_slit : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      1 - 2 * (kmsGamma τ : ℂ) * z + z ^ 2 ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hε (lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (min_le_right _ _))))
  have hana_f₂ : AnalyticOnNhd ℂ f₂ (Metric.ball 0 δ) := fun z hz ↦ analyticAt_id.div
    ((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - 2 * (kmsGamma τ : ℂ) * w + w ^ 2) z).cpow
      analyticAt_const (hpoly_slit z hz))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (hpoly_slit z hz))))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), psiTransform ρ z = f₂ z := by
    rw [Filter.frequently_iff]; intro U hU; obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let x : ℝ := min (δ / 2) (η / 2); have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
    refine ⟨(x : ℂ), hVU ⟨hη ?_, Complex.ofReal_ne_zero.mpr hx_pos.ne'⟩,
      psiTransform_kmsSpectralMeasure_ofReal hτ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    · rw [abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (by linarith [min_le_left (R₀ / 2) ε])
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos)
    (hana_psi.eqOn_of_preconnected_of_frequently_eq hana_f₂
      (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ_pos) hfreq)

/-- **Closed-form KMS $\chi$-transform near the origin**:
`chiTransform (kmsSpectralMeasure τ)` agrees with `expDecayChi τ` near $0$. -/
theorem eventually_chiTransform_kmsSpectralMeasure {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ w in 𝓝 (0 : ℂ), chiTransform (kmsSpectralMeasure τ) w = expDecayChi τ w := by
  let ρ := kmsSpectralMeasure τ; let γ : ℂ := (kmsGamma τ : ℂ)
  let g : ℂ → ℂ := fun z ↦ z / (1 - 2 * γ * z + z ^ 2) ^ (1 / 2 : ℂ)
  have hs_cont : ContinuousAt (fun z : ℂ ↦ (1 - 2 * γ * z + z ^ 2) ^ (1 / 2 : ℂ)) 0 :=
    ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * γ * z + z ^ 2) 0).cpow analyticAt_const
      (by simp)).continuousAt
  have hre_poly : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (1 - 2 * γ * z + z ^ 2).re :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ (1 - 2 * γ * z + z ^ 2).re) 0).eventually
      (lt_mem_nhds (by simp))
  have hre_t : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (1 + (γ ^ 2 - 1) * g z ^ 2).re :=
    (Complex.continuous_re.continuousAt.comp (continuousAt_const.add
      (continuousAt_const.mul ((continuousAt_id.div hs_cont (by simp)).pow 2)))).eventually
      (lt_mem_nhds (by simp))
  have hre_num : ∀ᶠ z in 𝓝 (0 : ℂ),
      0 < ((1 - γ * z) / (1 - 2 * γ * z + z ^ 2) ^ (1 / 2 : ℂ)).re :=
    (Complex.continuous_re.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun z ↦ 1 - γ * z) 0).div hs_cont (by simp))).eventually
      (lt_mem_nhds (by simp))
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), expDecayChi τ (psiTransform ρ z) = z := by
    filter_upwards [eventually_psiTransform_kmsSpectralMeasure hτ, hre_poly, hre_t, hre_num] with
      z hz _ ht_re hnum_re
    rw [hz]; let s := (1 - 2 * γ * z + z ^ 2) ^ (1 / 2 : ℂ)
    have hs_sq : s ^ 2 = 1 - 2 * γ * z + z ^ 2 := cpow_half_sq _
    have hs_ne : s ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re hs_sq; rw [h, zero_pow two_ne_zero] at hre
      simp only [Complex.zero_re] at hre; linarith
    let t := (1 + (γ ^ 2 - 1) * g z ^ 2) ^ (1 / 2 : ℂ)
    have ht_sq : t ^ 2 = ((1 - γ * z) / s) ^ 2 := by
      rw [cpow_half_sq]; change 1 + (γ ^ 2 - 1) * (z / s) ^ 2 = ((1 - γ * z) / s) ^ 2
      rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hs_ne)]
      calc (1 + (γ ^ 2 - 1) * (z ^ 2 / s ^ 2)) * s ^ 2
          = s ^ 2 + (γ ^ 2 - 1) * z ^ 2 := by field_simp [hs_ne]
        _ = (1 - γ * z) ^ 2 := by rw [hs_sq]; ring
    have ht_eq : t = (1 - γ * z) / s := eq_of_sq_eq_of_re_pos ht_sq
      (re_cpow_half_pos (Complex.mem_slitPlane_iff.mpr (Or.inl ht_re))) hnum_re
    rw [expDecayChi_def]; change (z / s) / (γ * (z / s) + t) = z
    rw [ht_eq, show γ * (z / s) + (1 - γ * z) / s = 1 / s by field_simp [hs_ne]; ring,
      div_div_div_cancel_right₀ hs_ne, div_one]
  exact (eventually_eq_chiTransform_of_left_inv (hasCompactNonzeroMean_kmsSpectralMeasure hτ)
    hleft).mono fun _ hw ↦ hw.symm

end Papers.arxiv_2107_01352
end
end
