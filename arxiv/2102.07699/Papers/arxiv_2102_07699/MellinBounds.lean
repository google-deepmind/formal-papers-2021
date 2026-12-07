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
public import Papers.arxiv_2102_07699.MellinAndTruncation
public import Mathlib.Analysis.Asymptotics.Defs
import PaperLib.Analysis.Polynomial.Obrechkoff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mellin Transform Calculations and Truncated Root-Kernel Lower Bounds

This module formalizes the Mellin transform evaluations, root-sum decomposition of the truncated
Mellin transform $H_{M,\tau,u_X}(s)$, half-line and unit-interval small-$s$ limits, and truncated
Mellin lower bounds for individual zeros $\zeta$ of a probability generating polynomial from
Michelen and Sahasrabudhe (`arXiv:2102.07699`, *Discrete Analysis* 2022:13), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07699.fact_int_formula` — Mellin transform of $\log\|1 - e^{i\theta} t\|$.
* `Papers.arxiv_2102_07699.abs_logKernelAngle_le_of_le_half`,
  `Papers.arxiv_2102_07699.abs_logKernelAngle_le_of_two_le`, and
  `Papers.arxiv_2102_07699.obs_L_stuff` — inversion symmetry and decay of $L_{\theta,\tau}(t)$.
* `Papers.arxiv_2102_07699.logKernelRoot_eq_logKernelAngle` and
  `Papers.arxiv_2102_07699.lem_whole_log_int` — polar reduction and $(0, \infty)$ limit.
* `Papers.arxiv_2102_07699.lem_L_form` — root-sum decomposition of $H_{M,\tau,u_X}(s)$.
* `Papers.arxiv_2102_07699.lem_int_0_to_1` — small-$s$ limit $\tau^2 / 2$ over $(0, 1)$.
* `Papers.arxiv_2102_07699.lem_mainLogBound`,
  `Papers.arxiv_2102_07699.lem_mainLogBound_explicit`, and
  `Papers.arxiv_2102_07699.lem_mainLogBound2` — truncated Mellin lower bounds for individual
  zeros outside $|\arg(\zeta)| \le \tau$.

## Source correspondence

Formalizes Section 5 (Lemmas 15 & 16, Fact 17) and Section 6 (Lemmas 18 & 19, Observation 20,
Lemma 21) of Michelen and Sahasrabudhe, *Anti-concentration of random variables from zero-free
regions*, `arXiv:2102.07699` (*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).
-/

public section
noncomputable section
open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Periodic Mellin Formula and Uniform Decay of $L_{\theta,\tau}$ -/

/-- Fact 17 (Section 5): closed-form Mellin transform of
$\log\|1 - e^{i\theta} t\|$ on $(0, \infty)$ for $\theta \in \mathbb{R}$ and $s \in (0, 1)$ in
terms of the $2\pi$-periodic cosine $\phi_s(\theta)$. -/
theorem fact_int_formula (θ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) =
    (Real.pi / (s * Real.sin (Real.pi * s))) * mellinPeriodicCos s θ := by
  rw [mellinPeriodicCos_def]; exact Complex.mellin_log_norm_one_sub_exp_mul θ hs0 hs1

private lemma abs_log_norm_one_sub_exp_mul_le (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    |Real.log ‖(1 : ℂ) - exp (I * (α : ℂ)) * (t : ℂ)‖| ≤ 2 * t := by
  set z : ℂ := exp (I * (α : ℂ)) * (t : ℂ)
  have hz : ‖z‖ = t := by
    simp only [z, norm_mul, show I * (α : ℂ) = (α : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hlo : 1 - t ≤ ‖(1 : ℂ) - z‖ := by simpa [norm_one, hz] using norm_sub_norm_le (1 : ℂ) z
  have hhi : ‖(1 : ℂ) - z‖ ≤ 1 + t := by simpa [norm_one, hz] using norm_sub_le (1 : ℂ) z
  have h1mt : 0 < 1 - t := by linarith
  have hlog_hi : Real.log ‖(1 : ℂ) - z‖ ≤ 2 * t :=
    (Real.log_le_log (lt_of_lt_of_le h1mt hlo) hhi).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hinv : (1 - t)⁻¹ ≤ 1 + 2 * t := (le_mul_of_one_le_left (inv_nonneg.mpr h1mt.le)
    (by nlinarith : 1 ≤ (1 + 2 * t) * (1 - t))).trans_eq (mul_inv_cancel_right₀ h1mt.ne' _)
  have hneg_log : -Real.log (1 - t) ≤ 2 * t := by
    rw [← Real.log_inv]; exact (Real.log_le_log (inv_pos.mpr h1mt) hinv).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  exact abs_le.mpr ⟨by linarith [Real.log_le_log h1mt hlo], hlog_hi⟩

/-- Uniform linear bound $|L_{\theta,\tau}(t)| \le 8t$ for $t \in [0, 1/2]$. -/
theorem abs_logKernelAngle_le_of_le_half (θ τ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    |logKernelAngle θ τ t| ≤ 8 * t := by
  rw [logKernelAngle_def]
  have h1 := abs_log_norm_one_sub_exp_mul_le θ ht0 ht_half
  have h2 := abs_log_norm_one_sub_exp_mul_le (θ + τ) ht0 ht_half
  have h3 := abs_log_norm_one_sub_exp_mul_le (-θ + τ) ht0 ht_half
  set x1 := Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖
  set x2 := Real.log ‖(1 : ℂ) - exp (I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ)‖
  set x3 := Real.log ‖(1 : ℂ) - exp (I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ)‖
  calc |2 * x1 - x2 - x3| ≤ (|2 * x1| + |x2|) + |x3| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ = 2 * |x1| + |x2| + |x3| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 8 * t := by linarith

/-- Uniform inverse-linear bound $|L_{\theta,\tau}(t)| \le 8 / t$ for $t \geq 2$. -/
theorem abs_logKernelAngle_le_of_two_le (θ τ : ℝ) {t : ℝ} (ht2 : 2 ≤ t) :
    |logKernelAngle θ τ t| ≤ 8 / t := by
  have ht0 : 0 < t := by linarith
  rw [← logKernelAngle_inv θ τ ht0, div_eq_mul_inv]
  exact abs_logKernelAngle_le_of_le_half θ τ (inv_nonneg.mpr ht0.le)
    (by rw [one_div, inv_le_inv₀ ht0 two_pos]; exact ht2)

/-- Observation 20 (Section 6): inversion symmetry
$L_{\theta,\tau}(t) = L_{\theta,\tau}(1/t)$ for $t > 0$ together with $O(1/t)$ decay as
$t \to \infty$ and $O(t)$ decay as $t \to 0^+$. -/
theorem obs_L_stuff (θ τ : ℝ) :
    (∀ t : ℝ, 0 < t → logKernelAngle θ τ t = logKernelAngle θ τ (1 / t)) ∧
    Asymptotics.IsBigO Filter.atTop (logKernelAngle θ τ) (fun t : ℝ ↦ 1 / t) ∧
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (logKernelAngle θ τ) (fun t : ℝ ↦ t) := by
  refine ⟨fun t ht ↦ by rw [one_div, logKernelAngle_inv θ τ ht],
    Asymptotics.IsBigO.of_bound 8 ?_, Asymptotics.IsBigO.of_bound 8 ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / t),
      mul_one_div]
    exact abs_logKernelAngle_le_of_two_le θ τ ht
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1]
    exact abs_logKernelAngle_le_of_le_half θ τ ht.1.le ht.2.le

/-! ### Polar Reduction and Full-Line Mellin Limit -/

private lemma one_sub_exp_mul_inv_eq_polar {ζ : ℂ} (hζ : ζ ≠ 0) (φ t : ℝ) :
    (1 : ℂ) - exp (I * (φ : ℂ)) * (t : ℂ) * ζ⁻¹ =
      (1 : ℂ) - exp (I * ((φ - arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) := by
  have hpolar : ζ = (‖ζ‖ : ℂ) * exp (I * (arg ζ : ℂ)) := by
    rw [mul_comm I]; exact (norm_mul_exp_arg_mul_I ζ).symm
  have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)
  have hexp : exp (I * ((φ - arg ζ : ℝ) : ℂ)) * exp (I * (arg ζ : ℂ)) = exp (I * (φ : ℂ)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  congr 1; rw [eq_comm]; apply mul_right_cancel₀ hζ; rw [inv_mul_cancel_right₀ hζ]
  calc exp (I * ((φ - arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) * ζ
      = exp (I * ((φ - arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) *
          ((‖ζ‖ : ℂ) * exp (I * (arg ζ : ℂ))) :=
        congrArg (fun z : ℂ ↦ exp (I * ((φ - arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) * z) hpolar
    _ = (exp (I * ((φ - arg ζ : ℝ) : ℂ)) * exp (I * (arg ζ : ℂ))) *
          (((t / ‖ζ‖ : ℝ) : ℂ) * (‖ζ‖ : ℂ)) := by ring
    _ = exp (I * (φ : ℂ)) * (t : ℂ) := by rw [hexp, ofReal_div, div_mul_cancel₀ _ hnorm_ne]

private lemma norm_one_sub_exp_neg' (α u : ℝ) :
    ‖(1 : ℂ) - exp (I * ((-α : ℝ) : ℂ)) * (u : ℂ)‖ = ‖(1 : ℂ) - exp (I * (α : ℂ)) * (u : ℂ)‖ := by
  rw [← norm_conj]; congr 1; rw [ofReal_neg]
  simp only [map_sub, map_one, map_mul, map_neg, conj_ofReal, ← exp_conj, conj_I, neg_mul,
    mul_neg, neg_neg]

/-- Polar identity $L_{\zeta,\tau}(t) = L_{|\arg\zeta|,\tau}(t / \|\zeta\|)$ for $\zeta \ne 0$. -/
theorem logKernelRoot_eq_logKernelAngle {ζ : ℂ} (hζ : ζ ≠ 0) (τ t : ℝ) :
    logKernelRoot ζ τ t = logKernelAngle |Complex.arg ζ| τ (t / ‖ζ‖) := by
  rw [logKernelAngle_abs (arg ζ), logKernelRoot_def, logKernelAngle_def]
  have h0 := one_sub_exp_mul_inv_eq_polar hζ 0 t
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul, zero_sub] at h0
  have hnegI : -I * (τ : ℂ) = I * ((-τ : ℝ) : ℂ) := by push_cast; ring
  rw [h0, norm_one_sub_exp_neg' (arg ζ), one_sub_exp_mul_inv_eq_polar hζ τ t, hnegI,
    one_sub_exp_mul_inv_eq_polar hζ (-τ) t, show τ - arg ζ = -arg ζ + τ by ring,
    show -τ - arg ζ = -(arg ζ + τ) by ring, norm_one_sub_exp_neg' (arg ζ + τ)]; ring

private lemma comp_div_rpow_aux (g : ℝ → ℝ) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hS0 : S ⊆ Ioi 0) {r : ℝ} (hr : 0 < r)
    (hmem : ∀ t : ℝ, t ∈ S ↔ t / r ∈ T) (s : ℝ) :
    (IntegrableOn (fun u : ℝ ↦ g u * u ^ (-(s + 1))) T volume →
      IntegrableOn (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) S volume) ∧
    (∫ t in S, g (t / r) * t ^ (-(s + 1))) = r ^ (-s) * ∫ u in T, g u * u ^ (-(s + 1)) := by
  set h : ℝ → ℝ := fun u ↦ g u * u ^ (-(s + 1))
  have hind : S.indicator (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) =
      fun t : ℝ ↦ r ^ (-(s + 1)) * T.indicator h (t / r) := by
    ext t; by_cases ht : t ∈ S
    · have htr0 : 0 ≤ t / r := div_nonneg (hS0 ht).le hr.le
      simp only [indicator_of_mem ht, indicator_of_mem ((hmem t).mp ht), h]
      rw [show t ^ (-(s + 1)) = r ^ (-(s + 1)) * (t / r) ^ (-(s + 1)) by
        rw [← Real.mul_rpow hr.le htr0, mul_div_cancel₀ _ hr.ne']]; ring
    · simp [indicator_of_notMem ht, indicator_of_notMem (mt (hmem t).mpr ht)]
  refine ⟨fun hg ↦ (integrable_indicator_iff hS).mp
    (hind ▸ (((integrable_indicator_iff hT).mpr hg).comp_div hr.ne').const_mul _), ?_⟩
  rw [← integral_indicator hS, hind, integral_const_mul, Measure.integral_comp_div,
    abs_of_pos hr, smul_eq_mul, integral_indicator hT, ← mul_assoc]; congr 1
  calc r ^ (-(s + 1)) * r = r ^ (-(s + 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r ^ (-s) := by rw [← Real.rpow_add hr]; congr 1; ring

private lemma integrableOn_Ioi_comp_div_rpow {g : ℝ → ℝ} {r s : ℝ} (hr : 0 < r)
    (hg : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-(s + 1))) (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), g (t / r) * t ^ (-(s + 1))) =
        r ^ (-s) * ∫ u in Ioi (0 : ℝ), g u * u ^ (-(s + 1)) := by
  have h := comp_div_rpow_aux g measurableSet_Ioi measurableSet_Ioi subset_rfl hr
    (fun _ ↦ (div_pos_iff_of_pos_right hr).symm) s
  exact ⟨h.1 hg, h.2⟩

private lemma setIntegral_Ioc_comp_div_rpow (g : ℝ → ℝ) {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (s : ℝ) : (∫ t in Ioc a b, g (t / r) * t ^ (-(s + 1))) =
      r ^ (-s) * ∫ u in Ioc (a / r) (b / r), g u * u ^ (-(s + 1)) := by
  exact (comp_div_rpow_aux g measurableSet_Ioc measurableSet_Ioc
    (fun _ ht ↦ lt_of_le_of_lt ha ht.1) hr (fun _ ↦ and_congr
      (div_lt_div_iff_of_pos_right hr).symm (div_le_div_iff_of_pos_right hr).symm) s).2

private lemma mellinPeriodicCos_add_two_pi (s α : ℝ) :
    mellinPeriodicCos s (α + 2 * Real.pi) = mellinPeriodicCos s α := by
  rw [mellinPeriodicCos_def, mellinPeriodicCos_def, show (α + 2 * Real.pi) / (2 * Real.pi) =
    α / (2 * Real.pi) + 1 by field_simp [Real.pi_ne_zero], Int.floor_add_one, Int.cast_add,
    Int.cast_one]; congr 1; ring

private lemma mellinPeriodicCos_of_mem_Icc (s : ℝ) {α : ℝ} (hα : α ∈ Icc 0 (2 * Real.pi)) :
    mellinPeriodicCos s α = Real.cos (s * (α - Real.pi)) := by
  rw [mellinPeriodicCos_def]; have h2pi : 0 < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · rw [div_self h2pi.ne', Int.floor_one, Int.cast_one,
      show s * (2 * Real.pi - Real.pi - 2 * Real.pi * 1) = -(s * (2 * Real.pi - Real.pi)) by ring,
      Real.cos_neg]
  · rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg hα.1 h2pi.le, (div_lt_one h2pi).mpr hlt⟩,
      Int.cast_zero, mul_zero, sub_zero]

private lemma integrableOn_logKernelAngle_rpow (θ τ : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun u : ℝ ↦ logKernelAngle θ τ u * u ^ (-(s + 1))) (Ioi 0) volume := by
  refine IntegrableOn.congr_fun
    ((((integrableOn_log_norm_one_sub_exp_mul_rpow θ hs0 hs1).const_mul 2).sub
      (integrableOn_log_norm_one_sub_exp_mul_rpow (θ + τ) hs0 hs1)).sub
      (integrableOn_log_norm_one_sub_exp_mul_rpow (-θ + τ) hs0 hs1))
    (fun u _ ↦ ?_) measurableSet_Ioi
  change (2 * (Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (u : ℂ)‖ * u ^ (-(s + 1))) -
    Real.log ‖(1 : ℂ) - exp (I * ((θ + τ : ℝ) : ℂ)) * (u : ℂ)‖ * u ^ (-(s + 1))) -
    Real.log ‖(1 : ℂ) - exp (I * ((-θ + τ : ℝ) : ℂ)) * (u : ℂ)‖ * u ^ (-(s + 1)) =
    logKernelAngle θ τ u * u ^ (-(s + 1))
  rw [logKernelAngle_def]; ring

private lemma mellin_logKernelAngle_eq {θ τ s : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (hθ_lo : τ ≤ θ) (hθ_hi : θ ≤ Real.pi) (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ u in Ioi (0 : ℝ), logKernelAngle θ τ u * u ^ (-(s + 1))) =
      (Real.pi / (s * Real.sin (Real.pi * s))) * (2 * Real.cos (s * (Real.pi - θ)) -
        Real.cos (s * (τ - θ + Real.pi)) - Real.cos (s * (τ + θ - Real.pi))) := by
  let f := fun α u : ℝ ↦ Real.log ‖(1 : ℂ) - exp (I * (α : ℂ)) * (u : ℂ)‖ * u ^ (-(s + 1))
  have hi0 := integrableOn_log_norm_one_sub_exp_mul_rpow θ hs0 hs1
  have hi1 := integrableOn_log_norm_one_sub_exp_mul_rpow (θ + τ) hs0 hs1
  have hi2 := integrableOn_log_norm_one_sub_exp_mul_rpow (-θ + τ) hs0 hs1
  have hi01 : IntegrableOn (fun u ↦ 2 * f θ u - f (θ + τ) u) (Ioi 0) volume :=
    (hi0.const_mul 2).sub hi1
  have heq : EqOn (fun u : ℝ ↦ logKernelAngle θ τ u * u ^ (-(s + 1)))
      (fun u : ℝ ↦ (2 * f θ u - f (θ + τ) u) - f (-θ + τ) u) (Ioi 0) := fun u _ ↦
    show logKernelAngle θ τ u * u ^ (-(s + 1)) = (2 * f θ u - f (θ + τ) u) - f (-θ + τ) u by
      dsimp only [f]; rw [logKernelAngle_def]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hi01 hi2,
    integral_sub (hi0.const_mul 2) hi1, integral_const_mul, fact_int_formula θ hs0 hs1,
    fact_int_formula (θ + τ) hs0 hs1, fact_int_formula (-θ + τ) hs0 hs1,
    mellinPeriodicCos_of_mem_Icc s (α := θ) ⟨by linarith, by linarith⟩,
    mellinPeriodicCos_of_mem_Icc s (α := θ + τ) ⟨by linarith, by linarith⟩,
    ← mellinPeriodicCos_add_two_pi s (-θ + τ),
    mellinPeriodicCos_of_mem_Icc s (α := -θ + τ + 2 * Real.pi) ⟨by linarith, by linarith⟩,
    show s * (θ - Real.pi) = -(s * (Real.pi - θ)) by ring, Real.cos_neg,
    show s * (θ + τ - Real.pi) = s * (τ + θ - Real.pi) by ring,
    show s * (-θ + τ + 2 * Real.pi - Real.pi) = s * (τ - θ + Real.pi) by ring]; ring

private lemma tendsto_mellin_logKernelAngle_nhdsGT_zero (θ : ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτπ : τ < Real.pi) (hθ_lo : τ ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    Tendsto (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), logKernelAngle θ τ u * u ^ (-(s + 1)))
      (𝓝[>] 0) (𝓝 (τ ^ 2)) := by
  refine (tendsto_mellinCosCombination_nhdsGT_zero |θ| τ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have heq : (∫ u in Ioi (0 : ℝ), logKernelAngle θ τ u * u ^ (-(s + 1))) =
      ∫ u in Ioi (0 : ℝ), logKernelAngle |θ| τ u * u ^ (-(s + 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      show logKernelAngle θ τ u * u ^ (-(s + 1)) = logKernelAngle |θ| τ u * u ^ (-(s + 1)) by
        rw [logKernelAngle_abs]
  rw [heq, mellin_logKernelAngle_eq hτ0 hτπ hθ_lo hθ_hi hs.1 hs.2]

/-- Lemma 15 (Section 5): integrability on $(0, \infty)$ for
$s \in (0, 1)$ and small-$s$ limit $\lim_{s \to 0^+} \int_0^\infty L_{\zeta,\tau}(t)
t^{-(s+1)}\,dt = \tau^2$ for every $\tau \in (0, \pi)$ and $\zeta \in \mathbb{C} \setminus \{0\}$
with $|\arg(\zeta)| > \tau$. -/
theorem lem_whole_log_int {τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    {ζ : ℂ} (hζ : ζ ≠ 0) (harg : τ < |Complex.arg ζ|) :
    (∀ {s : ℝ}, 0 < s → s < 1 →
      IntegrableOn (fun t : ℝ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1))) (Set.Ioi 0) volume) ∧
    Tendsto (fun s : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), logKernelRoot ζ τ t * t ^ (-(s + 1)))
      (𝓝[>] 0) (𝓝 (τ ^ 2)) := by
  have hρ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ; set θ : ℝ := |arg ζ|
  have hfun : ∀ s : ℝ, (fun t : ℝ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1))) =
      fun t : ℝ ↦ logKernelAngle θ τ (t / ‖ζ‖) * t ^ (-(s + 1)) := fun s ↦ by
    ext t; rw [logKernelRoot_eq_logKernelAngle hζ]
  refine ⟨fun hs0 hs1 ↦ (hfun _) ▸
    (integrableOn_Ioi_comp_div_rpow hρ (integrableOn_logKernelAngle_rpow θ τ hs0 hs1)).1, ?_⟩
  have hcont : ContinuousAt (fun s : ℝ ↦ ‖ζ‖ ^ (-s)) 0 :=
    ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hρ.ne')
  have hpow_tend : Tendsto (fun s : ℝ ↦ ‖ζ‖ ^ (-s)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun s : ℝ ↦ ‖ζ‖ ^ (-s)) (𝓝 0) (𝓝 (‖ζ‖ ^ (-(0 : ℝ)))) := hcont.tendsto
    simp only [neg_zero, Real.rpow_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hint_tend := tendsto_mellin_logKernelAngle_nhdsGT_zero θ hτ0 hτπ
    (by rw [abs_of_nonneg (abs_nonneg _)]; exact harg.le)
    (by rw [abs_of_nonneg (abs_nonneg _)]; exact abs_arg_le_pi ζ)
  have hprod := hpow_tend.mul hint_tend; rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [hfun s, (integrableOn_Ioi_comp_div_rpow hρ
    (integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2)).2]

/-! ### Root-Sum Representation of the Truncated Mellin Transform -/

private lemma eval_pgfPoly_one' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) : eval 1 (pgfPoly X μ n) = 1 := by
  have heval : eval 1 (pgfPoly X μ n) = ∑ k ∈ Finset.range (n + 1), μ.real {ω : Ω | X ω = k} := by
    rw [pgfPoly_def]; induction (Finset.range (n + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, eval_add, eval_monomial, one_pow, mul_one,
          Finset.sum_insert ha, ih]
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ {ω : Ω | X ω = k}) :=
    fun _ _ _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have hmeas : ∀ k ∈ Finset.range (n + 1), MeasurableSet {ω : Ω | X ω = k} :=
    fun k _ ↦ hX (measurableSet_singleton k)
  have hunion : (⋃ k ∈ Finset.range (n + 1), {ω : Ω | X ω = k}) =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [hsupp] with ω hω; simp only [mem_iUnion, Finset.mem_range]
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨X ω, Nat.lt_succ_of_le hω, rfl⟩⟩
  rw [heval, ← measureReal_biUnion_finset hdisj hmeas, measureReal_congr hunion, probReal_univ]

private lemma logPotential_conj' {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    (n : ℕ) (z : ℂ) : logPotential X μ n (starRingEnd ℂ z) = logPotential X μ n z := by
  rw [logPotential_def, logPotential_def]
  have hhom : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; exact conj_ofReal r
  rw [show eval (starRingEnd ℂ z) ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
      starRingEnd ℂ (eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))) by
    rw [eval_map, eval_map, hom_eval₂ (pgfPoly X μ n) (algebraMap ℝ ℂ) (starRingEnd ℂ) z, hhom],
    norm_conj]

private lemma integrableOn_log_norm_one_sub_mul_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (w : ℂ) (s : ℝ) : IntegrableOn
      (fun t : ℝ ↦ Real.log ‖(1 : ℂ) - (t : ℂ) * w‖ * t ^ (-(s + 1))) (Ioc a b) volume := by
  have hint_log : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖(1 : ℂ) - (t : ℂ) * w‖) volume a b := by
    by_cases hw : w = 0
    · subst hw; simp [intervalIntegrable_const]
    · set r : ℂ := w⁻¹; by_cases hrim : r.im = 0
      · have hr_eq : r = (r.re : ℂ) := Complex.ext rfl hrim
        have hshift := (intervalIntegral.intervalIntegrable_log' (a := a - r.re)
          (b := b - r.re)).comp_sub_right r.re
        simp only [sub_add_cancel] at hshift
        refine (intervalIntegrable_const (c := Real.log ‖w‖).add hshift).congr_ae ?_
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton r.re))]
          with t ht
        have hfac : (1 : ℂ) - (t : ℂ) * w = (-w) * ((t - r.re : ℝ) : ℂ) := by
          have h1 : r * w = 1 := inv_mul_cancel₀ hw; rw [hr_eq] at h1; push_cast
          linear_combination -h1
        rw [hfac, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
          Real.log_mul (norm_ne_zero_iff.mpr hw) (abs_ne_zero.mpr (sub_ne_zero.mpr ht)),
          Real.log_abs]
      · refine (Continuous.log (by fun_prop) fun t ↦
          norm_ne_zero_iff.mpr ?_).intervalIntegrable a b
        intro h0; have hfac : (t : ℂ) - r = (-w⁻¹) * ((1 : ℂ) - (t : ℂ) * w) := by
          simp only [r]; field_simp [hw]; ring
        rw [h0, mul_zero] at hfac; have him := congrArg im hfac
        simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him; exact hrim him
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hint_log.mul_continuousOn ?_)
  exact ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt) fun t ht ↦ by
    rw [uIcc_of_le hab] at ht; exact Or.inl (lt_of_lt_of_le ha ht.1).ne'

private lemma integrableOn_logKernelRoot_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ζ : ℂ) (τ s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1))) (Ioc a b) volume := by
  have h1 := (integrableOn_log_norm_one_sub_mul_Ioc ha hab ζ⁻¹ s).const_mul 2
  have h2 := integrableOn_log_norm_one_sub_mul_Ioc ha hab (exp (I * (τ : ℂ)) * ζ⁻¹) s
  have h3 := integrableOn_log_norm_one_sub_mul_Ioc ha hab (exp (-I * (τ : ℂ)) * ζ⁻¹) s
  refine IntegrableOn.congr_fun ((h1.sub h2).sub h3) (fun t _ ↦ ?_) measurableSet_Ioc
  change (2 * (Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ * t ^ (-(s + 1))) -
    Real.log ‖(1 : ℂ) - (t : ℂ) * (exp (I * (τ : ℂ)) * ζ⁻¹)‖ * t ^ (-(s + 1))) -
    Real.log ‖(1 : ℂ) - (t : ℂ) * (exp (-I * (τ : ℂ)) * ζ⁻¹)‖ * t ^ (-(s + 1)) =
    logKernelRoot ζ τ t * t ^ (-(s + 1))
  rw [logKernelRoot_def, show exp (I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹ =
      (t : ℂ) * (exp (I * (τ : ℂ)) * ζ⁻¹) by ring,
    show exp (-I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹ = (t : ℂ) * (exp (-I * (τ : ℂ)) * ζ⁻¹) by ring]; ring

private lemma ae_eval_ray_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, eval (u * (t : ℂ)) p ≠ 0 := by
  have hinj : Function.Injective (fun t : ℝ ↦ u * (t : ℂ)) :=
    (mul_right_injective₀ hu).comp ofReal_injective
  have hsub : {t : ℝ | eval (u * (t : ℂ)) p = 0} ⊆
      (fun t : ℝ ↦ u * (t : ℂ)) ⁻¹' (p.roots.toFinset : Set ℂ) := fun t ht ↦ by
    rw [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]; exact ht
  exact compl_mem_ae_iff.mpr
    (((p.roots.toFinset.finite_toSet.preimage hinj.injOn).subset hsub).measure_zero volume)

private lemma multiset_prod_ne_zero {m : Multiset ℂ} (hne : ∀ z ∈ m, z ≠ 0) : m.prod ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      exact Multiset.prod_cons a s ▸ mul_ne_zero (hne a (Multiset.mem_cons_self a s))
        (ih fun z hz ↦ hne z (Multiset.mem_cons_of_mem hz))

private lemma log_norm_multiset_prod (m : Multiset ℂ) (w : ℂ) (hne : ∀ ζ ∈ m, w - ζ ≠ 0) :
    Real.log ‖(m.map (fun ζ : ℂ ↦ w - ζ)).prod‖ = (m.map (fun ζ : ℂ ↦ Real.log ‖w - ζ‖)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have ha : w - a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      have hs : ∀ ζ ∈ s, w - ζ ≠ 0 := fun ζ hζ ↦ hne ζ (Multiset.mem_cons_of_mem hζ)
      have hp : (s.map (fun ζ : ℂ ↦ w - ζ)).prod ≠ 0 := multiset_prod_ne_zero fun z hz ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hz; exact hs ζ hζ
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hp),
        ih hs, Multiset.map_cons, Multiset.sum_cons]

private lemma setIntegral_multiset_sum {α : Type*} (m : Multiset α) (f : α → ℝ → ℝ)
    {S : Set ℝ} (hf : ∀ a ∈ m, IntegrableOn (f a) S volume) :
    (∫ t in S, (m.map (fun a ↦ f a t)).sum) = (m.map (fun a ↦ ∫ t in S, f a t)).sum := by
  have hint_sum : ∀ m' : Multiset α, (∀ a ∈ m', IntegrableOn (f a) S volume) →
      IntegrableOn (fun t ↦ (m'.map (fun a ↦ f a t)).sum) S volume := by
    intro m' hm'; induction m' using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
        have hfun : (fun t ↦ ((a ::ₘ s).map (fun b ↦ f b t)).sum) =
            fun t ↦ f a t + (s.map (fun b ↦ f b t)).sum := by ext t; simp
        exact hfun ▸ (hm' a (Multiset.mem_cons_self a s)).add
          (ih fun b hb ↦ hm' b (Multiset.mem_cons_of_mem hb))
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have hfun : (fun t ↦ ((a ::ₘ s).map (fun b ↦ f b t)).sum) =
          fun t ↦ f a t + (s.map (fun b ↦ f b t)).sum := by ext t; simp
      rw [hfun, integral_add (hf a (Multiset.mem_cons_self a s))
        (hint_sum s fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)),
        ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)), Multiset.map_cons, Multiset.sum_cons]

private lemma multiset_kernel_sum_eq (m : Multiset ℂ) (τ t r c : ℝ)
    (hterm : ∀ ζ ∈ m, 2 * Real.log ‖(t : ℂ) - ζ‖ - Real.log ‖exp (I * (τ : ℂ)) * (t : ℂ) - ζ‖ -
      Real.log ‖exp (-I * (τ : ℂ)) * (t : ℂ) - ζ‖ = logKernelRoot ζ τ t) :
    (1 / 2) * (2 * (c + (m.map fun ζ ↦ Real.log ‖(t : ℂ) - ζ‖).sum) -
      (c + (m.map fun ζ ↦ Real.log ‖exp (I * (τ : ℂ)) * (t : ℂ) - ζ‖).sum) -
      (c + (m.map fun ζ ↦ Real.log ‖exp (-I * (τ : ℂ)) * (t : ℂ) - ζ‖).sum)) * r =
    (1 / 2) * (m.map fun ζ ↦ logKernelRoot ζ τ t * r).sum := by
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; ring
  | @cons a s ih =>
      have ha := congrArg (· * r) (hterm a (Multiset.mem_cons_self a s))
      have hs := ih fun b hb ↦ hterm b (Multiset.mem_cons_of_mem hb)
      simp only [Multiset.map_cons, Multiset.sum_cons]; linear_combination hs + (1 / 2) * ha

/-- Lemma 16 (Section 5): root-sum representation of the truncated Mellin
transform $H_{M,\tau,u_X}(s)$ for a bounded natural-number-valued random variable $X$ supported
almost everywhere on $\{0, \ldots, n\}$:
$$H_{M,\tau,u_X}(s) = \frac{1}{2} \sum_{\zeta} \int_{1/M}^M L_{\zeta,\tau}(t) t^{-(s+1)}\,dt,$$
where the sum ranges with multiplicity over the complex roots of $f_X$. -/
theorem lem_L_form {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ} {n : ℕ} (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n)
    {M : ℝ} (hM : 1 ≤ M) (τ s : ℝ) :
    truncatedMellin (logPotential X μ n) M τ s = (1 / 2) *
      (((pgfPoly X μ n).map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦
        ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))).sum := by
  set p : ℂ[X] := (pgfPoly X μ n).map (algebraMap ℝ ℂ); set u := logPotential X μ n
  have hp1 : eval (1 : ℂ) p = 1 := by
    have h1 := eval_map_apply (p := pgfPoly X μ n) (algebraMap ℝ ℂ) 1
    simp only [map_one] at h1; rw [h1, eval_pgfPoly_one' hX hsupp, map_one]
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp1
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have heval_prod : ∀ w : ℂ, eval w p = p.leadingCoeff * (p.roots.map (fun ζ ↦ w - ζ)).prod :=
    fun w ↦ by
      have h := congrArg (eval w) (C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := p))).symm
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
      simpa [Function.comp_def] using h
  have hlog_eval : ∀ w : ℂ, eval w p ≠ 0 →
      u w = Real.log ‖p.leadingCoeff‖ + (p.roots.map (fun ζ : ℂ ↦ Real.log ‖w - ζ‖)).sum := by
    intro w hw_ne
    have hprod_ne : (p.roots.map (fun ζ : ℂ ↦ w - ζ)).prod ≠ 0 := fun h0 ↦
      hw_ne (by rw [heval_prod w, h0, mul_zero])
    rw [show u w = Real.log ‖eval w p‖ from logPotential_def X μ n w, heval_prod w, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr hprod_ne),
      log_norm_multiset_prod p.roots w fun ζ hζ h0 ↦
        hprod_ne (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨ζ, hζ, h0⟩))]
  have hae0 : ∀ᵐ t : ℝ ∂volume, eval (t : ℂ) p ≠ 0 := by
    simpa using ae_eval_ray_ne_zero hp_ne one_ne_zero
  have hae1 := ae_eval_ray_ne_zero hp_ne (exp_ne_zero (I * (τ : ℂ)))
  have hae2 := ae_eval_ray_ne_zero hp_ne (exp_ne_zero (-I * (τ : ℂ)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [truncatedMellin_def]
  have hae_integrand :
      (fun t : ℝ ↦ (u (t : ℂ) - u (exp (I * (τ : ℂ)) * (t : ℂ))) * t ^ (-(s + 1)))
        =ᵐ[volume.restrict (Ioc (1 / M) M)] fun t : ℝ ↦
        (1 / 2) * (p.roots.map (fun ζ : ℂ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1)))).sum := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae0,
      ae_restrict_of_ae hae1, ae_restrict_of_ae hae2] with t _ ht0 ht1 ht2
    have hconj_eq : u (exp (-I * (τ : ℂ)) * (t : ℂ)) = u (exp (I * (τ : ℂ)) * (t : ℂ)) := by
      rw [show exp (-I * (τ : ℂ)) * (t : ℂ) = starRingEnd ℂ (exp (I * (τ : ℂ)) * (t : ℂ)) by
        simp only [map_mul, ← exp_conj, conj_I, conj_ofReal]]; exact logPotential_conj' X μ n _
    change (u (t : ℂ) - u (exp (I * (τ : ℂ)) * (t : ℂ))) * t ^ (-(s + 1)) =
      (1 / 2) * (p.roots.map (fun ζ : ℂ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1)))).sum
    rw [show u (t : ℂ) - u (exp (I * (τ : ℂ)) * (t : ℂ)) = (1 / 2) *
      (2 * u (t : ℂ) - u (exp (I * (τ : ℂ)) * (t : ℂ)) - u (exp (-I * (τ : ℂ)) * (t : ℂ))) by
        rw [hconj_eq]; ring, hlog_eval _ ht0, hlog_eval _ ht1, hlog_eval _ ht2]
    refine multiset_kernel_sum_eq p.roots τ t (t ^ (-(s + 1))) (Real.log ‖p.leadingCoeff‖) ?_
    intro ζ hζ; by_cases hζ0 : ζ = 0
    · subst hζ0; rw [logKernelRoot_def]
      simp only [sub_zero, inv_zero, mul_zero, norm_one, Real.log_one, norm_mul,
        show I * (τ : ℂ) = (τ : ℂ) * I by ring,
        show -I * (τ : ℂ) = ((-τ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
        one_mul]; ring
    · have hfac_w : ∀ w : ℂ, eval w p ≠ 0 →
          Real.log ‖w - ζ‖ = Real.log ‖ζ‖ + Real.log ‖(1 : ℂ) - w * ζ⁻¹‖ := fun w hw_ne ↦ by
        have hwζ_ne : w - ζ ≠ 0 := fun h0 ↦ hw_ne <| by
          rw [heval_prod w, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨ζ, hζ, h0⟩), mul_zero]
        have h1_eq : w - ζ = (-ζ) * ((1 : ℂ) - w * ζ⁻¹) := by field_simp [hζ0]; ring
        have h2_ne : (1 : ℂ) - w * ζ⁻¹ ≠ 0 := fun h0 ↦ hwζ_ne (by rw [h1_eq, h0, mul_zero])
        rw [h1_eq, norm_mul, norm_neg,
          Real.log_mul (norm_ne_zero_iff.mpr hζ0) (norm_ne_zero_iff.mpr h2_ne)]
      rw [hfac_w _ ht0, hfac_w _ ht1, hfac_w _ ht2, logKernelRoot_def]; ring
  rw [integral_congr_ae hae_integrand, integral_const_mul,
    setIntegral_multiset_sum p.roots (fun ζ t ↦ logKernelRoot ζ τ t * t ^ (-(s + 1)))
      (fun ζ _ ↦ integrableOn_logKernelRoot_Ioc (div_pos zero_lt_one hM_pos)
        (((div_le_one hM_pos).mpr hM).trans hM) ζ τ s)]

/-! ### Inversion Change of Variables and Unit-Interval Mellin Limit -/

private lemma inv_jacobian_rpow (g : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (s : ℝ) :
    |-(x ^ 2)⁻¹| • (g x⁻¹ * (x⁻¹) ^ (-(s + 1))) = g x⁻¹ * x ^ (s - 1) := by
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hx0)]
  have h1 : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le]; norm_num
  have h2 : (x⁻¹) ^ (-(s + 1)) = x ^ (s + 1) := by
    rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  rw [h1, h2, show x ^ (-2 : ℝ) * (g x⁻¹ * x ^ (s + 1)) = g x⁻¹ * (x ^ (-2 : ℝ) * x ^ (s + 1))
    by ring, ← Real.rpow_add hx0]; congr 2; ring

private lemma setIntegral_Ioc_zero_inv (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (∫ t in Ioc (0 : ℝ) c⁻¹, g t * t ^ (-(s + 1))) = ∫ x in Ioi c, g x⁻¹ * x ^ (s - 1) := by
  rw [integral_Ioc_eq_integral_Ioo]
  have himg : Inv.inv '' Ioi c = Ioo (0 : ℝ) c⁻¹ := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ ⟨inv_pos.mpr (lt_trans hc hx), inv_strictAnti₀ hc hx⟩,
      fun ht ↦ ⟨t⁻¹, (lt_inv_comm₀ ht.1 hc).mp ht.2, inv_inv t⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx ↦ (hasDerivAt_inv (lt_trans hc hx).ne').hasDerivWithinAt) inv_injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ inv_jacobian_rpow g (lt_trans hc hx) s

private lemma setIntegral_Ioc_inv (g : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℝ) :
    (∫ t in Ioc a b, g t * t ^ (-(s + 1))) = ∫ x in Ioc b⁻¹ a⁻¹, g x⁻¹ * x ^ (s - 1) := by
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have himg : Inv.inv '' Ioo b⁻¹ a⁻¹ = Ioo a b := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨?_, fun ⟨ht1, ht2⟩ ↦
      ⟨t⁻¹, ⟨inv_strictAnti₀ (lt_trans ha ht1) ht2, inv_strictAnti₀ ha ht1⟩, inv_inv t⟩⟩
    rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; have hx0 : 0 < x := lt_trans (inv_pos.mpr hb0) hx1
    exact ⟨(lt_inv_comm₀ ha hx0).mpr hx2, (inv_lt_comm₀ hx0 hb0).mpr hx1⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_inv (lt_trans (inv_pos.mpr hb0) hx.1).ne').hasDerivWithinAt)
    inv_injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    inv_jacobian_rpow g (lt_trans (inv_pos.mpr hb0) hx.1) s

private lemma setIntegral_Ioc_add_Ioc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c) volume) :
    (∫ x in Ioc a b, f x) + (∫ x in Ioc b c, f x) = ∫ x in Ioc a c, f x := by
  have hunion : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  rw [← hunion] at hf ⊢
  exact (setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)).symm

private lemma setIntegral_Ioc_add_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a) volume) :
    (∫ x in Ioc a b, f x) + (∫ x in Ioi b, f x) = ∫ x in Ioi a, f x := by
  have hunion : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  rw [← hunion] at hf ⊢
  exact (setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)).symm

private lemma tendsto_diff_half_integrals (θ τ : ℝ) :
    Tendsto (fun s : ℝ ↦ (∫ t in Ioc (0 : ℝ) 1, logKernelAngle θ τ t * t ^ (-(s + 1))) -
      ∫ t in Ioi (1 : ℝ), logKernelAngle θ τ t * t ^ (-(s + 1))) (𝓝[>] 0) (𝓝 0) := by
  have hint_L_Icc : IntegrableOn (logKernelAngle θ τ) (Icc 1 2) volume := by
    have hr : IntegrableOn (fun x : ℝ ↦ logKernelAngle θ τ x * x ^ (-((1 / 2 : ℝ) + 1)))
        (Icc 1 2) volume :=
      (integrableOn_logKernelAngle_rpow θ τ (by norm_num) (by norm_num)).mono_set
        (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (Icc 1 2) :=
      ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt)
        fun _ hx ↦ Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
    exact IntegrableOn.congr_fun (hr.mul_continuousOn hc isCompact_Icc) (fun x hx ↦
      show (logKernelAngle θ τ x * x ^ (-((1 / 2 : ℝ) + 1))) * x ^ (3 / 2 : ℝ) =
          logKernelAngle θ τ x by
        rw [mul_assoc, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx.1)]; norm_num)
      measurableSet_Icc
  have hint_mid := (hint_L_Icc.mono_set Ioc_subset_Icc_self).norm
  set C_mid : ℝ := ∫ x in Ioc (1 : ℝ) 2, ‖logKernelAngle θ τ x‖
  set B : ℝ → ℝ := fun s ↦ ((2 : ℝ) ^ (2 * s) - 1) * C_mid +
    8 * ((2 : ℝ) ^ (s - 1) / (1 - s) - (2 : ℝ) ^ (-s - 1) / (1 + s))
  have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt B 0 :=
      ContinuousAt.add (ContinuousAt.mul ((ContinuousAt.rpow continuousAt_const
          (continuousAt_const.mul continuousAt_id) (Or.inl two_ne_zero)).sub continuousAt_const)
          continuousAt_const)
        (continuousAt_const.mul (ContinuousAt.sub
          ((ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
            (Or.inl two_ne_zero)).div (continuousAt_const.sub continuousAt_id) (by norm_num))
          ((ContinuousAt.rpow continuousAt_const (continuousAt_neg.sub continuousAt_const)
            (Or.inl two_ne_zero)).div (continuousAt_const.add continuousAt_id) (by norm_num))))
    have hB0 : B 0 = 0 := by simp [B]
    have htend : Tendsto B (𝓝 0) (𝓝 (B 0)) := hcont.tendsto
    rw [hB0] at htend; exact htend.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hB_tend
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  have hs1 : s < 1 := by linarith [hs.2]
  have hinv_eq : (∫ t in Ioc (0 : ℝ) 1, logKernelAngle θ τ t * t ^ (-(s + 1))) =
      ∫ x in Ioi (1 : ℝ), logKernelAngle θ τ x * x ^ (s - 1) := by
    have h := setIntegral_Ioc_zero_inv (logKernelAngle θ τ) zero_lt_one s
    rw [inv_one] at h; rw [h]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      show logKernelAngle θ τ x⁻¹ * x ^ (s - 1) = logKernelAngle θ τ x * x ^ (s - 1) by
        rw [logKernelAngle_inv θ τ (lt_trans zero_lt_one hx)]
  have hint_neg := (integrableOn_logKernelAngle_rpow θ τ hs.1 hs1).mono_set
    (Ioi_subset_Ioi zero_le_one)
  have hr1 : IntegrableOn (fun x : ℝ ↦ x ^ (s - 2)) (Ioi 2) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) two_pos
  have hint_pos : IntegrableOn
      (fun x : ℝ ↦ logKernelAngle θ τ x * x ^ (s - 1)) (Ioi 1) volume := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ x ^ (s - 1)) (Icc 1 2) :=
      ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt)
        fun _ hx ↦ Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
    have h12 := (hint_L_Icc.mul_continuousOn hc1 isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hc2 : ContinuousOn (fun x : ℝ ↦ x ^ (2 * s)) (Ioi 2) :=
      ContinuousOn.rpow_const (fun _ _ ↦ continuousAt_id.continuousWithinAt)
        fun _ hx ↦ Or.inl (lt_trans two_pos hx).ne'
    have haesm : AEStronglyMeasurable (fun x : ℝ ↦ logKernelAngle θ τ x * x ^ (s - 1))
        (volume.restrict (Ioi 2)) :=
      ((hint_neg.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))).aestronglyMeasurable.mul
        (hc2.aestronglyMeasurable measurableSet_Ioi)).congr <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          change logKernelAngle θ τ x * x ^ (-(s + 1)) * x ^ (2 * s) =
            logKernelAngle θ τ x * x ^ (s - 1)
          rw [mul_assoc, ← Real.rpow_add (lt_trans two_pos hx)]; congr 2; ring
    have h2inf : IntegrableOn
        (fun x : ℝ ↦ logKernelAngle θ τ x * x ^ (s - 1)) (Ioi 2) volume := by
      refine (hr1.const_mul 8).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans two_pos hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc |logKernelAngle θ τ x| * x ^ (s - 1) ≤ (8 / x) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right (abs_logKernelAngle_le_of_two_le θ τ hx.out.le)
              (Real.rpow_nonneg hx0.le _)
        _ = 8 * (x ^ (-1 : ℝ) * x ^ (s - 1)) := by rw [Real.rpow_neg_one]; ring
        _ = 8 * x ^ (s - 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
    simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)] using h12.union h2inf
  have hint_diff : IntegrableOn
      (fun x : ℝ ↦ logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1)))) (Ioi 1) volume :=
    IntegrableOn.congr_fun (hint_pos.sub hint_neg) (fun x _ ↦
      show logKernelAngle θ τ x * x ^ (s - 1) - logKernelAngle θ τ x * x ^ (-(s + 1)) =
        logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1))) by ring) measurableSet_Ioi
  rw [hinv_eq, ← integral_sub hint_pos hint_neg,
    setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦
      show logKernelAngle θ τ x * x ^ (s - 1) - logKernelAngle θ τ x * x ^ (-(s + 1)) =
        logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1))) by ring),
    ← setIntegral_Ioc_add_Ioi (by norm_num : (1 : ℝ) ≤ 2) hint_diff]
  have hmid_le : ‖∫ x in Ioc (1 : ℝ) 2, logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1)))‖ ≤
      ((2 : ℝ) ^ (2 * s) - 1) * C_mid := by
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
      (hint_diff.mono_set (Ioc_subset_Ioi_self : Ioc (1 : ℝ) 2 ⊆ Ioi 1)).norm
      (hint_mid.const_mul _) measurableSet_Ioc fun x hx ↦ ?_).trans (by rw [integral_const_mul])
    have hx0 : 0 < x := lt_trans zero_lt_one hx.1
    have hfactor : x ^ (s - 1) - x ^ (-(s + 1)) = x ^ (-(s + 1)) * (x ^ (2 * s) - 1) := by
      rw [mul_sub, ← Real.rpow_add hx0, mul_one]; congr 2; ring
    have hp1 := Real.rpow_le_one_of_one_le_of_nonpos hx.1.le (by linarith [hs.1] : -(s + 1) ≤ 0)
    have hp2_nn := sub_nonneg.mpr (Real.one_le_rpow hx.1.le (by linarith [hs.1] : 0 ≤ 2 * s))
    have hp2_le : x ^ (2 * s) - 1 ≤ (2 : ℝ) ^ (2 * s) - 1 :=
      sub_le_sub_right (Real.rpow_le_rpow hx0.le hx.2 (by linarith [hs.1])) 1
    change ‖logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1)))‖ ≤
      ((2 : ℝ) ^ (2 * s) - 1) * ‖logKernelAngle θ τ x‖
    rw [norm_mul, hfactor, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hp2_nn),
      mul_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hp2_nn hp1).trans hp2_le)
      (norm_nonneg _)
  have htail_le : ‖∫ x in Ioi (2 : ℝ), logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1)))‖ ≤
      8 * ((2 : ℝ) ^ (s - 1) / (1 - s) - (2 : ℝ) ^ (-s - 1) / (1 + s)) := by
    have hr2 : IntegrableOn (fun x : ℝ ↦ x ^ (-s - 2)) (Ioi 2) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hs.1]) two_pos
    have hr12 : IntegrableOn (fun x : ℝ ↦ x ^ (s - 2) - x ^ (-s - 2)) (Ioi 2) volume :=
      hr1.sub hr2
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
      (hint_diff.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))).norm
      (hr12.const_mul 8) measurableSet_Ioi fun x hx ↦ ?_).trans (le_of_eq ?_)
    · have hx0 : 0 < x := lt_trans two_pos hx
      have hdiff_nn : 0 ≤ x ^ (s - 1) - x ^ (-(s + 1)) := sub_nonneg.mpr
        (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.out]) (by linarith [hs.1]))
      change ‖logKernelAngle θ τ x * (x ^ (s - 1) - x ^ (-(s + 1)))‖ ≤
        8 * (x ^ (s - 2) - x ^ (-s - 2))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hdiff_nn]
      calc |logKernelAngle θ τ x| * (x ^ (s - 1) - x ^ (-(s + 1)))
          ≤ (8 / x) * (x ^ (s - 1) - x ^ (-(s + 1))) :=
            mul_le_mul_of_nonneg_right (abs_logKernelAngle_le_of_two_le θ τ hx.out.le) hdiff_nn
        _ = 8 * (x ^ (-1 : ℝ) * x ^ (s - 1) - x ^ (-1 : ℝ) * x ^ (-(s + 1))) := by
            rw [Real.rpow_neg_one]; ring
        _ = 8 * (x ^ (s - 2) - x ^ (-s - 2)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2 <;> congr 1 <;> ring
    · rw [integral_const_mul, integral_sub hr1 hr2,
        integral_Ioi_rpow_of_lt (by linarith) two_pos,
        integral_Ioi_rpow_of_lt (by linarith [hs.1]) two_pos,
        show s - 2 + 1 = s - 1 by ring, show -s - 2 + 1 = -s - 1 by ring]; congr 1
      field_simp [show 1 - s ≠ 0 by linarith, show s - 1 ≠ 0 by linarith,
        show 1 + s ≠ 0 by linarith [hs.1], show -s - 1 ≠ 0 by linarith [hs.1]]; ring
  exact (norm_add_le _ _).trans (add_le_add hmid_le htail_le)

/-- Lemma 21 (Section 6): small-$s$ limit on the unit interval. For
$\tau \in (0, \pi)$ and $\tau < |\theta| \le \pi$,
$\lim_{s \to 0^+} \int_0^1 L_{\theta,\tau}(t) t^{-(s+1)}\,dt = \tau^2 / 2$. -/
theorem lem_int_0_to_1 {θ τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (hθ_lo : τ < |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    Tendsto (fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, logKernelAngle θ τ t * t ^ (-(s + 1)))
      (𝓝[>] 0) (𝓝 (τ ^ 2 / 2)) := by
  have hhalf := ((tendsto_mellin_logKernelAngle_nhdsGT_zero θ hτ0 hτπ hθ_lo.le hθ_hi).add
    (tendsto_diff_half_integrals θ τ)).div_const 2
  rw [add_zero] at hhalf; refine hhalf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [← setIntegral_Ioc_add_Ioi zero_le_one (integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2),
    ← integral_Ioc_eq_integral_Ioo]; ring

private lemma tendsto_int_1_to_infty (θ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (hθ_lo : τ < |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    Tendsto (fun s : ℝ ↦ ∫ t in Ioi (1 : ℝ), logKernelAngle θ τ t * t ^ (-(s + 1)))
      (𝓝[>] 0) (𝓝 (τ ^ 2 / 2)) := by
  have hhalf := ((tendsto_mellin_logKernelAngle_nhdsGT_zero θ hτ0 hτπ hθ_lo.le hθ_hi).sub
    (tendsto_diff_half_integrals θ τ)).div_const 2
  rw [sub_zero] at hhalf; refine hhalf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [← setIntegral_Ioc_add_Ioi zero_le_one (integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2)]
  ring

/-! ### Truncated Mellin Lower Bounds for Individual Roots -/

private lemma setIntegral_nonpos_of_forall {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ}
    (hf : ∀ x ∈ S, f x ≤ 0) : ∫ x in S, f x ≤ 0 := by
  rw [← neg_nonneg, ← integral_neg]
  exact setIntegral_nonneg hS fun x hx ↦ neg_nonneg.mpr (hf x hx)

private lemma setIntegral_logKernelRoot_Ioc {ζ : ℂ} (hζ : ζ ≠ 0) {M : ℝ} (hM0 : 0 < M)
    (τ s : ℝ) : (∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) =
      ‖ζ‖ ^ (-s) * ∫ x in Ioc ((1 / M) / ‖ζ‖) (M / ‖ζ‖),
        logKernelAngle |arg ζ| τ x * x ^ (-(s + 1)) := by
  have hcongr : EqOn (fun t : ℝ ↦ logKernelRoot ζ τ t * t ^ (-(s + 1)))
      (fun t : ℝ ↦ logKernelAngle |arg ζ| τ (t / ‖ζ‖) * t ^ (-(s + 1))) (Ioc (1 / M) M) :=
    fun t _ ↦ by simp only [logKernelRoot_eq_logKernelAngle hζ]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  exact setIntegral_Ioc_comp_div_rpow (logKernelAngle |arg ζ| τ) (norm_pos_iff.mpr hζ)
    (div_nonneg zero_le_one hM0.le) s

private lemma local_case_lower_bound (θ : ℝ) {ε a b τ s K : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (ha0 : 0 < a) (hs0 : 0 < s) (hs1 : s < 1)
    (hnn_ab : ∀ x ∈ Ioc a b, 0 ≤ logKernelAngle θ τ x)
    (hnn_small : ∀ x ∈ Ioo 1 ((1 - ε / 2)⁻¹), 0 ≤ logKernelAngle θ τ x)
    (hsub : (a ≤ 1 - ε / 2 ∧ 1 ≤ b) ∨ (a ≤ 1 ∧ (1 - ε / 2)⁻¹ ≤ b))
    (hK : ∀ s' : ℝ, -1 ≤ s' → (∀ t ∈ Ioo 1 ((1 - ε / 2)⁻¹), 0 ≤ logKernelAngle θ τ t) →
      K ≤ ∫ x in Ioc (1 - ε / 2) 1, logKernelAngle θ τ x * x ^ (-(s' + 1))) :
    K ≤ ∫ x in Ioc a b, logKernelAngle θ τ x * x ^ (-(s + 1)) := by
  have hint := integrableOn_logKernelAngle_rpow θ τ hs0 hs1
  have hnn_int : ∀ {p q : ℝ}, 0 < p → a ≤ p → q ≤ b →
      0 ≤ ∫ x in Ioc p q, logKernelAngle θ τ x * x ^ (-(s + 1)) := fun hp hap hqb ↦
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      mul_nonneg (hnn_ab x ⟨lt_of_le_of_lt hap hx.1, le_trans hx.2 hqb⟩)
        (Real.rpow_nonneg (lt_trans hp hx.1).le _)
  rcases hsub with ⟨ha_hi, hb_lo⟩ | ⟨ha_hi, hb_lo⟩
  · have h2 : 1 - ε / 2 ≤ 1 := by linarith
    have hs_l := setIntegral_Ioc_add_Ioc ha_hi h2 (hint.mono_set fun _ hx ↦ lt_trans ha0 hx.1)
    have hs_r := setIntegral_Ioc_add_Ioc (le_trans ha_hi h2) hb_lo
      (hint.mono_set fun _ hx ↦ lt_trans ha0 hx.1)
    linarith [hK s (by linarith) hnn_small,
      hnn_int ha0 le_rfl (le_trans h2 hb_lo), hnn_int zero_lt_one (le_trans ha_hi h2) le_rfl]
  · set c : ℝ := (1 - ε / 2)⁻¹; have h1m_pos : 0 < 1 - ε / 2 := by linarith
    have hc_ge1 : 1 ≤ c := (one_le_inv₀ h1m_pos).mpr (by linarith)
    have hs_l := setIntegral_Ioc_add_Ioc ha_hi hc_ge1 (hint.mono_set fun _ hx ↦ lt_trans ha0 hx.1)
    have hs_r := setIntegral_Ioc_add_Ioc (le_trans ha_hi hc_ge1) hb_lo
      (hint.mono_set fun _ hx ↦ lt_trans ha0 hx.1)
    have hmid : K ≤ ∫ x in Ioc 1 c, logKernelAngle θ τ x * x ^ (-(s + 1)) := by
      rw [setIntegral_Ioc_inv (logKernelAngle θ τ) zero_lt_one hc_ge1 s,
        show c⁻¹ = 1 - ε / 2 from inv_inv _, inv_one,
        setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          show logKernelAngle θ τ y⁻¹ * y ^ (s - 1) = logKernelAngle θ τ y * y ^ (-((-s) + 1)) by
            rw [logKernelAngle_inv θ τ (lt_trans h1m_pos hy.1)]; congr 2; ring]
      exact hK (-s) (by linarith) hnn_small
    linarith [hnn_int ha0 le_rfl (le_trans hc_ge1 hb_lo),
      hnn_int (lt_of_lt_of_le zero_lt_one hc_ge1) (le_trans ha_hi hc_ge1) le_rfl]

private lemma mainLogBound_core {ε M τ K : ℝ} {ζ : ℂ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (hM : 1 + ε ≤ M) (hτ0 : 0 < τ) (hτπ : τ < Real.pi)
    (hζ : ζ ≠ 0) (harg : τ < |arg ζ|) (hζ_lo : M⁻¹ ≤ ‖ζ‖) (hζ_hi : ‖ζ‖ ≤ M)
    (hK_hi : K ≤ τ ^ 2 / 4)
    (hK : Real.pi / 4 ≤ |arg ζ| → ∀ s' : ℝ, -1 ≤ s' →
      (∀ t ∈ Ioo 1 ((1 - ε / 2)⁻¹), 0 ≤ logKernelAngle |arg ζ| τ t) →
      K ≤ ∫ x in Ioc (1 - ε / 2) 1, logKernelAngle |arg ζ| τ x * x ^ (-(s' + 1))) :
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ ∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) ∧
    (Real.pi / 4 ≤ |arg ζ| → ∀ᶠ s : ℝ in 𝓝[>] 0,
      ‖ζ‖ ^ (-s) * K ≤ ∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) := by
  set ρ : ℝ := ‖ζ‖; set θ : ℝ := |arg ζ|
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hζ; have hM_pos : 0 < M := by linarith
  have hθ_abs : |θ| = θ := abs_of_nonneg (abs_nonneg _)
  have hθ_hi : θ ≤ Real.pi := abs_arg_le_pi ζ
  set a : ℝ := (1 / M) / ρ; set b : ℝ := M / ρ
  have ha_pos : 0 < a := div_pos (div_pos zero_lt_one hM_pos) hρ_pos
  have ha_le1 : a ≤ 1 := by
    simp only [a, one_div]; rw [div_le_one hρ_pos]
    exact (inv_anti₀ hM_pos (by linarith)).trans hζ_lo
  have hb_ge1 : 1 ≤ b := (one_le_div hρ_pos).mpr hζ_hi; have hab : a ≤ b := ha_le1.trans hb_ge1
  have hscale : ∀ s : ℝ, (∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) =
      ρ ^ (-s) * ∫ x in Ioc a b, logKernelAngle θ τ x * x ^ (-(s + 1)) :=
    fun s ↦ setIntegral_logKernelRoot_Ioc hζ hM_pos τ s
  have hsub_cases : (a ≤ 1 - ε / 2 ∧ 1 ≤ b) ∨ (a ≤ 1 ∧ (1 - ε / 2)⁻¹ ≤ b) := by
    rcases le_or_gt 1 ρ with hρ1 | hρ1
    · refine Or.inl ⟨?_, hb_ge1⟩
      have ha_invM : a ≤ M⁻¹ := by
        simp only [a, one_div]; exact div_le_self (inv_nonneg.mpr hM_pos.le) hρ1
      exact ha_invM.trans ((inv_anti₀ (by linarith) hM).trans
        (by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith))
    · refine Or.inr ⟨ha_le1, ?_⟩
      have hb_M : M ≤ b := by simp only [b]; rw [le_div_iff₀ hρ_pos]; nlinarith
      exact (show (1 - ε / 2)⁻¹ ≤ 1 + ε by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith).trans (hM.trans hb_M)
  have hfrom_quarter : (∀ᶠ s : ℝ in 𝓝[>] 0,
        τ ^ 2 / 4 ≤ ∫ x in Ioc a b, logKernelAngle θ τ x * x ^ (-(s + 1))) →
      (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ ∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) ∧
      (Real.pi / 4 ≤ θ → ∀ᶠ s : ℝ in 𝓝[>] 0,
        ρ ^ (-s) * K ≤ ∫ t in Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) := by
    intro hev; refine ⟨?_, fun _ ↦ ?_⟩
    · filter_upwards [hev] with s hs
      rw [hscale s]; exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (le_trans (by positivity) hs)
    · filter_upwards [hev] with s hs
      rw [hscale s]
      exact mul_le_mul_of_nonneg_left (hK_hi.trans hs) (Real.rpow_nonneg hρ_pos.le _)
  obtain ⟨hsign1, hsign2⟩ := lem_sign_change hτ0 hτπ
  have hτ_sq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ0
  rcases le_or_gt (Real.pi / 2) θ with hθ_big | hθ_small
  · have hnn_all := hsign2 θ hθ_big hθ_hi; refine ⟨?_, fun hθ4 ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _
      rw [hscale s]; exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _)
        (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
          mul_nonneg (hnn_all x (lt_trans ha_pos hx.1))
            (Real.rpow_nonneg (lt_trans ha_pos hx.1).le _))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [hscale s]; exact mul_le_mul_of_nonneg_left
        (local_case_lower_bound θ hε0 hε_half ha_pos hs.1 hs.2
          (fun x hx ↦ hnn_all x (lt_trans ha_pos hx.1))
          (fun x hx ↦ hnn_all x (lt_trans zero_lt_one hx.1)) hsub_cases (hK hθ4))
        (Real.rpow_nonneg hρ_pos.le _)
  · obtain ⟨lam, hlam1, hnn_lam, hnp_lam⟩ := hsign1 θ harg hθ_small
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
    have hnp_low : ∀ x ∈ Ioc 0 lam⁻¹, logKernelAngle θ τ x ≤ 0 := fun x hx ↦ by
      rw [← logKernelAngle_inv θ τ hx.1]; exact hnp_lam x⁻¹ ((le_inv_comm₀ hx.1 hlam_pos).mp hx.2)
    have hnn_mid : ∀ x ∈ Icc lam⁻¹ 1, 0 ≤ logKernelAngle θ τ x := fun x hx ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hlam_pos) hx.1
      rw [← logKernelAngle_inv θ τ hx0]
      exact hnn_lam x⁻¹ ⟨(one_le_inv₀ hx0).mpr hx.2, (inv_le_comm₀ hx0 hlam_pos).mpr hx.1⟩
    have hint_np : ∀ {S : Set ℝ} {s : ℝ}, MeasurableSet S → S ⊆ Ioi 0 →
        (∀ x ∈ S, logKernelAngle θ τ x ≤ 0) →
        ∫ x in S, logKernelAngle θ τ x * x ^ (-(s + 1)) ≤ 0 := fun hS hS0 hf ↦
      setIntegral_nonpos_of_forall hS fun x hx ↦
        mul_nonpos_of_nonpos_of_nonneg (hf x hx) (Real.rpow_nonneg (hS0 hx).le _)
    have hint_nn : ∀ {S : Set ℝ} {s : ℝ}, MeasurableSet S → S ⊆ Ioi 0 →
        (∀ x ∈ S, 0 ≤ logKernelAngle θ τ x) →
        0 ≤ ∫ x in S, logKernelAngle θ τ x * x ^ (-(s + 1)) := fun hS hS0 hf ↦
      setIntegral_nonneg hS fun x hx ↦ mul_nonneg (hf x hx) (Real.rpow_nonneg (hS0 hx).le _)
    rcases le_or_gt lam b with h_b_big | h_b_small
    · rcases le_or_gt a lam⁻¹ with h_a_small | h_a_big
      · apply hfrom_quarter
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_mellin_logKernelAngle_nhdsGT_zero θ
          hτ0 hτπ (hθ_abs.symm ▸ harg.le) (hθ_abs.symm ▸ hθ_hi)).eventually
          (Ici_mem_nhds (by linarith : τ ^ 2 / 4 < τ ^ 2))] with s hs hge
        have hint := integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2
        have htot := setIntegral_Ioc_add_Ioi (ha_pos.le.trans hab) hint
        have hlow := setIntegral_Ioc_add_Ioc ha_pos.le hab (hint.mono_set fun _ hx ↦ hx.1)
        linarith [mem_Ici.mp hge, hint_np (s := s) measurableSet_Ioc (fun _ hx ↦ hx.1)
          (fun x hx ↦ hnp_low x ⟨hx.1, hx.2.trans h_a_small⟩),
          hint_np (s := s) measurableSet_Ioi (fun _ hx ↦ lt_trans (lt_of_lt_of_le ha_pos hab) hx)
            (fun x hx ↦ hnp_lam x (h_b_big.trans hx.out.le))]
      · apply hfrom_quarter
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_int_1_to_infty θ hτ0 hτπ
          (hθ_abs.symm ▸ harg) (hθ_abs.symm ▸ hθ_hi)).eventually
          (Ici_mem_nhds (by linarith : τ ^ 2 / 4 < τ ^ 2 / 2))] with s hs hge
        have hint := integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2
        have hs_ab := setIntegral_Ioc_add_Ioc ha_le1 hb_ge1
          (hint.mono_set fun _ hx ↦ lt_trans ha_pos hx.1)
        have hs_1inf := setIntegral_Ioc_add_Ioi hb_ge1
          (hint.mono_set (Ioi_subset_Ioi zero_le_one))
        linarith [mem_Ici.mp hge,
          hint_nn (s := s) measurableSet_Ioc (fun _ hx ↦ lt_trans ha_pos hx.1)
            (fun x hx ↦ hnn_mid x ⟨h_a_big.le.trans hx.1.le, hx.2⟩),
          hint_np (s := s) measurableSet_Ioi
            (fun _ hx ↦ lt_trans (lt_of_lt_of_le zero_lt_one hb_ge1) hx)
            (fun x hx ↦ hnp_lam x (h_b_big.trans hx.out.le))]
    · rcases le_or_gt a lam⁻¹ with h_a_small | h_a_big
      · apply hfrom_quarter
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (lem_int_0_to_1 (θ := θ) hτ0 hτπ
          (hθ_abs.symm ▸ harg) (hθ_abs.symm ▸ hθ_hi)).eventually
          (Ici_mem_nhds (by linarith : τ ^ 2 / 4 < τ ^ 2 / 2))] with s hs hge
        have hint := integrableOn_logKernelAngle_rpow θ τ hs.1 hs.2
        have hs_0b := setIntegral_Ioc_add_Ioc ha_pos.le hab (hint.mono_set fun _ hx ↦ hx.1)
        have hs_01b := setIntegral_Ioc_add_Ioc zero_le_one hb_ge1 (hint.mono_set fun _ hx ↦ hx.1)
        have hge' : τ ^ 2 / 4 ≤ ∫ t in Ioc (0 : ℝ) 1, logKernelAngle θ τ t * t ^ (-(s + 1)) := by
          rw [integral_Ioc_eq_integral_Ioo]; exact hge
        linarith [hint_np (s := s) measurableSet_Ioc (fun _ hx ↦ hx.1)
          (fun x hx ↦ hnp_low x ⟨hx.1, hx.2.trans h_a_small⟩),
          hint_nn (s := s) measurableSet_Ioc (fun _ hx ↦ lt_trans zero_lt_one hx.1)
            (fun x hx ↦ hnn_lam x ⟨hx.1.le, hx.2.trans h_b_small.le⟩)]
      · have hnn_ab : ∀ x ∈ Ioc a b, 0 ≤ logKernelAngle θ τ x := fun x hx ↦ by
          rcases le_or_gt x 1 with hx1 | hx1
          · exact hnn_mid x ⟨h_a_big.le.trans hx.1.le, hx1⟩
          · exact hnn_lam x ⟨hx1.le, hx.2.trans h_b_small.le⟩
        refine ⟨?_, fun hθ4 ↦ ?_⟩
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s _
          rw [hscale s]; exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _)
            (hint_nn measurableSet_Ioc (fun _ hx ↦ lt_trans ha_pos hx.1) hnn_ab)
        · have hlam_gt_c : (1 - ε / 2)⁻¹ < lam := by
            rcases hsub_cases with ⟨ha_hi, _⟩ | ⟨_, hb_lo⟩
            · exact (inv_lt_comm₀ (by linarith) hlam_pos).mpr (lt_of_lt_of_le h_a_big ha_hi)
            · exact lt_of_le_of_lt hb_lo h_b_small
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          rw [hscale s]; exact mul_le_mul_of_nonneg_left
            (local_case_lower_bound θ hε0 hε_half ha_pos hs.1 hs.2 hnn_ab
              (fun x hx ↦ hnn_lam x ⟨hx.1.le, hx.2.le.trans hlam_gt_c.le⟩) hsub_cases (hK hθ4))
            (Real.rpow_nonneg hρ_pos.le _)

/-- Lemma 18 (Section 6): truncated Mellin lower bound for a root
$\zeta \ne 0$ with $M^{-1} \le \|\zeta\| \le M$ and $|\arg(\zeta)| > \tau$: non-negativity for
small $s > 0$, and quantitative lower bound
$\|\zeta\|^{-s} 2^{-10} \varepsilon \tau^2 (1 + f(\tau))$ when $|\arg(\zeta)| \ge \pi/4$. -/
theorem lem_mainLogBound :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧ ∀ {ε M τ : ℝ} {ζ : ℂ},
      0 < ε → ε < 1 / 2 → 1 + ε ≤ M → 0 < τ → τ < Real.pi →
      ζ ≠ 0 → τ < |Complex.arg ζ| → M⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ M →
      (∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) ∧
      (Real.pi / 4 ≤ |Complex.arg ζ| → ∀ᶠ s : ℝ in 𝓝[>] 0,
        ‖ζ‖ ^ (-s) * (2 : ℝ) ^ (-10 : ℤ) * ε * τ ^ 2 * (1 + f τ) ≤
          ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))) := by
  refine ⟨fun τ : ℝ ↦ -25 * τ ^ 2, ?_, ?_⟩
  · have hcont : ContinuousAt (fun τ : ℝ ↦ -25 * τ ^ 2) 0 := by fun_prop
    have ht : Tendsto (fun τ : ℝ ↦ -25 * τ ^ 2) (𝓝 0) (𝓝 (-25 * (0 : ℝ) ^ 2)) := hcont.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · intro ε M τ ζ hε0 hε_half hM hτ0 hτπ hζ harg hζ_lo hζ_hi
    set K : ℝ := (2 : ℝ) ^ (-10 : ℤ) * ε * τ ^ 2 * (1 + (-25 * τ ^ 2))
    have hK_hi : K ≤ τ ^ 2 / 4 := by
      have h1 : 1 + (-25 * τ ^ 2) ≤ 1 := by nlinarith [sq_nonneg τ]
      have h2 : (2 : ℝ) ^ (-10 : ℤ) * ε ≤ 1 / 4 := by
        have : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
        linarith
      calc K ≤ (2 : ℝ) ^ (-10 : ℤ) * ε * τ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 : ℝ) ^ (-10 : ℤ) * ε) * τ ^ 2 := by ring
        _ ≤ (1 / 4) * τ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg τ)
        _ = τ ^ 2 / 4 := by ring
    have hcore := mainLogBound_core hε0 hε_half hM hτ0 hτπ hζ harg hζ_lo hζ_hi hK_hi
      fun hθ4 s' hs' hnn ↦ by
        have hq := lem_small_log_bound_quad hτ0 (by rw [abs_abs]; exact hθ4)
          (by rw [abs_abs]; exact abs_arg_le_pi ζ) hs' (half_pos hε0) (by linarith) hnn
        rwa [show K = ((ε / 2) * τ ^ 2 / 512) * (1 - 25 * τ ^ 2) by simp only [K]; norm_num; ring]
    refine ⟨hcore.1, fun hθ4 ↦ ?_⟩
    filter_upwards [hcore.2 hθ4] with s hs; simpa only [K, mul_assoc] using hs

/-- Explicit small-$\tau$ specialization of the truncated Mellin lower bound for $\tau \in
(0, 1/2]$, $\varepsilon \in (0, 1/2)$, $M \ge 1 + \varepsilon$, and $|\arg(\zeta)| \ge \pi/4$. -/
theorem lem_mainLogBound_explicit {ε M τ : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hM : 1 + ε ≤ M) (hτ0 : 0 < τ) (hτ_half : τ ≤ 1 / 2) {ζ : ℂ} (hζ : ζ ≠ 0)
    (harg : Real.pi / 4 ≤ |Complex.arg ζ|) (hζ_lo : M⁻¹ ≤ ‖ζ‖) (hζ_hi : ‖ζ‖ ≤ M) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ‖ζ‖ ^ (-s) * (ε * τ ^ 2 / 8192) ≤
      ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := by
  have hK_hi : ε * τ ^ 2 / 8192 ≤ τ ^ 2 / 4 := by
    have : ε / 8192 ≤ 1 / 4 := by linarith
    nlinarith [sq_nonneg τ]
  exact (mainLogBound_core hε0 hε_half hM hτ0 (by linarith [Real.pi_gt_three]) hζ
    (by linarith [Real.pi_gt_three]) hζ_lo hζ_hi hK_hi fun hθ4 s' hs' hnn ↦ by
      have hexp := lem_small_log_bound_explicit hτ0 hτ_half (by rw [abs_abs]; exact hθ4)
        (by rw [abs_abs]; exact abs_arg_le_pi ζ) hs' (half_pos hε0) (by linarith) hnn
      linarith).2 harg

/-- Lemma 19 (Section 6): truncated Mellin lower bound when
$(\alpha M)^{-1} \le \|\zeta\| \le \alpha M$ with $\alpha \in (0, 1)$ and
$|\arg(\zeta)| > \tau$. -/
theorem lem_mainLogBound2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {α τ M : ℝ} {ζ : ℂ},
      0 < α → α < 1 → 0 < τ → τ < Real.pi → 0 < M →
      ζ ≠ 0 → (α * M)⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ α * M → τ < |Complex.arg ζ| →
      ∀ᶠ s : ℝ in 𝓝[>] 0, ‖ζ‖ ^ (-s) * (τ ^ 2 / 2 - C * α ^ (1 - s)) ≤
        ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := by
  refine ⟨24, by norm_num, fun {α τ M ζ} hα0 hα1 hτ0 hτπ hM0 hζ hζ_lo hζ_hi harg ↦ ?_⟩
  set ρ : ℝ := ‖ζ‖; set θ : ℝ := |arg ζ|
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hζ; have hαM_pos : 0 < α * M := mul_pos hα0 hM0
  have hθ_abs : |θ| = θ := abs_of_nonneg (abs_nonneg _)
  have hθ_hi : θ ≤ Real.pi := abs_arg_le_pi ζ
  rcases le_or_gt α (1 / 2) with hα_half | hα_half
  · set a : ℝ := (1 / M) / ρ; set b : ℝ := M / ρ
    have ha_pos : 0 < a := div_pos (div_pos zero_lt_one hM0) hρ_pos
    have ha_le_α : a ≤ α := by
      simp only [a, one_div]; rw [div_le_iff₀ hρ_pos, inv_le_iff_one_le_mul₀ hM0]
      have := mul_le_mul_of_nonneg_left hζ_lo hαM_pos.le
      rw [mul_inv_cancel₀ hαM_pos.ne'] at this; linarith
    have hb_ge_invα : α⁻¹ ≤ b := by
      simp only [b]; rw [le_div_iff₀ hρ_pos, inv_mul_le_iff₀ hα0]; linarith
    have ha_half : a ≤ 1 / 2 := ha_le_α.trans hα_half
    have hb_two : 2 ≤ b :=
      (by rw [le_inv_comm₀ two_pos hα0]; norm_num; exact hα_half : (2 : ℝ) ≤ α⁻¹).trans hb_ge_invα
    have hτ_sq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ0
    have hab : a ≤ b := by linarith
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      (tendsto_mellin_logKernelAngle_nhdsGT_zero θ hτ0 hτπ (hθ_abs.symm ▸ harg.le)
        (hθ_abs.symm ▸ hθ_hi)).eventually (Ici_mem_nhds (by linarith : τ ^ 2 / 2 < τ ^ 2))]
      with s hs hge
    have hs1 : s < 1 := by linarith [hs.2]
    rw [setIntegral_logKernelRoot_Ioc hζ hM0 τ s]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ_pos.le _)
    have hint := integrableOn_logKernelAngle_rpow θ τ hs.1 hs1
    have hsplit1 := setIntegral_Ioc_add_Ioi (ha_pos.le.trans hab) hint
    have hsplit2 := setIntegral_Ioc_add_Ioc ha_pos.le hab (hint.mono_set fun _ hx ↦ hx.1)
    have hI1_bound :
        |∫ x in Ioc 0 a, logKernelAngle θ τ x * x ^ (-(s + 1))| ≤ 16 * α ^ (1 - s) := by
      have hdom_eq : (∫ x in Ioc (0 : ℝ) a, (8 * x) * x ^ (-(s + 1))) =
          8 * a ^ (1 - s) / (1 - s) := by
        have hinv := setIntegral_Ioc_zero_inv (fun x ↦ 8 * x) (inv_pos.mpr ha_pos) s
        rw [inv_inv] at hinv; rw [hinv]
        have hcongr : EqOn (fun x : ℝ ↦ 8 * x⁻¹ * x ^ (s - 1)) (fun x : ℝ ↦ 8 * x ^ (s - 2))
            (Ioi a⁻¹) := fun x hx ↦ show 8 * x⁻¹ * x ^ (s - 1) = 8 * x ^ (s - 2) by
          rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add (lt_trans (inv_pos.mpr ha_pos) hx)]
          congr 2; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr ha_pos),
          show s - 2 + 1 = -(1 - s) by ring, Real.inv_rpow ha_pos.le,
          ← Real.rpow_neg ha_pos.le, neg_neg]; field_simp [show 1 - s ≠ 0 by linarith]
      have hdom_int : IntegrableOn (fun x : ℝ ↦ (8 * x) * x ^ (-(s + 1))) (Ioc 0 a) volume := by
        by_contra hnot; rw [integral_undef hnot] at hdom_eq
        linarith [show 0 < 8 * a ^ (1 - s) / (1 - s) by positivity]
      have hle_norm := (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
        (hint.mono_set (Ioc_subset_Ioi_self : Ioc 0 a ⊆ Ioi 0)).norm hdom_int measurableSet_Ioc
        fun x hx ↦ show ‖logKernelAngle θ τ x * x ^ (-(s + 1))‖ ≤ (8 * x) * x ^ (-(s + 1)) by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
          exact mul_le_mul_of_nonneg_right
            (abs_logKernelAngle_le_of_le_half θ τ hx.1.le (hx.2.trans ha_half))
            (Real.rpow_nonneg hx.1.le _)
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Ioc 0 a, logKernelAngle θ τ x * x ^ (-(s + 1))‖
          ≤ 8 * a ^ (1 - s) / (1 - s) := hdom_eq ▸ hle_norm
        _ ≤ 8 * α ^ (1 - s) / (1 / 2) := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le ha_le_α (by linarith))
              (by norm_num)) (by norm_num) (by linarith [hs.2])
        _ = 16 * α ^ (1 - s) := by ring
    have hI2_bound : |∫ x in Ioi b, logKernelAngle θ τ x * x ^ (-(s + 1))| ≤ 8 * α ^ (1 - s) := by
      have hdom_int : IntegrableOn (fun x : ℝ ↦ 8 * x ^ (-s - 2)) (Ioi b) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith [hs.1]) (by linarith)).const_mul 8
      have hle_norm := (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
        (hint.mono_set (Ioi_subset_Ioi (by linarith))).norm hdom_int measurableSet_Ioi
        fun x hx ↦ show ‖logKernelAngle θ τ x * x ^ (-(s + 1))‖ ≤ 8 * x ^ (-s - 2) by
          have hx2 : 2 < x := lt_of_le_of_lt hb_two hx; have hx0 : 0 < x := by linarith
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
          calc |logKernelAngle θ τ x| * x ^ (-(s + 1)) ≤ (8 / x) * x ^ (-(s + 1)) :=
                mul_le_mul_of_nonneg_right (abs_logKernelAngle_le_of_two_le θ τ hx2.le)
                  (Real.rpow_nonneg hx0.le _)
            _ = 8 * (x ^ (-1 : ℝ) * x ^ (-(s + 1))) := by rw [Real.rpow_neg_one]; ring
            _ = 8 * x ^ (-s - 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Ioi b, logKernelAngle θ τ x * x ^ (-(s + 1))‖
          ≤ ∫ x in Ioi b, 8 * x ^ (-s - 2) := hle_norm
        _ = 8 * b ^ (-(1 + s)) / (1 + s) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hs.1]) (by linarith),
              show -s - 2 + 1 = -(1 + s) by ring]; field_simp [show 1 + s ≠ 0 by linarith [hs.1]]
        _ ≤ 8 * (α⁻¹) ^ (-(1 + s)) / 1 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hα0) hb_ge_invα (by linarith [hs.1]))
              (by norm_num)) zero_lt_one (by linarith [hs.1])
        _ = 8 * α ^ (1 + s) := by
            rw [div_one, Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le, neg_neg]
        _ ≤ 8 * α ^ (1 - s) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by linarith [hs.1])) (by norm_num)
    linarith [mem_Ici.mp hge,
      le_abs_self (∫ x in Ioc 0 a, logKernelAngle θ τ x * x ^ (-(s + 1))),
      le_abs_self (∫ x in Ioi b, logKernelAngle θ τ x * x ^ (-(s + 1)))]
  · have hαM_ge1 : 1 ≤ α * M := by
      have := mul_le_mul_of_nonneg_left (hζ_lo.trans hζ_hi) hαM_pos.le
      rw [mul_inv_cancel₀ hαM_pos.ne'] at this; nlinarith
    have hM_gt1 : 1 < M := by nlinarith [mul_lt_mul_of_pos_right hα1 hM0]
    set ε : ℝ := min (1 / 4) ((M - 1) / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hM_ge : 1 + ε ≤ M := by linarith [min_le_right (1 / 4) ((M - 1) / 2)]
    have hρ_lo : M⁻¹ ≤ ρ := (inv_anti₀ hαM_pos (by nlinarith)).trans hζ_lo
    have hρ_hi : ρ ≤ M := hζ_hi.trans (by nlinarith)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      (lem_mainLogBound.choose_spec.2 hε0 hε_half hM_ge hτ0 hτπ hζ harg hρ_lo hρ_hi).1]
      with s hs hnn
    have hα_pow : 1 / 2 ≤ α ^ (1 - s) := ((Real.rpow_one (1 / 2 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hs.1]))).trans
      (Real.rpow_le_rpow (by norm_num) hα_half.le (by linarith [hs.2]))
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hρ_pos.le _)
      (by nlinarith [Real.pi_lt_four] : τ ^ 2 / 2 - 24 * α ^ (1 - s) ≤ 0)).trans hnn

end Papers.arxiv_2102_07699

end
end
