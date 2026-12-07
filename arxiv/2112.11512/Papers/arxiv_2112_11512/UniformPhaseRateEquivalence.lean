module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11512.GaussianChannelRates
public import Papers.arxiv_2112_11512.UniformPhaseAsymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Rate Equivalence $R_t \sim R_t^*$ under Uniform Phase Errors ($\epsilon_t = 0$)

Formalization under standard Lean axioms of the Remark 6 / Appendix F erratum counterexample for
Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`): even when phase errors are uniformly
distributed over $[-\pi, \pi)$ ($\epsilon_t = 0$, `uniformSinglePhaseMeasure`), where the
Appendix F relative-variance condition $\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \to 0$ fails and the
additive Jensen gap $R_t^* - R_t$ remains bounded away from $0$, the asymptotic ratio equivalence
$R_t \sim R_t^*$ still holds unconditionally across all four channel laws.

## Main declarations

* `errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound`,
  `errata_remark6_uniformPhase_uncorrTwoUserLaw_rateT_asymp_rateTUpperBound`,
  `errata_remark6_uniformPhase_twoUserProcessLaw_rateT_asymp_rateTUpperBound`,
  `errata_remark6_uniformPhase_uncorrTwoUserProcessLaw_rateT_asymp_rateTUpperBound`:
  unconditional asymptotic equivalence $R_t \sim R_t^*$ under uniform phase errors across the
  finite-$N$ correlated/uncorrelated laws and infinite-horizon process laws.
* `errata_remark6_uniformPhase_section6_witness`: concrete non-vacuity
  witness under the Section VI-A simulation parameters.

## Source correspondence

* `irs.tex`: Section IV-C Remark 6 (`\label{rem7}`, lines 657–661)
  and Appendix F (line 1107).

## Formalization Notes

* Remark 6 and Appendix F claim that when phase errors are uniformly distributed
  over $[-\pi, \pi)$ ($\epsilon_t = 0$), the asymptotic equivalence $R_t \sim R_t^*$ fails because
  $\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \not\to 0$. In fact, $R_t \sim R_t^*$ holds for all four
  laws while only $R_t \sim R_t^+$ and $R_t^* - R_t \to 0$ fail (see `UniformPhaseAsymptotics.lean`,
  `UniformPhaseGap.lean`, and `README.md` (`## Formalization Notes`)).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder ENNReal

namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

/-! ### Section 1: Bessel Average `besselJ0Avg`, Rotation Invariance & Uniform Decay Bound -/

private def besselJ0Avg (z : ℝ) : ℝ :=
  ∫ θ, Real.cos (z * Real.cos θ) ∂uniformSinglePhaseMeasure

private theorem integral_uniformSinglePhaseMeasure_eq_local (f : ℝ → ℝ) :
    ∫ θ, f θ ∂uniformSinglePhaseMeasure = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ := by
  have hsmul : uniformSinglePhaseMeasure =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Ioc (-Real.pi) Real.pi) := by
    rw [uniformSinglePhaseMeasure_def, vonMisesSinglePhaseMeasure_def,
      show (fun θ : ℝ ↦ ENNReal.ofReal (vonMisesPhaseErrorPDF 0 θ)) =
        fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹) by ext θ; simp [vonMisesPhaseErrorPDF_def],
      withDensity_const, ← restrict_Ioc_eq_restrict_Icc]
  rw [hsmul, integral_smul_measure _ (ENNReal.ofReal ((2 * Real.pi)⁻¹)),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private theorem integral_cos_shift_uniform (c α : ℝ) :
    ∫ θ, Real.cos (c * Real.cos (θ + α)) ∂uniformSinglePhaseMeasure = besselJ0Avg c := by
  let ψ : ℂ → ℝ := fun z ↦ Real.cos (c * z.re)
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hm1 : Measurable (fun θ : ℝ ↦ Complex.exp (I * ((θ + α : ℝ) : ℂ))) := by fun_prop
  have hm2 : Measurable (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ))) := by fun_prop
  have h1 := integral_map (μ := uniformSinglePhaseMeasure) hm1.aemeasurable
    hψ.aestronglyMeasurable
  have h2 := integral_map (μ := uniformSinglePhaseMeasure) hm2.aemeasurable
    hψ.aestronglyMeasurable
  rw [map_exp_add_uniformSinglePhaseMeasure α, h2] at h1
  refine (integral_congr_ae (.of_forall fun θ ↦ ?_)).trans
    (h1.symm.trans (integral_congr_ae (.of_forall fun θ ↦ ?_)))
  · dsimp [ψ]; rw [mul_comm I, Complex.exp_ofReal_mul_I_re]
  · dsimp [ψ]; rw [mul_comm I, Complex.exp_ofReal_mul_I_re]

private theorem besselJ0Avg_neg (z : ℝ) : besselJ0Avg (-z) = besselJ0Avg z := by
  dsimp [besselJ0Avg]; refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only; rw [neg_mul, Real.cos_neg]

private theorem integral_cos_linear_uniform (a w₁ w₂ : ℝ) :
    ∫ θ, Real.cos (a * (w₁ * Real.cos θ + w₂ * Real.sin θ)) ∂uniformSinglePhaseMeasure =
      besselJ0Avg (|a| * Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) := by
  let z : ℂ := ⟨w₁, w₂⟩
  have hz_norm : ‖z‖ = Real.sqrt (w₁ ^ 2 + w₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have hlin (θ : ℝ) : w₁ * Real.cos θ + w₂ * Real.sin θ =
      Real.sqrt (w₁ ^ 2 + w₂ ^ 2) * Real.cos (θ + (-z.arg)) := by
    have hre : ‖z‖ * Real.cos z.arg = w₁ := by simp [z]
    have him : ‖z‖ * Real.sin z.arg = w₂ := by simp [z]
    rw [← hz_norm, ← hre, ← him, ← sub_eq_add_neg, Real.cos_sub]; ring
  calc ∫ θ, Real.cos (a * (w₁ * Real.cos θ + w₂ * Real.sin θ)) ∂uniformSinglePhaseMeasure
      = ∫ θ, Real.cos ((a * Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) * Real.cos (θ + (-z.arg)))
          ∂uniformSinglePhaseMeasure := by
        refine integral_congr_ae (.of_forall fun θ ↦ ?_); dsimp only; rw [hlin θ, mul_assoc]
    _ = besselJ0Avg (a * Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) := integral_cos_shift_uniform _ _
    _ = besselJ0Avg (|a| * Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) := by
        rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩
        · rw [ha]
        · rw [ha, neg_mul, besselJ0Avg_neg]

private theorem besselJ0Avg_eq_quarter_integral (z : ℝ) :
    besselJ0Avg z = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) := by
  have hsin : besselJ0Avg z = ∫ θ, Real.cos (z * Real.sin θ) ∂uniformSinglePhaseMeasure := by
    rw [← integral_cos_shift_uniform z (-Real.pi / 2)]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only; rw [show θ + -Real.pi / 2 = θ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hsin, integral_uniformSinglePhaseMeasure_eq_local]
  have hint (a b : ℝ) : IntervalIntegrable (fun θ ↦ Real.cos (z * Real.sin θ)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have heven : ∫ θ in -Real.pi..Real.pi, Real.cos (z * Real.sin θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi)]
    have hneg : ∫ θ in -Real.pi..(0 : ℝ), Real.cos (z * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.sin θ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun θ ↦ Real.cos (z * Real.sin θ)) (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_neg, mul_neg, Real.cos_neg]
    linarith
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.sin θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) Real.pi)]
    have hsym : ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (z * Real.sin θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun θ ↦ Real.cos (z * Real.sin θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_pi_sub]
    linarith
  rw [heven, hhalf]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hp : ∀ t ≥ 0, 0 ≤ f' t) : ∀ t ≥ 0, 0 ≤ f t := by
  intro t ht
  exact h0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))
    (Set.mem_Ici.mpr le_rfl) ht ht)

private theorem trig_taylor_bounds :
    (∀ t ≥ 0, t - t ^ 3 / 6 ≤ Real.sin t) ∧
    (∀ x : ℝ, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24) := by
  have h1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := fun t ht ↦ sub_nonneg.mpr (Real.sin_le ht)
  have h2 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t _ ↦ by
        have hd := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_pow 2 t).div_const 2)))
        exact hd.congr_deriv (by ring))
      h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t _ ↦ by
        have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
          (((hasDerivAt_pow 3 t).div_const 6)))
        exact hd.congr_deriv (by ring))
      h2
  have h4 : ∀ t ≥ 0, 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg (by norm_num)
      (fun t _ ↦ by
        have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        exact hd.congr_deriv (by ring))
      h3
  refine ⟨fun t ht ↦ sub_nonneg.mp (h3 t ht), fun x ↦ ?_⟩
  have hx := h4 |x| (abs_nonneg x)
  rw [Real.cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    sq_abs, ← pow_mul]] at hx
  linarith

private theorem abs_besselJ0Avg_le_small {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |besselJ0Avg z| ≤ Real.exp (-z ^ 2 / 600) := by
  have hnn : 0 ≤ besselJ0Avg z := by
    refine integral_nonneg fun θ ↦ Real.cos_nonneg_of_mem_Icc ?_
    have hab : |z * Real.cos θ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hz0]
      exact (mul_le_mul hz1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  rw [abs_of_nonneg hnn]
  have hint_c : Integrable (fun θ : ℝ ↦ Real.cos (z * Real.cos θ)) uniformSinglePhaseMeasure :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun θ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  have hint_sq : Integrable (fun θ : ℝ ↦ Real.cos θ ^ 2) uniformSinglePhaseMeasure :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        exact Real.abs_cos_le_one θ)
  have hint_rhs : Integrable (fun θ : ℝ ↦ (1 : ℝ) - (11 / 24 : ℝ) * z ^ 2 * Real.cos θ ^ 2)
      uniformSinglePhaseMeasure :=
    (integrable_const (1 : ℝ)).sub (hint_sq.const_mul _)
  have hpt (θ : ℝ) : Real.cos (z * Real.cos θ) ≤ 1 - (11 / 24 : ℝ) * z ^ 2 * Real.cos θ ^ 2 := by
    have hcos := trig_taylor_bounds.2 (z * Real.cos θ)
    have hsq1 : (z * Real.cos θ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_nonneg hz0]
      exact (mul_le_mul hz1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have h4 : (z * Real.cos θ) ^ 4 ≤ (z * Real.cos θ) ^ 2 := by
      nlinarith [sq_nonneg (z * Real.cos θ)]
    nlinarith [show (z * Real.cos θ) ^ 2 = z ^ 2 * Real.cos θ ^ 2 by ring]
  have hle := integral_mono hint_c hint_rhs hpt
  have hrhs : ∫ θ, ((1 : ℝ) - (11 / 24 : ℝ) * z ^ 2 * Real.cos θ ^ 2) ∂uniformSinglePhaseMeasure =
      1 - (11 / 48 : ℝ) * z ^ 2 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_sq.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_cos_sq_uniformSinglePhaseMeasure]
    ring
  rw [hrhs] at hle
  change besselJ0Avg z ≤ 1 - 11 / 48 * z ^ 2 at hle
  have hexp : 1 - z ^ 2 / 600 ≤ Real.exp (-z ^ 2 / 600) := by
    linarith [Real.add_one_le_exp (-z ^ 2 / 600)]
  nlinarith [sq_nonneg z]

private theorem abs_besselJ0Avg_le_mid {z : ℝ} (hz1 : 1 ≤ z) (hz16 : z ≤ 16) :
    |besselJ0Avg z| ≤ Real.exp (-1 / 600) := by
  rw [besselJ0Avg_eq_quarter_integral]
  let θ₁ := Real.arcsin (1 / (2 * z))
  let θ₂ := Real.arcsin (1 / z)
  have h12z_pos : 0 < 1 / (2 * z) := by positivity
  have h1z_le : 1 / z ≤ 1 := div_le_one_of_le₀ hz1 (by positivity)
  have h12z_le : 1 / (2 * z) ≤ 1 / z := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hθ₁_nn : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr h12z_pos.le
  have hθ₁_le_θ₂ : θ₁ ≤ θ₂ := Real.arcsin_le_arcsin h12z_le
  have hθ₂_le : θ₂ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin1 : Real.sin θ₁ = 1 / (2 * z) := Real.sin_arcsin (by linarith) (by linarith)
  have hsin2 : Real.sin θ₂ = 1 / z := Real.sin_arcsin (by linarith) h1z_le
  have hθ₁_ge : 1 / 32 ≤ θ₁ := by
    have h32 : 1 / 32 ≤ 1 / (2 * z) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith [Real.sin_le hθ₁_nn]
  have hdiff_ge : 1 / 32 ≤ θ₂ - θ₁ := by
    have habs := Real.abs_sin_sub_sin_le θ₂ θ₁
    rw [hsin2, hsin1, abs_of_nonneg (sub_nonneg.mpr h12z_le),
      abs_of_nonneg (sub_nonneg.mpr hθ₁_le_θ₂)] at habs
    have hsub : 1 / z - 1 / (2 * z) = 1 / (2 * z) := by field_simp; ring
    have h32 : 1 / 32 ≤ 1 / (2 * z) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hint (a b : ℝ) : IntervalIntegrable (fun θ ↦ Real.cos (z * Real.sin θ)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp : 1 - 1 / 600 ≤ Real.exp (-1 / 600) := by linarith [Real.add_one_le_exp (-1 / 600)]
  rw [abs_le]; constructor
  · have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) =
        (∫ θ in (0 : ℝ)..θ₁, Real.cos (z * Real.sin θ)) +
        (∫ θ in θ₁..(Real.pi / 2), Real.cos (z * Real.sin θ)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 θ₁) (hint θ₁ (Real.pi / 2))).symm
    have hI1 : 0 ≤ ∫ θ in (0 : ℝ)..θ₁, Real.cos (z * Real.sin θ) := by
      refine intervalIntegral.integral_nonneg hθ₁_nn fun θ hθ ↦ Real.cos_nonneg_of_mem_Icc ?_
      have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (hθ.2.trans (hθ₁_le_θ₂.trans (hθ₂_le.trans (by linarith [Real.pi_pos]))))
      have hs1 : Real.sin θ ≤ Real.sin θ₁ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
          (hθ₁_le_θ₂.trans hθ₂_le) hθ.2
      rw [hsin1] at hs1
      have hzs : z * Real.sin θ ≤ 1 / 2 := by
        calc z * Real.sin θ ≤ z * (1 / (2 * z)) := mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = 1 / 2 := by field_simp
      exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ z) hs0, Real.pi_pos],
        by linarith [Real.pi_gt_three]⟩
    have hI2 : -(Real.pi / 2 - θ₁) ≤ ∫ θ in θ₁..(Real.pi / 2), Real.cos (z * Real.sin θ) := by
      have hle := intervalIntegral.integral_mono_on (hθ₁_le_θ₂.trans hθ₂_le)
        (intervalIntegrable_const (c := (-1 : ℝ))) (hint θ₁ (Real.pi / 2))
        (fun θ _ ↦ Real.neg_one_le_cos _)
      simpa [intervalIntegral.integral_const] using hle
    have hprod : -(1 - 1 / 600) ≤
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) := by
      have h1 : (2 / Real.pi) * (-(Real.pi / 2 - θ₁)) ≤
          (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (2 / Real.pi) * (-(Real.pi / 2 - θ₁)) = -1 + 2 * θ₁ / Real.pi := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring
      have h3 : 1 / 600 ≤ 2 * θ₁ / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith
      linarith
    linarith
  · have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) =
        (∫ θ in (0 : ℝ)..θ₁, Real.cos (z * Real.sin θ)) +
        (∫ θ in θ₁..θ₂, Real.cos (z * Real.sin θ)) +
        (∫ θ in θ₂..(Real.pi / 2), Real.cos (z * Real.sin θ)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 θ₁) (hint θ₁ θ₂),
        intervalIntegral.integral_add_adjacent_intervals (hint 0 θ₂) (hint θ₂ (Real.pi / 2))]
    have hI1 : ∫ θ in (0 : ℝ)..θ₁, Real.cos (z * Real.sin θ) ≤ θ₁ := by
      have hle := intervalIntegral.integral_mono_on hθ₁_nn (hint 0 θ₁)
        (intervalIntegrable_const (c := (1 : ℝ))) (fun θ _ ↦ Real.cos_le_one _)
      simpa [intervalIntegral.integral_const] using hle
    have hI3 : ∫ θ in θ₂..(Real.pi / 2), Real.cos (z * Real.sin θ) ≤ Real.pi / 2 - θ₂ := by
      have hle := intervalIntegral.integral_mono_on hθ₂_le (hint θ₂ (Real.pi / 2))
        (intervalIntegrable_const (c := (1 : ℝ))) (fun θ _ ↦ Real.cos_le_one _)
      simpa [intervalIntegral.integral_const] using hle
    have hI2 : ∫ θ in θ₁..θ₂, Real.cos (z * Real.sin θ) ≤ (9 / 10 : ℝ) * (θ₂ - θ₁) := by
      have hle := intervalIntegral.integral_mono_on hθ₁_le_θ₂ (hint θ₁ θ₂)
        (intervalIntegrable_const (c := (9 / 10 : ℝ))) fun θ hθ ↦ by
        have hlo : Real.sin θ₁ ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₁_nn, Real.pi_pos])
            (hθ.2.trans hθ₂_le) hθ.1
        have hhi : Real.sin θ ≤ Real.sin θ₂ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, hθ₁_nn, Real.pi_pos])
            hθ₂_le hθ.2
        rw [hsin1] at hlo; rw [hsin2] at hhi
        have hxlo : 1 / 2 ≤ z * Real.sin θ := by
          calc (1 / 2 : ℝ) = z * (1 / (2 * z)) := by field_simp
            _ ≤ z * Real.sin θ := mul_le_mul_of_nonneg_left hlo (by positivity)
        have hxhi : z * Real.sin θ ≤ 1 := by
          calc z * Real.sin θ ≤ z * (1 / z) := mul_le_mul_of_nonneg_left hhi (by positivity)
            _ = 1 := by field_simp
        have htay := trig_taylor_bounds.2 (z * Real.sin θ)
        have hsq : (1 / 4 : ℝ) ≤ (z * Real.sin θ) ^ 2 := by nlinarith
        have hsq1 : (z * Real.sin θ) ^ 2 ≤ 1 := by nlinarith
        have h4 : (z * Real.sin θ) ^ 4 ≤ (z * Real.sin θ) ^ 2 := by
          nlinarith [sq_nonneg (z * Real.sin θ)]
        nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have htot : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) ≤
        Real.pi / 2 - 1 / 320 := by linarith
    have hprod : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) ≤
        1 - 1 / 600 := by
      have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 / Real.pi)
      have h2 : (2 / Real.pi) * (Real.pi / 2 - 1 / 320) = 1 - 1 / (160 * Real.pi) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring
      have h3 : 1 / 600 ≤ 1 / (160 * Real.pi) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    linarith

private theorem abs_besselJ0Avg_le_large {z : ℝ} (hz16 : 16 ≤ z) :
    |besselJ0Avg z| ≤ Real.exp (-1 / 600) := by
  rw [besselJ0Avg_eq_quarter_integral]
  have hz_pos : 0 < z := by linarith
  have hsq_ge : 4 ≤ Real.sqrt z := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_pos : 0 < Real.sqrt z := by linarith
  let δ : ℝ := 1 / Real.sqrt z
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
  have hcut_pos : 0 ≤ Real.pi / 2 - δ := by linarith [Real.pi_gt_three]
  have hcut_le : Real.pi / 2 - δ ≤ Real.pi / 2 := by linarith
  have hint (a b : ℝ) : IntervalIntegrable (fun θ ↦ Real.cos (z * Real.sin θ)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (z * Real.sin θ)) +
      (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2), Real.cos (z * Real.sin θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2 - δ))
      (hint (Real.pi / 2 - δ) (Real.pi / 2))).symm
  have htail : |∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2), Real.cos (z * Real.sin θ)| ≤ δ := by
    have hb := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hcut_le
      (f := fun θ ↦ Real.cos (z * Real.sin θ))
    have hle := intervalIntegral.integral_mono_on hcut_le
      ((by fun_prop : Continuous fun θ ↦ |Real.cos (z * Real.sin θ)|).intervalIntegrable
        (μ := volume) _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun θ _ ↦ Real.abs_cos_le_one _)
    simpa [intervalIntegral.integral_const] using hb.trans hle
  have hsinδ_ge : (3 / 4 : ℝ) * δ ≤ Real.sin δ := by
    have ht := trig_taylor_bounds.1 δ hδ_pos.le
    have hδsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hsinδ_pos : 0 < Real.sin δ := by linarith
  have hcos_pos (θ : ℝ) (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2 - δ)) : 0 < Real.cos θ := by
    rw [uIcc_of_le hcut_pos] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hδ_pos]⟩
  have hcos_ne (θ : ℝ) (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2 - δ)) : z * Real.cos θ ≠ 0 :=
    mul_ne_zero hz_pos.ne' (hcos_pos θ hθ).ne'
  have hF_deriv (θ : ℝ) (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2 - δ)) :
      HasDerivAt (fun x ↦ Real.sin (z * Real.sin x) / (z * Real.cos x))
        (Real.cos (z * Real.sin θ) +
          Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2)) θ := by
    have hnum : HasDerivAt (fun x ↦ Real.sin (z * Real.sin x))
        (Real.cos (z * Real.sin θ) * (z * Real.cos θ)) θ :=
      ((Real.hasDerivAt_sin θ).const_mul z).sin
    have hden : HasDerivAt (fun x ↦ z * Real.cos x) (z * -Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).const_mul z
    refine (hnum.div hden (hcos_ne θ hθ)).congr_deriv ?_
    have hc : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    have hz : z ≠ 0 := hz_pos.ne'
    field_simp [hc, hz]; ring
  have hrem_int : IntervalIntegrable
      (fun θ ↦ Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2))
      volume 0 (Real.pi / 2 - δ) :=
    ContinuousOn.intervalIntegrable fun θ hθ ↦
      ((by fun_prop : Continuous _).continuousWithinAt).div
        ((by fun_prop : Continuous _).continuousWithinAt)
        (mul_ne_zero hz_pos.ne' (pow_ne_zero 2 (hcos_pos θ hθ).ne'))
  have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hint 0 (Real.pi / 2 - δ)).add hrem_int)
  rw [intervalIntegral.integral_add (hint 0 (Real.pi / 2 - δ)) hrem_int,
    Real.sin_zero, mul_zero, Real.sin_zero, zero_div, sub_zero,
    Real.cos_pi_div_two_sub] at hF_int
  have hG_deriv (θ : ℝ) (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2 - δ)) :
      HasDerivAt (fun x ↦ (z * Real.cos x)⁻¹) (Real.sin θ / (z * Real.cos θ ^ 2)) θ := by
    refine (((Real.hasDerivAt_cos θ).const_mul z).inv (hcos_ne θ hθ)).congr_deriv ?_
    have hc : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    have hz : z ≠ 0 := hz_pos.ne'
    field_simp [hc, hz]
  have hdom_int : IntervalIntegrable (fun θ ↦ Real.sin θ / (z * Real.cos θ ^ 2))
      volume 0 (Real.pi / 2 - δ) :=
    ContinuousOn.intervalIntegrable fun θ hθ ↦
      ((by fun_prop : Continuous _).continuousWithinAt).div
        ((by fun_prop : Continuous _).continuousWithinAt)
        (mul_ne_zero hz_pos.ne' (pow_ne_zero 2 (hcos_pos θ hθ).ne'))
  have hG_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hdom_int
  rw [Real.cos_pi_div_two_sub, Real.cos_zero, mul_one] at hG_eq
  have hrem_abs : |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
      Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2)| ≤ 1 / (z * Real.sin δ) := by
    have hb := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hcut_pos
      (f := fun θ ↦ Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2))
    have hle := intervalIntegral.integral_mono_on hcut_pos hrem_int.abs hdom_int fun θ hθ ↦ by
      have hs : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hδ_pos, Real.pi_pos])
      rw [abs_div, abs_mul, abs_of_nonneg hs,
        abs_of_nonneg (by positivity : 0 ≤ z * Real.cos θ ^ 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hs (Real.abs_sin_le_one _)) (by positivity)
    rw [hG_eq] at hle
    exact (hb.trans hle).trans (by rw [one_div]; linarith [inv_pos.mpr hz_pos])
  have hmain : |∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (z * Real.sin θ)| ≤
      2 / (z * Real.sin δ) := by
    have hsub : ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (z * Real.sin θ) =
        Real.sin (z * Real.sin (Real.pi / 2 - δ)) / (z * Real.sin δ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
          Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2) := by linarith
    rw [hsub]
    have hbd1 : |Real.sin (z * Real.sin (Real.pi / 2 - δ)) / (z * Real.sin δ)| ≤
        1 / (z * Real.sin δ) := by
      rw [abs_div, abs_of_pos (mul_pos hz_pos hsinδ_pos)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_pos hz_pos hsinδ_pos).le
    have hadd : 1 / (z * Real.sin δ) + 1 / (z * Real.sin δ) = 2 / (z * Real.sin δ) := by ring
    have := abs_sub (Real.sin (z * Real.sin (Real.pi / 2 - δ)) / (z * Real.sin δ))
      (∫ θ in (0 : ℝ)..(Real.pi / 2 - δ),
        Real.sin (z * Real.sin θ) * Real.sin θ / (z * Real.cos θ ^ 2))
    linarith
  have hzd : z * δ = Real.sqrt z := by
    dsimp [δ]; rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hz_pos.le]
  have hmain' : 2 / (z * Real.sin δ) ≤ 8 / (3 * Real.sqrt z) := by
    rw [div_le_div_iff₀ (mul_pos hz_pos hsinδ_pos) (by positivity)]
    have : (3 / 4 : ℝ) * (z * δ) ≤ z * Real.sin δ := by
      have := mul_le_mul_of_nonneg_left hsinδ_ge hz_pos.le; linarith
    rw [hzd] at this; linarith
  have htot : |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (z * Real.sin θ)| ≤
      11 / (3 * Real.sqrt z) := by
    rw [hsplit]
    have htri := abs_add_le
      (∫ θ in (0 : ℝ)..(Real.pi / 2 - δ), Real.cos (z * Real.sin θ))
      (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2), Real.cos (z * Real.sin θ))
    have hδ_eq : δ = 3 / (3 * Real.sqrt z) := by dsimp [δ]; field_simp [hsq_pos.ne']
    have hadd : 8 / (3 * Real.sqrt z) + 3 / (3 * Real.sqrt z) = 11 / (3 * Real.sqrt z) := by ring
    linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  have h2pi : 2 / Real.pi ≤ 2 / 3 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
  have h22 : (2 / 3 : ℝ) * (11 / (3 * Real.sqrt z)) ≤ 11 / 18 := by
    have : (2 / 3 : ℝ) * (11 / (3 * Real.sqrt z)) = 22 / (9 * Real.sqrt z) := by ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp : 1 - 1 / 600 ≤ Real.exp (-1 / 600) := by linarith [Real.add_one_le_exp (-1 / 600)]
  have hprod := mul_le_mul h2pi htot (abs_nonneg _) (by positivity)
  linarith

private theorem abs_besselJ0Avg_le {z : ℝ} (hz : 0 ≤ z) :
    |besselJ0Avg z| ≤ Real.exp (-(min (z ^ 2) 1) / 600) := by
  by_cases h1 : z ≤ 1
  · have hmin : min (z ^ 2) 1 = z ^ 2 := min_eq_left (by nlinarith)
    rw [hmin]; exact abs_besselJ0Avg_le_small hz h1
  · push Not at h1
    have hmin : min (z ^ 2) 1 = 1 := min_eq_right (by nlinarith)
    rw [hmin]
    by_cases h16 : z ≤ 16
    · exact abs_besselJ0Avg_le_mid h1.le h16
    · push Not at h16; exact abs_besselJ0Avg_le_large h16.le

/-! ### Section 2: Uniform Laplace Transform Upper Bound & Dominated Convergence -/

private def singleMarginalMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((expMeasure 1).prod (expMeasure 1)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

private instance instProbSingleMarginalMeasure : IsProbabilityMeasure singleMarginalMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp [singleMarginalMeasure]; infer_instance

private def laplaceUpperIntegrand (δ : ℝ) (N : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.exp (-min (2 * (N : ℝ) ^ δ * z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) (N : ℝ) / 600)

private def laplaceUpperBound (δ : ℝ) (N : ℕ) : ℝ :=
  ∫ z, laplaceUpperIntegrand δ N z ∂singleMarginalMeasure

private theorem integral_exp_neg_compositeGain_phaseVecLaw_le {N : ℕ} (hN : 1 ≤ N)
    (u h : Fin N → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ φ, Real.exp (-s * compositeGain u h φ) ∂phaseVecLaw uniformSinglePhaseMeasure N ≤
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ w : ℝ × ℝ,
        Real.exp (-min (2 * s * (N : ℝ) * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2))
          (N : ℝ) / 600) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ := (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [integral_exp_neg_mul_compositeGain_phaseVecLaw_uniform u h hs]
  let g_lhs : ℝ × ℝ → ℝ := fun w ↦ ∏ n : Fin N,
    besselJ0Avg (Real.sqrt (2 * s) * ‖u n‖ * ‖h n‖ * Real.sqrt (w.1 ^ 2 + w.2 ^ 2))
  let g_rhs : Fin N → ℝ × ℝ → ℝ := fun n w ↦
    Real.exp (-min (2 * s * (N : ℝ) * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) (N : ℝ) / 600)
  have hlhs_eq : (fun w : ℝ × ℝ ↦ ∏ n : Fin N, ∫ θ,
      Real.cos (Real.sqrt (2 * s) * ‖u n‖ * ‖h n‖ * (w.1 * Real.cos θ + w.2 * Real.sin θ))
        ∂uniformSinglePhaseMeasure) = g_lhs := by
    ext w; refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [integral_cos_linear_uniform, abs_of_nonneg (by positivity)]
  have hg_rhs_int (n : Fin N) : Integrable (g_rhs n) γ :=
    Integrable.of_bound (by dsimp [g_rhs]; fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hmin_nn : 0 ≤ min (2 * s * (N : ℝ) * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2))
            (N : ℝ) := le_min (by positivity) hN_pos.le
        linarith)
  have hg_lhs_int : Integrable g_lhs γ := by
    have hcont_b : Continuous besselJ0Avg := by
      refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun z ↦ (by fun_prop : Continuous fun θ ↦ Real.cos (z * Real.cos θ)).aestronglyMeasurable)
        (fun z ↦ .of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        (integrable_const (1 : ℝ))
        (.of_forall fun θ ↦ by fun_prop)
    exact Integrable.of_bound (by dsimp [g_lhs]; fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun w ↦ by
        dsimp [g_lhs]
        rw [Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun n _ ↦
          (abs_besselJ0Avg_le (by positivity)).trans (Real.exp_le_one_iff.mpr
            (by linarith [le_min (sq_nonneg (Real.sqrt (2 * s) * ‖u n‖ * ‖h n‖ *
              Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) zero_le_one]))).trans_eq
          Finset.prod_const_one)
  have hpt (w : ℝ × ℝ) : g_lhs w ≤ (1 / (N : ℝ)) * ∑ n : Fin N, g_rhs n w := by
    have hprod_le : g_lhs w ≤ ∏ n : Fin N,
        Real.exp (-min (2 * s * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) 1 / 600) := by
      refine (le_abs_self _).trans ?_
      rw [show |g_lhs w| = ∏ n : Fin N,
        |besselJ0Avg (Real.sqrt (2 * s) * ‖u n‖ * ‖h n‖ * Real.sqrt (w.1 ^ 2 + w.2 ^ 2))| from
          Finset.abs_prod _ _]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun n _ ↦ ?_
      refine (abs_besselJ0Avg_le (by positivity)).trans_eq ?_
      congr 3
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [← Real.exp_sum] at hprod_le
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin N ↦ (1 / (N : ℝ)))
      (p := fun n : Fin N ↦
        -min (2 * s * (N : ℝ) * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) (N : ℝ) / 600)
      (fun _ _ ↦ by positivity) (by simp [hN_pos.ne']) (fun _ _ ↦ mem_univ _)
    refine hprod_le.trans (le_trans (le_of_eq ?_) (hconv.trans_eq ?_))
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [smul_eq_mul]
      have hmin : (N : ℝ) * min (2 * s * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) 1 =
          min (2 * s * (N : ℝ) * ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) (N : ℝ) := by
        rw [mul_min_of_nonneg _ _ hN_pos.le, mul_one]; congr 1; ring
      rw [← hmin]; field_simp [hN_pos.ne']
    · simp only [smul_eq_mul, ← Finset.mul_sum]; rfl
  rw [hlhs_eq]
  have hsum_int := (integrable_finsetSum Finset.univ fun n _ ↦ hg_rhs_int n).const_mul (1 / (N : ℝ))
  refine (integral_mono hg_lhs_int hsum_int hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hg_rhs_int n]

private theorem singleUser_uniform_laplace_le {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) :
    ∫ p : SingleUserSample N,
      Real.exp (-((N : ℝ) ^ (-(1 - δ))) * compositeGain p.1 p.2.1 p.2.2)
      ∂singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N) ≤
      laplaceUpperBound δ N := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ_G := properComplexGaussianMeasure 0 C
  let ν := phaseVecLaw uniformSinglePhaseMeasure N
  let γ := (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)
  let s : ℝ := (N : ℝ) ^ (-(1 - δ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
  have hsN : s * (N : ℝ) = (N : ℝ) ^ δ := by
    calc s * (N : ℝ) = (N : ℝ) ^ (-(1 - δ)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-(1 - δ) + 1) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) ^ δ := by congr 1; ring
  have hint_exp : Integrable (fun p : SingleUserSample N ↦
      Real.exp (-s * compositeGain p.1 p.2.1 p.2.2)) (singleUserGaussianLaw C C ν) :=
    Integrable.of_bound
      (by simp_rw [compositeGain_def]; fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le)
          (compositeGain_nonneg _ _ _))
  have hmp := mp_singleUser_prodAssoc C ν
  have hint_exp' : Integrable (fun q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ↦
      Real.exp (-s * compositeGain q.1.1 q.1.2 q.2)) ((μ_G.prod μ_G).prod ν) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc :
        ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ) ≃ᵐ SingleUserSample N).measurableEmbedding).mpr
      hint_exp
  rw [← hmp.integral_comp']
  change ∫ q : ((Fin N → ℂ) × (Fin N → ℂ)) × (Fin N → ℝ),
    Real.exp (-s * compositeGain q.1.1 q.1.2 q.2) ∂((μ_G.prod μ_G).prod ν) ≤ _
  rw [integral_prod _ hint_exp']
  let term : Fin N → (Fin N → ℂ) × (Fin N → ℂ) → ℝ := fun n q ↦
    ∫ w : ℝ × ℝ, laplaceUpperIntegrand δ N ((‖q.1 n‖ ^ 2, ‖q.2 n‖ ^ 2), w) ∂γ
  have hterm_joint_int (n : Fin N) : Integrable
      (fun x : ((Fin N → ℂ) × (Fin N → ℂ)) × (ℝ × ℝ) ↦
        laplaceUpperIntegrand δ N ((‖x.1.1 n‖ ^ 2, ‖x.1.2 n‖ ^ 2), x.2))
      ((μ_G.prod μ_G).prod γ) :=
    Integrable.of_bound
      (by dsimp [laplaceUpperIntegrand]; fun_prop : Continuous _).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        dsimp [laplaceUpperIntegrand]
        rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hnn : 0 ≤ min (2 * (N : ℝ) ^ δ * ‖x.1.1 n‖ ^ 2 * ‖x.1.2 n‖ ^ 2 *
            (x.2.1 ^ 2 + x.2.2 ^ 2)) (N : ℝ) :=
          le_min (by positivity) hN_pos.le
        linarith)
  have hterm_int (n : Fin N) : Integrable (term n) (μ_G.prod μ_G) :=
    (hterm_joint_int n).integral_prod_left
  have hsum_int : Integrable (fun q ↦ (1 / (N : ℝ)) * ∑ n : Fin N, term n q) (μ_G.prod μ_G) :=
    (integrable_finsetSum Finset.univ fun n _ ↦ hterm_int n).const_mul _
  have hpt (q : (Fin N → ℂ) × (Fin N → ℂ)) :
      ∫ φ, Real.exp (-s * compositeGain q.1 q.2 φ) ∂ν ≤ (1 / (N : ℝ)) * ∑ n : Fin N, term n q := by
    refine (integral_exp_neg_compositeGain_phaseVecLaw_le hN q.1 q.2 hs_pos.le).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp [laplaceUpperIntegrand]; congr 3
    rw [show 2 * s * (N : ℝ) * ‖q.1 n‖ ^ 2 * ‖q.2 n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2) =
      2 * (s * (N : ℝ)) * ‖q.1 n‖ ^ 2 * ‖q.2 n‖ ^ 2 * (w.1 ^ 2 + w.2 ^ 2) by ring, hsN]
  have hmono := integral_mono hint_exp'.integral_prod_left hsum_int hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hterm_int n] at hmono
  have hterm_eq (n : Fin N) : ∫ q, term n q ∂(μ_G.prod μ_G) = laplaceUpperBound δ N := by
    dsimp only [term]
    rw [← integral_prod _ (hterm_joint_int n)]
    have hmap_n : μ_G.map (fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2) = expMeasure 1 := by
      have hm := map_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC n
      simpa only [Pi.zero_apply, sub_zero, hdiag n, one_re, one_mul, Measure.map_id'] using hm
    have hmp_coord : MeasurePreserving (fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2) μ_G (expMeasure 1) :=
      ⟨by fun_prop, hmap_n⟩
    have hmp_all : MeasurePreserving
        (fun x : ((Fin N → ℂ) × (Fin N → ℂ)) × (ℝ × ℝ) ↦ ((‖x.1.1 n‖ ^ 2, ‖x.1.2 n‖ ^ 2), x.2))
        ((μ_G.prod μ_G).prod γ) singleMarginalMeasure :=
      (hmp_coord.prod hmp_coord).prod (MeasurePreserving.id γ)
    have hcont_l : Continuous (laplaceUpperIntegrand δ N) := by
      unfold laplaceUpperIntegrand; fun_prop
    rw [laplaceUpperBound, ← hmp_all.map_eq,
      integral_map hmp_all.measurable.aemeasurable hcont_l.aestronglyMeasurable]
  refine hmono.trans_eq ?_
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne']

private theorem tendsto_laplaceUpperBound_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (laplaceUpperBound δ) atTop (nhds 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hae_pos : ∀ᵐ z ∂singleMarginalMeasure,
      0 < z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2) := by
    have h1 : ∀ᵐ z ∂singleMarginalMeasure, 0 < z.1.1 := by
      have hm := (measurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).comp
        (measurePreserving_fst (μ := (expMeasure 1).prod (expMeasure 1))
          (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))
      exact hm.quasiMeasurePreserving.ae (ae_pos_expMeasure 1)
    have h2 : ∀ᵐ z ∂singleMarginalMeasure, 0 < z.1.2 := by
      have hm := (measurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).comp
        (measurePreserving_fst (μ := (expMeasure 1).prod (expMeasure 1))
          (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))
      exact hm.quasiMeasurePreserving.ae (ae_pos_expMeasure 1)
    have h3 : ∀ᵐ z ∂singleMarginalMeasure, z.2.1 ≠ 0 := by
      have h0 : gaussianReal (0 : ℝ) 1 {0} = 0 := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton 0),
          setLIntegral_measure_zero _ _ Real.volume_singleton]
      have hae0 : ∀ᵐ x ∂gaussianReal (0 : ℝ) 1, x ≠ 0 := by
        rw [ae_iff]; simpa using h0
      have hm := (measurePreserving_fst (μ := gaussianReal (0 : ℝ) 1)
          (ν := gaussianReal (0 : ℝ) 1)).comp
        (measurePreserving_snd (μ := (expMeasure 1).prod (expMeasure 1))
          (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))
      exact hm.quasiMeasurePreserving.ae hae0
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    have hw : 0 < z.2.1 ^ 2 + z.2.2 ^ 2 := by positivity
    positivity
  have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (F := laplaceUpperIntegrand δ) (f := fun _ ↦ (0 : ℝ))
    (fun N ↦ (by unfold laplaceUpperIntegrand; fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun N ↦ hae_pos.mono fun z hz ↦ by
      dsimp [laplaceUpperIntegrand]
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hmin_nn :
          0 ≤ min (2 * (N : ℝ) ^ δ * z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) (N : ℝ) := by
        refine le_min ?_ (Nat.cast_nonneg N)
        have : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg N) δ
        have : 0 ≤ 2 * (N : ℝ) ^ δ * (z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) := by positivity
        linarith
      linarith)
    (hae_pos.mono fun z hz ↦ by
      have h1 : Tendsto (fun N : ℕ ↦
          2 * (N : ℝ) ^ δ * z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) atTop atTop := by
        have hc : 0 < 2 * (z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) := by positivity
        refine (Tendsto.const_mul_atTop hc
          ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)).congr fun N ↦ ?_
        dsimp only [Function.comp_apply]; ring
      have hmin : Tendsto (fun N : ℕ ↦
          min (2 * (N : ℝ) ^ δ * z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) (N : ℝ)) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun b ↦ ?_
        filter_upwards [h1.eventually_ge_atTop b,
          tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with N hN1 hN2
        exact le_min hN1 hN2
      have hdiv : Tendsto (fun N : ℕ ↦
          -min (2 * (N : ℝ) ^ δ * z.1.1 * z.1.2 * (z.2.1 ^ 2 + z.2.2 ^ 2)) (N : ℝ) / 600)
          atTop atBot := by
        simp_rw [neg_div]
        exact tendsto_neg_atTop_atBot.comp (hmin.atTop_div_const (by norm_num : (0 : ℝ) < 600))
      exact Real.tendsto_exp_atBot.comp hdiv)
  rw [integral_zero] at hlim
  exact hlim

/-! ### Section 3: Rate Lower Bound, Log-Ratio Limit & Asymptotic Equivalence -/

private theorem tendsto_log_one_add_mul_rpow_div_log {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ Real.log (1 + c * (N : ℝ) ^ β) / Real.log (N : ℝ)) atTop (nhds β) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-β) + c) atTop (nhds (0 + c)) :=
    ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at h1
  have hlogc : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) ^ (-β) + c)) atTop (nhds (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp h1
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) ^ (-β) + c) / Real.log (N : ℝ))
      atTop (nhds 0) :=
    hlogc.div_atTop hlogN
  have hlim : Tendsto (fun N : ℕ ↦ β + Real.log ((N : ℝ) ^ (-β) + c) / Real.log (N : ℝ))
      atTop (nhds β) := by
    simpa using tendsto_const_nhds.add hdiv
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  dsimp only
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  have hprod : 1 + c * (N : ℝ) ^ β = (N : ℝ) ^ β * ((N : ℝ) ^ (-β) + c) := by
    rw [mul_add, ← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero]; ring
  rw [hprod, Real.log_mul (Real.rpow_pos_of_pos hN0 β).ne' (by positivity),
    Real.log_rpow hN0, add_div, mul_div_cancel_right₀ _ hlogN_ne]

private theorem tendsto_logb_rpow_ratio {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦
      Real.logb 2 (1 + c * (N : ℝ) ^ α) / Real.logb 2 (1 + c * (N : ℝ))) atTop (nhds α) := by
  have hnum := tendsto_log_one_add_mul_rpow_div_log hc hα
  have hden := tendsto_log_one_add_mul_rpow_div_log hc zero_lt_one
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  simp only [Pi.div_apply]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold Real.logb
  rw [div_div_div_cancel_right₀ hlog2_ne, div_div_div_cancel_right₀ hlogN_ne, Real.rpow_one]

private theorem singleUser_uniform_rateT_div_ge {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1)
    {gamma_0 q_t eta_t α : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) :
    let c := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
    (Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ)) / Real.logb 2 (1 + c * (N : ℝ))) *
        (1 - Real.exp 1 * laplaceUpperBound δ N) ≤
      rateT (singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N))
          gamma_0 q_t eta_t α (fun p ↦ compositeGain p.1 p.2.1 p.2.2) /
        Real.logb 2 (1 + c * (N : ℝ)) := by
  intro c
  let μ := singleUserGaussianLaw C C (phaseVecLaw uniformSinglePhaseMeasure N)
  let H : SingleUserSample N → ℝ := fun p ↦ compositeGain p.1 p.2.1 p.2.2
  have hc : 0 < c := by dsimp [c]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < Real.logb 2 (1 + c * (N : ℝ)) :=
    Real.logb_pos one_lt_two (by linarith [mul_pos hc hN_pos])
  let E : Set (SingleUserSample N) := {p | (N : ℝ) ^ (1 - δ) ≤ H p}
  have hH_cont : Continuous H := continuous_singleUserCompositeGain N
  have hEm : MeasurableSet E := (isClosed_le continuous_const hH_cont).measurableSet
  have hEc_le : μ.real Eᶜ ≤ Real.exp 1 * laplaceUpperBound δ N := by
    let s : ℝ := (N : ℝ) ^ (-(1 - δ))
    have hint_e : Integrable (fun p ↦ Real.exp (-s * H p)) μ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_pos_of_pos hN_pos _).le)
            (compositeGain_nonneg _ _ _))
    have hmarkov : Real.exp (-1) * μ.real Eᶜ ≤ ∫ p, Real.exp (-s * H p) ∂μ := by
      have hi : ∫ p, Eᶜ.indicator (fun _ ↦ Real.exp (-1)) p ∂μ = Real.exp (-1) * μ.real Eᶜ := by
        rw [integral_indicator hEm.compl, setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hi]
      refine integral_mono ((integrable_const _).indicator hEm.compl) hint_e fun p ↦ ?_
      by_cases hp : p ∈ Eᶜ
      · rw [Set.indicator_of_mem hp]
        have hlt : H p < (N : ℝ) ^ (1 - δ) := by simpa [E] using hp
        have hmul : s * H p ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlt.le (Real.rpow_pos_of_pos hN_pos (-(1 - δ))).le
          refine this.trans_eq ?_
          rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      · rw [Set.indicator_of_notMem hp]; exact (Real.exp_pos _).le
    have hlap := singleUser_uniform_laplace_le hN (δ := δ) hC hdiag
    have h1 : Real.exp (-1) * μ.real Eᶜ ≤ laplaceUpperBound δ N := hmarkov.trans hlap
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    exact h2
  have hE_ge : 1 - Real.exp 1 * laplaceUpperBound δ N ≤ μ.real E := by
    have hadd : μ.real E + μ.real Eᶜ = 1 := by
      rw [measureReal_compl hEm, probReal_univ]; ring
    linarith
  have hlog_int : Integrable (fun p ↦ Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (H p))) μ :=
    integrable_logb_postSNR_T hg0.le het.le
      (integrable_compositeGain_properComplexGaussianMeasure C C _)
      (.of_forall fun p ↦ compositeGain_nonneg _ _ _)
  have hrate_ge : Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ)) * μ.real E ≤
      rateT μ gamma_0 q_t eta_t α H := by
    rw [rateT_def]
    have hi : ∫ p, E.indicator (fun _ ↦ Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ))) p ∂μ =
        Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ)) * μ.real E := by
      rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hi]
    refine integral_mono ((integrable_const _).indicator hEm) hlog_int fun p ↦ ?_
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      simp only [postSNR_T_def]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hp hc.le) 1
    · rw [Set.indicator_of_notMem hp]
      refine Real.logb_nonneg one_lt_two ?_
      simp only [postSNR_T_def]
      exact le_add_of_nonneg_right (mul_nonneg hc.le (compositeGain_nonneg _ _ _))
  have hlog_nn : 0 ≤ Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ)) :=
    Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))
  have hrate_ge' : Real.logb 2 (1 + c * (N : ℝ) ^ (1 - δ)) *
      (1 - Real.exp 1 * laplaceUpperBound δ N) ≤ rateT μ gamma_0 q_t eta_t α H :=
    (mul_le_mul_of_nonneg_left hE_ge hlog_nn).trans hrate_ge
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hrate_ge' hden_pos.le

/-- **Remark 6 / Appendix F erratum counterexample on `twoUserLaw`**: even when phase errors are
uniformly distributed over $[-\pi, \pi)$ ($\epsilon_t = 0$), the asymptotic ratio equivalence
$R_t \sim R_t^*$ still holds unconditionally as $N(k) \to \infty$. -/
theorem errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound
    {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT)
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α 0
        (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))) := by
  let c : ℝ := gamma_0 * q_t ^ 2 * eta_t * α ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  rw [AsymptoticallyEquivalentAlong_iff, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt : 1 - ε < 1 - δ := by linarith [min_le_left (ε / 2) (1 / 2)]
  have hlim_low : Tendsto (fun k ↦
      (Real.logb 2 (1 + c * (N k : ℝ) ^ (1 - δ)) / Real.logb 2 (1 + c * (N k : ℝ))) *
        (1 - Real.exp 1 * laplaceUpperBound δ (N k))) F (nhds (1 - δ)) := by
    have h1 := (tendsto_logb_rpow_ratio hc (sub_pos.mpr hδ1)).comp hN
    have h2 : Tendsto (fun k ↦ 1 - Real.exp 1 * laplaceUpperBound δ (N k)) F
        (nhds (1 - Real.exp 1 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ((tendsto_laplaceUpperBound_zero hδ0).comp hN))
    simpa only [Function.comp_apply, mul_zero, sub_zero, mul_one] using h1.mul h2
  filter_upwards [hN.eventually_ge_atTop 1,
    hlim_low.eventually (Ioi_mem_nhds hδ_lt)] with k hk1 hklow
  rw [Real.dist_eq, abs_lt]
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hk1
  have hden_pos : 0 < Real.logb 2 (1 + c * (N k : ℝ)) :=
    Real.logb_pos one_lt_two (by linarith [mul_pos hc hN_pos])
  have hub_eq : rateTUpperBound gamma_0 q_t eta_t α 0
      (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))) =
      Real.logb 2 (1 + c * (N k : ℝ)) :=
    remark2_rateTUpperBound_uniformPhase gamma_0 q_t eta_t α _
  have hr_eq : rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
      gamma_0 q_t eta_t α twoUserGainT =
      rateT (singleUserGaussianLaw (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
        (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
        (phaseVecLaw uniformSinglePhaseMeasure (N k)))
        gamma_0 q_t eta_t α (fun p ↦ compositeGain p.1 p.2.1 p.2.2) := by
    simp only [rateT_def, postSNR_T_def]
    exact twoUserLaw_eq_singleUser_integral (g := fun x ↦ Real.logb 2 (1 + c * x))
      (by simp only [Real.logb]; fun_prop)
  have hle_one : rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
      gamma_0 q_t eta_t α twoUserGainT /
      rateTUpperBound gamma_0 q_t eta_t α 0
        (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))) ≤ 1 := by
    rw [hub_eq, div_le_one hden_pos]
    exact remark2_twoUserLaw_rateT_uniformPhase hg0.le het.le ν_r
  have hge_low : (Real.logb 2 (1 + c * (N k : ℝ) ^ (1 - δ)) / Real.logb 2 (1 + c * (N k : ℝ))) *
      (1 - Real.exp 1 * laplaceUpperBound δ (N k)) ≤
      rateT (twoUserLaw (N_h k) l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT /
      rateTUpperBound gamma_0 q_t eta_t α 0
        (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k))) := by
    rw [hub_eq, hr_eq]
    exact singleUser_uniform_rateT_div_ge hk1 (δ := δ)
      (posSemidef_spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (fun m ↦ by simp)
      hg0 hqt het hα
  exact ⟨by linarith, by linarith⟩

/-- **Remark 6 / Appendix F erratum counterexample on `uncorrTwoUserLaw`**: $R_{t,u} \sim R_{t,u}^*$
holds unconditionally at $\epsilon_t = 0$. -/
theorem errata_remark6_uniformPhase_uncorrTwoUserLaw_rateT_asymp_rateTUpperBound
    {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT)
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α 0 (uncorrEnvelopeCorrMatrix (N k))) := by
  simpa only [uncorrTwoUserLaw_eq_twoUserLaw, uncorrEnvelopeCorrMatrix_def,
    ← spatialCorrMatrix_linear_halfWavelength_eq_one 1 0 zero_lt_one] using
    errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound
      (N_h := fun _ ↦ 1) (l := 1) (w := 1 / 2) (l_0 := 0) (lam := 1) hN hg0 hqt het hα ν_r

/-- **Remark 6 / Appendix F erratum counterexample on `twoUserProcessLaw`**: $R_t(N) \sim R_t^*(N)$
holds unconditionally at $\epsilon_t = 0$ on the infinite-horizon process space. -/
theorem errata_remark6_uniformPhase_twoUserProcessLaw_rateT_asymp_rateTUpperBound
    {ι : Type*} {F : Filter ι} {N_h : ℕ} {N : ι → ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (processGainT (N k)))
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α 0
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam (N k)))) := by
  have heq (k : ι) :
      rateT (twoUserProcessLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (processGainT (N k)) =
      rateT (twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT :=
    process_rateT_eq (mp_process_twoUser N_h l w l_0 lam uniformSinglePhaseMeasure ν_r (N k))
      gamma_0 q_t eta_t α
  simpa only [heq] using errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound
    (N_h := fun _ ↦ N_h) hN hg0 hqt het hα ν_r

/-- **Remark 6 / Appendix F erratum counterexample on `uncorrTwoUserProcessLaw`**:
$R_{t,u}(N) \sim R_{t,u}^*(N)$ holds unconditionally at $\epsilon_t = 0$ on the infinite-horizon
uncorrelated process space. -/
theorem errata_remark6_uniformPhase_uncorrTwoUserProcessLaw_rateT_asymp_rateTUpperBound
    {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {gamma_0 q_t eta_t α : ℝ} (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (processGainT (N k)))
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α 0 (uncorrEnvelopeCorrMatrix (N k))) := by
  have heq (k : ι) :
      rateT (uncorrTwoUserProcessLaw uniformSinglePhaseMeasure ν_r)
        gamma_0 q_t eta_t α (processGainT (N k)) =
      rateT (uncorrTwoUserLaw uniformSinglePhaseMeasure ν_r (N k))
        gamma_0 q_t eta_t α twoUserGainT :=
    process_rateT_eq (mp_process_uncorrTwoUser uniformSinglePhaseMeasure ν_r (N k))
      gamma_0 q_t eta_t α
  simpa only [heq] using
    errata_remark6_uniformPhase_uncorrTwoUserLaw_rateT_asymp_rateTUpperBound hN hg0 hqt het hα ν_r

/-- **Section VI standing-hypothesis non-vacuity witness** for the Remark 6 erratum: under the
Section VI-A simulation parameters, all standing IOS and NOMA hypotheses hold jointly together with
$R_t \sim R_t^*$ under uniform phase errors ($\epsilon_t = 0$). -/
theorem errata_remark6_uniformPhase_section6_witness :
    let eta_t := pathloss sim_Lambda sim_d_b sim_d_t sim_chi
    let γ0 := transmitSNR (1 / 10) sim_sigma_0_sq
    IsPassiveIOS sim_alpha sim_beta ∧
    IsValidNOMAPower sim_q_t sim_q_r ∧
    AsymptoticallyEquivalentAlong atTop
      (fun N ↦ rateT
        (twoUserLaw 10 sim_l sim_w 0 sim_lam uniformSinglePhaseMeasure
          uniformSinglePhaseMeasure N)
        γ0 sim_q_t eta_t sim_alpha twoUserGainT)
      (fun N ↦ rateTUpperBound γ0 sim_q_t eta_t sim_alpha 0
        (envelopeCorrMatrix (spatialCorrMatrix 10 sim_l sim_w 0 sim_lam N))) := by
  have hσ : 0 < sim_sigma_0_sq := by rw [sim_sigma_0_sq_def]; norm_num
  have hγ0 : 0 < transmitSNR (1 / 10) sim_sigma_0_sq := by rw [transmitSNR_def]; positivity
  have hqt : sim_q_t ≠ 0 := by rw [sim_q_t_def]; norm_num
  have hα : sim_alpha ≠ 0 := by rw [sim_alpha_def]; norm_num
  have hord' := (isFourUserPathlossOrdered_def _ _ _ _).mp isFourUserPathlossOrdered_sim
  have het : 0 < pathloss sim_Lambda sim_d_b sim_d_t sim_chi :=
    hord'.1.trans (hord'.2.1.trans (hord'.2.2.1.trans hord'.2.2.2))
  exact ⟨isPassiveIOS_sim, isValidNOMAPower_sim,
    errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound
      (N_h := fun _ ↦ 10) tendsto_id hγ0 hqt het hα uniformSinglePhaseMeasure⟩

end Papers.arxiv_2112_11512
