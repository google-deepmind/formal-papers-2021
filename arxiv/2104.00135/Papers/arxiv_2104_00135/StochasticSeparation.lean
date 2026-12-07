module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.CentralLimitTheorem

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Journey-Time Evolution, Minimum-Separation Distributions, and Donsker's Principle

This module formalizes the stochastic journey-time evolution model, the Gaussian minimum-separation
distributions for multi-train shuttle services, and the discrete-step functional invariance and
uniform step-path approximation theory from `arXiv:2104.00135v4` under standard Lean axioms:

1. **Wiener journey-time model and position matching**: formalizes `stochasticElapsedTime` and
   `journeyTimeError` on `W : ℝ≥0 → Ω → ℝ`, proving its centered Gaussian law, mean `0`, variance
   `θ ^ 2 * (t - t₀)`, and normalized density, establishing the `1 / √2` integral discrepancy of
   `paperUnscaledNormalFormula`, and proving unique stochastic position matching on `[x₀, x₁]`.
2. **Hadamard product, multi-service schedule, and minimum-separation CDFs**: formalizes
   `hadamardProd`, `stdNormalCDF`, independent Gaussian minimum CDFs, and the five-service shuttle
   timetable (`cs6ScheduledTimes`, `cs6ActualTimes`, `cs6SepDiff`, `cs6RowMin`, `cs6TotalMin`,
   `cs6StdMatrix`, `cs6RowCDF`, `cs6TotalCDF`), plus simulated trial verifications.
3. **Donsker's invariance principle, rational-time CLT, and step-path proximity**: formalizes
   `stepWalk` and `piecewiseWalk`, proves agreement on `unitInterval` with `donskerWalk` and
   continuity on `[0, 1]`, proves the central limit theorems at `t = 1` and `t = p / q`, weak
   convergence to `stdWienerMeasure`, scaled marginal convergence, almost-sure uniform proximity
   via the First Borel–Cantelli Lemma, and a concrete joint probability space witness.

## Main declarations

* Wiener journey-time evolution and position matching: `stochasticElapsedTime`, `journeyTimeError`,
  `hasLaw_journeyTimeError`, `integral_journeyTimeError`, `variance_journeyTimeError`,
  `gaussianPDFReal_journeyTimeError_eq`, `integral_repairedNormalDensity_eq_one`,
  `paperUnscaledNormalFormula`, `integral_paperUnscaledNormalFormula`,
  `integral_paperUnscaledNormalFormula_ne_one`, `existsUnique_stochastic_position`.
* Multi-service minimum-separation distributions: `hadamardProd`, `stdNormalCDF`,
  `probReal_inf'_le_of_iIndepFun_gaussianReal`, `cs6ScheduledTimes`, `sqrtIncrements`,
  `liftSectionInnovations`, `cs6ActualTimes`, `cs6SepDiff`, `cs6RowMin`, `cs6TotalMin`,
  `cs6StdMatrix`, `cs6RowCDF`, `cs6TotalCDF`, `cs6SepDiffAt_cs6ScheduledTimes`, `hasLaw_cs6SepDiff`,
  `iIndepFun_cs6SepDiff`, `probReal_cs6RowMin_le`, `probReal_cs6TotalMin_le`, `cs4ParamH`,
  `cs4JourneyTimes`, `strictMono_cs6ScheduledTimes_cs4`, `cs6TotalMinAt_cs6Trial1Times`,
  `cs6SepDiffAt_cs6Trial107Times_violation`.
* Donsker walk approximation and joint witness: `stepWalk`, `piecewiseWalk`,
  `piecewiseWalk_eq_donskerWalk`, `continuousOn_piecewiseWalk_Icc`,
  `tendstoInDistribution_piecewiseWalk_one`, `tendstoInDistribution_piecewiseWalk_rat`,
  `tendsto_donskerWalk_stdWienerMeasure_of_unit_sq`, `tendsto_map_mul_piecewiseWalk_gaussianReal`,
  `iSup_abs_piecewiseWalk_sub_stepWalk_eq`, `ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk`,
  `exists_joint_brownian_and_gaussian_innovations`.

## Source correspondence

* `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`):
  * Section 1.10 (line 332): `hadamardProd` and `hadamardProd_apply`.
  * Sections 11.1–11.2, Eqs. (42) and (44)–(48) (lines 1142–1180): `stochasticElapsedTime`,
    `journeyTimeError`, `hasLaw_journeyTimeError`, `gaussianPDFReal_journeyTimeError_eq`,
    `existsUnique_stochastic_position`, and `stepWalk`.
  * Section 11.3, Case Study 6, Eqs. (49)–(56), and Tables 10–11 (lines 1187–1308):
    `stdNormalCDF`, `cs6ScheduledTimes`, `sqrtIncrements`, `cs6ActualTimes`, `cs6SepDiff`,
    `cs6RowMin`, `cs6TotalMin`, `cs6StdMatrix`, `cs6RowCDF`, `cs6TotalCDF`,
    `probReal_cs6RowMin_le`, and `probReal_cs6TotalMin_le`.
  * Appendix A.3 (lines 1568–1585): `piecewiseWalk`,
    `tendstoInDistribution_piecewiseWalk_one`, `tendstoInDistribution_piecewiseWalk_rat`,
    `tendsto_donskerWalk_stdWienerMeasure_of_unit_sq`, `tendsto_map_mul_piecewiseWalk_gaussianReal`,
    and `ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk`.

## Formalization Notes

* Section 11.2, Eq. (47) (line 1173 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`):
  the displayed normal density formula `f(ρ) = (1 / (θ √(2 π t))) exp(-ρ² / (θ² t))` omits the
  factor of `2` in the denominator of the Gaussian exponent (and specializes `t - t_{j-1}` to
  `t_0 = 0`). For every `θ > 0` and `t > 0`, `paperUnscaledNormalFormula θ t` integrates over `ℝ`
  to `1 / √2 ≠ 1` (`integral_paperUnscaledNormalFormula`,
  `integral_paperUnscaledNormalFormula_ne_one`), whereas the exact Lebesgue density of
  `journeyTimeError W θ t₀ t` for `t₀ < t` is
  `(θ √(2 π (t - t₀)))⁻¹ exp(-ρ² / (2 θ² (t - t₀)))`
  (`gaussianPDFReal_journeyTimeError_eq`, `integral_repairedNormalDensity_eq_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_00135

/-! ### Elementary Wiener journey-time model, Gaussian density repair, and position matching -/

section WienerJourneyModel

/-- Stochastic elapsed time `t_θ(t, ω) = tPrev + (t - t₀) + θ * (W t ω - W t₀ ω)` driven by a
real stochastic process `W : ℝ≥0 → Ω → ℝ` with scale `θ`, initial time `t₀`, and entry `tPrev`. -/
noncomputable def stochasticElapsedTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ : ℝ≥0)
    (tPrev : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  tPrev + ((t : ℝ) - (t₀ : ℝ)) + θ * (W t ω - W t₀ ω)

/-- Definitional expansion of `stochasticElapsedTime`. -/
theorem stochasticElapsedTime_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ : ℝ≥0)
    (tPrev : ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticElapsedTime W θ t₀ tPrev t ω =
      tPrev + ((t : ℝ) - (t₀ : ℝ)) + θ * (W t ω - W t₀ ω) := by rfl

/-- At `t = t₀`, `stochasticElapsedTime` equals the realized entry time `tPrev`. -/
@[simp, grind =] theorem stochasticElapsedTime_self {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ)
    (t₀ : ℝ≥0) (tPrev : ℝ) (ω : Ω) : stochasticElapsedTime W θ t₀ tPrev t₀ ω = tPrev := by
  simp [stochasticElapsedTime]

/-- At zero volatility `θ = 0`, `stochasticElapsedTime` reduces to deterministic elapsed time. -/
@[simp, grind =] theorem stochasticElapsedTime_zero_scale {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0)
    (tPrev : ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticElapsedTime W 0 t₀ tPrev t ω = tPrev + ((t : ℝ) - (t₀ : ℝ)) := by
  simp [stochasticElapsedTime]

/-- Stochastic journey-time error `(t_θ(t, ω) - t_prev) - (t - t₀)` over `[t₀, t]`. -/
noncomputable def journeyTimeError {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  (stochasticElapsedTime W θ t₀ 0 t ω - 0) - ((t : ℝ) - (t₀ : ℝ))

/-- Definitional expansion of `journeyTimeError`. -/
theorem journeyTimeError_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    journeyTimeError W θ t₀ t ω =
      (stochasticElapsedTime W θ t₀ 0 t ω - 0) - ((t : ℝ) - (t₀ : ℝ)) := by rfl

/-- `journeyTimeError` equals `(stochasticElapsedTime W θ t₀ tPrev t ω - tPrev) - (t - t₀)` for
every realized entry time `tPrev`. -/
theorem journeyTimeError_eq_sub_scheduled {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ : ℝ≥0)
    (tPrev : ℝ) (t : ℝ≥0) (ω : Ω) :
    journeyTimeError W θ t₀ t ω =
      (stochasticElapsedTime W θ t₀ tPrev t ω - tPrev) - ((t : ℝ) - (t₀ : ℝ)) := by
  simp only [journeyTimeError, stochasticElapsedTime]; ring

/-- Pointwise evaluation `journeyTimeError W θ t₀ t ω = θ * (W t ω - W t₀ ω)`. -/
@[simp, grind =] theorem journeyTimeError_eq_mul_sub {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ)
    (t₀ t : ℝ≥0) (ω : Ω) : journeyTimeError W θ t₀ t ω = θ * (W t ω - W t₀ ω) := by
  simp only [journeyTimeError, stochasticElapsedTime]; ring

/-- At `t = t₀`, `journeyTimeError` vanishes identically. -/
theorem journeyTimeError_self {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ : ℝ≥0)
    (ω : Ω) : journeyTimeError W θ t₀ t₀ ω = 0 := by simp

/-- For a real pre-Brownian motion `W` and `t₀ ≤ t`, `journeyTimeError W θ t₀ t` has centered
Gaussian law `gaussianReal 0 (θ ^ 2 * (t - t₀))`. -/
theorem hasLaw_journeyTimeError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (θ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    HasLaw (journeyTimeError W θ t₀ t)
      (gaussianReal 0
        (NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))
          (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))))) P := by
  have hmul := gaussianReal_const_mul (hW.hasLaw_sub t t₀) θ
  have hfun : (fun ω ↦ θ * (W t - W t₀) ω) = journeyTimeError W θ t₀ t := by ext ω; simp
  have hmu : gaussianReal (θ * 0) (NNReal.mk (θ ^ 2) (sq_nonneg _) * nndist (t : ℝ) (t₀ : ℝ)) =
      gaussianReal 0 (NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))
        (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)))) := by
    congr 1
    · ring
    · apply NNReal.eq
      simp [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
  exact hfun ▸ hmu ▸ hmul

/-- For a real pre-Brownian motion `W` and `t₀ ≤ t`, `stochasticElapsedTime W θ t₀ tPrev t` has
Gaussian law with mean `tPrev + (t - t₀)` and variance `θ ^ 2 * (t - t₀)`. -/
theorem hasLaw_stochasticElapsedTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (θ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (tPrev : ℝ) :
    HasLaw (stochasticElapsedTime W θ t₀ tPrev t)
      (gaussianReal (tPrev + ((t : ℝ) - (t₀ : ℝ)))
        (NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))
          (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))))) P := by
  have hshift :=
    gaussianReal_const_add (hasLaw_journeyTimeError hW θ ht) (tPrev + ((t : ℝ) - (t₀ : ℝ)))
  have hfun : (fun ω ↦ (tPrev + ((t : ℝ) - (t₀ : ℝ))) + journeyTimeError W θ t₀ t ω) =
      stochasticElapsedTime W θ t₀ tPrev t := by ext ω; simp [stochasticElapsedTime]
  simpa only [hfun, zero_add] using hshift

/-- The expected value of `journeyTimeError W θ t₀ t` under `P` is `0`. -/
theorem integral_journeyTimeError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (θ : ℝ) (t₀ t : ℝ≥0) :
    ∫ ω, journeyTimeError W θ t₀ t ω ∂P = 0 := by
  simp only [journeyTimeError_eq_mul_sub]
  rw [integral_const_mul, integral_sub (hW.integrable_eval t) (hW.integrable_eval t₀),
    hW.integral_eval t, hW.integral_eval t₀, sub_self, mul_zero]

/-- For `t₀ ≤ t`, the variance of `journeyTimeError W θ t₀ t` equals `θ ^ 2 * (t - t₀)`. -/
theorem variance_journeyTimeError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (θ : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    Var[journeyTimeError W θ t₀ t; P] = θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)) := by
  rw [(hasLaw_journeyTimeError hW θ ht).variance_eq, variance_id_gaussianReal, NNReal.coe_mk]

/-- Explicit real Gaussian density formula for `journeyTimeError W θ t₀ t` when `0 < θ`, `t₀ < t`.
-/
theorem gaussianPDFReal_journeyTimeError_eq {θ : ℝ} (hθ : 0 < θ) {t₀ t : ℝ≥0} (ht : t₀ < t)
    (ρ : ℝ) :
    gaussianPDFReal 0
        (NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))
          (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.le)))) ρ =
      (θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))))⁻¹ *
        Real.exp (-ρ ^ 2 / (2 * θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))) := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_mk, sub_zero]
  have hsqrt : √(2 * Real.pi * (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))) =
      θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))) := by
    calc
      √(2 * Real.pi * (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ))))
          = √(θ ^ 2 * (2 * Real.pi * ((t : ℝ) - (t₀ : ℝ)))) := by ring_nf
      _ = √(θ ^ 2) * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))) := Real.sqrt_mul (sq_nonneg θ) _
      _ = θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))) := by rw [Real.sqrt_sq hθ.le]
  rw [hsqrt]; congr 2; ring

/-- When `0 < θ` and `t₀ < t`, `journeyTimeError W θ t₀ t` has Lebesgue density
`(θ * √(2 * π * (t - t₀)))⁻¹ * exp(-ρ ^ 2 / (2 * θ ^ 2 * (t - t₀)))`. -/
theorem map_journeyTimeError_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {θ : ℝ} (hθ : 0 < θ) {t₀ t : ℝ≥0} (ht : t₀ < t) :
    P.map (journeyTimeError W θ t₀ t) =
      volume.withDensity (fun ρ ↦ ENNReal.ofReal
        ((θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))))⁻¹ *
          Real.exp (-ρ ^ 2 / (2 * θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)))))) := by
  have hdt_pos : 0 < (t : ℝ) - (t₀ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  let v : ℝ≥0 := NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ))) (by positivity)
  have hv : v ≠ 0 := fun hzero ↦ by
    have hval : θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)) = 0 := by simpa [v] using NNReal.coe_eq_zero.mpr hzero
    linarith [mul_pos (sq_pos_of_pos hθ) hdt_pos]
  rw [(hasLaw_journeyTimeError hW θ ht.le).map_eq, gaussianReal_of_var_ne_zero 0 hv]
  congr 1 with ρ; rw [gaussianPDF_def]
  exact congrArg ENNReal.ofReal (gaussianPDFReal_journeyTimeError_eq hθ ht ρ)

/-- For `0 < θ` and `t₀ < t`, the repaired Gaussian density integrates to `1` over `ℝ`. -/
theorem integral_repairedNormalDensity_eq_one {θ : ℝ} (hθ : 0 < θ) {t₀ t : ℝ≥0} (ht : t₀ < t) :
    (∫ ρ : ℝ, (θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))))⁻¹ *
      Real.exp (-ρ ^ 2 / (2 * θ ^ 2 * ((t : ℝ) - (t₀ : ℝ))))) = 1 := by
  have hdt_pos : 0 < (t : ℝ) - (t₀ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  let v : ℝ≥0 := NNReal.mk (θ ^ 2 * ((t : ℝ) - (t₀ : ℝ))) (by positivity)
  have hv : v ≠ 0 := fun hzero ↦ by
    have hval : θ ^ 2 * ((t : ℝ) - (t₀ : ℝ)) = 0 := by simpa [v] using NNReal.coe_eq_zero.mpr hzero
    linarith [mul_pos (sq_pos_of_pos hθ) hdt_pos]
  have hcongr : (fun ρ : ℝ ↦ (θ * √(2 * Real.pi * ((t : ℝ) - (t₀ : ℝ))))⁻¹ *
      Real.exp (-ρ ^ 2 / (2 * θ ^ 2 * ((t : ℝ) - (t₀ : ℝ))))) = gaussianPDFReal 0 v :=
    funext fun ρ ↦ (gaussianPDFReal_journeyTimeError_eq hθ ht ρ).symm
  rw [hcongr]; exact integral_gaussianPDFReal_eq_one 0 hv

/-- Unscaled normal formula `(1 / (θ * √(2 * π * t))) * exp(-ρ ^ 2 / (θ ^ 2 * t))` omitting the
factor of `2` in the exponent denominator. -/
noncomputable def paperUnscaledNormalFormula (θ t ρ : ℝ) : ℝ :=
  (1 / (θ * √(2 * Real.pi * t))) * Real.exp (-ρ ^ 2 / (θ ^ 2 * t))

/-- Definitional expansion of `paperUnscaledNormalFormula`. -/
theorem paperUnscaledNormalFormula_def (θ t ρ : ℝ) :
    paperUnscaledNormalFormula θ t ρ =
      (1 / (θ * √(2 * Real.pi * t))) * Real.exp (-ρ ^ 2 / (θ ^ 2 * t)) := by rfl

/-- Pointwise factoring of `paperUnscaledNormalFormula θ t` as `(1 / √2)` times the centered
Gaussian density of variance `θ ^ 2 * t / 2` for `0 < θ` and `0 < t`. -/
theorem paperUnscaledNormalFormula_eq_mul_gaussianPDFReal {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (ρ : ℝ) :
    paperUnscaledNormalFormula θ t ρ =
      (1 / √2) * gaussianPDFReal 0 (NNReal.mk (θ ^ 2 * t / 2) (by positivity)) ρ := by
  rw [paperUnscaledNormalFormula, gaussianPDFReal_def]; simp only [NNReal.coe_mk, sub_zero]
  have hsqrt : √(2 * Real.pi * (θ ^ 2 * t / 2)) = θ * √(Real.pi * t) := by
    calc
      √(2 * Real.pi * (θ ^ 2 * t / 2)) = √(θ ^ 2 * (Real.pi * t)) := by ring_nf
      _ = √(θ ^ 2) * √(Real.pi * t) := Real.sqrt_mul (sq_nonneg θ) _
      _ = θ * √(Real.pi * t) := by rw [Real.sqrt_sq hθ.le]
  have hsqrt2 : √(2 * Real.pi * t) = √2 * √(Real.pi * t) := by
    rw [mul_assoc, Real.sqrt_mul zero_le_two]
  have hexp : -ρ ^ 2 / (2 * (θ ^ 2 * t / 2)) = -ρ ^ 2 / (θ ^ 2 * t) := by ring
  rw [hsqrt, hsqrt2, hexp]
  field_simp [hθ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne']

/-- For every `0 < θ` and `0 < t`, `paperUnscaledNormalFormula θ t` integrates over `ℝ` to `1 / √2`.
-/
theorem integral_paperUnscaledNormalFormula {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    (∫ ρ : ℝ, paperUnscaledNormalFormula θ t ρ) = 1 / √2 := by
  let v : ℝ≥0 := NNReal.mk (θ ^ 2 * t / 2) (by positivity)
  have hv : v ≠ 0 := fun hzero ↦ by
    have hval : θ ^ 2 * t / 2 = 0 := by simpa [v] using NNReal.coe_eq_zero.mpr hzero
    linarith [div_pos (mul_pos (sq_pos_of_pos hθ) ht) zero_lt_two]
  have hcongr : paperUnscaledNormalFormula θ t = fun ρ ↦ (1 / √2) * gaussianPDFReal 0 v ρ :=
    funext (paperUnscaledNormalFormula_eq_mul_gaussianPDFReal hθ ht)
  rw [hcongr, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]

/-- For every `0 < θ` and `0 < t`, `paperUnscaledNormalFormula θ t` does not integrate to `1`. -/
theorem integral_paperUnscaledNormalFormula_ne_one {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    (∫ ρ : ℝ, paperUnscaledNormalFormula θ t ρ) ≠ 1 := by
  rw [integral_paperUnscaledNormalFormula hθ ht]; intro h
  have hsqrt2_ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h1 : √(2 : ℝ) = 1 := by field_simp [hsqrt2_ne] at h; linarith
  have h2 : (√(2 : ℝ)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt zero_le_two] at h2; norm_num at h2

/-- For any continuous positive speed profile `v` on `[x₀, x₁]`, `x ↦ tPrev + ∫ ξ in x₀..x, 1 / v ξ`
is strictly increasing on `[x₀, x₁]`. -/
theorem strictMonoOn_elapsedTime_integral {x₀ x₁ : ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) (tPrev : ℝ) :
    StrictMonoOn (fun x ↦ tPrev + ∫ ξ in x₀..x, 1 / v ξ) (Set.Icc x₀ x₁) := by
  intro a ha b hb hab
  have hinv_cont : ContinuousOn (fun ξ ↦ 1 / v ξ) (Set.Icc x₀ x₁) :=
    continuousOn_const.div hv_cont fun ξ hξ ↦ (hv_pos ξ hξ).ne'
  have hint_x₀_a : IntervalIntegrable (fun ξ ↦ 1 / v ξ) volume x₀ a :=
    (hinv_cont.mono (Set.Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
  have hint_a_b : IntervalIntegrable (fun ξ ↦ 1 / v ξ) volume a b :=
    (hinv_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab.le
  have hpos : 0 < ∫ ξ in a..b, 1 / v ξ :=
    intervalIntegral.integral_pos hab (hinv_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
      (fun ξ hξ ↦ le_of_lt (one_div_pos.mpr (hv_pos ξ ⟨ha.1.trans hξ.1.le, hξ.2.trans hb.2⟩)))
      ⟨a, Set.left_mem_Icc.mpr hab.le, one_div_pos.mpr (hv_pos a ha)⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals hint_x₀_a hint_a_b]

/-- Deterministic position-time inversion on `[x₀, x₁]` (`x₀ ≤ x₁`) for any continuous positive
speed profile `v`. -/
theorem existsUnique_position_of_elapsed_time {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc x₀ x₁))
    (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x) (tPrev τ : ℝ)
    (hτ : τ ∈ Set.Icc tPrev (tPrev + ∫ ξ in x₀..x₁, 1 / v ξ)) :
    ∃! x : ℝ, x ∈ Set.Icc x₀ x₁ ∧ τ = tPrev + ∫ ξ in x₀..x, 1 / v ξ := by
  let F : ℝ → ℝ := fun x ↦ tPrev + ∫ ξ in x₀..x, 1 / v ξ
  have hinv_cont : ContinuousOn (fun ξ ↦ 1 / v ξ) (Set.Icc x₀ x₁) :=
    continuousOn_const.div hv_cont fun ξ hξ ↦ (hv_pos ξ hξ).ne'
  have hint : IntervalIntegrable (fun ξ ↦ 1 / v ξ) volume x₀ x₁ :=
    hinv_cont.intervalIntegrable_of_Icc hx
  have hprim : ContinuousOn (fun x ↦ ∫ ξ in x₀..x, 1 / v ξ) (Set.Icc x₀ x₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (Set.left_mem_uIcc (a := x₀) (b := x₁))
    rwa [Set.uIcc_of_le hx] at h
  have hF_mono := strictMonoOn_elapsedTime_integral hv_cont hv_pos tPrev
  obtain ⟨x, hx_mem, hFx⟩ :=
    intermediate_value_Icc hx (continuousOn_const.add hprim) (by simpa [F] using hτ)
  exact ⟨x, ⟨hx_mem, hFx.symm⟩, fun y ⟨hy_mem, hFy⟩ ↦
    hF_mono.injOn hy_mem hx_mem (hFy.symm.trans hFx.symm)⟩

/-- Stochastic position-time matching: for any continuous positive deterministic speed profile `v`
on `[x₀, x₁]` (`x₀ ≤ x₁`), whenever `stochasticElapsedTime W θ t₀ tPrev t ω` lies in
`[tPrev, tPrev + ∫ ξ in x₀..x₁, 1 / v ξ]`, there exists a unique stochastic position
`x_θ ∈ [x₀, x₁]` solving
`stochasticElapsedTime W θ t₀ tPrev t ω = tPrev + ∫ ξ in x₀..x_θ, 1 / v ξ`. -/
theorem existsUnique_stochastic_position {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (t₀ : ℝ≥0)
    (tPrev : ℝ) (t : ℝ≥0) (ω : Ω) {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc x₀ x₁)) (hv_pos : ∀ x ∈ Set.Icc x₀ x₁, 0 < v x)
    (hmem : stochasticElapsedTime W θ t₀ tPrev t ω ∈
      Set.Icc tPrev (tPrev + ∫ ξ in x₀..x₁, 1 / v ξ)) :
    ∃! x_θ : ℝ, x_θ ∈ Set.Icc x₀ x₁ ∧
      stochasticElapsedTime W θ t₀ tPrev t ω = tPrev + ∫ ξ in x₀..x_θ, 1 / v ξ :=
  existsUnique_position_of_elapsed_time hx hv_cont hv_pos tPrev
    (stochasticElapsedTime W θ t₀ tPrev t ω) hmem

end WienerJourneyModel

/-! ### Hadamard product, standard normal CDF, and independent Gaussian minima -/

section HadamardAndNormalCDF

/-- Coordinatewise Hadamard product `s ∘ t` of two real vectors (`s * t` in `ι → ℝ`). -/
abbrev hadamardProd {ι : Type*} (s t : ι → ℝ) : ι → ℝ := s * t

/-- Pointwise evaluation of `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply {ι : Type*} (s t : ι → ℝ) (j : ι) :
    hadamardProd s t j = s j * t j := by rfl

/-- Standard normal cumulative distribution function `Φ(x) = cdf (gaussianReal 0 1) x`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Definitional expansion of `stdNormalCDF`. -/
theorem stdNormalCDF_def (x : ℝ) : stdNormalCDF x = cdf (gaussianReal 0 1) x := by rfl

/-- `stdNormalCDF x` is nonnegative. -/
theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := cdf_nonneg (gaussianReal 0 1) x

/-- `stdNormalCDF x` is bounded above by `1`. -/
theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := cdf_le_one (gaussianReal 0 1) x

/-- `stdNormalCDF x` belongs to `[0, 1]`. -/
theorem stdNormalCDF_mem_Icc (x : ℝ) : stdNormalCDF x ∈ Set.Icc 0 1 :=
  ⟨stdNormalCDF_nonneg x, stdNormalCDF_le_one x⟩

/-- `stdNormalCDF` is monotone on `ℝ`. -/
theorem monotone_stdNormalCDF : Monotone stdNormalCDF := monotone_cdf (gaussianReal 0 1)

/-- Measure-real representation `stdNormalCDF x = (gaussianReal 0 1).real (Set.Iic x)`. -/
theorem stdNormalCDF_eq_measureReal (x : ℝ) :
    stdNormalCDF x = (gaussianReal 0 1).real (Set.Iic x) := cdf_eq_real (gaussianReal 0 1) x

/-- Integral representation `stdNormalCDF x = ∫ u in Set.Iic x, gaussianPDFReal 0 1 u`. -/
theorem stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ u in Set.Iic x, gaussianPDFReal 0 1 u := by
  rw [stdNormalCDF_eq_measureReal, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun u _ ↦ gaussianPDFReal_nonneg 0 1 u)]

/-- For any random variable `X` with law `gaussianReal μ (σ ^ 2)` (`0 < σ`),
`P.real {ω | X ω ≤ x} = stdNormalCDF ((x - μ) / σ)`. -/
theorem probReal_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = stdNormalCDF ((x - μ) / σ) := by
  have := hX.isProbabilityMeasure
  have hv_ne : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun hzero ↦ by
    have hval : σ ^ 2 = 0 := by simpa using NNReal.coe_eq_zero.mpr hzero
    linarith [sq_pos_of_pos hσ]
  have hdiv : HasLaw (fun ω ↦ (X ω - μ) / σ) (gaussianReal 0 1) P := by
    have h1 := gaussianReal_sub_const hX μ
    rw [sub_self] at h1
    simpa only [zero_div, div_self hv_ne] using gaussianReal_div_const h1 σ
  have hset : {ω | X ω ≤ x} = (fun ω ↦ (X ω - μ) / σ) ⁻¹' Set.Iic ((x - μ) / σ) := by
    ext ω; simp [div_le_div_iff_of_pos_right hσ]
  rw [hset, stdNormalCDF_eq_measureReal, ← hdiv.map_eq,
    map_measureReal_apply_of_aemeasurable hdiv.aemeasurable measurableSet_Iic]

/-- Cumulative distribution of the minimum of a nonempty finite family of mutually independent
real random variables. -/
theorem probReal_inf'_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hne : (Finset.univ : Finset ι).Nonempty) (x : ℝ) :
    P.real {ω | Finset.univ.inf' hne (fun i ↦ Y i ω) ≤ x} =
      1 - ∏ i : ι, (1 - P.real {ω | Y i ω ≤ x}) := by
  let S : Set Ω := {ω | Finset.univ.inf' hne (fun i ↦ Y i ω) ≤ x}
  let T : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi x
  have hT_meas : MeasurableSet T := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have htuple_meas : AEMeasurable (fun ω i ↦ Y i ω) P := aemeasurable_pi_iff.mpr hY_meas
  have hSc : Sᶜ = (fun ω i ↦ Y i ω) ⁻¹' T := by ext ω; simp [S, T]
  have hSc_null : NullMeasurableSet Sᶜ P := hSc ▸ htuple_meas.nullMeasurableSet_preimage hT_meas
  have hprob_compl : P.real S = 1 - P.real Sᶜ := by
    simpa only [compl_compl] using probReal_compl_eq_one_sub₀ hSc_null
  have hprod_enn : P Sᶜ = ∏ i : ι, P {ω | x < Y i ω} := by
    rw [hSc, ← Measure.map_apply_of_aemeasurable htuple_meas hT_meas,
      hY_indep.map_fun_eq_pi_map hY_meas, Measure.pi_pi]
    congr 1 with i; exact Measure.map_apply_of_aemeasurable (hY_meas i) measurableSet_Ioi
  have hprod_real : P.real Sᶜ = ∏ i : ι, P.real {ω | x < Y i ω} := by
    rw [measureReal_def, hprod_enn, ENNReal.toReal_prod]; rfl
  rw [hprob_compl, hprod_real]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi_null : NullMeasurableSet {ω | Y i ω ≤ x} P :=
    (hY_meas i).nullMeasurableSet_preimage measurableSet_Iic
  have hi_compl : ({ω | Y i ω ≤ x})ᶜ = {ω | x < Y i ω} := by ext ω; simp
  rw [← hi_compl, probReal_compl_eq_one_sub₀ hi_null]

/-- Cumulative distribution of the minimum of a nonempty finite family of mutually independent
Gaussian random variables `Y i ~ gaussianReal (μ i) ((σ i) ^ 2)` (`0 < σ i`). -/
theorem probReal_inf'_le_of_iIndepFun_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {μ σ : ι → ℝ}
    (hY_indep : iIndepFun Y P) (hσ : ∀ i, 0 < σ i)
    (hY_law : ∀ i, HasLaw (Y i) (gaussianReal (μ i) (NNReal.mk ((σ i) ^ 2) (sq_nonneg (σ i)))) P)
    (hne : (Finset.univ : Finset ι).Nonempty) (x : ℝ) :
    P.real {ω | Finset.univ.inf' hne (fun i ↦ Y i ω) ≤ x} =
      1 - ∏ i : ι, (1 - stdNormalCDF ((x - μ i) / σ i)) := by
  rw [probReal_inf'_le_of_iIndepFun hY_indep (fun i ↦ (hY_law i).aemeasurable) hne x]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [probReal_le_of_hasLaw_gaussianReal (hσ i) (hY_law i) x]

end HadamardAndNormalCDF

/-! ### Multi-service stochastic shuttle timetable and exact minimum-separation CDFs -/

section MultiServiceSchedule

/-- Scheduled departure times `cs6ScheduledTimes h T i j` for five successive shuttle services
`i : Fin 5` across eight key signal locations `j : Fin 8`. -/
def cs6ScheduledTimes (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) : Fin 5 → Fin 8 → ℝ
  | 0 => ![0, h 0, h 1, h 2, h 3, h 4, h 5, T 0]
  | 1 => ![900, h 2 + 60, h 3 + 60, h 6, h 7, h 5 + 60, h 8, 900 + T 1]
  | 2 => ![1800, h 6 + 60, h 7 + 60, h 9, h 10, h 8 + 60, h 11, 1800 + T 2]
  | 3 => ![2700, h 9 + 60, h 10 + 60, h 0 + 3540, h 1 + 3540, h 11 + 60, h 4 + 3540, 2700 + T 3]
  | 4 => fun j ↦ (![0, h 0, h 1, h 2, h 3, h 4, h 5, T 0] : Fin 8 → ℝ) j + 3600

/-- Service `4` equals service `0` shifted by `3600` seconds at every station. -/
@[simp, grind =] theorem cs6ScheduledTimes_four (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (j : Fin 8) :
    cs6ScheduledTimes h T 4 j = cs6ScheduledTimes h T 0 j + 3600 := by rfl

/-- Square-root section-increment vector `Δ^{1/2} sched` on eight stations: `0` at station `0`
and `√(sched k.succ - sched k.castSucc)` at station `k.succ` (`k : Fin 7`). -/
noncomputable def sqrtIncrements (sched : Fin 8 → ℝ) : Fin 8 → ℝ :=
  Fin.cases 0 (fun k : Fin 7 ↦ √(sched k.succ - sched k.castSucc))

/-- Definitional expansion of `sqrtIncrements`. -/
theorem sqrtIncrements_def (sched : Fin 8 → ℝ) :
    sqrtIncrements sched = Fin.cases 0 (fun k : Fin 7 ↦ √(sched k.succ - sched k.castSucc)) :=
  by rfl

/-- At station `0`, `sqrtIncrements sched 0 = 0`. -/
@[simp, grind =] theorem sqrtIncrements_zero (sched : Fin 8 → ℝ) : sqrtIncrements sched 0 = 0 :=
  by rfl

/-- At station `k.succ`, `sqrtIncrements sched k.succ = √(sched k.succ - sched k.castSucc)`. -/
@[simp, grind =] theorem sqrtIncrements_succ (sched : Fin 8 → ℝ) (k : Fin 7) :
    sqrtIncrements sched k.succ = √(sched k.succ - sched k.castSucc) := by rfl

/-- Shifting a schedule by a constant leaves `sqrtIncrements` invariant. -/
theorem sqrtIncrements_add_const (sched : Fin 8 → ℝ) (c : ℝ) :
    sqrtIncrements (fun j ↦ sched j + c) = sqrtIncrements sched := by
  ext j; refine Fin.cases (by simp) (fun k ↦ by simp [add_sub_add_right_eq_sub]) j

/-- `sqrtIncrements` on service `4` coincides with `sqrtIncrements` on service `0`. -/
@[simp] theorem sqrtIncrements_cs6ScheduledTimes_four (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) :
    sqrtIncrements (cs6ScheduledTimes h T 4) = sqrtIncrements (cs6ScheduledTimes h T 0) :=
  sqrtIncrements_add_const (cs6ScheduledTimes h T 0) 3600

/-- Embeds a `5 × 7` array of section-level random innovations into `Fin 5 → Fin 8 → Ω → ℝ` with
`0` at station `0` and `z (i, k)` at station `k.succ`. -/
def liftSectionInnovations {Ω : Type*} (z : Fin 5 × Fin 7 → Ω → ℝ) : Fin 5 → Fin 8 → Ω → ℝ :=
  fun i ↦ Fin.cases (fun _ ↦ 0) (fun k ω ↦ z (i, k) ω)

/-- At station `0`, `liftSectionInnovations z i 0 ω = 0`. -/
@[simp, grind =] theorem liftSectionInnovations_zero {Ω : Type*} (z : Fin 5 × Fin 7 → Ω → ℝ)
    (i : Fin 5) (ω : Ω) : liftSectionInnovations z i 0 ω = 0 := by rfl

/-- At station `k.succ`, `liftSectionInnovations z i k.succ ω = z (i, k) ω`. -/
@[simp, grind =] theorem liftSectionInnovations_succ {Ω : Type*} (z : Fin 5 × Fin 7 → Ω → ℝ)
    (i : Fin 5) (k : Fin 7) (ω : Ω) : liftSectionInnovations z i k.succ ω = z (i, k) ω := by rfl

/-- Realized departure times `cs6ActualTimes h T θ z i j ω` generated by adding the Hadamard
product `(θ * z_i) ∘ Δ^{1/2} h_{ref(i)}` to `cs6ScheduledTimes h T i` (with `ref(4) = 0`). -/
noncomputable def cs6ActualTimes {Ω : Type*} (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ)
    (z : Fin 5 → Fin 8 → Ω → ℝ) (i : Fin 5) (j : Fin 8) (ω : Ω) : ℝ :=
  cs6ScheduledTimes h T i j +
    hadamardProd (fun k ↦ θ * z i k ω)
      (sqrtIncrements (cs6ScheduledTimes h T (if i = 4 then 0 else i))) j

/-- Definitional expansion of `cs6ActualTimes`. -/
theorem cs6ActualTimes_def {Ω : Type*} (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ)
    (z : Fin 5 → Fin 8 → Ω → ℝ) (i : Fin 5) (j : Fin 8) (ω : Ω) :
    cs6ActualTimes h T θ z i j ω =
      cs6ScheduledTimes h T i j +
        hadamardProd (fun k ↦ θ * z i k ω)
          (sqrtIncrements (cs6ScheduledTimes h T (if i = 4 then 0 else i))) j := by rfl

/-- Uniform evaluation `cs6ScheduledTimes h T i j + θ * z i j ω * sqrtIncrements ... j`. -/
theorem cs6ActualTimes_eq_uniform {Ω : Type*} (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ)
    (z : Fin 5 → Fin 8 → Ω → ℝ) (i : Fin 5) (j : Fin 8) (ω : Ω) :
    cs6ActualTimes h T θ z i j ω =
      cs6ScheduledTimes h T i j + θ * z i j ω * sqrtIncrements (cs6ScheduledTimes h T i) j := by
  have href : sqrtIncrements (cs6ScheduledTimes h T (if i = 4 then 0 else i)) =
      sqrtIncrements (cs6ScheduledTimes h T i) := by
    split_ifs with hi
    · subst hi; exact (sqrtIncrements_cs6ScheduledTimes_four h T).symm
    · rfl
  rw [cs6ActualTimes, href, hadamardProd_apply]

/-- At the origin station `0`, `cs6ActualTimes` equals `cs6ScheduledTimes` identically. -/
@[simp, grind =] theorem cs6ActualTimes_zero {Ω : Type*} (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ)
    (z : Fin 5 → Fin 8 → Ω → ℝ) (i : Fin 5) (ω : Ω) :
    cs6ActualTimes h T θ z i 0 ω = cs6ScheduledTimes h T i 0 := by
  rw [cs6ActualTimes_eq_uniform]; simp

/-- Entry-signal section index (`0`, `1`, `4` in `Fin 7`) for each separation row `row : Fin 3`. -/
def cs6NextStation : Fin 3 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 4

/-- Exit-signal section index (`2`, `3`, `5` in `Fin 7`) for each separation row `row : Fin 3`. -/
def cs6CurrStation : Fin 3 → Fin 7 | 0 => 2 | 1 => 3 | 2 => 5

/-- Deterministic `3 × 4` separation matrix `cs6SepDiffAt sched row col` between service `col.succ`
at `(cs6NextStation row).succ` and service `col.castSucc` at `(cs6CurrStation row).succ`. -/
def cs6SepDiffAt (sched : Fin 5 → Fin 8 → ℝ) (row : Fin 3) (col : Fin 4) : ℝ :=
  sched col.succ (cs6NextStation row).succ - sched col.castSucc (cs6CurrStation row).succ

/-- Explicit formula for `cs6SepDiffAt` at row `0`. -/
@[simp, grind =] theorem cs6SepDiffAt_zero (sched : Fin 5 → Fin 8 → ℝ) (col : Fin 4) :
    cs6SepDiffAt sched 0 col = sched col.succ 1 - sched col.castSucc 3 := by rfl

/-- Explicit formula for `cs6SepDiffAt` at row `1`. -/
@[simp, grind =] theorem cs6SepDiffAt_one (sched : Fin 5 → Fin 8 → ℝ) (col : Fin 4) :
    cs6SepDiffAt sched 1 col = sched col.succ 2 - sched col.castSucc 4 := by rfl

/-- Explicit formula for `cs6SepDiffAt` at row `2`. -/
@[simp, grind =] theorem cs6SepDiffAt_two (sched : Fin 5 → Fin 8 → ℝ) (col : Fin 4) :
    cs6SepDiffAt sched 2 col = sched col.succ 5 - sched col.castSucc 6 := by rfl

/-- Stochastic `3 × 4` separation random variables `cs6SepDiff actual row col ω`. -/
def cs6SepDiff {Ω : Type*} (actual : Fin 5 → Fin 8 → Ω → ℝ) (row : Fin 3) (col : Fin 4) (ω : Ω) :
    ℝ := cs6SepDiffAt (fun i j ↦ actual i j ω) row col

/-- Definitional expansion of `cs6SepDiff`. -/
theorem cs6SepDiff_def {Ω : Type*} (actual : Fin 5 → Fin 8 → Ω → ℝ) (row : Fin 3) (col : Fin 4)
    (ω : Ω) : cs6SepDiff actual row col ω = cs6SepDiffAt (fun i j ↦ actual i j ω) row col := by rfl

/-- Deterministic row minimum `min_{col : Fin 4} cs6SepDiffAt sched row col`. -/
def cs6RowMinAt (sched : Fin 5 → Fin 8 → ℝ) (row : Fin 3) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun col : Fin 4 ↦ cs6SepDiffAt sched row col)

/-- Stochastic row minimum `cs6RowMin actual row ω`. -/
def cs6RowMin {Ω : Type*} (actual : Fin 5 → Fin 8 → Ω → ℝ) (row : Fin 3) (ω : Ω) : ℝ :=
  cs6RowMinAt (fun i j ↦ actual i j ω) row

/-- Deterministic overall minimum separation `min_{row : Fin 3} cs6RowMinAt sched row`. -/
def cs6TotalMinAt (sched : Fin 5 → Fin 8 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun row : Fin 3 ↦ cs6RowMinAt sched row)

/-- Stochastic overall minimum separation `cs6TotalMin actual ω`. -/
def cs6TotalMin {Ω : Type*} (actual : Fin 5 → Fin 8 → Ω → ℝ) (ω : Ω) : ℝ :=
  cs6TotalMinAt (fun i j ↦ actual i j ω)

/-- `cs6TotalMin` equals the joint infimum over all `12` pairs `(row, col) : Fin 3 × Fin 4`. -/
theorem cs6TotalMin_eq_inf'_prod {Ω : Type*} (actual : Fin 5 → Fin 8 → Ω → ℝ) (ω : Ω) :
    cs6TotalMin actual ω =
      Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin 3 × Fin 4 ↦ cs6SepDiff actual p.1 p.2 ω) := by
  apply le_antisymm
  · simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_true_left, Prod.forall]
    exact fun row col ↦
      (Finset.inf'_le _ (Finset.mem_univ row)).trans (Finset.inf'_le _ (Finset.mem_univ col))
  · simp only [cs6TotalMin, cs6TotalMinAt, cs6RowMinAt, Finset.le_inf'_iff, Finset.mem_univ,
      forall_true_left]
    exact fun row col ↦ Finset.inf'_le _ (Finset.mem_univ (row, col))

/-- Standard-deviation matrix `cs6StdMatrix h θ : Fin 3 → Fin 4 → ℝ` for the twelve separation
differences, given by `θ * √(Δ_next + Δ_curr)`. -/
noncomputable def cs6StdMatrix (h : Fin 12 → ℝ) (θ : ℝ) (row : Fin 3) (col : Fin 4) : ℝ :=
  let sched := cs6ScheduledTimes h 0
  let Δ_next := sched col.succ (cs6NextStation row).succ -
    sched col.succ (cs6NextStation row).castSucc
  let Δ_curr := sched col.castSucc (cs6CurrStation row).succ -
    sched col.castSucc (cs6CurrStation row).castSucc
  θ * √(Δ_next + Δ_curr)

/-- Definitional expansion of `cs6StdMatrix`. -/
theorem cs6StdMatrix_def (h : Fin 12 → ℝ) (θ : ℝ) (row : Fin 3) (col : Fin 4) :
    cs6StdMatrix h θ row col =
      θ * √((cs6ScheduledTimes h 0 col.succ (cs6NextStation row).succ -
          cs6ScheduledTimes h 0 col.succ (cs6NextStation row).castSucc) +
        (cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).succ -
          cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).castSucc)) := by rfl

/-- Telescoping cumulative distribution formula `cs6RowCDF s row x` for `row : Fin 3`. -/
noncomputable def cs6RowCDF (s : Fin 3 → Fin 4 → ℝ) (row : Fin 3) (x : ℝ) : ℝ :=
  let Φ : Fin 4 → ℝ := fun k ↦ stdNormalCDF ((x - 60) / s row k)
  Φ 0 + Φ 1 * (1 - Φ 0) + Φ 2 * (1 - Φ 1) * (1 - Φ 0) +
    Φ 3 * (1 - Φ 2) * (1 - Φ 1) * (1 - Φ 0)

/-- Definitional expansion of `cs6RowCDF`. -/
theorem cs6RowCDF_def (s : Fin 3 → Fin 4 → ℝ) (row : Fin 3) (x : ℝ) :
    cs6RowCDF s row x =
      stdNormalCDF ((x - 60) / s row 0) +
        stdNormalCDF ((x - 60) / s row 1) * (1 - stdNormalCDF ((x - 60) / s row 0)) +
        stdNormalCDF ((x - 60) / s row 2) * (1 - stdNormalCDF ((x - 60) / s row 1)) *
          (1 - stdNormalCDF ((x - 60) / s row 0)) +
        stdNormalCDF ((x - 60) / s row 3) * (1 - stdNormalCDF ((x - 60) / s row 2)) *
          (1 - stdNormalCDF ((x - 60) / s row 1)) *
          (1 - stdNormalCDF ((x - 60) / s row 0)) := by rfl

/-- Telescoping cumulative distribution formula `cs6TotalCDF s x` for `r = min {r₁, r₂, r₃}`. -/
noncomputable def cs6TotalCDF (s : Fin 3 → Fin 4 → ℝ) (x : ℝ) : ℝ :=
  let F : Fin 3 → ℝ := fun i ↦ cs6RowCDF s i x
  F 0 + F 1 * (1 - F 0) + F 2 * (1 - F 1) * (1 - F 0)

/-- Definitional expansion of `cs6TotalCDF`. -/
theorem cs6TotalCDF_def (s : Fin 3 → Fin 4 → ℝ) (x : ℝ) :
    cs6TotalCDF s x =
      cs6RowCDF s 0 x + cs6RowCDF s 1 x * (1 - cs6RowCDF s 0 x) +
        cs6RowCDF s 2 x * (1 - cs6RowCDF s 1 x) * (1 - cs6RowCDF s 0 x) := by rfl

/-- Algebraic complement identity factoring `cs6RowCDF` as `1 - ∏ k : Fin 4, (1 - Φ k)`. -/
theorem cs6RowCDF_eq_one_sub_prod (s : Fin 3 → Fin 4 → ℝ) (row : Fin 3) (x : ℝ) :
    cs6RowCDF s row x = 1 - ∏ k : Fin 4, (1 - stdNormalCDF ((x - 60) / s row k)) := by
  rw [cs6RowCDF_def, Fin.prod_univ_four]; ring

/-- Algebraic complement identity factoring `cs6TotalCDF` as `1 - ∏ i : Fin 3, (1 - F i)`. -/
theorem cs6TotalCDF_eq_one_sub_prod (s : Fin 3 → Fin 4 → ℝ) (x : ℝ) :
    cs6TotalCDF s x = 1 - ∏ i : Fin 3, (1 - cs6RowCDF s i x) := by
  rw [cs6TotalCDF_def, Fin.prod_univ_three]; ring

/-- **Exact `60`-second scheduled separation**: for every `h : Fin 12 → ℝ`, `T : Fin 4 → ℝ`,
`row : Fin 3`, and `col : Fin 4`, `cs6SepDiffAt (cs6ScheduledTimes h T) row col = 60`. -/
@[simp, grind =] theorem cs6SepDiffAt_cs6ScheduledTimes (h : Fin 12 → ℝ) (T : Fin 4 → ℝ)
    (row : Fin 3) (col : Fin 4) : cs6SepDiffAt (cs6ScheduledTimes h T) row col = 60 := by
  fin_cases row <;> fin_cases col <;> simp [cs6ScheduledTimes] <;> ring

private lemma cs6SectionIncrement_eq_zero_journey (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (i : Fin 5)
    {k : Fin 7} (hk : k.succ ≠ 7) :
    cs6ScheduledTimes h T i k.succ - cs6ScheduledTimes h T i k.castSucc =
      cs6ScheduledTimes h 0 i k.succ - cs6ScheduledTimes h 0 i k.castSucc := by
  fin_cases i <;> fin_cases k <;> simp_all [cs6ScheduledTimes]

private lemma cs6NextStation_succ_ne_last (row : Fin 3) : (cs6NextStation row).succ ≠ 7 := by
  fin_cases row <;> decide

private lemma cs6CurrStation_succ_ne_last (row : Fin 3) : (cs6CurrStation row).succ ≠ 7 := by
  fin_cases row <;> decide

/-- When `0 < θ` and every service in `cs6ScheduledTimes h T` is strictly increasing, every entry
of `cs6StdMatrix h θ` is strictly positive. -/
theorem cs6StdMatrix_pos {h : Fin 12 → ℝ} {T : Fin 4 → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hmono : ∀ i : Fin 5, StrictMono (cs6ScheduledTimes h T i)) (row : Fin 3) (col : Fin 4) :
    0 < cs6StdMatrix h θ row col := by
  rw [cs6StdMatrix_def,
    ← cs6SectionIncrement_eq_zero_journey h T col.succ (cs6NextStation_succ_ne_last row),
    ← cs6SectionIncrement_eq_zero_journey h T col.castSucc (cs6CurrStation_succ_ne_last row)]
  exact mul_pos hθ (Real.sqrt_pos.mpr (add_pos
    (sub_pos.mpr (hmono col.succ Fin.castSucc_lt_succ))
    (sub_pos.mpr (hmono col.castSucc Fin.castSucc_lt_succ))))

private def cs6CoordPair (p : (Fin 3 × Fin 4) × Bool) : Fin 5 × Fin 7 :=
  if p.2 then (p.1.2.castSucc, cs6CurrStation p.1.1) else (p.1.2.succ, cs6NextStation p.1.1)

private lemma injective_cs6CoordPair : Function.Injective cs6CoordPair := by
  rintro ⟨⟨r₁, c₁⟩, b₁⟩ ⟨⟨r₂, c₂⟩, b₂⟩ heq
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    cases b₁ <;> cases b₂ <;> revert heq <;> decide

private lemma iIndepFun_curry_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Countable ι] {κ : ι → Type*} [∀ i, Countable (κ i)]
    {Y : (Σ i : ι, κ i) → Ω → ℝ} (mY : ∀ p, AEMeasurable (Y p) P) (hY : iIndepFun Y P) :
    iIndepFun (fun i ω j ↦ Y ⟨i, j⟩ ω) P := by
  have mTuple : AEMeasurable (fun ω p ↦ Y p ω) P := aemeasurable_pi_iff.mpr mY
  have mRow (i : ι) : AEMeasurable (fun ω j ↦ Y ⟨i, j⟩ ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ mY ⟨i, j⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' mRow]
  let 𝓧 : (i : ι) → κ i → Type := fun _ _ ↦ ℝ
  let e := MeasurableEquiv.piCurry 𝓧
  have hcomp : e ∘ (fun ω p ↦ Y p ω) = fun ω i j ↦ Y ⟨i, j⟩ ω := by ext ω i j; simp [e, Sigma.curry]
  rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable mTuple,
    hY.map_fun_eq_infinitePi_map₀ mTuple,
    Measure.infinitePi_map_piCurry (fun i j ↦ P.map (Y ⟨i, j⟩))]
  congrm Measure.infinitePi fun i ↦ ?_
  exact ((hY.precomp fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2).map_fun_eq_infinitePi_map₀'
    fun j ↦ mY ⟨i, j⟩).symm

/-- Pointwise affine decomposition of `cs6SepDiff` in terms of the two underlying section
innovations `z (col.succ, cs6NextStation row)` and `z (col.castSucc, cs6CurrStation row)`. -/
theorem cs6SepDiff_liftSectionInnovations_eq {Ω : Type*} (h : Fin 12 → ℝ) (T : Fin 4 → ℝ)
    (θ : ℝ) (z : Fin 5 × Fin 7 → Ω → ℝ) (row : Fin 3) (col : Fin 4) (ω : Ω) :
    cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) row col ω =
      60 +
        (θ * √(cs6ScheduledTimes h 0 col.succ (cs6NextStation row).succ -
            cs6ScheduledTimes h 0 col.succ (cs6NextStation row).castSucc) *
          z (col.succ, cs6NextStation row) ω +
        (-θ * √(cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).succ -
            cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).castSucc)) *
          z (col.castSucc, cs6CurrStation row) ω) := by
  have hsched := cs6SepDiffAt_cs6ScheduledTimes h T row col
  simp only [cs6SepDiffAt] at hsched
  simp only [cs6SepDiff, cs6SepDiffAt, cs6ActualTimes_eq_uniform, liftSectionInnovations_succ,
    sqrtIncrements_succ,
    cs6SectionIncrement_eq_zero_journey h T col.succ (cs6NextStation_succ_ne_last row),
    cs6SectionIncrement_eq_zero_journey h T col.castSucc (cs6CurrStation_succ_ne_last row)]
  linarith

/-- **Exact Gaussian law of each separation difference**: under mutually independent standard
normal innovations `z : Fin 5 × Fin 7 → Ω → ℝ`, when every service in `cs6ScheduledTimes h T` is
monotone, each separation variable has law `gaussianReal 60 ((cs6StdMatrix h θ row col) ^ 2)`. -/
theorem hasLaw_cs6SepDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Fin 5 × Fin 7 → Ω → ℝ} (hz_indep : iIndepFun z P)
    (hz_law : ∀ p, HasLaw (z p) (gaussianReal 0 1) P) {h : Fin 12 → ℝ} {T : Fin 4 → ℝ} (θ : ℝ)
    (hmono : ∀ i : Fin 5, Monotone (cs6ScheduledTimes h T i)) (row : Fin 3) (col : Fin 4) :
    HasLaw (cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) row col)
      (gaussianReal 60 (NNReal.mk ((cs6StdMatrix h θ row col) ^ 2) (sq_nonneg _))) P := by
  let p₁ : Fin 5 × Fin 7 := (col.succ, cs6NextStation row)
  let p₂ : Fin 5 × Fin 7 := (col.castSucc, cs6CurrStation row)
  have hp_ne : p₁ ≠ p₂ := fun hp ↦ by
    have := injective_cs6CoordPair (a₁ := ((row, col), false)) (a₂ := ((row, col), true)) hp
    simp at this
  let Δ₁ : ℝ := cs6ScheduledTimes h 0 col.succ (cs6NextStation row).succ -
    cs6ScheduledTimes h 0 col.succ (cs6NextStation row).castSucc
  let Δ₂ : ℝ := cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).succ -
    cs6ScheduledTimes h 0 col.castSucc (cs6CurrStation row).castSucc
  have hΔ₁ : 0 ≤ Δ₁ := by
    dsimp only [Δ₁]
    rw [← cs6SectionIncrement_eq_zero_journey h T col.succ (cs6NextStation_succ_ne_last row)]
    exact sub_nonneg.mpr (hmono col.succ Fin.castSucc_lt_succ.le)
  have hΔ₂ : 0 ≤ Δ₂ := by
    dsimp only [Δ₂]
    rw [← cs6SectionIncrement_eq_zero_journey h T col.castSucc (cs6CurrStation_succ_ne_last row)]
    exact sub_nonneg.mpr (hmono col.castSucc Fin.castSucc_lt_succ.le)
  let a : ℝ := θ * √Δ₁
  let b : ℝ := -θ * √Δ₂
  have ha_law : HasLaw (fun ω ↦ a * z p₁ ω) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a))) P :=
    by simpa using gaussianReal_const_mul (hz_law p₁) a
  have hb_law : HasLaw (fun ω ↦ b * z p₂ ω) (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b))) P :=
    by simpa using gaussianReal_const_mul (hz_law p₂) b
  have hab_indep : IndepFun (fun ω ↦ a * z p₁ ω) (fun ω ↦ b * z p₂ ω) P :=
    (hz_indep.indepFun hp_ne).comp (measurable_const_mul a) (measurable_const_mul b)
  have hsum_map := gaussianReal_add_gaussianReal_of_indepFun hab_indep ha_law hb_law
  rw [zero_add] at hsum_map
  have hshift := gaussianReal_const_add ⟨ha_law.aemeasurable.add hb_law.aemeasurable, hsum_map⟩ 60
  have hvar_eq : NNReal.mk (a ^ 2) (sq_nonneg a) + NNReal.mk (b ^ 2) (sq_nonneg b) =
      NNReal.mk ((cs6StdMatrix h θ row col) ^ 2) (sq_nonneg _) := by
    apply NNReal.eq; simp only [NNReal.coe_add, NNReal.coe_mk, a, b, cs6StdMatrix_def, Δ₁, Δ₂]
    calc
      (θ * √Δ₁) ^ 2 + (-θ * √Δ₂) ^ 2 = θ ^ 2 * ((√Δ₁) ^ 2 + (√Δ₂) ^ 2) := by ring
      _ = θ ^ 2 * (Δ₁ + Δ₂) := by rw [Real.sq_sqrt hΔ₁, Real.sq_sqrt hΔ₂]
      _ = θ ^ 2 * (√(Δ₁ + Δ₂)) ^ 2 := by rw [Real.sq_sqrt (add_nonneg hΔ₁ hΔ₂)]
      _ = (θ * √(Δ₁ + Δ₂)) ^ 2 := by ring
  have hfun : (fun ω ↦ 60 + ((fun ω ↦ a * z p₁ ω) + fun ω ↦ b * z p₂ ω) ω) =
      cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) row col := funext fun ω ↦ by
    dsimp only [Pi.add_apply]; exact (cs6SepDiff_liftSectionInnovations_eq h T θ z row col ω).symm
  simpa only [hfun, zero_add, hvar_eq] using hshift

/-- **Mutual independence of all twelve separation differences**. -/
theorem iIndepFun_cs6SepDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Fin 5 × Fin 7 → Ω → ℝ} (hz_indep : iIndepFun z P)
    (hz_meas : ∀ p, AEMeasurable (z p) P) (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ) :
    iIndepFun
      (fun p : Fin 3 × Fin 4 ↦
        cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) p.1 p.2) P := by
  let eSigma : (Σ _ : Fin 3 × Fin 4, Bool) → Fin 5 × Fin 7 := fun q ↦ cs6CoordPair (q.1, q.2)
  have heSigma_inj : Function.Injective eSigma := by
    rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ heq; cases injective_cs6CoordPair heq; rfl
  let Y : (Σ _ : Fin 3 × Fin 4, Bool) → Ω → ℝ := fun q ↦ z (eSigma q)
  have hPairs : iIndepFun (fun (p : Fin 3 × Fin 4) ω (b : Bool) ↦ Y ⟨p, b⟩ ω) P :=
    iIndepFun_curry_of_aemeasurable (fun q ↦ hz_meas (eSigma q)) (hz_indep.precomp heSigma_inj)
  let g : Fin 3 × Fin 4 → (Bool → ℝ) → ℝ := fun p u ↦
    60 +
      (θ * √(cs6ScheduledTimes h 0 p.2.succ (cs6NextStation p.1).succ -
          cs6ScheduledTimes h 0 p.2.succ (cs6NextStation p.1).castSucc) * u false +
      (-θ * √(cs6ScheduledTimes h 0 p.2.castSucc (cs6CurrStation p.1).succ -
          cs6ScheduledTimes h 0 p.2.castSucc (cs6CurrStation p.1).castSucc)) * u true)
  have hg_meas : ∀ p : Fin 3 × Fin 4, Measurable (g p) := fun _ ↦ by
    have hf : Measurable (fun u : Bool → ℝ ↦ u false) := measurable_pi_apply false
    have ht : Measurable (fun u : Bool → ℝ ↦ u true) := measurable_pi_apply true
    fun_prop
  exact (hPairs.comp g hg_meas).congr fun p ↦ Filter.Eventually.of_forall fun ω ↦
    (cs6SepDiff_liftSectionInnovations_eq h T θ z p.1 p.2 ω).symm

/-- Mutual independence of the four separation differences within a fixed `row : Fin 3`. -/
theorem iIndepFun_cs6SepDiff_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Fin 5 × Fin 7 → Ω → ℝ} (hz_indep : iIndepFun z P)
    (hz_meas : ∀ p, AEMeasurable (z p) P) (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (θ : ℝ) (row : Fin 3) :
    iIndepFun (fun col : Fin 4 ↦
      cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) row col) P :=
  (iIndepFun_cs6SepDiff hz_indep hz_meas h T θ).precomp (g := fun col : Fin 4 ↦ (row, col))
    fun _ _ hrc ↦ (Prod.mk.inj hrc).2

/-- **Exact cumulative distribution of each row minimum `cs6RowMin`**. -/
theorem probReal_cs6RowMin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Fin 5 × Fin 7 → Ω → ℝ} (hz_indep : iIndepFun z P)
    (hz_law : ∀ p, HasLaw (z p) (gaussianReal 0 1) P) {h : Fin 12 → ℝ} {T : Fin 4 → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hmono : ∀ i : Fin 5, StrictMono (cs6ScheduledTimes h T i)) (row : Fin 3) (x : ℝ) :
    P.real {ω | cs6RowMin (cs6ActualTimes h T θ (liftSectionInnovations z)) row ω ≤ x} =
      cs6RowCDF (cs6StdMatrix h θ) row x := by
  rw [cs6RowCDF_eq_one_sub_prod]
  exact probReal_inf'_le_of_iIndepFun_gaussianReal
    (iIndepFun_cs6SepDiff_row hz_indep (fun p ↦ (hz_law p).aemeasurable) h T θ row)
    (fun col ↦ cs6StdMatrix_pos hθ hmono row col)
    (fun col ↦ hasLaw_cs6SepDiff hz_indep hz_law θ (fun i ↦ (hmono i).monotone) row col)
    Finset.univ_nonempty x

/-- **Exact cumulative distribution of the overall minimum separation `cs6TotalMin`**. -/
theorem probReal_cs6TotalMin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Fin 5 × Fin 7 → Ω → ℝ} (hz_indep : iIndepFun z P)
    (hz_law : ∀ p, HasLaw (z p) (gaussianReal 0 1) P) {h : Fin 12 → ℝ} {T : Fin 4 → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hmono : ∀ i : Fin 5, StrictMono (cs6ScheduledTimes h T i)) (x : ℝ) :
    P.real {ω | cs6TotalMin (cs6ActualTimes h T θ (liftSectionInnovations z)) ω ≤ x} =
      cs6TotalCDF (cs6StdMatrix h θ) x := by
  have hset : {ω | cs6TotalMin (cs6ActualTimes h T θ (liftSectionInnovations z)) ω ≤ x} =
      {ω | Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin 3 × Fin 4 ↦
          cs6SepDiff (cs6ActualTimes h T θ (liftSectionInnovations z)) p.1 p.2 ω) ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [cs6TotalMin_eq_inf'_prod]
  rw [hset, probReal_inf'_le_of_iIndepFun_gaussianReal
      (iIndepFun_cs6SepDiff hz_indep (fun p ↦ (hz_law p).aemeasurable) h T θ)
      (fun p ↦ cs6StdMatrix_pos hθ hmono p.1 p.2)
      (fun p ↦ hasLaw_cs6SepDiff hz_indep hz_law θ (fun i ↦ (hmono i).monotone) p.1 p.2)
      Finset.univ_nonempty x,
    cs6TotalCDF_eq_one_sub_prod, Fintype.prod_prod_type]
  congr 1; refine Finset.prod_congr rfl fun row _ ↦ ?_
  rw [cs6RowCDF_eq_one_sub_prod]; ring

/-- Optimal intermediate departure-time parameter vector `cs4ParamH : Fin 12 → ℝ`. -/
def cs4ParamH : Fin 12 → ℝ :=
  ![505, 841, 1412, 1664, 2107, 2970, 2258, 2580, 3858, 3213, 3458, 4703]

/-- Prescribed overall journey-time vector `cs4JourneyTimes : Fin 4 → ℝ`. -/
def cs4JourneyTimes : Fin 4 → ℝ := ![3180, 3240, 3060, 3120]

/-- All five train schedules in `cs6ScheduledTimes cs4ParamH cs4JourneyTimes` are strictly
increasing across the eight stations. -/
theorem strictMono_cs6ScheduledTimes_cs4 :
    ∀ i : Fin 5, StrictMono (cs6ScheduledTimes cs4ParamH cs4JourneyTimes i) := by
  intro i a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [cs6ScheduledTimes, cs4ParamH, cs4JourneyTimes] <;> norm_num

/-- Realized departure-time table `cs6Trial1Times` with minimum separation `34` seconds. -/
def cs6Trial1Times : Fin 5 → Fin 8 → ℝ
  | 0 => ![0, 500, 831, 1416, 1665, 2110, 2955, 3175]
  | 1 => ![900, 1501, 1721, 2255, 2589, 3023, 3860, 4148]
  | 2 => ![1800, 2318, 2648, 3231, 3453, 3907, 4717, 4841]
  | 3 => ![2700, 3265, 3522, 4051, 4382, 4777, 5645, 5826]
  | 4 => ![3600, 4089, 4449, 5023, 5277, 5692, 6583, 6780]

/-- Every separation condition holds on `cs6Trial1Times` with headway at least `34` seconds. -/
theorem cs6Trial1Times_all_ge_34 (row : Fin 3) (col : Fin 4) :
    34 ≤ cs6SepDiffAt cs6Trial1Times row col := by
  fin_cases row <;> fin_cases col <;> simp [cs6Trial1Times] <;> norm_num

/-- All twelve separation differences on `cs6Trial1Times` are nonnegative. -/
theorem cs6Trial1Times_safe_separation (row : Fin 3) (col : Fin 4) :
    0 ≤ cs6SepDiffAt cs6Trial1Times row col :=
  le_trans (by norm_num) (cs6Trial1Times_all_ge_34 row col)

/-- On `cs6Trial1Times`, `cs6TotalMinAt cs6Trial1Times = 34`, attained at `(row = 0, col = 2)`. -/
theorem cs6TotalMinAt_cs6Trial1Times :
    cs6SepDiffAt cs6Trial1Times 0 2 = 34 ∧ cs6TotalMinAt cs6Trial1Times = 34 := by
  have h02 : cs6SepDiffAt cs6Trial1Times 0 2 = 34 := by simp [cs6Trial1Times]; norm_num
  refine ⟨h02, le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ 0)).trans
      ((Finset.inf'_le _ (Finset.mem_univ 2)).trans_eq h02)) ?_⟩
  simp only [cs6TotalMinAt, cs6RowMinAt, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]
  exact cs6Trial1Times_all_ge_34

/-- Realized departure-time table `cs6Trial107Times` exhibiting a safe-separation violation. -/
def cs6Trial107Times : Fin 5 → Fin 8 → ℝ
  | 0 => ![0, 487, 844, 1408, 1666, 2103, 3034, 3182]
  | 1 => ![900, 1472, 1716, 2260, 2587, 3025, 3872, 4149]
  | 2 => ![1800, 2347, 2636, 3205, 3443, 3923, 4697, 4861]
  | 3 => ![2700, 3266, 3511, 4034, 4390, 4753, 5652, 5818]
  | 4 => ![3600, 4106, 4454, 5012, 5265, 5688, 6548, 6772]

/-- `cs6Trial107Times` violates safe separation at `(row = 2, col = 0)` with `-9 < 0`. -/
theorem cs6SepDiffAt_cs6Trial107Times_violation :
    cs6SepDiffAt cs6Trial107Times 2 0 = -9 ∧
      cs6TotalMinAt cs6Trial107Times = -9 ∧ cs6TotalMinAt cs6Trial107Times < 0 := by
  have h20 : cs6SepDiffAt cs6Trial107Times 2 0 = -9 := by simp [cs6Trial107Times]; norm_num
  have hall : ∀ (row : Fin 3) (col : Fin 4), -9 ≤ cs6SepDiffAt cs6Trial107Times row col := by
    intro row col; fin_cases row <;> fin_cases col <;> simp [cs6Trial107Times] <;> norm_num
  have hmin : cs6TotalMinAt cs6Trial107Times = -9 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 2)).trans
      ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq h20))
      (by simp only [cs6TotalMinAt, cs6RowMinAt, Finset.le_inf'_iff, Finset.mem_univ,
        forall_true_left]; exact hall)
  exact ⟨h20, hmin, by linarith⟩

end MultiServiceSchedule

/-! ### Donsker's invariance principle, rational-time CLT, and uniform step-path proximity -/

section DonskerAndStepWalk

/-- Discrete-step normalized partial-sum walk `S_n(t, ω) = (1 / √n) * ∑_{k < ⌊n * t⌋₊} ξ_k(ω)`. -/
noncomputable def stepWalk {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (1 / √(n : ℝ)) * ∑ k ∈ Finset.range ⌊(n : ℝ) * t⌋₊, ξ k ω

/-- Definitional expansion of `stepWalk`. -/
theorem stepWalk_def {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    stepWalk n ξ t ω = (1 / √(n : ℝ)) * ∑ k ∈ Finset.range ⌊(n : ℝ) * t⌋₊, ξ k ω := by rfl

/-- Piecewise-linear normalized random walk `X_n(t, ω)` interpolating `stepWalk`. -/
noncomputable def piecewiseWalk {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (1 / √(n : ℝ)) * ∑ k ∈ Finset.range ⌊(n : ℝ) * t⌋₊, ξ k ω +
    ((n : ℝ) * t - (⌊(n : ℝ) * t⌋₊ : ℝ)) * (1 / √(n : ℝ)) * ξ ⌊(n : ℝ) * t⌋₊ ω

/-- Definitional expansion of `piecewiseWalk`. -/
theorem piecewiseWalk_def {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    piecewiseWalk n ξ t ω =
      (1 / √(n : ℝ)) * ∑ k ∈ Finset.range ⌊(n : ℝ) * t⌋₊, ξ k ω +
        ((n : ℝ) * t - (⌊(n : ℝ) * t⌋₊ : ℝ)) * (1 / √(n : ℝ)) * ξ ⌊(n : ℝ) * t⌋₊ ω := by rfl

/-- Pointwise fractional-step difference between `piecewiseWalk` and `stepWalk`. -/
theorem piecewiseWalk_sub_stepWalk {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    piecewiseWalk n ξ t ω - stepWalk n ξ t ω =
      ((n : ℝ) * t - (⌊(n : ℝ) * t⌋₊ : ℝ)) * (1 / √(n : ℝ)) * ξ ⌊(n : ℝ) * t⌋₊ ω := by
  simp only [piecewiseWalk, stepWalk]; ring

/-- At `t = 0`, `stepWalk` vanishes identically. -/
@[simp, grind =] theorem stepWalk_zero {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    stepWalk n ξ 0 ω = 0 := by simp [stepWalk]

/-- At `t = 0`, `piecewiseWalk` vanishes identically. -/
@[simp, grind =] theorem piecewiseWalk_zero {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    piecewiseWalk n ξ 0 ω = 0 := by simp [piecewiseWalk]

/-- At `t = 1`, `piecewiseWalk n ξ 1 ω` equals `(1 / √n) * ∑_{k < n} ξ_k(ω)`. -/
@[simp, grind =] theorem piecewiseWalk_one {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    piecewiseWalk n ξ 1 ω = (1 / √(n : ℝ)) * ∑ k ∈ Finset.range n, ξ k ω := by simp [piecewiseWalk]

/-- At `t = 1`, `stepWalk n ξ 1 ω` equals `(1 / √n) * ∑_{k < n} ξ_k(ω)`. -/
@[simp, grind =] theorem stepWalk_one {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    stepWalk n ξ 1 ω = (1 / √(n : ℝ)) * ∑ k ∈ Finset.range n, ξ k ω := by simp [stepWalk]

/-- **Exact bridge to `ProbabilityTheory.donskerWalk`**: for every `n : ℕ` and `t : unitInterval`,
`piecewiseWalk n ξ (t : ℝ) ω = donskerWalk n ξ ω t`. -/
@[simp, grind =] theorem piecewiseWalk_eq_donskerWalk {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (t : unitInterval) (ω : Ω) : piecewiseWalk n ξ (t : ℝ) ω = donskerWalk n ξ ω t := by
  rw [piecewiseWalk, donskerWalk_apply, brokenLine_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Sample-path continuity of `piecewiseWalk n ξ · ω` on `[0, 1]` for every `n : ℕ` and `ω : Ω`. -/
theorem continuousOn_piecewiseWalk_Icc {Ω : Type*} (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    ContinuousOn (fun t : ℝ ↦ piecewiseWalk n ξ t ω) (Set.Icc 0 1) := by
  have hcont : Continuous (fun t : ℝ ↦ donskerWalk n ξ ω (Set.projIcc 0 1 zero_le_one t)) :=
    (donskerWalk n ξ ω).continuous.comp continuous_projIcc
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  dsimp only; rw [← piecewiseWalk_eq_donskerWalk, Set.projIcc_of_mem zero_le_one ht]

/-- **Central Limit Theorem for `piecewiseWalk` at `t = 1`**. -/
theorem tendstoInDistribution_piecewiseWalk_one {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (h0 : P[ξ 0] = 0) (h1 : P[ξ 0 ^ 2] = 1)
    (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) :
    TendstoInDistribution (fun n ω ↦ piecewiseWalk n ξ 1 ω) atTop Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ h0 h1 hindep hident
  have hfun : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω) =
      fun n ω ↦ piecewiseWalk n ξ 1 ω := by ext n ω; rw [piecewiseWalk_one, one_div]
  rwa [hfun] at hclt

/-- Exact node evaluation of `piecewiseWalk (n * q) ξ (p / q) ω` at rational `p / q` (`0 < q`). -/
theorem piecewiseWalk_mul_div {Ω : Type*} (n p : ℕ) {q : ℕ} (hq : 0 < q) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    piecewiseWalk (n * q) ξ ((p : ℝ) / q) ω =
      (1 / √((n * q : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n * p), ξ k ω := by
  have hprod : ((n * q : ℕ) : ℝ) * ((p : ℝ) / q) = ((n * p : ℕ) : ℝ) := by
    push_cast; field_simp [(Nat.cast_pos.mpr hq).ne']
  rw [piecewiseWalk, hprod, Nat.floor_natCast, sub_self, zero_mul, zero_mul, add_zero]

/-- **Central Limit Theorem for `piecewiseWalk` at rational `t = p / q` (`0 < q`)**. -/
theorem tendstoInDistribution_piecewiseWalk_rat {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (h0 : P[ξ 0] = 0) (h1 : P[ξ 0 ^ 2] = 1)
    (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (p : ℕ) {q : ℕ} (hq : 0 < q) :
    TendstoInDistribution (fun n ω ↦ piecewiseWalk (n * q) ξ ((p : ℝ) / q) ω) atTop
      (fun ω ↦ √((p : ℝ) / q) * Z ω) (fun _ ↦ P) P' := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hfun_lhs : (fun n ω ↦ piecewiseWalk (n * q) ξ (((0 : ℕ) : ℝ) / q) ω) =
        fun _ _ ↦ (0 : ℝ) := by
      ext n ω
      rw [piecewiseWalk_mul_div n 0 hq, mul_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    have hfun_rhs : (fun ω ↦ √(((0 : ℕ) : ℝ) / q) * Z ω) = fun _ ↦ (0 : ℝ) := by ext ω; simp
    rw [hfun_lhs, hfun_rhs]
    exact ⟨fun _ ↦ aemeasurable_const, aemeasurable_const,
      tendsto_const_nhds.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective (by simp)⟩
  · have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ h0 h1 hindep hident
    have hsubseq : Tendsto (fun n : ℕ ↦ n * p) atTop atTop :=
      StrictMono.tendsto_atTop fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab hp
    have hclt_sub : TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√((n * p : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n * p), ξ k ω)
        atTop Z (fun _ ↦ P) P' :=
      ⟨fun n ↦ hclt.forall_aemeasurable (n * p), hclt.aemeasurable_limit,
        hclt.tendsto.comp hsubseq⟩
    have hscaled := hclt_sub.continuous_comp (g := fun u : ℝ ↦ √((p : ℝ) / q) * u) (by fun_prop)
    have hfun : (fun (n : ℕ) ω ↦
        √((p : ℝ) / q) * ((√((n * p : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n * p), ξ k ω)) =
        fun n ω ↦ piecewiseWalk (n * q) ξ ((p : ℝ) / q) ω := by
      ext n ω; rw [piecewiseWalk_mul_div n p hq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hcoef : √((p : ℝ) / q) * (√((n * p : ℕ) : ℝ))⁻¹ = 1 / √((n * q : ℕ) : ℝ) := by
          push_cast
          rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
          field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne',
            (Real.sqrt_pos.mpr hn_pos).ne']
        rw [← mul_assoc, hcoef]
    simpa only [Function.comp_def, hfun] using hscaled

/-- For `Z ~ gaussianReal 0 1` and `p, q : ℕ` with `0 < q`, `fun ω ↦ √(p / q) * Z ω` has law
`gaussianReal 0 (p / q)`. -/
theorem hasLaw_sqrt_rat_mul {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (p : ℕ) {q : ℕ} (hq : 0 < q) :
    HasLaw (fun ω ↦ √((p : ℝ) / q) * Z ω)
      (gaussianReal 0 (NNReal.mk ((p : ℝ) / q) (div_nonneg p.cast_nonneg q.cast_nonneg))) P' := by
  have hq_nonneg : (0 : ℝ) ≤ q := (Nat.cast_pos.mpr hq).le
  have hpq_nonneg : 0 ≤ (p : ℝ) / q := div_nonneg p.cast_nonneg hq_nonneg
  have hmul := gaussianReal_const_mul hZ (√((p : ℝ) / q))
  have hvar : NNReal.mk ((√((p : ℝ) / q)) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) =
      NNReal.mk ((p : ℝ) / q) (div_nonneg p.cast_nonneg q.cast_nonneg) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_one, mul_one,
      Real.sq_sqrt hpq_nonneg]
  simpa only [mul_zero, hvar] using hmul

private lemma memLp_two_and_variance_eq_one_of_unit_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h0 : P[X] = 0) (h1 : P[X ^ 2] = 1) : MemLp X 2 P ∧ Var[X; P] = 1 := by
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) P := by
    by_contra hni; exact one_ne_zero (h1.symm.trans (integral_undef hni))
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hint_sq, ?_⟩
  rw [variance_eq_integral hX]; simpa only [Pi.pow_apply, h0, sub_zero] using h1

/-- **Donsker's functional invariance principle in path space**: under centered unit-second-moment
i.i.d. innovations `ξ`, the laws of `donskerWalk n ξ` converge weakly to `stdWienerMeasure`. -/
theorem tendsto_donskerWalk_stdWienerMeasure_of_unit_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h0 : P[ξ 0] = 0) (h1 : P[ξ 0 ^ 2] = 1) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun n : ℕ ↦ ⟨P.map (donskerWalk n ξ), inferInstance⟩) atTop (𝓝 stdWienerMeasure) := by
  obtain ⟨hL2, hvar⟩ :=
    memLp_two_and_variance_eq_one_of_unit_sq (hident 0).aemeasurable_fst h0 h1
  exact tendsto_donskerWalk_wienerMeasure hindep hident hL2 h0 (v := 1) (by simpa using hvar)

/-- **Scaled all-real-time marginal convergence**: for every `θ : ℝ` and `t : unitInterval`, the
laws of `fun ω ↦ θ * piecewiseWalk n ξ (t : ℝ) ω` converge weakly to `gaussianReal 0 (θ ^ 2 * t)`.
-/
theorem tendsto_map_mul_piecewiseWalk_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h0 : P[ξ 0] = 0) (h1 : P[ξ 0 ^ 2] = 1) (θ : ℝ) (t : unitInterval) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ θ * piecewiseWalk n ξ (t : ℝ) ω), inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0
            (NNReal.mk (θ ^ 2 * (t : ℝ)) (mul_nonneg (sq_nonneg θ) (Set.mem_Icc.mp t.2).1)),
          inferInstance⟩) := by
  have hwalk := tendsto_donskerWalk_stdWienerMeasure_of_unit_sq hindep hident h0 h1
  let ev : C(unitInterval, ℝ) → ℝ := fun γ ↦ θ * γ t
  have hev_cont : Continuous ev := continuous_const.mul (continuous_eval_const t)
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hwalk hev_cont
  have htarget : stdWienerMeasure.map ev =
      ⟨gaussianReal 0
        (NNReal.mk (θ ^ 2 * (t : ℝ)) (mul_nonneg (sq_nonneg θ) (Set.mem_Icc.mp t.2).1)),
        inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change (stdWienerMeasure : Measure C(unitInterval, ℝ)).map ((θ * ·) ∘ fun γ ↦ γ t) = _
    refine (Measure.map_map (measurable_const_mul θ)
      (continuous_eval_const t).measurable).symm.trans
      ((congrArg (Measure.map (θ * ·)) (map_eval_wienerMeasure 1 t)).trans
        ((gaussianReal_map_const_mul θ).trans ?_))
    congr 1; · ring
    · apply NNReal.eq; change θ ^ 2 * (1 * (t : ℝ)) = θ ^ 2 * (t : ℝ); ring
  rw [htarget] at hpush
  refine hpush.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hW_ae : AEMeasurable (donskerWalk n ξ) P :=
    aemeasurable_donskerWalk fun j ↦ (hident j).aemeasurable_fst
  change (P.map (donskerWalk n ξ)).map ev = P.map (fun ω ↦ θ * piecewiseWalk n ξ (t : ℝ) ω)
  rw [AEMeasurable.map_map_of_aemeasurable hev_cont.measurable.aemeasurable hW_ae]
  congr 1 with ω; simp [ev]

/-- Pointwise bound on `|piecewiseWalk n ξ t ω - stepWalk n ξ t ω|` for `1 ≤ n`. -/
theorem abs_piecewiseWalk_sub_stepWalk_le {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → Ω → ℝ)
    (t : unitInterval) (ω : Ω) :
    |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω| ≤
      (1 / √(n : ℝ)) *
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
          (fun k ↦ |ξ k ω|) := by
  rw [piecewiseWalk_sub_stepWalk]
  have htIcc := Set.mem_Icc.mp t.2
  rcases eq_or_lt_of_le htIcc.2 with ht1 | ht_lt
  · rw [ht1, mul_one, Nat.floor_natCast, sub_self, zero_mul, zero_mul, abs_zero]
    have := le_trans (abs_nonneg (ξ 0 ω))
      (Finset.le_sup' (fun k ↦ |ξ k ω|) (Finset.mem_range.mpr hn))
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnt_nonneg : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg hn_pos.le htIcc.1
    have hk_lt : ⌊(n : ℝ) * (t : ℝ)⌋₊ < n :=
      (Nat.floor_lt hnt_nonneg).mpr (by simpa using mul_lt_mul_of_pos_left ht_lt hn_pos)
    have hfrac_nonneg : 0 ≤ (n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le hnt_nonneg)
    have hfrac_le_one : (n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ 1 := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
    rw [abs_mul, abs_mul, abs_of_nonneg hfrac_nonneg, abs_of_nonneg (by positivity)]
    calc
      ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) * (1 / √(n : ℝ)) *
          |ξ ⌊(n : ℝ) * (t : ℝ)⌋₊ ω|
          ≤ 1 * (1 / √(n : ℝ)) *
              (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
                (fun k ↦ |ξ k ω|) := by
            gcongr; exact Finset.le_sup' (fun k ↦ |ξ k ω|) (Finset.mem_range.mpr hk_lt)
      _ = _ := by ring

/-- For `1 ≤ n`, `t ↦ |piecewiseWalk n ξ t ω - stepWalk n ξ t ω|` on `unitInterval` is bounded
above. -/
theorem bddAbove_abs_piecewiseWalk_sub_stepWalk {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → Ω → ℝ)
    (ω : Ω) :
    BddAbove (Set.range fun t : unitInterval ↦
      |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω|) :=
  ⟨(1 / √(n : ℝ)) *
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) (fun k ↦ |ξ k ω|),
    by rintro _ ⟨t, rfl⟩; exact abs_piecewiseWalk_sub_stepWalk_le hn ξ t ω⟩

/-- Uniform supremum bound on `unitInterval` between `piecewiseWalk` and `stepWalk` for `1 ≤ n`. -/
theorem iSup_abs_piecewiseWalk_sub_stepWalk_le {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → Ω → ℝ)
    (ω : Ω) :
    (⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω|) ≤
      (1 / √(n : ℝ)) *
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
          (fun k ↦ |ξ k ω|) :=
  ciSup_le fun t ↦ abs_piecewiseWalk_sub_stepWalk_le hn ξ t ω

/-- Nonnegativity of `⨆ t : unitInterval, |piecewiseWalk n ξ t ω - stepWalk n ξ t ω|` for `1 ≤ n`.
-/
theorem iSup_abs_piecewiseWalk_sub_stepWalk_nonneg {Ω : Type*} {n : ℕ} (hn : 1 ≤ n)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    0 ≤ ⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω| :=
  le_ciSup_of_le (bddAbove_abs_piecewiseWalk_sub_stepWalk hn ξ ω) (0 : unitInterval) (abs_nonneg _)

/-- **Exact uniform supremum identity**: for `1 ≤ n`, the supremum over `t : unitInterval` of
`|piecewiseWalk n ξ t ω - stepWalk n ξ t ω|` equals `(1 / √n) * max_{k < n} |ξ k ω|`. -/
theorem iSup_abs_piecewiseWalk_sub_stepWalk_eq {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → Ω → ℝ)
    (ω : Ω) :
    (⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω|) =
      (1 / √(n : ℝ)) *
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
          (fun k ↦ |ξ k ω|) := by
  refine le_antisymm (iSup_abs_piecewiseWalk_sub_stepWalk_le hn ξ ω) ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) (fun k ↦ |ξ k ω|)
  rw [hk₀_eq]
  have hk₀_le : (k₀ : ℝ) + 1 ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk₀_mem)
  set c : ℝ := (1 / √(n : ℝ)) * |ξ k₀ ω|
  rcases eq_or_lt_of_le (by positivity : 0 ≤ c) with hc0 | hc_pos
  · rw [← hc0]; exact iSup_abs_piecewiseWalk_sub_stepWalk_nonneg hn ξ ω
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let α : ℝ := max (1 / 2) (1 - ε / (2 * c))
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hα_lt_one : α < 1 :=
      max_lt (by norm_num) (sub_lt_self 1 (div_pos hε (mul_pos zero_lt_two hc_pos)))
    let t₀ : unitInterval :=
      ⟨((k₀ : ℝ) + α) / n, Set.mem_Icc.mpr ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩⟩
    have hnt₀ : (n : ℝ) * (t₀ : ℝ) = (k₀ : ℝ) + α := mul_div_cancel₀ _ hn_pos.ne'
    have hfloor : ⌊(n : ℝ) * (t₀ : ℝ)⌋₊ = k₀ := by
      rw [hnt₀]; exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
    have heval : |piecewiseWalk n ξ (t₀ : ℝ) ω - stepWalk n ξ (t₀ : ℝ) ω| = α * c := by
      rw [piecewiseWalk_sub_stepWalk, hfloor, hnt₀, add_sub_cancel_left, abs_mul, abs_mul,
        abs_of_nonneg hα_pos.le, abs_of_nonneg (by positivity)]; ring
    have hle_sup := heval ▸ le_ciSup (bddAbove_abs_piecewiseWalk_sub_stepWalk hn ξ ω) t₀
    have h1_sub_α : 1 - α ≤ ε / (2 * c) := by linarith [le_max_right (1 / 2) (1 - ε / (2 * c))]
    have hdiff : c - α * c ≤ ε := by
      calc
        c - α * c = (1 - α) * c := by ring
        _ ≤ (ε / (2 * c)) * c := mul_le_mul_of_nonneg_right h1_sub_α hc_pos.le
        _ = ε / 2 := by field_simp [hc_pos.ne']
        _ ≤ ε := by linarith
    linarith

private lemma tsum_measure_ge_add_one_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) :
    (∑' k : ℕ, P {ω | ((k : ℝ) + 1) ≤ Y ω}) ≠ ⊤ := by
  let Y' : Ω → ℝ := fun ω ↦ max 0 (hY_int.aemeasurable.mk Y ω)
  have hY'_meas : Measurable Y' := measurable_const.max hY_int.aemeasurable.measurable_mk
  have hY'_ae : Y =ᵐ[P] Y' := by
    filter_upwards [hY_int.aemeasurable.ae_eq_mk] with ω hω
    simp [Y', ← hω, max_eq_right (hY_nonneg ω)]
  have hmeas_set (k : ℕ) : MeasurableSet {ω | ((k : ℝ) + 1) ≤ Y' ω} :=
    measurableSet_le measurable_const hY'_meas
  have hcongr_k (k : ℕ) : P {ω | ((k : ℝ) + 1) ≤ Y ω} = P {ω | ((k : ℝ) + 1) ≤ Y' ω} := by
    refine measure_congr ?_; filter_upwards [hY'_ae] with ω hω; simp [hω]
  simp_rw [hcongr_k]
  have hbound_N (N : ℕ) :
      (∑ k ∈ Finset.range N, P {ω | ((k : ℝ) + 1) ≤ Y' ω}) ≤
        ∫⁻ ω, ENNReal.ofReal (Y' ω) ∂P := by
    have hsum_eq : (∑ k ∈ Finset.range N, P {ω | ((k : ℝ) + 1) ≤ Y' ω}) =
        ∫⁻ ω, (∑ k ∈ Finset.range N,
          ({ω' | ((k : ℝ) + 1) ≤ Y' ω'}.indicator (1 : Ω → ℝ≥0∞)) ω) ∂P := by
      rw [lintegral_finsetSum _ fun k _ ↦ measurable_one.indicator (hmeas_set k)]
      exact Finset.sum_congr rfl fun k _ ↦ (lintegral_indicator_one (hmeas_set k)).symm
    rw [hsum_eq]; refine lintegral_mono fun ω ↦ ?_
    classical
    let pred : ℕ → Prop := fun k ↦ ((k : ℝ) + 1) ≤ Y' ω
    have hsub : (Finset.range N).filter pred ⊆ Finset.range ⌊Y' ω⌋₊ := fun k hk ↦
      Finset.mem_range.mpr
        (Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact (Finset.mem_filter.mp hk).2)))
    have hind : (∑ k ∈ Finset.range N,
        ({ω' | ((k : ℝ) + 1) ≤ Y' ω'}.indicator (1 : Ω → ℝ≥0∞)) ω) =
        ∑ _k ∈ (Finset.range N).filter pred, (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : pred k <;> simp [pred, Set.indicator, hk]
    rw [hind]
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_one, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (le_max_left 0 _))
  have htsum_le : (∑' k : ℕ, P {ω | ((k : ℝ) + 1) ≤ Y' ω}) ≤
      ∫⁻ ω, ENNReal.ofReal (Y' ω) ∂P := ENNReal.tsum_eq_iSup_nat ▸ iSup_le hbound_N
  have hlint_eq : (∫⁻ ω, ENNReal.ofReal (Y' ω) ∂P) = ∫⁻ ω, ‖Y ω‖ₑ ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hY'_ae] with ω hω; rw [← hω, Real.eNorm_eq_ofReal (hY_nonneg ω)]
  exact ne_top_of_le_ne_top (by rw [hlint_eq]; exact hY_int.hasFiniteIntegral.ne) htsum_le

private lemma tendsto_inv_sqrt_mul_sup'_of_small_o {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsmall : ∀ m : ℕ, ∀ᶠ k in atTop, a k < (1 / ((m : ℝ) + 1)) * √((k : ℝ) + 1)) :
    Tendsto
      (fun n : ℕ ↦
        if h : 1 ≤ n then
          (1 / √(n : ℝ)) * (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) a
        else 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have h1_m_lt : 1 / ((m : ℝ) + 1) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hm]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsmall m)
  let K : ℕ := max 1 K₀
  have hK_pos : 1 ≤ K := le_max_left 1 K₀
  let C : ℝ := (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega)) a
  have hC_nonneg : 0 ≤ C := le_trans (ha 0) (Finset.le_sup' a (Finset.mem_range.mpr hK_pos))
  have htend_C : Tendsto (fun n : ℕ ↦ (1 / √(n : ℝ)) * C) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_C) (δ / 2) (half_pos hδ)
  refine ⟨max K N₀, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left K N₀) hn
  have hn1 : 1 ≤ n := le_trans hK_pos hnK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hne_n : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  simp only [hn1, dite_true, Real.dist_eq, sub_zero]
  have hsup_nonneg : 0 ≤ (1 / √(n : ℝ)) * (Finset.range n).sup' hne_n a := by
    have := le_trans (ha 0) (Finset.le_sup' a (Finset.mem_range.mpr hn1))
    positivity
  rw [abs_of_nonneg hsup_nonneg]
  have hC_lt : (1 / √(n : ℝ)) * C < δ / 2 := by
    have hdist := hN₀ n (le_trans (le_max_right K N₀) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hall_le : (Finset.range n).sup' hne_n a ≤ C + (1 / ((m : ℝ) + 1)) * √(n : ℝ) := by
    rw [Finset.sup'_le_iff]; intro k hk
    by_cases hkK : k < K
    · exact le_add_of_le_of_nonneg (Finset.le_sup' a (Finset.mem_range.mpr hkK)) (by positivity)
    · have hk1_le_n : (k : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hterm : a k ≤ (1 / ((m : ℝ) + 1)) * √(n : ℝ) :=
        (hK₀ k (le_trans (le_max_right 1 K₀) (not_lt.mp hkK))).le.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk1_le_n) (by positivity))
      linarith
  calc
    (1 / √(n : ℝ)) * (Finset.range n).sup' hne_n a
        ≤ (1 / √(n : ℝ)) * (C + (1 / ((m : ℝ) + 1)) * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left hall_le (by positivity)
    _ = (1 / √(n : ℝ)) * C + 1 / ((m : ℝ) + 1) := by
          rw [mul_add]; congr 1; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    _ < δ / 2 + δ / 2 := add_lt_add hC_lt h1_m_lt
    _ = δ := add_halves δ

/-- **First Borel–Cantelli tail-limsup zero theorem for scaled square-integrable innovations**. -/
theorem measure_limsup_scaled_tail_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hint : Integrable (fun ω ↦ ξ 0 ω ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P (limsup (fun k : ℕ ↦ {ω | ε * √((k : ℝ) + 1) ≤ |ξ k ω|}) atTop) = 0 := by
  refine measure_limsup_atTop_eq_zero ?_
  have hterm (k : ℕ) :
      P {ω | ε * √((k : ℝ) + 1) ≤ |ξ k ω|} = P {ω | ((k : ℝ) + 1) ≤ (ξ 0 ω / ε) ^ 2} := by
    let B : Set ℝ := {u : ℝ | ((k : ℝ) + 1) ≤ (u / ε) ^ 2}
    have hB_meas : MeasurableSet B :=
      measurableSet_le measurable_const ((measurable_id.div_const ε).pow_const 2)
    have hpre (f : Ω → ℝ) : {ω | ε * √((k : ℝ) + 1) ≤ |f ω|} = f ⁻¹' B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B]
      constructor
      · intro h
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_div_iff₀ hε).mpr (by linarith)) 2
        rwa [Real.sq_sqrt (by positivity), div_pow, sq_abs, ← div_pow] at hsq
      · intro h
        have hsq : (√((k : ℝ) + 1)) ^ 2 ≤ (|f ω| / ε) ^ 2 := by
          rwa [Real.sq_sqrt (by positivity), div_pow, sq_abs, ← div_pow]
        have hdiv := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
        linarith [(le_div_iff₀ hε).mp hdiv]
    rw [hpre (ξ k), (hident k).measure_mem_eq hB_meas]; rfl
  simp_rw [hterm]
  have hint_div : Integrable (fun ω ↦ (ξ 0 ω / ε) ^ 2) P := by
    have : (fun ω ↦ (ξ 0 ω / ε) ^ 2) = fun ω ↦ (1 / ε ^ 2) * ξ 0 ω ^ 2 := by ext ω; ring
    rw [this]; exact hint.const_mul _
  exact tsum_measure_ge_add_one_ne_top (fun ω ↦ sq_nonneg _) hint_div

/-- **Almost-sure uniform proximity between `piecewiseWalk` and `stepWalk`**: for any identically
distributed sequence `ξ : ℕ → Ω → ℝ` with `Integrable (fun ω ↦ ξ 0 ω ^ 2) P`, for `P`-almost
every `ω`, `⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω| → 0`. -/
theorem ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hint : Integrable (fun ω ↦ ξ 0 ω ^ 2) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          ⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω|)
        atTop (𝓝 0) := by
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |ξ k ω| < (1 / ((m : ℝ) + 1)) * √((k : ℝ) + 1) := fun m ↦ by
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hlim := measure_limsup_scaled_tail_eq_zero hident hint hε
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup (fun k : ℕ ↦
        {ω' | (1 / ((m : ℝ) + 1)) * √((k : ℝ) + 1) ≤ |ξ k ω'|}) atTop := by
      rw [ae_iff]
      have hset : {ω | ¬ω ∉ limsup (fun k : ℕ ↦
          {ω' | (1 / ((m : ℝ) + 1)) * √((k : ℝ) + 1) ≤ |ξ k ω'|}) atTop} =
          limsup (fun k : ℕ ↦
            {ω' | (1 / ((m : ℝ) + 1)) * √((k : ℝ) + 1) ≤ |ξ k ω'|}) atTop := by ext ω; simp
      rwa [hset]
    filter_upwards [hae] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with k hk using lt_of_not_ge hk
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  refine (tendsto_inv_sqrt_mul_sup'_of_small_o (fun k ↦ abs_nonneg (ξ k ω)) hω).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  have hn1 : 1 ≤ n := hn
  simp only [hn1, dite_true]
  exact (iSup_abs_piecewiseWalk_sub_stepWalk_eq hn1 ξ ω).symm

/-- Specialization of `ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk` when `P[ξ 0 ^ 2] = 1`. -/
theorem ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk_of_unit_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h1 : P[ξ 0 ^ 2] = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ⨆ t : unitInterval, |piecewiseWalk n ξ (t : ℝ) ω - stepWalk n ξ (t : ℝ) ω|) atTop (𝓝 0) :=
  ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk hident <| by
    by_contra hni; exact one_ne_zero (h1.symm.trans (integral_undef hni))

end DonskerAndStepWalk

/-! ### Joint intended-domain inhabitation witness -/

section JointInhabitation

/-- **Joint intended-domain non-vacuity witness**: there exists a concrete probability space
`(Ω, mΩ, P)` simultaneously carrying a pathwise-continuous standard Brownian motion `W`, an i.i.d.
standard normal sequence `ξ : ℕ → Ω → ℝ`, and a mutually independent `5 × 7` standard normal array
`z` on which all twelve separation laws and minimum-separation cumulative distributions hold. -/
theorem exists_joint_brownian_and_gaussian_innovations :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (W : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ) (z : Fin 5 × Fin 7 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧ (∀ ω, W 0 ω = 0 ∧ Continuous (fun t ↦ W t ω)) ∧
      @iIndepFun Ω ℕ mΩ _ _ ξ P ∧ (∀ k, @IdentDistrib Ω Ω ℝ mΩ mΩ _ (ξ k) (ξ 0) P P) ∧
      (∀ k, @HasLaw Ω ℝ mΩ _ (ξ k) (gaussianReal 0 1) P) ∧ P[ξ 0] = 0 ∧ P[ξ 0 ^ 2] = 1 ∧
      @iIndepFun Ω (Fin 5 × Fin 7) mΩ _ _ z P ∧
      (∀ p, @HasLaw Ω ℝ mΩ _ (z p) (gaussianReal 0 1) P) ∧
      (∀ x : ℝ, P.real {ω | cs6TotalMin (cs6ActualTimes cs4ParamH cs4JourneyTimes (30 / √3120)
        (liftSectionInnovations z)) ω ≤ x} =
        cs6TotalCDF (cs6StdMatrix cs4ParamH (30 / √3120)) x) := by
  let P₁ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let P : Measure ((ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)) := P₁.prod P₂
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd P P₂ := measurePreserving_snd
  let W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
  let ξ : ℕ → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ := fun k ω ↦ ω.2 k
  let enc : Fin 5 × Fin 7 → ℕ := fun p ↦ p.1.val * 7 + p.2.val
  have henc_inj : Function.Injective enc := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; change i₁.val * 7 + j₁.val = i₂.val * 7 + j₂.val at h
    have h1 : i₁.val = i₂.val := by have := j₁.isLt; have := j₂.isLt; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext (by change j₁.val = j₂.val; omega))
  let z : Fin 5 × Fin 7 → (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ) → ℝ := fun p ω ↦ ξ (enc p) ω
  have hW_br : IsBrownianReal W P :=
    { toIsPreBrownianReal :=
        ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp₁.hasLaw⟩
      cont := ae_of_all P fun ω ↦ continuous_gluedWienerProcess ω.1 }
  have hξ_law (k : ℕ) : HasLaw (ξ k) (gaussianReal 0 1) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).comp hmp₂).hasLaw
  have hξ_meas (k : ℕ) : Measurable (ξ k) := (measurable_pi_apply k).comp measurable_snd
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hξ_meas]
    have hfun : (fun (ω : (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)) (k : ℕ) ↦ ξ k ω) = Prod.snd := rfl
    rw [hfun, hmp₂.map_eq]; congrm Measure.infinitePi fun k ↦ ?_; exact (hξ_law k).map_eq.symm
  have hξ_ident (k : ℕ) : IdentDistrib (ξ k) (ξ 0) P P :=
    ⟨(hξ_law k).aemeasurable, (hξ_law 0).aemeasurable, by rw [(hξ_law k).map_eq, (hξ_law 0).map_eq]⟩
  have hξ_mean : P[ξ 0] = 0 := by rw [(hξ_law 0).integral_eq, integral_id_gaussianReal]
  have hξ_sq : P[ξ 0 ^ 2] = 1 := by
    have hvar : Var[ξ 0; P] = 1 := by
      rw [(hξ_law 0).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
    rw [variance_eq_integral (hξ_law 0).aemeasurable, hξ_mean] at hvar
    simpa only [Pi.pow_apply, sub_zero] using hvar
  refine ⟨(ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ), inferInstance, P, inferInstance, W, ξ, z, hW_br,
    fun ω ↦ ⟨gluedWienerProcess_zero ω.1, continuous_gluedWienerProcess ω.1⟩,
    hξ_indep, hξ_ident, hξ_law, hξ_mean, hξ_sq, hξ_indep.precomp henc_inj, fun p ↦ hξ_law (enc p),
    fun x ↦ probReal_cs6TotalMin_le (hξ_indep.precomp henc_inj) (fun p ↦ hξ_law (enc p))
      (by positivity) strictMono_cs6ScheduledTimes_cs4 x⟩

end JointInhabitation

end Papers.arxiv_2104_00135
