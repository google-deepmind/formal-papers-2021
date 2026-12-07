module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl A. Wesolowski, Jane Alcorn, Geoffrey
   T. Tucker, "A series acceleration algorithm for the gamma-Pareto (type I) convolution and
   related functions of interest for pharmacokinetics", arXiv:2109.04038,
   https://arxiv.org/abs/2109.04038, DOI: https://doi.org/10.1007/s10928-021-09779-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma–Pareto Type I Convolution and Pharmacokinetic Distribution Foundations

Primary analytical definitions and foundational properties for the gamma–Pareto type I convolution
(GPC) distribution family and related pharmacokinetic quantities from Carl A. Wesolowski,
Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the gamma-Pareto (type I)
convolution and related functions of interest for pharmacokinetics* (`arXiv:2109.04038v2`), proved
in Lean with standard Lean axioms.

## Main declarations

* `unitStep`: the right-continuous unit step function `θ(x)` (`1` on `[0, ∞)` and `0` on
  `(-∞, 0)`), with `unitStep_def`, `unitStep_of_nonneg`, `unitStep_of_neg`, and
  `unitStep_nonneg`.
* `expExpConv`: the Bateman–Gehlen exponential–exponential density convolution, with
  `expExpConv_def`, `gammaPDFReal_one`, `expExpConv_of_neg`, `expExpConv_of_ne`,
  `expExpConv_self`, and `expExpConv_eq_piecewise`.
* `paretoTypeIIPDFReal`, `lomaxPDFReal`: real densities of the Pareto type II and Lomax
  distributions alongside unit-step representations `paretoPDFReal_eq_mul_unitStep` and
  `gammaPDFReal_eq_mul_unitStep` for Mathlib's Pareto type I and gamma densities, nonnegativity
  (`paretoTypeIIPDFReal_nonneg`, `lomaxPDFReal_nonneg`), specialization
  (`paretoTypeIIPDFReal_zero`), integrability (`integrable_paretoTypeIIPDFReal`,
  `integrable_lomaxPDFReal`), and unit normalization (`integral_paretoTypeIIPDFReal_eq_one`,
  `integral_lomaxPDFReal_eq_one`).
* `gammaParetoConv`, `gpcConcentration`: the primary Bochner convolution density
  `(gammaPDFReal a b ⋆ paretoPDFReal β α) t` and its area-under-the-curve concentration scaling,
  with support vanishing (`gammaParetoConv_eq_zero_of_le`), finite-interval integral formula
  (`gammaParetoConv_eq_integral`), nonnegativity and strict positivity above `β`
  (`gammaParetoConv_nonneg`, `gammaParetoConv_pos`), global continuity
  (`continuous_gammaParetoConv`), integrability and normalization (`integrable_gammaParetoConv`,
  `integral_gammaParetoConv_eq_one`, `integral_gpcConcentration`), measure-convolution bridge
  (`gammaMeasure_conv_paretoMeasure_eq_withDensity`), and exact Pareto power-law tail equivalence
  (`tendsto_gammaParetoConv_div_paretoPDFReal_atTop`).
* `gammaParetoCDF`, `gammaParetoSuperCDF`, `dispositionHalfLife`, `retainedDrugMass`,
  `unbiasedStdDevFactor`: the cumulative distribution `F(t)`, super-cumulative double integral
  `ℱ(t)`, instantaneous disposition half-life, single-dose retained drug mass, and Gaussian sample
  standard-deviation correction factor `c_n` (with `(c_2)⁻¹ = √(2 / π)`).

## Source correspondence

* `arXiv:2109.04038v2` (`New_GPC_algorithm_accepted_pdflatex.tex`):
  * Introduction Eq. (1) & Footnote 3: `expExpConv`, `expExpConv_eq_piecewise`,
    `gpcConcentration`, `integral_gpcConcentration`,
    `tendsto_gammaParetoConv_div_paretoPDFReal_atTop`.
  * Background Footnote 4 & Eqs. (2)–(4) (``, ``): `unitStep`,
    `paretoPDFReal_eq_mul_unitStep`, `paretoTypeIIPDFReal`, `lomaxPDFReal`,
    `gammaPDFReal_eq_mul_unitStep`.
  * Primary GPC convolution Eq. (9) (``): `gammaParetoConv`,
    `gammaParetoConv_eq_zero_of_le`, `gammaParetoConv_eq_integral`, `continuous_gammaParetoConv`,
    `gammaMeasure_conv_paretoMeasure_eq_withDensity`.
  * Cumulative, super-cumulative, half-life, retained drug mass, and sample standard-deviation
    factor definitions (Background, Results Footnote 10, Discussion Footnote 12):
    `gammaParetoCDF`, `gammaParetoCDF_eq_cdf`, `tendsto_gammaParetoCDF_atTop`,
    `gammaParetoSuperCDF`, `dispositionHalfLife`, `retainedDrugMass`, `mean_retainedDrugMass_eq`,
    `unbiasedStdDevFactor`, `inv_unbiasedStdDevFactor_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal Interval MeasureTheory Topology

namespace Papers.arxiv_2109_04038

/-! ### Unit Step Function -/

/-- The right-continuous unit step function `θ(x)`, equal to `1` for `0 ≤ x` and `0` for `x < 0`. -/
def unitStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Unfolding formula for `unitStep`. -/
theorem unitStep_def (x : ℝ) : unitStep x = if 0 ≤ x then 1 else 0 := by
  rfl

/-- `unitStep` takes the value `1` on `[0, ∞)`. -/
@[simp, grind =]
theorem unitStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unitStep x = 1 := by
  simp [unitStep, hx]

/-- `unitStep` takes the value `0` on `(-∞, 0)`. -/
@[simp, grind =]
theorem unitStep_of_neg {x : ℝ} (hx : x < 0) : unitStep x = 0 := by
  simp [unitStep, not_le.mpr hx]

/-- `unitStep` is everywhere nonnegative. -/
theorem unitStep_nonneg (x : ℝ) : 0 ≤ unitStep x := by
  rw [unitStep_def]
  split_ifs <;> norm_num

/-! ### Exponential–Exponential Convolution (Bateman–Gehlen Formula) -/

/-- The Bateman–Gehlen exponential–exponential convolution density `(GD(1, b) * GD(1, β))(t)` with
rate parameters `b` and `β`. -/
def expExpConv (b β t : ℝ) : ℝ :=
  (gammaPDFReal 1 b ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] gammaPDFReal 1 β) t

/-- Unfolding formula for `expExpConv`. -/
theorem expExpConv_def (b β t : ℝ) :
    expExpConv b β t =
      (gammaPDFReal 1 b ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
        gammaPDFReal 1 β) t := by
  rfl

/-- At unit shape `a = 1`, the real gamma density reduces to `b * exp (-(b * x)) * unitStep x`. -/
theorem gammaPDFReal_one (b x : ℝ) :
    gammaPDFReal 1 b x = b * Real.exp (-(b * x)) * unitStep x := by
  rw [gammaPDFReal, unitStep_def]
  split_ifs with hx
  · simp [Real.rpow_one, Real.Gamma_one]
  · simp

/-- The exponential–exponential convolution vanishes for strictly negative `t`. -/
theorem expExpConv_of_neg (b β : ℝ) {t : ℝ} (ht : t < 0) : expExpConv b β t = 0 := by
  rw [expExpConv_def, convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_apply']
  rcases lt_or_ge x 0 with hx | hx
  · simp [gammaPDFReal, not_le.mpr hx]
  · have htx : ¬ 0 ≤ t - x := not_le.mpr (by linarith)
    simp [gammaPDFReal, htx]

private lemma norm_gammaPDFReal_one_le {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    ‖gammaPDFReal 1 β y‖ ≤ β := by
  rw [gammaPDFReal_one]
  rcases lt_or_ge y 0 with hy | hy
  · simp [hy, hβ.le]
  · rw [unitStep_of_nonneg hy, mul_one, Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-(β * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith

private lemma integral_eq_intervalIntegral_of_zero_outside {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : Integrable f) (h_neg : ∀ x < 0, f x = 0) (h_gt : ∀ x > c, f x = 0) :
    ∫ x, f x = ∫ x in (0 : ℝ)..c, f x := by
  have huniv : (univ : Set ℝ) = Iio 0 ∪ Ici 0 := Iio_union_Ici.symm
  have hIoi : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioi c := (Ioc_union_Ioi_eq_Ioi hc).symm
  rw [← setIntegral_univ, huniv,
    setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hf.integrableOn hf.integrableOn,
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ h_neg x (mem_Iio.mp hx)), zero_add,
    ← setIntegral_congr_set Ioi_ae_eq_Ici, hIoi,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ h_gt x (mem_Ioi.mp hx)), add_zero,
    ← intervalIntegral.integral_of_le hc]

private lemma expExpConv_eq_intervalIntegral {b β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    expExpConv b β t =
      ∫ x in (0 : ℝ)..t, b * β * Real.exp (-β * t) * Real.exp ((β - b) * x) := by
  have hconv : ConvolutionExistsAt (gammaPDFReal 1 b) (gammaPDFReal 1 β) t (mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (mul ℝ ℝ)
      (TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hb)
      (measurable_gammaPDFReal 1 β).aestronglyMeasurable
      (Eventually.of_forall (norm_gammaPDFReal_one_le hβ)) t
  have hint : Integrable (fun x ↦ gammaPDFReal 1 b x * gammaPDFReal 1 β (t - x)) :=
    hconv.integrable
  rw [expExpConv_def, convolution_def]
  simp only [mul_apply']
  rw [integral_eq_intervalIntegral_of_zero_outside ht hint
    (fun x hx ↦ by simp [gammaPDFReal_one, hx])
    (fun x hx ↦ by simp [gammaPDFReal_one, sub_neg.mpr hx]),
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [gammaPDFReal_one, gammaPDFReal_one, unitStep_of_nonneg hx.1.le,
    unitStep_of_nonneg (sub_nonneg.mpr hx.2)]
  simp only [mul_one]
  calc
    b * Real.exp (-(b * x)) * (β * Real.exp (-(β * (t - x))))
      = b * β * (Real.exp (-(b * x)) * Real.exp (-(β * (t - x)))) := by ring
    _ = b * β * Real.exp (-(b * x) + -(β * (t - x))) := by rw [← Real.exp_add]
    _ = b * β * Real.exp (-β * t + (β - b) * x) := by congr 2; ring
    _ = b * β * Real.exp (-β * t) * Real.exp ((β - b) * x) := by rw [Real.exp_add]; ring

/-- Closed-form Bateman–Gehlen evaluation of `expExpConv b β t` for distinct positive rates `b ≠ β`
and `0 ≤ t`. -/
theorem expExpConv_of_ne {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (hne : b ≠ β)
    {t : ℝ} (ht : 0 ≤ t) :
    expExpConv b β t = b * β * (Real.exp (-β * t) - Real.exp (-b * t)) / (b - β) := by
  rw [expExpConv_eq_intervalIntegral hb hβ ht, intervalIntegral.integral_const_mul]
  have hsub : β - b ≠ 0 := sub_ne_zero.mpr hne.symm
  have hba : b - β ≠ 0 := sub_ne_zero.mpr hne
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y ↦ Real.exp ((β - b) * y) / (β - b)) (Real.exp ((β - b) * x)) x := by
    intro x _
    convert (((hasDerivAt_id' x).const_mul (β - b)).exp.div_const (β - b)) using 1
    field_simp [hsub]
  have hint_exp : IntervalIntegrable (fun x ↦ Real.exp ((β - b) * x)) volume 0 t :=
    ((by fun_prop : Continuous fun x ↦ Real.exp ((β - b) * x))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
  have hexp : Real.exp (-β * t) * Real.exp ((β - b) * t) = Real.exp (-b * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [mul_zero, Real.exp_zero]
  calc
    b * β * Real.exp (-β * t) * (Real.exp ((β - b) * t) / (β - b) - 1 / (β - b))
      = b * β * (Real.exp (-β * t) * Real.exp ((β - b) * t) - Real.exp (-β * t)) / (β - b) := by
        field_simp [hsub]
    _ = b * β * (Real.exp (-b * t) - Real.exp (-β * t)) / (β - b) := by rw [hexp]
    _ = b * β * (Real.exp (-β * t) - Real.exp (-b * t)) / (b - β) := by
      field_simp [hsub, hba]
      ring

/-- Closed-form Erlang evaluation of `expExpConv b b t` at a common positive rate `b` and
`0 ≤ t`. -/
theorem expExpConv_self {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    expExpConv b b t = b ^ 2 * t * Real.exp (-b * t) := by
  rw [expExpConv_eq_intervalIntegral hb hb ht]
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

/-- Complete piecewise Bateman–Gehlen formula for `expExpConv b β t` across all real times `t` at
positive rates `b` and `β`. -/
theorem expExpConv_eq_piecewise {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (t : ℝ) :
    expExpConv b β t =
      if 0 ≤ t then
        if b ≠ β then b * β * (Real.exp (-β * t) - Real.exp (-b * t)) / (b - β)
        else b ^ 2 * t * Real.exp (-b * t)
      else 0 := by
  split_ifs with ht hne
  · exact expExpConv_of_ne hb hβ hne ht
  · push Not at hne
    subst hne
    exact expExpConv_self hb ht
  · exact expExpConv_of_neg b β (not_le.mp ht)

/-! ### Pareto Type I, Type II, Lomax, and Gamma Density Representations -/

/-- Unit-step representation `(α / t) * (β / t) ^ α * unitStep (t - β)` of the Pareto type I
density `paretoPDFReal β α t` for positive scale `β`. -/
theorem paretoPDFReal_eq_mul_unitStep (α : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    paretoPDFReal β α t = (α / t) * (β / t) ^ α * unitStep (t - β) := by
  rw [paretoPDFReal]
  rcases lt_or_ge t β with ht | ht
  · simp [not_le.mpr ht, sub_neg.mpr ht]
  · have ht0 : 0 < t := hβ.trans_le ht
    rw [ite_eq_left ht, unitStep_of_nonneg (sub_nonneg.mpr ht), mul_one,
      Real.div_rpow hβ.le ht0.le, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
      ← Real.rpow_neg_one t]
    calc
      α * β ^ α * t ^ (-(α + 1)) = α * β ^ α * t ^ ((-1 : ℝ) + -α) := by congr 2; ring
      _ = α * β ^ α * (t ^ (-1 : ℝ) * t ^ (-α)) := by rw [Real.rpow_add ht0]
      _ = α * t ^ (-1 : ℝ) * (β ^ α * t ^ (-α)) := by ring

/-- Real probability density function of the three-parameter Pareto type II distribution with shape
`α`, scale `β`, and location `μ`. -/
def paretoTypeIIPDFReal (α β μ t : ℝ) : ℝ :=
  α / β * (1 + (t - μ) / β) ^ (-α - 1) * unitStep (t - μ)

/-- Unfolding formula for `paretoTypeIIPDFReal`. -/
theorem paretoTypeIIPDFReal_def (α β μ t : ℝ) :
    paretoTypeIIPDFReal α β μ t = α / β * (1 + (t - μ) / β) ^ (-α - 1) * unitStep (t - μ) := by
  rfl

/-- Real probability density function of the two-parameter Lomax distribution with shape `α` and
scale `β`. -/
def lomaxPDFReal (α β t : ℝ) : ℝ :=
  α / β * (1 + t / β) ^ (-α - 1) * unitStep t

/-- Unfolding formula for `lomaxPDFReal`. -/
theorem lomaxPDFReal_def (α β t : ℝ) :
    lomaxPDFReal α β t = α / β * (1 + t / β) ^ (-α - 1) * unitStep t := by
  rfl

/-- Setting location `μ = 0` in the Pareto type II density recovers the Lomax density. -/
@[simp, grind =]
theorem paretoTypeIIPDFReal_zero (α β t : ℝ) :
    paretoTypeIIPDFReal α β 0 t = lomaxPDFReal α β t := by
  simp [paretoTypeIIPDFReal_def, lomaxPDFReal_def]

/-- The Pareto type II density is nonnegative for nonnegative shape `α` and scale `β`. -/
theorem paretoTypeIIPDFReal_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (μ t : ℝ) :
    0 ≤ paretoTypeIIPDFReal α β μ t := by
  rw [paretoTypeIIPDFReal_def]
  rcases lt_or_ge (t - μ) 0 with htm | htm
  · simp [htm]
  · rw [unitStep_of_nonneg htm, mul_one]
    have hbase : 0 ≤ 1 + (t - μ) / β := add_nonneg zero_le_one (div_nonneg htm hβ)
    exact mul_nonneg (div_nonneg hα hβ) (Real.rpow_nonneg hbase _)

/-- The Lomax density is nonnegative for nonnegative shape `α` and scale `β`. -/
theorem lomaxPDFReal_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (t : ℝ) :
    0 ≤ lomaxPDFReal α β t := by
  rw [← paretoTypeIIPDFReal_zero]
  exact paretoTypeIIPDFReal_nonneg hα hβ 0 t

private lemma integrable_paretoPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (paretoPDFReal β α) := by
  refine ⟨(measurable_paretoPDFReal β α).aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ y, ENNReal.ofReal (paretoPDFReal β α y) = 1 := lintegral_paretoPDF_eq_one hβ hα
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (paretoPDFReal_nonneg hβ.le hα.le)), h1]
  exact ENNReal.one_lt_top

private lemma integral_paretoPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t, paretoPDFReal β α t = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (paretoPDFReal_nonneg hβ.le hα.le))
    (measurable_paretoPDFReal β α).aestronglyMeasurable]
  simpa [paretoPDF] using congrArg ENNReal.toReal (lintegral_paretoPDF_eq_one hβ hα)

private lemma paretoTypeIIPDFReal_eq_paretoPDFReal_add (α : ℝ) {β : ℝ} (hβ : 0 < β) (μ t : ℝ) :
    paretoTypeIIPDFReal α β μ t = paretoPDFReal β α (t + (β - μ)) := by
  rw [paretoTypeIIPDFReal_def, paretoPDFReal]
  rcases lt_or_ge (t - μ) 0 with htm | htm
  · have hlt : ¬ β ≤ t + (β - μ) := not_le.mpr (by linarith)
    simp [htm, hlt]
  · have hle : β ≤ t + (β - μ) := by linarith
    have hu : 0 < t + (β - μ) := hβ.trans_le hle
    rw [unitStep_of_nonneg htm, mul_one, ite_eq_left hle]
    have h1 : 1 + (t - μ) / β = (t + (β - μ)) / β := by
      field_simp [hβ.ne']
      ring
    have hexp : -α - 1 = -(α + 1) := by ring
    rw [h1, hexp, Real.div_rpow hu.le hβ.le, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hβ.le, neg_neg, ← Real.rpow_neg_one β]
    calc
      α * β ^ (-1 : ℝ) * ((t + (β - μ)) ^ (-(α + 1)) * β ^ (α + 1))
        = α * (β ^ (-1 : ℝ) * β ^ (α + 1)) * (t + (β - μ)) ^ (-(α + 1)) := by ring
      _ = α * β ^ ((-1 : ℝ) + (α + 1)) * (t + (β - μ)) ^ (-(α + 1)) := by rw [← Real.rpow_add hβ]
      _ = α * β ^ α * (t + (β - μ)) ^ (-(α + 1)) := by congr 3; ring

/-- For positive shape `α` and positive scale `β`, the Pareto type II density is Lebesgue
integrable for every location `μ`. -/
theorem integrable_paretoTypeIIPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) :
    MeasureTheory.Integrable (paretoTypeIIPDFReal α β μ) := by
  have heq : paretoTypeIIPDFReal α β μ = fun t ↦ paretoPDFReal β α (t + (β - μ)) :=
    funext (paretoTypeIIPDFReal_eq_paretoPDFReal_add α hβ μ)
  rw [heq]
  exact (integrable_paretoPDFReal hα hβ).comp_add_right (β - μ)

/-- For positive shape `α` and positive scale `β`, the Lomax density is Lebesgue integrable. -/
theorem integrable_lomaxPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Integrable (lomaxPDFReal α β) := by
  have heq : lomaxPDFReal α β = paretoTypeIIPDFReal α β 0 :=
    funext fun t ↦ (paretoTypeIIPDFReal_zero α β t).symm
  rw [heq]
  exact integrable_paretoTypeIIPDFReal hα hβ 0

/-- For positive shape `α` and positive scale `β`, the Pareto type II density integrates to `1`
over `ℝ` for every location `μ`. -/
theorem integral_paretoTypeIIPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) :
    ∫ t, paretoTypeIIPDFReal α β μ t = 1 := by
  simp_rw [paretoTypeIIPDFReal_eq_paretoPDFReal_add α hβ μ]
  rw [integral_add_right_eq_self (fun t ↦ paretoPDFReal β α t) (β - μ)]
  exact integral_paretoPDFReal_eq_one hα hβ

/-- For positive shape `α` and positive scale `β`, the Lomax density integrates to `1` over `ℝ`. -/
theorem integral_lomaxPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t, lomaxPDFReal α β t = 1 := by
  simp_rw [← paretoTypeIIPDFReal_zero]
  exact integral_paretoTypeIIPDFReal_eq_one hα hβ 0

/-- Unit-step representation `(1 / t) * (exp (-b * t) * (b * t) ^ a / Γ(a)) * unitStep t` of the
gamma density `gammaPDFReal a b t` for `0 ≤ b` and `t ≠ 0`. -/
theorem gammaPDFReal_eq_mul_unitStep (a : ℝ) {b t : ℝ} (hb : 0 ≤ b) (ht : t ≠ 0) :
    gammaPDFReal a b t =
      (1 / t) * (Real.exp (-b * t) * (b * t) ^ a / Real.Gamma a) * unitStep t := by
  rw [gammaPDFReal]
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · simp [not_le.mpr htneg, htneg]
  · rw [ite_eq_left htpos.le, unitStep_of_nonneg htpos.le, mul_one,
      Real.mul_rpow hb htpos.le, one_div, ← Real.rpow_neg_one t, neg_mul]
    calc
      b ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(b * t))
        = b ^ a / Real.Gamma a * t ^ ((-1 : ℝ) + a) * Real.exp (-(b * t)) := by congr 3; ring
      _ = b ^ a / Real.Gamma a * (t ^ (-1 : ℝ) * t ^ a) * Real.exp (-(b * t)) := by
        rw [Real.rpow_add htpos]
      _ = t ^ (-1 : ℝ) * (Real.exp (-(b * t)) * (b ^ a * t ^ a) / Real.Gamma a) := by ring

/-! ### Gamma–Pareto Type I Convolution Density -/

/-- The primary gamma–Pareto type I convolution density `(GD(a, b) * PD(α, β))(t)`, defined as the
real Bochner convolution of `gammaPDFReal a b` and `paretoPDFReal β α` on `ℝ`. -/
def gammaParetoConv (a b α β t : ℝ) : ℝ :=
  (gammaPDFReal a b ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] paretoPDFReal β α) t

/-- Unfolding formula for `gammaParetoConv`. -/
theorem gammaParetoConv_def (a b α β t : ℝ) :
    gammaParetoConv a b α β t =
      (gammaPDFReal a b ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
        paretoPDFReal β α) t := by
  rfl

private lemma paretoPDFReal_le_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y : ℝ) :
    paretoPDFReal β α y ≤ α / β := by
  rw [paretoPDFReal]
  split_ifs with hy
  · have hpow : y ^ (-(α + 1)) ≤ β ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_nonpos hβ hy (by linarith)
    calc
      α * β ^ α * y ^ (-(α + 1)) ≤ α * β ^ α * β ^ (-(α + 1)) := by gcongr
      _ = α * (β ^ α * β ^ (-(α + 1))) := by ring
      _ = α * β ^ (α + -(α + 1)) := by rw [← Real.rpow_add hβ]
      _ = α * β ^ (-1 : ℝ) := by congr 2; ring
      _ = α / β := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  · positivity

private lemma norm_paretoPDFReal_le_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y : ℝ) :
    ‖paretoPDFReal β α y‖ ≤ α / β := by
  rw [Real.norm_of_nonneg (paretoPDFReal_nonneg hβ.le hα.le y)]
  exact paretoPDFReal_le_div hα hβ y

private lemma convolutionExists_gammaParetoConv {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    ConvolutionExists (gammaPDFReal a b) (paretoPDFReal β α) (mul ℝ ℝ) volume :=
  convolutionExists_of_integrable_of_ae_norm_le (mul ℝ ℝ)
    (TauCeti.Probability.integrable_gammaPDFReal ha hb)
    (measurable_paretoPDFReal β α).aestronglyMeasurable
    (Eventually.of_forall (norm_paretoPDFReal_le_div hα hβ))

/-- The gamma–Pareto type I convolution density vanishes identically for `t ≤ β`. -/
theorem gammaParetoConv_eq_zero_of_le (a b α : ℝ) {β t : ℝ} (ht : t ≤ β) :
    gammaParetoConv a b α β t = 0 := by
  rw [gammaParetoConv_def, convolution_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  simp only [mul_apply']
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · simp [gammaPDFReal, not_le.mpr hxneg]
  · have htx : ¬ β ≤ t - x := not_le.mpr (by linarith)
    simp [paretoPDFReal, htx]

/-- Explicit finite-interval integral representation of `gammaParetoConv a b α β t` over
`[0, t - β]` for `β < t` and positive parameters. -/
theorem gammaParetoConv_eq_integral {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    gammaParetoConv a b α β t =
      ∫ x in (0 : ℝ)..(t - β),
        b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) *
          (α * β ^ α * (t - x) ^ (-(α + 1))) := by
  have hconv : Integrable (fun x ↦ gammaPDFReal a b x * paretoPDFReal β α (t - x)) :=
    (convolutionExists_gammaParetoConv ha hb hα hβ t).integrable
  have hsub : 0 ≤ t - β := sub_nonneg.mpr ht.le
  rw [gammaParetoConv_def, convolution_def]
  simp only [mul_apply']
  rw [integral_eq_intervalIntegral_of_zero_outside hsub hconv
    (fun x hx ↦ by simp [gammaPDFReal, not_le.mpr hx])
    (fun x hx ↦ by simp [paretoPDFReal, not_le.mpr (by linarith : t - x < β)]),
    intervalIntegral.integral_of_le hsub, intervalIntegral.integral_of_le hsub]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have htx : β ≤ t - x := by linarith [hx.2]
  rw [gammaPDFReal, ite_eq_left hx.1.le, paretoPDFReal, ite_eq_left htx]

/-- The gamma–Pareto type I convolution density is nonnegative everywhere for positive
parameters. -/
theorem gammaParetoConv_nonneg {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 ≤ gammaParetoConv a b α β t := by
  rw [gammaParetoConv_def, convolution_def]
  exact integral_nonneg fun x ↦
    mul_nonneg (gammaPDFReal_nonneg ha hb x) (paretoPDFReal_nonneg hβ.le hα.le (t - x))

/-- The gamma–Pareto type I convolution density is strictly positive on `(β, ∞)` for positive
parameters. -/
theorem gammaParetoConv_pos {a b α β t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (ht : β < t) :
    0 < gammaParetoConv a b α β t := by
  have hint : Integrable (fun x ↦ gammaPDFReal a b x * paretoPDFReal β α (t - x)) :=
    (convolutionExists_gammaParetoConv ha hb hα hβ t).integrable
  rw [gammaParetoConv_def, convolution_def]
  simp only [mul_apply']
  rw [integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (gammaPDFReal_nonneg ha hb x) (paretoPDFReal_nonneg hβ.le hα.le (t - x)))
    hint]
  have hsub : Ioo (0 : ℝ) (t - β) ⊆
      Function.support (fun x ↦ gammaPDFReal a b x * paretoPDFReal β α (t - x)) := by
    intro x hx
    rw [Function.mem_support]
    exact (mul_pos (gammaPDFReal_pos ha hb hx.1)
      (paretoPDFReal_pos hβ hα (by linarith [hx.2]))).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)

private lemma continuousAt_paretoPDFReal_of_ne (α : ℝ) {β y₀ : ℝ} (hβ : 0 < β) (hy₀ : y₀ ≠ β) :
    ContinuousAt (paretoPDFReal β α) y₀ := by
  rcases lt_or_gt_of_ne hy₀ with hlt | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    simp [paretoPDFReal, not_le.mpr hy]
  · have hy₀_pos : 0 < y₀ := hβ.trans hgt
    have hcont : ContinuousAt (fun y : ℝ ↦ α * β ^ α * y ^ (-(α + 1))) y₀ :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy₀_pos.ne'))
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    simp [paretoPDFReal, hy.le]

/-- For positive parameters `a`, `b`, `α`, and `β`, the gamma–Pareto type I convolution density is
continuous on all of `ℝ`. -/
theorem continuous_gammaParetoConv {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (gammaParetoConv a b α β) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : gammaParetoConv a b α β =
      fun t ↦ ∫ x, gammaPDFReal a b x * paretoPDFReal β α (t - x) := by
    funext t
    simp [gammaParetoConv_def, convolution_def]
  rw [heq]
  refine continuousAt_of_dominated
    (bound := fun x ↦ gammaPDFReal a b x * (α / β)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact ((measurable_gammaPDFReal a b).mul
      ((measurable_paretoPDFReal β α).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (gammaPDFReal_nonneg ha hb x)]
    exact mul_le_mul_of_nonneg_left (norm_paretoPDFReal_le_div hα hβ (t - x))
      (gammaPDFReal_nonneg ha hb x)
  · exact (TauCeti.Probability.integrable_gammaPDFReal ha hb).mul_const (α / β)
  · filter_upwards [volume.ae_ne (t₀ - β)] with x hx
    have hne : t₀ - x ≠ β := fun h ↦ hx (by linarith)
    have hsub_cont : ContinuousAt (fun t : ℝ ↦ t - x) t₀ :=
      (continuous_id.sub continuous_const).continuousAt
    exact continuousAt_const.mul
      (ContinuousAt.comp (f := fun t : ℝ ↦ t - x)
        (continuousAt_paretoPDFReal_of_ne α hβ hne) hsub_cont)

/-- The gamma–Pareto type I convolution density is Lebesgue integrable on `ℝ` for positive
parameters. -/
theorem integrable_gammaParetoConv {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Integrable (gammaParetoConv a b α β) :=
  (TauCeti.Probability.integrable_gammaPDFReal ha hb).integrable_convolution (mul ℝ ℝ)
    (integrable_paretoPDFReal hα hβ)

private lemma integral_gammaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, gammaPDFReal a b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (gammaPDFReal_nonneg ha hb))
    (measurable_gammaPDFReal a b).aestronglyMeasurable]
  simpa [gammaPDF] using congrArg ENNReal.toReal (lintegral_gammaPDF_eq_one ha hb)

/-- The gamma–Pareto type I convolution density integrates to `1` over `ℝ` for positive
parameters. -/
theorem integral_gammaParetoConv_eq_one {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    ∫ t, gammaParetoConv a b α β t = 1 := by
  change ∫ t, (gammaPDFReal a b ⋆[mul ℝ ℝ, volume] paretoPDFReal β α) t = 1
  rw [integral_convolution (mul ℝ ℝ) (TauCeti.Probability.integrable_gammaPDFReal ha hb)
    (integrable_paretoPDFReal hα hβ)]
  simp [integral_gammaPDFReal_eq_one ha hb, integral_paretoPDFReal_eq_one hα hβ]

/-- Measure-level convolution bridge: `gammaMeasure a b ∗ paretoMeasure β α` has Lebesgue density
`gammaParetoConv a b α β` for positive parameters. -/
theorem gammaMeasure_conv_paretoMeasure_eq_withDensity {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    gammaMeasure a b ∗ paretoMeasure β α =
      MeasureTheory.volume.withDensity fun t ↦ ENNReal.ofReal (gammaParetoConv a b α β t) := by
  have hg : gammaMeasure a b =
      volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal a b x) := rfl
  have hp : paretoMeasure β α =
      volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal β α x) := rfl
  rw [hg, hp]
  simp_rw [gammaParetoConv_def]
  exact conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_gammaPDFReal a b) (measurable_paretoPDFReal β α)
    (gammaPDFReal_nonneg ha hb) (paretoPDFReal_nonneg hβ.le hα.le)
    (Eventually.of_forall (convolutionExists_gammaParetoConv ha hb hα hβ))

/-- Area-under-the-curve concentration model `C(t) = AUC * GPC(a, b, α, β; t)`. -/
def gpcConcentration (auc a b α β t : ℝ) : ℝ :=
  auc * gammaParetoConv a b α β t

/-- Unfolding formula for `gpcConcentration`. -/
theorem gpcConcentration_def (auc a b α β t : ℝ) :
    gpcConcentration auc a b α β t = auc * gammaParetoConv a b α β t := by
  rfl

/-- Integrating `gpcConcentration auc a b α β` over all time recovers the area under the curve
`auc`. -/
theorem integral_gpcConcentration (auc : ℝ) {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    ∫ t, gpcConcentration auc a b α β t = auc := by
  simp_rw [gpcConcentration_def]
  rw [integral_const_mul, integral_gammaParetoConv_eq_one ha hb hα hβ, mul_one]

private def gpcTailKernel (a b α β t x : ℝ) : ℝ :=
  gammaPDFReal a b x * (paretoPDFReal β α (t - x) / paretoPDFReal β α t)

private lemma integrable_gpcTailKernel {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    Integrable (gpcTailKernel a b α β t) :=
  ((convolutionExists_gammaParetoConv ha hb hα hβ t).integrable.div_const
    (paretoPDFReal β α t)).congr (Eventually.of_forall fun x ↦ by
      simp [gpcTailKernel, mul_div_assoc])

private lemma tendsto_gpcTail_Iic {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun t ↦ ∫ x, (Iic (t / 2)).indicator (gpcTailKernel a b α β t) x) atTop (𝓝 1) := by
  rw [← integral_gammaPDFReal_eq_one ha hb]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ gammaPDFReal a b x * 2 ^ (α + 1)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have hm : Measurable (gpcTailKernel a b α β t) :=
      (measurable_gammaPDFReal a b).mul
        (((measurable_paretoPDFReal β α).comp (measurable_const.sub measurable_id)).div_const _)
    exact (hm.indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (2 * β)] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Iic (t / 2)
    · rw [mem_Iic] at hx
      rcases lt_or_ge x 0 with hxneg | hx0
      · rw [indicator_of_mem hx, gpcTailKernel]
        nth_rw 1 [gammaPDFReal]
        rw [ite_eq_right (not_le.mpr hxneg), zero_mul, norm_zero]
        exact mul_nonneg (gammaPDFReal_nonneg ha hb x) (by positivity)
      · have ht_pos : 0 < t := by linarith
        have htx_ge : β ≤ t - x := by linarith
        have htx_pos : 0 < t - x := by linarith
        have hp_pos : 0 < α * β ^ α := by positivity
        have hratio : paretoPDFReal β α (t - x) / paretoPDFReal β α t =
            (t / (t - x)) ^ (α + 1) := by
          rw [paretoPDFReal, ite_eq_left htx_ge, paretoPDFReal, ite_eq_left (by linarith),
            mul_div_mul_left _ _ hp_pos.ne', Real.rpow_neg htx_pos.le, Real.rpow_neg ht_pos.le,
            inv_div_inv, ← Real.div_rpow ht_pos.le htx_pos.le]
        have hpow : (t / (t - x)) ^ (α + 1) ≤ 2 ^ (α + 1) :=
          Real.rpow_le_rpow (by positivity) ((div_le_iff₀ htx_pos).mpr (by linarith)) (by linarith)
        rw [indicator_of_mem hx, gpcTailKernel, hratio,
          Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg ha hb x) (by positivity))]
        exact mul_le_mul_of_nonneg_left hpow (gammaPDFReal_nonneg ha hb x)
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (gammaPDFReal_nonneg ha hb x) (by positivity)
  · exact (TauCeti.Probability.integrable_gammaPDFReal ha hb).mul_const (2 ^ (α + 1))
  · refine Eventually.of_forall fun x ↦ ?_
    rcases lt_or_ge x 0 with hxneg | hx0
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
      by_cases hx : x ∈ Iic (t / 2) <;> simp [gpcTailKernel, hx, gammaPDFReal, not_le.mpr hxneg]
    · have hdiv : Tendsto (fun t : ℝ ↦ 1 - x / t) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hdiv
      have h1 : Tendsto (fun t : ℝ ↦ (1 - x / t) ^ (-(α + 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((continuousAt_rpow_const 1 (-(α + 1)) (Or.inl one_ne_zero)).tendsto).comp hdiv
      have hmul := h1.const_mul (gammaPDFReal a b x)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max (2 * β) (2 * x))] with t ht
      have htβ : 2 * β < t := (le_max_left _ _).trans_lt ht
      have htx2 : 2 * x < t := (le_max_right _ _).trans_lt ht
      have ht_pos : 0 < t := by linarith
      have hx_le : x ∈ Iic (t / 2) := mem_Iic.mpr (by linarith)
      have htx_ge : β ≤ t - x := by linarith
      have htx_pos : 0 < t - x := by linarith
      have hp_pos : 0 < α * β ^ α := by positivity
      rw [indicator_of_mem hx_le, gpcTailKernel, paretoPDFReal, ite_eq_left htx_ge,
        paretoPDFReal, ite_eq_left (by linarith), mul_div_mul_left _ _ hp_pos.ne',
        ← Real.div_rpow htx_pos.le ht_pos.le, show (t - x) / t = 1 - x / t by field_simp]

private lemma tendsto_gpcTail_Ioi {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun t ↦ ∫ x, (Ioi (t / 2)).indicator (gpcTailKernel a b α β t) x) atTop (𝓝 0) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hdecay : Tendsto (fun t : ℝ ↦
      2 ^ a * β ^ (-(α + 1)) * (t ^ (α + 1) * Real.exp (-(b / 4 * t)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) (b / 4) (by positivity)).const_mul
        (2 ^ a * β ^ (-(α + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * β)] with t _
    refine integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ Ioi (t / 2)
    · rw [indicator_of_mem hx, gpcTailKernel]
      exact mul_nonneg (gammaPDFReal_nonneg ha hb x)
        (div_nonneg (paretoPDFReal_nonneg hβ.le hα.le _) (paretoPDFReal_nonneg hβ.le hα.le _))
    · simp [hx]
  · filter_upwards [eventually_gt_atTop (2 * β)] with t ht
    have ht_pos : 0 < t := by linarith
    have hint_K₂ :=
      (integrable_gpcTailKernel ha hb hα hβ t).indicator (s := Ioi (t / 2)) measurableSet_Ioi
    have hint_rhs : Integrable (fun x ↦
        2 ^ a * β ^ (-(α + 1)) * (t ^ (α + 1) * Real.exp (-(b / 4 * t))) *
          gammaPDFReal a (b / 2) x) :=
      (TauCeti.Probability.integrable_gammaPDFReal ha hb2).const_mul _
    calc
      ∫ x, (Ioi (t / 2)).indicator (gpcTailKernel a b α β t) x ≤ ∫ x,
          2 ^ a * β ^ (-(α + 1)) * (t ^ (α + 1) * Real.exp (-(b / 4 * t))) *
            gammaPDFReal a (b / 2) x := by
        refine integral_mono hint_K₂ hint_rhs fun x ↦ ?_
        by_cases hx : x ∈ Ioi (t / 2)
        · rw [mem_Ioi] at hx
          have hx_pos : 0 < x := by linarith
          rw [indicator_of_mem hx, gpcTailKernel]
          have hpar : paretoPDFReal β α (t - x) / paretoPDFReal β α t ≤
              β ^ (-(α + 1)) * t ^ (α + 1) := by
            have hpt : paretoPDFReal β α t = α * β ^ α * t ^ (-(α + 1)) := by
              rw [paretoPDFReal, ite_eq_left (by linarith)]
            rw [hpt, div_le_iff₀ (by positivity)]
            calc
              paretoPDFReal β α (t - x) ≤ α / β := paretoPDFReal_le_div hα hβ (t - x)
              _ = α * (β ^ (-(α + 1)) * β ^ α) * (t ^ (α + 1) * t ^ (-(α + 1))) := by
                rw [← Real.rpow_add hβ, ← Real.rpow_add ht_pos,
                  show -(α + 1) + α = -1 by ring, show α + 1 + -(α + 1) = 0 by ring,
                  Real.rpow_zero, mul_one, Real.rpow_neg_one, div_eq_mul_inv]
              _ = β ^ (-(α + 1)) * t ^ (α + 1) * (α * β ^ α * t ^ (-(α + 1))) := by ring
          have hgam : gammaPDFReal a b x ≤
              2 ^ a * Real.exp (-(b / 4 * t)) * gammaPDFReal a (b / 2) x := by
            rw [gammaPDFReal, ite_eq_left hx_pos.le, gammaPDFReal, ite_eq_left hx_pos.le,
              Real.div_rpow hb.le zero_le_two]
            have hexp : Real.exp (-(b * x)) ≤
                Real.exp (-(b / 4 * t)) * Real.exp (-(b / 2 * x)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
            have h2pos : (2 : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two a).ne'
            calc
              b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x))
                ≤ b ^ a / Real.Gamma a * x ^ (a - 1) *
                    (Real.exp (-(b / 4 * t)) * Real.exp (-(b / 2 * x))) := by gcongr
              _ = 2 ^ a * Real.exp (-(b / 4 * t)) *
                    ((b ^ a / 2 ^ a) / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b / 2 * x))) := by
                field_simp [h2pos]
          calc
            gammaPDFReal a b x * (paretoPDFReal β α (t - x) / paretoPDFReal β α t)
              ≤ (2 ^ a * Real.exp (-(b / 4 * t)) * gammaPDFReal a (b / 2) x) *
                  (β ^ (-(α + 1)) * t ^ (α + 1)) :=
                mul_le_mul hgam hpar
                  (div_nonneg (paretoPDFReal_nonneg hβ.le hα.le _)
                    (paretoPDFReal_nonneg hβ.le hα.le _))
                  (by have := gammaPDFReal_nonneg ha hb2 x; positivity)
            _ = 2 ^ a * β ^ (-(α + 1)) * (t ^ (α + 1) * Real.exp (-(b / 4 * t))) *
                  gammaPDFReal a (b / 2) x := by ring
        · rw [indicator_of_notMem hx]
          have := gammaPDFReal_nonneg ha hb2 x
          positivity
      _ = 2 ^ a * β ^ (-(α + 1)) * (t ^ (α + 1) * Real.exp (-(b / 4 * t))) := by
        rw [integral_const_mul, integral_gammaPDFReal_eq_one ha hb2, mul_one]

/-- Asymptotic Pareto tail theorem: as `t → ∞`, the ratio of `gammaParetoConv a b α β t` to the
Pareto type I density `paretoPDFReal β α t` converges to `1`. -/
theorem tendsto_gammaParetoConv_div_paretoPDFReal_atTop {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (fun t ↦ gammaParetoConv a b α β t / paretoPDFReal β α t)
      Filter.atTop (nhds 1) := by
  have hsum := (tendsto_gpcTail_Iic ha hb hα hβ).add (tendsto_gpcTail_Ioi ha hb hα hβ)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * β)] with t _
  have hint_K := integrable_gpcTailKernel ha hb hα hβ t
  have hsplit : (∫ x, (Iic (t / 2)).indicator (gpcTailKernel a b α β t) x) +
      (∫ x, (Ioi (t / 2)).indicator (gpcTailKernel a b α β t) x) =
      ∫ x, gpcTailKernel a b α β t x := by
    rw [← integral_add (hint_K.indicator measurableSet_Iic) (hint_K.indicator measurableSet_Ioi)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ≤ t / 2 <;> simp [hx, lt_of_not_ge]
  rw [hsplit]
  simp only [gpcTailKernel, gammaParetoConv_def, convolution_def, mul_apply', ← mul_div_assoc,
    integral_div]

/-! ### Cumulative Distribution, Super-CDF, Half-Life, Retained Drug Mass & Sample SD Factor -/

/-- Cumulative distribution function `F(t) = ∫ τ in 0..t, gammaParetoConv a b α β τ` of the
gamma–Pareto type I convolution. -/
def gammaParetoCDF (a b α β t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, gammaParetoConv a b α β τ

/-- Unfolding formula for `gammaParetoCDF`. -/
theorem gammaParetoCDF_def (a b α β t : ℝ) :
    gammaParetoCDF a b α β t = ∫ τ in (0 : ℝ)..t, gammaParetoConv a b α β τ := by
  rfl

/-- For nonnegative delay `0 ≤ β`, the cumulative distribution `gammaParetoCDF a b α β t` vanishes
for all `t ≤ β`. -/
theorem gammaParetoCDF_eq_zero_of_le (a b α : ℝ) {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ β) :
    gammaParetoCDF a b α β t = 0 := by
  rw [gammaParetoCDF_def]
  have hzero : ∀ τ ∈ Set.uIcc (0 : ℝ) t, gammaParetoConv a b α β τ = 0 := by
    intro τ hτ
    have hτ_le : τ ≤ β := hτ.2.trans (max_le hβ ht)
    exact gammaParetoConv_eq_zero_of_le a b α hτ_le
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Fundamental theorem of calculus for `gammaParetoCDF`: its derivative at every `t` is the
density `gammaParetoConv a b α β t`. -/
theorem hasDerivAt_gammaParetoCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (gammaParetoCDF a b α β) (gammaParetoConv a b α β t) t := by
  have hcont := continuous_gammaParetoConv ha hb hα hβ
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Pointwise `deriv` identity for `gammaParetoCDF`. -/
theorem deriv_gammaParetoCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    deriv (gammaParetoCDF a b α β) t = gammaParetoConv a b α β t :=
  (hasDerivAt_gammaParetoCDF ha hb hα hβ t).deriv

/-- Identification of the integral `gammaParetoCDF a b α β` with Mathlib's measure-theoretic
cumulative distribution function `cdf (gammaMeasure a b ∗ paretoMeasure β α)` across all `t : ℝ`. -/
theorem gammaParetoCDF_eq_cdf {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    gammaParetoCDF a b α β t = cdf (gammaMeasure a b ∗ paretoMeasure β α) t := by
  let _ : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  let _ : IsProbabilityMeasure (paretoMeasure β α) := isProbabilityMeasure_paretoMeasure hβ hα
  have hcont := continuous_gammaParetoConv ha hb hα hβ
  have hint := integrable_gammaParetoConv ha hb hα hβ
  rw [cdf_eq_real, gammaMeasure_conv_paretoMeasure_eq_withDensity ha hb hα hβ, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun τ ↦ gammaParetoConv_nonneg ha hb hα hβ τ)
      hcont.aestronglyMeasurable.restrict]
  have hIic0 : ∫ τ in Iic (0 : ℝ), gammaParetoConv a b α β τ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    exact gammaParetoConv_eq_zero_of_le a b α (mem_Iic.mp hτ |>.trans hβ.le)
  rcases le_or_gt t 0 with ht | ht
  · rw [gammaParetoCDF_eq_zero_of_le a b α hβ.le (ht.trans hβ.le)]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    exact gammaParetoConv_eq_zero_of_le a b α ((mem_Iic.mp hτ).trans (ht.trans hβ.le))
  · rw [← Iic_union_Ioc_eq_Iic ht.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,
      hIic0, zero_add, ← intervalIntegral.integral_of_le ht.le, gammaParetoCDF_def]

/-- `gammaParetoCDF a b α β` is monotone on `ℝ` for positive parameters. -/
theorem monotone_gammaParetoCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Monotone (gammaParetoCDF a b α β) := by
  have heq : gammaParetoCDF a b α β = cdf (gammaMeasure a b ∗ paretoMeasure β α) :=
    funext (gammaParetoCDF_eq_cdf ha hb hα hβ)
  rw [heq]
  exact monotone_cdf _

/-- `gammaParetoCDF a b α β t` is nonnegative for all `t : ℝ` and positive parameters. -/
theorem gammaParetoCDF_nonneg {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 ≤ gammaParetoCDF a b α β t := by
  rw [gammaParetoCDF_eq_cdf ha hb hα hβ t]
  exact cdf_nonneg _ t

/-- `gammaParetoCDF a b α β t` is bounded above by `1` for all `t : ℝ` and positive parameters. -/
theorem gammaParetoCDF_le_one {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    gammaParetoCDF a b α β t ≤ 1 := by
  rw [gammaParetoCDF_eq_cdf ha hb hα hβ t]
  exact cdf_le_one _ t

/-- As `t → ∞`, `gammaParetoCDF a b α β t` converges to `1` (complete eventual drug elimination). -/
theorem tendsto_gammaParetoCDF_atTop {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (gammaParetoCDF a b α β) Filter.atTop (nhds 1) := by
  have heq : gammaParetoCDF a b α β = cdf (gammaMeasure a b ∗ paretoMeasure β α) :=
    funext (gammaParetoCDF_eq_cdf ha hb hα hβ)
  rw [heq]
  exact tendsto_cdf_atTop _

/-- Super-cumulative distribution `ℱ(t) = ∫ τ in 0..t, gammaParetoCDF a b α β τ` of the
gamma–Pareto type I convolution. -/
def gammaParetoSuperCDF (a b α β t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, gammaParetoCDF a b α β τ

/-- Unfolding formula for `gammaParetoSuperCDF`. -/
theorem gammaParetoSuperCDF_def (a b α β t : ℝ) :
    gammaParetoSuperCDF a b α β t = ∫ τ in (0 : ℝ)..t, gammaParetoCDF a b α β τ := by
  rfl

/-- Iterated-integral representation `∫ τ in 0..t, ∫ x in 0..τ, gammaParetoConv a b α β x` of
`gammaParetoSuperCDF`. -/
theorem gammaParetoSuperCDF_eq_iterated_integral (a b α β t : ℝ) :
    gammaParetoSuperCDF a b α β t =
      ∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..τ, gammaParetoConv a b α β x := by
  rfl

/-- For nonnegative delay `0 ≤ β`, the super-cumulative distribution `gammaParetoSuperCDF a b α β t`
vanishes for all `t ≤ β`. -/
theorem gammaParetoSuperCDF_eq_zero_of_le (a b α : ℝ) {β t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ β) :
    gammaParetoSuperCDF a b α β t = 0 := by
  rw [gammaParetoSuperCDF_def]
  have hzero : ∀ τ ∈ Set.uIcc (0 : ℝ) t, gammaParetoCDF a b α β τ = 0 := by
    intro τ hτ
    exact gammaParetoCDF_eq_zero_of_le a b α hβ (hτ.2.trans (max_le hβ ht))
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma continuous_gammaParetoCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (gammaParetoCDF a b α β) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gammaParetoCDF ha hb hα hβ t).continuousAt

/-- Fundamental theorem of calculus for `gammaParetoSuperCDF`: its derivative at every `t` is
`gammaParetoCDF a b α β t`. -/
theorem hasDerivAt_gammaParetoSuperCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (gammaParetoSuperCDF a b α β) (gammaParetoCDF a b α β t) t := by
  have hcont := continuous_gammaParetoCDF ha hb hα hβ
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Pointwise `deriv` identity for `gammaParetoSuperCDF`. -/
theorem deriv_gammaParetoSuperCDF {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    deriv (gammaParetoSuperCDF a b α β) t = gammaParetoCDF a b α β t :=
  (hasDerivAt_gammaParetoSuperCDF ha hb hα hβ t).deriv

/-- Instantaneous disposition half-life `t_{1/2}[f](t) = -ln(2) * (f(t) / f'(t))` of a density or
concentration profile `f`. -/
def dispositionHalfLife (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -Real.log 2 * (f t / deriv f t)

/-- Unfolding formula for `dispositionHalfLife`. -/
theorem dispositionHalfLife_def (f : ℝ → ℝ) (t : ℝ) :
    dispositionHalfLife f t = -Real.log 2 * (f t / deriv f t) := by
  rfl

/-- Drug mass `M(t) = dose * (1 - GPC_F(t))` remaining in the body at time `t` after a single
intravenous bolus `dose` under the GPC type I model. -/
def retainedDrugMass (dose a b α β t : ℝ) : ℝ :=
  dose * (1 - gammaParetoCDF a b α β t)

/-- Unfolding formula for `retainedDrugMass`. -/
theorem retainedDrugMass_def (dose a b α β t : ℝ) :
    retainedDrugMass dose a b α β t = dose * (1 - gammaParetoCDF a b α β t) := by
  rfl

/-- For nonnegative `dose` and positive GPC parameters, `retainedDrugMass` is everywhere
nonnegative. -/
theorem retainedDrugMass_nonneg {dose a b α β : ℝ}
    (hdose : 0 ≤ dose) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 ≤ retainedDrugMass dose a b α β t :=
  mul_nonneg hdose (sub_nonneg.mpr (gammaParetoCDF_le_one ha hb hα hβ t))

/-- For nonnegative `dose` and positive GPC parameters, `retainedDrugMass` never exceeds `dose`. -/
theorem retainedDrugMass_le {dose a b α β : ℝ}
    (hdose : 0 ≤ dose) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    retainedDrugMass dose a b α β t ≤ dose := by
  rw [retainedDrugMass_def]
  have hcdf := gammaParetoCDF_nonneg ha hb hα hβ t
  nlinarith

/-- As `t → ∞`, the single-dose retained drug mass `retainedDrugMass dose a b α β t` converges to
`0`. -/
theorem tendsto_retainedDrugMass_atTop (dose : ℝ) {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (retainedDrugMass dose a b α β) Filter.atTop (nhds 0) := by
  have heq : retainedDrugMass dose a b α β = fun t ↦ dose * (1 - gammaParetoCDF a b α β t) :=
    funext (retainedDrugMass_def dose a b α β)
  have h :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gammaParetoCDF_atTop ha hb hα hβ)).const_mul
      dose
  rw [heq]
  simpa using h

/-- Mean retained drug mass over any nondegenerate dosing interval `[t₁, t₂]` (`t₁ ≠ t₂`), expressed
in closed form via differences of the super-cumulative distribution `gammaParetoSuperCDF`. -/
theorem mean_retainedDrugMass_eq (dose : ℝ) {a b α β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    (∫ τ in t₁..t₂, retainedDrugMass dose a b α β τ) / (t₂ - t₁) =
      dose *
        (1 - (gammaParetoSuperCDF a b α β t₂ - gammaParetoSuperCDF a b α β t₁) / (t₂ - t₁)) := by
  have hcont := continuous_gammaParetoCDF ha hb hα hβ
  have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hint_cdf : ∫ τ in t₁..t₂, gammaParetoCDF a b α β τ =
      gammaParetoSuperCDF a b α β t₂ - gammaParetoSuperCDF a b α β t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_gammaParetoSuperCDF ha hb hα hβ τ) (hcont.intervalIntegrable t₁ t₂)
  simp_rw [retainedDrugMass_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable t₁ t₂),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, hint_cdf]
  field_simp [hsub_ne]

/-- Gurland–Tripathi multiplier `c_n = √((n - 1) / 2) * Γ((n - 1) / 2) * Γ(n / 2)⁻¹` converting
normal sample standard deviation `s` into an unbiased estimator `c_n * s` of population standard
deviation. -/
def unbiasedStdDevFactor (n : ℕ) : ℝ :=
  √(((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) * (Real.Gamma ((n : ℝ) / 2))⁻¹

/-- Unfolding formula for `unbiasedStdDevFactor`. -/
theorem unbiasedStdDevFactor_def (n : ℕ) :
    unbiasedStdDevFactor n =
      √(((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) * (Real.Gamma ((n : ℝ) / 2))⁻¹ := by
  rfl

/-- For `n = 2` normal samples, the expected ratio `(c_2)⁻¹` of sample standard deviation to
population standard deviation equals `√(2 / π)`. -/
theorem inv_unbiasedStdDevFactor_two :
    (unbiasedStdDevFactor 2)⁻¹ = √(2 / Real.pi) := by
  rw [unbiasedStdDevFactor_def]
  have h1 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, Real.Gamma_one_half_eq, Real.Gamma_one, inv_one, mul_one,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_inv]
  congr 1
  field_simp

end Papers.arxiv_2109_04038
