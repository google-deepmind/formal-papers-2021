module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Hao Wang, Jianwei Huang,
   Xiaojun Lin, "Time-of-use Pricing for Energy Storage Investment", arXiv:2112.06358 (v3),
   https://arxiv.org/abs/2112.06358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.LeftRightLim

/-!
# Time-of-Use Pricing for Energy Storage Investment: Stage-II Continuous Model

This module formalizes the system model, Period-2 operational storage dispatch, and Stage-II
storage investment characterization under general demand distributions from Sections III and
IV.A–B.1 of Dongwei Zhao, Hao Wang, Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for
Energy Storage Investment"* (`arXiv:2112.06358v3`), under standard Lean axioms:

1. **Annuity factor and quadratic supply costs** (Section III-A2 and Section III-B2, Eqs. (1)–(3)):
   the daily capital recovery factor `annuityFactor`, hourly quadratic thermal generation cost
   `hourlySupplyCost`, two-period constant-load supply cost `periodSupplyCost`, its quotient
   expansion `periodSupplyCost_eq_div`, nonnegativity `periodSupplyCost_nonneg`, and global
   convexity `convexOn_periodSupplyCost`.
2. **Period-2 operational storage optimization** (Section III-B2, Eqs. (4)–(6)): the daily
   electricity bill `period2Bill`, capacity-and-demand feasible dispatch interval
   `period2Feasible`, optimal operational bill `period2Value`, optimality of `min c dp`
   (`isMinOn_period2Bill_min`), closed-form value `period2Value_eq`, and uniqueness
   `eq_min_of_isMinOn_period2Bill` under a positive peak/off-peak price spread.
3. **General-distribution Stage-II investment and Proposition 1** (Section III-B2 and
   Section IV-B1, Eqs. (7)–(8) and Proposition 1): the Stage-II expected cost `stage2ExpectedCost`,
   its CDF reduction `stage2CdfObjective`, the inverse-transform-sampling identity
   `integral_min_eq_integral_quantile` via `MeasureTheory.Measure.measurePreserving_quantile`,
   the law-pushforward bridge `stage2ExpectedCost_eq_stage2CdfObjective`, complete optimality
   characterizations across all three price-spread regimes (`pDelta < θ`, `θ < pDelta`, and
   `pDelta = θ`) both for random-variable models `(Ω, ℙ, Dp, Do)` and abstract cumulative
   distribution functions `[ProbabilityTheory.IsCdf F]`, support interval bounds, and the
   canonical Stage-II response function `stage2OptCap`.

## Main declarations

* `annuityFactor`, `hourlySupplyCost`, `periodSupplyCost`, `periodSupplyCost_eq_div`,
  `periodSupplyCost_nonneg`, `convexOn_periodSupplyCost`: annuity scaling and quadratic period
  supply cost model.
* `period2Bill`, `period2Feasible`, `period2Value`, `isMinOn_period2Bill_min`,
  `period2Value_eq`, `eq_min_of_isMinOn_period2Bill`: Period-2 operational charge/discharge
  optimization.
* `stage2ExpectedCost`, `stage2CdfObjective`, `integral_min_eq_integral_quantile`,
  `stage2ExpectedCost_eq_stage2CdfObjective`: Stage-II expected cost and CDF/quantile
  representations.
* `isMinOn_stage2CdfObjective_of_lt`, `isMinOn_stage2CdfObjective_of_gt`,
  `mem_Icc_of_isMinOn_stage2CdfObjective_of_gt`, `isMinOn_stage2CdfObjective_of_eq`,
  `isMinOn_stage2CdfObjective_iff_of_eq`, `stage2OptCap`,
  `isMinOn_stage2CdfObjective_stage2OptCap`: abstract-CDF Stage-II investment characterization.
* `isMinOn_stage2ExpectedCost_of_lt`, `stage2ExpectedCost_zero_lt_of_lt`,
  `eq_zero_of_isMinOn_stage2ExpectedCost_of_lt`, `isMinOn_stage2ExpectedCost_of_gt`,
  `mem_Icc_of_isMinOn_stage2ExpectedCost_of_gt`, `genInvCdf_mem_Icc_of_gt`,
  `isMinOn_stage2ExpectedCost_of_eq`, `isMinOn_stage2ExpectedCost_iff_of_eq`,
  `mem_Ici_and_isMinOn_stage2ExpectedCost_iff_of_eq`, `isMinOn_stage2ExpectedCost_stage2OptCap`:
  Proposition 1 for probability-space demand models.

## Source correspondence

* Section III-A2, Eq. (1) in `Appendix.tex`:
  `annuityFactor`, `annuityFactor_def`, `annuityFactor_apply`, `annuityFactor_pos`.
* Section III-B2, Eqs. (2)–(3) in `Appendix.tex`:
  `hourlySupplyCost`, `periodSupplyCost`, `periodSupplyCost_eq_div`, `periodSupplyCost_nonneg`,
  `convexOn_periodSupplyCost`.
* Section III-B2, Eqs. (4)–(6) in `Appendix.tex`:
  `period2Bill`, `period2Feasible`, `period2Value`, `isMinOn_period2Bill_min`,
  `period2Value_eq`, `eq_min_of_isMinOn_period2Bill`.
* Section III-B2, Eqs. (7)–(8) in `Appendix.tex`:
  `stage2ExpectedCost`, `stage2CdfObjective`, `integral_min_eq_integral_quantile`,
  `stage2ExpectedCost_eq_stage2CdfObjective`.
* Section IV-B1, Proposition 1 and Appendix A in
  `Appendix.tex`:
  `isMinOn_stage2ExpectedCost_of_lt`, `stage2ExpectedCost_zero_lt_of_lt`,
  `eq_zero_of_isMinOn_stage2ExpectedCost_of_lt`, `isMinOn_stage2ExpectedCost_of_gt`,
  `mem_Icc_of_isMinOn_stage2ExpectedCost_of_gt`, `genInvCdf_mem_Icc_of_gt`,
  `isMinOn_stage2ExpectedCost_of_eq`, `isMinOn_stage2ExpectedCost_iff_of_eq`,
  `mem_Ici_and_isMinOn_stage2ExpectedCost_iff_of_eq`, `stage2OptCap`,
  `isMinOn_stage2CdfObjective_stage2OptCap`, `isMinOn_stage2ExpectedCost_stage2OptCap`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2112_06358

/-! ### Annuity factor and quadratic supply costs -/

section SupplyCost

/-- Daily capital recovery (annuity) factor converting one-time unit storage investment cost
into a daily cost over `y` years with `Yd` days per year at annual interest rate `r`. -/
noncomputable def annuityFactor (r y Yd : ℝ) : ℝ :=
  (r * (1 + r) ^ y / ((1 + r) ^ y - 1)) * (1 / Yd)

/-- Unfolding lemma for `annuityFactor`. -/
theorem annuityFactor_def (r y Yd : ℝ) :
    annuityFactor r y Yd = (r * (1 + r) ^ y / ((1 + r) ^ y - 1)) * (1 / Yd) :=
  (rfl)

/-- Pointwise evaluation of `annuityFactor`. -/
@[simp, grind =]
theorem annuityFactor_apply (r y Yd : ℝ) :
    annuityFactor r y Yd = (r * (1 + r) ^ y / ((1 + r) ^ y - 1)) * (1 / Yd) :=
  (rfl)

/-- Positivity of `annuityFactor` for positive interest rate, horizon, and days per year. -/
theorem annuityFactor_pos {r y Yd : ℝ} (hr : 0 < r) (hy : 0 < y) (hYd : 0 < Yd) :
    0 < annuityFactor r y Yd := by
  rw [annuityFactor_apply]
  have hpow : 1 < (1 + r) ^ y := Real.one_lt_rpow (by linarith) hy
  have hden : 0 < (1 + r) ^ y - 1 := sub_pos.mpr hpow
  have hnum : 0 < (1 + r) ^ y := zero_lt_one.trans hpow
  positivity

/-- Quadratic hourly energy supply cost `α * p ^ 2 + β * p + γ` at power `p`. -/
noncomputable def hourlySupplyCost (α β γ p : ℝ) : ℝ :=
  α * p ^ 2 + β * p + γ

/-- Unfolding lemma for `hourlySupplyCost`. -/
theorem hourlySupplyCost_def (α β γ p : ℝ) :
    hourlySupplyCost α β γ p = α * p ^ 2 + β * p + γ :=
  (rfl)

/-- Pointwise evaluation of `hourlySupplyCost`. -/
@[simp, grind =]
theorem hourlySupplyCost_apply (α β γ p : ℝ) :
    hourlySupplyCost α β γ p = α * p ^ 2 + β * p + γ :=
  (rfl)

/-- Total supply cost `H * hourlySupplyCost α β γ (L / H)` over a period of `H` hours with
total load `L` under the constant-load-per-period approximation. -/
noncomputable def periodSupplyCost (α β γ H L : ℝ) : ℝ :=
  H * hourlySupplyCost α β γ (L / H)

/-- Unfolding lemma for `periodSupplyCost`. -/
theorem periodSupplyCost_def (α β γ H L : ℝ) :
    periodSupplyCost α β γ H L = H * hourlySupplyCost α β γ (L / H) :=
  (rfl)

/-- Pointwise evaluation of `periodSupplyCost`. -/
@[simp, grind =]
theorem periodSupplyCost_apply (α β γ H L : ℝ) :
    periodSupplyCost α β γ H L = H * hourlySupplyCost α β γ (L / H) :=
  (rfl)

/-- Expanded quadratic form `(α / H) * L ^ 2 + β * L + γ * H` of `periodSupplyCost` when
`H ≠ 0`. -/
theorem periodSupplyCost_eq_div {α β γ H : ℝ} (hH : H ≠ 0) (L : ℝ) :
    periodSupplyCost α β γ H L = (α / H) * L ^ 2 + β * L + γ * H := by
  rw [periodSupplyCost_apply, hourlySupplyCost_apply]
  field_simp

/-- Nonnegativity of `periodSupplyCost` for positive `α, H` and nonnegative `β, γ, L`. -/
theorem periodSupplyCost_nonneg {α β γ H L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hH : 0 < H) (hL : 0 ≤ L) : 0 ≤ periodSupplyCost α β γ H L := by
  rw [periodSupplyCost_eq_div hH.ne']
  positivity

/-- Global convexity of `periodSupplyCost α β γ H` on `Set.univ` for `0 < α` and `0 < H`. -/
theorem convexOn_periodSupplyCost {α β γ H : ℝ} (hα : 0 < α) (hH : 0 < H) :
    ConvexOn ℝ Set.univ (periodSupplyCost α β γ H) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, periodSupplyCost_eq_div hH.ne']
  have hb' : b = 1 - a := by linarith
  have hdiff :
      a * ((α / H) * x ^ 2 + β * x + γ * H) + b * ((α / H) * y ^ 2 + β * y + γ * H) -
        ((α / H) * (a * x + b * y) ^ 2 + β * (a * x + b * y) + γ * H) =
        (α / H) * a * b * (x - y) ^ 2 := by
    rw [hb']
    ring
  have hnonneg : 0 ≤ (α / H) * a * b * (x - y) ^ 2 := by positivity
  linarith

end SupplyCost

/-! ### Period-2 operational storage optimization -/

section Period2

/-- Period-2 daily electricity bill `pp * (dp - s) + po * (dOff + s)` under peak price `pp`,
off-peak price `po`, peak demand `dp`, off-peak demand `dOff`, and charge/discharge `s`. -/
def period2Bill (pp po dp dOff s : ℝ) : ℝ :=
  pp * (dp - s) + po * (dOff + s)

/-- Unfolding lemma for `period2Bill`. -/
theorem period2Bill_def (pp po dp dOff s : ℝ) :
    period2Bill pp po dp dOff s = pp * (dp - s) + po * (dOff + s) :=
  (rfl)

/-- Pointwise evaluation of `period2Bill`. -/
@[simp, grind =]
theorem period2Bill_apply (pp po dp dOff s : ℝ) :
    period2Bill pp po dp dOff s = pp * (dp - s) + po * (dOff + s) :=
  (rfl)

/-- Affine decomposition `pp * dp + po * dOff - (pp - po) * s` of `period2Bill`. -/
theorem period2Bill_eq_sub (pp po dp dOff s : ℝ) :
    period2Bill pp po dp dOff s = pp * dp + po * dOff - (pp - po) * s := by
  rw [period2Bill_apply]
  ring

/-- Feasible Period-2 charge/discharge interval `{s | 0 ≤ s ∧ s ≤ c ∧ s ≤ dp}` bounded by
storage capacity `c` and realized peak demand `dp`. -/
def period2Feasible (c dp : ℝ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ s ≤ c ∧ s ≤ dp}

/-- Unfolding lemma for `period2Feasible`. -/
theorem period2Feasible_def (c dp : ℝ) :
    period2Feasible c dp = {s : ℝ | 0 ≤ s ∧ s ≤ c ∧ s ≤ dp} :=
  (rfl)

/-- Membership characterization for `period2Feasible`. -/
@[simp, grind =]
theorem mem_period2Feasible {c dp s : ℝ} :
    s ∈ period2Feasible c dp ↔ 0 ≤ s ∧ s ≤ c ∧ s ≤ dp :=
  Iff.rfl

/-- Optimal Period-2 operational electricity bill `inf {period2Bill pp po dp dOff s | s ∈
period2Feasible c dp}` for storage capacity `c` and demand realization `(dp, dOff)`. -/
noncomputable def period2Value (pp po dp dOff c : ℝ) : ℝ :=
  sInf (period2Bill pp po dp dOff '' period2Feasible c dp)

/-- Unfolding lemma for `period2Value`. -/
theorem period2Value_def (pp po dp dOff c : ℝ) :
    period2Value pp po dp dOff c = sInf (period2Bill pp po dp dOff '' period2Feasible c dp) :=
  (rfl)

/-- Pointwise evaluation of `period2Value`. -/
@[simp, grind =]
theorem period2Value_apply (pp po dp dOff c : ℝ) :
    period2Value pp po dp dOff c = sInf (period2Bill pp po dp dOff '' period2Feasible c dp) :=
  (rfl)

/-- When `po ≤ pp`, `0 ≤ c`, and `0 ≤ dp`, charging/discharging `min c dp` minimizes
`period2Bill pp po dp dOff` over `period2Feasible c dp`. -/
theorem isMinOn_period2Bill_min {pp po dp dOff c : ℝ} (hpo : po ≤ pp) (hc : 0 ≤ c)
    (hdp : 0 ≤ dp) :
    IsMinOn (period2Bill pp po dp dOff) (period2Feasible c dp) (min c dp) := by
  have hmem : min c dp ∈ period2Feasible c dp :=
    ⟨le_min hc hdp, min_le_left c dp, min_le_right c dp⟩
  rw [isMinOn_iff]
  intro s hs
  rw [mem_period2Feasible] at hs
  rw [period2Bill_eq_sub, period2Bill_eq_sub]
  have hmul : (pp - po) * s ≤ (pp - po) * min c dp :=
    mul_le_mul_of_nonneg_left (le_min hs.2.1 hs.2.2) (sub_nonneg.mpr hpo)
  linarith

/-- Closed-form optimal Period-2 electricity bill
`pp * dp + po * dOff - (pp - po) * min c dp` when `po ≤ pp`, `0 ≤ c`, and `0 ≤ dp`. -/
theorem period2Value_eq {pp po dp dOff c : ℝ} (hpo : po ≤ pp) (hc : 0 ≤ c) (hdp : 0 ≤ dp) :
    period2Value pp po dp dOff c = pp * dp + po * dOff - (pp - po) * min c dp := by
  have hmem : min c dp ∈ period2Feasible c dp :=
    ⟨le_min hc hdp, min_le_left c dp, min_le_right c dp⟩
  have hleast :
      IsLeast (period2Bill pp po dp dOff '' period2Feasible c dp)
        (period2Bill pp po dp dOff (min c dp)) :=
    ⟨Set.mem_image_of_mem _ hmem, by
      rintro _ ⟨s, hs, rfl⟩
      exact isMinOn_period2Bill_min hpo hc hdp hs⟩
  rw [period2Value_apply, hleast.csInf_eq, period2Bill_eq_sub]

/-- Under a strict peak/off-peak spread `po < pp`, `min c dp` is the unique feasible minimizer
of `period2Bill pp po dp dOff` on `period2Feasible c dp`. -/
theorem eq_min_of_isMinOn_period2Bill {pp po dp dOff c s : ℝ} (hpo : po < pp) (hc : 0 ≤ c)
    (hdp : 0 ≤ dp) (hs_mem : s ∈ period2Feasible c dp)
    (hs : IsMinOn (period2Bill pp po dp dOff) (period2Feasible c dp) s) :
    s = min c dp := by
  rw [mem_period2Feasible] at hs_mem
  have hle : s ≤ min c dp := le_min hs_mem.2.1 hs_mem.2.2
  rw [isMinOn_iff] at hs
  have hbill := hs (min c dp) ⟨le_min hc hdp, min_le_left c dp, min_le_right c dp⟩
  rw [period2Bill_eq_sub, period2Bill_eq_sub] at hbill
  have hmul : (pp - po) * min c dp ≤ (pp - po) * s := by linarith
  have hge : min c dp ≤ s := le_of_mul_le_mul_left hmul (sub_pos.mpr hpo)
  exact le_antisymm hle hge

end Period2

/-! ### Stage-II expected cost, quantile representation, and law-pushforward bridge -/

section Stage2Objective

/-- Stage-II expected daily cost `θ * c + 𝔼[period2Value pp po (Dp ω) (Do ω) c]` for storage
capacity `c` under unit daily investment cost `θ` and ToU prices `(pp, po)`. -/
noncomputable def stage2ExpectedCost {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (θ pp po : ℝ) (Dp Do : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c + ∫ ω, period2Value pp po (Dp ω) (Do ω) c ∂ℙ

/-- Unfolding lemma for `stage2ExpectedCost`. -/
theorem stage2ExpectedCost_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (θ pp po : ℝ) (Dp Do : Ω → ℝ) (c : ℝ) :
    stage2ExpectedCost ℙ θ pp po Dp Do c =
      θ * c + ∫ ω, period2Value pp po (Dp ω) (Do ω) c ∂ℙ :=
  (rfl)

/-- Pointwise evaluation of `stage2ExpectedCost`. -/
@[simp, grind =]
theorem stage2ExpectedCost_apply {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (θ pp po : ℝ) (Dp Do : Ω → ℝ) (c : ℝ) :
    stage2ExpectedCost ℙ θ pp po Dp Do c =
      θ * c + ∫ ω, period2Value pp po (Dp ω) (Do ω) c ∂ℙ :=
  (rfl)

/-- Reduced Stage-II capacity objective `θ * c - pDelta * ∫ x, min c x ∂ν` expressed directly
in terms of the Lebesgue–Stieltjes measure `ν` of a cumulative distribution function `F`. -/
noncomputable def stage2CdfObjective (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (θ pDelta c : ℝ) : ℝ :=
  θ * c - pDelta * ∫ x, min c x ∂hF.toStieltjesFunction.measure

/-- Unfolding lemma for `stage2CdfObjective`. -/
theorem stage2CdfObjective_def (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (θ pDelta c : ℝ) :
    stage2CdfObjective F hF θ pDelta c =
      θ * c - pDelta * ∫ x, min c x ∂hF.toStieltjesFunction.measure :=
  (rfl)

/-- Pointwise evaluation of `stage2CdfObjective`. -/
@[simp, grind =]
theorem stage2CdfObjective_apply (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (θ pDelta c : ℝ) :
    stage2CdfObjective F hF θ pDelta c =
      θ * c - pDelta * ∫ x, min c x ∂hF.toStieltjesFunction.measure :=
  (rfl)

/-- Inverse-transform-sampling identity for truncated expectations: for any probability measure `ν`
on `ℝ` with `Integrable id ν`, `0 ≤ᵐ[ν] id`, and `0 ≤ c`,
`∫ x, min c x ∂ν = ∫ u in Set.Ioo (0 : ℝ) 1, min c (ν.quantile u)`. -/
theorem integral_min_eq_integral_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hInt : Integrable id ν) (hNonneg : 0 ≤ᵐ[ν] id) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, min c x ∂ν = ∫ u in Set.Ioo (0 : ℝ) 1, min c (ν.quantile u) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ min c x) ν :=
    (continuous_const.min continuous_id).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ ↦ min c x) ν := by
    refine hInt.mono' hmeas (hNonneg.mono fun x hx ↦ ?_)
    have hx' : 0 ≤ x := hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_min hc hx'), id_eq]
    exact min_le_right c x
  have hmp := Measure.measurePreserving_quantile ν
  have hint_map : Integrable (fun x : ℝ ↦ min c x)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map ν.quantile) :=
    hmp.map_eq.symm ▸ hint
  rw [← integral_map (Measure.measurable_quantile ν).aemeasurable
    hint_map.aestronglyMeasurable, hmp.map_eq]

private lemma integrable_min_of_ae_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hNonneg : ∀ᵐ x ∂ν, 0 ≤ x) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ ↦ min c x) ν := by
  refine Integrable.of_bound (continuous_const.min continuous_id).aestronglyMeasurable c ?_
  filter_upwards [hNonneg] with x hx
  rw [Real.norm_of_nonneg (le_min hc hx)]
  exact min_le_left c x

private lemma ae_ge_of_cdf_eq_zero (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F) (d : ℝ)
    (hFd : ∀ x < d, F x = 0) :
    ∀ᵐ x ∂hF.toStieltjesFunction.measure, d ≤ x := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hlim : leftLim (cdf ν) d = 0 := by
    have hfun : (cdf ν : ℝ → ℝ) = F := hF.cdf_measure
    rw [hfun]
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (sub_one_lt d)] with x hx
    exact (hFd x hx.2).symm
  have hreal : ν.real (Set.Iio d) = 0 := by
    rw [← Measure.leftLim_cdf ν d, hlim]
  have hmeas0 : ν (Set.Iio d) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hreal
  refine ae_iff.mpr ?_
  have hset : {x : ℝ | ¬ d ≤ x} = Set.Iio d := by
    ext x
    exact not_le
  rwa [hset]

private lemma ae_le_of_cdf_eq_one (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F) (d : ℝ)
    (hFd : F d = 1) :
    ∀ᵐ x ∂hF.toStieltjesFunction.measure, x ≤ d := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hreal : ν.real (Set.Ioi d) = 0 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf ν d]
    have hfun : (cdf ν : ℝ → ℝ) = F := hF.cdf_measure
    rw [hfun, hFd, sub_self]
  have hmeas0 : ν (Set.Ioi d) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hreal
  refine ae_iff.mpr ?_
  have hset : {x : ℝ | ¬ x ≤ d} = Set.Ioi d := by
    ext x
    exact not_le
  rwa [hset]

private lemma integral_min_eq_self_of_ae_ge (ν : Measure ℝ) [IsProbabilityMeasure ν] {c : ℝ}
    (hge : ∀ᵐ x ∂ν, c ≤ x) :
    ∫ x : ℝ, min c x ∂ν = c := by
  have hae : (fun x : ℝ ↦ min c x) =ᵐ[ν] fun _ ↦ c := hge.mono fun _ hx ↦ min_eq_left hx
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma integral_min_le_self (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hNonneg : ∀ᵐ x ∂ν, 0 ≤ x) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, min c x ∂ν ≤ c := by
  have hint : Integrable (fun x : ℝ ↦ min c x) ν := integrable_min_of_ae_nonneg ν hNonneg hc
  have hle : ∫ x : ℝ, min c x ∂ν ≤ ∫ _ : ℝ, c ∂ν :=
    integral_mono hint (integrable_const c) fun x ↦ min_le_left c x
  simpa [integral_const, probReal_univ, one_smul] using hle

private lemma cdf_map_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {Dp : Ω → ℝ} (hDp_meas : AEMeasurable Dp ℙ) {d : ℝ}
    (hDp_ge : ∀ ω, d ≤ Dp ω) {x : ℝ} (hx : x < d) :
    ProbabilityTheory.cdf (ℙ.map Dp) x = 0 := by
  rw [Measure.cdf_map ℙ Dp hDp_meas x]
  have hpre : Dp ⁻¹' Set.Iic x = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ (hx.trans_le (hDp_ge ω)).not_ge hω
  rw [hpre, measureReal_empty]

private lemma cdf_map_eq_one_of_le {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {Dp : Ω → ℝ} (hDp_meas : AEMeasurable Dp ℙ) {d : ℝ}
    (hDp_le : ∀ ω, Dp ω ≤ d) :
    ProbabilityTheory.cdf (ℙ.map Dp) d = 1 := by
  rw [Measure.cdf_map ℙ Dp hDp_meas d]
  have hpre : Dp ⁻¹' Set.Iic d = Set.univ := eq_univ_of_forall fun ω ↦ hDp_le ω
  rw [hpre, probReal_univ]

/-- Law-pushforward bridge relating `stage2ExpectedCost` on `(Ω, ℙ, Dp, Do)` to
`stage2CdfObjective` evaluated at the peak-demand CDF `ProbabilityTheory.cdf (ℙ.map Dp)`. -/
theorem stage2ExpectedCost_eq_stage2CdfObjective {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (θ pp po : ℝ) (Dp Do : Ω → ℝ)
    (hpo : po ≤ pp) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) {c : ℝ} (hc : 0 ≤ c) :
    stage2ExpectedCost ℙ θ pp po Dp Do c =
      pp * (∫ ω, Dp ω ∂ℙ) + po * (∫ ω, Do ω ∂ℙ) +
        stage2CdfObjective (ProbabilityTheory.cdf (ℙ.map Dp))
          (ProbabilityTheory.isCdf_cdf (ℙ.map Dp)) θ (pp - po) c := by
  let ν := ℙ.map Dp
  let hF := ProbabilityTheory.isCdf_cdf ν
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hDp_int.aemeasurable).mpr inferInstance
  have hmeas_eq : hF.toStieltjesFunction.measure = ν := by
    have hst : hF.toStieltjesFunction = cdf ν := by
      ext x
      rw [hF.coe_toStieltjesFunction]
    rw [hst, ProbabilityTheory.measure_cdf ν]
  have hint_min : Integrable (fun ω ↦ min c (Dp ω)) ℙ := by
    refine hDp_int.mono'
      ((continuous_const.min continuous_id).aestronglyMeasurable.comp_aemeasurable
        hDp_int.aemeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_min hc (hDp_nonneg ω))]
    exact min_le_right c (Dp ω)
  have hint_map : ∫ x, min c x ∂hF.toStieltjesFunction.measure = ∫ ω, min c (Dp ω) ∂ℙ := by
    rw [hmeas_eq]
    exact integral_map hDp_int.aemeasurable
      (continuous_const.min continuous_id).aestronglyMeasurable
  have hint_val :
      ∫ ω, period2Value pp po (Dp ω) (Do ω) c ∂ℙ =
        pp * (∫ ω, Dp ω ∂ℙ) + po * (∫ ω, Do ω ∂ℙ) -
          (pp - po) * ∫ ω, min c (Dp ω) ∂ℙ := by
    have hcongr :
        (fun ω ↦ period2Value pp po (Dp ω) (Do ω) c) =
          fun ω ↦ pp * Dp ω + po * Do ω - (pp - po) * min c (Dp ω) :=
      funext fun ω ↦ period2Value_eq hpo hc (hDp_nonneg ω)
    have hlin : Integrable (fun ω ↦ pp * Dp ω + po * Do ω) ℙ :=
      (hDp_int.const_mul pp).add (hDo_int.const_mul po)
    rw [hcongr, integral_sub hlin (hint_min.const_mul (pp - po)),
      integral_add (hDp_int.const_mul pp) (hDo_int.const_mul po),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [stage2ExpectedCost_apply, stage2CdfObjective_apply, hint_val, hint_map]
  ring

end Stage2Objective

/-! ### Proposition 1: General-distribution Stage-II optimal capacity -/

section Proposition1

/-- Abstract-CDF Stage-II optimality when `pDelta ≤ θ`: zero capacity `0` minimizes
`stage2CdfObjective F hF θ pDelta` over `Set.Ici 0`. -/
theorem isMinOn_stage2CdfObjective_of_le {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta : ℝ} (hF0 : ∀ x < 0, F x = 0) (hp0 : 0 ≤ pDelta) (hp : pDelta ≤ θ) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) 0 := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := ae_ge_of_cdf_eq_zero F hF 0 hF0
  have hzero : stage2CdfObjective F hF θ pDelta 0 = 0 := by
    rw [stage2CdfObjective_apply, integral_min_eq_self_of_ae_ge ν hnonneg]
    ring
  rw [isMinOn_iff]
  intro c hc
  rw [mem_Ici] at hc
  rw [hzero, stage2CdfObjective_apply]
  have hint_le : ∫ x : ℝ, min c x ∂ν ≤ c := integral_min_le_self ν hnonneg hc
  have hmul : pDelta * ∫ x : ℝ, min c x ∂ν ≤ pDelta * c :=
    mul_le_mul_of_nonneg_left hint_le hp0
  nlinarith

/-- Abstract-CDF Stage-II optimality when `pDelta < θ`: zero capacity `0` minimizes
`stage2CdfObjective F hF θ pDelta` over `Set.Ici 0`. -/
theorem isMinOn_stage2CdfObjective_of_lt {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta : ℝ} (hF0 : ∀ x < 0, F x = 0) (hp0 : 0 ≤ pDelta) (hp : pDelta < θ) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) 0 :=
  isMinOn_stage2CdfObjective_of_le hF0 hp0 hp.le

/-- Strict suboptimality of positive capacities `c > 0` in `stage2CdfObjective` when
`pDelta < θ`. -/
theorem stage2CdfObjective_zero_lt_of_lt {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta : ℝ} (hF0 : ∀ x < 0, F x = 0) (hp0 : 0 ≤ pDelta) (hp : pDelta < θ)
    {c : ℝ} (hc : 0 < c) :
    stage2CdfObjective F hF θ pDelta 0 < stage2CdfObjective F hF θ pDelta c := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := ae_ge_of_cdf_eq_zero F hF 0 hF0
  have hzero : stage2CdfObjective F hF θ pDelta 0 = 0 := by
    rw [stage2CdfObjective_apply, integral_min_eq_self_of_ae_ge ν hnonneg]
    ring
  rw [hzero, stage2CdfObjective_apply]
  have hint_le : ∫ x : ℝ, min c x ∂ν ≤ c := integral_min_le_self ν hnonneg hc.le
  have hmul : pDelta * ∫ x : ℝ, min c x ∂ν ≤ pDelta * c :=
    mul_le_mul_of_nonneg_left hint_le hp0
  nlinarith

private lemma genInvCdf_nonneg_of_eq_zero {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ ProbabilityTheory.genInvCdf F u := by
  by_contra! hneg
  have hle := hF.le_genInvCdf_of_lt hu1 (x := ProbabilityTheory.genInvCdf F u / 2)
    (by rw [hF0 _ (by linarith)]; exact hu0)
  linarith

/-- Abstract-CDF Stage-II optimality when `θ < pDelta`: the lower generalized inverse quantile
`ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta)` minimizes `stage2CdfObjective F hF θ pDelta`
over `Set.Ici 0`. -/
theorem isMinOn_stage2CdfObjective_of_gt {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta : ℝ} (hF0 : ∀ x < 0, F x = 0) (hθ : 0 < θ) (hp : θ < pDelta) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0)
      (ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta)) := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := ae_ge_of_cdf_eq_zero F hF 0 hF0
  have hp_pos : 0 < pDelta := hθ.trans hp
  let u : ℝ := (pDelta - θ) / pDelta
  have hu0 : 0 < u := div_pos (sub_pos.mpr hp) hp_pos
  have hu1 : u < 1 := (div_lt_one hp_pos).mpr (sub_lt_self pDelta hθ)
  let cStar : ℝ := ProbabilityTheory.genInvCdf F u
  have hcStar_nonneg : 0 ≤ cStar := genInvCdf_nonneg_of_eq_zero hF hF0 hu0 hu1
  have hint_cStar : Integrable (fun x : ℝ ↦ min cStar x) ν :=
    integrable_min_of_ae_nonneg ν hnonneg hcStar_nonneg
  have hθ_eq : θ = pDelta * (1 - u) := by
    dsimp [u]
    field_simp
    ring
  rw [isMinOn_iff]
  intro c hc
  rw [mem_Ici] at hc
  have hint_c : Integrable (fun x : ℝ ↦ min c x) ν := integrable_min_of_ae_nonneg ν hnonneg hc
  have hbound : ∫ x : ℝ, (min c x - min cStar x) ∂ν ≤ (1 - u) * (c - cStar) := by
    rcases le_total c cStar with hcc | hcc
    · have hpt : ∀ x : ℝ,
          (cStar - c) * (Set.Ici cStar).indicator (1 : ℝ → ℝ) x ≤ min cStar x - min c x := by
        intro x
        by_cases hx : x ∈ Set.Ici cStar
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          rw [mem_Ici] at hx
          rw [min_eq_left hx, min_eq_left (hcc.trans hx)]
        · rw [Set.indicator_of_notMem hx, mul_zero]
          exact sub_nonneg.mpr (min_le_min_right x hcc)
      have hint_g : Integrable (fun x : ℝ ↦ (cStar - c) * (Set.Ici cStar).indicator 1 x) ν :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul (cStar - c)
      have hsub_int : Integrable (fun x : ℝ ↦ min cStar x - min c x) ν := hint_cStar.sub hint_c
      have hint_le := integral_mono hint_g hsub_int hpt
      rw [integral_const_mul, integral_indicator_one measurableSet_Ici] at hint_le
      have hprob_le : 1 - u ≤ ν.real (Set.Ici cStar) := by
        rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
        have hq : ν.real (Set.Iio cStar) ≤ u := by
          dsimp only [cStar]
          rw [← hF.quantile_measure u]
          exact Measure.measureReal_Iio_quantile_le ν hu0
        linarith
      have hmul : (1 - u) * (cStar - c) ≤ ν.real (Set.Ici cStar) * (cStar - c) :=
        mul_le_mul_of_nonneg_right hprob_le (sub_nonneg.mpr hcc)
      have hsub_neg :
          ∫ x : ℝ, (min c x - min cStar x) ∂ν = -∫ x : ℝ, (min cStar x - min c x) ∂ν := by
        rw [← integral_neg]
        congr 1
        ext x
        ring
      have hle_neg : (1 - u) * (cStar - c) ≤ -∫ x : ℝ, (min c x - min cStar x) ∂ν := by
        rw [hsub_neg]
        linarith [mul_comm (1 - u) (cStar - c)]
      calc
        ∫ x : ℝ, (min c x - min cStar x) ∂ν ≤ -((1 - u) * (cStar - c)) := by linarith
        _ = (1 - u) * (c - cStar) := by ring
    · have hpt : ∀ x : ℝ,
          min c x - min cStar x ≤ (c - cStar) * (Set.Ioi cStar).indicator (1 : ℝ → ℝ) x := by
        intro x
        by_cases hx : x ∈ Set.Ioi cStar
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          rw [mem_Ioi] at hx
          rw [min_eq_left hx.le]
          linarith [min_le_left c x]
        · rw [Set.indicator_of_notMem hx, mul_zero]
          rw [mem_Ioi, not_lt] at hx
          rw [min_eq_right hx, min_eq_right (hx.trans hcc), sub_self]
      have hint_h : Integrable (fun x : ℝ ↦ (c - cStar) * (Set.Ioi cStar).indicator 1 x) ν :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul (c - cStar)
      have hsub_int : Integrable (fun x : ℝ ↦ min c x - min cStar x) ν := hint_c.sub hint_cStar
      have hint_le := integral_mono hsub_int hint_h hpt
      rw [integral_const_mul, integral_indicator_one measurableSet_Ioi] at hint_le
      have hprob_le : ν.real (Set.Ioi cStar) ≤ 1 - u := by
        rw [Measure.measureReal_Ioi_eq_one_sub_cdf ν cStar]
        have hfun : (cdf ν : ℝ → ℝ) = F := hF.cdf_measure
        rw [hfun]
        exact sub_le_sub_left (hF.le_apply_genInvCdf hu1) 1
      have hmul : (c - cStar) * ν.real (Set.Ioi cStar) ≤ (c - cStar) * (1 - u) :=
        mul_le_mul_of_nonneg_left hprob_le (sub_nonneg.mpr hcc)
      calc
        ∫ x : ℝ, (min c x - min cStar x) ∂ν ≤ (c - cStar) * (1 - u) := hint_le.trans hmul
        _ = (1 - u) * (c - cStar) := by ring
  change stage2CdfObjective F hF θ pDelta cStar ≤ stage2CdfObjective F hF θ pDelta c
  rw [stage2CdfObjective_apply, stage2CdfObjective_apply]
  change θ * cStar - pDelta * ∫ x : ℝ, min cStar x ∂ν ≤ θ * c - pDelta * ∫ x : ℝ, min c x ∂ν
  have hint_eq : ∫ x : ℝ, min c x ∂ν - ∫ x : ℝ, min cStar x ∂ν =
      ∫ x : ℝ, (min c x - min cStar x) ∂ν :=
    (integral_sub hint_c hint_cStar).symm
  have hdiff :
      (θ * c - pDelta * ∫ x : ℝ, min c x ∂ν) - (θ * cStar - pDelta * ∫ x : ℝ, min cStar x ∂ν) =
        pDelta * ((1 - u) * (c - cStar) - ∫ x : ℝ, (min c x - min cStar x) ∂ν) := by
    rw [← hint_eq, hθ_eq]
    ring
  have hpos_diff :
      0 ≤ pDelta * ((1 - u) * (c - cStar) - ∫ x : ℝ, (min c x - min cStar x) ∂ν) :=
    mul_nonneg hp_pos.le (sub_nonneg.mpr hbound)
  linarith

/-- Support bounds for any nonnegative minimizer of `stage2CdfObjective` when `θ < pDelta` and
the distribution is supported on `[dMin, dMax]`. -/
theorem mem_Icc_of_isMinOn_stage2CdfObjective_of_gt {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta dMin dMax cStar : ℝ} (hdMin : 0 ≤ dMin) (hd : dMin ≤ dMax)
    (hFdMin : ∀ x < dMin, F x = 0) (hFdMax : F dMax = 1)
    (hθ : 0 < θ) (hp : θ < pDelta)
    (hcStar : IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) cStar) :
    cStar ∈ Set.Icc dMin dMax := by
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hge : ∀ᵐ x ∂ν, dMin ≤ x := ae_ge_of_cdf_eq_zero F hF dMin hFdMin
  have hle : ∀ᵐ x ∂ν, x ≤ dMax := ae_le_of_cdf_eq_one F hF dMax hFdMax
  rw [isMinOn_iff] at hcStar
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hmin_c : ∫ x : ℝ, min cStar x ∂ν = cStar :=
      integral_min_eq_self_of_ae_ge ν (hge.mono fun _ hx ↦ hlt.le.trans hx)
    have hmin_d : ∫ x : ℝ, min dMin x ∂ν = dMin := integral_min_eq_self_of_ae_ge ν hge
    have hobj := hcStar dMin hdMin
    rw [stage2CdfObjective_apply, stage2CdfObjective_apply, hmin_c, hmin_d] at hobj
    nlinarith
  · by_contra! hgt
    have hae_eq : (fun x : ℝ ↦ min cStar x) =ᵐ[ν] fun x ↦ min dMax x := by
      filter_upwards [hle] with x hx
      rw [min_eq_right (hx.trans hgt.le), min_eq_right hx]
    have hint_eq : ∫ x : ℝ, min cStar x ∂ν = ∫ x : ℝ, min dMax x ∂ν := integral_congr_ae hae_eq
    have hobj := hcStar dMax (hdMin.trans hd)
    rw [stage2CdfObjective_apply, stage2CdfObjective_apply, hint_eq] at hobj
    nlinarith

/-- Abstract-CDF Stage-II optimality at the threshold `pDelta = θ`: every `c ∈ Set.Icc 0 dMin`
minimizes `stage2CdfObjective F hF θ pDelta` over `Set.Ici 0`. -/
theorem isMinOn_stage2CdfObjective_of_eq {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta dMin c : ℝ} (hdMin : 0 ≤ dMin) (hFdMin : ∀ x < dMin, F x = 0)
    (hθ : 0 < θ) (hp : pDelta = θ) (hc : c ∈ Set.Icc 0 dMin) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) c := by
  subst pDelta
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hge : ∀ᵐ x ∂ν, dMin ≤ x := ae_ge_of_cdf_eq_zero F hF dMin hFdMin
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := hge.mono fun _ hx ↦ hdMin.trans hx
  have hmin_c : ∫ x : ℝ, min c x ∂ν = c :=
    integral_min_eq_self_of_ae_ge ν (hge.mono fun _ hx ↦ hc.2.trans hx)
  have hval_c : stage2CdfObjective F hF θ θ c = 0 := by
    rw [stage2CdfObjective_apply, hmin_c]
    ring
  rw [isMinOn_iff]
  intro y hy
  rw [mem_Ici] at hy
  rw [hval_c, stage2CdfObjective_apply]
  have hint_le : ∫ x : ℝ, min y x ∂ν ≤ y := integral_min_le_self ν hnonneg hy
  nlinarith

/-- Exact characterization of nonnegative minimizers of `stage2CdfObjective` at `pDelta = θ`
when `dMin` is the lower endpoint of support (`∀ t > dMin, 0 < F t`). -/
theorem isMinOn_stage2CdfObjective_iff_of_eq {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta dMin c : ℝ} (hdMin : 0 ≤ dMin) (hFdMin : ∀ x < dMin, F x = 0)
    (hpos : ∀ t > dMin, 0 < F t) (hθ : 0 < θ) (hp : pDelta = θ) (hc : 0 ≤ c) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) c ↔ c ∈ Set.Icc 0 dMin := by
  refine ⟨fun hmin ↦ ⟨hc, ?_⟩, isMinOn_stage2CdfObjective_of_eq hdMin hFdMin hθ hp⟩
  subst pDelta
  let ν := hF.toStieltjesFunction.measure
  have hprob : IsProbabilityMeasure ν := hF.isProbabilityMeasure_measure
  have hge : ∀ᵐ x ∂ν, dMin ≤ x := ae_ge_of_cdf_eq_zero F hF dMin hFdMin
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ x := hge.mono fun _ hx ↦ hdMin.trans hx
  by_contra! hgt
  have h0 : stage2CdfObjective F hF θ θ 0 = 0 := by
    rw [stage2CdfObjective_apply, integral_min_eq_self_of_ae_ge ν hnonneg]
    ring
  rw [isMinOn_iff] at hmin
  have hle0 := hmin 0 (le_refl (0 : ℝ))
  rw [h0, stage2CdfObjective_apply] at hle0
  have hint_c : Integrable (fun x : ℝ ↦ min c x) ν := integrable_min_of_ae_nonneg ν hnonneg hc
  have hint_diff : ∫ x : ℝ, (c - min c x) ∂ν = 0 := by
    have hint_const : Integrable (fun _ : ℝ ↦ c) ν := integrable_const c
    rw [integral_sub hint_const hint_c, integral_const, probReal_univ, one_smul]
    have hint_le : ∫ x : ℝ, min c x ∂ν ≤ c := integral_min_le_self ν hnonneg hc
    nlinarith
  have hae_zero : (fun x : ℝ ↦ c - min c x) =ᵐ[ν] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left c x))
      ((integrable_const c).sub hint_c)]
    exact hint_diff
  have hae_ge : ∀ᵐ x ∂ν, c ≤ x := by
    filter_upwards [hae_zero] with x hx
    have hsub : c - min c x = 0 := hx
    exact min_eq_left_iff.mp (by linarith)
  obtain ⟨t, hdt, htc⟩ := exists_between hgt
  have hcdf_zero : cdf ν t = 0 :=
    Measure.cdf_eq_zero_of_ae_lt ν (hae_ge.mono fun _ hx ↦ htc.trans_le hx)
  have hfun : (cdf ν : ℝ → ℝ) = F := hF.cdf_measure
  have hFt : F t = 0 := by rw [← hfun]; exact hcdf_zero
  exact (hpos t hdt).ne' hFt

/-- Canonical Stage-II optimal capacity response `stage2OptCap F θ pDelta`: `0` when
`pDelta ≤ θ`, and `ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta)` when `θ < pDelta`. -/
noncomputable def stage2OptCap (F : ℝ → ℝ) (θ pDelta : ℝ) : ℝ :=
  if pDelta ≤ θ then 0 else ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta)

/-- Unfolding lemma for `stage2OptCap`. -/
theorem stage2OptCap_def (F : ℝ → ℝ) (θ pDelta : ℝ) :
    stage2OptCap F θ pDelta =
      if pDelta ≤ θ then 0 else ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta) :=
  (rfl)

/-- Pointwise evaluation of `stage2OptCap`. -/
@[simp, grind =]
theorem stage2OptCap_apply (F : ℝ → ℝ) (θ pDelta : ℝ) :
    stage2OptCap F θ pDelta =
      if pDelta ≤ θ then 0 else ProbabilityTheory.genInvCdf F ((pDelta - θ) / pDelta) :=
  (rfl)

/-- Unified Stage-II optimality of `stage2OptCap F θ pDelta` for `stage2CdfObjective` across all
nonnegative price spreads `0 ≤ pDelta`. -/
theorem isMinOn_stage2CdfObjective_stage2OptCap {F : ℝ → ℝ} [hF : ProbabilityTheory.IsCdf F]
    {θ pDelta : ℝ} (hF0 : ∀ x < 0, F x = 0) (hθ : 0 < θ) (hp0 : 0 ≤ pDelta) :
    IsMinOn (stage2CdfObjective F hF θ pDelta) (Set.Ici 0) (stage2OptCap F θ pDelta) := by
  rw [stage2OptCap_apply]
  split_ifs with hp
  · exact isMinOn_stage2CdfObjective_of_le hF0 hp0 hp
  · exact isMinOn_stage2CdfObjective_of_gt hF0 hθ (lt_of_not_ge hp)

private lemma isMinOn_Ici_add_const_iff {f g : ℝ → ℝ} (K : ℝ)
    (hfg : ∀ c ∈ Set.Ici (0 : ℝ), f c = K + g c) {c : ℝ} (hc : 0 ≤ c) :
    IsMinOn f (Set.Ici 0) c ↔ IsMinOn g (Set.Ici 0) c := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have h := hmin y hy
    rw [hfg c hc, hfg y hy] at h
    linarith
  · rw [hfg c hc, hfg y hy]
    linarith [hmin y hy]

/-- Stage-II optimality under `pp - po < θ`: when the peak/off-peak price spread is strictly below
the daily unit storage cost, zero storage capacity `0` minimizes
`stage2ExpectedCost ℙ θ pp po Dp Do` over `Set.Ici 0`. -/
theorem isMinOn_stage2ExpectedCost_of_lt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po : ℝ} {Dp Do : Ω → ℝ}
    (hpo : po ≤ pp) (hp : pp - po < θ) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) :
    IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) 0 := by
  have hmin := isMinOn_stage2CdfObjective_of_lt
    (F := ⇑(ProbabilityTheory.cdf (ℙ.map Dp)))
    (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_nonneg hx)
    (sub_nonneg.mpr hpo) hp
  exact (isMinOn_Ici_add_const_iff _
    (fun _ hc ↦ stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg
      hDp_int hDo_int hc)
    (le_refl (0 : ℝ))).mpr hmin

/-- Strict suboptimality of any positive capacity `c > 0` under `pp - po < θ`. -/
theorem stage2ExpectedCost_zero_lt_of_lt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po : ℝ} {Dp Do : Ω → ℝ}
    (hpo : po ≤ pp) (hp : pp - po < θ) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) {c : ℝ} (hc : 0 < c) :
    stage2ExpectedCost ℙ θ pp po Dp Do 0 < stage2ExpectedCost ℙ θ pp po Dp Do c := by
  rw [stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg hDp_int hDo_int
      (le_refl (0 : ℝ)),
    stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg hDp_int hDo_int hc.le]
  have hlt := stage2CdfObjective_zero_lt_of_lt
    (F := ⇑(ProbabilityTheory.cdf (ℙ.map Dp)))
    (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_nonneg hx)
    (sub_nonneg.mpr hpo) hp hc
  linarith

/-- Uniqueness of the zero capacity minimizer on `Set.Ici 0` when `pp - po < θ`. -/
theorem eq_zero_of_isMinOn_stage2ExpectedCost_of_lt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po : ℝ} {Dp Do : Ω → ℝ}
    (hpo : po ≤ pp) (hp : pp - po < θ) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) {c : ℝ} (hc_nonneg : 0 ≤ c)
    (hc : IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) c) :
    c = 0 := by
  by_contra! hne
  have hlt := stage2ExpectedCost_zero_lt_of_lt ℙ hpo hp hDp_nonneg hDp_int hDo_int
    (lt_of_le_of_ne hc_nonneg (Ne.symm hne))
  rw [isMinOn_iff] at hc
  exact hlt.not_ge (hc 0 (le_refl (0 : ℝ)))

/-- Stage-II optimality under `θ < pp - po`: when the peak/off-peak price spread strictly exceeds
the daily unit storage cost, the generalized inverse quantile
`ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ℙ.map Dp)) ((pp - po - θ) / (pp - po))`
minimizes `stage2ExpectedCost ℙ θ pp po Dp Do` over `Set.Ici 0`. -/
theorem isMinOn_stage2ExpectedCost_of_gt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hpo : po ≤ pp) (hp : θ < pp - po) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) :
    IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0)
      (ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ℙ.map Dp))
        ((pp - po - θ) / (pp - po))) := by
  let F := ProbabilityTheory.cdf (ℙ.map Dp)
  let hF := ProbabilityTheory.isCdf_cdf (ℙ.map Dp)
  have hF0 : ∀ x < 0, F x = 0 :=
    fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_nonneg hx
  have hp_pos : 0 < pp - po := hθ.trans hp
  have hu0 : 0 < (pp - po - θ) / (pp - po) := div_pos (sub_pos.mpr hp) hp_pos
  have hu1 : (pp - po - θ) / (pp - po) < 1 :=
    (div_lt_one hp_pos).mpr (sub_lt_self (pp - po) hθ)
  have hcStar_nonneg : 0 ≤ ProbabilityTheory.genInvCdf F ((pp - po - θ) / (pp - po)) :=
    genInvCdf_nonneg_of_eq_zero hF hF0 hu0 hu1
  have hmin := isMinOn_stage2CdfObjective_of_gt (F := ⇑F) hF0 hθ hp
  exact (isMinOn_Ici_add_const_iff _
    (fun _ hc ↦ stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg
      hDp_int hDo_int hc)
    hcStar_nonneg).mpr hmin

/-- Support interval bounds `[dMin, dMax]` for any nonnegative minimizer of `stage2ExpectedCost`
when `θ < pp - po` and peak demand satisfies `∀ ω, dMin ≤ Dp ω ∧ Dp ω ≤ dMax`. -/
theorem mem_Icc_of_isMinOn_stage2ExpectedCost_of_gt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po dMin dMax cStar : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hpo : po ≤ pp) (hp : θ < pp - po) (hdMin : 0 ≤ dMin)
    (hDp_range : ∀ ω, dMin ≤ Dp ω ∧ Dp ω ≤ dMax)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) (hcStar_nonneg : 0 ≤ cStar)
    (hcStar : IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) cStar) :
    cStar ∈ Set.Icc dMin dMax := by
  have hne : Nonempty Ω := by
    by_contra! h
    exact IsProbabilityMeasure.ne_zero ℙ (Measure.eq_zero_of_isEmpty ℙ)
  obtain ⟨ω₀⟩ := hne
  have hd : dMin ≤ dMax := (hDp_range ω₀).1.trans (hDp_range ω₀).2
  have hDp_nonneg : ∀ ω, 0 ≤ Dp ω := fun ω ↦ hdMin.trans (hDp_range ω).1
  have hmin_cdf := (isMinOn_Ici_add_const_iff _
    (fun _ hc ↦ stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg
      hDp_int hDo_int hc)
    hcStar_nonneg).mp hcStar
  exact mem_Icc_of_isMinOn_stage2CdfObjective_of_gt hdMin hd
    (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable (fun ω ↦ (hDp_range ω).1) hx)
    (cdf_map_eq_one_of_le ℙ hDp_int.aemeasurable fun ω ↦ (hDp_range ω).2)
    hθ hp hmin_cdf

/-- Support interval containment `dMin ≤ c* ∧ c* ≤ dMax` for the canonical quantile solution
`c* = ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ℙ.map Dp)) ((pp - po - θ) / (pp - po))`
when `θ < pp - po` and `∀ ω, dMin ≤ Dp ω ∧ Dp ω ≤ dMax`. -/
theorem genInvCdf_mem_Icc_of_gt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po dMin dMax : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hpo : po ≤ pp) (hp : θ < pp - po) (hdMin : 0 ≤ dMin)
    (hDp_range : ∀ ω, dMin ≤ Dp ω ∧ Dp ω ≤ dMax)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) :
    ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ℙ.map Dp))
      ((pp - po - θ) / (pp - po)) ∈ Set.Icc dMin dMax := by
  have hDp_nonneg : ∀ ω, 0 ≤ Dp ω := fun ω ↦ hdMin.trans (hDp_range ω).1
  have hp_pos : 0 < pp - po := hθ.trans hp
  have hu0 : 0 < (pp - po - θ) / (pp - po) := div_pos (sub_pos.mpr hp) hp_pos
  have hu1 : (pp - po - θ) / (pp - po) < 1 :=
    (div_lt_one hp_pos).mpr (sub_lt_self (pp - po) hθ)
  have hc_nonneg :
      0 ≤ ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf (ℙ.map Dp))
        ((pp - po - θ) / (pp - po)) :=
    genInvCdf_nonneg_of_eq_zero (ProbabilityTheory.isCdf_cdf (ℙ.map Dp))
      (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_nonneg hx) hu0 hu1
  exact mem_Icc_of_isMinOn_stage2ExpectedCost_of_gt ℙ hθ hpo hp hdMin hDp_range hDp_int hDo_int
    hc_nonneg (isMinOn_stage2ExpectedCost_of_gt ℙ hθ hpo hp hDp_nonneg hDp_int hDo_int)

/-- Stage-II optimality at the threshold `pp - po = θ`: when the price spread equals the daily
unit storage cost and `∀ ω, dMin ≤ Dp ω` (`0 ≤ dMin`), every capacity `c ∈ Set.Icc 0 dMin`
minimizes `stage2ExpectedCost ℙ θ pp po Dp Do` over `Set.Ici 0`. -/
theorem isMinOn_stage2ExpectedCost_of_eq {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po dMin c : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hp : pp - po = θ) (hdMin : 0 ≤ dMin) (hDp_ge : ∀ ω, dMin ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) (hc : c ∈ Set.Icc 0 dMin) :
    IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) c := by
  have hpo : po ≤ pp := by linarith
  have hDp_nonneg : ∀ ω, 0 ≤ Dp ω := fun ω ↦ hdMin.trans (hDp_ge ω)
  have hmin := isMinOn_stage2CdfObjective_of_eq
    (F := ⇑(ProbabilityTheory.cdf (ℙ.map Dp))) hdMin
    (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_ge hx) hθ hp hc
  exact (isMinOn_Ici_add_const_iff _
    (fun _ hy ↦ stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg
      hDp_int hDo_int hy)
    hc.1).mpr hmin

/-- Exact characterization of nonnegative minimizers of `stage2ExpectedCost` at `pp - po = θ`
when `dMin` is the lower support endpoint of `Dp`
(`∀ t > dMin, 0 < ProbabilityTheory.cdf (ℙ.map Dp) t`). -/
theorem isMinOn_stage2ExpectedCost_iff_of_eq {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po dMin c : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hp : pp - po = θ) (hdMin : 0 ≤ dMin) (hDp_ge : ∀ ω, dMin ≤ Dp ω)
    (hpos : ∀ t > dMin, 0 < ProbabilityTheory.cdf (ℙ.map Dp) t)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) (hc : 0 ≤ c) :
    IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) c ↔ c ∈ Set.Icc 0 dMin := by
  have hpo : po ≤ pp := by linarith
  have hDp_nonneg : ∀ ω, 0 ≤ Dp ω := fun ω ↦ hdMin.trans (hDp_ge ω)
  rw [isMinOn_Ici_add_const_iff _
    (fun _ hy ↦ stage2ExpectedCost_eq_stage2CdfObjective ℙ θ pp po Dp Do hpo hDp_nonneg
      hDp_int hDo_int hy)
    hc]
  exact isMinOn_stage2CdfObjective_iff_of_eq hdMin
    (fun _ hx ↦ cdf_map_eq_zero_of_lt ℙ hDp_int.aemeasurable hDp_ge hx) hpos hθ hp hc

/-- Unbundled feasible-minimizer characterization at `pp - po = θ`: `c ∈ Set.Ici 0` minimizes
`stage2ExpectedCost ℙ θ pp po Dp Do` over `Set.Ici 0` if and only if `c ∈ Set.Icc 0 dMin`. -/
theorem mem_Ici_and_isMinOn_stage2ExpectedCost_iff_of_eq {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {θ pp po dMin c : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hp : pp - po = θ) (hdMin : 0 ≤ dMin) (hDp_ge : ∀ ω, dMin ≤ Dp ω)
    (hpos : ∀ t > dMin, 0 < ProbabilityTheory.cdf (ℙ.map Dp) t)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) :
    (c ∈ Set.Ici 0 ∧ IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0) c) ↔
      c ∈ Set.Icc 0 dMin :=
  ⟨fun ⟨hc, hmin⟩ ↦
    (isMinOn_stage2ExpectedCost_iff_of_eq ℙ hθ hp hdMin hDp_ge hpos hDp_int hDo_int hc).mp hmin,
   fun hc ↦
    ⟨hc.1, isMinOn_stage2ExpectedCost_of_eq ℙ hθ hp hdMin hDp_ge hDp_int hDo_int hc⟩⟩

/-- Unified Stage-II optimality of `stage2OptCap (ProbabilityTheory.cdf (ℙ.map Dp)) θ (pp - po)`
for `stage2ExpectedCost ℙ θ pp po Dp Do` whenever `0 < θ` and `po ≤ pp`. -/
theorem isMinOn_stage2ExpectedCost_stage2OptCap {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {θ pp po : ℝ} {Dp Do : Ω → ℝ}
    (hθ : 0 < θ) (hpo : po ≤ pp) (hDp_nonneg : ∀ ω, 0 ≤ Dp ω)
    (hDp_int : Integrable Dp ℙ) (hDo_int : Integrable Do ℙ) :
    IsMinOn (stage2ExpectedCost ℙ θ pp po Dp Do) (Set.Ici 0)
      (stage2OptCap (ProbabilityTheory.cdf (ℙ.map Dp)) θ (pp - po)) := by
  rw [stage2OptCap_apply]
  split_ifs with hp
  · rcases eq_or_lt_of_le hp with heq | hlt
    · exact isMinOn_stage2ExpectedCost_of_eq ℙ hθ heq le_rfl hDp_nonneg hDp_int hDo_int
        ⟨le_rfl, le_rfl⟩
    · exact isMinOn_stage2ExpectedCost_of_lt ℙ hpo hlt hDp_nonneg hDp_int hDo_int
  · exact isMinOn_stage2ExpectedCost_of_gt ℙ hθ hpo (lt_of_not_ge hp) hDp_nonneg hDp_int hDo_int

end Proposition1

end Papers.arxiv_2112_06358
