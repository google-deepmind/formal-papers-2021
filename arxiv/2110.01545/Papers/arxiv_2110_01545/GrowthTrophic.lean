/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Vasilis Tsilidis,
   "Mathematical modeling of tumor-immune system interactions: the effect of rituximab on breast
   cancer immune response", arXiv:2110.01545, https://arxiv.org/abs/2110.01545, DOI:
   https://doi.org/10.1016/J.JTBI.2021.111001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_01545.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tumor Growth, In Vitro Assays, and Hill Trophic Analysis

Formalization of the logistic and Gompertzian tumor growth initial value problems, spherical
cell-volume and AJCC breast cancer stage cell-count conversions, ratio-dependent Hill trophic
response monotonicity and hyperbolic-versus-sigmoid curvature regimes, and *in vitro* natural
death, Treg–NK apoptosis, and NK–tumor lysis initial value problems from Bitsouni and Tsilidis
(`BT_2021.tex`, `arXiv:2110.01545v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_01545.logisticField_inv_eq`,
  `Papers.arxiv_2110_01545.hasDerivAt_logisticSol`,
  `Papers.arxiv_2110_01545.tendsto_logisticSol_atTop`,
  `Papers.arxiv_2110_01545.logistic_ivp_unique`: logistic growth IVP analysis.
* `Papers.arxiv_2110_01545.hasDerivAt_gompertzianSol`,
  `Papers.arxiv_2110_01545.tendsto_gompertzianSol_atTop`,
  `Papers.arxiv_2110_01545.gompertzian_ivp_unique`: Gompertzian growth IVP analysis.
* `Papers.arxiv_2110_01545.cancerCellCountOfDiameter`,
  `Papers.arxiv_2110_01545.sphereVolume_cellDiam_mem_Ioo`,
  `Papers.arxiv_2110_01545.ajccStageRoundedCellCount_bounds`: spherical volume and AJCC bounds.
* `Papers.arxiv_2110_01545.strictMono_hillRatioResponse_delta`,
  `Papers.arxiv_2110_01545.strictAnti_hillRatioResponse_delta`,
  `Papers.arxiv_2110_01545.hillInflectionPoint`,
  `Papers.arxiv_2110_01545.strictConcaveOn_hillTrophic_of_le_one`,
  `Papers.arxiv_2110_01545.strictConvexOn_hillTrophic_Icc_inflection`,
  `Papers.arxiv_2110_01545.strictConcaveOn_hillTrophic_Ici_inflection`: Hill `δ`-crossover at
  `N = T` and hyperbolic (`0 < δ ≤ 1`) vs sigmoid (`1 < δ`) curvature.
* `Papers.arxiv_2110_01545.inVitroDeath_ivp_unique`,
  `Papers.arxiv_2110_01545.inVitroDeath_rate_iff`, `Papers.arxiv_2110_01545.tregApoptosisN`,
  `Papers.arxiv_2110_01545.tregApoptosisR`,
  `Papers.arxiv_2110_01545.tumorInVitro_eq_exp_neg_integral`: *in vitro* turnover rates and IVPs.

## Source correspondence (`BT_2021.tex`, `arXiv:2110.01545v2`)

* `\label{SectionLargeModelParameterEstimationTumourcells}`, `\label{BreastCancerStageAppendix}`:
  logistic and Gompertzian IVPs, `15.15 μm` cell volume, and AJCC Table 3 cell counts.
* `\label{trophicFunctionsRelation}`, `\label{NumericalSensitivityLargeSection}`: Hill
  response scale invariance, saturation, `δ`-crossover, and curvature dichotomy.
* `\label{app:naturaldeath}`,
  `\label{PercentSpecificLysisRelation}`: *in vitro* death rate calibration and lysis IVPs.

## Formalization Notes

* `\label{PercentSpecificLysisRelation}`: printed `(1 - T(t_{\mathrm{final}})) / T_E` omits `T_E`
  (`repairedLysisFraction`); see `repairedLysisFraction_self_zero_and_printed_ne_zero`.
* `\label{trophicFunctionsRelation2}`: printed `\gamma_N N^{\delta_N}` uses `N` for `R`; modeled
  with `powerTrophic gamN deltaN (R t)` in `hasDerivAt_tregApoptosisN`.
* `\label{naturalcellDeathInVitroRelation}`: printed `1 / (1 - p_E)` omits `/ 100`
  (`repairedInVitroDeathRate`); see `inVitroDeath_rate_iff` and `printedInVitroDeathRate_arg_neg`.
-/

public section

namespace Papers.arxiv_2110_01545

private theorem eq_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have hdiff : DifferentiableOn ℝ g (Set.Ici 0) := fun s hs ↦ (hg s hs).differentiableWithinAt
  have hfderiv : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ g (Set.Ici 0) s = 0 := fun s hs ↦ by
    ext1; simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((hg s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
  exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0) hdiff hfderiv ht
    (le_rfl : (0 : ℝ) ≤ 0)

/-! ### 1. Logistic Growth Initial Value Problem -/

/-- Equivalence between `logisticField a (1 / b) T` and `a * T * (1 - b * T)`. -/
theorem logisticField_inv_eq (a b T : ℝ) : logisticField a (1 / b) T = a * T * (1 - b * T) := by
  rw [logisticField_def, one_div, div_inv_eq_mul, mul_comm T b]

/-- With `x 1 = 0` and `x 2 = 0`, the tumor component of `noRituximabField P` reduces to
`logisticField P.a (1 / P.b) (x 0)`. -/
theorem noRituximabField_zero_immune (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7))
    (hN : x 1 = 0) (hC : x 2 = 0) (hdelta : 0 < P.delta) (hl : 0 < P.l) :
    noRituximabField P x 0 = logisticField P.a (1 / P.b) (x 0) := by
  rw [noRituximabField_apply_zero, logisticField_inv_eq, hN, hC,
    Real.zero_rpow hdelta.ne', Real.zero_rpow hl.ne']; ring

/-- Initial condition `logisticSol r K p₀ 0 = p₀` for nonzero carrying capacity `K`. -/
theorem logisticSol_zero (r : ℝ) {K : ℝ} (hK : K ≠ 0) (p₀ : ℝ) : logisticSol r K p₀ 0 = p₀ := by
  rw [logisticSol_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
    mul_div_cancel_left₀ p₀ hK]

/-- Positivity of the denominator `p₀ + (K - p₀) * exp (-r * t)` on `t ≥ 0`. -/
theorem logisticSol_denom_pos {r K p₀ t : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hp₀ : 0 < p₀)
    (ht : 0 ≤ t) : 0 < p₀ + (K - p₀) * Real.exp (-r * t) := by
  have hexp_le : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [mul_nonneg (sub_nonneg.mpr hexp_le) hp₀.le, mul_pos (Real.exp_pos (-r * t)) hK]

/-- Positivity of `logisticSol r K p₀ t` on `t ≥ 0` for `r ≥ 0`, `K > 0`, and `p₀ > 0`. -/
theorem logisticSol_pos {r K p₀ t : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hp₀ : 0 < p₀) (ht : 0 ≤ t) :
    0 < logisticSol r K p₀ t := by
  rw [logisticSol_def]; exact div_pos (mul_pos hK hp₀) (logisticSol_denom_pos hr hK hp₀ ht)

/-- Pointwise ODE derivative of `logisticSol` wherever its denominator is nonzero. -/
theorem hasDerivAt_logisticSol_of_denom_ne_zero (r : ℝ) {K : ℝ} (hK : K ≠ 0) (p₀ t : ℝ)
    (hd : p₀ + (K - p₀) * Real.exp (-r * t) ≠ 0) :
    HasDerivAt (logisticSol r K p₀) (logisticField r K (logisticSol r K p₀ t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t := by
    simpa using (hasDerivAt_id t |>.const_mul (-r)).exp
  have hdiv := (hasDerivAt_const t (K * p₀)).div ((hexp.const_mul (K - p₀)).const_add p₀) hd
  have hfun : logisticSol r K p₀ = fun s : ℝ ↦ K * p₀ / (p₀ + (K - p₀) * Real.exp (-r * s)) := by
    ext s; exact logisticSol_def r K p₀ s
  rw [hfun]; refine hdiv.congr_deriv ?_; dsimp only; rw [logisticField_def]
  set e := Real.exp (-r * t)
  have hd' : p₀ + (K - p₀) * e ≠ 0 := hd
  field_simp [hK, hd']; ring

/-- Exact ODE derivative `p'(t) = logisticField r K (p(t))` of `logisticSol` on `t ≥ 0`. -/
theorem hasDerivAt_logisticSol {r K p₀ t : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hp₀ : 0 < p₀)
    (ht : 0 ≤ t) :
    HasDerivAt (logisticSol r K p₀) (logisticField r K (logisticSol r K p₀ t)) t :=
  hasDerivAt_logisticSol_of_denom_ne_zero r hK.ne' p₀ t (logisticSol_denom_pos hr hK hp₀ ht).ne'

/-- Constant carrying-capacity equilibrium solution `logisticSol r K K t = K`. -/
@[simp]
theorem logisticSol_self (r K t : ℝ) : logisticSol r K K t = K := by
  rw [logisticSol_def, sub_self, zero_mul, add_zero]; by_cases hK : K = 0 <;> simp [hK]

/-- When `0 < p₀ < K`, `logisticSol r K p₀ t` remains strictly inside `(0, K)` for all `t`. -/
theorem logisticSol_mem_Ioo {K p₀ : ℝ} (hp₀ : 0 < p₀) (hpK : p₀ < K) (r t : ℝ) :
    logisticSol r K p₀ t ∈ Set.Ioo 0 K := by
  rw [logisticSol_def, Set.mem_Ioo]
  have hd_pos : 0 < p₀ + (K - p₀) * Real.exp (-r * t) :=
    add_pos hp₀ (mul_pos (sub_pos.mpr hpK) (Real.exp_pos _))
  refine ⟨div_pos (mul_pos (hp₀.trans hpK) hp₀) hd_pos, (div_lt_iff₀ hd_pos).mpr ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hpK) (Real.exp_pos (-r * t))]

/-- Strict monotone growth of `logisticSol r K p₀` when `0 < r` and `0 < p₀ < K`. -/
theorem strictMono_logisticSol {r K p₀ : ℝ} (hr : 0 < r) (hp₀ : 0 < p₀) (hpK : p₀ < K) :
    StrictMono (logisticSol r K p₀) := fun t₁ t₂ ht ↦ by
  rw [logisticSol_def, logisticSol_def]
  have hexp : Real.exp (-r * t₂) < Real.exp (-r * t₁) := Real.exp_lt_exp.mpr (by nlinarith)
  have hd₂_pos : 0 < p₀ + (K - p₀) * Real.exp (-r * t₂) :=
    add_pos hp₀ (mul_pos (sub_pos.mpr hpK) (Real.exp_pos _))
  have hd_lt : p₀ + (K - p₀) * Real.exp (-r * t₂) < p₀ + (K - p₀) * Real.exp (-r * t₁) := by
    linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hpK)]
  exact div_lt_div_of_pos_left (mul_pos (hp₀.trans hpK) hp₀) hd₂_pos hd_lt

/-- Strict monotonicity of `logisticSol r K p₀` on `[0, ∞)` when `0 < r` and `0 < p₀ < K`. -/
theorem strictMonoOn_logisticSol {r K p₀ : ℝ} (hr : 0 < r) (hp₀ : 0 < p₀) (hpK : p₀ < K) :
    StrictMonoOn (logisticSol r K p₀) (Set.Ici 0) :=
  (strictMono_logisticSol hr hp₀ hpK).strictMonoOn _

/-- Strict monotone decay toward `K` on `[0, ∞)` when `0 < r` and `0 < K < p₀`. -/
theorem strictAntiOn_logisticSol {r K p₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hKp : K < p₀) :
    StrictAntiOn (logisticSol r K p₀) (Set.Ici 0) := fun t₁ ht₁ t₂ _ ht ↦ by
  rw [logisticSol_def, logisticSol_def]
  have hexp : Real.exp (-r * t₂) < Real.exp (-r * t₁) := Real.exp_lt_exp.mpr (by nlinarith)
  have hd_lt : p₀ + (K - p₀) * Real.exp (-r * t₁) < p₀ + (K - p₀) * Real.exp (-r * t₂) := by
    linarith [mul_lt_mul_of_neg_left hexp (sub_neg.mpr hKp)]
  exact div_lt_div_of_pos_left (mul_pos hK (hK.trans hKp))
    (logisticSol_denom_pos hr.le hK (hK.trans hKp) ht₁) hd_lt

/-- Carrying-capacity asymptotic limit `lim_{t → ∞} logisticSol r K p₀ t = K`. -/
theorem tendsto_logisticSol_atTop {r : ℝ} (hr : 0 < r) (K : ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    Filter.Tendsto (logisticSol r K p₀) Filter.atTop (nhds K) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id))).congr fun t ↦ by
      dsimp; congr 1; ring
  have hden : Filter.Tendsto (fun t : ℝ ↦ p₀ + (K - p₀) * Real.exp (-r * t))
      Filter.atTop (nhds p₀) := by simpa using (hexp.const_mul (K - p₀)).const_add p₀
  have hdiv := tendsto_const_nhds.div hden hp₀ (a := K * p₀)
  rw [mul_div_cancel_right₀ K hp₀] at hdiv
  exact hdiv.congr fun t ↦ by rw [Pi.div_apply, logisticSol_def]

/-- Uniqueness of positive solutions to the logistic initial value problem on `[0, ∞)` via the
reciprocal linearizing transform `q(t) = ((p(t))⁻¹ - K⁻¹) * exp (r * t)`. -/
theorem logistic_ivp_unique {r K p₀ : ℝ} (hK : K ≠ 0) {p : ℝ → ℝ} (hp₀ : p 0 = p₀)
    (hp_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < p t)
    (hp_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (logisticField r K (p t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : p t = logisticSol r K p₀ t := by
  let q : ℝ → ℝ := fun s ↦ ((p s)⁻¹ - K⁻¹) * Real.exp (r * s)
  have hq_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt q 0 (Set.Ici 0) s := fun s hs ↦ by
    have hps_ne : p s ≠ 0 := (hp_pos s hs).ne'
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * s) * r)
        (Set.Ici 0) s := by simpa using ((hasDerivAt_id s |>.const_mul r).exp).hasDerivWithinAt
    refine ((((hp_deriv s hs).fun_inv hps_ne).sub_const K⁻¹).mul hexp).congr_deriv ?_
    rw [logisticField_def]; field_simp [hps_ne, hK]; ring
  have hq_eq : q t = q 0 := eq_of_hasDerivWithinAt_zero_Ici hq_deriv ht
  have hp₀_ne : p₀ ≠ 0 := hp₀ ▸ (hp_pos 0 (le_rfl : (0 : ℝ) ≤ 0)).ne'
  have hlin : (p t)⁻¹ = K⁻¹ + (p₀⁻¹ - K⁻¹) * Real.exp (-r * t) := by
    have hmul := congrArg (· * Real.exp (-r * t)) hq_eq
    dsimp [q] at hmul
    rw [hp₀, mul_zero, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at hmul
    have hzero : r * t + -r * t = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at hmul; linarith
  have hfrac : (p t)⁻¹ = (p₀ + (K - p₀) * Real.exp (-r * t)) / (K * p₀) := by
    rw [hlin]; field_simp [hK, hp₀_ne]
  have hinv := congrArg Inv.inv hfrac
  rwa [inv_inv, inv_div, ← logisticSol_def] at hinv

/-! ### 2. Gompertzian Growth Initial Value Problem -/

/-- Initial condition `gompertzianSol r K p₀ 0 = p₀` for nonzero carrying capacity `K`. -/
theorem gompertzianSol_zero (r : ℝ) {K : ℝ} (hK : K ≠ 0) (p₀ : ℝ) :
    gompertzianSol r K p₀ 0 = p₀ := by
  rw [gompertzianSol_def, mul_zero, Real.exp_zero, Real.rpow_one, mul_div_cancel₀ p₀ hK]

/-- Strict positivity of `gompertzianSol r K p₀ t` for `K > 0` and `p₀ > 0`. -/
theorem gompertzianSol_pos (r : ℝ) {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    0 < gompertzianSol r K p₀ t := by
  rw [gompertzianSol_def]; exact mul_pos hK (Real.rpow_pos_of_pos (div_pos hp₀ hK) _)

/-- Exact ODE derivative `p'(t) = gompertzianField r K (p(t))` of `gompertzianSol`. -/
theorem hasDerivAt_gompertzianSol (r : ℝ) {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    HasDerivAt (gompertzianSol r K p₀) (gompertzianField r K (gompertzianSol r K p₀ t)) t := by
  have hquot : 0 < p₀ / K := div_pos hp₀ hK
  have hfun : gompertzianSol r K p₀ =
      fun s : ℝ ↦ K * Real.exp (Real.log (p₀ / K) * Real.exp (-r * s)) := by
    ext s; rw [gompertzianSol_def, Real.rpow_def_of_pos hquot]
  have hexp₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t := by
    simpa using (hasDerivAt_id t |>.const_mul (-r)).exp
  rw [hfun]; refine (((hexp₁.const_mul (Real.log (p₀ / K))).exp).const_mul K).congr_deriv ?_
  dsimp only; rw [gompertzianField_def, ← Real.rpow_def_of_pos hquot]
  have hrpow_pos : 0 < (p₀ / K) ^ Real.exp (-r * t) := Real.rpow_pos_of_pos hquot _
  have hdiv : K / (K * (p₀ / K) ^ Real.exp (-r * t)) = ((p₀ / K) ^ Real.exp (-r * t))⁻¹ := by
    field_simp [hK.ne', hrpow_pos.ne']
  rw [hdiv, Real.log_inv, Real.log_rpow hquot]; ring

/-- Carrying-capacity asymptotic limit `lim_{t → ∞} gompertzianSol r K p₀ t = K`. -/
theorem tendsto_gompertzianSol_atTop {r K p₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hp₀ : 0 < p₀) :
    Filter.Tendsto (gompertzianSol r K p₀) Filter.atTop (nhds K) := by
  have hquot : 0 < p₀ / K := div_pos hp₀ hK
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id))).congr fun t ↦ by
      dsimp; congr 1; ring
  have hinner : Filter.Tendsto (fun t : ℝ ↦ Real.log (p₀ / K) * Real.exp (-r * t))
      Filter.atTop (nhds 0) := by simpa using hexp.const_mul (Real.log (p₀ / K))
  have hlim : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (Real.log (p₀ / K) * Real.exp (-r * t)))
      Filter.atTop (nhds K) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp hinner).const_mul K
  exact hlim.congr fun t ↦ by rw [gompertzianSol_def, Real.rpow_def_of_pos hquot]

/-- Uniqueness of positive solutions to the Gompertzian initial value problem on `[0, ∞)` via
`q(t) = log (p(t) / K) * exp (r * t)`. -/
theorem gompertzian_ivp_unique {r K p₀ : ℝ} (hK : 0 < K) {p : ℝ → ℝ} (hp₀ : p 0 = p₀)
    (hp_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < p t)
    (hp_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt p (gompertzianField r K (p t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : p t = gompertzianSol r K p₀ t := by
  let q : ℝ → ℝ := fun s ↦ Real.log (p s / K) * Real.exp (r * s)
  have hq_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt q 0 (Set.Ici 0) s := fun s hs ↦ by
    have hps : 0 < p s := hp_pos s hs
    have hlog := ((hp_deriv s hs).div_const K).log (div_pos hps hK).ne'
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * s) * r)
        (Set.Ici 0) s := by simpa using ((hasDerivAt_id s |>.const_mul r).exp).hasDerivWithinAt
    refine (hlog.mul hexp).congr_deriv ?_
    have hlog_inv : Real.log (K / p s) = -Real.log (p s / K) := by rw [← inv_div, Real.log_inv]
    rw [gompertzianField_def, hlog_inv]; field_simp [hps.ne', hK.ne']; ring
  have hq_eq : q t = q 0 := eq_of_hasDerivWithinAt_zero_Ici hq_deriv ht
  have hp₀_pos : 0 < p₀ := hp₀ ▸ hp_pos 0 (le_rfl : (0 : ℝ) ≤ 0)
  have hlog_eq : Real.log (p t / K) = Real.log (p₀ / K) * Real.exp (-r * t) := by
    have hmul := congrArg (· * Real.exp (-r * t)) hq_eq
    dsimp [q] at hmul
    rw [hp₀, mul_zero, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at hmul
    have hzero : r * t + -r * t = 0 := by ring
    rwa [hzero, Real.exp_zero, mul_one] at hmul
  have hexp_eq := congrArg Real.exp hlog_eq
  rwa [Real.exp_log (div_pos (hp_pos t ht) hK), ← Real.rpow_def_of_pos (div_pos hp₀_pos hK),
    div_eq_iff hK.ne', mul_comm, ← gompertzianSol_def] at hexp_eq

/-! ### 3. Spherical Cell Volume & AJCC Stage Cell-Count Conversion -/

/-- Total cancer cell count in a spherical tumor of diameter `tumorDiamMm` (mm) composed of
spherical cancer cells of diameter `cellDiamMicron` (`μm`). -/
noncomputable def cancerCellCountOfDiameter (cellDiamMicron tumorDiamMm : ℝ) : ℝ :=
  sphereVolume (tumorDiamMm * 1000) / sphereVolume cellDiamMicron
theorem cancerCellCountOfDiameter_def (cellDiamMicron tumorDiamMm : ℝ) :
    cancerCellCountOfDiameter cellDiamMicron tumorDiamMm =
      sphereVolume (tumorDiamMm * 1000) / sphereVolume cellDiamMicron := by rfl

/-- Exact cubic diameter ratio `(tumorDiamMm * 1000 / cellDiamMicron) ^ 3` for nonzero cell
diameter. -/
theorem cancerCellCountOfDiameter_eq_pow {cellDiamMicron : ℝ} (hc : cellDiamMicron ≠ 0)
    (tumorDiamMm : ℝ) :
    cancerCellCountOfDiameter cellDiamMicron tumorDiamMm =
      (tumorDiamMm * 1000 / cellDiamMicron) ^ 3 := by
  rw [cancerCellCountOfDiameter_def, sphereVolume_def, sphereVolume_def]
  field_simp [hc, Real.pi_ne_zero]

/-- Spherical cancer cell of diameter `15.15 μm` has volume in `(1819, 1822) μm³`. -/
theorem sphereVolume_cellDiam_mem_Ioo : sphereVolume (1515 / 100) ∈ Set.Ioo 1819 1822 := by
  rw [sphereVolume_def, Set.mem_Ioo]
  exact ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

/-- Verification of the five AJCC primary breast tumor stage boundary cell counts (`1 mm`, `5 mm`,
`10 mm`, `20 mm`, `50 mm`) using the rounded `1.82 · 10³ μm³` cell volume. -/
theorem ajccStageRoundedCellCount_bounds :
    sphereVolume (1 * 1000) / 1820 ∈ Set.Ioo (287 * 10 ^ 3) (288 * 10 ^ 3) ∧
      sphereVolume (5 * 1000) / 1820 ∈ Set.Ioo (359 * 10 ^ 5) (360 * 10 ^ 5) ∧
      sphereVolume (10 * 1000) / 1820 ∈ Set.Ioo (287 * 10 ^ 6) (288 * 10 ^ 6) ∧
      sphereVolume (20 * 1000) / 1820 ∈ Set.Ioo (230 * 10 ^ 7) (231 * 10 ^ 7) ∧
      sphereVolume (50 * 1000) / 1820 ∈ Set.Ioo (359 * 10 ^ 8) (360 * 10 ^ 8) := by
  simp only [sphereVolume_def, Set.mem_Ioo]
  have hgt := Real.pi_gt_d4; have hlt := Real.pi_lt_d4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Verification that the unrounded ratio `cancerCellCountOfDiameter (1515 / 100) D` lies in the
same five AJCC boundary intervals for `D ∈ {1, 5, 10, 20, 50}` mm. -/
theorem cancerCellCountOfDiameter_ajcc_bounds :
    cancerCellCountOfDiameter (1515 / 100) 1 ∈ Set.Ioo (287 * 10 ^ 3) (288 * 10 ^ 3) ∧
      cancerCellCountOfDiameter (1515 / 100) 5 ∈ Set.Ioo (359 * 10 ^ 5) (360 * 10 ^ 5) ∧
      cancerCellCountOfDiameter (1515 / 100) 10 ∈ Set.Ioo (287 * 10 ^ 6) (288 * 10 ^ 6) ∧
      cancerCellCountOfDiameter (1515 / 100) 20 ∈ Set.Ioo (230 * 10 ^ 7) (231 * 10 ^ 7) ∧
      cancerCellCountOfDiameter (1515 / 100) 50 ∈ Set.Ioo (359 * 10 ^ 8) (360 * 10 ^ 8) := by
  have hc : (1515 / 100 : ℝ) ≠ 0 := by norm_num
  simp only [cancerCellCountOfDiameter_eq_pow hc, Set.mem_Ioo]; norm_num

/-! ### 4. Hill Functional Response Analysis -/

/-- Reduction of `hillRatioResponse` to `hillTrophic` of the effector-to-target ratio `N / T`. -/
theorem hillRatioResponse_eq_hillTrophic (c s delta : ℝ) {T N : ℝ} (hT : 0 < T) (hN : 0 ≤ N) :
    hillRatioResponse c s delta T N = hillTrophic c s delta (N / T) := by
  rw [hillRatioResponse_def, hillTrophic_def, Real.div_rpow hN hT.le]
  field_simp [(Real.rpow_pos_of_pos hT delta).ne']

/-- Scale invariance of `hillRatioResponse` under simultaneous positive rescaling of `T` and `N`. -/
theorem hillRatioResponse_smul (c s delta : ℝ) {lam T N : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hN : 0 ≤ N) :
    hillRatioResponse c s delta (lam * T) (lam * N) = hillRatioResponse c s delta T N := by
  rw [hillRatioResponse_def, hillRatioResponse_def, Real.mul_rpow hlam.le hT,
    Real.mul_rpow hlam.le hN]
  have hden : s * (lam ^ delta * T ^ delta) + lam ^ delta * N ^ delta =
      lam ^ delta * (s * T ^ delta + N ^ delta) := by ring
  rw [hden, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hlam delta).ne']

/-- At Hill exponent `delta = 1`, `hillTrophic` coincides with `michaelisTrophic`. -/
@[simp]
theorem hillTrophic_one_eq_michaelisTrophic (c s x : ℝ) :
    hillTrophic c s 1 x = michaelisTrophic c s x := by
  rw [hillTrophic_def, michaelisTrophic_def, Real.rpow_one]

/-- Half-maximal toxicity: when `(N / T) ^ delta = s > 0`, `hillRatioResponse` equals `c / 2`. -/
theorem hillRatioResponse_half_max (c : ℝ) {s delta T N : ℝ} (hs : 0 < s) (hT : 0 < T)
    (hN : 0 ≤ N) (h : (N / T) ^ delta = s) : hillRatioResponse c s delta T N = c / 2 := by
  rw [hillRatioResponse_eq_hillTrophic c s delta hT hN, hillTrophic_def, h]
  field_simp [hs.ne']; ring

/-- High-ratio saturation `lim_{x → ∞} hillTrophic c s delta x = c` for `delta > 0`. -/
theorem tendsto_hillTrophic_atTop (c s : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    Filter.Tendsto (hillTrophic c s delta) Filter.atTop (nhds c) := by
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ s / x ^ delta) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hdelta)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ c * (s / x ^ delta + 1)⁻¹) Filter.atTop (nhds c) := by
    simpa using ((hdiv.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)).const_mul c
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [hillTrophic_def]; field_simp [(Real.rpow_pos_of_pos hx delta).ne']

/-- Divergence `lim_{x → ∞} powerTrophic c delta x = +∞` for `c > 0` and `delta > 0`. -/
theorem tendsto_powerTrophic_atTop {c delta : ℝ} (hc : 0 < c) (hdelta : 0 < delta) :
    Filter.Tendsto (powerTrophic c delta) Filter.atTop Filter.atTop :=
  (Filter.Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hdelta)).congr
    fun x ↦ (powerTrophic_def c delta x).symm

/-- Strict increase of `hillRatioResponse c s delta T N` in maximum lysis rate `c`. -/
theorem strictMono_hillRatioResponse_left {s delta T N : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hN : 0 < N) : StrictMono fun c : ℝ ↦ hillRatioResponse c s delta T N := by
  have hNd : 0 < N ^ delta := Real.rpow_pos_of_pos hN delta
  have hfrac : 0 < N ^ delta / (s * T ^ delta + N ^ delta) :=
    div_pos hNd (add_pos_of_nonneg_of_pos (mul_nonneg hs (Real.rpow_nonneg hT delta)) hNd)
  intro c₁ c₂ hc; dsimp only; rw [hillRatioResponse_def, hillRatioResponse_def]
  exact mul_lt_mul_of_pos_right hc hfrac

/-- Strict decrease of `hillRatioResponse c s delta T N` in half-saturation `s ≥ 0`. -/
theorem strictAntiOn_hillRatioResponse_s {c delta T N : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hN : 0 < N) : StrictAntiOn (fun s : ℝ ↦ hillRatioResponse c s delta T N) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ _ hs; dsimp only; rw [hillRatioResponse_def, hillRatioResponse_def]
  have hTd : 0 < T ^ delta := Real.rpow_pos_of_pos hT delta
  have hNd : 0 < N ^ delta := Real.rpow_pos_of_pos hN delta
  have hd₁ : 0 < s₁ * T ^ delta + N ^ delta :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs₁ hTd.le) hNd
  have hd_lt : s₁ * T ^ delta + N ^ delta < s₂ * T ^ delta + N ^ delta := by
    linarith [mul_lt_mul_of_pos_right hs hTd]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hNd hd₁ hd_lt) hc

/-- When `T < N`, `hillRatioResponse c s delta T N` is strictly increasing in `delta`. -/
theorem strictMono_hillRatioResponse_delta {c s T N : ℝ} (hc : 0 < c) (hs : 0 < s) (hT : 0 < T)
    (hTN : T < N) : StrictMono fun delta : ℝ ↦ hillRatioResponse c s delta T N := by
  have hN : 0 < N := hT.trans hTN
  intro d₁ d₂ hd; dsimp only
  rw [hillRatioResponse_eq_hillTrophic c s d₁ hT hN.le,
    hillRatioResponse_eq_hillTrophic c s d₂ hT hN.le, hillTrophic_def, hillTrophic_def]
  have hx_lt := Real.strictMono_rpow_of_base_gt_one ((one_lt_div hT).mpr hTN) hd
  rw [div_lt_div_iff₀ (add_pos hs (Real.rpow_pos_of_pos (div_pos hN hT) d₁))
    (add_pos hs (Real.rpow_pos_of_pos (div_pos hN hT) d₂))]
  nlinarith [mul_pos hc hs]

/-- At `N = T > 0`, `hillRatioResponse c s delta T T = c / (s + 1)` is independent of `delta`. -/
theorem hillRatioResponse_diag (c s delta : ℝ) {T : ℝ} (hT : 0 < T) :
    hillRatioResponse c s delta T T = c / (s + 1) := by
  rw [hillRatioResponse_eq_hillTrophic c s delta hT hT.le, div_self hT.ne', hillTrophic_def,
    Real.one_rpow, mul_one]

/-- When `N < T`, `hillRatioResponse c s delta T N` is strictly decreasing in `delta`. -/
theorem strictAnti_hillRatioResponse_delta {c s T N : ℝ} (hc : 0 < c) (hs : 0 < s) (hN : 0 < N)
    (hNT : N < T) : StrictAnti fun delta : ℝ ↦ hillRatioResponse c s delta T N := by
  have hT : 0 < T := hN.trans hNT
  intro d₁ d₂ hd; dsimp only
  rw [hillRatioResponse_eq_hillTrophic c s d₁ hT hN.le,
    hillRatioResponse_eq_hillTrophic c s d₂ hT hN.le, hillTrophic_def, hillTrophic_def]
  have hinv : ∀ d : ℝ, (N / T) ^ d = ((T / N) ^ d)⁻¹ := fun d ↦ by
    rw [← Real.inv_rpow (div_nonneg hT.le hN.le), inv_div]
  have hx_gt : (N / T) ^ d₂ < (N / T) ^ d₁ := by
    rw [hinv d₂, hinv d₁]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (div_pos hT hN) d₁)
      (Real.strictMono_rpow_of_base_gt_one ((one_lt_div hN).mpr hNT) hd)
  rw [div_lt_div_iff₀ (add_pos hs (Real.rpow_pos_of_pos (div_pos hN hT) d₂))
    (add_pos hs (Real.rpow_pos_of_pos (div_pos hN hT) d₁))]
  nlinarith [mul_pos hc hs]

/-- Instantiation of `N < T` on Table 5 (`T₀ = 1.04 · 10⁹`, `N₀ = 5 · 10⁸`, `c = 19`, `s_N = 4`)
across the six Table 5 exponents `0.0002 < 0.002 < 0.02 < 0.2 < 1 < 2`. -/
theorem table5_hillRatioResponse_strictAnti :
    StrictAnti fun i : Fin 6 ↦
      hillRatioResponse 19 4 (![2 / 10000, 2 / 1000, 2 / 100, 2 / 10, 1, 2] i)
        1040000000 500000000 := by
  refine (strictAnti_hillRatioResponse_delta (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).comp_strictMono fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Instantiation of `T < N` on the Figure 8, Figure 10, and Figure 15 initial conditions. -/
theorem figures8_10_15_hillRatioResponse_strictMono :
    (StrictMono fun delta : ℝ ↦
      hillRatioResponse table2Baseline.c table2Baseline.sN delta 1390000000
        (zeroTumorHomeostasis 1)) ∧
    (StrictMono fun delta : ℝ ↦
      hillRatioResponse (table2Fig10 delta).c (table2Fig10 delta).sN delta 104000000
        (highTumorHomeostasis 1)) ∧
    (StrictMono fun delta : ℝ ↦
      hillRatioResponse table2Baseline.c table2Baseline.sN delta 9500000
        (highTumorHomeostasis 1)) := by
  simp only [table2Baseline_def, table2Fig10_def, table2ParametersOf_def,
    zeroTumorHomeostasis_apply_one, highTumorHomeostasis_apply_one]
  exact ⟨strictMono_hillRatioResponse_delta (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    strictMono_hillRatioResponse_delta (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    strictMono_hillRatioResponse_delta (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Hyperbolic vs Sigmoid Curvature of the Hill Function -/

private theorem continuousOn_hillTrophic (c : ℝ) {s delta : ℝ} (hs : 0 < s) (hdelta : 0 < delta) :
    ContinuousOn (hillTrophic c s delta) (Set.Ici 0) := by
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ delta) (Set.Ici 0) :=
    (Real.continuous_rpow_const hdelta.le).continuousOn
  have hden : ∀ x ∈ Set.Ici (0 : ℝ), s + x ^ delta ≠ 0 := fun x hx ↦
    (add_pos_of_pos_of_nonneg hs (Real.rpow_nonneg hx delta)).ne'
  exact ((continuousOn_const.mul hrpow).div (continuousOn_const.add hrpow) hden).congr
    fun x _ ↦ hillTrophic_def c s delta x

/-- First derivative of `hillTrophic c s delta` at `x > 0` for `s > 0`. -/
theorem hasDerivAt_hillTrophic (c : ℝ) {s : ℝ} (hs : 0 < s) (delta : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hillTrophic c s delta)
      (c * s * delta * x ^ (delta - 1) / (s + x ^ delta) ^ 2) x := by
  have hrpow := Real.hasDerivAt_rpow_const (p := delta) (Or.inl hx.ne')
  have hquot := (hrpow.const_mul c).div (hrpow.const_add s)
    (add_pos hs (Real.rpow_pos_of_pos hx delta)).ne'
  have hfun : hillTrophic c s delta = fun y : ℝ ↦ c * y ^ delta / (s + y ^ delta) := by
    ext y; exact hillTrophic_def c s delta y
  rw [hfun]; exact hquot.congr_deriv (by ring)

/-- Pointwise formula for `deriv (hillTrophic c s delta) x` on `x > 0`. -/
theorem deriv_hillTrophic (c : ℝ) {s : ℝ} (hs : 0 < s) (delta : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (hillTrophic c s delta) x = c * s * delta * x ^ (delta - 1) / (s + x ^ delta) ^ 2 :=
  (hasDerivAt_hillTrophic c hs delta hx).deriv

/-- Explicit second derivative of `hillTrophic c s delta` on `x > 0`. -/
theorem deriv2_hillTrophic (c : ℝ) {s : ℝ} (hs : 0 < s) (delta : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (hillTrophic c s delta)) x =
      c * s * delta * x ^ (delta - 2) * ((delta - 1) * s - (delta + 1) * x ^ delta) /
        (s + x ^ delta) ^ 3 := by
  have heq : deriv (hillTrophic c s delta) =ᶠ[nhds x]
      fun y : ℝ ↦ c * s * delta * (y ^ (delta - 1) / (s + y ^ delta) ^ 2) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [deriv_hillTrophic c hs delta hy, mul_div_assoc]
  have hg : HasDerivAt (fun y : ℝ ↦ y ^ (delta - 1)) ((delta - 1) * x ^ (delta - 2)) x := by
    convert Real.hasDerivAt_rpow_const (p := delta - 1) (Or.inl hx.ne') using 2; ring
  have hh : HasDerivAt (fun y : ℝ ↦ (s + y ^ delta) ^ 2)
      (2 * (s + x ^ delta) * (delta * x ^ (delta - 1))) x := by
    simpa using ((Real.hasDerivAt_rpow_const (p := delta) (Or.inl hx.ne')).const_add s).fun_pow 2
  have hden_pos : 0 < s + x ^ delta := add_pos hs (Real.rpow_pos_of_pos hx delta)
  rw [(((hg.div hh (pow_ne_zero 2 hden_pos.ne')).const_mul (c * s * delta)).congr_of_eventuallyEq
    heq).deriv]
  have hpow : x ^ (delta - 1) * x ^ (delta - 1) = x ^ (delta - 2) * x ^ delta := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hnum : (delta - 1) * x ^ (delta - 2) * (s + x ^ delta) ^ 2 -
      x ^ (delta - 1) * (2 * (s + x ^ delta) * (delta * x ^ (delta - 1))) =
      x ^ (delta - 2) * ((delta - 1) * s - (delta + 1) * x ^ delta) * (s + x ^ delta) := by
    linear_combination -2 * delta * (s + x ^ delta) * hpow
  rw [hnum]; field_simp [hden_pos.ne']

/-- Negative second derivative of `hillTrophic c s delta` on `(0, ∞)` when `0 < delta ≤ 1`. -/
theorem deriv2_hillTrophic_neg_of_le_one {c s delta x : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 0 < delta) (hle : delta ≤ 1) (hx : 0 < x) :
    deriv (deriv (hillTrophic c s delta)) x < 0 := by
  rw [deriv2_hillTrophic c hs delta hx]
  have hpref : 0 < c * s * delta * x ^ (delta - 2) :=
    mul_pos (mul_pos (mul_pos hc hs) hdelta) (Real.rpow_pos_of_pos hx _)
  have hlin : (delta - 1) * s - (delta + 1) * x ^ delta < 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hs.le,
      mul_pos (by linarith : 0 < delta + 1) (Real.rpow_pos_of_pos hx delta)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref hlin)
    (pow_pos (add_pos hs (Real.rpow_pos_of_pos hx delta)) 3)

/-- Hyperbolic regime (`0 < delta ≤ 1`): `hillTrophic c s delta` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_hillTrophic_of_le_one {c s delta : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 0 < delta) (hle : delta ≤ 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (hillTrophic c s delta) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) (continuousOn_hillTrophic c hs hdelta) ?_
  rw [interior_Ici]; intro x hx
  simpa [Function.iterate_succ_apply'] using deriv2_hillTrophic_neg_of_le_one hc hs hdelta hle hx

/-- Inflection point `(s * (delta - 1) / (delta + 1)) ^ (1 / delta)` of `hillTrophic` for
`1 < delta`. -/
noncomputable def hillInflectionPoint (s delta : ℝ) : ℝ :=
  (s * (delta - 1) / (delta + 1)) ^ (1 / delta)
theorem hillInflectionPoint_def (s delta : ℝ) :
    hillInflectionPoint s delta = (s * (delta - 1) / (delta + 1)) ^ (1 / delta) := by rfl

/-- Strict positivity of `hillInflectionPoint s delta` for `s > 0` and `1 < delta`. -/
theorem hillInflectionPoint_pos {s delta : ℝ} (hs : 0 < s) (hdelta : 1 < delta) :
    0 < hillInflectionPoint s delta := by
  rw [hillInflectionPoint_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hs (sub_pos.mpr hdelta)) (by linarith)) _

private theorem hillInflectionPoint_rpow {s delta : ℝ} (hs : 0 < s) (hdelta : 1 < delta) :
    hillInflectionPoint s delta ^ delta = s * (delta - 1) / (delta + 1) := by
  rw [hillInflectionPoint_def,
    ← Real.rpow_mul (div_pos (mul_pos hs (sub_pos.mpr hdelta)) (by linarith)).le,
    one_div_mul_cancel (by linarith), Real.rpow_one]

/-- Zero second derivative of `hillTrophic c s delta` at `hillInflectionPoint s delta`. -/
theorem deriv2_hillTrophic_inflection_eq_zero (c : ℝ) {s delta : ℝ} (hs : 0 < s)
    (hdelta : 1 < delta) :
    deriv (deriv (hillTrophic c s delta)) (hillInflectionPoint s delta) = 0 := by
  rw [deriv2_hillTrophic c hs delta (hillInflectionPoint_pos hs hdelta),
    hillInflectionPoint_rpow hs hdelta]
  have hzero : (delta - 1) * s - (delta + 1) * (s * (delta - 1) / (delta + 1)) = 0 := by
    field_simp [show delta + 1 ≠ 0 by linarith]; ring
  rw [hzero, mul_zero, zero_div]

/-- Positive second derivative of `hillTrophic` on `(0, hillInflectionPoint s delta)` for
`1 < delta`. -/
theorem deriv2_hillTrophic_pos_of_lt_inflection {c s delta x : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 1 < delta) (hx : x ∈ Set.Ioo 0 (hillInflectionPoint s delta)) :
    0 < deriv (deriv (hillTrophic c s delta)) x := by
  rw [deriv2_hillTrophic c hs delta hx.1]
  have hd_pos : 0 < delta := by linarith
  have hxpow : x ^ delta < s * (delta - 1) / (delta + 1) := by
    rw [← hillInflectionPoint_rpow hs hdelta]; exact Real.rpow_lt_rpow hx.1.le hx.2 hd_pos
  have hlin : 0 < (delta - 1) * s - (delta + 1) * x ^ delta := by
    linarith [(lt_div_iff₀ (by linarith : 0 < delta + 1)).mp hxpow]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hc hs) hd_pos) (Real.rpow_pos_of_pos hx.1 _))
    hlin) (pow_pos (add_pos hs (Real.rpow_pos_of_pos hx.1 delta)) 3)

/-- Sigmoid regime (`1 < delta`): strict convexity on `[0, hillInflectionPoint s delta]`. -/
theorem strictConvexOn_hillTrophic_Icc_inflection {c s delta : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 1 < delta) :
    StrictConvexOn ℝ (Set.Icc 0 (hillInflectionPoint s delta)) (hillTrophic c s delta) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    ((continuousOn_hillTrophic c hs (by linarith)).mono Set.Icc_subset_Ici_self) ?_
  rw [interior_Icc]; intro x hx
  simpa [Function.iterate_succ_apply'] using deriv2_hillTrophic_pos_of_lt_inflection hc hs hdelta hx

/-- Negative second derivative of `hillTrophic` on `(hillInflectionPoint s delta, ∞)` for
`1 < delta`. -/
theorem deriv2_hillTrophic_neg_of_gt_inflection {c s delta x : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 1 < delta) (hx : x ∈ Set.Ioi (hillInflectionPoint s delta)) :
    deriv (deriv (hillTrophic c s delta)) x < 0 := by
  have hd_pos : 0 < delta := by linarith
  have hinf_pos := hillInflectionPoint_pos hs hdelta
  have hx_pos : 0 < x := hinf_pos.trans hx
  rw [deriv2_hillTrophic c hs delta hx_pos]
  have hxpow : s * (delta - 1) / (delta + 1) < x ^ delta := by
    rw [← hillInflectionPoint_rpow hs hdelta]; exact Real.rpow_lt_rpow hinf_pos.le hx hd_pos
  have hlin : (delta - 1) * s - (delta + 1) * x ^ delta < 0 := by
    linarith [(div_lt_iff₀ (by linarith : 0 < delta + 1)).mp hxpow]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos hc hs) hd_pos) (Real.rpow_pos_of_pos hx_pos _)) hlin)
    (pow_pos (add_pos hs (Real.rpow_pos_of_pos hx_pos delta)) 3)

/-- Sigmoid regime (`1 < delta`): strict concavity on `[hillInflectionPoint s delta, ∞)`. -/
theorem strictConcaveOn_hillTrophic_Ici_inflection {c s delta : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hdelta : 1 < delta) :
    StrictConcaveOn ℝ (Set.Ici (hillInflectionPoint s delta)) (hillTrophic c s delta) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _)
    ((continuousOn_hillTrophic c hs (by linarith)).mono
      (Set.Ici_subset_Ici.mpr (hillInflectionPoint_pos hs hdelta).le)) ?_
  rw [interior_Ici]; intro x hx
  simpa [Function.iterate_succ_apply'] using deriv2_hillTrophic_neg_of_gt_inflection hc hs hdelta hx

/-- Curvature dichotomy instantiated on MDA-MB-453 (`delta = 0.8249`, hyperbolic) and
MDA-MB-231/luc (`delta = 1.33332`, sigmoid). -/
theorem mda453_hyperbolic_and_mda231_sigmoid :
    StrictConcaveOn ℝ (Set.Ici 0)
      (hillTrophic table2MDA453.c table2MDA453.sN table2MDA453.delta) ∧
    StrictConvexOn ℝ (Set.Icc 0 (hillInflectionPoint table2MDA231.sN table2MDA231.delta))
      (hillTrophic table2MDA231.c table2MDA231.sN table2MDA231.delta) ∧
    StrictConcaveOn ℝ (Set.Ici (hillInflectionPoint table2MDA231.sN table2MDA231.delta))
      (hillTrophic table2MDA231.c table2MDA231.sN table2MDA231.delta) := by
  simp only [table2MDA453_def, table2MDA231_def, table2ParametersOf_def]
  exact ⟨strictConcaveOn_hillTrophic_of_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    strictConvexOn_hillTrophic_Icc_inflection (by norm_num) (by norm_num) (by norm_num),
    strictConcaveOn_hillTrophic_Ici_inflection (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 5. In Vitro Natural Death, Treg–NK Apoptosis, and NK–Tumor Lysis IVPs -/

/-- Unique solution `K(t) = KE * exp (-thKE * t)` to the *in vitro* natural death IVP on
`[0, ∞)`. -/
theorem inVitroDeath_ivp_unique {thKE KE : ℝ} {K : ℝ → ℝ} (hK0 : K 0 = KE)
    (hK_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt K (-thKE * K t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : K t = KE * Real.exp (-thKE * t) := by
  let q : ℝ → ℝ := fun s ↦ K s * Real.exp (thKE * s)
  have hq_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt q 0 (Set.Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (thKE * u)) (Real.exp (thKE * s) * thKE)
        (Set.Ici 0) s := by simpa using ((hasDerivAt_id s |>.const_mul thKE).exp).hasDerivWithinAt
    exact ((hK_deriv s hs).mul hexp).congr_deriv (by ring)
  have hmul := congrArg (· * Real.exp (-thKE * t)) (eq_of_hasDerivWithinAt_zero_Ici hq_deriv ht)
  dsimp [q] at hmul; rw [hK0, mul_zero, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at hmul
  have hzero : thKE * t + -thKE * t = 0 := by ring
  simpa [hzero] using hmul

/-- Equivalence between `pE` percent *in vitro* reduction at time `tF` and
`repairedInVitroDeathRate tF pE`. -/
theorem inVitroDeath_rate_iff {KE thKE tF pE : ℝ} (hKE : KE ≠ 0) (htF : tF ≠ 0) (hpE : pE < 100) :
    KE * Real.exp (-thKE * tF) = KE - (pE / 100) * KE ↔
      thKE = repairedInVitroDeathRate tF pE := by
  have hrem : 0 < 1 - pE / 100 := by linarith
  have hrew : KE - (pE / 100) * KE = KE * (1 - pE / 100) := by ring
  rw [hrew, mul_right_inj' hKE, repairedInVitroDeathRate_def, one_div (1 - pE / 100), Real.log_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog; rw [one_div, inv_mul_eq_div, eq_div_iff htF]; linarith
  · have hprod : -thKE * tF = Real.log (1 - pE / 100) := by rw [h]; field_simp [htF]
    rw [hprod, Real.exp_log hrem]

/-- Strict positivity of `repairedInVitroDeathRate tF pE` for `tF > 0` and `pE ∈ (0, 100)`. -/
theorem repairedInVitroDeathRate_pos {tF pE : ℝ} (htF : 0 < tF) (hpE : pE ∈ Set.Ioo 0 100) :
    0 < repairedInVitroDeathRate tF pE := by
  rw [repairedInVitroDeathRate_def]
  have hrem : 0 < 1 - pE / 100 := by linarith [hpE.2]
  exact mul_pos (one_div_pos.mpr htF) (Real.log_pos ((one_lt_div hrem).mpr (by linarith [hpE.1])))

/-- For `pE > 1`, `1 / (1 - pE) < 0` lies outside the positive domain of the real logarithm. -/
theorem printedInVitroDeathRate_arg_neg {pE : ℝ} (hpE : 1 < pE) : 1 / (1 - pE) < 0 :=
  div_neg_of_pos_of_neg one_pos (by linarith)

private theorem log_mem_Ioo_of_exp_bounds {a b y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hy : 0 < y) {n : ℕ} (hn : 0 < n)
    (hlow : (∑ m ∈ Finset.range n, a ^ m / (m.factorial : ℝ)) +
        a ^ n * (n + 1) / ((n.factorial : ℝ) * n) < y)
    (hhigh : y < ∑ m ∈ Finset.range n, b ^ m / (m.factorial : ℝ)) :
    Real.log y ∈ Set.Ioo a b :=
  ⟨by simpa using Real.log_lt_log (Real.exp_pos a) ((Real.exp_bound' ha0 ha1 hn).trans_lt hlow),
    by simpa using Real.log_lt_log hy (hhigh.trans_le (Real.sum_le_exp_of_nonneg hb0 n))⟩

/-- Numerical bound `θ_{R_E} ≈ 0.1985 day⁻¹` from `18%` Treg reduction after `24` hours. -/
theorem repairedInVitroDeathRate_treg_mem_Ioo :
    repairedInVitroDeathRate 1 18 ∈ Set.Ioo (1984 / 10000) (1986 / 10000) := by
  have heq : repairedInVitroDeathRate 1 18 = Real.log (50 / 41) := by
    rw [repairedInVitroDeathRate_def]; norm_num
  rw [heq]; exact log_mem_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (show 0 < 7 by decide)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)

/-- Numerical bound `θ_{N_E} ≈ 0.7414 day⁻¹` from `39%` NK reduction after `16` hours. -/
theorem repairedInVitroDeathRate_nk_mem_Ioo :
    repairedInVitroDeathRate (16 / 24) 39 ∈ Set.Ioo (7413 / 10000) (7415 / 10000) := by
  have hlog : Real.log (100 / 61) ∈ Set.Ioo (4942 / 10000) (1483 / 3000) :=
    log_mem_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show 0 < 8 by decide)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  rw [repairedInVitroDeathRate_def, Set.mem_Ioo]
  have harg : (1 / (1 - (39 : ℝ) / 100)) = 100 / 61 := by norm_num
  have htf : (1 / ((16 : ℝ) / 24)) = 3 / 2 := by norm_num
  rw [harg, htf]; exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩

/-- Numerical bound `θ_N = ln 2 / 11 ≈ 0.06301 day⁻¹` for an `11`-day NK cell half-life. -/
theorem halfLifeDecayRate_nk_mem_Ioo :
    halfLifeDecayRate 11 ∈ Set.Ioo (6300 / 100000) (6302 / 100000) := by
  have hlog : Real.log 2 ∈ Set.Ioo (693 / 1000) (69322 / 100000) :=
    log_mem_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show 0 < 8 by decide)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  rw [halfLifeDecayRate_def, Set.mem_Ioo]; exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩

/-- Numerical bounds on `halfLifeDecayRate` for the remaining five half-life calibrations:
`77` days (`θ_C ≈ 0.009`), `87` days (`θ_H ≈ 0.00797`), `18` days (`θ_R ≈ 0.03851`),
`17.56` days (`θ_B ≈ 0.0395`), and `21` days (`θ_X ≈ 0.033`). -/
theorem halfLifeDecayRate_table2_compartments_mem_Ioo :
    halfLifeDecayRate 77 ∈ Set.Ioo (899 / 100000) (901 / 100000) ∧
      halfLifeDecayRate 87 ∈ Set.Ioo (796 / 100000) (798 / 100000) ∧
      halfLifeDecayRate 18 ∈ Set.Ioo (3850 / 100000) (3852 / 100000) ∧
      halfLifeDecayRate (1756 / 100) ∈ Set.Ioo (3945 / 100000) (3955 / 100000) ∧
      halfLifeDecayRate 21 ∈ Set.Ioo (3299 / 100000) (3302 / 100000) := by
  have hlog : Real.log 2 ∈ Set.Ioo (6931 / 10000) (6932 / 10000) :=
    log_mem_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show 0 < 10 by decide)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  simp only [halfLifeDecayRate_def, Set.mem_Ioo]
  exact ⟨⟨by linarith [hlog.1], by linarith [hlog.2]⟩,
    ⟨by linarith [hlog.1], by linarith [hlog.2]⟩,
    ⟨by linarith [hlog.1], by linarith [hlog.2]⟩,
    ⟨by linarith [hlog.1], by linarith [hlog.2]⟩,
    ⟨by linarith [hlog.1], by linarith [hlog.2]⟩⟩

/-- Closed-form Treg population `R(t) = ratio * NE * exp (-thRE * t)` in the Treg–NK assay. -/
noncomputable def tregApoptosisR (NE ratio thRE t : ℝ) : ℝ := ratio * NE * Real.exp (-thRE * t)
theorem tregApoptosisR_def (NE ratio thRE t : ℝ) :
    tregApoptosisR NE ratio thRE t = ratio * NE * Real.exp (-thRE * t) := by rfl

/-- Closed-form NK population `N(t)` solving `N' = -thNE * N - gamN * R(t) ^ deltaN * N`. -/
noncomputable def tregApoptosisN (NE ratio thNE thRE gamN deltaN t : ℝ) : ℝ :=
  NE * Real.exp (-thNE * t -
    gamN * (ratio * NE) ^ deltaN * (1 - Real.exp (-deltaN * thRE * t)) / (deltaN * thRE))
theorem tregApoptosisN_def (NE ratio thNE thRE gamN deltaN t : ℝ) :
    tregApoptosisN NE ratio thNE thRE gamN deltaN t =
      NE * Real.exp (-thNE * t -
        gamN * (ratio * NE) ^ deltaN * (1 - Real.exp (-deltaN * thRE * t)) / (deltaN * thRE)) := by
  rfl

/-- Initial NK condition `N(0) = NE` for the Treg–NK apoptosis solution. -/
@[simp]
theorem tregApoptosisN_zero (NE ratio thNE thRE gamN deltaN : ℝ) :
    tregApoptosisN NE ratio thNE thRE gamN deltaN 0 = NE := by
  simp [tregApoptosisN_def]

/-- Initial Treg condition `R(0) = ratio * NE` for the Treg–NK apoptosis solution. -/
@[simp]
theorem tregApoptosisR_zero (NE ratio thRE : ℝ) :
    tregApoptosisR NE ratio thRE 0 = ratio * NE := by
  simp [tregApoptosisR_def]

/-- Exact ODE derivative `R'(t) = -thRE * R(t)` of `tregApoptosisR`. -/
theorem hasDerivAt_tregApoptosisR (NE ratio thRE t : ℝ) :
    HasDerivAt (tregApoptosisR NE ratio thRE) (-thRE * tregApoptosisR NE ratio thRE t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-thRE * s)) (Real.exp (-thRE * t) * -thRE) t := by
    simpa using (hasDerivAt_id t |>.const_mul (-thRE)).exp
  have hfun : tregApoptosisR NE ratio thRE = fun s ↦ ratio * NE * Real.exp (-thRE * s) := by
    ext s; exact tregApoptosisR_def NE ratio thRE s
  rw [hfun]; exact (hexp.const_mul (ratio * NE)).congr_deriv (by ring)

/-- Exact ODE derivative `N'(t) = -thNE * N(t) - powerTrophic gamN deltaN (R(t)) * N(t)` of
`tregApoptosisN`. -/
theorem hasDerivAt_tregApoptosisN {NE ratio : ℝ} (hNE : 0 ≤ NE) (hratio : 0 ≤ ratio) (thNE : ℝ)
    {thRE : ℝ} (hthRE : 0 < thRE) (gamN : ℝ) {deltaN : ℝ} (hdeltaN : 0 < deltaN) (t : ℝ) :
    HasDerivAt (tregApoptosisN NE ratio thNE thRE gamN deltaN)
      (-thNE * tregApoptosisN NE ratio thNE thRE gamN deltaN t -
        powerTrophic gamN deltaN (tregApoptosisR NE ratio thRE t) *
          tregApoptosisN NE ratio thNE thRE gamN deltaN t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-deltaN * thRE * s))
      (Real.exp (-deltaN * thRE * t) * (-deltaN * thRE)) t := by
    simpa [mul_assoc] using (hasDerivAt_id t |>.const_mul (-deltaN * thRE)).exp
  have hlin : HasDerivAt (fun s : ℝ ↦ -thNE * s) (-thNE) t := by
    simpa using (hasDerivAt_id t).const_mul (-thNE)
  have harg := hlin.fun_sub
    (((h1.const_sub 1).const_mul (gamN * (ratio * NE) ^ deltaN)).div_const (deltaN * thRE))
  have hfun : tregApoptosisN NE ratio thNE thRE gamN deltaN =
      fun s ↦ NE * Real.exp (-thNE * s -
        gamN * (ratio * NE) ^ deltaN * (1 - Real.exp (-deltaN * thRE * s)) / (deltaN * thRE)) := by
    ext s; exact tregApoptosisN_def NE ratio thNE thRE gamN deltaN s
  rw [hfun]; refine (harg.exp.const_mul NE).congr_deriv ?_; dsimp only
  rw [powerTrophic_def, tregApoptosisR_def,
    Real.mul_rpow (mul_nonneg hratio hNE) (Real.exp_nonneg _), ← Real.exp_mul]
  have hexp_eq : Real.exp (-thRE * t * deltaN) = Real.exp (-deltaN * thRE * t) := by congr 1; ring
  rw [hexp_eq]; field_simp [mul_ne_zero hdeltaN.ne' hthRE.ne']

/-- At `ratio = 0`, `tregApoptosisN` reduces to pure natural NK decay `NE * exp (-thNE * t)`. -/
theorem tregApoptosisN_ratio_zero (NE thNE thRE gamN : ℝ) {deltaN : ℝ} (hdeltaN : 0 < deltaN)
    (t : ℝ) : tregApoptosisN NE 0 thNE thRE gamN deltaN t = NE * Real.exp (-thNE * t) := by
  rw [tregApoptosisN_def, zero_mul, Real.zero_rpow hdeltaN.ne', mul_zero, zero_mul, zero_div,
    sub_zero]

/-- For `t > 0`, increasing `ratio ≥ 0` strictly decreases `tregApoptosisN`. -/
theorem strictAntiOn_tregApoptosisN_ratio {NE : ℝ} (hNE : 0 < NE) (thNE : ℝ)
    {thRE gamN deltaN t : ℝ} (hthRE : 0 < thRE) (hgamN : 0 < gamN) (hdeltaN : 0 < deltaN)
    (ht : 0 < t) :
    StrictAntiOn (fun ratio : ℝ ↦ tregApoptosisN NE ratio thNE thRE gamN deltaN t) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hr; dsimp only; rw [tregApoptosisN_def, tregApoptosisN_def]
  have hexp_lt : Real.exp (-deltaN * thRE * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hdeltaN hthRE])
  have hfac : 0 < gamN * (1 - Real.exp (-deltaN * thRE * t)) / (deltaN * thRE) :=
    div_pos (mul_pos hgamN (sub_pos.mpr hexp_lt)) (mul_pos hdeltaN hthRE)
  have hmul := mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow (mul_nonneg hr₁ hNE.le) (mul_lt_mul_of_pos_right hr hNE) hdeltaN) hfac
  have harg : -thNE * t - gamN * (r₂ * NE) ^ deltaN * (1 - Real.exp (-deltaN * thRE * t)) /
        (deltaN * thRE) <
      -thNE * t - gamN * (r₁ * NE) ^ deltaN * (1 - Real.exp (-deltaN * thRE * t)) /
        (deltaN * thRE) := by
    have hrew : ∀ x : ℝ, x * (gamN * (1 - Real.exp (-deltaN * thRE * t)) / (deltaN * thRE)) =
        gamN * x * (1 - Real.exp (-deltaN * thRE * t)) / (deltaN * thRE) := fun _ ↦ by ring
    linarith [hrew ((r₁ * NE) ^ deltaN), hrew ((r₂ * NE) ^ deltaN)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hNE

/-- Closed-form NK effector population `N(t) = ratio * TE * exp (-thNE * t)` in the *in vitro*
tumor lysis assay. -/
noncomputable def nkInVitroSol (TE ratio thNE t : ℝ) : ℝ := ratio * TE * Real.exp (-thNE * t)
theorem nkInVitroSol_def (TE ratio thNE t : ℝ) :
    nkInVitroSol TE ratio thNE t = ratio * TE * Real.exp (-thNE * t) := by rfl

/-- Initial condition and ODE derivative for `nkInVitroSol`. -/
theorem nkInVitroSol_ivp (TE ratio thNE t : ℝ) :
    nkInVitroSol TE ratio thNE 0 = ratio * TE ∧
      HasDerivAt (nkInVitroSol TE ratio thNE) (-thNE * nkInVitroSol TE ratio thNE t) t :=
  ⟨by simp [nkInVitroSol_def], hasDerivAt_tregApoptosisR TE ratio thNE t⟩

/-- Integral representation `T(t) = TE * exp (- ∫ s in 0..t, f (T s) (N s))` for any positive
solution `T` of `T'(s) = -f(T(s), N(s)) * T(s)`, `T(0) = TE` on `[0, t]`. -/
theorem tumorInVitro_eq_exp_neg_integral {f : ℝ → ℝ → ℝ} {T N : ℝ → ℝ} {TE t : ℝ} (ht : 0 ≤ t)
    (hT0 : T 0 = TE) (hT_pos : ∀ s ∈ Set.Icc 0 t, 0 < T s)
    (hf_cont : ContinuousOn (fun s ↦ f (T s) (N s)) (Set.Icc 0 t))
    (hT_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt T (-f (T s) (N s) * T s) (Set.Icc 0 t) s) :
    T t = TE * Real.exp (-∫ s in 0..t, f (T s) (N s)) := by
  have hT_cont : ContinuousOn T (Set.Icc 0 t) := fun s hs ↦ (hT_deriv s hs).continuousWithinAt
  have hlog_cont := hT_cont.log fun s hs ↦ (hT_pos s hs).ne'
  have hlog_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivWithinAt (fun u ↦ Real.log (T u)) (-f (T s) (N s)) (Set.Ioi s) s := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
    have hTs : 0 < T s := hT_pos s hs_mem
    have hd_right := (hT_deriv s hs_mem).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hs.1.le, hs.2⟩)
    exact (hd_right.log hTs.ne').congr_deriv (mul_div_cancel_right₀ (-f (T s) (N s)) hTs.ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hlog_cont hlog_deriv
    (hf_cont.neg.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg, hT0] at hftc
  have hlog_eq : Real.log (T t) = Real.log TE + -∫ s in 0..t, f (T s) (N s) := by linarith
  have hexp_eq := congrArg Real.exp hlog_eq
  rwa [Real.exp_log (hT_pos t ⟨ht, le_rfl⟩), Real.exp_add,
    Real.exp_log (hT0 ▸ hT_pos 0 ⟨le_rfl, ht⟩)] at hexp_eq

/-- For `f ≥ 0`, any positive solution `T` of the *in vitro* tumor lysis IVP satisfies
`T(t) ∈ (0, TE]` and `repairedLysisFraction TE (T t) ∈ [0, 1]`. -/
theorem tumorInVitro_bounds_and_lysisFraction {f : ℝ → ℝ → ℝ} {T N : ℝ → ℝ} {TE t : ℝ}
    (ht : 0 ≤ t) (hT0 : T 0 = TE) (hT_pos : ∀ s ∈ Set.Icc 0 t, 0 < T s)
    (hf_cont : ContinuousOn (fun s ↦ f (T s) (N s)) (Set.Icc 0 t))
    (hf_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ f (T s) (N s))
    (hT_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt T (-f (T s) (N s) * T s) (Set.Icc 0 t) s) :
    T t ∈ Set.Ioc 0 TE ∧ repairedLysisFraction TE (T t) ∈ Set.Icc 0 1 := by
  have hTE : 0 < TE := hT0 ▸ hT_pos 0 ⟨le_rfl, ht⟩
  have hTt : 0 < T t := hT_pos t ⟨ht, le_rfl⟩
  have hTt_le : T t ≤ TE := by
    rw [tumorInVitro_eq_exp_neg_integral ht hT0 hT_pos hf_cont hT_deriv]
    exact mul_le_of_le_one_right hTE.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht hf_nonneg)))
  refine ⟨⟨hTt, hTt_le⟩, ?_⟩
  rw [repairedLysisFraction_def, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hTt_le) hTE.le, (div_le_one hTE).mpr (by linarith)⟩

/-- At `ratio = 0`, any trophic response with `f y 0 = 0` yields `T(t) = TE` and zero
`repairedLysisFraction`. -/
theorem tumorInVitro_ratio_zero {f : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {TE thNE t : ℝ} (ht : 0 ≤ t)
    (hT0 : T 0 = TE) (hT_pos : ∀ s ∈ Set.Icc 0 t, 0 < T s) (hf0 : ∀ y : ℝ, f y 0 = 0)
    (hT_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt T (-f (T s) (nkInVitroSol TE 0 thNE s) * T s) (Set.Icc 0 t) s) :
    T t = TE ∧ repairedLysisFraction TE (T t) = 0 := by
  have hzero : ∀ s : ℝ, f (T s) (nkInVitroSol TE 0 thNE s) = 0 := fun s ↦ by
    rw [nkInVitroSol_def, zero_mul, zero_mul, hf0]
  have hf_cont : ContinuousOn (fun s ↦ f (T s) (nkInVitroSol TE 0 thNE s)) (Set.Icc 0 t) := by
    simpa [hzero] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 t))
  have hrep := tumorInVitro_eq_exp_neg_integral ht hT0 hT_pos hf_cont hT_deriv
  simp only [hzero, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one] at hrep
  exact ⟨hrep, by rw [hrep, repairedLysisFraction_def, sub_self, zero_div]⟩

/-- Zero specific lysis when `Tfinal = TE` in `repairedLysisFraction`, contrasted with
`printedLysisFormula TE TE ≠ 0` whenever `TE ≠ 0` and `TE ≠ 1`. -/
theorem repairedLysisFraction_self_zero_and_printed_ne_zero {TE : ℝ} (hTE0 : TE ≠ 0)
    (hTE1 : TE ≠ 1) :
    repairedLysisFraction TE TE = 0 ∧ printedLysisFormula TE TE ≠ 0 := by
  rw [repairedLysisFraction_def, printedLysisFormula_def, sub_self, zero_div]
  exact ⟨rfl, div_ne_zero (fun h ↦ hTE1 (by linarith)) hTE0⟩

end Papers.arxiv_2110_01545
