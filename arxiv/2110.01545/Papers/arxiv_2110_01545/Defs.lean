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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions for Breast Cancer Tumor–Immune Interactions with Rituximab

Formalization of the parameters, positivity and zero-tumor admissibility predicates,
Table 2 parameter sets, 8D and 7D ODE vector fields, `7 → 8` subspace embedding,
auxiliary growth/trophic/rituximab functions, homeostasis states, and zero-tumor
equilibrium linearization data for Bitsouni and Tsilidis (*Mathematical modeling of
tumor–immune system interactions: the effect of rituximab on breast cancer immune
response*, `arXiv:2110.01545v2`).

## Main declarations

* `Papers.arxiv_2110_01545.TumorImmuneParameters`,
  `Papers.arxiv_2110_01545.TumorImmuneParameters.IsPositive`,
  `Papers.arxiv_2110_01545.zeroTumorLambda`, `Papers.arxiv_2110_01545.zeroTumorCD8Denom`,
  `Papers.arxiv_2110_01545.TumorImmuneParameters.HasZeroTumorEq`.
* `Papers.arxiv_2110_01545.table2ParametersOf`, `Papers.arxiv_2110_01545.table2Baseline`,
  `Papers.arxiv_2110_01545.table2MDA231`, `Papers.arxiv_2110_01545.table2MDA453`,
  `Papers.arxiv_2110_01545.table2Breakdown`, `Papers.arxiv_2110_01545.table2Fig10`.
* `Papers.arxiv_2110_01545.tumorImmuneField`, `Papers.arxiv_2110_01545.noRituximabField`,
  `Papers.arxiv_2110_01545.embedSevenToEight`.
* `Papers.arxiv_2110_01545.logisticField`, `Papers.arxiv_2110_01545.gompertzianField`,
  `Papers.arxiv_2110_01545.logisticSol`, `Papers.arxiv_2110_01545.gompertzianSol`,
  `Papers.arxiv_2110_01545.sphereVolume`, `Papers.arxiv_2110_01545.powerTrophic`,
  `Papers.arxiv_2110_01545.hillTrophic`, `Papers.arxiv_2110_01545.hillRatioResponse`,
  `Papers.arxiv_2110_01545.michaelisTrophic`, `Papers.arxiv_2110_01545.halfLifeDecayRate`,
  `Papers.arxiv_2110_01545.printedLysisFormula`,
  `Papers.arxiv_2110_01545.repairedLysisFraction`,
  `Papers.arxiv_2110_01545.printedInVitroDeathRate`,
  `Papers.arxiv_2110_01545.repairedInVitroDeathRate`,
  `Papers.arxiv_2110_01545.rituximabStandardDomain`,
  `Papers.arxiv_2110_01545.rituximabDoseFn`.
* `Papers.arxiv_2110_01545.zeroTumorHomeostasis`,
  `Papers.arxiv_2110_01545.highTumorHomeostasis`,
  `Papers.arxiv_2110_01545.zeroTumorEq`, `Papers.arxiv_2110_01545.printedZeroTumorEq`,
  `Papers.arxiv_2110_01545.zeroTumorA11`, `Papers.arxiv_2110_01545.zeroTumorA22`,
  `Papers.arxiv_2110_01545.zeroTumorA31`, `Papers.arxiv_2110_01545.zeroTumorA33`,
  `Papers.arxiv_2110_01545.zeroTumorA34`, `Papers.arxiv_2110_01545.zeroTumorJacobian`,
  `Papers.arxiv_2110_01545.zeroTumorEig`.

## Source correspondence (`BT_2021.tex`, `arXiv:2110.01545v2`)

* `\label{mathmodel}`, `\label{LargeModelEquations}`
  (`\label{LargeModeldT}`–`\label{LargeModeldX}`):
  `TumorImmuneParameters`, `tumorImmuneField`, `noRituximabField`, `embedSevenToEight`.
* `\label{SectionLargeModelParameterEstimation}`, `\label{dBad}`: `table2ParametersOf`,
  `table2Baseline`, `table2MDA231`, `table2MDA453`, `table2Breakdown`,
  `table2Fig10`, `rituximabStandardDomain`, `rituximabDoseFn`.
* `\label{SectionLargeModelParameterEstimationTumourcells}`–%
  `\label{RituximabParamEstimationSection}`: `logisticField`, `gompertzianField`,
  `logisticSol`, `gompertzianSol`, `sphereVolume`, `powerTrophic`, `hillTrophic`,
  `hillRatioResponse`, `michaelisTrophic`, `halfLifeDecayRate`, `printedLysisFormula`,
  `repairedLysisFraction`.
* `\label{SectionEquilibriumStates}`: `zeroTumorHomeostasis`, `highTumorHomeostasis`.
* `\label{app:naturaldeath}`:
  `printedInVitroDeathRate`, `repairedInVitroDeathRate`.
* `\label{LinearStabilityLargeSection}`: `zeroTumorLambda`, `zeroTumorCD8Denom`,
  `TumorImmuneParameters.HasZeroTumorEq`, `zeroTumorEq`, `printedZeroTumorEq`, `zeroTumorA11`,
  `zeroTumorA22`, `zeroTumorA31`, `zeroTumorA33`, `zeroTumorA34`, `zeroTumorJacobian`,
  `zeroTumorEig`.

## Formalization Notes

* `\label{PercentSpecificLysisRelation}`: printed `(1 - T(t_{\mathrm{final}})) / T_E`
  (`printedLysisFormula`) omits `T_E` in the numerator (`repairedLysisFraction`).
* `\label{trophicFunctionsRelation2}`: printed `\gamma_N N^{\delta_N}` uses `N` for `R`.
* `\label{SectionLargeModelParameterEstimationTBregs}`: omits the minus sign on
  `\theta_{B_T} B_{T_1}` in the steady-state relation.
* `\label{naturalcellDeathInVitroRelation}`: printed `1 / (1 - p_E)` (`printedInVitroDeathRate`)
  omits `/ 100` (`repairedInVitroDeathRate`) for percentage reduction `p_E`.
* `\label{LinearStabilityLargeSection}`: `s_N` is printed for `\sigma_N` in `E^*`
  (`printedZeroTumorEq` vs `zeroTumorEq`) and in entries `(2,1)`, `(2,4)`, `(2,5)`, `A_{31}`
  of `\mathbf{J}(E^*)`.
-/

public section

namespace Papers.arxiv_2110_01545

/-- The 37 real-valued parameters governing the tumor–immune–rituximab ODE system. -/
@[ext]
structure TumorImmuneParameters where
  /-- Intrinsic logistic growth rate of breast cancer cells (`day⁻¹`). -/
  a : ℝ
  /-- Inverse carrying capacity of breast cancer cells (`cell⁻¹`). -/
  b : ℝ
  /-- Treg-induced NK cell inhibition coefficient (`cell⁻¹`). -/
  lamR : ℝ
  /-- Maximum rate of breast cancer cell lysis by NK cells (`day⁻¹`). -/
  c : ℝ
  /-- Hill coefficient for NK-induced breast cancer lysis. -/
  delta : ℝ
  /-- Value of `(N / T)^delta` for half-maximal NK toxicity. -/
  sN : ℝ
  /-- Maximum rate of breast cancer cell lysis by CD8⁺ T cells (`day⁻¹`). -/
  d : ℝ
  /-- Hill coefficient for CD8⁺ T-cell-induced breast cancer lysis. -/
  l : ℝ
  /-- Value of `(C / T)^l` for half-maximal CD8⁺ T-cell toxicity. -/
  sC : ℝ
  /-- Constant source rate of NK cells (`cell · day⁻¹`). -/
  sigN : ℝ
  /-- Natural death rate of NK cells (`day⁻¹`). -/
  thN : ℝ
  /-- Rate of NK cell exhaustion due to tumor interaction (`cell⁻¹ · day⁻¹`). -/
  p : ℝ
  /-- Rate of Treg-induced NK cell apoptosis (`cell^{-deltaN} · day⁻¹`). -/
  gamN : ℝ
  /-- NK cell resistance exponent to Treg-induced apoptosis. -/
  deltaN : ℝ
  /-- Rate of CD4⁺-T-cell-induced NK cell proliferation (`cell⁻¹ · day⁻¹`). -/
  kappa : ℝ
  /-- Constant source rate of CD8⁺ T cells (`cell · day⁻¹`). -/
  sigC : ℝ
  /-- Natural death rate of CD8⁺ T cells (`day⁻¹`). -/
  thC : ℝ
  /-- Rate of CD8⁺ T cell exhaustion due to tumor interaction (`cell⁻¹ · day⁻¹`). -/
  q : ℝ
  /-- Rate of Treg-induced CD8⁺ T cell suppression (`cell⁻¹ · day⁻¹`). -/
  gamC : ℝ
  /-- Rate of CD8⁺ T cell recruitment from NK-lysed tumor debris (`cell⁻¹ · day⁻¹`). -/
  r : ℝ
  /-- Maximum rate of CD8⁺ T cell recruitment due to tumor (`day⁻¹`). -/
  jC : ℝ
  /-- Tumor cell count for half-maximal CD8⁺ T cell recruitment (`cell`). -/
  kC : ℝ
  /-- Maximum rate of CD8⁺ T cell recruitment due to CD4⁺ T cells (`day⁻¹`). -/
  eta1 : ℝ
  /-- CD4⁺ T cell count for half-maximal CD8⁺ T cell recruitment (`cell`). -/
  eta2 : ℝ
  /-- Constant source rate of non-Treg CD4⁺ T cells (`cell · day⁻¹`). -/
  sigH : ℝ
  /-- Natural death rate of non-Treg CD4⁺ T cells (`day⁻¹`). -/
  thH : ℝ
  /-- Rate of non-Treg CD4⁺ T cell proliferation due to tumor with B cell help. -/
  jH : ℝ
  /-- Tumor cell count for half-maximal CD4⁺ T cell recruitment (`cell`). -/
  kH : ℝ
  /-- Rate of differentiation of non-Treg CD4⁺ T cells into Tregs via tBregs. -/
  c1 : ℝ
  /-- Constant source rate of Tregs (`cell · day⁻¹`). -/
  sigR : ℝ
  /-- Natural death rate of Tregs (`day⁻¹`). -/
  thR : ℝ
  /-- Constant source rate of non-tBreg B cells (`cell · day⁻¹`). -/
  sigB : ℝ
  /-- Natural death rate of non-tBreg B cells (`day⁻¹`). -/
  thB : ℝ
  /-- Rate of tumor-induced differentiation of B cells into tBregs (`cell⁻¹ · day⁻¹`). -/
  c2 : ℝ
  /-- Rate of rituximab-induced B cell apoptosis (`mL² · μg⁻² · day⁻¹`). -/
  gamB : ℝ
  /-- Natural death rate of tBregs (`day⁻¹`). -/
  thBT : ℝ
  /-- Excretion rate of rituximab (`day⁻¹`). -/
  thX : ℝ

namespace TumorImmuneParameters

/-- Strict positivity of all 37 model parameters. -/
def IsPositive (P : TumorImmuneParameters) : Prop :=
  0 < P.a ∧ 0 < P.b ∧ 0 < P.lamR ∧ 0 < P.c ∧ 0 < P.delta ∧ 0 < P.sN ∧
    0 < P.d ∧ 0 < P.l ∧ 0 < P.sC ∧ 0 < P.sigN ∧ 0 < P.thN ∧ 0 < P.p ∧ 0 < P.gamN ∧
    0 < P.deltaN ∧ 0 < P.kappa ∧ 0 < P.sigC ∧ 0 < P.thC ∧ 0 < P.q ∧ 0 < P.gamC ∧
    0 < P.r ∧ 0 < P.jC ∧ 0 < P.kC ∧ 0 < P.eta1 ∧ 0 < P.eta2 ∧ 0 < P.sigH ∧
    0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧ 0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧
    0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX

theorem isPositive_def (P : TumorImmuneParameters) :
    P.IsPositive =
      (0 < P.a ∧ 0 < P.b ∧ 0 < P.lamR ∧ 0 < P.c ∧ 0 < P.delta ∧ 0 < P.sN ∧
        0 < P.d ∧ 0 < P.l ∧ 0 < P.sC ∧ 0 < P.sigN ∧ 0 < P.thN ∧ 0 < P.p ∧ 0 < P.gamN ∧
        0 < P.deltaN ∧ 0 < P.kappa ∧ 0 < P.sigC ∧ 0 < P.thC ∧ 0 < P.q ∧ 0 < P.gamC ∧
        0 < P.r ∧ 0 < P.jC ∧ 0 < P.kC ∧ 0 < P.eta1 ∧ 0 < P.eta2 ∧ 0 < P.sigH ∧
        0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧ 0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧
        0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX) := by
  rfl

@[grind =]
theorem isPositive_iff (P : TumorImmuneParameters) :
    P.IsPositive ↔
      0 < P.a ∧ 0 < P.b ∧ 0 < P.lamR ∧ 0 < P.c ∧ 0 < P.delta ∧ 0 < P.sN ∧
        0 < P.d ∧ 0 < P.l ∧ 0 < P.sC ∧ 0 < P.sigN ∧ 0 < P.thN ∧ 0 < P.p ∧ 0 < P.gamN ∧
        0 < P.deltaN ∧ 0 < P.kappa ∧ 0 < P.sigC ∧ 0 < P.thC ∧ 0 < P.q ∧ 0 < P.gamC ∧
        0 < P.r ∧ 0 < P.jC ∧ 0 < P.kC ∧ 0 < P.eta1 ∧ 0 < P.eta2 ∧ 0 < P.sigH ∧
        0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧ 0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧
        0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX := by
  rfl

namespace IsPositive

variable {P : TumorImmuneParameters}

private theorem nkTail (h : P.IsPositive) :
    0 < P.sigN ∧ 0 < P.thN ∧ 0 < P.p ∧ 0 < P.gamN ∧ 0 < P.deltaN ∧ 0 < P.kappa ∧
      0 < P.sigC ∧ 0 < P.thC ∧ 0 < P.q ∧ 0 < P.gamC ∧ 0 < P.r ∧ 0 < P.jC ∧ 0 < P.kC ∧
      0 < P.eta1 ∧ 0 < P.eta2 ∧ 0 < P.sigH ∧ 0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧
      0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧ 0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧
      0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX := by
  exact h.2.2.2.2.2.2.2.2.2

private theorem cd8Tail (h : P.IsPositive) :
    0 < P.sigC ∧ 0 < P.thC ∧ 0 < P.q ∧ 0 < P.gamC ∧ 0 < P.r ∧ 0 < P.jC ∧ 0 < P.kC ∧
      0 < P.eta1 ∧ 0 < P.eta2 ∧ 0 < P.sigH ∧ 0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧
      0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧ 0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧
      0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX := by
  exact h.nkTail.2.2.2.2.2.2

private theorem cd4Tail (h : P.IsPositive) :
    0 < P.sigH ∧ 0 < P.thH ∧ 0 < P.jH ∧ 0 < P.kH ∧ 0 < P.c1 ∧ 0 < P.sigR ∧ 0 < P.thR ∧
      0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX := by
  exact h.cd8Tail.2.2.2.2.2.2.2.2.2

private theorem tregTail (h : P.IsPositive) :
    0 < P.sigR ∧ 0 < P.thR ∧ 0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧
      0 < P.thBT ∧ 0 < P.thX := by
  exact h.cd4Tail.2.2.2.2.2

private theorem bTail (h : P.IsPositive) :
    0 < P.sigB ∧ 0 < P.thB ∧ 0 < P.c2 ∧ 0 < P.gamB ∧ 0 < P.thBT ∧ 0 < P.thX := by
  exact h.tregTail.2.2

theorem a_pos (h : P.IsPositive) : 0 < P.a := by exact h.1
theorem b_pos (h : P.IsPositive) : 0 < P.b := by exact h.2.1
theorem lamR_pos (h : P.IsPositive) : 0 < P.lamR := by exact h.2.2.1
theorem c_pos (h : P.IsPositive) : 0 < P.c := by exact h.2.2.2.1
theorem delta_pos (h : P.IsPositive) : 0 < P.delta := by exact h.2.2.2.2.1
theorem sN_pos (h : P.IsPositive) : 0 < P.sN := by exact h.2.2.2.2.2.1
theorem d_pos (h : P.IsPositive) : 0 < P.d := by exact h.2.2.2.2.2.2.1
theorem l_pos (h : P.IsPositive) : 0 < P.l := by exact h.2.2.2.2.2.2.2.1
theorem sC_pos (h : P.IsPositive) : 0 < P.sC := by exact h.2.2.2.2.2.2.2.2.1
theorem sigN_pos (h : P.IsPositive) : 0 < P.sigN := by exact h.nkTail.1
theorem thN_pos (h : P.IsPositive) : 0 < P.thN := by exact h.nkTail.2.1
theorem p_pos (h : P.IsPositive) : 0 < P.p := by exact h.nkTail.2.2.1
theorem gamN_pos (h : P.IsPositive) : 0 < P.gamN := by exact h.nkTail.2.2.2.1
theorem deltaN_pos (h : P.IsPositive) : 0 < P.deltaN := by exact h.nkTail.2.2.2.2.1
theorem kappa_pos (h : P.IsPositive) : 0 < P.kappa := by exact h.nkTail.2.2.2.2.2.1
theorem sigC_pos (h : P.IsPositive) : 0 < P.sigC := by exact h.cd8Tail.1
theorem thC_pos (h : P.IsPositive) : 0 < P.thC := by exact h.cd8Tail.2.1
theorem q_pos (h : P.IsPositive) : 0 < P.q := by exact h.cd8Tail.2.2.1
theorem gamC_pos (h : P.IsPositive) : 0 < P.gamC := by exact h.cd8Tail.2.2.2.1
theorem r_pos (h : P.IsPositive) : 0 < P.r := by exact h.cd8Tail.2.2.2.2.1
theorem jC_pos (h : P.IsPositive) : 0 < P.jC := by exact h.cd8Tail.2.2.2.2.2.1
theorem kC_pos (h : P.IsPositive) : 0 < P.kC := by exact h.cd8Tail.2.2.2.2.2.2.1
theorem eta1_pos (h : P.IsPositive) : 0 < P.eta1 := by exact h.cd8Tail.2.2.2.2.2.2.2.1
theorem eta2_pos (h : P.IsPositive) : 0 < P.eta2 := by exact h.cd8Tail.2.2.2.2.2.2.2.2.1
theorem sigH_pos (h : P.IsPositive) : 0 < P.sigH := by exact h.cd4Tail.1
theorem thH_pos (h : P.IsPositive) : 0 < P.thH := by exact h.cd4Tail.2.1
theorem jH_pos (h : P.IsPositive) : 0 < P.jH := by exact h.cd4Tail.2.2.1
theorem kH_pos (h : P.IsPositive) : 0 < P.kH := by exact h.cd4Tail.2.2.2.1
theorem c1_pos (h : P.IsPositive) : 0 < P.c1 := by exact h.cd4Tail.2.2.2.2.1
theorem sigR_pos (h : P.IsPositive) : 0 < P.sigR := by exact h.tregTail.1
theorem thR_pos (h : P.IsPositive) : 0 < P.thR := by exact h.tregTail.2.1
theorem sigB_pos (h : P.IsPositive) : 0 < P.sigB := by exact h.bTail.1
theorem thB_pos (h : P.IsPositive) : 0 < P.thB := by exact h.bTail.2.1
theorem c2_pos (h : P.IsPositive) : 0 < P.c2 := by exact h.bTail.2.2.1
theorem gamB_pos (h : P.IsPositive) : 0 < P.gamB := by exact h.bTail.2.2.2.1
theorem thBT_pos (h : P.IsPositive) : 0 < P.thBT := by exact h.bTail.2.2.2.2.1
theorem thX_pos (h : P.IsPositive) : 0 < P.thX := by exact h.bTail.2.2.2.2.2

end IsPositive

end TumorImmuneParameters

/-- The quantity `\Lambda` appearing in the zero-tumor equilibrium NK coordinate and eigenvalue,
for general exponent `P.deltaN`. -/
noncomputable def zeroTumorLambda (P : TumorImmuneParameters) : ℝ :=
  -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * (P.sigR / P.thR) ^ P.deltaN

theorem zeroTumorLambda_def (P : TumorImmuneParameters) :
    zeroTumorLambda P =
      -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * (P.sigR / P.thR) ^ P.deltaN := by
  rfl

/-- The denominator appearing in the zero-tumor equilibrium CD8⁺ T cell coordinate. -/
noncomputable def zeroTumorCD8Denom (P : TumorImmuneParameters) : ℝ :=
  P.thC + P.gamC * (P.sigR / P.thR) - P.eta1 * P.sigH / (P.eta2 * P.thH + P.sigH)

theorem zeroTumorCD8Denom_def (P : TumorImmuneParameters) :
    zeroTumorCD8Denom P =
      P.thC + P.gamC * (P.sigR / P.thR) - P.eta1 * P.sigH / (P.eta2 * P.thH + P.sigH) := by
  rfl

namespace TumorImmuneParameters

/-- Admissibility condition ensuring that the zero-tumor equilibrium `zeroTumorEq P` exists
with positive immune cell coordinates. -/
def HasZeroTumorEq (P : TumorImmuneParameters) : Prop :=
  P.IsPositive ∧ 0 < zeroTumorLambda P ∧ 0 < zeroTumorCD8Denom P

theorem hasZeroTumorEq_def (P : TumorImmuneParameters) :
    P.HasZeroTumorEq =
      (P.IsPositive ∧ 0 < zeroTumorLambda P ∧ 0 < zeroTumorCD8Denom P) := by
  rfl

@[grind =]
theorem hasZeroTumorEq_iff (P : TumorImmuneParameters) :
    P.HasZeroTumorEq ↔ P.IsPositive ∧ 0 < zeroTumorLambda P ∧ 0 < zeroTumorCD8Denom P := by
  rfl

theorem HasZeroTumorEq.isPositive {P : TumorImmuneParameters} (h : P.HasZeroTumorEq) :
    P.IsPositive := by exact h.1
theorem HasZeroTumorEq.zeroTumorLambda_pos {P : TumorImmuneParameters} (h : P.HasZeroTumorEq) :
    0 < zeroTumorLambda P := by exact h.2.1
theorem HasZeroTumorEq.zeroTumorCD8Denom_pos {P : TumorImmuneParameters} (h : P.HasZeroTumorEq) :
    0 < zeroTumorCD8Denom P := by exact h.2.2

end TumorImmuneParameters

/-- Parameter family fixing all fixed values from Table 2 while varying `(c, delta, sN)`. -/
noncomputable def table2ParametersOf (c delta sN : ℝ) : TumorImmuneParameters :=
  { a := 17 / 100, b := 1 / 10 ^ 10, lamR := 1 / 10 ^ 8, c := c, delta := delta, sN := sN,
    d := 17 / 10, l := 17 / 10, sC := 35 / 1000, sigN := 113000000, thN := 6301 / 100000,
    p := 466 / 10 ^ 14, gamN := 1 / 10 ^ 6, deltaN := 1 / 2, kappa := 163 / 10 ^ 13,
    sigC := 30000000, thC := 9 / 1000, q := 3422 / 10 ^ 13, gamC := 1 / 10 ^ 6,
    r := 105 / 10 ^ 12, jC := 1245 / 10000, kC := 20190000, eta1 := 248 / 100,
    eta2 := 25036 / 10, sigH := 22000000, thH := 797 / 100000, jH := 445 / 10 ^ 14,
    kH := 25036 / 10, c1 := 121 / 10 ^ 12, sigR := 9240000, thR := 3851 / 100000,
    sigB := 31600000, thB := 395 / 10000, c2 := 17 / 10 ^ 14, gamB := 20,
    thBT := 39 / 1000, thX := 33 / 1000 }

theorem table2ParametersOf_def (c delta sN : ℝ) :
    table2ParametersOf c delta sN =
      { a := 17 / 100, b := 1 / 10 ^ 10, lamR := 1 / 10 ^ 8, c := c, delta := delta, sN := sN,
        d := 17 / 10, l := 17 / 10, sC := 35 / 1000, sigN := 113000000, thN := 6301 / 100000,
        p := 466 / 10 ^ 14, gamN := 1 / 10 ^ 6, deltaN := 1 / 2, kappa := 163 / 10 ^ 13,
        sigC := 30000000, thC := 9 / 1000, q := 3422 / 10 ^ 13, gamC := 1 / 10 ^ 6,
        r := 105 / 10 ^ 12, jC := 1245 / 10000, kC := 20190000, eta1 := 248 / 100,
        eta2 := 25036 / 10, sigH := 22000000, thH := 797 / 100000, jH := 445 / 10 ^ 14,
        kH := 25036 / 10, c1 := 121 / 10 ^ 12, sigR := 9240000, thR := 3851 / 100000,
        sigB := 31600000, thB := 395 / 10000, c2 := 17 / 10 ^ 14, gamB := 20,
        thBT := 39 / 1000, thX := 33 / 1000 } := by
  rfl

theorem table2ParametersOf_isPositive {c delta sN : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta) (hsN : 0 < sN) :
    (table2ParametersOf c delta sN).IsPositive := by
  rw [TumorImmuneParameters.isPositive_iff, table2ParametersOf_def]
  refine ⟨?_, ?_, ?_, hc, hdelta, hsN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num

/-- Baseline Table 2 parameter set (`c = 15`, `delta = 1`, `sN = 25`). -/
noncomputable def table2Baseline : TumorImmuneParameters := table2ParametersOf 15 1 25
theorem table2Baseline_def : table2Baseline = table2ParametersOf 15 1 25 := by rfl
theorem table2Baseline_isPositive : table2Baseline.IsPositive :=
  table2ParametersOf_isPositive (by norm_num) (by norm_num) (by norm_num)

/-- Table 2 parameter set fitted to MDA-MB-231/luc breast cancer lysis data
(`c = 11.2263`, `delta = 1.33332`, `sN = 39.222`). -/
noncomputable def table2MDA231 : TumorImmuneParameters :=
  table2ParametersOf (112263 / 10000) (133332 / 100000) (39222 / 1000)
theorem table2MDA231_def :
    table2MDA231 =
      table2ParametersOf (112263 / 10000) (133332 / 100000) (39222 / 1000) := by rfl
theorem table2MDA231_isPositive : table2MDA231.IsPositive :=
  table2ParametersOf_isPositive (by norm_num) (by norm_num) (by norm_num)

/-- Table 2 parameter set fitted to MDA-MB-453 breast cancer lysis data
(`c = 19.6448`, `delta = 0.8249`, `sN = 3.85119`). -/
noncomputable def table2MDA453 : TumorImmuneParameters :=
  table2ParametersOf (196448 / 10000) (8249 / 10000) (385119 / 100000)
theorem table2MDA453_def :
    table2MDA453 =
      table2ParametersOf (196448 / 10000) (8249 / 10000) (385119 / 100000) := by rfl
theorem table2MDA453_isPositive : table2MDA453.IsPositive :=
  table2ParametersOf_isPositive (by norm_num) (by norm_num) (by norm_num)

/-- Immune surveillance breakdown parameter set (`c = 0.1`, `d = 0.1`, `delta = 1`, `sN = 25`). -/
noncomputable def table2Breakdown : TumorImmuneParameters :=
  { table2ParametersOf (1 / 10) 1 25 with d := 1 / 10 }
theorem table2Breakdown_def :
    table2Breakdown = { table2ParametersOf (1 / 10) 1 25 with d := 1 / 10 } := by rfl
theorem table2Breakdown_isPositive : table2Breakdown.IsPositive := by
  rw [TumorImmuneParameters.isPositive_iff, table2Breakdown_def, table2ParametersOf_def]
  norm_num

/-- Parameter family with `c = 19` and `sN = 4` as a function of the Hill exponent `delta`. -/
noncomputable def table2Fig10 (delta : ℝ) : TumorImmuneParameters :=
  table2ParametersOf 19 delta 4
theorem table2Fig10_def (delta : ℝ) :
    table2Fig10 delta = table2ParametersOf 19 delta 4 := by rfl
theorem table2Fig10_isPositive {delta : ℝ} (hdelta : 0 < delta) :
    (table2Fig10 delta).IsPositive :=
  table2ParametersOf_isPositive (by norm_num) hdelta (by norm_num)

/-- Full 8-dimensional ODE vector field on `(T, N, C, H, R, B, B_T, X)` with rituximab
infusion rate `v(t)`. -/
noncomputable def tumorImmuneField (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    match i.1 with
    | 0 => P.a * x 0 * (1 - P.b * x 0) -
        P.c * Real.exp (-P.lamR * x 4) *
          (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
        P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0
    | 1 => P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
        P.kappa * x 3 * x 1
    | 2 => P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
        P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2
    | 3 => P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6
    | 4 => P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6
    | 5 => P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5 - P.gamB * x 7 ^ 2 * x 5
    | 6 => -P.thBT * x 6 + P.c2 * x 0 * x 5
    | _ => -P.thX * x 7 + v t

theorem tumorImmuneField_def (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x =
      WithLp.toLp 2 (fun i : Fin 8 ↦
        match i.1 with
        | 0 => P.a * x 0 * (1 - P.b * x 0) -
            P.c * Real.exp (-P.lamR * x 4) *
              (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
            P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0
        | 1 => P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
            P.kappa * x 3 * x 1
        | 2 => P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
            P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2
        | 3 => P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6
        | 4 => P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6
        | 5 => P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5 - P.gamB * x 7 ^ 2 * x 5
        | 6 => -P.thBT * x 6 + P.c2 * x 0 * x 5
        | _ => -P.thX * x 7 + v t) := by
  rfl

@[simp, grind =]
theorem tumorImmuneField_apply_zero (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 0 =
      P.a * x 0 * (1 - P.b * x 0) -
        P.c * Real.exp (-P.lamR * x 4) *
          (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
        P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_one (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 1 =
      P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
        P.kappa * x 3 * x 1 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_two (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 2 =
      P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
        P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_three (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 3 =
      P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_four (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 4 = P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_five (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 5 =
      P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5 - P.gamB * x 7 ^ 2 * x 5 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_six (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 6 = -P.thBT * x 6 + P.c2 * x 0 * x 5 := by rfl
@[simp, grind =]
theorem tumorImmuneField_apply_seven (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 7 = -P.thX * x 7 + v t := by rfl

/-- Reduced 7-dimensional autonomous ODE vector field on `(T, N, C, H, R, B, B_T)` in the
absence of rituximab (`X = 0`, `v = 0`). -/
noncomputable def noRituximabField (P : TumorImmuneParameters)
    (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun i : Fin 7 ↦
    match i.1 with
    | 0 => P.a * x 0 * (1 - P.b * x 0) -
        P.c * Real.exp (-P.lamR * x 4) *
          (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
        P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0
    | 1 => P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
        P.kappa * x 3 * x 1
    | 2 => P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
        P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2
    | 3 => P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6
    | 4 => P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6
    | 5 => P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5
    | _ => -P.thBT * x 6 + P.c2 * x 0 * x 5

theorem noRituximabField_def (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x =
      WithLp.toLp 2 (fun i : Fin 7 ↦
        match i.1 with
        | 0 => P.a * x 0 * (1 - P.b * x 0) -
            P.c * Real.exp (-P.lamR * x 4) *
              (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
            P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0
        | 1 => P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
            P.kappa * x 3 * x 1
        | 2 => P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
            P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2
        | 3 => P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6
        | 4 => P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6
        | 5 => P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5
        | _ => -P.thBT * x 6 + P.c2 * x 0 * x 5) := by
  rfl

@[simp, grind =]
theorem noRituximabField_apply_zero (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 0 =
      P.a * x 0 * (1 - P.b * x 0) -
        P.c * Real.exp (-P.lamR * x 4) *
          (x 1 ^ P.delta / (P.sN * x 0 ^ P.delta + x 1 ^ P.delta)) * x 0 -
        P.d * (x 2 ^ P.l / (P.sC * x 0 ^ P.l + x 2 ^ P.l)) * x 0 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_one (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 1 =
      P.sigN - P.thN * x 1 - P.p * x 0 * x 1 - P.gamN * x 4 ^ P.deltaN * x 1 +
        P.kappa * x 3 * x 1 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_two (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 2 =
      P.sigC - P.thC * x 2 - P.q * x 0 * x 2 - P.gamC * x 4 * x 2 + P.r * x 1 * x 0 +
        P.jC * x 0 / (P.kC + x 0) * x 2 + P.eta1 * x 3 / (P.eta2 + x 3) * x 2 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_three (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 3 =
      P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 - P.c1 * x 3 * x 6 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_four (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 4 = P.sigR - P.thR * x 4 + P.c1 * x 3 * x 6 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_five (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 5 = P.sigB - P.thB * x 5 - P.c2 * x 0 * x 5 := by rfl
@[simp, grind =]
theorem noRituximabField_apply_six (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 6 = -P.thBT * x 6 + P.c2 * x 0 * x 5 := by rfl

/-- Canonical continuous linear embedding of `EuclideanSpace ℝ (Fin 7)` into the `X = 0`
subspace of `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def embedSevenToEight :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc (fun i : Fin 7 ↦ x i) (0 : ℝ))
      map_add' := by
        intro x y; ext i; refine Fin.lastCases (by simp [Fin.snoc]) (fun j ↦ by simp) i
      map_smul' := by
        intro c x; ext i; refine Fin.lastCases (by simp [Fin.snoc]) (fun j ↦ by simp) i }

theorem embedSevenToEight_def (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x = WithLp.toLp 2 (Fin.snoc (fun i : Fin 7 ↦ x i) (0 : ℝ)) := by
  rfl

@[simp, grind =]
theorem embedSevenToEight_apply_castSucc (x : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    embedSevenToEight x i.castSucc = x i := by
  simp [embedSevenToEight_def]
@[simp, grind =]
theorem embedSevenToEight_apply_last (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x (Fin.last 7) = 0 := by
  simp [embedSevenToEight_def, Fin.snoc]
@[simp, grind =]
theorem embedSevenToEight_apply_zero (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 0 = x 0 := embedSevenToEight_apply_castSucc x 0
@[simp, grind =]
theorem embedSevenToEight_apply_one (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 1 = x 1 := embedSevenToEight_apply_castSucc x 1
@[simp, grind =]
theorem embedSevenToEight_apply_two (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 2 = x 2 := embedSevenToEight_apply_castSucc x 2
@[simp, grind =]
theorem embedSevenToEight_apply_three (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 3 = x 3 := embedSevenToEight_apply_castSucc x 3
@[simp, grind =]
theorem embedSevenToEight_apply_four (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 4 = x 4 := embedSevenToEight_apply_castSucc x 4
@[simp, grind =]
theorem embedSevenToEight_apply_five (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 5 = x 5 := embedSevenToEight_apply_castSucc x 5
@[simp, grind =]
theorem embedSevenToEight_apply_six (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 6 = x 6 := embedSevenToEight_apply_castSucc x 6
@[simp, grind =]
theorem embedSevenToEight_apply_seven (x : EuclideanSpace ℝ (Fin 7)) :
    embedSevenToEight x 7 = 0 := embedSevenToEight_apply_last x

theorem embedSevenToEight_norm (x : EuclideanSpace ℝ (Fin 7)) :
    ‖embedSevenToEight x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp

/-- Logistic growth vector field `r p (1 - p / K)`. -/
noncomputable def logisticField (r K p : ℝ) : ℝ := r * p * (1 - p / K)
theorem logisticField_def (r K p : ℝ) : logisticField r K p = r * p * (1 - p / K) := by rfl

/-- Gompertzian growth vector field `r p \ln (K / p)`. -/
noncomputable def gompertzianField (r K p : ℝ) : ℝ := r * p * Real.log (K / p)
theorem gompertzianField_def (r K p : ℝ) :
    gompertzianField r K p = r * p * Real.log (K / p) := by rfl

/-- Closed-form solution to the logistic initial value problem with `p(0) = p₀`. -/
noncomputable def logisticSol (r K p₀ t : ℝ) : ℝ :=
  K * p₀ / (p₀ + (K - p₀) * Real.exp (-r * t))
theorem logisticSol_def (r K p₀ t : ℝ) :
    logisticSol r K p₀ t = K * p₀ / (p₀ + (K - p₀) * Real.exp (-r * t)) := by rfl

/-- Closed-form solution to the Gompertzian initial value problem with `p(0) = p₀`. -/
noncomputable def gompertzianSol (r K p₀ t : ℝ) : ℝ :=
  K * (p₀ / K) ^ Real.exp (-r * t)
theorem gompertzianSol_def (r K p₀ t : ℝ) :
    gompertzianSol r K p₀ t = K * (p₀ / K) ^ Real.exp (-r * t) := by rfl

/-- Volume of a sphere with given `diameter`. -/
noncomputable def sphereVolume (diameter : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * (diameter / 2) ^ 3
theorem sphereVolume_def (diameter : ℝ) :
    sphereVolume diameter = (4 / 3 : ℝ) * Real.pi * (diameter / 2) ^ 3 := by rfl

/-- Power-law trophic response `c x ^ delta`. -/
noncomputable def powerTrophic (c delta x : ℝ) : ℝ := c * x ^ delta
theorem powerTrophic_def (c delta x : ℝ) : powerTrophic c delta x = c * x ^ delta := by rfl

/-- Rational Hill trophic response `c x ^ delta / (s + x ^ delta)`. -/
noncomputable def hillTrophic (c s delta x : ℝ) : ℝ := c * x ^ delta / (s + x ^ delta)
theorem hillTrophic_def (c s delta x : ℝ) :
    hillTrophic c s delta x = c * x ^ delta / (s + x ^ delta) := by rfl

/-- Ratio-dependent Hill response `c N ^ delta / (s T ^ delta + N ^ delta)`. -/
noncomputable def hillRatioResponse (c s delta T N : ℝ) : ℝ :=
  c * (N ^ delta / (s * T ^ delta + N ^ delta))
theorem hillRatioResponse_def (c s delta T N : ℝ) :
    hillRatioResponse c s delta T N = c * (N ^ delta / (s * T ^ delta + N ^ delta)) := by rfl

/-- Michaelis–Menten trophic response `c x / (k + x)`. -/
noncomputable def michaelisTrophic (c k x : ℝ) : ℝ := c * x / (k + x)
theorem michaelisTrophic_def (c k x : ℝ) :
    michaelisTrophic c k x = c * x / (k + x) := by rfl

/-- Exponential decay rate `\ln 2 / tHalf` corresponding to half-life `tHalf`. -/
noncomputable def halfLifeDecayRate (tHalf : ℝ) : ℝ := Real.log 2 / tHalf
theorem halfLifeDecayRate_def (tHalf : ℝ) :
    halfLifeDecayRate tHalf = Real.log 2 / tHalf := by rfl

/-- Printed lysis formula `(1 - Tfinal) / TE` from the source text. -/
noncomputable def printedLysisFormula (TE Tfinal : ℝ) : ℝ := (1 - Tfinal) / TE
theorem printedLysisFormula_def (TE Tfinal : ℝ) :
    printedLysisFormula TE Tfinal = (1 - Tfinal) / TE := by rfl

/-- Repaired fractional lysis `(TE - Tfinal) / TE` of initial target population `TE`. -/
noncomputable def repairedLysisFraction (TE Tfinal : ℝ) : ℝ := (TE - Tfinal) / TE
theorem repairedLysisFraction_def (TE Tfinal : ℝ) :
    repairedLysisFraction TE Tfinal = (TE - Tfinal) / TE := by rfl

/-- Printed *in vitro* death rate formula `(1 / tF) \ln (1 / (1 - pE))`. -/
noncomputable def printedInVitroDeathRate (tF pE : ℝ) : ℝ :=
  (1 / tF) * Real.log (1 / (1 - pE))
theorem printedInVitroDeathRate_def (tF pE : ℝ) :
    printedInVitroDeathRate tF pE = (1 / tF) * Real.log (1 / (1 - pE)) := by rfl

/-- Repaired *in vitro* death rate formula `(1 / tF) \ln (1 / (1 - pE / 100))` for percentage
reduction `pE`. -/
noncomputable def repairedInVitroDeathRate (tF pE : ℝ) : ℝ :=
  (1 / tF) * Real.log (1 / (1 - pE / 100))
theorem repairedInVitroDeathRate_def (tF pE : ℝ) :
    repairedInVitroDeathRate tF pE = (1 / tF) * Real.log (1 / (1 - pE / 100)) := by rfl

/-- Standard four-weekly rituximab infusion domain `D` (days `0`, `7`, `14`, `21`, each over
duration `0.16` day). -/
noncomputable def rituximabStandardDomain : Set ℝ :=
  Set.Icc 0 (16 / 100) ∪ Set.Icc 7 (7 + 16 / 100) ∪
    Set.Icc 14 (14 + 16 / 100) ∪ Set.Icc 21 (21 + 16 / 100)

theorem rituximabStandardDomain_def :
    rituximabStandardDomain =
      Set.Icc 0 (16 / 100) ∪ Set.Icc 7 (7 + 16 / 100) ∪
        Set.Icc 14 (14 + 16 / 100) ∪ Set.Icc 21 (21 + 16 / 100) := by
  rfl

@[simp, grind =]
theorem mem_rituximabStandardDomain_iff (t : ℝ) :
    t ∈ rituximabStandardDomain ↔
      (0 ≤ t ∧ t ≤ 16 / 100) ∨ (7 ≤ t ∧ t ≤ 7 + 16 / 100) ∨
        (14 ≤ t ∧ t ≤ 14 + 16 / 100) ∨ (21 ≤ t ∧ t ≤ 21 + 16 / 100) := by
  simp only [rituximabStandardDomain_def, Set.mem_union, Set.mem_Icc]
  tauto

/-- Standard rituximab infusion schedule function `v(t)` (`765 μg · mL⁻¹ · day⁻¹` on
`rituximabStandardDomain`, `0` elsewhere). -/
noncomputable def rituximabDoseFn (t : ℝ) : ℝ :=
  Set.indicator rituximabStandardDomain (fun _ ↦ 765) t

theorem rituximabDoseFn_def (t : ℝ) :
    rituximabDoseFn t = Set.indicator rituximabStandardDomain (fun _ ↦ 765) t := by
  rfl

theorem rituximabDoseFn_eq_ite (t : ℝ) [Decidable (t ∈ rituximabStandardDomain)] :
    rituximabDoseFn t = if t ∈ rituximabStandardDomain then 765 else 0 := by
  by_cases ht : t ∈ rituximabStandardDomain <;> simp [rituximabDoseFn_def, ht]

@[simp, grind =]
theorem rituximabDoseFn_of_mem {t : ℝ} (ht : t ∈ rituximabStandardDomain) :
    rituximabDoseFn t = 765 :=
  Set.indicator_of_mem ht _

@[simp, grind =]
theorem rituximabDoseFn_of_notMem {t : ℝ} (ht : t ∉ rituximabStandardDomain) :
    rituximabDoseFn t = 0 :=
  Set.indicator_of_notMem ht _

/-- Biological zero-tumor homeostasis state `E_0` in `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def zeroTumorHomeostasis : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun i : Fin 7 ↦
    match i.1 with
    | 0 => 0 | 1 => 3380000000 | 2 => 126300 | 3 => 2760000000
    | 4 => 240000000 | 5 => 800000000 | _ => 0

theorem zeroTumorHomeostasis_def :
    zeroTumorHomeostasis =
      WithLp.toLp 2 (fun i : Fin 7 ↦
        match i.1 with
        | 0 => 0 | 1 => 3380000000 | 2 => 126300 | 3 => 2760000000
        | 4 => 240000000 | 5 => 800000000 | _ => 0) := by
  rfl

@[simp, grind =] theorem zeroTumorHomeostasis_apply_zero : zeroTumorHomeostasis 0 = 0 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_one :
    zeroTumorHomeostasis 1 = 3380000000 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_two :
    zeroTumorHomeostasis 2 = 126300 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_three :
    zeroTumorHomeostasis 3 = 2760000000 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_four :
    zeroTumorHomeostasis 4 = 240000000 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_five :
    zeroTumorHomeostasis 5 = 800000000 := by rfl
@[simp, grind =] theorem zeroTumorHomeostasis_apply_six : zeroTumorHomeostasis 6 = 0 := by rfl

/-- Biological high-tumor homeostasis state `E_1` in `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def highTumorHomeostasis : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun i : Fin 7 ↦
    match i.1 with
    | 0 => 10000000000 | 1 => 1250000000 | 2 => 2634000 | 3 => 2556210000
    | 4 => 508790000 | 5 => 767000000 | _ => 33400000

theorem highTumorHomeostasis_def :
    highTumorHomeostasis =
      WithLp.toLp 2 (fun i : Fin 7 ↦
        match i.1 with
        | 0 => 10000000000 | 1 => 1250000000 | 2 => 2634000 | 3 => 2556210000
        | 4 => 508790000 | 5 => 767000000 | _ => 33400000) := by
  rfl

@[simp, grind =] theorem highTumorHomeostasis_apply_zero :
    highTumorHomeostasis 0 = 10000000000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_one :
    highTumorHomeostasis 1 = 1250000000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_two :
    highTumorHomeostasis 2 = 2634000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_three :
    highTumorHomeostasis 3 = 2556210000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_four :
    highTumorHomeostasis 4 = 508790000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_five :
    highTumorHomeostasis 5 = 767000000 := by rfl
@[simp, grind =] theorem highTumorHomeostasis_apply_six :
    highTumorHomeostasis 6 = 33400000 := by rfl

/-- Analytic zero-tumor equilibrium `E^*` of `noRituximabField P` for general `P.deltaN`. -/
noncomputable def zeroTumorEq (P : TumorImmuneParameters) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun i : Fin 7 ↦
    match i.1 with
    | 0 => 0 | 1 => P.thH * P.sigN / zeroTumorLambda P | 2 => P.sigC / zeroTumorCD8Denom P
    | 3 => P.sigH / P.thH | 4 => P.sigR / P.thR | 5 => P.sigB / P.thB | _ => 0

theorem zeroTumorEq_def (P : TumorImmuneParameters) :
    zeroTumorEq P =
      WithLp.toLp 2 (fun i : Fin 7 ↦
        match i.1 with
        | 0 => 0 | 1 => P.thH * P.sigN / zeroTumorLambda P | 2 => P.sigC / zeroTumorCD8Denom P
        | 3 => P.sigH / P.thH | 4 => P.sigR / P.thR | 5 => P.sigB / P.thB | _ => 0) := by
  rfl

@[simp, grind =]
theorem zeroTumorEq_apply_zero (P : TumorImmuneParameters) : zeroTumorEq P 0 = 0 := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_one (P : TumorImmuneParameters) :
    zeroTumorEq P 1 = P.thH * P.sigN / zeroTumorLambda P := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_two (P : TumorImmuneParameters) :
    zeroTumorEq P 2 = P.sigC / zeroTumorCD8Denom P := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_three (P : TumorImmuneParameters) :
    zeroTumorEq P 3 = P.sigH / P.thH := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_four (P : TumorImmuneParameters) :
    zeroTumorEq P 4 = P.sigR / P.thR := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_five (P : TumorImmuneParameters) :
    zeroTumorEq P 5 = P.sigB / P.thB := by rfl
@[simp, grind =]
theorem zeroTumorEq_apply_six (P : TumorImmuneParameters) : zeroTumorEq P 6 = 0 := by rfl

/-- Printed zero-tumor equilibrium formula from the source text, with `P.sN` in place of
`P.sigN` and `\sqrt{P.sigR / P.thR}` in the NK denominator. -/
noncomputable def printedZeroTumorEq (P : TumorImmuneParameters) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun i : Fin 7 ↦
    match i.1 with
    | 0 => 0
    | 1 => P.thH * P.sN /
        (-P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR))
    | 2 => P.sigC / zeroTumorCD8Denom P
    | 3 => P.sigH / P.thH | 4 => P.sigR / P.thR | 5 => P.sigB / P.thB | _ => 0

theorem printedZeroTumorEq_def (P : TumorImmuneParameters) :
    printedZeroTumorEq P =
      WithLp.toLp 2 (fun i : Fin 7 ↦
        match i.1 with
        | 0 => 0
        | 1 => P.thH * P.sN /
            (-P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR))
        | 2 => P.sigC / zeroTumorCD8Denom P
        | 3 => P.sigH / P.thH | 4 => P.sigR / P.thR | 5 => P.sigB / P.thB | _ => 0) := by
  rfl

@[simp, grind =]
theorem printedZeroTumorEq_apply_zero (P : TumorImmuneParameters) :
    printedZeroTumorEq P 0 = 0 := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_one (P : TumorImmuneParameters) :
    printedZeroTumorEq P 1 =
      P.thH * P.sN /
        (-P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR)) := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_two (P : TumorImmuneParameters) :
    printedZeroTumorEq P 2 = P.sigC / zeroTumorCD8Denom P := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_three (P : TumorImmuneParameters) :
    printedZeroTumorEq P 3 = P.sigH / P.thH := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_four (P : TumorImmuneParameters) :
    printedZeroTumorEq P 4 = P.sigR / P.thR := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_five (P : TumorImmuneParameters) :
    printedZeroTumorEq P 5 = P.sigB / P.thB := by rfl
@[simp, grind =]
theorem printedZeroTumorEq_apply_six (P : TumorImmuneParameters) :
    printedZeroTumorEq P 6 = 0 := by rfl

/-- Diagonal `(0, 0)` entry `A₁₁` of the Jacobian `zeroTumorJacobian P`. -/
noncomputable def zeroTumorA11 (P : TumorImmuneParameters) : ℝ :=
  P.a - P.c * Real.exp (-P.lamR * P.sigR / P.thR) - P.d
theorem zeroTumorA11_def (P : TumorImmuneParameters) :
    zeroTumorA11 P = P.a - P.c * Real.exp (-P.lamR * P.sigR / P.thR) - P.d := by rfl

/-- Diagonal `(1, 1)` entry `A₂₂` of the Jacobian `zeroTumorJacobian P`. -/
noncomputable def zeroTumorA22 (P : TumorImmuneParameters) : ℝ :=
  P.kappa * P.sigH / P.thH - P.thN - P.gamN * (P.sigR / P.thR) ^ P.deltaN
theorem zeroTumorA22_def (P : TumorImmuneParameters) :
    zeroTumorA22 P = P.kappa * P.sigH / P.thH - P.thN - P.gamN * (P.sigR / P.thR) ^ P.deltaN := by
  rfl
theorem zeroTumorA22_eq (P : TumorImmuneParameters) (h : P.thH ≠ 0) :
    zeroTumorA22 P = -(zeroTumorLambda P / P.thH) := by
  rw [zeroTumorA22_def, zeroTumorLambda_def]
  field_simp
  ring

/-- Subdiagonal `(2, 0)` entry `A₃₁` of the Jacobian `zeroTumorJacobian P`. -/
noncomputable def zeroTumorA31 (P : TumorImmuneParameters) : ℝ :=
  (P.sigC * P.thR * (P.jC - P.q * P.kC) * (P.eta2 * P.thH + P.sigH)) /
      (P.gamC * P.kC * P.sigR * (P.eta2 * P.thH + P.sigH) +
        P.kC * P.thR * (P.sigH * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH)) +
    P.r * P.thH * P.sigN / zeroTumorLambda P
theorem zeroTumorA31_def (P : TumorImmuneParameters) :
    zeroTumorA31 P =
      (P.sigC * P.thR * (P.jC - P.q * P.kC) * (P.eta2 * P.thH + P.sigH)) /
          (P.gamC * P.kC * P.sigR * (P.eta2 * P.thH + P.sigH) +
            P.kC * P.thR * (P.sigH * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH)) +
        P.r * P.thH * P.sigN / zeroTumorLambda P := by rfl

/-- Diagonal `(2, 2)` entry `A₃₃ = -zeroTumorCD8Denom P` of `zeroTumorJacobian P`. -/
noncomputable def zeroTumorA33 (P : TumorImmuneParameters) : ℝ := -zeroTumorCD8Denom P
theorem zeroTumorA33_def (P : TumorImmuneParameters) :
    zeroTumorA33 P = -zeroTumorCD8Denom P := by rfl

/-- Off-diagonal `(2, 3)` entry `A₃₄` of `zeroTumorJacobian P`. -/
noncomputable def zeroTumorA34 (P : TumorImmuneParameters) : ℝ :=
  (P.eta1 * P.eta2 * P.sigC * P.thH ^ 2 * P.thR) /
    ((P.eta2 * P.thH + P.sigH) *
      (P.gamC * P.sigR * (P.eta2 * P.thH + P.sigH) +
        P.sigH * P.thR * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH * P.thR))
theorem zeroTumorA34_def (P : TumorImmuneParameters) :
    zeroTumorA34 P =
      (P.eta1 * P.eta2 * P.sigC * P.thH ^ 2 * P.thR) /
        ((P.eta2 * P.thH + P.sigH) *
          (P.gamC * P.sigR * (P.eta2 * P.thH + P.sigH) +
            P.sigH * P.thR * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH * P.thR)) := by rfl

/-- Jacobian matrix `\mathbf{J}(E^*)` of `noRituximabField P` at `zeroTumorEq P` for general
exponent `P.deltaN`. -/
noncomputable def zeroTumorJacobian (P : TumorImmuneParameters) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j : Fin 7 ↦
    match i.1, j.1 with
    | 0, 0 => zeroTumorA11 P
    | 1, 0 => -P.p * P.thH * P.sigN / zeroTumorLambda P
    | 1, 1 => -(zeroTumorLambda P / P.thH)
    | 1, 3 => P.kappa * P.thH * P.sigN / zeroTumorLambda P
    | 1, 4 =>
      -P.thH * P.gamN * P.sigN * P.deltaN * (P.sigR / P.thR) ^ (P.deltaN - 1) /
        zeroTumorLambda P
    | 2, 0 => zeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
    | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
    | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
    | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
    | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
    | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
    | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
    | _, _ => 0

theorem zeroTumorJacobian_def (P : TumorImmuneParameters) :
    zeroTumorJacobian P =
      Matrix.of (fun i j : Fin 7 ↦
        match i.1, j.1 with
        | 0, 0 => zeroTumorA11 P
        | 1, 0 => -P.p * P.thH * P.sigN / zeroTumorLambda P
        | 1, 1 => -(zeroTumorLambda P / P.thH)
        | 1, 3 => P.kappa * P.thH * P.sigN / zeroTumorLambda P
        | 1, 4 =>
          -P.thH * P.gamN * P.sigN * P.deltaN * (P.sigR / P.thR) ^ (P.deltaN - 1) /
            zeroTumorLambda P
        | 2, 0 => zeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
        | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
        | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
        | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
        | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
        | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
        | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
        | _, _ => 0) := by
  rfl

@[simp, grind =]
theorem zeroTumorJacobian_apply (P : TumorImmuneParameters) (i j : Fin 7) :
    zeroTumorJacobian P i j =
      match i.1, j.1 with
      | 0, 0 => zeroTumorA11 P
      | 1, 0 => -P.p * P.thH * P.sigN / zeroTumorLambda P
      | 1, 1 => -(zeroTumorLambda P / P.thH)
      | 1, 3 => P.kappa * P.thH * P.sigN / zeroTumorLambda P
      | 1, 4 =>
        -P.thH * P.gamN * P.sigN * P.deltaN * (P.sigR / P.thR) ^ (P.deltaN - 1) /
          zeroTumorLambda P
      | 2, 0 => zeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
      | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
      | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
      | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
      | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
      | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
      | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
      | _, _ => 0 := by
  rfl

/-- The seven eigenvalues `λ₁, ..., λ₇` of `zeroTumorJacobian P` ordered as in Appendix C. -/
noncomputable def zeroTumorEig (P : TumorImmuneParameters) (i : Fin 7) : ℝ :=
  match i.1 with
  | 0 => zeroTumorA11 P | 1 => -P.thB | 2 => -P.thBT | 3 => -P.thH
  | 4 => -P.thR | 5 => zeroTumorA33 P | _ => -(zeroTumorLambda P / P.thH)

theorem zeroTumorEig_def (P : TumorImmuneParameters) (i : Fin 7) :
    zeroTumorEig P i =
      match i.1 with
      | 0 => zeroTumorA11 P | 1 => -P.thB | 2 => -P.thBT | 3 => -P.thH
      | 4 => -P.thR | 5 => zeroTumorA33 P | _ => -(zeroTumorLambda P / P.thH) := by
  rfl

@[simp, grind =] theorem zeroTumorEig_apply_zero (P : TumorImmuneParameters) :
    zeroTumorEig P 0 = zeroTumorA11 P := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_one (P : TumorImmuneParameters) :
    zeroTumorEig P 1 = -P.thB := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_two (P : TumorImmuneParameters) :
    zeroTumorEig P 2 = -P.thBT := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_three (P : TumorImmuneParameters) :
    zeroTumorEig P 3 = -P.thH := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_four (P : TumorImmuneParameters) :
    zeroTumorEig P 4 = -P.thR := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_five (P : TumorImmuneParameters) :
    zeroTumorEig P 5 = zeroTumorA33 P := by rfl
@[simp, grind =] theorem zeroTumorEig_apply_six (P : TumorImmuneParameters) :
    zeroTumorEig P 6 = -(zeroTumorLambda P / P.thH) := by rfl

end Papers.arxiv_2110_01545
