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

public import Papers.arxiv_2110_01545.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Printed Display Formulas and Repaired Relations

Formalization under standard Lean axioms of the five compiled display formulas whose printed
expressions differ from the underlying differential equations and parameter derivations in
Bitsouni and Tsilidis (*Mathematical modeling of tumor–immune system interactions: the effect of
rituximab on breast cancer immune response*, `BT_2021.tex`,
`arXiv:2110.01545v2`), together with genuine-carrier counterexamples on the experimental and
homeostatic regimes of the paper and complete proofs of the repaired mathematical relations.

## Main declarations

* Fractional lysis formula vs repaired specific lysis:
  `printedLysisFormula_self_neg`, `printedLysisFormula_mda231_zero_lysis`,
  `printedLysisFormula_mda453_zero_lysis`, `repairedLysisFraction_mem_Icc`,
  `repairedLysisFraction_self`, `repairedLysisFraction_zero_right`,
  `printedLysisFormula_eq_repairedLysisFraction_iff`,
  `printedLysisFormula_self_eq_repairedLysisFraction_iff`.
* Treg-induced NK apoptosis power-law trophic function:
  `printedTregPowerTrophic`, `repairedTregPowerTrophic`,
  `noRituximabField_one_eq_repairedTregPowerTrophic`, `printedTregPowerTrophic_const_right`,
  `printedTregPowerTrophic_table4_well_counterexample`,
  `printedTregPowerTrophic_table2Baseline_well_counterexample`,
  `repairedTregPowerTrophic_zero_right`, `strictMonoOn_repairedTregPowerTrophic`.
* High-tumor tBreg steady-state relation:
  `printedTBregSteadyResidual`, `printedTBregSteadyResidual_highTumorHomeostasis_pos`,
  `printedTBregSteadyResidual_eq_zero_imp_thBT_neg`,
  `printedTBregSteadyResidual_table2Baseline_counterexample`,
  `noRituximabField_highTumorHomeostasis_six_eq_zero_iff`,
  `repaired_thBT_table2Baseline_value_and_bounds`.
* *In vitro* natural cell death rate relation:
  `inVitroDeath_printed_treg_counterexample`, `inVitroDeath_printed_nk_counterexample`,
  `inVitroDeath_printed_subunit_pct_counterexample`,
  `inVitroDeath_printed_half_pct_counterexample`, `repairedInVitroDeathRate_spec`.
* Zero-tumor equilibrium and Jacobian matrix with `s_N` vs `\sigma_N`:
  `printedZeroTumorLambda`, `printedZeroTumorA31`, `printedZeroTumorJacobian`,
  `noRituximabField_printedZeroTumorEq_one`, `noRituximabField_printedZeroTumorEq_ne_zero`,
  `printedZeroTumorEq_one_ne_zeroTumorEq_one`, `printedZeroTumorJacobian_ne_iff`,
  `printedZeroTumorJacobian_diag_eq`, `charpoly_printedZeroTumorJacobian`,
  `eval_charpoly_printedZeroTumorJacobian_iff`,
  `printedZeroTumor_table2ParametersOf_counterexample`,
  `printedZeroTumor_table2Baseline_counterexample`,
  `printedZeroTumor_table2MDA231_counterexample`,
  `printedZeroTumor_table2MDA453_counterexample`,
  `printedZeroTumor_table2Breakdown_counterexample`.

## Source correspondence (`BT_2021.tex`, `arXiv:2110.01545v2`)

* `\label{SectionLargeModelParameterEstimationTumourcells}`,
  `\label{PercentSpecificLysisRelation}`: `printedLysisFormula` vs `repairedLysisFraction` on
  `T_E = 2 \cdot 10^5` (MDA-MB-231) and `T_E = 4 \cdot 10^5` (MDA-MB-453).
* `\label{SectionLargeModelParameterEstimationNKcells}`, `\label{LargeModeldN}`:
  `printedTregPowerTrophic` vs `repairedTregPowerTrophic` on `N_E = 5 \cdot 10^9`.
* `\label{SectionLargeModelParameterEstimationTBregs}` vs `\label{LargeModeldBT}` and
  `\label{HighTumourEquilibrium}`: `printedTBregSteadyResidual` vs
  `noRituximabField_highTumorHomeostasis_six_eq_zero_iff`.
* `\label{app:naturaldeath}`,
  `\label{SectionLargeModelParameterEstimationNKcells}`: `printedInVitroDeathRate` vs
  `repairedInVitroDeathRate` for `p_E = 18`, `p_E = 39`, and `p_E \in (0, 1)`.
* `\label{LinearStabilityLargeSection}`: `printedZeroTumorEq` and `printedZeroTumorJacobian` vs
  `zeroTumorEq` and `zeroTumorJacobian`.

## Formalization Notes

* `\label{PercentSpecificLysisRelation}` prints `(1 - T(t_{\mathrm{final}})) / T_E` in place of
  `(T_E - T(t_{\mathrm{final}})) / T_E`.
* `\label{trophicFunctionsRelation2}` prints `\gamma_N N^{\delta_N}` in place of
  `\gamma_N R^{\delta_N}` as used in `\label{LargeModeldN}`.
* `\label{SectionLargeModelParameterEstimationTBregs}` prints
  `\theta_{B_T} B_{T_1} + c_2 T_1 B_1 = 0` without the minus sign on `\theta_{B_T} B_{T_1}` from
  `\label{LargeModeldBT}`.
* `\label{naturalcellDeathInVitroRelation}` prints `(1 / t_F) \ln(1 / (1 - p_E))` without dividing
  the percentage reduction `p_E` by `100`.
* `\label{LinearStabilityLargeSection}` prints `s_N` in place of `\sigma_N` in the NK coordinate of
  `E^*` and in entries `(2, 1)`, `(2, 4)`, `(2, 5)`, and `A_{31}` of `\mathbf{J}(E^*)`.
-/

public section

namespace Papers.arxiv_2110_01545

/-! ### 1. Specific Lysis Display Formula vs Repaired Lysis Fraction -/

/-- For any initial target cell count `TE > 1`, the printed lysis formula evaluated at zero cell
loss (`Tfinal = TE`) is strictly negative. -/
theorem printedLysisFormula_self_neg {TE : ℝ} (hTE : 1 < TE) :
    printedLysisFormula TE TE < 0 := by
  rw [printedLysisFormula_def]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- On the MDA-MB-231 initial target count `TE = 200000`, `printedLysisFormula` at zero lysis
(`Tfinal = 200000`) is strictly negative and nonzero. -/
theorem printedLysisFormula_mda231_zero_lysis :
    printedLysisFormula 200000 200000 = -199999 / 200000 ∧
      printedLysisFormula 200000 200000 < 0 ∧
      printedLysisFormula 200000 200000 ≠ 0 := by
  rw [printedLysisFormula_def]
  norm_num

/-- On the MDA-MB-453 initial target count `TE = 400000`, `printedLysisFormula` at zero lysis
(`Tfinal = 400000`) is strictly negative and nonzero. -/
theorem printedLysisFormula_mda453_zero_lysis :
    printedLysisFormula 400000 400000 = -399999 / 400000 ∧
      printedLysisFormula 400000 400000 < 0 ∧
      printedLysisFormula 400000 400000 ≠ 0 := by
  rw [printedLysisFormula_def]
  norm_num

/-- For `0 < TE` and `Tfinal ∈ [0, TE]`, `repairedLysisFraction TE Tfinal` lies in `[0, 1]`. -/
theorem repairedLysisFraction_mem_Icc {TE Tfinal : ℝ} (hTE : 0 < TE)
    (hT : Tfinal ∈ Set.Icc 0 TE) :
    repairedLysisFraction TE Tfinal ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc] at hT
  rw [repairedLysisFraction_def, Set.mem_Icc]
  exact ⟨div_nonneg (by linarith) hTE.le, (div_le_one hTE).mpr (by linarith)⟩

/-- At zero cell loss (`Tfinal = TE`), `repairedLysisFraction TE TE` vanishes identically. -/
theorem repairedLysisFraction_self (TE : ℝ) :
    repairedLysisFraction TE TE = 0 := by
  rw [repairedLysisFraction_def, sub_self, zero_div]

/-- At complete target lysis (`Tfinal = 0`) with `0 < TE`, `repairedLysisFraction TE 0 = 1`. -/
theorem repairedLysisFraction_zero_right {TE : ℝ} (hTE : 0 < TE) :
    repairedLysisFraction TE 0 = 1 := by
  rw [repairedLysisFraction_def, sub_zero, div_self hTE.ne']

/-- For `0 < TE` and any `Tfinal`, `printedLysisFormula TE Tfinal` agrees with
`repairedLysisFraction TE Tfinal` if and only if `TE = 1`. -/
theorem printedLysisFormula_eq_repairedLysisFraction_iff {TE : ℝ} (hTE : 0 < TE) (Tfinal : ℝ) :
    printedLysisFormula TE Tfinal = repairedLysisFraction TE Tfinal ↔ TE = 1 := by
  rw [printedLysisFormula_def, repairedLysisFraction_def, div_left_inj₀ hTE.ne']
  constructor <;> intro h <;> linarith

/-- At zero lysis (`Tfinal = TE`) with `0 < TE`, `printedLysisFormula TE TE` agrees with
`repairedLysisFraction TE TE` if and only if `TE = 1`. -/
theorem printedLysisFormula_self_eq_repairedLysisFraction_iff {TE : ℝ} (hTE : 0 < TE) :
    printedLysisFormula TE TE = repairedLysisFraction TE TE ↔ TE = 1 :=
  printedLysisFormula_eq_repairedLysisFraction_iff hTE TE

/-! ### 2. Treg-Induced NK Apoptosis Power-Law Trophic Function -/

/-- Printed power-law trophic function `(N, R) ↦ gamN * N ^ deltaN` for Treg-induced NK cell
apoptosis. -/
noncomputable def printedTregPowerTrophic (gamN deltaN : ℝ) : ℝ → ℝ → ℝ :=
  fun N _ ↦ gamN * N ^ deltaN

theorem printedTregPowerTrophic_def (gamN deltaN : ℝ) :
    printedTregPowerTrophic gamN deltaN = fun N _ ↦ gamN * N ^ deltaN := by
  rfl

@[simp, grind =]
theorem printedTregPowerTrophic_apply (gamN deltaN N R : ℝ) :
    printedTregPowerTrophic gamN deltaN N R = gamN * N ^ deltaN := by
  rfl

/-- Repaired power-law trophic function `(N, R) ↦ gamN * R ^ deltaN` for Treg-induced NK cell
apoptosis, matching the `-gamN * R ^ deltaN * N` term in the NK compartment ODE. -/
noncomputable def repairedTregPowerTrophic (gamN deltaN : ℝ) : ℝ → ℝ → ℝ :=
  fun _ R ↦ gamN * R ^ deltaN

theorem repairedTregPowerTrophic_def (gamN deltaN : ℝ) :
    repairedTregPowerTrophic gamN deltaN = fun _ R ↦ gamN * R ^ deltaN := by
  rfl

@[simp, grind =]
theorem repairedTregPowerTrophic_apply (gamN deltaN N R : ℝ) :
    repairedTregPowerTrophic gamN deltaN N R = gamN * R ^ deltaN := by
  rfl

/-- The NK compartment equation of `noRituximabField P` uses `repairedTregPowerTrophic` for
Treg-induced NK apoptosis. -/
theorem noRituximabField_one_eq_repairedTregPowerTrophic (P : TumorImmuneParameters)
    (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 1 =
      P.sigN - P.thN * x 1 - P.p * x 0 * x 1 -
        repairedTregPowerTrophic P.gamN P.deltaN (x 1) (x 4) * x 1 +
        P.kappa * x 3 * x 1 := by
  simp

/-- `printedTregPowerTrophic` is independent of the Treg population `R`. -/
theorem printedTregPowerTrophic_const_right (gamN deltaN N R₁ R₂ : ℝ) :
    printedTregPowerTrophic gamN deltaN N R₁ = printedTregPowerTrophic gamN deltaN N R₂ := by
  simp

/-- For `0 < gamN` and `0 < N`, `printedTregPowerTrophic gamN deltaN N 0` is strictly positive
even when no Tregs are present (`R = 0`). -/
theorem printedTregPowerTrophic_zero_right_pos {gamN : ℝ} (hgamN : 0 < gamN) (deltaN : ℝ)
    {N : ℝ} (hN : 0 < N) :
    0 < printedTregPowerTrophic gamN deltaN N 0 := by
  rw [printedTregPowerTrophic_apply]
  exact mul_pos hgamN (Real.rpow_pos_of_pos hN deltaN)

/-- Counterexample for `printedTregPowerTrophic` on the well initial NK count `NE = 5000000000`
with the fitted power-law parameters `gamN = 292131 / 10 ^ 11` and `deltaN = 499502 / 1000000`:
the apoptosis rate is strictly positive at `R = 0` and invariant across all Treg counts
`R₁, R₂ ≥ 0`. -/
theorem printedTregPowerTrophic_table4_well_counterexample :
    0 < printedTregPowerTrophic (292131 / 10 ^ 11) (499502 / 1000000) 5000000000 0 ∧
      printedTregPowerTrophic (292131 / 10 ^ 11) (499502 / 1000000) 5000000000 0 ≠ 0 ∧
      ∀ R₁ ≥ (0 : ℝ), ∀ R₂ ≥ (0 : ℝ),
        printedTregPowerTrophic (292131 / 10 ^ 11) (499502 / 1000000) 5000000000 R₁ =
          printedTregPowerTrophic (292131 / 10 ^ 11) (499502 / 1000000) 5000000000 R₂ := by
  have hpos : 0 < printedTregPowerTrophic (292131 / 10 ^ 11) (499502 / 1000000) 5000000000 0 :=
    printedTregPowerTrophic_zero_right_pos (by norm_num) _ (by norm_num)
  exact ⟨hpos, hpos.ne', fun R₁ _ R₂ _ ↦ printedTregPowerTrophic_const_right _ _ _ R₁ R₂⟩

/-- Counterexample for `printedTregPowerTrophic` on `NE = 5000000000` with the rounded baseline
parameters `table2Baseline.gamN` and `table2Baseline.deltaN`. -/
theorem printedTregPowerTrophic_table2Baseline_well_counterexample :
    0 < printedTregPowerTrophic table2Baseline.gamN table2Baseline.deltaN 5000000000 0 ∧
      printedTregPowerTrophic table2Baseline.gamN table2Baseline.deltaN 5000000000 0 ≠ 0 ∧
      ∀ R₁ ≥ (0 : ℝ), ∀ R₂ ≥ (0 : ℝ),
        printedTregPowerTrophic table2Baseline.gamN table2Baseline.deltaN 5000000000 R₁ =
          printedTregPowerTrophic table2Baseline.gamN table2Baseline.deltaN 5000000000 R₂ := by
  have hpos : 0 < printedTregPowerTrophic table2Baseline.gamN table2Baseline.deltaN 5000000000 0 :=
    printedTregPowerTrophic_zero_right_pos table2Baseline_isPositive.gamN_pos _ (by norm_num)
  exact ⟨hpos, hpos.ne', fun R₁ _ R₂ _ ↦ printedTregPowerTrophic_const_right _ _ _ R₁ R₂⟩

/-- For `0 < deltaN`, `repairedTregPowerTrophic gamN deltaN N 0` vanishes at zero Tregs. -/
theorem repairedTregPowerTrophic_zero_right (gamN : ℝ) {deltaN : ℝ} (hdeltaN : 0 < deltaN)
    (N : ℝ) :
    repairedTregPowerTrophic gamN deltaN N 0 = 0 := by
  rw [repairedTregPowerTrophic_apply, Real.zero_rpow hdeltaN.ne', mul_zero]

/-- For `0 < gamN` and `0 < deltaN`, `repairedTregPowerTrophic gamN deltaN N` is strictly
increasing in the Treg count `R` on `[0, ∞)`. -/
theorem strictMonoOn_repairedTregPowerTrophic {gamN deltaN : ℝ} (hgamN : 0 < gamN)
    (hdeltaN : 0 < deltaN) (N : ℝ) :
    StrictMonoOn (fun R ↦ repairedTregPowerTrophic gamN deltaN N R) (Set.Ici 0) := by
  intro R₁ hR₁ R₂ _ hlt
  simp only [repairedTregPowerTrophic_apply]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR₁ hlt hdeltaN) hgamN

/-! ### 3. High-Tumor tBreg Steady-State Sign vs Repaired Relation -/

/-- Printed steady-state expression `thBT * BT1 + c2 * T1 * B1` for the tBreg compartment at high
tumor homeostasis. -/
noncomputable def printedTBregSteadyResidual : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun thBT c2 T1 B1 BT1 ↦ thBT * BT1 + c2 * T1 * B1

theorem printedTBregSteadyResidual_def :
    printedTBregSteadyResidual = fun thBT c2 T1 B1 BT1 ↦ thBT * BT1 + c2 * T1 * B1 := by
  rfl

@[simp, grind =]
theorem printedTBregSteadyResidual_apply (thBT c2 T1 B1 BT1 : ℝ) :
    printedTBregSteadyResidual thBT c2 T1 B1 BT1 = thBT * BT1 + c2 * T1 * B1 := by
  rfl

/-- For any positive parameter set `P`, `printedTBregSteadyResidual` evaluated at
`highTumorHomeostasis` is strictly positive. -/
theorem printedTBregSteadyResidual_highTumorHomeostasis_pos {P : TumorImmuneParameters}
    (hP : P.IsPositive) :
    0 < printedTBregSteadyResidual P.thBT P.c2 (highTumorHomeostasis 0)
      (highTumorHomeostasis 5) (highTumorHomeostasis 6) := by
  simp only [printedTBregSteadyResidual_apply, highTumorHomeostasis_apply_zero,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_six]
  have h1 := hP.thBT_pos
  have h2 := hP.c2_pos
  positivity

/-- For any `c2 > 0`, solving `printedTBregSteadyResidual thBT c2 T1 B1 BT1 = 0` at
`highTumorHomeostasis` forces `thBT < 0`, violating parameter positivity. -/
theorem printedTBregSteadyResidual_eq_zero_imp_thBT_neg {thBT c2 : ℝ} (hc2 : 0 < c2)
    (h0 : printedTBregSteadyResidual thBT c2 (highTumorHomeostasis 0)
      (highTumorHomeostasis 5) (highTumorHomeostasis 6) = 0) :
    thBT < 0 := by
  simp only [printedTBregSteadyResidual_apply, highTumorHomeostasis_apply_zero,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_six] at h0
  linarith

/-- On `table2Baseline` and `highTumorHomeostasis`, `printedTBregSteadyResidual` is strictly
positive (hence nonzero), and any root `thBT` of the printed relation equals `-13039 / 334000 < 0`.
-/
theorem printedTBregSteadyResidual_table2Baseline_counterexample :
    0 < printedTBregSteadyResidual table2Baseline.thBT table2Baseline.c2
        (highTumorHomeostasis 0) (highTumorHomeostasis 5) (highTumorHomeostasis 6) ∧
      printedTBregSteadyResidual table2Baseline.thBT table2Baseline.c2
        (highTumorHomeostasis 0) (highTumorHomeostasis 5) (highTumorHomeostasis 6) ≠ 0 ∧
      ∀ thBT : ℝ,
        printedTBregSteadyResidual thBT table2Baseline.c2
          (highTumorHomeostasis 0) (highTumorHomeostasis 5) (highTumorHomeostasis 6) = 0 →
          thBT = -13039 / 334000 ∧ thBT < 0 := by
  simp only [printedTBregSteadyResidual_apply, highTumorHomeostasis_apply_zero,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_six,
    table2Baseline_def, table2ParametersOf_def]
  refine ⟨by norm_num, by norm_num, fun thBT h ↦ ⟨by linarith, by linarith⟩⟩

/-- Repaired tBreg steady-state relation from the 7D ODE vector field at `highTumorHomeostasis`:
`noRituximabField P highTumorHomeostasis 6 = 0` holds iff
`P.thBT = P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 / highTumorHomeostasis 6`. -/
theorem noRituximabField_highTumorHomeostasis_six_eq_zero_iff (P : TumorImmuneParameters) :
    noRituximabField P highTumorHomeostasis 6 = 0 ↔
      P.thBT = P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 /
        highTumorHomeostasis 6 := by
  simp only [noRituximabField_apply_six, highTumorHomeostasis_apply_zero,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_six]
  constructor <;> intro h <;> linarith

/-- Evaluating the repaired steady-state formula for `thBT` at `table2Baseline` and
`highTumorHomeostasis` yields `13039 / 334000 ∈ (0.039, 0.0391)`, which rounds to `0.039`. -/
theorem repaired_thBT_table2Baseline_value_and_bounds :
    table2Baseline.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 /
        highTumorHomeostasis 6 = 13039 / 334000 ∧
      (13039 / 334000 : ℝ) ∈ Set.Ioo (39 / 1000) (391 / 10000) := by
  simp only [table2Baseline_def, table2ParametersOf_def, highTumorHomeostasis_apply_zero,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_six, Set.mem_Ioo]
  norm_num

/-! ### 4. In Vitro Natural Death Rate Display Formula vs Repaired Percentage Formula -/

/-- Counterexample to the unscaled percentage formula for the 24-hour Treg assay (`tF = 1`,
`pE = 18`): `1 / (1 - 18) < 0` lies outside `Set.Ioi 0`, and for every `KE > 0` there is no real
decay rate `thKE` with `KE * exp(-thKE * 1) = KE * (1 - 18)`. -/
theorem inVitroDeath_printed_treg_counterexample :
    (1 : ℝ) / (1 - 18) < 0 ∧
      (1 : ℝ) / (1 - 18) ∉ Set.Ioi (0 : ℝ) ∧
      ∀ {KE : ℝ}, 0 < KE → ¬ ∃ thKE : ℝ, KE * Real.exp (-thKE * 1) = KE * (1 - 18) := by
  refine ⟨by norm_num, by simp [Set.mem_Ioi], fun {KE} hKE ⟨thKE, h⟩ ↦ ?_⟩
  have hexp : 0 < KE * Real.exp (-thKE * 1) := mul_pos hKE (Real.exp_pos _)
  linarith

/-- Counterexample to the unscaled percentage formula for the 16-hour NK assay (`tF = 16 / 24`,
`pE = 39`): `1 / (1 - 39) < 0` lies outside `Set.Ioi 0`, and for every `KE > 0` there is no real
decay rate `thKE` with `KE * exp(-thKE * (16 / 24)) = KE * (1 - 39)`. -/
theorem inVitroDeath_printed_nk_counterexample :
    (1 : ℝ) / (1 - 39) < 0 ∧
      (1 : ℝ) / (1 - 39) ∉ Set.Ioi (0 : ℝ) ∧
      ∀ {KE : ℝ}, 0 < KE →
        ¬ ∃ thKE : ℝ, KE * Real.exp (-thKE * (16 / 24)) = KE * (1 - 39) := by
  refine ⟨by norm_num, by simp [Set.mem_Ioi], fun {KE} hKE ⟨thKE, h⟩ ↦ ?_⟩
  have hexp : 0 < KE * Real.exp (-thKE * (16 / 24)) := mul_pos hKE (Real.exp_pos _)
  linarith

/-- Totalization-free counterexample for percentage reductions `pE ∈ (0, 1)`: the logarithm
argument `1 / (1 - pE)` lies strictly inside `Set.Ioi 0`, yet `printedInVitroDeathRate tF pE`
produces `KE * (1 - pE)` rather than `KE - (pE / 100) * KE`. -/
theorem inVitroDeath_printed_subunit_pct_counterexample {KE tF pE : ℝ}
    (hKE : 0 < KE) (htF : 0 < tF) (hpE : pE ∈ Set.Ioo 0 1) :
    1 / (1 - pE) ∈ Set.Ioi (0 : ℝ) ∧
      KE * Real.exp (-printedInVitroDeathRate tF pE * tF) = KE * (1 - pE) ∧
      KE * Real.exp (-printedInVitroDeathRate tF pE * tF) ≠ KE - (pE / 100) * KE := by
  rcases hpE with ⟨hp0, hp1⟩
  have h1mp : 0 < 1 - pE := by linarith
  have harg : 0 < 1 / (1 - pE) := one_div_pos.mpr h1mp
  have hexp : -printedInVitroDeathRate tF pE * tF = Real.log (1 - pE) := by
    rw [printedInVitroDeathRate_def, one_div (1 - pE), Real.log_inv]
    field_simp [htF.ne']
  have heval : KE * Real.exp (-printedInVitroDeathRate tF pE * tF) = KE * (1 - pE) := by
    rw [hexp, Real.exp_log h1mp]
  refine ⟨harg, heval, ?_⟩
  rw [heval]
  intro heq
  have hprod : 0 < KE * pE := mul_pos hKE hp0
  linarith

/-- Concrete instance of `inVitroDeath_printed_subunit_pct_counterexample` at `pE = 1 / 2`
(`0.5%` reduction), where `1 / (1 - pE) = 2 > 0`. -/
theorem inVitroDeath_printed_half_pct_counterexample {KE tF : ℝ} (hKE : 0 < KE) (htF : 0 < tF) :
    1 / (1 - (1 / 2 : ℝ)) ∈ Set.Ioi (0 : ℝ) ∧
      KE * Real.exp (-printedInVitroDeathRate tF (1 / 2) * tF) = KE / 2 ∧
      KE * Real.exp (-printedInVitroDeathRate tF (1 / 2) * tF) ≠
        KE - ((1 / 2 : ℝ) / 100) * KE := by
  have h := inVitroDeath_printed_subunit_pct_counterexample hKE htF
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  ring

/-- Repaired *in vitro* natural death rate characterization: for `0 < KE`, `0 < tF`, and
`pE ∈ (0, 100)`, the logarithm argument `1 / (1 - pE / 100)` and rate
`repairedInVitroDeathRate tF pE` are strictly positive, and `repairedInVitroDeathRate tF pE` is
the unique decay rate satisfying `KE * exp(-thKE * tF) = KE - (pE / 100) * KE`. -/
theorem repairedInVitroDeathRate_spec {KE tF pE : ℝ} (hKE : 0 < KE) (htF : 0 < tF)
    (hpE : pE ∈ Set.Ioo 0 100) :
    0 < 1 / (1 - pE / 100) ∧
      0 < repairedInVitroDeathRate tF pE ∧
      ∀ thKE : ℝ,
        KE * Real.exp (-thKE * tF) = KE - (pE / 100) * KE ↔
          thKE = repairedInVitroDeathRate tF pE := by
  rcases hpE with ⟨hp0, hp100⟩
  have h1m : 0 < 1 - pE / 100 := by linarith
  have hgt1 : 1 < 1 / (1 - pE / 100) := (one_lt_div h1m).mpr (by linarith)
  have harg : 0 < 1 / (1 - pE / 100) := by linarith
  have hrate : 0 < repairedInVitroDeathRate tF pE := by
    rw [repairedInVitroDeathRate_def]
    exact mul_pos (one_div_pos.mpr htF) (Real.log_pos hgt1)
  refine ⟨harg, hrate, fun thKE ↦ ?_⟩
  have hrew : KE - (pE / 100) * KE = KE * (1 - pE / 100) := by ring
  rw [hrew, mul_right_inj' hKE.ne', repairedInVitroDeathRate_def,
    one_div (1 - pE / 100), Real.log_inv]
  constructor
  · intro h
    have hlog := congr_arg Real.log h
    rw [Real.log_exp] at hlog
    field_simp [htF.ne'] at hlog ⊢
    linarith
  · rintro rfl
    have hexp : -((1 / tF) * -Real.log (1 - pE / 100)) * tF = Real.log (1 - pE / 100) := by
      field_simp [htF.ne']
    rw [hexp, Real.exp_log h1m]

/-! ### 5. Zero-Tumor Equilibrium and Jacobian Matrix (`s_N` vs `\sigma_N`) -/

/-- Printed denominator quantity `\Lambda` with `\sqrt{\sigma_R / \theta_R}` in the zero-tumor
linearization display formulas. -/
noncomputable def printedZeroTumorLambda (P : TumorImmuneParameters) : ℝ :=
  -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR)

theorem printedZeroTumorLambda_def (P : TumorImmuneParameters) :
    printedZeroTumorLambda P =
      -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR) := by
  rfl

/-- When `P.deltaN = 1 / 2`, `printedZeroTumorLambda P` coincides with `zeroTumorLambda P`. -/
theorem printedZeroTumorLambda_eq_zeroTumorLambda {P : TumorImmuneParameters}
    (hdelN : P.deltaN = 1 / 2) :
    printedZeroTumorLambda P = zeroTumorLambda P := by
  rw [printedZeroTumorLambda_def, zeroTumorLambda_def, hdelN, Real.sqrt_eq_rpow]

/-- Printed `(2, 0)` Jacobian entry `A₃₁` with `P.sN` in place of `P.sigN` in the NK-debris
recruitment term. -/
noncomputable def printedZeroTumorA31 (P : TumorImmuneParameters) : ℝ :=
  (P.sigC * P.thR * (P.jC - P.q * P.kC) * (P.eta2 * P.thH + P.sigH)) /
      (P.gamC * P.kC * P.sigR * (P.eta2 * P.thH + P.sigH) +
        P.kC * P.thR * (P.sigH * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH)) +
    P.r * P.thH * P.sN / printedZeroTumorLambda P

theorem printedZeroTumorA31_def (P : TumorImmuneParameters) :
    printedZeroTumorA31 P =
      (P.sigC * P.thR * (P.jC - P.q * P.kC) * (P.eta2 * P.thH + P.sigH)) /
          (P.gamC * P.kC * P.sigR * (P.eta2 * P.thH + P.sigH) +
            P.kC * P.thR * (P.sigH * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH)) +
        P.r * P.thH * P.sN / printedZeroTumorLambda P := by
  rfl

/-- Printed `7 × 7` zero-tumor Jacobian matrix `\mathbf{J}(E^*)` from the source display formula,
containing `P.sN` in entries `(1, 0)`, `(1, 3)`, `(1, 4)`, and `(2, 0)`. -/
noncomputable def printedZeroTumorJacobian (P : TumorImmuneParameters) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j : Fin 7 ↦
    match i.1, j.1 with
    | 0, 0 => zeroTumorA11 P
    | 1, 0 => -P.p * P.thH * P.sN / printedZeroTumorLambda P
    | 1, 1 => -(printedZeroTumorLambda P / P.thH)
    | 1, 3 => P.kappa * P.thH * P.sN / printedZeroTumorLambda P
    | 1, 4 =>
      -P.thH * P.gamN * P.sN / (2 * Real.sqrt (P.sigR / P.thR) * printedZeroTumorLambda P)
    | 2, 0 => printedZeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
    | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
    | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
    | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
    | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
    | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
    | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
    | _, _ => 0

theorem printedZeroTumorJacobian_def (P : TumorImmuneParameters) :
    printedZeroTumorJacobian P =
      Matrix.of (fun i j : Fin 7 ↦
        match i.1, j.1 with
        | 0, 0 => zeroTumorA11 P
        | 1, 0 => -P.p * P.thH * P.sN / printedZeroTumorLambda P
        | 1, 1 => -(printedZeroTumorLambda P / P.thH)
        | 1, 3 => P.kappa * P.thH * P.sN / printedZeroTumorLambda P
        | 1, 4 =>
          -P.thH * P.gamN * P.sN / (2 * Real.sqrt (P.sigR / P.thR) * printedZeroTumorLambda P)
        | 2, 0 => printedZeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
        | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
        | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
        | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
        | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
        | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
        | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
        | _, _ => 0) := by
  rfl

@[simp, grind =]
theorem printedZeroTumorJacobian_apply (P : TumorImmuneParameters) (i j : Fin 7) :
    printedZeroTumorJacobian P i j =
      match i.1, j.1 with
      | 0, 0 => zeroTumorA11 P
      | 1, 0 => -P.p * P.thH * P.sN / printedZeroTumorLambda P
      | 1, 1 => -(printedZeroTumorLambda P / P.thH)
      | 1, 3 => P.kappa * P.thH * P.sN / printedZeroTumorLambda P
      | 1, 4 =>
        -P.thH * P.gamN * P.sN / (2 * Real.sqrt (P.sigR / P.thR) * printedZeroTumorLambda P)
      | 2, 0 => printedZeroTumorA31 P | 2, 2 => zeroTumorA33 P | 2, 3 => zeroTumorA34 P
      | 2, 4 => P.gamC * P.sigC / zeroTumorA33 P
      | 3, 0 => P.sigB * P.jH * P.sigH / (P.thB * P.thH * P.kH)
      | 3, 3 => -P.thH | 3, 6 => -(P.c1 * P.sigH / P.thH)
      | 4, 4 => -P.thR | 4, 6 => P.c1 * P.sigH / P.thH
      | 5, 0 => -(P.c2 * P.sigB / P.thB) | 5, 5 => -P.thB
      | 6, 0 => P.c2 * P.sigB / P.thB | 6, 6 => -P.thBT
      | _, _ => 0 := by
  rfl

/-- Under `P.HasZeroTumorEq` and `P.deltaN = 1 / 2`, the NK coordinate of `noRituximabField P` at
`printedZeroTumorEq P` equals `P.sigN - P.sN`. -/
theorem noRituximabField_printedZeroTumorEq_one {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) (hdelN : P.deltaN = 1 / 2) :
    noRituximabField P (printedZeroTumorEq P) 1 = P.sigN - P.sN := by
  have hpos := hP.isPositive
  have hlam : zeroTumorLambda P ≠ 0 := hP.zeroTumorLambda_pos.ne'
  have hthH : P.thH ≠ 0 := hpos.thH_pos.ne'
  have hden : -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR) =
      zeroTumorLambda P := by
    rw [← printedZeroTumorLambda_def, printedZeroTumorLambda_eq_zeroTumorLambda hdelN]
  simp only [noRituximabField_apply_one, printedZeroTumorEq_apply_zero,
    printedZeroTumorEq_apply_one, printedZeroTumorEq_apply_three,
    printedZeroTumorEq_apply_four, hden]
  field_simp [hthH, hlam]
  rw [zeroTumorLambda_def]
  ring

/-- Whenever `P.HasZeroTumorEq`, `P.deltaN = 1 / 2`, and `P.sN ≠ P.sigN`, `printedZeroTumorEq P`
is not an equilibrium of `noRituximabField P`. -/
theorem noRituximabField_printedZeroTumorEq_ne_zero {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) (hdelN : P.deltaN = 1 / 2) (hsN : P.sN ≠ P.sigN) :
    noRituximabField P (printedZeroTumorEq P) ≠ 0 := by
  intro h0
  have h1 : noRituximabField P (printedZeroTumorEq P) 1 = 0 := by simp [h0]
  rw [noRituximabField_printedZeroTumorEq_one hP hdelN, sub_eq_zero] at h1
  exact hsN h1.symm

/-- Whenever `P.HasZeroTumorEq`, `P.deltaN = 1 / 2`, and `P.sN ≠ P.sigN`, the NK coordinate of
`printedZeroTumorEq P` differs from that of `zeroTumorEq P`. -/
theorem printedZeroTumorEq_one_ne_zeroTumorEq_one {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) (hdelN : P.deltaN = 1 / 2) (hsN : P.sN ≠ P.sigN) :
    printedZeroTumorEq P 1 ≠ zeroTumorEq P 1 := by
  have hden : -P.kappa * P.sigH + P.thH * P.thN + P.thH * P.gamN * Real.sqrt (P.sigR / P.thR) =
      zeroTumorLambda P := by
    rw [← printedZeroTumorLambda_def, printedZeroTumorLambda_eq_zeroTumorLambda hdelN]
  rw [printedZeroTumorEq_apply_one, zeroTumorEq_apply_one, hden]
  intro heq
  rw [div_left_inj₀ hP.zeroTumorLambda_pos.ne',
    mul_right_inj' hP.isPositive.thH_pos.ne'] at heq
  exact hsN heq

/-- When `P.deltaN = 1 / 2`, `printedZeroTumorJacobian P` agrees with `zeroTumorJacobian P` on all
45 entries outside `(1, 0)`, `(1, 3)`, `(1, 4)`, and `(2, 0)`. -/
theorem printedZeroTumorJacobian_eq_of_ne_four_entries {P : TumorImmuneParameters}
    (hdelN : P.deltaN = 1 / 2) {i j : Fin 7}
    (h10 : ¬ (i = 1 ∧ j = 0)) (h13 : ¬ (i = 1 ∧ j = 3))
    (h14 : ¬ (i = 1 ∧ j = 4)) (h20 : ¬ (i = 2 ∧ j = 0)) :
    printedZeroTumorJacobian P i j = zeroTumorJacobian P i j := by
  have hlam := printedZeroTumorLambda_eq_zeroTumorLambda hdelN
  fin_cases i <;> fin_cases j <;>
    simp_all [printedZeroTumorJacobian_apply, zeroTumorJacobian_apply]

/-- When `P.deltaN = 1 / 2`, `printedZeroTumorJacobian P` and `zeroTumorJacobian P` have identical
diagonal entries. -/
theorem printedZeroTumorJacobian_diag_eq {P : TumorImmuneParameters}
    (hdelN : P.deltaN = 1 / 2) (i : Fin 7) :
    printedZeroTumorJacobian P i i = zeroTumorJacobian P i i := by
  refine printedZeroTumorJacobian_eq_of_ne_four_entries hdelN ?_ ?_ ?_ ?_ <;>
    rintro ⟨rfl, h⟩ <;> exact absurd h (by decide)

private def printedTriangPerm : Fin 7 ≃ Fin 7 where
  toFun := ![0, 5, 6, 3, 4, 2, 1]
  invFun := ![0, 6, 5, 3, 4, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- When `P.deltaN = 1 / 2`, `printedZeroTumorJacobian P` and `zeroTumorJacobian P` have the same
factored characteristic polynomial `∏ i, (X - C (zeroTumorEig P i))`. -/
theorem charpoly_printedZeroTumorJacobian {P : TumorImmuneParameters}
    (hdelN : P.deltaN = 1 / 2) :
    (printedZeroTumorJacobian P).charpoly =
        ∏ i : Fin 7, (Polynomial.X - Polynomial.C (zeroTumorEig P i)) ∧
      (printedZeroTumorJacobian P).charpoly = (zeroTumorJacobian P).charpoly := by
  have hlam := printedZeroTumorLambda_eq_zeroTumorLambda hdelN
  have hcalc : ∀ A : Matrix (Fin 7) (Fin 7) ℝ,
      (∀ i j : Fin 7, j < i → A (printedTriangPerm j) (printedTriangPerm i) = 0) →
      (∀ i : Fin 7, A (printedTriangPerm i) (printedTriangPerm i) = zeroTumorEig P i) →
      A.charpoly = ∏ i : Fin 7, (Polynomial.X - Polynomial.C (zeroTumorEig P i)) := by
    intro A htri hdiag
    set M : Matrix (Fin 7) (Fin 7) ℝ :=
      (A.reindex printedTriangPerm.symm printedTriangPerm.symm).transpose
    have hupper : M.IsUpperTriangular := fun i j hij ↦ htri i j hij
    rw [← Matrix.charpoly_reindex printedTriangPerm.symm A, ← Matrix.charpoly_transpose,
      Matrix.charpoly_of_isUpperTriangular M hupper]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [show M i i = _ from hdiag i]
  have hp : (printedZeroTumorJacobian P).charpoly =
      ∏ i : Fin 7, (Polynomial.X - Polynomial.C (zeroTumorEig P i)) := by
    refine hcalc (printedZeroTumorJacobian P) (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;>
        simp [Fin.isValue, printedTriangPerm, printedZeroTumorJacobian_apply] at hij ⊢
    · fin_cases i <;>
        simp [Fin.isValue, printedTriangPerm, printedZeroTumorJacobian_apply,
          zeroTumorEig_def, hlam]
  have hz : (zeroTumorJacobian P).charpoly =
      ∏ i : Fin 7, (Polynomial.X - Polynomial.C (zeroTumorEig P i)) := by
    refine hcalc (zeroTumorJacobian P) (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;>
        simp [Fin.isValue, printedTriangPerm, zeroTumorJacobian_apply] at hij ⊢
    · fin_cases i <;>
        simp [Fin.isValue, printedTriangPerm, zeroTumorJacobian_apply, zeroTumorEig_def]
  exact ⟨hp, hp.trans hz.symm⟩

/-- When `P.deltaN = 1 / 2`, `printedZeroTumorJacobian P` and `zeroTumorJacobian P` have the exact
same seven real eigenvalues `zeroTumorEig P i`. -/
theorem eval_charpoly_printedZeroTumorJacobian_iff {P : TumorImmuneParameters}
    (hdelN : P.deltaN = 1 / 2) (μ : ℝ) :
    ((printedZeroTumorJacobian P).charpoly.eval μ = 0 ↔ ∃ i : Fin 7, μ = zeroTumorEig P i) ∧
      ((printedZeroTumorJacobian P).charpoly.eval μ = 0 ↔
        (zeroTumorJacobian P).charpoly.eval μ = 0) := by
  obtain ⟨hp, heq⟩ := charpoly_printedZeroTumorJacobian hdelN
  refine ⟨?_, by rw [heq]⟩
  rw [hp, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, by simpa [sub_eq_zero] using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi ▸ by simp⟩⟩

/-- Exact entrywise discrepancy characterization: under `P.HasZeroTumorEq`, `P.deltaN = 1 / 2`, and
`P.sN ≠ P.sigN`, `printedZeroTumorJacobian P i j` differs from `zeroTumorJacobian P i j` if and
only if `(i, j)` is one of `(1, 0)`, `(1, 3)`, `(1, 4)`, or `(2, 0)`. -/
theorem printedZeroTumorJacobian_ne_iff {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) (hdelN : P.deltaN = 1 / 2) (hsN : P.sN ≠ P.sigN)
    (i j : Fin 7) :
    printedZeroTumorJacobian P i j ≠ zeroTumorJacobian P i j ↔
      (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 0) := by
  have hpos := hP.isPositive
  have hlamEq := printedZeroTumorLambda_eq_zeroTumorLambda hdelN
  have hlam : zeroTumorLambda P ≠ 0 := hP.zeroTumorLambda_pos.ne'
  have hthH : P.thH ≠ 0 := hpos.thH_pos.ne'
  constructor
  · intro hne
    by_contra hnot
    exact hne (printedZeroTumorJacobian_eq_of_ne_four_entries hdelN
      (fun h ↦ hnot (Or.inl h))
      (fun h ↦ hnot (Or.inr (Or.inl h)))
      (fun h ↦ hnot (Or.inr (Or.inr (Or.inl h))))
      (fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [Fin.isValue, printedZeroTumorJacobian_apply, Fin.val_one, Fin.val_zero,
        zeroTumorJacobian_apply, hlamEq, ne_eq]
      intro heq
      rw [div_left_inj₀ hlam,
        mul_right_inj' (mul_ne_zero (neg_ne_zero.mpr hpos.p_pos.ne') hthH)] at heq
      exact hsN heq
    · have h3 : ((3 : Fin 7) : ℕ) = 3 := rfl
      simp only [Fin.isValue, printedZeroTumorJacobian_apply, Fin.val_one, h3,
        zeroTumorJacobian_apply, hlamEq, ne_eq]
      intro heq
      rw [div_left_inj₀ hlam, mul_right_inj' (mul_ne_zero hpos.kappa_pos.ne' hthH)] at heq
      exact hsN heq
    · have h4 : ((4 : Fin 7) : ℕ) = 4 := rfl
      simp only [Fin.isValue, printedZeroTumorJacobian_apply, Fin.val_one, h4,
        zeroTumorJacobian_apply, hlamEq, hdelN, ne_eq]
      have hu : 0 < P.sigR / P.thR := div_pos hpos.sigR_pos hpos.thR_pos
      have hsq : 0 < Real.sqrt (P.sigR / P.thR) := Real.sqrt_pos.mpr hu
      have hrpow : (P.sigR / P.thR) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (P.sigR / P.thR))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu.le,
          Real.sqrt_eq_rpow]
      rw [hrpow]
      intro heq
      have hden_ne : 2 * Real.sqrt (P.sigR / P.thR) * zeroTumorLambda P ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hsq.ne') hlam
      have hrew : -P.thH * P.gamN * P.sigN * (1 / 2) * (Real.sqrt (P.sigR / P.thR))⁻¹ /
          zeroTumorLambda P =
          -P.thH * P.gamN * P.sigN / (2 * Real.sqrt (P.sigR / P.thR) * zeroTumorLambda P) := by
        field_simp [hlam, hsq.ne']
      rw [hrew, div_left_inj₀ hden_ne,
        mul_right_inj' (mul_ne_zero (neg_ne_zero.mpr hthH) hpos.gamN_pos.ne')] at heq
      exact hsN heq
    · simp only [Fin.isValue, printedZeroTumorJacobian_apply, Fin.val_two, Fin.val_zero,
        zeroTumorJacobian_apply, ne_eq]
      rw [printedZeroTumorA31_def, zeroTumorA31_def, hlamEq]
      intro heq
      have hdiv : P.r * P.thH * P.sN / zeroTumorLambda P =
          P.r * P.thH * P.sigN / zeroTumorLambda P := by linarith
      rw [div_left_inj₀ hlam, mul_right_inj' (mul_ne_zero hpos.r_pos.ne' hthH)] at hdiv
      exact hsN hdiv

private lemma table2_lambda_and_cd8_pos :
    0 < (-((163 : ℝ) / 10 ^ 13) * 22000000 + (797 / 100000) * (6301 / 100000) +
        (797 / 100000) * (1 / 10 ^ 6) * ((9240000 : ℝ) / (3851 / 100000)) ^ (1 / 2 : ℝ)) ∧
      0 < (9 : ℝ) / 1000 + (1 / 10 ^ 6) * ((9240000 : ℝ) / (3851 / 100000)) -
        (248 / 100) * 22000000 / ((25036 / 10) * (797 / 100000) + 22000000) := by
  have hsqrt : (15488 : ℝ) ≤ ((9240000 : ℝ) / (3851 / 100000)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨by linarith, by norm_num⟩

private lemma hasZeroTumorEq_table2ParametersOf_local {c delta sN : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta) (hsN : 0 < sN) :
    (table2ParametersOf c delta sN).HasZeroTumorEq := by
  rw [TumorImmuneParameters.hasZeroTumorEq_iff]
  refine ⟨table2ParametersOf_isPositive hc hdelta hsN, ?_, ?_⟩
  · rw [zeroTumorLambda_def, table2ParametersOf_def]
    exact table2_lambda_and_cd8_pos.1
  · rw [zeroTumorCD8Denom_def, table2ParametersOf_def]
    exact table2_lambda_and_cd8_pos.2

/-- Across the entire fitted parameter box `c > 0`, `delta > 0`, and
`sN ∈ [3.85119, 39.222]` of `table2ParametersOf c delta sN`, `printedZeroTumorEq` fails to be an
equilibrium of `noRituximabField` (`0 < noRituximabField P (printedZeroTumorEq P) 1`), differs from
`zeroTumorEq` in coordinate `1`, and `printedZeroTumorJacobian` differs from `zeroTumorJacobian` in
all four entries `(1, 0)`, `(1, 3)`, `(1, 4)`, `(2, 0)`. -/
theorem printedZeroTumor_table2ParametersOf_counterexample {c delta sN : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta)
    (hsN : sN ∈ Set.Icc (385119 / 100000) (39222 / 1000)) :
    let P := table2ParametersOf c delta sN
    0 < noRituximabField P (printedZeroTumorEq P) 1 ∧
      noRituximabField P (printedZeroTumorEq P) ≠ 0 ∧
      printedZeroTumorEq P 1 ≠ zeroTumorEq P 1 ∧
      printedZeroTumorJacobian P 1 0 ≠ zeroTumorJacobian P 1 0 ∧
      printedZeroTumorJacobian P 1 3 ≠ zeroTumorJacobian P 1 3 ∧
      printedZeroTumorJacobian P 1 4 ≠ zeroTumorJacobian P 1 4 ∧
      printedZeroTumorJacobian P 2 0 ≠ zeroTumorJacobian P 2 0 := by
  intro P
  rcases hsN with ⟨hsN_lo, hsN_hi⟩
  have hsN_pos : 0 < sN := by linarith
  have hP : P.HasZeroTumorEq := hasZeroTumorEq_table2ParametersOf_local hc hdelta hsN_pos
  have hdelN : P.deltaN = 1 / 2 := by dsimp only [P]; rw [table2ParametersOf_def]
  have hdiff : 0 < P.sigN - P.sN := by
    have hsig : P.sigN = 113000000 := by dsimp only [P]; rw [table2ParametersOf_def]
    have hsNeq : P.sN = sN := by dsimp only [P]; rw [table2ParametersOf_def]
    linarith
  have hne : P.sN ≠ P.sigN := by linarith
  have h1 : 0 < noRituximabField P (printedZeroTumorEq P) 1 := by
    rw [noRituximabField_printedZeroTumorEq_one hP hdelN]
    exact hdiff
  exact ⟨h1, noRituximabField_printedZeroTumorEq_ne_zero hP hdelN hne,
    printedZeroTumorEq_one_ne_zeroTumorEq_one hP hdelN hne,
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 0).mpr (Or.inl ⟨rfl, rfl⟩),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 4).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 2 0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

/-- Concrete equilibrium and four-entry Jacobian counterexample on `table2Baseline`. -/
theorem printedZeroTumor_table2Baseline_counterexample :
    0 < noRituximabField table2Baseline (printedZeroTumorEq table2Baseline) 1 ∧
      noRituximabField table2Baseline (printedZeroTumorEq table2Baseline) ≠ 0 ∧
      printedZeroTumorEq table2Baseline 1 ≠ zeroTumorEq table2Baseline 1 ∧
      printedZeroTumorJacobian table2Baseline 1 0 ≠ zeroTumorJacobian table2Baseline 1 0 ∧
      printedZeroTumorJacobian table2Baseline 1 3 ≠ zeroTumorJacobian table2Baseline 1 3 ∧
      printedZeroTumorJacobian table2Baseline 1 4 ≠ zeroTumorJacobian table2Baseline 1 4 ∧
      printedZeroTumorJacobian table2Baseline 2 0 ≠ zeroTumorJacobian table2Baseline 2 0 := by
  rw [table2Baseline_def]
  exact printedZeroTumor_table2ParametersOf_counterexample (by norm_num) (by norm_num)
    (by rw [Set.mem_Icc]; norm_num)

/-- Concrete equilibrium and four-entry Jacobian counterexample on `table2MDA231`. -/
theorem printedZeroTumor_table2MDA231_counterexample :
    0 < noRituximabField table2MDA231 (printedZeroTumorEq table2MDA231) 1 ∧
      noRituximabField table2MDA231 (printedZeroTumorEq table2MDA231) ≠ 0 ∧
      printedZeroTumorEq table2MDA231 1 ≠ zeroTumorEq table2MDA231 1 ∧
      printedZeroTumorJacobian table2MDA231 1 0 ≠ zeroTumorJacobian table2MDA231 1 0 ∧
      printedZeroTumorJacobian table2MDA231 1 3 ≠ zeroTumorJacobian table2MDA231 1 3 ∧
      printedZeroTumorJacobian table2MDA231 1 4 ≠ zeroTumorJacobian table2MDA231 1 4 ∧
      printedZeroTumorJacobian table2MDA231 2 0 ≠ zeroTumorJacobian table2MDA231 2 0 := by
  rw [table2MDA231_def]
  exact printedZeroTumor_table2ParametersOf_counterexample (by norm_num) (by norm_num)
    (by rw [Set.mem_Icc]; norm_num)

/-- Concrete equilibrium and four-entry Jacobian counterexample on `table2MDA453`. -/
theorem printedZeroTumor_table2MDA453_counterexample :
    0 < noRituximabField table2MDA453 (printedZeroTumorEq table2MDA453) 1 ∧
      noRituximabField table2MDA453 (printedZeroTumorEq table2MDA453) ≠ 0 ∧
      printedZeroTumorEq table2MDA453 1 ≠ zeroTumorEq table2MDA453 1 ∧
      printedZeroTumorJacobian table2MDA453 1 0 ≠ zeroTumorJacobian table2MDA453 1 0 ∧
      printedZeroTumorJacobian table2MDA453 1 3 ≠ zeroTumorJacobian table2MDA453 1 3 ∧
      printedZeroTumorJacobian table2MDA453 1 4 ≠ zeroTumorJacobian table2MDA453 1 4 ∧
      printedZeroTumorJacobian table2MDA453 2 0 ≠ zeroTumorJacobian table2MDA453 2 0 := by
  rw [table2MDA453_def]
  exact printedZeroTumor_table2ParametersOf_counterexample (by norm_num) (by norm_num)
    (by rw [Set.mem_Icc]; norm_num)

/-- Concrete equilibrium and four-entry Jacobian counterexample on `table2Breakdown`. -/
theorem printedZeroTumor_table2Breakdown_counterexample :
    0 < noRituximabField table2Breakdown (printedZeroTumorEq table2Breakdown) 1 ∧
      noRituximabField table2Breakdown (printedZeroTumorEq table2Breakdown) ≠ 0 ∧
      printedZeroTumorEq table2Breakdown 1 ≠ zeroTumorEq table2Breakdown 1 ∧
      printedZeroTumorJacobian table2Breakdown 1 0 ≠ zeroTumorJacobian table2Breakdown 1 0 ∧
      printedZeroTumorJacobian table2Breakdown 1 3 ≠ zeroTumorJacobian table2Breakdown 1 3 ∧
      printedZeroTumorJacobian table2Breakdown 1 4 ≠ zeroTumorJacobian table2Breakdown 1 4 ∧
      printedZeroTumorJacobian table2Breakdown 2 0 ≠ zeroTumorJacobian table2Breakdown 2 0 := by
  have hP : table2Breakdown.HasZeroTumorEq := by
    rw [TumorImmuneParameters.hasZeroTumorEq_iff]
    refine ⟨table2Breakdown_isPositive, ?_, ?_⟩
    · rw [zeroTumorLambda_def, table2Breakdown_def, table2ParametersOf_def]
      exact table2_lambda_and_cd8_pos.1
    · rw [zeroTumorCD8Denom_def, table2Breakdown_def, table2ParametersOf_def]
      exact table2_lambda_and_cd8_pos.2
  have hdelN : table2Breakdown.deltaN = 1 / 2 := by
    rw [table2Breakdown_def, table2ParametersOf_def]
  have hdiff : 0 < table2Breakdown.sigN - table2Breakdown.sN := by
    rw [table2Breakdown_def, table2ParametersOf_def]
    norm_num
  have hne : table2Breakdown.sN ≠ table2Breakdown.sigN := by linarith
  have h1 : 0 < noRituximabField table2Breakdown (printedZeroTumorEq table2Breakdown) 1 := by
    rw [noRituximabField_printedZeroTumorEq_one hP hdelN]
    exact hdiff
  exact ⟨h1, noRituximabField_printedZeroTumorEq_ne_zero hP hdelN hne,
    printedZeroTumorEq_one_ne_zeroTumorEq_one hP hdelN hne,
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 0).mpr (Or.inl ⟨rfl, rfl⟩),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 1 4).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    (printedZeroTumorJacobian_ne_iff hP hdelN hne 2 0).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

end Papers.arxiv_2110_01545
