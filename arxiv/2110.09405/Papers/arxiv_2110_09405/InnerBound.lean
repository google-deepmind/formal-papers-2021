module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ContinuousGaussian
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2110_09405.TimeSharing

import Mathlib.Analysis.Convex.Combination

/-!
# Capacity Region Inner Bound and Single-User Achievability

Formalization of Section III-B, Theorem 2 (`\label{thm:ach}`, eqs.
`\label{eq:shamai}`), disk-uniform polar factorization
(`\label{pdf.R}`, eq. (20)), Appendix C, and the time-sharing simplex inner
bound of Ramachandran, Liga, Barreiro, and Alvarado (`arXiv:2110.09405v3`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `diskAmplitudePDF`, `diskAmplitudeMeasure`, `diskPhaseMeasure`,
  `diskAmplitudeMeasure_prod_diskPhaseMeasure_map_polarCoord`: Shamai radial PDF $2r/P$, uniform
  phase law, and polar factorization of `InformationTheory.diskUniformMeasure`.
- `lowerBoundRate`, `constAmpInterfererSignal`,
  `wdmOutputMeasure_update_constAmpInterfererSignal`: Rate $L_k$ and
  constant-amplitude interferer reduction.
- `achievableRate_corner_of_lt`, `cornerRateTuple`, `cornerRateTuple_mem_capacityRegion`,
  `lowerBoundRate_le_singleUserCapacity`: Corner achievability and Theorem 2 ($C_k \ge L_k$).
- `timeSharingSimplex`, `isInnerBound_timeSharingSimplex`, `mem_timeSharingSimplex_iff`:
  Time-sharing simplex inner bound and linear-inequality characterization.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`, Sec. III-B, App. C):
- Eq. (20): `diskAmplitudePDF`, `diskAmplitudeMeasure`, `diskPhaseMeasure`,
  `diskAmplitudeMeasure_prod_diskPhaseMeasure_map_polarCoord`.
- Eq. (18): `constAmpInterfererSignal`,
  `wdmOutputMeasure_update_constAmpInterfererSignal`.
- Theorem 2 (`\label{thm:ach}`, `\label{eq:lbepi0}`–`\label{eq:lbepi}`, App. C
  `\label{sec:appach}`): `lowerBoundRate`, `achievableRate_corner_of_lt`, `cornerRateTuple`,
  `cornerRateTuple_mem_capacityRegion`, `lowerBoundRate_le_singleUserCapacity`.
- Sec. III-B inner bound: `timeSharingSimplex`, `isInnerBound_timeSharingSimplex`,
  `mem_timeSharingSimplex_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_09405

/-! ### Polar factorization of the Shamai-type disk-uniform input -/

section PolarDiskInput

/-- Radial probability density function `p_{R_k}(r) = 2 * r / P` on `[0, √P]` and `0` elsewhere
from `\label{pdf.R}` (eq. (20)). -/
def diskAmplitudePDF (P r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ Real.sqrt P then 2 * r / P else 0

/-- Definitional unfolding of `diskAmplitudePDF`. -/
theorem diskAmplitudePDF_def (P r : ℝ) :
    diskAmplitudePDF P r = if 0 ≤ r ∧ r ≤ Real.sqrt P then 2 * r / P else 0 := by rfl

/-- Nonnegativity of `diskAmplitudePDF P r`. -/
theorem diskAmplitudePDF_nonneg (P r : ℝ) : 0 ≤ diskAmplitudePDF P r := by
  rw [diskAmplitudePDF_def]; split_ifs with h
  · by_cases hP : 0 ≤ P
    · exact div_nonneg (mul_nonneg zero_le_two h.1) hP
    · have hr0 : r = 0 :=
        le_antisymm (h.2.trans_eq (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hP))) h.1
      simp [hr0]
  · exact le_rfl

private lemma measurable_diskAmplitudePDF (P : ℝ) : Measurable (diskAmplitudePDF P) := by
  have heq : diskAmplitudePDF P = (Set.Icc 0 (Real.sqrt P)).indicator (fun r ↦ 2 * r / P) := by
    ext r; simp [diskAmplitudePDF_def, Set.indicator_apply, Set.mem_Icc]
  rw [heq]; exact (by fun_prop : Measurable fun r : ℝ ↦ 2 * r / P).indicator measurableSet_Icc

/-- Radial probability measure on `ℝ` with density `diskAmplitudePDF P` for `0 < P`. -/
def diskAmplitudeMeasure (P : ℝ) (_hP : 0 < P) : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (diskAmplitudePDF P r))

/-- Definitional unfolding of `diskAmplitudeMeasure`. -/
theorem diskAmplitudeMeasure_def (P : ℝ) (hP : 0 < P) :
    diskAmplitudeMeasure P hP =
      volume.withDensity (fun r ↦ ENNReal.ofReal (diskAmplitudePDF P r)) := by rfl

/-- `diskAmplitudeMeasure P hP` is a probability measure for `0 < P`. -/
instance instIsProbabilityMeasureDiskAmplitudeMeasure (P : ℝ) (hP : 0 < P) :
    IsProbabilityMeasure (diskAmplitudeMeasure P hP) := ⟨by
  rw [diskAmplitudeMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_eq : (fun r : ℝ ↦ ENNReal.ofReal (diskAmplitudePDF P r)) =
      (Set.Icc 0 (Real.sqrt P)).indicator (fun r ↦ ENNReal.ofReal (2 * r / P)) := by
    ext r; rw [diskAmplitudePDF_def]
    by_cases hr : r ∈ Set.Icc 0 (Real.sqrt P)
    · simp [Set.mem_Icc.mp hr]
    · simp [Set.mem_Icc.not.mp hr]
  have hcont : IntegrableOn (fun r : ℝ ↦ 2 * r / P) (Set.Icc 0 (Real.sqrt P)) volume :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r / P).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ r ∂(volume.restrict (Set.Icc 0 (Real.sqrt P))), 0 ≤ 2 * r / P :=
    ae_restrict_of_forall_mem measurableSet_Icc fun _ hr ↦
      div_nonneg (mul_nonneg zero_le_two hr.1) hP.le
  rw [hint_eq, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg P),
    show (fun r : ℝ ↦ 2 * r / P) = fun r ↦ (2 / P) * r from funext fun r ↦ by ring,
    intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero,
    Real.sq_sqrt hP.le, show (2 / P) * (P / 2) = 1 by field_simp [hP.ne'], ENNReal.ofReal_one]⟩

/-- Uniform phase probability measure on `(-π, π)`. -/
def diskPhaseMeasure : Measure ℝ :=
  ((ENNReal.ofReal (2 * Real.pi))⁻¹) • volume.restrict (Set.Ioo (-Real.pi) Real.pi)

/-- Definitional unfolding of `diskPhaseMeasure`. -/
theorem diskPhaseMeasure_def :
    diskPhaseMeasure =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹) • volume.restrict (Set.Ioo (-Real.pi) Real.pi) := by
  rfl

/-- `diskPhaseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDiskPhaseMeasure : IsProbabilityMeasure diskPhaseMeasure := ⟨by
  rw [diskPhaseMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top⟩

/-- Polar factorization of the Shamai-type disk-uniform complex input: pushing forward the
product of `diskAmplitudeMeasure P hP` and `diskPhaseMeasure` along `Complex.polarCoord.symm`
recovers `InformationTheory.diskUniformMeasure P hP`. -/
theorem diskAmplitudeMeasure_prod_diskPhaseMeasure_map_polarCoord (P : ℝ) (hP : 0 < P) :
    ((diskAmplitudeMeasure P hP).prod diskPhaseMeasure).map Complex.polarCoord.symm =
      InformationTheory.diskUniformMeasure P hP := by
  have hcont : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    change Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hmeas_symm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := hcont.measurable
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (Real.sqrt P)
  let c₁ : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹
  let c₂ : ℝ≥0∞ := ENNReal.ofReal (2 / P)
  have hc₁_ne_top : c₁ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_prod : c₁ * c₂ = (ENNReal.ofReal (Real.pi * P))⁻¹ := by
    have h2divP : c₂ = (ENNReal.ofReal (P / 2))⁻¹ := by
      dsimp only [c₂]; rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; field_simp
    rw [h2divP]; dsimp only [c₁]
    rw [← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  ext s hs
  have hind_meas : Measurable ((Complex.polarCoord.symm ⁻¹' s).indicator
      (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_const.indicator (hs.preimage hmeas_symm)
  have hrew : (fun p : ℝ × ℝ ↦
      (if 0 < p.1 ∧ p.1 ≤ Real.sqrt P then ENNReal.ofReal p.1 else 0) *
        (Set.Ioo (-Real.pi) Real.pi).indicator
          (fun θ ↦ (Complex.polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, θ))
          p.2) =
      fun p : ℝ × ℝ ↦ polarCoord.target.indicator
        (fun p ↦ ENNReal.ofReal p.1 • (B ∩ s).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (Complex.polarCoord.symm p)) p := by
    ext ⟨r, θ⟩; by_cases hr_pos : 0 < r
    · by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hθ,
          Set.indicator_of_mem (s := polarCoord.target) ⟨Set.mem_Ioi.mpr hr_pos, hθ⟩,
          smul_eq_mul]
        by_cases htr : r ≤ Real.sqrt P
        · have hzB : Complex.polarCoord.symm (r, θ) ∈ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, abs_of_pos hr_pos, htr]
          rw [ite_eq_left ⟨hr_pos, htr⟩]
          by_cases hzs : Complex.polarCoord.symm (r, θ) ∈ s
          · rw [Set.indicator_of_mem (s := Complex.polarCoord.symm ⁻¹' s) hzs,
              Set.indicator_of_mem (s := B ∩ s) ⟨hzB, hzs⟩, Pi.one_apply]
          · rw [Set.indicator_of_notMem (s := Complex.polarCoord.symm ⁻¹' s) hzs,
              Set.indicator_of_notMem (s := B ∩ s) (fun h ↦ hzs h.2)]
        · have hzB : Complex.polarCoord.symm (r, θ) ∉ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, abs_of_pos hr_pos, htr]
          rw [ite_eq_right (fun h ↦ htr h.2), zero_mul,
            Set.indicator_of_notMem (s := B ∩ s) (fun h ↦ hzB h.1), mul_zero]
      · rw [Set.indicator_of_notMem hθ, mul_zero,
          Set.indicator_of_notMem (show (r, θ) ∉ polarCoord.target from fun h ↦ hθ h.2)]
    · rw [ite_eq_right (fun h ↦ hr_pos h.1), zero_mul,
        Set.indicator_of_notMem (show (r, θ) ∉ polarCoord.target from fun h ↦ hr_pos h.1)]
  have hpdf_split : ∀ r : ℝ, ENNReal.ofReal (diskAmplitudePDF P r) =
      c₂ * (if 0 < r ∧ r ≤ Real.sqrt P then ENNReal.ofReal r else 0) := fun r ↦ by
    rw [diskAmplitudePDF_def]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hr : 0 < r ∧ r ≤ Real.sqrt P
      · rw [ite_eq_left ⟨hr.1.le, hr.2⟩, ite_eq_left hr,
          show 2 * r / P = (2 / P) * r by ring, ENNReal.ofReal_mul (by positivity)]
      · have hr' : ¬ (0 ≤ r ∧ r ≤ Real.sqrt P) := fun h ↦
          hr ⟨lt_of_le_of_ne h.1 (Ne.symm hr0), h.2⟩
        rw [ite_eq_right hr', ite_eq_right hr, ENNReal.ofReal_zero, mul_zero]
  have ha_ne_top : ∀ r : ℝ, (if 0 < r ∧ r ≤ Real.sqrt P then ENNReal.ofReal r else 0) ≠ ⊤ :=
    fun r ↦ by split_ifs <;> simp
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      (if 0 < p.1 ∧ p.1 ≤ Real.sqrt P then ENNReal.ofReal p.1 else 0) *
        (Set.Ioo (-Real.pi) Real.pi).indicator
          (fun θ ↦ (Complex.polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, θ))
          p.2 := by
    rw [hrew]
    exact (measurable_fst.ennreal_ofReal.smul
      ((measurable_const.indicator (measurableSet_closedBall.inter hs)).comp
        hmeas_symm)).indicator polarCoord.open_target.measurableSet
  have hinner_meas : Measurable fun a : ℝ ↦ ∫⁻ y : ℝ,
      (Set.Ioo (-Real.pi) Real.pi).indicator
        (fun θ ↦ (Complex.polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, θ)) y := by
    have hfun : (fun p : ℝ × ℝ ↦ (Set.Ioo (-Real.pi) Real.pi).indicator
        (fun θ ↦ (Complex.polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, θ)) p.2) =
        ((Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩ (Complex.polarCoord.symm ⁻¹' s)).indicator
          1 := by
      ext ⟨r, θ⟩
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi <;>
        by_cases hs' : (r, θ) ∈ Complex.polarCoord.symm ⁻¹' s <;>
        simp [hθ, hs']
    have hm : Measurable fun p : ℝ × ℝ ↦ (Set.Ioo (-Real.pi) Real.pi).indicator
        (fun θ ↦ (Complex.polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, θ)) p.2 :=
      hfun ▸ measurable_const.indicator
        ((MeasurableSet.univ.prod measurableSet_Ioo).inter (hs.preimage hmeas_symm))
    exact hm.lintegral_prod_right'
  rw [Measure.map_apply hmeas_symm hs, ← lintegral_indicator_one (hs.preimage hmeas_symm),
    lintegral_prod _ hind_meas.aemeasurable]
  simp_rw [diskPhaseMeasure_def, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator measurableSet_Ioo]
  rw [lintegral_const_mul' c₁ _ hc₁_ne_top, diskAmplitudeMeasure_def,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_diskAmplitudePDF P).ennreal_ofReal
      hinner_meas]
  simp_rw [Pi.mul_apply, hpdf_split, mul_assoc]
  rw [lintegral_const_mul' c₂ _ ENNReal.ofReal_ne_top]
  simp_rw [← lintegral_const_mul' _ _ (ha_ne_top _)]
  rw [← mul_assoc, hc_prod, ← lintegral_prod _ hprod_meas.aemeasurable,
    ← Measure.volume_eq_prod ℝ ℝ, hrew, lintegral_indicator polarCoord.open_target.measurableSet,
    Complex.lintegral_comp_polarCoord_symm,
    lintegral_indicator (measurableSet_closedBall.inter hs), lintegral_const (1 : ℝ≥0∞),
    Measure.restrict_apply_univ, one_mul,
    InformationTheory.diskUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, Set.inter_comm]

end PolarDiskInput

/-! ### Constant-amplitude interferer reduction and Theorem 2 -/

section AchievabilityTheorem2

/-- Single-user achievable capacity lower-bound rate `L_k` from Theorem 2:
`log₂(1 + P_k / (2 σ_k^2 e) * (1 + (∑ w ∈ W_k, P_w * ∑ m ∈ M, c_{k,w}^m)^2))`. -/
def lowerBoundRate (params : WDMChannelParams) (k : Fin params.numUsers) : ℝ :=
  Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
    (1 + (∑ w ∈ interfererSet params.numUsers k,
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2))

/-- Definitional unfolding of `lowerBoundRate`. -/
theorem lowerBoundRate_def (params : WDMChannelParams) (k : Fin params.numUsers) :
    lowerBoundRate params k =
      Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2)) := by rfl

/-- Nonnegativity of `lowerBoundRate`. -/
theorem lowerBoundRate_nonneg (params : WDMChannelParams) (k : Fin params.numUsers) :
    0 ≤ lowerBoundRate params k := by
  rw [lowerBoundRate_def]
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  exact Real.logb_nonneg one_lt_two (by
    have hterm : 0 ≤ params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2) := by positivity
    linarith)

/-- Natural-logarithm ratio representation of `lowerBoundRate`. -/
theorem lowerBoundRate_eq_log_div (params : WDMChannelParams) (k : Fin params.numUsers) :
    lowerBoundRate params k =
      Real.log (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2)) /
        Real.log 2 := by
  rw [lowerBoundRate_def, Real.logb]

/-- Constant-amplitude interferer block assignment: `0` for user `k` and `√(P_w)` everywhere for
every interfering user `w ≠ k`. -/
def constAmpInterfererSignal (params : WDMChannelParams) {n : ℕ}
    (k w : Fin params.numUsers) (_j : Fin n) : ℂ :=
  if w = k then 0 else (Real.sqrt (params.peakPower w) : ℂ)

/-- Definitional unfolding of `constAmpInterfererSignal`. -/
theorem constAmpInterfererSignal_def (params : WDMChannelParams) {n : ℕ}
    (k w : Fin params.numUsers) :
    constAmpInterfererSignal params (n := n) k w =
      fun _ : Fin n ↦ if w = k then 0 else (Real.sqrt (params.peakPower w) : ℂ) := by rfl

/-- Pointwise evaluation of `constAmpInterfererSignal`. -/
@[simp, grind =]
theorem constAmpInterfererSignal_apply (params : WDMChannelParams) {n : ℕ}
    (k w : Fin params.numUsers) (j : Fin n) :
    constAmpInterfererSignal params k w j =
      if w = k then 0 else (Real.sqrt (params.peakPower w) : ℂ) := by rfl

/-- Every user's `constAmpInterfererSignal` block satisfies its peak power constraint. -/
theorem satisfiesPeakPower_constAmpInterfererSignal (params : WDMChannelParams) {n : ℕ}
    (k w : Fin params.numUsers) :
    SatisfiesPeakPower (params.peakPower w)
      (constAmpInterfererSignal params k w : Fin n → ℂ) := by
  intro j; rw [constAmpInterfererSignal_apply]; split_ifs
  · simpa using params.peakPower_nonneg w
  · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (params.peakPower_nonneg w)]

/-- Constant-amplitude interferer reduction (`\label{eq:shamai}`, eq. (18)): on every interior
symbol slot `j : Fin (n - 2 * M)` embedded via `i := ⟨M + j.1, _⟩`, setting all interferers `w ≠ k`
to `constAmpInterfererSignal params k w` reduces `wdmOutputMeasure` for user `k` exactly to
`InformationTheory.circularAWGNKernel α_k σ_k^2 (x_k i)` with
`α_k = 1 + i * ∑ w ∈ W_k, P_w * ∑ m ∈ M, c_{k,w}^m`. -/
theorem wdmOutputMeasure_update_constAmpInterfererSignal (params : WDMChannelParams)
    (k : Fin params.numUsers) {n : ℕ} (x_k : Fin n → ℂ)
    (j : Fin (n - 2 * params.memoryLength)) :
    wdmOutputMeasure params (Function.update (constAmpInterfererSignal params k) k x_k) k
        ⟨params.memoryLength + j.1, by omega⟩ =
      InformationTheory.circularAWGNKernel
        (1 + Complex.I * ((∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w *
            ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m : ℝ) : ℂ))
        ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
        (x_k ⟨params.memoryLength + j.1, by omega⟩) := by
  let i : Fin n := ⟨params.memoryLength + j.1, by omega⟩
  let u : Fin params.numUsers → Fin n → ℂ :=
    Function.update (constAmpInterfererSignal params k) k x_k
  let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  have hnli : nliPhaseShift params u k i =
      ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
    rw [nliPhaseShift_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hwk : w ≠ k := (mem_interfererSet_iff _ _ _).mp hw
    have huw : u w = constAmpInterfererSignal params k w := Function.update_of_ne hwk _ _
    have hi_hi : i.1 + params.memoryLength < n := by
      change params.memoryLength + j.1 + _ < n; omega
    rw [huw, zeroPadSymbol_sub_of_mem _ (Nat.le_add_right _ _) hi_hi hm,
      constAmpInterfererSignal_apply, ite_eq_right hwk, Complex.normSq_ofReal,
      Real.mul_self_sqrt (params.peakPower_nonneg w), mul_comm]
  have huk : u k = x_k := by dsimp only [u]; rw [Function.update_self]
  let α : ℂ := 1 + Complex.I * ((∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m : ℝ) : ℂ)
  have hsig : wdmSignalOutput params u k i = α * x_k i := by
    rw [wdmSignalOutput_def, hnli, huk, mul_comm (x_k i)]
  have hwdm : wdmOutputMeasure params u k i =
      ((gaussianReal (wdmSignalOutput params u k i).re v).prod
        (gaussianReal (wdmSignalOutput params u k i).im v)).map
        Complex.measurableEquivRealProd.symm := wdmOutputMeasure_def params u k i
  have hrhs : InformationTheory.circularAWGNKernel α v (x_k i) =
      ((gaussianReal (α * x_k i).re v).prod (gaussianReal (α * x_k i).im v)).map
        Complex.measurableEquivRealProd.symm :=
    (InformationTheory.circularAWGNKernel_apply α v (x_k i)).trans
      (InformationTheory.circularGaussianMeasure_def (α * x_k i) v)
  refine hwdm.trans (Eq.trans ?_ hrhs.symm); rw [hsig]

private def padInteriorSignal (M₀ n : ℕ) (x : Fin (n - 2 * M₀) → ℂ) : Fin n → ℂ :=
  fun i ↦ if h : M₀ ≤ i.1 ∧ i.1 - M₀ < n - 2 * M₀ then x ⟨i.1 - M₀, h.2⟩ else 0

private lemma padInteriorSignal_interior (M₀ n : ℕ) (x : Fin (n - 2 * M₀) → ℂ)
    (j : Fin (n - 2 * M₀)) : padInteriorSignal M₀ n x ⟨M₀ + j.1, by omega⟩ = x j := by
  dsimp only [padInteriorSignal]; rw [dite_eq_left ⟨Nat.le_add_right _ _, by omega⟩]
  exact congrArg x (Fin.ext (by dsimp; omega))

private lemma satisfiesPeakPower_padInteriorSignal {M₀ n : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {x : Fin (n - 2 * M₀) → ℂ} (hx : ∀ j, Complex.normSq (x j) ≤ P) :
    SatisfiesPeakPower P (padInteriorSignal M₀ n x) := by
  intro i; dsimp only [padInteriorSignal]; split_ifs <;> [exact hx _; simpa using hP]

private def interiorWindow (M₀ n : ℕ) (y : Fin n → ℂ) : Fin (n - 2 * M₀) → ℂ :=
  fun j ↦ y ⟨M₀ + j.1, by omega⟩

private lemma measurable_interiorWindow (M₀ n : ℕ) : Measurable (interiorWindow M₀ n) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨M₀ + j.1, by omega⟩ : Fin n)

private lemma measure_pi_map_comp_sub {m n : ℕ} (μ : Fin n → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin m → Fin n) (hf : Function.Injective f) :
    (Measure.pi μ).map (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) =
      Measure.pi (fun i : Fin m ↦ μ (f i)) := by
  classical
  have hmeas : Measurable (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i)
  rcases isEmpty_or_nonempty (Fin m) with hempty | _
  · refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS),
      show (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) ⁻¹' Set.univ.pi S = Set.univ by ext; simp,
      measure_univ, Finset.prod_eq_one fun i ↦ hempty.elim i]
  · let g : Fin n → Fin m := Function.invFun f
    have hg : ∀ i : Fin m, g (f i) = i := Function.leftInverse_invFun hf
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
    let T : Fin n → Set ℂ := fun j ↦ if j ∈ Set.range f then S (g j) else Set.univ
    have hpre : (fun (y : Fin n → ℂ) (i : Fin m) ↦ y (f i)) ⁻¹' Set.univ.pi S = Set.univ.pi T := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, T]
      refine ⟨fun hy j ↦ ?_, fun hy i ↦ ?_⟩
      · split_ifs with hj; · rcases hj with ⟨i, rfl⟩; rw [hg i]; exact hy i
        · exact Set.mem_univ _
      · have hyi := hy (f i); split_ifs at hyi with h'
        · rw [hg i] at hyi; exact hyi
        · exact absurd ⟨i, rfl⟩ h'
    rw [hpre, Measure.pi_pi]
    have hterm : (∏ j : Fin n, μ j (T j)) =
        ∏ j ∈ Finset.univ.filter (· ∈ Set.range f), μ j (S (g j)) := by
      rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [T]; split_ifs <;> first | rfl | exact measure_univ
    rw [hterm]
    exact (Finset.prod_bij (fun i _ ↦ f i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
      (fun _ _ _ _ hab ↦ hf hab)
      (fun j hj ↦ let ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2; ⟨i, Finset.mem_univ i, hi⟩)
      fun i _ ↦ by rw [hg i]).symm

private def cornerWDMCode (params : WDMChannelParams) (k : Fin params.numUsers)
    {n M_k : ℕ} (_hM_k : 1 ≤ M_k)
    (enc : Fin M_k → (Fin (n - 2 * params.memoryLength) → ℂ))
    (henc_pow : ∀ m j, Complex.normSq (enc m j) ≤ params.peakPower k)
    (dec : (Fin (n - 2 * params.memoryLength) → ℂ) → Fin M_k) (hdec_meas : Measurable dec) :
    WDMCode params n (fun w ↦ if w = k then M_k else 1) where
  encoder w m :=
    if hw : w = k then
      padInteriorSignal params.memoryLength n (enc (finCongr (ite_eq_left hw) m))
    else constAmpInterfererSignal params k w
  peakPower_spec w m := by
    split_ifs with hw
    · subst hw; exact satisfiesPeakPower_padInteriorSignal (params.peakPower_nonneg w) (henc_pow _)
    · exact satisfiesPeakPower_constAmpInterfererSignal params k w
  decoder w y :=
    if hw : w = k then
      (finCongr (ite_eq_left hw)).symm (dec (interiorWindow params.memoryLength n y))
    else ⟨0, by simp [hw]⟩
  measurable_decoder w := by
    split_ifs with hw
    · exact (measurable_of_countable _).comp
        (hdec_meas.comp (measurable_interiorWindow params.memoryLength n))
    · exact measurable_const

private lemma wdmCodeErrorProb_cornerWDMCode (params : WDMChannelParams) (k : Fin params.numUsers)
    {n M_k : ℕ} (hM_k : 1 ≤ M_k) (enc : Fin M_k → (Fin (n - 2 * params.memoryLength) → ℂ))
    (henc_pow : ∀ m j, Complex.normSq (enc m j) ≤ params.peakPower k)
    (dec : (Fin (n - 2 * params.memoryLength) → ℂ) → Fin M_k) (hdec_meas : Measurable dec) :
    let α : ℂ := 1 + Complex.I * ((∑ w ∈ interfererSet params.numUsers k,
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m : ℝ) : ℂ)
    let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
    wdmCodeErrorProb params (cornerWDMCode params k hM_k enc henc_pow dec hdec_meas) =
      (∑ m : Fin M_k, (Measure.pi fun j : Fin (n - 2 * params.memoryLength) ↦
          InformationTheory.circularAWGNKernel α v (enc m j)).real {y | dec y ≠ m}) /
        (M_k : ℝ) := by
  intro α v
  let M_tup : Fin params.numUsers → ℕ := fun w ↦ if w = k then M_k else 1
  let C := cornerWDMCode params k hM_k enc henc_pow dec hdec_meas
  have hNe : ∀ w, NeZero (M_tup w) := fun w ↦ by
    dsimp only [M_tup]; split_ifs <;> [exact ⟨Nat.pos_iff_ne_zero.mp hM_k⟩; infer_instance]
  rw [wdmCodeErrorProb_eq_avg]
  have hden : (∏ w : Fin params.numUsers, (M_tup w : ℝ)) = (M_k : ℝ) := by
    rw [Finset.prod_eq_single k]; · simp [M_tup]
    · intro w _ hwk; simp [M_tup, hwk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  let e : (∀ w : Fin params.numUsers, Fin (M_tup w)) ≃ Fin M_k :=
    { toFun := fun m ↦ finCongr (ite_eq_left rfl) (m k)
      invFun := fun m₀ w ↦
        if hw : w = k then (finCongr (ite_eq_left hw)).symm m₀ else ⟨0, by simp [M_tup, hw]⟩
      left_inv := fun m ↦ funext fun w ↦ by
        dsimp only; split_ifs with hw
        · subst hw; simp
        · have hsub : Subsingleton (Fin (M_tup w)) := by
            dsimp only [M_tup]; rw [ite_eq_right hw]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun m₀ ↦ by
        dsimp only; rw [dite_eq_left rfl]; exact (finCongr (ite_eq_left rfl)).apply_symm_apply m₀ }
  have hterm : ∀ m : ∀ w, Fin (M_tup w),
      (wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).real
          {y | ∃ w, C.decoder w (y w) ≠ m w} =
        (Measure.pi fun j : Fin (n - 2 * params.memoryLength) ↦
          InformationTheory.circularAWGNKernel α v (enc (e m) j)).real {y | dec y ≠ e m} := by
    intro m; let m₀ := e m
    have hset : {y : Fin params.numUsers → Fin n → ℂ | ∃ w, C.decoder w (y w) ≠ m w} =
        (fun y ↦ interiorWindow params.memoryLength n (y k)) ⁻¹' {y' | dec y' ≠ m₀} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; constructor
      · rintro ⟨w, hw⟩; by_cases hwk : w = k
        · subst hwk; dsimp only [C, cornerWDMCode] at hw; rw [dite_eq_left rfl] at hw
          exact fun h ↦ hw ((finCongr (ite_eq_left rfl)).symm_apply_eq.mpr h)
        · have hsub : Subsingleton (Fin (M_tup w)) := by
            dsimp only [M_tup]; rw [ite_eq_right hwk]; infer_instance
          exact False.elim (hw (Subsingleton.elim _ _))
      · refine fun hne ↦ ⟨k, fun heq ↦ hne ?_⟩
        dsimp only [C, cornerWDMCode] at heq; rw [dite_eq_left rfl] at heq
        exact (finCongr (ite_eq_left rfl)).symm_apply_eq.mp heq
    have hu : (fun w ↦ C.encoder w (m w)) =
        Function.update (constAmpInterfererSignal params k) k
          (padInteriorSignal params.memoryLength n (enc m₀)) := by
      ext w j; by_cases hwk : w = k
      · subst hwk; simp [C, cornerWDMCode, m₀, e]
      · simp [C, cornerWDMCode, hwk]
    have hmap₁ : (wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).map (fun y ↦ y k) =
        Measure.pi (fun i : Fin n ↦ wdmOutputMeasure params (fun w ↦ C.encoder w (m w)) k i) := by
      rw [wdmBlockOutputMeasure_def]
      exact (MeasureTheory.measurePreserving_eval
        (fun w ↦ Measure.pi fun i : Fin n ↦
          wdmOutputMeasure params (fun w ↦ C.encoder w (m w)) w i) k).map_eq
    have hinj : Function.Injective (fun j : Fin (n - 2 * params.memoryLength) ↦
        (⟨params.memoryLength + j.1, by omega⟩ : Fin n)) := fun _ _ hab ↦
      Fin.ext (by have h := Fin.mk.inj hab; omega)
    have hmap₂ : (Measure.pi (fun i : Fin n ↦
          wdmOutputMeasure params (fun w ↦ C.encoder w (m w)) k i)).map
          (interiorWindow params.memoryLength n) =
        Measure.pi (fun j : Fin (n - 2 * params.memoryLength) ↦
          InformationTheory.circularAWGNKernel α v (enc m₀ j)) := by
      change (Measure.pi _).map (fun (y : Fin n → ℂ) (j : Fin (n - 2 * params.memoryLength)) ↦
        y ⟨params.memoryLength + j.1, _⟩) = _
      rw [measure_pi_map_comp_sub _ _ hinj]; refine congrArg Measure.pi (funext fun j ↦ ?_)
      rw [hu, wdmOutputMeasure_update_constAmpInterfererSignal, padInteriorSignal_interior]
    have hE_meas : MeasurableSet {y' : Fin (n - 2 * params.memoryLength) → ℂ | dec y' ≠ m₀} :=
      (show {y' : Fin (n - 2 * params.memoryLength) → ℂ | dec y' ≠ m₀} = (dec ⁻¹' {m₀})ᶜ by
        ext; simp) ▸ (hdec_meas (measurableSet_singleton m₀)).compl
    have hπ_meas : Measurable (fun y : Fin params.numUsers → Fin n → ℂ ↦
        interiorWindow params.memoryLength n (y k)) :=
      (measurable_interiorWindow params.memoryLength n).comp (measurable_pi_apply k)
    rw [hset, measureReal_def, ← Measure.map_apply hπ_meas hE_meas,
      show ((wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).map
          (fun y ↦ interiorWindow params.memoryLength n (y k))) =
        ((wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).map (fun y ↦ y k)).map
          (interiorWindow params.memoryLength n) from
        (Measure.map_map (measurable_interiorWindow params.memoryLength n)
          (measurable_pi_apply k)).symm,
      hmap₁, hmap₂, ← measureReal_def]
  change (∑ m : ∀ w, Fin (M_tup w), (wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).real
      {y | ∃ w, C.decoder w (y w) ≠ m w}) / ∏ w : Fin params.numUsers, (M_tup w : ℝ) = _
  rw [hden]; refine congrArg (· / (M_k : ℝ)) ?_
  calc (∑ m : ∀ w, Fin (M_tup w), (wdmBlockOutputMeasure params (fun w ↦ C.encoder w (m w))).real
          {y | ∃ w, C.decoder w (y w) ≠ m w})
      = ∑ m : ∀ w, Fin (M_tup w), (Measure.pi fun j : Fin (n - 2 * params.memoryLength) ↦
            InformationTheory.circularAWGNKernel α v (enc (e m) j)).real {y | dec y ≠ e m} :=
        Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = ∑ m₀ : Fin M_k, (Measure.pi fun j : Fin (n - 2 * params.memoryLength) ↦
            InformationTheory.circularAWGNKernel α v (enc m₀ j)).real {y | dec y ≠ m₀} :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private def castWDMCode {params : WDMChannelParams} {n : ℕ} {M₁ M₂ : Fin params.numUsers → ℕ}
    (C : WDMCode params n M₁) (hM : M₁ = M₂) : WDMCode params n M₂ := hM ▸ C

private lemma wdmCodeErrorProb_castWDMCode {params : WDMChannelParams} {n : ℕ}
    {M₁ M₂ : Fin params.numUsers → ℕ} (C : WDMCode params n M₁) (hM : M₁ = M₂) :
    wdmCodeErrorProb params (castWDMCode C hM) = wdmCodeErrorProb params C := by subst hM; rfl

/-- Single-user corner achievability: for every user `k` and rate `0 ≤ R < lowerBoundRate params k`,
the corner rate tuple giving rate `R` to user `k` and `0` to all other users is achievable. -/
theorem achievableRate_corner_of_lt (params : WDMChannelParams) (k : Fin params.numUsers)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < lowerBoundRate params k) :
    IsAchievableRateTuple params (fun w ↦ if w = k then R else 0) := by
  have hL_pos : 0 < lowerBoundRate params k := lt_of_le_of_lt hR0 hR
  have hPk : 0 < params.peakPower k := lt_of_le_of_ne (params.peakPower_nonneg k) fun h0 ↦
    hL_pos.ne' (by simp [lowerBoundRate_def, ← h0])
  let M₀ : ℕ := params.memoryLength
  let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  let phi : ℝ := ∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow M₀, params.coeff k w m
  let α : ℂ := 1 + Complex.I * (phi : ℂ)
  have hnormSq_α : Complex.normSq α = 1 + phi ^ 2 := by simp [α, Complex.normSq_apply, sq]
  let R' : ℝ := (R + lowerBoundRate params k) / 2
  have hR_lt_R' : R < R' := by dsimp [R']; linarith
  have hR'_lt_L : R' < lowerBoundRate params k := by dsimp [R']; linarith
  have hv_coe : (v : ℝ) = params.noiseVar k := rfl
  have hL_eq : lowerBoundRate params k =
      Real.log (1 + params.peakPower k * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1)) /
        Real.log 2 := by
    rw [lowerBoundRate_eq_log_div, hnormSq_α, hv_coe]; congr 2; dsimp only [phi, M₀]; ring
  rw [hL_eq] at hR'_lt_L
  obtain ⟨M_awgn, enc_awgn, dec_awgn, hm_rate, hm_pow, hdec_meas, _, herr_tend⟩ :=
    InformationTheory.isAchievableMaxRate_circularAWGN_of_lt_mutualInfo
      hPk (show (0 : ℝ≥0) < v from params.noiseVar_pos k) α (by dsimp [R']; linarith) hR'_lt_L
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * R' * (M₀ : ℝ) / (R' - R))
  let N₀ : ℕ := max (2 * M₀ + 1) N₁
  have hN₀_ge : ∀ n, N₀ ≤ n →
      1 ≤ n - 2 * M₀ ∧ R * (n : ℝ) ≤ R' * ((n - 2 * M₀ : ℕ) : ℝ) := fun n hn ↦ by
    have hdiv := (div_lt_iff₀ (sub_pos.mpr hR_lt_R')).mp
      (hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)))
    have hn_min : 2 * M₀ + 1 ≤ n := le_trans (le_max_left _ _) hn
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by omega, by linarith⟩
  let M : ℕ → Fin params.numUsers → ℕ := fun n ↦
    if N₀ ≤ n then (fun w ↦ if w = k then M_awgn (n - 2 * M₀) else 1)
    else (fun w ↦ msgCount n (if w = k then R else 0))
  have hM_eq_hi : ∀ n, N₀ ≤ n → (fun w ↦ if w = k then M_awgn (n - 2 * M₀) else 1) = M n :=
    fun n hn ↦ (ite_eq_left hn).symm
  have hM_eq_lo : ∀ n, ¬ N₀ ≤ n → (fun w ↦ msgCount n (if w = k then R else 0)) = M n :=
    fun n hn ↦ (ite_eq_right hn).symm
  let C : ∀ n, WDMCode params n (M n) := fun n ↦
    if hn : N₀ ≤ n then castWDMCode (cornerWDMCode params k (hm_rate (n - 2 * M₀)
      (hN₀_ge n hn).1).1 (enc_awgn (n - 2 * M₀)) (hm_pow (n - 2 * M₀)) (dec_awgn (n - 2 * M₀))
      (hdec_meas (n - 2 * M₀))) (hM_eq_hi n hn)
    else trivialWDMCode params n (M n) fun w ↦ by rw [← hM_eq_lo n hn]; exact one_le_msgCount n _
  rw [isAchievableRateTuple_iff]
  refine ⟨fun w ↦ by split_ifs <;> [exact hR0; exact le_rfl], M, C, ?_, ?_⟩
  · intro n hn1 w; by_cases hn : N₀ ≤ n
    · rw [← hM_eq_hi n hn]; dsimp only
      by_cases hwk : w = k
      · rw [ite_eq_left hwk]
        have hn' := (hN₀_ge n hn).1; have hmw := hm_rate (n - 2 * M₀) hn'
        refine ⟨hmw.1, (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr ?_⟩
        have hlog' : R' * ((n - 2 * M₀ : ℕ) : ℝ) ≤ Real.logb 2 (M_awgn (n - 2 * M₀)) :=
          (le_div_iff₀ (Nat.cast_pos.mpr hn')).mp hmw.2
        rw [ite_eq_left hwk]; exact (hN₀_ge n hn).2.trans hlog'
      · simp [ite_eq_right hwk]
    · rw [← hM_eq_lo n hn]; exact ⟨one_le_msgCount n _, le_logb_msgCount_div hn1 _⟩
  · have hn'_tend : Filter.Tendsto (fun n : ℕ ↦ n - 2 * M₀) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2 * M₀, fun n hn ↦ by omega⟩
    refine (herr_tend.comp hn'_tend).congr'
      (Filter.Eventually.mono (Filter.eventually_ge_atTop N₀) fun n hn ↦ ?_)
    have hC_eq : C n = castWDMCode (cornerWDMCode params k
        (hm_rate (n - 2 * M₀) (hN₀_ge n hn).1).1 (enc_awgn (n - 2 * M₀)) (hm_pow (n - 2 * M₀))
        (dec_awgn (n - 2 * M₀)) (hdec_meas (n - 2 * M₀))) (hM_eq_hi n hn) := by
      dsimp only [C]; rw [dite_eq_left hn]
    dsimp only; rw [hC_eq, wdmCodeErrorProb_castWDMCode, wdmCodeErrorProb_cornerWDMCode]; rfl

/-- Corner rate tuple assigning `lowerBoundRate params k` to user `k` and `0` to all other users.
-/
def cornerRateTuple (params : WDMChannelParams) (k w : Fin params.numUsers) : ℝ :=
  if w = k then lowerBoundRate params k else 0

/-- Definitional unfolding of `cornerRateTuple`. -/
theorem cornerRateTuple_def (params : WDMChannelParams) (k : Fin params.numUsers) :
    cornerRateTuple params k = fun w ↦ if w = k then lowerBoundRate params k else 0 := by rfl

/-- Pointwise evaluation of `cornerRateTuple`. -/
@[simp, grind =]
theorem cornerRateTuple_apply (params : WDMChannelParams) (k w : Fin params.numUsers) :
    cornerRateTuple params k w = if w = k then lowerBoundRate params k else 0 := by rfl

/-- Every corner rate tuple `cornerRateTuple params k` belongs to `capacityRegion params`. -/
theorem cornerRateTuple_mem_capacityRegion (params : WDMChannelParams) (k : Fin params.numUsers) :
    cornerRateTuple params k ∈ capacityRegion params := by
  rcases eq_or_lt_of_le (lowerBoundRate_nonneg params k) with h0 | hpos
  · have hzero : cornerRateTuple params k = 0 := by ext w; simp [← h0]
    rw [hzero]; exact zero_mem_capacityRegion params
  · let seq : ℕ → Fin params.numUsers → ℝ := fun m w ↦
      if w = k then (1 - 1 / ((m : ℝ) + 2)) * lowerBoundRate params k else 0
    have hmem : ∀ m : ℕ, seq m ∈ achievableRateTuples params := fun m ↦ by
      rw [mem_achievableRateTuples_iff]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hdiv_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      have hdiv_le : 1 / ((m : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine achievableRate_corner_of_lt params k
        (mul_nonneg (sub_nonneg.mpr hdiv_le) hpos.le) (mul_lt_of_lt_one_left hpos (by linarith))
    have htend : Filter.Tendsto seq Filter.atTop (nhds (cornerRateTuple params k)) := by
      rw [tendsto_pi_nhds]; intro w
      by_cases hwk : w = k
      · subst hwk; simp only [seq, ↓reduceIte, cornerRateTuple_apply]
        have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const
          (lowerBoundRate params w)
      · simp [seq, hwk]
    exact (isClosed_capacityRegion params).mem_of_tendsto htend
      (Filter.Eventually.of_forall fun m ↦
        achievableRateTuples_subset_capacityRegion params (hmem m))

/-- **Theorem 2** (`\label{thm:ach}`, eq. `\label{eq:lbepi0}`): for every user `k`,
`lowerBoundRate params k ≤ singleUserCapacity params k`. -/
theorem lowerBoundRate_le_singleUserCapacity (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    lowerBoundRate params k ≤ singleUserCapacity params k := by
  calc lowerBoundRate params k
      = cornerRateTuple params k k := by simp
    _ ≤ singleUserCapacity params k :=
      le_singleUserCapacity_of_mem params (cornerRateTuple_mem_capacityRegion params k) k

end AchievabilityTheorem2

/-! ### Time-sharing simplex inner bound -/

section TimeSharingSimplex

/-- Time-sharing simplex inner bound `convexHull ℝ (insert 0 (Set.range (cornerRateTuple params)))`
spanned by `0` and the `K` single-user corner tuples from Theorem 2. -/
def timeSharingSimplex (params : WDMChannelParams) : Set (Fin params.numUsers → ℝ) :=
  convexHull ℝ (insert 0 (Set.range (cornerRateTuple params)))

/-- Definitional unfolding of `timeSharingSimplex`. -/
theorem timeSharingSimplex_def (params : WDMChannelParams) :
    timeSharingSimplex params =
      convexHull ℝ (insert 0 (Set.range (cornerRateTuple params))) := by rfl

/-- `timeSharingSimplex params` is an inner bound to `capacityRegion params`. -/
theorem isInnerBound_timeSharingSimplex (params : WDMChannelParams) :
    IsInnerBound params (timeSharingSimplex params) := by
  rw [isInnerBound_iff, timeSharingSimplex_def]
  refine convexHull_subset_capacityRegion params ?_
  rintro _ (rfl | ⟨k, rfl⟩)
  · exact zero_mem_capacityRegion params
  · exact cornerRateTuple_mem_capacityRegion params k

/-- When `0 < lowerBoundRate params k` for all users `k`, `timeSharingSimplex params` equals the
coordinate simplex `{R | (∀ k, 0 ≤ R k) ∧ ∑ k, R k / lowerBoundRate params k ≤ 1}`. -/
theorem mem_timeSharingSimplex_iff (params : WDMChannelParams)
    (hL : ∀ k, 0 < lowerBoundRate params k) (R : Fin params.numUsers → ℝ) :
    R ∈ timeSharingSimplex params ↔
      (∀ k, 0 ≤ R k) ∧ ∑ k : Fin params.numUsers, R k / lowerBoundRate params k ≤ 1 := by
  constructor
  · intro hR
    let S : Set (Fin params.numUsers → ℝ) :=
      {R' | (∀ k, 0 ≤ R' k) ∧ ∑ k : Fin params.numUsers, R' k / lowerBoundRate params k ≤ 1}
    have hS_conv : Convex ℝ S := by
      intro R₁ hR₁ R₂ hR₂ a b ha hb hab
      refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hR₁.1 k)) (mul_nonneg hb (hR₂.1 k)), ?_⟩
      change (∑ k : Fin params.numUsers, (a • R₁ + b • R₂) k / lowerBoundRate params k) ≤ 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, Finset.sum_add_distrib,
        mul_div_assoc, ← Finset.mul_sum]
      nlinarith [hR₁.2, hR₂.2]
    have hsub :
        insert (0 : Fin params.numUsers → ℝ) (Set.range (cornerRateTuple params)) ⊆ S := by
      rintro _ (rfl | ⟨k, rfl⟩)
      · exact ⟨fun _ ↦ le_rfl, by simp⟩
      · refine ⟨fun w ↦ by
            rw [cornerRateTuple_apply]; split_ifs <;> [exact (hL k).le; exact le_rfl], ?_⟩
        change (∑ w : Fin params.numUsers,
          cornerRateTuple params k w / lowerBoundRate params w) ≤ 1
        rw [Finset.sum_eq_single k]; · simp [div_self (hL k).ne']
        · intro w _ hwk; simp [hwk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
    exact convexHull_min hsub hS_conv hR
  · rintro ⟨hR_nn, hR_sum⟩
    let s : ℝ := ∑ k : Fin params.numUsers, R k / lowerBoundRate params k
    let w : Option (Fin params.numUsers) → ℝ :=
      Option.elim' (1 - s) (fun k ↦ R k / lowerBoundRate params k)
    let z : Option (Fin params.numUsers) → (Fin params.numUsers → ℝ) :=
      Option.elim' 0 (cornerRateTuple params)
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Option (Fin params.numUsers))), 0 ≤ w i := by
      rintro (⟨⟩ | k) _ <;> [exact sub_nonneg.mpr hR_sum; exact div_nonneg (hR_nn k) (hL k).le]
    have hw_sum : (∑ i : Option (Fin params.numUsers), w i) = 1 := by
      rw [Fintype.sum_option]; change (1 - s) + s = 1; ring
    have hz_mem : ∀ i ∈ (Finset.univ : Finset (Option (Fin params.numUsers))),
        z i ∈ timeSharingSimplex params := by
      rintro (⟨⟩ | k) _
      · exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    have hsum_eq : (∑ i : Option (Fin params.numUsers), w i • z i) = R := by
      rw [Fintype.sum_option]
      change (1 - s) • (0 : Fin params.numUsers → ℝ) +
        ∑ k : Fin params.numUsers, (R k / lowerBoundRate params k) • cornerRateTuple params k = R
      rw [smul_zero, zero_add]; ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerRateTuple_apply]
      rw [Finset.sum_eq_single j]; · simp [(hL j).ne']
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [← hsum_eq]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum hz_mem

end TimeSharingSimplex

end Papers.arxiv_2110_09405

end
