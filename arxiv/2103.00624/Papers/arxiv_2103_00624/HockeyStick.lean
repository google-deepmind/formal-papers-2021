module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.FourParamBeta
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Hockey-Stick Alignment Curves and Scaled Beta Parameter Laws

Analytic theory of the continuous hockey-stick curve and the discontinuous broken hockey-stick
curve governing alignment strength as a function of total correlation, together with the
scaled and translated Beta parameter distributions on `[0, 1]` used in the synthetic benchmark
experiments of Donniell E. Fishkind, Felix Parker, Hamilton Sawczuk, Lingyao Meng,
Eric Bridgeford, Avanti Athreya, Carey E. Priebe, and Vince Lyzinski, *The Phantom Alignment
Strength Conjecture: Practical use of graph matching alignment strength to indicate a meaningful
graph match* (`arXiv:2103.00624v2`).

1. **Hockey-stick and broken hockey-stick curves** (`Papers.«arxiv-2103.00624».hockeyStick`,
   `Papers.«arxiv-2103.00624».brokenHockeyStick`): piecewise-linear functions modeling the
   conjectured alignment strength of exact seeded graph matching and of the seeded graph matching
   algorithm SGM as functions of total correlation `ρT`. We establish the `max` normal form,
   agreement at `ρT = 0` on the phantom alignment strength `qHat`, `[0, 1]`-invariance,
   monotonicity characterizations, piecewise slopes `0` and `1` away from the threshold, global
   continuity of `hockeyStick`, the exact right-hand limit `qHatSGM` and jump `qHatSGM - qHat` at
   `qHatSGM` for `brokenHockeyStick`, and the necessary and sufficient condition `qHatSGM = qHat`
   for continuity of `brokenHockeyStick` on `[0, 1]` when `0 ≤ qHat ≤ qHatSGM < 1`.
2. **Scaled and translated Beta parameter laws** (`Papers.«arxiv-2103.00624».betaMaxDelta`,
   `Papers.«arxiv-2103.00624».scaledBetaLower`, `Papers.«arxiv-2103.00624».scaledBetaUpper`,
   `Papers.«arxiv-2103.00624».scaledBetaMeasure`,
   `Papers.«arxiv-2103.00624».scaledBetaUnitMeasure`): the family
   `δ · Beta(α, β) + μ' - δ α / (α + β)` with support length `δ`, exact mean `μ'`, exact
   variance `δ² α β / ((α + β)² (α + β + 1))`, support containment in `[0, 1]` if and only if
   `δ ≤ betaMaxDelta α β μ'`, measurably projected lift to `Measure unitInterval`, and concrete
   specializations to the five benchmark shape pairs `(1, 1)`, `(1/2, 1/2)`, `(2, 2)`, `(5, 1)`,
   and `(2, 5)`.

## Main declarations

* `Papers.«arxiv-2103.00624».hockeyStick`, `Papers.«arxiv-2103.00624».brokenHockeyStick`
* `Papers.«arxiv-2103.00624».hockeyStick_eq_max`,
  `Papers.«arxiv-2103.00624».brokenHockeyStick_self`
* `Papers.«arxiv-2103.00624».hockeyStick_zero_of_nonneg`,
  `Papers.«arxiv-2103.00624».brokenHockeyStick_zero_of_nonneg`,
  `Papers.«arxiv-2103.00624».brokenHockeyStick_zero_eq_hockeyStick_zero`
* `Papers.«arxiv-2103.00624».hockeyStick_mem_Icc`,
  `Papers.«arxiv-2103.00624».brokenHockeyStick_mem_Icc`
* `Papers.«arxiv-2103.00624».monotone_hockeyStick`,
  `Papers.«arxiv-2103.00624».monotone_brokenHockeyStick`,
  `Papers.«arxiv-2103.00624».brokenHockeyStick_le_hockeyStick`
* `Papers.«arxiv-2103.00624».hasDerivAt_hockeyStick_of_lt`,
  `Papers.«arxiv-2103.00624».hasDerivAt_hockeyStick_of_gt`,
  `Papers.«arxiv-2103.00624».hasDerivAt_brokenHockeyStick_of_lt`,
  `Papers.«arxiv-2103.00624».hasDerivAt_brokenHockeyStick_of_gt`
* `Papers.«arxiv-2103.00624».continuous_hockeyStick`,
  `Papers.«arxiv-2103.00624».not_continuousAt_brokenHockeyStick_of_lt`,
  `Papers.«arxiv-2103.00624».continuousOn_brokenHockeyStick_Icc_iff`
* `Papers.«arxiv-2103.00624».betaMaxDelta`, `Papers.«arxiv-2103.00624».scaledBetaLower`,
  `Papers.«arxiv-2103.00624».scaledBetaUpper`, `Papers.«arxiv-2103.00624».scaledBetaMeasure`,
  `Papers.«arxiv-2103.00624».scaledBetaUnitMeasure`
* `Papers.«arxiv-2103.00624».scaledBetaMeasure_eq_map_betaMeasure`,
  `Papers.«arxiv-2103.00624».scaledBetaUpper_sub_scaledBetaLower`,
  `Papers.«arxiv-2103.00624».Icc_scaledBeta_subset_unit_iff`,
  `Papers.«arxiv-2103.00624».support_scaledBetaMeasure`,
  `Papers.«arxiv-2103.00624».ae_mem_Icc_zero_one_scaledBetaMeasure`,
  `Papers.«arxiv-2103.00624».integral_id_scaledBetaMeasure`,
  `Papers.«arxiv-2103.00624».variance_id_scaledBetaMeasure`
* `Papers.«arxiv-2103.00624».isProbabilityMeasure_scaledBetaUnitMeasure`,
  `Papers.«arxiv-2103.00624».map_coe_scaledBetaUnitMeasure`,
  `Papers.«arxiv-2103.00624».integral_coe_scaledBetaUnitMeasure`,
  `Papers.«arxiv-2103.00624».integral_sub_sq_scaledBetaUnitMeasure`,
  `Papers.«arxiv-2103.00624».betaSkewness_two_two`,
  `Papers.«arxiv-2103.00624».scaledBetaMeasure_two_two_map_reflect`,
  `Papers.«arxiv-2103.00624».exists_five_scaledBetaUnitMeasure_same_moments`

## Source correspondence

`manuscript.tex`:
- Section 4 (`\label{sec:ASC}`), `\label{eqn:one}` and `\label{eqn:two}` (lines 672–716, 943–944):
  `Papers.«arxiv-2103.00624».hockeyStick`, `Papers.«arxiv-2103.00624».brokenHockeyStick`, shared
  phantom value `qHat` at `ρT = 0`, practitioner threshold detection above `qHat + ε`, piecewise
  slopes `0` and `1`, jump discontinuity when `qHat < qHatSGM`, and continuity equivalence
  `qHatSGM = qHat` on `[0, 1]`.
- Section 5.2 (`\label{sec:broken}`, lines 829–859, 946–955):
  `Papers.«arxiv-2103.00624».betaMaxDelta`, `Papers.«arxiv-2103.00624».scaledBetaMeasure`,
  `Papers.«arxiv-2103.00624».scaledBetaUnitMeasure`, support length `δ`, `[0, 1]` containment
  threshold, exact mean and variance, uniform/arcsine/skewness/symmetry structure
  (`Papers.«arxiv-2103.00624».betaSkewness_two_two`,
  `Papers.«arxiv-2103.00624».scaledBetaMeasure_two_two_map_reflect`), and instantiations on Beta
  parameter pairs A `(1, 1)`, B `(1/2, 1/2)`, C `(2, 2)`, D `(5, 1)`, and E `(2, 5)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

/-! ### Hockey-stick and broken hockey-stick curves -/

/-- Continuous hockey-stick function mapping total correlation `ρT` to `ρT` above the phantom
alignment strength threshold `qHat` and to `qHat` at or below `qHat`. -/
noncomputable def hockeyStick (qHat ρT : ℝ) : ℝ :=
  if ρT > qHat then ρT else qHat

/-- Definitional unfolding of `hockeyStick`. -/
theorem hockeyStick_def (qHat ρT : ℝ) :
    hockeyStick qHat ρT = if ρT > qHat then ρT else qHat := rfl

/-- Potentially discontinuous broken hockey-stick function mapping total correlation `ρT` to `ρT`
above the algorithmic threshold `qHatSGM` and to the phantom alignment strength `qHat` at or
below `qHatSGM`. -/
noncomputable def brokenHockeyStick (qHat qHatSGM ρT : ℝ) : ℝ :=
  if ρT > qHatSGM then ρT else qHat

/-- Definitional unfolding of `brokenHockeyStick`. -/
theorem brokenHockeyStick_def (qHat qHatSGM ρT : ℝ) :
    brokenHockeyStick qHat qHatSGM ρT = if ρT > qHatSGM then ρT else qHat := rfl

/-- Normal-form characterization of `hockeyStick qHat ρT` as `max ρT qHat`. -/
@[simp, grind =]
theorem hockeyStick_eq_max (qHat ρT : ℝ) : hockeyStick qHat ρT = max ρT qHat := by
  rw [hockeyStick_def]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (le_of_not_gt h)).symm

/-- When `qHatSGM = qHat`, `brokenHockeyStick` reduces to `hockeyStick`. -/
@[simp, grind =]
theorem brokenHockeyStick_self (qHat ρT : ℝ) :
    brokenHockeyStick qHat qHat ρT = hockeyStick qHat ρT := rfl

/-- On `(-∞, qHat]`, `hockeyStick qHat` takes the constant value `qHat`. -/
theorem hockeyStick_of_le {qHat ρT : ℝ} (h : ρT ≤ qHat) : hockeyStick qHat ρT = qHat := by
  rw [hockeyStick_eq_max, max_eq_right h]

/-- On `(qHat, ∞)`, `hockeyStick qHat` agrees with the identity. -/
theorem hockeyStick_of_gt {qHat ρT : ℝ} (h : qHat < ρT) : hockeyStick qHat ρT = ρT := by
  rw [hockeyStick_eq_max, max_eq_left h.le]

/-- On `(-∞, qHatSGM]`, `brokenHockeyStick qHat qHatSGM` takes the constant phantom value `qHat`. -/
theorem brokenHockeyStick_of_le {qHat qHatSGM ρT : ℝ} (h : ρT ≤ qHatSGM) :
    brokenHockeyStick qHat qHatSGM ρT = qHat := by
  rw [brokenHockeyStick_def, ite_eq_right_iff]
  exact fun hgt ↦ absurd hgt (not_lt_of_ge h)

/-- On `(qHatSGM, ∞)`, `brokenHockeyStick qHat qHatSGM` agrees with the identity. -/
theorem brokenHockeyStick_of_gt {qHat qHatSGM ρT : ℝ} (h : qHatSGM < ρT) :
    brokenHockeyStick qHat qHatSGM ρT = ρT := by
  rw [brokenHockeyStick_def, ite_eq_left_iff]
  exact fun hle ↦ absurd h hle

/-- At the threshold `ρT = qHatSGM`, `brokenHockeyStick qHat qHatSGM` evaluates to `qHat`. -/
theorem brokenHockeyStick_at_threshold (qHat qHatSGM : ℝ) :
    brokenHockeyStick qHat qHatSGM qHatSGM = qHat :=
  brokenHockeyStick_of_le le_rfl

/-- For `0 ≤ qHat`, the hockey-stick curve at `ρT = 0` equals the phantom value `qHat`. -/
theorem hockeyStick_zero_of_nonneg {qHat : ℝ} (hq : 0 ≤ qHat) : hockeyStick qHat 0 = qHat :=
  hockeyStick_of_le hq

/-- For `0 ≤ qHatSGM`, the broken hockey-stick curve at `ρT = 0` equals the phantom value `qHat`. -/
theorem brokenHockeyStick_zero_of_nonneg (qHat : ℝ) {qHatSGM : ℝ} (hq : 0 ≤ qHatSGM) :
    brokenHockeyStick qHat qHatSGM 0 = qHat :=
  brokenHockeyStick_of_le hq

/-- When `0 ≤ qHat` and `0 ≤ qHatSGM`, both curves share the same value `qHat` at `ρT = 0`. -/
theorem brokenHockeyStick_zero_eq_hockeyStick_zero {qHat qHatSGM : ℝ} (hq : 0 ≤ qHat)
    (hqSGM : 0 ≤ qHatSGM) :
    brokenHockeyStick qHat qHatSGM 0 = hockeyStick qHat 0 := by
  rw [brokenHockeyStick_zero_of_nonneg qHat hqSGM, hockeyStick_zero_of_nonneg hq]

/-- If `brokenHockeyStick qHat qHatSGM ρT` exceeds `qHat + ε` for `ε > 0`, then `ρT` lies
strictly above `qHatSGM` and the broken hockey-stick value equals `ρT`. -/
theorem brokenHockeyStick_eq_self_of_gt_add {qHat qHatSGM ε ρT : ℝ} (hε : 0 < ε)
    (hgt : qHat + ε < brokenHockeyStick qHat qHatSGM ρT) :
    qHatSGM < ρT ∧ brokenHockeyStick qHat qHatSGM ρT = ρT := by
  by_contra hnot
  have hle : ρT ≤ qHatSGM := le_of_not_gt fun h ↦ hnot ⟨h, brokenHockeyStick_of_gt h⟩
  rw [brokenHockeyStick_of_le hle] at hgt
  linarith

/-- Whenever `qHat ∈ [0, 1]` and `ρT ∈ [0, 1]`, `hockeyStick qHat ρT ∈ [0, 1]`. -/
theorem hockeyStick_mem_Icc {qHat ρT : ℝ} (hq : qHat ∈ Icc 0 1) (hρ : ρT ∈ Icc 0 1) :
    hockeyStick qHat ρT ∈ Icc 0 1 := by
  rw [hockeyStick_eq_max]
  exact ⟨le_max_of_le_right hq.1, max_le hρ.2 hq.2⟩

/-- Whenever `qHat ∈ [0, 1]` and `ρT ∈ [0, 1]`, `brokenHockeyStick qHat qHatSGM ρT ∈ [0, 1]`. -/
theorem brokenHockeyStick_mem_Icc {qHat : ℝ} (qHatSGM : ℝ) {ρT : ℝ} (hq : qHat ∈ Icc 0 1)
    (hρ : ρT ∈ Icc 0 1) : brokenHockeyStick qHat qHatSGM ρT ∈ Icc 0 1 := by
  rw [brokenHockeyStick_def]
  split_ifs
  · exact hρ
  · exact hq

/-- For every `qHat : ℝ`, `hockeyStick qHat` is monotone on `ℝ`. -/
theorem monotone_hockeyStick (qHat : ℝ) : Monotone (hockeyStick qHat) :=
  fun _ _ hxy ↦ by simp only [hockeyStick_eq_max]; exact max_le_max_right qHat hxy

/-- When `qHat ≤ qHatSGM`, `brokenHockeyStick qHat qHatSGM` is monotone on `ℝ`. -/
theorem monotone_brokenHockeyStick {qHat qHatSGM : ℝ} (hq : qHat ≤ qHatSGM) :
    Monotone (brokenHockeyStick qHat qHatSGM) := by
  intro x y hxy
  simp only [brokenHockeyStick_def]
  split_ifs with hx hy hy
  · exact hxy
  · exact absurd (hx.trans_le hxy) hy
  · exact hq.trans hy.le
  · exact le_rfl

/-- `brokenHockeyStick qHat qHatSGM` is monotone on `ℝ` if and only if `qHat ≤ qHatSGM`. -/
theorem monotone_brokenHockeyStick_iff {qHat qHatSGM : ℝ} :
    Monotone (brokenHockeyStick qHat qHatSGM) ↔ qHat ≤ qHatSGM := by
  refine ⟨fun hmono ↦ ?_, monotone_brokenHockeyStick⟩
  by_contra hlt
  push Not at hlt
  have hm : qHatSGM < (qHatSGM + qHat) / 2 := by linarith
  have hle := hmono hm.le
  rw [brokenHockeyStick_at_threshold, brokenHockeyStick_of_gt hm] at hle
  linarith

/-- For all `qHat, qHatSGM, ρT : ℝ`, `brokenHockeyStick qHat qHatSGM ρT` is bounded above by
`hockeyStick qHat ρT`. -/
theorem brokenHockeyStick_le_hockeyStick (qHat qHatSGM ρT : ℝ) :
    brokenHockeyStick qHat qHatSGM ρT ≤ hockeyStick qHat ρT := by
  rw [brokenHockeyStick_def, hockeyStick_eq_max]
  split_ifs
  · exact le_max_left ρT qHat
  · exact le_max_right ρT qHat

/-- Lowering the threshold from `qHatSGM₂` toward `qHatSGM₁ ≥ qHat` pointwise increases
`brokenHockeyStick`. -/
theorem brokenHockeyStick_le_brokenHockeyStick_of_le {qHat qHatSGM₁ qHatSGM₂ : ℝ}
    (hq : qHat ≤ qHatSGM₁) (hle : qHatSGM₁ ≤ qHatSGM₂) (ρT : ℝ) :
    brokenHockeyStick qHat qHatSGM₂ ρT ≤ brokenHockeyStick qHat qHatSGM₁ ρT := by
  simp only [brokenHockeyStick_def]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (hle.trans_lt h2) h1
  · exact hq.trans h1.le
  · exact le_rfl

/-- `brokenHockeyStick qHat qHatSGM` equals `hockeyStick qHat` everywhere if and only if
`qHatSGM = qHat`. -/
theorem brokenHockeyStick_eq_hockeyStick_iff {qHat qHatSGM : ℝ} :
    brokenHockeyStick qHat qHatSGM = hockeyStick qHat ↔ qHatSGM = qHat := by
  refine ⟨fun hfun ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy qHatSGM qHat with hlt | rfl | hgt
  · have hm1 : qHatSGM < (qHatSGM + qHat) / 2 := by linarith
    have hm2 : (qHatSGM + qHat) / 2 < qHat := by linarith
    have hev := congrFun hfun ((qHatSGM + qHat) / 2)
    rw [brokenHockeyStick_of_gt hm1, hockeyStick_of_le hm2.le] at hev
    linarith
  · rfl
  · have hev := congrFun hfun qHatSGM
    rw [brokenHockeyStick_at_threshold, hockeyStick_of_gt hgt] at hev
    exact hev.symm

/-- Below `qHat`, `hockeyStick qHat` is differentiable with derivative `0`. -/
theorem hasDerivAt_hockeyStick_of_lt {qHat ρT : ℝ} (h : ρT < qHat) :
    HasDerivAt (hockeyStick qHat) 0 ρT := by
  refine (hasDerivAt_const ρT qHat).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with x (hx : x < qHat)
  exact hockeyStick_of_le hx.le

/-- Above `qHat`, `hockeyStick qHat` is differentiable with derivative `1`. -/
theorem hasDerivAt_hockeyStick_of_gt {qHat ρT : ℝ} (h : qHat < ρT) :
    HasDerivAt (hockeyStick qHat) 1 ρT := by
  refine (hasDerivAt_id ρT).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with x (hx : qHat < x)
  exact hockeyStick_of_gt hx

/-- Below `qHatSGM`, `brokenHockeyStick qHat qHatSGM` is differentiable with derivative `0`. -/
theorem hasDerivAt_brokenHockeyStick_of_lt {qHat qHatSGM ρT : ℝ} (h : ρT < qHatSGM) :
    HasDerivAt (brokenHockeyStick qHat qHatSGM) 0 ρT := by
  refine (hasDerivAt_const ρT qHat).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with x (hx : x < qHatSGM)
  exact brokenHockeyStick_of_le hx.le

/-- Above `qHatSGM`, `brokenHockeyStick qHat qHatSGM` is differentiable with derivative `1`. -/
theorem hasDerivAt_brokenHockeyStick_of_gt {qHat qHatSGM ρT : ℝ} (h : qHatSGM < ρT) :
    HasDerivAt (brokenHockeyStick qHat qHatSGM) 1 ρT := by
  refine (hasDerivAt_id ρT).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with x (hx : qHatSGM < x)
  exact brokenHockeyStick_of_gt hx

/-- For every `qHat : ℝ`, `hockeyStick qHat` is continuous on `ℝ`. -/
theorem continuous_hockeyStick (qHat : ℝ) : Continuous (hockeyStick qHat) := by
  have heq : hockeyStick qHat = fun ρT ↦ max ρT qHat := funext (hockeyStick_eq_max qHat)
  rw [heq]
  fun_prop

/-- The right-hand limit of `brokenHockeyStick qHat qHatSGM` as `ρT → qHatSGM⁺` equals `qHatSGM`. -/
theorem tendsto_brokenHockeyStick_nhdsWithin_Ioi (qHat qHatSGM : ℝ) :
    Tendsto (brokenHockeyStick qHat qHatSGM) (nhdsWithin qHatSGM (Ioi qHatSGM)) (𝓝 qHatSGM) := by
  refine continuousWithinAt_id.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : qHatSGM < x)
  exact (brokenHockeyStick_of_gt hx).symm

/-- On `(-∞, qHatSGM]`, `brokenHockeyStick qHat qHatSGM` tends to `qHat` at `qHatSGM`. -/
theorem tendsto_brokenHockeyStick_nhdsWithin_Iic (qHat qHatSGM : ℝ) :
    Tendsto (brokenHockeyStick qHat qHatSGM) (nhdsWithin qHatSGM (Iic qHatSGM)) (𝓝 qHat) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ qHatSGM)
  exact (brokenHockeyStick_of_le hx).symm

/-- As `ρT → qHatSGM⁺`, the jump `brokenHockeyStick qHat qHatSGM ρT -
brokenHockeyStick qHat qHatSGM qHatSGM` converges to `qHatSGM - qHat`. -/
theorem tendsto_sub_brokenHockeyStick_nhdsWithin_Ioi (qHat qHatSGM : ℝ) :
    Tendsto (fun ρT ↦ brokenHockeyStick qHat qHatSGM ρT -
        brokenHockeyStick qHat qHatSGM qHatSGM)
      (nhdsWithin qHatSGM (Ioi qHatSGM)) (𝓝 (qHatSGM - qHat)) := by
  rw [brokenHockeyStick_at_threshold]
  exact (tendsto_brokenHockeyStick_nhdsWithin_Ioi qHat qHatSGM).sub tendsto_const_nhds

/-- `brokenHockeyStick qHat qHatSGM` is continuous at `qHatSGM` if and only if `qHatSGM = qHat`. -/
theorem continuousAt_brokenHockeyStick_iff (qHat qHatSGM : ℝ) :
    ContinuousAt (brokenHockeyStick qHat qHatSGM) qHatSGM ↔ qHatSGM = qHat := by
  refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Tendsto (brokenHockeyStick qHat qHatSGM)
        (nhdsWithin qHatSGM (Ioi qHatSGM))
        (𝓝 (brokenHockeyStick qHat qHatSGM qHatSGM)) := hc.continuousWithinAt
    rw [brokenHockeyStick_at_threshold] at hlim
    exact tendsto_nhds_unique (tendsto_brokenHockeyStick_nhdsWithin_Ioi qHat qHatSGM) hlim
  · rw [h, brokenHockeyStick_eq_hockeyStick_iff.mpr rfl]
    exact (continuous_hockeyStick qHat).continuousAt

/-- Whenever `qHat < qHatSGM`, `brokenHockeyStick qHat qHatSGM` is discontinuous at `qHatSGM`. -/
theorem not_continuousAt_brokenHockeyStick_of_lt {qHat qHatSGM : ℝ} (hq : qHat < qHatSGM) :
    ¬ ContinuousAt (brokenHockeyStick qHat qHatSGM) qHatSGM := by
  rw [continuousAt_brokenHockeyStick_iff]
  exact hq.ne'

/-- When `0 ≤ qHat ≤ qHatSGM < 1`, `brokenHockeyStick qHat qHatSGM` is continuous on `[0, 1]`
if and only if `qHatSGM = qHat`. -/
theorem continuousOn_brokenHockeyStick_Icc_iff {qHat qHatSGM : ℝ} (hq0 : 0 ≤ qHat)
    (hle : qHat ≤ qHatSGM) (hq1 : qHatSGM < 1) :
    ContinuousOn (brokenHockeyStick qHat qHatSGM) (Icc 0 1) ↔ qHatSGM = qHat := by
  refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
  · have hmem : qHatSGM ∈ Icc 0 1 := ⟨hq0.trans hle, hq1.le⟩
    have hIcc : Icc 0 1 ∈ nhdsWithin qHatSGM (Ioi qHatSGM) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hq1)] with x hx1 hx2
      exact ⟨(hq0.trans hle).trans hx1.le, hx2⟩
    have hlim : Tendsto (brokenHockeyStick qHat qHatSGM)
        (nhdsWithin qHatSGM (Ioi qHatSGM))
        (𝓝 (brokenHockeyStick qHat qHatSGM qHatSGM)) :=
      (hc qHatSGM hmem).mono_of_mem_nhdsWithin hIcc
    rw [brokenHockeyStick_at_threshold] at hlim
    exact tendsto_nhds_unique (tendsto_brokenHockeyStick_nhdsWithin_Ioi qHat qHatSGM) hlim
  · rw [h, brokenHockeyStick_eq_hockeyStick_iff.mpr rfl]
    exact (continuous_hockeyStick qHat).continuousOn

/-! ### Scaled and translated Beta parameter distributions -/

/-- Maximum admissible support length `δ_max = min (((α + β) / α) * μ', ((α + β) / β) * (1 - μ'))`
such that the scaled and translated `Beta(α, β)` law with mean `μ'` is supported in `[0, 1]`. -/
noncomputable def betaMaxDelta (α β μ' : ℝ) : ℝ :=
  min (((α + β) / α) * μ') (((α + β) / β) * (1 - μ'))

/-- Definitional unfolding of `betaMaxDelta`. -/
theorem betaMaxDelta_def (α β μ' : ℝ) :
    betaMaxDelta α β μ' = min (((α + β) / α) * μ') (((α + β) / β) * (1 - μ')) := rfl

/-- Lower support endpoint `μ' - δ * (α / (α + β))` of the scaled and translated `Beta(α, β)`
distribution. -/
noncomputable def scaledBetaLower (α β μ' δ : ℝ) : ℝ :=
  μ' - δ * (α / (α + β))

/-- Definitional unfolding of `scaledBetaLower`. -/
theorem scaledBetaLower_def (α β μ' δ : ℝ) :
    scaledBetaLower α β μ' δ = μ' - δ * (α / (α + β)) := rfl

/-- Upper support endpoint `μ' + δ * (β / (α + β))` of the scaled and translated `Beta(α, β)`
distribution. -/
noncomputable def scaledBetaUpper (α β μ' δ : ℝ) : ℝ :=
  μ' + δ * (β / (α + β))

/-- Definitional unfolding of `scaledBetaUpper`. -/
theorem scaledBetaUpper_def (α β μ' δ : ℝ) :
    scaledBetaUpper α β μ' δ = μ' + δ * (β / (α + β)) := rfl

/-- Scaled and translated Beta law `δ · Beta(α, β) + μ' - δ * (α / (α + β))` realized as
`fourParamBetaMeasure α β (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ)`. -/
noncomputable def scaledBetaMeasure (α β μ' δ : ℝ) : Measure ℝ :=
  fourParamBetaMeasure α β (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ)

/-- Definitional unfolding of `scaledBetaMeasure`. -/
theorem scaledBetaMeasure_def (α β μ' δ : ℝ) :
    scaledBetaMeasure α β μ' δ =
      fourParamBetaMeasure α β (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ) := rfl

/-- For `0 < α` and `0 < β`, the support span `scaledBetaUpper - scaledBetaLower` equals `δ`. -/
@[simp]
theorem scaledBetaUpper_sub_scaledBetaLower {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' δ : ℝ) :
    scaledBetaUpper α β μ' δ - scaledBetaLower α β μ' δ = δ := by
  have hsum : α + β ≠ 0 := (add_pos hα hβ).ne'
  rw [scaledBetaUpper_def, scaledBetaLower_def]
  field_simp
  ring

/-- For `0 < α`, `0 < β`, and `0 ≤ δ`, `scaledBetaLower α β μ' δ ≤ scaledBetaUpper α β μ' δ`. -/
theorem scaledBetaLower_le_scaledBetaUpper {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : scaledBetaLower α β μ' δ ≤ scaledBetaUpper α β μ' δ := by
  linarith [scaledBetaUpper_sub_scaledBetaLower hα hβ μ' δ]

/-- For `0 < α`, `0 < β`, and `0 < δ`, `scaledBetaLower α β μ' δ < scaledBetaUpper α β μ' δ`. -/
theorem scaledBetaLower_lt_scaledBetaUpper {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : scaledBetaLower α β μ' δ < scaledBetaUpper α β μ' δ := by
  linarith [scaledBetaUpper_sub_scaledBetaLower hα hβ μ' δ]

/-- Equivalence between `scaledBetaMeasure α β μ' δ` and the direct affine pushforward of
`betaMeasure α β` under `x ↦ δ * x + μ' - δ * (α / (α + β))`. -/
theorem scaledBetaMeasure_eq_map_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' δ : ℝ) :
    scaledBetaMeasure α β μ' δ =
      (betaMeasure α β).map (fun x ↦ δ * x + μ' - δ * (α / (α + β))) := by
  rw [scaledBetaMeasure_def, fourParamBetaMeasure_def,
    scaledBetaUpper_sub_scaledBetaLower hα hβ μ' δ, scaledBetaLower_def]
  congr 1
  ext x
  ring

/-- For `0 < α` and `0 < β`, `0 ≤ betaMaxDelta α β μ'` holds if and only if `μ' ∈ [0, 1]`. -/
theorem betaMaxDelta_nonneg_iff {α β μ' : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ betaMaxDelta α β μ' ↔ μ' ∈ Icc 0 1 := by
  have hc1 : 0 < (α + β) / α := div_pos (add_pos hα hβ) hα
  have hc2 : 0 < (α + β) / β := div_pos (add_pos hα hβ) hβ
  rw [betaMaxDelta_def, le_min_iff, mul_nonneg_iff_of_pos_left hc1,
    mul_nonneg_iff_of_pos_left hc2, sub_nonneg]
  rfl

/-- For `0 < α`, `0 < β`, and `μ' ∈ [0, 1]`, `betaMaxDelta α β μ'` is nonnegative. -/
theorem betaMaxDelta_nonneg {α β μ' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : μ' ∈ Icc 0 1) :
    0 ≤ betaMaxDelta α β μ' :=
  (betaMaxDelta_nonneg_iff hα hβ).mpr hμ

/-- For `0 < α` and `0 < β`, `0 < betaMaxDelta α β μ'` holds if and only if `μ' ∈ (0, 1)`. -/
theorem betaMaxDelta_pos_iff {α β μ' : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < betaMaxDelta α β μ' ↔ μ' ∈ Ioo 0 1 := by
  have hc1 : 0 < (α + β) / α := div_pos (add_pos hα hβ) hα
  have hc2 : 0 < (α + β) / β := div_pos (add_pos hα hβ) hβ
  rw [betaMaxDelta_def, lt_min_iff, mul_pos_iff_of_pos_left hc1,
    mul_pos_iff_of_pos_left hc2, sub_pos]
  rfl

/-- For `0 < α`, `0 < β`, and `μ' ∈ (0, 1)`, `betaMaxDelta α β μ'` is strictly positive. -/
theorem betaMaxDelta_pos {α β μ' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : μ' ∈ Ioo 0 1) :
    0 < betaMaxDelta α β μ' :=
  (betaMaxDelta_pos_iff hα hβ).mpr hμ

/-- For any equal positive shape parameters `(α, α)`, `betaMaxDelta α α μ'` simplifies to
`min (2 * μ') (2 * (1 - μ'))`. -/
theorem betaMaxDelta_self {α : ℝ} (hα : 0 < α) (μ' : ℝ) :
    betaMaxDelta α α μ' = min (2 * μ') (2 * (1 - μ')) := by
  have hne : α ≠ 0 := hα.ne'
  rw [betaMaxDelta_def, show (α + α) / α = 2 by field_simp; ring]

/-- For `0 < α`, `0 < β`, and `0 ≤ δ`, the interval `[scaledBetaLower, scaledBetaUpper]` is
contained in `[0, 1]` if and only if `δ ≤ betaMaxDelta α β μ'`. -/
theorem Icc_scaledBeta_subset_unit_iff {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    Icc (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ) ⊆ Icc 0 1 ↔
      δ ≤ betaMaxDelta α β μ' := by
  have hsum : 0 < α + β := add_pos hα hβ
  have hab : scaledBetaLower α β μ' δ ≤ scaledBetaUpper α β μ' δ :=
    scaledBetaLower_le_scaledBetaUpper hα hβ μ' hδ
  rw [Icc_subset_Icc_iff hab, scaledBetaLower_def, scaledBetaUpper_def, betaMaxDelta_def,
    le_min_iff, sub_nonneg, ← le_sub_iff_add_le', mul_div_assoc', div_le_iff₀ hsum,
    mul_div_assoc', div_le_iff₀ hsum, div_mul_eq_mul_div, le_div_iff₀ hα,
    div_mul_eq_mul_div, le_div_iff₀ hβ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For `0 < α` and `0 < β`, `scaledBetaMeasure α β μ' δ` is a probability measure. -/
theorem isProbabilityMeasure_scaledBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' δ : ℝ) :
    IsProbabilityMeasure (scaledBetaMeasure α β μ' δ) :=
  isProbabilityMeasure_fourParamBetaMeasure hα hβ _ _

/-- For `0 < α`, `0 < β`, and `0 < δ`, the topological support of `scaledBetaMeasure α β μ' δ`
is `[scaledBetaLower α β μ' δ, scaledBetaUpper α β μ' δ]`. -/
@[simp]
theorem support_scaledBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    (scaledBetaMeasure α β μ' δ).support =
      Icc (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ) := by
  rw [scaledBetaMeasure_def]
  exact support_fourParamBetaMeasure hα hβ (scaledBetaLower_lt_scaledBetaUpper hα hβ μ' hδ)

/-- When `0 < α`, `0 < β`, `0 ≤ δ`, and `δ ≤ betaMaxDelta α β μ'`, `scaledBetaMeasure α β μ' δ`
is supported almost everywhere in `[0, 1]`. -/
theorem ae_mem_Icc_zero_one_scaledBetaMeasure {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ betaMaxDelta α β μ') :
    ∀ᵐ x ∂scaledBetaMeasure α β μ' δ, x ∈ Icc 0 1 := by
  have hab : scaledBetaLower α β μ' δ ≤ scaledBetaUpper α β μ' δ :=
    scaledBetaLower_le_scaledBetaUpper hα hβ μ' hδ0
  have hsub : Icc (scaledBetaLower α β μ' δ) (scaledBetaUpper α β μ' δ) ⊆ Icc 0 1 :=
    (Icc_scaledBeta_subset_unit_iff hα hβ hδ0).mpr hδ
  rw [scaledBetaMeasure_def]
  filter_upwards [ae_mem_Icc_fourParamBetaMeasure hab] with x hx
  exact hsub hx

/-- Exact mean `μ'` of `scaledBetaMeasure α β μ' δ` for `0 < α` and `0 < β`. -/
@[simp]
theorem integral_id_scaledBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' δ : ℝ) :
    ∫ x, x ∂scaledBetaMeasure α β μ' δ = μ' := by
  rw [scaledBetaMeasure_def, integral_id_fourParamBetaMeasure hα hβ,
    scaledBetaUpper_sub_scaledBetaLower hα hβ μ' δ, scaledBetaLower_def]
  ring

/-- Exact variance `δ ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1)))` of
`scaledBetaMeasure α β μ' δ` for `0 < α` and `0 < β`. -/
@[simp]
theorem variance_id_scaledBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' δ : ℝ) :
    variance id (scaledBetaMeasure α β μ' δ) =
      δ ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) := by
  rw [scaledBetaMeasure_def, variance_id_fourParamBetaMeasure hα hβ,
    scaledBetaUpper_sub_scaledBetaLower hα hβ μ' δ]

/-- For `0 < α`, `0 < β`, and `0 < δ`, the standardized third central moment (skewness) of
`scaledBetaMeasure α β μ' δ` equals `betaSkewness α β`. -/
theorem skewness_scaledBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    centralMoment id 3 (scaledBetaMeasure α β μ' δ) /
        (√(variance id (scaledBetaMeasure α β μ' δ))) ^ 3 = betaSkewness α β := by
  rw [scaledBetaMeasure_def]
  exact centralMoment_three_div_sqrt_variance_cube_fourParamBetaMeasure hα hβ
    (scaledBetaLower_lt_scaledBetaUpper hα hβ μ' hδ)

/-! ### Lift to `Measure unitInterval` -/

/-- Lift of `scaledBetaMeasure α β μ' δ` to a Borel measure on `unitInterval` via projection
`Set.projIcc 0 1 zero_le_one`. -/
noncomputable def scaledBetaUnitMeasure (α β μ' δ : ℝ) : Measure unitInterval :=
  (scaledBetaMeasure α β μ' δ).map (projIcc 0 1 zero_le_one)

/-- Definitional unfolding of `scaledBetaUnitMeasure`. -/
theorem scaledBetaUnitMeasure_def (α β μ' δ : ℝ) :
    scaledBetaUnitMeasure α β μ' δ =
      (scaledBetaMeasure α β μ' δ).map (projIcc 0 1 zero_le_one) := rfl

/-- For `0 < α` and `0 < β`, `scaledBetaUnitMeasure α β μ' δ` is a probability measure on
`unitInterval`. -/
theorem isProbabilityMeasure_scaledBetaUnitMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ' δ : ℝ) : IsProbabilityMeasure (scaledBetaUnitMeasure α β μ' δ) :=
  (Measure.isProbabilityMeasure_map_iff continuous_projIcc.measurable.aemeasurable).mpr
    (isProbabilityMeasure_scaledBetaMeasure hα hβ μ' δ)

/-- When `0 < α`, `0 < β`, `0 ≤ δ`, and `δ ≤ betaMaxDelta α β μ'`, pushing
`scaledBetaUnitMeasure α β μ' δ` back to `ℝ` via `Subtype.val` recovers
`scaledBetaMeasure α β μ' δ`. -/
theorem map_coe_scaledBetaUnitMeasure {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ betaMaxDelta α β μ') :
    (scaledBetaUnitMeasure α β μ' δ).map Subtype.val = scaledBetaMeasure α β μ' δ := by
  rw [scaledBetaUnitMeasure_def,
    Measure.map_map measurable_subtype_coe continuous_projIcc.measurable]
  have hae : (Subtype.val ∘ projIcc (0 : ℝ) 1 zero_le_one) =ᵐ[scaledBetaMeasure α β μ' δ] id := by
    filter_upwards [ae_mem_Icc_zero_one_scaledBetaMeasure hα hβ hδ0 hδ] with x hx
    simp only [Function.comp_apply, id_eq]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Exact mean `μ'` of `scaledBetaUnitMeasure α β μ' δ` when `0 ≤ δ ≤ betaMaxDelta α β μ'`. -/
theorem integral_coe_scaledBetaUnitMeasure {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ betaMaxDelta α β μ') :
    ∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure α β μ' δ = μ' := by
  have hid := integral_map (μ := scaledBetaUnitMeasure α β μ' δ)
    measurable_subtype_coe.aemeasurable aestronglyMeasurable_id
  simp only [id_eq] at hid
  rw [← hid, map_coe_scaledBetaUnitMeasure hα hβ hδ0 hδ,
    integral_id_scaledBetaMeasure hα hβ μ' δ]

/-- Exact second central moment `δ ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1)))` of
`scaledBetaUnitMeasure α β μ' δ` when `0 ≤ δ ≤ betaMaxDelta α β μ'`. -/
theorem integral_sub_sq_scaledBetaUnitMeasure {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ betaMaxDelta α β μ') :
    ∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure α β μ' δ =
      δ ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) := by
  have hcont : Continuous (fun y : ℝ ↦ (y - μ') ^ 2) := by fun_prop
  have h1 : ∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure α β μ' δ =
      ∫ y : ℝ, (y - μ') ^ 2 ∂scaledBetaMeasure α β μ' δ := by
    rw [← map_coe_scaledBetaUnitMeasure hα hβ hδ0 hδ,
      integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable]
  rw [h1, ← variance_id_scaledBetaMeasure hα hβ μ' δ, variance_eq_integral aemeasurable_id]
  simp only [id_eq, integral_id_scaledBetaMeasure hα hβ μ' δ]

/-- Exact variance of `Subtype.val` under `scaledBetaUnitMeasure α β μ' δ` when
`0 ≤ δ ≤ betaMaxDelta α β μ'`. -/
theorem variance_coe_scaledBetaUnitMeasure {α β μ' δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ betaMaxDelta α β μ') :
    variance Subtype.val (scaledBetaUnitMeasure α β μ' δ) =
      δ ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) := by
  rw [← variance_id_map measurable_subtype_coe.aemeasurable,
    map_coe_scaledBetaUnitMeasure hα hβ hδ0 hδ, variance_id_scaledBetaMeasure hα hβ μ' δ]

/-! ### Benchmark Beta parameter pairs A, B, C, D, and E -/

/-- Pair A `(α, β) = (1, 1)` with `0 < δ` yields the uniform distribution on
`(μ' - δ / 2, μ' + δ / 2]`. -/
theorem scaledBetaMeasure_one_one_eq_uniformMeasure (μ' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    scaledBetaMeasure 1 1 μ' δ =
      TauCeti.Probability.uniformMeasure (μ' - δ / 2) (μ' + δ / 2) := by
  have hab : μ' - δ / 2 < μ' + δ / 2 := by linarith
  have hlo : scaledBetaLower 1 1 μ' δ = μ' - δ / 2 := by rw [scaledBetaLower_def]; ring
  have hhi : scaledBetaUpper 1 1 μ' δ = μ' + δ / 2 := by rw [scaledBetaUpper_def]; ring
  rw [scaledBetaMeasure_def, fourParamBetaMeasure_def, hlo, hhi,
    TauCeti.Probability.betaMeasure_one_one, TauCeti.Probability.map_uniformMeasure_affine hab]

/-- Pair B `(α, β) = (1/2, 1/2)` is the affine pushforward of the bimodal arcsine distribution
under `x ↦ δ * x + μ' - δ / 2`. -/
theorem scaledBetaMeasure_half_half_eq_map_arcsineMeasure (μ' δ : ℝ) :
    scaledBetaMeasure (1 / 2) (1 / 2) μ' δ =
      TauCeti.Probability.arcsineMeasure.map (fun x ↦ δ * x + μ' - δ / 2) := by
  rw [scaledBetaMeasure_eq_map_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  congr 1
  ext x
  ring

/-- Pair D `(α, β) = (5, 1)` has strictly negative skewness. -/
theorem betaSkewness_five_one_neg : betaSkewness 5 1 < 0 := by
  rw [betaSkewness_def]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by positivity)

/-- Pair E `(α, β) = (2, 5)` has strictly positive skewness, opposite in sign to Pair D `(5, 1)`. -/
theorem betaSkewness_two_five_pos : 0 < betaSkewness 2 5 := by
  rw [betaSkewness_def]
  positivity

/-- Pair C `(α, β) = (2, 2)` is symmetric with zero skewness. -/
theorem betaSkewness_two_two : betaSkewness 2 2 = 0 :=
  betaSkewness_self 2

private lemma betaMeasure_self_map_one_sub (a : ℝ) :
    (betaMeasure a a).map (fun x ↦ 1 - x) = betaMeasure a a := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hpdf : ∀ x : ℝ, betaPDF a a (1 - x) = betaPDF a a x := by
    intro x
    have h : (0 < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < 1) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [betaPDF_eq, h, sub_sub_cancel]
    split_ifs
    · congr 1
      ring
    · rfl
  ext s hs
  have hpre : MeasurableSet ((fun x : ℝ ↦ 1 - x) ⁻¹' s) := hs.preimage hm
  rw [Measure.map_apply hm hs, betaMeasure, withDensity_apply _ hpre, withDensity_apply _ hs,
    ← lintegral_indicator hpre, ← lintegral_indicator hs]
  have hv : (volume : Measure ℝ) = (volume : Measure ℝ).map (fun t ↦ 1 - t) :=
    (Measure.map_sub_left_eq_self (volume : Measure ℝ) 1).symm
  have hind : Measurable (s.indicator (fun x : ℝ ↦ betaPDF a a x)) :=
    ((measurable_betaPDFReal a a).ennreal_ofReal).indicator hs
  calc
    ∫⁻ x : ℝ, ((fun t ↦ 1 - t) ⁻¹' s).indicator (fun t ↦ betaPDF a a t) x ∂volume
      = ∫⁻ x : ℝ, s.indicator (fun t ↦ betaPDF a a t) (1 - x) ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : 1 - x ∈ s
        · simp [Set.indicator, hx, hpdf x]
        · simp [Set.indicator, hx]
    _ = ∫⁻ x : ℝ, s.indicator (fun t ↦ betaPDF a a t) x
          ∂((volume : Measure ℝ).map (fun t ↦ 1 - t)) :=
        (lintegral_map hind hm).symm
    _ = ∫⁻ x : ℝ, s.indicator (fun t ↦ betaPDF a a t) x ∂volume := by
        rw [← hv]

/-- Pair C `(α, β) = (2, 2)` is symmetric around its mean `μ'`: reflecting `x ↦ 2 * μ' - x`
preserves `scaledBetaMeasure 2 2 μ' δ`. -/
theorem scaledBetaMeasure_two_two_map_reflect (μ' δ : ℝ) :
    (scaledBetaMeasure 2 2 μ' δ).map (fun x ↦ 2 * μ' - x) = scaledBetaMeasure 2 2 μ' δ := by
  rw [scaledBetaMeasure_eq_map_betaMeasure two_pos two_pos,
    Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    (betaMeasure 2 2).map ((fun x : ℝ ↦ 2 * μ' - x) ∘
        fun x ↦ δ * x + μ' - δ * (2 / (2 + 2)))
      = ((betaMeasure 2 2).map (fun x : ℝ ↦ 1 - x)).map
          (fun x ↦ δ * x + μ' - δ * (2 / (2 + 2))) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        ext x
        simp only [Function.comp_apply]
        ring
    _ = (betaMeasure 2 2).map (fun x ↦ δ * x + μ' - δ * (2 / (2 + 2))) := by
        rw [betaMeasure_self_map_one_sub]

/-- Maximum admissible support span for Pair A `(1, 1)`. -/
@[simp]
theorem betaMaxDelta_one_one (μ' : ℝ) : betaMaxDelta 1 1 μ' = min (2 * μ') (2 * (1 - μ')) :=
  betaMaxDelta_self one_pos μ'

/-- Maximum admissible support span for Pair B `(1/2, 1/2)`. -/
theorem betaMaxDelta_half_half (μ' : ℝ) :
    betaMaxDelta (1 / 2) (1 / 2) μ' = min (2 * μ') (2 * (1 - μ')) :=
  betaMaxDelta_self (by norm_num) μ'

/-- Maximum admissible support span for Pair C `(2, 2)`. -/
@[simp]
theorem betaMaxDelta_two_two (μ' : ℝ) : betaMaxDelta 2 2 μ' = min (2 * μ') (2 * (1 - μ')) :=
  betaMaxDelta_self two_pos μ'

/-- Maximum admissible support span for Pair D `(5, 1)`. -/
@[simp]
theorem betaMaxDelta_five_one (μ' : ℝ) :
    betaMaxDelta 5 1 μ' = min ((6 / 5) * μ') (6 * (1 - μ')) := by
  rw [betaMaxDelta_def]
  norm_num

/-- Maximum admissible support span for Pair E `(2, 5)`. -/
@[simp]
theorem betaMaxDelta_two_five (μ' : ℝ) :
    betaMaxDelta 2 5 μ' = min ((7 / 2) * μ') ((7 / 5) * (1 - μ')) := by
  rw [betaMaxDelta_def]
  norm_num

/-- Pair A `(1, 1)` unit-interval law: probability measure, mean `μ'`, and second central moment
`δ ^ 2 / 12` whenever `0 ≤ δ ≤ betaMaxDelta 1 1 μ'`. -/
theorem scaledBetaUnitMeasure_one_one_moments {μ' δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ betaMaxDelta 1 1 μ') :
    IsProbabilityMeasure (scaledBetaUnitMeasure 1 1 μ' δ) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 1 1 μ' δ) = μ' ∧
      (∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure 1 1 μ' δ) = δ ^ 2 / 12 := by
  refine ⟨isProbabilityMeasure_scaledBetaUnitMeasure one_pos one_pos μ' δ,
    integral_coe_scaledBetaUnitMeasure one_pos one_pos hδ0 hδ, ?_⟩
  rw [integral_sub_sq_scaledBetaUnitMeasure one_pos one_pos hδ0 hδ]
  ring

/-- Pair B `(1/2, 1/2)` unit-interval law: probability measure, mean `μ'`, and second central
moment `δ ^ 2 / 8` whenever `0 ≤ δ ≤ betaMaxDelta (1 / 2) (1 / 2) μ'`. -/
theorem scaledBetaUnitMeasure_half_half_moments {μ' δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ betaMaxDelta (1 / 2) (1 / 2) μ') :
    IsProbabilityMeasure (scaledBetaUnitMeasure (1 / 2) (1 / 2) μ' δ) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure (1 / 2) (1 / 2) μ' δ) = μ' ∧
      (∫ x : unitInterval, ((x : ℝ) - μ') ^ 2
        ∂scaledBetaUnitMeasure (1 / 2) (1 / 2) μ' δ) = δ ^ 2 / 8 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨isProbabilityMeasure_scaledBetaUnitMeasure h12 h12 μ' δ,
    integral_coe_scaledBetaUnitMeasure h12 h12 hδ0 hδ, ?_⟩
  rw [integral_sub_sq_scaledBetaUnitMeasure h12 h12 hδ0 hδ]
  ring

/-- Pair C `(2, 2)` unit-interval law: probability measure, mean `μ'`, and second central moment
`δ ^ 2 / 20` whenever `0 ≤ δ ≤ betaMaxDelta 2 2 μ'`. -/
theorem scaledBetaUnitMeasure_two_two_moments {μ' δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ betaMaxDelta 2 2 μ') :
    IsProbabilityMeasure (scaledBetaUnitMeasure 2 2 μ' δ) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 2 2 μ' δ) = μ' ∧
      (∫ x : unitInterval, ((x : ℝ) - μ') ^ 2 ∂scaledBetaUnitMeasure 2 2 μ' δ) = δ ^ 2 / 20 := by
  refine ⟨isProbabilityMeasure_scaledBetaUnitMeasure two_pos two_pos μ' δ,
    integral_coe_scaledBetaUnitMeasure two_pos two_pos hδ0 hδ, ?_⟩
  rw [integral_sub_sq_scaledBetaUnitMeasure two_pos two_pos hδ0 hδ]
  ring

/-- Pair D `(5, 1)` unit-interval law: probability measure, mean `μ'`, and second central moment
`5 * δ ^ 2 / 252` whenever `0 ≤ δ ≤ betaMaxDelta 5 1 μ'`. -/
theorem scaledBetaUnitMeasure_five_one_moments {μ' δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ betaMaxDelta 5 1 μ') :
    IsProbabilityMeasure (scaledBetaUnitMeasure 5 1 μ' δ) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 5 1 μ' δ) = μ' ∧
      (∫ x : unitInterval, ((x : ℝ) - μ') ^ 2
        ∂scaledBetaUnitMeasure 5 1 μ' δ) = 5 * δ ^ 2 / 252 := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  refine ⟨isProbabilityMeasure_scaledBetaUnitMeasure h5 one_pos μ' δ,
    integral_coe_scaledBetaUnitMeasure h5 one_pos hδ0 hδ, ?_⟩
  rw [integral_sub_sq_scaledBetaUnitMeasure h5 one_pos hδ0 hδ]
  ring

/-- Pair E `(2, 5)` unit-interval law: probability measure, mean `μ'`, and second central moment
`5 * δ ^ 2 / 196` whenever `0 ≤ δ ≤ betaMaxDelta 2 5 μ'`. -/
theorem scaledBetaUnitMeasure_two_five_moments {μ' δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ betaMaxDelta 2 5 μ') :
    IsProbabilityMeasure (scaledBetaUnitMeasure 2 5 μ' δ) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 2 5 μ' δ) = μ' ∧
      (∫ x : unitInterval, ((x : ℝ) - μ') ^ 2
        ∂scaledBetaUnitMeasure 2 5 μ' δ) = 5 * δ ^ 2 / 196 := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  refine ⟨isProbabilityMeasure_scaledBetaUnitMeasure two_pos h5 μ' δ,
    integral_coe_scaledBetaUnitMeasure two_pos h5 hδ0 hδ, ?_⟩
  rw [integral_sub_sq_scaledBetaUnitMeasure two_pos h5 hδ0 hδ]
  ring

/-- Simultaneous moment-matching across all five benchmark Beta pairs A `(1, 1)`, B `(1/2, 1/2)`,
C `(2, 2)`, D `(5, 1)`, and E `(2, 5)` at `μ' = 1 / 2`: for every target variance
`v ∈ (0, 1 / 140]`, there exist strictly positive admissible spans `δA, δB, δC, δD, δE` such that
all five unit-interval probability laws have mean `1 / 2` and second central moment `v`. -/
theorem exists_five_scaledBetaUnitMeasure_same_moments {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ 1 / 140) :
    ∃ δA δB δC δD δE : ℝ,
      0 < δA ∧ δA ≤ betaMaxDelta 1 1 (1 / 2) ∧
      0 < δB ∧ δB ≤ betaMaxDelta (1 / 2) (1 / 2) (1 / 2) ∧
      0 < δC ∧ δC ≤ betaMaxDelta 2 2 (1 / 2) ∧
      0 < δD ∧ δD ≤ betaMaxDelta 5 1 (1 / 2) ∧
      0 < δE ∧ δE ≤ betaMaxDelta 2 5 (1 / 2) ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 1 1 (1 / 2) δA) = 1 / 2 ∧
      (∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2 ∂scaledBetaUnitMeasure 1 1 (1 / 2) δA) = v ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure (1 / 2) (1 / 2) (1 / 2) δB) = 1 / 2 ∧
      (∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2
        ∂scaledBetaUnitMeasure (1 / 2) (1 / 2) (1 / 2) δB) = v ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 2 2 (1 / 2) δC) = 1 / 2 ∧
      (∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2 ∂scaledBetaUnitMeasure 2 2 (1 / 2) δC) = v ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 5 1 (1 / 2) δD) = 1 / 2 ∧
      (∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2 ∂scaledBetaUnitMeasure 5 1 (1 / 2) δD) = v ∧
      (∫ x : unitInterval, (x : ℝ) ∂scaledBetaUnitMeasure 2 5 (1 / 2) δE) = 1 / 2 ∧
      (∫ x : unitInterval, ((x : ℝ) - 1 / 2) ^ 2 ∂scaledBetaUnitMeasure 2 5 (1 / 2) δE) = v := by
  refine ⟨√(12 * v), √(8 * v), √(20 * v), √(252 * v / 5), √(196 * v / 5), ?_⟩
  have hbA : √(12 * v) ≤ betaMaxDelta 1 1 (1 / 2) := by
    rw [betaMaxDelta_one_one, show min (2 * (1 / 2 : ℝ)) (2 * (1 - 1 / 2)) = 1 by norm_num]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hbB : √(8 * v) ≤ betaMaxDelta (1 / 2) (1 / 2) (1 / 2) := by
    rw [betaMaxDelta_half_half, show min (2 * (1 / 2 : ℝ)) (2 * (1 - 1 / 2)) = 1 by norm_num]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hbC : √(20 * v) ≤ betaMaxDelta 2 2 (1 / 2) := by
    rw [betaMaxDelta_two_two, show min (2 * (1 / 2 : ℝ)) (2 * (1 - 1 / 2)) = 1 by norm_num]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hbD : √(252 * v / 5) ≤ betaMaxDelta 5 1 (1 / 2) := by
    rw [betaMaxDelta_five_one, show min ((6 / 5 : ℝ) * (1 / 2)) (6 * (1 - 1 / 2)) = 3 / 5 by
      norm_num, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hbE : √(196 * v / 5) ≤ betaMaxDelta 2 5 (1 / 2) := by
    rw [betaMaxDelta_two_five, show min ((7 / 2 : ℝ) * (1 / 2)) ((7 / 5) * (1 - 1 / 2)) = 7 / 10 by
      norm_num, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hA := scaledBetaUnitMeasure_one_one_moments (Real.sqrt_nonneg _) hbA
  have hB := scaledBetaUnitMeasure_half_half_moments (Real.sqrt_nonneg _) hbB
  have hC := scaledBetaUnitMeasure_two_two_moments (Real.sqrt_nonneg _) hbC
  have hD := scaledBetaUnitMeasure_five_one_moments (Real.sqrt_nonneg _) hbD
  have hE := scaledBetaUnitMeasure_two_five_moments (Real.sqrt_nonneg _) hbE
  refine ⟨by positivity, hbA, by positivity, hbB, by positivity, hbC, by positivity, hbD,
    by positivity, hbE, hA.2.1, ?_, hB.2.1, ?_, hC.2.1, ?_, hD.2.1, ?_, hE.2.1, ?_⟩
  · rw [hA.2.2, Real.sq_sqrt (by positivity)]; ring
  · rw [hB.2.2, Real.sq_sqrt (by positivity)]; ring
  · rw [hC.2.2, Real.sq_sqrt (by positivity)]; ring
  · rw [hD.2.2, Real.sq_sqrt (by positivity)]; ring
  · rw [hE.2.2, Real.sq_sqrt (by positivity)]; ring

end Papers.arxiv_2103_00624
