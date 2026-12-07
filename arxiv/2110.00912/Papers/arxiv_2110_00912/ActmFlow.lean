module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ACTM Triangular Fundamental Diagram and Component Flow Laws

Formalization of the asymmetric cell transmission model (ACTM) local traffic-flow primitives under
standard Lean axioms: the piecewise-linear triangular fundamental diagram, segment demand and
supply laws with and without ramps, on-ramp merge and off-ramp diverge split-ratio relations,
Godunov interface flows, discrete-time cell conservation laws, and the analytical absolute-value
representation of binary minima.

## Main declarations

- **Triangular fundamental diagram**:
  `triangularFlux`, `triangularFlux_def`, `triangularFlux_of_le`, `triangularFlux_of_gt`,
  `triangularFlux_of_ge`, `triangularFlux_eq_min`, `continuous_triangularFlux`,
  `triangularFlux_nonneg`, `triangularFlux_le_peak`.
- **Component flow, merge/diverge, and conservation laws**:
  `offRampSupply`, `offRampFlow_eq_iff`, `mainlinePlusOffRampFlow_eq`, `mainlineDemandNoRamp`,
  `mainlineDemandOffRamp`, `div_sub_one_mul_peak_gt`, `mainlineDemandOffRamp_eq_unclamped`,
  `onRampMergeFlow`, `onRampMergeFlow_eq_min_supply`, `mainlineSupplyNoRamp`,
  `mainlineSupplyOnRamp`, `onRampInflow`, `offRampOutflow`, `cellInterfaceFlow`,
  `ctmConservationStep`, `ctmConservationStep_noRamp`, `ctmConservationStep_onRamp`,
  `ctmConservationStep_offRamp`, `ctmConservationStep_offRamp_of_eq`.
- **Analytical binary minimum identity**:
  `min_eq_half_add_sub_abs`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Section `\ref{sec:nonlinearmodel}`:
  - Triangular fundamental diagram `\eqref{eq:triangular_model}` (Fig. `\ref{fig:Fund_diag}`):
    `triangularFlux`, `triangularFlux_of_ge`, `triangularFlux_eq_min`,
    `continuous_triangularFlux`, `triangularFlux_nonneg`, `triangularFlux_le_peak`.
  - Demand functions `\eqref{eq:demand functions}`, off-ramp supply `(3)`, and split-ratio
    relation `\eqref{eq:off-ramp relation}`: `offRampSupply`, `offRampFlow_eq_iff`,
    `mainlinePlusOffRampFlow_eq`, `mainlineDemandNoRamp`, `mainlineDemandOffRamp`,
    `div_sub_one_mul_peak_gt`, `mainlineDemandOffRamp_eq_unclamped`.
  - Supply functions `\eqref{eq:supply functions}` and on-ramp merge flow
    `\eqref{eq:on-ramp flow}`: `onRampMergeFlow`, `onRampMergeFlow_eq_min_supply`,
    `mainlineSupplyNoRamp`, `mainlineSupplyOnRamp`, `onRampInflow`, `offRampOutflow`.
  - Interface flows `\eqref{eq:CTM_flow_characteristics}` and conservation step
    `\eqref{eq:CTM_flow_conservation}`: `cellInterfaceFlow`, `ctmConservationStep`,
    `ctmConservationStep_noRamp`, `ctmConservationStep_onRamp`, `ctmConservationStep_offRamp`,
    `ctmConservationStep_offRamp_of_eq`.
- Appendix `\ref{apdx:state_space_parameters}`, analytical minimum `\eqref{eq:min_analytical}`:
  `min_eq_half_add_sub_abs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00912

/-! ### 1. Triangular Fundamental Diagram -/

/-- Triangular fundamental diagram mapping traffic density `ρ` to traffic flux, with free-flow
speed `vf`, congestion wave speed `wc`, critical density `rhoc`, and jam density `rhom`. -/
noncomputable def triangularFlux (vf wc rhoc rhom ρ : ℝ) : ℝ :=
  if ρ ≤ rhoc then vf * ρ else wc * (rhom - ρ)

theorem triangularFlux_def (vf wc rhoc rhom ρ : ℝ) :
    triangularFlux vf wc rhoc rhom ρ = if ρ ≤ rhoc then vf * ρ else wc * (rhom - ρ) := rfl

@[simp, grind =]
theorem triangularFlux_of_le {vf wc rhoc rhom ρ : ℝ} (h : ρ ≤ rhoc) :
    triangularFlux vf wc rhoc rhom ρ = vf * ρ := by
  rw [triangularFlux_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp, grind =]
theorem triangularFlux_of_gt {vf wc rhoc rhom ρ : ℝ} (h : rhoc < ρ) :
    triangularFlux vf wc rhoc rhom ρ = wc * (rhom - ρ) := by
  rw [triangularFlux_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)

/-- Under fundamental-diagram continuity `vf * rhoc = wc * (rhom - rhoc)` at the critical density,
`triangularFlux` agrees with the congested branch `wc * (rhom - ρ)` for all `rhoc ≤ ρ`. -/
theorem triangularFlux_of_ge {vf wc rhoc rhom ρ : ℝ}
    (hfd : vf * rhoc = wc * (rhom - rhoc)) (h : rhoc ≤ ρ) :
    triangularFlux vf wc rhoc rhom ρ = wc * (rhom - ρ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [triangularFlux_of_le le_rfl, hfd]
  · exact triangularFlux_of_gt hlt

/-- For nonnegative speeds `0 ≤ vf`, `0 ≤ wc` satisfying fundamental-diagram continuity
`vf * rhoc = wc * (rhom - rhoc)`, the piecewise triangular flux equals the concave minimum
`min (vf * ρ) (wc * (rhom - ρ))` for every real density `ρ`. -/
theorem triangularFlux_eq_min {vf wc rhoc rhom : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 ≤ wc) (hfd : vf * rhoc = wc * (rhom - rhoc)) (ρ : ℝ) :
    triangularFlux vf wc rhoc rhom ρ = min (vf * ρ) (wc * (rhom - ρ)) := by
  by_cases h : ρ ≤ rhoc
  · rw [triangularFlux_of_le h, eq_comm, min_eq_left_iff]
    have h1 : vf * ρ ≤ vf * rhoc := mul_le_mul_of_nonneg_left h hvf
    have h2 : wc * (rhom - rhoc) ≤ wc * (rhom - ρ) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left h rhom) hwc
    linarith
  · have hlt : rhoc < ρ := lt_of_not_ge h
    rw [triangularFlux_of_gt hlt, eq_comm, min_eq_right_iff]
    have h1 : vf * rhoc ≤ vf * ρ := mul_le_mul_of_nonneg_left (le_of_lt hlt) hvf
    have h2 : wc * (rhom - ρ) ≤ wc * (rhom - rhoc) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (le_of_lt hlt) rhom) hwc
    linarith

/-- Continuity of `triangularFlux` with respect to density when `vf * rhoc = wc * (rhom - rhoc)`. -/
theorem continuous_triangularFlux {vf wc rhoc rhom : ℝ}
    (hfd : vf * rhoc = wc * (rhom - rhoc)) :
    Continuous (triangularFlux vf wc rhoc rhom) := by
  refine continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) ?_
  intro x hx
  have hx' : x = rhoc := hx
  rw [hx', hfd]

/-- Nonnegativity of `triangularFlux` on the physical density interval `[0, rhom]` when `0 ≤ vf`
and `0 ≤ wc`. -/
theorem triangularFlux_nonneg {vf wc rhoc rhom ρ : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 ≤ wc) (hρ : ρ ∈ Set.Icc 0 rhom) :
    0 ≤ triangularFlux vf wc rhoc rhom ρ := by
  rcases hρ with ⟨h0, hm⟩
  by_cases h : ρ ≤ rhoc
  · rw [triangularFlux_of_le h]; exact mul_nonneg hvf h0
  · rw [triangularFlux_of_gt (lt_of_not_ge h)]; exact mul_nonneg hwc (sub_nonneg.mpr hm)

/-- Upper bound on `triangularFlux` by the peak capacity `vf * rhoc` when `0 ≤ vf`, `0 ≤ wc`, and
`vf * rhoc = wc * (rhom - rhoc)`. -/
theorem triangularFlux_le_peak {vf wc rhoc rhom : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 ≤ wc) (hfd : vf * rhoc = wc * (rhom - rhoc)) (ρ : ℝ) :
    triangularFlux vf wc rhoc rhom ρ ≤ vf * rhoc := by
  by_cases h : ρ ≤ rhoc
  · rw [triangularFlux_of_le h]; exact mul_le_mul_of_nonneg_left h hvf
  · have hlt : rhoc < ρ := lt_of_not_ge h
    rw [triangularFlux_of_gt hlt, hfd]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_of_lt hlt) rhom) hwc

/-! ### 2. General Component Flow and Conservation Laws -/

/-- Supply function of an off-ramp cell with density `ρCheck`, congestion wave speed `wc`,
free-flow speed `vf`, jam density `rhom`, and critical density `rhoc`. -/
noncomputable def offRampSupply (wc vf rhom rhoc ρCheck : ℝ) : ℝ :=
  min (wc * (rhom - ρCheck)) (vf * rhoc)

theorem offRampSupply_def (wc vf rhom rhoc ρCheck : ℝ) :
    offRampSupply wc vf rhom rhoc ρCheck = min (wc * (rhom - ρCheck)) (vf * rhoc) := rfl

/-- Equivalence between the implicit off-ramp split-ratio relation `s = β * (s + q)` and the
explicit diverge flow law `s = (β / (1 - β)) * q` whenever `β ≠ 1`. -/
theorem offRampFlow_eq_iff {β s q : ℝ} (hβ : β ≠ 1) :
    s = β * (s + q) ↔ s = (β / (1 - β)) * q := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · intro h
    have hsub : (1 - β) * s = β * q := by linarith
    field_simp [h1β]; linarith
  · intro h
    rw [h]; field_simp [h1β]; ring

/-- Sum of mainline outflow `q` and off-ramp diverge flow `(β / (1 - β)) * q` equals
`(1 / (1 - β)) * q` whenever `β ≠ 1`. -/
theorem mainlinePlusOffRampFlow_eq {β q : ℝ} (hβ : β ≠ 1) :
    q + (β / (1 - β)) * q = (1 / (1 - β)) * q := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp [h1β]; ring

/-- Demand function for a mainline segment without an off-ramp. -/
noncomputable def mainlineDemandNoRamp (vf rhoc ρ : ℝ) : ℝ := min (vf * ρ) (vf * rhoc)

theorem mainlineDemandNoRamp_def (vf rhoc ρ : ℝ) :
    mainlineDemandNoRamp vf rhoc ρ = min (vf * ρ) (vf * rhoc) := rfl

/-- Demand function for a mainline segment equipped with an off-ramp of split ratio `β` and
off-ramp density `ρCheck`. -/
noncomputable def mainlineDemandOffRamp (vf wc rhoc rhom β ρ ρCheck : ℝ) : ℝ :=
  min ((1 - β) * vf * ρ)
    (min ((1 - β) * vf * rhoc) (((1 - β) / β) * offRampSupply wc vf rhom rhoc ρCheck))

theorem mainlineDemandOffRamp_def (vf wc rhoc rhom β ρ ρCheck : ℝ) :
    mainlineDemandOffRamp vf wc rhoc rhom β ρ ρCheck =
      min ((1 - β) * vf * ρ)
        (min ((1 - β) * vf * rhoc) (((1 - β) / β) * offRampSupply wc vf rhom rhoc ρCheck)) := rfl

/-- For any interior split ratio `β ∈ (0, 1)` and positive peak capacity `0 < vf * rhoc`, scaling
the peak capacity by `(1 - β) / β` strictly exceeds `(1 - β) * (vf * rhoc)`. -/
theorem div_sub_one_mul_peak_gt {β vf rhoc : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hpeak : 0 < vf * rhoc) :
    ((1 - β) / β) * (vf * rhoc) > (1 - β) * (vf * rhoc) := by
  rcases hβ with ⟨hβ0, hβ1⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hdiv : 1 - β < (1 - β) / β := (lt_div_iff₀ hβ0).mpr (by nlinarith)
  exact mul_lt_mul_of_pos_right hdiv hpeak

/-- Unclamped simplification of `mainlineDemandOffRamp`: for `β ∈ (0, 1)` and `0 ≤ vf * rhoc`,
the off-ramp peak cap inside `offRampSupply` is redundant against `(1 - β) * vf * rhoc`. -/
theorem mainlineDemandOffRamp_eq_unclamped {vf wc rhoc rhom β ρ ρCheck : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hpeak : 0 ≤ vf * rhoc) :
    mainlineDemandOffRamp vf wc rhoc rhom β ρ ρCheck =
      min ((1 - β) * vf * ρ)
        (min ((1 - β) * vf * rhoc) (((1 - β) / β) * (wc * (rhom - ρCheck)))) := by
  rcases hβ with ⟨hβ0, hβ1⟩
  have hcoef : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.mpr (le_of_lt hβ1)) (le_of_lt hβ0)
  rw [mainlineDemandOffRamp_def, offRampSupply_def, mul_min_of_nonneg _ _ hcoef]
  congr 1
  have hle : (1 - β) * vf * rhoc ≤ ((1 - β) / β) * (vf * rhoc) := by
    rcases eq_or_lt_of_le hpeak with h0 | hpos
    · rw [mul_assoc, ← h0, mul_zero, mul_zero]
    · rw [mul_assoc]; exact le_of_lt (div_sub_one_mul_peak_gt ⟨hβ0, hβ1⟩ hpos)
  rw [← min_assoc, min_comm ((1 - β) * vf * rhoc) (((1 - β) / β) * (wc * (rhom - ρCheck))),
    min_assoc, min_eq_left hle,
    min_comm (((1 - β) / β) * (wc * (rhom - ρCheck))) ((1 - β) * vf * rhoc)]

/-- Merge flow from an on-ramp cell of density `ρHat` into a mainline segment of density `ρ`
with occupancy parameter `ξ`. -/
noncomputable def onRampMergeFlow (vf wc rhoc rhom ξ ρ ρHat : ℝ) : ℝ :=
  min (vf * ρHat) (min (ξ * (rhom - ρ)) ((ξ / wc) * (vf * rhoc)))

theorem onRampMergeFlow_def (vf wc rhoc rhom ξ ρ ρHat : ℝ) :
    onRampMergeFlow vf wc rhoc rhom ξ ρ ρHat =
      min (vf * ρHat) (min (ξ * (rhom - ρ)) ((ξ / wc) * (vf * rhoc))) := rfl

/-- Factored supply representation of `onRampMergeFlow` for `0 ≤ ξ` and `0 < wc`. -/
theorem onRampMergeFlow_eq_min_supply {vf wc rhoc rhom ξ ρ ρHat : ℝ}
    (hξ : 0 ≤ ξ) (hwc : 0 < wc) :
    onRampMergeFlow vf wc rhoc rhom ξ ρ ρHat =
      min (vf * ρHat) ((ξ / wc) * min (wc * (rhom - ρ)) (vf * rhoc)) := by
  have hcoef : 0 ≤ ξ / wc := div_nonneg hξ (le_of_lt hwc)
  rw [onRampMergeFlow_def, mul_min_of_nonneg _ _ hcoef]
  have hmul : (ξ / wc) * (wc * (rhom - ρ)) = ξ * (rhom - ρ) := by field_simp [ne_of_gt hwc]
  rw [hmul]

/-- Supply function for a mainline segment without an on-ramp (and for an on-ramp cell itself). -/
noncomputable def mainlineSupplyNoRamp (wc vf rhom rhoc ρ : ℝ) : ℝ :=
  min (wc * (rhom - ρ)) (vf * rhoc)

theorem mainlineSupplyNoRamp_def (wc vf rhom rhoc ρ : ℝ) :
    mainlineSupplyNoRamp wc vf rhom rhoc ρ = min (wc * (rhom - ρ)) (vf * rhoc) := rfl

/-- Supply function for a mainline segment with an attached on-ramp, allocating mainline supply
after subtracting the on-ramp merge flow. -/
noncomputable def mainlineSupplyOnRamp (vf wc rhoc rhom ξ ρ ρHat : ℝ) : ℝ :=
  mainlineSupplyNoRamp wc vf rhom rhoc ρ - onRampMergeFlow vf wc rhoc rhom ξ ρ ρHat

theorem mainlineSupplyOnRamp_def (vf wc rhoc rhom ξ ρ ρHat : ℝ) :
    mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ ρHat =
      mainlineSupplyNoRamp wc vf rhom rhoc ρ - onRampMergeFlow vf wc rhoc rhom ξ ρ ρHat := rfl

/-- Boundary inflow entering an on-ramp cell of density `ρHat` given external demand `fHat`. -/
noncomputable def onRampInflow (wc vf rhom rhoc ρHat fHat : ℝ) : ℝ :=
  min (mainlineSupplyNoRamp wc vf rhom rhoc ρHat) fHat

theorem onRampInflow_def (wc vf rhom rhoc ρHat fHat : ℝ) :
    onRampInflow wc vf rhom rhoc ρHat fHat =
      min (mainlineSupplyNoRamp wc vf rhom rhoc ρHat) fHat := rfl

/-- Boundary outflow leaving an off-ramp cell of density `ρCheck` given external supply `fCheck`. -/
noncomputable def offRampOutflow (vf rhoc ρCheck fCheck : ℝ) : ℝ :=
  min (mainlineDemandNoRamp vf rhoc ρCheck) fCheck

theorem offRampOutflow_def (vf rhoc ρCheck fCheck : ℝ) :
    offRampOutflow vf rhoc ρCheck fCheck =
      min (mainlineDemandNoRamp vf rhoc ρCheck) fCheck := rfl

/-- Godunov cell-interface flow as the minimum of upstream demand `δPrev` and downstream supply
`σNext`. -/
noncomputable def cellInterfaceFlow (δPrev σNext : ℝ) : ℝ := min δPrev σNext

theorem cellInterfaceFlow_def (δPrev σNext : ℝ) :
    cellInterfaceFlow δPrev σNext = min δPrev σNext := rfl

@[simp, grind =]
theorem cellInterfaceFlow_eq_min (δPrev σNext : ℝ) :
    cellInterfaceFlow δPrev σNext = min δPrev σNext := rfl

/-- General discrete-time flow-conservation update for a segment of length `l` over time step `T`,
with upstream mainline inflow `qPrev`, on-ramp inflow `r`, downstream mainline outflow `qCurr`,
and off-ramp outflow `s`. -/
noncomputable def ctmConservationStep (T l ρ qPrev r qCurr s : ℝ) : ℝ :=
  ρ + (T / l) * (qPrev + r - qCurr - s)

theorem ctmConservationStep_def (T l ρ qPrev r qCurr s : ℝ) :
    ctmConservationStep T l ρ qPrev r qCurr s = ρ + (T / l) * (qPrev + r - qCurr - s) := rfl

/-- Specialization of `ctmConservationStep` to a mainline segment without ramps (`r = 0`,
`s = 0`). -/
@[grind =]
theorem ctmConservationStep_noRamp (T l ρ qPrev qCurr : ℝ) :
    ctmConservationStep T l ρ qPrev 0 qCurr 0 = ρ + (T / l) * (qPrev - qCurr) := by
  rw [ctmConservationStep_def]; ring

/-- Specialization of `ctmConservationStep` to a mainline segment with an on-ramp only (`s = 0`). -/
@[simp, grind =]
theorem ctmConservationStep_onRamp (T l ρ qPrev r qCurr : ℝ) :
    ctmConservationStep T l ρ qPrev r qCurr 0 = ρ + (T / l) * (qPrev - qCurr + r) := by
  rw [ctmConservationStep_def]; ring

/-- Specialization of `ctmConservationStep` to a mainline segment with an off-ramp only (`r = 0`
and `s = (β / (1 - β)) * qCurr` for `β ≠ 1`). -/
theorem ctmConservationStep_offRamp {T l ρ qPrev qCurr β : ℝ} (hβ : β ≠ 1) :
    ctmConservationStep T l ρ qPrev 0 qCurr ((β / (1 - β)) * qCurr) =
      ρ + (T / l) * (qPrev - (1 / (1 - β)) * qCurr) := by
  have hsum := mainlinePlusOffRampFlow_eq (q := qCurr) hβ
  rw [ctmConservationStep_def]
  have hinner : qPrev + 0 - qCurr - β / (1 - β) * qCurr = qPrev - 1 / (1 - β) * qCurr := by
    linarith
  rw [hinner]

/-- Specialization of `ctmConservationStep` when `s = β * (s + qCurr)` with `β ≠ 1` and `r = 0`. -/
theorem ctmConservationStep_offRamp_of_eq {T l ρ qPrev qCurr s β : ℝ}
    (hβ : β ≠ 1) (hs : s = β * (s + qCurr)) :
    ctmConservationStep T l ρ qPrev 0 qCurr s =
      ρ + (T / l) * (qPrev - (1 / (1 - β)) * qCurr) := by
  rw [(offRampFlow_eq_iff hβ).mp hs]
  exact ctmConservationStep_offRamp hβ

/-- Analytical representation of the binary minimum `min a b = (a + b - |a - b|) / 2`. -/
theorem min_eq_half_add_sub_abs (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end Papers.arxiv_2110_00912
