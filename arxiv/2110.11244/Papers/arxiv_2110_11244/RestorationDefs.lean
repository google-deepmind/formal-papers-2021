module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2110_11244.Defs

/-!
# Three-Phase Infeasibility Analysis: Phasor Metrics, Complex Power, and Restoration

Phasor magnitude metrics, thresholded infeasible node counts, missing-power formulas, network
restoration operators, and exact complex-phasor bridges to `ℂ`:

1. **Phasor magnitude & complex norm bridges**: `phasorMag`, `phasorMag_nonneg`, `phasorMag_sq`,
   `phasorMag_eq_zero_iff`, `phasorMag_pos_iff`, `phasorMag_le_abs_add_abs`,
   `phasorMag_eq_norm_complex`, `voltageMagSq_eq_normSq_complex`.
2. **Thresholded node sparsity**: `defaultInfeasibilityThreshold`,
   `defaultInfeasibilityThreshold_pos`, `maxPhaseCurrentMag`, `phasorMag_le_maxPhaseCurrentMag`,
   `maxPhaseCurrentMag_le_iff`, `maxPhaseCurrentMag_nonneg`, `maxPhaseCurrentMag_eq_zero_iff`,
   `thresholdedInfeasibleNodeCount`, `thresholdedInfeasibleNodeCount_le_card`,
   `thresholdedInfeasibleNodeCount_eq_zero_iff`.
3. **Missing power, complex power bridge & network restoration**: `missingActivePower`,
   `missingReactivePower`, `complex_voltage_mul_star_infeasibilityCurrent`,
   `complex_voltage_mul_star_nonlinearCurrent`, `restoredNetwork`, `restoredNetwork_zero`.

## Main declarations

- `Papers.arxiv_2110_11244.phasorMag`, `Papers.arxiv_2110_11244.phasorMag_le_abs_add_abs`
- `Papers.arxiv_2110_11244.phasorMag_eq_norm_complex`,
  `Papers.arxiv_2110_11244.voltageMagSq_eq_normSq_complex`
- `Papers.arxiv_2110_11244.defaultInfeasibilityThreshold`,
  `Papers.arxiv_2110_11244.maxPhaseCurrentMag`,
  `Papers.arxiv_2110_11244.thresholdedInfeasibleNodeCount`
- `Papers.arxiv_2110_11244.missingActivePower`, `Papers.arxiv_2110_11244.missingReactivePower`
- `Papers.arxiv_2110_11244.complex_voltage_mul_star_infeasibilityCurrent`,
  `Papers.arxiv_2110_11244.complex_voltage_mul_star_nonlinearCurrent`
- `Papers.arxiv_2110_11244.restoredNetwork`, `Papers.arxiv_2110_11244.restoredNetwork_zero`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Background.tex`: complex power relation `(vR + j vI) * conj(I_R + j I_I) = P + j Q`.
- `Results.tex` (lines 65, 83): `phasorMag`, `defaultInfeasibilityThreshold`
  (`\epsilon_{If} = 1\text{e-}3`), `maxPhaseCurrentMag`, `thresholdedInfeasibleNodeCount`,
  `missingActivePower`, `missingReactivePower`, and `restoredNetwork`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_11244

open scoped BigOperators

/-! ### 1. Phasor Magnitude and Complex Norm Bridges -/

/-- Complex phasor magnitude `Real.sqrt (xR^2 + xI^2)`. -/
@[expose] noncomputable def phasorMag (xR xI : ℝ) : ℝ :=
  Real.sqrt (xR ^ 2 + xI ^ 2)

/-- Definitional unfolding of `phasorMag`. -/
theorem phasorMag_def (xR xI : ℝ) :
    phasorMag xR xI = Real.sqrt (xR ^ 2 + xI ^ 2) := rfl

/-- Every phasor magnitude is nonnegative. -/
theorem phasorMag_nonneg (xR xI : ℝ) : 0 ≤ phasorMag xR xI :=
  Real.sqrt_nonneg _

/-- Squaring `phasorMag` recovers `xR^2 + xI^2`. -/
theorem phasorMag_sq (xR xI : ℝ) : (phasorMag xR xI) ^ 2 = xR ^ 2 + xI ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg xR) (sq_nonneg xI))

/-- `phasorMag xR xI = 0` iff both rectangular components vanish. -/
theorem phasorMag_eq_zero_iff (xR xI : ℝ) :
    phasorMag xR xI = 0 ↔ xR = 0 ∧ xI = 0 := by
  rw [phasorMag_def, Real.sqrt_eq_zero (add_nonneg (sq_nonneg xR) (sq_nonneg xI))]
  constructor
  · intro h
    have hxR : xR ^ 2 = 0 := by linarith [sq_nonneg xR, sq_nonneg xI]
    have hxI : xI ^ 2 = 0 := by linarith [sq_nonneg xR, sq_nonneg xI]
    exact ⟨sq_eq_zero_iff.1 hxR, sq_eq_zero_iff.1 hxI⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `0 < phasorMag xR xI` iff at least one rectangular component is nonzero. -/
theorem phasorMag_pos_iff (xR xI : ℝ) :
    0 < phasorMag xR xI ↔ xR ≠ 0 ∨ xI ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [phasorMag_nonneg, true_and, ne_eq, phasorMag_eq_zero_iff, not_and_or]

/-- Triangle bound between phasor magnitude and rectangular $L_1$ components:
`phasorMag xR xI ≤ |xR| + |xI|`. -/
theorem phasorMag_le_abs_add_abs (xR xI : ℝ) : phasorMag xR xI ≤ |xR| + |xI| := by
  rw [phasorMag_def, Real.sqrt_le_left (add_nonneg (abs_nonneg xR) (abs_nonneg xI))]
  have hcross : 0 ≤ 2 * (|xR| * |xI|) :=
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    xR ^ 2 + xI ^ 2 = |xR| ^ 2 + |xI| ^ 2 := by rw [sq_abs, sq_abs]
    _ ≤ |xR| ^ 2 + 2 * (|xR| * |xI|) + |xI| ^ 2 := by linarith
    _ = (|xR| + |xI|) ^ 2 := by ring

/-- Complex norm bridge: `phasorMag xR xI` equals the Euclidean norm `‖(xR : ℂ) + I * xI‖`. -/
theorem phasorMag_eq_norm_complex (xR xI : ℝ) :
    phasorMag xR xI = ‖(xR : ℂ) + Complex.I * (xI : ℂ)‖ := by
  rw [phasorMag_def, Complex.norm_def, Complex.normSq_apply]
  have hre : ((xR : ℂ) + Complex.I * (xI : ℂ)).re = xR := by simp
  have him : ((xR : ℂ) + Complex.I * (xI : ℂ)).im = xI := by simp
  rw [hre, him, sq, sq]

/-- Complex squared-norm bridge: `voltageMagSq vR vI i = ‖(vR i : ℂ) + I * vI i‖ ^ 2`. -/
theorem voltageMagSq_eq_normSq_complex {ι : Type*} (vR vI : ι → ℝ) (i : ι) :
    voltageMagSq vR vI i = ‖(vR i : ℂ) + Complex.I * (vI i : ℂ)‖ ^ 2 := by
  rw [← phasorMag_eq_norm_complex, phasorMag_sq, voltageMagSq_apply]

/-! ### 2. Thresholded Node Sparsity Metrics -/

/-- Default numerical reporting threshold `1e-3` used to classify nonzero infeasibility
currents. -/
@[expose] noncomputable def defaultInfeasibilityThreshold : ℝ := 1 / 1000

/-- Definitional unfolding of `defaultInfeasibilityThreshold`. -/
theorem defaultInfeasibilityThreshold_def :
    defaultInfeasibilityThreshold = 1 / 1000 := rfl

/-- `defaultInfeasibilityThreshold` is strictly positive. -/
theorem defaultInfeasibilityThreshold_pos : 0 < defaultInfeasibilityThreshold := by
  rw [defaultInfeasibilityThreshold_def]
  norm_num

/-- Maximum infeasibility current phasor magnitude across the three phases `{A, B, C}` at node
`b`. -/
@[expose] noncomputable def maxPhaseCurrentMag {β : Type*} (ifR ifI : β × ThreePhase → ℝ)
    (b : β) : ℝ :=
  (Finset.univ : Finset ThreePhase).sup' Finset.univ_nonempty
    (fun φ ↦ phasorMag (ifR (b, φ)) (ifI (b, φ)))

/-- Definitional unfolding of `maxPhaseCurrentMag`. -/
theorem maxPhaseCurrentMag_def {β : Type*} (ifR ifI : β × ThreePhase → ℝ) (b : β) :
    maxPhaseCurrentMag ifR ifI b =
      (Finset.univ : Finset ThreePhase).sup' Finset.univ_nonempty
        (fun φ ↦ phasorMag (ifR (b, φ)) (ifI (b, φ))) := rfl

/-- Each phase's current magnitude is bounded above by `maxPhaseCurrentMag`. -/
theorem phasorMag_le_maxPhaseCurrentMag {β : Type*} (ifR ifI : β × ThreePhase → ℝ) (b : β)
    (φ : ThreePhase) :
    phasorMag (ifR (b, φ)) (ifI (b, φ)) ≤ maxPhaseCurrentMag ifR ifI b :=
  Finset.le_sup' (fun φ ↦ phasorMag (ifR (b, φ)) (ifI (b, φ))) (Finset.mem_univ φ)

/-- Upper-bound characterization of `maxPhaseCurrentMag`. -/
theorem maxPhaseCurrentMag_le_iff {β : Type*} (ifR ifI : β × ThreePhase → ℝ) (b : β) {r : ℝ} :
    maxPhaseCurrentMag ifR ifI b ≤ r ↔
      ∀ φ : ThreePhase, phasorMag (ifR (b, φ)) (ifI (b, φ)) ≤ r := by
  rw [maxPhaseCurrentMag_def, Finset.sup'_le_iff]
  simp

/-- `maxPhaseCurrentMag` is nonnegative. -/
theorem maxPhaseCurrentMag_nonneg {β : Type*} (ifR ifI : β × ThreePhase → ℝ) (b : β) :
    0 ≤ maxPhaseCurrentMag ifR ifI b :=
  (phasorMag_nonneg _ _).trans (phasorMag_le_maxPhaseCurrentMag ifR ifI b .A)

/-- `maxPhaseCurrentMag ifR ifI b = 0` iff all phase current components vanish at node `b`. -/
theorem maxPhaseCurrentMag_eq_zero_iff {β : Type*} (ifR ifI : β × ThreePhase → ℝ) (b : β) :
    maxPhaseCurrentMag ifR ifI b = 0 ↔ ∀ φ : ThreePhase, ifR (b, φ) = 0 ∧ ifI (b, φ) = 0 := by
  constructor
  · intro h φ
    have hle : phasorMag (ifR (b, φ)) (ifI (b, φ)) ≤ 0 :=
      (phasorMag_le_maxPhaseCurrentMag ifR ifI b φ).trans_eq h
    exact (phasorMag_eq_zero_iff _ _).1 (le_antisymm hle (phasorMag_nonneg _ _))
  · intro h
    refine le_antisymm ((maxPhaseCurrentMag_le_iff ifR ifI b).2 fun φ ↦ ?_)
      (maxPhaseCurrentMag_nonneg ifR ifI b)
    rw [(phasorMag_eq_zero_iff _ _).2 (h φ)]

/-- Number of nodes `b : β` whose maximal phase infeasibility current magnitude strictly exceeds
`εIf`. -/
@[expose] noncomputable def thresholdedInfeasibleNodeCount {β : Type*} [Fintype β] (εIf : ℝ)
    (ifR ifI : β × ThreePhase → ℝ) : ℕ :=
  (@Finset.filter β (fun b ↦ εIf < maxPhaseCurrentMag ifR ifI b) (Classical.decPred _)
    Finset.univ).card

/-- Definitional unfolding of `thresholdedInfeasibleNodeCount`. -/
theorem thresholdedInfeasibleNodeCount_def {β : Type*} [Fintype β] (εIf : ℝ)
    (ifR ifI : β × ThreePhase → ℝ) :
    thresholdedInfeasibleNodeCount εIf ifR ifI =
      (@Finset.filter β (fun b ↦ εIf < maxPhaseCurrentMag ifR ifI b) (Classical.decPred _)
        Finset.univ).card := rfl

/-- The thresholded infeasible node count never exceeds the total number of nodes. -/
theorem thresholdedInfeasibleNodeCount_le_card {β : Type*} [Fintype β] (εIf : ℝ)
    (ifR ifI : β × ThreePhase → ℝ) :
    thresholdedInfeasibleNodeCount εIf ifR ifI ≤ Fintype.card β :=
  Finset.card_le_card (@Finset.filter_subset _ _ (Classical.decPred _) _)

/-- Zero thresholded infeasible nodes iff every node's maximal phase current magnitude is at most
`εIf`. -/
theorem thresholdedInfeasibleNodeCount_eq_zero_iff {β : Type*} [Fintype β] (εIf : ℝ)
    (ifR ifI : β × ThreePhase → ℝ) :
    thresholdedInfeasibleNodeCount εIf ifR ifI = 0 ↔
      ∀ b : β, maxPhaseCurrentMag ifR ifI b ≤ εIf := by
  rw [thresholdedInfeasibleNodeCount_def, Finset.card_eq_zero,
    @Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, not_lt, true_implies]

/-! ### 3. Missing Power, Complex Power Identities, and Network Restoration -/

/-- Missing active power `vR * ifR + vI * ifI` supplied by the infeasibility currents. -/
@[expose] def missingActivePower {ι : Type*} (vR vI ifR ifI : ι → ℝ) : ι → ℝ :=
  fun i ↦ vR i * ifR i + vI i * ifI i

/-- Definitional unfolding of `missingActivePower`. -/
theorem missingActivePower_def {ι : Type*} (vR vI ifR ifI : ι → ℝ) :
    missingActivePower vR vI ifR ifI = fun i ↦ vR i * ifR i + vI i * ifI i := rfl

@[simp, grind =] theorem missingActivePower_apply {ι : Type*} (vR vI ifR ifI : ι → ℝ) (i : ι) :
    missingActivePower vR vI ifR ifI i = vR i * ifR i + vI i * ifI i := rfl

/-- Missing reactive power `vI * ifR - vR * ifI` supplied by the infeasibility currents. -/
@[expose] def missingReactivePower {ι : Type*} (vR vI ifR ifI : ι → ℝ) : ι → ℝ :=
  fun i ↦ vI i * ifR i - vR i * ifI i

/-- Definitional unfolding of `missingReactivePower`. -/
theorem missingReactivePower_def {ι : Type*} (vR vI ifR ifI : ι → ℝ) :
    missingReactivePower vR vI ifR ifI = fun i ↦ vI i * ifR i - vR i * ifI i := rfl

@[simp, grind =] theorem missingReactivePower_apply {ι : Type*} (vR vI ifR ifI : ι → ℝ) (i : ι) :
    missingReactivePower vR vI ifR ifI i = vI i * ifR i - vR i * ifI i := rfl

/-- Exact complex missing-power identity `V * conj(I_f) = P_missing + j Q_missing`. -/
theorem complex_voltage_mul_star_infeasibilityCurrent {ι : Type*} (vR vI ifR ifI : ι → ℝ) (i : ι) :
    ((vR i : ℂ) + Complex.I * (vI i : ℂ)) * star ((ifR i : ℂ) + Complex.I * (ifI i : ℂ)) =
      (missingActivePower vR vI ifR ifI i : ℂ) +
        Complex.I * (missingReactivePower vR vI ifR ifI i : ℂ) := by
  apply Complex.ext
  · simp [missingActivePower_apply]
  · simp [missingReactivePower_apply]; ring

/-- Exact complex nonlinear-current power identity `V * conj(I^NL) = P + j Q` under
`IsNonvanishingVoltage`. -/
theorem complex_voltage_mul_star_nonlinearCurrent {ι : Type*} {p vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ((vR i : ℂ) + Complex.I * (vI i : ℂ)) *
        star ((nonlinearCurrentReal p vR vI q i : ℂ) +
          Complex.I * (nonlinearCurrentImag p vR vI q i : ℂ)) =
      (p i : ℂ) + Complex.I * (q i : ℂ) := by
  have hd : vR i ^ 2 + vI i ^ 2 ≠ 0 := by
    simpa only [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i
  set iR := nonlinearCurrentReal p vR vI q i
  set iI := nonlinearCurrentImag p vR vI q i
  have hre : vR i * iR + vI i * iI = p i := by
    simp only [iR, iI, nonlinearCurrentReal_apply, nonlinearCurrentImag_apply, voltageMagSq_apply]
    field_simp [hd]
    ring
  have him : vI i * iR - vR i * iI = q i := by
    simp only [iR, iI, nonlinearCurrentReal_apply, nonlinearCurrentImag_apply, voltageMagSq_apply]
    field_simp [hd]
    ring
  apply Complex.ext
  · simp [← hre]
  · simp [← him]; ring

/-- Network obtained by subtracting the missing active and reactive power from `net`, restoring
power-flow feasibility without infeasibility currents. -/
@[expose] def restoredNetwork {ι : Type*} (net : ACNetwork ι) (vR vI ifR ifI : ι → ℝ) :
    ACNetwork ι where
  conductance := net.conductance
  susceptance := net.susceptance
  activePower := net.activePower - missingActivePower vR vI ifR ifI
  reactivePower := net.reactivePower - missingReactivePower vR vI ifR ifI

/-- Definitional unfolding of `restoredNetwork`. -/
theorem restoredNetwork_def {ι : Type*} (net : ACNetwork ι) (vR vI ifR ifI : ι → ℝ) :
    restoredNetwork net vR vI ifR ifI =
      { conductance := net.conductance
        susceptance := net.susceptance
        activePower := net.activePower - missingActivePower vR vI ifR ifI
        reactivePower := net.reactivePower - missingReactivePower vR vI ifR ifI } := rfl

@[simp, grind =] theorem restoredNetwork_conductance {ι : Type*} (net : ACNetwork ι)
    (vR vI ifR ifI : ι → ℝ) :
    (restoredNetwork net vR vI ifR ifI).conductance = net.conductance := rfl

@[simp, grind =] theorem restoredNetwork_susceptance {ι : Type*} (net : ACNetwork ι)
    (vR vI ifR ifI : ι → ℝ) :
    (restoredNetwork net vR vI ifR ifI).susceptance = net.susceptance := rfl

@[simp, grind =] theorem restoredNetwork_activePower {ι : Type*} (net : ACNetwork ι)
    (vR vI ifR ifI : ι → ℝ) :
    (restoredNetwork net vR vI ifR ifI).activePower =
      net.activePower - missingActivePower vR vI ifR ifI := rfl

@[simp, grind =] theorem restoredNetwork_reactivePower {ι : Type*} (net : ACNetwork ι)
    (vR vI ifR ifI : ι → ℝ) :
    (restoredNetwork net vR vI ifR ifI).reactivePower =
      net.reactivePower - missingReactivePower vR vI ifR ifI := rfl

/-- Restoration with zero infeasibility currents leaves `net` unchanged. -/
theorem restoredNetwork_zero {ι : Type*} (net : ACNetwork ι) (vR vI : ι → ℝ) :
    restoredNetwork net vR vI 0 0 = net := by
  ext i j <;> simp [restoredNetwork_def net]

end Papers.arxiv_2110_11244
