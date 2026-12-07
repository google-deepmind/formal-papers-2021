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

public import Papers.arxiv_2110_11244.RestorationDefs
public import Papers.arxiv_2110_11244.ZeroSlackEquivalence

/-!
# Complex Power–Current Identities, Passive-Network Bounds, and Missing-Power Restoration

Complex power–current inversion identities, passive-network infeasibility lower bounds, and
missing-power battery restoration on three-phase AC distribution networks:

1. **Complex power–current identities & passive-network bounds**: under nonvanishing voltages,
   the ECF nonlinear current injections invert `missingActivePower` and `missingReactivePower`.
   Whenever the susceptance matrix is symmetric, total missing active power obeys a `q`-independent
   global active-power balance law; for passive conductance matrices with positive total active
   load, no TPF solution exists, every feasible TPIA state has strictly positive `leastSquaresObj`
   and `l1NormObj`, and bounded voltages yield explicit lower bounds on total infeasibility
   current magnitude and `l1NormObj`.
2. **Missing-power battery restoration & sparsity preservation**: subtracting `missingActivePower`
   and `missingReactivePower` via `restoredNetwork` leaves zero-current nodes unchanged (bounding
   the number of modified three-phase nodes by `thresholdedInfeasibleNodeCount 0 ifR ifI`) and
   restores exact PQ-bus TPF dispatchability (`IsPQTPFSolution`) together with zero-objective global
   optimality of both `leastSquaresPQNLP` and `splitL1PQNLP`.

## Main declarations

- `Papers.arxiv_2110_11244.voltage_mul_nonlinearCurrentReal_add_imag`,
  `Papers.arxiv_2110_11244.voltage_mul_nonlinearCurrentReal_sub_imag`
- `Papers.arxiv_2110_11244.nonlinearCurrentReal_missingPower`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImag_missingPower`
- `Papers.arxiv_2110_11244.sum_missingActivePower_eq_of_isL2TPIAFeasible`,
  `Papers.arxiv_2110_11244.sum_activePower_le_sum_missingActivePower`
- `Papers.arxiv_2110_11244.not_exists_isTPFSolution_of_pos_sum_activePower`,
  `Papers.arxiv_2110_11244.not_exists_isPQTPFSolution_of_pos_sum_activePower`
- `Papers.arxiv_2110_11244.sum_activePower_div_le_sum_phasorMag`,
  `Papers.arxiv_2110_11244.sum_activePower_div_le_l1NormObj`
- `Papers.arxiv_2110_11244.card_modifiedNodes_restoredNetwork_le`,
  `Papers.arxiv_2110_11244.isPQTPFSolution_restoredNetwork`
- `Papers.arxiv_2110_11244.restoredNetwork_both_tpia_zero_of_isSplitL1PQFeasible`,
  `Papers.arxiv_2110_11244.exists_infeasible_passive_restored_fin2_threePhase`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Background.tex`: power–current inversion identities, network active-power balance,
  passive-network TPF infeasibility, and quantitative slack current lower bounds.
- `Results.tex` (lines 57–60, 65, 83): nonzero-slack infeasibility certificate, nodewise
  sparsity preservation via `maxPhaseCurrentMag` / `thresholdedInfeasibleNodeCount`, and
  dispatchability restoration under `restoredNetwork`.

## Formalization Notes

None.
-/

public section

open Optimization
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 2. Complex Power–Current Identities and Passive-Network Infeasibility Certificates -/

section PowerBalanceAndInfeasibility

/-- Componentwise active-power recovery from ECF nonlinear currents under nonvanishing voltage. -/
theorem voltage_mul_nonlinearCurrentReal_add_imag {ι : Type*} {p vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    vR i * nonlinearCurrentReal p vR vI q i + vI i * nonlinearCurrentImag p vR vI q i = p i := by
  have hd : vR i ^ 2 + vI i ^ 2 ≠ 0 := by
    simpa only [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i
  rw [nonlinearCurrentReal_apply, nonlinearCurrentImag_apply, voltageMagSq_apply]
  field_simp [hd]
  ring

/-- Componentwise reactive-power recovery from ECF nonlinear currents under nonvanishing
voltage. -/
theorem voltage_mul_nonlinearCurrentReal_sub_imag {ι : Type*} {p vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    vI i * nonlinearCurrentReal p vR vI q i - vR i * nonlinearCurrentImag p vR vI q i = q i := by
  have hd : vR i ^ 2 + vI i ^ 2 ≠ 0 := by
    simpa only [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i
  rw [nonlinearCurrentReal_apply, nonlinearCurrentImag_apply, voltageMagSq_apply]
  field_simp [hd]
  ring

/-- Real nonlinear current recovers `ifR` when evaluated at `(missingActivePower,
missingReactivePower)` under nonvanishing voltage. -/
theorem nonlinearCurrentReal_missingPower {ι : Type*} {vR vI ifR ifI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    nonlinearCurrentReal (missingActivePower vR vI ifR ifI) vR vI
      (missingReactivePower vR vI ifR ifI) = ifR := by
  ext i
  have hd : vR i ^ 2 + vI i ^ 2 ≠ 0 := by
    simpa only [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i
  rw [nonlinearCurrentReal_apply, missingActivePower_apply, missingReactivePower_apply,
    voltageMagSq_apply]
  field_simp [hd]
  ring

/-- Imaginary nonlinear current recovers `ifI` when evaluated at `(missingActivePower,
missingReactivePower)` under nonvanishing voltage. -/
theorem nonlinearCurrentImag_missingPower {ι : Type*} {vR vI ifR ifI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    nonlinearCurrentImag (missingActivePower vR vI ifR ifI) vR vI
      (missingReactivePower vR vI ifR ifI) = ifI := by
  ext i
  have hd : vR i ^ 2 + vI i ^ 2 ≠ 0 := by
    simpa only [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i
  rw [nonlinearCurrentImag_apply, missingActivePower_apply, missingReactivePower_apply,
    voltageMagSq_apply]
  field_simp [hd]
  ring

/-- Linearity of `nonlinearCurrentReal` with respect to subtraction of `(p, q)`. -/
theorem nonlinearCurrentReal_sub {ι : Type*} (p₁ p₂ vR vI q₁ q₂ : ι → ℝ) :
    nonlinearCurrentReal (p₁ - p₂) vR vI (q₁ - q₂) =
      nonlinearCurrentReal p₁ vR vI q₁ - nonlinearCurrentReal p₂ vR vI q₂ := by
  ext i
  rw [Pi.sub_apply, nonlinearCurrentReal_apply, nonlinearCurrentReal_apply,
    nonlinearCurrentReal_apply, Pi.sub_apply, Pi.sub_apply]
  ring

/-- Linearity of `nonlinearCurrentImag` with respect to subtraction of `(p, q)`. -/
theorem nonlinearCurrentImag_sub {ι : Type*} (p₁ p₂ vR vI q₁ q₂ : ι → ℝ) :
    nonlinearCurrentImag (p₁ - p₂) vR vI (q₁ - q₂) =
      nonlinearCurrentImag p₁ vR vI q₁ - nonlinearCurrentImag p₂ vR vI q₂ := by
  ext i
  rw [Pi.sub_apply, nonlinearCurrentImag_apply, nonlinearCurrentImag_apply,
    nonlinearCurrentImag_apply, Pi.sub_apply, Pi.sub_apply]
  ring

/-- **Network Active-Power Balance**: for any network with symmetric susceptance
`net.susceptance.transpose = net.susceptance` and any TPIA feasible state `(ifR, ifI, vR, vI, q)`,
total missing active power equals resistive dissipation plus total active power demand,
independently of `q`. -/
theorem sum_missingActivePower_eq_of_isL2TPIAFeasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    ∑ i, missingActivePower vR vI ifR ifI i =
      vR ⬝ᵥ (net.conductance *ᵥ vR) + vI ⬝ᵥ (net.conductance *ᵥ vI) +
        ∑ i, net.activePower i := by
  rw [isL2TPIAFeasible_iff] at hfeas
  rcases hfeas with ⟨hV, hR, hI⟩
  have hReq : ifR = kclResidualReal net vR vI q := (sub_eq_zero.1 hR).symm
  have hIeq : ifI = kclResidualImag net vR vI q := (sub_eq_zero.1 hI).symm
  have hsymm : vR ⬝ᵥ (net.susceptance *ᵥ vI) = vI ⬝ᵥ (net.susceptance *ᵥ vR) := by
    calc
      vR ⬝ᵥ (net.susceptance *ᵥ vI)
          = (vR ᵥ* net.susceptance) ⬝ᵥ vI := Matrix.dotProduct_mulVec vR net.susceptance vI
      _ = (net.susceptance.transpose *ᵥ vR) ⬝ᵥ vI := by rw [Matrix.mulVec_transpose]
      _ = (net.susceptance *ᵥ vR) ⬝ᵥ vI := by rw [hB]
      _ = vI ⬝ᵥ (net.susceptance *ᵥ vR) := dotProduct_comm _ _
  have hpt : ∀ i, missingActivePower vR vI ifR ifI i =
      vR i * (net.conductance *ᵥ vR) i + vI i * (net.conductance *ᵥ vI) i + net.activePower i +
        (vI i * (net.susceptance *ᵥ vR) i - vR i * (net.susceptance *ᵥ vI) i) := by
    intro i
    have hp := voltage_mul_nonlinearCurrentReal_add_imag (p := net.activePower) (q := q) hV i
    rw [missingActivePower_apply, hReq, hIeq, kclResidualReal_apply, kclResidualImag_apply]
    linarith
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hBsum :
      (∑ i, vI i * (net.susceptance *ᵥ vR) i) - (∑ i, vR i * (net.susceptance *ᵥ vI) i) = 0 := by
    change vI ⬝ᵥ (net.susceptance *ᵥ vR) - vR ⬝ᵥ (net.susceptance *ᵥ vI) = 0
    linarith [hsymm]
  change vR ⬝ᵥ (net.conductance *ᵥ vR) + vI ⬝ᵥ (net.conductance *ᵥ vI) +
    (∑ i, net.activePower i) + _ = _
  rw [hBsum, add_zero]

/-- In a passive network (`∀ u, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u)`) with symmetric susceptance,
total missing active power at any TPIA feasible state is at least `∑ i, net.activePower i`. -/
theorem sum_activePower_le_sum_missingActivePower {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    ∑ i, net.activePower i ≤ ∑ i, missingActivePower vR vI ifR ifI i := by
  rw [sum_missingActivePower_eq_of_isL2TPIAFeasible hB hfeas]
  linarith [hG vR, hG vI]

/-- **Unconditional TPF infeasibility for overloaded passive networks**: if `net.susceptance` is
symmetric, `net.conductance` is passive, and `0 < ∑ i, net.activePower i`, then no variable-`Q`
TPF solution exists. -/
theorem not_exists_isTPFSolution_of_pos_sum_activePower {ι : Type*} [Fintype ι]
    {net : ACNetwork ι}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i) :
    ¬ ∃ vR vI q, IsTPFSolution net vR vI q := by
  rintro ⟨vR, vI, q, hsol⟩
  have hfeas := (isTPFSolution_iff_isL2TPIAFeasible_zero net vR vI q).1 hsol
  have hle := sum_activePower_le_sum_missingActivePower hB hG hfeas
  have hzero : ∑ i, missingActivePower vR vI 0 0 i = 0 := by
    simp only [missingActivePower_apply, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
  linarith

/-- **Unconditional PQ-bus TPF infeasibility for overloaded passive networks**: under symmetric
susceptance, passive conductance, and `0 < ∑ i, net.activePower i`, no PQ-bus TPF solution
exists. -/
theorem not_exists_isPQTPFSolution_of_pos_sum_activePower {ι : Type*} [Fintype ι]
    {net : ACNetwork ι}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i) :
    ¬ ∃ vR vI, IsPQTPFSolution net vR vI := by
  rintro ⟨vR, vI, hsol⟩
  exact not_exists_isTPFSolution_of_pos_sum_activePower hB hG hP ⟨vR, vI, net.reactivePower, hsol⟩

/-- In an overloaded passive network (`0 < ∑ i, net.activePower i`), every TPIA feasible state
supplies strictly positive total missing active power. -/
theorem sum_missingActivePower_pos_of_isL2TPIAFeasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i)
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    0 < ∑ i, missingActivePower vR vI ifR ifI i :=
  lt_of_lt_of_le hP (sum_activePower_le_sum_missingActivePower hB hG hfeas)

/-- In an overloaded passive network, every TPIA feasible state has nonzero infeasibility
currents `(ifR, ifI) ≠ (0, 0)`. -/
theorem infeasibilityCurrent_ne_zero_of_isL2TPIAFeasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i)
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    (ifR, ifI) ≠ (0, 0) := by
  intro h0
  rcases Prod.ext_iff.1 h0 with ⟨rfl, rfl⟩
  have hpos := sum_missingActivePower_pos_of_isL2TPIAFeasible hB hG hP hfeas
  have hzero : ∑ i, missingActivePower vR vI 0 0 i = 0 := by
    simp only [missingActivePower_apply, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
  linarith

/-- In an overloaded passive network, every TPIA feasible state has strictly positive
`leastSquaresObj`. -/
theorem leastSquaresObj_pos_of_isL2TPIAFeasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i)
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    0 < leastSquaresObj ifR ifI :=
  lt_of_le_of_ne (leastSquaresObj_nonneg ifR ifI) fun h0 ↦
    infeasibilityCurrent_ne_zero_of_isL2TPIAFeasible hB hG hP hfeas <| by
      rcases (leastSquaresObj_eq_zero_iff ifR ifI).1 h0.symm with ⟨rfl, rfl⟩
      rfl

/-- In an overloaded passive network, every TPIA feasible state has strictly positive
`l1NormObj`. -/
theorem l1NormObj_pos_of_isL2TPIAFeasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i)
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q) :
    0 < l1NormObj ifR ifI :=
  lt_of_le_of_ne (l1NormObj_nonneg ifR ifI) fun h0 ↦
    infeasibilityCurrent_ne_zero_of_isL2TPIAFeasible hB hG hP hfeas <| by
      rcases (l1NormObj_eq_zero_iff ifR ifI).1 h0.symm with ⟨rfl, rfl⟩
      rfl

/-- In an overloaded passive network, every split-source $L_1$ feasible state has strictly
positive `splitL1Obj`. -/
theorem splitL1Obj_pos_of_isSplitL1Feasible {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hP : 0 < ∑ i, net.activePower i)
    (hfeas : IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q) :
    0 < splitL1Obj ifRPos ifRNeg ifIPos ifINeg := by
  have hL2 := isL2TPIAFeasible_of_isSplitL1Feasible hfeas
  have hl1 := l1NormObj_pos_of_isL2TPIAFeasible hB hG hP hL2
  have hnn := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
  exact lt_of_lt_of_le hl1
    (l1NormObj_sub_le_splitL1Obj_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2)

/-- Componentwise Cauchy–Schwarz bound: `|missingActivePower vR vI ifR ifI i|` is at most
`phasorMag (vR i) (vI i) * phasorMag (ifR i) (ifI i)`. -/
theorem abs_missingActivePower_le {ι : Type*} (vR vI ifR ifI : ι → ℝ) (i : ι) :
    |missingActivePower vR vI ifR ifI i| ≤
      phasorMag (vR i) (vI i) * phasorMag (ifR i) (ifI i) := by
  rw [missingActivePower_apply]
  refine abs_le.2 (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (phasorMag_nonneg _ _) (phasorMag_nonneg _ _)))
  rw [mul_pow, phasorMag_sq, phasorMag_sq]
  nlinarith [sq_nonneg (vR i * ifI i - vI i * ifR i)]

/-- Quantitative lower bound on total infeasibility current phasor magnitude in a passive network
with symmetric susceptance under a uniform voltage bound `phasorMag (vR i) (vI i) ≤ M` (`0 < M`). -/
theorem sum_activePower_div_le_sum_phasorMag {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ} {M : ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hM : 0 < M) (hVbd : ∀ i, phasorMag (vR i) (vI i) ≤ M) :
    (∑ i, net.activePower i) / M ≤ ∑ i, phasorMag (ifR i) (ifI i) := by
  rw [div_le_iff₀ hM]
  have h1 : ∑ i, net.activePower i ≤ ∑ i, missingActivePower vR vI ifR ifI i :=
    sum_activePower_le_sum_missingActivePower hB hG hfeas
  have h2 : ∑ i, missingActivePower vR vI ifR ifI i ≤
      ∑ i, |missingActivePower vR vI ifR ifI i| :=
    Finset.sum_le_sum fun i _ ↦ le_abs_self _
  have h3 : ∑ i, |missingActivePower vR vI ifR ifI i| ≤
      ∑ i, M * phasorMag (ifR i) (ifI i) := by
    refine Finset.sum_le_sum fun i _ ↦ (abs_missingActivePower_le vR vI ifR ifI i).trans ?_
    exact mul_le_mul_of_nonneg_right (hVbd i) (phasorMag_nonneg _ _)
  have h4 : ∑ i, M * phasorMag (ifR i) (ifI i) = M * ∑ i, phasorMag (ifR i) (ifI i) :=
    (Finset.mul_sum Finset.univ (fun i ↦ phasorMag (ifR i) (ifI i)) M).symm
  linarith

/-- Quantitative lower bound on `l1NormObj ifR ifI` in a passive network with symmetric
susceptance under a uniform voltage bound `phasorMag (vR i) (vI i) ≤ M` (`0 < M`). -/
theorem sum_activePower_div_le_l1NormObj {ι : Type*} [Fintype ι]
    {net : ACNetwork ι} {ifR ifI vR vI q : ι → ℝ} {M : ℝ}
    (hB : net.susceptance.transpose = net.susceptance)
    (hG : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u))
    (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hM : 0 < M) (hVbd : ∀ i, phasorMag (vR i) (vI i) ≤ M) :
    (∑ i, net.activePower i) / M ≤ l1NormObj ifR ifI := by
  refine (sum_activePower_div_le_sum_phasorMag hB hG hfeas hM hVbd).trans ?_
  rw [l1NormObj_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ phasorMag_le_abs_add_abs (ifR i) (ifI i)

end PowerBalanceAndInfeasibility

/-! ### 3. Missing-Power Battery Restoration and Sparsity Preservation -/

section RestorationAndSparsity

/-- Zero infeasibility currents yield zero missing active power at index `i`. -/
theorem missingActivePower_eq_zero_of_zero {ι : Type*} {vR vI ifR ifI : ι → ℝ} {i : ι}
    (hR : ifR i = 0) (hI : ifI i = 0) : missingActivePower vR vI ifR ifI i = 0 := by
  rw [missingActivePower_apply, hR, hI, mul_zero, mul_zero, add_zero]

/-- Zero infeasibility currents yield zero missing reactive power at index `i`. -/
theorem missingReactivePower_eq_zero_of_zero {ι : Type*} {vR vI ifR ifI : ι → ℝ} {i : ι}
    (hR : ifR i = 0) (hI : ifI i = 0) : missingReactivePower vR vI ifR ifI i = 0 := by
  rw [missingReactivePower_apply, hR, hI, mul_zero, mul_zero, sub_zero]

/-- On a three-phase network `β × ThreePhase`, if `maxPhaseCurrentMag ifR ifI b = 0`, then
`restoredNetwork` leaves active and reactive power unchanged across all three phases at node `b`. -/
theorem restoredNetwork_eq_of_maxPhaseCurrentMag_eq_zero {β : Type*}
    (net : ACNetwork (β × ThreePhase)) {vR vI ifR ifI : β × ThreePhase → ℝ} {b : β}
    (hb : maxPhaseCurrentMag ifR ifI b = 0) (φ : ThreePhase) :
    (restoredNetwork net vR vI ifR ifI).activePower (b, φ) = net.activePower (b, φ) ∧
      (restoredNetwork net vR vI ifR ifI).reactivePower (b, φ) = net.reactivePower (b, φ) := by
  obtain ⟨hR, hI⟩ := (maxPhaseCurrentMag_eq_zero_iff ifR ifI b).1 hb φ
  rw [restoredNetwork_activePower, restoredNetwork_reactivePower, Pi.sub_apply, Pi.sub_apply,
    missingActivePower_eq_zero_of_zero hR hI, missingReactivePower_eq_zero_of_zero hR hI,
    sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The number of nodes `b : β` where `restoredNetwork` modifies active or reactive power on at
least one phase is bounded above by `thresholdedInfeasibleNodeCount 0 ifR ifI`. -/
theorem card_modifiedNodes_restoredNetwork_le {β : Type*} [Fintype β]
    (net : ACNetwork (β × ThreePhase)) (vR vI ifR ifI : β × ThreePhase → ℝ) :
    (@Finset.filter β (fun b ↦ ∃ φ : ThreePhase,
        (restoredNetwork net vR vI ifR ifI).activePower (b, φ) ≠ net.activePower (b, φ) ∨
        (restoredNetwork net vR vI ifR ifI).reactivePower (b, φ) ≠ net.reactivePower (b, φ))
      (Classical.decPred _) Finset.univ).card ≤
      thresholdedInfeasibleNodeCount 0 ifR ifI := by
  rw [thresholdedInfeasibleNodeCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  by_contra hle
  have hb0 : maxPhaseCurrentMag ifR ifI b = 0 :=
    le_antisymm (not_lt.1 hle) (maxPhaseCurrentMag_nonneg ifR ifI b)
  rcases hb with ⟨φ, hne | hne⟩
  · exact hne (restoredNetwork_eq_of_maxPhaseCurrentMag_eq_zero net hb0 φ).1
  · exact hne (restoredNetwork_eq_of_maxPhaseCurrentMag_eq_zero net hb0 φ).2

/-- **Exact Dispatchability Restoration Theorem**: for any PQ-bus TPIA feasible tuple
`(ifR, ifI, vR, vI)`, `(vR, vI)` is an exact zero-slack PQ-bus TPF solution of
`restoredNetwork net vR vI ifR ifI`. -/
theorem isPQTPFSolution_restoredNetwork {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI) :
    IsPQTPFSolution (restoredNetwork net vR vI ifR ifI) vR vI := by
  rw [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff] at hfeas
  rcases hfeas with ⟨hV, hR, hI⟩
  rw [isPQTPFSolution_iff, isTPFSolution_iff]
  refine ⟨hV, ?_, ?_⟩
  · ext i
    rw [Pi.zero_apply, kclResidualReal_apply, restoredNetwork_conductance,
      restoredNetwork_susceptance, restoredNetwork_activePower, restoredNetwork_reactivePower,
      nonlinearCurrentReal_sub, Pi.sub_apply, nonlinearCurrentReal_missingPower hV]
    have hRi := congr_fun hR i
    rw [Pi.zero_apply, Pi.sub_apply, kclResidualReal_apply] at hRi
    linarith
  · ext i
    rw [Pi.zero_apply, kclResidualImag_apply, restoredNetwork_conductance,
      restoredNetwork_susceptance, restoredNetwork_activePower, restoredNetwork_reactivePower,
      nonlinearCurrentImag_sub, Pi.sub_apply, nonlinearCurrentImag_missingPower hV]
    have hIi := congr_fun hI i
    rw [Pi.zero_apply, Pi.sub_apply, kclResidualImag_apply] at hIi
    linarith

/-- Split-source dispatchability restoration: any PQ-bus split-source $L_1$ feasible tuple
restores exact PQ-bus TPF feasibility on `restoredNetwork net vR vI (ifRPos - ifRNeg)
(ifIPos - ifINeg)`. -/
theorem isPQTPFSolution_restoredNetwork_of_isSplitL1PQFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI) :
    IsPQTPFSolution (restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)) vR vI :=
  isPQTPFSolution_restoredNetwork net (isL2PQTPIAFeasible_of_isSplitL1PQFeasible hfeas)

/-- On `restoredNetwork net vR vI ifR ifI`, `(0, 0, vR, vI)` is a feasible global minimizer of
`leastSquaresPQNLP` with objective value `0`. -/
theorem leastSquaresPQNLP_restoredNetwork_zero_min {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI) :
    (0, 0, vR, vI) ∈ (leastSquaresPQNLP (restoredNetwork net vR vI ifR ifI)).feasibleSet ∧
      IsMinOn (leastSquaresPQNLP (restoredNetwork net vR vI ifR ifI)).obj
        (leastSquaresPQNLP (restoredNetwork net vR vI ifR ifI)).feasibleSet (0, 0, vR, vI) ∧
      (leastSquaresPQNLP (restoredNetwork net vR vI ifR ifI)).obj (0, 0, vR, vI) = 0 :=
  ((isPQTPFSolution_iff_leastSquaresPQNLP_zero _ vR vI).1
    (isPQTPFSolution_restoredNetwork net hfeas)).2

/-- On `restoredNetwork net vR vI ifR ifI`, `(0, 0, 0, 0, vR, vI)` is a feasible global minimizer
of `splitL1PQNLP` with objective value `0`. -/
theorem splitL1PQNLP_restoredNetwork_zero_min {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI) :
    (0, 0, 0, 0, vR, vI) ∈ (splitL1PQNLP (restoredNetwork net vR vI ifR ifI)).feasibleSet ∧
      IsMinOn (splitL1PQNLP (restoredNetwork net vR vI ifR ifI)).obj
        (splitL1PQNLP (restoredNetwork net vR vI ifR ifI)).feasibleSet (0, 0, 0, 0, vR, vI) ∧
      (splitL1PQNLP (restoredNetwork net vR vI ifR ifI)).obj (0, 0, 0, 0, vR, vI) = 0 :=
  ((isPQTPFSolution_iff_splitL1PQNLP_zero _ vR vI).1
    (isPQTPFSolution_restoredNetwork net hfeas)).2

/-- Combined restoration theorem for split-source $L_1$ solutions: `restoredNetwork` restores an
exact PQ-bus TPF solution `(vR, vI)`, and both `leastSquaresPQNLP` (at `(0, 0, vR, vI)`) and
`splitL1PQNLP` (at `(0, 0, 0, 0, vR, vI)`) achieve objective value `0` as global minimizers on the
restored network. -/
theorem restoredNetwork_both_tpia_zero_of_isSplitL1PQFeasible {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI) :
    let net' := restoredNetwork net vR vI (ifRPos - ifRNeg) (ifIPos - ifINeg)
    IsPQTPFSolution net' vR vI ∧
      ((0, 0, vR, vI) ∈ (leastSquaresPQNLP net').feasibleSet ∧
        IsMinOn (leastSquaresPQNLP net').obj (leastSquaresPQNLP net').feasibleSet (0, 0, vR, vI) ∧
        (leastSquaresPQNLP net').obj (0, 0, vR, vI) = 0) ∧
      ((0, 0, 0, 0, vR, vI) ∈ (splitL1PQNLP net').feasibleSet ∧
        IsMinOn (splitL1PQNLP net').obj (splitL1PQNLP net').feasibleSet (0, 0, 0, 0, vR, vI) ∧
        (splitL1PQNLP net').obj (0, 0, 0, 0, vR, vI) = 0) := by
  have hL2 := isL2PQTPIAFeasible_of_isSplitL1PQFeasible hfeas
  exact ⟨isPQTPFSolution_restoredNetwork net hL2,
    leastSquaresPQNLP_restoredNetwork_zero_min net hL2,
    splitL1PQNLP_restoredNetwork_zero_min net hL2⟩

/-- Concrete non-vacuity and restoration witness on `Fin 2 × ThreePhase`: a passive, symmetric-
susceptance, unbalanced three-phase network with positive total active demand that admits no
PQ-bus TPF solution, yet has a sparse single-node infeasibility current vector whose
`restoredNetwork` leaves node `0` untouched (`thresholdedInfeasibleNodeCount = 1`) and restores
exact PQ-bus TPF feasibility. -/
theorem exists_infeasible_passive_restored_fin2_threePhase :
    ∃ (net : ACNetwork (Fin 2 × ThreePhase)) (ifR ifI vR vI : Fin 2 × ThreePhase → ℝ),
      net.susceptance.transpose = net.susceptance ∧
      (∀ u : Fin 2 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u)) ∧
      0 < ∑ i, net.activePower i ∧
      (¬ ∃ vR' vI', IsPQTPFSolution net vR' vI') ∧
      IsL2PQTPIAFeasible net ifR ifI vR vI ∧
      maxPhaseCurrentMag ifR ifI 0 = 0 ∧
      thresholdedInfeasibleNodeCount 0 ifR ifI = 1 ∧
      IsPQTPFSolution (restoredNetwork net vR vI ifR ifI) vR vI := by
  let gDiag : Fin 2 × ThreePhase → ℝ := fun p ↦ match p.2 with | .A => 2 | .B => 3 | .C => 4
  let bDiag : Fin 2 × ThreePhase → ℝ := fun p ↦ match p.2 with | .A => -1 | .B => -2 | .C => -3
  let net : ACNetwork (Fin 2 × ThreePhase) :=
    { conductance := Matrix.diagonal gDiag
      susceptance := Matrix.diagonal bDiag
      activePower := fun p ↦ match p.1, p.2 with
        | 0, .A => -2 | 0, .B => -3 | 0, .C => -4
        | 1, .A => 20 | 1, .B => -3 | 1, .C => -4
      reactivePower := fun p ↦ match p.2 with | .A => -1 | .B => -2 | .C => -3 }
  let vR : Fin 2 × ThreePhase → ℝ := fun _ ↦ 1
  let vI : Fin 2 × ThreePhase → ℝ := fun _ ↦ 0
  let ifR : Fin 2 × ThreePhase → ℝ := kclResidualReal net vR vI net.reactivePower
  let ifI : Fin 2 × ThreePhase → ℝ := kclResidualImag net vR vI net.reactivePower
  have hB : net.susceptance.transpose = net.susceptance := Matrix.diagonal_transpose bDiag
  have hG : ∀ u : Fin 2 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u) := fun u ↦ by
    change 0 ≤ ∑ p, u p * (Matrix.diagonal gDiag *ᵥ u) p
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [Matrix.mulVec_diagonal]
    have hg : 0 ≤ gDiag p := by
      rcases p with ⟨_, φ⟩
      cases φ <;> norm_num [gDiag]
    have hmul : u p * (gDiag p * u p) = gDiag p * (u p) ^ 2 := by ring
    rw [hmul]
    exact mul_nonneg hg (sq_nonneg _)
  have hP : 0 < ∑ i, net.activePower i := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ThreePhase.sum_eq, ThreePhase.sum_eq]
    norm_num [net]
  have hV : IsNonvanishingVoltage vR vI := fun _ ↦ by
    rw [voltageMagSq_apply]
    norm_num [vR, vI]
  have hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI := isL2PQTPIAFeasible_self net hV
  have hifR0 : ∀ φ, ifR (0, φ) = 0 := fun φ ↦ by
    change kclResidualReal net vR vI net.reactivePower (0, φ) = 0
    rw [kclResidualReal_apply]
    cases φ <;> simp [net, Matrix.mulVec_diagonal, vR, vI, gDiag, bDiag]
  have hifI_all : ∀ b φ, ifI (b, φ) = 0 := fun b φ ↦ by
    change kclResidualImag net vR vI net.reactivePower (b, φ) = 0
    rw [kclResidualImag_apply]
    fin_cases b <;> cases φ <;> simp [net, Matrix.mulVec_diagonal, vR, vI, gDiag, bDiag]
  have hmax0 : maxPhaseCurrentMag ifR ifI 0 = 0 :=
    (maxPhaseCurrentMag_eq_zero_iff ifR ifI 0).2 fun φ ↦ ⟨hifR0 φ, hifI_all 0 φ⟩
  have hifR1A : ifR (1, .A) = 22 := by
    change kclResidualReal net vR vI net.reactivePower (1, .A) = 22
    rw [kclResidualReal_apply]
    norm_num [net, Matrix.mulVec_diagonal, vR, vI, gDiag, bDiag]
  have hmax1 : 0 < maxPhaseCurrentMag ifR ifI 1 := by
    have hA : 0 < phasorMag (ifR (1, .A)) (ifI (1, .A)) := by
      rw [hifR1A, hifI_all 1 .A, phasorMag_def]
      norm_num
    exact lt_of_lt_of_le hA (phasorMag_le_maxPhaseCurrentMag ifR ifI 1 .A)
  have hcount : thresholdedInfeasibleNodeCount 0 ifR ifI = 1 := by
    rw [thresholdedInfeasibleNodeCount_def]
    have hset : @Finset.filter (Fin 2) (fun b ↦ 0 < maxPhaseCurrentMag ifR ifI b)
        (Classical.decPred _) Finset.univ = {1} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases b
      · simp [hmax0]
      · simp [hmax1]
    rw [hset, Finset.card_singleton]
  exact ⟨net, ifR, ifI, vR, vI, hB, hG, hP,
    not_exists_isPQTPFSolution_of_pos_sum_activePower hB hG hP,
    hfeas, hmax0, hcount, isPQTPFSolution_restoredNetwork net hfeas⟩

end RestorationAndSparsity

end Papers.arxiv_2110_11244
