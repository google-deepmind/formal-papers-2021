module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amie Albrecht, Phil Howlett, Peter Pudney
   (compiled TeX header order: Phil Howlett, Peter Pudney, Amie Albrecht), "Optimal driving
   strategies for a fleet of trains on level track with prescribed intermediate signal times and
   safe separation", arXiv:2104.00135v4, https://arxiv.org/abs/2104.00135.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00135.FleetSchedule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases

/-!
# Constant-Speed Fleet Cost, Exact Coordinate Derivatives, and Glasgow–Edinburgh Timetables

This module formalizes the constant-speed fleet cost functional, unconstrained uniform-speed
optimality, exact first and second partial derivatives along the active-separation timetable
parameters, and the Glasgow–Edinburgh constant-speed case studies from `arXiv:2104.00135v4` under
standard Lean axioms:

1. **Constant-speed section and fleet costs**: section speed `constSpeedSection`, single-train and
   fleet constant-speed tractive costs (`weightedTrainConstSpeedCost`, `trainConstSpeedCost`,
   `fleetConstSpeedCost`, `weightedFleetConstSpeedCost`), exact section derivatives
   (`hasDerivAt_weightedSectionCost`, `hasDerivAt_sectionCost`, `hasDerivAt_neg_psi_div`), strict
   convexity of section cost (`strictConvexOn_sectionCost`), and unique optimality of uniform
   running speed `X / T_run` for an unconstrained single train (`uniform_constSpeedCost_le`,
   `uniform_constSpeedCost_eq_iff`).
2. **Exact coordinate first and second partial derivatives**: all-index first partial derivative
   `hasDerivAt_trainConstSpeedCost_update`, interior specialization
   `hasDerivAt_trainConstSpeedCost_update_interior`, boundary-index counterexample
   `erratum2_partial_counterexample`, and diagonal and off-diagonal second partial derivatives
   `hasDerivAt_deriv_trainConstSpeedCost_update` and
   `hasDerivAt_deriv_trainConstSpeedCost_update_offdiag`.
3. **Glasgow–Edinburgh constant-speed case studies**: unconstrained timetable `cs1Schedule`
   violating safe separation (`cs1Schedule_feasible_and_not_safelySeparated`), unconstrained speeds
   `cs1UnconstrainedSpeed` and total energy enclosure `cs1UnconstrainedCost_bounds`, delayed
   departure offsets `cs1DelayOffsets` and safely separated schedule `cs1DelayedSchedule`
   (`cs1DelayedSchedule_properties`), minimal-separation template `cs2MinSepTemplate` and timetable
   `cs2MinSepTimes` (`cs2MinSepTimes_feasible_and_safelySeparated`), and `60`-second buffered
   timetable `cs2BufferedTimes` (`cs2BufferedTimes_feasible_and_buffered`).

## Main declarations

* `Papers.arxiv_2104_00135.constSpeedSection`, `weightedTrainConstSpeedCost`,
  `trainConstSpeedCost`, `fleetConstSpeedCost`, `weightedFleetConstSpeedCost`
* `Papers.arxiv_2104_00135.strictConvexOn_sectionCost`, `uniform_constSpeedCost_le`,
  `uniform_constSpeedCost_eq_iff`
* `Papers.arxiv_2104_00135.hasDerivAt_trainConstSpeedCost_update`,
  `hasDerivAt_deriv_trainConstSpeedCost_update`,
  `hasDerivAt_deriv_trainConstSpeedCost_update_offdiag`
* `Papers.arxiv_2104_00135.cs1Schedule`, `cs1DelayedSchedule`, `cs2MinSepTemplate`,
  `cs2MinSepTimes`, `cs2BufferedTimes`

## Source correspondence

* `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`):
  * §6, Problem 4, and Eqs. (17)–(20) (lines 404–443): `constSpeedSection`,
    `weightedTrainConstSpeedCost`, `trainConstSpeedCost`, `fleetConstSpeedCost`,
    `weightedFleetConstSpeedCost`, `hasDerivAt_weightedSectionCost`, `hasDerivAt_sectionCost`,
    `hasDerivAt_neg_psi_div`, `strictConvexOn_sectionCost`,
    `hasDerivAt_trainConstSpeedCost_update`, `hasDerivAt_trainConstSpeedCost_update_interior`,
    `erratum2_partial_counterexample`, `hasDerivAt_deriv_trainConstSpeedCost_update`,
    `hasDerivAt_deriv_trainConstSpeedCost_update_offdiag`.
  * §10, Case Studies 1–2, Remarks 2–3, Tables 3–8, and Figures 2–3 (lines 646–852):
    `uniform_constSpeedCost_le`, `uniform_constSpeedCost_eq_iff`, `cs1Schedule`,
    `cs1Schedule_feasible_and_not_safelySeparated`, `cs1UnconstrainedSpeed`,
    `cs1UnconstrainedCost_bounds`, `cs1DelayOffsets`, `cs1DelayedSchedule`,
    `cs1DelayedSchedule_properties`, `cs2MinSepTemplate`, `cs2MinSepTimes`,
    `cs2MinSepTimes_feasible_and_safelySeparated`, `cs2BufferedTimes`,
    `cs2BufferedTimes_feasible_and_buffered`.

## Formalization Notes

* Section 6, Eq. (18) (lines 427–433 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`), and
  analogously Eqs. (19)–(20) (lines 435–443): the display writes the partial derivative of `L_i`
  with respect to `h_k` as a sum over interior signal indices `j ∈ {1, …, n - 1}` of
  `ψ_i(W_{i,j+1}) - ψ_i(W_{i,j})`. Because `t_{i,0}` (for `i ≥ 1`) and `t_{i,n} = t_{i,0} + T`
  also depend on parameters `h_k`, boundary occurrences contribute `+ψ_i(W_{i,1})` at `j = 0` and
  `-ψ_i(W_{i,n})` at `j = n`. On `m = 2, n = 4` for train `1` and parameter `h 1` (`h_2`),
  `fleetScheduleIndexSet 2 4 1 1 = {0, 4}` has zero interior indices while the true partial
  derivative is strictly nonzero (`erratum2_partial_counterexample`); the complete all-index
  first and second partial derivative formulas are proved in
  `hasDerivAt_trainConstSpeedCost_update`, `hasDerivAt_deriv_trainConstSpeedCost_update`, and
  `hasDerivAt_deriv_trainConstSpeedCost_update_offdiag`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2104_00135

/-! ### Constant-Speed Section Cost, Uniform-Speed Optimality, and Coordinate Derivatives -/

section ConstSpeedOptimization

/-- Average constant speed `W_{i,j} = (x_{j+1} - x_j) / (t_{i,j+1} - t_{i,j})` of train `i` on
track section `j`. -/
noncomputable def constSpeedSection {m n : ℕ} (P : TrackPartition n)
    (sched : Fin m → Fin (n + 1) → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  P.sectionLength j / (sched i j.succ - sched i j.castSucc)

/-- Unfolding lemma for `constSpeedSection`. -/
theorem constSpeedSection_def {m n : ℕ} (P : TrackPartition n)
    (sched : Fin m → Fin (n + 1) → ℝ) (i : Fin m) (j : Fin n) :
    constSpeedSection P sched i j = P.sectionLength j / (sched i j.succ - sched i j.castSucc) :=
  by rfl

/-- Constant speed `W_{i,j}` is strictly positive whenever the train's signal times are strictly
increasing. -/
theorem constSpeedSection_pos {m n : ℕ} (P : TrackPartition n) {sched : Fin m → Fin (n + 1) → ℝ}
    (hsched : IsFeasibleTrainSchedule sched) (i : Fin m) (j : Fin n) :
    0 < constSpeedSection P sched i j :=
  div_pos (P.sectionLength_pos j) (section_duration_pos hsched i j)

/-- Weighted constant-speed cost `∑ j, R.resistance (W_j + p_j) * Δx_j` for a single train with
section speed penalties `p : Fin n → ℝ`. -/
noncomputable def weightedTrainConstSpeedCost {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (p : Fin n → ℝ) (g : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin n, R.resistance (P.sectionLength j / (g j.succ - g j.castSucc) + p j) *
    P.sectionLength j

/-- Unfolding lemma for `weightedTrainConstSpeedCost`. -/
theorem weightedTrainConstSpeedCost_def {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (p : Fin n → ℝ) (g : Fin (n + 1) → ℝ) :
    weightedTrainConstSpeedCost P R p g =
      ∑ j : Fin n, R.resistance (P.sectionLength j / (g j.succ - g j.castSucc) + p j) *
        P.sectionLength j := by rfl

/-- Constant-speed tractive cost `L_i = ∑ j, R.resistance (W_j) * Δx_j` for a single train. -/
noncomputable def trainConstSpeedCost {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (g : Fin (n + 1) → ℝ) : ℝ :=
  weightedTrainConstSpeedCost P R 0 g

/-- Unfolding lemma for `trainConstSpeedCost`. -/
theorem trainConstSpeedCost_def {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    (g : Fin (n + 1) → ℝ) :
    trainConstSpeedCost P R g =
      ∑ j : Fin n, R.resistance (P.sectionLength j / (g j.succ - g j.castSucc)) *
        P.sectionLength j := by
  rw [trainConstSpeedCost, weightedTrainConstSpeedCost_def P R]; simp

/-- Total fleet constant-speed cost `L(h) = ∑ i, L_i(t_i(h))`. -/
noncomputable def fleetConstSpeedCost {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (h : Fin (n + m - 2) → ℝ) : ℝ :=
  ∑ i : Fin m, trainConstSpeedCost P (R i) (fleetSchedule m n T h i)

/-- Unfolding lemma for `fleetConstSpeedCost`. -/
theorem fleetConstSpeedCost_def {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (T : ℝ) (h : Fin (n + m - 2) → ℝ) :
    fleetConstSpeedCost P R T h =
      ∑ i : Fin m, trainConstSpeedCost P (R i) (fleetSchedule m n T h i) := by rfl

/-- Weighted total fleet constant-speed cost
`∑ i, weightedTrainConstSpeedCost P (R i) (p i) (t_i(h))`. -/
noncomputable def weightedFleetConstSpeedCost {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (p : Fin m → Fin n → ℝ) (T : ℝ)
    (h : Fin (n + m - 2) → ℝ) : ℝ :=
  ∑ i : Fin m, weightedTrainConstSpeedCost P (R i) (p i) (fleetSchedule m n T h i)

/-- Unfolding lemma for `weightedFleetConstSpeedCost`. -/
theorem weightedFleetConstSpeedCost_def {m n : ℕ} (P : TrackPartition n)
    (R : Fin m → TrainResistance) (p : Fin m → Fin n → ℝ) (T : ℝ)
    (h : Fin (n + m - 2) → ℝ) :
    weightedFleetConstSpeedCost P R p T h =
      ∑ i : Fin m, weightedTrainConstSpeedCost P (R i) (p i) (fleetSchedule m n T h i) := by rfl

/-- Single-section weighted constant-speed cost `c(τ) = R.resistance (Δx / τ + p) * Δx` has exact
first derivative `-((Δx / τ) ^ 2 * deriv R.resistance (Δx / τ + p))` for `τ > 0` and `p ≥ 0`. -/
theorem hasDerivAt_weightedSectionCost (R : TrainResistance) {Δx p τ : ℝ} (hΔx : 0 < Δx)
    (hp : 0 ≤ p) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ R.resistance (Δx / s + p) * Δx)
      (-((Δx / τ) ^ 2 * deriv R.resistance (Δx / τ + p))) τ := by
  have hspeed_nonneg : 0 ≤ Δx / τ + p := by positivity
  have hR := (R.differentiableOn_resistance (Δx / τ + p) hspeed_nonneg).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ Δx / s + p) (-(Δx / τ ^ 2)) τ := by
    have hinv := (hasDerivAt_inv hτ.ne').const_mul Δx
    have hid : (fun s : ℝ ↦ Δx / s + p) = fun s ↦ Δx * s⁻¹ + p := by
      ext s; rw [div_eq_mul_inv]
    rw [hid]
    simpa [div_eq_mul_inv] using hinv.add_const p
  have hcomp := (hR.comp τ hdiv).mul_const Δx
  refine hcomp.congr_deriv ?_
  field_simp [hτ.ne']

/-- Exact derivative `d/dτ (R.resistance (Δx / τ) * Δx) = -R.psi (Δx / τ)` for `τ > 0`. -/
theorem hasDerivAt_sectionCost (R : TrainResistance) {Δx τ : ℝ} (hΔx : 0 < Δx) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ R.resistance (Δx / s) * Δx) (-R.psi (Δx / τ)) τ := by
  have h := hasDerivAt_weightedSectionCost R hΔx le_rfl hτ
  simpa [TrainResistance.psi_def] using h

/-- Derivative of `s ↦ R.psi (Δx / s)` when `R.psi` is differentiable at `Δx / τ`. -/
theorem hasDerivAt_psi_div (R : TrainResistance) (Δx : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hpsi : DifferentiableAt ℝ R.psi (Δx / τ)) :
    HasDerivAt (fun s ↦ R.psi (Δx / s))
      (-((Δx / τ) * deriv R.psi (Δx / τ) / τ)) τ := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ Δx / s) (-(Δx / τ ^ 2)) τ := by
    have hinv := (hasDerivAt_inv hτ.ne').const_mul Δx
    have hid : (fun s : ℝ ↦ Δx / s) = fun s ↦ Δx * s⁻¹ := by ext s; rw [div_eq_mul_inv]
    rw [hid]
    simpa [div_eq_mul_inv] using hinv
  have hcomp := hpsi.hasDerivAt.comp τ hdiv
  change HasDerivAt (fun s ↦ R.psi (Δx / s)) _ τ at hcomp
  refine hcomp.congr_deriv ?_
  field_simp [hτ.ne']

/-- Derivative of `s ↦ -R.psi (Δx / s)` when `R.psi` is differentiable at `Δx / τ`. -/
theorem hasDerivAt_neg_psi_div (R : TrainResistance) (Δx : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hpsi : DifferentiableAt ℝ R.psi (Δx / τ)) :
    HasDerivAt (fun s ↦ -R.psi (Δx / s))
      ((Δx / τ) * deriv R.psi (Δx / τ) / τ) τ := by
  simpa using (hasDerivAt_psi_div R Δx hτ hpsi).fun_neg

/-- Strict convexity of the single-section cost `τ ↦ R.resistance (Δx / τ) * Δx` on `(0, ∞)`,
proved unconditionally from `R.strictMonoOn_psi` without extra `C²` regularity. -/
theorem strictConvexOn_sectionCost (R : TrainResistance) {Δx : ℝ} (hΔx : 0 < Δx) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun s ↦ R.resistance (Δx / s) * Δx) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
  · intro s hs
    exact (hasDerivAt_sectionCost R hΔx hs).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    rw [(hasDerivAt_sectionCost R hΔx hτ₁).deriv, (hasDerivAt_sectionCost R hΔx hτ₂).deriv]
    rw [neg_lt_neg_iff]
    have hd : Δx / τ₂ < Δx / τ₁ := div_lt_div_of_pos_left hΔx hτ₁ hlt
    exact R.strictMonoOn_psi (div_pos hΔx hτ₂).le (div_pos hΔx hτ₁).le hd

/-- Convexity of the single-section cost `τ ↦ R.resistance (Δx / τ) * Δx` on `(0, ∞)`. -/
theorem convexOn_sectionCost (R : TrainResistance) {Δx : ℝ} (hΔx : 0 < Δx) :
    ConvexOn ℝ (Set.Ioi 0) (fun s ↦ R.resistance (Δx / s) * Δx) :=
  (strictConvexOn_sectionCost R hΔx).convexOn

private lemma phi_subgradient_le (R : TrainResistance) {v₀ v : ℝ} (hv₀ : 0 ≤ v₀) (hv : 0 ≤ v) :
    R.phi v₀ + R.phiDeriv v₀ * (v - v₀) ≤ R.phi v ∧
      (R.phi v₀ + R.phiDeriv v₀ * (v - v₀) = R.phi v ↔ v = v₀) := by
  rcases lt_trichotomy v v₀ with hlt | rfl | hgt
  · have hslope := R.strictConvexOn_phi'.slope_lt_deriv hv hv₀ hlt (R.differentiableAt_phi hv₀)
    rw [← TrainResistance.phiDeriv_def, slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hslope
    have hstrict : R.phi v₀ + R.phiDeriv v₀ * (v - v₀) < R.phi v := by linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun heq ↦ absurd heq hlt.ne⟩⟩
  · simp
  · have hslope := R.strictConvexOn_phi'.deriv_lt_slope hv₀ hv hgt (R.differentiableAt_phi hv₀)
    rw [← TrainResistance.phiDeriv_def, slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hslope
    have hstrict : R.phi v₀ + R.phiDeriv v₀ * (v - v₀) < R.phi v := by linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun heq ↦ absurd heq hgt.ne'⟩⟩

/-- Unconstrained single-train constant-speed optimality: for any positive running-time budget
`T_run > 0` and positive section running durations `τ : Fin n → ℝ` summing to `T_run`, driving at
the uniform speed `P.trackLength / T_run` on every section achieves a constant-speed tractive cost
less than or equal to `∑ j, R.resistance (P.sectionLength j / τ j) * P.sectionLength j`. -/
theorem uniform_constSpeedCost_le {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    {T_run : ℝ} (hT : 0 < T_run) {τ : Fin n → ℝ} (hτ : ∀ j : Fin n, 0 < τ j)
    (hsum : ∑ j : Fin n, τ j = T_run) :
    R.resistance (P.trackLength / T_run) * P.trackLength ≤
      ∑ j : Fin n, R.resistance (P.sectionLength j / τ j) * P.sectionLength j := by
  let v₀ : ℝ := P.trackLength / T_run
  have hv₀ : 0 ≤ v₀ := div_nonneg P.trackLength_nonneg hT.le
  have hterm (j : Fin n) :
      τ j * R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j - τ j * v₀) ≤
        R.resistance (P.sectionLength j / τ j) * P.sectionLength j := by
    have hj_pos := hτ j
    have hv : 0 ≤ P.sectionLength j / τ j := div_nonneg (P.sectionLength_pos j).le hj_pos.le
    have hsub := mul_le_mul_of_nonneg_left (phi_subgradient_le R hv₀ hv).1 hj_pos.le
    have hlhs :
        τ j * (R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j / τ j - v₀)) =
          τ j * R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j - τ j * v₀) := by
      field_simp [hj_pos.ne']
    have hrhs :
        τ j * R.phi (P.sectionLength j / τ j) =
          R.resistance (P.sectionLength j / τ j) * P.sectionLength j := by
      rw [TrainResistance.phi_def]
      field_simp [hj_pos.ne']
    rwa [hlhs, hrhs] at hsub
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hlhs_sum :
      ∑ j : Fin n, (τ j * R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j - τ j * v₀)) =
        R.resistance (P.trackLength / T_run) * P.trackLength := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, P.sum_sectionLength, TrainResistance.phi_def]
    simp only [v₀]
    field_simp [hT.ne']
    ring
  rwa [hlhs_sum] at hsum_le

/-- Strict uniqueness of uniform constant-speed optimality: equality in
`uniform_constSpeedCost_le` holds if and only if every section speed `P.sectionLength j / τ j`
equals the uniform running speed `P.trackLength / T_run`. -/
theorem uniform_constSpeedCost_eq_iff {n : ℕ} (P : TrackPartition n) (R : TrainResistance)
    {T_run : ℝ} (hT : 0 < T_run) {τ : Fin n → ℝ} (hτ : ∀ j : Fin n, 0 < τ j)
    (hsum : ∑ j : Fin n, τ j = T_run) :
    ∑ j : Fin n, R.resistance (P.sectionLength j / τ j) * P.sectionLength j =
        R.resistance (P.trackLength / T_run) * P.trackLength ↔
      ∀ j : Fin n, P.sectionLength j / τ j = P.trackLength / T_run := by
  let v₀ : ℝ := P.trackLength / T_run
  have hv₀ : 0 ≤ v₀ := div_nonneg P.trackLength_nonneg hT.le
  let lhsTerm : Fin n → ℝ := fun j ↦
    τ j * R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j - τ j * v₀)
  let rhsTerm : Fin n → ℝ := fun j ↦
    R.resistance (P.sectionLength j / τ j) * P.sectionLength j
  have hlhs_id (j : Fin n) :
      lhsTerm j = τ j * (R.phi v₀ + R.phiDeriv v₀ * (P.sectionLength j / τ j - v₀)) := by
    have hj_pos := hτ j
    simp only [lhsTerm]
    field_simp [hj_pos.ne']
  have hrhs_id (j : Fin n) : rhsTerm j = τ j * R.phi (P.sectionLength j / τ j) := by
    have hj_pos := hτ j
    simp only [rhsTerm, TrainResistance.phi_def]
    field_simp [hj_pos.ne']
  have hle (j : Fin n) : lhsTerm j ≤ rhsTerm j := by
    rw [hlhs_id j, hrhs_id j]
    exact mul_le_mul_of_nonneg_left
      (phi_subgradient_le R hv₀ (div_nonneg (P.sectionLength_pos j).le (hτ j).le)).1 (hτ j).le
  have hlhs_sum : ∑ j : Fin n, lhsTerm j = R.resistance v₀ * P.trackLength := by
    simp only [lhsTerm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, P.sum_sectionLength, TrainResistance.phi_def]
    simp only [v₀]
    field_simp [hT.ne']
    ring
  rw [show R.resistance (P.trackLength / T_run) * P.trackLength = ∑ j : Fin n, lhsTerm j from
      hlhs_sum.symm,
    eq_comm, Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j]
  refine ⟨fun hall j ↦ ?_, fun hall j _ ↦ ?_⟩
  · have hj := hall j (Finset.mem_univ j)
    rw [hlhs_id j, hrhs_id j, mul_eq_mul_left_iff] at hj
    rcases hj with hj_eq | hj_zero
    · exact (phi_subgradient_le R hv₀ (div_nonneg (P.sectionLength_pos j).le (hτ j).le)).2.mp hj_eq
    · exact absurd hj_zero (hτ j).ne'
  · rw [hlhs_id j, hrhs_id j, hall j]
    simp [v₀]

/-- Exact all-index partial derivative of `trainConstSpeedCost` along coordinate update
`Function.update h k s` on the open feasible set `feasibleParamSet m n T`:
`d/ds L_i(update h k s) = ∑_{j.castSucc ∈ F_{i,k}} ψ_i(W_{i,j}) -`
`∑_{j.succ ∈ F_{i,k}} ψ_i(W_{i,j})`. -/
theorem hasDerivAt_trainConstSpeedCost_update {m n : ℕ} (P : TrackPartition n)
    (R : TrainResistance) (T : ℝ) (hn : 2 ≤ n) {h : Fin (n + m - 2) → ℝ}
    (hh : h ∈ feasibleParamSet m n T) (i : Fin m) (k : Fin (n + m - 2)) :
    HasDerivAt (fun s ↦ trainConstSpeedCost P R (fleetSchedule m n T (Function.update h k s) i))
      ((∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) -
        ∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0)
      (h k) := by
  have h_sum_eq :
      (∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) -
        (∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) =
      ∑ j : Fin n,
        ((if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) -
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) :=
    (Finset.sum_sub_distrib _ _).symm
  rw [h_sum_eq]
  simp only [trainConstSpeedCost_def]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hsched_eval (r : Fin (n + 1)) (s : ℝ) :
      fleetSchedule m n T (Function.update h k s) i r =
        if r ∈ fleetScheduleIndexSet m n i k then
          s + ((fleetScheduleCoord m n i r).2 : ℝ) * T
        else fleetSchedule m n T h i r := by
    rw [fleetSchedule_eq_coord m n T _, fleetSchedule_eq_coord m n T h]
    cases hc : (fleetScheduleCoord m n i r).1 with
    | none =>
      have hnot : r ∉ fleetScheduleIndexSet m n i k := by simp [hc]
      simp [hnot]
    | some k' =>
      by_cases hk' : k' = k
      · subst hk'
        have hmem : r ∈ fleetScheduleIndexSet m n i k' := by simp [hc]
        simp [hmem]
      · have hnot : r ∉ fleetScheduleIndexSet m n i k := by simp [hc, hk']
        simp [hnot, hk']
  have hdur_pos : 0 < fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc :=
    section_duration_pos hh i j
  have hΔx_pos : 0 < P.sectionLength j := P.sectionLength_pos j
  by_cases hc : j.castSucc ∈ fleetScheduleIndexSet m n i k
  · have hns : j.succ ∉ fleetScheduleIndexSet m n i k :=
      succ_notMem_fleetScheduleIndexSet_of_castSucc_mem hn i k hc
    simp only [hc, ↓reduceIte, hns, sub_zero]
    let c₀ : ℝ :=
      fleetSchedule m n T h i j.succ - ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T
    have hfun_eq :
        (fun s ↦ R.resistance (P.sectionLength j /
            (fleetSchedule m n T (Function.update h k s) i j.succ -
              fleetSchedule m n T (Function.update h k s) i j.castSucc)) *
            P.sectionLength j) =
          fun s ↦ R.resistance (P.sectionLength j / (c₀ - s)) * P.sectionLength j := by
      ext s
      rw [hsched_eval j.succ s, hsched_eval j.castSucc s]
      simp only [hns, hc, ↓reduceIte]
      have hring : fleetSchedule m n T h i j.succ -
          (s + ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T) = c₀ - s := by
        simp only [c₀]; ring
      rw [hring]
    have hc₀_sub :
        c₀ - h k = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
      have h0 := hsched_eval j.castSucc (h k)
      simp only [Function.update_eq_self, hc, ↓reduceIte] at h0
      simp only [c₀]; linarith
    have hc₀_pos : 0 < c₀ - h k := hc₀_sub.symm ▸ hdur_pos
    have hbase := hasDerivAt_sectionCost R hΔx_pos hc₀_pos
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ - s) (-1) (h k) := by
      simpa using (hasDerivAt_id (h k)).const_sub c₀
    rw [hfun_eq]
    have hcomp : HasDerivAt
        (fun s ↦ R.resistance (P.sectionLength j / (c₀ - s)) * P.sectionLength j) _ (h k) :=
      hbase.comp (h k) hlin
    refine hcomp.congr_deriv ?_
    rw [hc₀_sub, ← constSpeedSection_def]; ring
  · by_cases hs : j.succ ∈ fleetScheduleIndexSet m n i k
    · simp only [hc, ↓reduceIte, hs, zero_sub]
      let c₀ : ℝ :=
        ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T - fleetSchedule m n T h i j.castSucc
      have hfun_eq :
          (fun s ↦ R.resistance (P.sectionLength j /
              (fleetSchedule m n T (Function.update h k s) i j.succ -
                fleetSchedule m n T (Function.update h k s) i j.castSucc)) *
              P.sectionLength j) =
            fun s ↦ R.resistance (P.sectionLength j / (s + c₀)) * P.sectionLength j := by
        ext s
        rw [hsched_eval j.succ s, hsched_eval j.castSucc s]
        simp only [hs, hc, ↓reduceIte]
        have hring : s + ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T -
            fleetSchedule m n T h i j.castSucc = s + c₀ := by
          simp only [c₀]; ring
        rw [hring]
      have hc₀_add :
          h k + c₀ = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
        have h0 := hsched_eval j.succ (h k)
        simp only [Function.update_eq_self, hs, ↓reduceIte] at h0
        simp only [c₀]; linarith
      have hc₀_pos : 0 < h k + c₀ := hc₀_add.symm ▸ hdur_pos
      have hbase := hasDerivAt_sectionCost R hΔx_pos hc₀_pos
      have hlin : HasDerivAt (fun s : ℝ ↦ s + c₀) 1 (h k) := by
        simpa using (hasDerivAt_id (h k)).add_const c₀
      rw [hfun_eq]
      have hcomp := hbase.comp (h k) hlin
      change HasDerivAt
        (fun s ↦ R.resistance (P.sectionLength j / (s + c₀)) * P.sectionLength j) _ (h k) at hcomp
      refine hcomp.congr_deriv ?_
      rw [hc₀_add, ← constSpeedSection_def]; ring
    · simp only [hc, ↓reduceIte, hs, sub_self]
      have hconst :
          (fun s ↦ R.resistance (P.sectionLength j /
              (fleetSchedule m n T (Function.update h k s) i j.succ -
                fleetSchedule m n T (Function.update h k s) i j.castSucc)) *
              P.sectionLength j) =
            fun _ ↦ R.resistance (constSpeedSection P (fleetSchedule m n T h) i j) *
              P.sectionLength j := by
        ext s
        rw [hsched_eval j.succ s, hsched_eval j.castSucc s]
        simp only [hs, hc, ↓reduceIte, ← constSpeedSection_def]
      rw [hconst]
      exact hasDerivAt_const (h k) _

/-- Interior specialization of `hasDerivAt_trainConstSpeedCost_update`: whenever neither
endpoint `0` nor `Fin.last n` lies in `fleetScheduleIndexSet m n i k`, the partial derivative
simplifies to `∑ j : Fin (n - 1), if j + 1 ∈ F_{i,k} then ψ(W_{j+1}) - ψ(W_j) else 0`. -/
theorem hasDerivAt_trainConstSpeedCost_update_interior {m n : ℕ} (P : TrackPartition n)
    (R : TrainResistance) (T : ℝ) (hn : 2 ≤ n) {h : Fin (n + m - 2) → ℝ}
    (hh : h ∈ feasibleParamSet m n T) (i : Fin m) (k : Fin (n + m - 2))
    (h0_not : (0 : Fin (n + 1)) ∉ fleetScheduleIndexSet m n i k)
    (hlast_not : Fin.last n ∉ fleetScheduleIndexSet m n i k) :
    HasDerivAt (fun s ↦ trainConstSpeedCost P R (fleetSchedule m n T (Function.update h k s) i))
      (∑ j : Fin (n - 1),
        if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ fleetScheduleIndexSet m n i k then
          R.psi (constSpeedSection P (fleetSchedule m n T h) i ⟨j.val + 1, by omega⟩) -
            R.psi (constSpeedSection P (fleetSchedule m n T h) i ⟨j.val, by omega⟩)
        else 0)
      (h k) := by
  have hd := hasDerivAt_trainConstSpeedCost_update P R T hn hh i k
  refine hd.congr_deriv ?_
  have hn_eq : n - 1 + 1 = n := by omega
  have h1 :
      (∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) =
        ∑ j : Fin (n - 1),
          if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i ⟨j.val + 1, by omega⟩)
          else 0 := by
    let f : Fin n → ℝ := fun j ↦
      if j.castSucc ∈ fleetScheduleIndexSet m n i k then
        R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0
    let heqv : Fin (n - 1 + 1) ≃ Fin n := finCongr hn_eq
    have hsplit : ∑ j : Fin n, f j =
        f ⟨0, by omega⟩ + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
      rw [← Equiv.sum_comp heqv, Fin.sum_univ_succ]
      congr 1
    change ∑ j : Fin n, f j = _
    rw [hsplit]
    have hfirst : f ⟨0, by omega⟩ = 0 := by
      have hc0 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
      simp only [f, hc0, h0_not, ↓reduceIte]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcs : (⟨j.val + 1, by omega⟩ : Fin n).castSucc = ⟨j.val + 1, by omega⟩ := rfl
    simp only [f, hcs]
  have h2 :
      (∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0) =
        ∑ j : Fin (n - 1),
          if (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ fleetScheduleIndexSet m n i k then
            R.psi (constSpeedSection P (fleetSchedule m n T h) i ⟨j.val, by omega⟩)
          else 0 := by
    let f : Fin n → ℝ := fun j ↦
      if j.succ ∈ fleetScheduleIndexSet m n i k then
        R.psi (constSpeedSection P (fleetSchedule m n T h) i j) else 0
    let heqv : Fin (n - 1 + 1) ≃ Fin n := finCongr hn_eq
    have hsplit : ∑ j : Fin n, f j =
        (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
      rw [← Equiv.sum_comp heqv, Fin.sum_univ_castSucc]
      congr 1
    change ∑ j : Fin n, f j = _
    rw [hsplit]
    have hlast_term : f ⟨n - 1, by omega⟩ = 0 := by
      have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
      simp only [f, hsucc, hlast_not, ↓reduceIte]
    rw [hlast_term, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjs : (⟨j.val, by omega⟩ : Fin n).succ = ⟨j.val + 1, by omega⟩ := rfl
    simp only [f, hjs]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Exact second partial derivative of `trainConstSpeedCost` along coordinate `k` (diagonal entry
of the Hessian with respect to `h`), whenever `R.psi` is differentiable at every section speed
`W_{i,j}`. -/
theorem hasDerivAt_deriv_trainConstSpeedCost_update {m n : ℕ} (P : TrackPartition n)
    (R : TrainResistance) (T : ℝ) (hn : 2 ≤ n) {h : Fin (n + m - 2) → ℝ}
    (hh : h ∈ feasibleParamSet m n T) (i : Fin m) (k : Fin (n + m - 2))
    (hpsi : ∀ j : Fin n,
      DifferentiableAt ℝ R.psi (constSpeedSection P (fleetSchedule m n T h) i j)) :
    HasDerivAt
      (fun s ↦ deriv (fun u ↦
        trainConstSpeedCost P R (fleetSchedule m n T (Function.update h k u) i)) s)
      ((∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) +
        ∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0)
      (h k) := by
  have hopen : IsOpen (feasibleParamSet m n T) := isOpen_feasibleParamSet m n T
  have hmem_nhds : {s : ℝ | Function.update h k s ∈ feasibleParamSet m n T} ∈ nhds (h k) := by
    have hcont : Continuous (fun s : ℝ ↦ Function.update h k s) :=
      continuous_pi fun r ↦ by
        by_cases hr : r = k
        · subst hr; simp [continuous_id']
        · simp [hr, continuous_const]
    have heq : Function.update h k (h k) = h := Function.update_eq_self k h
    exact (hopen.preimage hcont).mem_nhds (by simpa [heq] using hh)
  have hderiv_ev :
      (fun s ↦ deriv (fun u ↦
          trainConstSpeedCost P R (fleetSchedule m n T (Function.update h k u) i)) s) =ᶠ[nhds (h k)]
        fun s ↦
          (∑ j : Fin n,
              if j.castSucc ∈ fleetScheduleIndexSet m n i k then
                R.psi (constSpeedSection P
                  (fleetSchedule m n T (Function.update h k s)) i j) else 0) -
            ∑ j : Fin n,
              if j.succ ∈ fleetScheduleIndexSet m n i k then
                R.psi (constSpeedSection P
                  (fleetSchedule m n T (Function.update h k s)) i j) else 0 := by
    filter_upwards [hmem_nhds] with s hs
    have hd := hasDerivAt_trainConstSpeedCost_update P R T hn hs i k
    have hupd : Function.update (Function.update h k s) k = Function.update h k := by
      ext u a; by_cases ha : a = k <;> simp [ha]
    rw [Function.update_self] at hd
    rw [← hd.deriv]
    congr 1; ext u; rw [hupd]
  rw [Filter.EventuallyEq.hasDerivAt_iff hderiv_ev]
  have h_add_eq :
      (∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) +
        (∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) =
      (∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) -
        ∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k then
            -(constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc))
          else 0 := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [h_add_eq]
  have hsched_eval (r : Fin (n + 1)) (s : ℝ) :
      fleetSchedule m n T (Function.update h k s) i r =
        if r ∈ fleetScheduleIndexSet m n i k then
          s + ((fleetScheduleCoord m n i r).2 : ℝ) * T
        else fleetSchedule m n T h i r := by
    rw [fleetSchedule_eq_coord m n T _, fleetSchedule_eq_coord m n T h]
    cases hc : (fleetScheduleCoord m n i r).1 with
    | none => simp [show r ∉ fleetScheduleIndexSet m n i k by simp [hc]]
    | some k' =>
      by_cases hk' : k' = k
      · subst hk'; simp [show r ∈ fleetScheduleIndexSet m n i k' by simp [hc]]
      · simp [show r ∉ fleetScheduleIndexSet m n i k by simp [hc, hk'], hk']
  refine HasDerivAt.fun_sub (HasDerivAt.fun_sum fun j _ ↦ ?_) (HasDerivAt.fun_sum fun j _ ↦ ?_)
  · by_cases hc : j.castSucc ∈ fleetScheduleIndexSet m n i k
    · have hns : j.succ ∉ fleetScheduleIndexSet m n i k :=
        succ_notMem_fleetScheduleIndexSet_of_castSucc_mem hn i k hc
      simp only [hc, ↓reduceIte]
      let c₀ : ℝ :=
        fleetSchedule m n T h i j.succ - ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T
      have hc₀_sub :
          c₀ - h k = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
        have h0 := hsched_eval j.castSucc (h k)
        simp only [Function.update_eq_self, hc, ↓reduceIte] at h0
        simp only [c₀]; linarith
      have hc₀_pos : 0 < c₀ - h k := hc₀_sub.symm ▸ section_duration_pos hh i j
      have hfun :
          (fun s ↦ R.psi (constSpeedSection P (fleetSchedule m n T (Function.update h k s)) i j)) =
            fun s ↦ R.psi (P.sectionLength j / (c₀ - s)) := by
        ext s
        rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
        simp only [hns, hc, ↓reduceIte]
        have hring : fleetSchedule m n T h i j.succ -
            (s + ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T) = c₀ - s := by
          simp only [c₀]; ring
        rw [hring]
      have hpsi' : DifferentiableAt ℝ R.psi (P.sectionLength j / (c₀ - h k)) := by
        rw [hc₀_sub, ← constSpeedSection_def]; exact hpsi j
      have hbase := hasDerivAt_psi_div R (P.sectionLength j) hc₀_pos hpsi'
      have hlin : HasDerivAt (fun s : ℝ ↦ c₀ - s) (-1) (h k) := by
        simpa using (hasDerivAt_id (h k)).const_sub c₀
      rw [hfun]
      have hcomp := hbase.comp (h k) hlin
      change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (c₀ - s))) _ (h k) at hcomp
      refine hcomp.congr_deriv ?_
      rw [hc₀_sub, ← constSpeedSection_def]; ring
    · simp only [hc, ↓reduceIte]; exact hasDerivAt_const (h k) 0
  · by_cases hs : j.succ ∈ fleetScheduleIndexSet m n i k
    · have hc : j.castSucc ∉ fleetScheduleIndexSet m n i k :=
        castSucc_notMem_fleetScheduleIndexSet_of_succ_mem hn i k hs
      simp only [hs, ↓reduceIte]
      let c₀ : ℝ :=
        ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T - fleetSchedule m n T h i j.castSucc
      have hc₀_add :
          h k + c₀ = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
        have h0 := hsched_eval j.succ (h k)
        simp only [Function.update_eq_self, hs, ↓reduceIte] at h0
        simp only [c₀]; linarith
      have hc₀_pos : 0 < h k + c₀ := hc₀_add.symm ▸ section_duration_pos hh i j
      have hfun :
          (fun s ↦ R.psi (constSpeedSection P (fleetSchedule m n T (Function.update h k s)) i j)) =
            fun s ↦ R.psi (P.sectionLength j / (s + c₀)) := by
        ext s
        rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
        simp only [hs, hc, ↓reduceIte]
        have hring : s + ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T -
            fleetSchedule m n T h i j.castSucc = s + c₀ := by
          simp only [c₀]; ring
        rw [hring]
      have hpsi' : DifferentiableAt ℝ R.psi (P.sectionLength j / (h k + c₀)) := by
        rw [hc₀_add, ← constSpeedSection_def]; exact hpsi j
      have hbase := hasDerivAt_psi_div R (P.sectionLength j) hc₀_pos hpsi'
      have hlin : HasDerivAt (fun s : ℝ ↦ s + c₀) 1 (h k) := by
        simpa using (hasDerivAt_id (h k)).add_const c₀
      rw [hfun]
      have hcomp := hbase.comp (h k) hlin
      change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (s + c₀))) _ (h k) at hcomp
      refine hcomp.congr_deriv ?_
      rw [hc₀_add, ← constSpeedSection_def]; ring
    · simp only [hs, ↓reduceIte]; exact hasDerivAt_const (h k) 0

/-- Exact mixed second partial derivative of `trainConstSpeedCost` with respect to distinct
coordinates `ℓ ≠ k`. -/
theorem hasDerivAt_deriv_trainConstSpeedCost_update_offdiag {m n : ℕ} (P : TrackPartition n)
    (R : TrainResistance) (T : ℝ) (hn : 2 ≤ n) {h : Fin (n + m - 2) → ℝ}
    (hh : h ∈ feasibleParamSet m n T) (i : Fin m) {k ℓ : Fin (n + m - 2)} (hkℓ : ℓ ≠ k)
    (hpsi : ∀ j : Fin n,
      DifferentiableAt ℝ R.psi (constSpeedSection P (fleetSchedule m n T h) i j)) :
    HasDerivAt
      (fun s ↦ deriv (fun u ↦
        trainConstSpeedCost P R
          (fleetSchedule m n T (Function.update (Function.update h ℓ s) k u) i))
        (h k))
      (-(∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k ∧
              j.succ ∈ fleetScheduleIndexSet m n i ℓ then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) -
        ∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k ∧
              j.castSucc ∈ fleetScheduleIndexSet m n i ℓ then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0)
      (h ℓ) := by
  have hopen : IsOpen (feasibleParamSet m n T) := isOpen_feasibleParamSet m n T
  have hmem_nhds : {s : ℝ | Function.update h ℓ s ∈ feasibleParamSet m n T} ∈ nhds (h ℓ) := by
    have hcont : Continuous (fun s : ℝ ↦ Function.update h ℓ s) :=
      continuous_pi fun r ↦ by
        by_cases hr : r = ℓ
        · subst hr; simp [continuous_id']
        · simp [hr, continuous_const]
    exact (hopen.preimage hcont).mem_nhds (by simpa [Function.update_eq_self] using hh)
  have hderiv_ev :
      (fun s ↦ deriv (fun u ↦
          trainConstSpeedCost P R
            (fleetSchedule m n T (Function.update (Function.update h ℓ s) k u) i))
          (h k)) =ᶠ[nhds (h ℓ)]
        fun s ↦
          (∑ j : Fin n,
              if j.castSucc ∈ fleetScheduleIndexSet m n i k then
                R.psi (constSpeedSection P
                  (fleetSchedule m n T (Function.update h ℓ s)) i j) else 0) -
            ∑ j : Fin n,
              if j.succ ∈ fleetScheduleIndexSet m n i k then
                R.psi (constSpeedSection P
                  (fleetSchedule m n T (Function.update h ℓ s)) i j) else 0 := by
    filter_upwards [hmem_nhds] with s hs
    have hd := hasDerivAt_trainConstSpeedCost_update P R T hn hs i k
    have hk_upd : Function.update h ℓ s k = h k := Function.update_of_ne hkℓ.symm s h
    rw [hk_upd] at hd
    exact hd.deriv
  rw [Filter.EventuallyEq.hasDerivAt_iff hderiv_ev]
  have hneg_sum :
      -(∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k ∧
              j.succ ∈ fleetScheduleIndexSet m n i ℓ then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) -
        (∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k ∧
              j.castSucc ∈ fleetScheduleIndexSet m n i ℓ then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0) =
      (∑ j : Fin n,
          if j.castSucc ∈ fleetScheduleIndexSet m n i k ∧
              j.succ ∈ fleetScheduleIndexSet m n i ℓ then
            -(constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc))
          else 0) -
        ∑ j : Fin n,
          if j.succ ∈ fleetScheduleIndexSet m n i k ∧
              j.castSucc ∈ fleetScheduleIndexSet m n i ℓ then
            constSpeedSection P (fleetSchedule m n T h) i j *
              deriv R.psi (constSpeedSection P (fleetSchedule m n T h) i j) /
              (fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc)
          else 0 := by
    rw [← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hneg_sum]
  have hsched_eval (r : Fin (n + 1)) (s : ℝ) :
      fleetSchedule m n T (Function.update h ℓ s) i r =
        if r ∈ fleetScheduleIndexSet m n i ℓ then
          s + ((fleetScheduleCoord m n i r).2 : ℝ) * T
        else fleetSchedule m n T h i r := by
    rw [fleetSchedule_eq_coord m n T _, fleetSchedule_eq_coord m n T h]
    cases hc : (fleetScheduleCoord m n i r).1 with
    | none => simp [show r ∉ fleetScheduleIndexSet m n i ℓ by simp [hc]]
    | some k' =>
      by_cases hk' : k' = ℓ
      · subst hk'; simp [show r ∈ fleetScheduleIndexSet m n i k' by simp [hc]]
      · simp [show r ∉ fleetScheduleIndexSet m n i ℓ by simp [hc, hk'], hk']
  refine HasDerivAt.fun_sub (HasDerivAt.fun_sum fun j _ ↦ ?_) (HasDerivAt.fun_sum fun j _ ↦ ?_)
  · by_cases hc : j.castSucc ∈ fleetScheduleIndexSet m n i k
    · have hnotℓ : j.castSucc ∉ fleetScheduleIndexSet m n i ℓ :=
        Finset.disjoint_left.mp (disjoint_fleetScheduleIndexSet i hkℓ.symm) hc
      by_cases hs : j.succ ∈ fleetScheduleIndexSet m n i ℓ
      · simp only [hc, hs, and_self, ↓reduceIte]
        let c₀ : ℝ :=
          ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T - fleetSchedule m n T h i j.castSucc
        have hc₀_add :
            h ℓ + c₀ = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
          have h0 := hsched_eval j.succ (h ℓ)
          simp only [Function.update_eq_self, hs, ↓reduceIte] at h0
          simp only [c₀]; linarith
        have hc₀_pos : 0 < h ℓ + c₀ := hc₀_add.symm ▸ section_duration_pos hh i j
        have hfun :
            (fun s ↦ R.psi (constSpeedSection P
                (fleetSchedule m n T (Function.update h ℓ s)) i j)) =
              fun s ↦ R.psi (P.sectionLength j / (s + c₀)) := by
          ext s
          rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
          simp only [hs, hnotℓ, ↓reduceIte]
          have hring : s + ((fleetScheduleCoord m n i j.succ).2 : ℝ) * T -
              fleetSchedule m n T h i j.castSucc = s + c₀ := by
            simp only [c₀]; ring
          rw [hring]
        have hpsi' : DifferentiableAt ℝ R.psi (P.sectionLength j / (h ℓ + c₀)) := by
          rw [hc₀_add, ← constSpeedSection_def]; exact hpsi j
        have hbase := hasDerivAt_psi_div R (P.sectionLength j) hc₀_pos hpsi'
        have hlin : HasDerivAt (fun s : ℝ ↦ s + c₀) 1 (h ℓ) := by
          simpa using (hasDerivAt_id (h ℓ)).add_const c₀
        rw [hfun]
        have hcomp := hbase.comp (h ℓ) hlin
        change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (s + c₀))) _ (h ℓ) at hcomp
        refine hcomp.congr_deriv ?_
        rw [hc₀_add, ← constSpeedSection_def]; ring
      · simp only [hc, hs, and_false, ↓reduceIte]
        have hconst :
            (fun s ↦ R.psi (constSpeedSection P
                (fleetSchedule m n T (Function.update h ℓ s)) i j)) =
              fun _ ↦ R.psi (constSpeedSection P (fleetSchedule m n T h) i j) := by
          ext s
          rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
          simp only [hs, hnotℓ, ↓reduceIte, ← constSpeedSection_def]
        rw [hconst]; exact hasDerivAt_const (h ℓ) _
    · simp only [hc, false_and, ↓reduceIte]; exact hasDerivAt_const (h ℓ) 0
  · by_cases hs : j.succ ∈ fleetScheduleIndexSet m n i k
    · have hnotℓ : j.succ ∉ fleetScheduleIndexSet m n i ℓ :=
        Finset.disjoint_left.mp (disjoint_fleetScheduleIndexSet i hkℓ.symm) hs
      by_cases hc : j.castSucc ∈ fleetScheduleIndexSet m n i ℓ
      · simp only [hs, hc, and_self, ↓reduceIte]
        let c₀ : ℝ :=
          fleetSchedule m n T h i j.succ - ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T
        have hc₀_sub :
            c₀ - h ℓ = fleetSchedule m n T h i j.succ - fleetSchedule m n T h i j.castSucc := by
          have h0 := hsched_eval j.castSucc (h ℓ)
          simp only [Function.update_eq_self, hc, ↓reduceIte] at h0
          simp only [c₀]; linarith
        have hc₀_pos : 0 < c₀ - h ℓ := hc₀_sub.symm ▸ section_duration_pos hh i j
        have hfun :
            (fun s ↦ R.psi (constSpeedSection P
                (fleetSchedule m n T (Function.update h ℓ s)) i j)) =
              fun s ↦ R.psi (P.sectionLength j / (c₀ - s)) := by
          ext s
          rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
          simp only [hnotℓ, hc, ↓reduceIte]
          have hring : fleetSchedule m n T h i j.succ -
              (s + ((fleetScheduleCoord m n i j.castSucc).2 : ℝ) * T) = c₀ - s := by
            simp only [c₀]; ring
          rw [hring]
        have hpsi' : DifferentiableAt ℝ R.psi (P.sectionLength j / (c₀ - h ℓ)) := by
          rw [hc₀_sub, ← constSpeedSection_def]; exact hpsi j
        have hbase := hasDerivAt_psi_div R (P.sectionLength j) hc₀_pos hpsi'
        have hlin : HasDerivAt (fun s : ℝ ↦ c₀ - s) (-1) (h ℓ) := by
          simpa using (hasDerivAt_id (h ℓ)).const_sub c₀
        rw [hfun]
        have hcomp := hbase.comp (h ℓ) hlin
        change HasDerivAt (fun s ↦ R.psi (P.sectionLength j / (c₀ - s))) _ (h ℓ) at hcomp
        refine hcomp.congr_deriv ?_
        rw [hc₀_sub, ← constSpeedSection_def]; ring
      · simp only [hs, hc, and_false, ↓reduceIte]
        have hconst :
            (fun s ↦ R.psi (constSpeedSection P
                (fleetSchedule m n T (Function.update h ℓ s)) i j)) =
              fun _ ↦ R.psi (constSpeedSection P (fleetSchedule m n T h) i j) := by
          ext s
          rw [constSpeedSection_def, hsched_eval j.succ s, hsched_eval j.castSucc s]
          simp only [hnotℓ, hc, ↓reduceIte, ← constSpeedSection_def]
        rw [hconst]; exact hasDerivAt_const (h ℓ) _
    · simp only [hs, false_and, ↓reduceIte]; exact hasDerivAt_const (h ℓ) 0

/-- Boundary-index counterexample showing that omitting endpoints `0` and `n` from the partial
derivative of `trainConstSpeedCost` fails: on `m = 2, n = 4`, for train `1` and parameter `1`,
`fleetScheduleIndexSet 2 4 1 1 = {0, 4}` contains zero interior indices, so the interior-only sum
vanishes while the true partial derivative `ψ(W_{1,0}) - ψ(W_{1,3})` is strictly nonzero on an
explicit feasible track. -/
theorem erratum2_partial_counterexample :
    let P : TrackPartition 4 := {
      signalPos := ![0, 1000, 3000, 5000, 8000]
      signalPos_zero := by simp
      strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num }
    let R := class385Train.toTrainResistance
    let h : Fin 4 → ℝ := ![100, 200, 300, 500]
    (∀ j : Fin 3, (⟨j.val + 1, by omega⟩ : Fin 5) ∉ fleetScheduleIndexSet 2 4 1 1) ∧
    (h ∈ feasibleParamSet 2 4 400) ∧
    (deriv (fun s ↦ trainConstSpeedCost P R
      (fleetSchedule 2 4 400 (Function.update h 1 s) 1)) (h 1) ≠ 0) := by
  dsimp only
  let P : TrackPartition 4 := {
    signalPos := ![0, 1000, 3000, 5000, 8000]
    signalPos_zero := by simp
    strictMono_signalPos := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num }
  let R := class385Train.toTrainResistance
  let h : Fin 4 → ℝ := ![100, 200, 300, 500]
  have hcoord0 : ∀ q : Fin 5, fleetScheduleCoord 2 4 0 q =
      if hq0 : q.val = 0 then (none, 0)
      else if hqn : q.val = 4 then (none, 1)
      else (some ⟨q.val - 1, by omega⟩, 0) :=
    fleetScheduleCoord_zero 2 4 (by omega)
  have hmem : ∀ r : Fin 5, r ∈ fleetScheduleIndexSet 2 4 1 1 ↔ r = 0 ∨ r = 4 := by
    intro r
    rw [mem_fleetScheduleIndexSet, show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
      fleetScheduleCoord_succ 2 4 (by omega)]
    fin_cases r <;> simp [hcoord0]
  have hnot : ∀ j : Fin 3, (⟨j.val + 1, by omega⟩ : Fin 5) ∉ fleetScheduleIndexSet 2 4 1 1 := by
    intro j; rw [hmem]; fin_cases j <;> decide
  have h0_eval : ∀ r : Fin 5, fleetSchedule 2 4 400 h 0 r = ![0, 100, 200, 300, 400] r := by
    intro r
    rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl, fleetSchedule_zero]
    fin_cases r <;> simp [h]
  have h10 : fleetSchedule 2 4 400 h 1 0 = 200 := by
    rw [show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
      fleetSchedule_succ 2 4 400 h (by omega) (by omega)]
    simpa using h0_eval 2
  have h1_eval : ∀ r : Fin 5, fleetSchedule 2 4 400 h 1 r = ![200, 300, 400, 500, 600] r := by
    intro r
    fin_cases r
    · exact h10
    · rw [show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
        fleetSchedule_succ 2 4 400 h (by omega) (by omega)]
      simpa using h0_eval 3
    · rw [show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
        fleetSchedule_succ 2 4 400 h (by omega) (by omega)]
      simpa using h0_eval 4
    · rw [show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
        fleetSchedule_succ 2 4 400 h (by omega) (by omega)]
      simp [h]
    · rw [show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl,
        fleetSchedule_succ 2 4 400 h (by omega) (by omega)]
      dsimp only
      change fleetSchedule 2 4 400 h 1 0 + 400 = 600
      linarith [h10]
  have hfeas : h ∈ feasibleParamSet 2 4 400 := by
    intro i; rw [Fin.strictMono_iff_lt_succ]; intro j
    fin_cases i
    · change fleetSchedule 2 4 400 h 0 j.castSucc < fleetSchedule 2 4 400 h 0 j.succ
      rw [h0_eval, h0_eval]; fin_cases j <;> norm_num
    · change fleetSchedule 2 4 400 h 1 j.castSucc < fleetSchedule 2 4 400 h 1 j.succ
      rw [h1_eval, h1_eval]; fin_cases j <;> norm_num
  have hd := hasDerivAt_trainConstSpeedCost_update P R 400 (by omega) hfeas 1 1
  refine ⟨hnot, hfeas, ?_⟩
  rw [hd.deriv]
  have hc0 : (0 : Fin 4).castSucc ∈ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hc1 : (1 : Fin 4).castSucc ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hc2 : (2 : Fin 4).castSucc ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hc3 : (3 : Fin 4).castSucc ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hs0 : (0 : Fin 4).succ ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hs1 : (1 : Fin 4).succ ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hs2 : (2 : Fin 4).succ ∉ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  have hs3 : (3 : Fin 4).succ ∈ fleetScheduleIndexSet 2 4 1 1 := by rw [hmem]; decide
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hc0, hc1, hc2, hc3, hs0, hs1, hs2, hs3, ↓reduceIte, add_zero, zero_add]
  have hW0 : constSpeedSection P (fleetSchedule 2 4 400 h) 1 0 = 10 := by
    rw [constSpeedSection_def, h1_eval, h1_eval]
    norm_num [TrackPartition.sectionLength_def, P]
  have hW3 : constSpeedSection P (fleetSchedule 2 4 400 h) 1 3 = 30 := by
    rw [constSpeedSection_def, h1_eval, h1_eval]
    norm_num [TrackPartition.sectionLength_def, P]
  rw [hW0, hW3]
  exact sub_ne_zero.mpr (R.strictMonoOn_psi (by norm_num) (by norm_num) (by norm_num)).ne

end ConstSpeedOptimization

/-! ### Case Studies 1 and 2: Glasgow–Edinburgh Constant-Speed Schedules -/

section CaseStudiesOneAndTwo

/-- Unconstrained constant-speed optimal schedule (in seconds) for the 4-train shuttle plus
next-cycle repeat service on `glasgowEdinburghTrack`. -/
def cs1Schedule : Fin 5 → Fin 10 → ℝ
  | 0 => ![0, 204, 396, 787, 1500, 1715, 2006, 2324, 3073, 3180]
  | 1 => ![900, 1104, 1296, 1627, 2340, 2615, 2966, 3284, 4033, 4140]
  | 2 => ![1800, 1996, 2180, 2558, 3245, 3451, 3731, 4036, 4758, 4860]
  | 3 => ![2700, 2896, 3080, 3398, 4085, 4351, 4691, 4996, 5718, 5820]
  | 4 => ![3600, 3804, 3996, 4387, 5100, 5315, 5605, 5924, 6673, 6780]

/-- Optimal unconstrained constant running speeds (in `m / s`) for the 4 trains of the
Glasgow–Edinburgh shuttle (`75700 / 3000` for trains `0, 1` and `75700 / 2880` for trains
`2, 3`). -/
noncomputable def cs1UnconstrainedSpeed : Fin 4 → ℝ :=
  ![75700 / 3000, 75700 / 3000, 75700 / 2880, 75700 / 2880]

/-- Exact value and tight integer enclosure `45155 < L < 45157` (with `L ≈ 45155.98 J / kg`) for
the unconstrained 4-train constant-speed fleet energy cost on `glasgowEdinburghTrack` with
`class385Train`. -/
theorem cs1UnconstrainedCost_bounds :
    (∑ i : Fin 4,
        class385Train.resistance (cs1UnconstrainedSpeed i) *
          glasgowEdinburghTrack.trackLength =
      (2 * class385Train.resistance (75700 / 3000) +
        2 * class385Train.resistance (75700 / 2880)) *
        glasgowEdinburghTrack.trackLength) ∧
    45155 <
      (2 * class385Train.resistance (75700 / 3000) +
        2 * class385Train.resistance (75700 / 2880)) *
        glasgowEdinburghTrack.trackLength ∧
    (2 * class385Train.resistance (75700 / 3000) +
        2 * class385Train.resistance (75700 / 2880)) *
        glasgowEdinburghTrack.trackLength < 45157 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [cs1UnconstrainedSpeed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · have hres (v : ℝ) :
        class385Train.resistance v = 12 / 100 + 1 / 10000 * v + 4 / 100000 * v ^ 2 := rfl
    rw [hres, hres, glasgowEdinburghTrack_trackLength]
    norm_num
  · have hres (v : ℝ) :
        class385Train.resistance v = 12 / 100 + 1 / 10000 * v + 4 / 100000 * v ^ 2 := rfl
    rw [hres, hres, glasgowEdinburghTrack_trackLength]
    norm_num

/-- Unconstrained constant-speed strategies on `glasgowEdinburghTrack` are feasible along each
train individually (`IsFeasibleTrainSchedule cs1Schedule`) but violate safe separation
(`¬IsSafelySeparated cs1Schedule`). -/
theorem cs1Schedule_feasible_and_not_safelySeparated :
    IsFeasibleTrainSchedule cs1Schedule ∧
      ¬IsSafelySeparated cs1Schedule ∧
      cs1Schedule 1 2 < cs1Schedule 0 4 := by
  refine ⟨fun i ↦ Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_, fun hsep ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cs1Schedule]
  · have h := hsep ⟨0, by decide⟩ ⟨2, by decide⟩
    norm_num [cs1Schedule] at h
  · norm_num [cs1Schedule]

/-- Departure delay offsets `![0, 204, 507, 672, 784]` (in seconds) restoring safe separation
across the 4-train shuttle and its next-cycle repeat service. -/
def cs1DelayOffsets : Fin 5 → ℝ := ![0, 204, 507, 672, 784]

/-- Delayed 5-service schedule obtained by shifting the 4 shuttle services of `cs1Schedule` and
the exact `3600`-second next-cycle repeat of service `0` by `cs1DelayOffsets`. -/
def cs1DelayedSchedule : Fin 5 → Fin 10 → ℝ := fun i j ↦
  (if i = 4 then cs1Schedule 0 j + 3600 else cs1Schedule i j) + cs1DelayOffsets i

/-- Delaying departures by `cs1DelayOffsets = ![0, 204, 507, 672, 784]` yields a feasible, safely
separated 5-service schedule whose 4-train line-occupancy timespan increases from `5820` s to
`6492` s and whose next-cycle repeat service starts at `4384` s (up from `3600` s) and finishes at
`7564` s (up from `6780` s). -/
theorem cs1DelayedSchedule_properties :
    IsFeasibleTrainSchedule cs1DelayedSchedule ∧
      IsSafelySeparated cs1DelayedSchedule ∧
      cs1Schedule 3 9 - cs1Schedule 0 0 = 5820 ∧
      cs1DelayedSchedule 3 9 - cs1DelayedSchedule 0 0 = 6492 ∧
      cs1DelayedSchedule 4 0 = 4384 ∧
      cs1DelayedSchedule 4 9 = 7564 := by
  refine ⟨fun i ↦ Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_, fun i j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cs1DelayedSchedule, cs1Schedule, cs1DelayOffsets]
  · fin_cases i <;> fin_cases j <;> norm_num [cs1DelayedSchedule, cs1Schedule, cs1DelayOffsets]
  · norm_num [cs1Schedule]
  · norm_num [cs1DelayedSchedule, cs1Schedule, cs1DelayOffsets]
  · norm_num [cs1DelayedSchedule, cs1Schedule, cs1DelayOffsets]
  · norm_num [cs1DelayedSchedule, cs1Schedule, cs1DelayOffsets]

/-- Minimal-separation 10-station timetable (in seconds) for the 4-train Glasgow–Edinburgh
shuttle. -/
def cs2MinSepTimes : Fin 4 → Fin 10 → ℝ
  | 0 => ![0, 242, 469, 793, 1403, 1681, 2083, 2378, 3019, 3180]
  | 1 => ![900, 1159, 1403, 1681, 2279, 2610, 3019, 3300, 3907, 4140]
  | 2 => ![1800, 2047, 2279, 2610, 3209, 3484, 3907, 4177, 4762, 4860]
  | 3 => ![2700, 2962, 3209, 3484, 4069, 4393, 4762, 5052, 5683, 5820]

/-- Parametric minimal-separation schedule template for 4 trains plus repeat service on the 8 key
locations `{GLQ, LNZ, CRO, FKK, PMT, LIN, HYM, EDB}`. -/
def cs2MinSepTemplate (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) : Fin 5 → Fin 8 → ℝ
  | 0 => ![0, h 0, h 1, h 2, h 3, h 4, h 5, T 0]
  | 1 => ![900, h 2, h 3, h 6, h 7, h 5, h 8, 900 + T 1]
  | 2 => ![1800, h 6, h 7, h 9, h 10, h 8, h 11, 1800 + T 2]
  | 3 => ![2700, h 9, h 10, h 0 + 3600, h 1 + 3600, h 11, h 4 + 3600, 2700 + T 3]
  | 4 => ![3600, h 0 + 3600, h 1 + 3600, h 2 + 3600, h 3 + 3600, h 4 + 3600, h 5 + 3600,
      3600 + T 0]

/-- Row-wise unfolding of the first four rows of `cs2MinSepTemplate`. -/
theorem cs2MinSepTemplate_castSucc (h : Fin 12 → ℝ) (T : Fin 4 → ℝ) (i : Fin 4) :
    cs2MinSepTemplate h T i.castSucc =
      match i with
      | 0 => ![0, h 0, h 1, h 2, h 3, h 4, h 5, T 0]
      | 1 => ![900, h 2, h 3, h 6, h 7, h 5, h 8, 900 + T 1]
      | 2 => ![1800, h 6, h 7, h 9, h 10, h 8, h 11, 1800 + T 2]
      | 3 => ![2700, h 9, h 10, h 0 + 3600, h 1 + 3600, h 11, h 4 + 3600, 2700 + T 3] := by
  fin_cases i <;> rfl

/-- `cs2MinSepTimes` is strictly increasing along every train and satisfies `IsSafelySeparated`
with exact active separation at segments `(LNZ, FKK)`, `(CRO, PMT)`, and `(LIN, HYM)`. -/
theorem cs2MinSepTimes_feasible_and_safelySeparated :
    IsFeasibleTrainSchedule cs2MinSepTimes ∧
      IsSafelySeparated cs2MinSepTimes ∧
      (∀ i : Fin 3,
        cs2MinSepTimes ⟨i.val + 1, by omega⟩ 2 = cs2MinSepTimes ⟨i.val, by omega⟩ 4 ∧
        cs2MinSepTimes ⟨i.val + 1, by omega⟩ 3 = cs2MinSepTimes ⟨i.val, by omega⟩ 5 ∧
        cs2MinSepTimes ⟨i.val + 1, by omega⟩ 6 = cs2MinSepTimes ⟨i.val, by omega⟩ 8) := by
  refine ⟨fun i ↦ Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cs2MinSepTimes]
  · fin_cases i <;> fin_cases j <;> norm_num [cs2MinSepTimes]
  · fin_cases i <;> norm_num [cs2MinSepTimes]

/-- `60`-second buffered 10-station timetable (in seconds) for the 4-train Glasgow–Edinburgh
shuttle. -/
def cs2BufferedTimes : Fin 4 → Fin 10 → ℝ
  | 0 => ![0, 268, 519, 830, 1409, 1666, 2109, 2381, 2971, 3180]
  | 1 => ![900, 1193, 1469, 1726, 2271, 2584, 3031, 3232, 3857, 4140]
  | 2 => ![1800, 2073, 2331, 2644, 3204, 3460, 3917, 4170, 4720, 4860]
  | 3 => ![2700, 2991, 3264, 3520, 4059, 4370, 4780, 4994, 5649, 5820]

/-- `cs2BufferedTimes` is strictly increasing along every train, satisfies `IsSafelySeparated`,
and maintains an exact `60`-second buffer at every active segment `(LNZ, FKK)`, `(CRO, PMT)`, and
`(LIN, HYM)`. -/
theorem cs2BufferedTimes_feasible_and_buffered :
    IsFeasibleTrainSchedule cs2BufferedTimes ∧
      IsSafelySeparated cs2BufferedTimes ∧
      (∀ i : Fin 3,
        cs2BufferedTimes ⟨i.val + 1, by omega⟩ 2 = cs2BufferedTimes ⟨i.val, by omega⟩ 4 + 60 ∧
        cs2BufferedTimes ⟨i.val + 1, by omega⟩ 3 = cs2BufferedTimes ⟨i.val, by omega⟩ 5 + 60 ∧
        cs2BufferedTimes ⟨i.val + 1, by omega⟩ 6 = cs2BufferedTimes ⟨i.val, by omega⟩ 8 + 60) := by
  refine ⟨fun i ↦ Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cs2BufferedTimes]
  · fin_cases i <;> fin_cases j <;> norm_num [cs2BufferedTimes]
  · fin_cases i <;> norm_num [cs2BufferedTimes]

end CaseStudiesOneAndTwo

end Papers.arxiv_2104_00135
