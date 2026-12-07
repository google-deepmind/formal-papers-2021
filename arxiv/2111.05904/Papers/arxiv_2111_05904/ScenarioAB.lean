module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Christian Carrizales, Nicholas Hanlon, Zachariah Fuchs, "An Optimal Engagement Zone Avoidance
   Scenario in 2-D", arXiv:2111.05904, https://arxiv.org/abs/2111.05904. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_05904.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scenarios A and B: Unconstrained and Hard-Constrained Minimum-Time Control

This module formalizes the Pontryagin minimum-principle analysis, closed-form optimal heading laws,
active engagement-zone boundary kinematics, structural arc properties, and global minimum-time
comparisons for Scenario A (unconstrained minimum-time arrival) and Scenario B (minimum-time
arrival subject to hard engagement-zone avoidance) from Weintraub et al., *An Optimal Engagement
Zone Avoidance Scenario in 2-D* (`arXiv:2111.05904v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05904.hamiltonianA`, `Papers.arxiv_2111_05904.costateMinHeading`,
  `Papers.arxiv_2111_05904.straightLineHeading`, `Papers.arxiv_2111_05904.minArrivalTimeA`,
  `Papers.arxiv_2111_05904.straightLineTrajectory`: Scenario A Hamiltonian, costate-extremal
  heading, closed-form straight-line heading and arrival time, and straight-line trajectory, proved
  globally time-optimal (`minArrivalTimeA_le_of_admissible`) and uniquely rigid among all piecewise
  admissible trajectories (`eq_straightLineTrajectory_of_admissible_minArrivalTimeA`,
  `heading_eq_straightLineHeading_of_admissible_minArrivalTimeA`).
- `Papers.arxiv_2111_05904.hamiltonianB`,
  `Papers.arxiv_2111_05904.constant_heading_and_straight_line_of_inactive_arc`,
  `Papers.arxiv_2111_05904.constant_heading_and_straight_line_of_strict_ez_exterior`: Scenario B
  multiplier-augmented Hamiltonian and proof that every inactive-constraint subinterval has
  constant costate, constant optimal heading, and straight-line state motion.
- `Papers.arxiv_2111_05904.sigma1`, `Papers.arxiv_2111_05904.ezBoundaryDiscriminant`,
  `Papers.arxiv_2111_05904.ezBoundaryHeadingPlus`,
  `Papers.arxiv_2111_05904.ezBoundaryHeadingMinus`,
  `Papers.arxiv_2111_05904.ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading`,
  `Papers.arxiv_2111_05904.ezPathConstraint_eq_zero_iff_of_sigma1_eq`: exact Cartesian linear
  trigonometric and Weierstrass half-angle reductions of the active engagement-zone boundary
  equation `ρ_max(ξ) = d`, discriminant range criterion `0 ≤ Δ ↔ d ≤ R_max`, repaired two-branch
  closed-form boundary headings, and complete degenerate-locus characterization (`σ₁ = x_T`).
- `Papers.arxiv_2111_05904.paperPrintedBoundaryHeading`,
  `Papers.arxiv_2111_05904.paperPrintedBoundaryHeading_counterexample`: formal counterexample
  showing that the printed numerator `-(σ₁ + x_T) ± √Δ` in `arXiv:2111.05904v2` fails to maintain
  `ezPathConstraint = 0` at `R_max = 10`, `x = (3, 4)ᵀ`.
- `Papers.arxiv_2111_05904.ezPathConstraint_zero_on_boundary_feedback`,
  `Papers.arxiv_2111_05904.half_Rmax_le_targetRange_of_ezAvoiding`,
  `Papers.arxiv_2111_05904.IsUCUTrajectory`, `Papers.arxiv_2111_05904.scenarioBTimeSet`,
  `Papers.arxiv_2111_05904.minArrivalTimeB`,
  `Papers.arxiv_2111_05904.minArrivalTimeA_le_minArrivalTimeB`,
  `Papers.arxiv_2111_05904.minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding`:
  active-boundary invariance, forward invariance of `{x | R_max / 2 ≤ d(x)}` under engagement-zone
  avoidance, `UCU` three-arc structure, Scenario B optimal arrival time `t_{f,B} ≥ t_{f,A}`, and
  coincidence `t_{f,B} = t_{f,A}` when the straight-line trajectory avoids the engagement zone.

## Source correspondence

Section IV.A and Section IV.B (`sec:optimal-target-vehicle-strategy`) of `arXiv:2111.05904v2`:
- Scenario A Mayer Hamiltonian, heading stationarity, and zero state-gradient costate dynamics
  (`eq:HamiltonianA1`, lines 311–336): `hamiltonianA`, `hamiltonianA_eq_coord`,
  `hamiltonianA_eq_pontryaginHamiltonian`, `hasDerivAt_hamiltonianA_heading`,
  `hamiltonianA_heading_stationary_iff`, `hasFDerivAt_hamiltonianA_state`.
- Costate-extremal heading characterization and inverse-trigonometric stationarity relations
  (`eq:OptimalControlB`, lines 327–330 and `eq:control1`, lines 387–390):
  `costateMinHeading`, `cos_costateMinHeading`, `sin_costateMinHeading`,
  `hamiltonianA_stationary_at_costateMinHeading`, `hamiltonianA_costateMinHeading_le`,
  `hamiltonianA_eq_min_iff`, `arccos_eq_arcsin_of_nonneg`, `hamiltonianA_le_at_arccos`,
  `costateMinHeading_eq_arccos_of_nonpos`.
- Closed-form Scenario A straight-line optimal heading, arrival time `t_{f,A}`, global optimality,
  and trajectory uniqueness (`eq:OptimalControlA`, lines 338–346): `straightLineHeading`,
  `straightLineHeading_eq_arctan_of_lt`, `minArrivalTimeA`, `minArrivalTimeA_eq_sqrt`,
  `straightLineTrajectory`, `isAdmissibleTrajectory_straightLineTrajectory`,
  `minArrivalTimeA_le_of_admissible`, `eq_straightLineTrajectory_of_admissible_minArrivalTimeA`,
  `heading_eq_straightLineHeading_of_admissible_minArrivalTimeA`.
- Scenario B augmented Hamiltonian and inactive-constraint straight-line theorem
  (`eq:HamiltonianB1`, `eq:HamiltonianB2`, `thm:ScenarioB1`,
  `eq:stationaryB`–`eq:costateDyn1`, lines 350–397): `hamiltonianB`,
  `hamiltonianB_zero_multiplier`, `constant_heading_and_straight_line_of_inactive_arc`,
  `constant_heading_and_straight_line_of_strict_ez_exterior`.
- Scenario B active engagement-zone boundary reduction and closed-form boundary headings
  (`thm:ScenarioB2`, `eq:rhoEqD1`–`eq:OptimControlB`, lines 399–476):
  `sigma1`, `ezPathConstraint_eq_zero_iff_linear_trig`, `ezBoundaryDiscriminant`,
  `ezBoundaryDiscriminant_nonneg_iff`, `exists_heading_ezPathConstraint_eq_zero_iff`,
  `ezPathConstraint_eq_zero_iff_half_angle_quadratic`, `ezBoundaryHeadingPlus`,
  `ezBoundaryHeadingMinus`, `ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading`,
  `ezPathConstraint_eq_zero_iff_of_sigma1_eq`.
- Scenario B structural deductions, `UCU` arc decomposition, `t_{f,B} ≥ t_{f,A}`, and straight-line
  coincidence (lines 479–493): `ezPathConstraint_zero_on_boundary_feedback`,
  `half_Rmax_le_targetRange_of_ezAvoiding`, `IsUCUTrajectory`, `scenarioBTimeSet`,
  `minArrivalTimeB`, `minArrivalTimeA_le_of_ezAvoiding`, `minArrivalTimeA_le_minArrivalTimeB`,
  `minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding`.

## Formalization notes

In Section IV.B of `arXiv:2111.05904v2`, the Weierstrass half-angle reduction of the active
engagement-zone boundary equation `x_T cos ψ_T + y_T sin ψ_T + σ₁ = 0` (`eq:simpleRhoD`)
yields `(x_T + σ₁) + 2 y_T τ + (σ₁ - x_T) τ² = 0` for `τ = tan(ψ_T / 2)` (printed with a minor
subscript typo `2 y_2 τ` in `eq:quadraticStep`). When applying the quadratic formula in
`eq:quadraticStep2` and `eq:OptimControlB` (and in the displayed statement of
`thm:ScenarioB2`, line 403), the constant term `c = σ₁ + x_T` was substituted in place of
the linear half-coefficient `b / 2 = y_T` in the leading numerator term, printing
`-(σ₁ + x_T) ± √(y_T² - (σ₁ - x_T)(σ₁ + x_T))` instead of
`-y_T ± √(y_T² - (σ₁ - x_T)(σ₁ + x_T))` over `σ₁ - x_T` (for `σ₁ ≠ x_T`). We prove the concrete
counterexample `paperPrintedBoundaryHeading_counterexample` at `R_max = 10`, `x = (3, 4)ᵀ` (where
`d = 5 ≤ R_max` and `σ₁ = 0 ≠ x_T`) and establish the sharp repaired characterization in
`ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading` together with the `σ₁ = x_T` linear case in
`ezPathConstraint_eq_zero_iff_of_sigma1_eq`.
-/

public section

namespace Papers.arxiv_2111_05904

open MeasureTheory Set

/-! ### Private trigonometric, calculus, and Hilbert-space helpers -/

private lemma eq_zero_of_cos_eq_one_of_abs_lt_two_pi {δ : ℝ} (hcos : Real.cos δ = 1)
    (hlo : -2 * Real.pi < δ) (hhi : δ < 2 * Real.pi) : δ = 0 := by
  have h2 : 2 * (δ / 2) = δ := by ring
  have hsin_sq : Real.sin (δ / 2) ^ 2 = 0 := by
    have hc := Real.cos_two_mul (δ / 2)
    rw [h2] at hc
    linarith [Real.cos_sq_add_sin_sq (δ / 2)]
  have hsin : Real.sin (δ / 2) = 0 := sq_eq_zero_iff.mp hsin_sq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := Real.sin_pos_of_pos_of_lt_pi (x := -(δ / 2)) (by linarith) (by linarith)
    rw [Real.sin_neg, hsin, neg_zero] at hs
    exact lt_irrefl 0 hs
  · have hs := Real.sin_pos_of_pos_of_lt_pi (x := δ / 2) (by linarith) (by linarith)
    exact lt_irrefl 0 (hsin ▸ hs)

private lemma eq_of_cos_sub_eq_one_admissible {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ admissibleHeadingSet) (h₂ : θ₂ ∈ admissibleHeadingSet)
    (hcos : Real.cos (θ₁ - θ₂) = 1) : θ₁ = θ₂ := by
  rw [mem_admissibleHeadingSet_iff] at h₁ h₂
  linarith [eq_zero_of_cos_eq_one_of_abs_lt_two_pi hcos (by linarith) (by linarith)]

private lemma cos_half_angle {ψT : ℝ} (hcos : Real.cos (ψT / 2) ≠ 0) :
    Real.cos ψT = (1 - Real.tan (ψT / 2) ^ 2) / (1 + Real.tan (ψT / 2) ^ 2) := by
  have h2 : ψT = 2 * (ψT / 2) := by ring
  nth_rw 1 [h2]
  rw [Real.cos_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  rw [Real.sin_sq]; ring

private lemma sin_half_angle {ψT : ℝ} (hcos : Real.cos (ψT / 2) ≠ 0) :
    Real.sin ψT = 2 * Real.tan (ψT / 2) / (1 + Real.tan (ψT / 2) ^ 2) := by
  have h2 : ψT = 2 * (ψT / 2) := by ring
  nth_rw 1 [h2]
  rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  rw [Real.sin_sq]; ring

private lemma two_mul_arctan_mem_Ioo (t : ℝ) :
    2 * Real.arctan t ∈ Set.Ioo (-Real.pi) Real.pi :=
  ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩

private lemma cos_two_mul_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hhalf : 2 * Real.arctan t / 2 = Real.arctan t := by ring
  have hcos : Real.cos (2 * Real.arctan t / 2) ≠ 0 := by
    rw [hhalf]; exact (Real.cos_arctan_pos t).ne'
  rw [cos_half_angle hcos, hhalf, Real.tan_arctan]

private lemma sin_two_mul_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hhalf : 2 * Real.arctan t / 2 = Real.arctan t := by ring
  have hcos : Real.cos (2 * Real.arctan t / 2) ≠ 0 := by
    rw [hhalf]; exact (Real.cos_arctan_pos t).ne'
  rw [sin_half_angle hcos, hhalf, Real.tan_arctan]

private lemma div_sqrt_sq_add_le_one {a b : ℝ} (ha : 0 ≤ a) (hr : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    a / Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 := by
  rw [div_le_one hr]
  have hsq : a ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [sq_abs a, abs_of_nonneg ha]

private lemma norm_smul_eq_of_norm_add_eq {a b : EuclideanSpace ℝ (Fin 2)}
    (h : ‖a + b‖ = ‖a‖ + ‖b‖) : ‖b‖ • a = ‖a‖ • b := by
  have hsq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [h]
  have hinner : inner ℝ a b = ‖a‖ * ‖b‖ := by nlinarith [norm_add_sq_real a b]
  have hdiff_sq : ‖‖b‖ • a - ‖a‖ • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg b),
      Real.norm_of_nonneg (norm_nonneg a), inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hinner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₁ t₂ : ℝ} {p : ℝ → E} (hp_cont : ContinuousOn p (Set.Icc t₁ t₂))
    (hp_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt p 0 t) :
    ∀ t ∈ Set.Icc t₁ t₂, p t = p t₁ := by
  intro t ht
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    ((Set.uIcc_of_le ht.1).symm ▸ hp_cont.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hp_deriv s ⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

/-! ### Scenario A: Unconstrained minimum-time Hamiltonian and costate extremals -/

/-- Scenario A control Hamiltonian `ℋ_A(p, ψ_T) = ⟨p, f(ψ_T)⟩` for Mayer minimum-time arrival at
constant target speed `vT`. -/
noncomputable def hamiltonianA (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  inner ℝ p (targetVelocity vT ψT)

/-- Definitional unfolding of `hamiltonianA`. -/
lemma hamiltonianA_def (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianA vT p ψT = inner ℝ p (targetVelocity vT ψT) := by rfl

/-- Cartesian coordinate expansion `p_x v_T cos ψ_T + p_y v_T sin ψ_T` of `hamiltonianA`. -/
@[simp, grind =]
lemma hamiltonianA_eq_coord (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianA vT p ψT = p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT := by
  rw [hamiltonianA_def, inner_targetVelocity]

/-- Wrapping the heading angle into `(-π, π]` preserves `hamiltonianA`. -/
lemma hamiltonianA_wrapHeading (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianA vT p (wrapHeading ψT) = hamiltonianA vT p ψT := by
  rw [hamiltonianA_def, hamiltonianA_def, targetVelocity_wrapHeading]

/-- Identification of `hamiltonianA` with `Dynamics.pontryaginHamiltonian` for zero Lagrangian
running cost. -/
lemma hamiltonianA_eq_pontryaginHamiltonian (vT t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianA vT p ψT = Dynamics.pontryaginHamiltonian (fun _ _ u ↦ targetVelocity vT u)
      (fun _ _ _ ↦ 0) t x p ψT := by
  rw [hamiltonianA_def, Dynamics.pontryaginHamiltonian_apply, zero_add]

/-- Partial derivative `∂ℋ_A / ∂ψ_T = -p_x v_T sin ψ_T + p_y v_T cos ψ_T` of `hamiltonianA` with
respect to the heading control `ψT`. -/
lemma hasDerivAt_hamiltonianA_heading (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasDerivAt (hamiltonianA vT p) (-p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT) ψT := by
  rw [funext (hamiltonianA_eq_coord vT p)]
  convert ((Real.hasDerivAt_cos ψT).const_mul (p 0 * vT)).add
    ((Real.hasDerivAt_sin ψT).const_mul (p 1 * vT)) using 1; ring

/-- For nonzero target speed `vT ≠ 0`, the heading stationarity condition `∂ℋ_A / ∂ψ_T = 0` is
equivalent to `-p_x sin ψ_T + p_y cos ψ_T = 0`. -/
lemma hamiltonianA_heading_stationary_iff {vT : ℝ} (hv : vT ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    -p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT = 0 ↔
      -p 0 * Real.sin ψT + p 1 * Real.cos ψT = 0 := by
  have hfac : -p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT =
      vT * (-p 0 * Real.sin ψT + p 1 * Real.cos ψT) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hv]

/-- Because `hamiltonianA` does not depend explicitly on the state vector `x`, its Fréchet
derivative with respect to `x` vanishes identically. -/
lemma hasFDerivAt_hamiltonianA_state (vT : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ hamiltonianA vT p ψT)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
  hasFDerivAt_const (hamiltonianA vT p ψT) x

/-- Any costate trajectory `p : ℝ → EuclideanSpace ℝ (Fin 2)` satisfying the zero-state-gradient
adjoint equation `ṗ(t) = 0` on `[t₁, t₂]` is constant across `[t₁, t₂]`. -/
lemma costate_eq_const_of_hasDerivAt_zero {t₁ t₂ : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt p 0 t) : ∀ t ∈ Set.Icc t₁ t₂, p t = p t₁ :=
  eq_const_of_hasDerivAt_zero (fun t ht ↦ (hp_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hp_deriv t (Set.Ioo_subset_Icc_self ht))

/-- Admissible heading angle `wrapHeading (losAngle (-p)) ∈ (-π, π]` pointing opposite to the
costate vector `p`, which globally minimizes `hamiltonianA vT p` for `0 < vT`. -/
noncomputable def costateMinHeading (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  wrapHeading (losAngle (-p))

/-- Definitional unfolding of `costateMinHeading`. -/
lemma costateMinHeading_def (p : EuclideanSpace ℝ (Fin 2)) :
    costateMinHeading p = wrapHeading (losAngle (-p)) := by rfl

/-- `costateMinHeading p` always lies in `admissibleHeadingSet = (-π, π]`. -/
lemma costateMinHeading_mem_admissibleHeadingSet (p : EuclideanSpace ℝ (Fin 2)) :
    costateMinHeading p ∈ admissibleHeadingSet := by
  rw [costateMinHeading_def]; exact wrapHeading_mem_admissibleHeadingSet (losAngle (-p))

/-- Cosine of `costateMinHeading p` for any nonzero costate `p ≠ 0`. -/
lemma cos_costateMinHeading {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    Real.cos (costateMinHeading p) = -p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [costateMinHeading_def, cos_wrapHeading, cos_losAngle (neg_ne_zero.mpr hp),
    targetRange_eq_norm, norm_neg, norm_eq_sqrt_coord]; simp

/-- Sine of `costateMinHeading p` for any nonzero costate `p ≠ 0`. -/
lemma sin_costateMinHeading {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    Real.sin (costateMinHeading p) = -p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [costateMinHeading_def, sin_wrapHeading, sin_losAngle (neg_ne_zero.mpr hp),
    targetRange_eq_norm, norm_neg, norm_eq_sqrt_coord]; simp

/-- Value `-vT * ‖p‖` of `hamiltonianA vT p` at `costateMinHeading p`. -/
lemma hamiltonianA_costateMinHeading (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianA vT p (costateMinHeading p) = -vT * ‖p‖ := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [hamiltonianA_eq_coord, cos_costateMinHeading hp, sin_costateMinHeading hp,
      ← norm_eq_sqrt_coord]
    field_simp [hpos.ne']
    rw [norm_sq_eq_coord]; ring

/-- `costateMinHeading p` satisfies the first-order heading stationarity condition
`∂ℋ_A / ∂ψ_T = 0`. -/
lemma hamiltonianA_stationary_at_costateMinHeading (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    -p 0 * vT * Real.sin (costateMinHeading p) + p 1 * vT * Real.cos (costateMinHeading p) = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [sin_costateMinHeading hp, cos_costateMinHeading hp]; ring

/-- Global Pontryagin minimization of `hamiltonianA vT p` at `costateMinHeading p` for `0 ≤ vT`. -/
lemma hamiltonianA_costateMinHeading_le {vT : ℝ} (hv : 0 ≤ vT)
    (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianA vT p (costateMinHeading p) ≤ hamiltonianA vT p ψT := by
  rw [hamiltonianA_costateMinHeading, hamiltonianA_def]
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm p (targetVelocity vT ψT))
  rw [norm_targetVelocity_of_nonneg hv] at hcs
  linarith

/-- For `0 < vT` and `p ≠ 0`, `costateMinHeading p` is the unique minimizer of `hamiltonianA vT p`
in `admissibleHeadingSet = (-π, π]`. -/
lemma hamiltonianA_eq_min_iff {vT : ℝ} (hv : 0 < vT) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0)
    {ψT : ℝ} (hψ : ψT ∈ admissibleHeadingSet) :
    hamiltonianA vT p ψT = hamiltonianA vT p (costateMinHeading p) ↔
      ψT = costateMinHeading p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hp0 : p 0 = -‖p‖ * Real.cos (costateMinHeading p) := by
    rw [cos_costateMinHeading hp, ← norm_eq_sqrt_coord]; field_simp [hnorm_pos.ne']
  have hp1 : p 1 = -‖p‖ * Real.sin (costateMinHeading p) := by
    rw [sin_costateMinHeading hp, ← norm_eq_sqrt_coord]; field_simp [hnorm_pos.ne']
  rw [hamiltonianA_eq_coord, hamiltonianA_costateMinHeading, hp0, hp1] at heq
  have hcos_sub : Real.cos (ψT - costateMinHeading p) = 1 := by
    have htrig := Real.cos_sub ψT (costateMinHeading p)
    have hlin : vT * ‖p‖ * Real.cos (ψT - costateMinHeading p) = vT * ‖p‖ * 1 := by
      linear_combination vT * ‖p‖ * htrig - heq
    exact mul_left_cancel₀ (mul_pos hv hnorm_pos).ne' hlin
  exact eq_of_cos_sub_eq_one_admissible hψ (costateMinHeading_mem_admissibleHeadingSet p) hcos_sub

/-- Unsigned first-quadrant inverse-trigonometric identity
`arccos (p_x / √(p_x² + p_y²)) = arcsin (p_y / √(p_x² + p_y²))` when `p ≠ 0`, `0 ≤ p_x`, and
`0 ≤ p_y`. -/
lemma arccos_eq_arcsin_of_nonneg {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0)
    (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) :
    Real.arccos (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) =
      Real.arcsin (p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) := by
  have hr_pos : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) :=
    norm_eq_sqrt_coord p ▸ norm_pos_iff.mpr hp
  rw [Real.arccos_eq_arcsin (div_nonneg hp0 hr_pos.le)]
  congr 1
  have hrad : 1 - (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 =
      (p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ^ 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
    field_simp [hr_pos.ne']; linarith
  rw [hrad, Real.sqrt_sq (div_nonneg hp1 hr_pos.le)]

/-- For a nonzero first-quadrant costate (`p ≠ 0`, `0 ≤ p_x`, `0 ≤ p_y`) and `0 ≤ vT`, the angle
`arccos (p_x / √(p_x² + p_y²))` is a stationary point that globally maximizes `hamiltonianA vT p`.
-/
lemma hamiltonianA_le_at_arccos {vT : ℝ} (hv : 0 ≤ vT) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ 0) (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1) (ψT : ℝ) :
    hamiltonianA vT p ψT ≤
      hamiltonianA vT p (Real.arccos (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) ∧
    -p 0 * vT * Real.sin (Real.arccos (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) +
        p 1 * vT * Real.cos (Real.arccos (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) = 0 := by
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hr_eq : r = ‖p‖ := (norm_eq_sqrt_coord p).symm
  have hr_pos : 0 < r := hr_eq ▸ norm_pos_iff.mpr hp
  have hcos : Real.cos (Real.arccos (p 0 / r)) = p 0 / r :=
    Real.cos_arccos (by linarith [div_nonneg hp0 hr_pos.le]) (div_sqrt_sq_add_le_one hp0 hr_pos)
  have hsin : Real.sin (Real.arccos (p 0 / r)) = p 1 / r := by
    rw [arccos_eq_arcsin_of_nonneg hp hp0 hp1]
    have hr' : 0 < Real.sqrt (p 1 ^ 2 + p 0 ^ 2) := by rw [add_comm]; exact hr_pos
    have hle : p 1 / r ≤ 1 := by
      simpa only [r, add_comm (p 1 ^ 2)] using div_sqrt_sq_add_le_one hp1 hr'
    exact Real.sin_arcsin (by linarith [div_nonneg hp1 hr_pos.le]) hle
  refine ⟨?_, by rw [hsin, hcos]; ring⟩
  have hval : hamiltonianA vT p (Real.arccos (p 0 / r)) = vT * ‖p‖ := by
    rw [hamiltonianA_eq_coord, hcos, hsin, ← hr_eq]
    field_simp [hr_pos.ne']; rw [hr_eq, norm_sq_eq_coord]
  rw [hval, hamiltonianA_def]
  have hcs := le_of_abs_le (abs_real_inner_le_norm p (targetVelocity vT ψT))
  rw [norm_targetVelocity_of_nonneg hv] at hcs
  linarith

/-- When `p ≠ 0`, `p_x ≤ 0`, and `p_y ≤ 0`, the minimizing heading `costateMinHeading p` reduces
to `arccos (-p_x / √(p_x² + p_y²)) = arcsin (-p_y / √(p_x² + p_y²))`. -/
lemma costateMinHeading_eq_arccos_of_nonpos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0)
    (hp0 : p 0 ≤ 0) (hp1 : p 1 ≤ 0) :
    costateMinHeading p = Real.arccos (-p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) ∧
      Real.arccos (-p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) =
        Real.arcsin (-p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) := by
  have harc := arccos_eq_arcsin_of_nonneg (neg_ne_zero.mpr hp)
    (by simp [hp0] : 0 ≤ (-p) 0) (by simp [hp1] : 0 ≤ (-p) 1)
  simp only [PiLp.neg_apply, neg_sq] at harc
  refine ⟨?_, harc⟩
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  set θ := Real.arccos (-p 0 / r)
  have hθ_adm : θ ∈ admissibleHeadingSet :=
    mem_admissibleHeadingSet_iff.mpr ⟨by linarith [Real.arccos_nonneg (-p 0 / r), Real.pi_pos],
      Real.arccos_le_pi _⟩
  symm
  refine (hamiltonianA_eq_min_iff one_pos hp hθ_adm).mp ?_
  have hr_eq : r = ‖p‖ := (norm_eq_sqrt_coord p).symm
  have hr_pos : 0 < r := hr_eq ▸ norm_pos_iff.mpr hp
  have hr0 : 0 < Real.sqrt ((-p 0) ^ 2 + p 1 ^ 2) := by simpa only [neg_sq] using hr_pos
  have hr1 : 0 < Real.sqrt ((-p 1) ^ 2 + p 0 ^ 2) := by
    simpa only [neg_sq, add_comm (p 1 ^ 2)] using hr_pos
  have hcos : Real.cos θ = -p 0 / r := by
    refine Real.cos_arccos (by linarith [div_nonneg (neg_nonneg.mpr hp0) hr_pos.le]) ?_
    simpa only [r, neg_sq] using div_sqrt_sq_add_le_one (neg_nonneg.mpr hp0) hr0
  have hsin : Real.sin θ = -p 1 / r := by
    rw [show θ = Real.arcsin (-p 1 / r) from harc]
    refine Real.sin_arcsin (by linarith [div_nonneg (neg_nonneg.mpr hp1) hr_pos.le]) ?_
    simpa only [r, neg_sq, add_comm (p 1 ^ 2)] using div_sqrt_sq_add_le_one (neg_nonneg.mpr hp1) hr1
  rw [hamiltonianA_eq_coord, hamiltonianA_costateMinHeading, hcos, hsin, ← hr_eq]
  field_simp [hr_pos.ne']
  rw [hr_eq, norm_sq_eq_coord]; ring

/-! ### Scenario A: Closed-form straight-line control, arrival time, and global rigidity -/

/-- Scenario A closed-form straight-line heading `ψ_T^* ∈ (-π, π]` from initial position `x₀` to
desired terminal position `xf`. -/
noncomputable def straightLineHeading (x₀ xf : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  wrapHeading (losAngle (xf - x₀))

/-- Definitional unfolding of `straightLineHeading`. -/
lemma straightLineHeading_def (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    straightLineHeading x₀ xf = wrapHeading (losAngle (xf - x₀)) := by rfl

/-- `straightLineHeading x₀ xf` belongs to `admissibleHeadingSet = (-π, π]`. -/
lemma straightLineHeading_mem_admissibleHeadingSet (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    straightLineHeading x₀ xf ∈ admissibleHeadingSet := by
  rw [straightLineHeading_def]; exact wrapHeading_mem_admissibleHeadingSet (losAngle (xf - x₀))

/-- `straightLineHeading x₀ xf` coincides with the Pontryagin minimizing heading
`costateMinHeading (x₀ - xf)`. -/
lemma straightLineHeading_eq_costateMinHeading (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    straightLineHeading x₀ xf = costateMinHeading (x₀ - xf) := by
  rw [straightLineHeading_def, costateMinHeading_def, neg_sub]

/-- When `x₀ 0 < xf 0`, `straightLineHeading x₀ xf` reduces to the principal-branch formula
`arctan ((y_f - y_0) / (x_f - x_0))`. -/
lemma straightLineHeading_eq_arctan_of_lt {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (hx : x₀ 0 < xf 0) :
    straightLineHeading x₀ xf = Real.arctan ((xf 1 - x₀ 1) / (xf 0 - x₀ 0)) := by
  have hpos : 0 < (xf - x₀) 0 := by simp [hx]
  rw [straightLineHeading_def, losAngle_eq_arctan_of_pos hpos]
  have hadm : Real.arctan (((xf - x₀) 1) / ((xf - x₀) 0)) ∈ admissibleHeadingSet :=
    mem_admissibleHeadingSet_iff.mpr
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (((xf - x₀) 1) / ((xf - x₀) 0)), Real.pi_pos],
        (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])⟩
  rw [wrapHeading_eq_self hadm]; simp

/-- Cosine of `straightLineHeading x₀ xf` for distinct endpoints `x₀ ≠ xf`. -/
lemma cos_straightLineHeading {x₀ xf : EuclideanSpace ℝ (Fin 2)} (hne : x₀ ≠ xf) :
    Real.cos (straightLineHeading x₀ xf) = (xf 0 - x₀ 0) / dist x₀ xf := by
  rw [straightLineHeading_def, cos_wrapHeading, cos_losAngle (sub_ne_zero.mpr hne.symm),
    targetRange_eq_norm, ← dist_eq_norm, dist_comm]
  simp

/-- Sine of `straightLineHeading x₀ xf` for distinct endpoints `x₀ ≠ xf`. -/
lemma sin_straightLineHeading {x₀ xf : EuclideanSpace ℝ (Fin 2)} (hne : x₀ ≠ xf) :
    Real.sin (straightLineHeading x₀ xf) = (xf 1 - x₀ 1) / dist x₀ xf := by
  rw [straightLineHeading_def, sin_wrapHeading, sin_losAngle (sub_ne_zero.mpr hne.symm),
    targetRange_eq_norm, ← dist_eq_norm, dist_comm]
  simp

/-- Scaling `targetVelocity vT (straightLineHeading x₀ xf)` by `dist x₀ xf` recovers
`vT • (xf - x₀)` unconditionally (including `x₀ = xf`). -/
lemma dist_smul_targetVelocity_straightLineHeading (vT : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    dist x₀ xf • targetVelocity vT (straightLineHeading x₀ xf) = vT • (xf - x₀) := by
  have hd : dist x₀ xf = targetRange (xf - x₀) := by
    rw [targetRange_eq_norm, ← dist_eq_norm, dist_comm]
  refine ext_vec2 ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul, targetVelocity_zero, straightLineHeading_def,
      cos_wrapHeading, hd, PiLp.sub_apply]
    calc targetRange (xf - x₀) * (vT * Real.cos (losAngle (xf - x₀)))
        = vT * (targetRange (xf - x₀) * Real.cos (losAngle (xf - x₀))) := by ring
      _ = vT * (xf 0 - x₀ 0) := by rw [targetRange_mul_cos_losAngle]; simp
  · simp only [PiLp.smul_apply, smul_eq_mul, targetVelocity_one, straightLineHeading_def,
      sin_wrapHeading, hd, PiLp.sub_apply]
    calc targetRange (xf - x₀) * (vT * Real.sin (losAngle (xf - x₀)))
        = vT * (targetRange (xf - x₀) * Real.sin (losAngle (xf - x₀))) := by ring
      _ = vT * (xf 1 - x₀ 1) := by rw [targetRange_mul_sin_losAngle]; simp

/-- Scenario A minimum arrival time `t_{f,A} = dist x₀ xf / vT`. -/
noncomputable def minArrivalTimeA (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist x₀ xf / vT

/-- Definitional unfolding of `minArrivalTimeA`. -/
lemma minArrivalTimeA_def (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    minArrivalTimeA vT x₀ xf = dist x₀ xf / vT := by rfl

/-- Cartesian distance-over-speed formula `√((x_f - x_0)² + (y_f - y_0)²) / v_T` for
`minArrivalTimeA`. -/
lemma minArrivalTimeA_eq_sqrt (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    minArrivalTimeA vT x₀ xf = Real.sqrt ((xf 0 - x₀ 0) ^ 2 + (xf 1 - x₀ 1) ^ 2) / vT := by
  rw [minArrivalTimeA_def, dist_comm, dist_eq_sqrt_coord]

/-- Nonnegativity of `minArrivalTimeA` for `0 ≤ vT`. -/
lemma minArrivalTimeA_nonneg {vT : ℝ} (hv : 0 ≤ vT) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minArrivalTimeA vT x₀ xf := by
  rw [minArrivalTimeA_def]; exact div_nonneg dist_nonneg hv

/-- At coinciding endpoints `x₀ = xf`, `minArrivalTimeA` vanishes. -/
@[simp]
lemma minArrivalTimeA_self (vT : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    minArrivalTimeA vT x₀ x₀ = 0 := by
  rw [minArrivalTimeA_def, dist_self, zero_div]

/-- For positive speed `0 < vT`, `minArrivalTimeA vT x₀ xf` is strictly positive if and only if
`x₀ ≠ xf`. -/
lemma minArrivalTimeA_pos_iff {vT : ℝ} (hv : 0 < vT) {x₀ xf : EuclideanSpace ℝ (Fin 2)} :
    0 < minArrivalTimeA vT x₀ xf ↔ x₀ ≠ xf := by
  rw [minArrivalTimeA_def, div_pos_iff_of_pos_right hv, dist_pos]

/-- Scenario A straight-line state trajectory `x(t) = x₀ + t • targetVelocity vT ψ_T^*` from `x₀`
toward `xf`. -/
noncomputable def straightLineTrajectory (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x₀ + t • targetVelocity vT (straightLineHeading x₀ xf)

/-- Definitional unfolding of `straightLineTrajectory`. -/
@[grind =]
lemma straightLineTrajectory_def (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    straightLineTrajectory vT x₀ xf t =
      x₀ + t • targetVelocity vT (straightLineHeading x₀ xf) := by rfl

/-- Initial position `straightLineTrajectory vT x₀ xf 0 = x₀`. -/
@[simp]
lemma straightLineTrajectory_zero (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    straightLineTrajectory vT x₀ xf 0 = x₀ := by
  rw [straightLineTrajectory_def, zero_smul, add_zero]

/-- For `0 < vT`, `straightLineTrajectory vT x₀ xf` reaches `xf` at `minArrivalTimeA vT x₀ xf`. -/
@[simp]
lemma straightLineTrajectory_minArrivalTimeA {vT : ℝ} (hv : 0 < vT)
    (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    straightLineTrajectory vT x₀ xf (minArrivalTimeA vT x₀ xf) = xf := by
  rw [straightLineTrajectory_def, minArrivalTimeA_def, div_eq_inv_mul, mul_smul,
    dist_smul_targetVelocity_straightLineHeading, inv_smul_smul₀ hv.ne', add_sub_cancel]

/-- Time derivative of `straightLineTrajectory` at every `t : ℝ`. -/
lemma hasDerivAt_straightLineTrajectory (vT : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (straightLineTrajectory vT x₀ xf)
      (targetVelocity vT (straightLineHeading x₀ xf)) t := by
  rw [funext (straightLineTrajectory_def vT x₀ xf)]
  simpa using ((hasDerivAt_id t).smul_const
    (targetVelocity vT (straightLineHeading x₀ xf))).const_add x₀

/-- For `0 < vT`, `straightLineTrajectory` with constant control `straightLineHeading x₀ xf` is an
admissible target trajectory on `[0, minArrivalTimeA vT x₀ xf]`. -/
theorem isAdmissibleTrajectory_straightLineTrajectory {vT : ℝ} (hv : 0 < vT)
    (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleTrajectory vT (minArrivalTimeA vT x₀ xf) x₀ xf
      (straightLineTrajectory vT x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := by
  rw [isAdmissibleTrajectory_iff]
  exact ⟨minArrivalTimeA_nonneg hv.le x₀ xf, straightLineTrajectory_zero vT x₀ xf,
    mem_terminalSet_iff.mpr (straightLineTrajectory_minArrivalTimeA hv x₀ xf),
    fun t _ ↦ (hasDerivAt_straightLineTrajectory vT x₀ xf t).continuousAt.continuousWithinAt,
    fun _ _ ↦ straightLineHeading_mem_admissibleHeadingSet x₀ xf,
    intervalIntegrable_const, ⟨∅, fun t _ ↦ hasDerivAt_straightLineTrajectory vT x₀ xf t⟩⟩

/-- Subinterval displacement bound `‖x b - x a‖ ≤ vT * (b - a)` along any admissible trajectory at
speed `0 ≤ vT`. -/
lemma norm_sub_le_of_admissible {vT tf a b : ℝ} (hv : 0 ≤ vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tf) :
    ‖x b - x a‖ ≤ vT * (b - a) := by
  obtain ⟨-, -, -, hcont, -, hint, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  have hint_ab : IntervalIntegrable (fun s ↦ targetVelocity vT (ψT s)) volume a b :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc ha hb)
  have hftc : ∫ s in a..b, targetVelocity vT (ψT s) = x b - x a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      ((Set.uIcc_of_le hab).symm ▸ hcont.mono (Set.Icc_subset_Icc ha hb)) ?_ hint_ab
    rw [min_eq_left hab, max_eq_right hab]
    exact fun s hs ↦ hderiv s ⟨⟨lt_of_le_of_lt ha hs.1.1, lt_of_lt_of_le hs.1.2 hb⟩, hs.2⟩
  rw [← hftc]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := vT)
    (f := fun s ↦ targetVelocity vT (ψT s)) fun s _ ↦ (norm_targetVelocity_of_nonneg hv (ψT s)).le
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm

/-- **Global minimum-time optimality for Scenario A.** Every admissible trajectory from `x₀` to
`xf` at speed `0 < vT` has terminal time `tf ≥ minArrivalTimeA vT x₀ xf`. -/
theorem minArrivalTimeA_le_of_admissible {vT tf : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT) :
    minArrivalTimeA vT x₀ xf ≤ tf := by
  rw [minArrivalTimeA_def, div_le_iff₀ hv]
  have hbound := norm_sub_le_of_admissible hv.le hadm le_rfl hadm.nonneg_tf le_rfl
  rwa [hadm.init_eq, hadm.term_eq, sub_zero, ← dist_eq_norm, dist_comm, mul_comm] at hbound

/-- Scenario A cost optimality `costA (minArrivalTimeA vT x₀ xf) ≤ costA tf` among all admissible
trajectories. -/
theorem costA_minArrivalTimeA_le_of_admissible {vT tf : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT) :
    costA (minArrivalTimeA vT x₀ xf) ≤ costA tf := by
  rw [costA_eq, costA_eq]; exact minArrivalTimeA_le_of_admissible hv hadm

/-- **Scenario A trajectory uniqueness (state rigidity).** Any admissible trajectory reaching `xf`
from `x₀` in minimum time `minArrivalTimeA vT x₀ xf` coincides identically with
`straightLineTrajectory vT x₀ xf` on `[0, minArrivalTimeA vT x₀ xf]`. -/
theorem eq_straightLineTrajectory_of_admissible_minArrivalTimeA {vT : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT (minArrivalTimeA vT x₀ xf) x₀ xf x ψT) :
    ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf), x t = straightLineTrajectory vT x₀ xf t := by
  set T := minArrivalTimeA vT x₀ xf
  intro t ht
  by_cases hne : x₀ = xf
  · subst hne
    have hT : T = 0 := minArrivalTimeA_self vT x₀
    rw [le_antisymm (hT ▸ ht.2) ht.1, hadm.init_eq, straightLineTrajectory_zero]
  · have hT_pos : 0 < T := (minArrivalTimeA_pos_iff hv).mpr hne
    have hvT_dist : dist x₀ xf = vT * T := by
      dsimp only [T]; rw [minArrivalTimeA_def]; field_simp [hv.ne']
    set a := x t - x₀
    set b := xf - x t
    have hab_sum : a + b = xf - x₀ := sub_add_sub_cancel' (x t) x₀ xf
    have ha_le : ‖a‖ ≤ vT * t := by
      simpa [a, hadm.init_eq] using norm_sub_le_of_admissible hv.le hadm le_rfl ht.1 ht.2
    have hb_le : ‖b‖ ≤ vT * (T - t) := by
      simpa [b, hadm.term_eq] using norm_sub_le_of_admissible hv.le hadm ht.1 ht.2 le_rfl
    have hsum_norm : ‖a + b‖ = vT * t + vT * (T - t) := by
      rw [hab_sum, ← dist_eq_norm, dist_comm, hvT_dist]; ring
    have htri := norm_add_le a b
    have ha_eq : ‖a‖ = vT * t := by linarith
    have hcol := norm_smul_eq_of_norm_add_eq (a := a) (b := b) (by linarith)
    have hlin : (‖a‖ + ‖b‖) • a = ‖a‖ • (a + b) := by
      rw [add_smul, smul_add, hcol, add_comm]
    have hsum_ab : ‖a‖ + ‖b‖ = vT * T := by linarith
    rw [hsum_ab, ha_eq, hab_sum] at hlin
    have hvel : (vT * t) • (xf - x₀) =
        (vT * T) • (t • targetVelocity vT (straightLineHeading x₀ xf)) := by
      calc (vT * t) • (xf - x₀)
          = t • (vT • (xf - x₀)) := by rw [mul_comm vT t, mul_smul]
        _ = t • (dist x₀ xf • targetVelocity vT (straightLineHeading x₀ xf)) := by
          rw [dist_smul_targetVelocity_straightLineHeading]
        _ = (vT * T) • (t • targetVelocity vT (straightLineHeading x₀ xf)) := by
          rw [hvT_dist, smul_smul, smul_smul, mul_comm]
    rw [hvel] at hlin
    have ha_vel : a = t • targetVelocity vT (straightLineHeading x₀ xf) :=
      smul_right_inj (mul_pos hv hT_pos).ne' |>.mp hlin
    rw [straightLineTrajectory_def, ← ha_vel]; simp [a]

/-- **Scenario A control uniqueness.** Along any minimum-time admissible trajectory on
`[0, minArrivalTimeA vT x₀ xf]`, the heading control `ψT t` equals `straightLineHeading x₀ xf` at
every interior differentiability point `t ∈ (0, minArrivalTimeA vT x₀ xf) \ F`. -/
theorem heading_eq_straightLineHeading_of_admissible_minArrivalTimeA {vT : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT (minArrivalTimeA vT x₀ xf) x₀ xf x ψT) :
    ∃ F : Finset ℝ,
      ∀ t ∈ Set.Ioo 0 (minArrivalTimeA vT x₀ xf) \ (F : Set ℝ),
        ψT t = straightLineHeading x₀ xf := by
  have hstate := eq_straightLineTrajectory_of_admissible_minArrivalTimeA hv hadm
  obtain ⟨-, -, -, -, hψ_adm, -, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  refine ⟨F, fun t ht ↦ ?_⟩
  have hev : x =ᶠ[nhds t] straightLineTrajectory vT x₀ xf :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Icc 0 (minArrivalTimeA vT x₀ xf), Icc_mem_nhds ht.1.1 ht.1.2, hstate⟩
  have hvel_eq : targetVelocity vT (ψT t) = targetVelocity vT (straightLineHeading x₀ xf) :=
    (hderiv t ht).unique ((hasDerivAt_straightLineTrajectory vT x₀ xf t).congr_of_eventuallyEq hev)
  have hcos_eq : Real.cos (ψT t) = Real.cos (straightLineHeading x₀ xf) := by
    have h0 := congrArg (· 0) hvel_eq; simp only [targetVelocity_zero] at h0
    exact mul_left_cancel₀ hv.ne' h0
  have hsin_eq : Real.sin (ψT t) = Real.sin (straightLineHeading x₀ xf) := by
    have h1 := congrArg (· 1) hvel_eq; simp only [targetVelocity_one] at h1
    exact mul_left_cancel₀ hv.ne' h1
  have hcos_sub : Real.cos (ψT t - straightLineHeading x₀ xf) = 1 := by
    rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  exact eq_of_cos_sub_eq_one_admissible
    (hψ_adm t (Set.Ioo_subset_Icc_self ht.1))
    (straightLineHeading_mem_admissibleHeadingSet x₀ xf) hcos_sub

/-! ### Scenario B: Multiplier-augmented Hamiltonian and straight-line inactive arcs -/

/-- Scenario B multiplier-augmented control Hamiltonian
`ℋ_B(x, p, ψ_T, μ) = ⟨p, f(ψ_T)⟩ + μ c(x, ψ_T)` with path-constraint multiplier `μ`. -/
noncomputable def hamiltonianB (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT μ : ℝ) : ℝ :=
  inner ℝ p (targetVelocity vT ψT) + μ * ezPathConstraint Rmax x ψT

/-- Definitional unfolding of `hamiltonianB`. -/
lemma hamiltonianB_def (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT μ : ℝ) :
    hamiltonianB vT Rmax x p ψT μ =
      inner ℝ p (targetVelocity vT ψT) + μ * ezPathConstraint Rmax x ψT := by rfl

/-- Pointwise evaluation of `hamiltonianB`. -/
@[grind =]
lemma hamiltonianB_apply (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT μ : ℝ) :
    hamiltonianB vT Rmax x p ψT μ =
      inner ℝ p (targetVelocity vT ψT) + μ * ezPathConstraint Rmax x ψT := by rfl

/-- Explicit coordinate expansion of `hamiltonianB`. -/
lemma hamiltonianB_eq_coord (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT μ : ℝ) :
    hamiltonianB vT Rmax x p ψT μ =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        μ * (ezMaxRange Rmax (bearingAngle x ψT) - targetRange x) := by
  rw [hamiltonianB_def, inner_targetVelocity, ezPathConstraint_def]

/-- When the path-constraint multiplier vanishes (`μ = 0`), `hamiltonianB` reduces to
`hamiltonianA`. -/
@[simp, grind =]
lemma hamiltonianB_zero_multiplier (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianB vT Rmax x p ψT 0 = hamiltonianA vT p ψT := by
  rw [hamiltonianB_def, hamiltonianA_def, zero_mul, add_zero]

/-- Wrapping the heading angle into `(-π, π]` preserves `hamiltonianB`. -/
@[simp]
lemma hamiltonianB_wrapHeading (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT μ : ℝ) :
    hamiltonianB vT Rmax x p (wrapHeading ψT) μ = hamiltonianB vT Rmax x p ψT μ := by
  rw [hamiltonianB_def, hamiltonianB_def, targetVelocity_wrapHeading, ezPathConstraint_wrapHeading]

/-- Under complementary slackness `μ * ezPathConstraint Rmax x ψT = 0`, `hamiltonianB` agrees in
value with `hamiltonianA`. -/
lemma hamiltonianB_eq_hamiltonianA_of_compl (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2))
    {ψT μ : ℝ} (hcompl : μ * ezPathConstraint Rmax x ψT = 0) :
    hamiltonianB vT Rmax x p ψT μ = hamiltonianA vT p ψT := by
  rw [hamiltonianB_def, hamiltonianA_def, hcompl, add_zero]

/-- **Straight-line optimality on inactive engagement-zone subintervals.** On any subinterval
`[t₁, t₂]` where the constraint multiplier vanishes (`μ t = 0`), the costate satisfies `ṗ(t) = 0`
with `p t₁ ≠ 0`, and `ψT t ∈ (-π, π]` minimizes `hamiltonianB` at speed `0 < vT`, the costate `p`
is constant, the optimal heading `ψT t = costateMinHeading (p t₁)` is constant, and the state
trajectory `x` follows a straight line. -/
theorem constant_heading_and_straight_line_of_inactive_arc {vT Rmax t₁ t₂ : ℝ} (hv : 0 < vT)
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT μ : ℝ → ℝ}
    (hμ : ∀ t ∈ Set.Icc t₁ t₂, μ t = 0) (hp_ne : p t₁ ≠ 0)
    (hp_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt p 0 t)
    (hψ_adm : ∀ t ∈ Set.Icc t₁ t₂, ψT t ∈ admissibleHeadingSet)
    (hmin : ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ admissibleHeadingSet,
      hamiltonianB vT Rmax (x t) (p t) (ψT t) (μ t) ≤
        hamiltonianB vT Rmax (x t) (p t) u (μ t))
    (hx_cont : ContinuousOn x (Set.Icc t₁ t₂))
    (hx_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt x (targetVelocity vT (ψT t)) t) :
    ∀ t ∈ Set.Icc t₁ t₂,
      p t = p t₁ ∧ ψT t = costateMinHeading (p t₁) ∧
        x t = x t₁ + (t - t₁) • targetVelocity vT (costateMinHeading (p t₁)) := by
  have hp_const := costate_eq_const_of_hasDerivAt_zero hp_deriv
  have hψ_const : ∀ s ∈ Set.Icc t₁ t₂, ψT s = costateMinHeading (p t₁) := by
    intro s hs
    have hle := hmin s hs (costateMinHeading (p t₁)) (costateMinHeading_mem_admissibleHeadingSet _)
    rw [hμ s hs, hp_const s hs, hamiltonianB_zero_multiplier, hamiltonianB_zero_multiplier] at hle
    exact (hamiltonianA_eq_min_iff hv hp_ne (hψ_adm s hs)).mp
      (le_antisymm hle (hamiltonianA_costateMinHeading_le hv.le (p t₁) (ψT s)))
  intro t ht
  refine ⟨hp_const t ht, hψ_const t ht, ?_⟩
  set v₀ := targetVelocity vT (costateMinHeading (p t₁))
  have hftc : ∫ _s in t₁..t, v₀ = x t - x t₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      ((Set.uIcc_of_le ht.1).symm ▸ hx_cont.mono (Set.Icc_subset_Icc_right ht.2)) ?_
      intervalIntegrable_const
    rw [min_eq_left ht.1, max_eq_right ht.1]
    intro s hs
    have hs_oo : s ∈ Set.Ioo t₁ t₂ := ⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩
    simpa only [hψ_const s (Set.Ioo_subset_Icc_self hs_oo)] using hx_deriv s hs_oo
  rw [intervalIntegral.integral_const] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Corollary of `constant_heading_and_straight_line_of_inactive_arc` under strict engagement-zone
exteriority `ezPathConstraint Rmax (x t) (ψT t) < 0` and complementary slackness
`μ t * ezPathConstraint Rmax (x t) (ψT t) = 0`. -/
theorem constant_heading_and_straight_line_of_strict_ez_exterior {vT Rmax t₁ t₂ : ℝ} (hv : 0 < vT)
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT μ : ℝ → ℝ}
    (hc : ∀ t ∈ Set.Icc t₁ t₂, ezPathConstraint Rmax (x t) (ψT t) < 0)
    (hcompl : ∀ t ∈ Set.Icc t₁ t₂, μ t * ezPathConstraint Rmax (x t) (ψT t) = 0)
    (hp_ne : p t₁ ≠ 0) (hp_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt p 0 t)
    (hψ_adm : ∀ t ∈ Set.Icc t₁ t₂, ψT t ∈ admissibleHeadingSet)
    (hmin : ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ admissibleHeadingSet,
      hamiltonianB vT Rmax (x t) (p t) (ψT t) (μ t) ≤
        hamiltonianB vT Rmax (x t) (p t) u (μ t))
    (hx_cont : ContinuousOn x (Set.Icc t₁ t₂))
    (hx_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt x (targetVelocity vT (ψT t)) t) :
    ∀ t ∈ Set.Icc t₁ t₂,
      p t = p t₁ ∧ ψT t = costateMinHeading (p t₁) ∧
        x t = x t₁ + (t - t₁) • targetVelocity vT (costateMinHeading (p t₁)) :=
  constant_heading_and_straight_line_of_inactive_arc hv
    (fun t ht ↦ (mul_eq_zero.mp (hcompl t ht)).resolve_right (hc t ht).ne)
    hp_ne hp_deriv hψ_adm hmin hx_cont hx_deriv

/-! ### Scenario B: Active engagement-zone boundary control and source counterexample -/

/-- Auxiliary radial quantity `σ₁(R_max, x) = (2(x² + y²) - R_max √(x² + y²)) / R_max` governing
the linear trigonometric engagement-zone boundary equation. -/
noncomputable def sigma1 (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * (x 0 ^ 2 + x 1 ^ 2) - Rmax * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) / Rmax

/-- Definitional unfolding of `sigma1`. -/
@[grind =]
lemma sigma1_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sigma1 Rmax x = (2 * (x 0 ^ 2 + x 1 ^ 2) - Rmax * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) / Rmax := by
  rfl

/-- Expression of `sigma1 Rmax x` in terms of `targetRange x` for `Rmax ≠ 0`. -/
lemma sigma1_eq_targetRange {Rmax : ℝ} (hR : Rmax ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    sigma1 Rmax x = 2 * targetRange x ^ 2 / Rmax - targetRange x := by
  rw [sigma1_def, ← targetRange_def, ← targetRange_sq]; field_simp [hR]

/-- Exact factorization `ezPathConstraint = -(R_max / (2 d)) * (x cos ψ_T + y sin ψ_T + σ₁)` away
from the origin (`x ≠ 0`) for `Rmax ≠ 0`. -/
lemma ezPathConstraint_eq_neg_mul_linear_trig {Rmax : ℝ} (hR : Rmax ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (ψT : ℝ) :
    ezPathConstraint Rmax x ψT =
      -(Rmax / (2 * targetRange x)) * (x 0 * Real.cos ψT + x 1 * Real.sin ψT + sigma1 Rmax x) := by
  have hd : targetRange x ≠ 0 := (targetRange_pos_iff.mpr hx).ne'
  rw [ezPathConstraint_def, ezMaxRange_bearingAngle_eq hx, sigma1_eq_targetRange hR]
  field_simp [hR, hd]; ring

/-- For `0 < Rmax` and `x ≠ 0`, the target lies on the engagement-zone boundary
(`ezPathConstraint Rmax x ψT = 0`) if and only if `x 0 * cos ψT + x 1 * sin ψT + sigma1 Rmax x = 0`.
-/
lemma ezPathConstraint_eq_zero_iff_linear_trig {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (ψT : ℝ) :
    ezPathConstraint Rmax x ψT = 0 ↔
      x 0 * Real.cos ψT + x 1 * Real.sin ψT + sigma1 Rmax x = 0 := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  have hfac : -(Rmax / (2 * targetRange x)) ≠ 0 :=
    neg_ne_zero.mpr (div_pos hR (by positivity)).ne'
  rw [ezPathConstraint_eq_neg_mul_linear_trig hR.ne' hx, mul_eq_zero, or_iff_right hfac]

/-- For `0 < Rmax` and `x ≠ 0`, engagement-zone avoidance (`ezPathConstraint Rmax x ψT ≤ 0`) is
equivalent to `0 ≤ x 0 * cos ψT + x 1 * sin ψT + sigma1 Rmax x`. -/
lemma ezPathConstraint_nonpos_iff_linear_trig {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (ψT : ℝ) :
    ezPathConstraint Rmax x ψT ≤ 0 ↔
      0 ≤ x 0 * Real.cos ψT + x 1 * Real.sin ψT + sigma1 Rmax x := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  have hpos : 0 < Rmax / (2 * targetRange x) := div_pos hR (by positivity)
  rw [ezPathConstraint_eq_neg_mul_linear_trig hR.ne' hx, neg_mul, neg_nonpos,
    mul_nonneg_iff_of_pos_left hpos]

/-- Reduced discriminant `Δ(R_max, x) = y² - (σ₁ - x)(σ₁ + x)` of the Weierstrass half-angle
quadratic for active engagement-zone boundary headings. -/
noncomputable def ezBoundaryDiscriminant (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 ^ 2 - (sigma1 Rmax x - x 0) * (sigma1 Rmax x + x 0)

/-- Definitional unfolding of `ezBoundaryDiscriminant`. -/
@[grind =]
lemma ezBoundaryDiscriminant_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryDiscriminant Rmax x = x 1 ^ 2 - (sigma1 Rmax x - x 0) * (sigma1 Rmax x + x 0) := by
  rfl

/-- Algebraic simplification
`ezBoundaryDiscriminant Rmax x = targetRange x ^ 2 - sigma1 Rmax x ^ 2`. -/
lemma ezBoundaryDiscriminant_eq_targetRange_sq_sub (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryDiscriminant Rmax x = targetRange x ^ 2 - sigma1 Rmax x ^ 2 := by
  rw [ezBoundaryDiscriminant_def, targetRange_sq]; ring

/-- Radial expression `d² * (1 - (2 d / R_max - 1)²)` for `ezBoundaryDiscriminant` when `Rmax ≠ 0`.
-/
lemma ezBoundaryDiscriminant_eq {x : EuclideanSpace ℝ (Fin 2)} {Rmax : ℝ} (hR : Rmax ≠ 0) :
    ezBoundaryDiscriminant Rmax x =
      targetRange x ^ 2 * (1 - (2 * targetRange x / Rmax - 1) ^ 2) := by
  rw [ezBoundaryDiscriminant_eq_targetRange_sq_sub, sigma1_eq_targetRange hR]; field_simp [hR]

/-- Factored radial formula `(4 d³ / R_max²) * (R_max - d)` for `ezBoundaryDiscriminant` when
`Rmax ≠ 0`. -/
lemma ezBoundaryDiscriminant_eq_factored {x : EuclideanSpace ℝ (Fin 2)} {Rmax : ℝ}
    (hR : Rmax ≠ 0) :
    ezBoundaryDiscriminant Rmax x =
      (4 * targetRange x ^ 3 / Rmax ^ 2) * (Rmax - targetRange x) := by
  rw [ezBoundaryDiscriminant_eq hR]; field_simp [hR]; ring

/-- For `0 < Rmax` and `x ≠ 0`, `ezBoundaryDiscriminant Rmax x` is nonnegative if and only if
`targetRange x ≤ Rmax`. -/
lemma ezBoundaryDiscriminant_nonneg_iff {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 ≤ ezBoundaryDiscriminant Rmax x ↔ targetRange x ≤ Rmax := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  have hpos : 0 < 4 * targetRange x ^ 3 / Rmax ^ 2 := by positivity
  rw [ezBoundaryDiscriminant_eq_factored hR.ne', mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- For `0 < Rmax` and `x ≠ 0`, `ezBoundaryDiscriminant Rmax x` is strictly positive if and only if
`targetRange x < Rmax`. -/
lemma ezBoundaryDiscriminant_pos_iff {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < ezBoundaryDiscriminant Rmax x ↔ targetRange x < Rmax := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  have hpos : 0 < 4 * targetRange x ^ 3 / Rmax ^ 2 := by positivity
  rw [ezBoundaryDiscriminant_eq_factored hR.ne', mul_pos_iff_of_pos_left hpos, sub_pos]

/-- For `0 < Rmax` and `x ≠ 0`, an admissible heading placing the target on the engagement-zone
boundary exists if and only if `targetRange x ≤ Rmax`. -/
theorem exists_heading_ezPathConstraint_eq_zero_iff {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (∃ ψT ∈ admissibleHeadingSet, ezPathConstraint Rmax x ψT = 0) ↔ targetRange x ≤ Rmax := by
  constructor
  · rintro ⟨ψT, -, hc⟩
    rw [ezPathConstraint_def, sub_eq_zero] at hc
    exact hc ▸ ezMaxRange_le hR.le (bearingAngle x ψT)
  · intro hd_le
    have hd_pos : 0 < targetRange x := targetRange_pos_iff.mpr hx
    set c := 2 * targetRange x / Rmax - 1
    have hc_lo : -1 ≤ c := by
      have hnonneg : 0 ≤ 2 * targetRange x / Rmax := by positivity
      linarith
    have hc_hi : c ≤ 1 := by
      have hdiv : 2 * targetRange x / Rmax ≤ 2 := by rw [div_le_iff₀ hR]; linarith
      linarith
    refine ⟨wrapHeading (losAngle x + Real.pi + Real.arccos c),
      wrapHeading_mem_admissibleHeadingSet _, ?_⟩
    rw [ezPathConstraint_wrapHeading, ezPathConstraint_def, ezMaxRange_def, bearingAngle_def]
    have hangle : losAngle x + Real.pi + Real.arccos c - losAngle x - Real.pi = Real.arccos c := by
      ring
    rw [hangle, Real.cos_arccos hc_lo hc_hi]
    dsimp [c]; field_simp [hR.ne']; ring

/-- Weierstrass half-angle quadratic characterization of the active engagement-zone boundary
equation for headings `ψT ∈ (-π, π)` (`cos (ψT / 2) ≠ 0`). -/
theorem ezPathConstraint_eq_zero_iff_half_angle_quadratic {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {ψT : ℝ}
    (hψ : ψT ∈ Set.Ioo (-Real.pi) Real.pi) :
    ezPathConstraint Rmax x ψT = 0 ↔
      x 0 + sigma1 Rmax x + 2 * x 1 * Real.tan (ψT / 2) +
        (sigma1 Rmax x - x 0) * Real.tan (ψT / 2) ^ 2 = 0 := by
  have hhalf : ψT / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have hcos : Real.cos (ψT / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf).ne'
  set τ := Real.tan (ψT / 2)
  have hden : 1 + τ ^ 2 ≠ 0 := by positivity
  rw [ezPathConstraint_eq_zero_iff_linear_trig hR hx, cos_half_angle hcos, sin_half_angle hcos]
  have halg : x 0 * ((1 - τ ^ 2) / (1 + τ ^ 2)) + x 1 * (2 * τ / (1 + τ ^ 2)) + sigma1 Rmax x =
      (x 0 + sigma1 Rmax x + 2 * x 1 * τ + (sigma1 Rmax x - x 0) * τ ^ 2) / (1 + τ ^ 2) := by
    field_simp [hden]; ring
  rw [halg, div_eq_zero_iff, or_iff_left hden]

/-- Plus-branch closed-form heading `2 arctan ((-y_T + √Δ) / (σ₁ - x_T))` keeping the target on the
engagement-zone boundary when `σ₁ ≠ x_T`. -/
noncomputable def ezBoundaryHeadingPlus (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.arctan ((-x 1 + Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0))

/-- Definitional unfolding of `ezBoundaryHeadingPlus`. -/
@[grind =]
lemma ezBoundaryHeadingPlus_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingPlus Rmax x =
      2 * Real.arctan
        ((-x 1 + Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0)) := by rfl

/-- `ezBoundaryHeadingPlus Rmax x` lies strictly inside `(-π, π)`. -/
lemma ezBoundaryHeadingPlus_mem_Ioo (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingPlus Rmax x ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [ezBoundaryHeadingPlus_def]; exact two_mul_arctan_mem_Ioo _

/-- `ezBoundaryHeadingPlus Rmax x` belongs to `admissibleHeadingSet = (-π, π]`. -/
lemma ezBoundaryHeadingPlus_mem_admissibleHeadingSet (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingPlus Rmax x ∈ admissibleHeadingSet := by
  rw [admissibleHeadingSet_def]; exact Set.Ioo_subset_Ioc_self (ezBoundaryHeadingPlus_mem_Ioo _ _)

/-- Minus-branch closed-form heading `2 arctan ((-y_T - √Δ) / (σ₁ - x_T))` keeping the target on
the engagement-zone boundary when `σ₁ ≠ x_T`. -/
noncomputable def ezBoundaryHeadingMinus (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.arctan ((-x 1 - Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0))

/-- Definitional unfolding of `ezBoundaryHeadingMinus`. -/
@[grind =]
lemma ezBoundaryHeadingMinus_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingMinus Rmax x =
      2 * Real.arctan
        ((-x 1 - Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0)) := by rfl

/-- `ezBoundaryHeadingMinus Rmax x` lies strictly inside `(-π, π)`. -/
lemma ezBoundaryHeadingMinus_mem_Ioo (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingMinus Rmax x ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [ezBoundaryHeadingMinus_def]; exact two_mul_arctan_mem_Ioo _

/-- `ezBoundaryHeadingMinus Rmax x` belongs to `admissibleHeadingSet = (-π, π]`. -/
lemma ezBoundaryHeadingMinus_mem_admissibleHeadingSet (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ezBoundaryHeadingMinus Rmax x ∈ admissibleHeadingSet := by
  rw [admissibleHeadingSet_def]; exact Set.Ioo_subset_Ioc_self (ezBoundaryHeadingMinus_mem_Ioo _ _)

/-- At the outer engagement-zone radius `targetRange x = Rmax` (`Rmax ≠ 0`), the two boundary
heading branches coalesce. -/
lemma ezBoundaryHeadingPlus_eq_minus_of_targetRange_eq_Rmax {Rmax : ℝ} (hR : Rmax ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hd : targetRange x = Rmax) :
    ezBoundaryHeadingPlus Rmax x = ezBoundaryHeadingMinus Rmax x := by
  have hdisc : ezBoundaryDiscriminant Rmax x = 0 := by
    rw [ezBoundaryDiscriminant_eq_factored hR, hd, sub_self, mul_zero]
  rw [ezBoundaryHeadingPlus_def, ezBoundaryHeadingMinus_def, hdisc, Real.sqrt_zero, add_zero,
    sub_zero]

/-- For `0 < Rmax`, `x ≠ 0`, `targetRange x ≤ Rmax`, and `sigma1 Rmax x ≠ x 0`,
`ezBoundaryHeadingPlus Rmax x` places the target on the engagement-zone boundary. -/
theorem ezPathConstraint_eq_zero_ezBoundaryHeadingPlus {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hd : targetRange x ≤ Rmax)
    (hσ : sigma1 Rmax x ≠ x 0) :
    ezPathConstraint Rmax x (ezBoundaryHeadingPlus Rmax x) = 0 := by
  rw [ezPathConstraint_eq_zero_iff_half_angle_quadratic hR hx
    (ezBoundaryHeadingPlus_mem_Ioo Rmax x)]
  have hhalf : ezBoundaryHeadingPlus Rmax x / 2 =
      Real.arctan ((-x 1 + Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0)) := by
    rw [ezBoundaryHeadingPlus_def]; ring
  rw [hhalf, Real.tan_arctan]
  have ha : sigma1 Rmax x - x 0 ≠ 0 := sub_ne_zero.mpr hσ
  have hsq := Real.sq_sqrt ((ezBoundaryDiscriminant_nonneg_iff hR hx).mpr hd)
  field_simp [ha]
  linear_combination hsq + ezBoundaryDiscriminant_def Rmax x

/-- For `0 < Rmax`, `x ≠ 0`, `targetRange x ≤ Rmax`, and `sigma1 Rmax x ≠ x 0`,
`ezBoundaryHeadingMinus Rmax x` places the target on the engagement-zone boundary. -/
theorem ezPathConstraint_eq_zero_ezBoundaryHeadingMinus {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hd : targetRange x ≤ Rmax)
    (hσ : sigma1 Rmax x ≠ x 0) :
    ezPathConstraint Rmax x (ezBoundaryHeadingMinus Rmax x) = 0 := by
  rw [ezPathConstraint_eq_zero_iff_half_angle_quadratic hR hx
    (ezBoundaryHeadingMinus_mem_Ioo Rmax x)]
  have hhalf : ezBoundaryHeadingMinus Rmax x / 2 =
      Real.arctan ((-x 1 - Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0)) := by
    rw [ezBoundaryHeadingMinus_def]; ring
  rw [hhalf, Real.tan_arctan]
  have ha : sigma1 Rmax x - x 0 ≠ 0 := sub_ne_zero.mpr hσ
  have hsq := Real.sq_sqrt ((ezBoundaryDiscriminant_nonneg_iff hR hx).mpr hd)
  field_simp [ha]
  linear_combination hsq + ezBoundaryDiscriminant_def Rmax x

/-- **Complete non-degenerate characterization of active engagement-zone boundary headings.** For
`0 < Rmax`, `x ≠ 0`, `targetRange x ≤ Rmax`, `sigma1 Rmax x ≠ x 0`, and `ψT ∈ (-π, π]`, the target
lies on the engagement-zone boundary (`ezPathConstraint Rmax x ψT = 0`) if and only if `ψT` equals
`ezBoundaryHeadingPlus Rmax x` or `ezBoundaryHeadingMinus Rmax x`. -/
theorem ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hd : targetRange x ≤ Rmax)
    (hσ : sigma1 Rmax x ≠ x 0) {ψT : ℝ} (hψ : ψT ∈ admissibleHeadingSet) :
    ezPathConstraint Rmax x ψT = 0 ↔
      ψT = ezBoundaryHeadingPlus Rmax x ∨ ψT = ezBoundaryHeadingMinus Rmax x := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h.elim
    (fun hp ↦ hp ▸ ezPathConstraint_eq_zero_ezBoundaryHeadingPlus hR hx hd hσ)
    (fun hm ↦ hm ▸ ezPathConstraint_eq_zero_ezBoundaryHeadingMinus hR hx hd hσ)⟩
  have hne_pi : ψT ≠ Real.pi := by
    rintro rfl
    rw [ezPathConstraint_eq_zero_iff_linear_trig hR hx, Real.cos_pi, Real.sin_pi] at hc
    exact hσ (by linarith)
  rw [mem_admissibleHeadingSet_iff] at hψ
  have hψ_oo : ψT ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hψ.1, hψ.2.lt_of_ne hne_pi⟩
  have hquad := (ezPathConstraint_eq_zero_iff_half_angle_quadratic hR hx hψ_oo).mp hc
  set τ := Real.tan (ψT / 2)
  have ha : sigma1 Rmax x - x 0 ≠ 0 := sub_ne_zero.mpr hσ
  have hΔ : 0 ≤ ezBoundaryDiscriminant Rmax x :=
    (ezBoundaryDiscriminant_nonneg_iff hR hx).mpr hd
  have hcomp : ((sigma1 Rmax x - x 0) * τ + x 1) ^ 2 =
      Real.sqrt (ezBoundaryDiscriminant Rmax x) ^ 2 := by
    rw [Real.sq_sqrt hΔ, ezBoundaryDiscriminant_def]
    linear_combination (sigma1 Rmax x - x 0) * hquad
  have hψ_rec : ψT = 2 * Real.arctan τ := by
    have hatan := Real.arctan_tan (x := ψT / 2) (by linarith [hψ_oo.1]) (by linarith [hψ_oo.2])
    dsimp [τ]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos | hneg
  · left
    have hτ : τ = (-x 1 + Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0) := by
      rw [eq_div_iff ha]; linarith
    rw [hψ_rec, hτ, ← ezBoundaryHeadingPlus_def]
  · right
    have hτ : τ = (-x 1 - Real.sqrt (ezBoundaryDiscriminant Rmax x)) / (sigma1 Rmax x - x 0) := by
      rw [eq_div_iff ha]; linarith
    rw [hψ_rec, hτ, ← ezBoundaryHeadingMinus_def]

/-- **Complete degenerate-locus characterization (`sigma1 Rmax x = x 0`).** When `0 < Rmax`,
`x ≠ 0`, `sigma1 Rmax x = x 0`, and `ψT ∈ (-π, π]`, the active boundary equation
`ezPathConstraint Rmax x ψT = 0` holds if and only if `ψT = π` or (`x 1 ≠ 0` and
`ψT = 2 arctan (-x 0 / x 1)`). -/
theorem ezPathConstraint_eq_zero_iff_of_sigma1_eq {Rmax : ℝ} (hR : 0 < Rmax)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hσ : sigma1 Rmax x = x 0)
    {ψT : ℝ} (hψ : ψT ∈ admissibleHeadingSet) :
    ezPathConstraint Rmax x ψT = 0 ↔
      ψT = Real.pi ∨ (x 1 ≠ 0 ∧ ψT = 2 * Real.arctan (-x 0 / x 1)) := by
  constructor
  · intro hc
    by_cases hpi : ψT = Real.pi
    · exact .inl hpi
    · right
      rw [mem_admissibleHeadingSet_iff] at hψ
      have hψ_oo : ψT ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hψ.1, hψ.2.lt_of_ne hpi⟩
      have hquad := (ezPathConstraint_eq_zero_iff_half_angle_quadratic hR hx hψ_oo).mp hc
      rw [hσ, sub_self, zero_mul, add_zero] at hquad
      have hx1 : x 1 ≠ 0 := fun hx1_zero ↦ by
        rw [hx1_zero] at hquad
        have hx0_zero : x 0 = 0 := by linarith
        exact hx (ext_vec2 (by simp [hx0_zero]) (by simp [hx1_zero]))
      have htan : Real.tan (ψT / 2) = -x 0 / x 1 := by rw [eq_div_iff hx1]; linarith
      have hatan := Real.arctan_tan (x := ψT / 2) (by linarith [hψ_oo.1]) (by linarith [hψ_oo.2])
      rw [htan] at hatan
      exact ⟨hx1, by linarith⟩
  · rintro (rfl | ⟨hx1, rfl⟩)
    · rw [ezPathConstraint_eq_zero_iff_linear_trig hR hx, Real.cos_pi, Real.sin_pi, hσ]; ring
    · rw [ezPathConstraint_eq_zero_iff_half_angle_quadratic hR hx
        (two_mul_arctan_mem_Ioo (-x 0 / x 1)), hσ]
      have hhalf : 2 * Real.arctan (-x 0 / x 1) / 2 = Real.arctan (-x 0 / x 1) := by ring
      rw [hhalf, Real.tan_arctan]; field_simp [hx1]; ring

/-- Literal boundary-heading formula `2 arctan ((-(σ₁ + x_T) + sign * √Δ) / (σ₁ - x_T))` as
printed in `arXiv:2111.05904v2` (with `sign = 1` or `sign = -1`). -/
noncomputable def paperPrintedBoundaryHeading (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (sign : ℝ) : ℝ :=
  2 * Real.arctan
    ((-(sigma1 Rmax x + x 0) + sign * Real.sqrt (ezBoundaryDiscriminant Rmax x)) /
      (sigma1 Rmax x - x 0))

/-- Definitional unfolding of `paperPrintedBoundaryHeading`. -/
lemma paperPrintedBoundaryHeading_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (sign : ℝ) :
    paperPrintedBoundaryHeading Rmax x sign =
      2 * Real.arctan
        ((-(sigma1 Rmax x + x 0) + sign * Real.sqrt (ezBoundaryDiscriminant Rmax x)) /
          (sigma1 Rmax x - x 0)) := by rfl

/-- **Source erratum counterexample.** At `Rmax = 10` and `x = (3, 4)ᵀ` (satisfying `0 < Rmax`,
`x ≠ 0`, `targetRange x = 5 ≤ Rmax`, and `sigma1 10 x = 0 ≠ x 0`), both branches `sign = 1` and
`sign = -1` of `paperPrintedBoundaryHeading` fail to keep the target on the engagement-zone
boundary (`ezPathConstraint = 33 / 13 > 0` and `-27 / 73 < 0`), whereas both repaired branches
`ezBoundaryHeadingPlus` and `ezBoundaryHeadingMinus` satisfy `ezPathConstraint = 0`. -/
theorem paperPrintedBoundaryHeading_counterexample :
    vec2 3 4 ≠ 0 ∧ targetRange (vec2 3 4) = 5 ∧
      sigma1 10 (vec2 3 4) = 0 ∧ sigma1 10 (vec2 3 4) ≠ (vec2 3 4) 0 ∧
      ezPathConstraint 10 (vec2 3 4) (paperPrintedBoundaryHeading 10 (vec2 3 4) 1) = 33 / 13 ∧
      ezPathConstraint 10 (vec2 3 4) (paperPrintedBoundaryHeading 10 (vec2 3 4) (-1)) = -27 / 73 ∧
      ezPathConstraint 10 (vec2 3 4) (ezBoundaryHeadingPlus 10 (vec2 3 4)) = 0 ∧
      ezPathConstraint 10 (vec2 3 4) (ezBoundaryHeadingMinus 10 (vec2 3 4)) = 0 := by
  have hx_ne : vec2 3 4 ≠ 0 := ne_zero_iff_coord.mpr (.inl (by norm_num))
  have hsqrt25 : Real.sqrt (3 ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrange : targetRange (vec2 3 4) = 5 := by rw [targetRange_def, vec2_zero, vec2_one, hsqrt25]
  have hσ : sigma1 10 (vec2 3 4) = 0 := by rw [sigma1_def, vec2_zero, vec2_one, hsqrt25]; norm_num
  have hσ_ne : sigma1 10 (vec2 3 4) ≠ (vec2 3 4) 0 := by rw [hσ, vec2_zero]; norm_num
  have hsqrtΔ : Real.sqrt (ezBoundaryDiscriminant 10 (vec2 3 4)) = 5 := by
    have hΔ : ezBoundaryDiscriminant 10 (vec2 3 4) = 5 ^ 2 := by
      rw [ezBoundaryDiscriminant_def, hσ, vec2_zero, vec2_one]; norm_num
    rw [hΔ, Real.sqrt_sq (by norm_num)]
  refine ⟨hx_ne, hrange, hσ, hσ_ne, ?_, ?_,
    ezPathConstraint_eq_zero_ezBoundaryHeadingPlus (by norm_num) hx_ne (by linarith) hσ_ne,
    ezPathConstraint_eq_zero_ezBoundaryHeadingMinus (by norm_num) hx_ne (by linarith) hσ_ne⟩
  · rw [ezPathConstraint_eq_neg_mul_linear_trig (by norm_num) hx_ne, hrange, hσ,
      paperPrintedBoundaryHeading_def, hσ, hsqrtΔ, vec2_zero, vec2_one]
    have harg : (-(0 + (3 : ℝ)) + 1 * 5) / (0 - 3) = -2 / 3 := by norm_num
    rw [harg, cos_two_mul_arctan, sin_two_mul_arctan]; norm_num
  · rw [ezPathConstraint_eq_neg_mul_linear_trig (by norm_num) hx_ne, hrange, hσ,
      paperPrintedBoundaryHeading_def, hσ, hsqrtΔ, vec2_zero, vec2_one]
    have harg : (-(0 + (3 : ℝ)) + -1 * 5) / (0 - 3) = 8 / 3 := by norm_num
    rw [harg, cos_two_mul_arctan, sin_two_mul_arctan]; norm_num

/-! ### Scenario B: Boundary invariance, half-range disk exclusion, UCU arcs, and value bounds -/

/-- Applying either `ezBoundaryHeadingPlus` or `ezBoundaryHeadingMinus` along any trajectory
segment on `[t₁, t₂]` with `x t ≠ 0`, `targetRange (x t) ≤ Rmax`, and `sigma1 Rmax (x t) ≠ x t 0`
maintains `ezPathConstraint Rmax (x t) (ψT t) = 0` (`ezMaxRange = targetRange`) throughout
`[t₁, t₂]`. -/
theorem ezPathConstraint_zero_on_boundary_feedback {Rmax t₁ t₂ : ℝ} (hR : 0 < Rmax)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, x t ≠ 0 ∧ targetRange (x t) ≤ Rmax ∧ sigma1 Rmax (x t) ≠ x t 0)
    (hψ : ∀ t ∈ Set.Icc t₁ t₂,
      ψT t = ezBoundaryHeadingPlus Rmax (x t) ∨ ψT t = ezBoundaryHeadingMinus Rmax (x t)) :
    ∀ t ∈ Set.Icc t₁ t₂,
      ezPathConstraint Rmax (x t) (ψT t) = 0 ∧
        ezMaxRange Rmax (bearingAngle (x t) (ψT t)) = targetRange (x t) := by
  intro t ht
  obtain ⟨hne, hd, hσ⟩ := hx t ht
  have hc : ezPathConstraint Rmax (x t) (ψT t) = 0 :=
    (hψ t ht).elim (fun hp ↦ hp ▸ ezPathConstraint_eq_zero_ezBoundaryHeadingPlus hR hne hd hσ)
      (fun hm ↦ hm ▸ ezPathConstraint_eq_zero_ezBoundaryHeadingMinus hR hne hd hσ)
  exact ⟨hc, sub_eq_zero.mp (ezPathConstraint_def Rmax (x t) (ψT t) ▸ hc)⟩

/-- **Forward invariance of `{x | R_max / 2 ≤ targetRange x}` under engagement-zone avoidance.**
Every admissible trajectory `(x, ψT)` at speed `0 < vT` starting outside the open half-range disk
(`Rmax / 2 ≤ targetRange x₀`) and avoiding the engagement zone (`IsEzAvoidingTrajectory`) satisfies
`Rmax / 2 ≤ targetRange (x t)` at every `t ∈ [0, tf]`. -/
theorem half_Rmax_le_targetRange_of_ezAvoiding {vT Rmax tf : ℝ} (hv : 0 < vT) (hR : 0 < Rmax)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (hez : IsEzAvoidingTrajectory Rmax tf x ψT) (hx₀ : Rmax / 2 ≤ targetRange x₀) :
    ∀ t ∈ Set.Icc 0 tf, Rmax / 2 ≤ targetRange (x t) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hlt_t₁⟩ := hnot
  rw [targetRange_eq_norm] at hx₀ hlt_t₁
  obtain ⟨-, hx_init, -, hx_cont, -, hint, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  obtain ⟨hx_ne, hc_nonpos⟩ := isEzAvoidingTrajectory_iff.mp hez
  set S : Set ℝ := Set.Icc 0 t₁ ∩ (fun s ↦ ‖x s‖) ⁻¹' Set.Ici (Rmax / 2)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, by simpa [hx_init] using hx₀⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    ((hx_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ge : Rmax / 2 ≤ ‖x t₀‖ := ht₀_mem.2
  have ht₀_lt_t₁ : t₀ < t₁ := ht₀_mem.1.2.lt_of_ne fun heq ↦ by linarith [heq ▸ ht₀_ge]
  have hsub_tf : Set.Icc t₀ t₁ ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc ht₀_mem.1.1 ht₁.2
  have hint_sub : IntervalIntegrable (fun s ↦ targetVelocity vT (ψT s)) volume t₀ t₁ :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht₀_lt_t₁.le, Set.uIcc_of_le hadm.nonneg_tf]; exact hsub_tf)
  have hftc := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    (F := F) ht₀_lt_t₁.le (hx_cont.mono hsub_tf) (hx_cont.mono hsub_tf) hint_sub hint_sub
    (fun s hs ↦ hderiv s ⟨⟨lt_of_le_of_lt ht₀_mem.1.1 hs.1.1,
      lt_of_lt_of_le hs.1.2 ht₁.2⟩, hs.2⟩)
    (fun s hs ↦ hderiv s ⟨⟨lt_of_le_of_lt ht₀_mem.1.1 hs.1.1,
      lt_of_lt_of_le hs.1.2 ht₁.2⟩, hs.2⟩)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hftc
  have hint_nonneg : 0 ≤ ∫ s in t₀..t₁,
      (inner ℝ (x s) (targetVelocity vT (ψT s)) + inner ℝ (targetVelocity vT (ψT s)) (x s)) := by
    rw [intervalIntegral.integral_of_le ht₀_lt_t₁.le]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have hs_tf : s ∈ Set.Icc 0 tf := ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.trans ht₁.2⟩
    have hs_lt : ‖x s‖ < Rmax / 2 := by
      by_contra hge
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩)
    have hσ_neg : sigma1 Rmax (x s) < 0 := by
      rw [sigma1_eq_targetRange hR.ne', targetRange_eq_norm]
      have hd_pos : 0 < ‖x s‖ := norm_pos_iff.mpr (hx_ne s hs_tf)
      have hdiv : 2 * ‖x s‖ ^ 2 / Rmax < ‖x s‖ := by rw [div_lt_iff₀ hR]; nlinarith
      linarith
    have hlin := (ezPathConstraint_nonpos_iff_linear_trig hR (hx_ne s hs_tf) (ψT s)).mp
      (hc_nonpos s hs_tf)
    have hinner_pos : 0 < inner ℝ (x s) (targetVelocity vT (ψT s)) := by
      rw [inner_targetVelocity]
      have hfac : x s 0 * vT * Real.cos (ψT s) + x s 1 * vT * Real.sin (ψT s) =
          vT * (x s 0 * Real.cos (ψT s) + x s 1 * Real.sin (ψT s)) := by ring
      rw [hfac]; exact mul_pos hv (by linarith)
    rw [real_inner_comm (x s) (targetVelocity vT (ψT s))]
    linarith
  rw [hftc] at hint_nonneg
  nlinarith [norm_nonneg (x t₁), ht₀_ge]

/-- No admissible trajectory starting at `Rmax / 2 ≤ targetRange x₀` can avoid the engagement zone
and reach a terminal state `xf` inside `{xf | targetRange xf < Rmax / 2}`. -/
lemma not_ezAvoiding_of_targetRange_lt_half_Rmax {vT Rmax tf : ℝ} (hv : 0 < vT) (hR : 0 < Rmax)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (hx₀ : Rmax / 2 ≤ targetRange x₀) (hxf : targetRange xf < Rmax / 2) :
    ¬ IsEzAvoidingTrajectory Rmax tf x ψT := by
  intro hez
  have hge := half_Rmax_le_targetRange_of_ezAvoiding hv hR hadm hez hx₀ tf
    ⟨hadm.nonneg_tf, le_rfl⟩
  exact hxf.not_ge (hadm.term_eq ▸ hge)

/-- **Three-arc Unconstrained–Constrained–Unconstrained (`UCU`) trajectory structure** for
Scenario B, consisting of an unconstrained constant-heading entry arc on `[0, t₁)`, an active
engagement-zone boundary arc on `[t₁, t₂]`, and an unconstrained constant-heading exit arc on
`(t₂, tf]`. -/
def IsUCUTrajectory (vT Rmax tf t₁ t₂ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (ψ₁ ψ₂ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : Prop :=
  0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ tf ∧
    IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
    IsEzAvoidingTrajectory Rmax tf x ψT ∧
    (∀ t ∈ Set.Ico 0 t₁, ψT t = ψ₁ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0) ∧
    (∀ t ∈ Set.Icc t₁ t₂, ezPathConstraint Rmax (x t) (ψT t) = 0) ∧
    (∀ t ∈ Set.Ioc t₂ tf, ψT t = ψ₂ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0)

/-- Definitional unfolding of `IsUCUTrajectory`. -/
lemma isUCUTrajectory_def (vT Rmax tf t₁ t₂ : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (ψ₁ ψ₂ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    IsUCUTrajectory vT Rmax tf t₁ t₂ x₀ xf ψ₁ ψ₂ x ψT =
      (0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ tf ∧ IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
        IsEzAvoidingTrajectory Rmax tf x ψT ∧
        (∀ t ∈ Set.Ico 0 t₁, ψT t = ψ₁ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0) ∧
        (∀ t ∈ Set.Icc t₁ t₂, ezPathConstraint Rmax (x t) (ψT t) = 0) ∧
        (∀ t ∈ Set.Ioc t₂ tf, ψT t = ψ₂ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0)) := by rfl

/-- Logical equivalence unfolding `IsUCUTrajectory`. -/
@[simp, grind =]
lemma isUCUTrajectory_iff {vT Rmax tf t₁ t₂ : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {ψ₁ ψ₂ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ} :
    IsUCUTrajectory vT Rmax tf t₁ t₂ x₀ xf ψ₁ ψ₂ x ψT ↔
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ tf ∧ IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
        IsEzAvoidingTrajectory Rmax tf x ψT ∧
        (∀ t ∈ Set.Ico 0 t₁, ψT t = ψ₁ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0) ∧
        (∀ t ∈ Set.Icc t₁ t₂, ezPathConstraint Rmax (x t) (ψT t) = 0) ∧
        (∀ t ∈ Set.Ioc t₂ tf, ψT t = ψ₂ ∧ ezPathConstraint Rmax (x t) (ψT t) < 0) := by rfl

/-- On the initial unconstrained segment `[0, t₁]` of a `UCU` trajectory, the state follows the
straight line `x t = x₀ + t • targetVelocity vT ψ₁`. -/
lemma IsUCUTrajectory.entry_arc_eq {vT Rmax tf t₁ t₂ : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {ψ₁ ψ₂ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsUCUTrajectory vT Rmax tf t₁ t₂ x₀ xf ψ₁ ψ₂ x ψT) :
    ∀ t ∈ Set.Icc 0 t₁, x t = x₀ + t • targetVelocity vT ψ₁ := by
  obtain ⟨-, ht₁₂, ht₂f, hadm, -, hentry, -, -⟩ := isUCUTrajectory_iff.mp h
  obtain ⟨-, hx₀, -, hx_cont, -, -, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  intro t ht
  have ht_tf : t ≤ tf := ht.2.trans (ht₁₂.trans ht₂f)
  have hftc : ∫ _s in (0 : ℝ)..t, targetVelocity vT ψ₁ = x t - x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      ((Set.uIcc_of_le ht.1).symm ▸ hx_cont.mono (Set.Icc_subset_Icc_right ht_tf)) ?_
      intervalIntegrable_const
    rw [min_eq_left ht.1, max_eq_right ht.1]
    intro s hs
    rw [← (hentry s ⟨hs.1.1.le, lt_of_lt_of_le hs.1.2 ht.2⟩).1]
    exact hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht_tf⟩, hs.2⟩
  rw [intervalIntegral.integral_const, sub_zero, hx₀] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- On the final unconstrained segment `[t₂, tf]` of a `UCU` trajectory, the state follows the
straight line `x t = x t₂ + (t - t₂) • targetVelocity vT ψ₂`. -/
lemma IsUCUTrajectory.exit_arc_eq {vT Rmax tf t₁ t₂ : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {ψ₁ ψ₂ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsUCUTrajectory vT Rmax tf t₁ t₂ x₀ xf ψ₁ ψ₂ x ψT) :
    ∀ t ∈ Set.Icc t₂ tf, x t = x t₂ + (t - t₂) • targetVelocity vT ψ₂ := by
  obtain ⟨ht₁, ht₁₂, -, hadm, -, -, -, hexit⟩ := isUCUTrajectory_iff.mp h
  obtain ⟨-, -, -, hx_cont, -, -, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  have h0_t₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  intro t ht
  have hftc : ∫ _s in t₂..t, targetVelocity vT ψ₂ = x t - x t₂ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      ((Set.uIcc_of_le ht.1).symm ▸ hx_cont.mono (Set.Icc_subset_Icc h0_t₂ ht.2)) ?_
      intervalIntegrable_const
    rw [min_eq_left ht.1, max_eq_right ht.1]
    intro s hs
    rw [← (hexit s ⟨hs.1.1, hs.1.2.le.trans ht.2⟩).1]
    exact hderiv s ⟨⟨lt_of_le_of_lt h0_t₂ hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩, hs.2⟩
  rw [intervalIntegral.integral_const] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Along the constrained arc `[t₁, t₂]` of a `UCU` trajectory (`0 < Rmax`), at every time `t`
outside the degenerate locus `sigma1 Rmax (x t) = x t 0`, the heading `ψT t` obeys the repaired
closed-form boundary control `ezBoundaryHeadingPlus` or `ezBoundaryHeadingMinus`. -/
lemma IsUCUTrajectory.boundary_heading_eq {vT Rmax tf t₁ t₂ : ℝ} (hR : 0 < Rmax)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {ψ₁ ψ₂ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsUCUTrajectory vT Rmax tf t₁ t₂ x₀ xf ψ₁ ψ₂ x ψT)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) (hσ : sigma1 Rmax (x t) ≠ x t 0) :
    ψT t = ezBoundaryHeadingPlus Rmax (x t) ∨ ψT t = ezBoundaryHeadingMinus Rmax (x t) := by
  obtain ⟨ht₁, -, ht₂f, hadm, hez, -, hbnd, -⟩ := isUCUTrajectory_iff.mp h
  have ht_tf : t ∈ Set.Icc 0 tf := ⟨ht₁.trans ht.1, ht.2.trans ht₂f⟩
  have hne : x t ≠ 0 := (isEzAvoidingTrajectory_iff.mp hez).1 t ht_tf
  have hψ_adm : ψT t ∈ admissibleHeadingSet :=
    (isAdmissibleTrajectory_iff.mp hadm).2.2.2.2.1 t ht_tf
  have hc : ezPathConstraint Rmax (x t) (ψT t) = 0 := hbnd t ht
  have hd : targetRange (x t) ≤ Rmax := by
    have heq := hc; rw [ezPathConstraint_def, sub_eq_zero] at heq
    exact heq ▸ ezMaxRange_le hR.le _
  exact (ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading hR hne hd hσ hψ_adm).mp hc

/-- Set of achievable arrival times `tf` in Scenario B (admissible trajectories from `x₀` to `xf`
that avoid the engagement zone on `[0, tf]`). -/
def scenarioBTimeSet (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {tf | ∃ x ψT, IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧ IsEzAvoidingTrajectory Rmax tf x ψT}

/-- Definitional unfolding of `scenarioBTimeSet`. -/
lemma scenarioBTimeSet_def (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    scenarioBTimeSet vT Rmax x₀ xf =
      {tf | ∃ x ψT,
        IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧ IsEzAvoidingTrajectory Rmax tf x ψT} := by rfl

/-- Membership characterization for `scenarioBTimeSet`. -/
@[simp, grind =]
lemma mem_scenarioBTimeSet_iff {vT Rmax tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)} :
    tf ∈ scenarioBTimeSet vT Rmax x₀ xf ↔
      ∃ x ψT, IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧ IsEzAvoidingTrajectory Rmax tf x ψT := by
  rw [scenarioBTimeSet_def, Set.mem_ofPred_eq]

/-- `scenarioBTimeSet vT Rmax x₀ xf` is bounded below by `0`. -/
lemma bddBelow_scenarioBTimeSet (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (scenarioBTimeSet vT Rmax x₀ xf) :=
  ⟨0, fun _tf htf ↦ by
    obtain ⟨_, _, hadm, -⟩ := mem_scenarioBTimeSet_iff.mp htf; exact hadm.nonneg_tf⟩

/-- Scenario B infimum arrival time `t_{f,B} = sInf (scenarioBTimeSet vT Rmax x₀ xf)`. -/
noncomputable def minArrivalTimeB (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (scenarioBTimeSet vT Rmax x₀ xf)

/-- Definitional unfolding of `minArrivalTimeB`. -/
lemma minArrivalTimeB_def (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    minArrivalTimeB vT Rmax x₀ xf = sInf (scenarioBTimeSet vT Rmax x₀ xf) := by rfl

/-- `minArrivalTimeB` is always nonnegative. -/
lemma minArrivalTimeB_nonneg (vT Rmax : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minArrivalTimeB vT Rmax x₀ xf := by
  rw [minArrivalTimeB_def]
  exact Real.sInf_nonneg fun _tf htf ↦ by
    obtain ⟨_, _, hadm, -⟩ := mem_scenarioBTimeSet_iff.mp htf; exact hadm.nonneg_tf

/-- `minArrivalTimeB` bounds below the arrival time `tf` of every engagement-zone-avoiding
admissible trajectory. -/
theorem minArrivalTimeB_le_of_ezAvoiding {vT Rmax tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (hez : IsEzAvoidingTrajectory Rmax tf x ψT) :
    minArrivalTimeB vT Rmax x₀ xf ≤ tf := by
  rw [minArrivalTimeB_def]
  exact csInf_le (bddBelow_scenarioBTimeSet vT Rmax x₀ xf)
    (mem_scenarioBTimeSet_iff.mpr ⟨x, ψT, hadm, hez⟩)

/-- **Scenario B vs. Scenario A arrival-time inequality (`t_{f,A} ≤ t_{f,B}`).** Whenever at least
one engagement-zone-avoiding admissible trajectory exists (`scenarioBTimeSet.Nonempty`) and
`0 < vT`, `minArrivalTimeA vT x₀ xf ≤ minArrivalTimeB vT Rmax x₀ xf`. -/
theorem minArrivalTimeA_le_minArrivalTimeB {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty) :
    minArrivalTimeA vT x₀ xf ≤ minArrivalTimeB vT Rmax x₀ xf := by
  rw [minArrivalTimeB_def]
  refine le_csInf hne fun tf htf ↦ ?_
  obtain ⟨x, ψT, hadm, -⟩ := mem_scenarioBTimeSet_iff.mp htf
  exact minArrivalTimeA_le_of_admissible hv hadm

/-- Trajectory-level comparison `t_{f,A} ≤ t_{f,B} ≤ tf` along any engagement-zone-avoiding
admissible trajectory `(x, ψT)` at speed `0 < vT`. -/
theorem minArrivalTimeA_le_of_ezAvoiding {vT Rmax tf : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (hez : IsEzAvoidingTrajectory Rmax tf x ψT) :
    minArrivalTimeA vT x₀ xf ≤ minArrivalTimeB vT Rmax x₀ xf ∧
      minArrivalTimeB vT Rmax x₀ xf ≤ tf :=
  ⟨minArrivalTimeA_le_minArrivalTimeB hv ⟨tf, mem_scenarioBTimeSet_iff.mpr ⟨x, ψT, hadm, hez⟩⟩,
    minArrivalTimeB_le_of_ezAvoiding hadm hez⟩

/-- **Coincidence of Scenarios A and B when the straight-line trajectory avoids the engagement
zone.** If `0 < vT` and `straightLineTrajectory vT x₀ xf` avoids the engagement zone on
`[0, minArrivalTimeA vT x₀ xf]`, then `scenarioBTimeSet` is nonempty, `minArrivalTimeB` equals
`minArrivalTimeA`, and `(straightLineTrajectory vT x₀ xf, fun _ ↦ straightLineHeading x₀ xf)`
globally minimizes `costB` among all engagement-zone-avoiding admissible trajectories. -/
theorem minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding {vT Rmax : ℝ} (hv : 0 < vT)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (hez : IsEzAvoidingTrajectory Rmax (minArrivalTimeA vT x₀ xf)
      (straightLineTrajectory vT x₀ xf) (fun _ ↦ straightLineHeading x₀ xf)) :
    (scenarioBTimeSet vT Rmax x₀ xf).Nonempty ∧
      minArrivalTimeB vT Rmax x₀ xf = minArrivalTimeA vT x₀ xf ∧
      ∀ tf x ψT, IsAdmissibleTrajectory vT tf x₀ xf x ψT → IsEzAvoidingTrajectory Rmax tf x ψT →
        costB (minArrivalTimeA vT x₀ xf) ≤ costB tf := by
  have hadm_sl := isAdmissibleTrajectory_straightLineTrajectory hv x₀ xf
  have hne : (scenarioBTimeSet vT Rmax x₀ xf).Nonempty :=
    ⟨_, mem_scenarioBTimeSet_iff.mpr ⟨_, _, hadm_sl, hez⟩⟩
  have heq : minArrivalTimeB vT Rmax x₀ xf = minArrivalTimeA vT x₀ xf :=
    le_antisymm (minArrivalTimeB_le_of_ezAvoiding hadm_sl hez)
      (minArrivalTimeA_le_minArrivalTimeB hv hne)
  refine ⟨hne, heq, fun tf x ψT hadm hez' ↦ ?_⟩
  rw [costB_eq, costB_eq]
  exact (minArrivalTimeA_le_of_ezAvoiding hv hadm hez').1.trans
    (minArrivalTimeA_le_of_ezAvoiding hv hadm hez').2

/-- Geometric sufficient condition for straight-line engagement-zone avoidance: if `0 ≤ Rmax` and
every point along `straightLineTrajectory vT x₀ xf` on `[0, minArrivalTimeA vT x₀ xf]` lies
strictly outside the outer range circle `Rmax < targetRange (x t)`, then the straight-line
trajectory avoids the engagement zone. -/
lemma isEzAvoidingTrajectory_straightLine_of_gt_Rmax {vT Rmax : ℝ} (hR : 0 ≤ Rmax)
    {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    (hout : ∀ t ∈ Set.Icc 0 (minArrivalTimeA vT x₀ xf),
      Rmax < targetRange (straightLineTrajectory vT x₀ xf t)) :
    IsEzAvoidingTrajectory Rmax (minArrivalTimeA vT x₀ xf)
      (straightLineTrajectory vT x₀ xf) (fun _ ↦ straightLineHeading x₀ xf) := by
  rw [isEzAvoidingTrajectory_iff]
  exact ⟨fun t ht ↦ targetRange_pos_iff.mp (lt_of_le_of_lt hR (hout t ht)),
    fun t ht ↦ (ezPathConstraint_neg_of_gt_Rmax hR (hout t ht) _).le⟩

/-- Concrete non-vacuity witness for Scenario B: from `x₀ = (0, 15)ᵀ` to `xf = (10, 15)ᵀ` at speed
`vT = 1` with `Rmax = 10`, the straight-line trajectory remains strictly outside `Rmax = 10` and
achieves `minArrivalTimeB 1 10 (vec2 0 15) (vec2 10 15) = 10`. -/
theorem minArrivalTimeB_benchmark_straightLine :
    minArrivalTimeB 1 10 (vec2 0 15) (vec2 10 15) = 10 := by
  have hminA : minArrivalTimeA 1 (vec2 0 15) (vec2 10 15) = 10 := by
    rw [minArrivalTimeA_eq_sqrt, vec2_zero, vec2_one, vec2_zero, vec2_one,
      show ((10 : ℝ) - 0) ^ 2 + (15 - 15) ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hhead : straightLineHeading (vec2 0 15) (vec2 10 15) = 0 := by
    rw [straightLineHeading_eq_arctan_of_lt (by simp), vec2_zero, vec2_one, vec2_zero, vec2_one]
    norm_num
  have hez : IsEzAvoidingTrajectory 10 (minArrivalTimeA 1 (vec2 0 15) (vec2 10 15))
      (straightLineTrajectory 1 (vec2 0 15) (vec2 10 15))
      (fun _ ↦ straightLineHeading (vec2 0 15) (vec2 10 15)) := by
    refine isEzAvoidingTrajectory_straightLine_of_gt_Rmax (by norm_num) fun t _ ↦ ?_
    rw [straightLineTrajectory_def, hhead, targetVelocity_def, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, vec2_smul, vec2_add, targetRange_def, vec2_zero, vec2_one]
    have h15 : (15 : ℝ) ≤ Real.sqrt ((0 + t * 1) ^ 2 + (15 + t * 0) ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    linarith
  rw [(minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding one_pos hez).2.1, hminA]

end Papers.arxiv_2111_05904
