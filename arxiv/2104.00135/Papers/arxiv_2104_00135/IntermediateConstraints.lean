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

public import Papers.arxiv_2104_00135.SingleJourney

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Section Intermediate-Time Lagrangians, Stationarity, and Class 385 Witnesses

This module formalizes the Lagrangian optimality conditions for two-section train journeys on level
track subject to an intermediate signal-time constraint without stopping from `arXiv:2104.00135v4`,
covering both the two-speedhold strategy and the rapid-transit final-section strategy without a
second speedhold, together with concrete feasibility and stationarity witnesses on `class385Train`
in Lean under standard Lean axioms.

## Main declarations

* Two-speedhold intermediate-time Lagrangian and stationarity:
  `Papers.arxiv_2104_00135.case1Hold1`, `Papers.arxiv_2104_00135.case1Hold2`,
  `Papers.arxiv_2104_00135.case1Time1`, `Papers.arxiv_2104_00135.case1Time2`,
  `Papers.arxiv_2104_00135.case1Cost`, `Papers.arxiv_2104_00135.case1Lagrangian`,
  `Papers.arxiv_2104_00135.hasDerivWithinAt_case1Lagrangian_u₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Lagrangian_u₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Lagrangian_u₂`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Lagrangian_v₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case1Lagrangian_v₂`,
  `Papers.arxiv_2104_00135.case1Lagrangian_stationary_within_iff`,
  `Papers.arxiv_2104_00135.case1Lagrangian_stationary_iff`.
* Rapid-transit final-section Lagrangian, denominator counterexample, and stationarity:
  `Papers.arxiv_2104_00135.case2Time2`, `Papers.arxiv_2104_00135.case2Cost`,
  `Papers.arxiv_2104_00135.case2Lagrangian`,
  `Papers.arxiv_2104_00135.hasDerivWithinAt_case2Lagrangian_u₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Lagrangian_u₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Lagrangian_u₂`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Lagrangian_v₁`,
  `Papers.arxiv_2104_00135.hasDerivAt_case2Lagrangian_v₂`,
  `Papers.arxiv_2104_00135.deriv_case2Lagrangian_v₂_ne_unscaled_class385Train`,
  `Papers.arxiv_2104_00135.case2Lagrangian_stationary_within_iff`,
  `Papers.arxiv_2104_00135.case2Lagrangian_stationary_iff`.
* Concrete Class 385 feasibility and stationarity witnesses:
  `Papers.arxiv_2104_00135.class385Train_brakingSpeed_lt_rapidBrake`,
  `Papers.arxiv_2104_00135.class385Train_case1_witness`,
  `Papers.arxiv_2104_00135.class385Train_case2_witness`.

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`):
  * Appendix A.1, Eqs. (57)–(61) (lines 1328–1411):
    `case1Hold1`, `case1Hold2`, `case1Time1`, `case1Time2`, `case1Cost`, `case1Lagrangian`,
    `hasDerivWithinAt_case1Lagrangian_u₁`, `hasDerivAt_case1Lagrangian_u₁`,
    `hasDerivAt_case1Lagrangian_u₂`, `hasDerivAt_case1Lagrangian_v₁`,
    `hasDerivAt_case1Lagrangian_v₂`, `case1Lagrangian_stationary_within_iff`,
    `case1Lagrangian_stationary_iff`, `case2Time2`, `case2Cost`, `case2Lagrangian`,
    `hasDerivWithinAt_case2Lagrangian_u₁`, `hasDerivAt_case2Lagrangian_u₁`,
    `hasDerivAt_case2Lagrangian_u₂`, `hasDerivAt_case2Lagrangian_v₁`,
    `hasDerivAt_case2Lagrangian_v₂`, `deriv_case2Lagrangian_v₂_ne_unscaled_class385Train`,
    `case2Lagrangian_stationary_within_iff`, `case2Lagrangian_stationary_iff`.
  * §10, Case Study 3 (lines 854–879):
    `class385Train_brakingSpeed_lt_rapidBrake`, `class385Train_case1_witness`,
    `class385Train_case2_witness`.

## Formalization Notes

* In Appendix A.1, Case 2 (line 1403 of `arXiv:2104.00135v4`, `tsft_arxiv_20220616.tex`), the
  displayed partial derivative
  $\partial \mathcal{J} / \partial V_2 = [\varphi(V_2) - \lambda V_2 + \mu_2] H(V_2) /
  (H(V_2) - r(V_2))$ omits the denominator factor $r(V_2)$ arising from
  $1 / (H(V_2) - r(V_2)) + 1 / r(V_2) = H(V_2) / (r(V_2) (H(V_2) - r(V_2)))$
  (`hasDerivAt_case2Lagrangian_v₂`, `deriv_case2Lagrangian_v₂_ne_unscaled_class385Train`). Because
  $r(V_2) > 0$ for $V_2 > 0$, the resulting stationarity condition
  $\varphi(V_2) - \lambda V_2 + \mu_2 = 0$ on line 1405 is unaffected.
-/

public section

namespace Papers.arxiv_2104_00135

private lemma accelTimeIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelTimeIntegrand M v = 1 / (M.tractionBound v - M.resistance v) := by rfl

private lemma accelDistIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelDistIntegrand M v = v / (M.tractionBound v - M.resistance v) := by rfl

private lemma accelCostIntegrand_def (M : TrainPerformance) (v : ℝ) :
    accelCostIntegrand M v = v * M.tractionBound v / (M.tractionBound v - M.resistance v) := by rfl

private lemma coastTimeIntegrand_def (R : TrainResistance) (v : ℝ) :
    coastTimeIntegrand R v = 1 / R.resistance v := by rfl

private lemma coastDistIntegrand_def (R : TrainResistance) (v : ℝ) :
    coastDistIntegrand R v = v / R.resistance v := by rfl

private lemma brakeTimeIntegrand_def (M : TrainPerformance) (v : ℝ) :
    brakeTimeIntegrand M v = 1 / (M.brakingBound v + M.resistance v) := by rfl

private lemma brakeDistIntegrand_def (M : TrainPerformance) (v : ℝ) :
    brakeDistIntegrand M v = v / (M.brakingBound v + M.resistance v) := by rfl

private lemma class385Train_resistance_eq (v : ℝ) :
    class385Train.resistance v = 12 / 100 + 1 / 10000 * v + 4 / 100000 * v ^ 2 := by rfl

private lemma class385Train_tractionBound_eq (v : ℝ) :
    class385Train.tractionBound v = powerLimitedBound (84 / 100) (91 / 10) v := by rfl

private lemma class385Train_brakingBound_eq (v : ℝ) :
    class385Train.brakingBound v = powerLimitedBound 1 (1083 / 100) v := by rfl

private lemma class385Train_psi_eq (v : ℝ) :
    class385Train.psi v = v ^ 2 * (1 / 10000 + 2 * (4 / 100000) * v) :=
  davisResistance_psi _ _ _ (by norm_num) (by norm_num) (by norm_num) v

private lemma class385Train_phiDeriv_eq (v : ℝ) :
    class385Train.phiDeriv v = 12 / 100 + 2 * (1 / 10000) * v + 3 * (4 / 100000) * v ^ 2 :=
  davisResistance_phiDeriv _ _ _ (by norm_num) (by norm_num) (by norm_num) v

private lemma hasDerivAt_integral_upper {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hmem : b ∈ s) (hcont : ContinuousOn f s)
    (hint : IntervalIntegrable f MeasureTheory.volume a b) :
    HasDerivAt (fun w ↦ ∫ v in a..w, f v) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hint
    ⟨s, hs.mem_nhds hmem, hcont.aestronglyMeasurable hs.measurableSet⟩
    (hcont.continuousAt (hs.mem_nhds hmem))

private lemma hasDerivAt_integral_lower {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hmem : a ∈ s) (hcont : ContinuousOn f s)
    (hint : IntervalIntegrable f MeasureTheory.volume a b) :
    HasDerivAt (fun w ↦ ∫ v in w..b, f v) (-f a) a :=
  intervalIntegral.integral_hasDerivAt_left hint
    ⟨s, hs.mem_nhds hmem, hcont.aestronglyMeasurable hs.measurableSet⟩
    (hcont.continuousAt (hs.mem_nhds hmem))

private lemma hasDerivWithinAt_Ici_integral_upper {f : ℝ → ℝ} {a u S : ℝ}
    (hu : 0 ≤ u) (huS : u < S) (hcont : ContinuousOn f (Set.Ico 0 S))
    (hint : IntervalIntegrable f MeasureTheory.volume a u) :
    HasDerivWithinAt (fun w ↦ ∫ v in a..w, f v) (f u) (Set.Ici 0) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hmem : Set.Ioo 0 S ∈ nhdsWithin 0 (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds huS)
    have hmeas : StronglyMeasurableAtFilter f (nhdsWithin 0 (Set.Ioi 0)) MeasureTheory.volume :=
      ⟨Set.Ioo 0 S, hmem,
        (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hc : ContinuousWithinAt f (Set.Ioi 0) 0 :=
      (hcont 0 ⟨le_rfl, huS⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Set.Ioo_subset_Ico_self)
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hc
  · exact (hasDerivAt_integral_upper isOpen_Ioo ⟨hu_pos, huS⟩
      (hcont.mono Set.Ioo_subset_Ico_self) hint).hasDerivWithinAt

private lemma hasDerivWithinAt_Ici_integral_lower {f : ℝ → ℝ} {u b S : ℝ}
    (hu : 0 ≤ u) (huS : u < S) (hcont : ContinuousOn f (Set.Ico 0 S))
    (hint : IntervalIntegrable f MeasureTheory.volume u b) :
    HasDerivWithinAt (fun w ↦ ∫ v in w..b, f v) (-f u) (Set.Ici 0) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hmem : Set.Ioo 0 S ∈ nhdsWithin 0 (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds huS)
    have hmeas : StronglyMeasurableAtFilter f (nhdsWithin 0 (Set.Ioi 0)) MeasureTheory.volume :=
      ⟨Set.Ioo 0 S, hmem,
        (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hc : ContinuousWithinAt f (Set.Ioi 0) 0 :=
      (hcont 0 ⟨le_rfl, huS⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Set.Ioo_subset_Ico_self)
    exact intervalIntegral.integral_hasDerivWithinAt_left hint hmeas hc
  · exact (hasDerivAt_integral_lower isOpen_Ioo ⟨hu_pos, huS⟩
      (hcont.mono Set.Ioo_subset_Ico_self) hint).hasDerivWithinAt

/-! ### Two-Speedhold Intermediate-Time Lagrangian and Stationarity -/

/-- Speedhold length $\xi_1(U_1)$ on the first track section $[x_0, x_1]$ before reaching speed
$U_1$ at the intermediate signal $x_1$. -/
noncomputable def case1Hold1 (M : TrainPerformance) (x₀ x₁ u₁ : ℝ) : ℝ :=
  x₁ - x₀ - ∫ v in 0..u₁, accelDistIntegrand M v

/-- Unfolding lemma for `case1Hold1`. -/
theorem case1Hold1_def (M : TrainPerformance) (x₀ x₁ u₁ : ℝ) :
    case1Hold1 M x₀ x₁ u₁ = x₁ - x₀ - ∫ v in 0..u₁, accelDistIntegrand M v := by rfl

/-- Speedhold length $\xi_2(U_1, U_2, V_2)$ on the second track section $[x_1, x_2]$ for a
two-section strategy accelerating from $U_1$ to $V_2$, coasting to $U_2$, and braking to rest. -/
noncomputable def case1Hold2 (M : TrainPerformance) (x₁ x₂ u₁ u₂ v₂ : ℝ) : ℝ :=
  x₂ - x₁ - (∫ v in u₁..v₂, accelDistIntegrand M v) -
    (∫ v in u₂..v₂, coastDistIntegrand M.toTrainResistance v) -
    (∫ v in 0..u₂, brakeDistIntegrand M v)

/-- Unfolding lemma for `case1Hold2`. -/
theorem case1Hold2_def (M : TrainPerformance) (x₁ x₂ u₁ u₂ v₂ : ℝ) :
    case1Hold2 M x₁ x₂ u₁ u₂ v₂ =
      x₂ - x₁ - (∫ v in u₁..v₂, accelDistIntegrand M v) -
        (∫ v in u₂..v₂, coastDistIntegrand M.toTrainResistance v) -
        (∫ v in 0..u₂, brakeDistIntegrand M v) := by rfl

/-- First-section traversal time $\tau_1(U_1, V_1)$ with initial acceleration to $U_1$ and
speedhold at $V_1$. -/
noncomputable def case1Time1 (M : TrainPerformance) (x₀ x₁ u₁ v₁ : ℝ) : ℝ :=
  (∫ v in 0..u₁, accelTimeIntegrand M v) + case1Hold1 M x₀ x₁ u₁ / v₁

/-- Unfolding lemma for `case1Time1`. -/
theorem case1Time1_def (M : TrainPerformance) (x₀ x₁ u₁ v₁ : ℝ) :
    case1Time1 M x₀ x₁ u₁ v₁ =
      (∫ v in 0..u₁, accelTimeIntegrand M v) + case1Hold1 M x₀ x₁ u₁ / v₁ := by rfl

/-- Second-section traversal time $\tau_2(U_1, U_2, V_2)$ with a speedhold phase at $V_2$. -/
noncomputable def case1Time2 (M : TrainPerformance) (x₁ x₂ u₁ u₂ v₂ : ℝ) : ℝ :=
  (∫ v in u₁..v₂, accelTimeIntegrand M v) +
    (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v) +
    (∫ v in 0..u₂, brakeTimeIntegrand M v) +
    case1Hold2 M x₁ x₂ u₁ u₂ v₂ / v₂

/-- Unfolding lemma for `case1Time2`. -/
theorem case1Time2_def (M : TrainPerformance) (x₁ x₂ u₁ u₂ v₂ : ℝ) :
    case1Time2 M x₁ x₂ u₁ u₂ v₂ =
      (∫ v in u₁..v₂, accelTimeIntegrand M v) +
        (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in 0..u₂, brakeTimeIntegrand M v) +
        case1Hold2 M x₁ x₂ u₁ u₂ v₂ / v₂ := by rfl

/-- Total tractive energy cost of the two-speedhold intermediate-time strategy. -/
noncomputable def case1Cost (M : TrainPerformance) (x₀ x₁ x₂ u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  (∫ v in 0..v₂, accelCostIntegrand M v) +
    M.resistance v₁ * case1Hold1 M x₀ x₁ u₁ +
    M.resistance v₂ * case1Hold2 M x₁ x₂ u₁ u₂ v₂

/-- Unfolding lemma for `case1Cost`. -/
theorem case1Cost_def (M : TrainPerformance) (x₀ x₁ x₂ u₁ u₂ v₁ v₂ : ℝ) :
    case1Cost M x₀ x₁ x₂ u₁ u₂ v₁ v₂ =
      (∫ v in 0..v₂, accelCostIntegrand M v) +
        M.resistance v₁ * case1Hold1 M x₀ x₁ u₁ +
        M.resistance v₂ * case1Hold2 M x₁ x₂ u₁ u₂ v₂ := by rfl

/-- Lagrangian for the two-speedhold intermediate-time problem with multipliers $\mu_1, \mu_2$. -/
noncomputable def case1Lagrangian (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  case1Cost M x₀ x₁ x₂ u₁ u₂ v₁ v₂ +
    μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁) +
    μ₂ * (case1Time2 M x₁ x₂ u₁ u₂ v₂ - h₂ + h₁)

/-- Unfolding lemma for `case1Lagrangian`. -/
theorem case1Lagrangian_def (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) :
    case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ =
      case1Cost M x₀ x₁ x₂ u₁ u₂ v₁ v₂ +
        μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁) +
        μ₂ * (case1Time2 M x₁ x₂ u₁ u₂ v₂ - h₂ + h₁) := by rfl

/-- Right-sided partial derivative of `case1Lagrangian` with respect to $u_1$ on $[0, \infty)$ for
$0 \le u_1 < V_{\sup}$, $0 < v_1$, and $0 < v_2 < V_{\sup}$. -/
theorem hasDerivWithinAt_case1Lagrangian_u₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivWithinAt (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂)
      ((u₁ * (M.resistance v₂ - M.resistance v₁) + μ₁ * (1 - u₁ / v₁) - μ₂ * (1 - u₁ / v₂)) /
        (M.tractionBound u₁ - M.resistance u₁)) (Set.Ici 0) u₁ := by
  have hd_u := hasDerivWithinAt_Ici_integral_upper (a := 0) hu₁ hu₁_sup
    (continuousOn_accelDistIntegrand M)
    (intervalIntegrable_accelDistIntegrand M le_rfl hu₁ M.vSup_pos hu₁_sup)
  have ht_u := hasDerivWithinAt_Ici_integral_upper (a := 0) hu₁ hu₁_sup
    (continuousOn_accelTimeIntegrand M)
    (intervalIntegrable_accelTimeIntegrand M le_rfl hu₁ M.vSup_pos hu₁_sup)
  have hd_l := hasDerivWithinAt_Ici_integral_lower (b := v₂) hu₁ hu₁_sup
    (continuousOn_accelDistIntegrand M)
    (intervalIntegrable_accelDistIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have ht_l := hasDerivWithinAt_Ici_integral_lower (b := v₂) hu₁ hu₁_sup
    (continuousOn_accelTimeIntegrand M)
    (intervalIntegrable_accelTimeIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hh₁ : HasDerivWithinAt (fun w ↦ case1Hold1 M x₀ x₁ w)
      (-accelDistIntegrand M u₁) (Set.Ici 0) u₁ :=
    ((hasDerivWithinAt_const u₁ _ (x₁ - x₀)).sub hd_u).congr_deriv (by ring)
  have hh₂ : HasDerivWithinAt (fun w ↦ case1Hold2 M x₁ x₂ w u₂ v₂)
      (accelDistIntegrand M u₁) (Set.Ici 0) u₁ := by
    have h1 := ((hasDerivWithinAt_const u₁ _ (x₂ - x₁)).sub hd_l).sub
      (hasDerivWithinAt_const u₁ _ (∫ v in u₂..v₂, coastDistIntegrand M.toTrainResistance v))
    have h2 := h1.sub (hasDerivWithinAt_const u₁ _ (∫ v in 0..u₂, brakeDistIntegrand M v))
    exact h2.congr_deriv (by ring)
  have ht₁ : HasDerivWithinAt (fun w ↦ case1Time1 M x₀ x₁ w v₁)
      (accelTimeIntegrand M u₁ - accelDistIntegrand M u₁ / v₁) (Set.Ici 0) u₁ :=
    (ht_u.add (hh₁.div_const v₁)).congr_deriv (by ring)
  have ht₂ : HasDerivWithinAt (fun w ↦ case1Time2 M x₁ x₂ w u₂ v₂)
      (-accelTimeIntegrand M u₁ + accelDistIntegrand M u₁ / v₂) (Set.Ici 0) u₁ := by
    have h1 := ((ht_l.add (hasDerivWithinAt_const u₁ _
        (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v))).add
      (hasDerivWithinAt_const u₁ _ (∫ v in 0..u₂, brakeTimeIntegrand M v))).add
      (hh₂.div_const v₂)
    exact h1.congr_deriv (by ring)
  have hc : HasDerivWithinAt (fun w ↦ case1Cost M x₀ x₁ x₂ w u₂ v₁ v₂)
      (-M.resistance v₁ * accelDistIntegrand M u₁ + M.resistance v₂ * accelDistIntegrand M u₁)
      (Set.Ici 0) u₁ := by
    have h1 := ((hasDerivWithinAt_const u₁ _ (∫ v in 0..v₂, accelCostIntegrand M v)).add
      (hh₁.const_mul (M.resistance v₁))).add (hh₂.const_mul (M.resistance v₂))
    exact h1.congr_deriv (by ring)
  have hlag := ((hc.add ((ht₁.sub (hasDerivWithinAt_const u₁ _ h₁)).const_mul μ₁)).add
    (((ht₂.sub (hasDerivWithinAt_const u₁ _ h₂)).add
      (hasDerivWithinAt_const u₁ _ h₁)).const_mul μ₂))
  refine hlag.congr_deriv ?_
  have hHr : M.tractionBound u₁ - M.resistance u₁ ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hu₁ hu₁_sup).ne'
  simp only [accelDistIntegrand_def, accelTimeIntegrand_def]
  field_simp [hv₁.ne', hv₂.ne']
  ring

/-- Interior two-sided partial derivative of `case1Lagrangian` with respect to $u_1$ for
$0 < u_1 < V_{\sup}$, $0 < v_1$, and $0 < v_2 < V_{\sup}$. -/
theorem hasDerivAt_case1Lagrangian_u₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 < u₁) (hu₁_sup : u₁ < M.vSup)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivAt (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂)
      ((u₁ * (M.resistance v₂ - M.resistance v₁) + μ₁ * (1 - u₁ / v₁) - μ₂ * (1 - u₁ / v₂)) /
        (M.tractionBound u₁ - M.resistance u₁)) u₁ :=
  (hasDerivWithinAt_case1Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂
    hu₁.le hu₁_sup hv₁ hv₂ hv₂_sup).hasDerivAt (Ici_mem_nhds hu₁)

/-- Partial derivative of `case1Lagrangian` with respect to $u_2$ for $u_2 > 0$ and $v_2 > 0$. -/
theorem hasDerivAt_case1Lagrangian_u₂ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) :
    HasDerivAt (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ w v₁ v₂)
      ((u₂ * M.resistance v₂ - μ₂ * (1 - u₂ / v₂)) *
        (1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂))) u₂ := by
  have hcd_l := hasDerivAt_integral_lower isOpen_Ioi hu₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂)
  have hct_l := hasDerivAt_integral_lower isOpen_Ioi hu₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂)
  have hbd := hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu₂.le)
  have hbt := hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu₂.le)
  have hh₂ : HasDerivAt (fun w ↦ case1Hold2 M x₁ x₂ u₁ w v₂)
      (coastDistIntegrand M.toTrainResistance u₂ - brakeDistIntegrand M u₂) u₂ := by
    have h1 := (((hasDerivAt_const u₂ (x₂ - x₁)).fun_sub
      (hasDerivAt_const u₂ (∫ v in u₁..v₂, accelDistIntegrand M v))).fun_sub hcd_l).fun_sub hbd
    exact h1.congr_deriv (by ring)
  have ht₂ : HasDerivAt (fun w ↦ case1Time2 M x₁ x₂ u₁ w v₂)
      (-coastTimeIntegrand M.toTrainResistance u₂ + brakeTimeIntegrand M u₂ +
        (coastDistIntegrand M.toTrainResistance u₂ - brakeDistIntegrand M u₂) / v₂) u₂ := by
    have h1 :=
      (((hasDerivAt_const u₂ (∫ v in u₁..v₂, accelTimeIntegrand M v)).fun_add hct_l).fun_add
        hbt).fun_add (hh₂.div_const v₂)
    exact h1.congr_deriv (by ring)
  have hc : HasDerivAt (fun w ↦ case1Cost M x₀ x₁ x₂ u₁ w v₁ v₂)
      (M.resistance v₂ * (coastDistIntegrand M.toTrainResistance u₂ - brakeDistIntegrand M u₂))
      u₂ := by
    have h1 := ((hasDerivAt_const u₂ (∫ v in 0..v₂, accelCostIntegrand M v)).fun_add
      (hasDerivAt_const u₂ (M.resistance v₁ * case1Hold1 M x₀ x₁ u₁))).fun_add
      (hh₂.const_mul (M.resistance v₂))
    exact h1.congr_deriv (by ring)
  have hlag := ((hc.fun_add (hasDerivAt_const u₂ (μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁)))).fun_add
    (((ht₂.fun_sub (hasDerivAt_const u₂ h₂)).fun_add (hasDerivAt_const u₂ h₁)).const_mul μ₂))
  refine hlag.congr_deriv ?_
  rw [coastDistIntegrand_eq_mul, brakeDistIntegrand_eq_mul]
  simp only [coastTimeIntegrand_def, brakeTimeIntegrand_def]
  field_simp [hv₂.ne']
  ring

/-- Partial derivative of `case1Lagrangian` with respect to $v_1$ for $v_1 > 0$. -/
theorem hasDerivAt_case1Lagrangian_v₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hv₁ : 0 < v₁) :
    HasDerivAt (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ w v₂)
      ((deriv M.resistance v₁ - μ₁ / v₁ ^ 2) * case1Hold1 M x₀ x₁ u₁) v₁ := by
  have hres := (M.differentiableOn_resistance v₁ hv₁.le).hasDerivAt
  have hc : HasDerivAt (fun w ↦ case1Cost M x₀ x₁ x₂ u₁ u₂ w v₂)
      (deriv M.resistance v₁ * case1Hold1 M x₀ x₁ u₁) v₁ := by
    have h1 := ((hasDerivAt_const v₁ (∫ v in 0..v₂, accelCostIntegrand M v)).fun_add
      (hres.mul_const (case1Hold1 M x₀ x₁ u₁))).fun_add
      (hasDerivAt_const v₁ (M.resistance v₂ * case1Hold2 M x₁ x₂ u₁ u₂ v₂))
    exact h1.congr_deriv (by ring)
  have hinv : HasDerivAt (fun w ↦ (1 : ℝ) / w) (-1 / v₁ ^ 2) v₁ := by
    simpa [one_div, neg_div] using hasDerivAt_inv hv₁.ne'
  have ht₁ : HasDerivAt (fun w ↦ case1Time1 M x₀ x₁ u₁ w)
      (-case1Hold1 M x₀ x₁ u₁ / v₁ ^ 2) v₁ := by
    have h1 := (hasDerivAt_const v₁ (∫ v in 0..u₁, accelTimeIntegrand M v)).fun_add
      ((hasDerivAt_const v₁ (case1Hold1 M x₀ x₁ u₁)).fun_mul hinv)
    have h2 : (fun w ↦ case1Time1 M x₀ x₁ u₁ w) =
        fun w ↦ (∫ v in 0..u₁, accelTimeIntegrand M v) + case1Hold1 M x₀ x₁ u₁ * (1 / w) := by
      ext w; simp [case1Time1_def, div_eq_mul_inv]
    rw [h2]
    exact h1.congr_deriv (by ring)
  have hlag := ((hc.fun_add ((ht₁.fun_sub (hasDerivAt_const v₁ h₁)).const_mul μ₁)).fun_add
    (hasDerivAt_const v₁ (μ₂ * (case1Time2 M x₁ x₂ u₁ u₂ v₂ - h₂ + h₁))))
  exact hlag.congr_deriv (by ring)

/-- Partial derivative of `case1Lagrangian` with respect to $v_2$ for $0 \le u_1 < V_{\sup}$,
$u_2 > 0$, and $0 < v_2 < V_{\sup}$. -/
theorem hasDerivAt_case1Lagrangian_v₂ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivAt (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ w)
      ((deriv M.resistance v₂ - μ₂ / v₂ ^ 2) * case1Hold2 M x₁ x₂ u₁ u₂ v₂) v₂ := by
  have hac := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hv₂ hv₂_sup).2.2
  have had := hasDerivAt_integral_upper isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hat := hasDerivAt_integral_upper isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelTimeIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hcd := hasDerivAt_integral_upper isOpen_Ioi hv₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂)
  have hct := hasDerivAt_integral_upper isOpen_Ioi hv₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂)
  have hh₂ : HasDerivAt (fun w ↦ case1Hold2 M x₁ x₂ u₁ u₂ w)
      (-(accelDistIntegrand M v₂ + coastDistIntegrand M.toTrainResistance v₂)) v₂ := by
    have h1 := (((hasDerivAt_const v₂ (x₂ - x₁)).fun_sub had).fun_sub hcd).fun_sub
      (hasDerivAt_const v₂ (∫ v in 0..u₂, brakeDistIntegrand M v))
    exact h1.congr_deriv (by ring)
  have hdiv : HasDerivAt (fun w ↦ case1Hold2 M x₁ x₂ u₁ u₂ w / w)
      ((-(accelDistIntegrand M v₂ + coastDistIntegrand M.toTrainResistance v₂) * v₂ -
        case1Hold2 M x₁ x₂ u₁ u₂ v₂ * 1) / v₂ ^ 2) v₂ :=
    hh₂.fun_div (hasDerivAt_id' v₂) hv₂.ne'
  have ht₂ : HasDerivAt (fun w ↦ case1Time2 M x₁ x₂ u₁ u₂ w)
      (-case1Hold2 M x₁ x₂ u₁ u₂ v₂ / v₂ ^ 2) v₂ := by
    have h1 := ((hat.fun_add hct).fun_add
      (hasDerivAt_const v₂ (∫ v in 0..u₂, brakeTimeIntegrand M v))).fun_add hdiv
    refine h1.congr_deriv ?_
    rw [accelDistIntegrand_eq_mul, coastDistIntegrand_eq_mul]
    field_simp [hv₂.ne']
    ring
  have hres := (M.differentiableOn_resistance v₂ hv₂.le).hasDerivAt
  have hcancel : accelCostIntegrand M v₂ -
      M.resistance v₂ *
        (accelDistIntegrand M v₂ + coastDistIntegrand M.toTrainResistance v₂) = 0 := by
    have hr : M.resistance v₂ ≠ 0 := (M.resistance_pos hv₂).ne'
    have hHr : M.tractionBound v₂ - M.resistance v₂ ≠ 0 :=
      (M.tractionBound_sub_resistance_pos hv₂.le hv₂_sup).ne'
    simp only [accelCostIntegrand_def, accelDistIntegrand_def, coastDistIntegrand_def]
    field_simp
    ring
  have hc : HasDerivAt (fun w ↦ case1Cost M x₀ x₁ x₂ u₁ u₂ v₁ w)
      (deriv M.resistance v₂ * case1Hold2 M x₁ x₂ u₁ u₂ v₂) v₂ := by
    have h1 := (hac.fun_add (hasDerivAt_const v₂ (M.resistance v₁ * case1Hold1 M x₀ x₁ u₁))).fun_add
      (hres.fun_mul hh₂)
    refine h1.congr_deriv ?_
    linear_combination hcancel
  have hlag := ((hc.fun_add (hasDerivAt_const v₂ (μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁)))).fun_add
    (((ht₂.fun_sub (hasDerivAt_const v₂ h₂)).fun_add (hasDerivAt_const v₂ h₁)).const_mul μ₂))
  exact hlag.congr_deriv (by ring)

/-- Complete `↔` stationarity characterization of the two-speedhold Lagrangian with respect to the
four decision variables $(U_1, U_2, V_1, V_2)$ using `derivWithin` on $[0, \infty)$ for $U_1$. -/
theorem case1Lagrangian_stationary_within_iff (M : TrainPerformance)
    {x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) (hvv : v₁ ≠ v₂)
    (hξ₁ : case1Hold1 M x₀ x₁ u₁ ≠ 0) (hξ₂ : case1Hold2 M x₁ x₂ u₁ u₂ v₂ ≠ 0) :
    (derivWithin (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂) (Set.Ici 0) u₁ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ w v₁ v₂) u₂ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ w v₂) v₁ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ w) v₂ = 0) ↔
      (μ₁ = M.psi v₁ ∧ μ₂ = M.psi v₂ ∧ u₂ = M.brakingSpeed v₂ ∧ u₁ = M.switchingSpeed v₁ v₂) := by
  have hd₁ : derivWithin (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂)
      (Set.Ici 0) u₁ =
      (u₁ * (M.resistance v₂ - M.resistance v₁) + μ₁ * (1 - u₁ / v₁) - μ₂ * (1 - u₁ / v₂)) /
        (M.tractionBound u₁ - M.resistance u₁) :=
    (hasDerivWithinAt_case1Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hv₁ hv₂ hv₂_sup).derivWithin (uniqueDiffOn_Ici _ _ hu₁)
  have hd₂ : deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ w v₁ v₂) u₂ =
      (u₂ * M.resistance v₂ - μ₂ * (1 - u₂ / v₂)) *
        (1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂)) :=
    (hasDerivAt_case1Lagrangian_u₂ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ hu₂ hv₂).deriv
  have hd₃ : deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ w v₂) v₁ =
      (deriv M.resistance v₁ - μ₁ / v₁ ^ 2) * case1Hold1 M x₀ x₁ u₁ :=
    (hasDerivAt_case1Lagrangian_v₁ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ hv₁).deriv
  have hd₄ : deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ w) v₂ =
      (deriv M.resistance v₂ - μ₂ / v₂ ^ 2) * case1Hold2 M x₁ x₂ u₁ u₂ v₂ :=
    (hasDerivAt_case1Lagrangian_v₂ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hu₂ hv₂ hv₂_sup).deriv
  have hHr : M.tractionBound u₁ - M.resistance u₁ ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hu₁ hu₁_sup).ne'
  have hΔ : 1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂) ≠ 0 := by
    have hr : 0 < M.resistance u₂ := M.resistance_pos hu₂
    have hK : 0 < M.brakingBound u₂ := M.brakingBound_pos hu₂.le
    intro hzero
    have hinv := sub_eq_zero.mp hzero
    rw [one_div, one_div, inv_inj] at hinv
    linarith
  have hmu_eq : ∀ {v μ : ℝ}, 0 < v → (deriv M.resistance v - μ / v ^ 2 = 0 ↔ μ = M.psi v) := by
    intro v μ hv
    rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hv.ne'), TrainResistance.psi_def]
    constructor <;> intro h <;> linarith
  rw [hd₁, hd₂, hd₃, hd₄, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_left hHr, or_iff_left hΔ, or_iff_left hξ₁, or_iff_left hξ₂,
    hmu_eq hv₁, hmu_eq hv₂]
  constructor
  · rintro ⟨h1, h2, rfl, rfl⟩
    have hu₂_eq : u₂ = M.brakingSpeed v₂ := by
      have hphi := M.phi_add_psi hv₂.le
      rw [TrainResistance.phi_def] at hphi
      have hprod : M.phiDeriv v₂ * u₂ - M.psi v₂ = 0 := by
        have h' : v₂ * (M.phiDeriv v₂ * u₂ - M.psi v₂) = 0 := by
          field_simp [hv₂.ne'] at h2
          linear_combination h2 - u₂ * hphi
        exact (mul_eq_zero.mp h').resolve_left hv₂.ne'
      rw [TrainResistance.brakingSpeed_of_pos M.toTrainResistance hv₂,
        eq_div_iff (M.phiDeriv_pos hv₂).ne']
      linarith
    have hu₁_eq : u₁ = M.switchingSpeed v₁ v₂ := by
      have hphi₁ := M.phi_add_psi hv₁.le
      have hphi₂ := M.phi_add_psi hv₂.le
      rw [TrainResistance.phi_def] at hphi₁ hphi₂
      have hden : M.phiDeriv v₂ - M.phiDeriv v₁ ≠ 0 :=
        M.phiDeriv_sub_ne_zero hv₂.le hv₁.le hvv.symm
      have hnum : (M.phiDeriv v₂ - M.phiDeriv v₁) * u₁ = M.psi v₂ - M.psi v₁ := by
        have h' : v₁ * v₂ * (u₁ * (M.phiDeriv v₂ - M.phiDeriv v₁) - (M.psi v₂ - M.psi v₁)) = 0 := by
          have hv12 : v₁ * v₂ * (u₁ * (M.resistance v₂ - M.resistance v₁) +
              M.psi v₁ * (1 - u₁ / v₁) - M.psi v₂ * (1 - u₁ / v₂)) = 0 := by
            rw [h1]; ring
          field_simp [hv₁.ne', hv₂.ne'] at hv12
          linear_combination hv12 + u₁ * v₂ * hphi₁ - u₁ * v₁ * hphi₂
        have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hv₁.ne' hv₂.ne')
        linarith
      rw [M.switchingSpeed_comm v₁ v₂, M.switchingSpeed_of_ne hvv.symm, eq_div_iff hden]
      linarith
    exact ⟨rfl, rfl, hu₂_eq, hu₁_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hphi₁ := M.phi_add_psi hv₁.le
    have hphi₂ := M.phi_add_psi hv₂.le
    rw [TrainResistance.phi_def] at hphi₁ hphi₂
    refine ⟨?_, ?_, rfl, rfl⟩
    · have hcan := M.switchingSpeed_linear_cancel hv₁.le hv₂.le
      have hmul : v₁ * v₂ *
          (M.switchingSpeed v₁ v₂ * (M.resistance v₂ - M.resistance v₁) +
            M.psi v₁ * (1 - M.switchingSpeed v₁ v₂ / v₁) -
            M.psi v₂ * (1 - M.switchingSpeed v₁ v₂ / v₂)) = 0 := by
        field_simp [hv₁.ne', hv₂.ne']
        linear_combination v₁ * v₂ * hcan -
          M.switchingSpeed v₁ v₂ * v₂ * hphi₁ + M.switchingSpeed v₁ v₂ * v₁ * hphi₂
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hv₁.ne' hv₂.ne')
    · have hcan := M.phiDeriv_mul_brakingSpeed_sub_psi hv₂
      have hmul : v₂ * (M.brakingSpeed v₂ * M.resistance v₂ -
          M.psi v₂ * (1 - M.brakingSpeed v₂ / v₂)) = 0 := by
        field_simp [hv₂.ne']
        linear_combination M.brakingSpeed v₂ * hphi₂ + v₂ * hcan
      exact (mul_eq_zero.mp hmul).resolve_left hv₂.ne'

/-- Interior `↔` stationarity characterization of the two-speedhold Lagrangian with respect to
$(U_1, U_2, V_1, V_2)$ when $0 < U_1 < V_{\sup}$. -/
theorem case1Lagrangian_stationary_iff (M : TrainPerformance)
    {x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 < u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) (hvv : v₁ ≠ v₂)
    (hξ₁ : case1Hold1 M x₀ x₁ u₁ ≠ 0) (hξ₂ : case1Hold2 M x₁ x₂ u₁ u₂ v₂ ≠ 0) :
    (deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂) u₁ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ w v₁ v₂) u₂ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ w v₂) v₁ = 0 ∧
      deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ w) v₂ = 0) ↔
      (μ₁ = M.psi v₁ ∧ μ₂ = M.psi v₂ ∧ u₂ = M.brakingSpeed v₂ ∧ u₁ = M.switchingSpeed v₁ v₂) := by
  have heq : deriv (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂) u₁ =
      derivWithin (fun w ↦ case1Lagrangian M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂) (Set.Ici 0) u₁ := by
    rw [(hasDerivAt_case1Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hv₁ hv₂ hv₂_sup).deriv,
      (hasDerivWithinAt_case1Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁.le hu₁_sup hv₁ hv₂ hv₂_sup).derivWithin (uniqueDiffOn_Ici _ _ hu₁.le)]
  rw [heq]
  exact case1Lagrangian_stationary_within_iff M hu₁.le hu₁_sup hu₂ hv₁ hv₂ hv₂_sup hvv hξ₁ hξ₂

/-! ### Rapid-Transit Final-Section Lagrangian and Stationarity -/

/-- Second-section traversal time $\tau_2(U_1, U_2, V_2)$ for a rapid-transit final section
without speedhold. -/
noncomputable def case2Time2 (M : TrainPerformance) (u₁ u₂ v₂ : ℝ) : ℝ :=
  (∫ v in u₁..v₂, accelTimeIntegrand M v) +
    (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v) +
    (∫ v in 0..u₂, brakeTimeIntegrand M v)

/-- Unfolding lemma for `case2Time2`. -/
theorem case2Time2_def (M : TrainPerformance) (u₁ u₂ v₂ : ℝ) :
    case2Time2 M u₁ u₂ v₂ =
      (∫ v in u₁..v₂, accelTimeIntegrand M v) +
        (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in 0..u₂, brakeTimeIntegrand M v) := by rfl

/-- Total tractive energy cost of the intermediate-time strategy without a speedhold phase on
the second section. -/
noncomputable def case2Cost (M : TrainPerformance) (x₀ x₁ u₁ v₁ v₂ : ℝ) : ℝ :=
  (∫ v in 0..v₂, accelCostIntegrand M v) + M.resistance v₁ * case1Hold1 M x₀ x₁ u₁

/-- Unfolding lemma for `case2Cost`. -/
theorem case2Cost_def (M : TrainPerformance) (x₀ x₁ u₁ v₁ v₂ : ℝ) :
    case2Cost M x₀ x₁ u₁ v₁ v₂ =
      (∫ v in 0..v₂, accelCostIntegrand M v) + M.resistance v₁ * case1Hold1 M x₀ x₁ u₁ := by rfl

/-- Lagrangian for the no-second-speedhold intermediate-time problem with distance multiplier
$\lambda$ and time multipliers $\mu_1, \mu_2$. -/
noncomputable def case2Lagrangian (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) : ℝ :=
  case2Cost M x₀ x₁ u₁ v₁ v₂ +
    lam * case1Hold2 M x₁ x₂ u₁ u₂ v₂ +
    μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁) +
    μ₂ * (case2Time2 M u₁ u₂ v₂ - h₂ + h₁)

/-- Unfolding lemma for `case2Lagrangian`. -/
theorem case2Lagrangian_def (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) :
    case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ =
      case2Cost M x₀ x₁ u₁ v₁ v₂ +
        lam * case1Hold2 M x₁ x₂ u₁ u₂ v₂ +
        μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁) +
        μ₂ * (case2Time2 M u₁ u₂ v₂ - h₂ + h₁) := by rfl

/-- Right-sided partial derivative of `case2Lagrangian` with respect to $u_1$ on $[0, \infty)$ for
$0 \le u_1 < V_{\sup}$, $0 < v_1$, and $0 < v_2 < V_{\sup}$. -/
theorem hasDerivWithinAt_case2Lagrangian_u₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivWithinAt (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
      ((μ₁ - μ₂ - (M.resistance v₁ - lam + μ₁ / v₁) * u₁) /
        (M.tractionBound u₁ - M.resistance u₁)) (Set.Ici 0) u₁ := by
  have hd_u := hasDerivWithinAt_Ici_integral_upper (a := 0) hu₁ hu₁_sup
    (continuousOn_accelDistIntegrand M)
    (intervalIntegrable_accelDistIntegrand M le_rfl hu₁ M.vSup_pos hu₁_sup)
  have ht_u := hasDerivWithinAt_Ici_integral_upper (a := 0) hu₁ hu₁_sup
    (continuousOn_accelTimeIntegrand M)
    (intervalIntegrable_accelTimeIntegrand M le_rfl hu₁ M.vSup_pos hu₁_sup)
  have hd_l := hasDerivWithinAt_Ici_integral_lower (b := v₂) hu₁ hu₁_sup
    (continuousOn_accelDistIntegrand M)
    (intervalIntegrable_accelDistIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have ht_l := hasDerivWithinAt_Ici_integral_lower (b := v₂) hu₁ hu₁_sup
    (continuousOn_accelTimeIntegrand M)
    (intervalIntegrable_accelTimeIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hh₁ : HasDerivWithinAt (fun w ↦ case1Hold1 M x₀ x₁ w)
      (-accelDistIntegrand M u₁) (Set.Ici 0) u₁ :=
    ((hasDerivWithinAt_const u₁ _ (x₁ - x₀)).sub hd_u).congr_deriv (by ring)
  have hh₂ : HasDerivWithinAt (fun w ↦ case1Hold2 M x₁ x₂ w u₂ v₂)
      (accelDistIntegrand M u₁) (Set.Ici 0) u₁ := by
    have h1 := ((hasDerivWithinAt_const u₁ _ (x₂ - x₁)).sub hd_l).sub
      (hasDerivWithinAt_const u₁ _ (∫ v in u₂..v₂, coastDistIntegrand M.toTrainResistance v))
    have h2 := h1.sub (hasDerivWithinAt_const u₁ _ (∫ v in 0..u₂, brakeDistIntegrand M v))
    exact h2.congr_deriv (by ring)
  have ht₁ : HasDerivWithinAt (fun w ↦ case1Time1 M x₀ x₁ w v₁)
      (accelTimeIntegrand M u₁ - accelDistIntegrand M u₁ / v₁) (Set.Ici 0) u₁ :=
    (ht_u.add (hh₁.div_const v₁)).congr_deriv (by ring)
  have ht₂ : HasDerivWithinAt (fun w ↦ case2Time2 M w u₂ v₂)
      (-accelTimeIntegrand M u₁) (Set.Ici 0) u₁ := by
    have h1 := (ht_l.add (hasDerivWithinAt_const u₁ _
        (∫ v in u₂..v₂, coastTimeIntegrand M.toTrainResistance v))).add
      (hasDerivWithinAt_const u₁ _ (∫ v in 0..u₂, brakeTimeIntegrand M v))
    exact h1.congr_deriv (by ring)
  have hc : HasDerivWithinAt (fun w ↦ case2Cost M x₀ x₁ w v₁ v₂)
      (-M.resistance v₁ * accelDistIntegrand M u₁) (Set.Ici 0) u₁ := by
    have h1 := (hasDerivWithinAt_const u₁ _ (∫ v in 0..v₂, accelCostIntegrand M v)).add
      (hh₁.const_mul (M.resistance v₁))
    exact h1.congr_deriv (by ring)
  have hlag := (((hc.add (hh₂.const_mul lam)).add
      ((ht₁.sub (hasDerivWithinAt_const u₁ _ h₁)).const_mul μ₁)).add
    (((ht₂.sub (hasDerivWithinAt_const u₁ _ h₂)).add
      (hasDerivWithinAt_const u₁ _ h₁)).const_mul μ₂))
  refine hlag.congr_deriv ?_
  have hHr : M.tractionBound u₁ - M.resistance u₁ ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hu₁ hu₁_sup).ne'
  simp only [accelDistIntegrand_def, accelTimeIntegrand_def]
  field_simp [hv₁.ne']
  ring

/-- Interior two-sided partial derivative of `case2Lagrangian` with respect to $u_1$ for
$0 < u_1 < V_{\sup}$, $0 < v_1$, and $0 < v_2 < V_{\sup}$. -/
theorem hasDerivAt_case2Lagrangian_u₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 < u₁) (hu₁_sup : u₁ < M.vSup)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivAt (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
      ((μ₁ - μ₂ - (M.resistance v₁ - lam + μ₁ / v₁) * u₁) /
        (M.tractionBound u₁ - M.resistance u₁)) u₁ :=
  (hasDerivWithinAt_case2Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂
    hu₁.le hu₁_sup hv₁ hv₂ hv₂_sup).hasDerivAt (Ici_mem_nhds hu₁)

/-- Partial derivative of `case2Lagrangian` with respect to $u_2$ for $u_2 > 0$ and $v_2 > 0$. -/
theorem hasDerivAt_case2Lagrangian_u₂ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) :
    HasDerivAt (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ w v₁ v₂)
      ((lam * u₂ - μ₂) * (1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂))) u₂ := by
  have hcd_l := hasDerivAt_integral_lower isOpen_Ioi hu₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂)
  have hct_l := hasDerivAt_integral_lower isOpen_Ioi hu₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂)
  have hbd := hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu₂.le)
  have hbt := hasDerivAt_integral_upper isOpen_Ioi hu₂
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu₂.le)
  have hh₂ : HasDerivAt (fun w ↦ case1Hold2 M x₁ x₂ u₁ w v₂)
      (coastDistIntegrand M.toTrainResistance u₂ - brakeDistIntegrand M u₂) u₂ := by
    have h1 := (((hasDerivAt_const u₂ (x₂ - x₁)).fun_sub
      (hasDerivAt_const u₂ (∫ v in u₁..v₂, accelDistIntegrand M v))).fun_sub hcd_l).fun_sub hbd
    exact h1.congr_deriv (by ring)
  have ht₂ : HasDerivAt (fun w ↦ case2Time2 M u₁ w v₂)
      (-coastTimeIntegrand M.toTrainResistance u₂ + brakeTimeIntegrand M u₂) u₂ := by
    have h1 := ((hasDerivAt_const u₂ (∫ v in u₁..v₂, accelTimeIntegrand M v)).fun_add hct_l).fun_add
      hbt
    exact h1.congr_deriv (by ring)
  have hlag :=
    (((hasDerivAt_const u₂ (case2Cost M x₀ x₁ u₁ v₁ v₂)).fun_add (hh₂.const_mul lam)).fun_add
      (hasDerivAt_const u₂ (μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁)))).fun_add
      (((ht₂.fun_sub (hasDerivAt_const u₂ h₂)).fun_add (hasDerivAt_const u₂ h₁)).const_mul μ₂)
  refine hlag.congr_deriv ?_
  rw [coastDistIntegrand_eq_mul, brakeDistIntegrand_eq_mul]
  simp only [coastTimeIntegrand_def, brakeTimeIntegrand_def]
  ring

/-- Partial derivative of `case2Lagrangian` with respect to $v_1$ for $v_1 > 0$. -/
theorem hasDerivAt_case2Lagrangian_v₁ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hv₁ : 0 < v₁) :
    HasDerivAt (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ w v₂)
      ((deriv M.resistance v₁ - μ₁ / v₁ ^ 2) * case1Hold1 M x₀ x₁ u₁) v₁ := by
  have hres := (M.differentiableOn_resistance v₁ hv₁.le).hasDerivAt
  have hc : HasDerivAt (fun w ↦ case2Cost M x₀ x₁ u₁ w v₂)
      (deriv M.resistance v₁ * case1Hold1 M x₀ x₁ u₁) v₁ := by
    have h1 := (hasDerivAt_const v₁ (∫ v in 0..v₂, accelCostIntegrand M v)).fun_add
      (hres.mul_const (case1Hold1 M x₀ x₁ u₁))
    exact h1.congr_deriv (by ring)
  have hinv : HasDerivAt (fun w ↦ (1 : ℝ) / w) (-1 / v₁ ^ 2) v₁ := by
    simpa [one_div, neg_div] using hasDerivAt_inv hv₁.ne'
  have ht₁ : HasDerivAt (fun w ↦ case1Time1 M x₀ x₁ u₁ w)
      (-case1Hold1 M x₀ x₁ u₁ / v₁ ^ 2) v₁ := by
    have h1 := (hasDerivAt_const v₁ (∫ v in 0..u₁, accelTimeIntegrand M v)).fun_add
      ((hasDerivAt_const v₁ (case1Hold1 M x₀ x₁ u₁)).fun_mul hinv)
    have h2 : (fun w ↦ case1Time1 M x₀ x₁ u₁ w) =
        fun w ↦ (∫ v in 0..u₁, accelTimeIntegrand M v) + case1Hold1 M x₀ x₁ u₁ * (1 / w) := by
      ext w; simp [case1Time1_def, div_eq_mul_inv]
    rw [h2]
    exact h1.congr_deriv (by ring)
  have hlag := (((hc.fun_add (hasDerivAt_const v₁ (lam * case1Hold2 M x₁ x₂ u₁ u₂ v₂))).fun_add
    ((ht₁.fun_sub (hasDerivAt_const v₁ h₁)).const_mul μ₁)).fun_add
    (hasDerivAt_const v₁ (μ₂ * (case2Time2 M u₁ u₂ v₂ - h₂ + h₁))))
  exact hlag.congr_deriv (by ring)

/-- Exact partial derivative of `case2Lagrangian` with respect to $v_2$ for $0 \le u_1 < V_{\sup}$,
$u_2 > 0$, and $0 < v_2 < V_{\sup}$, including the $r(v_2)$ denominator factor in
$H(v_2) / (r(v_2) (H(v_2) - r(v_2)))$. -/
theorem hasDerivAt_case2Lagrangian_v₂ (M : TrainPerformance)
    (x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (hv₂_sup : v₂ < M.vSup) :
    HasDerivAt (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ w)
      ((M.phi v₂ - lam * v₂ + μ₂) * M.tractionBound v₂ /
        (M.resistance v₂ * (M.tractionBound v₂ - M.resistance v₂))) v₂ := by
  have hac := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hv₂ hv₂_sup).2.2
  have had := hasDerivAt_integral_upper isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hat := hasDerivAt_integral_upper isOpen_Ioo ⟨hv₂, hv₂_sup⟩
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelTimeIntegrand M hu₁ hv₂.le hu₁_sup hv₂_sup)
  have hcd := hasDerivAt_integral_upper isOpen_Ioi hv₂
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu₂ hv₂)
  have hct := hasDerivAt_integral_upper isOpen_Ioi hv₂
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu₂ hv₂)
  have hh₂ : HasDerivAt (fun w ↦ case1Hold2 M x₁ x₂ u₁ u₂ w)
      (-(accelDistIntegrand M v₂ + coastDistIntegrand M.toTrainResistance v₂)) v₂ := by
    have h1 := (((hasDerivAt_const v₂ (x₂ - x₁)).fun_sub had).fun_sub hcd).fun_sub
      (hasDerivAt_const v₂ (∫ v in 0..u₂, brakeDistIntegrand M v))
    exact h1.congr_deriv (by ring)
  have ht₂ : HasDerivAt (fun w ↦ case2Time2 M u₁ u₂ w)
      (accelTimeIntegrand M v₂ + coastTimeIntegrand M.toTrainResistance v₂) v₂ := by
    have h1 := (hat.fun_add hct).fun_add
      (hasDerivAt_const v₂ (∫ v in 0..u₂, brakeTimeIntegrand M v))
    exact h1.congr_deriv (by ring)
  have hc : HasDerivAt (fun w ↦ case2Cost M x₀ x₁ u₁ v₁ w) (accelCostIntegrand M v₂) v₂ := by
    have h1 := hac.fun_add (hasDerivAt_const v₂ (M.resistance v₁ * case1Hold1 M x₀ x₁ u₁))
    exact h1.congr_deriv (by ring)
  have hlag := (((hc.fun_add (hh₂.const_mul lam)).fun_add
      (hasDerivAt_const v₂ (μ₁ * (case1Time1 M x₀ x₁ u₁ v₁ - h₁)))).fun_add
    (((ht₂.fun_sub (hasDerivAt_const v₂ h₂)).fun_add (hasDerivAt_const v₂ h₁)).const_mul μ₂))
  refine hlag.congr_deriv ?_
  have hr : M.resistance v₂ ≠ 0 := (M.resistance_pos hv₂).ne'
  have hHr : M.tractionBound v₂ - M.resistance v₂ ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hv₂.le hv₂_sup).ne'
  simp only [accelCostIntegrand_def, accelDistIntegrand_def, coastDistIntegrand_def,
    accelTimeIntegrand_def, coastTimeIntegrand_def, TrainResistance.phi_def]
  field_simp
  ring

/-- Counterexample showing that omitting the factor `r(v₂)` from the denominator of the partial
derivative of `case2Lagrangian` with respect to `v₂` is false on `class385Train` (`r(30) ≠ 1`). -/
theorem deriv_case2Lagrangian_v₂_ne_unscaled_class385Train :
    let u₁ : ℝ := 25
    let u₂ : ℝ := 15
    let v₁ : ℝ := 20
    let v₂ : ℝ := 30
    let lam : ℝ := 1
    let μ₂ : ℝ := 10
    deriv (fun w ↦ case2Lagrangian class385Train 0 10000 20000 500 1000 lam 5 μ₂ u₁ u₂ v₁ w) v₂ ≠
      (class385Train.phi v₂ - lam * v₂ + μ₂) * class385Train.tractionBound v₂ /
        (class385Train.tractionBound v₂ - class385Train.resistance v₂) := by
  intro u₁ u₂ v₁ v₂ lam μ₂
  have hv₂_sup : v₂ < class385Train.vSup := by
    have h := class385Train_vSup_bounds.1
    linarith
  have hu₁_sup : u₁ < class385Train.vSup := by linarith
  have hderiv := (hasDerivAt_case2Lagrangian_v₂ class385Train 0 10000 20000 500 1000 lam 5 μ₂
    u₁ u₂ v₁ v₂ (by norm_num) hu₁_sup (by norm_num) (by norm_num) hv₂_sup).deriv
  rw [hderiv]
  simp only [TrainResistance.phi_def, class385Train_resistance_eq, class385Train_tractionBound_eq,
    v₂, lam, μ₂]
  rw [powerLimitedBound_of_pos (by norm_num)]
  norm_num

/-- Complete `↔` stationarity characterization of the no-second-speedhold Lagrangian with respect
to $(U_1, U_2, V_1, V_2)$ using `derivWithin` on $[0, \infty)$ for $U_1$. -/
theorem case2Lagrangian_stationary_within_iff (M : TrainPerformance)
    {x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂ : 0 < u₂) (hu₂_lt : u₂ < v₂) (hv₁ : 0 < v₁) (hv₁_lt : v₁ < v₂) (hv₂_sup : v₂ < M.vSup)
    (hden : M.phi v₂ / (v₂ - u₂) - M.phiDeriv v₁ ≠ 0) (hξ₁ : case1Hold1 M x₀ x₁ u₁ ≠ 0) :
    (derivWithin (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
        (Set.Ici 0) u₁ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ w v₁ v₂) u₂ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ w v₂) v₁ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ w) v₂ = 0) ↔
      (μ₁ = M.psi v₁ ∧ lam = M.phi v₂ / (v₂ - u₂) ∧ μ₂ = u₂ * M.phi v₂ / (v₂ - u₂) ∧
        u₁ = M.rapidSwitchingSpeed u₂ v₁ v₂) := by
  have hv₂ : 0 < v₂ := hv₁.trans hv₁_lt
  have hd₁ : derivWithin (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
      (Set.Ici 0) u₁ =
      (μ₁ - μ₂ - (M.resistance v₁ - lam + μ₁ / v₁) * u₁) /
        (M.tractionBound u₁ - M.resistance u₁) :=
    (hasDerivWithinAt_case2Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hv₁ hv₂ hv₂_sup).derivWithin (uniqueDiffOn_Ici _ _ hu₁)
  have hd₂ : deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ w v₁ v₂) u₂ =
      (lam * u₂ - μ₂) * (1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂)) :=
    (hasDerivAt_case2Lagrangian_u₂ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ hu₂ hv₂).deriv
  have hd₃ : deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ w v₂) v₁ =
      (deriv M.resistance v₁ - μ₁ / v₁ ^ 2) * case1Hold1 M x₀ x₁ u₁ :=
    (hasDerivAt_case2Lagrangian_v₁ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ hv₁).deriv
  have hd₄ : deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ w) v₂ =
      (M.phi v₂ - lam * v₂ + μ₂) * M.tractionBound v₂ /
        (M.resistance v₂ * (M.tractionBound v₂ - M.resistance v₂)) :=
    (hasDerivAt_case2Lagrangian_v₂ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hu₂ hv₂ hv₂_sup).deriv
  have hHr₁ : M.tractionBound u₁ - M.resistance u₁ ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hu₁ hu₁_sup).ne'
  have hΔ : 1 / M.resistance u₂ - 1 / (M.brakingBound u₂ + M.resistance u₂) ≠ 0 := by
    have hr : 0 < M.resistance u₂ := M.resistance_pos hu₂
    have hK : 0 < M.brakingBound u₂ := M.brakingBound_pos hu₂.le
    intro hzero
    have hinv := sub_eq_zero.mp hzero
    rw [one_div, one_div, inv_inj] at hinv
    linarith
  have hden₂ : M.resistance v₂ * (M.tractionBound v₂ - M.resistance v₂) ≠ 0 :=
    mul_ne_zero (M.resistance_pos hv₂).ne' (M.tractionBound_sub_resistance_pos hv₂.le hv₂_sup).ne'
  have hH₂ : M.tractionBound v₂ ≠ 0 := (M.tractionBound_pos hv₂.le).ne'
  have hmu₁_eq : deriv M.resistance v₁ - μ₁ / v₁ ^ 2 = 0 ↔ μ₁ = M.psi v₁ := by
    rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hv₁.ne'), TrainResistance.psi_def]
    constructor <;> intro h <;> linarith
  have hvu : v₂ - u₂ ≠ 0 := (sub_pos.mpr hu₂_lt).ne'
  rw [hd₁, hd₂, hd₃, hd₄, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, div_eq_zero_iff,
    mul_eq_zero, or_iff_left hHr₁, or_iff_left hΔ, or_iff_left hξ₁, or_iff_left hden₂,
    or_iff_left hH₂, hmu₁_eq]
  have hphi₁ := M.phi_add_psi hv₁.le
  rw [TrainResistance.phi_def] at hphi₁
  constructor
  · rintro ⟨h1, h2, rfl, h4⟩
    have hμ₂ : μ₂ = lam * u₂ := by linarith
    have hlam : lam = M.phi v₂ / (v₂ - u₂) := by
      rw [eq_div_iff hvu]
      linear_combination -h4 + hμ₂
    have hμ₂' : μ₂ = u₂ * M.phi v₂ / (v₂ - u₂) := by
      rw [hμ₂, hlam]; ring
    have hu₁_eq : u₁ = M.rapidSwitchingSpeed u₂ v₁ v₂ := by
      have hcoef : M.resistance v₁ - lam + M.psi v₁ / v₁ =
          M.phiDeriv v₁ - M.phi v₂ / (v₂ - u₂) := by
        rw [hlam]
        field_simp [hv₁.ne']
        linear_combination hphi₁ * (v₂ - u₂)
      have hnum : (M.phi v₂ / (v₂ - u₂) - M.phiDeriv v₁) * u₁ =
          M.phi v₂ * u₂ / (v₂ - u₂) - M.psi v₁ := by
        calc (M.phi v₂ / (v₂ - u₂) - M.phiDeriv v₁) * u₁
            = -(M.resistance v₁ - lam + M.psi v₁ / v₁) * u₁ := by rw [hcoef]; ring
          _ = μ₂ - M.psi v₁ := by linarith
          _ = M.phi v₂ * u₂ / (v₂ - u₂) - M.psi v₁ := by rw [hμ₂']; ring
      rw [TrainResistance.rapidSwitchingSpeed_def, eq_div_iff hden]
      linarith
    exact ⟨rfl, hlam, hμ₂', hu₁_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, rfl, ?_⟩
    · have hcan := M.rapidSwitchingSpeed_linear_cancel hden
      have hcoef : M.resistance v₁ - M.phi v₂ / (v₂ - u₂) + M.psi v₁ / v₁ =
          -(M.phi v₂ / (v₂ - u₂) - M.phiDeriv v₁) := by
        field_simp [hv₁.ne']
        linear_combination hphi₁ * (v₂ - u₂)
      rw [hcoef]
      linear_combination hcan
    · ring
    · field_simp [hvu]; ring

/-- Interior `↔` stationarity characterization of the no-second-speedhold Lagrangian with respect
to $(U_1, U_2, V_1, V_2)$ when $0 < U_1 < V_{\sup}$, $U_b(V_2) \le U_2 < V_2$, and
$0 < V_1 < V_2 < V_{\sup}$. -/
theorem case2Lagrangian_stationary_iff (M : TrainPerformance)
    {x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 < u₁) (hu₁_sup : u₁ < M.vSup)
    (hu₂_lo : M.brakingSpeed v₂ ≤ u₂) (hu₂_lt : u₂ < v₂) (hv₁ : 0 < v₁) (hv₁_lt : v₁ < v₂)
    (hv₂_sup : v₂ < M.vSup) (hξ₁ : case1Hold1 M x₀ x₁ u₁ ≠ 0) :
    (deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂) u₁ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ w v₁ v₂) u₂ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ w v₂) v₁ = 0 ∧
      deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ w) v₂ = 0) ↔
      (μ₁ = M.psi v₁ ∧ lam = M.phi v₂ / (v₂ - u₂) ∧ μ₂ = u₂ * M.phi v₂ / (v₂ - u₂) ∧
        u₁ = M.rapidSwitchingSpeed u₂ v₁ v₂) := by
  have hv₂ : 0 < v₂ := hv₁.trans hv₁_lt
  have hu₂ : 0 < u₂ := (M.brakingSpeed_pos hv₂).trans_le hu₂_lo
  have hden : M.phi v₂ / (v₂ - u₂) - M.phiDeriv v₁ ≠ 0 :=
    (M.rapidSwitchingSpeed_denom_pos hv₁.le hv₁_lt hu₂_lo hu₂_lt).ne'
  have heq : deriv (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂) u₁ =
      derivWithin (fun w ↦ case2Lagrangian M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
        (Set.Ici 0) u₁ := by
    rw [(hasDerivAt_case2Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁ hu₁_sup hv₁ hv₂ hv₂_sup).deriv,
      (hasDerivWithinAt_case2Lagrangian_u₁ M x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ v₂
      hu₁.le hu₁_sup hv₁ hv₂ hv₂_sup).derivWithin (uniqueDiffOn_Ici _ _ hu₁.le)]
  rw [heq]
  exact case2Lagrangian_stationary_within_iff M hu₁.le hu₁_sup hu₂ hu₂_lt hv₁ hv₁_lt hv₂_sup
    hden hξ₁

/-! ### Concrete Class 385 Feasibility and Stationarity Witnesses -/

private lemma integral_le_mul_of_le_const {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hC : ∀ v ∈ Set.Icc a b, f v ≤ C) :
    (∫ v in a..b, f v) ≤ (b - a) * C := by
  calc (∫ v in a..b, f v) ≤ ∫ _ in a..b, C :=
        intervalIntegral.integral_mono_on hab hf intervalIntegrable_const hC
    _ = (b - a) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma accelDistIntegrand_le_on_Icc (M : TrainPerformance) {a b : ℝ}
    (ha : 0 ≤ a) (hb_sup : b < M.vSup) :
    ∀ v ∈ Set.Icc a b, accelDistIntegrand M v ≤ b / (M.tractionBound b - M.resistance b) := by
  intro v hv
  have hv0 : 0 ≤ v := ha.trans hv.1
  have hb0 : 0 ≤ b := hv0.trans hv.2
  have hv_sup : v < M.vSup := lt_of_le_of_lt hv.2 hb_sup
  have hHb : 0 < M.tractionBound b - M.resistance b :=
    M.tractionBound_sub_resistance_pos hb0 hb_sup
  have hHv : M.tractionBound b - M.resistance b ≤ M.tractionBound v - M.resistance v :=
    M.strictAntiOn_netMaxAccel.antitoneOn hv0 hb0 hv.2
  exact (div_le_div_of_nonneg_left hv0 hHb hHv).trans (div_le_div_of_nonneg_right hv.2 hHb.le)

/-- Verification of the strict rapid-transit optimality inequality
$U_b(41.2937) < 23.8935\text{ m s}^{-1}$ for `class385Train` on the Glasgow Queen Street to Croy
corridor segment. -/
theorem class385Train_brakingSpeed_lt_rapidBrake :
    class385Train.brakingSpeed (412937 / 10000) < 238935 / 10000 := by
  rw [TrainResistance.brakingSpeed_of_pos class385Train.toTrainResistance (by norm_num),
    class385Train_psi_eq, class385Train_phiDeriv_eq]
  norm_num

/-- Concrete non-vacuity witness on `class385Train` and `glasgowEdinburghTrack` coordinates
($0 = x_0 < x_1 = 9980 < x_2 = 34820$) satisfying all domain, positive-speedhold feasibility, and
Lagrangian stationarity conditions of `case1Lagrangian_stationary_iff`. -/
theorem class385Train_case1_witness :
    ∃ x₀ x₁ x₂ u₁ u₂ v₁ v₂ μ₁ μ₂ : ℝ,
      x₀ = 0 ∧ x₀ < x₁ ∧ x₁ < x₂ ∧
      0 < v₁ ∧ v₁ < v₂ ∧ v₂ < class385Train.vSup ∧
      u₁ = class385Train.switchingSpeed v₁ v₂ ∧ 0 < u₁ ∧ u₁ < class385Train.vSup ∧
      u₂ = class385Train.brakingSpeed v₂ ∧ 0 < u₂ ∧ u₂ < v₂ ∧
      0 < case1Hold1 class385Train x₀ x₁ u₁ ∧
      0 < case1Hold2 class385Train x₁ x₂ u₁ u₂ v₂ ∧
      ∀ h₁ h₂ : ℝ,
        deriv (fun w ↦ case1Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ w u₂ v₁ v₂) u₁ = 0 ∧
        deriv (fun w ↦ case1Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ w v₁ v₂) u₂ = 0 ∧
        deriv (fun w ↦ case1Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ w v₂) v₁ = 0 ∧
        deriv (fun w ↦ case1Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ μ₁ μ₂ u₁ u₂ v₁ w) v₂ = 0 := by
  let x₀ : ℝ := glasgowEdinburghTrack.signalPos 0
  let x₁ : ℝ := glasgowEdinburghTrack.signalPos 2
  let x₂ : ℝ := glasgowEdinburghTrack.signalPos 4
  let v₁ : ℝ := 20
  let v₂ : ℝ := 30
  let u₁ : ℝ := class385Train.switchingSpeed v₁ v₂
  let u₂ : ℝ := class385Train.brakingSpeed v₂
  let μ₁ : ℝ := class385Train.psi v₁
  let μ₂ : ℝ := class385Train.psi v₂
  have hvSup : (44601 / 1000 : ℝ) < class385Train.vSup := class385Train_vSup_bounds.1
  have hv₁_pos : 0 < v₁ := by norm_num [v₁]
  have hv₁₂ : v₁ < v₂ := by norm_num [v₁, v₂]
  have hv₂_pos : 0 < v₂ := by norm_num [v₂]
  have hv₂_sup : v₂ < class385Train.vSup := by dsimp [v₂]; linarith
  have hu₁_bet := class385Train.lt_switchingSpeed_and_lt hv₁_pos.le hv₁₂
  have hu₁_pos : 0 < u₁ := hv₁_pos.trans hu₁_bet.1
  have hu₁_sup : u₁ < class385Train.vSup := hu₁_bet.2.trans hv₂_sup
  have hu₂_bds := class385Train_brakingSpeed_thirty_bounds
  have hu₂_pos : 0 < u₂ := class385Train.brakingSpeed_pos hv₂_pos
  have hu₂_lt : u₂ < v₂ := class385Train.brakingSpeed_lt_self hv₂_pos
  have hacc30_le : ∀ v ∈ Set.Icc (0 : ℝ) 30, accelDistIntegrand class385Train v ≤ 208 := by
    intro v hv
    refine (accelDistIntegrand_le_on_Icc class385Train le_rfl hv₂_sup v hv).trans ?_
    rw [class385Train_tractionBound_eq, class385Train_resistance_eq,
      powerLimitedBound_of_pos (by norm_num)]
    norm_num
  have hint_u₁ : (∫ v in 0..u₁, accelDistIntegrand class385Train v) ≤ u₁ * 208 := by
    have hle := integral_le_mul_of_le_const hu₁_pos.le
      (intervalIntegrable_accelDistIntegrand class385Train le_rfl hu₁_pos.le
        class385Train.vSup_pos hu₁_sup)
      fun v hv ↦ hacc30_le v ⟨hv.1, hv.2.trans hu₁_bet.2.le⟩
    linarith
  have hξ₁ : 0 < case1Hold1 class385Train x₀ x₁ u₁ := by
    have hx₀₁ : x₁ - x₀ = 9980 := by simp [x₀, x₁]
    rw [case1Hold1_def, hx₀₁]
    have hu₁_lt30 : u₁ < 30 := hu₁_bet.2
    linarith
  have hint_acc₂ : (∫ v in u₁..v₂, accelDistIntegrand class385Train v) ≤ (v₂ - u₁) * 208 :=
    integral_le_mul_of_le_const hu₁_bet.2.le
      (intervalIntegrable_accelDistIntegrand class385Train hu₁_pos.le hv₂_pos.le hu₁_sup hv₂_sup)
      fun v hv ↦ hacc30_le v ⟨hu₁_pos.le.trans hv.1, hv.2⟩
  have hint_coast₂ :
      (∫ v in u₂..v₂, coastDistIntegrand class385Train.toTrainResistance v) ≤ (v₂ - u₂) * 250 := by
    refine integral_le_mul_of_le_const hu₂_lt.le
      (intervalIntegrable_coastDistIntegrand class385Train.toTrainResistance hu₂_pos hv₂_pos)
      fun v hv ↦ ?_
    have hv_nonneg : 0 ≤ v := hu₂_pos.le.trans hv.1
    have hr_ge : (12 / 100 : ℝ) ≤ class385Train.resistance v := by
      have h0 : class385Train.resistance 0 = 12 / 100 := by
        rw [class385Train_resistance_eq]; norm_num
      exact h0 ▸ class385Train.monotoneOn_resistance le_rfl hv_nonneg hv_nonneg
    have hv_le30 : v ≤ 30 := hv.2
    rw [coastDistIntegrand_def]
    calc v / class385Train.resistance v
        ≤ v / (12 / 100) := div_le_div_of_nonneg_left hv_nonneg (by norm_num) hr_ge
      _ ≤ 30 / (12 / 100) := div_le_div_of_nonneg_right hv_le30 (by norm_num)
      _ = 250 := by norm_num
  have hint_brake₂ : (∫ v in 0..u₂, brakeDistIntegrand class385Train v) ≤ u₂ * 10 := by
    have hle := integral_le_mul_of_le_const (C := 10) hu₂_pos.le
      (intervalIntegrable_brakeDistIntegrand class385Train le_rfl hu₂_pos.le) fun v hv ↦ by
        have hu₂_lt10 : u₂ < 10 := by dsimp [u₂]; linarith [hu₂_bds.2]
        have hv_le10 : v ≤ 10 := hv.2.trans hu₂_lt10.le
        have hK_eq : class385Train.brakingBound v = 1 := by
          rw [class385Train_brakingBound_eq]
          exact powerLimitedBound_eq_left (by norm_num) (by linarith)
        have hden_ge : 1 ≤ class385Train.brakingBound v + class385Train.resistance v := by
          linarith [hK_eq, class385Train.resistance_nonneg hv.1]
        rw [brakeDistIntegrand_def]
        calc v / (class385Train.brakingBound v + class385Train.resistance v)
            ≤ v / 1 := div_le_div_of_nonneg_left hv.1 zero_lt_one hden_ge
          _ ≤ 10 := by linarith
    linarith
  have hξ₂ : 0 < case1Hold2 class385Train x₁ x₂ u₁ u₂ v₂ := by
    have hx₁₂ : x₂ - x₁ = 24840 := by simp [x₁, x₂]; norm_num
    have hu₁_gt20 : 20 < u₁ := hu₁_bet.1
    have hu₂_lt10 : u₂ < 10 := by dsimp [u₂]; linarith [hu₂_bds.2]
    have hv₂_eq : v₂ = 30 := rfl
    rw [case1Hold2_def, hx₁₂]
    linarith
  refine ⟨x₀, x₁, x₂, u₁, u₂, v₁, v₂, μ₁, μ₂, by simp [x₀], by simp [x₀, x₁],
    by simp [x₁, x₂]; norm_num, hv₁_pos, hv₁₂, hv₂_sup, rfl, hu₁_pos, hu₁_sup, rfl, hu₂_pos,
    hu₂_lt, hξ₁, hξ₂, fun h₁ h₂ ↦ ?_⟩
  exact (case1Lagrangian_stationary_iff class385Train hu₁_pos hu₁_sup hu₂_pos hv₁_pos hv₂_pos
    hv₂_sup hv₁₂.ne hξ₁.ne' hξ₂.ne').mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete non-vacuity witness on `class385Train` using Glasgow Queen Street ($x_0 = 0$) and
Lenzie ($x_1 = 9980$) together with the rapid-transit second-section speeds
$(V_1, V_2, U_2) = (17.4819, 41.2937, 23.8935)$, satisfying $U_b(V_2) < U_2 < V_2$,
$0 < \xi_1(U_1)$, $\xi_2(U_1, U_2, V_2) = 0$ on $x_2 > x_1$, and all stationarity conditions of
`case2Lagrangian_stationary_iff`. -/
theorem class385Train_case2_witness :
    class385Train.brakingSpeed (412937 / 10000) < 238935 / 10000 ∧
    ∃ x₀ x₁ x₂ u₁ u₂ v₁ v₂ lam μ₁ μ₂ : ℝ,
      x₀ = 0 ∧ x₀ < x₁ ∧ x₁ < x₂ ∧
      0 < v₁ ∧ v₁ < v₂ ∧ v₂ < class385Train.vSup ∧
      class385Train.brakingSpeed v₂ < u₂ ∧ u₂ < v₂ ∧
      u₁ = class385Train.rapidSwitchingSpeed u₂ v₁ v₂ ∧ 0 < u₁ ∧ u₁ < class385Train.vSup ∧
      0 < case1Hold1 class385Train x₀ x₁ u₁ ∧
      case1Hold2 class385Train x₁ x₂ u₁ u₂ v₂ = 0 ∧
      ∀ h₁ h₂ : ℝ,
        deriv (fun w ↦ case2Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ w u₂ v₁ v₂)
          u₁ = 0 ∧
        deriv (fun w ↦ case2Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ w v₁ v₂)
          u₂ = 0 ∧
        deriv (fun w ↦ case2Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ w v₂)
          v₁ = 0 ∧
        deriv (fun w ↦ case2Lagrangian class385Train x₀ x₁ x₂ h₁ h₂ lam μ₁ μ₂ u₁ u₂ v₁ w)
          v₂ = 0 := by
  refine ⟨class385Train_brakingSpeed_lt_rapidBrake, ?_⟩
  let x₀ : ℝ := glasgowEdinburghTrack.signalPos 0
  let x₁ : ℝ := glasgowEdinburghTrack.signalPos 2
  let v₁ : ℝ := 174819 / 10000
  let v₂ : ℝ := 412937 / 10000
  let u₂ : ℝ := 238935 / 10000
  let u₁ : ℝ := class385Train.rapidSwitchingSpeed u₂ v₁ v₂
  let x₂ : ℝ := x₁ + (∫ v in u₁..v₂, accelDistIntegrand class385Train v) +
    (∫ v in u₂..v₂, coastDistIntegrand class385Train.toTrainResistance v) +
    (∫ v in 0..u₂, brakeDistIntegrand class385Train v)
  let lam : ℝ := class385Train.phi v₂ / (v₂ - u₂)
  let μ₁ : ℝ := class385Train.psi v₁
  let μ₂ : ℝ := u₂ * class385Train.phi v₂ / (v₂ - u₂)
  have hvSup : (44601 / 1000 : ℝ) < class385Train.vSup := class385Train_vSup_bounds.1
  have hv₁_pos : 0 < v₁ := by norm_num [v₁]
  have hv₁₂ : v₁ < v₂ := by norm_num [v₁, v₂]
  have hv₂_pos : 0 < v₂ := by norm_num [v₂]
  have hv₂_sup : v₂ < class385Train.vSup := by dsimp [v₂]; linarith
  have hu₂_pos : 0 < u₂ := by norm_num [u₂]
  have hu₂_lo : class385Train.brakingSpeed v₂ < u₂ := class385Train_brakingSpeed_lt_rapidBrake
  have hu₂_lt : u₂ < v₂ := by norm_num [u₂, v₂]
  have hu₁_bet := class385Train.lt_rapidSwitchingSpeed_and_lt hv₁_pos.le hv₁₂ hu₂_lo.le hu₂_lt
  have hu₁_pos : 0 < u₁ := hv₁_pos.trans hu₁_bet.1
  have hu₁_sup : u₁ < class385Train.vSup := hu₁_bet.2.trans hv₂_sup
  have hu₁_bds : (25 : ℝ) < u₁ ∧ u₁ < 353 / 10 := by
    simp only [u₁, v₁, v₂, u₂, TrainResistance.rapidSwitchingSpeed_def, TrainResistance.phi_def,
      class385Train_resistance_eq, class385Train_psi_eq, class385Train_phiDeriv_eq]
    norm_num
  have h25_sup : (25 : ℝ) < class385Train.vSup := by linarith
  have h353_sup : (353 / 10 : ℝ) < class385Train.vSup := by linarith
  have hint_0_25 : (∫ v in (0 : ℝ)..25, accelDistIntegrand class385Train v) ≤ 25 * 116 := by
    have hle := integral_le_mul_of_le_const (C := 116) (by norm_num)
      (intervalIntegrable_accelDistIntegrand class385Train le_rfl (by norm_num)
        class385Train.vSup_pos h25_sup)
      fun v hv ↦ (accelDistIntegrand_le_on_Icc class385Train le_rfl h25_sup v hv).trans (by
        rw [class385Train_tractionBound_eq, class385Train_resistance_eq,
          powerLimitedBound_of_pos (by norm_num)]
        norm_num)
    linarith
  have hint_25_u₁ :
      (∫ v in (25 : ℝ)..u₁, accelDistIntegrand class385Train v) ≤ (u₁ - 25) * 419 :=
    integral_le_mul_of_le_const hu₁_bds.1.le
      (intervalIntegrable_accelDistIntegrand class385Train (by norm_num) hu₁_pos.le
        h25_sup hu₁_sup)
      fun v hv ↦ (accelDistIntegrand_le_on_Icc class385Train (a := 25) (b := 353 / 10)
        (by norm_num) h353_sup v ⟨hv.1, hv.2.trans hu₁_bds.2.le⟩).trans (by
          rw [class385Train_tractionBound_eq, class385Train_resistance_eq,
            powerLimitedBound_of_pos (by norm_num)]
          norm_num)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelDistIntegrand class385Train le_rfl (by norm_num)
      class385Train.vSup_pos h25_sup)
    (intervalIntegrable_accelDistIntegrand class385Train (by norm_num) hu₁_pos.le h25_sup hu₁_sup)
  have hξ₁ : 0 < case1Hold1 class385Train x₀ x₁ u₁ := by
    have hx₀₁ : x₁ - x₀ = 9980 := by simp [x₀, x₁]
    rw [case1Hold1_def, hx₀₁, ← hadj]
    linarith [hu₁_bds.2]
  have hx₁₂ : x₁ < x₂ := by
    have hacc_nn : 0 ≤ ∫ v in u₁..v₂, accelDistIntegrand class385Train v :=
      intervalIntegral.integral_nonneg hu₁_bet.2.le fun v hv ↦ div_nonneg (hu₁_pos.le.trans hv.1)
        (class385Train.tractionBound_sub_resistance_pos (hu₁_pos.le.trans hv.1)
          (lt_of_le_of_lt hv.2 hv₂_sup)).le
    have hcoast_pos : 0 < ∫ v in u₂..v₂, coastDistIntegrand class385Train.toTrainResistance v :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_coastDistIntegrand class385Train.toTrainResistance hu₂_pos hv₂_pos)
        (fun v hv ↦ div_pos (hu₂_pos.trans hv.1)
          (class385Train.resistance_pos (hu₂_pos.trans hv.1)))
        hu₂_lt
    have hbrake_nn : 0 ≤ ∫ v in 0..u₂, brakeDistIntegrand class385Train v :=
      intervalIntegral.integral_nonneg hu₂_pos.le fun v hv ↦
        div_nonneg hv.1 (class385Train.brakingBound_add_resistance_pos hv.1).le
    dsimp [x₂]
    linarith
  have hξ₂ : case1Hold2 class385Train x₁ x₂ u₁ u₂ v₂ = 0 := by
    rw [case1Hold2_def]
    dsimp [x₂]
    ring
  refine ⟨x₀, x₁, x₂, u₁, u₂, v₁, v₂, lam, μ₁, μ₂, by simp [x₀], by simp [x₀, x₁], hx₁₂,
    hv₁_pos, hv₁₂, hv₂_sup, hu₂_lo, hu₂_lt, rfl, hu₁_pos, hu₁_sup, hξ₁, hξ₂, fun h₁ h₂ ↦ ?_⟩
  exact (case2Lagrangian_stationary_iff class385Train hu₁_pos hu₁_sup hu₂_lo.le hu₂_lt hv₁_pos
    hv₁₂ hv₂_sup hξ₁.ne').mpr ⟨rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2104_00135
