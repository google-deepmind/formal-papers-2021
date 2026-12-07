module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.Formulations

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Smooth Ramp Approximation and Integral Perturbation Bounds

Smooth initial-heading ramp approximations in `L¹([0, tf])` and perturbation estimates for the
kinematic and Fisher-information integrals, supporting the `(P1)`–`(P2)` equivalence and
`(P3) → (P1)` curvature-unbounded limit for C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Section 2).

## Main declarations

* `Papers.arxiv_2103_02059.exists_smooth_ramp_approx`: approximation of any `L²` course `θ` in
  `L¹([0, tf])` by an absolutely continuous course `θ₂` with bounded derivative and prescribed
  initial value `θ₂ 0 = θ0`.
* `Papers.arxiv_2103_02059.abs_trig_int_sub_le`,
  `Papers.arxiv_2103_02059.abs_integral_sq_div_sub_le`,
  `Papers.arxiv_2103_02059.abs_integral_mul_div_sub_le`,
  `Papers.arxiv_2103_02059.norm_mayerObjective_sub_le`: trajectory and Fisher-integral
  stability estimates.

## Source correspondence

* `bot6.tex`, Section 2 (Problem `(P2)` jump-approximation
  analysis).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2103_02059

section RampApproximation

/-! #### Approximation of `(P1)`-admissible trajectories by `(P2)`-admissible trajectories -/

private lemma integral_ite_lt_eq_min {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, (if τ < δ then δ⁻¹ else 0 : ℝ)) = min t δ * δ⁻¹ := by
  have hint_const : ∀ a b : ℝ,
      IntervalIntegrable (fun τ ↦ (if τ < δ then δ⁻¹ else 0 : ℝ)) volume a b := fun a b ↦ by
    have hm : Measurable (fun τ : ℝ ↦ (if τ < δ then δ⁻¹ else 0 : ℝ)) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hbd : ∀ τ, ‖if τ < δ then δ⁻¹ else 0‖ ≤ δ⁻¹ := fun τ ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      · simp [inv_nonneg.mpr hδ.le]
    exact _root_.intervalIntegrable_const.mono_fun' hm.aestronglyMeasurable
      (Eventually.of_forall hbd)
  rcases le_or_gt t δ with htδ | hδt
  · rw [min_eq_left htδ]
    have hcongr : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
        (if τ < δ then δ⁻¹ else 0 : ℝ) = δ⁻¹ := by
      have hne : ∀ᵐ τ : ℝ, τ ≠ δ := by simp [ae_iff]
      filter_upwards [hne] with τ hτ hmem
      rw [uIoc_of_le ht] at hmem
      exact ite_eq_left (lt_of_le_of_ne (hmem.2.trans htδ) hτ)
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  · rw [min_eq_right hδt.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_const 0 δ) (hint_const δ t)]
    have h1 : (∫ τ in (0 : ℝ)..δ, (if τ < δ then δ⁻¹ else 0 : ℝ)) = δ * δ⁻¹ := by
      have hcongr : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 δ →
          (if τ < δ then δ⁻¹ else 0 : ℝ) = δ⁻¹ := by
        have hne : ∀ᵐ τ : ℝ, τ ≠ δ := by simp [ae_iff]
        filter_upwards [hne] with τ hτ hmem
        rw [uIoc_of_le hδ.le] at hmem
        exact ite_eq_left (lt_of_le_of_ne hmem.2 hτ)
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have h2 : (∫ τ in δ..t, (if τ < δ then δ⁻¹ else 0 : ℝ)) = 0 := by
      have hcongr : ∀ᵐ τ ∂volume, τ ∈ uIoc δ t →
          (if τ < δ then δ⁻¹ else 0 : ℝ) = 0 := by
        filter_upwards with τ hmem
        rw [uIoc_of_le hδt.le] at hmem
        exact ite_eq_right (not_lt.mpr hmem.1.le)
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    rw [h1, h2, add_zero]

/-- Every `L²` course function `θ` on `[0, tf]` can be approximated within any `η > 0` in
`L¹([0, tf])` by an absolutely continuous course `θ₂` with bounded derivative `w₂` and prescribed
initial value `θ₂ 0 = θ0`. -/
theorem exists_smooth_ramp_approx {tf θ0 : ℝ} (htf : 0 < tf)
    (θ : L2Interval tf) {η : ℝ} (hη : 0 < η) :
    ∃ (θ₂ w₂ : ℝ → ℝ) (M : ℝ),
      0 ≤ M ∧
      (∀ t ∈ Icc 0 tf, |w₂ t| ≤ M) ∧
      AEStronglyMeasurable w₂ (volume.restrict (Icc 0 tf)) ∧
      (∀ t ∈ Icc 0 tf, θ₂ t = θ0 + ∫ τ in (0 : ℝ)..t, w₂ τ) ∧
      (∫ t in (0 : ℝ)..tf, |θ₂ t - θ t|) < η := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
  have hθ_int : Integrable (fun t ↦ (θ t : ℝ)) (volume.restrict (Icc 0 tf)) :=
    (Lp.memLp θ).integrable one_le_two
  obtain ⟨g, hg_int, -⟩ :=
    hθ_int.exists_boundedContinuous_integral_sub_le (ε := η / 4) (by positivity)
  have hg_cont : ContinuousOn (fun t ↦ (g t : ℝ)) (Icc 0 tf) := g.continuous.continuousOn
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 tf g hg_cont (η / (4 * tf))
    (by positivity)
  set c : ℝ := θ0 - P.eval 0
  let δ : ℝ := min tf (η / (4 * (|c| + 1)))
  have hδ : 0 < δ := lt_min htf (div_pos hη (by positivity))
  have hδ_le_tf : δ ≤ tf := min_le_left _ _
  let φ : ℝ → ℝ := fun t ↦ max 0 (1 - t / δ)
  let θ₂ : ℝ → ℝ := fun t ↦ P.eval t + c * φ t
  let w₂ : ℝ → ℝ := fun t ↦ P.derivative.eval t + if t < δ then -(c / δ) else 0
  have hφ_eq : ∀ t ∈ Icc 0 tf, φ t = 1 + ∫ τ in (0 : ℝ)..t, (if τ < δ then -δ⁻¹ else 0 : ℝ) := by
    intro t ht
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦
      show (if τ < δ then -δ⁻¹ else 0 : ℝ) = -(if τ < δ then δ⁻¹ else 0) by split_ifs <;> simp)]
    rw [intervalIntegral.integral_neg, integral_ite_lt_eq_min hδ ht.1]
    rcases le_or_gt t δ with htδ | hδt
    · rw [min_eq_left htδ]
      have h0 : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ).mpr htδ)
      dsimp only [φ]
      rw [max_eq_right h0]
      ring
    · rw [min_eq_right hδt.le, mul_inv_cancel₀ hδ.ne']
      have h0 : 1 - t / δ ≤ 0 := sub_nonpos.mpr (one_le_div hδ |>.mpr hδt.le)
      dsimp only [φ]
      rw [max_eq_left h0]
      ring
  have hw₂_meas : AEStronglyMeasurable w₂ (volume.restrict (Icc 0 tf)) :=
    (P.derivative.continuous.measurable.add
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.derivative.continuous.continuousOn : ContinuousOn (fun t ↦ P.derivative.eval t) (Icc 0 tf))
  refine ⟨θ₂, w₂, max M₁ 0 + |c / δ|, by positivity, fun t ht ↦ ?_, hw₂_meas, fun t ht ↦ ?_, ?_⟩
  · calc |w₂ t| ≤ |P.derivative.eval t| + |if t < δ then -(c / δ) else 0| := abs_add_le _ _
      _ ≤ max M₁ 0 + |c / δ| := by
        refine add_le_add ((hM₁ t ht).trans (le_max_left _ _)) ?_
        by_cases hlt : t < δ
        · rw [ite_eq_left hlt, abs_neg]
        · rw [ite_eq_right hlt, abs_zero]; positivity
  · have hP_int : IntervalIntegrable (fun τ ↦ P.derivative.eval τ) volume 0 t :=
      P.derivative.continuous.intervalIntegrable 0 t
    have hite_int : IntervalIntegrable (fun τ ↦ if τ < δ then -(c / δ) else 0) volume 0 t := by
      have hm : Measurable (fun τ : ℝ ↦ (if τ < δ then -(c / δ) else 0 : ℝ)) :=
        Measurable.ite measurableSet_Iio measurable_const measurable_const
      have hbd : ∀ τ, ‖if τ < δ then -(c / δ) else 0‖ ≤ |c / δ| := fun τ ↦ by
        rw [Real.norm_eq_abs]
        by_cases hlt : τ < δ
        · rw [ite_eq_left hlt, abs_neg]
        · rw [ite_eq_right hlt, abs_zero]; positivity
      exact _root_.intervalIntegrable_const.mono_fun' hm.aestronglyMeasurable
        (Eventually.of_forall hbd)
    have hP_ftc : P.eval t - P.eval 0 = ∫ τ in (0 : ℝ)..t, P.derivative.eval τ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ P.hasDerivAt τ)
        hP_int).symm
    have hite_scale : (∫ τ in (0 : ℝ)..t, (if τ < δ then -(c / δ) else 0 : ℝ)) =
        c * ∫ τ in (0 : ℝ)..t, (if τ < δ then -δ⁻¹ else 0 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      split_ifs <;> simp [div_eq_mul_inv]
    rw [intervalIntegral.integral_add hP_int hite_int, hite_scale, ← hP_ftc]
    have hφt := hφ_eq t ht
    calc θ₂ t = P.eval t + c * φ t := rfl
      _ = P.eval 0 + (P.eval t - P.eval 0) + c * (1 + ∫ τ in (0 : ℝ)..t,
            (if τ < δ then -δ⁻¹ else 0 : ℝ)) := by rw [hφt]; ring
      _ = θ0 + ((P.eval t - P.eval 0) + c * ∫ τ in (0 : ℝ)..t,
            (if τ < δ then -δ⁻¹ else 0 : ℝ)) := by simp only [c]; ring
  · have h1_int : IntervalIntegrable (fun t ↦ |c * φ t|) volume 0 tf :=
      (Continuous.abs (continuous_const.mul (continuous_const.max
        (continuous_const.sub (continuous_id.div_const δ))))).intervalIntegrable 0 tf
    have h2_int : IntervalIntegrable (fun t ↦ |P.eval t - g t|) volume 0 tf :=
      (Continuous.abs (P.continuous.sub g.continuous)).intervalIntegrable 0 tf
    have h3_int : IntervalIntegrable (fun t ↦ |g t - θ t|) volume 0 tf := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le htf.le]
      exact (g.continuous.continuousOn.integrableOn_Icc.sub hθ_int).abs
    have htri : ∀ t, |θ₂ t - θ t| ≤ |c * φ t| + |P.eval t - g t| + |g t - θ t| := fun t ↦ by
      calc |θ₂ t - θ t| = |(c * φ t + (P.eval t - g t)) + (g t - θ t)| := by
            simp only [θ₂]; ring_nf
        _ ≤ |c * φ t + (P.eval t - g t)| + |g t - θ t| := abs_add_le _ _
        _ ≤ |c * φ t| + |P.eval t - g t| + |g t - θ t| := by gcongr; exact abs_add_le _ _
    have h_lhs_int : IntervalIntegrable (fun t ↦ |θ₂ t - θ t|) volume 0 tf := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le htf.le]
      have hθ₂_cont : Continuous θ₂ :=
        P.continuous.add (continuous_const.mul (continuous_const.max
          (continuous_const.sub (continuous_id.div_const δ))))
      exact (hθ₂_cont.continuousOn.integrableOn_Icc.sub hθ_int).abs
    have h_int_le : (∫ t in (0 : ℝ)..tf, |θ₂ t - θ t|) ≤
        (∫ t in (0 : ℝ)..tf, |c * φ t|) + (∫ t in (0 : ℝ)..tf, |P.eval t - g t|) +
          (∫ t in (0 : ℝ)..tf, |g t - θ t|) := by
      have h1 := intervalIntegral.integral_mono_ae_restrict htf.le h_lhs_int
        ((h1_int.add h2_int).add h3_int) (Eventually.of_forall htri)
      rwa [intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
        intervalIntegral.integral_add h1_int h2_int] at h1
    have hI1 : (∫ t in (0 : ℝ)..tf, |c * φ t|) ≤ η / 4 := by
      have h1a : IntervalIntegrable (fun t ↦ |c * φ t|) volume 0 δ :=
        h1_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le htf.le ▸ ⟨hδ.le, hδ_le_tf⟩))
      have h1b : IntervalIntegrable (fun t ↦ |c * φ t|) volume δ tf :=
        h1_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le htf.le ▸ ⟨hδ.le, hδ_le_tf⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1a h1b]
      have hzero_b : (∫ t in δ..tf, |c * φ t|) = 0 := by
        rw [← intervalIntegral.integral_zero (a := δ) (b := tf)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hδ_le_tf] at ht
        have hle0 : 1 - t / δ ≤ 0 := sub_nonpos.mpr ((one_le_div hδ).mpr ht.1)
        simp [φ, max_eq_left hle0]
      have hle_a : (∫ t in (0 : ℝ)..δ, |c * φ t|) ≤ ∫ _ in (0 : ℝ)..δ, |c| := by
        refine intervalIntegral.integral_mono_on hδ.le h1a _root_.intervalIntegrable_const
          fun t ht ↦ ?_
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg c) ?_
        have hφ0 : 0 ≤ φ t := le_max_left _ _
        have hφ1 : φ t ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg ht.1 hδ.le))
        rwa [abs_of_nonneg hφ0]
      rw [hzero_b, add_zero]
      refine hle_a.trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      have hδ_le2 : δ ≤ η / (4 * (|c| + 1)) := min_le_right _ _
      calc |c| * δ ≤ |c| * (η / (4 * (|c| + 1))) := mul_le_mul_of_nonneg_left hδ_le2 (abs_nonneg c)
        _ ≤ (|c| + 1) * (η / (4 * (|c| + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 4 := by
          have hc1 : |c| + 1 ≠ 0 := by positivity
          field_simp [hc1]
    have hI2 : (∫ t in (0 : ℝ)..tf, |P.eval t - g t|) ≤ η / 4 := by
      have hle_p : (∫ t in (0 : ℝ)..tf, |P.eval t - g t|) ≤ ∫ _ in (0 : ℝ)..tf, η / (4 * tf) :=
        intervalIntegral.integral_mono_on htf.le h2_int _root_.intervalIntegrable_const
          fun t ht ↦ (hP t ht).le
      refine hle_p.trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [htf.ne']
      rfl
    have hI3 : (∫ t in (0 : ℝ)..tf, |g t - θ t|) ≤ η / 4 := by
      rw [intervalIntegral.integral_of_le htf.le, restrict_Ioc_eq_restrict_Icc]
      simpa only [abs_sub_comm, Real.norm_eq_abs] using hg_int
    linarith

/-- Local Lipschitz perturbation bound for the quadratic terminal objective `mayerObjective` under
componentwise distance `≤ δ` and magnitude bounds `|z2|, |z3|, |w1|, |w3| ≤ M`. -/
theorem norm_mayerObjective_sub_le (z1 z2 z3 w1 w2 w3 M : ℝ)
    (hz2 : |z2| ≤ M) (hz3 : |z3| ≤ M) (hw1 : |w1| ≤ M) (hw3 : |w3| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : |w1 - z1| ≤ δ) (h2 : |w2 - z2| ≤ δ) (h3 : |w3 - z3| ≤ δ) :
    |mayerObjective w1 w2 w3 - mayerObjective z1 z2 z3| ≤ 4 * M * δ := by
  have hM : 0 ≤ M := (abs_nonneg z2).trans hz2
  have hid : mayerObjective w1 w2 w3 - mayerObjective z1 z2 z3 =
      (w3 + z3) * (w3 - z3) - w1 * (w2 - z2) - z2 * (w1 - z1) := by
    simp only [mayerObjective_def]; ring
  rw [hid]
  calc |(w3 + z3) * (w3 - z3) - w1 * (w2 - z2) - z2 * (w1 - z1)|
    _ ≤ |(w3 + z3) * (w3 - z3) - w1 * (w2 - z2)| + |z2 * (w1 - z1)| :=
        abs_sub ((w3 + z3) * (w3 - z3) - w1 * (w2 - z2)) (z2 * (w1 - z1))
    _ ≤ |(w3 + z3) * (w3 - z3)| + |w1 * (w2 - z2)| + |z2 * (w1 - z1)| := by
      gcongr
      exact abs_sub ((w3 + z3) * (w3 - z3)) (w1 * (w2 - z2))
    _ = |w3 + z3| * |w3 - z3| + |w1| * |w2 - z2| + |z2| * |w1 - z1| := by
      simp only [abs_mul]
    _ ≤ (|w3| + |z3|) * δ + M * δ + M * δ := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (M + M) * δ + M * δ + M * δ := by gcongr
    _ = 4 * M * δ := by ring

private lemma abs_sq_add_sq_sq_sub_le {x1 y1 x2 y2 R δ : ℝ} (hR : 0 ≤ R)
    (hx1 : |x1| ≤ R) (hy1 : |y1| ≤ R) (hx2 : |x2| ≤ R) (hy2 : |y2| ≤ R)
    (hcx : |x2 - x1| ≤ δ) (hcy : |y2 - y1| ≤ δ) :
    |(x1 ^ 2 + y1 ^ 2) ^ 2 - (x2 ^ 2 + y2 ^ 2) ^ 2| ≤ 16 * R ^ 3 * δ := by
  have h12 : |(x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2)| ≤ 4 * R * δ := by
    have hid : (x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2) =
        (x1 + x2) * (x1 - x2) + (y1 + y2) * (y1 - y2) := by ring
    rw [hid]
    have ht1 : |(x1 + x2) * (x1 - x2)| ≤ (R + R) * δ := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hx1 hx2))
        (by simpa [abs_sub_comm] using hcx) (abs_nonneg _) (by positivity)
    have ht2 : |(y1 + y2) * (y1 - y2)| ≤ (R + R) * δ := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hy1 hy2))
        (by simpa [abs_sub_comm] using hcy) (abs_nonneg _) (by positivity)
    calc |(x1 + x2) * (x1 - x2) + (y1 + y2) * (y1 - y2)|
      _ ≤ |(x1 + x2) * (x1 - x2)| + |(y1 + y2) * (y1 - y2)| := abs_add_le _ _
      _ ≤ (R + R) * δ + (R + R) * δ := add_le_add ht1 ht2
      _ = 4 * R * δ := by ring
  have hsum : |(x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)| ≤ 4 * R ^ 2 := by
    have hsq_R : ∀ z : ℝ, |z| ≤ R → z ^ 2 ≤ R ^ 2 := fun z hz ↦ by
      rw [← sq_abs z, sq, sq]; exact mul_le_mul hz hz (abs_nonneg z) hR
    have h1 := hsq_R x1 hx1; have h2 := hsq_R y1 hy1
    have h3 := hsq_R x2 hx2; have h4 := hsq_R y2 hy2
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hsqd : (x1 ^ 2 + y1 ^ 2) ^ 2 - (x2 ^ 2 + y2 ^ 2) ^ 2 =
      ((x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)) * ((x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2)) := by
    ring
  rw [hsqd, abs_mul]
  calc |(x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)| * |(x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2)|
    _ ≤ (4 * R ^ 2) * (4 * R * δ) := mul_le_mul hsum h12 (abs_nonneg _) (by positivity)
    _ = 16 * R ^ 3 * δ := by ring

private lemma abs_div_sub_div_le {a1 a2 D1 D2 D0 R δ : ℝ} (hD0 : 0 < D0) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hD1 : D0 ≤ D1) (hD2 : D0 ≤ D2) (ha2 : |a2| ≤ R ^ 2)
    (ha_diff : |a2 - a1| ≤ 2 * R * δ) (hD_diff : |D1 - D2| ≤ 16 * R ^ 3 * δ) :
    |a2 / D2 - a1 / D1| ≤ (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
  have hD1_pos : 0 < D1 := hD0.trans_le hD1
  have hD2_pos : 0 < D2 := hD0.trans_le hD2
  have hid : a2 / D2 - a1 / D1 = (a2 - a1) / D1 + a2 * (D1 - D2) / (D1 * D2) := by
    field_simp [hD1_pos.ne', hD2_pos.ne']; ring
  rw [hid]
  have ht1 : |(a2 - a1) / D1| ≤ (2 * R * δ) / D0 := by
    rw [abs_div, abs_of_pos hD1_pos]
    exact div_le_div₀ (by positivity) ha_diff hD0 hD1
  have ht2 : |a2 * (D1 - D2) / (D1 * D2)| ≤ R ^ 2 * (16 * R ^ 3 * δ) / (D0 * D0) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hD1_pos hD2_pos)]
    exact div_le_div₀ (by positivity) (mul_le_mul ha2 hD_diff (abs_nonneg _) (sq_nonneg R))
      (mul_pos hD0 hD0) (mul_le_mul hD1 hD2 hD0.le hD1_pos.le)
  calc |(a2 - a1) / D1 + a2 * (D1 - D2) / (D1 * D2)|
    _ ≤ |(a2 - a1) / D1| + |a2 * (D1 - D2) / (D1 * D2)| := abs_add_le _ _
    _ ≤ (2 * R * δ) / D0 + R ^ 2 * (16 * R ^ 3 * δ) / (D0 * D0) := add_le_add ht1 ht2
    _ = (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by ring

/-- Perturbation bound for the diagonal Fisher-information integral
`∫ τ in 0..tf, x τ ^ 2 / (x τ ^ 2 + y τ ^ 2) ^ 2` under uniform trajectory perturbations on an
annular region bounded away from the origin. -/
theorem abs_integral_sq_div_sub_le {x1 y1 x2 y2 : ℝ → ℝ} {tf R D0 δ : ℝ}
    (htf : 0 < tf) (hD0 : 0 < D0) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx1c : ContinuousOn x1 (Icc 0 tf)) (hy1c : ContinuousOn y1 (Icc 0 tf))
    (hx2c : ContinuousOn x2 (Icc 0 tf)) (hy2c : ContinuousOn y2 (Icc 0 tf))
    (hnc1 : ∀ τ ∈ Icc 0 tf, x1 τ ^ 2 + y1 τ ^ 2 ≠ 0)
    (hnc2 : ∀ τ ∈ Icc 0 tf, x2 τ ^ 2 + y2 τ ^ 2 ≠ 0)
    (hx1_le : ∀ τ ∈ Icc 0 tf, |x1 τ| ≤ R) (hy1_le : ∀ τ ∈ Icc 0 tf, |y1 τ| ≤ R)
    (hx2_le : ∀ τ ∈ Icc 0 tf, |x2 τ| ≤ R) (hy2_le : ∀ τ ∈ Icc 0 tf, |y2 τ| ≤ R)
    (hD1_lb : ∀ τ ∈ Icc 0 tf, D0 ≤ (x1 τ ^ 2 + y1 τ ^ 2) ^ 2)
    (hD2_lb : ∀ τ ∈ Icc 0 tf, D0 ≤ (x2 τ ^ 2 + y2 τ ^ 2) ^ 2)
    (hclose : ∀ τ ∈ Icc 0 tf, |x2 τ - x1 τ| ≤ δ ∧ |y2 τ - y1 τ| ≤ δ) :
    |(∫ τ in (0 : ℝ)..tf, x2 τ ^ 2 / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) -
      ∫ τ in (0 : ℝ)..tf, x1 τ ^ 2 / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| ≤
      tf * (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
  have hden1c : ContinuousOn (fun τ ↦ (x1 τ ^ 2 + y1 τ ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx1c.pow 2).add (hy1c.pow 2)).pow 2
  have hden1_ne : ∀ τ ∈ Icc 0 tf, (x1 τ ^ 2 + y1 τ ^ 2) ^ 2 ≠ 0 :=
    fun τ hτ ↦ pow_ne_zero 2 (hnc1 τ hτ)
  have hden2c : ContinuousOn (fun τ ↦ (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx2c.pow 2).add (hy2c.pow 2)).pow 2
  have hden2_ne : ∀ τ ∈ Icc 0 tf, (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 ≠ 0 :=
    fun τ hτ ↦ pow_ne_zero 2 (hnc2 τ hτ)
  have hi1 : IntervalIntegrable (fun τ ↦ x1 τ ^ 2 / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
      ((hx1c.pow 2).div hden1c hden1_ne).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun τ ↦ x2 τ ^ 2 / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
      ((hx2c.pow 2).div hden2c hden2_ne).integrableOn_Icc
  rw [← intervalIntegral.integral_sub hi2 hi1]
  have hbd : ∀ τ ∈ Icc 0 tf,
      |x2 τ ^ 2 / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ ^ 2 / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| ≤
        (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
    intro τ hτ
    have hden := abs_sq_add_sq_sq_sub_le hR (hx1_le τ hτ) (hy1_le τ hτ) (hx2_le τ hτ)
      (hy2_le τ hτ) (hclose τ hτ).1 (hclose τ hτ).2
    have hnum : |x2 τ ^ 2 - x1 τ ^ 2| ≤ 2 * R * δ := by
      rw [show x2 τ ^ 2 - x1 τ ^ 2 = (x2 τ + x1 τ) * (x2 τ - x1 τ) by ring, abs_mul]
      have hs : |x2 τ + x1 τ| ≤ 2 * R := by
        calc |x2 τ + x1 τ| ≤ |x2 τ| + |x1 τ| := abs_add_le _ _
          _ ≤ R + R := add_le_add (hx2_le τ hτ) (hx1_le τ hτ)
          _ = 2 * R := by ring
      exact mul_le_mul hs (hclose τ hτ).1 (abs_nonneg _) (by positivity)
    exact abs_div_sub_div_le hD0 hR hδ (hD1_lb τ hτ) (hD2_lb τ hτ)
      (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx2_le τ hτ) 2) hnum hden
  calc |∫ τ in (0 : ℝ)..tf,
        (x2 τ ^ 2 / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ ^ 2 / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2)|
    _ ≤ ∫ τ in (0 : ℝ)..tf,
        |x2 τ ^ 2 / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ ^ 2 / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs htf.le
    _ ≤ ∫ _ in (0 : ℝ)..tf, (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ :=
        intervalIntegral.integral_mono_on htf.le (hi2.sub hi1).abs
          _root_.intervalIntegrable_const hbd
    _ = tf * (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Perturbation bound for the off-diagonal Fisher-information integral
`∫ τ in 0..tf, x τ * y τ / (x τ ^ 2 + y τ ^ 2) ^ 2` under uniform trajectory perturbations on an
annular region bounded away from the origin. -/
theorem abs_integral_mul_div_sub_le {x1 y1 x2 y2 : ℝ → ℝ} {tf R D0 δ : ℝ}
    (htf : 0 < tf) (hD0 : 0 < D0) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx1c : ContinuousOn x1 (Icc 0 tf)) (hy1c : ContinuousOn y1 (Icc 0 tf))
    (hx2c : ContinuousOn x2 (Icc 0 tf)) (hy2c : ContinuousOn y2 (Icc 0 tf))
    (hnc1 : ∀ τ ∈ Icc 0 tf, x1 τ ^ 2 + y1 τ ^ 2 ≠ 0)
    (hnc2 : ∀ τ ∈ Icc 0 tf, x2 τ ^ 2 + y2 τ ^ 2 ≠ 0)
    (hx1_le : ∀ τ ∈ Icc 0 tf, |x1 τ| ≤ R) (hy1_le : ∀ τ ∈ Icc 0 tf, |y1 τ| ≤ R)
    (hx2_le : ∀ τ ∈ Icc 0 tf, |x2 τ| ≤ R) (hy2_le : ∀ τ ∈ Icc 0 tf, |y2 τ| ≤ R)
    (hD1_lb : ∀ τ ∈ Icc 0 tf, D0 ≤ (x1 τ ^ 2 + y1 τ ^ 2) ^ 2)
    (hD2_lb : ∀ τ ∈ Icc 0 tf, D0 ≤ (x2 τ ^ 2 + y2 τ ^ 2) ^ 2)
    (hclose : ∀ τ ∈ Icc 0 tf, |x2 τ - x1 τ| ≤ δ ∧ |y2 τ - y1 τ| ≤ δ) :
    |(∫ τ in (0 : ℝ)..tf, x2 τ * y2 τ / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) -
      ∫ τ in (0 : ℝ)..tf, x1 τ * y1 τ / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| ≤
      tf * (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
  have hden1c : ContinuousOn (fun τ ↦ (x1 τ ^ 2 + y1 τ ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx1c.pow 2).add (hy1c.pow 2)).pow 2
  have hden1_ne : ∀ τ ∈ Icc 0 tf, (x1 τ ^ 2 + y1 τ ^ 2) ^ 2 ≠ 0 :=
    fun τ hτ ↦ pow_ne_zero 2 (hnc1 τ hτ)
  have hden2c : ContinuousOn (fun τ ↦ (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx2c.pow 2).add (hy2c.pow 2)).pow 2
  have hden2_ne : ∀ τ ∈ Icc 0 tf, (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 ≠ 0 :=
    fun τ hτ ↦ pow_ne_zero 2 (hnc2 τ hτ)
  have hi1 : IntervalIntegrable (fun τ ↦ x1 τ * y1 τ / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
      ((hx1c.mul hy1c).div hden1c hden1_ne).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun τ ↦ x2 τ * y2 τ / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
      ((hx2c.mul hy2c).div hden2c hden2_ne).integrableOn_Icc
  rw [← intervalIntegral.integral_sub hi2 hi1]
  have hbd : ∀ τ ∈ Icc 0 tf,
      |x2 τ * y2 τ / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ * y1 τ / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| ≤
        (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
    intro τ hτ
    have hden := abs_sq_add_sq_sq_sub_le hR (hx1_le τ hτ) (hy1_le τ hτ) (hx2_le τ hτ)
      (hy2_le τ hτ) (hclose τ hτ).1 (hclose τ hτ).2
    have hx2y2 : |x2 τ * y2 τ| ≤ R ^ 2 := by
      rw [abs_mul, sq R]; exact mul_le_mul (hx2_le τ hτ) (hy2_le τ hτ) (abs_nonneg _) hR
    have hnum : |x2 τ * y2 τ - x1 τ * y1 τ| ≤ 2 * R * δ := by
      rw [show x2 τ * y2 τ - x1 τ * y1 τ =
          x2 τ * (y2 τ - y1 τ) + y1 τ * (x2 τ - x1 τ) by ring]
      have ht1 : |x2 τ * (y2 τ - y1 τ)| ≤ R * δ := by
        rw [abs_mul]; exact mul_le_mul (hx2_le τ hτ) (hclose τ hτ).2 (abs_nonneg _) hR
      have ht2 : |y1 τ * (x2 τ - x1 τ)| ≤ R * δ := by
        rw [abs_mul]; exact mul_le_mul (hy1_le τ hτ) (hclose τ hτ).1 (abs_nonneg _) hR
      calc |x2 τ * (y2 τ - y1 τ) + y1 τ * (x2 τ - x1 τ)|
        _ ≤ |x2 τ * (y2 τ - y1 τ)| + |y1 τ * (x2 τ - x1 τ)| := abs_add_le _ _
        _ ≤ R * δ + R * δ := add_le_add ht1 ht2
        _ = 2 * R * δ := by ring
    exact abs_div_sub_div_le hD0 hR hδ (hD1_lb τ hτ) (hD2_lb τ hτ) hx2y2 hnum hden
  calc |∫ τ in (0 : ℝ)..tf,
        (x2 τ * y2 τ / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ * y1 τ / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2)|
    _ ≤ ∫ τ in (0 : ℝ)..tf,
        |x2 τ * y2 τ / (x2 τ ^ 2 + y2 τ ^ 2) ^ 2 - x1 τ * y1 τ / (x1 τ ^ 2 + y1 τ ^ 2) ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs htf.le
    _ ≤ ∫ _ in (0 : ℝ)..tf, (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ :=
        intervalIntegral.integral_mono_on htf.le (hi2.sub hi1).abs
          _root_.intervalIntegrable_const hbd
    _ = tf * (2 * R / D0 + 16 * R ^ 5 / D0 ^ 2) * δ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Uniform kinematic perturbation bound on `[0, tf]` for integrated velocity components in terms
of the `L¹([0, tf])` distance between course functions. -/
theorem abs_trig_int_sub_le {tf v : ℝ} (hv : 0 < v) {θ₂ : ℝ → ℝ}
    (hθ₂ : ContinuousOn θ₂ (Icc 0 tf)) {θ : L2Interval tf} {η : ℝ}
    (hL1 : ∫ t in (0 : ℝ)..tf, |θ₂ t - θ t| < η) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    |(∫ τ in (0 : ℝ)..t, v * Real.cos (θ₂ τ)) - ∫ τ in (0 : ℝ)..t, v * Real.cos (θ τ)| ≤
        v * η ∧
    |(∫ τ in (0 : ℝ)..t, v * Real.sin (θ₂ τ)) - ∫ τ in (0 : ℝ)..t, v * Real.sin (θ τ)| ≤
        v * η := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
  have hic1 : IntervalIntegrable (fun τ ↦ v * Real.cos (θ τ)) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
    have hm : AEStronglyMeasurable (fun τ ↦ v * Real.cos (θ τ)) (volume.restrict (Icc 0 t)) :=
      (Real.continuous_cos.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable θ).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))).const_mul v
    exact Integrable.mono' (integrable_const v) hm (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_cos_le_one _))
  have his1 : IntervalIntegrable (fun τ ↦ v * Real.sin (θ τ)) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
    have hm : AEStronglyMeasurable (fun τ ↦ v * Real.sin (θ τ)) (volume.restrict (Icc 0 t)) :=
      (Real.continuous_sin.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable θ).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))).const_mul v
    exact Integrable.mono' (integrable_const v) hm (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv]
      exact mul_le_of_le_one_right hv.le (Real.abs_sin_le_one _))
  have hic2 : IntervalIntegrable (fun τ ↦ v * Real.cos (θ₂ τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ₂)).mono
        (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have his2 : IntervalIntegrable (fun τ ↦ v * Real.sin (θ₂ τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ₂)).mono
        (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hθ_diff_int : IntervalIntegrable (fun τ ↦ v * |θ₂ τ - θ τ|) volume 0 tf := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)]
    exact ((hθ₂.integrableOn_Icc.sub ((Lp.memLp θ).integrable one_le_two)).abs).const_mul v
  have hθ_diff_t :=
    hθ_diff_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le (ht.1.trans ht.2) ▸ ht))
  constructor
  · rw [← intervalIntegral.integral_sub hic2 hic1]
    calc |∫ τ in (0 : ℝ)..t, (v * Real.cos (θ₂ τ) - v * Real.cos (θ τ))|
      _ ≤ ∫ τ in (0 : ℝ)..t, |v * Real.cos (θ₂ τ) - v * Real.cos (θ τ)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t, v * |θ₂ τ - θ τ| :=
          intervalIntegral.integral_mono_on ht.1 (hic2.sub hic1).abs hθ_diff_t fun τ _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_pos hv]
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hv.le
      _ ≤ ∫ τ in (0 : ℝ)..tf, v * |θ₂ τ - θ τ| :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun τ ↦ mul_nonneg hv.le (abs_nonneg _)) hθ_diff_int
      _ = v * ∫ τ in (0 : ℝ)..tf, |θ₂ τ - θ τ| := intervalIntegral.integral_const_mul _ _
      _ ≤ v * η := mul_le_mul_of_nonneg_left hL1.le hv.le
  · rw [← intervalIntegral.integral_sub his2 his1]
    calc |∫ τ in (0 : ℝ)..t, (v * Real.sin (θ₂ τ) - v * Real.sin (θ τ))|
      _ ≤ ∫ τ in (0 : ℝ)..t, |v * Real.sin (θ₂ τ) - v * Real.sin (θ τ)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t, v * |θ₂ τ - θ τ| :=
          intervalIntegral.integral_mono_on ht.1 (his2.sub his1).abs hθ_diff_t fun τ _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_pos hv]
            exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hv.le
      _ ≤ ∫ τ in (0 : ℝ)..tf, v * |θ₂ τ - θ τ| :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun τ ↦ mul_nonneg hv.le (abs_nonneg _)) hθ_diff_int
      _ = v * ∫ τ in (0 : ℝ)..tf, |θ₂ τ - θ τ| := intervalIntegral.integral_const_mul _ _
      _ ≤ v * η := mul_le_mul_of_nonneg_left hL1.le hv.le


end RampApproximation

end Papers.arxiv_2103_02059
