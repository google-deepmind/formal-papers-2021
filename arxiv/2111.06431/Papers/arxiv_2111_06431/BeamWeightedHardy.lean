module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06431.BeamOperator
public import Papers.arxiv_2111_06431.DecayRateOptimization

import Papers.arxiv_2111_06431.HardyInterpolation
import Papers.arxiv_2111_06431.InterfaceEstimates

/-!
# Weighted Hardy Inequalities on `BeamH2Zero` (`(4.27)`–`(4.52)`)

Formalization of the first-order and iterated weighted Hardy inequalities on `(0, 1)` and on
dyadic subintervals `(r/2, r)` (`(4.27)`–`(4.37)`, `(4.52)`) in
Section 4 of Fathi Hassine, *Stabilization for Euler-Bernoulli beam equation
with a local degenerated Kelvin-Voigt damping* (`arXiv:2111.06431v1`,
`Beam_KV.tex`).

## Main declarations

* `Papers.arxiv_2111_06431.weighted_hardy_beamH2Zero_derivFun` and
  `Papers.arxiv_2111_06431.weighted_hardy_beamH2Zero_toFun`: first- and second-order weighted
  Hardy inequalities on `(0, 1)` for `w ∈ H₀²(-1, 1; ℂ)`.
* `Papers.arxiv_2111_06431.l2_norm_le_rpow_secondDeriv_of_beamH2Zero`: weighted `L²(0, 1)` bound
  with weight `x ^ max 0 (α - 4)` by `‖x^{α/2} w''‖_{L²(0, 1)}` for `α ∈ (0, 5)`.
* `Papers.arxiv_2111_06431.hardy_derivFun_bound_of_isFirstDerivHardyExponent` (`(4.27)`):
  `L²(r/2, r)` bound on `v'` via `‖a^{1/2} v''‖_{L²(0, 1)}`.
* `Papers.arxiv_2111_06431.hardy_toFun_bound_of_isHardyExponentPair` (`(4.29)`) and
  `Papers.arxiv_2111_06431.integral_toFun_Ioo_bound_of_isHardyExponentPair` (`(4.52)`):
  iterated Hardy `L²(r/2, r)` and `(0, ξ)` integral bounds on `v`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section BeamH2Hardy

lemma isInH1Interval_subinterval_right {c d c' d' : ℝ} (hcc' : c ≤ c')
    (hc'd' : c' ≤ d') (hdd' : d' ≤ d)
    {w : ℝ → ℂ} (hw : TauCeti.IsInH1Interval c d w) :
    TauCeti.IsInH1Interval c' d' w := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    (hw.continuousOn.mono (Icc_subset_Icc hcc' hdd'))
    (hw.memLp_deriv.mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo hcc' hdd')))
    fun t ht ↦
      hw.integral_deriv_eq_sub ⟨hcc', hc'd'.trans hdd'⟩ ⟨hcc'.trans ht.1.le, ht.2.le.trans hdd'⟩

private lemma beamH2Zero_derivFun_local_h1 (w : BeamH2Zero) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, TauCeti.IsInH1Interval ε 1 w.derivFun := fun ε hε ↦
  isInH1Interval_subinterval_right (by linarith [hε.1]) hε.2.le le_rfl
    w.isInH1ZeroInterval_derivFun.isInH1Interval

private lemma beamH2Zero_toFun_local_h1 (w : BeamH2Zero) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, TauCeti.IsInH1Interval ε 1 w.toFun := fun ε hε ↦
  isInH1Interval_subinterval_right (by linarith [hε.1]) hε.2.le le_rfl
    w.isInH1ZeroInterval_toFun.isInH1Interval

lemma beamH2Zero_deriv_toFun_ae_eq (w : BeamH2Zero) :
    deriv w.toFun =ᵐ[volume.restrict (Ioo 0 1)] w.derivFun := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦
    (w.hasDerivAt_toFun ⟨by linarith [hx.1], hx.2⟩).deriv

private lemma beamH2Zero_deriv_derivFun_ae_eq_right (w : BeamH2Zero) :
    deriv w.derivFun =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ (w.1 : BeamL2) x :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
    w.deriv_derivFun_ae_eq

private lemma integrableOn_rpow_secondDeriv (w : BeamH2Zero) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun x : ℝ ↦ x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume := by
  have hsq_full : IntegrableOn (fun x : ℝ ↦ ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w.1).aestronglyMeasurable).mp (Lp.memLp w.1)
  have hsq_01 : IntegrableOn (fun x : ℝ ↦ ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_full.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2)
      (volume.restrict (Ioo 0 1)) :=
    ((measurable_id.pow_const α).aestronglyMeasurable).mul
      (hsq_01.aestronglyMeasurable)
  refine hsq_01.mono' hm
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le α) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one hx.1.le hx.2.le hα)

/-- First-order weighted Hardy inequality for `w ∈ H₀²(-1, 1; ℂ)` on `(0, 1)`. -/
theorem weighted_hardy_beamH2Zero_derivFun {α β₀ : ℝ}
    (hα0 : 0 ≤ α) (hβ₀ : IsFirstDerivHardyExponent α β₀) :
    ∃ C > 0, ∀ w : BeamH2Zero,
      IntegrableOn (fun x : ℝ ↦ x ^ β₀ * ‖w.derivFun x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₀ * ‖w.derivFun x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 := by
  have hC : ∃ C > 0, ∀ y : ℝ → ℂ,
      ContinuousOn y (Ioc 0 1) →
      (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
      y 1 = 0 →
      IntegrableOn (fun x ↦ x ^ α * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
      IntegrableOn (fun x ↦ x ^ β₀ * ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₀ * ‖y x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖deriv y x‖ ^ 2 := by
    by_cases hα1 : 1 < α
    · exact weighted_hardy_power_Ioo (Or.inl ⟨hα1, hβ₀.2.1 hα1⟩)
    · push Not at hα1
      by_cases hα_eq : α = 1
      · subst hα_eq
        have hβ₀0 : β₀ = 0 := hβ₀.2.2.1 rfl
        subst hβ₀0
        obtain ⟨C, hCpos, hC⟩ := weighted_hardy_critical_Ioo zero_le_one (by norm_num)
        refine ⟨C, hCpos, fun y hc hh h1 hi ↦ ?_⟩
        simpa only [Real.rpow_zero, one_mul] using hC y hc hh h1 hi
      · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq
        exact weighted_hardy_power_Ioo (Or.inr ⟨hα0, hα_lt1, hβ₀.1⟩)
  obtain ⟨C, hCpos, hC⟩ := hC
  refine ⟨C, hCpos, fun w ↦ ?_⟩
  have hae := beamH2Zero_deriv_derivFun_ae_eq_right w
  have hi_deriv : IntegrableOn (fun x : ℝ ↦ x ^ α * ‖deriv w.derivFun x‖ ^ 2) (Ioo 0 1) volume := by
    refine (integrableOn_rpow_secondDeriv w hα0).congr_fun_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hcont : ContinuousOn w.derivFun (Ioc 0 1) :=
    w.continuousOn_derivFun.mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨hL1, hle⟩ := hC w.derivFun hcont (beamH2Zero_derivFun_local_h1 w) w.derivFun_one hi_deriv
  refine ⟨hL1, hle.trans_eq ?_⟩
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  rw [← ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx
  rw [hx]

/-- Iterated second-order weighted Hardy inequality for `w ∈ H₀²(-1, 1; ℂ)` on `(0, 1)`. -/
theorem weighted_hardy_beamH2Zero_toFun {α β₁ β₂ : ℝ}
    (hα0 : 0 ≤ α) (hβ : IsHardyExponentPair α β₁ β₂) :
    ∃ C > 0, ∀ w : BeamH2Zero,
      IntegrableOn (fun x : ℝ ↦ x ^ β₁ * ‖w.toFun x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖w.toFun x‖ ^ 2 ≤
          C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 := by
  have hβ₂_exp : IsFirstDerivHardyExponent α β₂ :=
    ⟨hβ.2.1, hβ.2.2.1, hβ.2.2.2.1, hβ.2.2.2.2.1⟩
  obtain ⟨C₂, hC₂pos, hC₂⟩ := weighted_hardy_beamH2Zero_derivFun hα0 hβ₂_exp
  have hC₁ : ∃ C₁ > 0, ∀ y : ℝ → ℂ,
      ContinuousOn y (Ioc 0 1) →
      (∀ ε ∈ Ioo 0 1, TauCeti.IsInH1Interval ε 1 y) →
      y 1 = 0 →
      IntegrableOn (fun x ↦ x ^ β₂ * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume →
      IntegrableOn (fun x ↦ x ^ β₁ * ‖y x‖ ^ 2) (Ioo 0 1) volume ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖y x‖ ^ 2 ≤
          C₁ * ∫ x in Ioo (0 : ℝ) 1, x ^ β₂ * ‖deriv y x‖ ^ 2 := by
    by_cases hβ₂1 : 1 < β₂
    · exact weighted_hardy_power_Ioo (Or.inl ⟨hβ₂1, hβ.2.2.2.2.2.1 hβ₂1⟩)
    · push Not at hβ₂1
      by_cases hβ₂_eq : β₂ = 1
      · subst hβ₂_eq
        have hβ₁0 : β₁ = 0 := hβ.2.2.2.2.2.2.1 rfl
        subst hβ₁0
        obtain ⟨C₁, hC₁pos, hC₁⟩ := weighted_hardy_critical_Ioo zero_le_one (by norm_num)
        refine ⟨C₁, hC₁pos, fun y hc hh h1 hi ↦ ?_⟩
        simpa only [Real.rpow_zero, one_mul] using hC₁ y hc hh h1 hi
      · have hβ₂_lt1 : β₂ < 1 := lt_of_le_of_ne hβ₂1 hβ₂_eq
        by_cases hβ₂_nn : 0 ≤ β₂
        · exact weighted_hardy_power_Ioo (Or.inr ⟨hβ₂_nn, hβ₂_lt1, hβ.1⟩)
        · push Not at hβ₂_nn
          obtain ⟨C₀, hC₀pos, hC₀⟩ := weighted_hardy_power_Ioo (α := 0) (β := β₁)
            (Or.inr ⟨le_rfl, zero_lt_one, hβ.1⟩)
          refine ⟨C₀, hC₀pos, fun y hy_cont hy_h1 hy1 hy_int ↦ ?_⟩
          have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
              x ^ (0 : ℝ) * ‖deriv y x‖ ^ 2 ≤ x ^ β₂ * ‖deriv y x‖ ^ 2 := fun x hx ↦
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hβ₂_nn.le) (sq_nonneg _)
          have hi0 : IntegrableOn (fun x ↦ x ^ (0 : ℝ) * ‖deriv y x‖ ^ 2) (Ioo 0 1) volume := by
            refine hy_int.mono' (((measurable_id.pow_const (0 : ℝ)).aestronglyMeasurable).mul
              ((aestronglyMeasurable_deriv y _).norm.pow 2)) ?_
            rw [ae_restrict_iff' measurableSet_Ioo]
            refine Eventually.of_forall fun x hx ↦ ?_
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
            exact hpt x hx
          obtain ⟨hL1, hle⟩ := hC₀ y hy_cont hy_h1 hy1 hi0
          exact ⟨hL1, hle.trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hi0 hy_int measurableSet_Ioo hpt) hC₀pos.le)⟩
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hC₁
  refine ⟨C₁ * C₂, mul_pos hC₁pos hC₂pos, fun w ↦ ?_⟩
  obtain ⟨hL1_d, hle_d⟩ := hC₂ w
  have hae := beamH2Zero_deriv_toFun_ae_eq w
  have hi_to : IntegrableOn (fun x : ℝ ↦ x ^ β₂ * ‖deriv w.toFun x‖ ^ 2) (Ioo 0 1) volume := by
    refine hL1_d.congr_fun_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hcont : ContinuousOn w.toFun (Ioc 0 1) :=
    w.continuousOn_toFun.mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨hL1_t, hle_t⟩ := hC₁ w.toFun hcont (beamH2Zero_toFun_local_h1 w) w.toFun_one hi_to
  have heq_d : ∫ x in Ioo (0 : ℝ) 1, x ^ β₂ * ‖deriv w.toFun x‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, x ^ β₂ * ‖w.derivFun x‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx
    rw [hx]
  refine ⟨hL1_t, ?_⟩
  calc ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖w.toFun x‖ ^ 2
      ≤ C₁ * ∫ x in Ioo (0 : ℝ) 1, x ^ β₂ * ‖deriv w.toFun x‖ ^ 2 := hle_t
    _ = C₁ * ∫ x in Ioo (0 : ℝ) 1, x ^ β₂ * ‖w.derivFun x‖ ^ 2 := by rw [heq_d]
    _ ≤ C₁ * (C₂ * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_d hC₁pos.le
    _ = (C₁ * C₂) * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 := by ring

/-- Weighted `L²(0, 1)` control of `w ∈ H₀²(-1, 1; ℂ)` with weight `x ^ max 0 (α - 4)` by
`‖x^{α/2} w''‖_{L²(0, 1)}` for any `α ∈ (0, 5)`. -/
theorem l2_norm_le_rpow_secondDeriv_of_beamH2Zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 5) :
    ∃ C > 0, ∀ w : BeamH2Zero,
      ∫ x in Ioo (0 : ℝ) 1, x ^ max 0 (α - 4) * ‖w.toFun x‖ ^ 2 ≤
        C * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 := by
  set β₂ : ℝ := max 0 (α - 2)
  set β₁ : ℝ := max 0 (α - 4)
  have hpair : IsHardyExponentPair α β₁ β₂ := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 4)),
      lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 2)),
      fun _ ↦ le_max_right 0 (α - 2),
      fun h ↦ by dsimp [β₂]; rw [h]; norm_num,
      fun _ _ ↦ lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 2)),
      fun h ↦ by
        rcases max_cases (0 : ℝ) (α - 2) with ⟨h0, _⟩ | ⟨h0, _⟩
        · have hlt : (1 : ℝ) < 0 := by rw [← h0]; exact h
          linarith
        · dsimp [β₁]; linarith [le_max_right (0 : ℝ) (α - 4)],
      fun h ↦ by
        rcases max_cases (0 : ℝ) (α - 2) with ⟨h0, _⟩ | ⟨h0, _⟩
        · have h01 : (0 : ℝ) = 1 := h0.symm.trans h
          norm_num at h01
        · have hα3 : α - 2 = 1 := h0.symm.trans h
          dsimp [β₁]; exact max_eq_left (by linarith),
      fun _ _ ↦ lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 4))⟩
  obtain ⟨C, hCpos, hC⟩ := weighted_hardy_beamH2Zero_toFun hα.1.le hpair
  exact ⟨C, hCpos, fun w ↦ (hC w).2⟩

lemma integrableOn_damping_secondDeriv {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) (w : BeamH2Zero) :
    IntegrableOn (fun x : ℝ ↦ a x * ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume := by
  obtain ⟨M_a, _, hM_a⟩ := ha.exists_upper_bound
  have hsq_full : IntegrableOn (fun x : ℝ ↦ ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w.1).aestronglyMeasurable).mp (Lp.memLp w.1)
  have hsq_01 : IntegrableOn (fun x : ℝ ↦ ‖(w.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_full.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioo 0 1)) :=
    (ha.2.2.2.2.2.2.1.aestronglyMeasurable measurableSet_Ico).mono_set Ioo_subset_Ico_self
  refine hsq_01.bdd_mul (c := M_a) ha_meas ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun x hx ↦ ?_))
  rw [Real.norm_of_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩)]
  exact hM_a x ⟨hx.1.le, hx.2⟩

lemma rpow_secondDeriv_le_damping {a : ℝ → ℝ} {α κ c_a : ℝ}
    (ha : DampingAssumption a α κ) (hc_a : 0 < c_a)
    (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x) (w : BeamH2Zero) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 ≤
      c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(w.1 : BeamL2) x‖ ^ 2 := by
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (integrableOn_rpow_secondDeriv w ha.1.le)
    ((integrableOn_damping_secondDeriv ha w).const_mul c_a⁻¹)
    measurableSet_Ioo fun x hx ↦ ?_
  have h1 : x ^ α ≤ c_a⁻¹ * a x := by
    rw [inv_mul_eq_div, le_div_iff₀ hc_a, mul_comm]; exact ha_low x hx
  calc x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 ≤ (c_a⁻¹ * a x) * ‖(w.1 : BeamL2) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = c_a⁻¹ * (a x * ‖(w.1 : BeamL2) x‖ ^ 2) := by ring

private lemma one_le_rpow_mul_inv_on_half_Ioo {β r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (r / 2) r) :
    1 ≤ max ((2 : ℝ) ^ β) 1 * r ^ (-β) * x ^ β := by
  have hx_pos : 0 < x := lt_trans (half_pos hr) hx.1
  by_cases hβ : 0 ≤ β
  · have h1 : (r / 2) ^ β ≤ x ^ β := Real.rpow_le_rpow (half_pos hr).le hx.1.le hβ
    have h2 : (r / 2) ^ β = r ^ β * ((2 : ℝ) ^ β)⁻¹ := by
      rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow (by norm_num)]
    have h3 : r ^ (-β) * r ^ β = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have h4 : (2 : ℝ) ^ β * r ^ (-β) * (r / 2) ^ β = 1 := by
      rw [h2]; calc (2 : ℝ) ^ β * r ^ (-β) * (r ^ β * ((2 : ℝ) ^ β)⁻¹)
          = (r ^ (-β) * r ^ β) * ((2 : ℝ) ^ β * ((2 : ℝ) ^ β)⁻¹) := by ring
        _ = 1 * 1 := by rw [h3, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) β).ne']
        _ = 1 := one_mul 1
    calc (1 : ℝ) = (2 : ℝ) ^ β * r ^ (-β) * (r / 2) ^ β := h4.symm
      _ ≤ (2 : ℝ) ^ β * r ^ (-β) * x ^ β :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg (by norm_num) β)
            (Real.rpow_nonneg hr.le _))
      _ ≤ max ((2 : ℝ) ^ β) 1 * r ^ (-β) * x ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
            (Real.rpow_nonneg hx_pos.le _)
  · push Not at hβ
    have h1 : x ^ (-β) ≤ r ^ (-β) := Real.rpow_le_rpow hx_pos.le hx.2.le (by linarith)
    have h3 : x ^ (-β) * x ^ β = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = x ^ (-β) * x ^ β := h3.symm
      _ ≤ r ^ (-β) * x ^ β := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
      _ = 1 * r ^ (-β) * x ^ β := by ring
      _ ≤ max ((2 : ℝ) ^ β) 1 * r ^ (-β) * x ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))
            (Real.rpow_nonneg hx_pos.le _)

/-- First-derivative subinterval Hardy bound on `(r / 2, r)`:
`∫_{r/2}^r ‖v'(x)‖^2 dx ≤ C * r ^ (-β₀) * ∫_0^1 a(x) ‖v''(x)‖^2 dx`. -/
theorem hardy_derivFun_bound_of_isFirstDerivHardyExponent {a : ℝ → ℝ} {α β₀ κ : ℝ}
    (ha : DampingAssumption a α κ) (hβ₀ : IsFirstDerivHardyExponent α β₀) :
    ∃ C > 0, ∀ (vH : BeamH2Zero) {r : ℝ}, 0 < r → r ≤ 1 →
      ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2 ≤
        C * r ^ (-β₀) * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C₀, hC₀pos, hC₀⟩ := weighted_hardy_beamH2Zero_derivFun ha.1.le hβ₀
  refine ⟨C₀ * max ((2 : ℝ) ^ β₀) 1 * c_a⁻¹, by positivity, fun vH {r} hr hr1 ↦ ?_⟩
  obtain ⟨hL1_β₀, hle_β₀⟩ := hC₀ vH
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo (half_pos hr).le hr1
  have h_sub : ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2 ≤
      max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) *
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₀ * ‖vH.derivFun x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have h1 : ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2 ≤
        ∫ x in Ioo (r / 2) r,
          max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * (x ^ β₀ * ‖vH.derivFun x‖ ^ 2) := by
      refine setIntegral_mono_on
        ((vH.continuousOn_derivFun.mono (Icc_subset_Icc (by linarith [hr]) hr1)).norm.pow 2
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hL1_β₀.mono_set hsub_oo).const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      have hmul := one_le_rpow_mul_inv_on_half_Ioo (β := β₀) hr hx
      calc ‖vH.derivFun x‖ ^ 2 = 1 * ‖vH.derivFun x‖ ^ 2 := (one_mul _).symm
        _ ≤ (max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * x ^ β₀) * ‖vH.derivFun x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * (x ^ β₀ * ‖vH.derivFun x‖ ^ 2) := by ring
    have h2 : ∫ x in Ioo (r / 2) r,
          max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * (x ^ β₀ * ‖vH.derivFun x‖ ^ 2) ≤
        ∫ x in Ioo (0 : ℝ) 1,
          max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * (x ^ β₀ * ‖vH.derivFun x‖ ^ 2) :=
      setIntegral_mono_set (hL1_β₀.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg
            (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg hr.le _))
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))))
        (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
    exact h1.trans h2
  calc ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2
      ≤ max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) * ∫ x in Ioo (0 : ℝ) 1, x ^ β₀ * ‖vH.derivFun x‖ ^ 2 :=
        h_sub
    _ ≤ max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) *
          (C₀ * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_β₀ (by positivity)
    _ ≤ max ((2 : ℝ) ^ β₀) 1 * r ^ (-β₀) *
          (C₀ * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low vH) hC₀pos.le)
          (by positivity)
    _ = (C₀ * max ((2 : ℝ) ^ β₀) 1 * c_a⁻¹) * r ^ (-β₀) *
          ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring

/-- Iterated subinterval Hardy bound on `(r / 2, r)`:
`∫_{r/2}^r ‖v(x)‖^2 dx ≤ C * r ^ (-β₁) * ∫_0^1 a(x) ‖v''(x)‖^2 dx`. -/
theorem hardy_toFun_bound_of_isHardyExponentPair {a : ℝ → ℝ} {α β₁ β₂ κ : ℝ}
    (ha : DampingAssumption a α κ) (hβ : IsHardyExponentPair α β₁ β₂) :
    ∃ C > 0, ∀ (vH : BeamH2Zero) {r : ℝ}, 0 < r → r ≤ 1 →
      ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
        C * r ^ (-β₁) * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C₀, hC₀pos, hC₀⟩ := weighted_hardy_beamH2Zero_toFun ha.1.le hβ
  refine ⟨C₀ * max ((2 : ℝ) ^ β₁) 1 * c_a⁻¹, by positivity, fun vH {r} hr hr1 ↦ ?_⟩
  obtain ⟨hL1_β₁, hle_β₁⟩ := hC₀ vH
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo (half_pos hr).le hr1
  have h_sub : ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
      max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) *
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖vH.toFun x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have h1 : ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
        ∫ x in Ioo (r / 2) r,
          max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * (x ^ β₁ * ‖vH.toFun x‖ ^ 2) := by
      refine setIntegral_mono_on
        ((vH.continuousOn_toFun.mono (Icc_subset_Icc (by linarith [hr]) hr1)).norm.pow 2
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hL1_β₁.mono_set hsub_oo).const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      have hmul := one_le_rpow_mul_inv_on_half_Ioo (β := β₁) hr hx
      calc ‖vH.toFun x‖ ^ 2 = 1 * ‖vH.toFun x‖ ^ 2 := (one_mul _).symm
        _ ≤ (max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * x ^ β₁) * ‖vH.toFun x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * (x ^ β₁ * ‖vH.toFun x‖ ^ 2) := by ring
    have h2 : ∫ x in Ioo (r / 2) r,
          max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * (x ^ β₁ * ‖vH.toFun x‖ ^ 2) ≤
        ∫ x in Ioo (0 : ℝ) 1,
          max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * (x ^ β₁ * ‖vH.toFun x‖ ^ 2) :=
      setIntegral_mono_set (hL1_β₁.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg
            (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg hr.le _))
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))))
        (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
    exact h1.trans h2
  calc ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2
      ≤ max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) * ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖vH.toFun x‖ ^ 2 :=
        h_sub
    _ ≤ max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) *
          (C₀ * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_β₁ (by positivity)
    _ ≤ max ((2 : ℝ) ^ β₁) 1 * r ^ (-β₁) *
          (C₀ * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low vH) hC₀pos.le)
          (by positivity)
    _ = (C₀ * max ((2 : ℝ) ^ β₁) 1 * c_a⁻¹) * r ^ (-β₁) *
          ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring

lemma l2_cauchy_schwarz_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ f x ^ 2) (Ioo a b) volume)
    (hg : IntegrableOn (fun x ↦ g x ^ 2) (Ioo a b) volume)
    (hfg : IntegrableOn (fun x ↦ f x * g x) (Ioo a b) volume) :
    (∫ x in Ioo a b, f x * g x) ^ 2 ≤
      (∫ x in Ioo a b, f x ^ 2) * (∫ x in Ioo a b, g x ^ 2) := by
  have hnonneg : ∀ t : ℝ,
      0 ≤ t ^ 2 * (∫ x in Ioo a b, f x ^ 2) - 2 * t * (∫ x in Ioo a b, f x * g x) +
        (∫ x in Ioo a b, g x ^ 2) := by
    intro t
    have hi : IntegrableOn (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2)
        (Ioo a b) volume :=
      ((hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))).add hg
    have h0 : 0 ≤ ∫ x in Ioo a b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦ by
        nlinarith [sq_nonneg (t * f x - g x)]
    have heq : ∫ x in Ioo a b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) =
        t ^ 2 * (∫ x in Ioo a b, f x ^ 2) - 2 * t * (∫ x in Ioo a b, f x * g x) +
          (∫ x in Ioo a b, g x ^ 2) := by
      rw [MeasureTheory.integral_add
            (f := fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) (g := fun x ↦ g x ^ 2)
            ((hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg,
        MeasureTheory.integral_sub
            (f := fun x ↦ t ^ 2 * f x ^ 2) (g := fun x ↦ 2 * t * (f x * g x))
            (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    linarith
  set A := ∫ x in Ioo a b, f x ^ 2
  set B := ∫ x in Ioo a b, f x * g x
  set C := ∫ x in Ioo a b, g x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · have h1 := hnonneg (B / 1)
    by_cases hB0 : B = 0
    · simp [hB0, hA0]
    · have h2 := hnonneg ((C + 1) / (2 * B))
      rw [hA0] at h2
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB0]
      linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h2 := hnonneg (B / A)
    have hrew : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hrew] at h2
    have h3 : B ^ 2 / A ≤ C := by linarith
    exact ((div_le_iff₀ hA_pos).mp h3).trans_eq (mul_comm C A)

/-- Subinterval integral bound on `(0, ξ)`: for `-1 < β₁ < 1` and `ξ ∈ (0, 1]`,
`‖∫_0^ξ v(s) ds‖ ≤ C * ξ ^ ((1 - β₁) / 2) * √(∫_0^1 a(x) ‖v''(x)‖^2 dx)`. -/
theorem integral_toFun_Ioo_bound_of_isHardyExponentPair {a : ℝ → ℝ} {α β₁ β₂ κ : ℝ}
    (ha : DampingAssumption a α κ) (hβ : IsHardyExponentPair α β₁ β₂) (hβ₁_lt1 : β₁ < 1) :
    ∃ C > 0, ∀ (vH : BeamH2Zero) {ξ : ℝ}, ξ ∈ Ioc (0 : ℝ) 1 →
      ‖∫ x in (0 : ℝ)..ξ, vH.toFun x‖ ≤
        C * ξ ^ ((1 - β₁) / 2) *
          Real.sqrt (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C₀, hC₀pos, hC₀⟩ := weighted_hardy_beamH2Zero_toFun ha.1.le hβ
  have h1β₁ : 0 < 1 - β₁ := by linarith
  refine ⟨Real.sqrt (C₀ * c_a⁻¹ * (1 - β₁)⁻¹), by positivity, fun vH {ξ} hξ ↦ ?_⟩
  obtain ⟨hL1_β₁, hle_β₁⟩ := hC₀ vH
  have h_w_int : IntegrableOn (fun x : ℝ ↦ x ^ β₁ * ‖vH.toFun x‖ ^ 2) (Ioo 0 ξ) volume :=
    hL1_β₁.mono_set (Ioo_subset_Ioo_right hξ.2)
  have h_inv_int : IntegrableOn (fun x : ℝ ↦ x ^ (-β₁)) (Ioo 0 ξ) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hξ.1.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith [hβ.1])
  have h_inv_val : ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β₁) = ξ ^ (1 - β₁) * (1 - β₁)⁻¹ := by
    have hexp : -β₁ + 1 = 1 - β₁ := by ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.1.le,
      integral_rpow (Or.inl (by linarith [hβ.1])), hexp, Real.zero_rpow h1β₁.ne',
      sub_zero, div_eq_mul_inv]
  have h_cs : (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖) ^ 2 ≤
      (∫ x in Ioo (0 : ℝ) ξ, x ^ (-β₁)) * (∫ x in Ioo (0 : ℝ) ξ, x ^ β₁ * ‖vH.toFun x‖ ^ 2) := by
    have hrew : ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ =
        ∫ x in Ioo (0 : ℝ) ξ, (x ^ (-β₁ / 2)) * (x ^ (β₁ / 2) * ‖vH.toFun x‖) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add hx.1, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
    have hf_sq : IntegrableOn (fun x : ℝ ↦ (x ^ (-β₁ / 2)) ^ 2) (Ioo 0 ξ) volume := by
      refine h_inv_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
    have hg_sq : IntegrableOn (fun x : ℝ ↦ (x ^ (β₁ / 2) * ‖vH.toFun x‖) ^ 2) (Ioo 0 ξ) volume := by
      refine h_w_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
    have hfg : IntegrableOn (fun x : ℝ ↦ x ^ (-β₁ / 2) * (x ^ (β₁ / 2) * ‖vH.toFun x‖))
        (Ioo 0 ξ) volume := by
      have hv_int : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖) (Ioo 0 ξ) volume :=
        ((vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by linarith [hξ.1]) hξ.2)).norm.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
      refine hv_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [← mul_assoc, ← Real.rpow_add hx.1, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
    have heq_f : ∫ x in Ioo (0 : ℝ) ξ, (x ^ (-β₁ / 2)) ^ 2 = ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β₁) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
    have heq_g : ∫ x in Ioo (0 : ℝ) ξ, (x ^ (β₁ / 2) * ‖vH.toFun x‖) ^ 2 =
        ∫ x in Ioo (0 : ℝ) ξ, x ^ β₁ * ‖vH.toFun x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
    rw [hrew, ← heq_f, ← heq_g]
    exact l2_cauchy_schwarz_Ioo hf_sq hg_sq hfg
  have h_w_le : ∫ x in Ioo (0 : ℝ) ξ, x ^ β₁ * ‖vH.toFun x‖ ^ 2 ≤
      C₀ * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
    have hsub := setIntegral_mono_set hL1_β₁
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _)))
      (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right hξ.2 hx)
    calc ∫ x in Ioo (0 : ℝ) ξ, x ^ β₁ * ‖vH.toFun x‖ ^ 2
        ≤ ∫ x in Ioo (0 : ℝ) 1, x ^ β₁ * ‖vH.toFun x‖ ^ 2 := hsub
      _ ≤ C₀ * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2 := hle_β₁
      _ ≤ C₀ * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low vH) hC₀pos.le
      _ = C₀ * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by ring
  have h_sq_bound : ‖∫ x in (0 : ℝ)..ξ, vH.toFun x‖ ^ 2 ≤
      (Real.sqrt (C₀ * c_a⁻¹ * (1 - β₁)⁻¹) * ξ ^ ((1 - β₁) / 2) *
        Real.sqrt (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) ^ 2 := by
    have hnorm_le : ‖∫ x in (0 : ℝ)..ξ, vH.toFun x‖ ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.1.le]
      exact intervalIntegral.norm_integral_le_integral_norm hξ.1.le
    have hsq1 : ‖∫ x in (0 : ℝ)..ξ, vH.toFun x‖ ^ 2 ≤ (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h_a_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
    calc ‖∫ x in (0 : ℝ)..ξ, vH.toFun x‖ ^ 2
        ≤ (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖) ^ 2 := hsq1
      _ ≤ (∫ x in Ioo (0 : ℝ) ξ, x ^ (-β₁)) * (∫ x in Ioo (0 : ℝ) ξ, x ^ β₁ * ‖vH.toFun x‖ ^ 2) :=
          h_cs
      _ ≤ (ξ ^ (1 - β₁) * (1 - β₁)⁻¹) *
            (C₀ * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
          rw [h_inv_val]
          exact mul_le_mul_of_nonneg_left h_w_le
            (mul_nonneg (Real.rpow_nonneg hξ.1.le _) (by positivity))
      _ = (C₀ * c_a⁻¹ * (1 - β₁)⁻¹) * (ξ ^ ((1 - β₁) / 2)) ^ 2 *
            ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
          rw [← Real.rpow_natCast (ξ ^ ((1 - β₁) / 2)) 2, ← Real.rpow_mul hξ.1.le]
          have hexp : (1 - β₁) / 2 * (2 : ℕ) = 1 - β₁ := by norm_num
          rw [hexp]; ring
      _ = (Real.sqrt (C₀ * c_a⁻¹ * (1 - β₁)⁻¹) * ξ ^ ((1 - β₁) / 2) *
            Real.sqrt (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_a_nn]
  have hξ_nn : 0 ≤ ξ := hξ.1.le
  nlinarith [norm_nonneg (∫ x in (0 : ℝ)..ξ, vH.toFun x),
    show 0 ≤ Real.sqrt (C₀ * c_a⁻¹ * (1 - β₁)⁻¹) * ξ ^ ((1 - β₁) / 2) *
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) by positivity]

end BeamH2Hardy

end Papers.arxiv_2111_06431

end
