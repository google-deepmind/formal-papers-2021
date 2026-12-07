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

public import Papers.arxiv_2104_00135.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Piecewise-Smooth Phase Integrals and Position-Domain Section Speed Profiles

This module formalizes the piecewise-smooth single-phase distance, elapsed-time, and tractive-cost
integral identities on `RealisticTrajectory` (allowing arbitrary finite interior control-switching
sets `switchingPoints`), together with the position-domain forward and backward acceleration maps
$x_a(v)$, their inverse speed profiles $x_a^{-1}(x)$, and the concrete multi-phase level-track
trajectory construction from `arXiv:2104.00135v4` under standard Lean axioms.

## Main declarations

* Piecewise-smooth phase-integral and integrability theorems on `RealisticTrajectory`:
  `Papers.arxiv_2104_00135.control_eq_resistance_of_speedhold`,
  `Papers.arxiv_2104_00135.elapsed_sub_of_speedhold`,
  `Papers.arxiv_2104_00135.tractiveCost_of_speedhold`,
  `Papers.arxiv_2104_00135.dist_eq_integral_of_maxAccel`,
  `Papers.arxiv_2104_00135.elapsed_sub_eq_integral_of_maxAccel`,
  `Papers.arxiv_2104_00135.tractiveCost_eq_integral_of_maxAccel`,
  `Papers.arxiv_2104_00135.dist_eq_integral_of_coast`,
  `Papers.arxiv_2104_00135.elapsed_sub_eq_integral_of_coast`,
  `Papers.arxiv_2104_00135.tractiveCost_eq_zero_of_coast`,
  `Papers.arxiv_2104_00135.dist_eq_integral_of_maxBrake`,
  `Papers.arxiv_2104_00135.elapsed_sub_eq_integral_of_maxBrake`,
  `Papers.arxiv_2104_00135.tractiveCost_eq_zero_of_maxBrake`.
* Position-domain speed profiles and concrete section `RealisticTrajectory`:
  `Papers.arxiv_2104_00135.forwardAccelPos`, `Papers.arxiv_2104_00135.backwardAccelPos`,
  `Papers.arxiv_2104_00135.forwardAccelSpeed`, `Papers.arxiv_2104_00135.backwardAccelSpeed`,
  `Papers.arxiv_2104_00135.sectionAccelSpeedProfile`,
  `Papers.arxiv_2104_00135.sectionAccelControl`,
  `Papers.arxiv_2104_00135.sectionAccelTrajectory`,
  `Papers.arxiv_2104_00135.sectionAccelTrajectory_elapsed_sub`,
  `Papers.arxiv_2104_00135.sectionAccelTrajectory_tractiveCost`,
  `Papers.arxiv_2104_00135.class385Train_sectionAccelTrajectory_witness`.

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`):
  * §1.3–§1.4 (lines 164–240), Eqs. (1)–(8):
    `control_eq_resistance_of_speedhold`, `elapsed_sub_of_speedhold`, `tractiveCost_of_speedhold`,
    `dist_eq_integral_of_maxAccel`, `elapsed_sub_eq_integral_of_maxAccel`,
    `tractiveCost_eq_integral_of_maxAccel`, `dist_eq_integral_of_coast`,
    `elapsed_sub_eq_integral_of_coast`, `tractiveCost_eq_zero_of_coast`,
    `dist_eq_integral_of_maxBrake`, `elapsed_sub_eq_integral_of_maxBrake`,
    `tractiveCost_eq_zero_of_maxBrake`.
  * §11.1 (lines 1124–1147), Eq. (42):
    `forwardAccelPos`, `backwardAccelPos`, `bijOn_forwardAccelPos`, `bijOn_backwardAccelPos`,
    `forwardAccelSpeed`, `backwardAccelSpeed`, `sectionAccelSpeedProfile`, `sectionAccelControl`,
    `sectionAccelTrajectory`, `sectionAccelTrajectory_elapsed_sub`,
    `sectionAccelTrajectory_tractiveCost`, `class385Train_sectionAccelTrajectory_witness`.

## Formalization Notes

None.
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

/-! ### Piecewise-Smooth Single-Phase Integral Identities on `RealisticTrajectory` -/

private lemma eq_sub_of_hasDerivAt_zero_off_finset (S : Finset ℝ) {Φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn Φ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt Φ 0 x) : Φ b - Φ a = 0 := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · ring
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hlt hcont
        fun x hx ↦ hderiv x ⟨hx, by simp⟩
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hlt).ne'
  | insert p s _ ih =>
    by_cases hp : p ∈ Set.Ioo a b
    · have h1 := ih hp.1.le (hcont.mono (Set.Icc_subset_Icc_right hp.2.le)) fun x hx ↦
        hderiv x ⟨⟨hx.1.1, hx.1.2.trans hp.2⟩, by simp [hx.1.2.ne, hx.2]⟩
      have h2 := ih hp.2.le (hcont.mono (Set.Icc_subset_Icc_left hp.1.le)) fun x hx ↦
        hderiv x ⟨⟨hp.1.trans hx.1.1, hx.1.2⟩, by simp [hx.1.1.ne', hx.2]⟩
      linarith
    · exact ih hab hcont fun x hx ↦ hderiv x
        ⟨hx.1, by simp [show x ≠ p from fun h ↦ hp (h ▸ hx.1), hx.2]⟩

private lemma ae_notMem_finset (S : Finset ℝ) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∉ (S : Set ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s _ ih =>
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume p, ih] with x hxp hxs
    simp [hxp, hxs]

private lemma ae_eq_on_Ioc_of_Ioo_off_finset {α : Type*} (S : Finset ℝ) {a b : ℝ}
    {f₁ f₂ : ℝ → α} (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), f₁ x = f₂ x) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → f₁ x = f₂ x := by
  rw [Set.uIoc_of_le hab]
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume b, ae_notMem_finset S]
    with x hxb hxS hx_mem
  exact h x ⟨⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩, hxS⟩

private lemma intervalIntegrable_of_ae_Ioo_off_finset (S : Finset ℝ) {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), g x = f x) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  intervalIntegrable_iff.mpr (hg.def'.congr_fun_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_eq_on_Ioc_of_Ioo_off_finset S hab hfg)))

private lemma clamped_primitive_props {p q : ℝ} (hpq : p ≤ q) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc p q)) :
    let F : ℝ → ℝ := fun z ↦ ∫ w in p..z, φ (max p (min q w))
    (∀ z, HasDerivAt F (φ (max p (min q z))) z) ∧ Continuous F ∧
      (∀ z₀ z₁, IntervalIntegrable (fun w ↦ φ (max p (min q w))) MeasureTheory.volume z₀ z₁) ∧
      ∀ {z}, z ∈ Set.Icc p q → F z = ∫ w in p..z, φ w := by
  let clamp : ℝ → ℝ := fun w ↦ max p (min q w)
  have hclamp_mem : ∀ w, clamp w ∈ Set.Icc p q :=
    fun w ↦ ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩
  have hclamp_id : ∀ {w}, w ∈ Set.Icc p q → clamp w = w := fun hw ↦ by
    simp only [clamp, min_eq_right hw.2, max_eq_right hw.1]
  have hcont : Continuous (fun w ↦ φ (clamp w)) :=
    hφ.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hF_deriv : ∀ z, HasDerivAt (fun z ↦ ∫ w in p..z, φ (clamp w)) (φ (clamp z)) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) p z)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds z)) hcont.continuousAt
  refine ⟨hF_deriv, continuous_iff_continuousAt.mpr fun z ↦ (hF_deriv z).continuousAt,
    fun z₀ z₁ ↦ hcont.intervalIntegrable z₀ z₁, fun hz ↦ ?_⟩
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le hz.1] at hw
  exact congrArg φ (hclamp_id ⟨hw.1, hw.2.trans hz.2⟩)

private lemma integral_comp_speed_eq_off_finset (S : Finset ℝ) {a b vMin vMax : ℝ}
    {speed speed' f H : ℝ → ℝ} (hab : a ≤ b) (hvMinMax : vMin ≤ vMax)
    (hspeed_cont : ContinuousOn speed (Set.Icc a b))
    (hspeed_mem : ∀ x ∈ Set.Icc a b, speed x ∈ Set.Icc vMin vMax)
    (hf_cont : ContinuousOn f (Set.Icc vMin vMax))
    (hspeed_deriv : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt speed (speed' x) x)
    (hH_cont : ContinuousOn H (Set.Icc a b))
    (hH_deriv : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt H (f (speed x) * speed' x) x) :
    H b - H a = ∫ v in speed a..speed b, f v := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  obtain ⟨hF_deriv, hF_cont, hF_int, _⟩ := clamped_primitive_props hvMinMax hf_cont
  let clamp : ℝ → ℝ := fun w ↦ max vMin (min vMax w)
  let F : ℝ → ℝ := fun v ↦ ∫ w in vMin..v, f (clamp w)
  have hclamp_id : ∀ {w}, w ∈ Set.Icc vMin vMax → clamp w = w := fun hw ↦ by
    simp only [clamp, min_eq_right hw.2, max_eq_right hw.1]
  let Φ : ℝ → ℝ := fun x ↦ F (speed x) - H x
  have hΦ_deriv : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), HasDerivAt Φ 0 x := fun x hx ↦ by
    have hx_mem := hspeed_mem x (Set.Ioo_subset_Icc_self hx.1)
    have hc : HasDerivAt (fun y ↦ F (speed y)) (f (speed x) * speed' x) x := by
      have h1 := (hF_deriv (speed x)).comp x (hspeed_deriv x hx)
      rwa [show f (clamp (speed x)) = f (speed x) from congrArg f (hclamp_id hx_mem)] at h1
    have hd := hc.fun_sub (hH_deriv x hx); rwa [sub_self] at hd
  have hzero := eq_sub_of_hasDerivAt_zero_off_finset S hab
    ((hF_cont.comp_continuousOn hspeed_cont).sub hH_cont) hΦ_deriv
  have hFH : H b - H a = F (speed b) - F (speed a) := by
    change (F (speed b) - H b) - (F (speed a) - H a) = 0 at hzero; linarith
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hF_int vMin (speed a)) (hF_int (speed a) (speed b))
  have hFdiff : F (speed b) - F (speed a) = ∫ w in speed a..speed b, f (clamp w) := by
    change F (speed a) + (∫ w in speed a..speed b, f (clamp w)) = F (speed b) at hadj; linarith
  rw [hFH, hFdiff]
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  have ha_mem := hspeed_mem a ⟨le_rfl, hab⟩
  have hb_mem := hspeed_mem b ⟨hab, le_rfl⟩
  rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg f (hclamp_id ⟨ha_mem.1.trans h1, h2.trans hb_mem.2⟩)
  · exact congrArg f (hclamp_id ⟨hb_mem.1.trans h1, h2.trans ha_mem.2⟩)

/-- Along a level-track speedhold phase where $v(x) = V > 0$ is constant on $(a, b)$, the equations
of motion force the applied control to equal $r(V)$ at every non-switching point of $(a, b)$. -/
theorem control_eq_resistance_of_speedhold {M : TrainPerformance} {x₀ x₁ a b V : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hbx₁ : b ≤ x₁)
    (hV : 0 < V) (hspeed : ∀ x ∈ Set.Ioo a b, T.speed x = V) :
    ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), T.control x = M.resistance V := by
  intro x hx
  have hx_outer : x ∈ Set.Ioo x₀ x₁ \ (T.switchingPoints : Set ℝ) :=
    ⟨⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩, hx.2⟩
  have heq : T.speed =ᶠ[nhds x] fun _ ↦ V := by
    filter_upwards [Ioo_mem_nhds hx.1.1 hx.1.2] with y hy; exact hspeed y hy
  have hzero : (T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x = 0 :=
    (T.hasDerivAt_speed x hx_outer).unique ((hasDerivAt_const x V).congr_of_eventuallyEq heq)
  rw [hspeed x hx.1, Pi.zero_apply, add_zero, div_eq_zero_iff] at hzero
  linarith [hzero.resolve_right hV.ne']

/-- Elapsed time $t(b) - t(a) = (b - a) / V$ across a speedhold phase at constant speed $V > 0$.
-/
theorem elapsed_sub_of_speedhold {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b V : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hV : 0 < V) (hspeed : ∀ x ∈ Set.Ioo a b, T.speed x = V) :
    T.elapsed b - T.elapsed a = (b - a) / V := by
  have hsub : Set.Icc a b ⊆ Set.Icc x₀ x₁ := Set.Icc_subset_Icc hx₀a hbx₁
  let Φ : ℝ → ℝ := fun x ↦ T.elapsed x - x / V
  have hΦ_deriv : ∀ x ∈ Set.Ioo a b \ (∅ : Finset ℝ), HasDerivAt Φ 0 x := fun x hx ↦ by
    have ht := T.hasDerivAt_elapsed x ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
    rw [hspeed x hx.1] at ht
    have hx_lin : HasDerivAt (fun y : ℝ ↦ y / V) (1 / V) x := by
      simpa [one_div] using (hasDerivAt_id x).div_const V
    have hd := ht.fun_sub hx_lin; rwa [sub_self] at hd
  have hzero := eq_sub_of_hasDerivAt_zero_off_finset ∅ hab
    ((T.continuousOn_elapsed.mono hsub).sub
      (continuousOn_id.div continuousOn_const fun _ _ ↦ hV.ne')) hΦ_deriv
  change (T.elapsed b - b / V) - (T.elapsed a - a / V) = 0 at hzero; linarith [sub_div b a V]

/-- Tractive energy cost $J = r(V) (b - a)$ across a level-track speedhold phase at constant speed
$V > 0$. -/
theorem tractiveCost_of_speedhold {M : TrainPerformance} {x₀ x₁ a b V : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hV : 0 < V) (hspeed : ∀ x ∈ Set.Ioo a b, T.speed x = V) :
    tractiveCost T.control a b = M.resistance V * (b - a) := by
  rw [tractiveCost_eq_integral_max]
  have hctrl := control_eq_resistance_of_speedhold T hx₀a hbx₁ hV hspeed
  have hae := ae_eq_on_Ioc_of_Ioo_off_finset T.switchingPoints
    (f₁ := fun x ↦ max (T.control x) 0) (f₂ := fun _ ↦ M.resistance V) hab fun x hx ↦ by
      rw [hctrl x hx, max_eq_left (M.resistance_nonneg hV.le)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

/-- Interval integrability of `max (T.control x) 0` across a level-track speedhold phase. -/
theorem intervalIntegrable_max_control_of_speedhold {M : TrainPerformance} {x₀ x₁ a b V : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hV : 0 < V) (hspeed : ∀ x ∈ Set.Ioo a b, T.speed x = V) :
    IntervalIntegrable (fun x ↦ max (T.control x) 0) MeasureTheory.volume a b := by
  have hctrl := control_eq_resistance_of_speedhold T hx₀a hbx₁ hV hspeed
  exact intervalIntegrable_of_ae_Ioo_off_finset T.switchingPoints hab
    (g := fun _ ↦ M.resistance V) intervalIntegrable_const fun x hx ↦ by
      rw [hctrl x hx, max_eq_left (M.resistance_nonneg hV.le)]

private lemma integral_on_traj {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b vMin vMax : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hvMinMax : vMin ≤ vMax) (hv_mem : ∀ x ∈ Set.Icc a b, T.speed x ∈ Set.Icc vMin vMax)
    {f H : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc vMin vMax))
    (hH_cont : ContinuousOn H (Set.Icc a b))
    (hH_deriv : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), HasDerivAt H
      (f (T.speed x) * ((T.control x - M.resistance (T.speed x) + g x) / T.speed x)) x) :
    H b - H a = ∫ v in T.speed a..T.speed b, f v :=
  integral_comp_speed_eq_off_finset T.switchingPoints hab hvMinMax
    (T.continuousOn_speed.mono (Set.Icc_subset_Icc hx₀a hbx₁)) hv_mem hf_cont
    (fun x hx ↦ T.hasDerivAt_speed x ⟨⟨lt_of_le_of_lt hx₀a hx.1.1,
      lt_of_lt_of_le hx.1.2 hbx₁⟩, hx.2⟩)
    hH_cont hH_deriv

private lemma integral_on_traj_neg {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b vMin vMax : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hvMinMax : vMin ≤ vMax) (hv_mem : ∀ x ∈ Set.Icc a b, T.speed x ∈ Set.Icc vMin vMax)
    {f H : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc vMin vMax))
    (hH_cont : ContinuousOn H (Set.Icc a b))
    (hH_deriv : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), HasDerivAt H
      (-(f (T.speed x) * ((T.control x - M.resistance (T.speed x) + g x) / T.speed x))) x) :
    H b - H a = ∫ v in T.speed b..T.speed a, f v := by
  have hneg := integral_on_traj T hx₀a hab hbx₁ hvMinMax hv_mem hf_cont hH_cont.neg
    fun x hx ↦ by simpa using (hH_deriv x hx).neg
  change -H b - -H a = ∫ v in T.speed a..T.speed b, f v at hneg
  rw [intervalIntegral.integral_symm, ← hneg]; ring

private lemma exists_speed_upper_lt_vSup {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hsup : ∀ x ∈ Set.Icc a b, T.speed x < M.vSup) :
    ∃ vMax : ℝ, 0 ≤ vMax ∧ vMax < M.vSup ∧ ∀ x ∈ Set.Icc a b, T.speed x ∈ Set.Icc 0 vMax := by
  have hsub := Set.Icc_subset_Icc hx₀a hbx₁
  obtain ⟨xMax, hxM, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) (T.continuousOn_speed.mono hsub)
  exact ⟨T.speed xMax, T.speed_nonneg (hsub hxM), hsup xMax hxM,
    fun x hx ↦ ⟨T.speed_nonneg (hsub hx), hmax hx⟩⟩

/-- Distance traversed $b - a = \int_{v(a)}^{v(b)} dx_a(v)$ along a level-track maximum
acceleration phase (including starting from rest $v(a) = 0$). -/
theorem dist_eq_integral_of_maxAccel {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hsup : ∀ x ∈ Set.Icc a b, T.speed x < M.vSup) :
    b - a = ∫ v in T.speed a..T.speed b, accelDistIntegrand M v := by
  obtain ⟨vMax, hvMax0, hvMaxSup, hv_mem⟩ := exists_speed_upper_lt_vSup T hx₀a hab hbx₁ hsup
  refine integral_on_traj T hx₀a hab hbx₁ hvMax0 hv_mem
    ((continuousOn_accelDistIntegrand M).mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hvMaxSup⟩)
    continuousOn_id fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h1 := (T.speed_pos x hx₀).ne'
  have h2 := (M.tractionBound_sub_resistance_pos (T.speed_pos x hx₀).le
    (hsup x (Set.Ioo_subset_Icc_self hx.1))).ne'
  rw [show accelDistIntegrand M (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x) = 1 by
    rw [hu x hx, Pi.zero_apply, add_zero, accelDistIntegrand_def]; field_simp]
  exact hasDerivAt_id x

/-- Elapsed time $t(b) - t(a) = \int_{v(a)}^{v(b)} dt_a(v)$ along a level-track maximum
acceleration phase (including starting from rest $v(a) = 0$). -/
theorem elapsed_sub_eq_integral_of_maxAccel {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hsup : ∀ x ∈ Set.Icc a b, T.speed x < M.vSup) :
    T.elapsed b - T.elapsed a = ∫ v in T.speed a..T.speed b, accelTimeIntegrand M v := by
  obtain ⟨vMax, hvMax0, hvMaxSup, hv_mem⟩ := exists_speed_upper_lt_vSup T hx₀a hab hbx₁ hsup
  refine integral_on_traj T hx₀a hab hbx₁ hvMax0 hv_mem
    ((continuousOn_accelTimeIntegrand M).mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hvMaxSup⟩)
    (T.continuousOn_elapsed.mono (Set.Icc_subset_Icc hx₀a hbx₁)) fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h2 := (M.tractionBound_sub_resistance_pos (T.speed_pos x hx₀).le
    (hsup x (Set.Ioo_subset_Icc_self hx.1))).ne'
  rw [show accelTimeIntegrand M (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x) = 1 / T.speed x by
    rw [hu x hx, Pi.zero_apply, add_zero, accelTimeIntegrand_def]; field_simp]
  exact T.hasDerivAt_elapsed x hx₀

/-- Tractive energy cost $J = \int_{v(a)}^{v(b)} H(v) \, dx_a(v)$ along a level-track maximum
acceleration phase (including starting from rest $v(a) = 0$). -/
theorem tractiveCost_eq_integral_of_maxAccel {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hsup : ∀ x ∈ Set.Icc a b, T.speed x < M.vSup) :
    tractiveCost T.control a b = ∫ v in T.speed a..T.speed b, accelCostIntegrand M v := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp [tractiveCost_def]
  obtain ⟨vMax, hvMax0, hvMaxSup, hv_mem⟩ := exists_speed_upper_lt_vSup T hx₀a hab hbx₁ hsup
  have hsub := Set.Icc_subset_Icc hx₀a hbx₁
  let hRaw : ℝ → ℝ := fun y ↦ M.tractionBound (T.speed y)
  have hhRaw_cont : ContinuousOn hRaw (Set.Icc a b) :=
    M.continuousOn_tractionBound.comp (T.continuousOn_speed.mono hsub)
      fun y hy ↦ T.speed_nonneg (hsub hy)
  obtain ⟨hC_deriv, hC_cont, _, hC_eq⟩ := clamped_primitive_props hab hhRaw_cont
  let C : ℝ → ℝ := fun x ↦ ∫ y in a..x, hRaw (max a (min b y))
  have hmain := integral_on_traj T hx₀a hab hbx₁ hvMax0 hv_mem
    ((continuousOn_accelCostIntegrand M).mono fun v hv ↦ ⟨hv.1, hv.2.trans_lt hvMaxSup⟩)
    hC_cont.continuousOn fun x hx ↦ ?_
  · have hCa : C a = 0 := intervalIntegral.integral_same
    have hCb : C b = tractiveCost T.control a b := by
      change (fun z ↦ ∫ y in a..z, hRaw (max a (min b y))) b = _
      rw [hC_eq ⟨hab, le_rfl⟩, tractiveCost_eq_integral_max]
      exact (intervalIntegral.integral_congr_ae (ae_eq_on_Ioc_of_Ioo_off_finset T.switchingPoints
        (f₁ := fun x ↦ max (T.control x) 0) (f₂ := hRaw) hab fun x hx ↦ by
          rw [hu x hx, max_eq_left (M.tractionBound_pos
            (T.speed_nonneg (hsub (Set.Ioo_subset_Icc_self hx.1)))).le])).symm
    linarith
  · have hx_cc := Set.Ioo_subset_Icc_self hx.1
    have hclamp : max a (min b x) = x := by simp only [min_eq_right hx_cc.2, max_eq_right hx_cc.1]
    have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
    have h1 := (T.speed_pos x hx₀).ne'
    have h2 := (M.tractionBound_sub_resistance_pos (T.speed_pos x hx₀).le (hsup x hx_cc)).ne'
    rw [show accelCostIntegrand M (T.speed x) *
        ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x) =
        hRaw (max a (min b x)) by
      rw [hclamp]
      simp only [hRaw, hu x hx, Pi.zero_apply, add_zero, accelCostIntegrand_def]; field_simp]
    exact hC_deriv x

/-- Interval integrability of `max (T.control x) 0` across a maximum-acceleration phase. -/
theorem intervalIntegrable_max_control_of_maxAccel {M : TrainPerformance} {g : ℝ → ℝ}
    {x₀ x₁ a b : ℝ} (T : RealisticTrajectory M g x₀ x₁)
    (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x)) :
    IntervalIntegrable (fun x ↦ max (T.control x) 0) MeasureTheory.volume a b := by
  have hsub := Set.Icc_subset_Icc hx₀a hbx₁
  have hcont : ContinuousOn (fun y ↦ M.tractionBound (T.speed y)) (Set.Icc a b) :=
    M.continuousOn_tractionBound.comp (T.continuousOn_speed.mono hsub)
      fun y hy ↦ T.speed_nonneg (hsub hy)
  exact intervalIntegrable_of_ae_Ioo_off_finset T.switchingPoints hab
    (hcont.intervalIntegrable_of_Icc hab) fun x hx ↦ by
      rw [hu x hx, max_eq_left (M.tractionBound_pos
        (T.speed_nonneg (hsub (Set.Ioo_subset_Icc_self hx.1)))).le]

private lemma exists_speed_pos_bounds {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < T.speed x) :
    ∃ vMin vMax : ℝ, 0 < vMin ∧ vMin ≤ vMax ∧
      ∀ x ∈ Set.Icc a b, T.speed x ∈ Set.Icc vMin vMax := by
  have hcont := T.continuousOn_speed.mono (Set.Icc_subset_Icc hx₀a hbx₁)
  obtain ⟨xMin, hxMin, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  obtain ⟨xMax, hxMax, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  exact ⟨T.speed xMin, T.speed xMax, hpos xMin hxMin, hmax hxMin, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma tractiveCost_eq_zero_of_nonpos_off_finset (S : Finset ℝ) {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), u x ≤ 0) :
    tractiveCost u a b = 0 := by
  rw [tractiveCost_eq_integral_max]
  have hae := ae_eq_on_Ioc_of_Ioo_off_finset S (f₁ := fun x ↦ max (u x) 0)
    (f₂ := fun _ ↦ (0 : ℝ)) hab fun x hx ↦ max_eq_right (hu x hx)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Interval integrability of `max (u x) 0` on any phase where `u x ≤ 0` off a finite set. -/
theorem intervalIntegrable_max_of_nonpos_off_finset (S : Finset ℝ) {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ x ∈ Set.Ioo a b \ (S : Set ℝ), u x ≤ 0) :
    IntervalIntegrable (fun x ↦ max (u x) 0) MeasureTheory.volume a b :=
  intervalIntegrable_of_ae_Ioo_off_finset S hab (g := fun _ ↦ (0 : ℝ)) intervalIntegrable_const
    fun x hx ↦ (max_eq_right (hu x hx)).symm

/-- Distance traversed $b - a = \int_{v(b)}^{v(a)} |dx_c(v)|$ along a level-track coasting phase
with $u(x) = 0$ off `T.switchingPoints` and positive speed on $[a, b]$. -/
theorem dist_eq_integral_of_coast {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), T.control x = 0)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < T.speed x) :
    b - a = ∫ v in T.speed b..T.speed a, coastDistIntegrand M.toTrainResistance v := by
  obtain ⟨vMin, vMax, hvMin0, hvMinMax, hv_mem⟩ := exists_speed_pos_bounds T hx₀a hab hbx₁ hpos
  refine integral_on_traj_neg (H := id) T hx₀a hab hbx₁ hvMinMax hv_mem
    ((continuousOn_coastDistIntegrand M.toTrainResistance).mono
      fun _ hv ↦ lt_of_lt_of_le hvMin0 hv.1) continuousOn_id fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h1 := (T.speed_pos x hx₀).ne'
  have h2 := (M.resistance_pos (T.speed_pos x hx₀)).ne'
  rw [show -(coastDistIntegrand M.toTrainResistance (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x)) = 1 by
    rw [hu x hx, Pi.zero_apply, add_zero, zero_sub, coastDistIntegrand_def]; field_simp]
  exact hasDerivAt_id x

/-- Elapsed time $t(b) - t(a) = \int_{v(b)}^{v(a)} |dt_c(v)|$ along a level-track coasting phase
with $u(x) = 0$ off `T.switchingPoints` and positive speed on $[a, b]$. -/
theorem elapsed_sub_eq_integral_of_coast {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), T.control x = 0)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < T.speed x) :
    T.elapsed b - T.elapsed a =
      ∫ v in T.speed b..T.speed a, coastTimeIntegrand M.toTrainResistance v := by
  obtain ⟨vMin, vMax, hvMin0, hvMinMax, hv_mem⟩ := exists_speed_pos_bounds T hx₀a hab hbx₁ hpos
  refine integral_on_traj_neg (H := T.elapsed) T hx₀a hab hbx₁ hvMinMax hv_mem
    ((continuousOn_coastTimeIntegrand M.toTrainResistance).mono
      fun _ hv ↦ lt_of_lt_of_le hvMin0 hv.1)
    (T.continuousOn_elapsed.mono (Set.Icc_subset_Icc hx₀a hbx₁)) fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h2 := (M.resistance_pos (T.speed_pos x hx₀)).ne'
  rw [show -(coastTimeIntegrand M.toTrainResistance (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x)) = 1 / T.speed x by
    rw [hu x hx, Pi.zero_apply, add_zero, zero_sub, coastTimeIntegrand_def]; field_simp]
  exact T.hasDerivAt_elapsed x hx₀

/-- Coasting phases with $u(x) = 0$ off `T.switchingPoints` incur zero tractive energy cost. -/
theorem tractiveCost_eq_zero_of_coast {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hab : a ≤ b)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ), T.control x = 0) :
    tractiveCost T.control a b = 0 :=
  tractiveCost_eq_zero_of_nonpos_off_finset T.switchingPoints hab fun x hx ↦ (hu x hx).le

private lemma exists_speed_upper {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁) :
    ∃ vMax : ℝ, 0 ≤ vMax ∧ ∀ x ∈ Set.Icc a b, T.speed x ∈ Set.Icc 0 vMax := by
  have hsub := Set.Icc_subset_Icc hx₀a hbx₁
  obtain ⟨xMax, hxM, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) (T.continuousOn_speed.mono hsub)
  exact ⟨T.speed xMax, T.speed_nonneg (hsub hxM), fun x hx ↦ ⟨T.speed_nonneg (hsub hx), hmax hx⟩⟩

/-- Distance traversed $b - a = \int_{v(b)}^{v(a)} |dx_b(v)|$ along a level-track maximum-braking
phase with $u(x) = -K(v(x))$ off `T.switchingPoints` (including braking to rest $v(b) = 0$). -/
theorem dist_eq_integral_of_maxBrake {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    b - a = ∫ v in T.speed b..T.speed a, brakeDistIntegrand M v := by
  obtain ⟨vMax, hvMax0, hv_mem⟩ := exists_speed_upper T hx₀a hab hbx₁
  refine integral_on_traj_neg (H := id) T hx₀a hab hbx₁ hvMax0 hv_mem
    ((continuousOn_brakeDistIntegrand M).mono Set.Icc_subset_Ici_self)
    continuousOn_id fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h1 := (T.speed_pos x hx₀).ne'
  have h2 := (M.brakingBound_add_resistance_pos (T.speed_pos x hx₀).le).ne'
  rw [show -(brakeDistIntegrand M (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x)) = 1 by
    rw [hu x hx, Pi.zero_apply, add_zero, brakeDistIntegrand_def]; field_simp; ring]
  exact hasDerivAt_id x

/-- Elapsed time $t(b) - t(a) = \int_{v(b)}^{v(a)} |dt_b(v)|$ along a level-track maximum-braking
phase with $u(x) = -K(v(x))$ off `T.switchingPoints` (including braking to rest $v(b) = 0$). -/
theorem elapsed_sub_eq_integral_of_maxBrake {M : TrainPerformance} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M 0 x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    T.elapsed b - T.elapsed a = ∫ v in T.speed b..T.speed a, brakeTimeIntegrand M v := by
  obtain ⟨vMax, hvMax0, hv_mem⟩ := exists_speed_upper T hx₀a hab hbx₁
  refine integral_on_traj_neg (H := T.elapsed) T hx₀a hab hbx₁ hvMax0 hv_mem
    ((continuousOn_brakeTimeIntegrand M).mono Set.Icc_subset_Ici_self)
    (T.continuousOn_elapsed.mono (Set.Icc_subset_Icc hx₀a hbx₁)) fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  have h2 := (M.brakingBound_add_resistance_pos (T.speed_pos x hx₀).le).ne'
  rw [show -(brakeTimeIntegrand M (T.speed x) *
      ((T.control x - M.resistance (T.speed x) + (0 : ℝ → ℝ) x) / T.speed x)) = 1 / T.speed x by
    rw [hu x hx, Pi.zero_apply, add_zero, brakeTimeIntegrand_def]; field_simp; ring]
  exact T.hasDerivAt_elapsed x hx₀

/-- Maximum-braking phases with $u(x) = -K(v(x))$ off `T.switchingPoints` incur zero tractive
energy cost. -/
theorem tractiveCost_eq_zero_of_maxBrake {M : TrainPerformance} {g : ℝ → ℝ} {x₀ x₁ a b : ℝ}
    (T : RealisticTrajectory M g x₀ x₁) (hx₀a : x₀ ≤ a) (hab : a ≤ b) (hbx₁ : b ≤ x₁)
    (hu : ∀ x ∈ Set.Ioo a b \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    tractiveCost T.control a b = 0 := by
  refine tractiveCost_eq_zero_of_nonpos_off_finset T.switchingPoints hab fun x hx ↦ ?_
  have hx₀ : x ∈ Set.Ioo x₀ x₁ := ⟨lt_of_le_of_lt hx₀a hx.1.1, lt_of_lt_of_le hx.1.2 hbx₁⟩
  rw [hu x hx]; linarith [M.brakingBound_pos (T.speed_pos x hx₀).le]

/-! ### Position-Domain Acceleration Maps, Inverse Speed Profiles, and Section Trajectories -/

/-- Forward maximum-acceleration position map $x_a(v) = x_0 + \int_{u_0}^v \frac{w}{H(w) - r(w)} dw$
giving the track coordinate at which a train accelerating from speed $u_0$ at $x_0$ reaches speed
$v$. -/
noncomputable def forwardAccelPos (M : TrainPerformance) (x₀ u₀ v : ℝ) : ℝ :=
  x₀ + ∫ w in u₀..v, accelDistIntegrand M w

/-- Unfolding lemma for `forwardAccelPos`. -/
theorem forwardAccelPos_def (M : TrainPerformance) (x₀ u₀ v : ℝ) :
    forwardAccelPos M x₀ u₀ v = x₀ + ∫ w in u₀..v, accelDistIntegrand M w := by rfl

@[simp, grind =]
theorem forwardAccelPos_self (M : TrainPerformance) (x₀ u₀ : ℝ) :
    forwardAccelPos M x₀ u₀ u₀ = x₀ := by rw [forwardAccelPos_def M]; simp

/-- Backward-anchored maximum-acceleration position map
$x_a(v) = x_1 - \int_v^{u_1} \frac{w}{H(w) - r(w)} dw$ giving the track coordinate at which a train
accelerating up to terminal section speed $u_1$ at $x_1$ passes through speed $v$. -/
noncomputable def backwardAccelPos (M : TrainPerformance) (x₁ u₁ v : ℝ) : ℝ :=
  x₁ - ∫ w in v..u₁, accelDistIntegrand M w

/-- Unfolding lemma for `backwardAccelPos`. -/
theorem backwardAccelPos_def (M : TrainPerformance) (x₁ u₁ v : ℝ) :
    backwardAccelPos M x₁ u₁ v = x₁ - ∫ w in v..u₁, accelDistIntegrand M w := by rfl

@[simp, grind =]
theorem backwardAccelPos_self (M : TrainPerformance) (x₁ u₁ : ℝ) :
    backwardAccelPos M x₁ u₁ u₁ = x₁ := by rw [backwardAccelPos_def M]; simp

/-- Re-anchoring identity expressing `backwardAccelPos M x₁ u₁ v` as a forward acceleration
position map starting from `(backwardAccelPos M x₁ u₁ V, V)` for $V, u_1, v \in [0, V_{\sup})$. -/
theorem backwardAccelPos_eq_forwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {V u₁ v : ℝ}
    (hV : 0 ≤ V) (hV_sup : V < M.vSup) (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hv : 0 ≤ v) (hv_sup : v < M.vSup) :
    backwardAccelPos M x₁ u₁ v = forwardAccelPos M (backwardAccelPos M x₁ u₁ V) V v := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelDistIntegrand M hV hv hV_sup hv_sup)
    (intervalIntegrable_accelDistIntegrand M hv hu₁ hv_sup hu₁_sup)
  rw [forwardAccelPos, backwardAccelPos, backwardAccelPos]; linarith

/-- Derivative `accelDistIntegrand M v` of `forwardAccelPos M x₀ u₀` at any
$v \in (0, V_{\sup})$. -/
theorem hasDerivAt_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ v : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀_sup : u₀ < M.vSup) (hv : 0 < v) (hv_sup : v < M.vSup) :
    HasDerivAt (forwardAccelPos M x₀ u₀) (accelDistIntegrand M v) v := by
  have hcont := (continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self
  have hint := intervalIntegrable_accelDistIntegrand M hu₀ hv.le hu₀_sup hv_sup
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    ⟨Set.Ioo 0 M.vSup, isOpen_Ioo.mem_nhds ⟨hv, hv_sup⟩,
      hcont.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
    (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨hv, hv_sup⟩))
  exact hd.const_add x₀

/-- Within $[u_0, V]$, `forwardAccelPos M x₀ u₀` has derivative `accelDistIntegrand M v` for
$0 \le u_0 \le V < V_{\sup}$. -/
theorem hasDerivWithinAt_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V v : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) (hv : v ∈ Set.Icc u₀ V) :
    HasDerivWithinAt (forwardAccelPos M x₀ u₀) (accelDistIntegrand M v) (Set.Icc u₀ V) v := by
  obtain ⟨hF_deriv, _, _, hF_eq⟩ := clamped_primitive_props hu₀V
    ((continuousOn_accelDistIntegrand M).mono fun _ hw ↦ ⟨hu₀.trans hw.1, hw.2.trans_lt hV_sup⟩)
  dsimp only at hF_eq
  have hclamp : max u₀ (min V v) = v := by simp only [min_eq_right hv.2, max_eq_right hv.1]
  exact (((hF_deriv v).const_add x₀).hasDerivWithinAt.congr_deriv (by rw [hclamp])).congr
    (fun w hw ↦ by rw [forwardAccelPos, hF_eq hw])
    (by rw [forwardAccelPos, hF_eq hv])

/-- Continuity of `forwardAccelPos M x₀ u₀` on $[u_0, V]$ for $0 \le u_0 \le V < V_{\sup}$. -/
theorem continuousOn_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    ContinuousOn (forwardAccelPos M x₀ u₀) (Set.Icc u₀ V) :=
  fun _ hv ↦ (hasDerivWithinAt_forwardAccelPos M x₀ hu₀ hu₀V hV_sup hv).continuousWithinAt

/-- Strict monotonicity of `forwardAccelPos M x₀ u₀` on $[u_0, V]$ for
$0 \le u_0 \le V < V_{\sup}$. -/
theorem strictMonoOn_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    StrictMonoOn (forwardAccelPos M x₀ u₀) (Set.Icc u₀ V) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hv₁0 : 0 ≤ v₁ := hu₀.trans hv₁.1
  have hv₂0 : 0 ≤ v₂ := hv₁0.trans hlt.le
  have hu₀_sup : u₀ < M.vSup := lt_of_le_of_lt hu₀V hV_sup
  have hv₁_sup : v₁ < M.vSup := lt_of_le_of_lt hv₁.2 hV_sup
  have hv₂_sup : v₂ < M.vSup := lt_of_le_of_lt hv₂.2 hV_sup
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_accelDistIntegrand M hu₀ hv₁0 hu₀_sup hv₁_sup)
    (intervalIntegrable_accelDistIntegrand M hv₁0 hv₂0 hv₁_sup hv₂_sup)
  have hpos : 0 < ∫ w in v₁..v₂, accelDistIntegrand M w :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_accelDistIntegrand M hv₁0 hv₂0 hv₁_sup hv₂_sup)
      (fun w hw ↦ div_pos (lt_of_le_of_lt hv₁0 hw.1)
        (M.tractionBound_sub_resistance_pos (lt_of_le_of_lt hv₁0 hw.1).le
          (hw.2.trans hv₂_sup))) hlt
  rw [forwardAccelPos, forwardAccelPos, ← hadj]; linarith

/-- Lower bound $x_0 \le x_a(V)$ on `forwardAccelPos` when $0 \le u_0 \le V < V_{\sup}$. -/
theorem le_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    x₀ ≤ forwardAccelPos M x₀ u₀ V := by
  simpa using (strictMonoOn_forwardAccelPos M x₀ hu₀ hu₀V hV_sup).monotoneOn
    ⟨le_rfl, hu₀V⟩ ⟨hu₀V, le_rfl⟩ hu₀V

/-- For $0 \le u_0 \le V < V_{\sup}$, `forwardAccelPos M x₀ u₀` restricts to a bijection from
$[u_0, V]$ onto $[x_0, x_a(V)]$. -/
theorem bijOn_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    Set.BijOn (forwardAccelPos M x₀ u₀) (Set.Icc u₀ V)
      (Set.Icc x₀ (forwardAccelPos M x₀ u₀ V)) := by
  have hmono := strictMonoOn_forwardAccelPos M x₀ hu₀ hu₀V hV_sup
  have hcont := continuousOn_forwardAccelPos M x₀ hu₀ hu₀V hV_sup
  refine ⟨fun _ hv ↦ ⟨?_, hmono.monotoneOn hv ⟨hu₀V, le_rfl⟩ hv.2⟩, hmono.injOn, fun _ hx ↦ ?_⟩
  · simpa using hmono.monotoneOn ⟨le_rfl, hu₀V⟩ hv hv.1
  · exact intermediate_value_Icc hu₀V hcont (by simpa using hx)

/-- Derivative `accelDistIntegrand M v` of `backwardAccelPos M x₁ u₁` at $v \in (0, V_{\sup})$. -/
theorem hasDerivAt_backwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {u₁ v : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₁_sup : u₁ < M.vSup) (hv : 0 < v) (hv_sup : v < M.vSup) :
    HasDerivAt (backwardAccelPos M x₁ u₁) (accelDistIntegrand M v) v := by
  have hd := hasDerivAt_forwardAccelPos M (backwardAccelPos M x₁ u₁ u₁) hu₁ hu₁_sup hv hv_sup
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hv, hv_sup⟩] with w hw
  exact backwardAccelPos_eq_forwardAccelPos M x₁ hu₁ hu₁_sup hu₁ hu₁_sup hw.1.le hw.2

/-- Continuity of `backwardAccelPos M x₁ u₁` on $[V, u_1]$ for $0 \le V \le u_1 < V_{\sup}$. -/
theorem continuousOn_backwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    ContinuousOn (backwardAccelPos M x₁ u₁) (Set.Icc V u₁) :=
  (continuousOn_forwardAccelPos M (backwardAccelPos M x₁ u₁ V) hV hVu₁ hu₁_sup).congr
    fun _ hv ↦ backwardAccelPos_eq_forwardAccelPos M x₁ hV (lt_of_le_of_lt hVu₁ hu₁_sup)
      (hV.trans hVu₁) hu₁_sup (hV.trans hv.1) (lt_of_le_of_lt hv.2 hu₁_sup)

/-- Strict monotonicity of `backwardAccelPos M x₁ u₁` on $[V, u_1]$ for
$0 \le V \le u_1 < V_{\sup}$. -/
theorem strictMonoOn_backwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    StrictMonoOn (backwardAccelPos M x₁ u₁) (Set.Icc V u₁) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
  rw [backwardAccelPos_eq_forwardAccelPos M x₁ hV hV_sup (hV.trans hVu₁) hu₁_sup
      (hV.trans hv₁.1) (lt_of_le_of_lt hv₁.2 hu₁_sup),
    backwardAccelPos_eq_forwardAccelPos M x₁ hV hV_sup (hV.trans hVu₁) hu₁_sup
      (hV.trans hv₂.1) (lt_of_le_of_lt hv₂.2 hu₁_sup)]
  exact strictMonoOn_forwardAccelPos M _ hV hVu₁ hu₁_sup hv₁ hv₂ hlt

/-- Upper bound $b_j \le x_1$ on `backwardAccelPos` when $0 \le V \le u_1 < V_{\sup}$. -/
theorem backwardAccelPos_le (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    backwardAccelPos M x₁ u₁ V ≤ x₁ := by
  simpa using (strictMonoOn_backwardAccelPos M x₁ hV hVu₁ hu₁_sup).monotoneOn
    ⟨le_rfl, hVu₁⟩ ⟨hVu₁, le_rfl⟩ hVu₁

/-- For $0 \le V \le u_1 < V_{\sup}$, `backwardAccelPos M x₁ u₁` restricts to a bijection from
$[V, u_1]$ onto $[b_j, x_1]$. -/
theorem bijOn_backwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    Set.BijOn (backwardAccelPos M x₁ u₁) (Set.Icc V u₁)
      (Set.Icc (backwardAccelPos M x₁ u₁ V) x₁) := by
  have hmono := strictMonoOn_backwardAccelPos M x₁ hV hVu₁ hu₁_sup
  have hcont := continuousOn_backwardAccelPos M x₁ hV hVu₁ hu₁_sup
  refine ⟨fun _ hv ↦ ⟨hmono.monotoneOn ⟨le_rfl, hVu₁⟩ hv hv.1, ?_⟩, hmono.injOn, fun _ hx ↦ ?_⟩
  · simpa using hmono.monotoneOn hv ⟨hVu₁, le_rfl⟩ hv.2
  · exact intermediate_value_Icc hVu₁ hcont (by simpa using hx)

/-- Globally clamped extension of `forwardAccelPos M x₀ p` whose integrand is clamped to
$[p, q]$. -/
noncomputable def clampedForwardAccelPos (M : TrainPerformance) (x₀ p q v : ℝ) : ℝ :=
  x₀ + ∫ w in p..v, accelDistIntegrand M (max p (min q w))

/-- Unfolding lemma for `clampedForwardAccelPos`. -/
theorem clampedForwardAccelPos_def (M : TrainPerformance) (x₀ p q v : ℝ) :
    clampedForwardAccelPos M x₀ p q v =
      x₀ + ∫ w in p..v, accelDistIntegrand M (max p (min q w)) := by rfl

private lemma clampedAccelPos_props (M : TrainPerformance) (x₀ : ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < M.vSup) :
    let F := clampedForwardAccelPos M x₀ p q
    (∀ v, HasDerivAt F (accelDistIntegrand M (max p (min q v))) v) ∧
      Continuous F ∧ StrictMono F ∧ Function.Surjective F ∧
      ∀ {v}, v ∈ Set.Icc p q → F v = forwardAccelPos M x₀ p v := by
  have hφ_cont : ContinuousOn (accelDistIntegrand M) (Set.Icc p q) :=
    (continuousOn_accelDistIntegrand M).mono fun _ hw ↦ ⟨hp.le.trans hw.1, hw.2.trans_lt hq⟩
  obtain ⟨hprim_deriv, hprim_cont, hprim_int, hprim_eq⟩ := clamped_primitive_props hpq hφ_cont
  dsimp only at hprim_eq
  let F := clampedForwardAccelPos M x₀ p q
  have hF_deriv : ∀ v, HasDerivAt F (accelDistIntegrand M (max p (min q v))) v :=
    fun v ↦ (hprim_deriv v).const_add x₀
  have hF_cont : Continuous F := continuous_const.add hprim_cont
  let c : ℝ := p / (M.tractionBound 0 - M.resistance 0)
  have hH0 : 0 < M.tractionBound 0 - M.resistance 0 :=
    M.tractionBound_sub_resistance_pos le_rfl M.vSup_pos
  have hc_pos : 0 < c := div_pos hp hH0
  have hφ_lo : ∀ w, c ≤ accelDistIntegrand M (max p (min q w)) := fun w ↦ by
    set z := max p (min q w)
    have hz_lo : p ≤ z := le_max_left _ _
    have hz_hi : z ≤ q := max_le hpq (min_le_left _ _)
    have hz0 : 0 ≤ z := hp.le.trans hz_lo
    have hz_sup : z < M.vSup := lt_of_le_of_lt hz_hi hq
    have hHz : 0 < M.tractionBound z - M.resistance z :=
      M.tractionBound_sub_resistance_pos hz0 hz_sup
    have hanti : M.tractionBound z - M.resistance z ≤ M.tractionBound 0 - M.resistance 0 :=
      M.strictAntiOn_netMaxAccel.antitoneOn le_rfl hz0 hz0
    rw [accelDistIntegrand_def]
    exact (div_le_div_of_nonneg_left hp.le hHz hanti).trans
      (div_le_div_of_nonneg_right hz_lo hHz.le)
  have hF_mono : StrictMono F := strictMono_of_deriv_pos fun v ↦ by
    rw [(hF_deriv v).deriv]; exact hc_pos.trans_le (hφ_lo v)
  have hF_surj : Function.Surjective F := fun x ↦ by
    let v_mid : ℝ := p + (x - x₀) / c
    let v_lo : ℝ := min p v_mid
    let v_hi : ℝ := max p v_mid
    have hlo_p : v_lo ≤ p := min_le_left _ _
    have hp_hi : p ≤ v_hi := le_max_left _ _
    have hF_lo : F v_lo ≤ x := by
      have hint_ge : (p - v_lo) * c ≤ ∫ w in v_lo..p, accelDistIntegrand M (max p (min q w)) := by
        calc (p - v_lo) * c = ∫ _ in v_lo..p, c := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ w in v_lo..p, accelDistIntegrand M (max p (min q w)) :=
              intervalIntegral.integral_mono_on hlo_p intervalIntegrable_const
                (hprim_int v_lo p) fun w _ ↦ hφ_lo w
      have hsymm : (∫ w in p..v_lo, accelDistIntegrand M (max p (min q w))) =
          -(∫ w in v_lo..p, accelDistIntegrand M (max p (min q w))) :=
        intervalIntegral.integral_symm v_lo p
      have hvm : (v_lo - p) * c ≤ x - x₀ := by
        calc (v_lo - p) * c ≤ (v_mid - p) * c :=
              mul_le_mul_of_nonneg_right (sub_le_sub_right (min_le_right p v_mid) p) hc_pos.le
          _ = x - x₀ := by dsimp [v_mid]; field_simp [hc_pos.ne']; ring
      change x₀ + ∫ w in p..v_lo, accelDistIntegrand M (max p (min q w)) ≤ x
      rw [hsymm]; linarith
    have hF_hi : x ≤ F v_hi := by
      have hint_ge : (v_hi - p) * c ≤ ∫ w in p..v_hi, accelDistIntegrand M (max p (min q w)) := by
        calc (v_hi - p) * c = ∫ _ in p..v_hi, c := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ w in p..v_hi, accelDistIntegrand M (max p (min q w)) :=
              intervalIntegral.integral_mono_on hp_hi intervalIntegrable_const
                (hprim_int p v_hi) fun w _ ↦ hφ_lo w
      have hvm : x - x₀ ≤ (v_hi - p) * c := by
        calc x - x₀ = (v_mid - p) * c := by dsimp [v_mid]; field_simp [hc_pos.ne']; ring
          _ ≤ (v_hi - p) * c :=
              mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_right p v_mid) p) hc_pos.le
      change x ≤ x₀ + ∫ w in p..v_hi, accelDistIntegrand M (max p (min q w))
      linarith
    obtain ⟨v, _, hv_eq⟩ := intermediate_value_Icc (hlo_p.trans hp_hi) hF_cont.continuousOn
      ⟨hF_lo, hF_hi⟩
    exact ⟨v, hv_eq⟩
  refine ⟨hF_deriv, hF_cont, hF_mono, hF_surj, fun {v} hv ↦ ?_⟩
  change x₀ + _ = forwardAccelPos M x₀ p v
  rw [hprim_eq hv, forwardAccelPos]

/-- Strict monotonicity of `clampedForwardAccelPos M x₀ p q` for $0 < p \le q < V_{\sup}$. -/
theorem strictMono_clampedForwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < M.vSup) :
    StrictMono (clampedForwardAccelPos M x₀ p q) :=
  (clampedAccelPos_props M x₀ hp hpq hq).2.2.1

/-- Surjectivity of `clampedForwardAccelPos M x₀ p q` onto $\mathbb{R}$ for
$0 < p \le q < V_{\sup}$. -/
theorem surjective_clampedForwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < M.vSup) :
    Function.Surjective (clampedForwardAccelPos M x₀ p q) :=
  (clampedAccelPos_props M x₀ hp hpq hq).2.2.2.1

/-- Global order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ induced by `clampedForwardAccelPos`
for $0 < p \le q < V_{\sup}$. -/
noncomputable def forwardAccelOrderIso (M : TrainPerformance) (x₀ p q : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < M.vSup) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (clampedForwardAccelPos M x₀ p q)
    (strictMono_clampedForwardAccelPos M x₀ hp hpq hq)
    (surjective_clampedForwardAccelPos M x₀ hp hpq hq)

@[simp, grind =]
theorem forwardAccelOrderIso_apply (M : TrainPerformance) (x₀ p q : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < M.vSup) (v : ℝ) :
    forwardAccelOrderIso M x₀ p q hp hpq hq v = clampedForwardAccelPos M x₀ p q v := by rfl

/-- Inverse speed profile $x_a^{-1}(x)$ along a forward maximum-acceleration phase starting from
speed $u_0 > 0$ at $x_0$ up to driving speed $V < V_{\sup}$. -/
noncomputable def forwardAccelSpeed (M : TrainPerformance) (x₀ u₀ V x : ℝ) : ℝ :=
  if h : 0 < u₀ ∧ u₀ ≤ V ∧ V < M.vSup then
    (forwardAccelOrderIso M x₀ u₀ V h.1 h.2.1 h.2.2).symm x
  else u₀

/-- Unfolding lemma for `forwardAccelSpeed`. -/
theorem forwardAccelSpeed_def (M : TrainPerformance) (x₀ u₀ V x : ℝ) :
    forwardAccelSpeed M x₀ u₀ V x =
      if h : 0 < u₀ ∧ u₀ ≤ V ∧ V < M.vSup then
        (forwardAccelOrderIso M x₀ u₀ V h.1 h.2.1 h.2.2).symm x
      else u₀ := by rfl

private lemma forwardAccelSpeed_eq_symm (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    forwardAccelSpeed M x₀ u₀ V = ⇑(forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup).symm := by
  ext x; simp [forwardAccelSpeed, hu₀, hu₀V, hV_sup]

/-- Global continuity of `forwardAccelSpeed M x₀ u₀ V` when $0 < u_0 \le V < V_{\sup}$. -/
theorem continuous_forwardAccelSpeed (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    Continuous (forwardAccelSpeed M x₀ u₀ V) := by
  rw [forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup]
  exact (forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup).symm.continuous

/-- Global strict monotonicity of `forwardAccelSpeed M x₀ u₀ V` when $0 < u_0 \le V < V_{\sup}$. -/
theorem strictMono_forwardAccelSpeed (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    StrictMono (forwardAccelSpeed M x₀ u₀ V) := by
  rw [forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup]
  exact (forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup).symm.strictMono

/-- Left-inverse identity `forwardAccelSpeed M x₀ u₀ V (forwardAccelPos M x₀ u₀ v) = v` on
$[u_0, V]$. -/
theorem forwardAccelSpeed_forwardAccelPos (M : TrainPerformance) (x₀ : ℝ) {u₀ V v : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) (hv : v ∈ Set.Icc u₀ V) :
    forwardAccelSpeed M x₀ u₀ V (forwardAccelPos M x₀ u₀ v) = v := by
  rw [forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup,
    ← (clampedAccelPos_props M x₀ hu₀ hu₀V hV_sup).2.2.2.2 hv]
  exact (forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup).symm_apply_apply v

@[simp, grind =]
theorem forwardAccelSpeed_initial (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    forwardAccelSpeed M x₀ u₀ V x₀ = u₀ := by
  simpa using forwardAccelSpeed_forwardAccelPos M x₀ hu₀ hu₀V hV_sup ⟨le_rfl, hu₀V⟩

/-- At the end of the forward acceleration phase `a = forwardAccelPos M x₀ u₀ V`, the speed profile
reaches $V$. -/
theorem forwardAccelSpeed_terminal (M : TrainPerformance) (x₀ : ℝ) {u₀ V : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup) :
    forwardAccelSpeed M x₀ u₀ V (forwardAccelPos M x₀ u₀ V) = V :=
  forwardAccelSpeed_forwardAccelPos M x₀ hu₀ hu₀V hV_sup ⟨hu₀V, le_rfl⟩

/-- Range enclosure `forwardAccelSpeed M x₀ u₀ V x ∈ [u₀, V]` for $x \in [x_0, x_a(V)]$. -/
theorem forwardAccelSpeed_mem_Icc (M : TrainPerformance) (x₀ : ℝ) {u₀ V x : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup)
    (hx : x ∈ Set.Icc x₀ (forwardAccelPos M x₀ u₀ V)) :
    forwardAccelSpeed M x₀ u₀ V x ∈ Set.Icc u₀ V := by
  have hmono := (strictMono_forwardAccelSpeed M x₀ hu₀ hu₀V hV_sup).monotone
  refine ⟨?_, ?_⟩
  · simpa [forwardAccelSpeed_initial M x₀ hu₀ hu₀V hV_sup] using hmono hx.1
  · simpa [forwardAccelSpeed_terminal M x₀ hu₀ hu₀V hV_sup] using hmono hx.2

/-- Right-inverse identity `forwardAccelPos M x₀ u₀ (forwardAccelSpeed M x₀ u₀ V x) = x` on
$[x_0, x_a(V)]$. -/
theorem forwardAccelPos_forwardAccelSpeed (M : TrainPerformance) (x₀ : ℝ) {u₀ V x : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup)
    (hx : x ∈ Set.Icc x₀ (forwardAccelPos M x₀ u₀ V)) :
    forwardAccelPos M x₀ u₀ (forwardAccelSpeed M x₀ u₀ V x) = x := by
  have hv_mem := forwardAccelSpeed_mem_Icc M x₀ hu₀ hu₀V hV_sup hx
  rw [← (clampedAccelPos_props M x₀ hu₀ hu₀V hV_sup).2.2.2.2 hv_mem,
    forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup]
  exact (forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup).apply_symm_apply x

/-- Exact differential equation $v'(x) = (H(v(x)) - r(v(x))) / v(x)$ satisfied by
`forwardAccelSpeed M x₀ u₀ V` at every $x \in [x_0, x_a(V)]$. -/
theorem hasDerivAt_forwardAccelSpeed (M : TrainPerformance) (x₀ : ℝ) {u₀ V x : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup)
    (hx : x ∈ Set.Icc x₀ (forwardAccelPos M x₀ u₀ V)) :
    HasDerivAt (forwardAccelSpeed M x₀ u₀ V)
      ((M.tractionBound (forwardAccelSpeed M x₀ u₀ V x) -
          M.resistance (forwardAccelSpeed M x₀ u₀ V x)) /
        forwardAccelSpeed M x₀ u₀ V x) x := by
  let e := forwardAccelOrderIso M x₀ u₀ V hu₀ hu₀V hV_sup
  have hprops := clampedAccelPos_props M x₀ hu₀ hu₀V hV_sup
  have hv_mem := forwardAccelSpeed_mem_Icc M x₀ hu₀ hu₀V hV_sup hx
  have hsymm_eq : e.symm x = forwardAccelSpeed M x₀ u₀ V x := by
    rw [forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup]
  have hclamp : max u₀ (min V (e.symm x)) = forwardAccelSpeed M x₀ u₀ V x := by
    rw [hsymm_eq, min_eq_right hv_mem.2, max_eq_right hv_mem.1]
  have hv_pos : 0 < forwardAccelSpeed M x₀ u₀ V x := lt_of_lt_of_le hu₀ hv_mem.1
  have hv_sup : forwardAccelSpeed M x₀ u₀ V x < M.vSup := lt_of_le_of_lt hv_mem.2 hV_sup
  have hH_pos : 0 < M.tractionBound (forwardAccelSpeed M x₀ u₀ V x) -
      M.resistance (forwardAccelSpeed M x₀ u₀ V x) :=
    M.tractionBound_sub_resistance_pos hv_pos.le hv_sup
  have hf_deriv : HasDerivAt (clampedForwardAccelPos M x₀ u₀ V)
      (accelDistIntegrand M (forwardAccelSpeed M x₀ u₀ V x)) (e.symm x) := by
    simpa [hclamp] using hprops.1 (e.symm x)
  have hf_ne : accelDistIntegrand M (forwardAccelSpeed M x₀ u₀ V x) ≠ 0 :=
    (div_pos hv_pos hH_pos).ne'
  have hinv := HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt) hf_deriv hf_ne
    (Filter.Eventually.of_forall fun y ↦ e.apply_symm_apply y)
  rw [forwardAccelSpeed_eq_symm M x₀ hu₀ hu₀V hV_sup]
  refine hinv.congr_deriv ?_
  change _ =
    ((M.tractionBound (e.symm x) - M.resistance (e.symm x)) / e.symm x)
  rw [accelDistIntegrand_def, inv_div, hsymm_eq]

/-- Inverse speed profile $x_a^{-1}(x)$ along a backward-anchored maximum-acceleration phase from
driving speed $V > 0$ up to terminal speed $u_1 < V_{\sup}$ at $x_1$. -/
noncomputable def backwardAccelSpeed (M : TrainPerformance) (x₁ u₁ V x : ℝ) : ℝ :=
  forwardAccelSpeed M (backwardAccelPos M x₁ u₁ V) V u₁ x

/-- Unfolding lemma for `backwardAccelSpeed`. -/
theorem backwardAccelSpeed_def (M : TrainPerformance) (x₁ u₁ V x : ℝ) :
    backwardAccelSpeed M x₁ u₁ V x = forwardAccelSpeed M (backwardAccelPos M x₁ u₁ V) V u₁ x :=
  by rfl

/-- Global continuity of `backwardAccelSpeed M x₁ u₁ V` when $0 < V \le u_1 < V_{\sup}$. -/
theorem continuous_backwardAccelSpeed (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    Continuous (backwardAccelSpeed M x₁ u₁ V) :=
  continuous_forwardAccelSpeed M (backwardAccelPos M x₁ u₁ V) hV hVu₁ hu₁_sup

/-- Global strict monotonicity of `backwardAccelSpeed M x₁ u₁ V` when $0 < V \le u_1 < V_{\sup}$. -/
theorem strictMono_backwardAccelSpeed (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    StrictMono (backwardAccelSpeed M x₁ u₁ V) :=
  strictMono_forwardAccelSpeed M (backwardAccelPos M x₁ u₁ V) hV hVu₁ hu₁_sup

/-- Left-inverse identity `backwardAccelSpeed M x₁ u₁ V (backwardAccelPos M x₁ u₁ v) = v` on
$[V, u_1]$. -/
theorem backwardAccelSpeed_backwardAccelPos (M : TrainPerformance) (x₁ : ℝ) {V u₁ v : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) (hv : v ∈ Set.Icc V u₁) :
    backwardAccelSpeed M x₁ u₁ V (backwardAccelPos M x₁ u₁ v) = v := by
  rw [backwardAccelSpeed, backwardAccelPos_eq_forwardAccelPos M x₁ hV.le
    (lt_of_le_of_lt hVu₁ hu₁_sup) (hV.le.trans hVu₁) hu₁_sup (hV.le.trans hv.1)
    (lt_of_le_of_lt hv.2 hu₁_sup)]
  exact forwardAccelSpeed_forwardAccelPos M _ hV hVu₁ hu₁_sup hv

/-- At `b = backwardAccelPos M x₁ u₁ V`, `backwardAccelSpeed` equals $V$. -/
theorem backwardAccelSpeed_initial (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    backwardAccelSpeed M x₁ u₁ V (backwardAccelPos M x₁ u₁ V) = V :=
  backwardAccelSpeed_backwardAccelPos M x₁ hV hVu₁ hu₁_sup ⟨le_rfl, hVu₁⟩

/-- At the right endpoint $x_1$, `backwardAccelSpeed` equals $u_1$. -/
@[simp, grind =]
theorem backwardAccelSpeed_terminal (M : TrainPerformance) (x₁ : ℝ) {V u₁ : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup) :
    backwardAccelSpeed M x₁ u₁ V x₁ = u₁ := by
  simpa using backwardAccelSpeed_backwardAccelPos M x₁ hV hVu₁ hu₁_sup ⟨hVu₁, le_rfl⟩

private lemma mem_forward_of_mem_backward (M : TrainPerformance) (x₁ : ℝ) {V u₁ x : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hx : x ∈ Set.Icc (backwardAccelPos M x₁ u₁ V) x₁) :
    x ∈ Set.Icc (backwardAccelPos M x₁ u₁ V)
      (forwardAccelPos M (backwardAccelPos M x₁ u₁ V) V u₁) := by
  rwa [← backwardAccelPos_eq_forwardAccelPos M x₁ hV.le (lt_of_le_of_lt hVu₁ hu₁_sup)
    (hV.le.trans hVu₁) hu₁_sup (hV.le.trans hVu₁) hu₁_sup, backwardAccelPos_self]

/-- Range enclosure `backwardAccelSpeed M x₁ u₁ V x ∈ [V, u₁]` for $x \in [b_j, x_1]$. -/
theorem backwardAccelSpeed_mem_Icc (M : TrainPerformance) (x₁ : ℝ) {V u₁ x : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hx : x ∈ Set.Icc (backwardAccelPos M x₁ u₁ V) x₁) :
    backwardAccelSpeed M x₁ u₁ V x ∈ Set.Icc V u₁ :=
  forwardAccelSpeed_mem_Icc M _ hV hVu₁ hu₁_sup
    (mem_forward_of_mem_backward M x₁ hV hVu₁ hu₁_sup hx)

/-- Right-inverse identity `backwardAccelPos M x₁ u₁ (backwardAccelSpeed M x₁ u₁ V x) = x` on
$[b_j, x_1]$. -/
theorem backwardAccelPos_backwardAccelSpeed (M : TrainPerformance) (x₁ : ℝ) {V u₁ x : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hx : x ∈ Set.Icc (backwardAccelPos M x₁ u₁ V) x₁) :
    backwardAccelPos M x₁ u₁ (backwardAccelSpeed M x₁ u₁ V x) = x := by
  have hv_mem := backwardAccelSpeed_mem_Icc M x₁ hV hVu₁ hu₁_sup hx
  rw [backwardAccelPos_eq_forwardAccelPos M x₁ hV.le (lt_of_le_of_lt hVu₁ hu₁_sup)
    (hV.le.trans hVu₁) hu₁_sup (hV.le.trans hv_mem.1) (lt_of_le_of_lt hv_mem.2 hu₁_sup)]
  exact forwardAccelPos_forwardAccelSpeed M _ hV hVu₁ hu₁_sup
    (mem_forward_of_mem_backward M x₁ hV hVu₁ hu₁_sup hx)

/-- Exact differential equation $v'(x) = (H(v(x)) - r(v(x))) / v(x)$ satisfied by
`backwardAccelSpeed M x₁ u₁ V` at every $x \in [b_j, x_1]$. -/
theorem hasDerivAt_backwardAccelSpeed (M : TrainPerformance) (x₁ : ℝ) {V u₁ x : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hx : x ∈ Set.Icc (backwardAccelPos M x₁ u₁ V) x₁) :
    HasDerivAt (backwardAccelSpeed M x₁ u₁ V)
      ((M.tractionBound (backwardAccelSpeed M x₁ u₁ V x) -
          M.resistance (backwardAccelSpeed M x₁ u₁ V x)) /
        backwardAccelSpeed M x₁ u₁ V x) x :=
  hasDerivAt_forwardAccelSpeed M _ hV hVu₁ hu₁_sup
    (mem_forward_of_mem_backward M x₁ hV hVu₁ hu₁_sup hx)

/-- Piecewise position-domain speed profile $v(x)$ on $[x_0, x_1]$ combining forward maximum
acceleration from $(x_0, u_0)$ to $(a, V)$, speedhold at $V$ on $[a, b]$, and maximum acceleration
from $(b, V)$ to $(x_1, u_1)$. -/
noncomputable def sectionAccelSpeedProfile (M : TrainPerformance) (x₀ x₁ u₀ V u₁ x : ℝ) : ℝ :=
  if x < forwardAccelPos M x₀ u₀ V then forwardAccelSpeed M x₀ u₀ V x
  else if backwardAccelPos M x₁ u₁ V < x then backwardAccelSpeed M x₁ u₁ V x
  else V

/-- Unfolding lemma for `sectionAccelSpeedProfile`. -/
theorem sectionAccelSpeedProfile_def (M : TrainPerformance) (x₀ x₁ u₀ V u₁ x : ℝ) :
    sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x =
      if x < forwardAccelPos M x₀ u₀ V then forwardAccelSpeed M x₀ u₀ V x
      else if backwardAccelPos M x₁ u₁ V < x then backwardAccelSpeed M x₁ u₁ V x
      else V := by rfl

/-- Piecewise applied acceleration control $u(x)$ matching `sectionAccelSpeedProfile`: maximum
traction $H(v(x))$ on $(-\infty, a) \cup (b, \infty)$ and speedhold traction $r(V)$ on $[a, b]$. -/
noncomputable def sectionAccelControl (M : TrainPerformance) (x₀ x₁ u₀ V u₁ x : ℝ) : ℝ :=
  if x < forwardAccelPos M x₀ u₀ V ∨ backwardAccelPos M x₁ u₁ V < x then
    M.tractionBound (sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x)
  else
    M.resistance V

/-- Unfolding lemma for `sectionAccelControl`. -/
theorem sectionAccelControl_def (M : TrainPerformance) (x₀ x₁ u₀ V u₁ x : ℝ) :
    sectionAccelControl M x₀ x₁ u₀ V u₁ x =
      if x < forwardAccelPos M x₀ u₀ V ∨ backwardAccelPos M x₁ u₁ V < x then
        M.tractionBound (sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x)
      else
        M.resistance V := by rfl

/-- On $(-\infty, a]$, `sectionAccelSpeedProfile` agrees with `forwardAccelSpeed` whenever
$0 < u_0 \le V < V_{\sup}$ and $a \le b$. -/
theorem sectionAccelSpeedProfile_of_le_forward (M : TrainPerformance) {x₀ x₁ u₀ V u₁ x : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hV_sup : V < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V)
    (hx : x ≤ forwardAccelPos M x₀ u₀ V) :
    sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x = forwardAccelSpeed M x₀ u₀ V x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hnot : ¬ backwardAccelPos M x₁ u₁ V < forwardAccelPos M x₀ u₀ V := not_lt.mpr hab
    simp [sectionAccelSpeedProfile, hnot, forwardAccelSpeed_terminal M x₀ hu₀ hu₀V hV_sup]
  · simp [sectionAccelSpeedProfile, hlt]

/-- On the speedhold subinterval $[a, b]$, `sectionAccelSpeedProfile` is identically $V$. -/
theorem sectionAccelSpeedProfile_of_mem_hold (M : TrainPerformance) {x₀ x₁ u₀ V u₁ x : ℝ}
    (hx : x ∈ Set.Icc (forwardAccelPos M x₀ u₀ V) (backwardAccelPos M x₁ u₁ V)) :
    sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x = V := by
  have hnot1 : ¬ x < forwardAccelPos M x₀ u₀ V := not_lt.mpr hx.1
  have hnot2 : ¬ backwardAccelPos M x₁ u₁ V < x := not_lt.mpr hx.2
  simp [sectionAccelSpeedProfile, hnot1, hnot2]

/-- On $[b, \infty)$, `sectionAccelSpeedProfile` agrees with `backwardAccelSpeed` whenever
$0 < V \le u_1 < V_{\sup}$ and $a \le b$. -/
theorem sectionAccelSpeedProfile_of_backward_le (M : TrainPerformance) {x₀ x₁ u₀ V u₁ x : ℝ}
    (hV : 0 < V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V)
    (hx : backwardAccelPos M x₁ u₁ V ≤ x) :
    sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x = backwardAccelSpeed M x₁ u₁ V x := by
  have hnot_lt : ¬ x < forwardAccelPos M x₀ u₀ V := not_lt.mpr (hab.trans hx)
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [sectionAccelSpeedProfile, hnot_lt, backwardAccelSpeed_initial M x₁ hV hVu₁ hu₁_sup]
  · simp [sectionAccelSpeedProfile, hnot_lt, hgt]

/-- Global continuity of `sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁` when
$0 < u_0 \le V \le u_1 < V_{\sup}$ and $a \le b$. -/
theorem continuous_sectionAccelSpeedProfile (M : TrainPerformance) {x₀ x₁ u₀ V u₁ : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    Continuous (sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁) := by
  have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
  have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
  let a := forwardAccelPos M x₀ u₀ V
  let b := backwardAccelPos M x₁ u₁ V
  let f := forwardAccelSpeed M x₀ u₀ V
  let g : ℝ → ℝ := fun x ↦ if b < x then backwardAccelSpeed M x₁ u₁ V x else V
  have hf_cont : Continuous f := continuous_forwardAccelSpeed M x₀ hu₀ hu₀V hV_sup
  have hb_init : backwardAccelSpeed M x₁ u₁ V b = V :=
    backwardAccelSpeed_initial M x₁ hV hVu₁ hu₁_sup
  have hg_eq_max : g = fun x ↦ max V (backwardAccelSpeed M x₁ u₁ V x) := by
    ext x
    by_cases hbx : b < x
    · have hgt : V < backwardAccelSpeed M x₁ u₁ V x :=
        calc V = backwardAccelSpeed M x₁ u₁ V b := hb_init.symm
          _ < backwardAccelSpeed M x₁ u₁ V x :=
              strictMono_backwardAccelSpeed M x₁ hV hVu₁ hu₁_sup hbx
      simp [g, hbx, max_eq_right hgt.le]
    · have hle : backwardAccelSpeed M x₁ u₁ V x ≤ V :=
        calc backwardAccelSpeed M x₁ u₁ V x
            ≤ backwardAccelSpeed M x₁ u₁ V b :=
              (strictMono_backwardAccelSpeed M x₁ hV hVu₁ hu₁_sup).monotone (not_lt.mp hbx)
          _ = V := hb_init
      simp [g, hbx, max_eq_left hle]
  have hg_cont : Continuous g :=
    hg_eq_max ▸ continuous_const.max (continuous_backwardAccelSpeed M x₁ hV hVu₁ hu₁_sup)
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · refine hf_cont.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    have hy' : y < a := hy
    simp [sectionAccelSpeedProfile, a, f, hy']
  · rw [continuousAt_iff_continuous_left_right]
    have hfa : sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ a = f a :=
      sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab le_rfl
    have hga : sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ a = g a := by
      simp [sectionAccelSpeedProfile, a, b, g]
    refine ⟨?_, ?_⟩
    · exact hf_cont.continuousWithinAt.congr
        (fun y hy ↦ sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab hy) hfa
    · exact hg_cont.continuousWithinAt.congr
        (fun y (hy : a ≤ y) ↦ by simp [sectionAccelSpeedProfile, a, b, g, not_lt.mpr hy]) hga
  · refine hg_cont.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : a < y)
    simp [sectionAccelSpeedProfile, a, b, g, not_lt.mpr hy.le]

/-- Speed bounds `u₀ ≤ v(x) ≤ u₁` across $[x_0, x_1]$ for `sectionAccelSpeedProfile`. -/
theorem sectionAccelSpeedProfile_mem_Icc (M : TrainPerformance) {x₀ x₁ u₀ V u₁ x : ℝ}
    (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V)
    (hx : x ∈ Set.Icc x₀ x₁) :
    sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x ∈ Set.Icc u₀ u₁ := by
  have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
  have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
  by_cases hxa : x ≤ forwardAccelPos M x₀ u₀ V
  · rw [sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab hxa]
    have hm := forwardAccelSpeed_mem_Icc M x₀ hu₀ hu₀V hV_sup ⟨hx.1, hxa⟩
    exact ⟨hm.1, hm.2.trans hVu₁⟩
  · push Not at hxa
    by_cases hbx : backwardAccelPos M x₁ u₁ V ≤ x
    · rw [sectionAccelSpeedProfile_of_backward_le M hV hVu₁ hu₁_sup hab hbx]
      have hm := backwardAccelSpeed_mem_Icc M x₁ hV hVu₁ hu₁_sup ⟨hbx, hx.2⟩
      exact ⟨hu₀V.trans hm.1, hm.2⟩
    · push Not at hbx
      rw [sectionAccelSpeedProfile_of_mem_hold M ⟨hxa.le, hbx.le⟩]
      exact ⟨hu₀V, hVu₁⟩

/-- Concrete three-phase `RealisticTrajectory M 0 x₀ x₁` realizing the position-domain section
speed profile $v(x)$ with initial speed $u_0$, driving speed $V$, terminal speed $u_1$, and
switching-point set `{forwardAccelPos M x₀ u₀ V, backwardAccelPos M x₁ u₁ V}`. -/
noncomputable def sectionAccelTrajectory (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    RealisticTrajectory M 0 x₀ x₁ where
  lt_endpoints := hx₀₁
  speed := sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁
  elapsed := elapsedTimeProfile t₀ x₀ (sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁)
  control := sectionAccelControl M x₀ x₁ u₀ V u₁
  switchingPoints := {forwardAccelPos M x₀ u₀ V, backwardAccelPos M x₁ u₁ V}
  continuousOn_speed :=
    (continuous_sectionAccelSpeedProfile M hu₀ hu₀V hVu₁ hu₁_sup hab).continuousOn
  continuousOn_elapsed := continuousOn_elapsedTimeProfile t₀ hx₀₁.le
    (continuous_sectionAccelSpeedProfile M hu₀ hu₀V hVu₁ hu₁_sup hab).continuousOn
    fun x hx ↦ lt_of_lt_of_le hu₀
      (sectionAccelSpeedProfile_mem_Icc M hu₀ hu₀V hVu₁ hu₁_sup hab hx).1
  speed_pos x hx := lt_of_lt_of_le hu₀
    (sectionAccelSpeedProfile_mem_Icc M hu₀ hu₀V hVu₁ hu₁_sup hab (Set.Ioo_subset_Icc_self hx)).1
  control_mem_Icc x hx := by
    have hv_mem := sectionAccelSpeedProfile_mem_Icc M hu₀ hu₀V hVu₁ hu₁_sup hab
      (Set.Ioo_subset_Icc_self hx.1)
    have hv_pos : 0 < sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x := lt_of_lt_of_le hu₀ hv_mem.1
    by_cases hor : x < forwardAccelPos M x₀ u₀ V ∨ backwardAccelPos M x₁ u₁ V < x
    · simp only [sectionAccelControl, hor, ↓reduceIte]
      exact ⟨by linarith [M.brakingBound_pos hv_pos.le, M.tractionBound_pos hv_pos.le], le_rfl⟩
    · have hhold : x ∈ Set.Icc (forwardAccelPos M x₀ u₀ V) (backwardAccelPos M x₁ u₁ V) := by
        push Not at hor; exact ⟨hor.1, hor.2⟩
      have hv_eq := sectionAccelSpeedProfile_of_mem_hold M hhold
      simp only [sectionAccelControl, hor, ↓reduceIte, hv_eq]
      have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
      have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
      exact ⟨by linarith [M.brakingBound_pos hV.le, M.resistance_nonneg hV.le],
        (M.resistance_lt_tractionBound hV.le hV_sup).le⟩
  hasDerivAt_speed x hx := by
    have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
    have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
    have hx_ne_a : x ≠ forwardAccelPos M x₀ u₀ V := fun h ↦ hx.2 (by simp [h])
    have hx_ne_b : x ≠ backwardAccelPos M x₁ u₁ V := fun h ↦ hx.2 (by simp [h])
    rcases lt_trichotomy x (forwardAccelPos M x₀ u₀ V) with hxa | hxa | hax
    · have hd := hasDerivAt_forwardAccelSpeed M x₀ hu₀ hu₀V hV_sup ⟨hx.1.1.le, hxa.le⟩
      have hev : sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ =ᶠ[nhds x]
          forwardAccelSpeed M x₀ u₀ V := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        exact sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab hy.le
      have hvx := sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab hxa.le
      have hux : sectionAccelControl M x₀ x₁ u₀ V u₁ x =
          M.tractionBound (forwardAccelSpeed M x₀ u₀ V x) := by
        have hor : x < forwardAccelPos M x₀ u₀ V ∨ backwardAccelPos M x₁ u₁ V < x := Or.inl hxa
        simp [sectionAccelControl, hor, hvx]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hux, hvx, Pi.zero_apply, add_zero]
    · exact absurd hxa hx_ne_a
    · rcases lt_trichotomy (backwardAccelPos M x₁ u₁ V) x with hbx | hbx | hxb
      · have hd := hasDerivAt_backwardAccelSpeed M x₁ hV hVu₁ hu₁_sup ⟨hbx.le, hx.1.2.le⟩
        have hev : sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ =ᶠ[nhds x]
            backwardAccelSpeed M x₁ u₁ V := by
          filter_upwards [Ioi_mem_nhds hbx] with y hy
          exact sectionAccelSpeedProfile_of_backward_le M hV hVu₁ hu₁_sup hab hy.le
        have hvx := sectionAccelSpeedProfile_of_backward_le M hV hVu₁ hu₁_sup hab hbx.le
        have hux : sectionAccelControl M x₀ x₁ u₀ V u₁ x =
            M.tractionBound (backwardAccelSpeed M x₁ u₁ V x) := by
          have hor : x < forwardAccelPos M x₀ u₀ V ∨ backwardAccelPos M x₁ u₁ V < x := Or.inr hbx
          simp [sectionAccelControl, hor, hvx]
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hux, hvx, Pi.zero_apply, add_zero]
      · exact absurd hbx.symm hx_ne_b
      · have hev : sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ =ᶠ[nhds x] fun _ ↦ V := by
          filter_upwards [Ioo_mem_nhds hax hxb] with y hy
          exact sectionAccelSpeedProfile_of_mem_hold M ⟨hy.1.le, hy.2.le⟩
        have hvx := sectionAccelSpeedProfile_of_mem_hold M ⟨hax.le, hxb.le⟩
        have hux : sectionAccelControl M x₀ x₁ u₀ V u₁ x = M.resistance V := by
          simp [sectionAccelControl, not_lt.mpr hax.le, not_lt.mpr hxb.le]
        refine ((hasDerivAt_const x V).congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hux, hvx, Pi.zero_apply, add_zero, sub_self, zero_div]
  hasDerivAt_elapsed x hx :=
    (hasDerivWithinAt_elapsedTimeProfile t₀ hx₀₁.le
      (continuous_sectionAccelSpeedProfile M hu₀ hu₀V hVu₁ hu₁_sup hab).continuousOn
      (fun y hy ↦ lt_of_lt_of_le hu₀
        (sectionAccelSpeedProfile_mem_Icc M hu₀ hu₀V hVu₁ hu₁_sup hab hy).1)
      (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Initial speed `(sectionAccelTrajectory ...).speed x₀ = u₀` at the left section boundary. -/
@[simp, grind =]
theorem sectionAccelTrajectory_speed_left (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    (sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab).speed x₀ = u₀ := by
  have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
  change sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x₀ = u₀
  rw [sectionAccelSpeedProfile_of_le_forward M hu₀ hu₀V hV_sup hab
    (le_forwardAccelPos M x₀ hu₀.le hu₀V hV_sup)]
  exact forwardAccelSpeed_initial M x₀ hu₀ hu₀V hV_sup

/-- Terminal speed `(sectionAccelTrajectory ...).speed x₁ = u₁` at the right section boundary. -/
@[simp, grind =]
theorem sectionAccelTrajectory_speed_right (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    (sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab).speed x₁ = u₁ := by
  have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
  change sectionAccelSpeedProfile M x₀ x₁ u₀ V u₁ x₁ = u₁
  rw [sectionAccelSpeedProfile_of_backward_le M hV hVu₁ hu₁_sup hab
    (backwardAccelPos_le M x₁ hV.le hVu₁ hu₁_sup)]
  exact backwardAccelSpeed_terminal M x₁ hV hVu₁ hu₁_sup

/-- Constant driving speed `(sectionAccelTrajectory ...).speed x = V` throughout the speedhold
subinterval $[a, b]$. -/
theorem sectionAccelTrajectory_speed_hold (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ x : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V)
    (hx : x ∈ Set.Icc (forwardAccelPos M x₀ u₀ V) (backwardAccelPos M x₁ u₁ V)) :
    (sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab).speed x = V :=
  sectionAccelSpeedProfile_of_mem_hold M hx

private lemma sectionAccelTrajectory_time_and_cost (M : TrainPerformance) (t₀ : ℝ)
    {x₀ x₁ u₀ V u₁ : ℝ} (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁)
    (hu₁_sup : u₁ < M.vSup) (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    let T := sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab
    (T.elapsed x₁ - T.elapsed x₀ =
      (∫ v in u₀..V, accelTimeIntegrand M v) +
        (backwardAccelPos M x₁ u₁ V - forwardAccelPos M x₀ u₀ V) / V +
        (∫ v in V..u₁, accelTimeIntegrand M v)) ∧
    (tractiveCost T.control x₀ x₁ =
      (∫ v in u₀..V, accelCostIntegrand M v) +
        M.resistance V * (backwardAccelPos M x₁ u₁ V - forwardAccelPos M x₀ u₀ V) +
        (∫ v in V..u₁, accelCostIntegrand M v)) := by
  intro T
  have hV : 0 < V := lt_of_lt_of_le hu₀ hu₀V
  have hV_sup : V < M.vSup := lt_of_le_of_lt hVu₁ hu₁_sup
  let a := forwardAccelPos M x₀ u₀ V
  let b := backwardAccelPos M x₁ u₁ V
  have hx₀a : x₀ ≤ a := le_forwardAccelPos M x₀ hu₀.le hu₀V hV_sup
  have hbx₁ : b ≤ x₁ := backwardAccelPos_le M x₁ hV.le hVu₁ hu₁_sup
  have hsup_all : ∀ x ∈ Set.Icc x₀ x₁, T.speed x < M.vSup := fun x hx ↦
    lt_of_le_of_lt (sectionAccelSpeedProfile_mem_Icc M hu₀ hu₀V hVu₁ hu₁_sup hab hx).2 hu₁_sup
  have hu₁_ctrl : ∀ x ∈ Set.Ioo x₀ a \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x) := fun x hx ↦ by
    have hxa : x < forwardAccelPos M x₀ u₀ V := hx.1.2
    change sectionAccelControl M x₀ x₁ u₀ V u₁ x = _
    simp [sectionAccelControl, hxa]; rfl
  have hhold_spd : ∀ x ∈ Set.Ioo a b, T.speed x = V :=
    fun x hx ↦ sectionAccelSpeedProfile_of_mem_hold M (Set.Ioo_subset_Icc_self hx)
  have hu₃_ctrl : ∀ x ∈ Set.Ioo b x₁ \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x) := fun x hx ↦ by
    have hbx : backwardAccelPos M x₁ u₁ V < x := hx.1.1
    change sectionAccelControl M x₀ x₁ u₀ V u₁ x = _
    simp [sectionAccelControl, hbx]; rfl
  have hv₀ := sectionAccelTrajectory_speed_left M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab
  have hva := sectionAccelTrajectory_speed_hold M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab ⟨le_rfl, hab⟩
  have hvb := sectionAccelTrajectory_speed_hold M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab ⟨hab, le_rfl⟩
  have hv₁ := sectionAccelTrajectory_speed_right M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab
  have ht₁ := elapsed_sub_eq_integral_of_maxAccel T le_rfl hx₀a (hab.trans hbx₁) hu₁_ctrl
    (fun x hx ↦ hsup_all x ⟨hx.1, hx.2.trans (hab.trans hbx₁)⟩)
  have ht₂ := elapsed_sub_of_speedhold T hx₀a hab hbx₁ hV hhold_spd
  have ht₃ := elapsed_sub_eq_integral_of_maxAccel T (hx₀a.trans hab) hbx₁ le_rfl hu₃_ctrl
    (fun x hx ↦ hsup_all x ⟨(hx₀a.trans hab).trans hx.1, hx.2⟩)
  have hint₁ := intervalIntegrable_max_control_of_maxAccel T le_rfl hx₀a (hab.trans hbx₁) hu₁_ctrl
  have hint₂ := intervalIntegrable_max_control_of_speedhold T hx₀a hab hbx₁ hV hhold_spd
  have hint₃ := intervalIntegrable_max_control_of_maxAccel T (hx₀a.trans hab) hbx₁ le_rfl hu₃_ctrl
  have hadj₁₂ := tractiveCost_add_adjacent hint₁ hint₂
  have hadj₁₃ := tractiveCost_add_adjacent (hint₁.trans hint₂) hint₃
  have hc₁ := tractiveCost_eq_integral_of_maxAccel T le_rfl hx₀a (hab.trans hbx₁) hu₁_ctrl
    (fun x hx ↦ hsup_all x ⟨hx.1, hx.2.trans (hab.trans hbx₁)⟩)
  have hc₂ := tractiveCost_of_speedhold T hx₀a hab hbx₁ hV hhold_spd
  have hc₃ := tractiveCost_eq_integral_of_maxAccel T (hx₀a.trans hab) hbx₁ le_rfl hu₃_ctrl
    (fun x hx ↦ hsup_all x ⟨(hx₀a.trans hab).trans hx.1, hx.2⟩)
  rw [hv₀, hva] at ht₁ hc₁; rw [hvb, hv₁] at ht₃ hc₃
  exact ⟨by linarith, by linarith⟩

/-- Total elapsed traversal time of `sectionAccelTrajectory` decomposed into initial maximum
acceleration, speedhold at $V$, and terminal maximum acceleration. -/
theorem sectionAccelTrajectory_elapsed_sub (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    let T := sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab
    T.elapsed x₁ - T.elapsed x₀ =
      (∫ v in u₀..V, accelTimeIntegrand M v) +
        (backwardAccelPos M x₁ u₁ V - forwardAccelPos M x₀ u₀ V) / V +
        (∫ v in V..u₁, accelTimeIntegrand M v) :=
  (sectionAccelTrajectory_time_and_cost M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab).1

/-- Total tractive energy cost of `sectionAccelTrajectory` decomposed into initial maximum
acceleration, speedhold at $V$, and terminal maximum acceleration. -/
theorem sectionAccelTrajectory_tractiveCost (M : TrainPerformance) (t₀ : ℝ) {x₀ x₁ u₀ V u₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hu₀ : 0 < u₀) (hu₀V : u₀ ≤ V) (hVu₁ : V ≤ u₁) (hu₁_sup : u₁ < M.vSup)
    (hab : forwardAccelPos M x₀ u₀ V ≤ backwardAccelPos M x₁ u₁ V) :
    let T := sectionAccelTrajectory M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab
    tractiveCost T.control x₀ x₁ =
      (∫ v in u₀..V, accelCostIntegrand M v) +
        M.resistance V * (backwardAccelPos M x₁ u₁ V - forwardAccelPos M x₀ u₀ V) +
        (∫ v in V..u₁, accelCostIntegrand M v) :=
  (sectionAccelTrajectory_time_and_cost M t₀ hx₀₁ hu₀ hu₀V hVu₁ hu₁_sup hab).2

/-- Concrete Class 385 section trajectory witness on $[0, 15000]$ accelerating from
$u_0 = 15\text{ m s}^{-1}$ to speedhold $V = 25\text{ m s}^{-1}$ and then accelerating to
$u_1 = 30\text{ m s}^{-1}$ with strictly positive speedhold length $a < b$. -/
theorem class385Train_sectionAccelTrajectory_witness :
    forwardAccelPos class385Train 0 15 25 < backwardAccelPos class385Train 15000 30 25 ∧
    ∃ T : RealisticTrajectory class385Train 0 0 15000,
      T.speed 0 = 15 ∧ T.speed 15000 = 30 ∧
      (∀ x ∈ Set.Icc (forwardAccelPos class385Train 0 15 25)
          (backwardAccelPos class385Train 15000 30 25), T.speed x = 25) ∧
      T.elapsed 15000 - T.elapsed 0 =
        (∫ v in (15 : ℝ)..25, accelTimeIntegrand class385Train v) +
          (backwardAccelPos class385Train 15000 30 25 -
            forwardAccelPos class385Train 0 15 25) / 25 +
          (∫ v in (25 : ℝ)..30, accelTimeIntegrand class385Train v) ∧
      tractiveCost T.control 0 15000 =
        (∫ v in (15 : ℝ)..25, accelCostIntegrand class385Train v) +
          class385Train.resistance 25 *
            (backwardAccelPos class385Train 15000 30 25 -
              forwardAccelPos class385Train 0 15 25) +
          (∫ v in (25 : ℝ)..30, accelCostIntegrand class385Train v) := by
  have hvSup : (44601 / 1000 : ℝ) < class385Train.vSup := class385Train_vSup_bounds.1
  have h25_sup : (25 : ℝ) < class385Train.vSup := by linarith
  have h30_sup : (30 : ℝ) < class385Train.vSup := by linarith
  have hacc30_le : ∀ v ∈ Set.Icc (0 : ℝ) 30, accelDistIntegrand class385Train v ≤ 208 := by
    intro v hv
    have hHb : 0 < class385Train.tractionBound 30 - class385Train.resistance 30 :=
      class385Train.tractionBound_sub_resistance_pos (by norm_num) h30_sup
    have hanti : class385Train.tractionBound 30 - class385Train.resistance 30 ≤
        class385Train.tractionBound v - class385Train.resistance v :=
      class385Train.strictAntiOn_netMaxAccel.antitoneOn hv.1 (by norm_num) hv.2
    have h1 : accelDistIntegrand class385Train v ≤
        30 / (class385Train.tractionBound 30 - class385Train.resistance 30) := by
      rw [accelDistIntegrand_def]
      exact (div_le_div_of_nonneg_left hv.1 hHb hanti).trans
        (div_le_div_of_nonneg_right hv.2 hHb.le)
    refine h1.trans ?_
    have hH30 : class385Train.tractionBound 30 = powerLimitedBound (84 / 100) (91 / 10) 30 := rfl
    have hr30 : class385Train.resistance 30 =
        12 / 100 + 1 / 10000 * (30 : ℝ) + 4 / 100000 * (30 : ℝ) ^ 2 := rfl
    rw [hH30, hr30, powerLimitedBound_of_pos (by norm_num)]
    norm_num
  have hint₁ : (∫ w in (15 : ℝ)..25, accelDistIntegrand class385Train w) ≤ 10 * 208 := by
    calc (∫ w in (15 : ℝ)..25, accelDistIntegrand class385Train w)
        ≤ ∫ _ in (15 : ℝ)..25, (208 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_accelDistIntegrand class385Train (by norm_num) (by norm_num)
              (by linarith) h25_sup) intervalIntegrable_const
            fun w hw ↦ hacc30_le w ⟨by linarith [hw.1], by linarith [hw.2]⟩
      _ = 10 * 208 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hint₂ : (∫ w in (25 : ℝ)..30, accelDistIntegrand class385Train w) ≤ 5 * 208 := by
    calc (∫ w in (25 : ℝ)..30, accelDistIntegrand class385Train w)
        ≤ ∫ _ in (25 : ℝ)..30, (208 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_accelDistIntegrand class385Train (by norm_num) (by norm_num)
              h25_sup h30_sup) intervalIntegrable_const
            fun w hw ↦ hacc30_le w ⟨by linarith [hw.1], hw.2⟩
      _ = 5 * 208 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hab_lt : forwardAccelPos class385Train 0 15 25 <
      backwardAccelPos class385Train 15000 30 25 := by
    rw [forwardAccelPos_def, backwardAccelPos_def]; linarith
  refine ⟨hab_lt, sectionAccelTrajectory class385Train 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h30_sup hab_lt.le,
    sectionAccelTrajectory_speed_left _ _ _ _ _ _ _ _,
    sectionAccelTrajectory_speed_right _ _ _ _ _ _ _ _,
    fun x hx ↦ sectionAccelTrajectory_speed_hold _ _ _ _ _ _ _ _ hx,
    sectionAccelTrajectory_elapsed_sub _ _ _ _ _ _ _ _,
    sectionAccelTrajectory_tractiveCost _ _ _ _ _ _ _ _⟩

end Papers.arxiv_2104_00135
