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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Section Realistic Driving Strategies and Speed-Sensitivity Equations

This module formalizes unified section-transition integrands (unifying maximum acceleration and
coasting phases across interior signals), the general $n$-section realistic speedhold lengths
$\xi_j$, section traversal times $\tau_j$, total tractive energy cost $J$, and the differentiated
time-constraint speed-sensitivity identities for initial, interior, and terminal track sections
from `arXiv:2104.00135v4` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_00135.transitionAccel`, `transitionTimeIntegrand`,
  `transitionDistIntegrand`, `transitionCostIntegrand`
* `Papers.arxiv_2104_00135.transitionAccel_sub_resistance_ne_zero`,
  `continuousOn_transitionAccel`, `continuousOn_transitionTimeIntegrand`,
  `continuousOn_transitionDistIntegrand`, `continuousOn_transitionCostIntegrand`
* `Papers.arxiv_2104_00135.intervalIntegrable_transitionTimeIntegrand`,
  `intervalIntegrable_transitionDistIntegrand`, `intervalIntegrable_transitionCostIntegrand`
* `Papers.arxiv_2104_00135.multiSectionHold`, `multiSectionTime`, `multiSectionCost`
* `Papers.arxiv_2104_00135.hasDerivAt_multiSectionHold_zero`,
  `hasDerivAt_multiSectionHold_interior`, `hasDerivAt_multiSectionHold_last`
* `Papers.arxiv_2104_00135.multiSectionSpeed_deriv_rel_zero`,
  `multiSectionSpeed_deriv_rel_interior`, `multiSectionSpeed_deriv_rel_last`

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`), §7 (lines 482–526):
  * Unified transition integrands: `transitionAccel`, `transitionTimeIntegrand`,
    `transitionDistIntegrand`, `transitionCostIntegrand`.
  * Eqs. (24)–(29) and (33): `multiSectionHold`,
    `multiSectionTime`, `multiSectionCost`, `multiSectionHold_zero`,
    `multiSectionHold_interior`, `multiSectionHold_last`, `multiSectionTime_zero`,
    `multiSectionTime_interior`, `multiSectionTime_last`, `multiSectionCost_eq`.
  * Eqs. (30)–(32): `multiSectionSpeed_deriv_rel_zero`,
    `multiSectionSpeed_deriv_rel_interior`, `multiSectionSpeed_deriv_rel_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_00135

open MeasureTheory Set

/-! ### Unified Transition Integrands for Maximum Acceleration and Coasting -/

section TransitionIntegrands

private lemma coastTimeIntegrand_eq (R : TrainResistance) (v : ℝ) :
    coastTimeIntegrand R v = 1 / R.resistance v := by rfl

private lemma coastDistIntegrand_eq (R : TrainResistance) (v : ℝ) :
    coastDistIntegrand R v = v / R.resistance v := by rfl

/-- Unified transition acceleration $A_j(v)$ at speed $v$: equals maximum tractive acceleration
$H(v)$ when `accelMode = true` and coasting zero acceleration when `accelMode = false`. -/
def transitionAccel (M : TrainPerformance) (accelMode : Bool) (v : ℝ) : ℝ :=
  if accelMode then M.tractionBound v else 0

/-- Definitional expansion of `transitionAccel`. -/
theorem transitionAccel_def (M : TrainPerformance) (accelMode : Bool) (v : ℝ) :
    transitionAccel M accelMode v = if accelMode then M.tractionBound v else 0 := by rfl

@[simp, grind =] theorem transitionAccel_true (M : TrainPerformance) (v : ℝ) :
    transitionAccel M true v = M.tractionBound v := by rfl

@[simp, grind =] theorem transitionAccel_false (M : TrainPerformance) (v : ℝ) :
    transitionAccel M false v = 0 := by rfl

/-- Unified transition time differential integrand $dt / dv = 1 / (A(v) - r(v))$. -/
noncomputable def transitionTimeIntegrand (M : TrainPerformance) (accelMode : Bool) (v : ℝ) : ℝ :=
  1 / (transitionAccel M accelMode v - M.resistance v)

/-- Unified transition distance differential integrand $dx / dv = v / (A(v) - r(v))$. -/
noncomputable def transitionDistIntegrand (M : TrainPerformance) (accelMode : Bool) (v : ℝ) : ℝ :=
  v / (transitionAccel M accelMode v - M.resistance v)

/-- Unified transition tractive-cost differential integrand $dJ / dv = v A(v) / (A(v) - r(v))$. -/
noncomputable def transitionCostIntegrand (M : TrainPerformance) (accelMode : Bool) (v : ℝ) : ℝ :=
  v * transitionAccel M accelMode v / (transitionAccel M accelMode v - M.resistance v)

/-- Definitional expansion of `transitionTimeIntegrand`. -/
theorem transitionTimeIntegrand_def (M : TrainPerformance) (accelMode : Bool) (v : ℝ) :
    transitionTimeIntegrand M accelMode v =
      1 / (transitionAccel M accelMode v - M.resistance v) := by rfl

/-- Definitional expansion of `transitionDistIntegrand`. -/
theorem transitionDistIntegrand_def (M : TrainPerformance) (accelMode : Bool) (v : ℝ) :
    transitionDistIntegrand M accelMode v =
      v / (transitionAccel M accelMode v - M.resistance v) := by rfl

/-- Definitional expansion of `transitionCostIntegrand`. -/
theorem transitionCostIntegrand_def (M : TrainPerformance) (accelMode : Bool) (v : ℝ) :
    transitionCostIntegrand M accelMode v =
      v * transitionAccel M accelMode v / (transitionAccel M accelMode v - M.resistance v) := by rfl

@[simp, grind =] theorem transitionTimeIntegrand_true (M : TrainPerformance) (v : ℝ) :
    transitionTimeIntegrand M true v = accelTimeIntegrand M v := by rfl

@[simp, grind =] theorem transitionTimeIntegrand_false (M : TrainPerformance) (v : ℝ) :
    transitionTimeIntegrand M false v = -coastTimeIntegrand M.toTrainResistance v := by
  rw [transitionTimeIntegrand_def, transitionAccel_false, coastTimeIntegrand_eq, zero_sub,
    div_neg]

@[simp, grind =] theorem transitionDistIntegrand_true (M : TrainPerformance) (v : ℝ) :
    transitionDistIntegrand M true v = accelDistIntegrand M v := by rfl

@[simp, grind =] theorem transitionDistIntegrand_false (M : TrainPerformance) (v : ℝ) :
    transitionDistIntegrand M false v = -coastDistIntegrand M.toTrainResistance v := by
  rw [transitionDistIntegrand_def, transitionAccel_false, coastDistIntegrand_eq, zero_sub,
    div_neg]

@[simp, grind =] theorem transitionCostIntegrand_true (M : TrainPerformance) (v : ℝ) :
    transitionCostIntegrand M true v = accelCostIntegrand M v := by rfl

@[simp, grind =] theorem transitionCostIntegrand_false (M : TrainPerformance) (v : ℝ) :
    transitionCostIntegrand M false v = 0 := by
  rw [transitionCostIntegrand_def, transitionAccel_false, mul_zero, zero_div]

/-- Kinematic relation `transitionDistIntegrand M accelMode v = v * transitionTimeIntegrand ...`. -/
theorem transitionDistIntegrand_eq_mul (M : TrainPerformance) (accelMode : Bool) (v : ℝ) :
    transitionDistIntegrand M accelMode v = v * transitionTimeIntegrand M accelMode v := by
  rw [transitionDistIntegrand_def M, transitionTimeIntegrand_def M, mul_one_div]

/-- Non-vanishing denominator $A(v) - r(v) \ne 0$ for every speed $v \in (0, V_{\sup})$ under both
maximum acceleration and coasting. -/
theorem transitionAccel_sub_resistance_ne_zero (M : TrainPerformance) (accelMode : Bool) {v : ℝ}
    (hv_pos : 0 < v) (hv_sup : v < M.vSup) :
    transitionAccel M accelMode v - M.resistance v ≠ 0 := by
  cases accelMode with
  | false =>
    rw [transitionAccel_false, zero_sub]
    exact neg_ne_zero.mpr (M.resistance_pos hv_pos).ne'
  | true =>
    rw [transitionAccel_true]
    exact (M.tractionBound_sub_resistance_pos hv_pos.le hv_sup).ne'

/-- Continuity of `transitionAccel M accelMode` on $[0, \infty)$. -/
theorem continuousOn_transitionAccel (M : TrainPerformance) (accelMode : Bool) :
    ContinuousOn (transitionAccel M accelMode) (Set.Ici 0) := by
  cases accelMode with
  | false =>
    have h : transitionAccel M false = fun _ ↦ 0 := funext (transitionAccel_false M)
    rw [h]; exact continuousOn_const
  | true =>
    have h : transitionAccel M true = M.tractionBound := funext (transitionAccel_true M)
    rw [h]; exact M.continuousOn_tractionBound

/-- Continuity of `transitionTimeIntegrand` on $(0, V_{\sup})$ for both transition modes. -/
theorem continuousOn_transitionTimeIntegrand (M : TrainPerformance) (accelMode : Bool) :
    ContinuousOn (transitionTimeIntegrand M accelMode) (Set.Ioo 0 M.vSup) :=
  continuousOn_const.div
    (((continuousOn_transitionAccel M accelMode).sub M.continuousOn_resistance).mono
      (Set.Ioo_subset_Ico_self.trans Set.Ico_subset_Ici_self))
    fun _ hv ↦ transitionAccel_sub_resistance_ne_zero M accelMode hv.1 hv.2

/-- Continuity of `transitionDistIntegrand` on $(0, V_{\sup})$ for both transition modes. -/
theorem continuousOn_transitionDistIntegrand (M : TrainPerformance) (accelMode : Bool) :
    ContinuousOn (transitionDistIntegrand M accelMode) (Set.Ioo 0 M.vSup) :=
  continuousOn_id.div
    (((continuousOn_transitionAccel M accelMode).sub M.continuousOn_resistance).mono
      (Set.Ioo_subset_Ico_self.trans Set.Ico_subset_Ici_self))
    fun _ hv ↦ transitionAccel_sub_resistance_ne_zero M accelMode hv.1 hv.2

/-- Continuity of `transitionCostIntegrand` on $(0, V_{\sup})$ for both transition modes. -/
theorem continuousOn_transitionCostIntegrand (M : TrainPerformance) (accelMode : Bool) :
    ContinuousOn (transitionCostIntegrand M accelMode) (Set.Ioo 0 M.vSup) :=
  (continuousOn_id.mul ((continuousOn_transitionAccel M accelMode).mono
    (Set.Ioo_subset_Ico_self.trans Set.Ico_subset_Ici_self))).div
    (((continuousOn_transitionAccel M accelMode).sub M.continuousOn_resistance).mono
      (Set.Ioo_subset_Ico_self.trans Set.Ico_subset_Ici_self))
    fun _ hv ↦ transitionAccel_sub_resistance_ne_zero M accelMode hv.1 hv.2

private lemma uIcc_subset_Ioo_vSup {a b S : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (haS : a < S) (hbS : b < S) :
    Set.uIcc a b ⊆ Set.Ioo 0 S := fun _ hv ↦ by
  rcases Set.mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩

/-- Interval integrability of `transitionTimeIntegrand` on any `[a, b] ⊆ (0, V_{\sup})`. -/
theorem intervalIntegrable_transitionTimeIntegrand (M : TrainPerformance) (accelMode : Bool)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (haS : a < M.vSup) (hbS : b < M.vSup) :
    IntervalIntegrable (transitionTimeIntegrand M accelMode) MeasureTheory.volume a b :=
  ((continuousOn_transitionTimeIntegrand M accelMode).mono
    (uIcc_subset_Ioo_vSup ha0 hb0 haS hbS)).intervalIntegrable

/-- Interval integrability of `transitionDistIntegrand` on any `[a, b] ⊆ (0, V_{\sup})`. -/
theorem intervalIntegrable_transitionDistIntegrand (M : TrainPerformance) (accelMode : Bool)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (haS : a < M.vSup) (hbS : b < M.vSup) :
    IntervalIntegrable (transitionDistIntegrand M accelMode) MeasureTheory.volume a b :=
  ((continuousOn_transitionDistIntegrand M accelMode).mono
    (uIcc_subset_Ioo_vSup ha0 hb0 haS hbS)).intervalIntegrable

/-- Interval integrability of `transitionCostIntegrand` on any `[a, b] ⊆ (0, V_{\sup})`. -/
theorem intervalIntegrable_transitionCostIntegrand (M : TrainPerformance) (accelMode : Bool)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (haS : a < M.vSup) (hbS : b < M.vSup) :
    IntervalIntegrable (transitionCostIntegrand M accelMode) MeasureTheory.volume a b :=
  ((continuousOn_transitionCostIntegrand M accelMode).mono
    (uIcc_subset_Ioo_vSup ha0 hb0 haS hbS)).intervalIntegrable

end TransitionIntegrands

/-! ### Multi-Section Realistic Strategy Equations and Sensitivity Identities -/

section MultiSectionStrategy

private lemma accelTimeIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    accelTimeIntegrand M v = 1 / (M.tractionBound v - M.resistance v) := by rfl

private lemma accelDistIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    accelDistIntegrand M v = v / (M.tractionBound v - M.resistance v) := by rfl

private lemma brakeTimeIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    brakeTimeIntegrand M v = 1 / (M.brakingBound v + M.resistance v) := by rfl

private lemma brakeDistIntegrand_eq (M : TrainPerformance) (v : ℝ) :
    brakeDistIntegrand M v = v / (M.brakingBound v + M.resistance v) := by rfl

private lemma hasDerivAt_integral_endpoints' {f a b : ℝ → ℝ} {a' b' s₀ : ℝ}
    {sa sb : Set ℝ} (hsa : IsOpen sa) (ha_mem : a s₀ ∈ sa)
    (hsb : IsOpen sb) (hb_mem : b s₀ ∈ sb)
    (hcont_a : ContinuousOn f sa) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume (a s₀) (b s₀))
    (ha : HasDerivAt a a' s₀) (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a s..b s, f v) (f (b s₀) * b' - f (a s₀) * a') s₀ := by
  have hca : ContinuousAt f (a s₀) := hcont_a.continuousAt (hsa.mem_nhds ha_mem)
  have hcb : ContinuousAt f (b s₀) := hcont_b.continuousAt (hsb.mem_nhds hb_mem)
  have hma : StronglyMeasurableAtFilter f (nhds (a s₀)) MeasureTheory.volume :=
    hcont_a.stronglyMeasurableAtFilter hsa (a s₀) ha_mem
  have hmb : StronglyMeasurableAtFilter f (nhds (b s₀)) MeasureTheory.volume :=
    hcont_b.stronglyMeasurableAtFilter hsb (b s₀) hb_mem
  have hfd := intervalIntegral.integral_hasFDerivAt hint hma hmb hca hcb
  have hcomp := hfd.comp_hasDerivAt s₀ (ha.prodMk hb)
  refine hcomp.congr_deriv ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

private lemma hasDerivAt_integral_upper' {f b : ℝ → ℝ} {a b' s₀ : ℝ} {sb : Set ℝ}
    (hsb : IsOpen sb) (hb_mem : b s₀ ∈ sb) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume a (b s₀))
    (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a..b s, f v) (f (b s₀) * b') s₀ := by
  have hcb : ContinuousAt f (b s₀) := hcont_b.continuousAt (hsb.mem_nhds hb_mem)
  have hmb : StronglyMeasurableAtFilter f (nhds (b s₀)) MeasureTheory.volume :=
    hcont_b.stronglyMeasurableAtFilter hsb (b s₀) hb_mem
  exact (intervalIntegral.integral_hasDerivAt_right hint hmb hcb).comp s₀ hb

/-- Speedhold segment length $\xi_j$ on section $j : \mathrm{Fin}\,n$ (`2 ≤ n`, returning `0`
when `n < 2`) for driving speeds `V : Fin n → ℝ`, intermediate signal speeds `U : Fin (n - 1) → ℝ`,
and final braking speed `uLast : ℝ`. -/
noncomputable def multiSectionHold {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    (j : Fin n) : ℝ :=
  if h2 : 2 ≤ n then
    if j.val = 0 then
      P.sectionLength j -
        (∫ v in (0 : ℝ)..V j, accelDistIntegrand M v) -
        (∫ v in V j..U ⟨0, by omega⟩, transitionDistIntegrand M (modes ⟨0, by omega⟩) v)
    else if hjlast : j.val = n - 1 then
      P.sectionLength j -
        (∫ v in U ⟨n - 2, by omega⟩..V j,
          transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) v) -
        (∫ v in uLast..V j, coastDistIntegrand M.toTrainResistance v) -
        (∫ v in (0 : ℝ)..uLast, brakeDistIntegrand M v)
    else
      let kPrev : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      let kCurr : Fin (n - 1) := ⟨j.val, by omega⟩
      P.sectionLength j -
        (∫ v in U kPrev..V j, transitionDistIntegrand M (modes kPrev) v) -
        (∫ v in V j..U kCurr, transitionDistIntegrand M (modes kCurr) v)
  else 0

/-- Definitional expansion of `multiSectionHold`. -/
theorem multiSectionHold_def {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    (j : Fin n) :
    multiSectionHold P M modes V U uLast j =
      if h2 : 2 ≤ n then
        if j.val = 0 then
          P.sectionLength j -
            (∫ v in (0 : ℝ)..V j, accelDistIntegrand M v) -
            (∫ v in V j..U ⟨0, by omega⟩, transitionDistIntegrand M (modes ⟨0, by omega⟩) v)
        else if hjlast : j.val = n - 1 then
          P.sectionLength j -
            (∫ v in U ⟨n - 2, by omega⟩..V j,
              transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) v) -
            (∫ v in uLast..V j, coastDistIntegrand M.toTrainResistance v) -
            (∫ v in (0 : ℝ)..uLast, brakeDistIntegrand M v)
        else
          let kPrev : Fin (n - 1) := ⟨j.val - 1, by omega⟩
          let kCurr : Fin (n - 1) := ⟨j.val, by omega⟩
          P.sectionLength j -
            (∫ v in U kPrev..V j, transitionDistIntegrand M (modes kPrev) v) -
            (∫ v in V j..U kCurr, transitionDistIntegrand M (modes kCurr) v)
      else 0 := by rfl

/-- Unfolding formula for `multiSectionHold` on the initial section `j = 0` (`2 ≤ n`). -/
theorem multiSectionHold_zero {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionHold P M modes V U uLast ⟨0, by omega⟩ =
      P.sectionLength ⟨0, by omega⟩ -
        (∫ v in (0 : ℝ)..V ⟨0, by omega⟩, accelDistIntegrand M v) -
        (∫ v in V ⟨0, by omega⟩..U ⟨0, by omega⟩,
          transitionDistIntegrand M (modes ⟨0, by omega⟩) v) := by
  rw [multiSectionHold_def P M]; simp [hn]

/-- Unfolding formula for `multiSectionHold` on an interior section `0 < j.val` and
`j.val < n - 1`. -/
theorem multiSectionHold_interior {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    {j : Fin n} (hj0 : 0 < j.val) (hjlast : j.val < n - 1) :
    multiSectionHold P M modes V U uLast j =
      P.sectionLength j -
        (∫ v in U ⟨j.val - 1, by omega⟩..V j,
          transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩) v) -
        (∫ v in V j..U ⟨j.val, by omega⟩,
          transitionDistIntegrand M (modes ⟨j.val, by omega⟩) v) := by
  have h2 : 2 ≤ n := by omega
  rw [multiSectionHold_def P M]; simp [h2, hj0.ne', hjlast.ne]

/-- Unfolding formula for `multiSectionHold` on the final section `j = ⟨n - 1, _⟩` (`2 ≤ n`). -/
theorem multiSectionHold_last {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionHold P M modes V U uLast ⟨n - 1, by omega⟩ =
      P.sectionLength ⟨n - 1, by omega⟩ -
        (∫ v in U ⟨n - 2, by omega⟩..V ⟨n - 1, by omega⟩,
          transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) v) -
        (∫ v in uLast..V ⟨n - 1, by omega⟩, coastDistIntegrand M.toTrainResistance v) -
        (∫ v in (0 : ℝ)..uLast, brakeDistIntegrand M v) := by
  have hne : n - 1 ≠ 0 := by omega
  rw [multiSectionHold_def P M]; simp [hn, hne]

/-- Section traversal time $\tau_j$ on section $j : \mathrm{Fin}\,n$ (`2 ≤ n`, returning `0`
when `n < 2`) for driving speeds `V`, interior switching speeds `U`, and final braking speed
`uLast`. -/
noncomputable def multiSectionTime {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    (j : Fin n) : ℝ :=
  if h2 : 2 ≤ n then
    let ξ := multiSectionHold P M modes V U uLast j
    if j.val = 0 then
      (∫ v in (0 : ℝ)..V j, accelTimeIntegrand M v) +
        (∫ v in V j..U ⟨0, by omega⟩, transitionTimeIntegrand M (modes ⟨0, by omega⟩) v) +
        ξ / V j
    else if hjlast : j.val = n - 1 then
      (∫ v in U ⟨n - 2, by omega⟩..V j,
          transitionTimeIntegrand M (modes ⟨n - 2, by omega⟩) v) +
        (∫ v in uLast..V j, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in (0 : ℝ)..uLast, brakeTimeIntegrand M v) +
        ξ / V j
    else
      let kPrev : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      let kCurr : Fin (n - 1) := ⟨j.val, by omega⟩
      (∫ v in U kPrev..V j, transitionTimeIntegrand M (modes kPrev) v) +
        (∫ v in V j..U kCurr, transitionTimeIntegrand M (modes kCurr) v) +
        ξ / V j
  else 0

/-- Definitional expansion of `multiSectionTime`. -/
theorem multiSectionTime_def {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    (j : Fin n) :
    multiSectionTime P M modes V U uLast j =
      if h2 : 2 ≤ n then
        let ξ := multiSectionHold P M modes V U uLast j
        if j.val = 0 then
          (∫ v in (0 : ℝ)..V j, accelTimeIntegrand M v) +
            (∫ v in V j..U ⟨0, by omega⟩, transitionTimeIntegrand M (modes ⟨0, by omega⟩) v) +
            ξ / V j
        else if hjlast : j.val = n - 1 then
          (∫ v in U ⟨n - 2, by omega⟩..V j,
              transitionTimeIntegrand M (modes ⟨n - 2, by omega⟩) v) +
            (∫ v in uLast..V j, coastTimeIntegrand M.toTrainResistance v) +
            (∫ v in (0 : ℝ)..uLast, brakeTimeIntegrand M v) +
            ξ / V j
        else
          let kPrev : Fin (n - 1) := ⟨j.val - 1, by omega⟩
          let kCurr : Fin (n - 1) := ⟨j.val, by omega⟩
          (∫ v in U kPrev..V j, transitionTimeIntegrand M (modes kPrev) v) +
            (∫ v in V j..U kCurr, transitionTimeIntegrand M (modes kCurr) v) +
            ξ / V j
      else 0 := by rfl

/-- Unfolding formula for `multiSectionTime` on the initial section `j = 0` (`2 ≤ n`). -/
theorem multiSectionTime_zero {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionTime P M modes V U uLast ⟨0, by omega⟩ =
      (∫ v in (0 : ℝ)..V ⟨0, by omega⟩, accelTimeIntegrand M v) +
        (∫ v in V ⟨0, by omega⟩..U ⟨0, by omega⟩,
          transitionTimeIntegrand M (modes ⟨0, by omega⟩) v) +
        multiSectionHold P M modes V U uLast ⟨0, by omega⟩ / V ⟨0, by omega⟩ := by
  rw [multiSectionTime_def P M]; simp [hn]

/-- Unfolding formula for `multiSectionTime` on an interior section `0 < j.val` and
`j.val < n - 1`. -/
theorem multiSectionTime_interior {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ)
    {j : Fin n} (hj0 : 0 < j.val) (hjlast : j.val < n - 1) :
    multiSectionTime P M modes V U uLast j =
      (∫ v in U ⟨j.val - 1, by omega⟩..V j,
          transitionTimeIntegrand M (modes ⟨j.val - 1, by omega⟩) v) +
        (∫ v in V j..U ⟨j.val, by omega⟩,
          transitionTimeIntegrand M (modes ⟨j.val, by omega⟩) v) +
        multiSectionHold P M modes V U uLast j / V j := by
  have h2 : 2 ≤ n := by omega
  rw [multiSectionTime_def P M]; simp [h2, hj0.ne', hjlast.ne]

/-- Unfolding formula for `multiSectionTime` on the final section `j = ⟨n - 1, _⟩` (`2 ≤ n`). -/
theorem multiSectionTime_last {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionTime P M modes V U uLast ⟨n - 1, by omega⟩ =
      (∫ v in U ⟨n - 2, by omega⟩..V ⟨n - 1, by omega⟩,
          transitionTimeIntegrand M (modes ⟨n - 2, by omega⟩) v) +
        (∫ v in uLast..V ⟨n - 1, by omega⟩, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in (0 : ℝ)..uLast, brakeTimeIntegrand M v) +
        multiSectionHold P M modes V U uLast ⟨n - 1, by omega⟩ / V ⟨n - 1, by omega⟩ := by
  have hne : n - 1 ≠ 0 := by omega
  rw [multiSectionTime_def P M]; simp [hn, hne]

/-- Total tractive energy cost $J$ for an $n$-section realistic strategy (`2 ≤ n`). -/
noncomputable def multiSectionCost {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) : ℝ :=
  if hn0 : n = 0 then 0 else
    (∫ v in (0 : ℝ)..V ⟨0, by omega⟩, accelCostIntegrand M v) +
      (∑ j : Fin n, M.resistance (V j) * multiSectionHold P M modes V U uLast j) +
      (∑ k : Fin (n - 1),
        ∫ v in V ⟨k.val, by omega⟩..V ⟨k.val + 1, by omega⟩,
          transitionCostIntegrand M (modes k) v)

/-- Definitional expansion of `multiSectionCost`. -/
theorem multiSectionCost_def {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionCost P M modes V U uLast =
      if hn0 : n = 0 then 0 else
        (∫ v in (0 : ℝ)..V ⟨0, by omega⟩, accelCostIntegrand M v) +
          (∑ j : Fin n, M.resistance (V j) * multiSectionHold P M modes V U uLast j) +
          (∑ k : Fin (n - 1),
            ∫ v in V ⟨k.val, by omega⟩..V ⟨k.val + 1, by omega⟩,
              transitionCostIntegrand M (modes k) v) := by rfl

/-- Unfolding formula for `multiSectionCost` when `1 ≤ n`. -/
theorem multiSectionCost_eq {n : ℕ} (hn : 1 ≤ n) (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : Fin n → ℝ) (U : Fin (n - 1) → ℝ) (uLast : ℝ) :
    multiSectionCost P M modes V U uLast =
      (∫ v in (0 : ℝ)..V ⟨0, by omega⟩, accelCostIntegrand M v) +
        (∑ j : Fin n, M.resistance (V j) * multiSectionHold P M modes V U uLast j) +
        (∑ k : Fin (n - 1),
          ∫ v in V ⟨k.val, by omega⟩..V ⟨k.val + 1, by omega⟩,
            transitionCostIntegrand M (modes k) v) := by
  have hne : n ≠ 0 := by omega
  rw [multiSectionCost_def P M]; simp [hne]

/-- Derivative of the initial speedhold length $\xi_0(s)$ (`2 ≤ n`). -/
theorem hasDerivAt_multiSectionHold_zero {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    {V₀' U₀' s₀ : ℝ}
    (hV₀ : HasDerivAt (fun s ↦ V s ⟨0, by omega⟩) V₀' s₀)
    (hU₀ : HasDerivAt (fun s ↦ U s ⟨0, by omega⟩) U₀' s₀)
    (hV₀_pos : 0 < V s₀ ⟨0, by omega⟩) (hV₀_sup : V s₀ ⟨0, by omega⟩ < M.vSup)
    (hU₀_pos : 0 < U s₀ ⟨0, by omega⟩) (hU₀_sup : U s₀ ⟨0, by omega⟩ < M.vSup) :
    HasDerivAt (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) ⟨0, by omega⟩)
      (-(accelDistIntegrand M (V s₀ ⟨0, by omega⟩) * V₀') -
        (transitionDistIntegrand M (modes ⟨0, by omega⟩) (U s₀ ⟨0, by omega⟩) * U₀' -
          transitionDistIntegrand M (modes ⟨0, by omega⟩) (V s₀ ⟨0, by omega⟩) * V₀')) s₀ := by
  let j0 : Fin n := ⟨0, by omega⟩
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  have heq : (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) j0) =
      fun s ↦ P.sectionLength j0 -
        (∫ v in (0 : ℝ)..V s j0, accelDistIntegrand M v) -
        (∫ v in V s j0..U s k0, transitionDistIntegrand M (modes k0) v) := by
    ext s; exact multiSectionHold_zero hn P M modes (V s) (U s) (uLast s)
  rw [heq]
  have h1 := hasDerivAt_integral_upper' isOpen_Ioo ⟨hV₀_pos, hV₀_sup⟩
    ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelDistIntegrand M le_rfl hV₀_pos.le M.vSup_pos hV₀_sup) hV₀
  have h2 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hV₀_pos, hV₀_sup⟩
    isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩
    (continuousOn_transitionDistIntegrand M (modes k0))
    (continuousOn_transitionDistIntegrand M (modes k0))
    (intervalIntegrable_transitionDistIntegrand M (modes k0) hV₀_pos hU₀_pos hV₀_sup hU₀_sup)
    hV₀ hU₀
  exact (((hasDerivAt_const s₀ (P.sectionLength j0)).fun_sub h1).fun_sub h2).congr_deriv (by ring)

/-- Derivative of an interior speedhold length $\xi_j(s)$ (`0 < j.val`, `j.val < n - 1`). -/
theorem hasDerivAt_multiSectionHold_interior {n : ℕ} (P : TrackPartition n) (M : TrainPerformance)
    (modes : Fin (n - 1) → Bool) (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    {j : Fin n} (hj0 : 0 < j.val) (hjlast : j.val < n - 1)
    {Vj' Up' Uc' s₀ : ℝ}
    (hVj : HasDerivAt (fun s ↦ V s j) Vj' s₀)
    (hUp : HasDerivAt (fun s ↦ U s ⟨j.val - 1, by omega⟩) Up' s₀)
    (hUc : HasDerivAt (fun s ↦ U s ⟨j.val, by omega⟩) Uc' s₀)
    (hVj_pos : 0 < V s₀ j) (hVj_sup : V s₀ j < M.vSup)
    (hUp_pos : 0 < U s₀ ⟨j.val - 1, by omega⟩) (hUp_sup : U s₀ ⟨j.val - 1, by omega⟩ < M.vSup)
    (hUc_pos : 0 < U s₀ ⟨j.val, by omega⟩) (hUc_sup : U s₀ ⟨j.val, by omega⟩ < M.vSup) :
    HasDerivAt (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) j)
      (-(transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩) (V s₀ j) * Vj' -
          transitionDistIntegrand M (modes ⟨j.val - 1, by omega⟩)
            (U s₀ ⟨j.val - 1, by omega⟩) * Up') -
        (transitionDistIntegrand M (modes ⟨j.val, by omega⟩) (U s₀ ⟨j.val, by omega⟩) * Uc' -
          transitionDistIntegrand M (modes ⟨j.val, by omega⟩) (V s₀ j) * Vj')) s₀ := by
  let kp : Fin (n - 1) := ⟨j.val - 1, by omega⟩
  let kc : Fin (n - 1) := ⟨j.val, by omega⟩
  have heq : (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) j) =
      fun s ↦ P.sectionLength j -
        (∫ v in U s kp..V s j, transitionDistIntegrand M (modes kp) v) -
        (∫ v in V s j..U s kc, transitionDistIntegrand M (modes kc) v) := by
    ext s; exact multiSectionHold_interior P M modes (V s) (U s) (uLast s) hj0 hjlast
  rw [heq]
  have h1 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hUp_pos, hUp_sup⟩
    isOpen_Ioo ⟨hVj_pos, hVj_sup⟩
    (continuousOn_transitionDistIntegrand M (modes kp))
    (continuousOn_transitionDistIntegrand M (modes kp))
    (intervalIntegrable_transitionDistIntegrand M (modes kp) hUp_pos hVj_pos hUp_sup hVj_sup)
    hUp hVj
  have h2 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hVj_pos, hVj_sup⟩
    isOpen_Ioo ⟨hUc_pos, hUc_sup⟩
    (continuousOn_transitionDistIntegrand M (modes kc))
    (continuousOn_transitionDistIntegrand M (modes kc))
    (intervalIntegrable_transitionDistIntegrand M (modes kc) hVj_pos hUc_pos hVj_sup hUc_sup)
    hVj hUc
  exact (((hasDerivAt_const s₀ (P.sectionLength j)).fun_sub h1).fun_sub h2).congr_deriv (by ring)

/-- Derivative of the final speedhold length $\xi_{n-1}(s)$ (`2 ≤ n`). -/
theorem hasDerivAt_multiSectionHold_last {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    {Vn' Un' u' s₀ : ℝ}
    (hVn : HasDerivAt (fun s ↦ V s ⟨n - 1, by omega⟩) Vn' s₀)
    (hUn : HasDerivAt (fun s ↦ U s ⟨n - 2, by omega⟩) Un' s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hVn_pos : 0 < V s₀ ⟨n - 1, by omega⟩) (hVn_sup : V s₀ ⟨n - 1, by omega⟩ < M.vSup)
    (hUn_pos : 0 < U s₀ ⟨n - 2, by omega⟩) (hUn_sup : U s₀ ⟨n - 2, by omega⟩ < M.vSup)
    (hu_pos : 0 < uLast s₀) :
    HasDerivAt (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) ⟨n - 1, by omega⟩)
      (-(transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (V s₀ ⟨n - 1, by omega⟩) * Vn' -
          transitionDistIntegrand M (modes ⟨n - 2, by omega⟩) (U s₀ ⟨n - 2, by omega⟩) * Un') -
        (coastDistIntegrand M.toTrainResistance (V s₀ ⟨n - 1, by omega⟩) * Vn' -
          coastDistIntegrand M.toTrainResistance (uLast s₀) * u') -
        (brakeDistIntegrand M (uLast s₀) * u')) s₀ := by
  let jl : Fin n := ⟨n - 1, by omega⟩
  let kl : Fin (n - 1) := ⟨n - 2, by omega⟩
  have heq : (fun s ↦ multiSectionHold P M modes (V s) (U s) (uLast s) jl) =
      fun s ↦ P.sectionLength jl -
        (∫ v in U s kl..V s jl, transitionDistIntegrand M (modes kl) v) -
        (∫ v in uLast s..V s jl, coastDistIntegrand M.toTrainResistance v) -
        (∫ v in (0 : ℝ)..uLast s, brakeDistIntegrand M v) := by
    ext s; exact multiSectionHold_last hn P M modes (V s) (U s) (uLast s)
  rw [heq]
  have h1 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hUn_pos, hUn_sup⟩
    isOpen_Ioo ⟨hVn_pos, hVn_sup⟩
    (continuousOn_transitionDistIntegrand M (modes kl))
    (continuousOn_transitionDistIntegrand M (modes kl))
    (intervalIntegrable_transitionDistIntegrand M (modes kl) hUn_pos hVn_pos hUn_sup hVn_sup)
    hUn hVn
  have h2 := hasDerivAt_integral_endpoints' isOpen_Ioi hu_pos isOpen_Ioi hVn_pos
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu_pos hVn_pos) hu hVn
  have h3 := hasDerivAt_integral_upper' isOpen_Ioi hu_pos
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu_pos.le) hu
  have hsub := (((hasDerivAt_const s₀ (P.sectionLength jl)).fun_sub h1).fun_sub h2).fun_sub h3
  exact hsub.congr_deriv (by ring)

/-- Initial-section speed sensitivity: differentiating the initial-section time constraint gives
$(\xi_0 / V_0^2) V_0' = -(g_1' - g_0') + \frac{1 - U_0 / V_0}{A_0(U_0) - r(U_0)} U_0'$
(`2 ≤ n`). -/
theorem multiSectionSpeed_deriv_rel_zero {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (g : ℝ → Fin (n + 1) → ℝ) {V₀' U₀' g₀' g₁' s₀ : ℝ}
    (hV₀ : HasDerivAt (fun s ↦ V s ⟨0, by omega⟩) V₀' s₀)
    (hU₀ : HasDerivAt (fun s ↦ U s ⟨0, by omega⟩) U₀' s₀)
    (hg₀ : HasDerivAt (fun s ↦ g s 0) g₀' s₀)
    (hg₁ : HasDerivAt (fun s ↦ g s ⟨1, by omega⟩) g₁' s₀)
    (hV₀_pos : 0 < V s₀ ⟨0, by omega⟩) (hV₀_sup : V s₀ ⟨0, by omega⟩ < M.vSup)
    (hU₀_pos : 0 < U s₀ ⟨0, by omega⟩) (hU₀_sup : U s₀ ⟨0, by omega⟩ < M.vSup)
    (htime : ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) ⟨0, by omega⟩ =
        g s ⟨1, by omega⟩ - g s 0) :
    (multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) ⟨0, by omega⟩ /
        (V s₀ ⟨0, by omega⟩) ^ 2) * V₀' =
      -(g₁' - g₀') +
        ((1 - U s₀ ⟨0, by omega⟩ / V s₀ ⟨0, by omega⟩) /
          (transitionAccel M (modes ⟨0, by omega⟩) (U s₀ ⟨0, by omega⟩) -
            M.resistance (U s₀ ⟨0, by omega⟩))) * U₀' := by
  let j0 : Fin n := ⟨0, by omega⟩
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  have hhold := hasDerivAt_multiSectionHold_zero hn P M modes V U uLast hV₀ hU₀
    hV₀_pos hV₀_sup hU₀_pos hU₀_sup
  have ht1 := hasDerivAt_integral_upper' isOpen_Ioo ⟨hV₀_pos, hV₀_sup⟩
    ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
    (intervalIntegrable_accelTimeIntegrand M le_rfl hV₀_pos.le M.vSup_pos hV₀_sup) hV₀
  have ht2 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hV₀_pos, hV₀_sup⟩
    isOpen_Ioo ⟨hU₀_pos, hU₀_sup⟩
    (continuousOn_transitionTimeIntegrand M (modes k0))
    (continuousOn_transitionTimeIntegrand M (modes k0))
    (intervalIntegrable_transitionTimeIntegrand M (modes k0) hV₀_pos hU₀_pos hV₀_sup hU₀_sup)
    hV₀ hU₀
  have hdiv := hhold.fun_div hV₀ hV₀_pos.ne'
  have hLHS := (ht1.fun_add ht2).fun_add hdiv
  have hRHS := hg₁.fun_sub hg₀
  have heq_ev :
      (fun s ↦ g s ⟨1, by omega⟩ - g s 0) =ᶠ[nhds s₀]
      fun s ↦ ((∫ v in (0 : ℝ)..V s j0, accelTimeIntegrand M v) +
        (∫ v in V s j0..U s k0, transitionTimeIntegrand M (modes k0) v)) +
        multiSectionHold P M modes (V s) (U s) (uLast s) j0 / V s j0 :=
    htime.mono fun s hs ↦ hs.symm.trans (multiSectionTime_zero hn P M modes (V s) (U s) (uLast s))
  have huniq := (hLHS.congr_of_eventuallyEq heq_ev).unique hRHS
  have hV_ne := hV₀_pos.ne'
  have hden_V : M.tractionBound (V s₀ j0) - M.resistance (V s₀ j0) ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hV₀_pos.le hV₀_sup).ne'
  have hden_AV : transitionAccel M (modes k0) (V s₀ j0) - M.resistance (V s₀ j0) ≠ 0 :=
    transitionAccel_sub_resistance_ne_zero M (modes k0) hV₀_pos hV₀_sup
  have hden_AU : transitionAccel M (modes k0) (U s₀ k0) - M.resistance (U s₀ k0) ≠ 0 :=
    transitionAccel_sub_resistance_ne_zero M (modes k0) hU₀_pos hU₀_sup
  dsimp only [j0, k0] at hden_V hden_AV hden_AU huniq
  simp only [accelTimeIntegrand_eq, accelDistIntegrand_eq, transitionTimeIntegrand_def,
    transitionDistIntegrand_def] at huniq
  field_simp at huniq ⊢
  rw [← sub_eq_zero] at huniq ⊢
  apply mul_left_cancel₀ (mul_ne_zero hden_V hden_AV)
  rw [mul_zero, ← neg_eq_zero.mpr huniq]
  ring

/-- Interior-section speed sensitivity: differentiating the interior section-$j$
(`0 < j.val`, `j.val < n - 1`) time constraint gives
$(\xi_j / V_j^2) V_j' = -(g_{j+1}' - g_j') - \frac{1 - U_{j-1}/V_j}{A_{j-1}(U_{j-1}) - r(U_{j-1})}
U_{j-1}' + \frac{1 - U_j/V_j}{A_j(U_j) - r(U_j)} U_j'$. -/
theorem multiSectionSpeed_deriv_rel_interior {n : ℕ} (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (g : ℝ → Fin (n + 1) → ℝ) {j : Fin n} (hj0 : 0 < j.val) (hjlast : j.val < n - 1)
    {Vj' Up' Uc' gp' gc' s₀ : ℝ}
    (hVj : HasDerivAt (fun s ↦ V s j) Vj' s₀)
    (hUp : HasDerivAt (fun s ↦ U s ⟨j.val - 1, by omega⟩) Up' s₀)
    (hUc : HasDerivAt (fun s ↦ U s ⟨j.val, by omega⟩) Uc' s₀)
    (hgp : HasDerivAt (fun s ↦ g s j.castSucc) gp' s₀)
    (hgc : HasDerivAt (fun s ↦ g s j.succ) gc' s₀)
    (hVj_pos : 0 < V s₀ j) (hVj_sup : V s₀ j < M.vSup)
    (hUp_pos : 0 < U s₀ ⟨j.val - 1, by omega⟩) (hUp_sup : U s₀ ⟨j.val - 1, by omega⟩ < M.vSup)
    (hUc_pos : 0 < U s₀ ⟨j.val, by omega⟩) (hUc_sup : U s₀ ⟨j.val, by omega⟩ < M.vSup)
    (htime : ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) j =
        g s j.succ - g s j.castSucc) :
    (multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) j / (V s₀ j) ^ 2) * Vj' =
      -(gc' - gp') -
        ((1 - U s₀ ⟨j.val - 1, by omega⟩ / V s₀ j) /
          (transitionAccel M (modes ⟨j.val - 1, by omega⟩) (U s₀ ⟨j.val - 1, by omega⟩) -
            M.resistance (U s₀ ⟨j.val - 1, by omega⟩))) * Up' +
        ((1 - U s₀ ⟨j.val, by omega⟩ / V s₀ j) /
          (transitionAccel M (modes ⟨j.val, by omega⟩) (U s₀ ⟨j.val, by omega⟩) -
            M.resistance (U s₀ ⟨j.val, by omega⟩))) * Uc' := by
  let kp : Fin (n - 1) := ⟨j.val - 1, by omega⟩
  let kc : Fin (n - 1) := ⟨j.val, by omega⟩
  have hhold := hasDerivAt_multiSectionHold_interior P M modes V U uLast hj0 hjlast hVj hUp hUc
    hVj_pos hVj_sup hUp_pos hUp_sup hUc_pos hUc_sup
  have ht1 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hUp_pos, hUp_sup⟩
    isOpen_Ioo ⟨hVj_pos, hVj_sup⟩
    (continuousOn_transitionTimeIntegrand M (modes kp))
    (continuousOn_transitionTimeIntegrand M (modes kp))
    (intervalIntegrable_transitionTimeIntegrand M (modes kp) hUp_pos hVj_pos hUp_sup hVj_sup)
    hUp hVj
  have ht2 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hVj_pos, hVj_sup⟩
    isOpen_Ioo ⟨hUc_pos, hUc_sup⟩
    (continuousOn_transitionTimeIntegrand M (modes kc))
    (continuousOn_transitionTimeIntegrand M (modes kc))
    (intervalIntegrable_transitionTimeIntegrand M (modes kc) hVj_pos hUc_pos hVj_sup hUc_sup)
    hVj hUc
  have hdiv := hhold.fun_div hVj hVj_pos.ne'
  have hLHS := (ht1.fun_add ht2).fun_add hdiv
  have hRHS := hgc.fun_sub hgp
  have heq_ev :
      (fun s ↦ g s j.succ - g s j.castSucc) =ᶠ[nhds s₀]
      fun s ↦ ((∫ v in U s kp..V s j, transitionTimeIntegrand M (modes kp) v) +
        (∫ v in V s j..U s kc, transitionTimeIntegrand M (modes kc) v)) +
        multiSectionHold P M modes (V s) (U s) (uLast s) j / V s j :=
    htime.mono fun s hs ↦
      hs.symm.trans (multiSectionTime_interior P M modes (V s) (U s) (uLast s) hj0 hjlast)
  have huniq := (hLHS.congr_of_eventuallyEq heq_ev).unique hRHS
  have hV_ne := hVj_pos.ne'
  have hden_pV := transitionAccel_sub_resistance_ne_zero M (modes kp) hVj_pos hVj_sup
  have hden_cV := transitionAccel_sub_resistance_ne_zero M (modes kc) hVj_pos hVj_sup
  have hden_pU := transitionAccel_sub_resistance_ne_zero M (modes kp) hUp_pos hUp_sup
  have hden_cU := transitionAccel_sub_resistance_ne_zero M (modes kc) hUc_pos hUc_sup
  dsimp only [kp, kc] at hden_pV hden_cV hden_pU hden_cU huniq
  simp only [transitionTimeIntegrand_def, transitionDistIntegrand_def] at huniq
  field_simp at huniq ⊢
  rw [← sub_eq_zero] at huniq ⊢
  apply mul_left_cancel₀ (mul_ne_zero hden_pV hden_cV)
  rw [mul_zero, ← neg_eq_zero.mpr huniq]
  ring

/-- Final-section speed sensitivity: differentiating the terminal section-$(n-1)$ time constraint
gives $(\xi_{n-1} / V_{n-1}^2) V_{n-1}' = -(g_n' - g_{n-1}') -
\frac{1 - U_{n-2}/V_{n-1}}{A_{n-2}(U_{n-2}) - r(U_{n-2})} U_{n-2}' -
\frac{(1 - u_{\mathrm{last}}/V_{n-1}) K(u_{\mathrm{last}})}{r(u_{\mathrm{last}})
(K(u_{\mathrm{last}}) + r(u_{\mathrm{last}}))} u_{\mathrm{last}}'$ (`2 ≤ n`). -/
theorem multiSectionSpeed_deriv_rel_last {n : ℕ} (hn : 2 ≤ n) (P : TrackPartition n)
    (M : TrainPerformance) (modes : Fin (n - 1) → Bool)
    (V : ℝ → Fin n → ℝ) (U : ℝ → Fin (n - 1) → ℝ) (uLast : ℝ → ℝ)
    (g : ℝ → Fin (n + 1) → ℝ) {Vn' Un' u' gn' gp' s₀ : ℝ}
    (hVn : HasDerivAt (fun s ↦ V s ⟨n - 1, by omega⟩) Vn' s₀)
    (hUn : HasDerivAt (fun s ↦ U s ⟨n - 2, by omega⟩) Un' s₀)
    (hu : HasDerivAt uLast u' s₀)
    (hgp : HasDerivAt (fun s ↦ g s ⟨n - 1, by omega⟩) gp' s₀)
    (hgn : HasDerivAt (fun s ↦ g s ⟨n, by omega⟩) gn' s₀)
    (hVn_pos : 0 < V s₀ ⟨n - 1, by omega⟩) (hVn_sup : V s₀ ⟨n - 1, by omega⟩ < M.vSup)
    (hUn_pos : 0 < U s₀ ⟨n - 2, by omega⟩) (hUn_sup : U s₀ ⟨n - 2, by omega⟩ < M.vSup)
    (hu_pos : 0 < uLast s₀)
    (htime : ∀ᶠ s in nhds s₀,
      multiSectionTime P M modes (V s) (U s) (uLast s) ⟨n - 1, by omega⟩ =
        g s ⟨n, by omega⟩ - g s ⟨n - 1, by omega⟩) :
    (multiSectionHold P M modes (V s₀) (U s₀) (uLast s₀) ⟨n - 1, by omega⟩ /
        (V s₀ ⟨n - 1, by omega⟩) ^ 2) * Vn' =
      -(gn' - gp') -
        ((1 - U s₀ ⟨n - 2, by omega⟩ / V s₀ ⟨n - 1, by omega⟩) /
          (transitionAccel M (modes ⟨n - 2, by omega⟩) (U s₀ ⟨n - 2, by omega⟩) -
            M.resistance (U s₀ ⟨n - 2, by omega⟩))) * Un' -
        ((1 - uLast s₀ / V s₀ ⟨n - 1, by omega⟩) * M.brakingBound (uLast s₀) /
          (M.resistance (uLast s₀) * (M.brakingBound (uLast s₀) + M.resistance (uLast s₀)))) *
          u' := by
  let jl : Fin n := ⟨n - 1, by omega⟩
  let kl : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hhold := hasDerivAt_multiSectionHold_last hn P M modes V U uLast hVn hUn hu
    hVn_pos hVn_sup hUn_pos hUn_sup hu_pos
  have ht1 := hasDerivAt_integral_endpoints' isOpen_Ioo ⟨hUn_pos, hUn_sup⟩
    isOpen_Ioo ⟨hVn_pos, hVn_sup⟩
    (continuousOn_transitionTimeIntegrand M (modes kl))
    (continuousOn_transitionTimeIntegrand M (modes kl))
    (intervalIntegrable_transitionTimeIntegrand M (modes kl) hUn_pos hVn_pos hUn_sup hVn_sup)
    hUn hVn
  have ht2 := hasDerivAt_integral_endpoints' isOpen_Ioi hu_pos isOpen_Ioi hVn_pos
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu_pos hVn_pos) hu hVn
  have ht3 := hasDerivAt_integral_upper' isOpen_Ioi hu_pos
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu_pos.le) hu
  have hdiv := hhold.fun_div hVn hVn_pos.ne'
  have hLHS := ((ht1.fun_add ht2).fun_add ht3).fun_add hdiv
  have hRHS := hgn.fun_sub hgp
  have heq_ev :
      (fun s ↦ g s ⟨n, by omega⟩ - g s ⟨n - 1, by omega⟩) =ᶠ[nhds s₀]
      fun s ↦ (((∫ v in U s kl..V s jl, transitionTimeIntegrand M (modes kl) v) +
        (∫ v in uLast s..V s jl, coastTimeIntegrand M.toTrainResistance v)) +
        (∫ v in (0 : ℝ)..uLast s, brakeTimeIntegrand M v)) +
        multiSectionHold P M modes (V s) (U s) (uLast s) jl / V s jl :=
    htime.mono fun s hs ↦ hs.symm.trans (multiSectionTime_last hn P M modes (V s) (U s) (uLast s))
  have huniq := (hLHS.congr_of_eventuallyEq heq_ev).unique hRHS
  have hV_ne := hVn_pos.ne'
  have hden_AV := transitionAccel_sub_resistance_ne_zero M (modes kl) hVn_pos hVn_sup
  have hden_AU := transitionAccel_sub_resistance_ne_zero M (modes kl) hUn_pos hUn_sup
  have hrV : M.resistance (V s₀ jl) ≠ 0 := (M.resistance_pos hVn_pos).ne'
  have hru : M.resistance (uLast s₀) ≠ 0 := (M.resistance_pos hu_pos).ne'
  have hKu : M.brakingBound (uLast s₀) + M.resistance (uLast s₀) ≠ 0 :=
    (M.brakingBound_add_resistance_pos hu_pos.le).ne'
  dsimp only [jl, kl] at hden_AV hden_AU hrV huniq
  simp only [transitionTimeIntegrand_def, transitionDistIntegrand_def, coastTimeIntegrand_eq,
    coastDistIntegrand_eq, brakeTimeIntegrand_eq, brakeDistIntegrand_eq] at huniq
  field_simp at huniq ⊢
  rw [← sub_eq_zero] at huniq ⊢
  apply mul_left_cancel₀ (mul_ne_zero hrV hden_AV)
  rw [mul_zero, ← neg_eq_zero.mpr huniq]
  ring

end MultiSectionStrategy

end Papers.arxiv_2104_00135
