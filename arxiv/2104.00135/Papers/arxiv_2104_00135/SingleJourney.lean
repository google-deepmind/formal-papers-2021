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

public import Papers.arxiv_2104_00135.SectionProfile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Journey Optimal Strategies, Trajectory Bridges, and Cost-Time Rate Formula

This module formalizes switching-speed monotonicity and bounds, braking-speed differentiability for
quadratic Davis resistance models, single-section rapid-transit and long-haul driving strategies of
optimal type from `arXiv:2104.00135v4`, bridges from `RealisticTrajectory` to rapid-transit and
long-haul distance/time/cost integrals, the fundamental single-journey cost-time rate law
$dJ / dT = -\psi(V)$, and a concrete differentiable curve witness on `class385Train` in Lean under
standard Lean axioms.

## Main declarations

* Switching-speed monotonicity and bounds:
  `Papers.arxiv_2104_00135.TrainResistance.strictMonoOn_switchingSpeed_right`,
  `Papers.arxiv_2104_00135.TrainResistance.switchingSpeed_le_rapidSwitchingSpeed_and_lt`,
  `Papers.arxiv_2104_00135.TrainResistance.switchingSpeed_le_rapidSwitchingSpeed`,
  `Papers.arxiv_2104_00135.TrainResistance.lt_rapidSwitchingSpeed_and_lt`.
* Braking-speed differentiability:
  `Papers.arxiv_2104_00135.hasDerivAt_davisResistance_brakingSpeed`,
  `Papers.arxiv_2104_00135.differentiableAt_davisResistance_brakingSpeed`,
  `Papers.arxiv_2104_00135.differentiableAt_powerLimitedTrain_brakingSpeed`,
  `Papers.arxiv_2104_00135.differentiableAt_class385Train_brakingSpeed`,
  `Papers.arxiv_2104_00135.differentiableAt_altTrain_brakingSpeed`.
* Single-section rapid-transit and long-haul strategies, trajectory bridges, and cost-time rate
  laws:
  `Papers.arxiv_2104_00135.rapidTransitDist`,
  `Papers.arxiv_2104_00135.rapidTransitTime`,
  `Papers.arxiv_2104_00135.rapidTransitCost`,
  `Papers.arxiv_2104_00135.RealisticTrajectory.rapidTransit_dist_time_cost`,
  `Papers.arxiv_2104_00135.hasDerivAt_rapidTransitCost_of_constraints`,
  `Papers.arxiv_2104_00135.hasDerivAt_rapidTransitCost_eq_neg_psi`,
  `Papers.arxiv_2104_00135.longHaulHoldLength`,
  `Papers.arxiv_2104_00135.longHaulTime`,
  `Papers.arxiv_2104_00135.longHaulCost`,
  `Papers.arxiv_2104_00135.RealisticTrajectory.longHaul_time_and_cost`,
  `Papers.arxiv_2104_00135.RealisticTrajectory.optimal_longHaul_time_and_cost`,
  `Papers.arxiv_2104_00135.deriv_longHaulCost_eq_neg_psi_mul_deriv_longHaulTime`,
  `Papers.arxiv_2104_00135.hasDerivAt_longHaulCost_of_time`,
  `Papers.arxiv_2104_00135.class385Train_longHaul_curve_witness`.

## Source correspondence

* `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`):
  * §1.4 (lines 181–240, Eqs. (4)–(13)), Appendix A.1 (lines 1328–1411, Eqs. (59)–(61)):
    `TrainResistance.strictMonoOn_switchingSpeed_right`,
    `TrainResistance.switchingSpeed_le_rapidSwitchingSpeed_and_lt`,
    `TrainResistance.switchingSpeed_le_rapidSwitchingSpeed`,
    `TrainResistance.lt_rapidSwitchingSpeed_and_lt`, `rapidTransitDist`, `rapidTransitTime`,
    `rapidTransitCost`, `RealisticTrajectory.rapidTransit_dist_time_cost`, `longHaulHoldLength`,
    `longHaulTime`, `longHaulCost`, `longHaulHoldLengthWithBrake`, `longHaulTimeWithBrake`,
    `longHaulCostWithBrake`, `RealisticTrajectory.longHaul_time_and_cost`,
    `RealisticTrajectory.optimal_longHaul_time_and_cost`.
  * §1.7 (lines 277–306, Eq. (15)):
    `hasDerivAt_rapidTransitCost`, `hasDerivAt_rapidTransitDist_comp`,
    `hasDerivAt_rapidTransitTime_comp`, `hasDerivAt_rapidTransitCost_of_constraints`,
    `hasDerivAt_rapidTransitCost_eq_neg_psi`, `hasDerivAt_longHaulTime`, `hasDerivAt_longHaulCost`,
    `deriv_longHaulCost_eq_neg_psi_mul_deriv_longHaulTime`, `hasDerivAt_longHaulCost_of_time`,
    `class385Train_longHaul_curve_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_00135

/-! ### Switching-Speed Bounds, Braking Differentiability, and Phase-Integral Derivatives -/

namespace TrainResistance

/-- Strict monotonicity of the switching speed $w \mapsto U_s(v, w)$ on $(v, \infty)$ for any
non-negative base speed $v \ge 0$. -/
theorem strictMonoOn_switchingSpeed_right (R : TrainResistance) {v : ℝ} (hv : 0 ≤ v) :
    StrictMonoOn (R.switchingSpeed v) (Set.Ioi v) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hw₁_lt : v < w₁ := hw₁
  have hw₁_nonneg : 0 ≤ w₁ := hv.trans hw₁_lt.le
  have hw₂_nonneg : 0 ≤ w₂ := hw₁_nonneg.trans hlt.le
  have h1 := (R.lt_switchingSpeed_and_lt hv hw₁_lt).2
  have h2 := (R.lt_switchingSpeed_and_lt hw₁_nonneg hlt).1
  have ha₁ : 0 < R.phiDeriv w₁ - R.phiDeriv v :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv hw₁_nonneg hw₁_lt)
  have ha₁₂ : 0 < R.phiDeriv w₂ - R.phiDeriv w₁ :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hw₁_nonneg hw₂_nonneg hlt)
  have ha₂ : 0 < R.phiDeriv w₂ - R.phiDeriv v := by linarith
  rw [R.switchingSpeed_comm v w₁, R.switchingSpeed_of_ne hw₁_lt.ne', div_lt_iff₀ ha₁] at h1
  rw [R.switchingSpeed_comm w₁ w₂, R.switchingSpeed_of_ne hlt.ne', lt_div_iff₀ ha₁₂] at h2
  rw [R.switchingSpeed_comm v w₁, R.switchingSpeed_comm v w₂,
    R.switchingSpeed_of_ne hw₁_lt.ne', R.switchingSpeed_of_ne (hw₁_lt.trans hlt).ne',
    div_lt_div_iff₀ ha₁ ha₂]
  nlinarith

/-- For $0 \le v < w$ and $U_b(w) \le u < w$, the rapid-transit switching speed satisfies
$U_s(v, w) \le U_s^\dag(u, v, w) < w$. -/
theorem switchingSpeed_le_rapidSwitchingSpeed_and_lt (R : TrainResistance) {u v w : ℝ}
    (hv : 0 ≤ v) (hvw : v < w) (hu_lo : R.brakingSpeed w ≤ u) (hu_hi : u < w) :
    R.switchingSpeed v w ≤ R.rapidSwitchingSpeed u v w ∧ R.rapidSwitchingSpeed u v w < w := by
  have hw : 0 < w := lt_of_le_of_lt hv hvw
  have hwu : 0 < w - u := sub_pos.mpr hu_hi
  have hden_u : 0 < R.phi w / (w - u) - R.phiDeriv v :=
    R.rapidSwitchingSpeed_denom_pos hv hvw hu_lo hu_hi
  have hden_w : 0 < R.phiDeriv w - R.phiDeriv v :=
    sub_pos.mpr (R.strictMonoOn_phiDeriv hv hw.le hvw)
  have hgap_pos : 0 < R.phi w + R.psi v - w * R.phiDeriv v := by
    have hslope := R.strictConvexOn_phi'.deriv_lt_slope hv hw.le hvw (R.differentiableAt_phi hv)
    rw [← phiDeriv_def, slope_def_field, lt_div_iff₀ (sub_pos.mpr hvw)] at hslope
    rw [R.psi_eq_mul_phiDeriv_sub_phi hv]; linarith
  have hrewrite_u : R.rapidSwitchingSpeed u v w =
      w - (R.phi w + R.psi v - w * R.phiDeriv v) / (R.phi w / (w - u) - R.phiDeriv v) := by
    have hq : R.phi w * u / (w - u) = (R.phi w / (w - u)) * w - R.phi w := by
      field_simp [hwu.ne']; ring
    rw [rapidSwitchingSpeed_def, hq, sub_div' hden_u.ne']; ring
  have hrewrite_w : R.switchingSpeed v w =
      w - (R.phi w + R.psi v - w * R.phiDeriv v) / (R.phiDeriv w - R.phiDeriv v) := by
    rw [R.switchingSpeed_comm v w, R.switchingSpeed_of_ne hvw.ne',
      R.psi_eq_mul_phiDeriv_sub_phi hw.le, sub_div' hden_w.ne']; ring
  have hq_ge : R.phiDeriv w ≤ R.phi w / (w - u) := by
    rw [← R.phi_div_sub_brakingSpeed hw]
    exact div_le_div_of_nonneg_left (R.phi_pos hw).le hwu (sub_le_sub_left hu_lo w)
  have hdiv_le : (R.phi w + R.psi v - w * R.phiDeriv v) / (R.phi w / (w - u) - R.phiDeriv v) ≤
      (R.phi w + R.psi v - w * R.phiDeriv v) / (R.phiDeriv w - R.phiDeriv v) :=
    div_le_div_of_nonneg_left hgap_pos.le hden_w (by linarith)
  refine ⟨by rw [hrewrite_w, hrewrite_u]; linarith, ?_⟩
  rw [hrewrite_u]
  linarith [div_pos hgap_pos hden_u]

/-- Lower bound $U_s(v, w) \le U_s^\dag(u, v, w)$ when $0 \le v < w$ and $U_b(w) \le u < w$. -/
theorem switchingSpeed_le_rapidSwitchingSpeed (R : TrainResistance) {u v w : ℝ}
    (hv : 0 ≤ v) (hvw : v < w) (hu_lo : R.brakingSpeed w ≤ u) (hu_hi : u < w) :
    R.switchingSpeed v w ≤ R.rapidSwitchingSpeed u v w :=
  (R.switchingSpeed_le_rapidSwitchingSpeed_and_lt hv hvw hu_lo hu_hi).1

/-- Strict betweenness $v < U_s^\dag(u, v, w) < w$ whenever $0 \le v < w$ and
$U_b(w) \le u < w$. -/
theorem lt_rapidSwitchingSpeed_and_lt (R : TrainResistance) {u v w : ℝ}
    (hv : 0 ≤ v) (hvw : v < w) (hu_lo : R.brakingSpeed w ≤ u) (hu_hi : u < w) :
    v < R.rapidSwitchingSpeed u v w ∧ R.rapidSwitchingSpeed u v w < w := by
  have hb := R.switchingSpeed_le_rapidSwitchingSpeed_and_lt hv hvw hu_lo hu_hi
  exact ⟨(R.lt_switchingSpeed_and_lt hv hvw).1.trans_le hb.1, hb.2⟩

end TrainResistance

/-- Explicit rational derivative formula for the optimal braking speed $U_b(v)$ of the quadratic
Davis resistance model at any positive speed $v > 0$. -/
theorem hasDerivAt_davisResistance_brakingSpeed (r₀ r₁ r₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).brakingSpeed
      ((2 * r₀ * r₁ * v + (6 * r₀ * r₂ + 2 * r₁ ^ 2) * v ^ 2 +
          8 * r₁ * r₂ * v ^ 3 + 6 * r₂ ^ 2 * v ^ 4) /
        (r₀ + 2 * r₁ * v + 3 * r₂ * v ^ 2) ^ 2) v := by
  have hden : r₀ + 2 * r₁ * v + 3 * r₂ * v ^ 2 ≠ 0 := by positivity
  have hev : (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).brakingSpeed =ᶠ[nhds v]
      fun w ↦ (r₁ * w ^ 2 + 2 * r₂ * w ^ 3) / (r₀ + 2 * r₁ * w + 3 * r₂ * w ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with w (hw : 0 < w)
    rw [TrainResistance.brakingSpeed_of_pos _ hw, davisResistance_psi, davisResistance_phiDeriv]
    ring
  have hnum : HasDerivAt (fun w : ℝ ↦ r₁ * w ^ 2 + 2 * r₂ * w ^ 3)
      (2 * r₁ * v + 6 * r₂ * v ^ 2) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ r₁ * w ^ 2) (2 * r₁ * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul r₁ using 1; ring
    have h2 : HasDerivAt (fun w : ℝ ↦ 2 * r₂ * w ^ 3) (6 * r₂ * v ^ 2) v := by
      convert (hasDerivAt_pow 3 v).const_mul (2 * r₂) using 1; ring
    exact h1.fun_add h2
  have hden_d : HasDerivAt (fun w : ℝ ↦ r₀ + 2 * r₁ * w + 3 * r₂ * w ^ 2)
      (2 * r₁ + 6 * r₂ * v) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ r₀ + 2 * r₁ * w) (2 * r₁) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * r₁)).const_add r₀
    have h2 : HasDerivAt (fun w : ℝ ↦ 3 * r₂ * w ^ 2) (6 * r₂ * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (3 * r₂) using 1; ring
    exact h1.fun_add h2
  exact ((hnum.fun_div hden_d hden).congr_of_eventuallyEq hev).congr_deriv (by congr 1; ring)

/-- Differentiability of the optimal braking speed $U_b(v)$ at every positive speed $v > 0$ for the
quadratic Davis resistance model. -/
theorem differentiableAt_davisResistance_brakingSpeed (r₀ r₁ r₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) {v : ℝ} (hv : 0 < v) :
    DifferentiableAt ℝ (davisResistance r₀ r₁ r₂ hr₀ hr₁ hr₂).brakingSpeed v :=
  (hasDerivAt_davisResistance_brakingSpeed r₀ r₁ r₂ hr₀ hr₁ hr₂ hv).differentiableAt

/-- Differentiability of $U_b(v)$ at every positive speed $v > 0$ for `powerLimitedTrain`. -/
theorem differentiableAt_powerLimitedTrain_brakingSpeed (P₀ P₁ Q₀ Q₁ r₀ r₁ r₂ : ℝ)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁)
    (hr₀P₀ : r₀ < P₀) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) {v : ℝ} (hv : 0 < v) :
    DifferentiableAt ℝ
      (powerLimitedTrain P₀ P₁ Q₀ Q₁ r₀ r₁ r₂ hP₀ hP₁ hQ₀ hQ₁ hr₀P₀ hr₀ hr₁ hr₂).brakingSpeed v :=
  differentiableAt_davisResistance_brakingSpeed r₀ r₁ r₂ hr₀ hr₁ hr₂ hv

/-- Differentiability of $U_b(v)$ at every positive speed $v > 0$ for `class385Train`. -/
theorem differentiableAt_class385Train_brakingSpeed {v : ℝ} (hv : 0 < v) :
    DifferentiableAt ℝ class385Train.brakingSpeed v :=
  differentiableAt_powerLimitedTrain_brakingSpeed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv

/-- Differentiability of $U_b(v)$ at every positive speed $v > 0$ for `altTrain`. -/
theorem differentiableAt_altTrain_brakingSpeed {v : ℝ} (hv : 0 < v) :
    DifferentiableAt ℝ altTrain.brakingSpeed v :=
  differentiableAt_powerLimitedTrain_brakingSpeed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv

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

private lemma hasDerivAt_integral_upper {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hmem : b ∈ s) (hcont : ContinuousOn f s)
    (hint : IntervalIntegrable f MeasureTheory.volume a b) :
    HasDerivAt (fun w ↦ ∫ v in a..w, f v) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hint
    ⟨s, hs.mem_nhds hmem, hcont.aestronglyMeasurable hs.measurableSet⟩
    (hcont.continuousAt (hs.mem_nhds hmem))

private lemma hasDerivAt_integral_endpoints {f a b : ℝ → ℝ} {a' b' s₀ : ℝ}
    {sa sb : Set ℝ} (hsa : IsOpen sa) (hmem_a : a s₀ ∈ sa) (hsb : IsOpen sb) (hmem_b : b s₀ ∈ sb)
    (hcont_a : ContinuousOn f sa) (hcont_b : ContinuousOn f sb)
    (hint : IntervalIntegrable f MeasureTheory.volume (a s₀) (b s₀))
    (ha : HasDerivAt a a' s₀) (hb : HasDerivAt b b' s₀) :
    HasDerivAt (fun s ↦ ∫ v in a s..b s, f v) (f (b s₀) * b' - f (a s₀) * a') s₀ := by
  have hca : ContinuousAt f (a s₀) := hcont_a.continuousAt (hsa.mem_nhds hmem_a)
  have hcb : ContinuousAt f (b s₀) := hcont_b.continuousAt (hsb.mem_nhds hmem_b)
  have hfd := intervalIntegral.integral_hasFDerivAt hint
    ⟨sa, hsa.mem_nhds hmem_a, hcont_a.aestronglyMeasurable hsa.measurableSet⟩
    ⟨sb, hsb.mem_nhds hmem_b, hcont_b.aestronglyMeasurable hsb.measurableSet⟩ hca hcb
  have hcomp := (hfd.comp s₀ (ha.prodMk hb)).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Upper-endpoint derivatives of the maximum-acceleration distance, time, and tractive-cost
integrals at any interior speed $v \in (0, V_{\sup})$. -/
theorem hasDerivAt_accel_upper (M : TrainPerformance) {a v : ℝ}
    (ha : 0 ≤ a) (ha_sup : a < M.vSup) (hv : 0 < v) (hv_sup : v < M.vSup) :
    HasDerivAt (fun w ↦ ∫ x in a..w, accelDistIntegrand M x) (accelDistIntegrand M v) v ∧
    HasDerivAt (fun w ↦ ∫ x in a..w, accelTimeIntegrand M x) (accelTimeIntegrand M v) v ∧
    HasDerivAt (fun w ↦ ∫ x in a..w, accelCostIntegrand M x) (accelCostIntegrand M v) v :=
  ⟨hasDerivAt_integral_upper isOpen_Ioo ⟨hv, hv_sup⟩
      ((continuousOn_accelDistIntegrand M).mono Set.Ioo_subset_Ico_self)
      (intervalIntegrable_accelDistIntegrand M ha hv.le ha_sup hv_sup),
    hasDerivAt_integral_upper isOpen_Ioo ⟨hv, hv_sup⟩
      ((continuousOn_accelTimeIntegrand M).mono Set.Ioo_subset_Ico_self)
      (intervalIntegrable_accelTimeIntegrand M ha hv.le ha_sup hv_sup),
    hasDerivAt_integral_upper isOpen_Ioo ⟨hv, hv_sup⟩
      ((continuousOn_accelCostIntegrand M).mono Set.Ioo_subset_Ico_self)
      (intervalIntegrable_accelCostIntegrand M ha hv.le ha_sup hv_sup)⟩

/-! ### Single-Section Rapid-Transit and Long-Haul Optimal Strategies -/

/-- Total distance traversed by a rapid-transit strategy with maximum acceleration from rest to
peak speed $v_{\max}$, coasting from $v_{\max}$ to $u$, and maximum braking from $u$ to rest. -/
noncomputable def rapidTransitDist (M : TrainPerformance) (u vMax : ℝ) : ℝ :=
  (∫ v in 0..vMax, accelDistIntegrand M v) +
    (∫ v in u..vMax, coastDistIntegrand M.toTrainResistance v) +
    (∫ v in 0..u, brakeDistIntegrand M v)

/-- Unfolding lemma for `rapidTransitDist`. -/
theorem rapidTransitDist_def (M : TrainPerformance) (u vMax : ℝ) :
    rapidTransitDist M u vMax =
      (∫ v in 0..vMax, accelDistIntegrand M v) +
        (∫ v in u..vMax, coastDistIntegrand M.toTrainResistance v) +
        (∫ v in 0..u, brakeDistIntegrand M v) := by rfl

/-- Total journey time of a rapid-transit strategy with maximum acceleration from rest to peak
speed $v_{\max}$, coasting from $v_{\max}$ to $u$, and maximum braking from $u$ to rest. -/
noncomputable def rapidTransitTime (M : TrainPerformance) (u vMax : ℝ) : ℝ :=
  (∫ v in 0..vMax, accelTimeIntegrand M v) +
    (∫ v in u..vMax, coastTimeIntegrand M.toTrainResistance v) +
    (∫ v in 0..u, brakeTimeIntegrand M v)

/-- Unfolding lemma for `rapidTransitTime`. -/
theorem rapidTransitTime_def (M : TrainPerformance) (u vMax : ℝ) :
    rapidTransitTime M u vMax =
      (∫ v in 0..vMax, accelTimeIntegrand M v) +
        (∫ v in u..vMax, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in 0..u, brakeTimeIntegrand M v) := by rfl

/-- Total tractive energy cost per unit mass of a rapid-transit strategy reaching peak speed
$v_{\max}$. -/
noncomputable def rapidTransitCost (M : TrainPerformance) (vMax : ℝ) : ℝ :=
  ∫ v in 0..vMax, accelCostIntegrand M v

/-- Unfolding lemma for `rapidTransitCost`. -/
theorem rapidTransitCost_def (M : TrainPerformance) (vMax : ℝ) :
    rapidTransitCost M vMax = ∫ v in 0..vMax, accelCostIntegrand M v := by rfl

/-- Derivative of `rapidTransitCost M` at $v_{\max} \in (0, V_{\sup})$. -/
theorem hasDerivAt_rapidTransitCost (M : TrainPerformance) {vMax : ℝ}
    (hvMax : 0 < vMax) (hvMax_sup : vMax < M.vSup) :
    HasDerivAt (rapidTransitCost M) (accelCostIntegrand M vMax) vMax :=
  (hasDerivAt_accel_upper M le_rfl M.vSup_pos hvMax hvMax_sup).2.2

/-- Exact curve derivative of `rapidTransitDist` along differentiable parameter curves
$(u(T), v_{\max}(T))$. -/
theorem hasDerivAt_rapidTransitDist_comp (M : TrainPerformance) {u vMax : ℝ → ℝ}
    {u' vMax' T₀ : ℝ} (hu : 0 < u T₀) (hvMax : 0 < vMax T₀) (hvMax_sup : vMax T₀ < M.vSup)
    (hdu : HasDerivAt u u' T₀) (hdv : HasDerivAt vMax vMax' T₀) :
    HasDerivAt (fun T ↦ rapidTransitDist M (u T) (vMax T))
      ((accelDistIntegrand M (vMax T₀) + coastDistIntegrand M.toTrainResistance (vMax T₀)) *
          vMax' -
        (coastDistIntegrand M.toTrainResistance (u T₀) - brakeDistIntegrand M (u T₀)) * u')
      T₀ := by
  have ha := ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hvMax hvMax_sup).1).comp T₀ hdv
  have hc := hasDerivAt_integral_endpoints isOpen_Ioi hu isOpen_Ioi hvMax
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (continuousOn_coastDistIntegrand M.toTrainResistance)
    (intervalIntegrable_coastDistIntegrand M.toTrainResistance hu hvMax) hdu hdv
  have hb := (hasDerivAt_integral_upper isOpen_Ioi hu
    ((continuousOn_brakeDistIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeDistIntegrand M le_rfl hu.le)).comp T₀ hdu
  refine ((ha.fun_add hc).fun_add hb).congr_deriv ?_
  ring

/-- Exact curve derivative of `rapidTransitTime` along differentiable parameter curves
$(u(T), v_{\max}(T))$. -/
theorem hasDerivAt_rapidTransitTime_comp (M : TrainPerformance) {u vMax : ℝ → ℝ}
    {u' vMax' T₀ : ℝ} (hu : 0 < u T₀) (hvMax : 0 < vMax T₀) (hvMax_sup : vMax T₀ < M.vSup)
    (hdu : HasDerivAt u u' T₀) (hdv : HasDerivAt vMax vMax' T₀) :
    HasDerivAt (fun T ↦ rapidTransitTime M (u T) (vMax T))
      ((accelTimeIntegrand M (vMax T₀) + coastTimeIntegrand M.toTrainResistance (vMax T₀)) *
          vMax' -
        (coastTimeIntegrand M.toTrainResistance (u T₀) - brakeTimeIntegrand M (u T₀)) * u')
      T₀ := by
  have ha := ((hasDerivAt_accel_upper M le_rfl M.vSup_pos hvMax hvMax_sup).2.1).comp T₀ hdv
  have hc := hasDerivAt_integral_endpoints isOpen_Ioi hu isOpen_Ioi hvMax
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu hvMax) hdu hdv
  have hb := (hasDerivAt_integral_upper isOpen_Ioi hu
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu.le)).comp T₀ hdu
  refine ((ha.fun_add hc).fun_add hb).congr_deriv ?_
  ring

/-- Along any differentiable rapid-transit curve $(u(T), v_{\max}(T))$ maintaining constant
distance $X$ and elapsed time $T$, the cost-time rate satisfies
$dJ / dT = -\varphi(v_{\max}(T_0)) u(T_0) / (v_{\max}(T_0) - u(T_0))$. -/
theorem hasDerivAt_rapidTransitCost_of_constraints (M : TrainPerformance) {u vMax : ℝ → ℝ}
    {u' vMax' X T₀ : ℝ} (hu : 0 < u T₀) (huv : u T₀ < vMax T₀) (hvMax_sup : vMax T₀ < M.vSup)
    (hdu : HasDerivAt u u' T₀) (hdv : HasDerivAt vMax vMax' T₀)
    (hdist : ∀ᶠ T in nhds T₀, rapidTransitDist M (u T) (vMax T) = X)
    (htime : ∀ᶠ T in nhds T₀, rapidTransitTime M (u T) (vMax T) = T) :
    HasDerivAt (fun T ↦ rapidTransitCost M (vMax T))
      (-(M.phi (vMax T₀) * u T₀ / (vMax T₀ - u T₀))) T₀ := by
  have hvMax : 0 < vMax T₀ := hu.trans huv
  have hd_zero :
      (accelDistIntegrand M (vMax T₀) + coastDistIntegrand M.toTrainResistance (vMax T₀)) *
          vMax' -
        (coastDistIntegrand M.toTrainResistance (u T₀) - brakeDistIntegrand M (u T₀)) * u' =
        0 :=
    (hasDerivAt_rapidTransitDist_comp M hu hvMax hvMax_sup hdu hdv).unique
      ((hasDerivAt_const T₀ X).congr_of_eventuallyEq hdist)
  have ht_one :
      (accelTimeIntegrand M (vMax T₀) + coastTimeIntegrand M.toTrainResistance (vMax T₀)) *
          vMax' -
        (coastTimeIntegrand M.toTrainResistance (u T₀) - brakeTimeIntegrand M (u T₀)) * u' =
        1 :=
    (hasDerivAt_rapidTransitTime_comp M hu hvMax hvMax_sup hdu hdv).unique
      ((hasDerivAt_id T₀).congr_of_eventuallyEq htime)
  have hcomb :
      (vMax T₀ - u T₀) *
          (accelTimeIntegrand M (vMax T₀) + coastTimeIntegrand M.toTrainResistance (vMax T₀)) *
          vMax' = -u T₀ := by
    rw [accelDistIntegrand_eq_mul, coastDistIntegrand_eq_mul, coastDistIntegrand_eq_mul,
      brakeDistIntegrand_eq_mul] at hd_zero
    linear_combination hd_zero - u T₀ * ht_one
  have hr : M.resistance (vMax T₀) ≠ 0 := (M.resistance_pos hvMax).ne'
  have hHr : M.tractionBound (vMax T₀) - M.resistance (vMax T₀) ≠ 0 :=
    (M.tractionBound_sub_resistance_pos hvMax.le hvMax_sup).ne'
  have hvu : vMax T₀ - u T₀ ≠ 0 := (sub_pos.mpr huv).ne'
  have hcost_val : accelCostIntegrand M (vMax T₀) * vMax' =
      -(M.phi (vMax T₀) * u T₀ / (vMax T₀ - u T₀)) := by
    have hfac : accelCostIntegrand M (vMax T₀) =
        M.phi (vMax T₀) *
          (accelTimeIntegrand M (vMax T₀) + coastTimeIntegrand M.toTrainResistance (vMax T₀)) := by
      simp only [accelCostIntegrand_def, accelTimeIntegrand_def, coastTimeIntegrand_def,
        TrainResistance.phi_def]
      field_simp
      ring
    calc accelCostIntegrand M (vMax T₀) * vMax'
        = (M.phi (vMax T₀) / (vMax T₀ - u T₀)) *
            ((vMax T₀ - u T₀) *
              (accelTimeIntegrand M (vMax T₀) +
                coastTimeIntegrand M.toTrainResistance (vMax T₀)) * vMax') := by
          rw [hfac]; field_simp [hvu]
      _ = (M.phi (vMax T₀) / (vMax T₀ - u T₀)) * (-u T₀) := by rw [hcomb]
      _ = -(M.phi (vMax T₀) * u T₀ / (vMax T₀ - u T₀)) := by ring
  exact ((hasDerivAt_rapidTransitCost M hvMax hvMax_sup).comp T₀ hdv).congr_deriv hcost_val

/-- Rapid-transit cost-time rate law $dJ / dT = -\psi(V)$ at the optimal rapid-transit driving
speed $V$ satisfying $\psi(V) = \varphi(v_{\max}(T_0)) u(T_0) / (v_{\max}(T_0) - u(T_0))$. -/
theorem hasDerivAt_rapidTransitCost_eq_neg_psi (M : TrainPerformance) {u vMax : ℝ → ℝ}
    {u' vMax' V X T₀ : ℝ} (hu : 0 < u T₀) (huv : u T₀ < vMax T₀) (hvMax_sup : vMax T₀ < M.vSup)
    (hdu : HasDerivAt u u' T₀) (hdv : HasDerivAt vMax vMax' T₀)
    (hdist : ∀ᶠ T in nhds T₀, rapidTransitDist M (u T) (vMax T) = X)
    (htime : ∀ᶠ T in nhds T₀, rapidTransitTime M (u T) (vMax T) = T)
    (hpsi : M.psi V = M.phi (vMax T₀) * u T₀ / (vMax T₀ - u T₀)) :
    HasDerivAt (fun T ↦ rapidTransitCost M (vMax T)) (-M.psi V) T₀ := by
  rw [hpsi]
  exact hasDerivAt_rapidTransitCost_of_constraints M hu huv hvMax_sup hdu hdv hdist htime

/-- Speedhold segment length $\xi(V)$ of a long-haul strategy over track length $X$ at driving
speed $V$ using the optimal braking speed $U_b(V)$. -/
noncomputable def longHaulHoldLength (M : TrainPerformance) (X V : ℝ) : ℝ :=
  X - ((∫ v in 0..V, accelDistIntegrand M v) +
    (∫ v in M.brakingSpeed V..V, coastDistIntegrand M.toTrainResistance v) +
    (∫ v in 0..M.brakingSpeed V, brakeDistIntegrand M v))

/-- Unfolding lemma for `longHaulHoldLength`. -/
theorem longHaulHoldLength_def (M : TrainPerformance) (X V : ℝ) :
    longHaulHoldLength M X V =
      X - ((∫ v in 0..V, accelDistIntegrand M v) +
        (∫ v in M.brakingSpeed V..V, coastDistIntegrand M.toTrainResistance v) +
        (∫ v in 0..M.brakingSpeed V, brakeDistIntegrand M v)) := by rfl

/-- Total journey time of a long-haul strategy over track length $X$ at speedhold speed $V$. -/
noncomputable def longHaulTime (M : TrainPerformance) (X V : ℝ) : ℝ :=
  (∫ v in 0..V, accelTimeIntegrand M v) +
    longHaulHoldLength M X V / V +
    (∫ v in M.brakingSpeed V..V, coastTimeIntegrand M.toTrainResistance v) +
    (∫ v in 0..M.brakingSpeed V, brakeTimeIntegrand M v)

/-- Unfolding lemma for `longHaulTime`. -/
theorem longHaulTime_def (M : TrainPerformance) (X V : ℝ) :
    longHaulTime M X V =
      (∫ v in 0..V, accelTimeIntegrand M v) +
        longHaulHoldLength M X V / V +
        (∫ v in M.brakingSpeed V..V, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in 0..M.brakingSpeed V, brakeTimeIntegrand M v) := by rfl

/-- Total tractive energy cost per unit mass of a long-haul strategy over track length $X$ at
speedhold speed $V$. -/
noncomputable def longHaulCost (M : TrainPerformance) (X V : ℝ) : ℝ :=
  (∫ v in 0..V, accelCostIntegrand M v) + M.resistance V * longHaulHoldLength M X V

/-- Unfolding lemma for `longHaulCost`. -/
theorem longHaulCost_def (M : TrainPerformance) (X V : ℝ) :
    longHaulCost M X V =
      (∫ v in 0..V, accelCostIntegrand M v) + M.resistance V * longHaulHoldLength M X V := by rfl

/-- Parameterized long-haul speedhold length $\xi(u, V)$ with explicit braking-switch speed $u$. -/
noncomputable def longHaulHoldLengthWithBrake (M : TrainPerformance) (X u V : ℝ) : ℝ :=
  X - ((∫ v in 0..V, accelDistIntegrand M v) +
    (∫ v in u..V, coastDistIntegrand M.toTrainResistance v) +
    (∫ v in 0..u, brakeDistIntegrand M v))

/-- Unfolding lemma for `longHaulHoldLengthWithBrake`. -/
theorem longHaulHoldLengthWithBrake_def (M : TrainPerformance) (X u V : ℝ) :
    longHaulHoldLengthWithBrake M X u V =
      X - ((∫ v in 0..V, accelDistIntegrand M v) +
        (∫ v in u..V, coastDistIntegrand M.toTrainResistance v) +
        (∫ v in 0..u, brakeDistIntegrand M v)) := by rfl

/-- Parameterized long-haul journey time with explicit braking-switch speed $u$. -/
noncomputable def longHaulTimeWithBrake (M : TrainPerformance) (X u V : ℝ) : ℝ :=
  (∫ v in 0..V, accelTimeIntegrand M v) +
    longHaulHoldLengthWithBrake M X u V / V +
    (∫ v in u..V, coastTimeIntegrand M.toTrainResistance v) +
    (∫ v in 0..u, brakeTimeIntegrand M v)

/-- Unfolding lemma for `longHaulTimeWithBrake`. -/
theorem longHaulTimeWithBrake_def (M : TrainPerformance) (X u V : ℝ) :
    longHaulTimeWithBrake M X u V =
      (∫ v in 0..V, accelTimeIntegrand M v) +
        longHaulHoldLengthWithBrake M X u V / V +
        (∫ v in u..V, coastTimeIntegrand M.toTrainResistance v) +
        (∫ v in 0..u, brakeTimeIntegrand M v) := by rfl

/-- Parameterized long-haul tractive cost with explicit braking-switch speed $u$. -/
noncomputable def longHaulCostWithBrake (M : TrainPerformance) (X u V : ℝ) : ℝ :=
  (∫ v in 0..V, accelCostIntegrand M v) + M.resistance V * longHaulHoldLengthWithBrake M X u V

/-- Unfolding lemma for `longHaulCostWithBrake`. -/
theorem longHaulCostWithBrake_def (M : TrainPerformance) (X u V : ℝ) :
    longHaulCostWithBrake M X u V =
      (∫ v in 0..V, accelCostIntegrand M v) +
        M.resistance V * longHaulHoldLengthWithBrake M X u V := by rfl

@[simp, grind =]
theorem longHaulHoldLengthWithBrake_brakingSpeed (M : TrainPerformance) (X V : ℝ) :
    longHaulHoldLengthWithBrake M X (M.brakingSpeed V) V = longHaulHoldLength M X V := by rfl

@[simp, grind =]
theorem longHaulTimeWithBrake_brakingSpeed (M : TrainPerformance) (X V : ℝ) :
    longHaulTimeWithBrake M X (M.brakingSpeed V) V = longHaulTime M X V := by rfl

@[simp, grind =]
theorem longHaulCostWithBrake_brakingSpeed (M : TrainPerformance) (X V : ℝ) :
    longHaulCostWithBrake M X (M.brakingSpeed V) V = longHaulCost M X V := by rfl

/-- Curve derivative of `longHaulHoldLengthWithBrake` along differentiable $(u(s), V(s))$. -/
theorem hasDerivAt_longHaulHoldLengthWithBrake_comp (M : TrainPerformance) (X : ℝ)
    {u V : ℝ → ℝ} {u' V' s₀ : ℝ} (hu : 0 < u s₀) (hV : 0 < V s₀) (hV_sup : V s₀ < M.vSup)
    (hdu : HasDerivAt u u' s₀) (hdV : HasDerivAt V V' s₀) :
    HasDerivAt (fun s ↦ longHaulHoldLengthWithBrake M X (u s) (V s))
      (-((accelDistIntegrand M (V s₀) + coastDistIntegrand M.toTrainResistance (V s₀)) * V' -
        (coastDistIntegrand M.toTrainResistance (u s₀) - brakeDistIntegrand M (u s₀)) * u'))
      s₀ := by
  have hd_dist : HasDerivAt (fun s ↦ rapidTransitDist M (u s) (V s))
      ((accelDistIntegrand M (V s₀) + coastDistIntegrand M.toTrainResistance (V s₀)) * V' -
        (coastDistIntegrand M.toTrainResistance (u s₀) - brakeDistIntegrand M (u s₀)) * u')
      s₀ := hasDerivAt_rapidTransitDist_comp M hu hV hV_sup hdu hdV
  exact ((hasDerivAt_const s₀ X).fun_sub hd_dist).congr_deriv (by ring)

/-- Exact partial derivative of `longHaulTimeWithBrake` with respect to driving speed $V$ for
fixed braking speed $u$: $-\xi(u, V) / V^2$. -/
theorem hasDerivAt_longHaulTimeWithBrake_V (M : TrainPerformance) (X : ℝ) {u V : ℝ}
    (hu : 0 < u) (hV : 0 < V) (hV_sup : V < M.vSup) :
    HasDerivAt (fun w ↦ longHaulTimeWithBrake M X u w)
      (-longHaulHoldLengthWithBrake M X u V / V ^ 2) V := by
  have hhold := hasDerivAt_longHaulHoldLengthWithBrake_comp M X hu hV hV_sup
    (hasDerivAt_const V u) (hasDerivAt_id' V)
  have hdiv : HasDerivAt (fun w ↦ longHaulHoldLengthWithBrake M X u w / w)
      ((-(accelDistIntegrand M V + coastDistIntegrand M.toTrainResistance V) * V -
        longHaulHoldLengthWithBrake M X u V * 1) / V ^ 2) V :=
    (hhold.congr_deriv (by ring)).fun_div (hasDerivAt_id' V) hV.ne'
  have ha := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV hV_sup).2.1
  have hc := hasDerivAt_integral_upper isOpen_Ioi hV
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu hV)
  have hb := hasDerivAt_const V (∫ v in 0..u, brakeTimeIntegrand M v)
  refine (((ha.fun_add hdiv).fun_add hc).fun_add hb).congr_deriv ?_
  rw [accelDistIntegrand_eq_mul, coastDistIntegrand_eq_mul]
  field_simp [hV.ne']
  ring

/-- Exact partial derivative of `longHaulCostWithBrake` with respect to driving speed $V$ for
fixed braking speed $u$: $r'(V) \xi(u, V)$. -/
theorem hasDerivAt_longHaulCostWithBrake_V (M : TrainPerformance) (X : ℝ) {u V : ℝ}
    (hu : 0 < u) (hV : 0 < V) (hV_sup : V < M.vSup) :
    HasDerivAt (fun w ↦ longHaulCostWithBrake M X u w)
      (deriv M.resistance V * longHaulHoldLengthWithBrake M X u V) V := by
  have ha := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV hV_sup).2.2
  have hres := (M.differentiableOn_resistance V hV.le).hasDerivAt
  have hhold := hasDerivAt_longHaulHoldLengthWithBrake_comp M X hu hV hV_sup
    (hasDerivAt_const V u) (hasDerivAt_id' V)
  have hprod := hres.fun_mul hhold
  refine (ha.fun_add hprod).congr_deriv ?_
  have hcancel : accelCostIntegrand M V -
      M.resistance V * (accelDistIntegrand M V + coastDistIntegrand M.toTrainResistance V) = 0 := by
    have hr : M.resistance V ≠ 0 := (M.resistance_pos hV).ne'
    have hHr : M.tractionBound V - M.resistance V ≠ 0 :=
      (M.tractionBound_sub_resistance_pos hV.le hV_sup).ne'
    simp only [accelCostIntegrand_def, accelDistIntegrand_def, coastDistIntegrand_def]
    field_simp
    ring
  linarith

/-- Exact derivative of `longHaulTime M X` at $V \in (0, V_{\sup})$ when `M.brakingSpeed` is
differentiable at $V$. -/
theorem hasDerivAt_longHaulTime (M : TrainPerformance) (X : ℝ) {V u' : ℝ}
    (hV : 0 < V) (hV_sup : V < M.vSup) (hdu : HasDerivAt M.brakingSpeed u' V) :
    HasDerivAt (longHaulTime M X)
      (-longHaulHoldLength M X V / V ^ 2 +
        (M.brakingSpeed V / V - 1) *
          (1 / M.resistance (M.brakingSpeed V) -
            1 / (M.brakingBound (M.brakingSpeed V) + M.resistance (M.brakingSpeed V))) * u')
      V := by
  have hu : 0 < M.brakingSpeed V := M.brakingSpeed_pos hV
  have hhold := hasDerivAt_longHaulHoldLengthWithBrake_comp M X hu hV hV_sup hdu (hasDerivAt_id' V)
  have hdiv := hhold.fun_div (hasDerivAt_id' V) hV.ne'
  have ha := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV hV_sup).2.1
  have hc := hasDerivAt_integral_endpoints isOpen_Ioi hu isOpen_Ioi hV
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (continuousOn_coastTimeIntegrand M.toTrainResistance)
    (intervalIntegrable_coastTimeIntegrand M.toTrainResistance hu hV) hdu (hasDerivAt_id' V)
  have hb := (hasDerivAt_integral_upper isOpen_Ioi hu
    ((continuousOn_brakeTimeIntegrand M).mono Set.Ioi_subset_Ici_self)
    (intervalIntegrable_brakeTimeIntegrand M le_rfl hu.le)).comp V hdu
  refine (((ha.fun_add hdiv).fun_add hc).fun_add hb).congr_deriv ?_
  change accelTimeIntegrand M V +
      (-((accelDistIntegrand M V + coastDistIntegrand M.toTrainResistance V) * 1 -
          (coastDistIntegrand M.toTrainResistance (M.brakingSpeed V) -
            brakeDistIntegrand M (M.brakingSpeed V)) * u') * V -
        longHaulHoldLengthWithBrake M X (M.brakingSpeed V) V * 1) / V ^ 2 +
      (coastTimeIntegrand M.toTrainResistance V * 1 -
        coastTimeIntegrand M.toTrainResistance (M.brakingSpeed V) * u') +
      brakeTimeIntegrand M (M.brakingSpeed V) * u' = _
  rw [longHaulHoldLengthWithBrake_brakingSpeed, accelDistIntegrand_eq_mul,
    coastDistIntegrand_eq_mul, coastDistIntegrand_eq_mul, brakeDistIntegrand_eq_mul]
  simp only [coastTimeIntegrand_def, brakeTimeIntegrand_def, mul_one]
  field_simp [hV.ne']
  ring

/-- Exact derivative of `longHaulCost M X` at $V \in (0, V_{\sup})$ when `M.brakingSpeed` is
differentiable at $V$. -/
theorem hasDerivAt_longHaulCost (M : TrainPerformance) (X : ℝ) {V u' : ℝ}
    (hV : 0 < V) (hV_sup : V < M.vSup) (hdu : HasDerivAt M.brakingSpeed u' V) :
    HasDerivAt (longHaulCost M X)
      (deriv M.resistance V * longHaulHoldLength M X V +
        M.resistance V * M.brakingSpeed V *
          (1 / M.resistance (M.brakingSpeed V) -
            1 / (M.brakingBound (M.brakingSpeed V) + M.resistance (M.brakingSpeed V))) * u')
      V := by
  have hu : 0 < M.brakingSpeed V := M.brakingSpeed_pos hV
  have ha := (hasDerivAt_accel_upper M le_rfl M.vSup_pos hV hV_sup).2.2
  have hres := (M.differentiableOn_resistance V hV.le).hasDerivAt
  have hhold := hasDerivAt_longHaulHoldLengthWithBrake_comp M X hu hV hV_sup hdu (hasDerivAt_id' V)
  have hprod := hres.fun_mul hhold
  refine (ha.fun_add hprod).congr_deriv ?_
  change accelCostIntegrand M V +
      (deriv M.resistance V * longHaulHoldLengthWithBrake M X (M.brakingSpeed V) V +
        M.resistance V *
          -((accelDistIntegrand M V + coastDistIntegrand M.toTrainResistance V) * 1 -
            (coastDistIntegrand M.toTrainResistance (M.brakingSpeed V) -
              brakeDistIntegrand M (M.brakingSpeed V)) * u')) = _
  rw [longHaulHoldLengthWithBrake_brakingSpeed]
  have hcancel : accelCostIntegrand M V -
      M.resistance V * (accelDistIntegrand M V + coastDistIntegrand M.toTrainResistance V) = 0 := by
    have hr : M.resistance V ≠ 0 := (M.resistance_pos hV).ne'
    have hHr : M.tractionBound V - M.resistance V ≠ 0 :=
      (M.tractionBound_sub_resistance_pos hV.le hV_sup).ne'
    simp only [accelCostIntegrand_def, accelDistIntegrand_def, coastDistIntegrand_def]
    field_simp
    ring
  rw [coastDistIntegrand_eq_mul M.toTrainResistance (M.brakingSpeed V),
    brakeDistIntegrand_eq_mul M (M.brakingSpeed V)]
  simp only [coastTimeIntegrand_def, brakeTimeIntegrand_def, one_div]
  linear_combination hcancel

/-- Chain-rule ratio identity $J'(V) = -\psi(V) T'(V)$ for the long-haul cost and journey-time
functions whenever $0 < V < V_{\sup}$ and `M.brakingSpeed` is differentiable at $V$. -/
theorem deriv_longHaulCost_eq_neg_psi_mul_deriv_longHaulTime (M : TrainPerformance) (X : ℝ)
    {V : ℝ} (hV : 0 < V) (hV_sup : V < M.vSup) (hdiff : DifferentiableAt ℝ M.brakingSpeed V) :
    deriv (longHaulCost M X) V = -M.psi V * deriv (longHaulTime M X) V := by
  have hT := (hasDerivAt_longHaulTime M X hV hV_sup hdiff.hasDerivAt).deriv
  have hJ := (hasDerivAt_longHaulCost M X hV hV_sup hdiff.hasDerivAt).deriv
  rw [hJ, hT]
  set Δ := 1 / M.resistance (M.brakingSpeed V) -
    1 / (M.brakingBound (M.brakingSpeed V) + M.resistance (M.brakingSpeed V))
  set u' := deriv M.brakingSpeed V
  have hhold_cancel :
      deriv M.resistance V * longHaulHoldLength M X V +
        M.psi V * (-longHaulHoldLength M X V / V ^ 2) = 0 := by
    rw [TrainResistance.psi_def]
    field_simp [hV.ne']
    ring
  have hopt_cancel :
      M.resistance V * M.brakingSpeed V +
        M.psi V * (M.brakingSpeed V / V - 1) = 0 := by
    have h1 := M.phiDeriv_mul_brakingSpeed_sub_psi hV
    have h2 := M.phi_add_psi hV.le
    rw [TrainResistance.phi_def] at h2
    have h3 : V * (M.resistance V * M.brakingSpeed V + M.psi V * (M.brakingSpeed V / V - 1)) =
        0 := by
      field_simp [hV.ne']
      linear_combination M.brakingSpeed V * h2 + V * h1
    exact (mul_eq_zero.mp h3).resolve_left hV.ne'
  linear_combination hhold_cancel + Δ * u' * hopt_cancel

/-- Long-haul cost-time rate law $dJ / dT = -\psi(V(T_0))$ along any differentiable driving-speed
curve $V(T)$ maintaining the long-haul time constraint `longHaulTime M X (V T) = T` near $T_0$. -/
theorem hasDerivAt_longHaulCost_of_time (M : TrainPerformance) (X : ℝ) {V : ℝ → ℝ}
    {V' T₀ : ℝ} (hV : 0 < V T₀) (hV_sup : V T₀ < M.vSup)
    (hdiff_u : DifferentiableAt ℝ M.brakingSpeed (V T₀)) (hdV : HasDerivAt V V' T₀)
    (htime : ∀ᶠ T in nhds T₀, longHaulTime M X (V T) = T) :
    HasDerivAt (fun T ↦ longHaulCost M X (V T)) (-M.psi (V T₀)) T₀ := by
  have hdT_V := hasDerivAt_longHaulTime M X hV hV_sup hdiff_u.hasDerivAt
  have hdJ_V := hasDerivAt_longHaulCost M X hV hV_sup hdiff_u.hasDerivAt
  have hcomp_T := hdT_V.comp T₀ hdV
  have hcomp_J := hdJ_V.comp T₀ hdV
  have h1 : deriv (longHaulTime M X) (V T₀) * V' = 1 := by
    rw [hdT_V.deriv]
    exact hcomp_T.unique ((hasDerivAt_id T₀).congr_of_eventuallyEq htime)
  have hratio := deriv_longHaulCost_eq_neg_psi_mul_deriv_longHaulTime M X hV hV_sup hdiff_u
  refine hcomp_J.congr_deriv ?_
  rw [← hdJ_V.deriv, hratio, mul_assoc, h1, mul_one]

/-! ### Bridges from `RealisticTrajectory` and Concrete Class 385 Curve Witness -/

/-- Any stop-to-stop `RealisticTrajectory M 0 0 X` executing maximum acceleration on $(0, x_1)$,
coasting on $(x_1, x_2)$, and maximum braking on $(x_2, X)$ with peak speed $v_{\max}$ at $x_1$ and
braking-onset speed $u$ at $x_2$ realizes `rapidTransitDist`, `rapidTransitTime`, and
`rapidTransitCost`. -/
theorem RealisticTrajectory.rapidTransit_dist_time_cost {M : TrainPerformance}
    {X x₁ x₂ u vMax : ℝ} (T : RealisticTrajectory M 0 0 X)
    (hx₀₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂X : x₂ ≤ X)
    (hv₀ : T.speed 0 = 0) (hv₁ : T.speed x₁ = vMax) (hv₂ : T.speed x₂ = u) (hvX : T.speed X = 0)
    (hsup : ∀ x ∈ Set.Icc 0 x₁, T.speed x < M.vSup)
    (hcoast_pos : ∀ x ∈ Set.Icc x₁ x₂, 0 < T.speed x)
    (hacc : ∀ x ∈ Set.Ioo 0 x₁ \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hcoast : ∀ x ∈ Set.Ioo x₁ x₂ \ (T.switchingPoints : Set ℝ), T.control x = 0)
    (hbrake : ∀ x ∈ Set.Ioo x₂ X \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    X = rapidTransitDist M u vMax ∧
      T.elapsed X - T.elapsed 0 = rapidTransitTime M u vMax ∧
      tractiveCost T.control 0 X = rapidTransitCost M vMax := by
  have hd₁ := dist_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans hx₂X) hacc hsup
  have hd₂ := dist_eq_integral_of_coast T hx₀₁ hx₁₂ hx₂X hcoast hcoast_pos
  have hd₃ := dist_eq_integral_of_maxBrake T (hx₀₁.trans hx₁₂) hx₂X le_rfl hbrake
  have ht₁ := elapsed_sub_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans hx₂X) hacc hsup
  have ht₂ := elapsed_sub_eq_integral_of_coast T hx₀₁ hx₁₂ hx₂X hcoast hcoast_pos
  have ht₃ := elapsed_sub_eq_integral_of_maxBrake T (hx₀₁.trans hx₁₂) hx₂X le_rfl hbrake
  have hc₁ := tractiveCost_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans hx₂X) hacc hsup
  have hc₂ := tractiveCost_eq_zero_of_coast T hx₁₂ hcoast
  have hc₃ := tractiveCost_eq_zero_of_maxBrake T (hx₀₁.trans hx₁₂) hx₂X le_rfl hbrake
  have hint₁ := intervalIntegrable_max_control_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans hx₂X) hacc
  have hint₂ := intervalIntegrable_max_of_nonpos_off_finset T.switchingPoints (u := T.control) hx₁₂
    fun x hx ↦ (hcoast x hx).le
  have hint₃ := intervalIntegrable_max_of_nonpos_off_finset T.switchingPoints (u := T.control) hx₂X
    fun x hx ↦ by
      have hx₀ : x ∈ Set.Ioo 0 X := ⟨lt_of_le_of_lt (hx₀₁.trans hx₁₂) hx.1.1, hx.1.2⟩
      rw [hbrake x hx]; linarith [M.brakingBound_pos (T.speed_pos x hx₀).le]
  have hadj₁₂ := tractiveCost_add_adjacent hint₁ hint₂
  have hadj₁₃ := tractiveCost_add_adjacent (hint₁.trans hint₂) hint₃
  rw [hv₀, hv₁] at hd₁ ht₁ hc₁
  rw [hv₁, hv₂] at hd₂ ht₂
  rw [hv₂, hvX] at hd₃ ht₃
  refine ⟨?_, ?_, ?_⟩
  · rw [rapidTransitDist_def]; linarith
  · rw [rapidTransitTime_def]; linarith
  · rw [rapidTransitCost_def]; linarith

/-- Any stop-to-stop `RealisticTrajectory M 0 0 X` executing maximum acceleration on $(0, x_1)$,
speedhold at $V > 0$ on $(x_1, x_2)$, coasting on $(x_2, x_3)$, and maximum braking on $(x_3, X)$
with braking-onset speed $u$ at $x_3$ satisfies `x₂ - x₁ = longHaulHoldLengthWithBrake M X u V`,
`T.elapsed X - T.elapsed 0 = longHaulTimeWithBrake M X u V`, and
`tractiveCost T.control 0 X = longHaulCostWithBrake M X u V`. -/
theorem RealisticTrajectory.longHaul_time_and_cost {M : TrainPerformance}
    {X x₁ x₂ x₃ u V : ℝ} (T : RealisticTrajectory M 0 0 X)
    (hx₀₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃X : x₃ ≤ X)
    (hv₀ : T.speed 0 = 0) (hv₁ : T.speed x₁ = V) (hv₂ : T.speed x₂ = V)
    (hv₃ : T.speed x₃ = u) (hvX : T.speed X = 0) (hV : 0 < V)
    (hsup : ∀ x ∈ Set.Icc 0 x₁, T.speed x < M.vSup)
    (hcoast_pos : ∀ x ∈ Set.Icc x₂ x₃, 0 < T.speed x)
    (hacc : ∀ x ∈ Set.Ioo 0 x₁ \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hhold : ∀ x ∈ Set.Ioo x₁ x₂, T.speed x = V)
    (hcoast : ∀ x ∈ Set.Ioo x₂ x₃ \ (T.switchingPoints : Set ℝ), T.control x = 0)
    (hbrake : ∀ x ∈ Set.Ioo x₃ X \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    x₂ - x₁ = longHaulHoldLengthWithBrake M X u V ∧
      T.elapsed X - T.elapsed 0 = longHaulTimeWithBrake M X u V ∧
      tractiveCost T.control 0 X = longHaulCostWithBrake M X u V := by
  have hd₁ := dist_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans (hx₂₃.trans hx₃X)) hacc hsup
  have hd₃ := dist_eq_integral_of_coast T (hx₀₁.trans hx₁₂) hx₂₃ hx₃X hcoast hcoast_pos
  have hd₄ := dist_eq_integral_of_maxBrake T (hx₀₁.trans (hx₁₂.trans hx₂₃)) hx₃X le_rfl hbrake
  have ht₁ :=
    elapsed_sub_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans (hx₂₃.trans hx₃X)) hacc hsup
  have ht₂ := elapsed_sub_of_speedhold T hx₀₁ hx₁₂ (hx₂₃.trans hx₃X) hV hhold
  have ht₃ := elapsed_sub_eq_integral_of_coast T (hx₀₁.trans hx₁₂) hx₂₃ hx₃X hcoast hcoast_pos
  have ht₄ :=
    elapsed_sub_eq_integral_of_maxBrake T (hx₀₁.trans (hx₁₂.trans hx₂₃)) hx₃X le_rfl hbrake
  have hc₁ :=
    tractiveCost_eq_integral_of_maxAccel T le_rfl hx₀₁ (hx₁₂.trans (hx₂₃.trans hx₃X)) hacc hsup
  have hc₂ := tractiveCost_of_speedhold T hx₀₁ hx₁₂ (hx₂₃.trans hx₃X) hV hhold
  have hc₃ := tractiveCost_eq_zero_of_coast T hx₂₃ hcoast
  have hc₄ := tractiveCost_eq_zero_of_maxBrake T (hx₀₁.trans (hx₁₂.trans hx₂₃)) hx₃X le_rfl hbrake
  have hint₁ := intervalIntegrable_max_control_of_maxAccel T le_rfl hx₀₁
    (hx₁₂.trans (hx₂₃.trans hx₃X)) hacc
  have hint₂ := intervalIntegrable_max_control_of_speedhold T hx₀₁ hx₁₂ (hx₂₃.trans hx₃X) hV hhold
  have hint₃ := intervalIntegrable_max_of_nonpos_off_finset T.switchingPoints (u := T.control) hx₂₃
    fun x hx ↦ (hcoast x hx).le
  have hint₄ := intervalIntegrable_max_of_nonpos_off_finset T.switchingPoints (u := T.control) hx₃X
    fun x hx ↦ by
      have hx₀ : x ∈ Set.Ioo 0 X :=
        ⟨lt_of_le_of_lt (hx₀₁.trans (hx₁₂.trans hx₂₃)) hx.1.1, hx.1.2⟩
      rw [hbrake x hx]; linarith [M.brakingBound_pos (T.speed_pos x hx₀).le]
  have hadj₁₂ := tractiveCost_add_adjacent hint₁ hint₂
  have hadj₁₃ := tractiveCost_add_adjacent (hint₁.trans hint₂) hint₃
  have hadj₁₄ := tractiveCost_add_adjacent ((hint₁.trans hint₂).trans hint₃) hint₄
  rw [hv₀, hv₁] at hd₁ ht₁ hc₁
  rw [hv₂, hv₃] at hd₃ ht₃
  rw [hv₃, hvX] at hd₄ ht₄
  have hlen : x₂ - x₁ = longHaulHoldLengthWithBrake M X u V := by
    rw [longHaulHoldLengthWithBrake_def]; linarith
  refine ⟨hlen, ?_, ?_⟩
  · rw [longHaulTimeWithBrake_def, ← hlen, ← ht₂]; linarith
  · rw [longHaulCostWithBrake_def, ← hlen]; linarith

/-- Specialization of `RealisticTrajectory.longHaul_time_and_cost` to the optimal braking-switch
speed $u = U_b(V)$, directly yielding `longHaulHoldLength`, `longHaulTime`, and `longHaulCost`. -/
theorem RealisticTrajectory.optimal_longHaul_time_and_cost {M : TrainPerformance}
    {X x₁ x₂ x₃ V : ℝ} (T : RealisticTrajectory M 0 0 X)
    (hx₀₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃X : x₃ ≤ X)
    (hv₀ : T.speed 0 = 0) (hv₁ : T.speed x₁ = V) (hv₂ : T.speed x₂ = V)
    (hv₃ : T.speed x₃ = M.brakingSpeed V) (hvX : T.speed X = 0) (hV : 0 < V)
    (hsup : ∀ x ∈ Set.Icc 0 x₁, T.speed x < M.vSup)
    (hcoast_pos : ∀ x ∈ Set.Icc x₂ x₃, 0 < T.speed x)
    (hacc : ∀ x ∈ Set.Ioo 0 x₁ \ (T.switchingPoints : Set ℝ),
      T.control x = M.tractionBound (T.speed x))
    (hhold : ∀ x ∈ Set.Ioo x₁ x₂, T.speed x = V)
    (hcoast : ∀ x ∈ Set.Ioo x₂ x₃ \ (T.switchingPoints : Set ℝ), T.control x = 0)
    (hbrake : ∀ x ∈ Set.Ioo x₃ X \ (T.switchingPoints : Set ℝ),
      T.control x = -M.brakingBound (T.speed x)) :
    x₂ - x₁ = longHaulHoldLength M X V ∧
      T.elapsed X - T.elapsed 0 = longHaulTime M X V ∧
      tractiveCost T.control 0 X = longHaulCost M X V := by
  simpa using T.longHaul_time_and_cost hx₀₁ hx₁₂ hx₂₃ hx₃X hv₀ hv₁ hv₂ hv₃ hvX hV hsup hcoast_pos
    hacc hhold hcoast hbrake

/-- Concrete local differentiable driving-speed curve witness `V : ℝ → ℝ` on `class385Train` over
$X = 20\,000\text{ m}$ around $V(T_0) = 30\text{ m s}^{-1}$ jointly inhabiting all hypotheses of
`hasDerivAt_longHaulCost_of_time` with positive speedhold length and verifying
$dJ / dT = -\psi(V(T_0))$. -/
theorem class385Train_longHaul_curve_witness :
    let T₀ := longHaulTime class385Train 20000 30
    ∃ (V : ℝ → ℝ) (V' : ℝ),
      V T₀ = 30 ∧
      0 < V T₀ ∧ V T₀ < class385Train.vSup ∧
      0 < longHaulHoldLength class385Train 20000 (V T₀) ∧
      DifferentiableAt ℝ class385Train.brakingSpeed (V T₀) ∧
      HasDerivAt V V' T₀ ∧
      (∀ᶠ T in nhds T₀, longHaulTime class385Train 20000 (V T) = T) ∧
      HasDerivAt (fun T ↦ longHaulCost class385Train 20000 (V T))
        (-class385Train.psi (V T₀)) T₀ := by
  intro T₀
  have hvSup : (44601 / 1000 : ℝ) < class385Train.vSup := class385Train_vSup_bounds.1
  have h30_pos : (0 : ℝ) < 30 := by norm_num
  have h30_sup : (30 : ℝ) < class385Train.vSup := by linarith
  let u₀ : ℝ := class385Train.brakingSpeed 30
  have hu₀_pos : 0 < u₀ := class385Train.brakingSpeed_pos h30_pos
  have hu₀_lt30 : u₀ < 30 := class385Train.brakingSpeed_lt_self h30_pos
  have hu₀_lt10 : u₀ < 10 := by linarith [class385Train_brakingSpeed_thirty_bounds.2]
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
  have hint_acc : (∫ v in (0 : ℝ)..30, accelDistIntegrand class385Train v) ≤ 30 * 208 := by
    calc (∫ v in (0 : ℝ)..30, accelDistIntegrand class385Train v)
        ≤ ∫ _ in (0 : ℝ)..30, (208 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_accelDistIntegrand class385Train le_rfl (by norm_num)
              class385Train.vSup_pos h30_sup) intervalIntegrable_const hacc30_le
      _ = 30 * 208 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hint_coast :
      (∫ v in u₀..30, coastDistIntegrand class385Train.toTrainResistance v) ≤
        (30 - u₀) * 250 := by
    calc (∫ v in u₀..30, coastDistIntegrand class385Train.toTrainResistance v)
        ≤ ∫ _ in u₀..30, (250 : ℝ) :=
          intervalIntegral.integral_mono_on hu₀_lt30.le
            (intervalIntegrable_coastDistIntegrand class385Train.toTrainResistance hu₀_pos h30_pos)
            intervalIntegrable_const fun v hv ↦ by
              have hv_nn : 0 ≤ v := hu₀_pos.le.trans hv.1
              have hr0 : class385Train.resistance 0 = 12 / 100 := by
                change (12 / 100 : ℝ) + 1 / 10000 * 0 + 4 / 100000 * 0 ^ 2 = 12 / 100; norm_num
              have hr_ge : (12 / 100 : ℝ) ≤ class385Train.resistance v :=
                hr0 ▸ class385Train.monotoneOn_resistance le_rfl hv_nn hv_nn
              rw [coastDistIntegrand_def]
              calc v / class385Train.resistance v
                  ≤ v / (12 / 100) := div_le_div_of_nonneg_left hv_nn (by norm_num) hr_ge
                _ ≤ 30 / (12 / 100) := div_le_div_of_nonneg_right hv.2 (by norm_num)
                _ = 250 := by norm_num
      _ = (30 - u₀) * 250 := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hint_brake : (∫ v in (0 : ℝ)..u₀, brakeDistIntegrand class385Train v) ≤ u₀ * 10 := by
    calc (∫ v in (0 : ℝ)..u₀, brakeDistIntegrand class385Train v)
        ≤ ∫ _ in (0 : ℝ)..u₀, (10 : ℝ) :=
          intervalIntegral.integral_mono_on hu₀_pos.le
            (intervalIntegrable_brakeDistIntegrand class385Train le_rfl hu₀_pos.le)
            intervalIntegrable_const fun v hv ↦ by
              have hv_le10 : v ≤ 10 := hv.2.trans hu₀_lt10.le
              have hK : class385Train.brakingBound v = 1 :=
                powerLimitedBound_eq_left (by norm_num) (by linarith)
              have hden_ge : 1 ≤ class385Train.brakingBound v + class385Train.resistance v := by
                linarith [hK, class385Train.resistance_nonneg hv.1]
              rw [brakeDistIntegrand_def]
              calc v / (class385Train.brakingBound v + class385Train.resistance v)
                  ≤ v / 1 := div_le_div_of_nonneg_left hv.1 zero_lt_one hden_ge
                _ ≤ 10 := by linarith
      _ = u₀ * 10 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hhold_pos : 0 < longHaulHoldLength class385Train 20000 30 := by
    rw [longHaulHoldLength_def]; change 0 < 20000 - (_ + (∫ v in u₀..30, _) + (∫ v in 0..u₀, _))
    linarith
  let r₀ : ℝ := 12 / 100
  let r₁ : ℝ := 1 / 10000
  let r₂ : ℝ := 4 / 100000
  let u' : ℝ → ℝ := fun w ↦
    (2 * r₀ * r₁ * w + (6 * r₀ * r₂ + 2 * r₁ ^ 2) * w ^ 2 +
        8 * r₁ * r₂ * w ^ 3 + 6 * r₂ ^ 2 * w ^ 4) /
      (r₀ + 2 * r₁ * w + 3 * r₂ * w ^ 2) ^ 2
  have hdu : ∀ {w : ℝ}, 0 < w → HasDerivAt class385Train.brakingSpeed (u' w) w :=
    fun hw ↦ hasDerivAt_davisResistance_brakingSpeed r₀ r₁ r₂
      (by norm_num) (by norm_num) (by norm_num) hw
  let f' : ℝ → ℝ := fun w ↦
    -longHaulHoldLength class385Train 20000 w / w ^ 2 +
      (class385Train.brakingSpeed w / w - 1) *
        (1 / class385Train.resistance (class385Train.brakingSpeed w) -
          1 / (class385Train.brakingBound (class385Train.brakingSpeed w) +
            class385Train.resistance (class385Train.brakingSpeed w))) * u' w
  have hder_ev : ∀ᶠ w in nhds (30 : ℝ),
      HasDerivAt (longHaulTime class385Train 20000) (f' w) w := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (25 : ℝ) < 30) (by norm_num : (30 : ℝ) < 40)]
      with w hw
    exact hasDerivAt_longHaulTime class385Train 20000 (by linarith [hw.1])
      (by linarith [hw.2]) (hdu (by linarith [hw.1]))
  have hcont_hold : ContinuousAt (longHaulHoldLength class385Train 20000) 30 :=
    (hasDerivAt_longHaulHoldLengthWithBrake_comp class385Train 20000
      (u := class385Train.brakingSpeed) (V := id) (s₀ := 30) hu₀_pos h30_pos h30_sup
      (hdu h30_pos) (hasDerivAt_id' (30 : ℝ))).continuousAt
  have hcont_u : ContinuousAt class385Train.brakingSpeed 30 := (hdu h30_pos).continuousAt
  have hcont_res : ContinuousAt
      (fun w ↦ class385Train.resistance (class385Train.brakingSpeed w)) 30 :=
    ContinuousAt.comp
      ((class385Train.differentiableOn_resistance (class385Train.brakingSpeed 30)
        hu₀_pos.le).continuousAt) hcont_u
  have hcont_K : ContinuousAt
      (fun w ↦ class385Train.brakingBound (class385Train.brakingSpeed w)) 30 :=
    ContinuousAt.comp
      (class385Train.continuousOn_brakingBound.continuousAt (Ici_mem_nhds hu₀_pos)) hcont_u
  have hcont_u' : ContinuousAt u' 30 := by
    refine Continuous.continuousAt ?_ |>.div (Continuous.continuousAt ?_)
      (by norm_num [r₀, r₁, r₂]) <;> fun_prop
  have hcont_f' : ContinuousAt f' 30 := by
    refine ((hcont_hold.neg.div (continuousAt_id.pow 2) (by norm_num)).add ?_)
    refine (((hcont_u.div continuousAt_id (by norm_num)).sub continuousAt_const).mul ?_).mul
      hcont_u'
    exact (continuousAt_const.div hcont_res (class385Train.resistance_pos hu₀_pos).ne').sub
      (continuousAt_const.div (hcont_K.add hcont_res)
        (class385Train.brakingBound_add_resistance_pos hu₀_pos.le).ne')
  have hstrict : HasStrictDerivAt (longHaulTime class385Train 20000) (f' 30) 30 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hder_ev hcont_f'
  have hf'30_neg : f' 30 < 0 := by
    have hterm1 : -longHaulHoldLength class385Train 20000 30 / (30 : ℝ) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hhold_pos) (by norm_num)
    have hfac1 : u₀ / 30 - 1 < 0 := sub_neg.mpr ((div_lt_one h30_pos).mpr hu₀_lt30)
    have hr_pos : 0 < class385Train.resistance u₀ := class385Train.resistance_pos hu₀_pos
    have hK_pos : 0 < class385Train.brakingBound u₀ := class385Train.brakingBound_pos hu₀_pos.le
    have hfac2 : 0 < 1 / class385Train.resistance u₀ -
        1 / (class385Train.brakingBound u₀ + class385Train.resistance u₀) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hr_pos (by linarith))
    have hu'30_pos : 0 < u' 30 := by norm_num [u', r₀, r₁, r₂]
    have hterm2 : (u₀ / 30 - 1) *
        (1 / class385Train.resistance u₀ -
          1 / (class385Train.brakingBound u₀ + class385Train.resistance u₀)) * u' 30 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac1 hfac2) hu'30_pos
    change -longHaulHoldLength class385Train 20000 30 / (30 : ℝ) ^ 2 +
      (u₀ / 30 - 1) *
        (1 / class385Train.resistance u₀ -
          1 / (class385Train.brakingBound u₀ + class385Train.resistance u₀)) * u' 30 < 0
    linarith
  let V : ℝ → ℝ := hstrict.localInverse (longHaulTime class385Train 20000) (f' 30) 30 hf'30_neg.ne
  have hVT₀ : V T₀ = 30 := (hstrict.eventually_left_inverse hf'30_neg.ne).self_of_nhds
  have hdV : HasDerivAt V (f' 30)⁻¹ T₀ := (hstrict.to_localInverse hf'30_neg.ne).hasDerivAt
  have htime : ∀ᶠ T in nhds T₀, longHaulTime class385Train 20000 (V T) = T :=
    hstrict.eventually_right_inverse hf'30_neg.ne
  have hdiff_u : DifferentiableAt ℝ class385Train.brakingSpeed (V T₀) :=
    hVT₀ ▸ differentiableAt_class385Train_brakingSpeed h30_pos
  refine ⟨V, (f' 30)⁻¹, hVT₀, hVT₀ ▸ h30_pos, hVT₀ ▸ h30_sup, hVT₀ ▸ hhold_pos, hdiff_u, hdV,
    htime, hasDerivAt_longHaulCost_of_time class385Train 20000 (hVT₀ ▸ h30_pos) (hVT₀ ▸ h30_sup)
      hdiff_u hdV htime⟩

end Papers.arxiv_2104_00135
