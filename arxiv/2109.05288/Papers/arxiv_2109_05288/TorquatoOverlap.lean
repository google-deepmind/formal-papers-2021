module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.Defs

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Interface Variance, Torquato Overlap Fraction, and Erratum #6.1–6.2

Formalizes the first part of Appendix C.3 (`main.tex:1524-1532, 1592-1598`) of Cocconi, Salbreux,
and Pruessner, *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* `torquatoBallOverlap_eq_zero_of_two_mul_le`, `torquatoBallOverlap_nonneg`,
  `torquatoBallOverlap_le_one`, `torquatoBallOverlap_zero`, `torquatoBallOverlap_neg`,
  `torquatoBallOverlap_scale`, `torquatoBallOverlap_pos_of_lt_two_mul`,
  `continuous_torquatoBallOverlap`: structural properties of Torquato's overlap fraction on
  open Euclidean balls in `ℝ^m`.
* `interfaceFluxVariance_eq_mul_torquatoBallOverlap`: exact interface-variance reduction
  (`eq:var_from_cxx`, `main.tex:1527`) over `Metric.ball 0 (2 * L)`.
* `torquatoBallOverlap_fin_one`, `torquatoBallOverlap_fin_two`, `torquatoBallOverlap_one_sub_le`,
  `torquatoBallOverlap_linear_remainder`: exact closed forms in `d = 2` (`m = 1`) and `d = 3`
  (`m = 2`), sharp Lipschitz bound `0 ≤ 1 - γ ≤ c_m ‖r‖ / L`, and cubic Taylor remainder for all
  `m ≥ 1`.
* `erratum_torquato_coeff_and_domain`: **Erratum #6.1–6.2** proving failure of the paper's `c(d)`
  (`main.tex:1596`, bulk dimension `d` and extra factor `2`) at `d = 2, 3`, and failure of the
  restricted `Ω = ball 0 L` domain (`main.tex:1598, 1630`) omitting `L ≤ ‖r‖ < 2 L`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Metric
open scoped BigOperators Topology Pointwise ENNReal

/-! ### 1. Basic Properties of `torquatoBallOverlap` and `eq:var_from_cxx` -/

section OverlapAndVariance

private lemma ball_volume_pos {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr hL)).ne'
    isBounded_ball.measure_lt_top.ne

private lemma integrable_overlap_integrand {m : ℕ} (L : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ)
        (x + r)) := by
  have hball : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := isBounded_ball.measure_lt_top.ne)
        (hC := eNorm_ne_top))
  refine hball.mono' (AEStronglyMeasurable.mul
    ((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr aestronglyMeasurable_const)
    (((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      aestronglyMeasurable_const).comp_measurable (measurable_id.add_const r)))
    (Eventually.of_forall fun x ↦ ?_)
  have h1 : 0 ≤ (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
      (1 : EuclideanSpace ℝ (Fin m) → ℝ) x := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h2_nonneg : 0 ≤ (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
      (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r) := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h2_le : (ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
      (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r) ≤ 1 := by
    by_cases hx : x + r ∈ ball (0 : EuclideanSpace ℝ (Fin m)) L <;> simp [hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2_nonneg)]
  exact mul_le_of_le_one_right h1 h2_le

private lemma torquatoBallOverlap_eq_volume_inter {m : ℕ} (L : ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L r =
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal⁻¹ *
        (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L ∩ ball (-r) L)).toReal := by
  let B := ball (0 : EuclideanSpace ℝ (Fin m)) L
  have hset : B ∩ ball (-r) L = B ∩ (fun x ↦ x + r) ⁻¹' B := by
    ext x; simp [B, mem_ball, dist_eq_norm, sub_neg_eq_add]
  have hmeas : MeasurableSet (B ∩ ball (-r) L) := measurableSet_ball.inter measurableSet_ball
  have hid : (fun x : EuclideanSpace ℝ (Fin m) ↦
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r)) =
      (B ∩ ball (-r) L).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ B <;> by_cases hxr : x + r ∈ B
    · have hmem : x ∈ B ∩ ball (-r) L := by rw [hset]; exact ⟨hx, hxr⟩
      simp [hx, hxr, hmem]
    · have hnot : x ∉ B ∩ ball (-r) L := by rw [hset]; exact fun h ↦ hxr h.2
      simp [hx, hxr, hnot]
    · have hnot : x ∉ B ∩ ball (-r) L := by rw [hset]; exact fun h ↦ hx h.1
      simp [hx, hnot]
    · have hnot : x ∉ B ∩ ball (-r) L := by rw [hset]; exact fun h ↦ hx h.1
      simp [hx, hnot]
  rw [torquatoBallOverlap_def, hid, integral_indicator hmeas, setIntegral_const, smul_eq_mul,
    mul_one]; rfl

/-- Vanishing of `torquatoBallOverlap` outside the ball of radius `2 * L`. -/
theorem torquatoBallOverlap_eq_zero_of_two_mul_le (m : ℕ) {L : ℝ}
    {r : EuclideanSpace ℝ (Fin m)} (hr : 2 * L ≤ ‖r‖) :
    torquatoBallOverlap m L r = 0 := by
  rw [torquatoBallOverlap_eq_volume_inter]
  have hempty : ball (0 : EuclideanSpace ℝ (Fin m)) L ∩ ball (-r) L = ∅ := by
    ext x; simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, sub_neg_eq_add,
      mem_empty_iff_false, iff_false, not_and]
    intro hx hxr
    have htri : ‖r‖ ≤ ‖x + r‖ + ‖x‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (x + r) x
    linarith
  simp [hempty]

/-- Nonnegativity of `torquatoBallOverlap`. -/
theorem torquatoBallOverlap_nonneg (m : ℕ) (L : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    0 ≤ torquatoBallOverlap m L r := by
  rw [torquatoBallOverlap_eq_volume_inter]; positivity

/-- Upper bound `torquatoBallOverlap ≤ 1`. -/
theorem torquatoBallOverlap_le_one (m : ℕ) (L : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L r ≤ 1 := by
  rw [torquatoBallOverlap_eq_volume_inter]
  let B := ball (0 : EuclideanSpace ℝ (Fin m)) L
  have hle : (volume (B ∩ ball (-r) L)).toReal ≤ (volume B).toReal :=
    ENNReal.toReal_mono isBounded_ball.measure_lt_top.ne (measure_mono inter_subset_left)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (volume B).toReal) with h0 | hpos
  · rw [show (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal = 0 from h0.symm]
    norm_num
  · calc (volume B).toReal⁻¹ * (volume (B ∩ ball (-r) L)).toReal
        ≤ (volume B).toReal⁻¹ * (volume B).toReal :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Normalization `torquatoBallOverlap m L 0 = 1` for `1 ≤ m` and `0 < L`. -/
@[simp] theorem torquatoBallOverlap_zero {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) :
    torquatoBallOverlap m L 0 = 1 := by
  rw [torquatoBallOverlap_eq_volume_inter, neg_zero, inter_self]
  exact inv_mul_cancel₀ (ball_volume_pos hm hL).ne'

/-- Reflection symmetry `torquatoBallOverlap m L (-r) = torquatoBallOverlap m L r`. -/
theorem torquatoBallOverlap_neg (m : ℕ) (L : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L (-r) = torquatoBallOverlap m L r := by
  rw [torquatoBallOverlap_def, torquatoBallOverlap_def]; congr 1
  let B := ball (0 : EuclideanSpace ℝ (Fin m)) L
  have hpre := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (-r)).integral_comp' (f := MeasurableEquiv.addRight (-r))
    (fun x ↦ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r))
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hpre
  change B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + -r) =
    B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + -r) *
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + -r + r)
  rw [neg_add_cancel_right, mul_comm]

/-- Scale invariance `torquatoBallOverlap m L (L • y) = torquatoBallOverlap m 1 y` for `0 < L`. -/
theorem torquatoBallOverlap_scale (m : ℕ) {L : ℝ} (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L (L • y) = torquatoBallOverlap m 1 y := by
  rw [torquatoBallOverlap_eq_volume_inter, torquatoBallOverlap_eq_volume_inter]
  have hsmul_ball (c : EuclideanSpace ℝ (Fin m)) : ball (L • c) L = L • ball c 1 := by
    ext x; refine ⟨fun hx ↦ ⟨L⁻¹ • x, ?_, smul_inv_smul₀ hL.ne' x⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm] at hx ⊢
      have h1 : ‖L⁻¹ • x - c‖ = L⁻¹ * ‖x - L • c‖ := by
        rw [show L⁻¹ • x - c = L⁻¹ • (x - L • c) by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hL.ne', one_smul],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
      rw [h1, ← lt_div_iff₀' (inv_pos.mpr hL), div_inv_eq_mul, one_mul]; exact hx
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_lt_iff_lt_one_right hL).mpr (by simpa [mem_ball, dist_eq_norm] using hu)
  have hB : ball (0 : EuclideanSpace ℝ (Fin m)) L =
      L • ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simpa only [smul_zero] using hsmul_ball 0
  have hinter : ball (0 : EuclideanSpace ℝ (Fin m)) L ∩ ball (-(L • y)) L =
      L • (ball (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ ball (-y) 1) := by
    rw [hB, show -(L • y) = L • (-y) by rw [smul_neg], hsmul_ball (-y), ← smul_set_inter₀ hL.ne']
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  rw [hinter, hB, Measure.addHaar_smul, Measure.addHaar_smul, hdim, abs_of_pos (pow_pos hL m),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le m)]
  have hLne : L ^ m ≠ 0 := (pow_pos hL m).ne'
  field_simp [hLne]

/-- Strict positivity of `torquatoBallOverlap` inside the ball of radius `2 * L`. -/
theorem torquatoBallOverlap_pos_of_lt_two_mul {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    {r : EuclideanSpace ℝ (Fin m)} (hr : ‖r‖ < 2 * L) :
    0 < torquatoBallOverlap m L r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  rw [torquatoBallOverlap_eq_volume_inter]
  refine mul_pos (inv_pos.mpr (ball_volume_pos hm hL)) ?_
  have hne : (ball (0 : EuclideanSpace ℝ (Fin m)) L ∩ ball (-r) L).Nonempty := by
    refine ⟨-(1 / 2 : ℝ) • r, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonpos (by norm_num)]; linarith
    · rw [mem_ball, dist_eq_norm, sub_neg_eq_add,
        show -(1 / 2 : ℝ) • r + r = (1 / 2 : ℝ) • r by module, norm_smul,
        Real.norm_of_nonneg (by norm_num)]; linarith
  exact ENNReal.toReal_pos ((isOpen_ball.inter isOpen_ball).measure_pos _ hne).ne'
    ((measure_mono inter_subset_left).trans_lt isBounded_ball.measure_lt_top).ne

/-- Continuity of `r ↦ torquatoBallOverlap m L r` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_torquatoBallOverlap (m : ℕ) (L : ℝ) :
    Continuous (torquatoBallOverlap m L) := by
  by_cases hm : m = 0
  · subst hm; exact continuous_of_discreteTopology
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
    rw [continuous_iff_continuousAt]; intro r₀
    let B := ball (0 : EuclideanSpace ℝ (Fin m)) L
    have heq : torquatoBallOverlap m L = fun r ↦ (volume B).toReal⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin m), B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
          B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r) :=
      funext (torquatoBallOverlap_def m L)
    rw [ContinuousAt, heq]
    refine tendsto_const_nhds.mul ?_
    let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ := fun r x ↦
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r)
    have hbound : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := isBounded_ball.measure_lt_top.ne)
          (hC := eNorm_ne_top))
    have hsphere : volume (sphere (-r₀) L) = 0 := Measure.addHaar_sphere volume (-r₀) L
    have hnot_mem : ∀ᵐ x ∂volume, x ∉ sphere (-r₀) L := by
      rw [ae_iff]
      convert hsphere using 2
      ext a
      simp
    have hae : ∀ᵐ x ∂volume, Tendsto (fun r ↦ g r x) (𝓝 r₀) (𝓝 (g r₀ x)) := by
      filter_upwards [hnot_mem] with x hx
      have hx_not : x + r₀ ∉ sphere (0 : EuclideanSpace ℝ (Fin m)) L := by
        simpa [mem_sphere, dist_eq_norm, sub_neg_eq_add] using hx
      have hcont : ContinuousAt (fun r ↦ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ)
          (x + r)) r₀ := by
        by_cases hin : x + r₀ ∈ B
        · have hmem : {r | x + r ∈ B} ∈ 𝓝 r₀ :=
            (isOpen_ball.preimage (continuous_const.add continuous_id)).mem_nhds hin
          have hev : (fun r ↦ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r)) =ᶠ[𝓝 r₀]
              fun _ ↦ (1 : ℝ) :=
            eventually_of_mem hmem fun r hr ↦ by
              simp only [mem_ofPred_eq] at hr
              simp [B, hr]
          exact continuousAt_const.congr hev.symm
        · have hnotc : x + r₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin m)) L)ᶜ := by
            simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
            simp only [B, mem_ball_zero_iff, not_lt] at hin
            simp only [mem_sphere_zero_iff_norm] at hx_not
            exact lt_of_le_of_ne hin (Ne.symm hx_not)
          have hmem : {r | x + r ∈ (closedBall (0 : EuclideanSpace ℝ (Fin m)) L)ᶜ} ∈ 𝓝 r₀ :=
            (isClosed_closedBall.isOpen_compl.preimage
              (continuous_const.add continuous_id)).mem_nhds hnotc
          have hev : (fun r ↦ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r)) =ᶠ[𝓝 r₀]
              fun _ ↦ (0 : ℝ) :=
            eventually_of_mem hmem fun r hr ↦ by
              simp only [mem_ofPred_eq] at hr
              have hnb : x + r ∉ B := fun h ↦ hr (ball_subset_closedBall h)
              simp [B, hnb]
          exact continuousAt_const.congr hev.symm
      exact tendsto_const_nhds.mul hcont.tendsto
    have hF_meas : ∀ r : EuclideanSpace ℝ (Fin m), AEStronglyMeasurable (g r) volume := fun r ↦
      (integrable_overlap_integrand L r).aestronglyMeasurable
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x)
      (Eventually.of_forall hF_meas) ?_ hbound hae
    refine Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ ?_
    have h1 : 0 ≤ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : 0 ≤ B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2_le : B.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + r) ≤ 1 := by
      by_cases hx : x + r ∈ B <;> simp [hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    exact mul_le_of_le_one_right h1 h2_le

/-- **Integrated interface variance in terms of Torquato overlap (`eq:var_from_cxx`,
`main.tex:1527`)**: for any `1 ≤ m`, `0 < L`, and `C` integrable on `ball 0 (2 * L)`,
`Var(J; B_L) = v_{B_L} * ∫ r ∈ ball 0 (2 * L), C r * torquatoBallOverlap m L r` (and equals the
full-space `ℝ^m` integral since `torquatoBallOverlap m L` vanishes outside `ball 0 (2 * L)`). -/
theorem interfaceFluxVariance_eq_mul_torquatoBallOverlap {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    {C : EuclideanSpace ℝ (Fin m) → ℝ}
    (hC : IntegrableOn C (ball (0 : EuclideanSpace ℝ (Fin m)) (2 * L))) :
    interfaceFluxVariance C (ball (0 : EuclideanSpace ℝ (Fin m)) L) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal *
        ∫ r : EuclideanSpace ℝ (Fin m), C r * torquatoBallOverlap m L r ∧
    interfaceFluxVariance C (ball (0 : EuclideanSpace ℝ (Fin m)) L) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal *
        ∫ r in ball (0 : EuclideanSpace ℝ (Fin m)) (2 * L), C r * torquatoBallOverlap m L r := by
  let E := EuclideanSpace ℝ (Fin m)
  let B := ball (0 : E) L
  let B2 := ball (0 : E) (2 * L)
  have hB : (volume B).toReal ≠ 0 := (ball_volume_pos hm hL).ne'
  let F : E × E → ℝ := fun p ↦
    B.indicator (1 : E → ℝ) (p.2 + p.1) * B.indicator (1 : E → ℝ) p.2 * B2.indicator C p.1
  have hF_dom : Integrable (fun p : E × E ↦
      B.indicator (1 : E → ℝ) p.2 * B2.indicator (fun r ↦ |C r|) p.1) := by
    have hiB : Integrable (fun x : E ↦ B.indicator (1 : E → ℝ) x) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := isBounded_ball.measure_lt_top.ne)
          (hC := eNorm_ne_top))
    have hiC : Integrable (fun r : E ↦ B2.indicator (fun r ↦ |C r|) r) :=
      (integrable_indicator_iff measurableSet_ball).mpr hC.abs
    exact hiC.mul_prod hiB |>.congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hm1 : Measurable (fun p : E × E ↦ B.indicator (1 : E → ℝ) (p.2 + p.1)) :=
      (measurable_const.indicator measurableSet_ball).comp (measurable_snd.add measurable_fst)
    have hm2 : Measurable (fun p : E × E ↦ B.indicator (1 : E → ℝ) p.2) :=
      (measurable_const.indicator measurableSet_ball).comp measurable_snd
    have hm3 : AEStronglyMeasurable (fun p : E × E ↦ B2.indicator C p.1)
        (volume.prod volume) :=
      ((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
        hC.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3
  have hF_int : Integrable F := by
    refine hF_dom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    have h1 : 0 ≤ B.indicator (1 : E → ℝ) (p.2 + p.1) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1_le : B.indicator (1 : E → ℝ) (p.2 + p.1) ≤ 1 := by
      by_cases h : p.2 + p.1 ∈ B <;> simp [h]
    have h2 : 0 ≤ B.indicator (1 : E → ℝ) p.2 :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h3 : 0 ≤ B2.indicator (fun r ↦ |C r|) p.1 :=
      indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    have habs : |B2.indicator C p.1| = B2.indicator (fun r ↦ |C r|) p.1 := by
      by_cases h : p.1 ∈ B2 <;> simp [h]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, habs]
    calc _ ≤ 1 * B.indicator (1 : E → ℝ) p.2 * B2.indicator (fun r ↦ |C r|) p.1 := by gcongr
      _ = _ := by rw [one_mul]
  let shear : E × E ≃ᵐ E × E :=
    { toFun := fun p ↦ (p.1 - p.2, p.2)
      invFun := fun q ↦ (q.2 + q.1, q.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_snd }
  have hmp : MeasurePreserving shear (volume : Measure (E × E)) (volume : Measure (E × E)) := by
    rw [Measure.volume_eq_prod]
    refine ⟨shear.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply shear.measurable hs,
      Measure.prod_apply_symm (hs.preimage shear.measurable), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (fun x : E ↦ (x, y)) ⁻¹' (shear ⁻¹' s) =
        (fun x : E ↦ x - y) ⁻¹' ((fun r : E ↦ (r, y)) ⁻¹' s) := by ext x; simp [shear]
    rw [hpre]
    exact (measurePreserving_sub_right (volume : Measure E) y).measure_preimage
      (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  let G : E × E → ℝ := fun p ↦ F (shear p)
  have hG_int : Integrable G := (hmp.integrable_comp_emb shear.measurableEmbedding).mpr hF_int
  have hGF : ∫ p : E × E, G p = ∫ p : E × E, F p := hmp.integral_comp' F
  have hG_eq (x y : E) :
      G (x, y) = B.indicator (1 : E → ℝ) x * B.indicator (fun z ↦ C (x - z)) y := by
    change B.indicator (1 : E → ℝ) (y + (x - y)) * B.indicator (1 : E → ℝ) y *
      B2.indicator C (x - y) = _
    rw [add_sub_cancel]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · have hxy : x - y ∈ B2 := by
        simp only [B, B2, mem_ball_zero_iff] at hx hy ⊢
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < L + L := add_lt_add hx hy
          _ = 2 * L := by ring
      simp [hx, hy, hxy]
    · simp [hx, hy]
    · simp [hx]
    · simp [hx]
  have hLHS : interfaceFluxVariance C B = ∫ p : E × E, G p := by
    have hG_int' : Integrable G (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    have hinner_G (x : E) :
        (∫ y : E, B.indicator (1 : E → ℝ) x * B.indicator (fun z ↦ C (x - z)) y) =
          B.indicator (fun u : E ↦ ∫ y in B, C (u - y)) x := by
      rw [integral_const_mul, integral_indicator (measurableSet_ball : MeasurableSet B)]
      by_cases hx : x ∈ B
      · simp [B, hx]
      · simp [B, hx]
    rw [interfaceFluxVariance_def, Measure.volume_eq_prod, integral_prod G hG_int']
    simp_rw [hG_eq, hinner_G]
    rw [integral_indicator (measurableSet_ball : MeasurableSet B)]
  have hRHS : ∫ p : E × E, F p = (volume B).toReal * ∫ r : E, C r * torquatoBallOverlap m L r := by
    have hint_prod : ∫ p : E × E, F p = ∫ r : E, ∫ y : E, F (r, y) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod F (by rwa [← Measure.volume_eq_prod])
    have hinner (r : E) : (∫ y : E, F (r, y)) =
        (volume B).toReal * (B2.indicator C r * torquatoBallOverlap m L r) := by
      have hFr : (fun y : E ↦ F (r, y)) = fun y ↦ B2.indicator C r *
          (B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + r)) := funext fun y ↦ by
        dsimp only [F]; ring
      rw [hFr, integral_const_mul, torquatoBallOverlap_def]
      change B2.indicator C r * ∫ y : E, B.indicator (1 : E → ℝ) y *
          B.indicator (1 : E → ℝ) (y + r) =
        (volume B).toReal * (B2.indicator C r * ((volume B).toReal⁻¹ * ∫ y : E,
          B.indicator (1 : E → ℝ) y * B.indicator (1 : E → ℝ) (y + r)))
      field_simp [hB]
    have hind (r : E) : B2.indicator C r * torquatoBallOverlap m L r =
        C r * torquatoBallOverlap m L r := by
      by_cases hr : r ∈ B2
      · simp [hr]
      · have hle : 2 * L ≤ ‖r‖ := by
          simpa [B2, mem_ball_zero_iff, not_lt] using hr
        rw [indicator_of_notMem hr, zero_mul,
          torquatoBallOverlap_eq_zero_of_two_mul_le m hle, mul_zero]
    rw [hint_prod]
    simp_rw [hinner, hind, integral_const_mul]
  have hvar1 : interfaceFluxVariance C B =
      (volume B).toReal * ∫ r : E, C r * torquatoBallOverlap m L r := hLHS.trans (hGF.trans hRHS)
  have hsub : (fun r : E ↦ C r * torquatoBallOverlap m L r) =
      B2.indicator (fun r ↦ C r * torquatoBallOverlap m L r) := funext fun r ↦ by
    by_cases hr : r ∈ B2
    · simp [hr]
    · have hle : 2 * L ≤ ‖r‖ := by simpa [B2, mem_ball_zero_iff, not_lt] using hr
      rw [indicator_of_notMem hr, torquatoBallOverlap_eq_zero_of_two_mul_le m hle, mul_zero]
  refine ⟨hvar1, hvar1.trans ?_⟩
  conv_lhs => rw [hsub, integral_indicator (measurableSet_ball : MeasurableSet B2)]

end OverlapAndVariance

/-! ### 2. Exact Dimensional Formulas for `m = 1`, `m = 2`, and General `m ≥ 2` Slices -/

section ExactBallOverlap

/-- Orthogonal invariance of `torquatoBallOverlap`. -/
theorem torquatoBallOverlap_map_linearIsometryEquiv (m : ℕ) (L : ℝ)
    (R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (r : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L (R r) = torquatoBallOverlap m L r := by
  let E := EuclideanSpace ℝ (Fin m)
  let B := ball (0 : E) L
  rw [torquatoBallOverlap_def, torquatoBallOverlap_def]
  congr 1
  have hpre := R.measurePreserving.integral_comp' (f := R.toMeasurableEquiv)
    (fun x : E ↦ B.indicator (1 : E → ℝ) x * B.indicator (1 : E → ℝ) (x + R r))
  refine hpre.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [LinearIsometryEquiv.coe_toMeasurableEquiv]
  have h1 : R x ∈ B ↔ x ∈ B := by rw [mem_ball_zero_iff, mem_ball_zero_iff, R.norm_map]
  have h2 : R x + R r ∈ B ↔ x + r ∈ B := by
    rw [← R.map_add, mem_ball_zero_iff, mem_ball_zero_iff, R.norm_map]
  by_cases hx : x ∈ B <;> by_cases hxr : x + r ∈ B
  · rw [Set.indicator_of_mem (h1.mpr hx), Set.indicator_of_mem (h2.mpr hxr),
      Set.indicator_of_mem hx, Set.indicator_of_mem hxr]; rfl
  · rw [Set.indicator_of_mem (h1.mpr hx), Set.indicator_of_notMem (mt h2.mp hxr),
      Set.indicator_of_mem hx, Set.indicator_of_notMem hxr]; rfl
  · rw [Set.indicator_of_notMem (mt h1.mp hx), Set.indicator_of_notMem hx]; simp
  · rw [Set.indicator_of_notMem (mt h1.mp hx), Set.indicator_of_notMem hx]; simp

/-- Exact 1D overlap fraction (`d = 2`, `m = 1`):
`torquatoBallOverlap 1 L r = max 0 (1 - ‖r‖ / (2L))`. -/
theorem torquatoBallOverlap_fin_one {L : ℝ} (hL : 0 < L) (r : EuclideanSpace ℝ (Fin 1)) :
    torquatoBallOverlap 1 L r = max 0 (1 - ‖r‖ / (2 * L)) := by
  wlog hr0 : 0 ≤ r 0 generalizing r
  · have hneg := this (-r) (by change 0 ≤ -(r 0); linarith)
    simpa [torquatoBallOverlap_neg, norm_neg] using hneg
  by_cases hle : 2 * L ≤ ‖r‖
  · rw [torquatoBallOverlap_eq_zero_of_two_mul_le 1 hle,
      max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hle))]
  have hlt : ‖r‖ < 2 * L := lt_of_not_ge hle
  have hnorm : ‖r‖ = r 0 := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq hr0]
  let e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun _ ↦ x
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      norm_map' := fun x ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  have hpre_B : e1 ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) L = Ioo (-L) L := by
    ext x
    rw [mem_preimage, mem_ball_zero_iff, e1.norm_map, Real.norm_eq_abs, abs_lt]
    rfl
  have hpre_Br : e1 ⁻¹' ball (-r) L = Ioo (-L - r 0) (L - r 0) := by
    ext x
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_neg_eq_add]
    have he : ‖e1 x + r‖ = |x + r 0| := by
      have : e1 x + r = e1 (x + r 0) := by ext i; fin_cases i; simp [e1]
      rw [this, e1.norm_map, Real.norm_eq_abs]
    rw [he, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hinter : Ioo (-L) L ∩ Ioo (-L - r 0) (L - r 0) = Ioo (-L) (L - r 0) := by
    ext x; simp only [mem_inter_iff, mem_Ioo]; constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩⟩
  have hvol1 : (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) L)).toReal = 2 * L := by
    rw [← e1.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, hpre_B,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hvol2 : (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) L ∩ ball (-r) L)).toReal =
      2 * L - r 0 := by
    have hpre : e1 ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 1)) L ∩ ball (-r) L) =
        Ioo (-L) (L - r 0) := by
      rw [preimage_inter, hpre_B, hpre_Br, hinter]
    rw [← e1.measurePreserving.measure_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet, hpre, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [torquatoBallOverlap_eq_volume_inter, hvol1, hvol2, hnorm,
    max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hnorm ▸ hlt.le)))]
  field_simp [hL.ne']

private lemma exists_rotation_to_last {m : ℕ} (hm : 1 ≤ m) (r : EuclideanSpace ℝ (Fin m)) :
    ∃ R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      R r = ‖r‖ • EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨m - 1, by omega⟩ (1 : ℝ)
  by_cases hr : r = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [hr]⟩
  · let u := ‖r‖⁻¹ • r
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    refine ⟨(ℝ ∙ (u - v))ᗮ.reflection, ?_⟩
    conv_lhs => rw [show r = ‖r‖ • u by simp [u, smul_smul, norm_ne_zero_iff.mpr hr]]
    rw [LinearIsometryEquiv.map_smul,
      Submodule.reflection_sub (hu.trans (EuclideanSpace.orthonormal_single.norm_eq_one _).symm)]

private lemma torquatoLinearCoeff_pos {m : ℕ} (hm : 1 ≤ m) : 0 < torquatoLinearCoeff m := by
  rw [torquatoLinearCoeff_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * √Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

private lemma ratio_unitBall_volume_eq_torquatoLinearCoeff (n : ℕ) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)).toReal =
      torquatoLinearCoeff (n + 2) := by
  have hv1 : (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal =
      √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
    have h := congrArg ENNReal.toReal
      (EuclideanSpace.volume_ball (Fin (n + 1)) 0 1)
    rw [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hv2 : (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)).toReal =
      √Real.pi ^ (n + 2) / Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) := by
    have h := congrArg ENNReal.toReal
      (EuclideanSpace.volume_ball (Fin (n + 2)) 0 1)
    rw [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  rw [hv1, hv2, torquatoLinearCoeff_def]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have harg1 : (1 + ((n + 2 : ℕ) : ℝ) / 2) = ((n + 2 : ℕ) : ℝ) / 2 + 1 := by ring
  have harg2 : (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n + 1 : ℕ) : ℝ) / 2 + 1 := by
    push_cast; ring
  rw [harg1, harg2, pow_succ _ (n + 1)]
  field_simp [hpi, hG1, hG2]

/-- **Exact slice representation of Torquato's overlap fraction** in `m = n + 2 ≥ 2` dimensions:
for `‖r‖ < 2`, `γ_m(1; r) = 2 c_m ∫_{‖r‖/2}^1 (1 - u^2)^{(m - 1)/2} du`. -/
theorem torquatoBallOverlap_unit_eq_integral (n : ℕ) {r : EuclideanSpace ℝ (Fin (n + 2))}
    (hr : ‖r‖ < 2) :
    torquatoBallOverlap (n + 2) 1 r = 2 * torquatoLinearCoeff (n + 2) *
      ∫ u in (‖r‖ / 2)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let eLast : E := EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)
  obtain ⟨R, hR⟩ := exists_rotation_to_last (m := n + 2) (by omega) r
  have hRe : R r = ‖r‖ • eLast := by
    have hidx : Fin.last (n + 1) = ⟨n + 2 - 1, by omega⟩ := Fin.ext (by simp)
    simpa [eLast, hidx] using hR
  rw [← torquatoBallOverlap_map_linearIsometryEquiv (n + 2) 1 R r, hRe,
    torquatoBallOverlap_eq_volume_inter]
  let t : ℝ := ‖r‖
  have ht0 : 0 ≤ t := norm_nonneg r
  have ht2 : t < 2 := hr
  let eqv : E ≃ₗ[ℝ] E' × ℝ :=
    (euclideanSpaceSuccEquiv (n + 1)).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (E' × ℝ))
  let φ : E ≃ᵐ E' × ℝ :=
    { toEquiv := eqv.toEquiv
      measurable_toFun := ((WithLp.prod_continuous_ofLp 2 E' ℝ).comp
        (euclideanSpaceSuccEquiv (n + 1)).continuous).measurable
      measurable_invFun := ((euclideanSpaceSuccEquiv (n + 1)).symm.continuous.comp
        (WithLp.prod_continuous_toLp 2 E' ℝ)).measurable }
  have hmp_φ : MeasurePreserving φ (volume : Measure E) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp := (WithLp.volume_preserving_ofLp (U := E') (V := ℝ)).comp
      (measurePreserving_euclideanSpaceSuccEquiv (n + 1))
    exact hcomp
  have hnorm_φ (x : E) : ‖x‖ ^ 2 = ‖(φ x).1‖ ^ 2 + (φ x).2 ^ 2 := by
    have h1 := (congrArg (· ^ 2) ((euclideanSpaceSuccEquiv (n + 1)).norm_map x)).symm
    rw [WithLp.prod_norm_sq_eq_of_L2] at h1
    change ‖x‖ ^ 2 = ‖(φ x).1‖ ^ 2 + ‖(φ x).2‖ ^ 2 at h1
    rwa [Real.norm_eq_abs, sq_abs] at h1
  have hφ_eLast : φ eLast = (0, 1) := by
    ext i
    · change (euclideanSpaceSuccEquiv (n + 1) eLast).fst i = 0
      rw [euclideanSpaceSuccEquiv_apply_fst_apply]
      simp [eLast, EuclideanSpace.single, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
    · change (euclideanSpaceSuccEquiv (n + 1) eLast).snd = 1
      rw [euclideanSpaceSuccEquiv_apply_snd]
      simp [eLast]
  have hnorm_shift (x : E) : ‖x + t • eLast‖ ^ 2 = ‖(φ x).1‖ ^ 2 + ((φ x).2 + t) ^ 2 := by
    have hadd : φ (x + t • eLast) = ((φ x).1, (φ x).2 + t) := by
      change eqv (x + t • eLast) = ((eqv x).1, (eqv x).2 + t)
      rw [map_add, map_smul]; change ((eqv x).1 + t • (φ eLast).1, (eqv x).2 + t * (φ eLast).2) = _
      rw [hφ_eLast]; ext <;> simp
    rw [hnorm_φ (x + t • eLast), hadd]
  let S : Set (E' × ℝ) := {p : E' × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 ∧ ‖p.1‖ ^ 2 + (p.2 + t) ^ 2 < 1}
  have hS_open : IsOpen S :=
    (isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2))
      continuous_const).inter
    (isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_snd.add continuous_const).pow 2)) continuous_const)
  have hpre_S : φ ⁻¹' S = ball (0 : E) 1 ∩ ball (-(t • eLast)) 1 := by
    ext x
    simp only [mem_preimage, S, mem_ofPred_eq, mem_inter_iff, mem_ball,
      dist_eq_norm, sub_neg_eq_add, sub_zero, ← hnorm_φ x, ← hnorm_shift x]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · have ha := (sq_lt_one_iff_abs_lt_one ‖x‖).mp h1
        rwa [abs_of_nonneg (norm_nonneg x)] at ha
      · have ha := (sq_lt_one_iff_abs_lt_one ‖x + t • eLast‖).mp h2
        rwa [abs_of_nonneg (norm_nonneg (x + t • eLast))] at ha
    · exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg (x + t • eLast)]⟩
  let v' : ℝ := (volume (ball (0 : E') 1)).toReal
  have hv'_pos : 0 < v' := ball_volume_pos (by omega) one_pos
  have hv'_ball (R : ℝ) (hR0 : 0 ≤ R) :
      volume (ball (0 : E') R) = ENNReal.ofReal (R ^ (n + 1) * v') := by
    have h1 := EuclideanSpace.volume_ball (Fin (n + 1)) 0 1
    have hR := EuclideanSpace.volume_ball (Fin (n + 1)) 0 R
    have hv'eq : v' = √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
      have h' := congrArg ENNReal.toReal h1
      rw [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity)] at h'
      exact h'
    rw [hR, Fintype.card_fin, ← hv'eq, ← ENNReal.ofReal_pow hR0, ← ENNReal.ofReal_mul (pow_nonneg
      hR0 _)]
  have hslice (z : ℝ) : volume ((fun y : E' ↦ (y, z)) ⁻¹' S) =
      if z ∈ Ioo (-1 : ℝ) (-t / 2) then
        ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
      else if z ∈ Ioo (-t / 2) (1 - t) then
        ENNReal.ofReal ((1 - (z + t) ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
      else if z = -t / 2 then
        ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
      else 0 := by
    have hball_of (u : ℝ) (hu : u ^ 2 < 1) :
        {y : E' | ‖y‖ ^ 2 + u ^ 2 < 1} = ball (0 : E') √(1 - u ^ 2) := by
      ext y; simp only [mem_ofPred_eq, mem_ball_zero_iff]
      constructor <;> intro h
      · exact Real.lt_sqrt_of_sq_lt (by linarith)
      · exact (Real.lt_sqrt (norm_nonneg y)).mp h |> fun h' ↦ by linarith
    by_cases h1 : z ∈ Ioo (-1 : ℝ) (-t / 2)
    · have hz2 : z ^ 2 < 1 := by nlinarith [h1.1, h1.2]
      have hcmp : (z + t) ^ 2 ≤ z ^ 2 := by nlinarith [h1.2, ht0]
      have hset : (fun y : E' ↦ (y, z)) ⁻¹' S = ball (0 : E') √(1 - z ^ 2) := by
        rw [← hball_of z hz2]; ext y; simp only [mem_preimage, S, mem_ofPred_eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩
      simp only [h1, ↓reduceIte]
      rw [hset, hv'_ball _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by linarith),
        show (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / 2 by ring]
    · by_cases h2 : z ∈ Ioo (-t / 2) (1 - t)
      · have hzt2 : (z + t) ^ 2 < 1 := by nlinarith [h2.1, h2.2, ht0, ht2]
        have hcmp : z ^ 2 ≤ (z + t) ^ 2 := by nlinarith [h2.1, ht0]
        have hset : (fun y : E' ↦ (y, z)) ⁻¹' S = ball (0 : E') √(1 - (z + t) ^ 2) := by
          rw [← hball_of (z + t) hzt2]; ext y; simp only [mem_preimage, S, mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
        simp only [h1, h2, ↓reduceIte]
        rw [hset, hv'_ball _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by linarith),
          show (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / 2 by ring]
      · by_cases h3 : z = -t / 2
        · subst h3
          have hz2 : (-t / 2) ^ 2 < 1 := by nlinarith [ht0, ht2]
          have hset : (fun y : E' ↦ (y, -t / 2)) ⁻¹' S =
              ball (0 : E') √(1 - (-t / 2) ^ 2) := by
            rw [← hball_of (-t / 2) hz2]; ext y; simp only [mem_preimage, S, mem_ofPred_eq]
            exact ⟨fun h ↦ h.1, fun h ↦
              ⟨h, by linarith [show (-t / 2 + t) ^ 2 = (-t / 2) ^ 2 by ring]⟩⟩
          simp only [h1, h2, ↓reduceIte]
          rw [hset, hv'_ball _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by linarith),
            show (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / 2 by ring]
        · have hempty : (fun y : E' ↦ (y, z)) ⁻¹' S = ∅ := by
            ext y
            simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hy1 hy2
            have hz1 : -1 < z := by nlinarith [sq_nonneg ‖y‖]
            have hzt1 : z + t < 1 := by nlinarith [sq_nonneg ‖y‖, ht0]
            rcases lt_trichotomy z (-t / 2) with hlt | heq | hgt
            · exact h1 ⟨hz1, hlt⟩
            · exact h3 heq
            · exact h2 ⟨hgt, by linarith⟩
          simp only [h1, h2, h3, ↓reduceIte]
          rw [hempty, measure_empty]
  have hvol_int : volume (ball (0 : E) 1 ∩ ball (-(t • eLast)) 1) =
      (∫⁻ z in Ioo (-1 : ℝ) (-t / 2), ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')) +
      (∫⁻ z in Ioo (-t / 2) (1 - t),
        ENNReal.ofReal ((1 - (z + t) ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')) := by
    rw [← hpre_S, hmp_φ.measure_preimage hS_open.measurableSet.nullMeasurableSet,
      Measure.prod_apply_symm hS_open.measurableSet]
    simp_rw [hslice]
    let f1 : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
    let f2 : ℝ → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal ((1 - (z + t) ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
    have hf1_m : Measurable f1 := by fun_prop
    have hae : (fun z : ℝ ↦
        if z ∈ Ioo (-1 : ℝ) (-t / 2) then f1 z
        else if z ∈ Ioo (-t / 2) (1 - t) then f2 z
        else if z = -t / 2 then f1 z
        else 0) =ᵐ[volume]
        fun z ↦ (Ioo (-1 : ℝ) (-t / 2)).indicator f1 z +
          (Ioo (-t / 2) (1 - t)).indicator f2 z := by
      filter_upwards [(volume : Measure ℝ).ae_ne (-t / 2)] with z hz
      by_cases hA : z ∈ Ioo (-1 : ℝ) (-t / 2)
      · have hnotB : z ∉ Ioo (-t / 2) (1 - t) := fun hB ↦ by linarith [hA.2, hB.1]
        simp [hA, hnotB]
      · by_cases hB : z ∈ Ioo (-t / 2) (1 - t)
        · simp [hA, hB]
        · simp [hA, hB, hz]
    rw [lintegral_congr_ae hae, lintegral_add_left ((hf1_m).indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
  have h1 : (∫⁻ z in Ioo (-1 : ℝ) (-t / 2),
        ENNReal.ofReal ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')) =
      ∫⁻ u in Ioo (t / 2) 1,
        ENNReal.ofReal ((1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v') := by
    have hpre := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal ((1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v'))
      (Ioo (t / 2) 1)
    have hset : Neg.neg ⁻¹' Ioo (t / 2) 1 = Ioo (-1 : ℝ) (-t / 2) := by
      ext z; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by linarith, by linarith⟩
    rw [hset] at hpre
    simpa [MeasurableEquiv.neg, neg_sq] using hpre
  have h2 : (∫⁻ z in Ioo (-t / 2) (1 - t),
        ENNReal.ofReal ((1 - (z + t) ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')) =
      ∫⁻ u in Ioo (t / 2) 1,
        ENNReal.ofReal ((1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v') := by
    have hpre := (measurePreserving_add_right (volume : Measure ℝ) t).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight t).measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal ((1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v'))
      (Ioo (t / 2) 1)
    have hset : (fun z ↦ z + t) ⁻¹' Ioo (t / 2) 1 = Ioo (-t / 2) (1 - t) := by
      ext z; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by linarith, by linarith⟩
    simpa [MeasurableEquiv.addRight, hset] using hpre
  have hint_g : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')
      (Ioo (t / 2) 1) := by
    refine IntegrableOn.mono_set ?_ (Ioo_subset_Ioo (by linarith : 0 ≤ t / 2) le_rfl)
    exact ((ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2]) with h0 | hpos
      · right; positivity
      · left; exact hpos.ne').mul continuousOn_const).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [hvol_int, h1, h2, ← two_mul]
  have henn : (∫⁻ u in Ioo (t / 2) 1,
        ENNReal.ofReal ((1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v')) =
      ENNReal.ofReal (∫ u in Ioo (t / 2) 1,
        (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) * v') := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g (ae_restrict_mem measurableSet_Ioo |>.mono
      fun u hu ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, ht0]) _) hv'_pos.le)]
  rw [henn, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
      (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, ht0]) _) hv'_pos.le),
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ 1)]
  have hv_ratio : (volume (ball (0 : E) 1)).toReal⁻¹ * v' = torquatoLinearCoeff (n + 2) := by
    rw [← div_eq_inv_mul]; exact ratio_unitBall_volume_eq_torquatoLinearCoeff n
  calc (volume (ball (0 : E) 1)).toReal⁻¹ * (2 * ((∫ u in (t / 2)..1,
          (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) * v'))
      = 2 * ((volume (ball (0 : E) 1)).toReal⁻¹ * v') *
          ∫ u in (t / 2)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by ring
    _ = 2 * torquatoLinearCoeff (n + 2) *
          ∫ u in (‖r‖ / 2)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by rw [hv_ratio]

private lemma intervalIntegrable_one_sub_sq_unit (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) volume 0 1 :=
  (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2]) with h0 | hpos
    · right; positivity
    · left; exact hpos.ne').intervalIntegrable_of_Icc zero_le_one

private lemma torquatoLinearCoeff_integral_unit (n : ℕ) :
    (1 : ℝ) = 2 * torquatoLinearCoeff (n + 2) *
      ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  have h0 := torquatoBallOverlap_unit_eq_integral n
    (r := (0 : EuclideanSpace ℝ (Fin (n + 2)))) (by norm_num)
  rw [torquatoBallOverlap_zero (by omega) one_pos] at h0
  simpa using h0

/-- **Exact 2D disk overlap fraction (`d = 3`, `m = 2`)**: for `‖r‖ < 2 * L`,
`γ_2(L; r) = (2 / π) (arccos(‖r‖ / (2L)) - (‖r‖ / (2L)) √(1 - (‖r‖ / (2L))^2))`. -/
theorem torquatoBallOverlap_fin_two {L : ℝ} (hL : 0 < L) (r : EuclideanSpace ℝ (Fin 2)) :
    torquatoBallOverlap 2 L r =
      if 2 * L ≤ ‖r‖ then 0
      else (2 / Real.pi) * (Real.arccos (‖r‖ / (2 * L)) -
        (‖r‖ / (2 * L)) * √(1 - (‖r‖ / (2 * L)) ^ 2)) := by
  split_ifs with hle
  · exact torquatoBallOverlap_eq_zero_of_two_mul_le 2 hle
  have hlt : ‖r‖ < 2 * L := lt_of_not_ge hle
  let y : EuclideanSpace ℝ (Fin 2) := L⁻¹ • r
  have hy_norm : ‖y‖ = ‖r‖ / L := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_eq_div]
  have hy2 : ‖y‖ < 2 := by rw [hy_norm, div_lt_iff₀ hL]; exact hlt
  have hscale : torquatoBallOverlap 2 L r = torquatoBallOverlap 2 1 y := by
    have hr : r = L • y := by simp [y, smul_smul, hL.ne']
    conv_lhs => rw [hr, torquatoBallOverlap_scale 2 hL y]
  have hc2 : torquatoLinearCoeff 2 = 2 / Real.pi := by
    rw [torquatoLinearCoeff_def]
    norm_num
    rw [gamma_three_halves]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hunit0 : (1 : ℝ) = 2 * torquatoLinearCoeff 2 *
      ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (((0 + 1 : ℕ) : ℝ) / 2) :=
    torquatoLinearCoeff_integral_unit 0
  have hunit_y := torquatoBallOverlap_unit_eq_integral 0 hy2
  have hsub : 1 - torquatoBallOverlap 2 1 y =
      2 * torquatoLinearCoeff 2 * ∫ u in (0 : ℝ)..(‖y‖ / 2), √(1 - u ^ 2) := by
    have hint01 := intervalIntegrable_one_sub_sq_unit 0
    have hy_mem : ‖y‖ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.1, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hy_mem.2))
      (hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.2, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hy_mem.1 le_rfl))
    conv_lhs => lhs; rw [hunit0]
    rw [hunit_y, ← mul_sub]
    have hdiff : (∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (((0 + 1 : ℕ) : ℝ) / 2)) -
        ∫ u in (‖y‖ / 2)..1, (1 - u ^ 2) ^ (((0 + 1 : ℕ) : ℝ) / 2) =
        ∫ u in (0 : ℝ)..(‖y‖ / 2), √(1 - u ^ 2) := by
      rw [← hsplit, add_sub_cancel_right]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp [Real.sqrt_eq_rpow]
    rw [hdiff]
  let t : ℝ := ‖r‖ / (2 * L)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr hlt
  have hty : ‖y‖ / 2 = t := by rw [hy_norm]; dsimp [t]; ring
  have hprim : ∫ u in (0 : ℝ)..t, √(1 - u ^ 2) =
      (Real.arcsin t + t * √(1 - t ^ 2)) / 2 := by
    let F : ℝ → ℝ := fun u ↦ (Real.arcsin u + u * √(1 - u ^ 2)) / 2
    have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt F (√(1 - x ^ 2)) x := fun x hx ↦ by
      rw [Set.uIcc_of_le ht0] at hx
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht1]
      have hsq_pos : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
      have hx1 : x ≠ -1 := by linarith [hx.1]
      have hx2 : x ≠ 1 := by linarith [hx.2, ht1]
      have ha := Real.hasDerivAt_arcsin hx1 hx2
      have hb : HasDerivAt (fun u : ℝ ↦ √(1 - u ^ 2)) ((-2 * x) / (2 * √(1 - x ^ 2))) x :=
        ((hasDerivAt_pow 2 x).const_sub 1).sqrt hpos.ne' |>.congr_deriv (by ring)
      have hc := ((ha.add ((hasDerivAt_id x).mul hb)).div_const 2)
      refine hc.congr_deriv ?_
      simp only [id_eq]
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt hpos.le]
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.sqrt (by fun_prop)).intervalIntegrable 0 t)
    simpa [F] using heq
  rw [hscale, show torquatoBallOverlap 2 1 y = 1 - (1 - torquatoBallOverlap 2 1 y) by ring, hsub,
    hty, hprim, hc2, Real.arccos_eq_pi_div_two_sub_arcsin t]
  dsimp [t]
  field_simp [Real.pi_ne_zero]
  ring

end ExactBallOverlap

/-! ### 3. General `m ≥ 1` Lipschitz Bound, Cubic Remainder, and Erratum #6.1–6.2 -/

section BoundsAndErratum6

private lemma integral_unit_rpow_eq_one_sub {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ u in (0 : ℝ)..x, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) ≤ x := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2))
      volume 0 x :=
    (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2, hx1]) with h0 | hpos
      · right; positivity
      · left; exact hpos.ne').intervalIntegrable_of_Icc hx0
  calc ∫ u in (0 : ℝ)..x, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)
      ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) := intervalIntegral.integral_mono_on hx0 hint1
        intervalIntegrable_const fun u hu ↦ Real.rpow_le_one (by nlinarith [hu.1, hu.2, hx1])
          (by nlinarith [sq_nonneg u]) (by positivity)
    _ = x := by simp

/-- Sharp normalization bound `1 ≤ 2 * torquatoLinearCoeff m` for all `m ≥ 1`. -/
theorem one_le_two_mul_torquatoLinearCoeff {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ 2 * torquatoLinearCoeff m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [torquatoLinearCoeff_def]
    norm_num
    rw [gamma_three_halves]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    have hunit0 := torquatoLinearCoeff_integral_unit n
    have hle := integral_unit_rpow_eq_one_sub (n := n) zero_le_one le_rfl
    have hcpos : 0 < 2 * torquatoLinearCoeff (n + 2) := mul_pos two_pos (torquatoLinearCoeff_pos hm)
    calc (1 : ℝ) = 2 * torquatoLinearCoeff (n + 2) *
          ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := hunit0
      _ ≤ 2 * torquatoLinearCoeff (n + 2) * 1 := mul_le_mul_of_nonneg_left hle hcpos.le
      _ = 2 * torquatoLinearCoeff (n + 2) := mul_one _

/-- **Sharp Lipschitz bound on `1 - γ_m(L; r)`** for all `m ≥ 1`, `L > 0`, and all
`r : EuclideanSpace ℝ (Fin m)`: `0 ≤ 1 - torquatoBallOverlap m L r ≤ c_m * (‖r‖ / L)`. -/
theorem torquatoBallOverlap_one_sub_le {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    (r : EuclideanSpace ℝ (Fin m)) :
    0 ≤ 1 - torquatoBallOverlap m L r ∧
      1 - torquatoBallOverlap m L r ≤ torquatoLinearCoeff m * (‖r‖ / L) := by
  refine ⟨sub_nonneg.mpr (torquatoBallOverlap_le_one m L r), ?_⟩
  by_cases hle : 2 * L ≤ ‖r‖
  · rw [torquatoBallOverlap_eq_zero_of_two_mul_le m hle, sub_zero]
    have h2 : 2 ≤ ‖r‖ / L := (le_div_iff₀ hL).mpr hle
    calc (1 : ℝ) ≤ 2 * torquatoLinearCoeff m := one_le_two_mul_torquatoLinearCoeff hm
      _ = torquatoLinearCoeff m * 2 := mul_comm _ _
      _ ≤ torquatoLinearCoeff m * (‖r‖ / L) :=
          mul_le_mul_of_nonneg_left h2 (torquatoLinearCoeff_pos hm).le
  have hlt : ‖r‖ < 2 * L := lt_of_not_ge hle
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hc1 : torquatoLinearCoeff 1 = 1 / 2 := by
      rw [torquatoLinearCoeff_def]
      norm_num
      rw [gamma_three_halves]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [torquatoBallOverlap_fin_one hL r,
      max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt.le)), hc1]
    linarith [show 1 - (1 - ‖r‖ / (2 * L)) = (1 / 2 : ℝ) * (‖r‖ / L) by ring]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    let y : EuclideanSpace ℝ (Fin (n + 2)) := L⁻¹ • r
    have hy_norm : ‖y‖ = ‖r‖ / L := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_eq_div]
    have hy2 : ‖y‖ < 2 := by rw [hy_norm, div_lt_iff₀ hL]; exact hlt
    have hscale : torquatoBallOverlap (n + 2) L r = torquatoBallOverlap (n + 2) 1 y := by
      conv_lhs => rw [show r = L • y by simp [y, smul_smul, hL.ne'],
        torquatoBallOverlap_scale (n + 2) hL y]
    have hunit0 := torquatoLinearCoeff_integral_unit n
    have hint01 := intervalIntegrable_one_sub_sq_unit n
    have hy_mem : ‖y‖ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.1, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hy_mem.2))
      (hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.2, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hy_mem.1 le_rfl))
    rw [hscale, torquatoBallOverlap_unit_eq_integral n hy2]
    have heq : 1 - 2 * torquatoLinearCoeff (n + 2) *
          ∫ u in (‖y‖ / 2)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) =
        2 * torquatoLinearCoeff (n + 2) *
          ∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      conv_lhs => lhs; rw [hunit0, ← hsplit]
      ring
    rw [heq]
    calc 2 * torquatoLinearCoeff (n + 2) *
          ∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)
        ≤ 2 * torquatoLinearCoeff (n + 2) * (‖y‖ / 2) :=
          mul_le_mul_of_nonneg_left (integral_unit_rpow_eq_one_sub hy_mem.1 hy_mem.2)
            (mul_pos two_pos (torquatoLinearCoeff_pos hm)).le
      _ = torquatoLinearCoeff (n + 2) * (‖r‖ / L) := by rw [hy_norm]; ring

private lemma one_sub_one_sub_sq_rpow_le {p u : ℝ} (hp : 1 / 2 ≤ p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - (1 - u ^ 2) ^ p ∧ 1 - (1 - u ^ 2) ^ p ≤ max 1 p * u ^ 2 := by
  have h01 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hle1 : (1 - u ^ 2) ^ p ≤ 1 := Real.rpow_le_one h01 (by nlinarith [sq_nonneg u]) (by linarith)
  refine ⟨sub_nonneg.mpr hle1, ?_⟩
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · simp only [one_pow, sub_self, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, mul_one,
      le_max_iff, le_refl, true_or]
  rcases lt_or_ge p 1 with hp1 | hp1
  · have hpow1 : (1 - u ^ 2) ^ (1 : ℝ) ≤ (1 - u ^ 2) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge (by nlinarith [hu0, hu1_lt]) (by nlinarith [sq_nonneg u])
        hp1.le
    rw [Real.rpow_one] at hpow1
    calc 1 - (1 - u ^ 2) ^ p ≤ 1 - (1 - u ^ 2) := by linarith
      _ = u ^ 2 := by ring
      _ ≤ max 1 p * u ^ 2 := le_mul_of_one_le_left (sq_nonneg u) (le_max_left _ _)
  · rcases eq_or_lt_of_le (sq_nonneg u) with hu0_eq | hu2_pos
    · have hu_eq : u = 0 := sq_eq_zero_iff.mp hu0_eq.symm
      subst hu_eq; simp
    · let t := u ^ 2
      have ht1 : t < 1 := by nlinarith [hu0, hu1_lt]
      have hd : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p)
          (-p * (1 - x) ^ (p - 1)) x := fun x hx ↦ by
        have hx1 : 0 < 1 - x := by linarith [hx.2, ht1]
        have hd0 := (((hasDerivAt_id x).const_sub 1).rpow_const (p := p) (Or.inl hx1.ne'))
        rw [show (1 - id x) = 1 - x from rfl] at hd0
        exact hd0.congr_deriv (by ring)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (1 - s) ^ p)
        (fun x ↦ -p * (1 - x) ^ (p - 1)) hu2_pos (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
          Or.inl (by linarith [hx.2, ht1])) fun x hx ↦ hd x (Ioo_subset_Icc_self hx)
      rw [sub_zero, sub_zero, Real.one_rpow, eq_div_iff hu2_pos.ne'] at hslope
      have hc1 : (1 - c) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [hc.2, ht1]) (by linarith [hc.1]) (by linarith)
      have heq : 1 - (1 - t) ^ p = p * (1 - c) ^ (p - 1) * t := by linarith
      rw [show (1 - u ^ 2) ^ p = (1 - t) ^ p from rfl, heq]
      calc p * (1 - c) ^ (p - 1) * t ≤ p * 1 * t := by gcongr
        _ = p * u ^ 2 := by rw [mul_one]
        _ ≤ max 1 p * u ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u)

/-- **Cubic Taylor remainder of `torquatoBallOverlap`** for all `m ≥ 1`:
`torquatoLinearCoeff m * (‖r‖ / L) - (1 - torquatoBallOverlap m L r)` is nonnegative for `‖r‖ < 2L`,
and globally `O((‖r‖ / L)^3)`. -/
theorem torquatoBallOverlap_linear_remainder {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ r : EuclideanSpace ℝ (Fin m),
      |1 - torquatoBallOverlap m L r - torquatoLinearCoeff m * (‖r‖ / L)| ≤
        C * (‖r‖ / L) ^ 3 := by
  let C₀ : ℝ := max 1 (torquatoLinearCoeff m * max 1 (((m : ℝ) - 1) / 2) / 12 +
    1 / 8 + torquatoLinearCoeff m / 4)
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun L hL r ↦ ?_⟩
  by_cases hle : 2 * L ≤ ‖r‖
  · have h2 : 2 ≤ ‖r‖ / L := (le_div_iff₀ hL).mpr hle
    have h4 : 4 ≤ (‖r‖ / L) ^ 2 := by nlinarith
    have h8 : 8 ≤ (‖r‖ / L) ^ 3 := by nlinarith
    have h1 : (1 : ℝ) ≤ (1 / 8 : ℝ) * (‖r‖ / L) ^ 3 := by linarith
    have ht : torquatoLinearCoeff m * (‖r‖ / L) ≤ (torquatoLinearCoeff m / 4) * (‖r‖ / L) ^ 3 := by
      have hle_pow : ‖r‖ / L ≤ (1 / 4 : ℝ) * (‖r‖ / L) ^ 3 := by nlinarith
      calc torquatoLinearCoeff m * (‖r‖ / L) ≤
            torquatoLinearCoeff m * ((1 / 4 : ℝ) * (‖r‖ / L) ^ 3) :=
          mul_le_mul_of_nonneg_left hle_pow (torquatoLinearCoeff_pos hm).le
        _ = (torquatoLinearCoeff m / 4) * (‖r‖ / L) ^ 3 := by ring
    rw [torquatoBallOverlap_eq_zero_of_two_mul_le m hle, sub_zero]
    have hc_pos : 0 ≤ torquatoLinearCoeff m * max (1 : ℝ) (((m : ℝ) - 1) / 2) :=
      mul_nonneg (torquatoLinearCoeff_pos hm).le
        (zero_le_one.trans (le_max_left (1 : ℝ) (((m : ℝ) - 1) / 2)))
    have hC₀ : 1 / 8 + torquatoLinearCoeff m / 4 ≤ C₀ :=
      le_trans (by linarith) (le_max_right _ _)
    calc |1 - torquatoLinearCoeff m * (‖r‖ / L)|
        ≤ |1| + |torquatoLinearCoeff m * (‖r‖ / L)| := abs_sub 1 _
      _ = 1 + torquatoLinearCoeff m * (‖r‖ / L) := by
          rw [abs_one, abs_of_nonneg (mul_nonneg (torquatoLinearCoeff_pos hm).le
            (div_nonneg (norm_nonneg r) hL.le))]
      _ ≤ (1 / 8 + torquatoLinearCoeff m / 4) * (‖r‖ / L) ^ 3 := by linarith
      _ ≤ C₀ * (‖r‖ / L) ^ 3 := mul_le_mul_of_nonneg_right hC₀ (by positivity)
  have hlt : ‖r‖ < 2 * L := lt_of_not_ge hle
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hc1 : torquatoLinearCoeff 1 = 1 / 2 := by
      rw [torquatoLinearCoeff_def]
      norm_num
      rw [gamma_three_halves]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [torquatoBallOverlap_fin_one hL r,
      max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt.le)), hc1,
      show 1 - (1 - ‖r‖ / (2 * L)) - 1 / 2 * (‖r‖ / L) = 0 by ring, abs_zero]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
    let y : EuclideanSpace ℝ (Fin (n + 2)) := L⁻¹ • r
    have hy_norm : ‖y‖ = ‖r‖ / L := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_eq_div]
    have hy2 : ‖y‖ < 2 := by rw [hy_norm, div_lt_iff₀ hL]; exact hlt
    have hscale : torquatoBallOverlap (n + 2) L r = torquatoBallOverlap (n + 2) 1 y := by
      conv_lhs => rw [show r = L • y by simp [y, smul_smul, hL.ne'],
        torquatoBallOverlap_scale (n + 2) hL y]
    have hunit0 := torquatoLinearCoeff_integral_unit n
    have hint01 := intervalIntegrable_one_sub_sq_unit n
    have hy_mem : ‖y‖ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have hint_pre : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2))
        volume 0 (‖y‖ / 2) :=
      hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.1, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hy_mem.2)
    have hint_post : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2))
        volume (‖y‖ / 2) 1 :=
      hint01.mono_set (by
        rw [Set.uIcc_of_le hy_mem.2, Set.uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hy_mem.1 le_rfl)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_pre hint_post
    let p : ℝ := ((n + 1 : ℕ) : ℝ) / 2
    have hp : 1 / 2 ≤ p := by
      dsimp [p]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    have hp_eq : p = (((n + 2 : ℕ) : ℝ) - 1) / 2 := by dsimp [p]; push_cast; ring
    have heq : 1 - torquatoBallOverlap (n + 2) L r - torquatoLinearCoeff (n + 2) * (‖r‖ / L) =
        -(2 * torquatoLinearCoeff (n + 2) * ∫ u in (0 : ℝ)..(‖y‖ / 2),
          (1 - (1 - u ^ 2) ^ p)) := by
      rw [hscale, torquatoBallOverlap_unit_eq_integral n hy2]
      conv_lhs => lhs; lhs; rw [hunit0, ← hsplit]
      have hconst : ∫ _ in (0 : ℝ)..(‖y‖ / 2), (1 : ℝ) = ‖y‖ / 2 := by simp
      rw [show torquatoLinearCoeff (n + 2) * (‖r‖ / L) =
          2 * torquatoLinearCoeff (n + 2) * ∫ _ in (0 : ℝ)..(‖y‖ / 2), (1 : ℝ) by
        rw [hconst, hy_norm]; ring]
      rw [show (2 * torquatoLinearCoeff (n + 2) *
            ((∫ x in (0 : ℝ)..(‖y‖ / 2), (1 - x ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) +
              ∫ x in (‖y‖ / 2)..1, (1 - x ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) -
            2 * torquatoLinearCoeff (n + 2) *
              ∫ u in (‖y‖ / 2)..1, (1 - u ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2)) -
            2 * torquatoLinearCoeff (n + 2) * ∫ _ in (0 : ℝ)..(‖y‖ / 2), (1 : ℝ) =
          -(2 * torquatoLinearCoeff (n + 2) * ((∫ _ in (0 : ℝ)..(‖y‖ / 2), (1 : ℝ)) -
            ∫ x in (0 : ℝ)..(‖y‖ / 2), (1 - x ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2))) by ring]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_pre]
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - (1 - u ^ 2) ^ p) :=
      intervalIntegral.integral_nonneg hy_mem.1 fun u hu ↦
        (one_sub_one_sub_sq_rpow_le hp hu.1 (hu.2.trans hy_mem.2)).1
    have hle_int : (∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - (1 - u ^ 2) ^ p)) ≤
        max 1 p * ((‖y‖ / 2) ^ 3 / 3) := by
      have hint_sub : IntervalIntegrable (fun u : ℝ ↦ 1 - (1 - u ^ 2) ^ p) volume 0 (‖y‖ / 2) :=
        intervalIntegrable_const.sub hint_pre
      have hint_sq : IntervalIntegrable (fun u : ℝ ↦ max 1 p * u ^ 2) volume 0 (‖y‖ / 2) :=
        (by fun_prop : Continuous fun u : ℝ ↦ max 1 p * u ^ 2).intervalIntegrable _ _
      calc ∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - (1 - u ^ 2) ^ p)
          ≤ ∫ u in (0 : ℝ)..(‖y‖ / 2), max 1 p * u ^ 2 :=
            intervalIntegral.integral_mono_on hy_mem.1 hint_sub hint_sq fun u hu ↦
              (one_sub_one_sub_sq_rpow_le hp hu.1 (hu.2.trans hy_mem.2)).2
        _ = max 1 p * ((‖y‖ / 2) ^ 3 / 3) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (mul_pos two_pos (torquatoLinearCoeff_pos hm)).le
      hnonneg)]
    calc 2 * torquatoLinearCoeff (n + 2) * ∫ u in (0 : ℝ)..(‖y‖ / 2), (1 - (1 - u ^ 2) ^ p)
        ≤ 2 * torquatoLinearCoeff (n + 2) * (max 1 p * ((‖y‖ / 2) ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left hle_int (mul_pos two_pos (torquatoLinearCoeff_pos hm)).le
      _ = (torquatoLinearCoeff (n + 2) * max 1 ((((n + 2 : ℕ) : ℝ) - 1) / 2) / 12) *
            (‖r‖ / L) ^ 3 := by
          rw [hy_norm, hp_eq]; ring
      _ ≤ (torquatoLinearCoeff (n + 2) * max 1 ((((n + 2 : ℕ) : ℝ) - 1) / 2) / 12 +
            1 / 8 + torquatoLinearCoeff (n + 2) / 4) * (‖r‖ / L) ^ 3 := by
          have hc : 0 ≤ torquatoLinearCoeff (n + 2) := (torquatoLinearCoeff_pos hm).le
          have hr3 : 0 ≤ (‖r‖ / L) ^ 3 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hr3
      _ ≤ C₀ * (‖r‖ / L) ^ 3 := by gcongr; exact le_max_right _ _

/-- **Erratum #6.1–6.2 (`main.tex:1594-1598, 1622, 1630, 1646`)**:
1. The paper's `c(d) = 2 * Γ(1 + d/2) / (√π * Γ((d + 1)/2))` (`main.tex:1596`) uses the bulk
   dimension `d` instead of the interface dimension `m = d - 1` and carries a spurious factor `2`:
   at `d = 2` (`m = 1`) it equals `4 / π` vs `1 / 2`, and at `d = 3` (`m = 2`) it equals `3 / 2`
   vs `2 / π` (even dropping the factor `2` gives `3 / 4 ≠ 2 / π`).
2. Replacing the `ball 0 (2 * L)` domain (`eq:var_from_cxx`) with `Ω = ball 0 L` (`main.tex:1598,
   1622, 1630, 1646`) omits the strictly positive annulus `L ≤ ‖r‖ < 2 * L` (`C ≡ 1` gives
   `∫ r in ball 0 L, 1 * γ_m(L; r) < ∫ r, 1 * γ_m(L; r)`). -/
theorem erratum_torquato_coeff_and_domain :
    (2 * Real.Gamma (1 + (2 : ℝ) / 2) / (√Real.pi * Real.Gamma (((2 : ℝ) + 1) / 2)) =
        4 / Real.pi ∧
      torquatoLinearCoeff (2 - 1) = 1 / 2 ∧
      (4 : ℝ) / Real.pi ≠ 1 / 2) ∧
    (2 * Real.Gamma (1 + (3 : ℝ) / 2) / (√Real.pi * Real.Gamma (((3 : ℝ) + 1) / 2)) =
        3 / 2 ∧
      torquatoLinearCoeff (3 - 1) = 2 / Real.pi ∧
      (3 : ℝ) / 2 ≠ 2 / Real.pi) ∧
    (∫ r in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (1 : ℝ) * torquatoBallOverlap 1 1 r <
      ∫ r : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * torquatoBallOverlap 1 1 r) := by
  have hpi_pos := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hc1 : torquatoLinearCoeff 1 = 1 / 2 := by
    rw [torquatoLinearCoeff_def]
    norm_num
    rw [gamma_three_halves]; field_simp [hsq]
  have hc2 : torquatoLinearCoeff 2 = 2 / Real.pi := by
    rw [torquatoLinearCoeff_def]
    norm_num
    rw [gamma_three_halves]
    field_simp [hsq]
    rw [Real.sq_sqrt hpi_pos.le]
  refine ⟨⟨?_, hc1, ?_⟩, ⟨?_, hc2, ?_⟩, ?_⟩
  · norm_num
    rw [gamma_three_halves]
    field_simp [hsq]
    rw [Real.sq_sqrt hpi_pos.le]; ring
  · intro h
    have hpi : Real.pi = 8 := by
      have := congrArg (· * Real.pi) h; field_simp [hpi_ne] at this; linarith
    linarith [Real.pi_lt_four]
  · have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    norm_num [hG2]
    rw [gamma_five_halves]
    field_simp [hsq]; ring
  · intro h
    have hpi : 3 * Real.pi = 4 := by
      have := congrArg (· * (2 * Real.pi)) h; field_simp [hpi_ne] at this; linarith
    linarith [Real.pi_gt_three]
  · let e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun _ ↦ x
        invFun := fun v ↦ v 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by ext i; fin_cases i; rfl
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl
        norm_map' := fun x ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
    have hv1 : interfaceFluxVariance (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
        (ball 0 1) = (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal *
          ∫ r : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * torquatoBallOverlap 1 1 r :=
      (interfaceFluxVariance_eq_mul_torquatoBallOverlap (m := 1) le_rfl one_pos
        (integrableOn_const (C := (1 : ℝ)) (hs := isBounded_ball.measure_lt_top.ne)
          (hC := eNorm_ne_top))).1
    have hpre1 : e1 ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = Ioo (-1 : ℝ) 1 := by
      ext x
      rw [mem_preimage, mem_ball_zero_iff, e1.norm_map, Real.norm_eq_abs, abs_lt]
      rfl
    have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal = 2 := by
      rw [← e1.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, hpre1,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hvar_val : interfaceFluxVariance (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
        (ball 0 1) = 4 := by
      rw [interfaceFluxVariance_def]
      simp_rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol]
      norm_num
    have hfull : (∫ r : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * torquatoBallOverlap 1 1 r) = 2 := by
      rw [hvol, hvar_val] at hv1
      linarith
    have hball_le : (∫ r in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (1 : ℝ) * torquatoBallOverlap 1 1 r) ≤
        (∫ r in Ioo (-1 : ℝ) 1, (1 - |r| / 2)) := by
      rw [← e1.measurePreserving.setIntegral_preimage_emb e1.toHomeomorph.measurableEmbedding
        (fun r ↦ (1 : ℝ) * torquatoBallOverlap 1 1 r) (ball 0 1), hpre1]
      refine le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_)
      rw [one_mul, torquatoBallOverlap_fin_one one_pos, e1.norm_map, Real.norm_eq_abs, mul_one,
        max_eq_right (sub_nonneg.mpr (by linarith [abs_lt.mpr hx]))]
    have hIoo : ∫ x in Ioo (-1 : ℝ) 1, (1 - |x| / 2) = 3 / 2 := by
      let g : ℝ → ℝ := fun x ↦ 1 - |x| / 2
      have hg : Continuous g := by fun_prop
      have hsplit : (∫ x in Ioo (-1 : ℝ) 1, g x) =
          (∫ x in (-1 : ℝ)..0, 1 + x / 2) + ∫ x in (0 : ℝ)..1, 1 - x / 2 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)]
        congr 1
        · refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
          dsimp only [g]; rw [abs_of_nonpos hx.2]; ring
        · refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at hx
          dsimp only [g]; rw [abs_of_nonneg hx.1]
      have h1 : ∫ x in (-1 : ℝ)..0, 1 + x / 2 = 3 / 4 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous fun x : ℝ ↦ x / 2).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
        norm_num
      have h2 : ∫ x in (0 : ℝ)..1, 1 - x / 2 = 3 / 4 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun x : ℝ ↦ x / 2).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
        norm_num
      rw [hsplit, h1, h2]; norm_num
    linarith

end BoundsAndErratum6

end Papers.arxiv_2109_05288

end
