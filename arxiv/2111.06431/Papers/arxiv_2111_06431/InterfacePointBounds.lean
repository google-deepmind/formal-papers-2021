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

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.BeamWeightedHardy
import Papers.arxiv_2111_06431.ContradictionEstimates
import Papers.arxiv_2111_06431.HardyInterpolation
import Papers.arxiv_2111_06431.InterfaceEstimates
import Papers.arxiv_2111_06431.StepanovHardy

/-!
# Simultaneous Interior Interface Point Selection (`(4.39)`)

Formalization of the simultaneous interior interface point bound (`(4.39)`) in
Section 4 of Fathi Hassine, *Stabilization for Euler-Bernoulli beam equation
with a local degenerated Kelvin-Voigt damping* (`arXiv:2111.06431v1`,
`Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».exists_interface_point_bound` (`(4.39)`): simultaneous
  selection of `ξ ∈ [λ^{-δ}/2, λ^{-δ}]` controlling `|v(ξ)| + |v'(ξ)| + |M(ξ)| + |M'(ξ)|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section InterfaceSelection

private lemma exists_point_sum_le_sqrt_l2 {a b : ℝ} (hab : a < b)
    {f₁ f₂ f₃ f₄ : ℝ → ℂ}
    (hc₁ : ContinuousOn f₁ (Icc a b)) (hc₂ : ContinuousOn f₂ (Icc a b))
    (hc₃ : ContinuousOn f₃ (Icc a b)) (hc₄ : ContinuousOn f₄ (Icc a b)) :
    ∃ ξ ∈ Icc a b,
      ‖f₁ ξ‖ + ‖f₂ ξ‖ + ‖f₃ ξ‖ + ‖f₄ ξ‖ ≤
        (b - a) ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (∫ x in Ioo a b, ‖f₁ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo a b, ‖f₂ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo a b, ‖f₃ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo a b, ‖f₄ x‖ ^ 2)) := by
  let S : ℝ → ℝ := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖ + ‖f₃ x‖ + ‖f₄ x‖
  have hS_cont : ContinuousOn S (Icc a b) :=
    ((hc₁.norm.add hc₂.norm).add hc₃.norm).add hc₄.norm
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hS_cont
  have h_l1_le_l2 : ∀ g : ℝ → ℂ, ContinuousOn g (Icc a b) →
      ∫ x in Ioo a b, ‖g x‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ x in Ioo a b, ‖g x‖ ^ 2) := by
    intro g hg
    have hf_sq : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (Ioo a b) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hg_sq : IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Ioo a b) volume :=
      (hg.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hfg : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) * ‖g x‖) (Ioo a b) volume :=
      (hg.norm.const_mul 1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hcs := l2_cauchy_schwarz_Ioo hf_sq hg_sq hfg
    have h1_int : ∫ _ in Ioo a b, (1 : ℝ) ^ 2 = b - a := by
      simp [max_eq_left (sub_nonneg.mpr hab.le)]
    have hg_nn : 0 ≤ ∫ x in Ioo a b, ‖g x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hsq : (∫ x in Ioo a b, ‖g x‖) ^ 2 ≤
        (Real.sqrt (b - a) * Real.sqrt (∫ x in Ioo a b, ‖g x‖ ^ 2)) ^ 2 := by
      calc (∫ x in Ioo a b, ‖g x‖) ^ 2
          = (∫ x in Ioo a b, (1 : ℝ) * ‖g x‖) ^ 2 := by simp only [one_mul]
        _ ≤ (∫ _ in Ioo a b, (1 : ℝ) ^ 2) * (∫ x in Ioo a b, ‖g x‖ ^ 2) := hcs
        _ = (b - a) * (∫ x in Ioo a b, ‖g x‖ ^ 2) := by rw [h1_int]
        _ = (Real.sqrt (b - a) * Real.sqrt (∫ x in Ioo a b, ‖g x‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le), Real.sq_sqrt hg_nn]
    have hg_l1_nn : 0 ≤ ∫ x in Ioo a b, ‖g x‖ :=
      setIntegral_nonneg (μ := volume) measurableSet_Ioo fun _ _ ↦ norm_nonneg _
    nlinarith [hg_l1_nn,
      mul_nonneg (Real.sqrt_nonneg (b - a)) (Real.sqrt_nonneg (∫ x in Ioo a b, ‖g x‖ ^ 2))]
  have hS_int : (b - a) * S ξ ≤
      (∫ x in Ioo a b, ‖f₁ x‖) + (∫ x in Ioo a b, ‖f₂ x‖) +
      (∫ x in Ioo a b, ‖f₃ x‖) + (∫ x in Ioo a b, ‖f₄ x‖) := by
    have hi1 : IntegrableOn (fun x ↦ ‖f₁ x‖) (Ioo a b) volume :=
      hc₁.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x ↦ ‖f₂ x‖) (Ioo a b) volume :=
      hc₂.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun x ↦ ‖f₃ x‖) (Ioo a b) volume :=
      hc₃.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi4 : IntegrableOn (fun x ↦ ‖f₄ x‖) (Ioo a b) volume :=
      hc₄.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hconst : ∫ _ in Ioo a b, S ξ = (b - a) * S ξ := by
      simp [MeasureTheory.integral_const, max_eq_left (sub_nonneg.mpr hab.le)]
    have hle : ∫ _ in Ioo a b, S ξ ≤ ∫ x in Ioo a b, S x :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
        (((hi1.add hi2).add hi3).add hi4) measurableSet_Ioo
        fun x hx ↦ hξ_min (Ioo_subset_Icc_self hx)
    have heq : ∫ x in Ioo a b, S x =
        (∫ x in Ioo a b, ‖f₁ x‖) + (∫ x in Ioo a b, ‖f₂ x‖) +
        (∫ x in Ioo a b, ‖f₃ x‖) + (∫ x in Ioo a b, ‖f₄ x‖) := by
      dsimp only [S]
      rw [MeasureTheory.integral_add
            (f := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖ + ‖f₃ x‖) (g := fun x ↦ ‖f₄ x‖)
            ((hi1.add hi2).add hi3) hi4,
        MeasureTheory.integral_add
            (f := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖) (g := fun x ↦ ‖f₃ x‖)
            (hi1.add hi2) hi3,
        MeasureTheory.integral_add (f := fun x ↦ ‖f₁ x‖) (g := fun x ↦ ‖f₂ x‖) hi1 hi2]
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hinv_sqrt : (b - a)⁻¹ * Real.sqrt (b - a) = (b - a) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (b - a)⁻¹ = (b - a) ^ (-1 : ℝ) := (Real.rpow_neg_one (b - a)).symm
    rw [h1, ← Real.rpow_add hba_pos]
    congr 1; norm_num
  refine ⟨ξ, hξ_mem, ?_⟩
  have h1 := h_l1_le_l2 f₁ hc₁
  have h2 := h_l1_le_l2 f₂ hc₂
  have h3 := h_l1_le_l2 f₃ hc₃
  have h4 := h_l1_le_l2 f₄ hc₄
  have hsum : (b - a) * S ξ ≤ Real.sqrt (b - a) *
      (Real.sqrt (∫ x in Ioo a b, ‖f₁ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo a b, ‖f₂ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo a b, ‖f₃ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo a b, ‖f₄ x‖ ^ 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hba_pos.le)
  have hcancel : (b - a)⁻¹ * ((b - a) * S ξ) = S ξ := by
    rw [← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]
  rw [hcancel, ← mul_assoc, hinv_sqrt] at hmul
  exact hmul

private lemma exists_h2_extension_on_subinterval {c d : ℝ} (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    {M M' : ℝ → ℂ} (hp : IsBeamH2Pair M M') :
    ∃ M_ext : ℝ → ℂ, IsInH2Interval c d M_ext ∧
      (∀ x ∈ Icc c d, M_ext x = M x) ∧
      (∀ x ∈ Icc c d, deriv M_ext x = M' x) := by
  let M'_ext : ℝ → ℂ := fun x ↦ M' (max c (min d x))
  have hM'_ext_eq : ∀ x ∈ Icc c d, M'_ext x = M' x := fun x hx ↦ by
    dsimp only [M'_ext]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hM'_ext_cont : Continuous M'_ext := by
    have hclamp_cont : Continuous (fun x : ℝ ↦ max c (min d x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_maps : MapsTo (fun x : ℝ ↦ max c (min d x)) univ (Icc c d) := fun x _ ↦
      ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
    exact continuousOn_univ.mp
      ((hp.2.continuousOn.mono (Icc_subset_Icc hc hd)).comp hclamp_cont.continuousOn hclamp_maps)
  let M_ext : ℝ → ℂ := fun x ↦ M c + ∫ s in c..x, M'_ext s
  have hM_ext_hasDeriv : ∀ x : ℝ, HasDerivAt M_ext (M'_ext x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right
      (hM'_ext_cont.intervalIntegrable _ _)
      (hM'_ext_cont.stronglyMeasurableAtFilter _ _)
      hM'_ext_cont.continuousAt).const_add (M c)
  have hM_ext_cont : Continuous M_ext :=
    Differentiable.continuous fun x ↦ (hM_ext_hasDeriv x).differentiableAt
  have hM_ext_deriv : deriv M_ext = M'_ext := funext fun x ↦ (hM_ext_hasDeriv x).deriv
  have hM_ext_eq : ∀ x ∈ Icc c d, M_ext x = M x := fun x hx ↦ by
    dsimp only [M_ext]
    have hint : ∫ s in c..x, M'_ext s = ∫ s in c..x, M' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hx.1] at hs
        exact hM'_ext_eq s ⟨hs.1, hs.2.trans hx.2⟩
    have hm1_c : IntervalIntegrable M' volume (-1) c :=
      (hp.2.isInL2Interval.intervalIntegrable (by norm_num)).mono_set
        (by rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            exact Icc_subset_Icc le_rfl (hcd.le.trans hd))
    have hc_x : IntervalIntegrable M' volume c x :=
      (hp.2.isInL2Interval.intervalIntegrable (by norm_num)).mono_set
        (by rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            exact Icc_subset_Icc hc (hx.2.trans hd))
    have hadd_int := intervalIntegral.integral_add_adjacent_intervals hm1_c hc_x
    have hMc := hp.1 c ⟨hc, hcd.le.trans hd⟩
    have hMx := hp.1 x ⟨hc.trans hx.1, hx.2.trans hd⟩
    rw [hint, hMc, add_assoc, hadd_int, ← hMx]
  have hM'_h1 : TauCeti.IsInH1Interval c d M' :=
    isInH1Interval_subinterval_right hc hcd.le hd hp.2
  have hM_ext_h1 : TauCeti.IsInH1Interval c d M_ext :=
    TauCeti.isInH1Interval_of_hasDerivAt_off_countable hM_ext_cont.continuousOn countable_empty
      (fun t _ ↦ hM_ext_hasDeriv t)
      (TauCeti.isInL2Interval_iff.mp
        (TauCeti.isInL2Interval_of_continuousOn hM'_ext_cont.continuousOn))
  have hdM_ext_h1 : TauCeti.IsInH1Interval c d (deriv M_ext) := by
    rw [hM_ext_deriv]
    refine TauCeti.isInH1Interval_of_integral_eq_sub hM'_ext_cont.continuousOn
      hM'_h1.memLp_deriv fun x hx ↦ ?_
    rw [hM'_ext_eq x (Ioo_subset_Icc_self hx), hM'_ext_eq c (left_mem_Icc.mpr hcd.le),
      hM'_h1.integral_deriv_eq_sub (left_mem_Icc.mpr hcd.le) (Ioo_subset_Icc_self hx)]
  exact ⟨M_ext, ⟨hM_ext_h1, hdM_ext_h1⟩, hM_ext_eq, fun x hx ↦ by
    rw [hM_ext_deriv]; exact hM'_ext_eq x hx⟩

private lemma rpow_neg_delta_subinterval {lam δ : ℝ} (hlam : 1 ≤ lam) (hδ : 0 < δ) :
    0 < lam ∧ 0 < lam ^ (-δ) ∧ lam ^ (-δ) ≤ 1 ∧ 0 < lam ^ (-δ) / 2 ∧
      lam ^ (-δ) / 2 < lam ^ (-δ) ∧ Icc (lam ^ (-δ) / 2) (lam ^ (-δ)) ⊆ Icc (-1) 1 := by
  have hlam_pos : 0 < lam := by linarith
  have hr_pos : 0 < lam ^ (-δ) := Real.rpow_pos_of_pos hlam_pos _
  have hr_le1 : lam ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith)
  have hr_half_pos : 0 < lam ^ (-δ) / 2 := half_pos hr_pos
  exact ⟨hlam_pos, hr_pos, hr_le1, hr_half_pos, half_lt_self hr_pos,
    Icc_subset_Icc (by linarith) hr_le1⟩

private lemma subinterval_M_l2_le {a : ℝ → ℝ} {α κ c_a C_a K_a δ lam : ℝ}
    (ha : DampingAssumption a α κ) (hc_a : 0 < c_a)
    (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (hC_a : 0 < C_a) (ha_up : ∀ x ∈ Ioo (0 : ℝ) 1, a x ≤ C_a * x ^ α)
    (hK_a : 0 < K_a) (hδ : 0 < δ) (hlam : 1 ≤ lam)
    (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    {B₁ : ℝ} (hB₁_nn : 0 ≤ B₁)
    (h_dv_le_B₁ : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ B₁ ^ 2)
    (h_du_le_B₁ : ∫ x in Ioo (0 : ℝ) 1,
      a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
      (2 * K_a) * lam ^ (-2 : ℝ) * B₁ ^ 2) :
    Real.sqrt (∫ x in Ioo (lam ^ (-δ) / 2) (lam ^ (-δ)), ‖M x‖ ^ 2) ≤
      (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁ := by
  set r : ℝ := lam ^ (-δ)
  obtain ⟨hlam_pos, hr_pos, hr_le1, hr_half_pos, _, hsub_icc⟩ :=
    rpow_neg_delta_subinterval hlam hδ
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo hr_half_pos.le hr_le1
  have hsub_beam : Ioo (r / 2) r ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by linarith) hr_le1
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  have hsq_u : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  have hM_ae_sub : M =ᵐ[volume.restrict (Ioo (r / 2) r)] fun x ↦
      (u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_beam hM_ae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, dampingCoeff_of_pos a (lt_trans hr_half_pos hxIoo.1)]
  have ha_cont_sub : ContinuousOn a (Ioo (r / 2) r) :=
    ha.2.2.2.2.2.2.1.mono (Ioo_subset_Ico_self.trans' hsub_oo)
  have ha_meas_sub : AEStronglyMeasurable a (volume.restrict (Ioo (r / 2) r)) :=
    ha_cont_sub.aestronglyMeasurable measurableSet_Ioo
  have hv_meas_sub : AEStronglyMeasurable (fun x : ℝ ↦ ‖(vH.1 : BeamL2) x‖)
      (volume.restrict (Ioo (r / 2) r)) :=
    ((Lp.memLp vH.1).mono_measure
      (Measure.restrict_mono_set volume hsub_beam)).aestronglyMeasurable.norm
  have hM_sq : ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 ≤
      2 * (∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2) +
        2 * (∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2) := by
    have hi_M : IntegrableOn (fun x : ℝ ↦ ‖M x‖ ^ 2) (Ioo (r / 2) r) volume :=
      ((hp.isInH1Interval.continuousOn.mono hsub_icc).norm.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi_u2 : IntegrableOn (fun x : ℝ ↦ 2 * ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (r / 2) r) volume :=
      (hsq_u.mono_set hsub_beam).const_mul 2
    have hi_v2 : IntegrableOn (fun x : ℝ ↦ 2 * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2)
        (Ioo (r / 2) r) volume := by
      have hdom := ((integrableOn_damping_secondDeriv ha vH).mono_set hsub_oo).const_mul
        (2 * C_a * r ^ α)
      refine hdom.mono' (aestronglyMeasurable_const.mul ((ha_meas_sub.mul hv_meas_sub).pow 2))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
      have hx01 := hsub_oo hx
      have hax_nn : 0 ≤ a x := ha.2.2.2.1 x ⟨hx01.1.le, hx01.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
      have hup := (ha_up x hx01).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx01.1.le hx.2.le ha.1.le) hC_a.le)
      calc 2 * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2
          = 2 * a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by ring
        _ ≤ (2 * C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hax_nn (sq_nonneg _))
    have h1 : ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 ≤
        ∫ x in Ioo (r / 2) r,
          (2 * ‖(u.1 : BeamL2) x‖ ^ 2 + 2 * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2) := by
      refine setIntegral_mono_ae_restrict hi_M (hi_u2.add hi_v2) ?_
      filter_upwards [hM_ae_sub, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      have hx01 := hsub_oo hxIoo
      rw [hx]
      have htri : ‖(u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x‖ ≤
          ‖(u.1 : BeamL2) x‖ + a x * ‖(vH.1 : BeamL2) x‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha.2.2.2.1 x ⟨hx01.1.le, hx01.2⟩)]
      have hsq1 : ‖(u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x‖ ^ 2 ≤
          (‖(u.1 : BeamL2) x‖ + a x * ‖(vH.1 : BeamL2) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(u.1 : BeamL2) x‖ - a x * ‖(vH.1 : BeamL2) x‖)]
    rw [MeasureTheory.integral_add hi_u2 hi_v2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h1
    exact h1
  have hu_sub_le : ∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      (2 : ℝ) ^ α * c_a⁻¹ * lam ^ (δ * α) *
        ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have hstep1 : ∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        ∫ x in Ioo (r / 2) r, (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * (a x * ‖(u.1 : BeamL2) x‖ ^ 2) := by
      refine setIntegral_mono_on (hsq_u.mono_set hsub_beam)
        (((integrableOn_damping_secondDeriv ha u).mono_set hsub_oo).const_mul _)
        measurableSet_Ioo fun x hx ↦ ?_
      have hx01 := hsub_oo hx
      have h1 : (r / 2) ^ α ≤ x ^ α := Real.rpow_le_rpow hr_half_pos.le hx.1.le ha.1.le
      have h2 : (r / 2) ^ α = r ^ α * ((2 : ℝ) ^ α)⁻¹ := by
        rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by positivity), Real.inv_rpow (by norm_num)]
      have h3 : (2 : ℝ) ^ α * r ^ (-α) * x ^ α ≥ 1 := by
        have hrr : r ^ (-α) * r ^ α = 1 := by
          rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
        have h22 : (2 : ℝ) ^ α * ((2 : ℝ) ^ α)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) α).ne'
        calc (1 : ℝ) = (r ^ (-α) * r ^ α) * ((2 : ℝ) ^ α * ((2 : ℝ) ^ α)⁻¹) := by
              rw [hrr, h22]; ring
          _ = (2 : ℝ) ^ α * r ^ (-α) * (r / 2) ^ α := by rw [h2]; ring
          _ ≤ (2 : ℝ) ^ α * r ^ (-α) * x ^ α :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg (by norm_num) α)
                (Real.rpow_nonneg hr_pos.le _))
      have h4 : c_a⁻¹ * a x ≥ x ^ α := by
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ hc_a, mul_comm]; exact ha_low x hx01
      have h5 : 1 ≤ (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * a x := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ α * r ^ (-α) * x ^ α := h3
          _ ≤ (2 : ℝ) ^ α * r ^ (-α) * (c_a⁻¹ * a x) :=
              mul_le_mul_of_nonneg_left h4 (mul_nonneg (Real.rpow_nonneg (by norm_num) α)
                (Real.rpow_nonneg hr_pos.le _))
          _ = (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * a x := by ring
      calc ‖(u.1 : BeamL2) x‖ ^ 2 = 1 * ‖(u.1 : BeamL2) x‖ ^ 2 := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * a x) * ‖(u.1 : BeamL2) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        _ = (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * (a x * ‖(u.1 : BeamL2) x‖ ^ 2) := by ring
    have hstep2 : ∫ x in Ioo (r / 2) r,
          (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * (a x * ‖(u.1 : BeamL2) x‖ ^ 2) ≤
        ∫ x in Ioo (0 : ℝ) 1,
          (2 : ℝ) ^ α * c_a⁻¹ * r ^ (-α) * (a x * ‖(u.1 : BeamL2) x‖ ^ 2) :=
      setIntegral_mono_set ((integrableOn_damping_secondDeriv ha u).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg (by positivity) (mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _))))
        (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
    have hr_neg : r ^ (-α) = lam ^ (δ * α) := by
      dsimp only [r]; rw [← Real.rpow_mul hlam_pos.le]; congr 1; ring
    have h1 := hstep1.trans hstep2
    rw [hr_neg] at h1; exact h1
  have hv_sub_le : ∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
      C_a * lam ^ (-(δ * α)) * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have hstep1 : ∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
        ∫ x in Ioo (r / 2) r, C_a * r ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
      have hi_dom := ((integrableOn_damping_secondDeriv ha vH).mono_set hsub_oo).const_mul
        (C_a * r ^ α)
      have hi_lhs : IntegrableOn (fun x : ℝ ↦ (a x * ‖(vH.1 : BeamL2) x‖) ^ 2)
          (Ioo (r / 2) r) volume := by
        refine hi_dom.mono' ((ha_meas_sub.mul hv_meas_sub).pow 2)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
        have hx01 := hsub_oo hx
        have hax_nn : 0 ≤ a x := ha.2.2.2.1 x ⟨hx01.1.le, hx01.2⟩
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hup := (ha_up x hx01).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx01.1.le hx.2.le ha.1.le) hC_a.le)
        calc (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 = a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by ring
          _ ≤ (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hup (mul_nonneg hax_nn (sq_nonneg _))
      refine setIntegral_mono_on hi_lhs hi_dom measurableSet_Ioo fun x hx ↦ ?_
      have hx01 := hsub_oo hx
      have hax_nn : 0 ≤ a x := ha.2.2.2.1 x ⟨hx01.1.le, hx01.2⟩
      have hup := (ha_up x hx01).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx01.1.le hx.2.le ha.1.le) hC_a.le)
      calc (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 = a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by ring
        _ ≤ (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hup (mul_nonneg hax_nn (sq_nonneg _))
    have hstep2 : ∫ x in Ioo (r / 2) r, C_a * r ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤
        ∫ x in Ioo (0 : ℝ) 1, C_a * r ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
      setIntegral_mono_set ((integrableOn_damping_secondDeriv ha vH).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg (by positivity) (mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _))))
        (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
    have hr_pos_pow : r ^ α = lam ^ (-(δ * α)) := by
      dsimp only [r]; rw [← Real.rpow_mul hlam_pos.le]; congr 1; ring
    rw [hr_pos_pow] at hstep1 hstep2
    exact hstep1.trans hstep2
  have hsq_K : Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) ^ 2 = 2 ^ α * c_a⁻¹ * (4 * K_a) :=
    Real.sq_sqrt (by positivity)
  have hsq_Ca : Real.sqrt (C_a * 2) ^ 2 = C_a * 2 := Real.sq_sqrt (by positivity)
  have hp1 : 2 * (2 ^ α * c_a⁻¹ * lam ^ (δ * α) * ((2 * K_a) * lam ^ (-2 : ℝ) * B₁ ^ 2)) =
      (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) * lam ^ (δ * α / 2 - 1) * B₁) ^ 2 := by
    have hexp : (lam ^ (δ * α / 2 - 1)) ^ 2 = lam ^ (δ * α) * lam ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (lam ^ (δ * α / 2 - 1)) 2, ← Real.rpow_mul hlam_pos.le,
        ← Real.rpow_add hlam_pos]
      congr 1; ring
    rw [mul_pow, mul_pow, hsq_K, hexp]; ring
  have hp2 : 2 * (C_a * lam ^ (-(δ * α)) * B₁ ^ 2) =
      (Real.sqrt (C_a * 2) * lam ^ (-(δ * α / 2)) * B₁) ^ 2 := by
    have hexp : (lam ^ (-(δ * α / 2))) ^ 2 = lam ^ (-(δ * α)) := by
      rw [← Real.rpow_natCast (lam ^ (-(δ * α / 2))) 2, ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rw [mul_pow, mul_pow, hsq_Ca, hexp]; ring
  set X := Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) * lam ^ (δ * α / 2 - 1) * B₁
  set Y := Real.sqrt (C_a * 2) * lam ^ (-(δ * α / 2)) * B₁
  have hX_nn : 0 ≤ X := by positivity
  have hY_nn : 0 ≤ Y := by positivity
  have hcomb : 2 * (∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2) +
      2 * (∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2) ≤
      X ^ 2 + Y ^ 2 := by
    have h1 : 2 * (∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2) ≤ X ^ 2 := by
      rw [← hp1]
      exact mul_le_mul_of_nonneg_left
        (hu_sub_le.trans (mul_le_mul_of_nonneg_left h_du_le_B₁ (by positivity))) zero_le_two
    have h2 : 2 * (∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2) ≤ Y ^ 2 := by
      rw [← hp2]
      exact mul_le_mul_of_nonneg_left
        (hv_sub_le.trans (mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity))) zero_le_two
    linarith
  have hsum_le : X + Y ≤
      (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁ := by
    have h1 : 0 ≤ Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) * lam ^ (-(δ * α / 2)) * B₁ := by positivity
    have h2 : 0 ≤ Real.sqrt (C_a * 2) * lam ^ (δ * α / 2 - 1) * B₁ := by positivity
    linarith [show (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁ =
      X + Y + Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) * lam ^ (-(δ * α / 2)) * B₁ +
        Real.sqrt (C_a * 2) * lam ^ (δ * α / 2 - 1) * B₁ by dsimp only [X, Y]; ring]
  have hM_sq_bound : ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 ≤
      ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) ^ 2 := by
    have hxy : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [mul_nonneg hX_nn hY_nn]
    have hsq_le : (X + Y) ^ 2 ≤
        ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
          (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hX_nn hY_nn) hsum_le 2
    exact hM_sq.trans (hcomb.trans (hxy.trans hsq_le))
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hM_sq_bound⟩

private lemma subinterval_M_deriv_l2_le {a : ℝ → ℝ} {α c_a C_a K_a C_v K_interp δ β' lam : ℝ}
    (hC_v : 0 < C_v) (hK_interp : 0 < K_interp)
    (h_interp : ∀ {c d : ℝ}, c < d → ∀ {f : ℝ → ℂ}, IsInH2Interval c d f →
      Real.sqrt (∫ x in c..d, ‖deriv f x‖ ^ 2) ≤
        K_interp * ((d - c) * Real.sqrt (∫ x in c..d, ‖deriv (deriv f) x‖ ^ 2) +
          (d - c)⁻¹ * Real.sqrt (∫ x in c..d, ‖f x‖ ^ 2)))
    (hδ : 0 < δ) (hlam : 1 ≤ lam)
    (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    {B₁ : ℝ} (hB₁_nn : 0 ≤ B₁)
    (hv_l2 : Real.sqrt (∫ x in Ioo (lam ^ (-δ) / 2) (lam ^ (-δ)), ‖vH.toFun x‖ ^ 2) ≤
      Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁)
    (hM_l2 : Real.sqrt (∫ x in Ioo (lam ^ (-δ) / 2) (lam ^ (-δ)), ‖M x‖ ^ 2) ≤
      (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) :
    Real.sqrt (∫ x in Ioo (lam ^ (-δ) / 2) (lam ^ (-δ)), ‖M' x‖ ^ 2) ≤
      (2 * K_interp) * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
          (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) *
          (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ +
            lam ^ (-δ) * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖)) := by
  set r : ℝ := lam ^ (-δ)
  obtain ⟨hlam_pos, hr_pos, hr_le1, hr_half_pos, hr_half_lt, hsub_icc⟩ :=
    rpow_neg_delta_subinterval hlam hδ
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo hr_half_pos.le hr_le1
  have hsub_beam : Ioo (r / 2) r ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by linarith) hr_le1
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  have hM''_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) ≤
      Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ + ‖F‖ := by
    have hF_gen : beamGenerator a U =
        WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) :=
      beamGenerator_apply_eq U hv hp hM_ae
    have hg_eq : (WithLp.ofLp F).2 =
        ((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2 +
          MemLp.toLp (deriv M') hp.2.memLp_deriv := by
      dsimp only [F]; rw [hF_gen]; exact sub_neg_eq_add _ _
    have hg_norm : ‖(WithLp.ofLp F).2‖ ≤ ‖F‖ := by
      have hsq : ‖(WithLp.ofLp F).2‖ ^ 2 ≤ ‖F‖ ^ 2 := by
        have hprod := WithLp.prod_norm_sq_eq_of_L2 F
        change ‖F‖ ^ 2 = ‖(WithLp.ofLp F).1‖ ^ 2 + ‖(WithLp.ofLp F).2‖ ^ 2 at hprod
        linarith [sq_nonneg ‖(WithLp.ofLp F).1‖]
      nlinarith [norm_nonneg (WithLp.ofLp F).2, norm_nonneg F]
    have hpde_ae : deriv M' =ᵐ[volume.restrict (Ioo (r / 2) r)] fun x ↦
        ((WithLp.ofLp F).2 : BeamL2) x + (-((lam : ℂ) * I)) * vH.toFun x := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_beam (MemLp.coeFn_toLp hp.2.memLp_deriv)
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub_beam (Lp.ext_iff.mp hg_eq)
      have h3 := ae_restrict_of_ae_restrict_of_subset hsub_beam hv
      have h4 := ae_restrict_of_ae_restrict_of_subset hsub_beam vH.toBeamL2_ae_eq
      have hadd := ae_restrict_of_ae_restrict_of_subset hsub_beam
        (Lp.coeFn_add (((lam : ℂ) * I) • (WithLp.ofLp (U : BeamEnergySpace)).2)
          (MemLp.toLp (deriv M') hp.2.memLp_deriv))
      have hsmul := ae_restrict_of_ae_restrict_of_subset hsub_beam
        (Lp.coeFn_smul ((lam : ℂ) * I) (WithLp.ofLp (U : BeamEnergySpace)).2)
      filter_upwards [h1, h2, h3, h4, hadd, hsmul] with x hx1 hx2 hx3 hx4 haddx hsmulx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haddx hsmulx
      have hv_apply : (vH.toBeamL2 : BeamL2) x = vH.toFun x := hx4
      rw [← hx1, hx2, haddx, hsmulx, hx1, ← hx3, hv_apply]; ring
    have hg_sq_full : IntegrableOn (fun x : ℝ ↦ ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2)
        (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (WithLp.ofLp F).2).aestronglyMeasurable).mp (Lp.memLp (WithLp.ofLp F).2)
    have hg_sq_int : IntegrableOn (fun x : ℝ ↦ ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2)
        (Ioo (r / 2) r) volume :=
      hg_sq_full.mono_set hsub_beam
    have hg_sub_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) ≤
        ‖F‖ := by
      have hsq : ∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 ≤ ‖F‖ ^ 2 := by
        have hfull : ∫ x in Ioo (-1 : ℝ) 1, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 =
            ‖(WithLp.ofLp F).2‖ ^ 2 := by
          rw [← beamL2_norm_sq]
        have hmono : ∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 ≤
            ∫ x in Ioo (-1 : ℝ) 1, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 :=
          setIntegral_mono_set hg_sq_full
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hx ↦ hsub_beam hx)
        exact hmono.trans (hfull.trans_le (pow_le_pow_left₀ (norm_nonneg _) hg_norm 2))
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg F, hsq⟩
    have hv_sq_int : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖ ^ 2) (Ioo (r / 2) r) volume :=
      ((vH.continuousOn_toFun.mono hsub_icc).norm.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hw_sq_int : IntegrableOn (fun x : ℝ ↦ ‖(-((lam : ℂ) * I)) * vH.toFun x‖ ^ 2)
        (Ioo (r / 2) r) volume := by
      have hmul : IntegrableOn (fun x : ℝ ↦ lam ^ 2 * ‖vH.toFun x‖ ^ 2) (Ioo (r / 2) r) volume :=
        hv_sq_int.const_mul (lam ^ 2)
      refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le, Complex.norm_I, mul_one, mul_pow]
    have hgw_int : IntegrableOn
        (fun x : ℝ ↦ ‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖)
        (Ioo (r / 2) r) volume := by
      have hm_g := ((Lp.memLp (WithLp.ofLp F).2).mono_measure
        (Measure.restrict_mono_set volume hsub_beam)).norm
      have hm_w : MemLp (fun x : ℝ ↦ ‖(-((lam : ℂ) * I)) * vH.toFun x‖) 2
          (volume.restrict (Ioo (r / 2) r)) :=
        (memLp_two_iff_integrable_sq_norm
          (ContinuousOn.aestronglyMeasurable
            (ContinuousOn.norm (continuousOn_const.mul (vH.continuousOn_toFun.mono hsub_icc)))
            measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)).mpr
          (hw_sq_int.congr_fun (fun x _ ↦ by simp) measurableSet_Ioo)
      exact hm_g.integrable_mul hm_w
    have hdM'_sq_full : IntegrableOn (fun x : ℝ ↦ ‖deriv M' x‖ ^ 2) (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm hp.2.memLp_deriv.aestronglyMeasurable).mp
        hp.2.memLp_deriv
    have hdM'_sq_int : IntegrableOn (fun x : ℝ ↦ ‖deriv M' x‖ ^ 2) (Ioo (r / 2) r) volume :=
      hdM'_sq_full.mono_set hsub_beam
    have hcs := l2_cauchy_schwarz_Ioo hg_sq_int hw_sq_int hgw_int
    have hw_val : ∫ x in Ioo (r / 2) r, ‖(-((lam : ℂ) * I)) * vH.toFun x‖ ^ 2 =
        lam ^ 2 * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le, Complex.norm_I, mul_one, mul_pow]
    have h_tri_int : ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 ≤
        (Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) +
          lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2)) ^ 2 := by
      have h1 : ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 ≤
          ∫ x in Ioo (r / 2) r,
            (‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 +
              2 * (‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖) +
              ‖(-((lam : ℂ) * I)) * vH.toFun x‖ ^ 2) := by
        refine setIntegral_mono_ae_restrict hdM'_sq_int
          ((hg_sq_int.add (hgw_int.const_mul 2)).add hw_sq_int) ?_
        filter_upwards [hpde_ae] with x hx
        rw [hx]
        have htri := norm_add_le (((WithLp.ofLp F).2 : BeamL2) x) ((-((lam : ℂ) * I)) * vH.toFun x)
        have hsq1 : ‖((WithLp.ofLp F).2 : BeamL2) x + (-((lam : ℂ) * I)) * vH.toFun x‖ ^ 2 ≤
            (‖((WithLp.ofLp F).2 : BeamL2) x‖ + ‖(-((lam : ℂ) * I)) * vH.toFun x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [show (‖((WithLp.ofLp F).2 : BeamL2) x‖ +
            ‖(-((lam : ℂ) * I)) * vH.toFun x‖) ^ 2 =
          ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 +
            2 * (‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖) +
            ‖(-((lam : ℂ) * I)) * vH.toFun x‖ ^ 2 by ring]
      have h_int12 : Integrable (fun x : ℝ ↦ ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2 +
          2 * (‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖))
          (volume.restrict (Ioo (r / 2) r)) :=
        hg_sq_int.add (hgw_int.const_mul 2)
      rw [MeasureTheory.integral_add h_int12 hw_sq_int,
        MeasureTheory.integral_add hg_sq_int (hgw_int.const_mul 2),
        MeasureTheory.integral_const_mul, hw_val] at h1
      have hcs_prod : ∫ x in Ioo (r / 2) r,
            ‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖ ≤
          Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) *
            (lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2)) := by
        rw [hw_val] at hcs
        have hsq : (∫ x in Ioo (r / 2) r,
              ‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖) ^ 2 ≤
            (Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) *
              (lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2))) ^ 2 := by
          calc (∫ x in Ioo (r / 2) r,
                  ‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖) ^ 2
              ≤ (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) *
                  (lam ^ 2 * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) := hcs
            _ = (Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) *
                  (lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2))) ^ 2 := by
                rw [mul_pow, mul_pow,
                  Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
                  Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
        have hprod_nn : 0 ≤ ∫ x in Ioo (r / 2) r,
            ‖((WithLp.ofLp F).2 : BeamL2) x‖ * ‖(-((lam : ℂ) * I)) * vH.toFun x‖ :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [hprod_nn,
          mul_nonneg (Real.sqrt_nonneg (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2))
            (mul_nonneg hlam_pos.le
              (Real.sqrt_nonneg (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2)))]
      have hsq_rhs : (Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) +
            lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2)) ^ 2 =
          (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) +
            2 * (Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) *
              (lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2))) +
            lam ^ 2 * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 := by
        rw [add_sq, mul_pow,
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
        ring
      linarith
    have hlam_pow : lam * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) =
        Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ := by
      have h1 : lam * lam ^ (δ * β' / 2) = lam ^ (δ * β' / 2 + 1) := by
        rw [add_comm, Real.rpow_add hlam_pos, Real.rpow_one]
      calc lam * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁)
          = Real.sqrt C_v * (lam * lam ^ (δ * β' / 2)) * B₁ := by ring
        _ = Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ := by rw [h1]
    calc Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2)
        ≤ Real.sqrt (∫ x in Ioo (r / 2) r, ‖((WithLp.ofLp F).2 : BeamL2) x‖ ^ 2) +
            lam * Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, h_tri_int⟩
      _ ≤ ‖F‖ + lam * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) :=
          add_le_add hg_sub_l2 (mul_le_mul_of_nonneg_left hv_l2 hlam_pos.le)
      _ = Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ + ‖F‖ := by rw [hlam_pow]; ring
  obtain ⟨M_ext, hM_ext_h2, hM_ext_eq, hdM_ext_eq⟩ :=
    exists_h2_extension_on_subinterval (by linarith) hr_half_lt hr_le1 hp
  have hinterp := h_interp hr_half_lt hM_ext_h2
  have hlen : r - r / 2 = r / 2 := by ring
  rw [hlen] at hinterp
  have hlen_le : r / 2 ≤ lam ^ (-δ) := by dsimp only [r]; linarith
  have hlen_inv : (r / 2)⁻¹ = 2 * lam ^ δ := by
    dsimp only [r]
    rw [inv_div, div_eq_mul_inv, Real.rpow_neg hlam_pos.le, inv_inv, mul_comm]
  rw [hlen_inv] at hinterp
  have heq_dM : ∫ x in (r / 2)..r, ‖deriv M_ext x‖ ^ 2 = ∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hdM_ext_eq x (Ioo_subset_Icc_self hx)]
  have heq_ddM : ∫ x in (r / 2)..r, ‖deriv (deriv M_ext) x‖ ^ 2 =
      ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hd_congr : deriv (deriv M_ext) x = deriv M' x :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          hdM_ext_eq y (Ioo_subset_Icc_self hy))
    rw [hd_congr]
  have heq_M : ∫ x in (r / 2)..r, ‖M_ext x‖ ^ 2 = ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hM_ext_eq x (Ioo_subset_Icc_self hx)]
  rw [heq_dM, heq_ddM, heq_M] at hinterp
  have hterm1 : (r / 2) * Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) ≤
      lam ^ (-δ) * (Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ + ‖F‖) :=
    mul_le_mul hlen_le hM''_l2 (Real.sqrt_nonneg _) (Real.rpow_nonneg hlam_pos.le _)
  have hterm2 : 2 * lam ^ δ * Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) ≤
      2 * lam ^ δ * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) :=
    mul_le_mul_of_nonneg_left hM_l2 (by positivity)
  have hp_a : lam ^ (-δ) * (Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ + ‖F‖) =
      Real.sqrt C_v * lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖ := by
    have hexp : lam ^ (-δ) * lam ^ (δ * β' / 2 + 1) = lam ^ (δ * (β' - 2) / 2 + 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    calc lam ^ (-δ) * (Real.sqrt C_v * lam ^ (δ * β' / 2 + 1) * B₁ + ‖F‖)
        = Real.sqrt C_v * (lam ^ (-δ) * lam ^ (δ * β' / 2 + 1)) * B₁ + lam ^ (-δ) * ‖F‖ := by ring
      _ = Real.sqrt C_v * lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖ := by rw [hexp]
  have hp_b : 2 * lam ^ δ * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) =
      2 * (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ := by
    have he1 : lam ^ δ * lam ^ (δ * α / 2 - 1) = lam ^ (δ * (α + 2) / 2 - 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he2 : lam ^ δ * lam ^ (-(δ * α / 2)) = lam ^ (δ * (2 - α) / 2) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    calc 2 * lam ^ δ * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
            (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁)
        = 2 * (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
            (lam ^ δ * lam ^ (δ * α / 2 - 1) + lam ^ δ * lam ^ (-(δ * α / 2))) * B₁ := by ring
      _ = 2 * (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
            (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ := by rw [he1, he2]
  have h_inner_sum : (r / 2) * Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) +
      2 * lam ^ δ * Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) ≤
      2 * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
          (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖)) := by
    have h1 : 0 ≤ Real.sqrt C_v * lam ^ (δ * (β' - 2) / 2 + 1) * B₁ := by positivity
    have h2 : 0 ≤ Real.sqrt C_v * lam ^ (-δ) * ‖F‖ := by positivity
    have h3 : 0 ≤ lam ^ (δ * (β' - 2) / 2 + 1) * B₁ := by positivity
    have h4 : 0 ≤ lam ^ (-δ) * ‖F‖ := by positivity
    linarith [hterm1, hterm2, hp_a, hp_b, h1, h2, h3, h4,
      show 2 * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
          (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖)) =
      2 * (Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
        (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
      Real.sqrt C_v * lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖ +
      Real.sqrt C_v * lam ^ (δ * (β' - 2) / 2 + 1) * B₁ +
      2 * (Real.sqrt C_v * lam ^ (-δ) * ‖F‖) +
      2 * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁) + lam ^ (-δ) * ‖F‖ by ring]
  have h_mulK : K_interp * ((r / 2) * Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) +
      2 * lam ^ δ * Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2)) ≤
      (2 * K_interp) * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
          (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖)) := by
    calc K_interp * ((r / 2) * Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) +
            2 * lam ^ δ * Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2))
        ≤ K_interp * (2 * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
            (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
          (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖))) :=
          mul_le_mul_of_nonneg_left h_inner_sum hK_interp.le
      _ = (2 * K_interp) * ((Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)) *
            (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
          (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * ‖F‖)) := by
          ring
  exact hinterp.trans h_mulK

/-- Simultaneous interior interface selection:
for `1 ≤ lam`, there exists `ξ ∈ [lam ^ (-δ) / 2, lam ^ (-δ)]` simultaneously bounding
`‖v(ξ)‖ + ‖v'(ξ)‖ + ‖M(ξ)‖ + ‖M'(ξ)‖` in terms of `lam ^ pZero α δ β₀ β' γ`. -/
theorem exists_interface_point_bound {a : ℝ → ℝ} {α κ δ β₀ β' β'' γ : ℝ}
    (ha : DampingAssumption a α κ)
    (hβ₀ : IsFirstDerivHardyExponent α β₀)
    (hβ' : IsHardyExponentPair α β' β'')
    (hδ : 0 < δ) :
    ∃ C > 0, ∀ (U : (beamGenerator a).domain) {lam : ℝ} {vH : BeamH2Zero} {M M' : ℝ → ℂ},
      1 ≤ lam →
      (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
        ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
      IsBeamH2Pair M M' →
      (M =ᵐ[beamMeasure] fun x ↦
        (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
          (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
      ∃ ξ ∈ Icc (lam ^ (-δ) / 2) (lam ^ (-δ)),
        ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ ≤
          C * lam ^ pZero α δ β₀ β' γ *
            (lam ^ (γ / 2) *
                Real.sqrt (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
                    ‖(U : BeamEnergySpace)‖ +
                  ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2) +
              lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) := by
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C_a, hC_a, ha_up⟩ := ha.exists_rpow_upper_bound
  obtain ⟨M_a, _, hM_a⟩ := ha.exists_upper_bound
  obtain ⟨C_v, hC_v, hv_hardy⟩ := hardy_toFun_bound_of_isHardyExponentPair ha hβ'
  obtain ⟨C_vd, hC_vd, hvd_hardy⟩ := hardy_derivFun_bound_of_isFirstDerivHardyExponent ha hβ₀
  obtain ⟨K_interp, hK_interp, h_interp⟩ := h2_interval_deriv_norm_le
  set K_a : ℝ := max 1 M_a
  have h1_le_Ka : 1 ≤ K_a := le_max_left 1 M_a
  have hK_a_pos : 0 < K_a := lt_of_lt_of_le zero_lt_one h1_le_Ka
  have hMa_le_Ka : max M_a 0 ≤ K_a :=
    max_le (le_max_right 1 M_a) (le_trans zero_le_one h1_le_Ka)
  set A_M : ℝ := Real.sqrt (2 ^ α * c_a⁻¹ * (4 * K_a)) + Real.sqrt (C_a * 2)
  set C_tot : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) *
    (Real.sqrt C_v + Real.sqrt C_vd + 2 * A_M + (4 * K_interp) * (A_M + (Real.sqrt C_v + 1)))
  have hC_tot : 0 < C_tot := by dsimp only [C_tot, A_M]; positivity
  refine ⟨C_tot, hC_tot, fun U {lam vH M M'} hlam hv hp hM_ae ↦ ?_⟩
  set r : ℝ := lam ^ (-δ)
  obtain ⟨hlam_pos, hr_pos, hr_le1, hr_half_pos, hr_half_lt, hsub_icc⟩ :=
    rpow_neg_delta_subinterval hlam hδ
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo hr_half_pos.le hr_le1
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set B₁ : ℝ := Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2)
  set B₂ : ℝ := ‖F‖
  have hB₁_nn : 0 ≤ B₁ := Real.sqrt_nonneg _
  have hB₂_nn : 0 ≤ B₂ := norm_nonneg _
  have h_dv_int := damping_v_secondDeriv_sq_le ha.2.2.2.1 ha.2.2.2.2.2.2.1 U lam hv
  have h_du_int := damping_u_secondDeriv_sq_le ha.2.2.2.1 ha.2.2.2.2.2.2.1 hM_a U hlam_pos hv
  have h_dv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
  have h_du_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
      a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
  have h_dv_le_B₁ : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ B₁ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ‖F‖]
  have h_du_le_B₁ : ∫ x in Ioo (0 : ℝ) 1,
      a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
      (2 * K_a) * lam ^ (-2 : ℝ) * B₁ ^ 2 := by
    have h1 : lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
        a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
        (2 * K_a) * B₁ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hterm1 : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
          K_a * (‖F‖ * ‖(U : BeamEnergySpace)‖) :=
        h_dv_int.trans (le_mul_of_one_le_left (by positivity) h1_le_Ka)
      have hterm2 : max M_a 0 * ‖F‖ ^ 2 ≤ K_a * ‖F‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hMa_le_Ka (sq_nonneg _)
      linarith
    have hinv : (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam_pos.le]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg lam))
    have hcancel : (lam ^ 2)⁻¹ * (lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
        a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2) =
        ∫ x in Ioo (0 : ℝ) 1,
          a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hlam_pos 2).ne', one_mul]
    rw [hcancel, hinv] at hmul
    calc ∫ x in Ioo (0 : ℝ) 1, a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2
        ≤ lam ^ (-2 : ℝ) * ((2 * K_a) * B₁ ^ 2) := hmul
      _ = (2 * K_a) * lam ^ (-2 : ℝ) * B₁ ^ 2 := by ring
  have hv_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) ≤
      Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁ := by
    have h1 := hv_hardy vH hr_pos hr_le1
    have hr_pow : r ^ (-β') = (lam ^ (δ * β' / 2)) ^ 2 := by
      dsimp only [r]
      rw [← Real.rpow_mul hlam_pos.le, ← Real.rpow_natCast (lam ^ (δ * β' / 2)) 2,
        ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rw [hr_pow] at h1
    have h2 : ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
        (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) ^ 2 := by
      calc ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2
          ≤ C_v * (lam ^ (δ * β' / 2)) ^ 2 *
              ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := h1
        _ ≤ C_v * (lam ^ (δ * β' / 2)) ^ 2 * B₁ ^ 2 :=
            mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity)
        _ = (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC_v.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have hvd_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) ≤
      Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁ := by
    have h1 := hvd_hardy vH hr_pos hr_le1
    have hr_pow : r ^ (-β₀) = (lam ^ (δ * β₀ / 2)) ^ 2 := by
      dsimp only [r]
      rw [← Real.rpow_mul hlam_pos.le, ← Real.rpow_natCast (lam ^ (δ * β₀ / 2)) 2,
        ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rw [hr_pow] at h1
    have h2 : ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2 ≤
        (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁) ^ 2 := by
      calc ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2
          ≤ C_vd * (lam ^ (δ * β₀ / 2)) ^ 2 *
              ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := h1
        _ ≤ C_vd * (lam ^ (δ * β₀ / 2)) ^ 2 * B₁ ^ 2 :=
            mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity)
        _ = (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC_vd.le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  have hM_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) ≤
      A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁ :=
    subinterval_M_l2_le ha hc_a ha_low hC_a ha_up hK_a_pos hδ hlam U hp hM_ae
      hB₁_nn h_dv_le_B₁ h_du_le_B₁
  have hM'_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2) ≤
      (2 * K_interp) * (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂)) :=
    subinterval_M_deriv_l2_le hC_v hK_interp h_interp hδ hlam U hv hp hM_ae hB₁_nn hv_l2 hM_l2
  obtain ⟨ξ, hξ_mem, hξ_bound⟩ := exists_point_sum_le_sqrt_l2 hr_half_lt
    (vH.continuousOn_toFun.mono hsub_icc) (vH.continuousOn_derivFun.mono hsub_icc)
    (hp.isInH1Interval.continuousOn.mono hsub_icc) (hp.2.continuousOn.mono hsub_icc)
  refine ⟨ξ, hξ_mem, ?_⟩
  have hlen_pow : (r - r / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * lam ^ (δ / 2) := by
    have hdiff : r - r / 2 = r / 2 := by ring
    rw [hdiff, div_eq_mul_inv, Real.mul_rpow hr_pos.le (by positivity)]
    have h1 : r ^ (-(1 / 2 : ℝ)) = lam ^ (δ / 2) := by
      dsimp only [r]; rw [← Real.rpow_mul hlam_pos.le]; congr 1; ring
    have h2 : (2 : ℝ)⁻¹ ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; norm_num
    rw [h1, h2, mul_comm]
  set p : ℝ := pZero α δ β₀ β' γ
  have hp_parts :
      δ / 2 * (1 + β') ≤ p + γ / 2 ∧
      δ / 2 * (1 + β₀) ≤ p + γ / 2 ∧
      δ / 2 * (α + 1) - 1 ≤ p + γ / 2 ∧
      δ / 2 * (1 - α) ≤ p + γ / 2 ∧
      δ / 2 * (α + 3) - 1 ≤ p + γ / 2 ∧
      δ / 2 * (3 - α) ≤ p + γ / 2 ∧
      δ / 2 * (β' - 1) + 1 ≤ p + γ / 2 ∧
      -(δ / 2) ≤ p + γ := by
    have hmax : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ,
        let m := max a₁ (max a₂ (max a₃ (max a₄ (max a₅ (max a₆ (max a₇ a₈))))))
        a₁ ≤ m ∧ a₂ ≤ m ∧ a₃ ≤ m ∧ a₄ ≤ m ∧ a₅ ≤ m ∧ a₆ ≤ m ∧ a₇ ≤ m ∧ a₈ ≤ m := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
      refine ⟨le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))))),
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))))))⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmax
      (δ / 2 * (1 + β') - γ / 2) (δ / 2 * (1 + β₀) - γ / 2) (δ / 2 * (α + 1) - γ / 2 - 1)
      (δ / 2 * (1 - α) - γ / 2) (δ / 2 * (α + 3) - γ / 2 - 1) (δ / 2 * (3 - α) - γ / 2)
      (δ / 2 * (β' - 1) - γ / 2 + 1) (-(γ + δ / 2))
    dsimp only [p]
    rw [pZero_def]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := hp_parts
  have h_pow_B₁ : ∀ e : ℝ, e ≤ p + γ / 2 →
      lam ^ e * B₁ ≤ lam ^ p * (lam ^ (γ / 2) * B₁) := fun e he ↦ by
    have h1 : lam ^ e ≤ lam ^ (p + γ / 2) := Real.rpow_le_rpow_of_exponent_le hlam he
    have h2 : lam ^ (p + γ / 2) * B₁ = lam ^ p * (lam ^ (γ / 2) * B₁) := by
      rw [Real.rpow_add hlam_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 hB₁_nn).trans_eq h2
  have h_pow_B₂ : lam ^ (-(δ / 2)) * B₂ ≤ lam ^ p * (lam ^ γ * B₂) := by
    have h1 : lam ^ (-(δ / 2)) ≤ lam ^ (p + γ) := Real.rpow_le_rpow_of_exponent_le hlam hp8
    have h2 : lam ^ (p + γ) * B₂ = lam ^ p * (lam ^ γ * B₂) := by
      rw [Real.rpow_add hlam_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 hB₂_nn).trans_eq h2
  set E : ℝ := lam ^ (γ / 2) * B₁ + lam ^ γ * B₂
  have hE_nn : 0 ≤ E := by positivity
  have h_B₁_le_E : lam ^ (γ / 2) * B₁ ≤ E := le_add_of_nonneg_right (by positivity)
  have h_B₂_le_E : lam ^ γ * B₂ ≤ E := le_add_of_nonneg_left (by positivity)
  have ht1 : lam ^ (δ / 2) * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) ≤
      Real.sqrt C_v * (lam ^ p * E) := by
    have heq : lam ^ (δ / 2) * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) =
        Real.sqrt C_v * (lam ^ (δ / 2 * (1 + β')) * B₁) := by
      have h1 : lam ^ (δ / 2) * lam ^ (δ * β' / 2) = lam ^ (δ / 2 * (1 + β')) := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      calc lam ^ (δ / 2) * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁)
          = Real.sqrt C_v * (lam ^ (δ / 2) * lam ^ (δ * β' / 2) * B₁) := by ring
        _ = Real.sqrt C_v * (lam ^ (δ / 2 * (1 + β')) * B₁) := by rw [h1]
    rw [heq]
    have h1 := (h_pow_B₁ _ hp1).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have ht2 : lam ^ (δ / 2) * (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁) ≤
      Real.sqrt C_vd * (lam ^ p * E) := by
    have heq : lam ^ (δ / 2) * (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁) =
        Real.sqrt C_vd * (lam ^ (δ / 2 * (1 + β₀)) * B₁) := by
      have h1 : lam ^ (δ / 2) * lam ^ (δ * β₀ / 2) = lam ^ (δ / 2 * (1 + β₀)) := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      calc lam ^ (δ / 2) * (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁)
          = Real.sqrt C_vd * (lam ^ (δ / 2) * lam ^ (δ * β₀ / 2) * B₁) := by ring
        _ = Real.sqrt C_vd * (lam ^ (δ / 2 * (1 + β₀)) * B₁) := by rw [h1]
    rw [heq]
    have h1 := (h_pow_B₁ _ hp2).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have ht3 : lam ^ (δ / 2) *
      (A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) ≤
      2 * A_M * (lam ^ p * E) := by
    have he1 : lam ^ (δ / 2) * lam ^ (δ * α / 2 - 1) = lam ^ (δ / 2 * (α + 1) - 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he2 : lam ^ (δ / 2) * lam ^ (-(δ * α / 2)) = lam ^ (δ / 2 * (1 - α)) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have ha1 := (h_pow_B₁ _ hp3).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    have ha2 := (h_pow_B₁ _ hp4).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    have hrew : lam ^ (δ / 2) *
        (A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) =
        A_M * (lam ^ (δ / 2 * (α + 1) - 1) * B₁ + lam ^ (δ / 2 * (1 - α)) * B₁) := by
      calc lam ^ (δ / 2) * (A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁)
          = A_M * ((lam ^ (δ / 2) * lam ^ (δ * α / 2 - 1)) * B₁ +
              (lam ^ (δ / 2) * lam ^ (-(δ * α / 2))) * B₁) := by ring
        _ = A_M * (lam ^ (δ / 2 * (α + 1) - 1) * B₁ + lam ^ (δ / 2 * (1 - α)) * B₁) := by
            rw [he1, he2]
    rw [hrew]
    have hsum : lam ^ (δ / 2 * (α + 1) - 1) * B₁ + lam ^ (δ / 2 * (1 - α)) * B₁ ≤
        2 * (lam ^ p * E) := by linarith
    have hAM_nn : 0 ≤ A_M := by dsimp only [A_M]; positivity
    calc A_M * (lam ^ (δ / 2 * (α + 1) - 1) * B₁ + lam ^ (δ / 2 * (1 - α)) * B₁)
        ≤ A_M * (2 * (lam ^ p * E)) := mul_le_mul_of_nonneg_left hsum hAM_nn
      _ = 2 * A_M * (lam ^ p * E) := by ring
  have ht4 : lam ^ (δ / 2) *
      ((2 * K_interp) * (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂))) ≤
      (4 * K_interp) * (A_M + (Real.sqrt C_v + 1)) * (lam ^ p * E) := by
    have he1 : lam ^ (δ / 2) * lam ^ (δ * (α + 2) / 2 - 1) = lam ^ (δ / 2 * (α + 3) - 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he2 : lam ^ (δ / 2) * lam ^ (δ * (2 - α) / 2) = lam ^ (δ / 2 * (3 - α)) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he3 : lam ^ (δ / 2) * lam ^ (δ * (β' - 2) / 2 + 1) = lam ^ (δ / 2 * (β' - 1) + 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have he4 : lam ^ (δ / 2) * lam ^ (-δ) = lam ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have ha1 := (h_pow_B₁ _ hp5).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    have ha2 := (h_pow_B₁ _ hp6).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    have ha3 := (h_pow_B₁ _ hp7).trans
      (mul_le_mul_of_nonneg_left h_B₁_le_E (Real.rpow_nonneg hlam_pos.le _))
    have ha4 := h_pow_B₂.trans
      (mul_le_mul_of_nonneg_left h_B₂_le_E (Real.rpow_nonneg hlam_pos.le _))
    have hrew : lam ^ (δ / 2) *
        ((2 * K_interp) * (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
          (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂))) =
        (2 * K_interp) *
          (A_M * (lam ^ (δ / 2 * (α + 3) - 1) * B₁ + lam ^ (δ / 2 * (3 - α)) * B₁) +
            (Real.sqrt C_v + 1) *
              (lam ^ (δ / 2 * (β' - 1) + 1) * B₁ + lam ^ (-(δ / 2)) * B₂)) := by
      calc lam ^ (δ / 2) *
              ((2 * K_interp) *
                (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
                  (Real.sqrt C_v + 1) *
                    (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂)))
          = (2 * K_interp) *
              (A_M * ((lam ^ (δ / 2) * lam ^ (δ * (α + 2) / 2 - 1)) * B₁ +
                  (lam ^ (δ / 2) * lam ^ (δ * (2 - α) / 2)) * B₁) +
                (Real.sqrt C_v + 1) *
                  ((lam ^ (δ / 2) * lam ^ (δ * (β' - 2) / 2 + 1)) * B₁ +
                    (lam ^ (δ / 2) * lam ^ (-δ)) * B₂)) := by ring
        _ = (2 * K_interp) *
              (A_M * (lam ^ (δ / 2 * (α + 3) - 1) * B₁ + lam ^ (δ / 2 * (3 - α)) * B₁) +
                (Real.sqrt C_v + 1) *
                  (lam ^ (δ / 2 * (β' - 1) + 1) * B₁ + lam ^ (-(δ / 2)) * B₂)) := by
            rw [he1, he2, he3, he4]
    rw [hrew]
    have hAM_nn : 0 ≤ A_M := by dsimp only [A_M]; positivity
    have hs1 : A_M * (lam ^ (δ / 2 * (α + 3) - 1) * B₁ + lam ^ (δ / 2 * (3 - α)) * B₁) ≤
        A_M * (2 * (lam ^ p * E)) := mul_le_mul_of_nonneg_left (by linarith) hAM_nn
    have hs2 : (Real.sqrt C_v + 1) *
        (lam ^ (δ / 2 * (β' - 1) + 1) * B₁ + lam ^ (-(δ / 2)) * B₂) ≤
        (Real.sqrt C_v + 1) * (2 * (lam ^ p * E)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (2 * K_interp) *
            (A_M * (lam ^ (δ / 2 * (α + 3) - 1) * B₁ + lam ^ (δ / 2 * (3 - α)) * B₁) +
              (Real.sqrt C_v + 1) *
                (lam ^ (δ / 2 * (β' - 1) + 1) * B₁ + lam ^ (-(δ / 2)) * B₂))
        ≤ (2 * K_interp) * (A_M * (2 * (lam ^ p * E)) +
            (Real.sqrt C_v + 1) * (2 * (lam ^ p * E))) :=
          mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
      _ = (4 * K_interp) * (A_M + (Real.sqrt C_v + 1)) * (lam ^ p * E) := by ring
  set S_rhs := Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁ +
      Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁ +
      A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁ +
      (2 * K_interp) * (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
        (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂))
  have hsum4 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) +
      Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) +
      Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) +
      Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2) ≤ S_rhs := by
    dsimp only [S_rhs]; linarith [hv_l2, hvd_l2, hM_l2, hM'_l2]
  have hd_le : lam ^ (δ / 2) * S_rhs ≤
      (Real.sqrt C_v + Real.sqrt C_vd + 2 * A_M +
        (4 * K_interp) * (A_M + (Real.sqrt C_v + 1))) * (lam ^ p * E) := by
    have hadd := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    have hrew1 : lam ^ (δ / 2) * S_rhs =
        lam ^ (δ / 2) * (Real.sqrt C_v * lam ^ (δ * β' / 2) * B₁) +
        lam ^ (δ / 2) * (Real.sqrt C_vd * lam ^ (δ * β₀ / 2) * B₁) +
        lam ^ (δ / 2) * (A_M * (lam ^ (δ * α / 2 - 1) + lam ^ (-(δ * α / 2))) * B₁) +
        lam ^ (δ / 2) *
          ((2 * K_interp) *
            (A_M * (lam ^ (δ * (α + 2) / 2 - 1) + lam ^ (δ * (2 - α) / 2)) * B₁ +
              (Real.sqrt C_v + 1) * (lam ^ (δ * (β' - 2) / 2 + 1) * B₁ + lam ^ (-δ) * B₂))) := by
      dsimp only [S_rhs]; ring
    rw [hrew1]
    linarith [show (Real.sqrt C_v + Real.sqrt C_vd + 2 * A_M +
        (4 * K_interp) * (A_M + (Real.sqrt C_v + 1))) * (lam ^ p * E) =
      Real.sqrt C_v * (lam ^ p * E) + Real.sqrt C_vd * (lam ^ p * E) +
        2 * A_M * (lam ^ p * E) +
        (4 * K_interp) * (A_M + (Real.sqrt C_v + 1)) * (lam ^ p * E) by ring]
  have hscaled : (r - r / 2) ^ (-(1 / 2 : ℝ)) *
      (Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2)) ≤ C_tot * (lam ^ p * E) := by
    rw [hlen_pow]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * lam ^ (δ / 2) *
            (Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) +
             Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) +
             Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) +
             Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2))
        ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (lam ^ (δ / 2) * S_rhs) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum4 (Real.rpow_nonneg hlam_pos.le _)) (by positivity)
      _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) *
            ((Real.sqrt C_v + Real.sqrt C_vd + 2 * A_M +
              (4 * K_interp) * (A_M + (Real.sqrt C_v + 1))) * (lam ^ p * E)) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = C_tot * (lam ^ p * E) := by dsimp only [C_tot]; ring
  simpa only [mul_assoc] using hξ_bound.trans hscaled

end InterfaceSelection

end Papers.arxiv_2111_06431

end
