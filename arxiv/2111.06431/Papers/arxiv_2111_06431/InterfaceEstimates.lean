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

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.ContradictionEstimates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Left-Interval Multiplier, Interface Point Selection, and Right-Interval `u''` Bounds

Formalization of the multiplier identity (`(4.17)`), simultaneous interior interface
selection (`(4.27)`–`(4.37)`, `(4.39)`), and right-interval `u''`
estimates (`(4.77)`, `(4.78)`–`(4.82)`) in Section 4
of Fathi Hassine, *Stabilization for Euler-Bernoulli beam equation with a local degenerated
Kelvin-Voigt damping* (`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».DampingAssumption.exists_rpow_lower_bound`: coercive global lower
  bound `c_a * x ^ α ≤ a x` on `(0, 1)`.
* `Papers.«arxiv-2111.06431».left_energy_le_interface_terms` (`(4.17)`): multiplier bound
  on `(-1, 0)` controlling `3 ‖u''‖_{L²(-1,0)}² + ‖v‖_{L²(-1,0)}²` via `x = 0` traces.
* `Papers.«arxiv-2111.06431».exists_interface_point_bound` (`(4.39)`): simultaneous
  selection of `ξ ∈ [r / 2, r]` controlling `‖v ξ‖`, `‖v' ξ‖`, `‖M ξ‖`, and `‖M' ξ‖`.
* `Papers.«arxiv-2111.06431».right_u_secondDeriv_tail_sq_le` (`(4.77)`) and
  `Papers.«arxiv-2111.06431».right_u_secondDeriv_head_sq_le` (`(4.78)`–`(4.82)`):
  `L²` bounds on `u''` over `(ξ, 1)` and `(0, ξ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

/-! ### Section 1: Global power-law lower bound -/

section DampingCoercivity

/-- Under `DampingAssumption a α κ`, `a x ≥ c_a * x ^ α` uniformly on `(0, 1)` for `c_a > 0`. -/
theorem DampingAssumption.exists_rpow_lower_bound {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) :
    ∃ c_a > 0, ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x := by
  have hα₀ : 0 < α := ha.1
  have hκ : 0 < κ := ha.2.2.1
  have hmon : MonotoneOn a (Ico 0 1) := ha.2.2.2.2.1
  have hev := ha.eventually_ge_half_mul_rpow
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  set x₀ : ℝ := min (1 / 2) (δ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (half_pos hδpos)
  have hx₀_lt1 : x₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hx₀_lt_δ : x₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have hx₀_dist : dist x₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; exact hx₀_lt_δ
  have hx₀_ge : (κ / 2) * x₀ ^ α ≤ a x₀ := hδ hx₀_dist hx₀_pos
  have hx₀_rpow_le1 : x₀ ^ α ≤ 1 := Real.rpow_le_one hx₀_pos.le hx₀_lt1.le hα₀.le
  refine ⟨(κ / 2) * x₀ ^ α, mul_pos (half_pos hκ) (Real.rpow_pos_of_pos hx₀_pos α), fun x hx ↦ ?_⟩
  by_cases hxx₀ : x ≤ x₀
  · have hxd : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hxx₀.trans_lt hx₀_lt_δ
    have h1 : (κ / 2) * x ^ α ≤ a x := hδ hxd hx.1
    have h2 : (κ / 2) * x₀ ^ α * x ^ α ≤ (κ / 2) * x ^ α := by
      have hmul : (κ / 2) * x₀ ^ α ≤ κ / 2 :=
        mul_le_of_le_one_right (half_pos hκ).le hx₀_rpow_le1
      exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx.1.le α)
    exact h2.trans h1
  · push Not at hxx₀
    have h1 : a x₀ ≤ a x := hmon ⟨hx₀_pos.le, hx₀_lt1⟩ ⟨hx.1.le, hx.2⟩ hxx₀.le
    have hxrpow_le1 : x ^ α ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le hα₀.le
    have h2 : (κ / 2) * x₀ ^ α * x ^ α ≤ (κ / 2) * x₀ ^ α :=
      mul_le_of_le_one_right (mul_nonneg (half_pos hκ).le (Real.rpow_nonneg hx₀_pos.le α))
        hxrpow_le1
    exact h2.trans (hx₀_ge.trans h1)

/-- Under `DampingAssumption a α κ`, `a x ≤ C_a * x ^ α` uniformly on `(0, 1)` for `C_a > 0`. -/
theorem DampingAssumption.exists_rpow_upper_bound {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) :
    ∃ C_a > 0, ∀ x ∈ Ioo (0 : ℝ) 1, a x ≤ C_a * x ^ α := by
  have hα₀ : 0 < α := ha.1
  have hκ : 0 < κ := ha.2.2.1
  obtain ⟨M_a, hM_a⟩ := ha.2.2.2.2.2.1
  have hlim := ha.2.2.2.2.2.2.2.2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (κ / 2) (half_pos hκ)
  set x₀ : ℝ := min (1 / 2) (δ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (half_pos hδpos)
  have hx₀_lt1 : x₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hx₀_lt_δ : x₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  set M_pos : ℝ := max M_a 1
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right M_a 1)
  have hx₀_rpow_pos : 0 < x₀ ^ α := Real.rpow_pos_of_pos hx₀_pos α
  set C_a : ℝ := max ((3 / 2) * κ) (M_pos / x₀ ^ α)
  refine ⟨C_a, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  by_cases hxx₀ : x ≤ x₀
  · have hxball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hxx₀.trans_lt hx₀_lt_δ
    have hdiv : a x / x ^ α < (3 / 2) * κ := by
      have hd := hδ hx.1 hxball
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.2]
    have hxrpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
    have hle1 : a x ≤ ((3 / 2) * κ) * x ^ α := (div_lt_iff₀ hxrpow_pos).mp hdiv |>.le
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxrpow_pos.le)
  · push Not at hxx₀
    have ha_le_M : a x ≤ M_pos :=
      (hM_a ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩).trans (le_max_left M_a 1)
    have h1 : M_pos = (M_pos / x₀ ^ α) * x₀ ^ α := (div_mul_cancel₀ M_pos hx₀_rpow_pos.ne').symm
    have h2 : x₀ ^ α ≤ x ^ α := Real.rpow_le_rpow hx₀_pos.le hxx₀.le hα₀.le
    calc a x ≤ M_pos := ha_le_M
      _ = (M_pos / x₀ ^ α) * x₀ ^ α := h1
      _ ≤ (M_pos / x₀ ^ α) * x ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C_a * x ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.1.le α)

end DampingCoercivity

/-! ### Section 2: Sobolev subinterval helpers and integration by parts -/

section SubintervalHelpers

private lemma isInH1Interval_subinterval {c d c' d' : ℝ} (hcc' : c ≤ c')
    (hc'd' : c' ≤ d') (hdd' : d' ≤ d)
    {w : ℝ → ℂ} (hw : TauCeti.IsInH1Interval c d w) :
    TauCeti.IsInH1Interval c' d' w := by
  have hsub : Icc c' d' ⊆ Icc c d := Icc_subset_Icc hcc' hdd'
  have hsub_oo : Ioo c' d' ⊆ Ioo c d := Ioo_subset_Ioo hcc' hdd'
  refine TauCeti.isInH1Interval_of_integral_eq_sub (hw.continuousOn.mono hsub)
    (hw.memLp_deriv.mono_measure (Measure.restrict_mono_set volume hsub_oo)) fun t ht ↦ ?_
  have hc'd : c' ≤ d := hc'd'.trans hdd'
  have htd : t ≤ d := ht.2.le.trans hdd'
  exact hw.integral_deriv_eq_sub ⟨hcc', hc'd⟩ ⟨hcc'.trans ht.1.le, htd⟩

private lemma memLp_two_mul_of_continuousOn {c d : ℝ} {φ g : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc c d)) (hg : MemLp g 2 (volume.restrict (Ioo c d))) :
    MemLp (fun x ↦ φ x * g x) 2 (volume.restrict (Ioo c d)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo c d)) :=
    (hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
  have hm : AEStronglyMeasurable (fun x ↦ φ x * g x) (volume.restrict (Ioo c d)) :=
    hφ_meas.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hsq_g := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (hsq_g.const_mul (B ^ 2)).mono' (hm.norm.pow 2) ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun x hx ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul]
  have h1 : ‖φ x‖ * ‖g x‖ ≤ B * ‖g x‖ :=
    mul_le_mul_of_nonneg_right (hB x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  calc (‖φ x‖ * ‖g x‖) ^ 2 ≤ (B * ‖g x‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = B ^ 2 * ‖g x‖ ^ 2 := by ring

private lemma isInH1Interval_contDiff_mul {c d : ℝ} (hcd : c ≤ d)
    {φ w : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hw : TauCeti.IsInH1Interval c d w) :
    TauCeti.IsInH1Interval c d (fun x ↦ φ x * w x) ∧
      deriv (fun x ↦ φ x * w x) =ᵐ[volume.restrict (Ioo c d)]
        fun x ↦ deriv φ x * w x + φ x * deriv w x := by
  have hφ_h1 : TauCeti.IsInH1Interval c d φ := TauCeti.isInH1Interval_of_contDiff hφ
  have hφ_cont : ContinuousOn φ (Icc c d) := hφ.continuous.continuousOn
  have hdφ_cont : ContinuousOn (deriv φ) (Icc c d) :=
    (hφ.continuous_deriv le_rfl).continuousOn
  have hprod_cont : ContinuousOn (fun x ↦ φ x * w x) (Icc c d) :=
    hφ_cont.mul hw.continuousOn
  have hw_lp : MemLp w 2 (volume.restrict (Ioo c d)) :=
    TauCeti.isInL2Interval_iff.mp hw.isInL2Interval
  have hmem1 : MemLp (fun x ↦ deriv φ x * w x) 2 (volume.restrict (Ioo c d)) :=
    memLp_two_mul_of_continuousOn hdφ_cont hw_lp
  have hmem2 : MemLp (fun x ↦ φ x * deriv w x) 2 (volume.restrict (Ioo c d)) :=
    memLp_two_mul_of_continuousOn hφ_cont hw.memLp_deriv
  have hmem_sum : MemLp (fun x ↦ deriv φ x * w x + φ x * deriv w x) 2
      (volume.restrict (Ioo c d)) := hmem1.add hmem2
  have hftc : ∀ t ∈ Ioo c d,
      ∫ x in c..t, (deriv φ x * w x + φ x * deriv w x) = φ t * w t - φ c * w c := by
    intro t ht
    have hct : c ≤ t := ht.1.le
    have htd : t ≤ d := ht.2.le
    have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hct
      (isInH1Interval_subinterval le_rfl hct htd hφ_h1)
      (isInH1Interval_subinterval le_rfl hct htd hw.star)
    have hcongr : ∫ x in c..t, (deriv φ x * w x + φ x * deriv w x) =
        (∫ x in c..t, deriv φ x * star (star (w x))) +
          ∫ x in c..t, φ x * star (deriv (fun y ↦ star (w y)) x) := by
      have hi1 : IntervalIntegrable (fun x ↦ deriv φ x * w x) volume c t :=
        (TauCeti.isInL2Interval_iff.mpr
          (hmem1.mono_measure
            (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right htd)))).intervalIntegrable hct
      have hi2 : IntervalIntegrable (fun x ↦ φ x * deriv w x) volume c t :=
        (TauCeti.isInL2Interval_iff.mpr
          (hmem2.mono_measure
            (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right htd)))).intervalIntegrable hct
      rw [intervalIntegral.integral_add (f := fun x ↦ deriv φ x * w x)
          (g := fun x ↦ φ x * deriv w x) hi1 hi2,
        intervalIntegral.integral_of_le hct, intervalIntegral.integral_of_le hct,
        intervalIntegral.integral_of_le hct, intervalIntegral.integral_of_le hct,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := t)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := t)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := t)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := t))]
      congr 1
      · refine setIntegral_congr_ae measurableSet_Ioo ?_
        rw [← ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun x ↦ by
          simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      · refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hstar_ae := (isInH1Interval_subinterval le_rfl hct htd hw).deriv_star_ae_eq
          (isInH1Interval_subinterval le_rfl hct htd hw).hasWeakLineDerivOn_deriv
        rw [← ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hstar_ae] with x hx
        rw [← hx]
        simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hcongr, hibp]
    simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hprod_h1 := TauCeti.isInH1Interval_of_integral_eq_sub hprod_cont hmem_sum hftc
  have hae_deriv : deriv (fun x ↦ φ x * w x) =ᵐ[volume.restrict (Ioo c d)]
      fun x ↦ deriv φ x * w x + φ x * deriv w x := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hprod_h1.ae_hasDerivAt hcd, hw.ae_hasDerivAt hcd] with x h1 h2 hx
    have hmem_ioc : x ∈ uIoc c d := by rw [uIoc_of_le hcd]; exact ⟨hx.1, hx.2.le⟩
    have hd1 : HasDerivAt (fun t ↦ φ t * w t) (deriv (fun t ↦ φ t * w t) x) x := h1 hmem_ioc
    have hd2 : HasDerivAt (fun t ↦ φ t * w t) (deriv φ x * w x + φ x * deriv w x) x :=
      (hφ.differentiable one_ne_zero x).hasDerivAt.mul (h2 hmem_ioc)
    exact hd1.unique hd2
  exact ⟨hprod_h1, hae_deriv⟩

private lemma norm_derivFun_le (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖u.derivFun x‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
  rw [BeamH2Zero.derivFun_def]
  have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) 2 beamMeasure := by
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) beamMeasure :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.memLp u.1).aestronglyMeasurable.norm
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  let norm_u_l2 : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) hnorm_mem
  have hL1 : ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
    have hinner :
        (⟪norm_u_l2, beamConstOneL2⟫_ℂ).re = ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((Lp.memLp u.1).integrable one_le_two).norm
      change ∫ s in Ioo (-1 : ℝ) 1, Complex.ofRealCLM ‖(u.1 : BeamL2) s‖ =
          Complex.ofRealCLM (∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖) at hcomm
      simp only [Complex.ofRealCLM_apply] at hcomm
      have h_eq_c : ⟪norm_u_l2, beamConstOneL2⟫_ℂ =
          ∫ s in Ioo (-1 : ℝ) 1, ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem,
          MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with s hs1 hs2
        rw [RCLike.inner_apply, hs1]
        have hc1 : (beamConstOneL2 : BeamL2) s = 1 := hs2
        rw [hc1]; simp
      rw [h_eq_c, hcomm, Complex.ofReal_re]
    have hcs : (⟪norm_u_l2, beamConstOneL2⟫_ℂ).re ≤ ‖norm_u_l2‖ * ‖beamConstOneL2‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hnorm_eq : ‖norm_u_l2‖ = ‖u‖ := by
      have hsq : ‖norm_u_l2‖ ^ 2 = ‖(u.1 : BeamL2)‖ ^ 2 := by
        rw [beamL2_norm_sq, beamL2_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem] with s hs
        rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsub : ‖(u.1 : BeamL2)‖ = ‖u‖ := rfl
      rw [hsub] at hsq
      nlinarith [norm_nonneg norm_u_l2, norm_nonneg u]
    rw [← hinner]
    exact hcs.trans_eq (by rw [hnorm_eq, mul_comm])
  have hint_u : IntervalIntegrable (fun s : ℝ ↦ (u.1 : BeamL2) s) volume (-1) 1 :=
    (TauCeti.isInL2Interval_iff.mpr (Lp.memLp u.1)).intervalIntegrable (by norm_num)
  calc ‖∫ s in (-1 : ℝ)..x, (u.1 : BeamL2) s‖
      ≤ ∫ s in (-1 : ℝ)..x, ‖(u.1 : BeamL2) s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ s in (-1 : ℝ)..1, ‖(u.1 : BeamL2) s‖ := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set hint_u.norm.1
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hx.2⟩)
    _ = ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    _ ≤ ‖beamConstOneL2‖ * ‖u‖ := hL1

private lemma norm_toFun_le_of_mem_Icc (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖u.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖u‖ := by
  rw [BeamH2Zero.toFun_def]
  have hint_d : IntervalIntegrable u.derivFun volume (-1) 1 :=
    u.continuousOn_derivFun.intervalIntegrable_of_Icc (by norm_num)
  calc ‖∫ t in (-1 : ℝ)..x, u.derivFun t‖
      ≤ ∫ t in (-1 : ℝ)..x, ‖u.derivFun t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (-1 : ℝ)..1, ‖u.derivFun t‖ := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set hint_d.norm.1
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hx.2⟩)
    _ ≤ ∫ t in (-1 : ℝ)..1, (‖beamConstOneL2‖ * ‖u‖) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_d.norm
          intervalIntegrable_const fun t ht ↦ norm_derivFun_le u ht
    _ = 2 * ‖beamConstOneL2‖ * ‖u‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma re_integral_deriv_mul_self_star {c d : ℝ} (hcd : c ≤ d)
    {w : ℝ → ℂ} (hw : TauCeti.IsInH1Interval c d w) :
    2 * (∫ x in c..d, deriv w x * star (w x)).re = ‖w d‖ ^ 2 - ‖w c‖ ^ 2 := by
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hcd hw hw
  have hconj : star (∫ x in c..d, deriv w x * star (w x)) =
      ∫ x in c..d, w x * star (deriv w x) := by
    simp only [intervalIntegral.integral_of_le hcd, ← starRingEnd_apply, ← _root_.integral_conj]
    congr 1; ext x; simp [mul_comm]
  have hsum : (∫ x in c..d, deriv w x * star (w x)) +
      star (∫ x in c..d, deriv w x * star (w x)) =
      ((‖w d‖ ^ 2 - ‖w c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj, hibp]
    simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_pow]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re] at hre
  simp only [Complex.star_def]
  linarith

private lemma re_integral_shift_deriv_mul_self_star {c d : ℝ} (hcd : c ≤ d)
    {w : ℝ → ℂ} (hw : TauCeti.IsInH1Interval c d w) :
    2 * (∫ x in c..d, ((x + 1 : ℝ) : ℂ) * deriv w x * star (w x)).re =
      (d + 1) * ‖w d‖ ^ 2 - (c + 1) * ‖w c‖ ^ 2 - ∫ x in c..d, ‖w x‖ ^ 2 := by
  let φ : ℝ → ℂ := fun x ↦ ((x + 1 : ℝ) : ℂ)
  have hφ : ContDiff ℝ 1 φ := by
    dsimp only [φ]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  obtain ⟨hprod, hderiv_prod⟩ := isInH1Interval_contDiff_mul hcd hφ hw
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hcd hprod hw
  have hdφ : ∀ x : ℝ, deriv φ x = 1 := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    have h2 : HasDerivAt φ 1 x := by
      simpa [φ, Function.comp_def] using
        HasDerivAt.scomp x (Complex.ofRealCLM.hasDerivAt (x := x + 1)) h1
    exact h2.deriv
  have hlhs_eq : ∫ x in c..d, deriv (fun t ↦ φ t * w t) x * star (w x) =
      (∫ x in c..d, ((‖w x‖ ^ 2 : ℝ) : ℂ)) +
        ∫ x in c..d, ((x + 1 : ℝ) : ℂ) * deriv w x * star (w x) := by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((‖w x‖ ^ 2 : ℝ) : ℂ)) volume c d :=
      (Complex.ofRealCLM.continuous.comp_continuousOn
        (hw.continuousOn.norm.pow 2)).intervalIntegrable_of_Icc hcd
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ) * deriv w x * star (w x)) volume c d := by
      have h1 : TauCeti.IsInL2Interval c d (fun x ↦ ((x + 1 : ℝ) : ℂ) * deriv w x) :=
        TauCeti.isInL2Interval_iff.mpr
          (memLp_two_mul_of_continuousOn hφ.continuous.continuousOn hw.memLp_deriv)
      exact TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hcd h1 hw.isInL2Interval
    rw [← intervalIntegral.integral_add (f := fun x ↦ ((‖w x‖ ^ 2 : ℝ) : ℂ))
        (g := fun x ↦ ((x + 1 : ℝ) : ℂ) * deriv w x * star (w x)) hint1 hint2,
      intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := d)),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := c) (b := d))]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv_prod] with x hx
    rw [hx, hdφ x, one_mul, add_mul, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hconj : star (∫ x in c..d, ((x + 1 : ℝ) : ℂ) * deriv w x * star (w x)) =
      ∫ x in c..d, (φ x * w x) * star (deriv w x) := by
    simp only [intervalIntegral.integral_of_le hcd, ← starRingEnd_apply, ← _root_.integral_conj]
    congr 1; ext x
    dsimp only [φ]
    simp [mul_comm, mul_assoc]
  rw [hlhs_eq, ← hconj] at hibp
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (((hw.continuousOn.norm.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
  dsimp only [Pi.pow_apply] at hcomm
  simp only [Complex.ofRealCLM_apply, ← intervalIntegral.integral_of_le hcd] at hcomm
  have hre := congrArg Complex.re hibp
  rw [Complex.add_re, Complex.add_re, hcomm, Complex.ofReal_re,
    Complex.star_def, Complex.conj_re] at hre
  dsimp only [φ] at hre
  have hbd : ((((d + 1 : ℝ) : ℂ) * w d * starRingEnd ℂ (w d) -
      ((c + 1 : ℝ) : ℂ) * w c * starRingEnd ℂ (w c))).re =
      (d + 1) * ‖w d‖ ^ 2 - (c + 1) * ‖w c‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj', mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [hbd] at hre
  simp only [Complex.star_def]
  linarith

end SubintervalHelpers

/-! ### Section 3: Left-interval multiplier identity (`(4.17)`) -/

section LeftMultiplier

private lemma left_u_derivFun_eq_integral_M {a : ℝ → ℝ}
    (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M : ℝ → ℂ}
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) :
    ∀ x ∈ Icc (-1 : ℝ) 0,
      ((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun x = ∫ s in (-1 : ℝ)..x, M s := by
  intro x hx
  rw [BeamH2Zero.derivFun_def]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : M =ᵐ[volume.restrict (Ioo (-1) x)] fun s ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) s := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (hx.2.trans zero_le_one)) hM_ae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    rw [hs, dampingCoeff_of_nonpos a (hsIoo.2.le.trans hx.2), Complex.ofReal_zero, zero_mul,
      add_zero]
  exact hae.symm

private lemma left_u_derivFun_isInH1Interval {a : ℝ → ℝ}
    (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) :
    TauCeti.IsInH1Interval (-1) 0 ((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun ∧
      ∀ x ∈ Ioo (-1 : ℝ) 0,
        deriv ((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun x = M x := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  have hcont_M : ContinuousOn M (Icc (-1) 0) :=
    hp.isInH1Interval.continuousOn.mono (Icc_subset_Icc_right zero_le_one)
  have hint_M : IntervalIntegrable M volume (-1) 0 :=
    hcont_M.intervalIntegrable_of_Icc (by norm_num)
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 0, deriv u.derivFun x = M x := fun x hx ↦ by
    have hd : HasDerivAt (fun t ↦ ∫ s in (-1 : ℝ)..t, M s) (M x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hint_M.mono_set (by
          rw [uIcc_of_le hx.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
          exact Icc_subset_Icc_right hx.2.le))
        ((hcont_M.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hcont_M.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun t ht ↦ left_u_derivFun_eq_integral_M U hM_ae t (Ioo_subset_Icc_self ht))).deriv
  have h_h1 : TauCeti.IsInH1Interval (-1) 0 u.derivFun := by
    refine TauCeti.isInH1Interval_of_integral_eq_sub
      (u.continuousOn_derivFun.mono (Icc_subset_Icc_right zero_le_one))
      (TauCeti.isInL2Interval_iff.mp
        (isInH1Interval_subinterval le_rfl (by norm_num) zero_le_one
          hp.isInH1Interval).isInL2Interval)
      fun t ht ↦ ?_
    rw [u.derivFun_neg_one, sub_zero,
      left_u_derivFun_eq_integral_M U hM_ae t (Ioo_subset_Icc_self ht)]
  exact ⟨h_h1, hderiv⟩

/-- Left-interval multiplier estimate:
for `lam > 0` and `(u, v) ∈ 𝒟(𝒜)`, `3 ‖u''‖_{L²(-1,0)}² + (1/2) ‖v‖_{L²(-1,0)}²` is controlled
by the `x = 0` interface traces `|v(0)|`, `|M(0)|`, `|M'(0)|`, `|u'(0)|` and `‖(i lam - 𝒜)(u,
  v)‖`, with constant `C > 0` uniform in `U` and `lam > 0`. -/
theorem left_energy_le_interface_terms {a : ℝ → ℝ} :
    ∃ C > (0 : ℝ), ∀ {lam : ℝ}, 0 < lam →
      ∀ (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ},
        (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
          ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
        IsBeamH2Pair M M' →
        (M =ᵐ[beamMeasure] fun x ↦
          (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
            (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
        3 * (∫ x in Ioo (-1 : ℝ) 0,
            ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2) +
          (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 ≤
        2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 +
          2 * (‖M' 0‖ + ‖M 0‖) *
            ‖((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun 0‖ +
          C * (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
                ‖(U : BeamEnergySpace)‖ +
              ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2) := by
  refine ⟨258 * ‖beamConstOneL2‖ ^ 2 + 1, by positivity,
    fun {lam} hlam U {vH M M'} hv hp hM_ae ↦ ?_⟩
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hF_gen : beamGenerator a U =
      WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) :=
    beamGenerator_apply_eq U hv hp hM_ae
  have hf_eq : fH = ((lam : ℂ) * I) • u - vH := by
    dsimp only [fH, F]; rw [hF_gen]; rfl
  have hg_eq : gL2 = ((lam : ℂ) * I) • v + MemLp.toLp (deriv M') hp.2.memLp_deriv := by
    dsimp only [gL2, F]; rw [hF_gen]; exact sub_neg_eq_add _ _
  have hf_norm : ‖fH‖ ≤ ‖F‖ := by
    have hsq : ‖fH‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 F
      change ‖F‖ ^ 2 = ‖fH‖ ^ 2 + ‖gL2‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖gL2‖]
    nlinarith [norm_nonneg fH, norm_nonneg F]
  have hg_norm : ‖gL2‖ ≤ ‖F‖ := by
    have hsq : ‖gL2‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 F
      change ‖F‖ ^ 2 = ‖fH‖ ^ 2 + ‖gL2‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖fH‖]
    nlinarith [norm_nonneg gL2, norm_nonneg F]
  have hu_norm : ‖u‖ ≤ ‖(U : BeamEnergySpace)‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ‖(U : BeamEnergySpace)‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 (U : BeamEnergySpace)
      change ‖(U : BeamEnergySpace)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u, norm_nonneg (U : BeamEnergySpace)]
  have hM_left_ae : M =ᵐ[volume.restrict (Ioo (-1) 0)] fun x ↦ (u.1 : BeamL2) x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hM_ae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, dampingCoeff_of_nonpos a hxIoo.2.le, Complex.ofReal_zero, zero_mul, add_zero]
  have hu_sq_eq_M : ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 =
      ∫ x in (-1 : ℝ)..0, ‖M x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hM_left_ae] with x hx
    rw [hx]
  obtain ⟨hud_h1, hud_deriv⟩ := left_u_derivFun_isInH1Interval U hp hM_ae
  have hM_h1_left : TauCeti.IsInH1Interval (-1) 0 M :=
    isInH1Interval_subinterval le_rfl (by norm_num) zero_le_one hp.isInH1Interval
  have hM'_h1_left : TauCeti.IsInH1Interval (-1) 0 M' :=
    isInH1Interval_subinterval le_rfl (by norm_num) zero_le_one hp.2
  let φ : ℝ → ℂ := fun x ↦ ((x + 1 : ℝ) : ℂ)
  have hφ : ContDiff ℝ 1 φ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  have hdφ : ∀ x : ℝ, deriv φ x = 1 := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    have h2 : HasDerivAt φ 1 x := by
      simpa [φ, Function.comp_def] using
        HasDerivAt.scomp x (Complex.ofRealCLM.hasDerivAt (x := x + 1)) h1
    exact h2.deriv
  obtain ⟨hφud_h1, hφud_deriv⟩ := isInH1Interval_contDiff_mul (by norm_num : (-1 : ℝ) ≤ 0) hφ hud_h1
  -- Identity 1: 2 Re ∫_{-1}^0 deriv M' * ((x+1) * star u') = 3 ∫_{-1}^0 ‖M‖^2 - ‖M 0‖^2 +
  --   2 Re((M' 0 - M 0) * star u'(0))
  have hid_M : 2 * (∫ x in (-1 : ℝ)..0,
        deriv M' x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re =
      3 * (∫ x in (-1 : ℝ)..0, ‖M x‖ ^ 2) - ‖M 0‖ ^ 2 +
        2 * ((M' 0 - M 0) * star (u.derivFun 0)).re := by
    have hibp1 := TauCeti.integral_deriv_mul_star_add_mul_deriv_star
      (by norm_num : (-1 : ℝ) ≤ 0) hM'_h1_left hφud_h1
    have hstar_φud : ∀ x : ℝ, star (φ x * u.derivFun x) =
        ((x + 1 : ℝ) : ℂ) * star (u.derivFun x) := fun x ↦ by
      dsimp only [φ]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hbd1 : M' 0 * star (φ 0 * u.derivFun 0) - M' (-1) * star (φ (-1) * u.derivFun (-1)) =
        M' 0 * star (u.derivFun 0) := by
      simp [φ, u.derivFun_neg_one]
    have hibp2 := TauCeti.integral_deriv_mul_star_add_mul_deriv_star
      (by norm_num : (-1 : ℝ) ≤ 0) hM_h1_left hud_h1
    have hbd2 : M 0 * star (u.derivFun 0) - M (-1) * star (u.derivFun (-1)) =
        M 0 * star (u.derivFun 0) := by
      simp [u.derivFun_neg_one]
    have hterm2_eq : ∫ x in (-1 : ℝ)..0, M' x * star (deriv (fun t ↦ φ t * u.derivFun t) x) =
        (∫ x in (-1 : ℝ)..0, M' x * star (u.derivFun x)) +
          ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * M' x * star (M x) := by
      have hi1 : IntervalIntegrable (fun x ↦ M' x * star (u.derivFun x)) volume (-1) 0 :=
        TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
          hM'_h1_left.isInL2Interval hud_h1.isInL2Interval
      have hi2 : IntervalIntegrable (fun x ↦ ((x + 1 : ℝ) : ℂ) * M' x * star (M x)) volume (-1)
        0 := by
        have h1 : TauCeti.IsInL2Interval (-1) 0 (fun x ↦ ((x + 1 : ℝ) : ℂ) * M' x) :=
          TauCeti.isInL2Interval_iff.mpr
            (memLp_two_mul_of_continuousOn
              (hφ.continuous.continuousOn.mono (Icc_subset_Icc_right zero_le_one))
              (TauCeti.isInL2Interval_iff.mp hM'_h1_left.isInL2Interval))
        exact TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
          h1 hM_h1_left.isInL2Interval
      rw [← intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
          norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hφud_deriv, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [hx, hdφ x, one_mul, hud_deriv x hxIoo, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    have hterm2a_eq : ∫ x in (-1 : ℝ)..0, deriv M x * star (u.derivFun x) =
        ∫ x in (-1 : ℝ)..0, M' x * star (u.derivFun x) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
        norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hxIoo ↦ ?_
      rw [hp.deriv_eq_on_Ioo (Ioo_subset_Ioo_right zero_le_one hxIoo)]
    have hterm2b_eq : ∫ x in (-1 : ℝ)..0, M x * star (deriv u.derivFun x) =
        ∫ x in (-1 : ℝ)..0, ((‖M x‖ ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
        norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hxIoo ↦ ?_
      rw [hud_deriv x hxIoo, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hshift_M := re_integral_shift_deriv_mul_self_star (by norm_num : (-1 : ℝ) ≤ 0) hM_h1_left
    have hshift_M' : 2 * (∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * M' x * star (M x)).re =
        ‖M 0‖ ^ 2 - ∫ x in (-1 : ℝ)..0, ‖M x‖ ^ 2 := by
      have hcongr : ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * deriv M x * star (M x) =
          ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * M' x * star (M x) := by
        rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
          norm_num),
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hxIoo ↦ ?_
        rw [hp.deriv_eq_on_Ioo (Ioo_subset_Ioo_right zero_le_one hxIoo)]
      rw [hcongr] at hshift_M
      linarith
    have hcongr1 : ∫ x in (-1 : ℝ)..0, deriv M' x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
        ∫ x in (-1 : ℝ)..0, deriv M' x * star (φ x * u.derivFun x) := by
      congr 1; ext x; rw [hstar_φud]
    rw [hcongr1]
    have h_eq_c : ∫ x in (-1 : ℝ)..0, deriv M' x * star (φ x * u.derivFun x) =
        (M' 0 - M 0) * star (u.derivFun 0) + (∫ x in (-1 : ℝ)..0, ((‖M x‖ ^ 2 : ℝ) : ℂ)) -
          ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * M' x * star (M x) := by
      rw [hbd1, hterm2_eq] at hibp1
      rw [hbd2, hterm2a_eq, hterm2b_eq] at hibp2
      linear_combination hibp1 - hibp2
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (((hM_h1_left.continuousOn.norm.pow 2).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self)
    dsimp only [Pi.pow_apply] at hcomm
    simp only [Complex.ofRealCLM_apply, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ)
      ≤ 0)]
      at hcomm
    have hre := congrArg Complex.re h_eq_c
    rw [Complex.sub_re, Complex.add_re, hcomm, Complex.ofReal_re] at hre
    linarith
  -- Identity 2: 2 Re ∫_{-1}^0 (-lam^2 * u) * ((x+1) * star u') = -lam^2 * ‖u 0‖^2 + lam^2 *
    -- ∫_{-1}^0 ‖u‖^2
  have hu_h1_left : TauCeti.IsInH1Interval (-1) 0 u.toFun :=
    isInH1Interval_subinterval le_rfl (by norm_num) zero_le_one
      u.isInH1ZeroInterval_toFun.isInH1Interval
  have hid_u : 2 * (∫ x in (-1 : ℝ)..0,
        (-((lam ^ 2 : ℝ) : ℂ) * u.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re =
      -lam ^ 2 * ‖u.toFun 0‖ ^ 2 + lam ^ 2 * ∫ x in (-1 : ℝ)..0, ‖u.toFun x‖ ^ 2 := by
    have hshift_u := re_integral_shift_deriv_mul_self_star (by norm_num : (-1 : ℝ) ≤ 0) hu_h1_left
    have hcongr_u : ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * deriv u.toFun x * star (u.toFun x) =
        ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * u.derivFun x * star (u.toFun x) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
        norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hxIoo ↦ ?_
      rw [(u.hasDerivAt_toFun (Ioo_subset_Ioo_right zero_le_one hxIoo)).deriv]
    rw [hcongr_u, u.toFun_neg_one] at hshift_u
    have hconj_u : star (∫ x in (-1 : ℝ)..0, u.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun
      x))) =
        ∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * u.derivFun x * star (u.toFun x) := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        Complex.star_def, ← _root_.integral_conj]
      congr 1; ext x; simp [mul_comm, mul_assoc]
    have hfactor : ∫ x in (-1 : ℝ)..0,
          (-((lam ^ 2 : ℝ) : ℂ) * u.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
        ((-lam ^ 2 : ℝ) : ℂ) *
          ∫ x in (-1 : ℝ)..0, u.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; push_cast; ring
    rw [hfactor, Complex.re_ofReal_mul]
    have hre_conj := congrArg Complex.re hconj_u
    rw [Complex.star_def, Complex.conj_re] at hre_conj
    have h_alg : 2 * (-lam ^ 2 *
          (∫ x in (-1 : ℝ)..0, u.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re) =
        -lam ^ 2 *
          (2 * (∫ x in (-1 : ℝ)..0, ((x + 1 : ℝ) : ℂ) * u.derivFun x * star (u.toFun x)).re) := by
      simp only [Complex.star_def] at hre_conj ⊢
      rw [← hre_conj]; ring
    rw [h_alg, hshift_u]; ring
  -- Pointwise relation vH.toFun x = (lam * I) * u.toFun x - fH.toFun x on [-1, 1]
  have hv_toFun_eq : ∀ x ∈ Icc (-1 : ℝ) 1,
      vH.toFun x = ((lam : ℂ) * I) * u.toFun x - fH.toFun x := by
    intro x hx
    have h1 : fH.toFun x = ((lam : ℂ) * I) * u.toFun x - vH.toFun x := by
      rw [hf_eq, sub_eq_add_neg, ← neg_one_smul ℂ vH,
        BeamH2Zero.toFun_add (((lam : ℂ) * I) • u) ((-1 : ℂ) • vH) hx,
        BeamH2Zero.toFun_smul ((lam : ℂ) * I) u hx,
        BeamH2Zero.toFun_smul (-1 : ℂ) vH hx]
      ring
    rw [h1]; ring
  -- Combine PDE on (-1, 0): deriv M' + (lam * I) * vH.toFun = gL2 a.e. on (-1, 0)
  have hpde_ae : (fun x : ℝ ↦ (gL2 : BeamL2) x) =ᵐ[volume.restrict (Ioo (-1) 0)]
      fun x ↦ deriv M' x + ((lam : ℂ) * I) * vH.toFun x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one)
      (Lp.coeFn_add (((lam : ℂ) * I) • v) (MemLp.toLp (deriv M') hp.2.memLp_deriv))
    have h2 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one)
      (Lp.coeFn_smul ((lam : ℂ) * I) v)
    have h3 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hv
    have h4 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one)
      vH.toBeamL2_ae_eq
    have h5 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one)
      (MemLp.coeFn_toLp hp.2.memLp_deriv)
    filter_upwards [h1, h2, h3, h4, h5] with x h1x h2x h3x h4x h5x
    rw [hg_eq, h1x, Pi.add_apply, h2x, Pi.smul_apply, smul_eq_mul, ← h3x, h4x, h5x]
    ring
  -- Bound the fH cross term via integration by parts
  have hf_h1_left : TauCeti.IsInH1Interval (-1) 0 fH.toFun :=
    isInH1Interval_subinterval le_rfl (by norm_num) zero_le_one
      fH.isInH1ZeroInterval_toFun.isInH1Interval
  obtain ⟨hφf_h1, hφf_deriv⟩ := isInH1Interval_contDiff_mul (by norm_num : (-1 : ℝ) ≤ 0) hφ
    hf_h1_left
  have hf_cross_bound :
      2 * (∫ x in (-1 : ℝ)..0,
        (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re ≥
      -((1 / 2 : ℝ) * ‖vH.toFun 0‖ ^ 2 +
        (1 / 4 : ℝ) * (∫ x in (-1 : ℝ)..0, ‖vH.toFun x‖ ^ 2) +
        (16 * ‖beamConstOneL2‖ ^ 2 + 216 * ‖beamConstOneL2‖ ^ 2) * ‖F‖ ^ 2) := by
    have hibp_f := TauCeti.integral_deriv_mul_star_add_mul_deriv_star
      (by norm_num : (-1 : ℝ) ≤ 0) hφf_h1 hu_h1_left
    have hbd_f : (φ 0 * fH.toFun 0) * star (u.toFun 0) -
        (φ (-1) * fH.toFun (-1)) * star (u.toFun (-1)) =
        fH.toFun 0 * star (u.toFun 0) := by
      simp [φ, u.toFun_neg_one]
    have hderiv_u_left : ∫ x in (-1 : ℝ)..0, (φ x * fH.toFun x) * star (deriv u.toFun x) =
        ∫ x in (-1 : ℝ)..0, fH.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
        norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hxIoo ↦ ?_
      rw [(u.hasDerivAt_toFun (Ioo_subset_Ioo_right zero_le_one hxIoo)).deriv]
      dsimp only [φ]; ring
    have hderiv_φf_left : ∫ x in (-1 : ℝ)..0, deriv (fun t ↦ φ t * fH.toFun t) x * star (u.toFun
      x) =
        ∫ x in (-1 : ℝ)..0, (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) * star (u.toFun x) :=
          by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by
        norm_num),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hφf_deriv, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [hx, hdφ x, one_mul, (fH.hasDerivAt_toFun (Ioo_subset_Ioo_right zero_le_one hxIoo)).deriv]
    rw [hbd_f, hderiv_u_left, hderiv_φf_left] at hibp_f
    have hibp_f' : ∫ x in (-1 : ℝ)..0, fH.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
        fH.toFun 0 * star (u.toFun 0) -
          ∫ x in (-1 : ℝ)..0, (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) * star (u.toFun
            x) := by
      linear_combination hibp_f
    have hmul_c : ∫ x in (-1 : ℝ)..0,
          (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
        (-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0)) +
          ∫ x in (-1 : ℝ)..0,
            (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) * (((lam : ℂ) * I) * star (u.toFun
              x)) := by
      have h1 : ∫ x in (-1 : ℝ)..0,
            (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
          (-((lam : ℂ) * I)) *
            ∫ x in (-1 : ℝ)..0, fH.toFun x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      have h2 : (-((lam : ℂ) * I)) *
            (fH.toFun 0 * star (u.toFun 0) -
              ∫ x in (-1 : ℝ)..0, (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) * star (u.toFun
                x)) =
          (-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0)) +
            ∫ x in (-1 : ℝ)..0,
              (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) * (((lam : ℂ) * I) * star (u.toFun
                x)) := by
        rw [mul_sub, sub_eq_add_neg, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_neg]
        exact congr_arg _ (intervalIntegral.integral_congr fun x _ ↦ by ring)
      rw [h1, hibp_f', h2]
    have hlam_u_norm : ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖((lam : ℂ) * I) * star (u.toFun x)‖ ≤ ‖vH.toFun x‖ + ‖fH.toFun x‖ := fun x hx ↦ by
      have hconj_eq : ((lam : ℂ) * I) * star (u.toFun x) = -star (vH.toFun x + fH.toFun x) := by
        have hv_add : vH.toFun x + fH.toFun x = ((lam : ℂ) * I) * u.toFun x := by
          rw [hv_toFun_eq x hx]; ring
        rw [hv_add, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj_eq, norm_neg, norm_star]
      exact norm_add_le _ _
    have hbd_norm : ‖(-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0))‖ ≤
        (1 / 4 : ℝ) * ‖vH.toFun 0‖ ^ 2 + 2 * ‖fH.toFun 0‖ ^ 2 := by
      have hrew : (-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0)) =
          -(fH.toFun 0 * (((lam : ℂ) * I) * star (u.toFun 0))) := by ring
      rw [hrew, norm_neg, norm_mul]
      have h1 : ‖fH.toFun 0‖ * ‖((lam : ℂ) * I) * star (u.toFun 0)‖ ≤
          ‖fH.toFun 0‖ * (‖vH.toFun 0‖ + ‖fH.toFun 0‖) :=
        mul_le_mul_of_nonneg_left (hlam_u_norm 0 ⟨by norm_num, zero_le_one⟩) (norm_nonneg _)
      have h_alg : ‖fH.toFun 0‖ * (‖vH.toFun 0‖ + ‖fH.toFun 0‖) +
          (1 / 4 : ℝ) * (‖vH.toFun 0‖ - 2 * ‖fH.toFun 0‖) ^ 2 =
          (1 / 4 : ℝ) * ‖vH.toFun 0‖ ^ 2 + 2 * ‖fH.toFun 0‖ ^ 2 := by ring
      have h_nn : 0 ≤ (‖vH.toFun 0‖ - 2 * ‖fH.toFun 0‖) ^ 2 := sq_nonneg _
      linarith only [h1, h_alg, h_nn]
    have hf0_le : ‖fH.toFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ :=
      calc ‖fH.toFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖fH‖ :=
            norm_toFun_le_of_mem_Icc fH ⟨by norm_num, zero_le_one⟩
        _ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ := mul_le_mul_of_nonneg_left hf_norm (by positivity)
    have hint_norm : ‖∫ x in (-1 : ℝ)..0,
          (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
            (((lam : ℂ) * I) * star (u.toFun x))‖ ≤
        (1 / 8 : ℝ) * (∫ x in (-1 : ℝ)..0, ‖vH.toFun x‖ ^ 2) +
          108 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by
      have hint_lhs : IntervalIntegrable
          (fun x ↦ (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
            (((lam : ℂ) * I) * star (u.toFun x))) volume (-1) 0 := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
        have hc1 := fH.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)
        have hc2 := fH.continuousOn_derivFun.mono (Icc_subset_Icc_right zero_le_one)
        have hc3 := u.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)
        fun_prop
      have hint_rhs : IntervalIntegrable
          (fun x : ℝ ↦ (1 / 8 : ℝ) * ‖vH.toFun x‖ ^ 2 +
            108 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2) volume (-1) 0 := by
        refine ((vH.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)).norm.pow 2
          |>.const_mul
          (1 / 8 : ℝ)).intervalIntegrable_of_Icc (by norm_num) |>.add intervalIntegrable_const
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (by norm_num : (-1 : ℝ) ≤ 0)
        (f := fun x ↦ (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
          (((lam : ℂ) * I) * star (u.toFun x)))
      have h2 : ∫ x in (-1 : ℝ)..0,
            ‖(fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
              (((lam : ℂ) * I) * star (u.toFun x))‖ ≤
          ∫ x in (-1 : ℝ)..0, ((1 / 8 : ℝ) * ‖vH.toFun x‖ ^ 2 +
            108 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs.norm hint_rhs fun x hx ↦ ?_
        have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans zero_le_one⟩
        have hfx : ‖fH.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ :=
          calc ‖fH.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖fH‖ := norm_toFun_le_of_mem_Icc fH hx1
            _ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ := mul_le_mul_of_nonneg_left hf_norm (by positivity)
        have hfdx : ‖fH.derivFun x‖ ≤ ‖beamConstOneL2‖ * ‖F‖ :=
          calc ‖fH.derivFun x‖ ≤ ‖beamConstOneL2‖ * ‖fH‖ := norm_derivFun_le fH hx1
            _ ≤ ‖beamConstOneL2‖ * ‖F‖ := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
        have hshift_le : ‖((x + 1 : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hfac1 : ‖fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x‖ ≤
            3 * ‖beamConstOneL2‖ * ‖F‖ := by
          calc ‖fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x‖
              ≤ ‖fH.toFun x‖ + ‖((x + 1 : ℝ) : ℂ) * fH.derivFun x‖ := norm_add_le _ _
            _ ≤ ‖fH.toFun x‖ + ‖((x + 1 : ℝ) : ℂ)‖ * ‖fH.derivFun x‖ := by
                gcongr; exact norm_mul_le _ _
            _ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ + 1 * (‖beamConstOneL2‖ * ‖F‖) :=
                add_le_add hfx (mul_le_mul hshift_le hfdx (norm_nonneg _) zero_le_one)
            _ = 3 * ‖beamConstOneL2‖ * ‖F‖ := by ring
        have hfac2 : ‖((lam : ℂ) * I) * star (u.toFun x)‖ ≤
            ‖vH.toFun x‖ + 2 * ‖beamConstOneL2‖ * ‖F‖ :=
          (hlam_u_norm x hx1).trans (by gcongr)
        set C₀ : ℝ := ‖beamConstOneL2‖ * ‖F‖
        have hfac1' : ‖fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x‖ ≤ 3 * C₀ :=
          hfac1.trans_eq (by dsimp only [C₀]; ring)
        have hfac2' : ‖((lam : ℂ) * I) * star (u.toFun x)‖ ≤ ‖vH.toFun x‖ + 2 * C₀ :=
          hfac2.trans_eq (by dsimp only [C₀]; ring)
        have hprod : ‖(fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
            (((lam : ℂ) * I) * star (u.toFun x))‖ ≤ (3 * C₀) * (‖vH.toFun x‖ + 2 * C₀) := by
          rw [norm_mul]
          exact mul_le_mul hfac1' hfac2' (norm_nonneg _) (by positivity)
        have hC₀_sq : C₀ ^ 2 = ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by dsimp only [C₀]; ring
        have hC₀_nn2 : 0 ≤ ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by positivity
        have h_nn : 0 ≤ (‖vH.toFun x‖ - 12 * C₀) ^ 2 := sq_nonneg _
        have h_alg : (3 * C₀) * (‖vH.toFun x‖ + 2 * C₀) + (1 / 8 : ℝ) * (‖vH.toFun x‖ - 12 * C₀) ^
          2 =
            (1 / 8 : ℝ) * ‖vH.toFun x‖ ^ 2 + 24 * C₀ ^ 2 := by ring
        linarith only [hprod, hC₀_sq, hC₀_nn2, h_nn, h_alg]
      have hi_v : IntervalIntegrable (fun x : ℝ ↦ (1 / 8 : ℝ) * ‖vH.toFun x‖ ^ 2) volume (-1) 0 :=
        ((vH.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)).norm.pow 2 |>.const_mul
          (1 / 8 : ℝ)).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_add hi_v intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
      linarith [h1.trans h2]
    have hre_total : |(∫ x in (-1 : ℝ)..0,
          (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re| ≤
        (1 / 4 : ℝ) * ‖vH.toFun 0‖ ^ 2 +
          (1 / 8 : ℝ) * (∫ x in (-1 : ℝ)..0, ‖vH.toFun x‖ ^ 2) +
          (8 * ‖beamConstOneL2‖ ^ 2 + 108 * ‖beamConstOneL2‖ ^ 2) * ‖F‖ ^ 2 := by
      rw [hmul_c]
      have htri :
          |((-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0)) +
            ∫ x in (-1 : ℝ)..0,
              (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
                (((lam : ℂ) * I) * star (u.toFun x))).re| ≤
          ‖(-((lam : ℂ) * I)) * (fH.toFun 0 * star (u.toFun 0))‖ +
            ‖∫ x in (-1 : ℝ)..0,
              (fH.toFun x + ((x + 1 : ℝ) : ℂ) * fH.derivFun x) *
                (((lam : ℂ) * I) * star (u.toFun x))‖ :=
        (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
      have hbd_sq : ‖fH.toFun 0‖ ^ 2 ≤ 4 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hf0_le 2
        have h2 : (2 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 = 4 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by ring
        linarith only [h1, h2]
      linarith only [htri, hbd_norm, hbd_sq, hint_norm]
    have habs_lo := neg_abs_le (∫ x in (-1 : ℝ)..0,
      (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re
    linarith only [hre_total, habs_lo]
  -- Bound the gL2 LHS integral: 2 Re ∫_{-1}^0 gL2 * ((x+1) * star u') ≤ 2 * ‖beamConstOneL2‖ ^ 2
    -- * ‖F‖ * ‖U‖
  have hg_lhs_bound : 2 * (∫ x in (-1 : ℝ)..0,
        (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re ≤
      2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by
    have hint_g_full : IntervalIntegrable (fun x : ℝ ↦ (gL2 : BeamL2) x) volume (-1) 1 :=
      (TauCeti.isInL2Interval_iff.mpr (Lp.memLp gL2)).intervalIntegrable (by norm_num)
    have hint_g : IntervalIntegrable (fun x : ℝ ↦ (gL2 : BeamL2) x) volume (-1) 0 :=
      hint_g_full.mono_set (by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right zero_le_one)
    have hint_w : ContinuousOn (fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) (uIcc (-1)
      0) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      have h1 : ContinuousOn (fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ)) (Icc (-1) 0) := by fun_prop
      have h2 : ContinuousOn (fun x : ℝ ↦ star (u.derivFun x)) (Icc (-1) 0) :=
        continuous_star.comp_continuousOn (u.continuousOn_derivFun.mono (Icc_subset_Icc_right
          zero_le_one))
      exact h1.mul h2
    have hnorm_int : ‖∫ x in (-1 : ℝ)..0, (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun
      x))‖ ≤
        ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by
      calc ‖∫ x in (-1 : ℝ)..0, (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))‖
          ≤ ∫ x in (-1 : ℝ)..0, ‖(gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ x in (-1 : ℝ)..0, ‖(gL2 : BeamL2) x‖ * (‖beamConstOneL2‖ * ‖u‖) := by
            have hint_prod : IntervalIntegrable
                (fun x ↦ (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))) volume (-1)
                  0 := by
              have hcomm := hint_g.continuousOn_mul hint_w
              exact ⟨hcomm.1.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioc,
                hcomm.2.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioc⟩
            refine intervalIntegral.integral_mono_on (by norm_num)
              hint_prod.norm (hint_g.norm.mul_const _) fun x hx ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
            have hshift : ‖((x + 1 : ℝ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
              exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hud_le := norm_derivFun_le u ⟨hx.1, hx.2.trans zero_le_one⟩
            have hprod_le : ‖((x + 1 : ℝ) : ℂ)‖ * ‖u.derivFun x‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
              calc ‖((x + 1 : ℝ) : ℂ)‖ * ‖u.derivFun x‖
                  ≤ 1 * (‖beamConstOneL2‖ * ‖u‖) :=
                    mul_le_mul hshift hud_le (norm_nonneg _) zero_le_one
                _ = ‖beamConstOneL2‖ * ‖u‖ := one_mul _
            exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = (∫ x in (-1 : ℝ)..0, ‖(gL2 : BeamL2) x‖) * (‖beamConstOneL2‖ * ‖u‖) :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (‖beamConstOneL2‖ * ‖gL2‖) * (‖beamConstOneL2‖ * ‖u‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hg_int : Integrable (fun x : ℝ ↦ (gL2 : BeamL2) x) beamMeasure :=
              (Lp.memLp gL2).integrable one_le_two
            have h_le1 : ∫ x in (-1 : ℝ)..0, ‖(gL2 : BeamL2) x‖ ≤
                ∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ := by
              rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
              exact setIntegral_mono_set hg_int.norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right zero_le_one hx)
            have h_cs : ∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ ≤
                ‖beamConstOneL2‖ * ‖gL2‖ := by
              have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ)) 2 beamMeasure :=
                by
                have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ))
                  beamMeasure :=
                  Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
                    (Lp.memLp gL2).aestronglyMeasurable.norm
                rw [memLp_two_iff_integrable_sq_norm hm]
                simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
                  (memLp_two_iff_integrable_sq_norm (Lp.memLp gL2).aestronglyMeasurable).mp
                    (Lp.memLp gL2)
              let norm_g : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ))
                hnorm_mem
              have hinner : (⟪norm_g, beamConstOneL2⟫_ℂ).re = ∫ s in Ioo (-1 : ℝ) 1, ‖(gL2 :
                BeamL2) s‖ := by
                have hcomm : ∫ x in Ioo (-1 : ℝ) 1, ((‖(gL2 : BeamL2) x‖ : ℝ) : ℂ) =
                    ((∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ : ℝ) : ℂ) :=
                  Complex.ofRealCLM.integral_comp_comm hg_int.norm
                have heq : ⟪norm_g, beamConstOneL2⟫_ℂ = ∫ s in Ioo (-1 : ℝ) 1, ((‖(gL2 : BeamL2)
                  s‖ : ℝ) : ℂ) := by
                  rw [L2.inner_def]
                  refine integral_congr_ae ?_
                  filter_upwards [MemLp.coeFn_toLp hnorm_mem, MemLp.coeFn_toLp (memLp_const (1 :
                    ℂ))] with s hs1 hs2
                  rw [RCLike.inner_apply, hs1]
                  have hc1 : (beamConstOneL2 : BeamL2) s = 1 := hs2
                  rw [hc1]; simp
                rw [heq, hcomm, Complex.ofReal_re]
              have hng : ‖norm_g‖ = ‖gL2‖ := by
                have hsq : ‖norm_g‖ ^ 2 = ‖gL2‖ ^ 2 := by
                  rw [beamL2_norm_sq, beamL2_norm_sq]
                  refine integral_congr_ae ?_
                  filter_upwards [MemLp.coeFn_toLp hnorm_mem] with s hs
                  rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
                nlinarith only [hsq, norm_nonneg norm_g, norm_nonneg gL2]
              rw [← hinner, ← hng, mul_comm]
              exact (Complex.re_le_norm _).trans (norm_inner_le_norm norm_g beamConstOneL2)
            exact h_le1.trans h_cs
        _ ≤ (‖beamConstOneL2‖ * ‖F‖) * (‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) := by
            have h1 : ‖beamConstOneL2‖ * ‖gL2‖ ≤ ‖beamConstOneL2‖ * ‖F‖ :=
              mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
            have h2 : ‖beamConstOneL2‖ * ‖u‖ ≤ ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ :=
              mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by ring
    have hre_g := (Complex.re_le_norm _).trans hnorm_int
    linarith only [hre_g]
  -- Combine PDE split on (-1, 0)
  have hpde_split : ∫ x in (-1 : ℝ)..0,
        (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) =
      (∫ x in (-1 : ℝ)..0, deriv M' x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))) +
        ((∫ x in (-1 : ℝ)..0,
            (-((lam ^ 2 : ℝ) : ℂ) * u.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))) +
          ∫ x in (-1 : ℝ)..0,
            (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))) := by
    have hi1 : IntervalIntegrable
        (fun x ↦ deriv M' x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))) volume (-1) 0 := by
      have h1 : TauCeti.IsInL2Interval (-1) 0 (fun x ↦ ((x + 1 : ℝ) : ℂ) * star (u.derivFun x)) :=
        TauCeti.isInL2Interval_iff.mpr
          (memLp_two_mul_of_continuousOn
            (hφ.continuous.continuousOn.mono (Icc_subset_Icc_right zero_le_one))
            (TauCeti.isInL2Interval_iff.mp hud_h1.star.isInL2Interval))
      have h2 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num : (-1 : ℝ) ≤ 0)
        (TauCeti.isInL2Interval_iff.mpr hM'_h1_left.memLp_deriv) h1.star
      exact ⟨h2.1.congr_fun (fun x _ ↦ by
          simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply])
        measurableSet_Ioc,
        h2.2.congr_fun (fun x _ ↦ by
          simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply])
        measurableSet_Ioc⟩
    have hi2 : IntervalIntegrable
        (fun x ↦ (-((lam ^ 2 : ℝ) : ℂ) * u.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)))
        volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have hc1 := u.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)
      have hc2 := u.continuousOn_derivFun.mono (Icc_subset_Icc_right zero_le_one)
      fun_prop
    have hi3 : IntervalIntegrable
        (fun x ↦ (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x)))
        volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have hc1 := fH.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)
      have hc2 := u.continuousOn_derivFun.mono (Icc_subset_Icc_right zero_le_one)
      fun_prop
    rw [← intervalIntegral.integral_add hi2 hi3, ← intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0)),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := 0))]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hpde_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, hv_toFun_eq x ⟨hxIoo.1.le, hxIoo.2.le.trans zero_le_one⟩]
    have hi_sq : ((lam : ℂ) * I) * (((lam : ℂ) * I) * u.toFun x - fH.toFun x) =
        -((lam ^ 2 : ℝ) : ℂ) * u.toFun x - ((lam : ℂ) * I) * fH.toFun x := by
      calc ((lam : ℂ) * I) * (((lam : ℂ) * I) * u.toFun x - fH.toFun x)
          = (lam : ℂ) ^ 2 * I ^ 2 * u.toFun x - ((lam : ℂ) * I) * fH.toFun x := by ring
        _ = -((lam ^ 2 : ℝ) : ℂ) * u.toFun x - ((lam : ℂ) * I) * fH.toFun x := by
            rw [Complex.I_sq, Complex.ofReal_pow]; ring
    rw [hi_sq]; ring
  have hre_pde : 2 * (∫ x in (-1 : ℝ)..0,
        (gL2 : BeamL2) x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re =
      2 * (∫ x in (-1 : ℝ)..0, deriv M' x * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re +
        2 * (∫ x in (-1 : ℝ)..0,
          (-((lam ^ 2 : ℝ) : ℂ) * u.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re +
        2 * (∫ x in (-1 : ℝ)..0,
          (-((lam : ℂ) * I) * fH.toFun x) * (((x + 1 : ℝ) : ℂ) * star (u.derivFun x))).re := by
    rw [hpde_split, Complex.add_re, Complex.add_re]; ring
  -- Bound boundary and interior vH terms via vH = (lam * I) * u - fH
  have hv0_bound : lam ^ 2 * ‖u.toFun 0‖ ^ 2 ≤
      (3 / 2 : ℝ) * ‖vH.toFun 0‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by
    have h1 : lam * ‖u.toFun 0‖ ≤ ‖vH.toFun 0‖ + ‖fH.toFun 0‖ := by
      have hnorm : ‖((lam : ℂ) * I) * u.toFun 0‖ = lam * ‖u.toFun 0‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.norm_I,
          mul_one]
      have heq : ((lam : ℂ) * I) * u.toFun 0 = vH.toFun 0 + fH.toFun 0 := by
        rw [hv_toFun_eq 0 ⟨by norm_num, zero_le_one⟩]; ring
      rw [← hnorm, heq]; exact norm_add_le _ _
    have hf0 : ‖fH.toFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ :=
      calc ‖fH.toFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖fH‖ :=
            norm_toFun_le_of_mem_Icc fH ⟨by norm_num, zero_le_one⟩
        _ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ := mul_le_mul_of_nonneg_left hf_norm (by positivity)
    have hsq1 : (lam * ‖u.toFun 0‖) ^ 2 ≤ (‖vH.toFun 0‖ + 2 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h1.trans (add_le_add_right hf0 ‖vH.toFun 0‖)) 2
    have h_alg0 : (‖vH.toFun 0‖ + 2 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 +
        (1 / 2 : ℝ) * (‖vH.toFun 0‖ - 4 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 =
        (3 / 2 : ℝ) * ‖vH.toFun 0‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by ring
    have h_nn0 : 0 ≤ (‖vH.toFun 0‖ - 4 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 := sq_nonneg _
    have h_lhs0 : (lam * ‖u.toFun 0‖) ^ 2 = lam ^ 2 * ‖u.toFun 0‖ ^ 2 := by ring
    linarith
  have hv_int_bound : (3 / 4 : ℝ) * (∫ x in (-1 : ℝ)..0, ‖vH.toFun x‖ ^ 2) ≤
      lam ^ 2 * (∫ x in (-1 : ℝ)..0, ‖u.toFun x‖ ^ 2) + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (3 / 4 : ℝ) * ‖vH.toFun x‖ ^ 2) volume (-1) 0 :=
      ((vH.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)).norm.pow 2 |>.const_mul
        (3 / 4 : ℝ)).intervalIntegrable_of_Icc (by norm_num)
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ lam ^ 2 * ‖u.toFun x‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2) volume (-1)
          0 :=
      (((u.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)).norm.pow 2 |>.const_mul
        (lam ^ 2)).intervalIntegrable_of_Icc (by norm_num)).add intervalIntegrable_const
    have hmono : ∫ x in (-1 : ℝ)..0, (3 / 4 : ℝ) * ‖vH.toFun x‖ ^ 2 ≤
        ∫ x in (-1 : ℝ)..0, (lam ^ 2 * ‖u.toFun x‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0) hint1 hint2 fun x hx ↦
        ?_
      have h1 : ‖vH.toFun x‖ ≤ lam * ‖u.toFun x‖ + ‖fH.toFun x‖ := by
        have hnorm : ‖((lam : ℂ) * I) * u.toFun x‖ = lam * ‖u.toFun x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.norm_I,
            mul_one]
        rw [hv_toFun_eq x ⟨hx.1, hx.2.trans zero_le_one⟩]
        exact (norm_sub_le _ _).trans_eq (by rw [hnorm])
      have hfx : ‖fH.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ :=
        calc ‖fH.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖fH‖ :=
              norm_toFun_le_of_mem_Icc fH ⟨hx.1, hx.2.trans zero_le_one⟩
          _ ≤ 2 * ‖beamConstOneL2‖ * ‖F‖ := mul_le_mul_of_nonneg_left hf_norm (by positivity)
      have hsq1 : ‖vH.toFun x‖ ^ 2 ≤ (lam * ‖u.toFun x‖ + 2 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add_right hfx (lam * ‖u.toFun x‖))) 2
      have h_alg : (3 / 4 : ℝ) * (lam * ‖u.toFun x‖ + 2 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 +
          (1 / 4 : ℝ) * (lam * ‖u.toFun x‖ - 6 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 =
          lam ^ 2 * ‖u.toFun x‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by ring
      have h_nn : 0 ≤ (lam * ‖u.toFun x‖ - 6 * ‖beamConstOneL2‖ * ‖F‖) ^ 2 := sq_nonneg _
      linarith
    have h_rhs : ∫ x in (-1 : ℝ)..0, (lam ^ 2 * ‖u.toFun x‖ ^ 2 + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖
      ^ 2) =
        lam ^ 2 * (∫ x in (-1 : ℝ)..0, ‖u.toFun x‖ ^ 2) + 12 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 := by
      have hi_u : IntervalIntegrable (fun x : ℝ ↦ lam ^ 2 * ‖u.toFun x‖ ^ 2) volume (-1) 0 :=
        ((u.continuousOn_toFun.mono (Icc_subset_Icc_right zero_le_one)).norm.pow 2 |>.const_mul
          (lam ^ 2)).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_add hi_u intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_const_mul, h_rhs] at hmono
    linarith
  have hbd_cross : -2 * ((M' 0 - M 0) * star (u.derivFun 0)).re ≤
      2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ := by
    have h1 : |((M' 0 - M 0) * star (u.derivFun 0)).re| ≤ (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ := by
      calc |((M' 0 - M 0) * star (u.derivFun 0)).re|
          ≤ ‖(M' 0 - M 0) * star (u.derivFun 0)‖ := Complex.abs_re_le_norm _
        _ = ‖M' 0 - M 0‖ * ‖u.derivFun 0‖ := by rw [norm_mul, norm_star]
        _ ≤ (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    linarith [neg_abs_le ((M' 0 - M 0) * star (u.derivFun 0)).re]
  have hv_Ioo_eq : ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 = ∫ x in (-1 : ℝ)..0, ‖vH.toFun x‖ ^
    2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have h_expand :
      2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) +
        256 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 ≤
      (258 * ‖beamConstOneL2‖ ^ 2 + 1) * (‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2) := by
    have hnn1 : 0 ≤ (256 * ‖beamConstOneL2‖ ^ 2 + 1) * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by
      positivity
    have hnn2 : 0 ≤ (2 * ‖beamConstOneL2‖ ^ 2 + 1) * ‖F‖ ^ 2 := by positivity
    linarith only [hnn1, hnn2, show (258 * ‖beamConstOneL2‖ ^ 2 + 1) * (‖F‖ * ‖(U :
      BeamEnergySpace)‖ + ‖F‖ ^ 2) =
      2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) +
        256 * ‖beamConstOneL2‖ ^ 2 * ‖F‖ ^ 2 +
        (256 * ‖beamConstOneL2‖ ^ 2 + 1) * (‖F‖ * ‖(U : BeamEnergySpace)‖) +
        (2 * ‖beamConstOneL2‖ ^ 2 + 1) * ‖F‖ ^ 2 by ring]
  change 3 * (∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2) +
      (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 ≤
    2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 + 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ +
      (258 * ‖beamConstOneL2‖ ^ 2 + 1) * (‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2)
  clear_value u v F fH gL2 φ
  linarith only [hu_sq_eq_M, hid_M, hid_u, hf_cross_bound, hg_lhs_bound, hre_pde,
    hv0_bound, hv_int_bound, hbd_cross, hv_Ioo_eq, h_expand]

end LeftMultiplier

/-! ### Section 4: Right-interval tail `u''` bound (`(4.77)`) -/

section RightTailBound

/-- Right-interval tail `u''` bound:
for `ξ ∈ (0, 1)` and `c_a * x ^ α ≤ a x` on `(0, 1)` (`α > 0`, `c_a > 0`),
`c_a * ξ ^ α * ∫_ξ^1 ‖u''(x)‖^2 dx ≤ ∫_0^1 a(x) ‖u''(x)‖^2 dx`. -/
theorem right_u_secondDeriv_tail_sq_le {a : ℝ → ℝ} {α c_a : ℝ}
    (hα : 0 < α) (hc_a : 0 < c_a)
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) (U : (beamGenerator a).domain) :
    c_a * ξ ^ α * ∫ x in Ioo ξ 1,
        ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1,
        a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  have hsq_full : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  have hsq_01 : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_full.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hsq_ξ1 : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo ξ 1) volume :=
    hsq_01.mono_set (Ioo_subset_Ioo_left hξ.1.le)
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioo 0 1)) :=
    (ha_cont.aestronglyMeasurable measurableSet_Ico).mono_set Ioo_subset_Ico_self
  have ha_ae_bdd : ∀ᵐ x ∂(volume.restrict (Ioo 0 1)), ‖a x‖ ≤ max M_a 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩)]
      exact (ha_bdd x ⟨hx.1.le, hx.2⟩).trans (le_max_left M_a 0)
  have hi_a : IntegrableOn (fun x : ℝ ↦ a x * ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_01.bdd_mul ha_meas ha_ae_bdd
  calc c_a * ξ ^ α * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2
      = ∫ x in Ioo ξ 1, c_a * ξ ^ α * ‖(u.1 : BeamL2) x‖ ^ 2 :=
        (MeasureTheory.integral_const_mul (c_a * ξ ^ α) _).symm
    _ ≤ ∫ x in Ioo ξ 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
        refine setIntegral_mono_on (hsq_ξ1.const_mul _)
          (hi_a.mono_set (Ioo_subset_Ioo_left hξ.1.le))
          measurableSet_Ioo fun x hx ↦ ?_
        have h1 : c_a * ξ ^ α ≤ c_a * x ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hξ.1.le hx.1.le hα.le) hc_a.le
        have h2 : c_a * x ^ α ≤ a x := ha_low x ⟨hξ.1.trans hx.1, hx.2⟩
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 :=
        setIntegral_mono_set hi_a
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
            mul_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)))
          (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_left hξ.1.le hx)

end RightTailBound

end Papers.arxiv_2111_06431
