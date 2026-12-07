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
import Papers.arxiv_2111_06431.BeamWeightedHardy
import Papers.arxiv_2111_06431.ContradictionEstimates
import Papers.arxiv_2111_06431.InterfaceEstimates
import Papers.arxiv_2111_06431.InterfacePointBounds

/-!
# Right-Interval Head `u''` Bounds on `(0, ξ)`

Formalization of the double integration-by-parts estimate on `(0, ξ)` (`(4.78)`–`(4.82)`) in
Section 4 of Fathi Hassine,
*Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».right_u_secondDeriv_head_sq_le` (`(4.78)`–`(4.82)`):
  `L²(0, ξ)` bound on `u''` via twice-integrated pairing with `ū`.
* `Papers.«arxiv-2111.06431».highFreq_head_u_bound` (`(4.82)`–`(4.83)`):
  high-frequency `lam ^ γ` combination of `right_u_secondDeriv_head_sq_le`.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 4, `(4.78)`–`(4.83)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section RightHeadBound

private lemma beamH2Zero_derivFun_norm_le (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖u.derivFun x‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
  have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) 2 beamMeasure := by
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) beamMeasure :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.memLp u.1).aestronglyMeasurable.norm
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  let norm_u : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) hnorm_mem
  have hL1 : ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
    have hinner :
        (⟪norm_u, beamConstOneL2⟫_ℂ).re = ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((Lp.memLp u.1).integrable one_le_two).norm
      change ∫ s in Ioo (-1 : ℝ) 1, Complex.ofRealCLM ‖(u.1 : BeamL2) s‖ =
          Complex.ofRealCLM (∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖) at hcomm
      simp only [Complex.ofRealCLM_apply] at hcomm
      have h_eq_c : ⟪norm_u, beamConstOneL2⟫_ℂ =
          ∫ s in Ioo (-1 : ℝ) 1, ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem,
          MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with s hs1 hs2
        rw [RCLike.inner_apply, hs1]
        have hc1 : (beamConstOneL2 : BeamL2) s = 1 := hs2
        rw [hc1]; simp
      rw [h_eq_c, hcomm, Complex.ofReal_re]
    have hcs : (⟪norm_u, beamConstOneL2⟫_ℂ).re ≤ ‖norm_u‖ * ‖beamConstOneL2‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hnorm_eq : ‖norm_u‖ = ‖u‖ := by
      have hsq : ‖norm_u‖ ^ 2 = ‖u‖ ^ 2 := by
        change ‖norm_u‖ ^ 2 = ‖u.1‖ ^ 2
        rw [beamL2_norm_sq norm_u, beamL2_norm_sq u.1]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem] with s hs
        rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg norm_u, norm_nonneg u]
    rw [← hinner]
    exact hcs.trans_eq (by rw [hnorm_eq, mul_comm])
  have hint_u : IntervalIntegrable (fun s : ℝ ↦ (u.1 : BeamL2) s) volume (-1) 1 :=
    (TauCeti.isInL2Interval_iff.mpr (Lp.memLp u.1)).intervalIntegrable (by norm_num)
  rw [BeamH2Zero.derivFun_def]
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

private lemma beamH2Zero_toFun_norm_le (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖u.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖u‖ := by
  have hint_d : IntervalIntegrable u.derivFun volume (-1) 1 :=
    u.continuousOn_derivFun.intervalIntegrable_of_Icc (by norm_num)
  rw [BeamH2Zero.toFun_def]
  calc ‖∫ t in (-1 : ℝ)..x, u.derivFun t‖
      ≤ ∫ t in (-1 : ℝ)..x, ‖u.derivFun t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (-1 : ℝ)..1, ‖u.derivFun t‖ := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set hint_d.norm.1
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hx.2⟩)
    _ ≤ ∫ t in (-1 : ℝ)..1, (‖beamConstOneL2‖ * ‖u‖) :=
        intervalIntegral.integral_mono_on (by norm_num) hint_d.norm
          intervalIntegrable_const fun _ ht ↦ beamH2Zero_derivFun_norm_le u ht
    _ = 2 * ‖beamConstOneL2‖ * ‖u‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma right_head_piece1 {a : ℝ → ℝ} {α κ c_a C_h : ℝ}
    (ha : DampingAssumption a α κ) (hα₅ : α < 5)
    (hc_a : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (hC_h : 0 < C_h)
    (h_hardy_l2 : ∀ w : BeamH2Zero,
      ∫ x in Ioo (0 : ℝ) 1, x ^ (max 0 (α - 4)) * ‖w.toFun x‖ ^ 2 ≤
        C_h * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2)
    (U : (beamGenerator a).domain) {lam ξ : ℝ} {vH : BeamH2Zero}
    (hlam : 0 < lam) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h_dv_int : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
      ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ * ‖(U : BeamEnergySpace)‖) :
    -(∫ x in (0 : ℝ)..ξ,
      (((lam : ℂ) * I) * vH.toFun x) *
        star (((WithLp.ofLp (U : BeamEnergySpace)).1).toFun x)).re ≤
      (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - max 0 (α - 4))⁻¹)) *
        (ξ ^ ((1 - max 0 (α - 4)) / 2) * lam *
          Real.sqrt (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
            ‖(U : BeamEnergySpace)‖) * ‖(U : BeamEnergySpace)‖) := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set β : ℝ := max 0 (α - 4)
  have hβ_nn : 0 ≤ β := le_max_left 0 (α - 4)
  have hβ_lt1 : β < 1 := max_lt zero_lt_one (by linarith)
  have h1β_pos : 0 < 1 - β := by linarith
  have hu_norm : ‖u‖ ≤ ‖(U : BeamEnergySpace)‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ‖(U : BeamEnergySpace)‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 (U : BeamEnergySpace)
      change ‖(U : BeamEnergySpace)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u, norm_nonneg (U : BeamEnergySpace)]
  have hv_cont_01 : ContinuousOn vH.toFun (Icc 0 1) :=
    vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨B_v, hB_v⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont_01.norm.pow 2)
  have hv_01_int : IntegrableOn (fun x : ℝ ↦ x ^ β * ‖vH.toFun x‖ ^ 2) (Ioo 0 1) volume := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ β * ‖vH.toFun x‖ ^ 2)
        (volume.restrict (Ioo 0 1)) :=
      ((measurable_id.pow_const β).aestronglyMeasurable).mul
        ((hv_cont_01.norm.pow 2).aestronglyMeasurable measurableSet_Icc |>.mono_set
          Ioo_subset_Icc_self)
    refine (integrableOn_const (C := max B_v 0) (hs := by simp)).mono' hm
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le β) (sq_nonneg _))]
    have hx_le1 : x ^ β ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le hβ_nn
    have hv_le : ‖vH.toFun x‖ ^ 2 ≤ B_v := by
      have h0 := hB_v x (Ioo_subset_Icc_self hx)
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] at h0
      exact h0
    calc x ^ β * ‖vH.toFun x‖ ^ 2 ≤ 1 * max B_v 0 :=
          mul_le_mul hx_le1 (hv_le.trans (le_max_left B_v 0)) (sq_nonneg _) zero_le_one
      _ = max B_v 0 := one_mul _
  have h_inv_int : IntegrableOn (fun x : ℝ ↦ x ^ (-β)) (Ioo 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h_inv_val : ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) = ξ ^ (1 - β) * (1 - β)⁻¹ := by
    have hexp : -β + 1 = 1 - β := by ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.1.le,
      integral_rpow (Or.inl (by linarith)), hexp, Real.zero_rpow h1β_pos.ne',
      sub_zero, div_eq_mul_inv]
  set M_u : ℝ := 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖
  have hu_pt : ∀ x ∈ Ioo (0 : ℝ) 1, ‖u.toFun x‖ ^ 2 ≤ M_u ^ 2 := fun x hx ↦ by
    have h1 : ‖u.toFun x‖ ≤ M_u :=
      (beamH2Zero_toFun_norm_le u ⟨by linarith [hx.1], hx.2.le⟩).trans
        (mul_le_mul_of_nonneg_left hu_norm (by positivity))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hu_01_int : IntegrableOn (fun x : ℝ ↦ x ^ (-β) * ‖u.toFun x‖ ^ 2) (Ioo 0 1) volume := by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-β) * ‖u.toFun x‖ ^ 2)
        (volume.restrict (Ioo 0 1)) :=
      ((measurable_id.pow_const (-β)).aestronglyMeasurable).mul
        (((u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) le_rfl)).norm.pow 2)
          |>.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)
    refine (h_inv_int.const_mul (M_u ^ 2)).mono' hm
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _))]
    calc x ^ (-β) * ‖u.toFun x‖ ^ 2 ≤ x ^ (-β) * M_u ^ 2 :=
          mul_le_mul_of_nonneg_left (hu_pt x hx) (Real.rpow_nonneg hx.1.le _)
      _ = M_u ^ 2 * x ^ (-β) := by ring
  have hf_sq : IntegrableOn (fun x : ℝ ↦ (x ^ (β / 2) * ‖vH.toFun x‖) ^ 2) (Ioo 0 ξ) volume := by
    refine (hv_01_int.mono_set (Ioo_subset_Ioo_right hξ.2.le)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioo
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
  have hg_sq : IntegrableOn (fun x : ℝ ↦ (x ^ (-β / 2) * ‖u.toFun x‖) ^ 2) (Ioo 0 ξ) volume := by
    refine (hu_01_int.mono_set (Ioo_subset_Ioo_right hξ.2.le)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioo
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
  have hfg : IntegrableOn (fun x : ℝ ↦
      (x ^ (β / 2) * ‖vH.toFun x‖) * (x ^ (-β / 2) * ‖u.toFun x‖)) (Ioo 0 ξ) volume := by
    have hbase : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖ * ‖u.toFun x‖) (Ioo 0 ξ) volume :=
      (((vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm).mul
        ((u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm))
        |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hz : β / 2 + -β / 2 = 0 := by ring
    calc ‖vH.toFun x‖ * ‖u.toFun x‖
        = (x ^ (β / 2) * x ^ (-β / 2)) * (‖vH.toFun x‖ * ‖u.toFun x‖) := by
            rw [← Real.rpow_add hx.1, hz, Real.rpow_zero, one_mul]
      _ = (x ^ (β / 2) * ‖vH.toFun x‖) * (x ^ (-β / 2) * ‖u.toFun x‖) := by ring
  have hcs := l2_cauchy_schwarz_Ioo hf_sq hg_sq hfg
  have heq_f : ∫ x in Ioo (0 : ℝ) ξ, (x ^ (β / 2) * ‖vH.toFun x‖) ^ 2 =
      ∫ x in Ioo (0 : ℝ) ξ, x ^ β * ‖vH.toFun x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
  have heq_g : ∫ x in Ioo (0 : ℝ) ξ, (x ^ (-β / 2) * ‖u.toFun x‖) ^ 2 =
      ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) * ‖u.toFun x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; ring_nf
  have heq_fg : ∫ x in Ioo (0 : ℝ) ξ,
      (x ^ (β / 2) * ‖vH.toFun x‖) * (x ^ (-β / 2) * ‖u.toFun x‖) =
      ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hz : β / 2 + -β / 2 = 0 := by ring
    calc (x ^ (β / 2) * ‖vH.toFun x‖) * (x ^ (-β / 2) * ‖u.toFun x‖)
        = (x ^ (β / 2) * x ^ (-β / 2)) * (‖vH.toFun x‖ * ‖u.toFun x‖) := by ring
      _ = ‖vH.toFun x‖ * ‖u.toFun x‖ := by
          rw [← Real.rpow_add hx.1, hz, Real.rpow_zero, one_mul]
  rw [heq_f, heq_g, heq_fg] at hcs
  have hv_bound : ∫ x in Ioo (0 : ℝ) ξ, x ^ β * ‖vH.toFun x‖ ^ 2 ≤
      C_h * c_a⁻¹ * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by
    have hsub := setIntegral_mono_set hv_01_int
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _)))
      (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right hξ.2.le hx)
    have hv_hardy := (h_hardy_l2 vH).trans
      (mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low vH) hC_h.le)
    calc ∫ x in Ioo (0 : ℝ) ξ, x ^ β * ‖vH.toFun x‖ ^ 2
        ≤ ∫ x in Ioo (0 : ℝ) 1, x ^ β * ‖vH.toFun x‖ ^ 2 := hsub
      _ ≤ C_h * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := hv_hardy
      _ ≤ C_h * (c_a⁻¹ * (‖F‖ * ‖(U : BeamEnergySpace)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_dv_int (by positivity)) hC_h.le
      _ = C_h * c_a⁻¹ * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by ring
  have hu_bound : ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) * ‖u.toFun x‖ ^ 2 ≤
      M_u ^ 2 * (1 - β)⁻¹ * ξ ^ (1 - β) := by
    have hmono : ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) * ‖u.toFun x‖ ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) ξ, M_u ^ 2 * x ^ (-β) :=
      setIntegral_mono_on (hu_01_int.mono_set (Ioo_subset_Ioo_right hξ.2.le))
        ((h_inv_int.mono_set (Ioo_subset_Ioo_right hξ.2.le)).const_mul _) measurableSet_Ioo
        fun x hx ↦ by
          calc x ^ (-β) * ‖u.toFun x‖ ^ 2 ≤ x ^ (-β) * M_u ^ 2 :=
                mul_le_mul_of_nonneg_left (hu_pt x (Ioo_subset_Ioo_right hξ.2.le hx))
                  (Real.rpow_nonneg hx.1.le _)
            _ = M_u ^ 2 * x ^ (-β) := by ring
    rw [MeasureTheory.integral_const_mul, h_inv_val] at hmono
    exact hmono.trans_eq (by ring)
  have hξ_sqrt : Real.sqrt (ξ ^ (1 - β)) = ξ ^ ((1 - β) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hξ.1.le, mul_one_div]
  have h_l1_prod : ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖ ≤
      2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) *
        ξ ^ ((1 - β) / 2) * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
        ‖(U : BeamEnergySpace)‖ := by
    have h_u_int_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) * ‖u.toFun x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _)
    have hsq : (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖) ^ 2 ≤
        (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) *
          ξ ^ ((1 - β) / 2) * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
          ‖(U : BeamEnergySpace)‖) ^ 2 := by
      calc (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖) ^ 2
          ≤ (∫ x in Ioo (0 : ℝ) ξ, x ^ β * ‖vH.toFun x‖ ^ 2) *
              (∫ x in Ioo (0 : ℝ) ξ, x ^ (-β) * ‖u.toFun x‖ ^ 2) := hcs
        _ ≤ (C_h * c_a⁻¹ * (‖F‖ * ‖(U : BeamEnergySpace)‖)) *
              (M_u ^ 2 * (1 - β)⁻¹ * ξ ^ (1 - β)) :=
            mul_le_mul hv_bound hu_bound h_u_int_nn (by positivity)
        _ = (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) *
              ξ ^ ((1 - β) / 2) * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
              ‖(U : BeamEnergySpace)‖) ^ 2 := by
            dsimp only [M_u]
            have hs1 : Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) ^ 2 =
                C_h * c_a⁻¹ * (1 - β)⁻¹ := Real.sq_sqrt (by positivity)
            have hs2 : Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) ^ 2 =
                ‖F‖ * ‖(U : BeamEnergySpace)‖ := Real.sq_sqrt (by positivity)
            have hs3 : (ξ ^ ((1 - β) / 2)) ^ 2 = ξ ^ (1 - β) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.1.le]; ring_nf
            simp only [mul_pow, hs1, hs2, hs3]
            ring_nf
    nlinarith [setIntegral_nonneg (μ := volume) measurableSet_Ioo
      (fun x (_ : x ∈ Ioo (0 : ℝ) ξ) ↦
        mul_nonneg (norm_nonneg (vH.toFun x)) (norm_nonneg (u.toFun x))),
      show 0 ≤ 2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) *
        ξ ^ ((1 - β) / 2) * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
        ‖(U : BeamEnergySpace)‖ by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hξ.1.le _))
          (Real.sqrt_nonneg _)) (norm_nonneg _)]
  have h_int_norm : ‖∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖ ≤
      (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹)) *
        (ξ ^ ((1 - β) / 2) * lam * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
          ‖(U : BeamEnergySpace)‖) := by
    rw [intervalIntegral.integral_of_le hξ.1.le, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ x in Ioo (0 : ℝ) ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖
        ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖(((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖ :=
          norm_integral_le_integral_norm _
      _ = lam * ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖ := by
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
            Complex.norm_I, mul_one, norm_star, mul_assoc]
      _ ≤ lam * (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹) *
            ξ ^ ((1 - β) / 2) * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
            ‖(U : BeamEnergySpace)‖) :=
          mul_le_mul_of_nonneg_left h_l1_prod hlam.le
      _ = (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - β)⁻¹)) *
            (ξ ^ ((1 - β) / 2) * lam * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
              ‖(U : BeamEnergySpace)‖) := by ring
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h_int_norm

private lemma right_head_piece1_le_four {a : ℝ → ℝ} {α κ c_a C_h C_du : ℝ}
    (ha : DampingAssumption a α κ) (hα₄ : α ≤ 4)
    (hc_a : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (hC_h : 0 < C_h)
    (h_hardy_l2 : ∀ w : BeamH2Zero,
      ∫ x in Ioo (0 : ℝ) 1, x ^ max 0 (α - 4) * ‖w.toFun x‖ ^ 2 ≤
        C_h * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2)
    (hC_du : 0 < C_du)
    (U : (beamGenerator a).domain) {lam ξ : ℝ} {vH : BeamH2Zero}
    (hlam : 0 < lam) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h_dv_int : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
      ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ * ‖(U : BeamEnergySpace)‖)
    (h_du_int : ∫ x in Ioo (0 : ℝ) 1,
      a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
        C_du * (lam ^ (-2 : ℝ) *
          (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
            ‖(U : BeamEnergySpace)‖) +
          lam ^ (-2 : ℝ) *
            ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2)) :
    -(∫ x in (0 : ℝ)..ξ,
      (((lam : ℂ) * I) * vH.toFun x) *
        star (((WithLp.ofLp (U : BeamEnergySpace)).1).toFun x)).re ≤
      (C_h * c_a⁻¹ * Real.sqrt C_du) *
        (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
            ‖(U : BeamEnergySpace)‖ +
          ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2) := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set Q := ‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2
  have hmax0 : max (0 : ℝ) (α - 4) = 0 := max_eq_left (by linarith)
  have hf_sq : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖ ^ 2) (Ioo 0 ξ) volume :=
    ((vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm.pow 2
      |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hg_sq : IntegrableOn (fun x : ℝ ↦ ‖u.toFun x‖ ^ 2) (Ioo 0 ξ) volume :=
    ((u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm.pow 2
      |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hfg : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖ * ‖u.toFun x‖) (Ioo 0 ξ) volume :=
    (((vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm).mul
      ((u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le)).norm))
      |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcs := l2_cauchy_schwarz_Ioo hf_sq hg_sq hfg
  have hw_le : ∀ w : BeamH2Zero, ∫ x in Ioo (0 : ℝ) ξ, ‖w.toFun x‖ ^ 2 ≤
      C_h * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(w.1 : BeamL2) x‖ ^ 2 := fun w ↦ by
    have h01 : IntegrableOn (fun x : ℝ ↦ ‖w.toFun x‖ ^ 2) (Ioo 0 1) volume :=
      ((w.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) le_rfl)).norm.pow 2
        |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hsub := setIntegral_mono_set h01
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ _ ↦ sq_nonneg _))
      (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right hξ.2.le hx)
    have hh := h_hardy_l2 w
    simp only [hmax0, Real.rpow_zero, one_mul] at hh
    calc ∫ x in Ioo (0 : ℝ) ξ, ‖w.toFun x‖ ^ 2
        ≤ ∫ x in Ioo (0 : ℝ) 1, ‖w.toFun x‖ ^ 2 := hsub
      _ ≤ C_h * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(w.1 : BeamL2) x‖ ^ 2 := hh
      _ ≤ C_h * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(w.1 : BeamL2) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low w) hC_h.le
      _ = C_h * c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(w.1 : BeamL2) x‖ ^ 2 := by ring
  have hv_le : ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ ^ 2 ≤ C_h * c_a⁻¹ * Q := by
    have hfu : ‖F‖ * ‖(U : BeamEnergySpace)‖ ≤ Q := le_add_of_nonneg_right (sq_nonneg _)
    exact (hw_le vH).trans (mul_le_mul_of_nonneg_left (h_dv_int.trans hfu) (by positivity))
  have hu_le : ∫ x in Ioo (0 : ℝ) ξ, ‖u.toFun x‖ ^ 2 ≤
      C_h * c_a⁻¹ * C_du * lam ^ (-2 : ℝ) * Q := by
    have hdu' : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        C_du * (lam ^ (-2 : ℝ) * Q) :=
      h_du_int.trans (mul_le_mul_of_nonneg_left (by dsimp [Q]; linarith) hC_du.le)
    exact (hw_le u).trans ((mul_le_mul_of_nonneg_left hdu' (by positivity)).trans_eq (by ring))
  have h_l1 : ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖ ≤
      C_h * c_a⁻¹ * Real.sqrt C_du * lam ^ (-1 : ℝ) * Q := by
    have hsq : (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖) ^ 2 ≤
        (C_h * c_a⁻¹ * Real.sqrt C_du * lam ^ (-1 : ℝ) * Q) ^ 2 := by
      calc (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖) ^ 2
          ≤ (∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ ^ 2) *
              (∫ x in Ioo (0 : ℝ) ξ, ‖u.toFun x‖ ^ 2) := hcs
        _ ≤ (C_h * c_a⁻¹ * Q) * (C_h * c_a⁻¹ * C_du * lam ^ (-2 : ℝ) * Q) :=
            mul_le_mul hv_le hu_le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
              (by positivity)
        _ = (C_h * c_a⁻¹ * Real.sqrt C_du * lam ^ (-1 : ℝ) * Q) ^ 2 := by
            have hs : Real.sqrt C_du ^ 2 = C_du := Real.sq_sqrt hC_du.le
            have hlp : (lam ^ (-1 : ℝ)) ^ 2 = lam ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
            simp only [mul_pow, hs, hlp]; ring_nf
    nlinarith [setIntegral_nonneg (μ := volume) measurableSet_Ioo
      (fun x (_ : x ∈ Ioo (0 : ℝ) ξ) ↦
        mul_nonneg (norm_nonneg (vH.toFun x)) (norm_nonneg (u.toFun x))),
      show 0 ≤ C_h * c_a⁻¹ * Real.sqrt C_du * lam ^ (-1 : ℝ) * Q by positivity]
  have h_norm : ‖∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖ ≤
      (C_h * c_a⁻¹ * Real.sqrt C_du) * Q := by
    rw [intervalIntegral.integral_of_le hξ.1.le, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ x in Ioo (0 : ℝ) ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖
        ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖(((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)‖ :=
          norm_integral_le_integral_norm _
      _ = lam * ∫ x in Ioo (0 : ℝ) ξ, ‖vH.toFun x‖ * ‖u.toFun x‖ := by
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
            Complex.norm_I, mul_one, norm_star, mul_assoc]
      _ ≤ lam * (C_h * c_a⁻¹ * Real.sqrt C_du * lam ^ (-1 : ℝ) * Q) :=
          mul_le_mul_of_nonneg_left h_l1 hlam.le
      _ = (C_h * c_a⁻¹ * Real.sqrt C_du) * (lam * lam ^ (-1 : ℝ)) * Q := by ring
      _ = (C_h * c_a⁻¹ * Real.sqrt C_du) * Q := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ hlam.ne', mul_one]
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h_norm

private lemma right_head_piece2 {a : ℝ → ℝ} {α κ C_a : ℝ}
    (ha : DampingAssumption a α κ) (hC_a : 0 < C_a)
    (ha_up : ∀ x ∈ Ioo (0 : ℝ) 1, a x ≤ C_a * x ^ α)
    (U : (beamGenerator a).domain) {lam ξ : ℝ} {vH : BeamH2Zero}
    (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h_dv_int : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
      ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ * ‖(U : BeamEnergySpace)‖) :
    -(∫ x in Ioo (0 : ℝ) ξ,
        (a x : ℂ) * (vH.1 : BeamL2) x *
          star ((((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x)).re ≤
      (1 / 2 : ℝ) *
          (∫ x in Ioo (0 : ℝ) ξ,
            ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2) +
        (C_a / 2) * ξ ^ α *
          (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
            ‖(U : BeamEnergySpace)‖) := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  have hξα_nn : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ.1.le α
  have hsub_0ξ : Ioo (0 : ℝ) ξ ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) hξ.2.le
  have hsq_u : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 ξ) volume := by
    have hfull : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
    exact hfull.mono_set hsub_0ξ
  have hi_u : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 ξ) volume :=
    hsq_u.const_mul _
  have hi_v : IntegrableOn (fun x : ℝ ↦ (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2))
      (Ioo 0 ξ) volume :=
    ((integrableOn_damping_secondDeriv ha vH).mono_set (Ioo_subset_Ioo_right hξ.2.le)).const_mul _
  have hnorm_le : ‖∫ x in Ioo (0 : ℝ) ξ,
        (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖ ≤
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
        (C_a / 2) * ξ ^ α * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
    have ha_meas_0ξ : AEStronglyMeasurable (fun x : ℝ ↦ (a x : ℂ))
        (volume.restrict (Ioo 0 ξ)) :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        ((ha.2.2.2.2.2.2.1.mono (Icc_subset_Ico_right hξ.2)).aestronglyMeasurable
          measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)
    have hv_meas_0ξ : AEStronglyMeasurable (fun x : ℝ ↦ (vH.1 : BeamL2) x)
        (volume.restrict (Ioo 0 ξ)) :=
      ((Lp.memLp vH.1).mono_measure (Measure.restrict_mono_set volume hsub_0ξ)).aestronglyMeasurable
    have hu_meas_0ξ : AEStronglyMeasurable (fun x : ℝ ↦ star ((u.1 : BeamL2) x))
        (volume.restrict (Ioo 0 ξ)) :=
      ((Lp.memLp u.1).mono_measure
        (Measure.restrict_mono_set volume hsub_0ξ)).aestronglyMeasurable.star
    have h1 : ‖∫ x in Ioo (0 : ℝ) ξ,
          (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖ ≤
        ∫ x in Ioo (0 : ℝ) ξ,
          ((1 / 2 : ℝ) * ‖(u.1 : BeamL2) x‖ ^ 2 +
            (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) := by
      calc ‖∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖
          ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖(a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioo (0 : ℝ) ξ,
              ((1 / 2 : ℝ) * ‖(u.1 : BeamL2) x‖ ^ 2 +
                (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) := by
            refine setIntegral_mono_on
              ((hi_u.add hi_v).mono' ((ha_meas_0ξ.mul hv_meas_0ξ).mul hu_meas_0ξ).norm
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_)))
              (hi_u.add hi_v) measurableSet_Ioo fun x hx ↦ ?_
            · have hax : 0 ≤ a x := ha.2.2.2.1 x ⟨hx.1.le, hx.2.trans hξ.2⟩
              have ha_le : a x ≤ C_a * ξ ^ α := (ha_up x ⟨hx.1, hx.2.trans hξ.2⟩).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le ha.1.le) hC_a.le)
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hax, norm_star]
              have h_amgm : a x * ‖(vH.1 : BeamL2) x‖ * ‖(u.1 : BeamL2) x‖ ≤
                  (1 / 2 : ℝ) * ‖(u.1 : BeamL2) x‖ ^ 2 +
                    (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 := by
                nlinarith [sq_nonneg (‖(u.1 : BeamL2) x‖ - a x * ‖(vH.1 : BeamL2) x‖)]
              have ha_sq : (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
                  (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
                have hmul : a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤
                    (C_a * ξ ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right ha_le (mul_nonneg hax (sq_nonneg _))
                linarith [show (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 =
                  (1 / 2 : ℝ) * (a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) by ring,
                  show (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) =
                  (1 / 2 : ℝ) * ((C_a * ξ ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) by ring]
              rw [Pi.add_apply] at *; linarith
            · have hax : 0 ≤ a x := ha.2.2.2.1 x ⟨hx.1.le, hx.2.trans hξ.2⟩
              have ha_le : a x ≤ C_a * ξ ^ α := (ha_up x ⟨hx.1, hx.2.trans hξ.2⟩).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le ha.1.le) hC_a.le)
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hax, norm_star]
              have h_amgm : a x * ‖(vH.1 : BeamL2) x‖ * ‖(u.1 : BeamL2) x‖ ≤
                  (1 / 2 : ℝ) * ‖(u.1 : BeamL2) x‖ ^ 2 +
                    (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 := by
                nlinarith [sq_nonneg (‖(u.1 : BeamL2) x‖ - a x * ‖(vH.1 : BeamL2) x‖)]
              have ha_sq : (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
                  (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
                have hmul : a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) ≤
                    (C_a * ξ ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right ha_le (mul_nonneg hax (sq_nonneg _))
                linarith [show (1 / 2 : ℝ) * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 =
                  (1 / 2 : ℝ) * (a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) by ring,
                  show (C_a / 2) * ξ ^ α * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) =
                  (1 / 2 : ℝ) * ((C_a * ξ ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2)) by ring]
              linarith
    rw [MeasureTheory.integral_add hi_u hi_v, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h1
    have h_sub_v : ∫ x in Ioo (0 : ℝ) ξ, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_damping_secondDeriv ha vH)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)))
        (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right hξ.2.le hx)
    have hCa_nn : 0 ≤ (C_a / 2) * ξ ^ α := mul_nonneg (div_nonneg hC_a.le zero_le_two) hξα_nn
    calc ‖∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖
        ≤ (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
            (C_a / 2) * ξ ^ α * (∫ x in Ioo (0 : ℝ) ξ, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := h1
      _ ≤ (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
            (C_a / 2) * ξ ^ α * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left h_sub_v hCa_nn) _
  have hCa_nn : 0 ≤ (C_a / 2) * ξ ^ α := mul_nonneg (div_nonneg hC_a.le zero_le_two) hξα_nn
  have hre_neg : -(∫ x in Ioo (0 : ℝ) ξ,
        (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re ≤
      ‖∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  calc -(∫ x in Ioo (0 : ℝ) ξ,
          (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re
      ≤ (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
          (C_a / 2) * ξ ^ α * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
        hre_neg.trans hnorm_le
    _ ≤ (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
          (C_a / 2) * ξ ^ α *
            (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
              ‖(U : BeamEnergySpace)‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left h_dv_int hCa_nn) _

private lemma right_head_piece3_4 {a : ℝ → ℝ}
    (U : (beamGenerator a).domain) {lam ξ : ℝ} {M M' : ℝ → ℂ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    -(M' ξ * star (((WithLp.ofLp (U : BeamEnergySpace)).1).toFun ξ) -
      M' 0 * star (((WithLp.ofLp (U : BeamEnergySpace)).1).toFun 0) -
      M ξ * star (((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun ξ) +
      M 0 * star (((WithLp.ofLp (U : BeamEnergySpace)).1).derivFun 0)).re ≤
      2 * ‖beamConstOneL2‖ * (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * ‖(U : BeamEnergySpace)‖ ∧
    (∫ x in (0 : ℝ)..ξ,
        ((WithLp.ofLp (((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U)).2 : BeamL2) x *
          star (((WithLp.ofLp (U : BeamEnergySpace)).1).toFun x)).re ≤
      2 * ‖beamConstOneL2‖ ^ 2 *
        (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
          ‖(U : BeamEnergySpace)‖) := by
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hsub_0ξ : Ioo (0 : ℝ) ξ ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) hξ.2.le
  have hg_norm : ‖gL2‖ ≤ ‖F‖ := by
    have hsq : ‖gL2‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 F
      change ‖F‖ ^ 2 = ‖(WithLp.ofLp F).1‖ ^ 2 + ‖gL2‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖(WithLp.ofLp F).1‖]
    nlinarith [norm_nonneg gL2, norm_nonneg F]
  have hu_norm : ‖u‖ ≤ ‖(U : BeamEnergySpace)‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ‖(U : BeamEnergySpace)‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 (U : BeamEnergySpace)
      change ‖(U : BeamEnergySpace)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u, norm_nonneg (U : BeamEnergySpace)]
  refine ⟨?_, ?_⟩
  · have huξ : ‖u.toFun ξ‖ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ :=
      (beamH2Zero_toFun_norm_le u ⟨by linarith [hξ.1], hξ.2.le⟩).trans
        (mul_le_mul_of_nonneg_left hu_norm (by positivity))
    have hu0 : ‖u.toFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ :=
      (beamH2Zero_toFun_norm_le u ⟨by norm_num, zero_le_one⟩).trans
        (mul_le_mul_of_nonneg_left hu_norm (by positivity))
    have hudξ : ‖u.derivFun ξ‖ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ :=
      calc ‖u.derivFun ξ‖ ≤ ‖beamConstOneL2‖ * ‖u‖ :=
            beamH2Zero_derivFun_norm_le u ⟨by linarith [hξ.1], hξ.2.le⟩
        _ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ := by
            nlinarith [norm_nonneg beamConstOneL2, norm_nonneg u]
    have hud0 : ‖u.derivFun 0‖ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ :=
      calc ‖u.derivFun 0‖ ≤ ‖beamConstOneL2‖ * ‖u‖ :=
            beamH2Zero_derivFun_norm_le u ⟨by norm_num, zero_le_one⟩
        _ ≤ 2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖ := by
            nlinarith [norm_nonneg beamConstOneL2, norm_nonneg u]
    calc -(M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0) -
            M ξ * star (u.derivFun ξ) + M 0 * star (u.derivFun 0)).re
        ≤ ‖M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0) -
            M ξ * star (u.derivFun ξ) + M 0 * star (u.derivFun 0)‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖M' ξ‖ * ‖u.toFun ξ‖ + ‖M' 0‖ * ‖u.toFun 0‖ +
            ‖M ξ‖ * ‖u.derivFun ξ‖ + ‖M 0‖ * ‖u.derivFun 0‖ := by
          have h1 := norm_add_le
            (M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0) - M ξ * star (u.derivFun ξ))
            (M 0 * star (u.derivFun 0))
          have h2 := norm_sub_le
            (M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0))
            (M ξ * star (u.derivFun ξ))
          have h3 := norm_sub_le (M' ξ * star (u.toFun ξ)) (M' 0 * star (u.toFun 0))
          simp only [norm_mul, norm_star] at h1 h2 h3
          linarith
      _ ≤ ‖M' ξ‖ * (2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) +
            ‖M' 0‖ * (2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) +
            ‖M ξ‖ * (2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) +
            ‖M 0‖ * (2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) := by gcongr
      _ = 2 * ‖beamConstOneL2‖ * (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * ‖(U : BeamEnergySpace)‖ := by
          ring
  · have hnorm_g : ‖∫ x in (0 : ℝ)..ξ, (gL2 : BeamL2) x * star (u.toFun x)‖ ≤
        2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by
      rw [intervalIntegral.integral_of_le hξ.1.le, integral_Ioc_eq_integral_Ioo]
      have hg_int : Integrable (fun x : ℝ ↦ (gL2 : BeamL2) x) beamMeasure :=
        (Lp.memLp gL2).integrable one_le_two
      have h_cs_g : ∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ ≤ ‖beamConstOneL2‖ * ‖gL2‖ := by
        have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ)) 2 beamMeasure := by
          have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ)) beamMeasure :=
            Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
              (Lp.memLp gL2).aestronglyMeasurable.norm
          rw [memLp_two_iff_integrable_sq_norm hm]
          simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
            (memLp_two_iff_integrable_sq_norm (Lp.memLp gL2).aestronglyMeasurable).mp (Lp.memLp gL2)
        let norm_g : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ)) hnorm_mem
        have hinner :
            (⟪norm_g, beamConstOneL2⟫_ℂ).re = ∫ s in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) s‖ := by
          have hcomm : ∫ x in Ioo (-1 : ℝ) 1, ((‖(gL2 : BeamL2) x‖ : ℝ) : ℂ) =
              ((∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm hg_int.norm
          have heq : ⟪norm_g, beamConstOneL2⟫_ℂ =
              ∫ s in Ioo (-1 : ℝ) 1, ((‖(gL2 : BeamL2) s‖ : ℝ) : ℂ) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hnorm_mem,
              MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with s hs1 hs2
            rw [RCLike.inner_apply, hs1]
            have hc1 : (beamConstOneL2 : BeamL2) s = 1 := hs2
            rw [hc1]; simp
          rw [heq, hcomm, Complex.ofReal_re]
        have hng : ‖norm_g‖ = ‖gL2‖ := by
          have hsq : ‖norm_g‖ ^ 2 = ‖gL2‖ ^ 2 := by
            rw [beamL2_norm_sq norm_g, beamL2_norm_sq gL2]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hnorm_mem] with s hs
            rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg norm_g, norm_nonneg gL2]
        rw [← hinner, ← hng, mul_comm]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm norm_g beamConstOneL2)
      have hg_norm_on : IntegrableOn (fun x : ℝ ↦ ‖(gL2 : BeamL2) x‖) (Ioo (-1) 1) volume :=
        hg_int.norm
      have h_rhs_int : IntegrableOn (fun x : ℝ ↦ ‖(gL2 : BeamL2) x‖ * (2 * ‖beamConstOneL2‖ * ‖u‖))
          (Ioo 0 ξ) volume :=
        (hg_norm_on.mono_set hsub_0ξ).mul_const _
      have h_lhs_int : IntegrableOn (fun x : ℝ ↦ ‖(gL2 : BeamL2) x * star (u.toFun x)‖)
          (Ioo 0 ξ) volume := by
        have hm : AEStronglyMeasurable (fun x : ℝ ↦ ‖(gL2 : BeamL2) x * star (u.toFun x)‖)
            (volume.restrict (Ioo 0 ξ)) :=
          (((Lp.memLp gL2).mono_measure
            (Measure.restrict_mono_set volume hsub_0ξ)).aestronglyMeasurable.mul
            ((continuous_star.comp_continuousOn
              (u.continuousOn_toFun.mono
                (Icc_subset_Icc (by norm_num) hξ.2.le))).aestronglyMeasurable
              measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)).norm
        refine h_rhs_int.mono' hm
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left
          (beamH2Zero_toFun_norm_le u ⟨by linarith [hx.1], hx.2.le.trans hξ.2.le⟩) (norm_nonneg _)
      calc ‖∫ x in Ioo (0 : ℝ) ξ, (gL2 : BeamL2) x * star (u.toFun x)‖
          ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖(gL2 : BeamL2) x * star (u.toFun x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioo (0 : ℝ) ξ, ‖(gL2 : BeamL2) x‖ * (2 * ‖beamConstOneL2‖ * ‖u‖) := by
            refine setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Ioo fun x hx ↦ ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left
              (beamH2Zero_toFun_norm_le u ⟨by linarith [hx.1], hx.2.le.trans hξ.2.le⟩)
              (norm_nonneg _)
        _ = (∫ x in Ioo (0 : ℝ) ξ, ‖(gL2 : BeamL2) x‖) * (2 * ‖beamConstOneL2‖ * ‖u‖) :=
            MeasureTheory.integral_mul_const _ _
        _ ≤ (∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖) * (2 * ‖beamConstOneL2‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_right
              (setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ hx ↦ hsub_0ξ hx))
              (by positivity)
        _ ≤ (‖beamConstOneL2‖ * ‖gL2‖) * (2 * ‖beamConstOneL2‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_right h_cs_g (by positivity)
        _ ≤ (‖beamConstOneL2‖ * ‖F‖) * (2 * ‖beamConstOneL2‖ * ‖(U : BeamEnergySpace)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hu_norm (by positivity))
              (by positivity) (by positivity)
        _ = 2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) := by ring
    exact (Complex.re_le_norm _).trans hnorm_g

/-- Right-interval head `u''` bound:
for `0 < lam` and `ξ ∈ (0, 1)`, `∫_0^ξ ‖u''(x)‖^2 dx` is controlled via twice-integrated
pairing with `ū`. -/
theorem right_u_secondDeriv_head_sq_le {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) (hα₅ : α < 5) :
    ∃ C > 0, ∀ (U : (beamGenerator a).domain) {lam ξ : ℝ} {vH : BeamH2Zero} {M M' : ℝ → ℂ},
      0 < lam →
      ξ ∈ Ioo (0 : ℝ) 1 →
      (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
        ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
      IsBeamH2Pair M M' →
      (M =ᵐ[beamMeasure] fun x ↦
        (((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x +
          (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
      ∫ x in Ioo (0 : ℝ) ξ,
          ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
        C * ((1 + ξ ^ α) *
            (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
                ‖(U : BeamEnergySpace)‖ +
              ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2) +
          (if α ≤ 4 then 0 else
            ξ ^ ((1 - max 0 (α - 4)) / 2) * lam *
              Real.sqrt (‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
                ‖(U : BeamEnergySpace)‖) *
              ‖(U : BeamEnergySpace)‖) +
          (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * ‖(U : BeamEnergySpace)‖) := by
  obtain ⟨C_a, hC_a, ha_up⟩ := ha.exists_rpow_upper_bound
  obtain ⟨M_a, _, hM_a⟩ := ha.exists_upper_bound
  obtain ⟨C_h, hC_h, h_hardy_l2⟩ := l2_norm_le_rpow_secondDeriv_of_beamH2Zero ⟨ha.1, hα₅⟩
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  set C_du : ℝ := 2 * max 1 M_a
  have hC_du : 0 < C_du := by positivity
  have h_du_gen := damping_u_secondDeriv_sq_le ha.2.2.2.1 ha.2.2.2.2.2.2.1 hM_a
  have h1β_pos : 0 < 1 - max 0 (α - 4) := by
    have : max 0 (α - 4) < 1 := max_lt zero_lt_one (by linarith)
    linarith
  set C_p1 : ℝ :=
    max (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - max 0 (α - 4))⁻¹))
      (C_h * c_a⁻¹ * Real.sqrt C_du)
  set C_tot : ℝ := 2 * (C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ +
    2 * ‖beamConstOneL2‖ ^ 2) + 1
  refine ⟨C_tot, by positivity, fun U {lam ξ vH M M'} hlam hξ hv hp hM_ae ↦ ?_⟩
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hF_gen : beamGenerator a U =
      WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) :=
    beamGenerator_apply_eq U hv hp hM_ae
  have hg_eq : gL2 = ((lam : ℂ) * I) • v + MemLp.toLp (deriv M') hp.2.memLp_deriv := by
    dsimp only [gL2, F]; rw [hF_gen]; exact sub_neg_eq_add _ _
  have hsub_0ξ : Ioo (0 : ℝ) ξ ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) hξ.2.le
  have hM_right_ae : M =ᵐ[volume.restrict (Ioo 0 ξ)] fun x ↦
      (u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ hM_ae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, dampingCoeff_of_pos a hxIoo.1]
  have hpde_ae : (fun x ↦ (gL2 : BeamL2) x) =ᵐ[volume.restrict (Ioo 0 ξ)] fun x ↦
      deriv M' x + ((lam : ℂ) * I) * vH.toFun x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ (Lp.ext_iff.mp hg_eq)
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ (MemLp.coeFn_toLp hp.2.memLp_deriv)
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ hv
    have h4 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ vH.toBeamL2_ae_eq
    have hadd := ae_restrict_of_ae_restrict_of_subset hsub_0ξ
      (Lp.coeFn_add (((lam : ℂ) * I) • v) (MemLp.toLp (deriv M') hp.2.memLp_deriv))
    have hsmul := ae_restrict_of_ae_restrict_of_subset hsub_0ξ (Lp.coeFn_smul ((lam : ℂ) * I) v)
    filter_upwards [h1, h2, h3, h4, hadd, hsmul] with x hx1 hx2 hx3 hx4 haddx hsmulx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haddx hsmulx
    have hx4' : (vH.toBeamL2 : BeamL2) x = vH.toFun x := hx4
    rw [hx1, haddx, hsmulx, hx2, ← hx3, hx4', add_comm]
  have hM'_h1 : TauCeti.IsInH1Interval 0 ξ M' :=
    isInH1Interval_subinterval_right (by norm_num) hξ.1.le hξ.2.le hp.2
  have hM_h1 : TauCeti.IsInH1Interval 0 ξ M :=
    isInH1Interval_subinterval_right (by norm_num) hξ.1.le hξ.2.le hp.isInH1Interval
  have hu_h1 : TauCeti.IsInH1Interval 0 ξ u.toFun :=
    isInH1Interval_subinterval_right (by norm_num) hξ.1.le hξ.2.le
      u.isInH1ZeroInterval_toFun.isInH1Interval
  have hud_h1 : TauCeti.IsInH1Interval 0 ξ u.derivFun :=
    isInH1Interval_subinterval_right (by norm_num) hξ.1.le hξ.2.le
      u.isInH1ZeroInterval_derivFun.isInH1Interval
  have hibp1 := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hξ.1.le hM'_h1 hu_h1
  have hibp2 := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hξ.1.le hM_h1 hud_h1
  have h_ibp1_rew : ∫ x in (0 : ℝ)..ξ, M' x * star (deriv u.toFun x) =
      ∫ x in (0 : ℝ)..ξ, deriv M x * star (u.derivFun x) := by
    rw [intervalIntegral.integral_of_le hξ.1.le, intervalIntegral.integral_of_le hξ.1.le,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := ξ)),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := ξ))]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    have hdu := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hξ.2.le)
      (beamH2Zero_deriv_toFun_ae_eq u)
    filter_upwards [hdu, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, hp.deriv_eq_on_Ioo ⟨by linarith [hxIoo.1], hxIoo.2.trans hξ.2⟩]
  have h_ibp2_rew : ∫ x in (0 : ℝ)..ξ, M x * star (deriv u.derivFun x) =
      ∫ x in Ioo (0 : ℝ) ξ, M x * star ((u.1 : BeamL2) x) := by
    rw [intervalIntegral.integral_of_le hξ.1.le,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := ξ))]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    have hdu2 := ae_restrict_of_ae_restrict_of_subset hsub_0ξ u.deriv_derivFun_ae_eq
    filter_upwards [hdu2] with x hx
    rw [hx]
  have h_M_u2 : ∫ x in Ioo (0 : ℝ) ξ, M x * star ((u.1 : BeamL2) x) =
      (∫ x in (0 : ℝ)..ξ, deriv M' x * star (u.toFun x)) -
        (M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0)) +
        (M ξ * star (u.derivFun ξ) - M 0 * star (u.derivFun 0)) := by
    rw [h_ibp1_rew] at hibp1
    rw [h_ibp2_rew] at hibp2
    linear_combination hibp2 - hibp1
  have h_M_split : (∫ x in Ioo (0 : ℝ) ξ, M x * star ((u.1 : BeamL2) x)).re =
      (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
        (∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re := by
    have hsq_u : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 ξ) volume := by
      have hfull : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
      exact hfull.mono_set hsub_0ξ
    have hi1 : IntegrableOn (fun x : ℝ ↦ ((‖(u.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ)) (Ioo 0 ξ) volume :=
      Complex.ofRealCLM.integrable_comp hsq_u
    have hi2 : IntegrableOn (fun x : ℝ ↦ (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x))
        (Ioo 0 ξ) volume := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x))
          (Ioo 0 ξ) volume :=
        ((Lp.memLp vH.1).mono_measure (Measure.restrict_mono_set volume hsub_0ξ)).integrable_mul
          ((Lp.memLp u.1).star.mono_measure (Measure.restrict_mono_set volume hsub_0ξ))
      have ha_cont_meas : AEStronglyMeasurable (fun x : ℝ ↦ (a x : ℂ))
          (volume.restrict (Ioo 0 ξ)) :=
        Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          ((ha.2.2.2.2.2.2.1.aestronglyMeasurable measurableSet_Ico).mono_set
            ((Ioo_subset_Ioo_right hξ.2.le).trans Ioo_subset_Ico_self))
      have hb : IntegrableOn (fun x : ℝ ↦ (a x : ℂ) * ((vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)))
          (Ioo 0 ξ) volume :=
        h1.bdd_mul (c := M_a) ha_cont_meas ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun x hx ↦ by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2.trans hξ.2⟩)]
            exact hM_a x ⟨hx.1.le, hx.2.trans hξ.2⟩))
      exact hb.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
    have heq1 : ∫ x in Ioo (0 : ℝ) ξ, M x * star ((u.1 : BeamL2) x) =
        ∫ x in Ioo (0 : ℝ) ξ,
          (((‖(u.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ) +
            (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hM_right_ae] with x hx
      rw [hx, add_mul]
      congr 1
      change (u.1 : BeamL2) x * starRingEnd ℂ ((u.1 : BeamL2) x) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre1 : (∫ x in Ioo (0 : ℝ) ξ, ((‖(u.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ)).re =
        ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm hsq_u
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm, Complex.ofReal_re]
    rw [heq1, MeasureTheory.integral_add hi1 hi2, Complex.add_re, hre1]
  have h_pde_int : ∫ x in (0 : ℝ)..ξ, deriv M' x * star (u.toFun x) =
      (∫ x in (0 : ℝ)..ξ, (gL2 : BeamL2) x * star (u.toFun x)) -
        ∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (gL2 : BeamL2) x * star (u.toFun x)) volume 0 ξ := by
      have hg_int : IntervalIntegrable (fun x : ℝ ↦ (gL2 : BeamL2) x) volume 0 ξ :=
        ((TauCeti.isInL2Interval_iff.mpr (Lp.memLp gL2)).intervalIntegrable (by norm_num)).mono_set
          (by rw [uIcc_of_le hξ.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
              exact Icc_subset_Icc (by norm_num) hξ.2.le)
      have hc : ContinuousOn (fun x : ℝ ↦ star (u.toFun x)) (uIcc 0 ξ) := by
        rw [uIcc_of_le hξ.1.le]
        exact continuous_star.comp_continuousOn
          (u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ.2.le))
      have hcomm := hg_int.continuousOn_mul hc
      exact ⟨hcomm.1.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioc,
        hcomm.2.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioc⟩
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x))
        volume 0 ξ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hξ.1.le ?_
      have hc1 := vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) hξ.2.le)
      have hc2 := u.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) hξ.2.le)
      fun_prop
    rw [← intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_of_le hξ.1.le, intervalIntegral.integral_of_le hξ.1.le,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := ξ)),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := ξ))]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hpde_ae] with x hx
    rw [hx]; ring
  set Q := ‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2
  set P := if α ≤ 4 then (0 : ℝ) else
    ξ ^ ((1 - max 0 (α - 4)) / 2) * lam * Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) *
      ‖(U : BeamEnergySpace)‖
  set B := (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * ‖(U : BeamEnergySpace)‖
  have hQ_nn : 0 ≤ Q := by positivity
  have hP_nn : 0 ≤ P := by
    dsimp [P]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hξ.1.le _) hlam.le)
        (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hB_nn : 0 ≤ B := by positivity
  have hξα_nn : 0 ≤ ξ ^ α := Real.rpow_nonneg hξ.1.le α
  have h_dv_int := damping_v_secondDeriv_sq_le ha.2.2.2.1 ha.2.2.2.2.2.2.1 U lam hv
  have h_piece1 : -(∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)).re ≤
      C_p1 * (Q + P) := by
    by_cases hα₄ : α ≤ 4
    · have hp_zero : P = 0 := by dsimp [P]; split_ifs; rfl
      have h_du_int : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
          C_du * (lam ^ (-2 : ℝ) * (‖F‖ * ‖(U : BeamEnergySpace)‖) +
            lam ^ (-2 : ℝ) * ‖F‖ ^ 2) := by
        have hraw := h_du_gen U hlam hv
        have h1 : lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
            C_du * (‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2) := by
          have hdv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
            setIntegral_nonneg measurableSet_Ioo fun x hx ↦
              mul_nonneg (ha.2.2.2.1 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
          have h1le : (1 : ℝ) ≤ max 1 M_a := le_max_left 1 M_a
          have hmale : max M_a 0 ≤ max 1 M_a :=
            max_le (le_max_right 1 M_a) (zero_le_one.trans h1le)
          have ht1 : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
              max 1 M_a * (‖F‖ * ‖(U : BeamEnergySpace)‖) :=
            h_dv_int.trans (le_mul_of_one_le_left (by positivity) h1le)
          have ht2 : max M_a 0 * ‖F‖ ^ 2 ≤ max 1 M_a * ‖F‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmale (sq_nonneg _)
          dsimp only [C_du]
          linarith
        have hinv : (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam.le]; norm_num
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg lam))
        have hcancel : (lam ^ 2)⁻¹ * (lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
            a x * ‖(u.1 : BeamL2) x‖ ^ 2) =
            ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hlam 2).ne', one_mul]
        rw [hcancel, hinv] at hmul
        calc ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2
            ≤ lam ^ (-2 : ℝ) * (C_du * (‖F‖ * ‖(U : BeamEnergySpace)‖ + ‖F‖ ^ 2)) := hmul
          _ = C_du * (lam ^ (-2 : ℝ) * (‖F‖ * ‖(U : BeamEnergySpace)‖) +
                lam ^ (-2 : ℝ) * ‖F‖ ^ 2) := by ring
      have h1 := right_head_piece1_le_four ha hα₄ hc_a ha_low hC_h h_hardy_l2 hC_du
        U hlam hξ h_dv_int h_du_int
      rw [hp_zero, add_zero]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_nn)
    · have hp_eq : P = ξ ^ ((1 - max 0 (α - 4)) / 2) * lam *
          Real.sqrt (‖F‖ * ‖(U : BeamEnergySpace)‖) * ‖(U : BeamEnergySpace)‖ := by
        dsimp [P]; split_ifs; rfl
      have h1 := right_head_piece1 ha hα₅ hc_a ha_low hC_h h_hardy_l2 U hlam hξ h_dv_int
      rw [← hp_eq] at h1
      calc -(∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)).re
          ≤ (2 * ‖beamConstOneL2‖ * Real.sqrt (C_h * c_a⁻¹ * (1 - max 0 (α - 4))⁻¹)) * P := h1
        _ ≤ C_p1 * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP_nn
        _ ≤ C_p1 * (Q + P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQ_nn) (by positivity)
  have h_piece2 : -(∫ x in Ioo (0 : ℝ) ξ,
        (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re ≤
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
        (C_a / 2) * ξ ^ α * (‖F‖ * ‖(U : BeamEnergySpace)‖) :=
    right_head_piece2 ha hC_a ha_up U hξ h_dv_int
  obtain ⟨h_piece3, h_piece4⟩ := right_head_piece3_4 (lam := lam) (M := M) (M' := M') U hξ
  have h_re_comb : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 =
      -(∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re +
        (∫ x in (0 : ℝ)..ξ, (gL2 : BeamL2) x * star (u.toFun x)).re -
        (∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)).re -
        (M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0) -
         M ξ * star (u.derivFun ξ) + M 0 * star (u.derivFun 0)).re := by
    have h1 := congr_arg Complex.re h_M_u2
    rw [h_M_split, h_pde_int, Complex.add_re, Complex.sub_re, Complex.sub_re] at h1
    rw [eq_sub_of_add_eq h1]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have h_half : (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) ≤
      (C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ + 2 * ‖beamConstOneL2‖ ^ 2) *
        ((1 + ξ ^ α) * Q + P + B) := by
    have hfu : ‖F‖ * ‖(U : BeamEnergySpace)‖ ≤ Q := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : (C_a / 2) * ξ ^ α * (‖F‖ * ‖(U : BeamEnergySpace)‖) ≤ (C_a / 2) * ξ ^ α * Q :=
      mul_le_mul_of_nonneg_left hfu (mul_nonneg (div_nonneg hC_a.le zero_le_two) hξα_nn)
    have h4 : 2 * ‖beamConstOneL2‖ ^ 2 * (‖F‖ * ‖(U : BeamEnergySpace)‖) ≤
        2 * ‖beamConstOneL2‖ ^ 2 * Q :=
      mul_le_mul_of_nonneg_left hfu (by positivity)
    have h_sum4 : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) +
          (C_p1 * (Q + P) + (C_a / 2) * ξ ^ α * Q +
            2 * ‖beamConstOneL2‖ * B + 2 * ‖beamConstOneL2‖ ^ 2 * Q) := by
      have htot := add_le_add
        (add_le_add
          (add_le_add
            (h_piece2.trans
              (add_le_add_right h2 ((1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2))))
            (h_piece4.trans h4))
          h_piece1)
        h_piece3
      have hlhs :
          -(∫ x in Ioo (0 : ℝ) ξ, (a x : ℂ) * (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)).re +
          (∫ x in (0 : ℝ)..ξ, (gL2 : BeamL2) x * star (u.toFun x)).re +
          -(∫ x in (0 : ℝ)..ξ, (((lam : ℂ) * I) * vH.toFun x) * star (u.toFun x)).re +
          -(M' ξ * star (u.toFun ξ) - M' 0 * star (u.toFun 0) -
            M ξ * star (u.derivFun ξ) + M 0 * star (u.derivFun 0)).re =
          ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 := by
        rw [h_re_comb]; ring
      rw [hlhs] at htot
      exact htot.trans_eq (by ring)
    have h_step : (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) ≤
        C_p1 * (Q + P) + (C_a / 2) * ξ ^ α * Q +
          2 * ‖beamConstOneL2‖ * B + 2 * ‖beamConstOneL2‖ ^ 2 * Q := by
      have hsub := sub_le_iff_le_add'.mpr h_sum4
      have hhalf_eq : (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) -
          (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) =
          (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2) := by ring
      rwa [hhalf_eq] at hsub
    have h_dom : C_p1 * (Q + P) + (C_a / 2) * ξ ^ α * Q +
          2 * ‖beamConstOneL2‖ * B + 2 * ‖beamConstOneL2‖ ^ 2 * Q ≤
        (C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ + 2 * ‖beamConstOneL2‖ ^ 2) *
          ((1 + ξ ^ α) * Q + P + B) := by
      have hn1 : 0 ≤ C_p1 * (ξ ^ α * Q + B) := by positivity
      have hn2 : 0 ≤ (C_a / 2) * (Q + P + B) := by positivity
      have hn3 : 0 ≤ (2 * ‖beamConstOneL2‖ ^ 2) * (ξ ^ α * Q + P + B) := by positivity
      have hn4 : 0 ≤ (2 * ‖beamConstOneL2‖) * ((1 + ξ ^ α) * Q + P) := by positivity
      have hexp : (C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ +
          2 * ‖beamConstOneL2‖ ^ 2) * ((1 + ξ ^ α) * Q + P + B) =
        (C_p1 * (Q + P) + (C_a / 2) * ξ ^ α * Q +
          2 * ‖beamConstOneL2‖ * B + 2 * ‖beamConstOneL2‖ ^ 2 * Q) +
        (C_p1 * (ξ ^ α * Q + B) + (C_a / 2) * (Q + P + B) +
          (2 * ‖beamConstOneL2‖ ^ 2) * (ξ ^ α * Q + P + B) +
          (2 * ‖beamConstOneL2‖) * ((1 + ξ ^ α) * Q + P)) := by ring
      rw [hexp]
      exact le_add_of_nonneg_right (by positivity)
    exact h_step.trans h_dom
  have h_pos_rhs : 0 ≤ (1 + ξ ^ α) * Q + P + B := by positivity
  calc ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2
      = 2 * ((1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2)) := by ring
    _ ≤ 2 * ((C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ + 2 * ‖beamConstOneL2‖ ^ 2) *
          ((1 + ξ ^ α) * Q + P + B)) :=
        mul_le_mul_of_nonneg_left h_half zero_le_two
    _ ≤ C_tot * ((1 + ξ ^ α) * Q + P + B) := by
        dsimp only [C_tot]
        have hexp : (2 * (C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ +
            2 * ‖beamConstOneL2‖ ^ 2) + 1) * ((1 + ξ ^ α) * Q + P + B) =
          2 * ((C_p1 + C_a / 2 + 2 * ‖beamConstOneL2‖ + 2 * ‖beamConstOneL2‖ ^ 2) *
            ((1 + ξ ^ α) * Q + P + B)) + ((1 + ξ ^ α) * Q + P + B) := by ring
        rw [hexp]
        exact le_add_of_nonneg_right h_pos_rhs

/-- High-frequency combination of `right_u_secondDeriv_head_sq_le` with the `lam^γ` scaling. -/
theorem highFreq_head_u_bound {a : ℝ → ℝ} {α κ γ δ : ℝ}
    (ha : DampingAssumption a α κ) (hγ_pos : 0 < γ)
    (h_gt4_exp : 4 < α → 1 - (1 - max 0 (α - 4)) / 2 * δ - γ / 2 ≤ 0) :
    ∃ C_head > 0, ∀ {lam ξ : ℝ}, 1 ≤ lam → 0 < ξ → ξ < 1 → ξ ≤ lam ^ (-δ) →
      ∀ (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ},
        (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
          ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
        IsBeamH2Pair M M' →
        (M =ᵐ[beamMeasure] fun x : ℝ ↦
          ((WithLp.ofLp (U : BeamEnergySpace)).1 : BeamL2) x +
            (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
        ∫ x in Ioo (0 : ℝ) ξ,
            ‖(((WithLp.ofLp (U : BeamEnergySpace)).1 : BeamL2) x)‖ ^ 2 ≤
          C_head *
            (2 * (‖(U : BeamEnergySpace)‖ *
                (lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
              (lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) ^ 2) +
             ‖(U : BeamEnergySpace)‖ *
               Real.sqrt (‖(U : BeamEnergySpace)‖ *
                 (lam ^ γ * ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖)) +
             (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * ‖(U : BeamEnergySpace)‖) := by
  have hα₀ : 0 < α := ha.1
  have hα₅ : α < 5 := ha.2.1
  obtain ⟨C_head, hC_head, h_head⟩ := right_u_secondDeriv_head_sq_le ha hα₅
  refine ⟨C_head, hC_head, fun {lam ξ} hlam1 hξ_pos hξ_lt1 hξ_upper U {vH M M'} hv hp hM_ae ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := lam ^ γ * ‖F‖
  have hE_nn : 0 ≤ E := norm_nonneg _
  have hF_nn : 0 ≤ ‖F‖ := norm_nonneg _
  have hlamγ_ge1 : 1 ≤ lam ^ γ := Real.one_le_rpow hlam1 hγ_pos.le
  have hF_le_R : ‖F‖ ≤ R := by
    calc ‖F‖ = 1 * ‖F‖ := (one_mul _).symm
      _ ≤ lam ^ γ * ‖F‖ := mul_le_mul_of_nonneg_right hlamγ_ge1 hF_nn
  have hFE_le_ER : ‖F‖ * E ≤ E * R := by
    calc ‖F‖ * E = E * ‖F‖ := mul_comm _ _
      _ ≤ E * R := mul_le_mul_of_nonneg_left hF_le_R hE_nn
  have hF2_le_R2 : ‖F‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hF_nn hF_le_R 2
  have h1 := h_head U hlam_pos ⟨hξ_pos, hξ_lt1⟩ hv hp hM_ae
  have hξα_le1 : ξ ^ α ≤ 1 := Real.rpow_le_one hξ_pos.le hξ_lt1.le hα₀.le
  have hq_le : (1 + ξ ^ α) * (‖F‖ * E + ‖F‖ ^ 2) ≤ 2 * (E * R + R ^ 2) :=
    mul_le_mul (by linarith) (add_le_add hFE_le_ER hF2_le_R2) (by positivity) zero_le_two
  have hp_le : (if α ≤ 4 then (0 : ℝ) else
      ξ ^ ((1 - max 0 (α - 4)) / 2) * lam * Real.sqrt (‖F‖ * E) * E) ≤ E * Real.sqrt (E * R) := by
    split_ifs with hα₄
    · positivity
    · push Not at hα₄
      set β₄ : ℝ := max 0 (α - 4)
      have h1β₄ : 0 < 1 - β₄ := by
        have : β₄ < 1 := max_lt zero_lt_one (by linarith)
        linarith
      have hξ_pow : ξ ^ ((1 - β₄) / 2) ≤ lam ^ (-(1 - β₄) / 2 * δ) := by
        calc ξ ^ ((1 - β₄) / 2)
            ≤ (lam ^ (-δ)) ^ ((1 - β₄) / 2) :=
              Real.rpow_le_rpow hξ_pos.le hξ_upper (by positivity)
          _ = lam ^ (-(1 - β₄) / 2 * δ) := by
              rw [← Real.rpow_mul hlam_pos.le]; congr 1; ring
      have hsqrt_fe : Real.sqrt (‖F‖ * E) = lam ^ (-(γ / 2)) * Real.sqrt (E * R) := by
        have hfe_eq : ‖F‖ * E = (lam ^ (-(γ / 2))) ^ 2 * (E * R) := by
          rw [← Real.rpow_natCast (lam ^ (-(γ / 2))) 2, ← Real.rpow_mul hlam_pos.le]
          have hpow0 : lam ^ (-(γ / 2) * 2) * lam ^ γ = 1 := by
            rw [← Real.rpow_add hlam_pos, show -(γ / 2) * 2 + γ = 0 by ring, Real.rpow_zero]
          calc ‖F‖ * E = 1 * (E * ‖F‖) := by ring
            _ = (lam ^ (-(γ / 2) * 2) * lam ^ γ) * (E * ‖F‖) := by rw [hpow0]
            _ = lam ^ (-(γ / 2) * 2) * (E * R) := by dsimp only [R]; ring
        rw [hfe_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hlam_pos.le _)]
      have hlam_comb : ξ ^ ((1 - β₄) / 2) * lam * Real.sqrt (‖F‖ * E) ≤
          Real.sqrt (E * R) := by
        rw [hsqrt_fe]
        have hpow_le1 : lam ^ (-(1 - β₄) / 2 * δ) * lam * lam ^ (-(γ / 2)) ≤ 1 := by
          have heq : lam ^ (-(1 - β₄) / 2 * δ) * lam * lam ^ (-(γ / 2)) =
              lam ^ (1 - (1 - β₄) / 2 * δ - γ / 2) := by
            calc lam ^ (-(1 - β₄) / 2 * δ) * lam * lam ^ (-(γ / 2))
                = lam ^ (-(1 - β₄) / 2 * δ) * lam ^ (1 : ℝ) * lam ^ (-(γ / 2)) := by
                    rw [Real.rpow_one]
              _ = lam ^ (-(1 - β₄) / 2 * δ + 1 + -(γ / 2)) := by
                    rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]
              _ = lam ^ (1 - (1 - β₄) / 2 * δ - γ / 2) := by congr 1; ring
          rw [heq]
          exact Real.rpow_le_one_of_one_le_of_nonpos hlam1 (h_gt4_exp hα₄)
        calc ξ ^ ((1 - β₄) / 2) * lam * (lam ^ (-(γ / 2)) * Real.sqrt (E * R))
            ≤ lam ^ (-(1 - β₄) / 2 * δ) * lam * (lam ^ (-(γ / 2)) * Real.sqrt (E * R)) := by
              gcongr
          _ = (lam ^ (-(1 - β₄) / 2 * δ) * lam * lam ^ (-(γ / 2))) * Real.sqrt (E * R) := by
              ring
          _ ≤ 1 * Real.sqrt (E * R) :=
              mul_le_mul_of_nonneg_right hpow_le1 (Real.sqrt_nonneg _)
          _ = Real.sqrt (E * R) := one_mul _
      calc ξ ^ ((1 - β₄) / 2) * lam * Real.sqrt (‖F‖ * E) * E
          ≤ Real.sqrt (E * R) * E := mul_le_mul_of_nonneg_right hlam_comb hE_nn
        _ = E * Real.sqrt (E * R) := mul_comm _ _
  have h1_cast : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      C_head * ((1 + ξ ^ α) * (‖F‖ * E + ‖F‖ ^ 2) +
        (if α ≤ 4 then 0 else ξ ^ ((1 - max 0 (α - 4)) / 2) * lam * Real.sqrt (‖F‖ * E) * E) +
        (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E) := h1
  have h_rhs : (1 + ξ ^ α) * (‖F‖ * E + ‖F‖ ^ 2) +
        (if α ≤ 4 then 0 else ξ ^ ((1 - max 0 (α - 4)) / 2) * lam * Real.sqrt (‖F‖ * E) * E) +
        (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
      2 * (E * R + R ^ 2) + E * Real.sqrt (E * R) +
        (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E :=
    add_le_add (add_le_add hq_le hp_le) le_rfl
  exact h1_cast.trans (mul_le_mul_of_nonneg_left h_rhs hC_head.le)

end RightHeadBound

end Papers.arxiv_2111_06431

end
