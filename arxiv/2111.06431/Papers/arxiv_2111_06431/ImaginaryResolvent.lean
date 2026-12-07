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
import Papers.arxiv_2111_06431.FixedFreqInterface
import Papers.arxiv_2111_06431.InterfaceEstimates
import Papers.arxiv_2111_06431.RightHeadBound

/-!
# Fixed-Frequency Imaginary-Axis Resolvent Lower Bound (Section 4)

This module proves the fixed-frequency imaginary-axis resolvent lower bound
`‖U‖_ℋ ≤ K ‖(i ω₀ I - 𝒜) U‖_ℋ` for every `ω₀ > 0` (Section 4) in Fathi Hassine,
*Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».exists_resolvent_lower_bound_fixed_pos`: fixed-frequency resolvent
  lower bound `‖U‖_ℋ ≤ K ‖(i ω₀ I - 𝒜) U‖_ℋ` for every `ω₀ > 0`.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 4, `(4.1)`–`(4.39)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section Helpers

private lemma amgm_energy_le_of_sq_le' {E R K₁ : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R) (hK₁ : 0 < K₁)
    (hsq : E ^ 2 ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R))) :
    E ≤ Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R := by
  have h1 : K₁ * Real.sqrt (E * R) ≤ (1 / 4 : ℝ) * E + K₁ ^ 2 * R := by
    have h_nn : 0 ≤ (Real.sqrt E - 2 * K₁ * Real.sqrt R) ^ 2 := sq_nonneg _
    have h_alg : (Real.sqrt E - 2 * K₁ * Real.sqrt R) ^ 2 =
        Real.sqrt E ^ 2 - 4 * K₁ * (Real.sqrt E * Real.sqrt R) + 4 * K₁ ^ 2 * Real.sqrt R ^ 2 := by
      ring
    rw [Real.sq_sqrt hE, Real.sq_sqrt hR, ← Real.sqrt_mul hE R] at h_alg
    linarith
  have h2 : K₁ * (E * Real.sqrt (E * R)) ≤ (1 / 4 : ℝ) * E ^ 2 + K₁ ^ 2 * (E * R) := by
    calc K₁ * (E * Real.sqrt (E * R))
        = E * (K₁ * Real.sqrt (E * R)) := by ring
      _ ≤ E * ((1 / 4 : ℝ) * E + K₁ ^ 2 * R) := mul_le_mul_of_nonneg_left h1 hE
      _ = (1 / 4 : ℝ) * E ^ 2 + K₁ ^ 2 * (E * R) := by ring
  have h3 : (K₁ + K₁ ^ 2) * (E * R) ≤ (1 / 4 : ℝ) * E ^ 2 + (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by
    have h_nn : 0 ≤ (E - 2 * (K₁ + K₁ ^ 2) * R) ^ 2 := sq_nonneg _
    have h_alg : (E - 2 * (K₁ + K₁ ^ 2) * R) ^ 2 =
        E ^ 2 - 4 * (K₁ + K₁ ^ 2) * (E * R) + 4 * (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by ring
    linarith
  have h4 : E ^ 2 ≤ (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 := by
    have h_exp : K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        K₁ * (E * R) + K₁ * R ^ 2 + K₁ * (E * Real.sqrt (E * R)) := by ring
    have h3_exp : (K₁ + K₁ ^ 2) * (E * R) = K₁ * (E * R) + K₁ ^ 2 * (E * R) := by ring
    have h4_exp : (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 =
        2 * K₁ * R ^ 2 + 2 * K₁ ^ 2 * R ^ 2 + 2 * (K₁ + K₁ ^ 2) ^ 2 * R ^ 2 := by ring
    have hnn_r2 : 0 ≤ 2 * K₁ ^ 2 * R ^ 2 := by positivity
    linarith
  have h5 : (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R ^ 2 =
      (Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2)) * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [h5] at h4
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2))) hR]

private lemma norm_derivFun_zero_sq_le' (u : BeamH2Zero) :
    ‖u.derivFun 0‖ ^ 2 ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 := by
  have hu_int : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖) (Ioo (-1 : ℝ) 0) volume :=
    IntegrableOn.mono_set (((Lp.memLp u.1).integrable one_le_two).norm)
      (Ioo_subset_Ioo_right zero_le_one)
  have hsq_all : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  have hsq_int : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1 : ℝ) 0) volume :=
    hsq_all.mono_set (Ioo_subset_Ioo_right zero_le_one)
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (Ioo (-1 : ℝ) 0) volume :=
    integrableOn_const (by simp)
  have hcs := l2_cauchy_schwarz_Ioo h1_int hsq_int (hu_int.const_mul 1)
  have h1_eq : ∫ _ in Ioo (-1 : ℝ) 0, (1 : ℝ) ^ 2 = 1 := by simp
  simp only [one_mul, h1_eq] at hcs
  have hle : ‖u.derivFun 0‖ ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ := by
    rw [BeamH2Zero.derivFun_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs

private lemma integral_Ioo_neg_one_one_three_parts' {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1) volume) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioo (-1 : ℝ) 1, f x =
      (∫ x in Ioo (-1 : ℝ) 0, f x) + (∫ x in Ioo 0 ξ, f x) + (∫ x in Ioo ξ 1, f x) := by
  have h1_ae : Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0),
      measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
      exact le_antisymm (not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2) (hx.2.1 hx.1.1)
    · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
      rcases hx.1 with h1 | h2
      · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans zero_lt_one))
      · exact False.elim (not_lt_of_ge (hx.2 (by linarith [h2.1])) h2.2)
  have h2_ae : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo 0 ξ ∪ Ioo ξ 1 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton ξ),
      measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
      exact le_antisymm (not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2) (hx.2.1 hx.1.1)
    · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
      rcases hx.1 with h1 | h2
      · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans hξ.2))
      · exact False.elim (not_lt_of_ge (hx.2 (hξ.1.trans h2.1)) h2.2)
  have hd1 : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  have hd2 : Disjoint (Ioo (0 : ℝ) ξ) (Ioo ξ 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  rw [setIntegral_congr_set h1_ae,
    setIntegral_union hd1 measurableSet_Ioo (hf.mono_set (Ioo_subset_Ioo_right zero_le_one))
      (hf.mono_set (Ioo_subset_Ioo_left (by norm_num))),
    setIntegral_congr_set h2_ae,
    setIntegral_union hd2 measurableSet_Ioo
      ((hf.mono_set (Ioo_subset_Ioo_left (by norm_num))).mono_set (Ioo_subset_Ioo_right hξ.2.le))
      ((hf.mono_set (Ioo_subset_Ioo_left (by norm_num))).mono_set (Ioo_subset_Ioo_left hξ.1.le)),
    add_assoc]

end Helpers

/-! ### Section 1: Fixed-frequency resolvent lower bound (Section 4) -/

section FixedFreqBound

/-- **Fixed-frequency imaginary-axis resolvent lower bound**:
under `DampingAssumption a α κ`, for every `ω₀ > 0`, there exists `K > 0` such that
`‖U‖_ℋ ≤ K ‖(i ω₀ I - 𝒜) U‖_ℋ` for all `U ∈ 𝒟(𝒜)`. -/
theorem exists_resolvent_lower_bound_fixed_pos
    {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ K > (0 : ℝ), ∀ U : (beamGenerator a).domain,
      ‖(U : BeamEnergySpace)‖ ≤
        K * ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ := by
  have hα₀ : 0 < α := ha.1
  have hα₅ : α < 5 := ha.2.1
  have ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x := ha.2.2.2.1
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  obtain ⟨M_a, _, ha_bdd⟩ := ha.exists_upper_bound
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C_left, hC_left, h_left⟩ := left_energy_le_interface_terms (a := a)
  obtain ⟨C_head, hC_head, h_head⟩ := right_u_secondDeriv_head_sq_le ha hα₅
  obtain ⟨r, C_pt_loc, C_v_int, hr_pos, hr_lt1, hω_r_sq, hC_pt_nn, hC_v_nn, h_pt_int⟩ :=
    fixedFreq_interior_point_and_integral_bounds ha hω₀
  have hr_half_pos : 0 < r / 2 := half_pos hr_pos
  set K_a : ℝ := max 1 M_a
  have h1_le_Ka : 1 ≤ K_a := le_max_left 1 M_a
  set C_z_loc : ℝ := 3 * C_pt_loc + 2 * ω₀ * C_v_int + (ω₀ + 1) * ‖beamConstOneL2‖
  set C_m0_loc : ℝ := 2 * C_pt_loc + ω₀ * C_v_int + ‖beamConstOneL2‖
  set C_tr : ℝ := max (2 * C_z_loc) C_m0_loc
  have hCtr_nn : 0 ≤ C_tr := by
    have : 0 ≤ C_m0_loc := by dsimp only [C_m0_loc]; positivity
    exact this.trans (le_max_right _ _)
  set C_iface : ℝ := (max 2 C_tr) ^ 2
  have hCiface_nn : 0 ≤ C_iface := sq_nonneg _
  set C_tail : ℝ := ((r / 2) ^ α)⁻¹ * c_a⁻¹ * (2 * K_a / ω₀ ^ 2)
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  set K₁ : ℝ :=
    2 * (C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail) + ω₀⁻¹ + 1
  have hK₁_pos : 0 < K₁ := by
    have : 0 < C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail := by
      positivity
    dsimp only [K₁]; linarith only [this, inv_pos.mpr hω₀]
  set C_tot : ℝ := Real.sqrt (2 * (K₁ + K₁ ^ 2 + (K₁ + K₁ ^ 2) ^ 2))
  refine ⟨C_tot, Real.sqrt_pos.mpr (by positivity), fun U ↦ ?_⟩
  obtain ⟨vH, M, M', hv, hp, hM_ae⟩ := mem_beamGenerator_domain_iff.mp U.2
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := ‖F‖
  set S_er : ℝ := Real.sqrt (E * R) + R
  set B₁ : ℝ := Real.sqrt (R * E + R ^ 2)
  have hE_nn : 0 ≤ E := norm_nonneg _
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hSer_nn : 0 ≤ S_er := by dsimp only [S_er]; positivity
  have hSer_sq : S_er ^ 2 ≤ 2 * (E * R + R ^ 2) := by
    dsimp only [S_er]
    have h_alg : (Real.sqrt (E * R) + R) ^ 2 + (Real.sqrt (E * R) - R) ^ 2 =
        2 * (Real.sqrt (E * R) ^ 2 + R ^ 2) := by ring
    rw [Real.sq_sqrt (mul_nonneg hE_nn hR_nn)] at h_alg
    linarith only [h_alg, sq_nonneg (Real.sqrt (E * R) - R)]
  have h_dv_int := damping_v_secondDeriv_sq_le ha_nn ha_cont U ω₀ hv
  have h_du_int := damping_u_secondDeriv_sq_le ha_nn ha_cont ha_bdd U hω₀ hv
  have h_du_le_B₁ : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      (2 * K_a / ω₀ ^ 2) * B₁ ^ 2 := by
    have hMa_le_Ka : max M_a 0 ≤ K_a := max_le (le_max_right 1 M_a) (zero_le_one.trans h1_le_Ka)
    have h1 : ω₀ ^ 2 * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (2 * K_a) * B₁ ^ 2 := by
      dsimp only [B₁]; rw [Real.sq_sqrt (by positivity)]
      have ht1 : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ K_a * (R * E) :=
        h_dv_int.trans (le_mul_of_one_le_left (by positivity) h1_le_Ka)
      have ht2 : max M_a 0 * R ^ 2 ≤ K_a * R ^ 2 :=
        mul_le_mul_of_nonneg_right hMa_le_Ka (sq_nonneg R)
      have halg : 2 * (K_a * (R * E)) + 2 * (K_a * R ^ 2) = (2 * K_a) * (R * E + R ^ 2) := by ring
      linarith only [h_du_int, ht1, ht2, halg]
    have hω2_pos : 0 < ω₀ ^ 2 := sq_pos_of_pos hω₀
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hω2_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hω2_pos.ne', one_mul] at hmul
    calc ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2
        ≤ (ω₀ ^ 2)⁻¹ * ((2 * K_a) * B₁ ^ 2) := hmul
      _ = (2 * K_a / ω₀ ^ 2) * B₁ ^ 2 := by ring
  obtain ⟨ξ, hξ_mem, hBξ_le, hv_int_0ξ⟩ := h_pt_int U hv hp hM_ae
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hr_half_pos hξ_mem.1
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt hξ_mem.2 hr_lt1
  have hω_ξ_sq : ω₀ * ξ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hξ_pos.le hξ_mem.2 2) hω₀.le).trans hω_r_sq
  obtain ⟨hv0_le, hM'0_le, hM0_le⟩ := fixedFreq_interface_traces_le ha_cont U hv hp hM_ae
    hω₀ hξ_pos hξ_lt1 hω_ξ_sq hC_pt_nn hC_v_nn rfl rfl hBξ_le hv_int_0ξ
  have hCtr_sq : C_tr ^ 2 ≤ C_iface :=
    pow_le_pow_left₀ hCtr_nn (le_max_right 2 C_tr) 2
  have h_left_u : ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2) := by
    have h1 := h_left hω₀ U hv hp hM_ae
    have h_v_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 :=
      mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    have hud0_sq : ‖u.derivFun 0‖ ^ 2 ≤ ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 :=
      norm_derivFun_zero_sq_le' u
    have h_cross_u : 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ ≤
        8 * C_iface * (E * R + R ^ 2) + ∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2 := by
      have hprod : 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ ≤ (4 * C_tr * S_er) * ‖u.derivFun 0‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hM'0_le, hM0_le]) (norm_nonneg _)
      have h_alg : (4 * C_tr * S_er) * ‖u.derivFun 0‖ + (2 * C_tr * S_er - ‖u.derivFun 0‖) ^ 2 =
          4 * C_tr ^ 2 * S_er ^ 2 + ‖u.derivFun 0‖ ^ 2 := by ring
      have h_s : 4 * C_tr ^ 2 * S_er ^ 2 ≤ 8 * C_iface * (E * R + R ^ 2) := by
        calc 4 * C_tr ^ 2 * S_er ^ 2
            ≤ 4 * C_iface * (2 * (E * R + R ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hCtr_sq zero_le_four) hSer_sq (sq_nonneg _)
                (by positivity)
          _ = 8 * C_iface * (E * R + R ^ 2) := by ring
      linarith only [hprod, h_alg, h_s, hud0_sq, sq_nonneg (2 * C_tr * S_er - ‖u.derivFun 0‖)]
    have h_v0_m0 : 2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 ≤ 6 * C_iface * (E * R + R ^ 2) := by
      have hv0_sq : ‖vH.toFun 0‖ ^ 2 ≤ (C_tr * S_er) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv0_le 2
      have hM0_sq : ‖M 0‖ ^ 2 ≤ (C_tr * S_er) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM0_le 2
      have h1' : 3 * (C_tr * S_er) ^ 2 ≤ 6 * C_iface * (E * R + R ^ 2) := by
        calc 3 * (C_tr * S_er) ^ 2
            = 3 * C_tr ^ 2 * S_er ^ 2 := by ring
          _ ≤ 3 * C_iface * (2 * (E * R + R ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hCtr_sq (by norm_num)) hSer_sq (sq_nonneg _)
                (by positivity)
          _ = 6 * C_iface * (E * R + R ^ 2) := by ring
      linarith only [hv0_sq, hM0_sq, h1']
    have h_f_term : C_left * (R * E + R ^ 2) ≤ C_left * (E * R + R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [show R * E = E * R by ring]) hC_left.le
    change 3 * (∫ x in Ioo (-1 : ℝ) 0, ‖(u.1 : BeamL2) x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-1 : ℝ) 0, ‖vH.toFun x‖ ^ 2 ≤
      2 * ‖vH.toFun 0‖ ^ 2 + ‖M 0‖ ^ 2 + 2 * (‖M' 0‖ + ‖M 0‖) * ‖u.derivFun 0‖ +
        C_left * (R * E + R ^ 2) at h1
    linarith only [h1, h_v_nn, h_cross_u, h_v0_m0, h_f_term]
  have h_head_u : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      2 * C_head * (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    have h1 := h_head U hω₀ ⟨hξ_pos, hξ_lt1⟩ hv hp hM_ae
    have hξα_le1 : ξ ^ α ≤ 1 := Real.rpow_le_one hξ_pos.le hξ_lt1.le hα₀.le
    have hq_le : (1 + ξ ^ α) * (R * E + R ^ 2) ≤ 2 * (E * R + R ^ 2) := by
      have hrew : R * E + R ^ 2 = E * R + R ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith only [hξα_le1]) (by positivity)
    have hp_le : (if α ≤ 4 then (0 : ℝ) else
        ξ ^ ((1 - max 0 (α - 4)) / 2) * ω₀ * Real.sqrt (R * E) * E) ≤
        ω₀ * (E * Real.sqrt (E * R)) := by
      split_ifs with hα₄
      · positivity
      · have hexp_nn : 0 ≤ (1 - max 0 (α - 4)) / 2 := by
          have : max 0 (α - 4) ≤ 1 := max_le zero_le_one (by linarith only [hα₅])
          linarith only [this]
        have hξ_pow : ξ ^ ((1 - max 0 (α - 4)) / 2) ≤ 1 :=
          Real.rpow_le_one hξ_pos.le hξ_lt1.le hexp_nn
        have hrew : Real.sqrt (R * E) = Real.sqrt (E * R) := by rw [mul_comm]
        rw [hrew]
        calc ξ ^ ((1 - max 0 (α - 4)) / 2) * ω₀ * Real.sqrt (E * R) * E
            ≤ 1 * ω₀ * Real.sqrt (E * R) * E := by gcongr
          _ = ω₀ * (E * Real.sqrt (E * R)) := by ring
    have hb_le : (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
        2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      set B_ξ : ℝ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
      have hCpt_le_Ctr : C_pt_loc ≤ C_tr := by
        have h1_z : C_pt_loc ≤ 2 * C_z_loc := by
          have hrest : 0 ≤ 5 * C_pt_loc + 4 * ω₀ * C_v_int + 2 * (ω₀ + 1) * ‖beamConstOneL2‖ := by
            positivity
          dsimp only [C_z_loc]; linarith only [hrest]
        exact h1_z.trans (le_max_left _ _)
      have hMξ : ‖M ξ‖ ≤ C_tr * S_er :=
        ((by dsimp only [B_ξ]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
          norm_nonneg (M' ξ)] : ‖M ξ‖ ≤ B_ξ).trans hBξ_le).trans
          (mul_le_mul_of_nonneg_right hCpt_le_Ctr hSer_nn)
      have hM'ξ : ‖M' ξ‖ ≤ C_tr * S_er :=
        ((by dsimp only [B_ξ]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
          norm_nonneg (M ξ)] : ‖M' ξ‖ ≤ B_ξ).trans hBξ_le).trans
          (mul_le_mul_of_nonneg_right hCpt_le_Ctr hSer_nn)
      have h1' : (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
          4 * C_tr * (E * Real.sqrt (E * R) + E * R) := by
        calc (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E
            ≤ (4 * C_tr * S_er) * E :=
              mul_le_mul_of_nonneg_right (by linarith only [hM'ξ, hM'0_le, hMξ, hM0_le]) hE_nn
          _ = 4 * C_tr * (E * Real.sqrt (E * R) + E * R) := by dsimp only [S_er]; ring
      have h_lin : 2 * C_tr ≤ C_iface := by
        dsimp only [C_iface]
        calc 2 * C_tr ≤ max 2 C_tr * max 2 C_tr :=
              mul_le_mul (le_max_left 2 C_tr) (le_max_right 2 C_tr) hCtr_nn (by positivity)
          _ = (max 2 C_tr) ^ 2 := (sq _).symm
      have h2' : 4 * C_tr * (E * Real.sqrt (E * R) + E * R) ≤
          2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
        have hnn1 : 0 ≤ E * Real.sqrt (E * R) + E * R :=
          add_nonneg (mul_nonneg hE_nn (Real.sqrt_nonneg _)) (mul_nonneg hE_nn hR_nn)
        have hnn2 : 0 ≤ 2 * C_iface * R ^ 2 := by positivity
        have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_lin zero_le_two) hnn1
        linarith only [h3', hnn2, show 2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
          2 * (2 * C_iface) * (E * Real.sqrt (E * R) + E * R) / 2 + 2 * C_iface * R ^ 2 by ring]
      exact h1'.trans h2'
    have h_rhs : (1 + ξ ^ α) * (R * E + R ^ 2) +
          (if α ≤ 4 then 0 else ξ ^ ((1 - max 0 (α - 4)) / 2) * ω₀ * Real.sqrt (R * E) * E) +
          (‖M' ξ‖ + ‖M' 0‖ + ‖M ξ‖ + ‖M 0‖) * E ≤
        (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have hnn1 : 0 ≤ ω₀ * (E * R) + ω₀ * R ^ 2 + 2 * (E * Real.sqrt (E * R)) :=
        add_nonneg
          (add_nonneg (mul_nonneg hω₀.le (mul_nonneg hE_nn hR_nn))
            (mul_nonneg hω₀.le (sq_nonneg R)))
          (mul_nonneg zero_le_two (mul_nonneg hE_nn (Real.sqrt_nonneg _)))
      linarith only [hq_le, hp_le, hb_le, hnn1,
        show (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
          2 * (E * R + R ^ 2) + ω₀ * (E * Real.sqrt (E * R)) +
            2 * C_iface * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
            (ω₀ * (E * R) + ω₀ * R ^ 2 + 2 * (E * Real.sqrt (E * R))) by ring]
    have hstep1 : ∫ x in Ioo (0 : ℝ) ξ, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        C_head * ((2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R))) :=
      h1.trans (mul_le_mul_of_nonneg_left h_rhs hC_head.le)
    have hnonneg : 0 ≤ C_head * (2 + ω₀ + 2 * C_iface) *
        (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by positivity
    linarith only [hstep1, hnonneg,
      show 2 * C_head * (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        C_head * ((2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R))) +
          C_head * (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) by ring]
  have h_tail_u : ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤ C_tail * (E * R + R ^ 2) := by
    have htail := right_u_secondDeriv_tail_sq_le hα₀ hc_a ha_nn ha_cont ha_bdd ha_low
      ⟨hξ_pos, hξ_lt1⟩ U
    have h_int_nn : 0 ≤ ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hr_le : c_a * (r / 2) ^ α ≤ c_a * ξ ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_half_pos.le hξ_mem.1 hα₀.le) hc_a.le
    have hscale_pos : 0 < c_a * (r / 2) ^ α := by positivity
    have h1 : (c_a * (r / 2) ^ α) * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (2 * K_a / ω₀ ^ 2) * (E * R + R ^ 2) := by
      calc (c_a * (r / 2) ^ α) * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2
          ≤ c_a * ξ ^ α * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hr_le h_int_nn
        _ ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := htail
        _ ≤ (2 * K_a / ω₀ ^ 2) * B₁ ^ 2 := h_du_le_B₁
        _ = (2 * K_a / ω₀ ^ 2) * (E * R + R ^ 2) := by
            dsimp only [B₁]; rw [Real.sq_sqrt (by positivity)]; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hscale_pos.le)
    have hcancel : (c_a * (r / 2) ^ α)⁻¹ *
        ((c_a * (r / 2) ^ α) * ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2) =
        ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hscale_pos.ne', one_mul]
    rw [hcancel] at hmul
    calc ∫ x in Ioo ξ 1, ‖(u.1 : BeamL2) x‖ ^ 2
        ≤ (c_a * (r / 2) ^ α)⁻¹ * ((2 * K_a / ω₀ ^ 2) * (E * R + R ^ 2)) := hmul
      _ = C_tail * (E * R + R ^ 2) := by dsimp only [C_tail]; rw [mul_inv]; ring
  have hu_sq_tot : ‖u‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail) *
        (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    have hu_sq_int : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
    change ‖(u.1 : BeamL2)‖ ^ 2 ≤
      (C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail) *
        (E * R + R ^ 2 + E * Real.sqrt (E * R))
    rw [beamL2_norm_sq u.1,
      integral_Ioo_neg_one_one_three_parts' hu_sq_int ⟨hξ_pos, hξ_lt1⟩]
    have hnn_er : 0 ≤ E * Real.sqrt (E * R) := by positivity
    have h1' : (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2) ≤
        (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn_er) (by positivity)
    have h3' : C_tail * (E * R + R ^ 2) ≤ C_tail * (E * R + R ^ 2 + E * Real.sqrt (E * R)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn_er) (by positivity)
    linarith only [h1', h3', h_left_u, h_head_u, h_tail_u,
      show (C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail) *
          (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
        (C_left / 2 + 7 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
          2 * C_head * (2 + ω₀ + 2 * C_iface) * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
          C_tail * (E * R + R ^ 2 + E * Real.sqrt (E * R)) by ring]
  have hv_sub_u : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + ω₀⁻¹ * (E * R) := by
    have h_eq : ω₀ * |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ R * E :=
      norm_sq_v_sub_norm_sq_u_le ha_nn ha_cont ha_bdd U hω₀
    have habs : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ |‖v‖ ^ 2 - ‖u‖ ^ 2| := le_abs_self _
    have h1' : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ ω₀⁻¹ * (E * R) := by
      have hmul := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left habs hω₀.le).trans h_eq) (inv_nonneg.mpr hω₀.le)
      rw [← mul_assoc, inv_mul_cancel₀ hω₀.ne', one_mul] at hmul
      exact hmul.trans_eq (by ring)
    linarith only [h1']
  have hE_sq : E ^ 2 ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
    have hprod : E ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (U : BeamEnergySpace)
    have h_er_le : E * R ≤ E * R + R ^ 2 + E * Real.sqrt (E * R) := by
      have hpos_rem : 0 ≤ R ^ 2 + E * Real.sqrt (E * R) := by positivity
      linarith only [hpos_rem]
    have h_2u : 2 * ‖u‖ ^ 2 + ω₀⁻¹ * (E * R) ≤ K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
      have h_er_w : ω₀⁻¹ * (E * R) ≤ ω₀⁻¹ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) :=
        mul_le_mul_of_nonneg_left h_er_le (by positivity)
      have h_one_w : 0 ≤ 1 * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by positivity
      have h2u_le := mul_le_mul_of_nonneg_left hu_sq_tot zero_le_two
      have hK1_exp : K₁ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) =
          2 * ((C_left / 2 + 7 * C_iface + 2 * C_head * (2 + ω₀ + 2 * C_iface) + C_tail) *
            (E * R + R ^ 2 + E * Real.sqrt (E * R))) +
          ω₀⁻¹ * (E * R + R ^ 2 + E * Real.sqrt (E * R)) +
          1 * (E * R + R ^ 2 + E * Real.sqrt (E * R)) := by
        dsimp only [K₁]; ring
      linarith only [h2u_le, h_er_w, h_one_w, hK1_exp]
    linarith only [hprod, h_2u, hv_sub_u]
  exact amgm_energy_le_of_sq_le' hE_nn hR_nn hK₁_pos hE_sq

end FixedFreqBound

end Papers.arxiv_2111_06431

end
