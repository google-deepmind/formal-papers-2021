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
import Papers.arxiv_2111_06431.HardyInterpolation
import Papers.arxiv_2111_06431.InterfaceEstimates
import Papers.arxiv_2111_06431.RiccatiEquations
import Papers.arxiv_2111_06431.RiccatiKernelBounds

/-!
# Fixed-Frequency Interior Point and Interface Trace Bounds (Section 4)

This module establishes the interior sampling point and interface trace bounds at fixed positive
frequency `ω₀ > 0` (Section 4) used in the imaginary-axis resolvent estimate of Fathi
Hassine, *Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt
damping* (`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main declarations

* `Papers.«arxiv-2111.06431».fixedFreq_interior_point_and_integral_bounds`: existence of an
  interior sampling point `ξ ∈ [r / 2, r]` controlling pointwise traces and the `(0, ξ)` integral
  of `‖v(s)‖` at fixed frequency `ω₀ > 0`.
* `Papers.«arxiv-2111.06431».fixedFreq_interface_traces_le`: interface trace bounds at `x = 0`
  for `‖v(0)‖`, `‖M'(0)‖`, and `‖M(0)‖` via the Volterra Riccati solver at fixed `ω₀ > 0`.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 4, `(4.32)`–`(4.39)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

section FixedFreqInterface

private lemma integral_Ioo_abs_le_const_mul_norm_beamL2' (g : BeamL2) {c d : ℝ}
    (hc : -1 ≤ c) (hd : d ≤ 1) :
    ∫ x in Ioo c d, ‖g x‖ ≤ ‖beamConstOneL2‖ * ‖g‖ := by
  have hg_int : IntegrableOn (fun x : ℝ ↦ ‖g x‖) (Ioo (-1 : ℝ) 1) volume :=
    ((Lp.memLp g).integrable one_le_two).norm
  have hmono : ∫ x in Ioo c d, ‖g x‖ ≤ ∫ x in Ioo (-1 : ℝ) 1, ‖g x‖ :=
    setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo hc hd hx)
  have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖g s‖ : ℝ) : ℂ)) 2 beamMeasure := by
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖g s‖ : ℝ) : ℂ)) beamMeasure :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.memLp g).aestronglyMeasurable.norm
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  let ng : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖g s‖ : ℝ) : ℂ)) hnorm_mem
  have hinner : (⟪ng, beamConstOneL2⟫_ℂ).re = ∫ x in Ioo (-1 : ℝ) 1, ‖g x‖ := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hg_int
    change ∫ s in Ioo (-1 : ℝ) 1, Complex.ofRealCLM ‖g s‖ =
        Complex.ofRealCLM (∫ s in Ioo (-1 : ℝ) 1, ‖g s‖) at hcomm
    simp only [Complex.ofRealCLM_apply] at hcomm
    have heq : ⟪ng, beamConstOneL2⟫_ℂ = ∫ x in Ioo (-1 : ℝ) 1, ((‖g x‖ : ℝ) : ℂ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hnorm_mem,
        MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with x hx1 hx2
      rw [RCLike.inner_apply, hx1]
      have hc1 : (beamConstOneL2 : BeamL2) x = 1 := hx2
      rw [hc1]; simp
    rw [heq, hcomm, Complex.ofReal_re]
  have hng : ‖ng‖ = ‖g‖ := by
    have hsq : ‖ng‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [beamL2_norm_sq, beamL2_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hnorm_mem] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg ng, norm_nonneg g]
  have hcs : ∫ x in Ioo (-1 : ℝ) 1, ‖g x‖ ≤ ‖beamConstOneL2‖ * ‖g‖ := by
    rw [← hinner, ← hng, mul_comm]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm ng beamConstOneL2)
  exact hmono.trans hcs

private lemma exists_h2_extension_subinterval' {c d : ℝ} (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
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
    TauCeti.isInH1Interval_of_integral_eq_sub
      (hp.2.continuousOn.mono (Icc_subset_Icc hc hd))
      (hp.2.memLp_deriv.mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo hc hd)))
      fun _ ht ↦
        hp.2.integral_deriv_eq_sub ⟨hc, hcd.le.trans hd⟩ ⟨hc.trans ht.1.le, ht.2.le.trans hd⟩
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

private lemma exists_point_min_sum4 {c d : ℝ} (hcd : c < d)
    {f₁ f₂ f₃ f₄ : ℝ → ℂ}
    (hc₁ : ContinuousOn f₁ (Icc c d)) (hc₂ : ContinuousOn f₂ (Icc c d))
    (hc₃ : ContinuousOn f₃ (Icc c d)) (hc₄ : ContinuousOn f₄ (Icc c d)) :
    ∃ ξ ∈ Icc c d,
      ‖f₁ ξ‖ + ‖f₂ ξ‖ + ‖f₃ ξ‖ + ‖f₄ ξ‖ ≤
        (d - c) ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (∫ x in Ioo c d, ‖f₁ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo c d, ‖f₂ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo c d, ‖f₃ x‖ ^ 2) +
           Real.sqrt (∫ x in Ioo c d, ‖f₄ x‖ ^ 2)) := by
  let S : ℝ → ℝ := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖ + ‖f₃ x‖ + ‖f₄ x‖
  have hS_cont : ContinuousOn S (Icc c d) :=
    ((hc₁.norm.add hc₂.norm).add hc₃.norm).add hc₄.norm
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd.le) hS_cont
  have h_l1_le_l2 : ∀ g : ℝ → ℂ, ContinuousOn g (Icc c d) →
      ∫ x in Ioo c d, ‖g x‖ ≤ Real.sqrt (d - c) * Real.sqrt (∫ x in Ioo c d, ‖g x‖ ^ 2) := by
    intro g hg
    have hf_sq : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ 2) (Ioo c d) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hg_sq : IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Ioo c d) volume :=
      (hg.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hfg : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) * ‖g x‖) (Ioo c d) volume :=
      (hg.norm.const_mul 1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hcs := l2_cauchy_schwarz_Ioo hf_sq hg_sq hfg
    have h1_int : ∫ _ in Ioo c d, (1 : ℝ) ^ 2 = d - c := by
      simp [max_eq_left (sub_nonneg.mpr hcd.le)]
    have hg_nn : 0 ≤ ∫ x in Ioo c d, ‖g x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hsq : (∫ x in Ioo c d, ‖g x‖) ^ 2 ≤
        (Real.sqrt (d - c) * Real.sqrt (∫ x in Ioo c d, ‖g x‖ ^ 2)) ^ 2 := by
      calc (∫ x in Ioo c d, ‖g x‖) ^ 2
          = (∫ x in Ioo c d, (1 : ℝ) * ‖g x‖) ^ 2 := by simp only [one_mul]
        _ ≤ (∫ _ in Ioo c d, (1 : ℝ) ^ 2) * (∫ x in Ioo c d, ‖g x‖ ^ 2) := hcs
        _ = (d - c) * (∫ x in Ioo c d, ‖g x‖ ^ 2) := by rw [h1_int]
        _ = (Real.sqrt (d - c) * Real.sqrt (∫ x in Ioo c d, ‖g x‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hcd.le), Real.sq_sqrt hg_nn]
    have hg_l1_nn : 0 ≤ ∫ x in Ioo c d, ‖g x‖ :=
      setIntegral_nonneg (μ := volume) measurableSet_Ioo fun _ _ ↦ norm_nonneg _
    nlinarith [hg_l1_nn,
      mul_nonneg (Real.sqrt_nonneg (d - c)) (Real.sqrt_nonneg (∫ x in Ioo c d, ‖g x‖ ^ 2))]
  have hS_int : (d - c) * S ξ ≤
      (∫ x in Ioo c d, ‖f₁ x‖) + (∫ x in Ioo c d, ‖f₂ x‖) +
      (∫ x in Ioo c d, ‖f₃ x‖) + (∫ x in Ioo c d, ‖f₄ x‖) := by
    have hi1 : IntegrableOn (fun x ↦ ‖f₁ x‖) (Ioo c d) volume :=
      hc₁.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x ↦ ‖f₂ x‖) (Ioo c d) volume :=
      hc₂.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun x ↦ ‖f₃ x‖) (Ioo c d) volume :=
      hc₃.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi4 : IntegrableOn (fun x ↦ ‖f₄ x‖) (Ioo c d) volume :=
      hc₄.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hconst : ∫ _ in Ioo c d, S ξ = (d - c) * S ξ := by
      simp [MeasureTheory.integral_const, max_eq_left (sub_nonneg.mpr hcd.le)]
    have hle : ∫ _ in Ioo c d, S ξ ≤ ∫ x in Ioo c d, S x :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
        (((hi1.add hi2).add hi3).add hi4) measurableSet_Ioo
        fun x hx ↦ hξ_min (Ioo_subset_Icc_self hx)
    have heq : ∫ x in Ioo c d, S x =
        (∫ x in Ioo c d, ‖f₁ x‖) + (∫ x in Ioo c d, ‖f₂ x‖) +
        (∫ x in Ioo c d, ‖f₃ x‖) + (∫ x in Ioo c d, ‖f₄ x‖) := by
      dsimp only [S]
      rw [MeasureTheory.integral_add
            (f := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖ + ‖f₃ x‖) (g := fun x ↦ ‖f₄ x‖)
            ((hi1.add hi2).add hi3) hi4,
        MeasureTheory.integral_add
            (f := fun x ↦ ‖f₁ x‖ + ‖f₂ x‖) (g := fun x ↦ ‖f₃ x‖)
            (hi1.add hi2) hi3,
        MeasureTheory.integral_add (f := fun x ↦ ‖f₁ x‖) (g := fun x ↦ ‖f₂ x‖) hi1 hi2]
    linarith
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  have hinv_sqrt : (d - c)⁻¹ * Real.sqrt (d - c) = (d - c) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (d - c)⁻¹ = (d - c) ^ (-1 : ℝ) := (Real.rpow_neg_one (d - c)).symm
    rw [h1, ← Real.rpow_add hdc_pos]
    congr 1; norm_num
  refine ⟨ξ, hξ_mem, ?_⟩
  have h1 := h_l1_le_l2 f₁ hc₁
  have h2 := h_l1_le_l2 f₂ hc₂
  have h3 := h_l1_le_l2 f₃ hc₃
  have h4 := h_l1_le_l2 f₄ hc₄
  have hsum : (d - c) * S ξ ≤ Real.sqrt (d - c) *
      (Real.sqrt (∫ x in Ioo c d, ‖f₁ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo c d, ‖f₂ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo c d, ‖f₃ x‖ ^ 2) +
       Real.sqrt (∫ x in Ioo c d, ‖f₄ x‖ ^ 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hdc_pos.le)
  have hcancel : (d - c)⁻¹ * ((d - c) * S ξ) = S ξ := by
    rw [← mul_assoc, inv_mul_cancel₀ hdc_pos.ne', one_mul]
  rw [hcancel, ← mul_assoc, hinv_sqrt] at hmul
  exact hmul


/-- Existence of an interior sampling point `ξ ∈ [r / 2, r]` controlling `‖v(ξ)‖ + ‖v'(ξ)‖ +
`‖M(ξ)‖ + ‖M'(ξ)‖` and `∫_0^ξ ‖v(s)‖ ds` at fixed positive frequency `ω₀ > 0`. -/
theorem fixedFreq_interior_point_and_integral_bounds
    {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ r C_pt_loc C_v_int : ℝ,
      0 < r ∧ r < 1 ∧ ω₀ * r ^ 2 ≤ 1 / 2 ∧
      0 ≤ C_pt_loc ∧ 0 ≤ C_v_int ∧
      ∀ (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ},
        (vH.toBeamL2 : BeamL2) =ᵐ[beamMeasure] (WithLp.ofLp (U : BeamEnergySpace)).2 →
        IsBeamH2Pair M M' →
        (M =ᵐ[beamMeasure] fun x ↦
          ((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) x +
            (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) →
        ∃ ξ ∈ Icc (r / 2) r,
          ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ ≤
            C_pt_loc * (Real.sqrt (‖(U : BeamEnergySpace)‖ *
              ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
              ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) ∧
          ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ ≤
            C_v_int * (Real.sqrt (‖(U : BeamEnergySpace)‖ *
              ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
              ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) := by
  have hα₀ : 0 < α := ha.1
  have hα₅ : α < 5 := ha.2.1
  have ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x := ha.2.2.2.1
  have ha_cont : ContinuousOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.2.2.1
  obtain ⟨M_a, _, ha_bdd⟩ := ha.exists_upper_bound
  obtain ⟨c_a, hc_a, ha_low⟩ := ha.exists_rpow_lower_bound
  obtain ⟨C_a, hC_a, ha_up⟩ := ha.exists_rpow_upper_bound
  obtain ⟨C_h, hC_h, h_hardy⟩ := l2_norm_le_rpow_secondDeriv_of_beamH2Zero ⟨hα₀, hα₅⟩
  obtain ⟨K_interp, hK_interp, h_interp⟩ := h2_interval_deriv_norm_le
  have hβ₀_exp : IsFirstDerivHardyExponent α (max 0 (α - 2)) :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 2)),
      fun _ ↦ le_max_right 0 (α - 2),
      fun h ↦ by rw [h]; norm_num,
      fun _ _ ↦ lt_of_lt_of_le (by norm_num) (le_max_left 0 (α - 2))⟩
  obtain ⟨C_vd₀, hC_vd₀, hvd_hardy⟩ :=
    hardy_derivFun_bound_of_isFirstDerivHardyExponent ha hβ₀_exp
  set r : ℝ := min (1 / 2) (1 / Real.sqrt (2 * ω₀ + 2))
  have hr_pos : 0 < r :=
    lt_min (by norm_num) (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_lt1 : r < 1 := hr_le_half.trans_lt (by norm_num)
  have hr_half_pos : 0 < r / 2 := half_pos hr_pos
  have hr_half_lt : r / 2 < r := half_lt_self hr_pos
  have hω_r_sq : ω₀ * r ^ 2 ≤ 1 / 2 := by
    have h1 : r ≤ 1 / Real.sqrt (2 * ω₀ + 2) := min_le_right _ _
    have h2 : r ^ 2 ≤ (1 / Real.sqrt (2 * ω₀ + 2)) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le h1 2
    rw [one_div_pow, Real.sq_sqrt (by linarith)] at h2
    calc ω₀ * r ^ 2 ≤ ω₀ * (1 / (2 * ω₀ + 2)) := mul_le_mul_of_nonneg_left h2 hω₀.le
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) zero_lt_two]
          linarith
  set K_a : ℝ := max 1 M_a
  have h1_le_Ka : 1 ≤ K_a := le_max_left 1 M_a
  have hMa_le_Ka : max M_a 0 ≤ K_a := max_le (le_max_right 1 M_a) (zero_le_one.trans h1_le_Ka)
  set β₄ : ℝ := max 0 (α - 4)
  have hβ₄_nn : 0 ≤ β₄ := le_max_left 0 (α - 4)
  have h1β₄ : 0 < 1 - β₄ := by
    have : β₄ < 1 := max_lt zero_lt_one (by linarith)
    linarith
  set C_v_loc : ℝ := Real.sqrt ((r / 2) ^ (-β₄) * C_h * c_a⁻¹)
  set C_vd_loc : ℝ := Real.sqrt (C_vd₀ * r ^ (-max 0 (α - 2)))
  set C_M_loc : ℝ := Real.sqrt (2 * (c_a * (r / 2) ^ α)⁻¹ * (2 * K_a / ω₀ ^ 2) + 2 * (C_a * r ^ α))
  set C_M'_loc : ℝ :=
    K_interp * ((r / 2) * Real.sqrt (2 + 2 * ω₀ ^ 2 * C_v_loc ^ 2) + (r / 2)⁻¹ * C_M_loc)
  set C_pt_loc : ℝ := (r / 2) ^ (-(1 / 2 : ℝ)) * (C_v_loc + C_vd_loc + C_M_loc + C_M'_loc)
  set C_v_int : ℝ := Real.sqrt ((1 - β₄)⁻¹ * (C_h * c_a⁻¹))
  refine ⟨r, C_pt_loc, C_v_int, hr_pos, hr_lt1, hω_r_sq, by positivity, by positivity, ?_⟩
  intro U vH M M' hv hp hM_ae
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := ‖F‖
  set S_er : ℝ := Real.sqrt (E * R) + R
  set B₁ : ℝ := Real.sqrt (R * E + R ^ 2)
  have hE_nn : 0 ≤ E := norm_nonneg _
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hSer_nn : 0 ≤ S_er := by dsimp only [S_er]; positivity
  have hB₁_nn : 0 ≤ B₁ := Real.sqrt_nonneg _
  have hR_le_Ser : R ≤ S_er := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hB₁_le_Ser : B₁ ≤ S_er := by
    have hsq : B₁ ^ 2 ≤ S_er ^ 2 := by
      dsimp only [B₁, S_er]
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (mul_nonneg hE_nn hR_nn)]
      have hnn : 0 ≤ 2 * Real.sqrt (E * R) * R := by positivity
      linarith [show R * E = E * R by ring]
    nlinarith
  have h_dv_int := damping_v_secondDeriv_sq_le ha_nn ha_cont U ω₀ hv
  have h_du_int := damping_u_secondDeriv_sq_le ha_nn ha_cont ha_bdd U hω₀ hv
  have h_dv_le_B₁ : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ B₁ ^ 2 := by
    dsimp only [B₁]; rw [Real.sq_sqrt (by positivity)]
    exact h_dv_int.trans (le_add_of_nonneg_right (sq_nonneg R))
  have h_du_le_B₁ : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      (2 * K_a / ω₀ ^ 2) * B₁ ^ 2 := by
    have h1 : ω₀ ^ 2 * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (2 * K_a) * B₁ ^ 2 := by
      dsimp only [B₁]; rw [Real.sq_sqrt (by positivity)]
      have ht1 : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤ K_a * (R * E) :=
        h_dv_int.trans (le_mul_of_one_le_left (by positivity) h1_le_Ka)
      have ht2 : max M_a 0 * R ^ 2 ≤ K_a * R ^ 2 :=
        mul_le_mul_of_nonneg_right hMa_le_Ka (sq_nonneg R)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hω₀), mul_comm _ (ω₀ ^ 2)]
    exact h1
  have h_w_v_le : ∫ x in Ioo (0 : ℝ) 1, x ^ β₄ * ‖vH.toFun x‖ ^ 2 ≤ C_h * c_a⁻¹ * B₁ ^ 2 := by
    calc ∫ x in Ioo (0 : ℝ) 1, x ^ β₄ * ‖vH.toFun x‖ ^ 2
        ≤ C_h * ∫ x in Ioo (0 : ℝ) 1, x ^ α * ‖(vH.1 : BeamL2) x‖ ^ 2 := h_hardy vH
      _ ≤ C_h * (c_a⁻¹ * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (rpow_secondDeriv_le_damping ha hc_a ha_low vH) hC_h.le
      _ ≤ C_h * (c_a⁻¹ * B₁ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity)) hC_h.le
      _ = C_h * c_a⁻¹ * B₁ ^ 2 := by ring
  have hsub_icc : Icc (r / 2) r ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) hr_lt1.le
  have hsub_oo : Ioo (r / 2) r ⊆ Ioo 0 1 := Ioo_subset_Ioo hr_half_pos.le hr_lt1.le
  have hsub_beam : Ioo (r / 2) r ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by linarith) hr_lt1.le
  have hv_loc_sq : ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤ (C_v_loc * B₁) ^ 2 := by
    have hpow_pos : 0 < (r / 2) ^ β₄ := Real.rpow_pos_of_pos hr_half_pos _
    have h1 : (r / 2) ^ β₄ * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1, x ^ β₄ * ‖vH.toFun x‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      have ha_int : IntegrableOn (fun x : ℝ ↦ x ^ β₄ * ‖vH.toFun x‖ ^ 2) (Ioo 0 1) volume :=
        ((vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) le_rfl)).norm.pow 2
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul
          (ContinuousOn.aestronglyMeasurable
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hβ₄_nn) measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
            exact Real.rpow_le_one hx.1.le hx.2.le hβ₄_nn))
      calc ∫ x in Ioo (r / 2) r, (r / 2) ^ β₄ * ‖vH.toFun x‖ ^ 2
          ≤ ∫ x in Ioo (r / 2) r, x ^ β₄ * ‖vH.toFun x‖ ^ 2 := by
            refine setIntegral_mono_on
              (((vH.continuousOn_toFun.mono hsub_icc).norm.pow 2 |>.integrableOn_Icc.mono_set
                Ioo_subset_Icc_self).const_mul _)
              (ha_int.mono_set hsub_oo) measurableSet_Ioo fun x hx ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hr_half_pos.le hx.1.le hβ₄_nn) (sq_nonneg _)
        _ ≤ ∫ x in Ioo (0 : ℝ) 1, x ^ β₄ * ‖vH.toFun x‖ ^ 2 :=
            setIntegral_mono_set ha_int
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
                mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _)))
              (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h_w_v_le)
      (inv_nonneg.mpr hpow_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul, ← Real.rpow_neg hr_half_pos.le] at hmul
    calc ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2
        ≤ (r / 2) ^ (-β₄) * (C_h * c_a⁻¹ * B₁ ^ 2) := hmul
      _ = ((r / 2) ^ (-β₄) * C_h * c_a⁻¹) * B₁ ^ 2 := by ring
      _ = C_v_loc ^ 2 * B₁ ^ 2 := by
          have hC_v_sq : C_v_loc ^ 2 = (r / 2) ^ (-β₄) * C_h * c_a⁻¹ := Real.sq_sqrt (by positivity)
          rw [hC_v_sq]
      _ = (C_v_loc * B₁) ^ 2 := (mul_pow C_v_loc B₁ 2).symm
  have hv_loc : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) ≤ C_v_loc * B₁ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hv_loc_sq⟩
  have hvd_loc : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) ≤ C_vd_loc * B₁ := by
    have h1 := hvd_hardy vH hr_pos hr_lt1.le
    have hsq : ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2 ≤ (C_vd_loc * B₁) ^ 2 := by
      calc ∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2
          ≤ C_vd₀ * r ^ (-max 0 (α - 2)) *
              ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := h1
        _ ≤ C_vd₀ * r ^ (-max 0 (α - 2)) * B₁ ^ 2 :=
            mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity)
        _ = C_vd_loc ^ 2 * B₁ ^ 2 := by
            have hC_vd_sq : C_vd_loc ^ 2 = C_vd₀ * r ^ (-max 0 (α - 2)) :=
              Real.sq_sqrt (by positivity)
            rw [hC_vd_sq]
        _ = (C_vd_loc * B₁) ^ 2 := (mul_pow C_vd_loc B₁ 2).symm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hM_loc : Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) ≤ C_M_loc * B₁ := by
    have hM_ae_sub : M =ᵐ[volume.restrict (Ioo (r / 2) r)] fun x ↦
        (u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_beam hM_ae
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [hx, dampingCoeff_of_pos a (lt_trans hr_half_pos hxIoo.1)]
    have hsq_u : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
    have ha_meas_sub : AEStronglyMeasurable a (volume.restrict (Ioo (r / 2) r)) :=
      ((ha_cont.mono (Ioo_subset_Ico_self.trans' hsub_oo)).aestronglyMeasurable measurableSet_Ioo)
    have hv_meas_sub : AEStronglyMeasurable (fun x : ℝ ↦ ‖(vH.1 : BeamL2) x‖)
        (volume.restrict (Ioo (r / 2) r)) :=
      ((Lp.memLp vH.1).mono_measure
        (Measure.restrict_mono_set volume hsub_beam)).aestronglyMeasurable.norm
    have hi_M : IntegrableOn (fun x : ℝ ↦ ‖M x‖ ^ 2) (Ioo (r / 2) r) volume :=
      ((hp.isInH1Interval.continuousOn.mono hsub_icc).norm.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi_u2 : IntegrableOn (fun x : ℝ ↦ 2 * ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo (r / 2) r) volume :=
      (hsq_u.mono_set hsub_beam).const_mul 2
    have hi_v2_one : IntegrableOn (fun x : ℝ ↦ (a x * ‖(vH.1 : BeamL2) x‖) ^ 2)
        (Ioo (r / 2) r) volume := by
      have hdom := ((integrableOn_damping_secondDeriv ha vH).mono_set hsub_oo).const_mul
        (C_a * r ^ α)
      refine hdom.mono' ((ha_meas_sub.mul hv_meas_sub).pow 2)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
      have hx01 := hsub_oo hx
      have hax_nn : 0 ≤ a x := ha_nn x ⟨hx01.1.le, hx01.2⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hup := (ha_up x hx01).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx01.1.le hx.2.le hα₀.le) hC_a.le)
      calc (a x * ‖(vH.1 : BeamL2) x‖) ^ 2
          = a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by ring
        _ ≤ (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hup (mul_nonneg hax_nn (sq_nonneg _))
    have hi_v2 : IntegrableOn (fun x : ℝ ↦ 2 * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2)
        (Ioo (r / 2) r) volume := hi_v2_one.const_mul 2
    have hsplit : ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 ≤
        2 * (∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2) +
          2 * (∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2) := by
      have h1 := setIntegral_mono_ae_restrict hi_M (hi_u2.add hi_v2) (by
        filter_upwards [hM_ae_sub, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
        dsimp only [Pi.add_apply]
        have hx01 := hsub_oo hxIoo
        rw [hx]
        have htri : ‖(u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x‖ ≤
            ‖(u.1 : BeamL2) x‖ + a x * ‖(vH.1 : BeamL2) x‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (ha_nn x ⟨hx01.1.le, hx01.2⟩)])
        have hsq1 : ‖(u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x‖ ^ 2 ≤
            (‖(u.1 : BeamL2) x‖ + a x * ‖(vH.1 : BeamL2) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : 0 ≤ (‖(u.1 : BeamL2) x‖ - a x * ‖(vH.1 : BeamL2) x‖) ^ 2 := sq_nonneg _
        have halg : (‖(u.1 : BeamL2) x‖ + a x * ‖(vH.1 : BeamL2) x‖) ^ 2 +
              (‖(u.1 : BeamL2) x‖ - a x * ‖(vH.1 : BeamL2) x‖) ^ 2 =
            2 * ‖(u.1 : BeamL2) x‖ ^ 2 + 2 * (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 := by ring
        linarith only [hsq1, hsq2, halg])
      simp only [Pi.add_apply] at h1
      rwa [MeasureTheory.integral_add hi_u2 hi_v2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul] at h1
    have hu_sub : ∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        (c_a * (r / 2) ^ α)⁻¹ * (2 * K_a / ω₀ ^ 2) * B₁ ^ 2 := by
      have hc_pos : 0 < c_a * (r / 2) ^ α := by positivity
      have h1 : (c_a * (r / 2) ^ α) * ∫ x in Ioo (r / 2) r, ‖(u.1 : BeamL2) x‖ ^ 2 ≤
          ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        calc ∫ x in Ioo (r / 2) r, (c_a * (r / 2) ^ α) * ‖(u.1 : BeamL2) x‖ ^ 2
            ≤ ∫ x in Ioo (r / 2) r, a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
              refine setIntegral_mono_on ((hsq_u.mono_set hsub_beam).const_mul _)
                ((integrableOn_damping_secondDeriv ha u).mono_set hsub_oo)
                measurableSet_Ioo fun x hx ↦ ?_
              have hx01 := hsub_oo hx
              have hlow := (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hr_half_pos.le hx.1.le hα₀.le) hc_a.le).trans (ha_low x hx01)
              exact mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
          _ ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 :=
              setIntegral_mono_set (integrableOn_damping_secondDeriv ha u)
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
                  mul_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)))
                (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h_du_le_B₁) (inv_nonneg.mpr hc_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, ← mul_assoc] at hmul
    have hv_sub : ∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
        (C_a * r ^ α) * B₁ ^ 2 := by
      have h1 : ∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2 ≤
          ∫ x in Ioo (0 : ℝ) 1, (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
        calc ∫ x in Ioo (r / 2) r, (a x * ‖(vH.1 : BeamL2) x‖) ^ 2
            ≤ ∫ x in Ioo (r / 2) r, (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by
              refine setIntegral_mono_on hi_v2_one
                (((integrableOn_damping_secondDeriv ha vH).mono_set hsub_oo).const_mul _)
                measurableSet_Ioo fun x hx ↦ ?_
              have hx01 := hsub_oo hx
              have hax_nn : 0 ≤ a x := ha_nn x ⟨hx01.1.le, hx01.2⟩
              have hup := (ha_up x hx01).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx01.1.le hx.2.le hα₀.le) hC_a.le)
              calc (a x * ‖(vH.1 : BeamL2) x‖) ^ 2
                  = a x * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) := by ring
                _ ≤ (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hup (mul_nonneg hax_nn (sq_nonneg _))
          _ ≤ ∫ x in Ioo (0 : ℝ) 1, (C_a * r ^ α) * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) :=
              setIntegral_mono_set ((integrableOn_damping_secondDeriv ha vH).const_mul _)
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
                  mul_nonneg (by positivity)
                    (mul_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩) (sq_nonneg _))))
                (Eventually.of_forall fun _ hx ↦ hsub_oo hx)
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h_dv_le_B₁ (by positivity))
    have hsq_M : ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 ≤ (C_M_loc * B₁) ^ 2 := by
      dsimp only [C_M_loc]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have halg : 2 * ((c_a * (r / 2) ^ α)⁻¹ * (2 * K_a / ω₀ ^ 2) * B₁ ^ 2) +
            2 * ((C_a * r ^ α) * B₁ ^ 2) =
          (2 * (c_a * (r / 2) ^ α)⁻¹ * (2 * K_a / ω₀ ^ 2) + 2 * (C_a * r ^ α)) * B₁ ^ 2 := by ring
      linarith only [hsplit, hu_sub, hv_sub, halg]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_M⟩
  have hM'_loc : Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2) ≤ C_M'_loc * S_er := by
    have hF_gen : beamGenerator a U =
        WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) :=
      beamGenerator_apply_eq U hv hp hM_ae
    have hg_eq : gL2 = ((ω₀ : ℂ) * I) • v + MemLp.toLp (deriv M') hp.2.memLp_deriv := by
      dsimp only [gL2, F]; rw [hF_gen]; exact sub_neg_eq_add _ _
    have hg_norm : ‖gL2‖ ≤ R := WithLp.norm_snd_le _ F
    have hpde_ae : deriv M' =ᵐ[volume.restrict (Ioo (r / 2) r)] fun x ↦
        (gL2 : BeamL2) x + (-((ω₀ : ℂ) * I)) * vH.toFun x := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_beam (MemLp.coeFn_toLp hp.2.memLp_deriv)
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub_beam (Lp.ext_iff.mp hg_eq)
      have h3 := ae_restrict_of_ae_restrict_of_subset hsub_beam hv
      have h4 := ae_restrict_of_ae_restrict_of_subset hsub_beam vH.toBeamL2_ae_eq
      have hadd := ae_restrict_of_ae_restrict_of_subset hsub_beam
        (Lp.coeFn_add (((ω₀ : ℂ) * I) • v) (MemLp.toLp (deriv M') hp.2.memLp_deriv))
      have hsmul := ae_restrict_of_ae_restrict_of_subset hsub_beam (Lp.coeFn_smul ((ω₀ : ℂ) * I) v)
      filter_upwards [h1, h2, h3, h4, hadd, hsmul] with x hx1 hx2 hx3 hx4 haddx hsmulx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haddx hsmulx
      have hv_apply : (vH.toBeamL2 : BeamL2) x = vH.toFun x := hx4
      rw [← hx1, hx2, haddx, hsmulx, hx1, ← hx3, hv_apply]; ring
    have hg_sq_full : IntegrableOn (fun x : ℝ ↦ ‖(gL2 : BeamL2) x‖ ^ 2) (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp gL2).aestronglyMeasurable).mp (Lp.memLp gL2)
    have hv_sq_sub : IntegrableOn (fun x : ℝ ↦ ‖vH.toFun x‖ ^ 2) (Ioo (r / 2) r) volume :=
      ((vH.continuousOn_toFun.mono hsub_icc).norm.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hdM'_sq_full : IntegrableOn (fun x : ℝ ↦ ‖deriv M' x‖ ^ 2) (Ioo (-1) 1) volume :=
      (memLp_two_iff_integrable_sq_norm hp.2.memLp_deriv.aestronglyMeasurable).mp hp.2.memLp_deriv
    have hdM'_sq_sub : IntegrableOn (fun x : ℝ ↦ ‖deriv M' x‖ ^ 2) (Ioo (r / 2) r) volume :=
      hdM'_sq_full.mono_set hsub_beam
    have hdM'_sq : ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 ≤
        2 * R ^ 2 + 2 * ω₀ ^ 2 * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 := by
      have h1 : ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 ≤
          ∫ x in Ioo (r / 2) r,
            (2 * ‖(gL2 : BeamL2) x‖ ^ 2 + 2 * ω₀ ^ 2 * ‖vH.toFun x‖ ^ 2) := by
        refine setIntegral_mono_ae_restrict hdM'_sq_sub
          (((hg_sq_full.mono_set hsub_beam).const_mul 2).add (hv_sq_sub.const_mul (2 * ω₀ ^ 2)))
          (?_)
        filter_upwards [hpde_ae] with x hx
        rw [hx]
        have htri : ‖(gL2 : BeamL2) x + (-((ω₀ : ℂ) * I)) * vH.toFun x‖ ≤
            ‖(gL2 : BeamL2) x‖ + ω₀ * ‖vH.toFun x‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_mul, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hω₀.le, Complex.norm_I, mul_one])
        have hsq1 : ‖(gL2 : BeamL2) x + (-((ω₀ : ℂ) * I)) * vH.toFun x‖ ^ 2 ≤
            (‖(gL2 : BeamL2) x‖ + ω₀ * ‖vH.toFun x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : 0 ≤ (‖(gL2 : BeamL2) x‖ - ω₀ * ‖vH.toFun x‖) ^ 2 := sq_nonneg _
        have halg : (‖(gL2 : BeamL2) x‖ + ω₀ * ‖vH.toFun x‖) ^ 2 +
              (‖(gL2 : BeamL2) x‖ - ω₀ * ‖vH.toFun x‖) ^ 2 =
            2 * ‖(gL2 : BeamL2) x‖ ^ 2 + 2 * ω₀ ^ 2 * ‖vH.toFun x‖ ^ 2 := by ring
        linarith only [hsq1, hsq2, halg]
      rw [MeasureTheory.integral_add ((hg_sq_full.mono_set hsub_beam).const_mul 2)
          (hv_sq_sub.const_mul (2 * ω₀ ^ 2)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
      have hg_le_R2 : ∫ x in Ioo (r / 2) r, ‖(gL2 : BeamL2) x‖ ^ 2 ≤ R ^ 2 := by
        calc ∫ x in Ioo (r / 2) r, ‖(gL2 : BeamL2) x‖ ^ 2
            ≤ ∫ x in Ioo (-1 : ℝ) 1, ‖(gL2 : BeamL2) x‖ ^ 2 :=
              setIntegral_mono_set hg_sq_full (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hx ↦ hsub_beam hx)
          _ = ‖gL2‖ ^ 2 := (beamL2_norm_sq gL2).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
      have h2g : 2 * ∫ x in Ioo (r / 2) r, ‖(gL2 : BeamL2) x‖ ^ 2 ≤ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hg_le_R2 zero_le_two
      linarith only [h1, h2g]
    have hdM'_l2 : Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) ≤
        Real.sqrt (2 + 2 * ω₀ ^ 2 * C_v_loc ^ 2) * S_er := by
      have hsq : ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 ≤
          (Real.sqrt (2 + 2 * ω₀ ^ 2 * C_v_loc ^ 2) * S_er) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hR_sq : R ^ 2 ≤ S_er ^ 2 := pow_le_pow_left₀ hR_nn hR_le_Ser 2
        have hB₁_sq : B₁ ^ 2 ≤ S_er ^ 2 := pow_le_pow_left₀ hB₁_nn hB₁_le_Ser 2
        have h2 : (C_v_loc * B₁) ^ 2 ≤ C_v_loc ^ 2 * S_er ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hB₁_sq (sq_nonneg _)
        have h3 : 2 * ω₀ ^ 2 * ∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2 ≤
            2 * ω₀ ^ 2 * (C_v_loc ^ 2 * S_er ^ 2) :=
          mul_le_mul_of_nonneg_left (hv_loc_sq.trans h2) (by positivity)
        have h4 : 2 * R ^ 2 ≤ 2 * S_er ^ 2 := mul_le_mul_of_nonneg_left hR_sq zero_le_two
        have halg : 2 * S_er ^ 2 + 2 * ω₀ ^ 2 * (C_v_loc ^ 2 * S_er ^ 2) =
            (2 + 2 * ω₀ ^ 2 * C_v_loc ^ 2) * S_er ^ 2 := by ring
        linarith only [hdM'_sq, h3, h4, halg]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    obtain ⟨M_ext, hM_ext_h2, hM_ext_eq, hdM_ext_eq⟩ :=
      exists_h2_extension_subinterval' (by linarith) hr_half_lt hr_lt1.le hp
    have hinterp := h_interp hr_half_lt hM_ext_h2
    have hlen : r - r / 2 = r / 2 := by ring
    rw [hlen] at hinterp
    have heq_dM : ∫ x in (r / 2)..r, ‖deriv M_ext x‖ ^ 2 = ∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hdM_ext_eq x (Ioo_subset_Icc_self hx)]
    have heq_ddM : ∫ x in (r / 2)..r, ‖deriv (deriv M_ext) x‖ ^ 2 =
        ∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          hdM_ext_eq y (Ioo_subset_Icc_self hy))]
    have heq_M : ∫ x in (r / 2)..r, ‖M_ext x‖ ^ 2 = ∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hr_half_lt.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hM_ext_eq x (Ioo_subset_Icc_self hx)]
    rw [heq_dM, heq_ddM, heq_M] at hinterp
    calc Real.sqrt (∫ x in Ioo (r / 2) r, ‖M' x‖ ^ 2)
        ≤ K_interp * ((r / 2) * Real.sqrt (∫ x in Ioo (r / 2) r, ‖deriv M' x‖ ^ 2) +
            (r / 2)⁻¹ * Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2)) := hinterp
      _ ≤ K_interp * ((r / 2) * (Real.sqrt (2 + 2 * ω₀ ^ 2 * C_v_loc ^ 2) * S_er) +
            (r / 2)⁻¹ * (C_M_loc * S_er)) := by
          gcongr
          exact hM_loc.trans (mul_le_mul_of_nonneg_left hB₁_le_Ser (Real.sqrt_nonneg _))
      _ = C_M'_loc * S_er := by dsimp only [C_M'_loc]; ring
  obtain ⟨ξ, hξ_mem, hξ_raw⟩ := exists_point_min_sum4 hr_half_lt
    (vH.continuousOn_toFun.mono hsub_icc) (vH.continuousOn_derivFun.mono hsub_icc)
    (hp.isInH1Interval.continuousOn.mono hsub_icc) (hp.2.continuousOn.mono hsub_icc)
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hr_half_pos hξ_mem.1
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt hξ_mem.2 hr_lt1
  set B_ξ : ℝ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
  have hBξ_le : B_ξ ≤ C_pt_loc * S_er := by
    have hlen : r - r / 2 = r / 2 := by ring
    rw [hlen] at hξ_raw
    have hv_s : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.toFun x‖ ^ 2) ≤ C_v_loc * S_er :=
      hv_loc.trans (mul_le_mul_of_nonneg_left hB₁_le_Ser (Real.sqrt_nonneg _))
    have hvd_s : Real.sqrt (∫ x in Ioo (r / 2) r, ‖vH.derivFun x‖ ^ 2) ≤ C_vd_loc * S_er :=
      hvd_loc.trans (mul_le_mul_of_nonneg_left hB₁_le_Ser (Real.sqrt_nonneg _))
    have hM_s : Real.sqrt (∫ x in Ioo (r / 2) r, ‖M x‖ ^ 2) ≤ C_M_loc * S_er :=
      hM_loc.trans (mul_le_mul_of_nonneg_left hB₁_le_Ser (Real.sqrt_nonneg _))
    calc B_ξ ≤ (r / 2) ^ (-(1 / 2 : ℝ)) *
            (C_v_loc * S_er + C_vd_loc * S_er + C_M_loc * S_er + C_M'_loc * S_er) :=
          hξ_raw.trans (mul_le_mul_of_nonneg_left (by linarith)
            (Real.rpow_nonneg hr_half_pos.le _))
      _ = C_pt_loc * S_er := by dsimp only [C_pt_loc]; ring
  have hv_int_0ξ : ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ ≤ C_v_int * S_er := by
    have hv_cont : ContinuousOn (fun s : ℝ ↦ ‖vH.toFun s‖) (Icc 0 ξ) :=
      (vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) hξ_lt1.le)).norm
    have hinv_int : IntegrableOn (fun s : ℝ ↦ s ^ (-β₄)) (Ioo 0 ξ) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hξ_pos.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β₄)
    have hinv_val : ∫ x in Ioo (0 : ℝ) ξ, x ^ (-β₄) ≤ (1 - β₄)⁻¹ := by
      have hexp : -β₄ + 1 = 1 - β₄ := by ring
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < -β₄)), hexp, Real.zero_rpow h1β₄.ne',
        sub_zero, div_eq_mul_inv, mul_comm]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hξ_pos.le hξ_lt1.le h1β₄.le)
    have hw_int : IntegrableOn (fun s : ℝ ↦ s ^ β₄ * ‖vH.toFun s‖ ^ 2) (Ioo 0 ξ) volume :=
      ((hv_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul
        (ContinuousOn.aestronglyMeasurable
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hβ₄_nn) measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
          exact Real.rpow_le_one hs.1.le (hs.2.trans hξ_lt1).le hβ₄_nn))
    have hw_le : ∫ s in Ioo (0 : ℝ) ξ, s ^ β₄ * ‖vH.toFun s‖ ^ 2 ≤ C_h * c_a⁻¹ * B₁ ^ 2 := by
      have hfull : IntegrableOn (fun s : ℝ ↦ s ^ β₄ * ‖vH.toFun s‖ ^ 2) (Ioo 0 1) volume :=
        ((vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num) le_rfl)).norm.pow 2
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul
          (ContinuousOn.aestronglyMeasurable
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hβ₄_nn) measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
            exact Real.rpow_le_one hs.1.le hs.2.le hβ₄_nn))
      exact (setIntegral_mono_set hfull
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _)))
        (Eventually.of_forall fun _ hs ↦ Ioo_subset_Ioo_right hξ_lt1.le hs)).trans h_w_v_le
    have hcs := l2_cauchy_schwarz_Ioo
      (f := fun s : ℝ ↦ s ^ (-β₄ / 2))
      (g := fun s : ℝ ↦ s ^ (β₄ / 2) * ‖vH.toFun s‖)
      (hinv_int.congr_fun (fun s hs ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; ring_nf) measurableSet_Ioo)
      (hw_int.congr_fun (fun s hs ↦ by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; ring_nf) measurableSet_Ioo)
      ((hv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ by
        rw [← mul_assoc, ← Real.rpow_add hs.1, neg_div, neg_add_cancel, Real.rpow_zero, one_mul])
        measurableSet_Ioo)
    have hrew : ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ =
        ∫ s in Ioo (0 : ℝ) ξ, s ^ (-β₄ / 2) * (s ^ (β₄ / 2) * ‖vH.toFun s‖) := by
      rw [intervalIntegral.integral_of_le hξ_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add hs.1, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
    have heq_f : ∫ s in Ioo (0 : ℝ) ξ, (s ^ (-β₄ / 2)) ^ 2 = ∫ s in Ioo (0 : ℝ) ξ, s ^ (-β₄) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; ring_nf
    have heq_g : ∫ s in Ioo (0 : ℝ) ξ, (s ^ (β₄ / 2) * ‖vH.toFun s‖) ^ 2 =
        ∫ s in Ioo (0 : ℝ) ξ, s ^ β₄ * ‖vH.toFun s‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; ring_nf
    rw [heq_f, heq_g] at hcs
    have hsq : (∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖) ^ 2 ≤ (C_v_int * S_er) ^ 2 := by
      rw [hrew]
      have hB₁_sq : B₁ ^ 2 ≤ S_er ^ 2 := pow_le_pow_left₀ hB₁_nn hB₁_le_Ser 2
      calc (∫ s in Ioo (0 : ℝ) ξ, s ^ (-β₄ / 2) * (s ^ (β₄ / 2) * ‖vH.toFun s‖)) ^ 2
          ≤ (∫ s in Ioo (0 : ℝ) ξ, s ^ (-β₄)) *
              (∫ s in Ioo (0 : ℝ) ξ, s ^ β₄ * ‖vH.toFun s‖ ^ 2) := hcs
        _ ≤ (1 - β₄)⁻¹ * (C_h * c_a⁻¹ * B₁ ^ 2) :=
            mul_le_mul hinv_val hw_le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
              mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _)) (by positivity)
        _ ≤ (1 - β₄)⁻¹ * (C_h * c_a⁻¹ * S_er ^ 2) := by gcongr
        _ = ((1 - β₄)⁻¹ * (C_h * c_a⁻¹)) * S_er ^ 2 := by ring
        _ = C_v_int ^ 2 * S_er ^ 2 := by
            dsimp only [C_v_int]; rw [Real.sq_sqrt (by positivity)]
        _ = (C_v_int * S_er) ^ 2 := (mul_pow C_v_int S_er 2).symm
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ :=
      intervalIntegral.integral_nonneg hξ_pos.le fun _ _ ↦ norm_nonneg _
    nlinarith only [hsq, hint_nn, show 0 ≤ C_v_int * S_er by positivity]
  exact ⟨ξ, hξ_mem, hBξ_le, hv_int_0ξ⟩

/-- Interface trace bounds for `‖v(0)‖`, `‖M'(0)‖`, and `‖M(0)‖` at fixed positive frequency
`ω₀ > 0` via the Volterra Riccati representation on `(0, ξ)`. -/
theorem fixedFreq_interface_traces_le
    {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hv : (vH.toBeamL2 : BeamL2) =ᵐ[beamMeasure] (WithLp.ofLp (U : BeamEnergySpace)).2)
    (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x)
    {ω₀ ξ C_pt_loc C_v_int C_z_loc C_m0_loc : ℝ}
    (hω₀ : 0 < ω₀) (hξ_pos : 0 < ξ) (hξ_lt1 : ξ < 1) (hω_ξ_sq : ω₀ * ξ ^ 2 ≤ 1 / 2)
    (hC_pt_nn : 0 ≤ C_pt_loc) (hC_v_nn : 0 ≤ C_v_int)
    (hC_z_def : C_z_loc = 3 * C_pt_loc + 2 * ω₀ * C_v_int + (ω₀ + 1) * ‖beamConstOneL2‖)
    (hC_m0_def : C_m0_loc = 2 * C_pt_loc + ω₀ * C_v_int + ‖beamConstOneL2‖)
    (hBξ_le : ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖ ≤
      C_pt_loc * (Real.sqrt (‖(U : BeamEnergySpace)‖ *
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖))
    (hv_int_0ξ : ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ ≤
      C_v_int * (Real.sqrt (‖(U : BeamEnergySpace)‖ *
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖)) :
    ‖vH.toFun 0‖ ≤ max (2 * C_z_loc) C_m0_loc *
      (Real.sqrt (‖(U : BeamEnergySpace)‖ *
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) ∧
    ‖M' 0‖ ≤ max (2 * C_z_loc) C_m0_loc *
      (Real.sqrt (‖(U : BeamEnergySpace)‖ *
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) ∧
    ‖M 0‖ ≤ max (2 * C_z_loc) C_m0_loc *
      (Real.sqrt (‖(U : BeamEnergySpace)‖ *
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) +
        ‖((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖) := by
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((ω₀ : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  set E : ℝ := ‖(U : BeamEnergySpace)‖
  set R : ℝ := ‖F‖
  set S_er : ℝ := Real.sqrt (E * R) + R
  set B_ξ : ℝ := ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ + ‖M ξ‖ + ‖M' ξ‖
  have hSer_nn : 0 ≤ S_er := by dsimp only [S_er]; positivity
  have hR_le_Ser : R ≤ S_er := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hv_tail_bound : ∀ t ∈ Icc (0 : ℝ) ξ, ‖∫ s in t..ξ, vH.toFun s‖ ≤ C_v_int * S_er := by
    intro t ht
    have hv_int : IntervalIntegrable vH.toFun volume 0 ξ :=
      (vH.continuousOn_toFun.mono
        (Icc_subset_Icc (by norm_num) hξ_lt1.le)).intervalIntegrable_of_Icc hξ_pos.le
    calc ‖∫ s in t..ξ, vH.toFun s‖
        ≤ ∫ s in t..ξ, ‖vH.toFun s‖ := intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ :=
          intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hv_int.norm
      _ ≤ C_v_int * S_er := hv_int_0ξ
  have hg_tail_bound : ∀ t ∈ Icc (0 : ℝ) ξ, ‖∫ q in t..ξ, gL2 q‖ ≤ ‖beamConstOneL2‖ * S_er := by
    intro t ht
    have hg_int := intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le
    calc ‖∫ q in t..ξ, gL2 q‖
        ≤ ∫ q in t..ξ, ‖gL2 q‖ := intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ q in (0 : ℝ)..ξ, ‖gL2 q‖ :=
          intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hg_int.norm
      _ = ∫ q in Ioo (0 : ℝ) ξ, ‖gL2 q‖ := by
          rw [intervalIntegral.integral_of_le hξ_pos.le, integral_Ioc_eq_integral_Ioo]
      _ ≤ ‖beamConstOneL2‖ * ‖gL2‖ :=
          integral_Ioo_abs_le_const_mul_norm_beamL2' gL2 (by norm_num) hξ_lt1.le
      _ ≤ ‖beamConstOneL2‖ * S_er :=
          mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ F).trans hR_le_Ser) (norm_nonneg _)
  have hw_le_ω₀ : ∀ s : ℝ, ‖riccatiWeight a ω₀ s‖ ≤ ω₀ := fun s ↦ by
    rw [norm_riccatiWeight a hω₀.le s]
    exact mul_le_of_le_one_right hω₀.le
      (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) ω₀ (a s))
  have hcontr_0ξ : (ξ - 0) * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a ω₀ s‖ ≤ 1 / 2 := by
    rw [sub_zero]
    have hint_w : ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a ω₀ s‖ ≤ ω₀ * ξ := by
      calc ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a ω₀ s‖
          ≤ ∫ _ in (0 : ℝ)..ξ, ω₀ :=
            intervalIntegral.integral_mono_on hξ_pos.le
              (((continuousOn_riccatiWeight ha_cont ω₀).mono
                (Icc_subset_Ico_right hξ_lt1)).norm.intervalIntegrable_of_Icc hξ_pos.le)
              intervalIntegrable_const fun s _ ↦ hw_le_ω₀ s
        _ = ω₀ * ξ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    calc ξ * ∫ s in (0 : ℝ)..ξ, ‖riccatiWeight a ω₀ s‖
        ≤ ξ * (ω₀ * ξ) := mul_le_mul_of_nonneg_left hint_w hξ_pos.le
      _ = ω₀ * ξ ^ 2 := by ring
      _ ≤ 1 / 2 := hω_ξ_sq
  have hden_cont : ContinuousOn (fun s ↦ (riccatiDenom a ω₀ s)⁻¹) (Icc (0 : ℝ) ξ) :=
    ContinuousOn.inv₀
      ((continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ha_cont))).mono (Icc_subset_Ico_right hξ_lt1))
      fun s _ ↦ riccatiDenom_ne_zero a ω₀ s
  have hKilam_cont :
      ContinuousOn (fun s ↦ ((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) (Icc (0 : ℝ) ξ) :=
    continuousOn_const.mul hden_cont
  have hKilam_norm : ∀ s : ℝ, ‖((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s‖ ≤ ω₀ := fun s ↦ by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω₀.le, Complex.norm_I, mul_one,
      norm_riccatiDenom, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    exact mul_le_of_le_one_right hω₀.le
      (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) ω₀ (a s))
  have hz₀_bound : ∀ y ∈ Icc (0 : ℝ) ξ,
      ‖riccatiZZeroPlus a U vH M M' ω₀ ξ y‖ ≤ C_z_loc * S_er ∧
      ‖riccatiZZeroMinus a U vH M M' ω₀ ξ y‖ ≤ C_z_loc * S_er := by
    intro y hy
    have hKilam_double : ∀ (φ : ℝ → ℂ) (Mφ : ℝ), ContinuousOn φ (Icc (0 : ℝ) ξ) →
        (∀ s ∈ Icc (0 : ℝ) ξ, ‖φ s‖ ≤ Mφ) → 0 ≤ Mφ →
        ‖∫ t in y..ξ, ∫ s in t..ξ, (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖ ≤
          (ω₀ * ξ ^ 2) * Mφ := by
      intro φ Mφ hφ_cont hφ_le hMφ_nn
      have hI1 := continuousOn_tail_integral hξ_pos.le
        ((hKilam_cont.mul hφ_cont).intervalIntegrable_of_Icc hξ_pos.le)
      have h_in : ∀ t ∈ Icc y ξ,
          ‖∫ s in t..ξ, (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖ ≤ (ω₀ * ξ) * Mφ := by
        intro t ht
        calc ‖∫ s in t..ξ, (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖
            ≤ ∫ s in t..ξ, ‖(((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.2
          _ ≤ ∫ _ in t..ξ, (ω₀ * Mφ) :=
              intervalIntegral.integral_mono_on ht.2
                (((hKilam_cont.mul hφ_cont).mono
                  (Icc_subset_Icc_left (hy.1.trans ht.1))).intervalIntegrable_of_Icc ht.2).norm
                intervalIntegrable_const fun s hs ↦ by
                  rw [norm_mul]
                  exact mul_le_mul (hKilam_norm s) (hφ_le s ⟨(hy.1.trans ht.1).trans hs.1, hs.2⟩)
                    (norm_nonneg _) hω₀.le
          _ = (ω₀ * Mφ) * (ξ - t) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ (ω₀ * Mφ) * ξ :=
              mul_le_mul_of_nonneg_left (by linarith [hy.1, ht.1]) (by positivity)
          _ = (ω₀ * ξ) * Mφ := by ring
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖
          ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * φ s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ _ in y..ξ, ((ω₀ * ξ) * Mφ) :=
            intervalIntegral.integral_mono_on hy.2
              ((hI1.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const h_in
        _ = ((ω₀ * ξ) * Mφ) * (ξ - y) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ((ω₀ * ξ) * Mφ) * ξ := mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by positivity)
        _ = (ω₀ * ξ ^ 2) * Mφ := by ring
    have hb1 : ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖ ≤ 2 * C_pt_loc * S_er := by
      have h1 : ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖ ≤ B_ξ := by
        calc ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖
            ≤ ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ * |y - ξ| :=
              (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
          _ ≤ ‖vH.toFun ξ‖ + ‖vH.derivFun ξ‖ * 1 := by
              gcongr
              rw [abs_of_nonpos (by linarith only [hy.2])]
              linarith only [hy.1, hξ_lt1]
          _ ≤ B_ξ := by
              dsimp only [B_ξ]
              have hM_nn : 0 ≤ ‖M ξ‖ := norm_nonneg _
              have hM'_nn : 0 ≤ ‖M' ξ‖ := norm_nonneg _
              linarith only [hM_nn, hM'_nn]
      calc ‖vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)‖
          ≤ C_pt_loc * S_er := h1.trans hBξ_le
        _ ≤ 2 * C_pt_loc * S_er := by
            have hprod_nn : 0 ≤ C_pt_loc * S_er := mul_nonneg hC_pt_nn hSer_nn
            linarith only [hprod_nn,
              show 2 * C_pt_loc * S_er = C_pt_loc * S_er + C_pt_loc * S_er by ring]
    have hb2 : ‖riccatiWeight a ω₀ y * (∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s)‖ ≤
        ω₀ * C_v_int * S_er := by
      have hv_int0 : IntervalIntegrable vH.toFun volume 0 ξ :=
        (vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by norm_num) hξ_lt1.le)).intervalIntegrable_of_Icc hξ_pos.le
      have hI1 : ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, vH.toFun s) (Icc 0 ξ) :=
        continuousOn_tail_integral hξ_pos.le hv_int0
      rw [norm_mul]
      calc ‖riccatiWeight a ω₀ y‖ * ‖∫ t in y..ξ, ∫ s in t..ξ, vH.toFun s‖
          ≤ ω₀ * (∫ t in y..ξ, ‖∫ s in t..ξ, vH.toFun s‖) :=
            mul_le_mul (hw_le_ω₀ y) (intervalIntegral.norm_integral_le_integral_norm hy.2)
              (norm_nonneg _) hω₀.le
        _ ≤ ω₀ * (∫ _ in y..ξ, (C_v_int * S_er)) :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hy.2
              ((hI1.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const fun t ht ↦ hv_tail_bound t (Icc_subset_Icc_left hy.1 ht))
              hω₀.le
        _ = ω₀ * ((C_v_int * S_er) * (ξ - y)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ω₀ * ((C_v_int * S_er) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hy.1, hξ_lt1])
              (by positivity)) hω₀.le
        _ = ω₀ * C_v_int * S_er := by ring
    have hb3 : ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a ω₀ s * vH.toFun s‖ ≤
        ω₀ * C_v_int * S_er := by
      have hw_cont := (continuousOn_riccatiWeight ha_cont ω₀).mono (Icc_subset_Ico_right hξ_lt1)
      have hv_cont : ContinuousOn vH.toFun (Icc 0 ξ) :=
        vH.continuousOn_toFun.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) hξ_lt1.le)
      have hI1 := continuousOn_tail_integral hξ_pos.le
        ((hw_cont.mul hv_cont).intervalIntegrable_of_Icc hξ_pos.le)
      have h_in : ∀ t ∈ Icc y ξ,
          ‖∫ s in t..ξ, riccatiWeight a ω₀ s * vH.toFun s‖ ≤ ω₀ * (C_v_int * S_er) := by
        intro t ht
        calc ‖∫ s in t..ξ, riccatiWeight a ω₀ s * vH.toFun s‖
            ≤ ∫ s in t..ξ, ‖riccatiWeight a ω₀ s * vH.toFun s‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.2
          _ ≤ ∫ s in t..ξ, ω₀ * ‖vH.toFun s‖ :=
              intervalIntegral.integral_mono_on ht.2
                (((hw_cont.mul hv_cont).mono
                  (Icc_subset_Icc_left (hy.1.trans ht.1))).intervalIntegrable_of_Icc ht.2).norm
                (ContinuousOn.intervalIntegrable_of_Icc ht.2
                  ((hv_cont.norm.mono (Icc_subset_Icc_left (hy.1.trans ht.1))).const_mul ω₀))
                fun s _ ↦ by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (hw_le_ω₀ s) (norm_nonneg _)
          _ = ω₀ * ∫ s in t..ξ, ‖vH.toFun s‖ := intervalIntegral.integral_const_mul _ _
          _ ≤ ω₀ * ∫ s in (0 : ℝ)..ξ, ‖vH.toFun s‖ :=
              mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (hy.1.trans ht.1)
                ht.2 le_rfl (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hv_cont.norm.intervalIntegrable_of_Icc hξ_pos.le)) hω₀.le
          _ ≤ ω₀ * (C_v_int * S_er) := mul_le_mul_of_nonneg_left hv_int_0ξ hω₀.le
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, riccatiWeight a ω₀ s * vH.toFun s‖
          ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, riccatiWeight a ω₀ s * vH.toFun s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ _ in y..ξ, (ω₀ * (C_v_int * S_er)) :=
            intervalIntegral.integral_mono_on hy.2
              ((hI1.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const h_in
        _ = (ω₀ * (C_v_int * S_er)) * (ξ - y) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (ω₀ * (C_v_int * S_er)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hy.1, hξ_lt1]) (by positivity)
        _ = ω₀ * C_v_int * S_er := by ring
    have hb4 : ‖M ξ * (∫ t in y..ξ, ∫ s in t..ξ, ((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s)‖ ≤
        (1 / 2) * C_pt_loc * S_er := by
      have h1 := hKilam_double (fun _ ↦ 1) 1 continuousOn_const (fun _ _ ↦ by simp) zero_le_one
      simp only [mul_one] at h1
      have hMξ : ‖M ξ‖ ≤ C_pt_loc * S_er :=
        (by dsimp only [B_ξ]; linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
          norm_nonneg (M' ξ)] : ‖M ξ‖ ≤ B_ξ).trans hBξ_le
      rw [norm_mul]
      calc ‖M ξ‖ * ‖∫ t in y..ξ, ∫ s in t..ξ, ((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s‖
          ≤ (C_pt_loc * S_er) * (1 / 2) :=
            mul_le_mul hMξ (h1.trans hω_ξ_sq) (norm_nonneg _) (by positivity)
        _ = (1 / 2) * C_pt_loc * S_er := by ring
    have hb5 : ‖M' ξ * (∫ t in y..ξ, ∫ s in t..ξ,
        (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * ((ξ - s : ℝ) : ℂ))‖ ≤
        (1 / 2) * C_pt_loc * S_er := by
      have h1 := hKilam_double (fun s ↦ ((ξ - s : ℝ) : ℂ)) 1
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_id))
        (fun s hs ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hs.1, hξ_lt1])
        zero_le_one
      simp only [mul_one] at h1
      have hM'ξ : ‖M' ξ‖ ≤ C_pt_loc * S_er :=
        (by dsimp only [B_ξ]; linarith [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
          norm_nonneg (M ξ)] : ‖M' ξ‖ ≤ B_ξ).trans hBξ_le
      rw [norm_mul]
      calc ‖M' ξ‖ * ‖∫ t in y..ξ, ∫ s in t..ξ,
              (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * ((ξ - s : ℝ) : ℂ)‖
          ≤ (C_pt_loc * S_er) * (1 / 2) :=
            mul_le_mul hM'ξ (h1.trans hω_ξ_sq) (norm_nonneg _) (by positivity)
        _ = (1 / 2) * C_pt_loc * S_er := by ring
    have hb6 : ‖∫ t in y..ξ, ∫ s in t..ξ,
        (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * (∫ r' in s..ξ, ∫ q in r'..ξ, gL2 q)‖ ≤
        ω₀ * ‖beamConstOneL2‖ * S_er := by
      have hI1_g := continuousOn_tail_integral hξ_pos.le
        (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
      have hI2_g := continuousOn_tail_integral hξ_pos.le (hI1_g.intervalIntegrable_of_Icc hξ_pos.le)
      have hI2_le : ∀ s ∈ Icc (0 : ℝ) ξ,
          ‖∫ r' in s..ξ, ∫ q in r'..ξ, gL2 q‖ ≤ ‖beamConstOneL2‖ * S_er := fun s hs ↦ by
        calc ‖∫ r' in s..ξ, ∫ q in r'..ξ, gL2 q‖
            ≤ ∫ r' in s..ξ, ‖∫ q in r'..ξ, gL2 q‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.2
          _ ≤ ∫ _ in s..ξ, (‖beamConstOneL2‖ * S_er) :=
              intervalIntegral.integral_mono_on hs.2
                ((hI1_g.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2).norm
                intervalIntegrable_const
                fun r' hr' ↦ hg_tail_bound r' (Icc_subset_Icc_left hs.1 hr')
          _ = (‖beamConstOneL2‖ * S_er) * (ξ - s) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ (‖beamConstOneL2‖ * S_er) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hs.1, hξ_lt1]) (by positivity)
          _ = ‖beamConstOneL2‖ * S_er := mul_one _
      calc ‖∫ t in y..ξ, ∫ s in t..ξ,
              (((ω₀ : ℂ) * I) / riccatiDenom a ω₀ s) * (∫ r' in s..ξ, ∫ q in r'..ξ, gL2 q)‖
          ≤ (ω₀ * ξ ^ 2) * (‖beamConstOneL2‖ * S_er) :=
            hKilam_double _ (‖beamConstOneL2‖ * S_er) hI2_g hI2_le (by positivity)
        _ ≤ ω₀ * (‖beamConstOneL2‖ * S_er) := by
            have hξ_sq1 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ_pos.le hξ_lt1.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right hω₀.le hξ_sq1) (by positivity)
        _ = ω₀ * ‖beamConstOneL2‖ * S_er := by ring
    have hb7 : ‖∫ t in y..ξ, ∫ s in t..ξ,
        (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖ ≤ ‖beamConstOneL2‖ * S_er := by
      have hf_int := intervalIntegrable_beamL2_sub fH.1 (by norm_num) hξ_pos.le hξ_lt1.le
      have hf_prod_int : IntervalIntegrable
          (fun s ↦ (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s) volume 0 ξ :=
        hf_int.continuousOn_mul ((uIcc_of_le hξ_pos.le) ▸ (continuousOn_const.mul hden_cont))
      have hI1_f := continuousOn_tail_integral hξ_pos.le hf_prod_int
      have h_in : ∀ t ∈ Icc y ξ,
          ‖∫ s in t..ξ, (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖ ≤
            ‖beamConstOneL2‖ * S_er := fun t ht ↦ by
        calc ‖∫ s in t..ξ, (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖
            ≤ ∫ s in t..ξ, ‖(1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.2
          _ ≤ ∫ s in t..ξ, ‖(fH.1 : BeamL2) s‖ :=
              intervalIntegral.integral_mono_on ht.2
                ((hf_prod_int.mono_set (by
                  rw [uIcc_of_le ht.2, uIcc_of_le hξ_pos.le]
                  exact Icc_subset_Icc_left (hy.1.trans ht.1))).norm)
                (hf_int.mono_set (by
                  rw [uIcc_of_le ht.2, uIcc_of_le hξ_pos.le]
                  exact Icc_subset_Icc_left (hy.1.trans ht.1))).norm
                fun s _ ↦ by
                  rw [norm_mul, one_div, norm_inv, norm_riccatiDenom,
                    ← Real.rpow_neg (by positivity)]
                  exact mul_le_of_le_one_left (norm_nonneg _)
                    (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) ω₀ (a s))
          _ ≤ ∫ s in (0 : ℝ)..ξ, ‖(fH.1 : BeamL2) s‖ :=
              intervalIntegral.integral_mono_interval (hy.1.trans ht.1) ht.2 le_rfl
                (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_int.norm
          _ = ∫ s in Ioo (0 : ℝ) ξ, ‖(fH.1 : BeamL2) s‖ := by
              rw [intervalIntegral.integral_of_le hξ_pos.le, integral_Ioc_eq_integral_Ioo]
          _ ≤ ‖beamConstOneL2‖ * ‖(fH.1 : BeamL2)‖ :=
              integral_Ioo_abs_le_const_mul_norm_beamL2' fH.1 (by norm_num) hξ_lt1.le
          _ ≤ ‖beamConstOneL2‖ * S_er :=
              mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ F).trans hR_le_Ser) (norm_nonneg _)
      calc ‖∫ t in y..ξ, ∫ s in t..ξ, (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖
          ≤ ∫ t in y..ξ, ‖∫ s in t..ξ, (1 / riccatiDenom a ω₀ s) * (fH.1 : BeamL2) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy.2
        _ ≤ ∫ _ in y..ξ, (‖beamConstOneL2‖ * S_er) :=
            intervalIntegral.integral_mono_on hy.2
              ((hI1_f.mono (Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2).norm
              intervalIntegrable_const h_in
        _ = (‖beamConstOneL2‖ * S_er) * (ξ - y) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (‖beamConstOneL2‖ * S_er) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hy.1, hξ_lt1]) (by positivity)
        _ = ‖beamConstOneL2‖ * S_er := mul_one _
    have hsum : 2 * C_pt_loc * S_er + ω₀ * C_v_int * S_er + ω₀ * C_v_int * S_er +
        (1 / 2) * C_pt_loc * S_er + (1 / 2) * C_pt_loc * S_er +
        ω₀ * ‖beamConstOneL2‖ * S_er + ‖beamConstOneL2‖ * S_er ≤ C_z_loc * S_er := by
      have h_eq : C_z_loc * S_er =
          2 * C_pt_loc * S_er + ω₀ * C_v_int * S_er + ω₀ * C_v_int * S_er +
            (1 / 2) * C_pt_loc * S_er + (1 / 2) * C_pt_loc * S_er +
            ω₀ * ‖beamConstOneL2‖ * S_er + ‖beamConstOneL2‖ * S_er := by
        rw [hC_z_def]; ring
      exact h_eq.ge
    constructor
    · rw [riccatiZZeroPlus_apply, resolventResidual_def]
      refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
        le_rfl)) le_rfl)).trans ?_
      linarith only [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hsum]
    · rw [riccatiZZeroMinus_apply, resolventResidual_def]
      set z1_neg : ℂ := -vH.toFun ξ - vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)
      have hb1_neg : ‖z1_neg‖ ≤ 2 * C_pt_loc * S_er := by
        have heq : z1_neg = -(vH.toFun ξ + vH.derivFun ξ * ((y - ξ : ℝ) : ℂ)) := by
          dsimp only [z1_neg]; ring
        rw [heq, norm_neg]; exact hb1
      refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl))
        le_rfl)) le_rfl)).trans ?_
      linarith only [hb1_neg, hb2, hb3, hb4, hb5, hb6, hb7, hsum]
  have hne_0ξ : (Icc (0 : ℝ) ξ).Nonempty := ⟨0, left_mem_Icc.mpr hξ_pos.le⟩
  have hw_cont : ContinuousOn (riccatiWeight a ω₀) (Icc (0 : ℝ) ξ) :=
    (continuousOn_riccatiWeight ha_cont ω₀).mono (Icc_subset_Ico_right hξ_lt1)
  have hz_plus_0 : ‖riccatiZPlus a vH ω₀ ξ 0‖ ≤ 2 * C_z_loc * S_er := by
    obtain ⟨_, hsup⟩ := volterra_sup_bound_of_double_integral_le_half hξ_pos.le
      (by norm_num : ‖(-1 : ℂ)‖ ≤ 1)
      (continuousOn_riccatiZPlus ha_cont vH ω₀ hξ_pos.le hξ_lt1)
      (continuousOn_riccatiZZeroPlus ha_cont U vH M M' ω₀ hξ_pos.le hξ_lt1) hw_cont
      (fun x hx ↦ by
        rw [neg_one_mul, ← sub_eq_add_neg]
        exact riccatiZPlus_volterra_eq ha_cont U hv hp hM_ae ω₀ hξ_pos hξ_lt1 hx)
      hcontr_0ξ
    have hsSup_le : sSup ((fun y ↦ ‖riccatiZZeroPlus a U vH M M' ω₀ ξ y‖) '' Icc (0 : ℝ) ξ) ≤
        C_z_loc * S_er :=
      csSup_le (hne_0ξ.image _) (by rintro _ ⟨y, hy, rfl⟩; exact (hz₀_bound y hy).1)
    exact (hsup 0 (left_mem_Icc.mpr hξ_pos.le)).trans
      ((mul_le_mul_of_nonneg_left hsSup_le zero_le_two).trans_eq (by ring))
  have hz_minus_0 : ‖riccatiZMinus a vH ω₀ ξ 0‖ ≤ 2 * C_z_loc * S_er := by
    obtain ⟨_, hsup⟩ := volterra_sup_bound_of_double_integral_le_half hξ_pos.le
      (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
      (continuousOn_riccatiZMinus ha_cont vH ω₀ hξ_pos.le hξ_lt1)
      (continuousOn_riccatiZZeroMinus ha_cont U vH M M' ω₀ hξ_pos.le hξ_lt1) hw_cont
      (fun x hx ↦ by
        rw [one_mul]
        exact riccatiZMinus_volterra_eq ha_cont U hv hp hM_ae ω₀ hξ_pos hξ_lt1 hx)
      hcontr_0ξ
    have hsSup_le : sSup ((fun y ↦ ‖riccatiZZeroMinus a U vH M M' ω₀ ξ y‖) '' Icc (0 : ℝ) ξ) ≤
        C_z_loc * S_er :=
      csSup_le (hne_0ξ.image _) (by rintro _ ⟨y, hy, rfl⟩; exact (hz₀_bound y hy).2)
    exact (hsup 0 (left_mem_Icc.mpr hξ_pos.le)).trans
      ((mul_le_mul_of_nonneg_left hsSup_le zero_le_two).trans_eq (by ring))
  set C_tr : ℝ := max (2 * C_z_loc) C_m0_loc
  have hv0_le : ‖vH.toFun 0‖ ≤ C_tr * S_er := by
    have hv_diff : ‖vH.toFun 0‖ ≤ 2 * C_z_loc * S_er := by
      rw [vH_toFun_eq_half_sub_riccatiZ a vH ω₀ ξ 0, norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      linarith only [norm_sub_le (riccatiZPlus a vH ω₀ ξ 0) (riccatiZMinus a vH ω₀ ξ 0),
        hz_plus_0, hz_minus_0]
    exact hv_diff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSer_nn)
  have hM'0_le : ‖M' 0‖ ≤ C_tr * S_er := by
    have hg_eq : gL2 = ((ω₀ : ℂ) * I) • v + MemLp.toLp (deriv M') hp.2.memLp_deriv := by
      dsimp only [gL2, F]
      rw [beamGenerator_apply_eq U hv hp hM_ae]
      exact sub_neg_eq_add _ _
    have hderivM'_ae : deriv M' =ᵐ[beamMeasure] fun q ↦ gL2 q - ((ω₀ : ℂ) * I) * vH.toFun q := by
      filter_upwards [Lp.coeFn_add (((ω₀ : ℂ) * I) • v) (MemLp.toLp (deriv M') hp.2.memLp_deriv),
        Lp.coeFn_smul ((ω₀ : ℂ) * I) v,
        MemLp.coeFn_toLp hp.2.memLp_deriv, hv, vH.toBeamL2_ae_eq] with q h1 h2 h3 h4 h5
      have hq : gL2 q = ((ω₀ : ℂ) * I) * vH.toFun q + deriv M' q := by
        rw [hg_eq, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← h4, h5, h3]
      exact eq_sub_of_add_eq' hq.symm
    have hftc := hp.2.integral_deriv_eq_sub (⟨by norm_num, zero_le_one⟩ : (0 : ℝ) ∈ Icc (-1) 1)
      ⟨by linarith, hξ_lt1.le⟩
    have hae_0 : ∀ᵐ q ∂volume, q ∈ uIoc (0 : ℝ) ξ →
        deriv M' q = gL2 q - ((ω₀ : ℂ) * I) * vH.toFun q := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hξ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo (by norm_num) hξ_lt1.le) hderivM'_ae
    rw [intervalIntegral.integral_congr_ae hae_0,
      intervalIntegral.integral_sub
        (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
        ((vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by norm_num) hξ_lt1.le)).intervalIntegrable_of_Icc
          hξ_pos.le |>.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    have hM'0_eq : M' 0 = M' ξ - (∫ q in (0 : ℝ)..ξ, gL2 q) +
        ((ω₀ : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q) := by linear_combination hftc
    have htri : ‖M' 0‖ ≤ ‖M' ξ‖ + ‖∫ q in (0 : ℝ)..ξ, gL2 q‖ +
        ω₀ * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖ := by
      rw [hM'0_eq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      have h2 : ‖((ω₀ : ℂ) * I) * (∫ q in (0 : ℝ)..ξ, vH.toFun q)‖ =
          ω₀ * ‖∫ q in (0 : ℝ)..ξ, vH.toFun q‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω₀.le, Complex.norm_I,
          mul_one]
      linarith only [h2]
    have hM'ξ : ‖M' ξ‖ ≤ C_pt_loc * S_er :=
      (by dsimp only [B_ξ]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M ξ)] : ‖M' ξ‖ ≤ B_ξ).trans hBξ_le
    have h1 : ‖M' 0‖ ≤ C_m0_loc * S_er := by
      have hg0 := hg_tail_bound 0 (left_mem_Icc.mpr hξ_pos.le)
      have hv0 := hv_tail_bound 0 (left_mem_Icc.mpr hξ_pos.le)
      have hnn : 0 ≤ C_pt_loc * S_er := by positivity
      have h_eq : C_m0_loc * S_er =
          C_pt_loc * S_er + ‖beamConstOneL2‖ * S_er + ω₀ * (C_v_int * S_er) + C_pt_loc * S_er := by
        rw [hC_m0_def]; ring
      have hmul_v : ω₀ * ‖∫ s in (0 : ℝ)..ξ, vH.toFun s‖ ≤ ω₀ * (C_v_int * S_er) :=
        mul_le_mul_of_nonneg_left hv0 hω₀.le
      linarith only [htri, hM'ξ, hg0, hmul_v, hnn, h_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hSer_nn)
  have hM0_le : ‖M 0‖ ≤ C_tr * S_er := by
    have hm := moment_double_ftc_eq U hv hp hM_ae ω₀ le_rfl hξ_pos.le hξ_lt1.le
    rw [resolventResidual_def] at hm
    have htri : ‖M 0‖ ≤ ‖M ξ‖ + ‖M' ξ‖ +
        ω₀ * ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q‖ +
        ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, gL2 q‖ := by
      rw [hm]
      refine ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans
        ?_
      have h2 : ‖M' ξ * ((ξ - 0 : ℝ) : ℂ)‖ ≤ ‖M' ξ‖ := by
        rw [norm_mul, sub_zero, Complex.norm_real, Real.norm_of_nonneg hξ_pos.le]
        exact mul_le_of_le_one_right (norm_nonneg _) hξ_lt1.le
      have h3 : ‖((ω₀ : ℂ) * I) * (∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q)‖ =
          ω₀ * ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω₀.le, Complex.norm_I,
          mul_one]
      linarith only [h2, h3]
    have hI2_v : ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q‖ ≤ C_v_int * S_er := by
      have hv_int0 : IntervalIntegrable vH.toFun volume 0 ξ :=
        (vH.continuousOn_toFun.mono
          (Icc_subset_Icc (by norm_num) hξ_lt1.le)).intervalIntegrable_of_Icc hξ_pos.le
      have hI1 : ContinuousOn (fun t : ℝ ↦ ∫ s in t..ξ, vH.toFun s) (Icc 0 ξ) :=
        continuousOn_tail_integral hξ_pos.le hv_int0
      calc ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q‖
          ≤ ∫ r' in (0 : ℝ)..ξ, ‖∫ q in r'..ξ, vH.toFun q‖ :=
            intervalIntegral.norm_integral_le_integral_norm hξ_pos.le
        _ ≤ ∫ _ in (0 : ℝ)..ξ, (C_v_int * S_er) :=
            intervalIntegral.integral_mono_on hξ_pos.le
              (hI1.intervalIntegrable_of_Icc hξ_pos.le).norm
              intervalIntegrable_const fun r' hr' ↦ hv_tail_bound r' hr'
        _ = (C_v_int * S_er) * (ξ - 0) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (C_v_int * S_er) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hξ_lt1]) (by positivity)
        _ = C_v_int * S_er := mul_one _
    have hI2_g : ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, gL2 q‖ ≤ ‖beamConstOneL2‖ * S_er := by
      have hI1 := continuousOn_tail_integral hξ_pos.le
        (intervalIntegrable_beamL2_sub gL2 (by norm_num) hξ_pos.le hξ_lt1.le)
      calc ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, gL2 q‖
          ≤ ∫ r' in (0 : ℝ)..ξ, ‖∫ q in r'..ξ, gL2 q‖ :=
            intervalIntegral.norm_integral_le_integral_norm hξ_pos.le
        _ ≤ ∫ _ in (0 : ℝ)..ξ, (‖beamConstOneL2‖ * S_er) :=
            intervalIntegral.integral_mono_on hξ_pos.le
              (hI1.intervalIntegrable_of_Icc hξ_pos.le).norm
              intervalIntegrable_const fun r' hr' ↦ hg_tail_bound r' hr'
        _ = (‖beamConstOneL2‖ * S_er) * (ξ - 0) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (‖beamConstOneL2‖ * S_er) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hξ_lt1]) (by positivity)
        _ = ‖beamConstOneL2‖ * S_er := mul_one _
    have hMξ : ‖M ξ‖ ≤ C_pt_loc * S_er :=
      (by dsimp only [B_ξ]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M' ξ)] : ‖M ξ‖ ≤ B_ξ).trans hBξ_le
    have hM'ξ : ‖M' ξ‖ ≤ C_pt_loc * S_er :=
      (by dsimp only [B_ξ]; linarith only [norm_nonneg (vH.toFun ξ), norm_nonneg (vH.derivFun ξ),
        norm_nonneg (M ξ)] : ‖M' ξ‖ ≤ B_ξ).trans hBξ_le
    have h1 : ‖M 0‖ ≤ C_m0_loc * S_er := by
      have h_eq : C_m0_loc * S_er =
          C_pt_loc * S_er + C_pt_loc * S_er + ω₀ * (C_v_int * S_er) + ‖beamConstOneL2‖ * S_er := by
        rw [hC_m0_def]; ring
      have hmul_v : ω₀ * ‖∫ r' in (0 : ℝ)..ξ, ∫ q in r'..ξ, vH.toFun q‖ ≤ ω₀ * (C_v_int * S_er) :=
        mul_le_mul_of_nonneg_left hI2_v hω₀.le
      linarith only [htri, hMξ, hM'ξ, hmul_v, hI2_g, h_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hSer_nn)
  exact ⟨hv0_le, hM'0_le, hM0_le⟩


end FixedFreqInterface

end Papers.arxiv_2111_06431

end
