module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.SectionIVMonotonicity

import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Section IV Exact RIS-Element-Count ($L$) Monotonicity

Exact monotonicity of the effective rate with respect to the number of RIS reflecting elements $L$
(Section IV, Fig. 2, `ER_RIS_WCNC.tex` line 262) for Kong, Kisseleff, Chatzinotas, Ottersten, and
Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location and Phase Estimation
Uncertainty* (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L`,
  `Papers.arxiv_2112_08985.strictMonoOn_effectiveRatePhaseErrorClosedForm_L`: exact strict
  monotonicity of fixed-distance $\mathcal{R}_{\mathrm{err}}$ in $L > 0$, proved via the Basset
  Gamma–Exponential scale mixture and `gammaMeasure` convolution additivity.
* `Papers.arxiv_2112_08985.strictAntiOn_effectiveRateMomentClosedForm_L`,
  `Papers.arxiv_2112_08985.strictMonoOn_effectiveRateClosedForm_L`: exact strict monotonicity of
  $\mathcal{R}$ under joint location and phase uncertainty in $L > 0$.
* `Papers.arxiv_2112_08985.expectedEffectiveRate_quotient_lt_of_lt_risElements`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate_fixedDistance_lt_of_lt_risElements`: physical
  Bochner `expectedEffectiveRate` strict gain under increasing integer RIS element count
  `0 < L₁ < L₂`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real ENNReal

namespace Papers.arxiv_2112_08985

private lemma basset_gamma_exponential_integral_real {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * Real.exp (-x / (2 * t)) *
        ((2⁻¹ : ℝ) ^ L / Real.Gamma L * t ^ (L - 1) * Real.exp (-(2⁻¹ * t))) =
      cascadedGainPDF L x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsub : (fun u : ℝ ↦ Real.sqrt x * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos hsq hu,
      fun ht ↦ ⟨t / Real.sqrt x, div_pos ht hsq, mul_div_cancel₀ t hsq.ne'⟩⟩
  have hderiv : ∀ u : ℝ, HasDerivWithinAt (fun v : ℝ ↦ Real.sqrt x * v) (Real.sqrt x) (Ioi 0) u :=
    fun u ↦ (((hasDerivAt_id u).const_mul (Real.sqrt x)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ ↦ Real.sqrt x * v) (Ioi 0) :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ hsq.ne' heq
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ hderiv u) hinj fun t : ℝ ↦ (2 * t)⁻¹ * Real.exp (-x / (2 * t)) *
      ((2⁻¹ : ℝ) ^ L / Real.Gamma L * t ^ (L - 1) * Real.exp (-(2⁻¹ * t)))
  rw [hsub] at hcov
  rw [hcov, cascadedGainPDF_of_pos hx, Real.besselK_eq_basset_integral (L - 1) hsq,
    ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [smul_eq_mul, abs_of_pos hsq]
  have hpow : (Real.sqrt x * u) ^ (L - 1) = (Real.sqrt x) ^ (L - 1) * u ^ (L - 1) :=
    Real.mul_rpow hsq.le hu.le
  have hpowu : u⁻¹ * u ^ (L - 1) = u ^ ((L - 1) - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu]; congr 1; ring
  have hexp : Real.exp (-x / (2 * (Real.sqrt x * u))) * Real.exp (-(2⁻¹ * (Real.sqrt x * u))) =
      Real.exp (-(Real.sqrt x / 2) * (u + u⁻¹)) := by
    rw [← Real.exp_add]; congr 1
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    calc -x / (2 * (Real.sqrt x * u)) + -(2⁻¹ * (Real.sqrt x * u))
        = -(Real.sqrt x * Real.sqrt x) / (2 * (Real.sqrt x * u)) -
            (Real.sqrt x / 2) * u := by rw [hsqx]; ring
      _ = -(Real.sqrt x / 2) * (u + u⁻¹) := by field_simp [hsq.ne', hu.ne']; ring
  rw [hpow, ← hexp, ← hpowu, Real.inv_rpow zero_le_two]
  field_simp [hsq.ne', hu.ne', (Real.Gamma_pos_of_pos hL).ne',
    (Real.rpow_pos_of_pos two_pos L).ne']

private lemma setIntegral_swap_local_L {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ f x y)
    (hf_x : ∀ y ∈ T, IntegrableOn (fun x ↦ f x y) S)
    (hf_y : IntegrableOn (fun y ↦ ∫ x in S, f x y) T) :
    ∫ x in S, ∫ y in T, f x y = ∫ y in T, ∫ x in S, f x y := by
  have hprod : Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
    refine ⟨eventually_of_mem (self_mem_ae_restrict hT) fun y hy ↦ hf_x y hy, ?_⟩
    exact IntegrableOn.congr_fun hf_y
      (fun y hy ↦ setIntegral_congr_fun hS fun x hx ↦ (Real.norm_of_nonneg (hf_nn x hx y hy)).symm)
      hT
  exact integral_integral_swap hprod

private def phaseErrorExpKernel (A γBar t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (1 + 2 * γBar * max t 0 * u) ^ (-A) * Real.exp (-u)

private lemma integrableOn_phaseErrorExpKernel_integrand {A γBar : ℝ} (hA : 0 < A)
    (hγBar : 0 < γBar) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 + 2 * γBar * max t 0 * u) ^ (-A) * Real.exp (-u)) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop : Measurable fun u : ℝ ↦
      (1 + 2 * γBar * max t 0 * u) ^ (-A) * Real.exp (-u)).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
  have h1 : 1 ≤ 1 + 2 * γBar * max t 0 * u := by
    have : 0 ≤ 2 * γBar * max t 0 * u :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hγBar.le) (le_max_right t 0)) hu.le
    linarith
  have hrp_nn : 0 ≤ (1 + 2 * γBar * max t 0 * u) ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hrp_le : (1 + 2 * γBar * max t 0 * u) ^ (-A) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hA.le)
  rw [Real.norm_of_nonneg (mul_nonneg hrp_nn (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hrp_le

private lemma phaseErrorExpKernel_eq_x_integral {A γBar t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), (1 + γBar * x) ^ (-A) * ((2 * t)⁻¹ * Real.exp (-x / (2 * t))) =
      phaseErrorExpKernel A γBar t := by
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hsub : (fun u : ℝ ↦ (2 * t) * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ mul_pos h2t hu,
      fun hx ↦ ⟨x / (2 * t), div_pos hx h2t, mul_div_cancel₀ x h2t.ne'⟩⟩
  have hderiv : ∀ u : ℝ, HasDerivWithinAt (fun v : ℝ ↦ 2 * t * v) (2 * t) (Ioi 0) u := fun u ↦
    (((hasDerivAt_id u).const_mul (2 * t)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ ↦ 2 * t * v) (Ioi 0) :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ h2t.ne' heq
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ hderiv u) hinj
    (fun x : ℝ ↦ (1 + γBar * x) ^ (-A) * ((2 * t)⁻¹ * Real.exp (-x / (2 * t))))
  rw [hsub] at hcov
  rw [hcov, phaseErrorExpKernel, max_eq_left ht.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos h2t]
  have harg : -((2 * t) * u) / (2 * t) = -u := by field_simp [h2t.ne']
  rw [harg]; field_simp [h2t.ne']

private lemma measurable_phaseErrorExpKernel (A γBar : ℝ) :
    Measurable (phaseErrorExpKernel A γBar) := by
  let k : ℝ → ℝ → ℝ := fun u t ↦ (1 + 2 * γBar * max t 0 * u) ^ (-A) * Real.exp (-u)
  have hk_meas : Measurable (Function.uncurry k) := by
    change Measurable fun p : ℝ × ℝ ↦
      (1 + 2 * γBar * max p.2 0 * p.1) ^ (-A) * Real.exp (-p.1)
    fun_prop
  exact (hk_meas.stronglyMeasurable.integral_prod_left).measurable

private lemma phaseErrorExpKernel_bounds {A γBar : ℝ} (hA : 0 < A) (hγBar : 0 < γBar) (t : ℝ) :
    0 ≤ phaseErrorExpKernel A γBar t ∧ phaseErrorExpKernel A γBar t ≤ 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_, ?_⟩
  · have h1 : 0 ≤ 1 + 2 * γBar * max t 0 * u := by
      have : 0 ≤ 2 * γBar * max t 0 * u :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hγBar.le) (le_max_right t 0)) hu.le
      linarith
    exact mul_nonneg (Real.rpow_nonneg h1 _) (Real.exp_pos _).le
  · calc phaseErrorExpKernel A γBar t
        ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) := by
          refine setIntegral_mono_on (integrableOn_phaseErrorExpKernel_integrand hA hγBar t)
            (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have h1 : 1 ≤ 1 + 2 * γBar * max t 0 * u := by
            have : 0 ≤ 2 * γBar * max t 0 * u :=
              mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hγBar.le) (le_max_right t 0)) hu.le
            linarith
          have hrp_le : (1 + 2 * γBar * max t 0 * u) ^ (-A) ≤ 1 := by
            rw [Real.rpow_neg (by linarith)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hA.le)
          exact mul_le_of_le_one_left (Real.exp_pos _).le hrp_le
      _ = 1 := integral_exp_neg_Ioi_zero

private lemma strictAntiOn_phaseErrorExpKernel {A γBar : ℝ} (hA : 0 < A) (hγBar : 0 < γBar) :
    StrictAntiOn (phaseErrorExpKernel A γBar) (Ioi 0) := by
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  rw [phaseErrorExpKernel, phaseErrorExpKernel, ← sub_pos,
    ← integral_sub (integrableOn_phaseErrorExpKernel_integrand hA hγBar t₁)
      (integrableOn_phaseErrorExpKernel_integrand hA hγBar t₂),
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ ↦
        (1 + 2 * γBar * max t₁ 0 * u) ^ (-A) * Real.exp (-u) -
          (1 + 2 * γBar * max t₂ 0 * u) ^ (-A) * Real.exp (-u)) := by
      intro u (hu : 0 < u)
      rw [max_eq_left ht₁.le, max_eq_left ht₂.le]
      have harg : 1 + 2 * γBar * t₁ * u < 1 + 2 * γBar * t₂ * u := by
        nlinarith [mul_pos hγBar hu]
      have hrp : (1 + 2 * γBar * t₂ * u) ^ (-A) < (1 + 2 * γBar * t₁ * u) ^ (-A) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) A)
          (Real.rpow_lt_rpow (by positivity) harg hA)
      have hdiff : 0 < ((1 + 2 * γBar * t₁ * u) ^ (-A) - (1 + 2 * γBar * t₂ * u) ^ (-A)) *
          Real.exp (-u) :=
        mul_pos (sub_pos.mpr hrp) (Real.exp_pos _)
      rw [sub_mul] at hdiff; exact hdiff.ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun u (hu : 0 < u) ↦ ?_
    rw [max_eq_left ht₁.le, max_eq_left ht₂.le]
    have harg : 1 + 2 * γBar * t₁ * u ≤ 1 + 2 * γBar * t₂ * u := by
      nlinarith [mul_pos hγBar hu]
    have hrp : (1 + 2 * γBar * t₂ * u) ^ (-A) ≤ (1 + 2 * γBar * t₁ * u) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) harg (neg_nonpos.mpr hA.le)
    have hdiff : 0 ≤ ((1 + 2 * γBar * t₁ * u) ^ (-A) - (1 + 2 * γBar * t₂ * u) ^ (-A)) *
        Real.exp (-u) :=
      mul_nonneg (sub_nonneg.mpr hrp) (Real.exp_pos _).le
    rw [sub_mul] at hdiff; exact hdiff
  · exact (integrableOn_phaseErrorExpKernel_integrand hA hγBar t₁).sub
      (integrableOn_phaseErrorExpKernel_integrand hA hγBar t₂)

private lemma effectiveRatePhaseErrorMomentClosedForm_eq_integral_gamma {A L γBar : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hγBar : 0 < γBar) :
    effectiveRatePhaseErrorMomentClosedForm A L γBar =
      ∫ t, phaseErrorExpKernel A γBar t ∂gammaMeasure L (2⁻¹) := by
  let S : Set ℝ := Ioi 0
  let T : Set ℝ := Ioi 0
  let f : ℝ → ℝ → ℝ := fun x t ↦
    (1 + γBar * x) ^ (-A) * ((2 * t)⁻¹ * Real.exp (-x / (2 * t)) * gammaPDFReal L (2⁻¹) t)
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × ℝ ↦
      (1 + γBar * p.1) ^ (-A) *
        ((2 * p.2)⁻¹ * Real.exp (-p.1 / (2 * p.2)) * gammaPDFReal L (2⁻¹) p.2)
    have hgam : Measurable fun p : ℝ × ℝ ↦ gammaPDFReal L (2⁻¹) p.2 :=
      (measurable_gammaPDFReal L (2⁻¹)).comp measurable_snd
    exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 + γBar * p.1) ^ (-A)).mul
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        (2 * p.2)⁻¹ * Real.exp (-p.1 / (2 * p.2))).mul hgam)
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  have hf_nn : ∀ x ∈ S, ∀ t ∈ T, 0 ≤ f x t := fun x (hx : 0 < x) t (ht : 0 < t) ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le)
        (gammaPDFReal_nonneg hL hhalf t))
  have hf_x : ∀ t ∈ T, IntegrableOn (fun x ↦ f x t) S := fun t (ht : 0 < t) ↦ by
    have h2t : 0 < 2 * t := mul_pos two_pos ht
    have hexp_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(2 * t)⁻¹ * x)) (Ioi 0) := by
      have hcov : (fun u : ℝ ↦ (2 * t) * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext x; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ mul_pos h2t hu,
          fun hx ↦ ⟨x / (2 * t), div_pos hx h2t, mul_div_cancel₀ x h2t.ne'⟩⟩
      have hderiv : ∀ u : ℝ, HasDerivWithinAt (fun v : ℝ ↦ 2 * t * v) (2 * t) (Ioi 0) u :=
        fun u ↦ (((hasDerivAt_id u).const_mul (2 * t)).congr_deriv (by ring)).hasDerivWithinAt
      have hinj : InjOn (fun v : ℝ ↦ 2 * t * v) (Ioi 0) :=
        fun _ _ _ _ heq ↦ mul_left_cancel₀ h2t.ne' heq
      rw [← hcov, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ hderiv u) hinj]
      refine IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).const_mul (2 * t))
        (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul, abs_of_pos h2t]
      congr 1; congr 1; field_simp [h2t.ne']
    have hC_int : IntegrableOn (fun x : ℝ ↦
        ((2 * t)⁻¹ * gammaPDFReal L (2⁻¹) t) * Real.exp (-(2 * t)⁻¹ * x)) (Ioi 0) :=
      hexp_x.const_mul _
    refine hC_int.mono' (by fun_prop : Measurable fun x : ℝ ↦ f x t).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (hf_nn x hx t ht)]
    have h1 : 1 ≤ 1 + γBar * x := by
      have : 0 ≤ γBar * x := mul_nonneg hγBar.le hx.le
      linarith
    have hrp_le : (1 + γBar * x) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hA.le)
    have hrhs : f x t ≤ (2 * t)⁻¹ * Real.exp (-x / (2 * t)) * gammaPDFReal L (2⁻¹) t :=
      mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr h2t.le) (Real.exp_pos _).le)
          (gammaPDFReal_nonneg hL hhalf t)) hrp_le
    refine hrhs.trans_eq ?_
    rw [show -(2 * t)⁻¹ * x = -x / (2 * t) by ring]; ring
  have hinner_t : ∀ t ∈ T, (∫ x in S, f x t) =
      gammaPDFReal L (2⁻¹) t * phaseErrorExpKernel A γBar t := by
    intro t (ht : 0 < t)
    have hcongr : (fun x ↦ f x t) = fun x ↦
        gammaPDFReal L (2⁻¹) t *
          ((1 + γBar * x) ^ (-A) * ((2 * t)⁻¹ * Real.exp (-x / (2 * t)))) := by
      ext x; dsimp only [f]; ring
    rw [hcongr, integral_const_mul, phaseErrorExpKernel_eq_x_integral ht]
  have hf_y : IntegrableOn (fun t ↦ ∫ x in S, f x t) T := by
    refine (TauCeti.Probability.integrable_gammaPDFReal hL hhalf).integrableOn.mono'
      (((measurable_gammaPDFReal L (2⁻¹)).mul
        (measurable_phaseErrorExpKernel A γBar)).aestronglyMeasurable.congr ?_) ?_
    · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦
        (hinner_t t ht).symm
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      rw [hinner_t t ht]
      have hbd := phaseErrorExpKernel_bounds hA hγBar t
      have hgp := gammaPDFReal_nonneg hL hhalf t
      rw [Real.norm_of_nonneg (mul_nonneg hgp hbd.1)]
      exact mul_le_of_le_one_right hgp hbd.2
  have hswap := setIntegral_swap_local_L measurableSet_Ioi measurableSet_Ioi hf_meas hf_nn hf_x hf_y
  have hlhs : (∫ x in S, ∫ t in T, f x t) = effectiveRatePhaseErrorMomentClosedForm A L γBar := by
    rw [effectiveRatePhaseErrorMomentClosedForm_eq_integral_unit hA hL hγBar]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hcongr : Set.EqOn (fun t ↦ f x t) (fun t ↦ (1 + γBar * x) ^ (-A) *
        ((2 * t)⁻¹ * Real.exp (-x / (2 * t)) *
          ((2⁻¹ : ℝ) ^ L / Real.Gamma L * t ^ (L - 1) * Real.exp (-(2⁻¹ * t))))) (Ioi 0) :=
      fun t ht ↦ by dsimp only [f]; rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      basset_gamma_exponential_integral_real hL hx]
  have hrhs : (∫ t in T, ∫ x in S, f x t) =
      ∫ t, phaseErrorExpKernel A γBar t ∂gammaMeasure L (2⁻¹) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hL hhalf]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hinner_t t ht, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, smul_eq_mul]
  rw [← hlhs, hswap, hrhs]

/-- Strict antitonicity of the fixed-distance phase-error moment
`effectiveRatePhaseErrorMomentClosedForm A L γBar` with respect to RIS element count $L > 0$. -/
theorem strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L {A γBar : ℝ} (hA : 0 < A)
    (hγBar : 0 < γBar) :
    StrictAntiOn (fun L : ℝ ↦ effectiveRatePhaseErrorMomentClosedForm A L γBar) (Ioi 0) := by
  intro L₁ (hL₁ : 0 < L₁) L₂ (hL₂ : 0 < L₂) hlt
  dsimp only
  have hd : 0 < L₂ - L₁ := sub_pos.mpr hlt
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  have hprob₁ := isProbabilityMeasure_gammaMeasure hL₁ hhalf
  have hprob₂ := isProbabilityMeasure_gammaMeasure hL₂ hhalf
  have hprobd := isProbabilityMeasure_gammaMeasure hd hhalf
  let μ₁ := gammaMeasure L₁ (2⁻¹)
  let μd := gammaMeasure (L₂ - L₁) (2⁻¹)
  let φ := phaseErrorExpKernel A γBar
  have hφ_meas : Measurable φ := measurable_phaseErrorExpKernel A γBar
  have hint_z1 : Integrable (fun z : ℝ × ℝ ↦ φ z.1) (μ₁.prod μd) :=
    Integrable.of_mem_Icc 0 1 (hφ_meas.comp measurable_fst).aemeasurable
      (ae_of_all _ fun z ↦ phaseErrorExpKernel_bounds hA hγBar z.1)
  have hint_z12 : Integrable (fun z : ℝ × ℝ ↦ φ (z.1 + z.2)) (μ₁.prod μd) :=
    Integrable.of_mem_Icc 0 1 (hφ_meas.comp (measurable_fst.add measurable_snd)).aemeasurable
      (ae_of_all _ fun z ↦ phaseErrorExpKernel_bounds hA hγBar (z.1 + z.2))
  have hconv : gammaMeasure L₂ (2⁻¹) = (μ₁.prod μd).map fun z : ℝ × ℝ ↦ z.1 + z.2 := by
    rw [show L₂ = L₁ + (L₂ - L₁) by ring,
      ← TauCeti.Probability.gammaMeasure_conv_gammaMeasure hL₁ hd hhalf]
    rfl
  have hI₂ : effectiveRatePhaseErrorMomentClosedForm A L₂ γBar =
      ∫ z : ℝ × ℝ, φ (z.1 + z.2) ∂(μ₁.prod μd) := by
    rw [effectiveRatePhaseErrorMomentClosedForm_eq_integral_gamma hA hL₂ hγBar, hconv,
      integral_map (by fun_prop) hφ_meas.aestronglyMeasurable]
  have hI₁ : effectiveRatePhaseErrorMomentClosedForm A L₁ γBar =
      ∫ z : ℝ × ℝ, φ z.1 ∂(μ₁.prod μd) := by
    rw [effectiveRatePhaseErrorMomentClosedForm_eq_integral_gamma hA hL₁ hγBar,
      integral_prod (fun z : ℝ × ℝ ↦ φ z.1) hint_z1]
    simp only [integral_const, probReal_univ, one_smul]; rfl
  rw [hI₂, hI₁, ← sub_pos, ← integral_sub hint_z1 hint_z12,
    integral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆
        Function.support (fun z : ℝ × ℝ ↦ φ z.1 - φ (z.1 + z.2)) := by
      intro z ⟨(hz1 : 0 < z.1), (hz2 : 0 < z.2)⟩
      exact (sub_pos.mpr (strictAntiOn_phaseErrorExpKernel hA hγBar hz1
        (add_pos hz1 hz2 : z.1 + z.2 ∈ Ioi 0) (lt_add_of_pos_right _ hz2))).ne'
    have hae := TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := L₁) (r := 2⁻¹)
      (b := L₂ - L₁) (s := 2⁻¹)
    have hnull : (μ₁.prod μd) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hae
    have huniv : (univ : Set (ℝ × ℝ)) ⊆ (Ioi 0 ×ˢ Ioi 0) ∪ (Ioi 0 ×ˢ Ioi 0)ᶜ := fun z _ ↦ em _
    have hpos_set : (0 : ℝ≥0∞) < (μ₁.prod μd) (Ioi 0 ×ˢ Ioi 0) := by
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = (μ₁.prod μd) univ := measure_univ.symm
        _ ≤ (μ₁.prod μd) ((Ioi 0 ×ˢ Ioi 0) ∪ (Ioi 0 ×ˢ Ioi 0)ᶜ) := measure_mono huniv
        _ ≤ (μ₁.prod μd) (Ioi 0 ×ˢ Ioi 0) + (μ₁.prod μd) (Ioi 0 ×ˢ Ioi 0)ᶜ :=
            measure_union_le _ _
        _ = (μ₁.prod μd) (Ioi 0 ×ˢ Ioi 0) := by rw [hnull, add_zero]
    exact hpos_set.trans_le (measure_mono hsub)
  · filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with z ⟨hz1, hz2⟩
    have hz1' : (0 : ℝ) < z.1 := hz1
    have hz2' : (0 : ℝ) < z.2 := hz2
    exact (sub_pos.mpr (strictAntiOn_phaseErrorExpKernel hA hγBar hz1'
      (add_pos hz1' hz2' : z.1 + z.2 ∈ Ioi 0) (lt_add_of_pos_right _ hz2'))).le
  · exact hint_z1.sub hint_z12

/-- Exact strict monotonicity of the fixed-distance phase-error effective rate
$\mathcal{R}_{\mathrm{err}}$ with respect to the number of RIS elements $L > 0$
(Section IV, Fig. 2). -/
theorem strictMonoOn_effectiveRatePhaseErrorClosedForm_L {A γBar : ℝ} (hA : 0 < A)
    (hγBar : 0 < γBar) :
    StrictMonoOn (fun L : ℝ ↦ effectiveRatePhaseErrorClosedForm A L γBar) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  dsimp only
  rw [effectiveRatePhaseErrorClosedForm_def, effectiveRatePhaseErrorClosedForm_def,
    effectiveRateFromMoment_def, effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL₂ hγBar)
    (strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L hA hγBar hL₁ hL₂ hlt))
    (one_div_pos.mpr hA)

private lemma integrableOn_phaseErrorMoment_mul_pathLoss_L {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IntegrableOn (fun y : ℝ ↦
        effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y)
      (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
  have hle : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁ hR.le hδ.le
  have hint_pl : IntegrableOn (pathLossPDF R₁ R₂ δ) (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
    have hint_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ (2 / δ - 1)) (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact intervalIntegral.intervalIntegrable_rpow'
        (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)
    refine IntegrableOn.congr_fun (hint_Ioc.const_mul (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))))
      (fun y hy ↦ ?_) measurableSet_Ioc
    rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]; ring
  refine hint_pl.mono' ((by simp_rw [effectiveRatePhaseErrorMomentClosedForm_def]; fun_prop :
      Measurable fun y : ℝ ↦ effectiveRatePhaseErrorMomentClosedForm A L (γBar / y)).mul
    (measurable_pathLossPDF R₁ R₂ δ)).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
  have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
  have hpl := pathLossPDF_nonneg hR₁ hR hδ (y := y)
  rw [Real.norm_of_nonneg (mul_nonneg
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL (div_pos hγBar hy0)).le hpl)]
  exact mul_le_of_le_one_left hpl
    (effectiveRatePhaseErrorMomentClosedForm_lt_one hA hL (div_pos hγBar hy0)).le

/-- Strict antitonicity of `effectiveRateMomentClosedForm` with respect to RIS element count
$L > 0$. -/
theorem strictAntiOn_effectiveRateMomentClosedForm_L {A δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictAntiOn (fun L : ℝ ↦ effectiveRateMomentClosedForm A L δ γBar R₁ R₂) (Ioi 0) := by
  intro L₁ (hL₁ : 0 < L₁) L₂ (hL₂ : 0 < L₂) hlt
  dsimp only
  rw [effectiveRateMomentClosedForm_eq_integral_phaseError hA hL₁ hδ hγBar hR₁ hR,
    effectiveRateMomentClosedForm_eq_integral_phaseError hA hL₂ hδ hγBar hR₁ hR,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← sub_pos]
  have hint1 := integrableOn_phaseErrorMoment_mul_pathLoss_L hA hL₁ hδ hγBar hR₁ hR
  have hint2 := integrableOn_phaseErrorMoment_mul_pathLoss_L hA hL₂ hδ hγBar hR₁ hR
  rw [← integral_sub hint1 hint2, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (R₁ ^ δ) (R₂ ^ δ) ⊆ Function.support (fun y : ℝ ↦
        effectiveRatePhaseErrorMomentClosedForm A L₁ (γBar / y) * pathLossPDF R₁ R₂ δ y -
          effectiveRatePhaseErrorMomentClosedForm A L₂ (γBar / y) * pathLossPDF R₁ R₂ δ y) ∩
        Ioc (R₁ ^ δ) (R₂ ^ δ) := by
      intro y hy
      have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
      have hlt_M := strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L hA
        (div_pos hγBar hy0) hL₁ hL₂ hlt
      have hdiff : 0 < (effectiveRatePhaseErrorMomentClosedForm A L₁ (γBar / y) -
          effectiveRatePhaseErrorMomentClosedForm A L₂ (γBar / y)) * pathLossPDF R₁ R₂ δ y :=
        mul_pos (sub_pos.mpr hlt_M) (pathLossPDF_pos_of_pos hR₁ hR hδ hy0 ⟨hy.1.le, hy.2.le⟩)
      rw [sub_mul] at hdiff; exact ⟨hdiff.ne', ⟨hy.1, hy.2.le⟩⟩
    have hlt_pow : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁ hR hδ
    exact (by simp [Real.volume_Ioo, sub_pos.mpr hlt_pow] :
      (0 : ℝ≥0∞) < volume (Ioo (R₁ ^ δ) (R₂ ^ δ))).trans_le (measure_mono hsub)
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦ ?_
    have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    have hlt_M := strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L hA
      (div_pos hγBar hy0) hL₁ hL₂ hlt
    have hdiff : 0 ≤ (effectiveRatePhaseErrorMomentClosedForm A L₁ (γBar / y) -
        effectiveRatePhaseErrorMomentClosedForm A L₂ (γBar / y)) * pathLossPDF R₁ R₂ δ y :=
      mul_nonneg (sub_nonneg.mpr hlt_M.le) (pathLossPDF_nonneg hR₁ hR hδ)
    rw [sub_mul] at hdiff; exact hdiff
  · exact hint1.sub hint2

/-- Exact strict monotonicity of the closed-form effective rate $\mathcal{R}$ with respect to the
number of RIS reflecting elements $L > 0$ (Section IV, Fig. 2). -/
theorem strictMonoOn_effectiveRateClosedForm_L {A δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictMonoOn (fun L : ℝ ↦ effectiveRateClosedForm A L δ γBar R₁ R₂) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  dsimp only
  rw [effectiveRateClosedForm_def, effectiveRateClosedForm_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (effectiveRateMomentClosedForm_pos hA hL₂ hδ hγBar hR₁ hR)
    (strictAntiOn_effectiveRateMomentClosedForm_L hA hδ hγBar hR₁ hR hL₁ hL₂ hlt))
    (one_div_pos.mpr hA)

/-- Physical network effective-rate gain with increasing integer RIS element count `0 < L₁ < L₂`
under joint location and phase uncertainty (Section IV, Fig. 2). -/
theorem expectedEffectiveRate_quotient_lt_of_lt_risElements {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ} {L₁ L₂ : ℕ} {A δ γBar R₁ R₂ : ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ < L₂) (hA : 0 < A) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hX₁ : HasLaw X₁ (cascadedGainMeasure L₁) P₁)
    (hY₁ : HasLaw Y₁ (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P₁)
    (hind₁ : IndepFun X₁ Y₁ P₁)
    (hX₂ : HasLaw X₂ (cascadedGainMeasure L₂) P₂)
    (hY₂ : HasLaw Y₂ (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P₂)
    (hind₂ : IndepFun X₂ Y₂ P₂) :
    expectedEffectiveRate P₁ (fun ω ↦ γBar * (X₁ ω / Y₁ ω)) A <
      expectedEffectiveRate P₂ (fun ω ↦ γBar * (X₂ ω / Y₂ ω)) A := by
  have hL₁_pos : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have hL₂_pos : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (hL₁.trans hL)
  rw [expectedEffectiveRate_quotient_eq_closedForm hA hL₁_pos hδ hγBar hR₁ hR hX₁ hY₁ hind₁,
    expectedEffectiveRate_quotient_eq_closedForm hA hL₂_pos hδ hγBar hR₁ hR hX₂ hY₂ hind₂]
  exact strictMonoOn_effectiveRateClosedForm_L hA hδ hγBar hR₁ hR hL₁_pos hL₂_pos
    (Nat.cast_lt.mpr hL)

/-- Fixed-distance effective-rate gain with increasing integer RIS element count `0 < L₁ < L₂`
under phase estimation uncertainty (Section IV). -/
theorem expectedEffectiveRate_fixedDistance_lt_of_lt_risElements {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} {L₁ L₂ : ℕ} {A γBar : ℝ} (hL₁ : 0 < L₁) (hL : L₁ < L₂)
    (hA : 0 < A) (hγBar : 0 < γBar) (hX₁ : HasLaw X₁ (cascadedGainMeasure L₁) P₁)
    (hX₂ : HasLaw X₂ (cascadedGainMeasure L₂) P₂) :
    expectedEffectiveRate P₁ (fun ω ↦ γBar * X₁ ω) A <
      expectedEffectiveRate P₂ (fun ω ↦ γBar * X₂ ω) A := by
  have hL₁_pos : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have hL₂_pos : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (hL₁.trans hL)
  rw [expectedEffectiveRate_mul_eq_phaseErrorClosedForm hA hL₁_pos hγBar hX₁,
    expectedEffectiveRate_mul_eq_phaseErrorClosedForm hA hL₂_pos hγBar hX₂]
  exact strictMonoOn_effectiveRatePhaseErrorClosedForm_L hA hγBar hL₁_pos hL₂_pos
    (Nat.cast_lt.mpr hL)

end Papers.arxiv_2112_08985

end
