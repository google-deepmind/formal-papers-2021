module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.Duality

import Mathlib.MeasureTheory.Function.L2Space

/-!
# MMSE-to-SINR Equivalence and M-Matrix UL-DL Power Allocation Duality

Formalization of Appendix A-A (`ms.tex:489-524`) and Part 1 of repaired Theorem 1
(`th:duality_WMSE`, `ms.tex:131-136`) for `arXiv:2104.15027v2`, proving exact MSE-to-UatF SINR
equivalence, M-matrix UL-DL power allocation duality, equality of dual UatF and downlink hardening
rate regions, and sum-power saturation for non-null precoders.

## Main declarations

* `Papers.arxiv_2104_15027.memLp_effectiveGain_of_hasFiniteMSE`,
  `Papers.arxiv_2104_15027.mseObjective_smul_formula`,
  `Papers.arxiv_2104_15027.neg_logb2_mseObjective_le_uatfRate`,
  `Papers.arxiv_2104_15027.exists_smul_mseObjective_eq_inv_one_add_uatfSINR`,
  `Papers.arxiv_2104_15027.uatfRate_eq_neg_logb2_mseObjective_of_isTeamOptimal`
* `Papers.arxiv_2104_15027.zMatrix_transpose_duality`,
  `Papers.arxiv_2104_15027.ul_to_dl_power_allocation`,
  `Papers.arxiv_2104_15027.dl_to_ul_power_allocation`
* `Papers.arxiv_2104_15027.uatfRateRegion_eq_hardeningRateRegion`,
  `Papers.arxiv_2104_15027.regUatFRateRegion_eq_regHardeningRateRegion`,
  `Papers.arxiv_2104_15027.activeHardeningRateRegion_eq_regHardeningRateRegion`,
  `Papers.arxiv_2104_15027.duality_achievable`
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix ComplexOrder

namespace Papers.arxiv_2104_15027

/-! ### 4. Algebraic MSE-to-UatF SINR Equivalence (`ms.tex:489-498`) -/

section MseToSinr

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Every positive-weight channel gain `g_j^H t` of a finite-MSE precoder lies in `L²(μ)`. -/
theorem memLp_effectiveGain_of_hasFiniteMSE {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Fin K → ℝ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 ≤ P) {k j : Fin K} (hwj : 0 < w j)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ l, AEStronglyMeasurable (t l) μ)
    (hmse : HasFiniteMSE μ w H P k t) :
    MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := by
  have hmeas_int := aestronglyMeasurable_mseIntegrand (w := w) hH P ht k
  have hint_mse : Integrable (mseIntegrand w H P k t) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_int
      (Eventually.of_forall fun ω ↦ by
        rw [mseIntegrand_def]
        exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg t ω) hP))).mp
      (by have hm := hmse; rw [hasFiniteMSE_def, mseENNReal_def] at hm; exact hm.ne)
  let f : Ω → ℂ := fun ω ↦ (Real.sqrt (w j) : ℂ) * effectiveGain H j t ω -
    (if j = k then 1 else 0)
  have hf_meas : AEStronglyMeasurable f μ :=
    ((aestronglyMeasurable_effectiveGain hH ht j).const_mul _).sub aestronglyMeasurable_const
  have hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    refine hint_mse.mono' (hf_meas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mseIntegrand_def]
    have hle : ‖f ω‖ ^ 2 ≤ ‖matVec (weightSqrtMatrix w) (channelAction H t ω) -
        stdBasisVec K k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (le_of_eq ?_).trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
      simp [f, matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply,
        channelAction_apply_eq_effectiveGain, stdBasisVec_apply]
    exact hle.trans (le_add_of_nonneg_right (div_nonneg (precoderNormSq_nonneg t ω) hP))
  have hf2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_sq
  have hmul : MemLp (fun ω ↦ (Real.sqrt (w j) : ℂ) * effectiveGain H j t ω) 2 μ :=
    (hf2.add (memLp_const (if j = k then (1 : ℂ) else 0))).ae_eq
      (Eventually.of_forall fun ω ↦ by simp [f])
  have hs : (Real.sqrt (w j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hwj).ne'
  simpa [hs] using hmul.const_mul (Real.sqrt (w j) : ℂ)⁻¹

/-- Exact quadratic expansion of `mseObjective μ w H P k (c • t)` in the complex scalar `c`. -/
theorem mseObjective_smul_formula {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ) (c : ℂ) :
    HasFiniteMSE μ w H P k (c • t) ∧
      mseObjective μ w H P k (c • t) =
        ‖c‖ ^ 2 * (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2 +
          (w k * complexVar μ (effectiveGain H k t) +
            (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
            P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ)) -
          2 * Real.sqrt (w k) * (c * ∫ ω, effectiveGain H k t ω ∂μ).re + 1 := by
  have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2.aestronglyMeasurable
  let term : Fin K → Ω → ℝ := fun j ω ↦
    ‖(Real.sqrt (w j) : ℂ) * (c * effectiveGain H j t ω) - (if j = k then 1 else 0)‖ ^ 2
  have hterm_int : ∀ j, Integrable (term j) μ ∧
      (∫ ω, term j ω ∂μ = if j = k then
        ‖c‖ ^ 2 * (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2 +
          w k * complexVar μ (effectiveGain H k t)) -
          2 * Real.sqrt (w k) * (c * ∫ ω, effectiveGain H k t ω ∂μ).re + 1
      else ‖c‖ ^ 2 * (w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ)) := fun j ↦ by
    rcases eq_or_lt_of_le (hw j) with hw0 | hwpos
    · have h0 : term j = fun _ ↦ if j = k then (1 : ℝ) else 0 := by
        ext ω; by_cases hjk : j = k
        · subst hjk; simp [term, ← hw0]
        · simp [term, ← hw0, hjk]
      rw [h0]
      by_cases hjk : j = k
      · subst hjk; simp [← hw0]
      · simp [← hw0, hjk]
    · have hZj : MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := hg j hwpos
      have hZj1 : Integrable (fun ω ↦ effectiveGain H j t ω) μ :=
        memLp_one_iff_integrable.mp (hZj.mono_exponent one_le_two)
      have hZj2 : Integrable (fun ω ↦ ‖effectiveGain H j t ω‖ ^ 2) μ := hZj.norm.integrable_sq
      have hmul2 : Integrable (fun ω ↦ ‖c‖ ^ 2 * (w j * ‖effectiveGain H j t ω‖ ^ 2)) μ :=
        (hZj2.const_mul (w j)).const_mul (‖c‖ ^ 2)
      by_cases hjk : j = k
      · subst hjk
        have hcross : Integrable (fun ω ↦ 2 * Real.sqrt (w j) *
            (c * effectiveGain H j t ω).re) μ :=
          ((hZj1.const_mul c).re).const_mul (2 * Real.sqrt (w j))
        have heq : term j = fun ω ↦ (‖c‖ ^ 2 * (w j * ‖effectiveGain H j t ω‖ ^ 2) -
            2 * Real.sqrt (w j) * (c * effectiveGain H j t ω).re) + 1 := by
          ext ω
          simp only [term, ite_true]
          rw [norm_sub_sq (𝕜 := ℂ), norm_one, one_pow, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hwpos.le]
          have hre : RCLike.re (inner ℂ ((Real.sqrt (w j) : ℂ) * (c * effectiveGain H j t ω)) 1) =
              Real.sqrt (w j) * (c * effectiveGain H j t ω).re := by
            rw [RCLike.re_eq_complex_re, RCLike.inner_apply, one_mul, Complex.conj_re,
              Complex.re_ofReal_mul]
          rw [hre]; ring
        rw [heq]
        refine ⟨(hmul2.sub hcross).add (integrable_const 1), ?_⟩
        rw [integral_add (f := fun ω ↦ ‖c‖ ^ 2 * (w j * ‖effectiveGain H j t ω‖ ^ 2) -
            2 * Real.sqrt (w j) * (c * effectiveGain H j t ω).re) (g := fun _ ↦ 1)
            (hmul2.sub hcross) (integrable_const 1),
          integral_sub (f := fun ω ↦ ‖c‖ ^ 2 * (w j * ‖effectiveGain H j t ω‖ ^ 2))
            (g := fun ω ↦ 2 * Real.sqrt (w j) * (c * effectiveGain H j t ω).re) hmul2 hcross,
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul, integral_const_mul (2 * Real.sqrt (w j)),
          show (fun ω ↦ (c * effectiveGain H j t ω).re) =
            fun ω ↦ RCLike.re (c * effectiveGain H j t ω) from rfl,
          integral_re (hZj1.const_mul c), integral_const_mul c, RCLike.re_eq_complex_re,
          ← complexVar_add_norm_sq_integral_eq hZj]
        simp only [ite_true]; ring
      · have heq : term j = fun ω ↦ ‖c‖ ^ 2 * (w j * ‖effectiveGain H j t ω‖ ^ 2) := by
          ext ω
          simp only [term, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, sub_zero, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hwpos.le]
          ring
        rw [heq]
        refine ⟨hmul2, ?_⟩
        rw [integral_const_mul, integral_const_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  have hp_int : Integrable (fun ω ↦ precoderNormSq (c • t) ω / P) μ := by
    have heq : (fun ω ↦ precoderNormSq (c • t) ω / P) =
        fun ω ↦ (‖c‖ ^ 2 * P⁻¹) * precoderNormSq t ω := by
      ext ω; rw [precoderNormSq_smul, div_eq_mul_inv]; ring
    rw [heq]
    exact (integrable_precoderNormSq ht).const_mul _
  have hm_eq : mseIntegrand w H P k (c • t) =
      fun ω ↦ (∑ j : Fin K, term j ω) + precoderNormSq (c • t) ω / P := by
    ext ω; rw [mseIntegrand_def, EuclideanSpace.norm_sq_eq]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [term, matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply,
      channelAction_apply_eq_effectiveGain, effectiveGain_smul, stdBasisVec_apply]
  have hm_int : Integrable (mseIntegrand w H P k (c • t)) μ :=
    hm_eq ▸ (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hterm_int j).1).add hp_int
  have hfin : HasFiniteMSE μ w H P k (c • t) := by
    rw [hasFiniteMSE_def, mseENNReal_def]
    exact (lintegral_ofReal_ne_top_iff_integrable
      (aestronglyMeasurable_mseIntegrand hH P (fun l ↦ (ht_meas l).const_smul c) k)
      (Eventually.of_forall fun ω ↦ by
        rw [mseIntegrand_def]
        exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg _ ω) hP.le))).mpr hm_int
      |>.lt_top
  refine ⟨hfin, ?_⟩
  rw [mseObjective_def, mseENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun ω ↦ by
      rw [mseIntegrand_def]
      exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg _ ω) hP.le)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ by
      rw [mseIntegrand_def]
      exact add_nonneg (sq_nonneg _) (div_nonneg (precoderNormSq_nonneg _ ω) hP.le))]
  rw [hm_eq, integral_add (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    (hterm_int j).1) hp_int, integral_finsetSum Finset.univ fun j _ ↦ (hterm_int j).1]
  simp_rw [(hterm_int _).2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have her : (∑ j ∈ Finset.univ.erase k,
      if j = k then
        ‖c‖ ^ 2 * (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2 +
          w k * complexVar μ (effectiveGain H k t)) -
          2 * Real.sqrt (w k) * (c * ∫ ω, effectiveGain H k t ω ∂μ).re + 1
      else ‖c‖ ^ 2 * (w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ)) =
      ‖c‖ ^ 2 * ∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]
  have hpv : (∫ ω, precoderNormSq (c • t) ω / P ∂μ) =
      ‖c‖ ^ 2 * (P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
    have heq : (fun ω ↦ precoderNormSq (c • t) ω / P) =
        fun ω ↦ (‖c‖ ^ 2 * P⁻¹) * precoderNormSq t ω := by
      ext ω; rw [precoderNormSq_smul, div_eq_mul_inv]; ring
    rw [heq, integral_const_mul, mul_assoc]
  rw [her, hpv]; ring

/-- Lower-to-upper rate bound `-log₂(MSE_k(t)) ≤ uatfRate μ H w P t k` for finite-MSE precoders
(`HasFiniteMSE μ w H P k t`, `ms.tex:490`). -/
theorem neg_logb2_mseObjective_le_uatfRate {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hmse : HasFiniteMSE μ w H P k t) :
    -Real.logb 2 (mseObjective μ w H P k t) ≤ uatfRate μ H w P t k := by
  rcases eq_or_lt_of_le (hw k) with hwk0 | hwkpos
  · have h1le : 1 ≤ mseObjective μ w H P k t := by
      have hle : ∀ ω, (1 : ℝ) ≤ mseIntegrand w H P k t ω := fun ω ↦ by
        rw [mseIntegrand_def, EuclideanSpace.norm_sq_eq]
        have hk1 : (1 : ℝ) ≤ ∑ j : Fin K, ‖(matVec (weightSqrtMatrix w)
            (channelAction H t ω) - stdBasisVec K k) j‖ ^ 2 := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
          simp [matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply, ← hwk0,
            stdBasisVec_apply]
        linarith [div_nonneg (precoderNormSq_nonneg t ω) hP.le]
      have heq1 : (1 : ℝ) = (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ).toReal := by simp
      rw [mseObjective_def, mseENNReal_def, heq1]
      exact ENNReal.toReal_mono
        (by have h := hmse; rw [hasFiniteMSE_def, mseENNReal_def] at h; exact h.ne)
        (lintegral_mono (μ := μ) fun ω ↦ by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hle ω))
    have hlog0 : 0 ≤ Real.logb 2 (mseObjective μ w H P k t) :=
      Real.logb_nonneg (by norm_num) h1le
    linarith [uatfRate_nonneg μ H hw hP.le t k]
  · have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
      (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2.aestronglyMeasurable
    have hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := fun j hwj ↦
      memLp_effectiveGain_of_hasFiniteMSE hH hP.le hwj ht_meas hmse
    have hform := (mseObjective_smul_formula hH hw hP k ht hg 1).2
    rw [one_smul, norm_one, one_pow, one_mul, one_mul] at hform
    set m : ℂ := ∫ ω, effectiveGain H k t ω ∂μ
    set den : ℝ := w k * complexVar μ (effectiveGain H k t) +
      (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
      P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ
    have hden_nn : 0 ≤ den := add_nonneg (add_nonneg (mul_nonneg (hw k) (complexVar_nonneg _ _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg (inv_pos.mpr hP).le (integral_precoderNormSq_nonneg μ t))
    rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
    · have hp0 : ∫ ω, precoderNormSq t ω ∂μ = 0 := by
        have h1 : 0 ≤ w k * complexVar μ (effectiveGain H k t) :=
          mul_nonneg (hw k) (complexVar_nonneg _ _)
        have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
            w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (integral_nonneg fun _ ↦ sq_nonneg _)
        have h3 : 0 ≤ P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ :=
          mul_nonneg (inv_pos.mpr hP).le (integral_precoderNormSq_nonneg μ t)
        exact (mul_eq_zero.mp (by linarith : P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ = 0)).resolve_left
          (inv_pos.mpr hP).ne'
      have hz := (integral_precoderNormSq_eq_zero_iff ht).mp hp0
      have hm0 : m = 0 := by
        have hgain : effectiveGain H k t =ᵐ[μ] 0 := by
          filter_upwards [ae_all_iff.mpr hz] with ω hω
          simp [effectiveGain_def, hω]
        simp [m, integral_congr_ae hgain]
      rw [hform, hm0, ← hden0]
      simp [uatfRate_nonneg μ H hw hP.le t k]
    · set D : ℝ := w k * ‖m‖ ^ 2 + den
      have hD_pos : 0 < D := by nlinarith [sq_nonneg ‖m‖]
      have hsinr_eq : (1 + uatfSINR μ H w P t k)⁻¹ = den / D := by
        rw [uatfSINR_eq_real hw hP ht hg k]
        change (1 + (w k * ‖m‖ ^ 2) / den)⁻¹ = den / (w k * ‖m‖ ^ 2 + den)
        field_simp [hden_pos.ne', hD_pos.ne']; ring
      have hinv_le : (1 + uatfSINR μ H w P t k)⁻¹ ≤ mseObjective μ w H P k t := by
        rw [hsinr_eq, hform, div_le_iff₀ hD_pos]
        have hmre : m.re ^ 2 ≤ ‖m‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg m.im]
        have hsq : 0 ≤ (D - Real.sqrt (w k) * m.re) ^ 2 := sq_nonneg _
        have hsw : Real.sqrt (w k) ^ 2 = w k := Real.sq_sqrt (hw k)
        have hDdef : D = w k * ‖m‖ ^ 2 + den := rfl
        nlinarith [mul_nonneg hD_pos.le (sub_nonneg.mpr hmre),
          show w k * m.re ^ 2 = (Real.sqrt (w k) * m.re) ^ 2 by rw [mul_pow, hsw]]
      have hinv_pos : 0 < (1 + uatfSINR μ H w P t k)⁻¹ := by
        rw [hsinr_eq]; exact div_pos hden_pos hD_pos
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hinv_pos hinv_le
      rw [Real.logb_inv] at hlog_le
      rw [uatfRate_def]; linarith

/-- Existence of a scalar multiplier `c : ℂ` making `mseObjective μ w H P k (c • t)` equal
`(1 + uatfSINR μ H w P t k)⁻¹` (`ms.tex:483-498`). -/
theorem exists_smul_mseObjective_eq_inv_one_add_uatfSINR {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ) :
    ∃ c : ℂ, HasFiniteMSE μ w H P k (c • t) ∧
      mseObjective μ w H P k (c • t) = (1 + uatfSINR μ H w P t k)⁻¹ ∧
      uatfRate μ H w P t k = -Real.logb 2 (mseObjective μ w H P k (c • t)) := by
  by_cases hcase : w k = 0 ∨ ∫ ω, precoderNormSq t ω ∂μ = 0
  · refine ⟨0, ?_⟩
    have h0 := mseObjective_smul_formula hH hw hP k ht hg 0
    have hmse0 : mseObjective μ w H P k 0 = 1 := by
      have hz : ((0 : ℂ) • t) = 0 := zero_smul ℂ t
      rw [hz] at h0; simpa using h0.2
    have hsinr0 : uatfSINR μ H w P t k = 0 := by
      rcases hcase with hwk0 | hp0
      · exact uatfSINR_zero_weight μ H hwk0 P t
      · exact uatfSINR_zero_of_ae_zero w P ht ((integral_precoderNormSq_eq_zero_iff ht).mp hp0) k
    have hz : ((0 : ℂ) • t) = 0 := zero_smul ℂ t
    refine ⟨h0.1, by rw [hz, hmse0, hsinr0]; norm_num,
      by rw [uatfRate_def, hsinr0, hz, hmse0]; simp⟩
  · push Not at hcase
    have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hcase.1)
    have hp_pos : 0 < ∫ ω, precoderNormSq t ω ∂μ :=
      lt_of_le_of_ne (integral_precoderNormSq_nonneg μ t) (Ne.symm hcase.2)
    set m : ℂ := ∫ ω, effectiveGain H k t ω ∂μ
    set den : ℝ := w k * complexVar μ (effectiveGain H k t) +
      (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
      P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ
    have hden_pos : 0 < den := by
      have h1 : 0 ≤ w k * complexVar μ (effectiveGain H k t) :=
        mul_nonneg (hw k) (complexVar_nonneg _ _)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k,
          w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h3 : 0 < P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ := mul_pos (inv_pos.mpr hP) hp_pos
      linarith
    set D : ℝ := w k * ‖m‖ ^ 2 + den
    have hD_pos : 0 < D := by nlinarith [sq_nonneg ‖m‖]
    let c : ℂ := ((Real.sqrt (w k) : ℂ) * star m) / (D : ℂ)
    have hform := mseObjective_smul_formula hH hw hP k ht hg c
    have hsinr_eq : (1 + uatfSINR μ H w P t k)⁻¹ = den / D := by
      rw [uatfSINR_eq_real hw hP ht hg k]
      change (1 + (w k * ‖m‖ ^ 2) / den)⁻¹ = den / (w k * ‖m‖ ^ 2 + den)
      field_simp [hden_pos.ne', hD_pos.ne']; ring
    have hval : mseObjective μ w H P k (c • t) = (1 + uatfSINR μ H w P t k)⁻¹ := by
      rw [hform.2, hsinr_eq]
      have hcnorm : ‖c‖ ^ 2 = (w k * ‖m‖ ^ 2) / D ^ 2 := by
        simp only [c, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, Real.norm_of_nonneg hD_pos.le,
          div_pow, mul_pow, Real.sq_sqrt hwk_pos.le]
      have hcre : (c * m).re = Real.sqrt (w k) * ‖m‖ ^ 2 / D := by
        simp only [c, div_mul_eq_mul_div, mul_assoc]
        have hst : star m * m = ((‖m‖ ^ 2 : ℝ) : ℂ) := by
          rw [show star m = starRingEnd ℂ m from rfl, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        rw [hst, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hcnorm, hcre]
      change ((w k * ‖m‖ ^ 2) / D ^ 2) * D -
          2 * Real.sqrt (w k) * (Real.sqrt (w k) * ‖m‖ ^ 2 / D) + 1 = den / D
      have hsw : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt hwk_pos.le
      have hDne : D ≠ 0 := hD_pos.ne'
      have hDdef : D = w k * ‖m‖ ^ 2 + den := rfl
      field_simp [hDne]
      nlinarith [hsw]
    refine ⟨c, hform.1, hval, ?_⟩
    rw [hval, Real.logb_inv, neg_neg, uatfRate_def]

/-- Equality `uatfRate μ H w P t k = -log₂(MSE_k(t))` for any team-optimal precoder
(`ms.tex:498`). -/
theorem uatfRate_eq_neg_logb2_mseObjective_of_isTeamOptimal {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamOptimal μ S w H P k t) :
    uatfRate μ H w P t k = -Real.logb 2 (mseObjective μ w H P k t) := by
  have ht' := ht
  rw [isTeamOptimal_def] at ht'
  have ht_p : IsTeamPrecoder μ S t := ht'.1
  have hmse_t : HasFiniteMSE μ w H P k t := ht'.2.1
  have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht_p l)).2.aestronglyMeasurable
  have hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := fun j hwj ↦
    memLp_effectiveGain_of_hasFiniteMSE hH hP.le hwj ht_meas hmse_t
  obtain ⟨c, hmse_c, _, hrate_c⟩ :=
    exists_smul_mseObjective_eq_inv_one_add_uatfSINR hH hw hP k ht_p hg
  have hle_enn : mseENNReal μ w H P k t ≤ mseENNReal μ w H P k (c • t) :=
    ht'.2.2 (c • t) (isTeamPrecoder_smul ht_p c)
  have hle_real : mseObjective μ w H P k t ≤ mseObjective μ w H P k (c • t) := by
    rw [mseObjective_def, mseObjective_def]
    exact ENNReal.toReal_mono (by have h := hmse_c; rw [hasFiniteMSE_def] at h; exact h.ne)
      hle_enn
  have hpos_t := mseObjective_pos_of_hasFiniteMSE hH hP k ht_meas hmse_t
  have hupper : uatfRate μ H w P t k ≤ -Real.logb 2 (mseObjective μ w H P k t) := by
    rw [hrate_c, neg_le_neg_iff]
    exact Real.logb_le_logb_of_le (by norm_num) hpos_t hle_real
  exact le_antisymm hupper (neg_logb2_mseObjective_le_uatfRate hH hw hP k ht_p hmse_t)

end MseToSinr

/-! ### 5. M-Matrix UL-DL Power Allocation Duality (`ms.tex:518-524`) -/

section PowerAllocationDuality

/-- Abstract Z-matrix transpose duality: if `M` is a Z-matrix and `M *ᵥ v ≥ c₀ > 0` for some
strictly positive vector `v > 0`, then `M` is a nonsingular M-matrix and
`u := (Mᵀ)⁻¹ *ᵥ c₀` satisfies `u ≥ 0`, `Mᵀ *ᵥ u = c₀`, and `∑ i, u i ≤ ∑ i, v i`
(`ms.tex:518-524`). -/
theorem zMatrix_transpose_duality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMv : ∀ i, c₀ ≤ (M *ᵥ v) i) :
    M.IsNonsingularMMatrix ∧
      let u := (Mᵀ)⁻¹ *ᵥ (fun _ ↦ c₀)
      (∀ i, 0 ≤ u i) ∧ Mᵀ *ᵥ u = (fun _ ↦ c₀) ∧ ∑ i, u i ≤ ∑ i, v i := by
  let B : Matrix ι ι ℝ := M * Matrix.diagonal v
  have hB_diag_pos : ∀ i, 0 < B i i := fun i ↦ by
    have hrow : B i i + ∑ j ∈ Finset.univ.erase i, B i j = (M *ᵥ v) i := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i)]
      simp [B, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    have hoff_np : ∑ j ∈ Finset.univ.erase i, B i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ by
        simp only [B, Matrix.mul_diagonal]
        exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm)
          (hv j).le
    linarith [hMv i]
  have hB_dom : B.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    rw [Matrix.offDiagRowSum_def, Real.norm_of_nonneg (hB_diag_pos i).le]
    have hrow : B i i + ∑ j ∈ Finset.univ.erase i, B i j = (M *ᵥ v) i := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i)]
      simp [B, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    have hoff_eq : ∑ j ∈ Finset.univ.erase i, ‖B i j‖ = -∑ j ∈ Finset.univ.erase i, B i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Real.norm_eq_abs, abs_of_nonpos (by
        simp only [B, Matrix.mul_diagonal]
        exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (hv j).le)]
    linarith [hMv i]
  have hBP : B.IsPMatrix :=
    Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hB_dom hB_diag_pos
  have hMP : M.IsPMatrix := (Matrix.isPMatrix_mul_diagonal_iff hv).mp hBP
  have hNM : M.IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hMP⟩
  have hdetT : IsUnit (Mᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hNM.isUnit
  let u : ι → ℝ := (Mᵀ)⁻¹ *ᵥ (fun _ ↦ c₀)
  have hu_sys : Mᵀ *ᵥ u = (fun _ ↦ c₀) := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have hu_nn : ∀ i, 0 ≤ u i := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let S : Finset ι := Finset.univ.filter fun j ↦ u j < 0
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hMv_neg : ∑ j ∈ S, (M *ᵥ v) j * u j < 0 :=
      Finset.sum_neg (fun j hj ↦ mul_neg_of_pos_of_neg (lt_of_lt_of_le hc₀ (hMv j))
        (Finset.mem_filter.mp hj).2) hS_ne
    have hsum_ge : 0 ≤ ∑ j ∈ S, (M *ᵥ v) j * u j := by
      have hexp : ∑ j ∈ S, (M *ᵥ v) j * u j =
          ∑ k : ι, v k * ∑ j ∈ S, M j k * u j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv k).le ?_
      by_cases hkS : k ∈ S
      · have htot : ∑ j : ι, M j k * u j = c₀ := by
          have hk := congrFun hu_sys k
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hk
        have hcompl : ∑ j ∈ Sᶜ, M j k * u j ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ by
            have hjk : j ≠ k := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hkS)
            have huj : 0 ≤ u j := not_lt.mp fun hlt ↦
              (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hjk) huj
        have hsplit := Finset.sum_add_sum_compl S (fun j ↦ M j k * u j)
        linarith
      · refine Finset.sum_nonneg fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hkS (h ▸ hj)
        exact mul_nonneg_of_nonpos_of_nonpos (hZ.offDiag_nonpos hjk)
          (Finset.mem_filter.mp hj).2.le
    linarith
  have hsum : ∑ i, u i ≤ ∑ i, v i := by
    have hdot : (M *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (Mᵀ *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hle1 : c₀ * ∑ i, u i ≤ (M *ᵥ v) ⬝ᵥ u := by
      rw [Finset.mul_sum, dotProduct]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hMv i) (hu_nn i)
    have hEq2 : v ⬝ᵥ (Mᵀ *ᵥ u) = c₀ * ∑ i, v i := by
      simp only [dotProduct, hu_sys, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact le_of_mul_le_mul_left (hle1.trans (hdot.trans hEq2).le) hc₀
  exact ⟨hNM, hu_nn, hu_sys, hsum⟩

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Uplink-to-downlink power allocation duality (`ms.tex:518-524`). -/
theorem ul_to_dl_power_allocation {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) {P : ℝ} (hP : 0 < P)
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ k, IsTeamPrecoder μ S (t k)) :
    ∃ p : Fin K → ℝ, (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p ≤ ∑ k, P * w k ∧
      ∀ k, hardeningSINR μ H p t k = uatfSINR μ H w P (t k) k := by
  classical
  let A : Finset (Fin K) := Finset.univ.filter fun k ↦ 0 < uatfSINR μ H w P (t k) k
  let E : Fin K → ℝ := fun k ↦ ∫ ω, precoderNormSq (t k) ω ∂μ
  let V : Fin K → ℝ := fun i ↦ (complexVarENNReal μ (effectiveGain H i (t i))).toReal
  let G : Fin K → Fin K → ℝ := fun i j ↦
    (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H i (t j) ω‖ ^ 2) ∂μ).toReal
  have hA_info : ∀ k ∈ A, 0 < w k ∧ 0 < E k ∧
      complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ ∧
      (∀ j ∈ Finset.univ.erase k, 0 < w j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j (t k) ω‖ ^ 2) ∂μ ≠ ⊤) ∧
      uatfSINR μ H w P (t k) k =
        (w k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
          (w k * V k + (∑ j ∈ Finset.univ.erase k, w j * G j k) + P⁻¹ * E k) :=
    fun k hk ↦ uatfSINR_eq_real_of_pos hw hP (ht k) (Finset.mem_filter.mp hk).2
  have hw_pos : ∀ k ∈ A, 0 < w k := fun k hk ↦ (hA_info k hk).1
  have hE_pos : ∀ k ∈ A, 0 < E k := fun k hk ↦ (hA_info k hk).2.1
  have hvar_ne : ∀ k ∈ A, complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ :=
    fun k hk ↦ (hA_info k hk).2.2.1
  have hinter_ne : ∀ k ∈ A, ∀ j ∈ Finset.univ.erase k, 0 < w j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j (t k) ω‖ ^ 2) ∂μ ≠ ⊤ :=
    fun k hk ↦ (hA_info k hk).2.2.2.1
  have hsinr_eq : ∀ k ∈ A, uatfSINR μ H w P (t k) k =
      (w k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
        (w k * V k + (∑ j ∈ Finset.univ.erase k, w j * G j k) + P⁻¹ * E k) :=
    fun k hk ↦ (hA_info k hk).2.2.2.2
  have hV_nn : ∀ i, 0 ≤ V i := fun _ ↦ ENNReal.toReal_nonneg
  have hG_nn : ∀ i j, 0 ≤ G i j := fun _ _ ↦ ENNReal.toReal_nonneg
  let dInv : ↥A → ℝ := fun k ↦
    ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2 / (uatfSINR μ H w P (t k.1) k.1 * E k.1)
  let B : Matrix ↥A ↥A ℝ := Matrix.of fun i j ↦
    (if i = j then V i.1 else G i.1 j.1) / E j.1
  let M : Matrix ↥A ↥A ℝ := Matrix.diagonal dInv - B
  have hZ : Mᵀ.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, B, Matrix.of_apply]
    rw [Matrix.diagonal_apply_ne dInv hij.symm, ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm,
      zero_sub, neg_nonpos]
    exact div_nonneg (hG_nn j.1 i.1) (hE_pos i.1 i.2).le
  have hMv : ∀ k : ↥A, P⁻¹ ≤ (Mᵀ *ᵥ fun i : ↥A ↦ w i.1) k := fun k ↦ by
    have hkA := k.2
    have hEk := hE_pos k.1 hkA
    have hwk := hw_pos k.1 hkA
    have hsinr : 0 < uatfSINR μ H w P (t k.1) k.1 := (Finset.mem_filter.mp hkA).2
    have hden_pos : 0 < w k.1 * V k.1 +
        (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) + P⁻¹ * E k.1 := by
      have h1 : 0 ≤ w k.1 * V k.1 := mul_nonneg (hw k.1) (hV_nn k.1)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k.1, w j * G j k.1 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (hG_nn j k.1)
      linarith [mul_pos (inv_pos.mpr hP) hEk]
    have hnum_eq : dInv k * w k.1 =
        (w k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) + P⁻¹ * E k.1) /
          E k.1 := by
      have hdef := hsinr_eq k.1 hkA
      have hnorm_pos : 0 < ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2 := by
        have hmul_pos : 0 < ((w k.1 * ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2) /
            (w k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) + P⁻¹ * E k.1)) *
            (w k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) + P⁻¹ * E k.1) :=
          mul_pos (hdef ▸ hsinr) hden_pos
        rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul_pos
        exact pos_of_mul_pos_right hmul_pos hwk.le
      have hnorm_ne : ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ≠ 0 :=
        fun h ↦ by simp [h] at hnorm_pos
      dsimp only [dInv]; rw [hdef]
      field_simp [hden_pos.ne', hEk.ne', hwk.ne', hnorm_ne]
    have hsum_le : ∑ j ∈ Finset.univ.erase k, B j k * w j.1 ≤
        (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) / E k.1 := by
      have hsub_eq : ∑ j ∈ Finset.univ.erase k, B j k * w j.1 =
          (∑ j ∈ Finset.univ.erase k, w j.1 * G j.1 k.1) / E k.1 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp only [B, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]; ring
      rw [hsub_eq]
      refine div_le_div_of_nonneg_right ?_ hEk.le
      have hinj : ∑ j ∈ Finset.univ.erase k, w j.1 * G j.1 k.1 =
          ∑ j ∈ A.erase k.1, w j * G j k.1 := by
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase k.1 (Finset.subset_univ A))
        (fun j _ _ ↦ mul_nonneg (hw j) (hG_nn j k.1))
    have hdiag_B : B k k * w k.1 = w k.1 * V k.1 / E k.1 := by
      simp only [B, Matrix.of_apply, ite_true]; ring
    have hrow : (Mᵀ *ᵥ fun i : ↥A ↦ w i.1) k = dInv k * w k.1 - B k k * w k.1 -
        ∑ j ∈ Finset.univ.erase k, B j k * w j.1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.sub_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp
    rw [hrow, hnum_eq, hdiag_B]
    have hsplit : (w k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) +
        P⁻¹ * E k.1) / E k.1 - w k.1 * V k.1 / E k.1 =
        (∑ j ∈ Finset.univ.erase k.1, w j * G j k.1) / E k.1 + P⁻¹ := by
      field_simp [hEk.ne']; ring
    linarith
  obtain ⟨_, htp_nn, htp_sys, htp_sum⟩ :=
    zMatrix_transpose_duality hZ (fun i ↦ hw_pos i.1 i.2) (inv_pos.mpr hP) hMv
  set tp : ↥A → ℝ := (Mᵀᵀ)⁻¹ *ᵥ (fun _ ↦ P⁻¹)
  have htp_sys' : M *ᵥ tp = fun _ ↦ P⁻¹ := by simpa [tp, Matrix.transpose_transpose] using htp_sys
  let p : Fin K → ℝ := fun k ↦ if hk : k ∈ A then tp ⟨k, hk⟩ * P / E k else 0
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ by
    by_cases hk : k ∈ A
    · simp only [p, hk, ↓reduceDIte]
      exact div_nonneg (mul_nonneg (htp_nn ⟨k, hk⟩) hP.le) (hE_pos k hk).le
    · simp [p, hk]
  have hpow : avgTransmitPower μ t p ≤ ∑ k, P * w k := by
    rw [avgTransmitPower_def]
    have hsum_A : ∑ k : Fin K, p k * E k = P * ∑ k : ↥A, tp k := by
      calc ∑ k : Fin K, p k * E k
          = ∑ k ∈ A, p k * E k + ∑ k ∈ Aᶜ, p k * E k := (Finset.sum_add_sum_compl A _).symm
        _ = ∑ k ∈ A, p k * E k := by
            rw [Finset.sum_eq_zero (s := Aᶜ) (fun k hk ↦ by simp [p, Finset.mem_compl.mp hk]),
              add_zero]
        _ = ∑ k : ↥A, p k.1 * E k.1 := (Finset.sum_coe_sort A (fun k ↦ p k * E k)).symm
        _ = P * ∑ k : ↥A, tp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [p, k.2, ↓reduceDIte]
            field_simp [(hE_pos k.1 k.2).ne']
    have hw_sum : ∑ k : ↥A, w k.1 ≤ ∑ k : Fin K, w k := by
      have hcoe : ∑ k : ↥A, w k.1 = ∑ k ∈ A, w k := Finset.sum_coe_sort A w
      rw [hcoe]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun j _ _ ↦ hw j)
    have hsum_le' : P * ∑ k : ↥A, tp k ≤ P * ∑ k : Fin K, w k :=
      mul_le_mul_of_nonneg_left (htp_sum.trans hw_sum) hP.le
    simpa [E, hsum_A, Finset.mul_sum] using hsum_le'
  refine ⟨p, hp_nn, hpow, fun k ↦ ?_⟩
  by_cases hk : k ∈ A
  · have hEk := hE_pos k hk
    have hsinr : 0 < uatfSINR μ H w P (t k) k := (Finset.mem_filter.mp hk).2
    have hrow := congrFun htp_sys' ⟨k, hk⟩
    have hrow_exp : dInv ⟨k, hk⟩ * tp ⟨k, hk⟩ - B ⟨k, hk⟩ ⟨k, hk⟩ * tp ⟨k, hk⟩ -
        ∑ j ∈ Finset.univ.erase ⟨k, hk⟩, B ⟨k, hk⟩ j * tp j = P⁻¹ := by
      rw [← hrow]; simp only [Matrix.mulVec, dotProduct, M, Matrix.sub_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
      simp
    have hpk_E : p k * E k = P * tp ⟨k, hk⟩ := by
      simp only [p, hk, ↓reduceDIte]; field_simp [hEk.ne']
    have hsum_inter : ∑ j ∈ Finset.univ.erase k, p j * G k j =
        P * ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : ↥A), B ⟨k, hk⟩ j * tp j := by
      rw [Finset.mul_sum]
      have hinj : ∑ j ∈ A.erase k, p j * G k j =
          ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : ↥A), P * (B ⟨k, hk⟩ j * tp j) := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).2⟩)
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩, rfl⟩)
          (fun j hj ↦ ?_)
        have hjA := (Finset.mem_erase.mp hj).2
        have hjk : (⟨k, hk⟩ : ↥A) ≠ ⟨j, hjA⟩ := fun h ↦
          (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h).symm
        simp only [B, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, p, hjA,
          ↓reduceDIte]
        field_simp [(hE_pos j hjA).ne']
      rw [← hinj, ← Finset.sum_subset (Finset.erase_subset_erase k (Finset.subset_univ A))]
      intro j hj hjnA
      have hjnot : j ∉ A := fun h ↦ hjnA (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, h⟩)
      simp [p, hjnot]
    have hscaled : p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2 / uatfSINR μ H w P (t k) k =
        p k * V k + (∑ j ∈ Finset.univ.erase k, p j * G k j) + 1 := by
      have hmulP := congrArg (P * ·) hrow_exp
      rw [mul_sub, mul_sub, mul_inv_cancel₀ hP.ne'] at hmulP
      have h1 : P * (dInv ⟨k, hk⟩ * tp ⟨k, hk⟩) =
          p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2 / uatfSINR μ H w P (t k) k := by
        dsimp only [dInv]; field_simp [hEk.ne', hsinr.ne', hP.ne']
        rw [mul_comm, ← mul_assoc, mul_comm (tp ⟨k, hk⟩) P, ← hpk_E]; ring
      have h2 : P * (B ⟨k, hk⟩ ⟨k, hk⟩ * tp ⟨k, hk⟩) = p k * V k := by
        simp only [B, Matrix.of_apply, ite_true]; field_simp [hEk.ne']
        rw [mul_comm, ← mul_assoc, mul_comm (tp ⟨k, hk⟩) P, ← hpk_E]; ring
      linarith [h1, h2, hsum_inter, hmulP]
    have hden_dl : 0 < p k * V k + (∑ j ∈ Finset.univ.erase k, p j * G k j) + 1 := by
      have h1 : 0 ≤ p k * V k := mul_nonneg (hp_nn k) (hV_nn k)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * G k j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_nn j) (hG_nn k j)
      linarith
    have hj_ne : ∀ j ∈ Finset.univ.erase k, 0 < p j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤ := by
      intro j hjmem hpj
      have hjA : j ∈ A := by
        by_contra hnot
        have hpj0 : p j = 0 := by simp [p, hnot]
        exact hpj.ne' hpj0
      exact hinter_ne j hjA k
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjmem).1.symm, Finset.mem_univ k⟩)
        (hw_pos k hk)
    have hmul := congrArg (· * uatfSINR μ H w P (t k) k) hscaled
    rw [div_mul_cancel₀ _ hsinr.ne'] at hmul
    rw [hardeningSINR_eq_real_of_ne_top hp_nn (fun _ ↦ hvar_ne k hk) hj_ne]
    exact (div_eq_iff hden_dl.ne').mpr (hmul.trans (mul_comm _ _))
  · have h0 : uatfSINR μ H w P (t k) k = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
        (uatfSINR_nonneg μ H hw hP.le (t k) k)
    have hpk0 : p k = 0 := by simp [p, hk]
    rw [hardeningSINR_zero_power μ H hpk0 t, h0]

/-- Downlink-to-uplink power allocation duality (`ms.tex:518-524`). -/
theorem dl_to_ul_power_allocation {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) {P : ℝ} (hP : 0 < P)
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ k, IsTeamPrecoder μ S (t k)) :
    ∃ w : Fin K → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, P * w k ≤ avgTransmitPower μ t p ∧
      ∀ k, uatfSINR μ H w P (t k) k = hardeningSINR μ H p t k := by
  classical
  let A : Finset (Fin K) := Finset.univ.filter fun k ↦ 0 < hardeningSINR μ H p t k
  let E : Fin K → ℝ := fun k ↦ ∫ ω, precoderNormSq (t k) ω ∂μ
  let V : Fin K → ℝ := fun i ↦ (complexVarENNReal μ (effectiveGain H i (t i))).toReal
  let G : Fin K → Fin K → ℝ := fun i j ↦
    (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H i (t j) ω‖ ^ 2) ∂μ).toReal
  have hE_pos : ∀ k ∈ A, 0 < E k := fun k hk ↦ by
    have hsinr : 0 < hardeningSINR μ H p t k := (Finset.mem_filter.mp hk).2
    refine lt_of_le_of_ne (integral_precoderNormSq_nonneg μ (t k)) fun h0 ↦ ?_
    have hz := (integral_precoderNormSq_eq_zero_iff (ht k)).mp h0.symm
    linarith [hardeningSINR_zero_of_ae_zero H p hz]
  have hA_info : ∀ k ∈ A, 0 < p k ∧
      complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ ∧
      (∀ j ∈ Finset.univ.erase k, 0 < p j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤) ∧
      hardeningSINR μ H p t k =
        (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
          (p k * V k + (∑ j ∈ Finset.univ.erase k, p j * G k j) + 1) :=
    fun k hk ↦ hardeningSINR_eq_real_of_pos hp (Finset.mem_filter.mp hk).2
  have hp_pos : ∀ k ∈ A, 0 < p k := fun k hk ↦ (hA_info k hk).1
  have hvar_ne : ∀ k ∈ A, complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ :=
    fun k hk ↦ (hA_info k hk).2.1
  have hinter_ne : ∀ k ∈ A, ∀ j ∈ Finset.univ.erase k, 0 < p j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤ :=
    fun k hk ↦ (hA_info k hk).2.2.1
  have hsinr_eq : ∀ k ∈ A, hardeningSINR μ H p t k =
      (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
        (p k * V k + (∑ j ∈ Finset.univ.erase k, p j * G k j) + 1) :=
    fun k hk ↦ (hA_info k hk).2.2.2
  have hV_nn : ∀ i, 0 ≤ V i := fun _ ↦ ENNReal.toReal_nonneg
  have hG_nn : ∀ i j, 0 ≤ G i j := fun _ _ ↦ ENNReal.toReal_nonneg
  let tp : ↥A → ℝ := fun k ↦ p k.1 * E k.1 / P
  have htp_pos : ∀ k : ↥A, 0 < tp k := fun k ↦
    div_pos (mul_pos (hp_pos k.1 k.2) (hE_pos k.1 k.2)) hP
  let dInv : ↥A → ℝ := fun k ↦
    ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2 / (hardeningSINR μ H p t k.1 * E k.1)
  let B : Matrix ↥A ↥A ℝ := Matrix.of fun i j ↦
    (if i = j then V i.1 else G i.1 j.1) / E j.1
  let M : Matrix ↥A ↥A ℝ := Matrix.diagonal dInv - B
  have hZ : M.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    simp only [M, Matrix.sub_apply, Matrix.diagonal_apply_ne dInv hij, zero_sub, neg_nonpos,
      B, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact div_nonneg (hG_nn i.1 j.1) (hE_pos j.1 j.2).le
  have hMv : ∀ k : ↥A, P⁻¹ ≤ (M *ᵥ tp) k := fun k ↦ by
    have hkA := k.2
    have hEk := hE_pos k.1 hkA
    have hpk := hp_pos k.1 hkA
    have hsinr : 0 < hardeningSINR μ H p t k.1 := (Finset.mem_filter.mp hkA).2
    have hden_pos : 0 < p k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) + 1 := by
      have h1 : 0 ≤ p k.1 * V k.1 := mul_nonneg (hp k.1) (hV_nn k.1)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hG_nn k.1 j)
      linarith
    have hdef := hsinr_eq k.1 hkA
    have hnorm_pos : 0 < ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2 := by
      have hmul_pos : 0 < ((p k.1 * ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ^ 2) /
          (p k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) + 1)) *
          (p k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) + 1) :=
        mul_pos (hdef ▸ hsinr) hden_pos
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul_pos
      exact pos_of_mul_pos_right hmul_pos hpk.le
    have hnorm_ne : ‖∫ ω, effectiveGain H k.1 (t k.1) ω ∂μ‖ ≠ 0 :=
      fun h ↦ by simp [h] at hnorm_pos
    have hnum_eq : dInv k * tp k =
        (p k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) + 1) / P := by
      dsimp only [dInv, tp]; rw [hdef]
      field_simp [hden_pos.ne', hEk.ne', hpk.ne', hnorm_ne, hP.ne']
    have hsum_le : ∑ j ∈ Finset.univ.erase k, B k j * tp j ≤
        (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) / P := by
      have hsub_eq : ∑ j ∈ Finset.univ.erase k, B k j * tp j =
          (∑ j ∈ Finset.univ.erase k, p j.1 * G k.1 j.1) / P := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [B, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, tp]
        field_simp [(hE_pos j.1 j.2).ne']
      rw [hsub_eq]
      refine div_le_div_of_nonneg_right ?_ hP.le
      have hinj : ∑ j ∈ Finset.univ.erase k, p j.1 * G k.1 j.1 =
          ∑ j ∈ A.erase k.1, p j * G k.1 j := by
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase k.1 (Finset.subset_univ A))
        (fun j _ _ ↦ mul_nonneg (hp j) (hG_nn k.1 j))
    have hdiag_B : B k k * tp k = p k.1 * V k.1 / P := by
      simp only [B, Matrix.of_apply, ite_true, tp]; field_simp [hEk.ne']
    have hrow : (M *ᵥ tp) k = dInv k * tp k - B k k * tp k -
        ∑ j ∈ Finset.univ.erase k, B k j * tp j := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.sub_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp [Finset.mem_erase]
    rw [hrow, hnum_eq, hdiag_B]
    have hsplit : (p k.1 * V k.1 + (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) + 1) / P -
        p k.1 * V k.1 / P =
        (∑ j ∈ Finset.univ.erase k.1, p j * G k.1 j) / P + P⁻¹ := by
      field_simp [hP.ne']; ring
    linarith
  obtain ⟨_, hwA_nn, hwA_sys, hwA_sum⟩ :=
    zMatrix_transpose_duality hZ htp_pos (inv_pos.mpr hP) hMv
  set wA : ↥A → ℝ := (Mᵀ)⁻¹ *ᵥ (fun _ ↦ P⁻¹)
  let w : Fin K → ℝ := fun k ↦ if hk : k ∈ A then wA ⟨k, hk⟩ else 0
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    by_cases hk : k ∈ A
    · simp only [w, hk, ↓reduceDIte]; exact hwA_nn ⟨k, hk⟩
    · simp [w, hk]
  have hpow : ∑ k, P * w k ≤ avgTransmitPower μ t p := by
    rw [avgTransmitPower_def]
    have hw_sum : ∑ k : Fin K, P * w k = P * ∑ k : ↥A, wA k := by
      calc ∑ k : Fin K, P * w k
          = ∑ k ∈ A, P * w k + ∑ k ∈ Aᶜ, P * w k := (Finset.sum_add_sum_compl A _).symm
        _ = ∑ k ∈ A, P * w k := by
            rw [Finset.sum_eq_zero (s := Aᶜ) (fun k hk ↦ by simp [w, Finset.mem_compl.mp hk]),
              add_zero]
        _ = ∑ k : ↥A, P * w k.1 := (Finset.sum_coe_sort A (fun k ↦ P * w k)).symm
        _ = P * ∑ k : ↥A, wA k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [w, k.2, ↓reduceDIte]
    have hp_sum : P * ∑ k : ↥A, tp k ≤ ∑ k : Fin K, p k * E k := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ↥A, P * tp k = p k.1 * E k.1 := fun k ↦ by
        dsimp [tp]; field_simp [hP.ne']
      have hsum_A : ∑ k : ↥A, P * tp k = ∑ k ∈ A, p k * E k := by
        calc ∑ k : ↥A, P * tp k = ∑ k : ↥A, p k.1 * E k.1 :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
          _ = ∑ k ∈ A, p k * E k := Finset.sum_coe_sort A (fun k ↦ p k * E k)
      rw [hsum_A]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun j _ _ ↦ mul_nonneg (hp j) (integral_precoderNormSq_nonneg μ (t j)))
    exact hw_sum.symm ▸ (mul_le_mul_of_nonneg_left hwA_sum hP.le).trans hp_sum
  refine ⟨w, hw_nn, hpow, fun k ↦ ?_⟩
  by_cases hk : k ∈ A
  · have hEk := hE_pos k hk
    have hsinr : 0 < hardeningSINR μ H p t k := (Finset.mem_filter.mp hk).2
    have hrow := congrFun hwA_sys ⟨k, hk⟩
    have hrow_exp : dInv ⟨k, hk⟩ * wA ⟨k, hk⟩ - B ⟨k, hk⟩ ⟨k, hk⟩ * wA ⟨k, hk⟩ -
        ∑ j ∈ Finset.univ.erase ⟨k, hk⟩, B j ⟨k, hk⟩ * wA j = P⁻¹ := by
      rw [← hrow]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
        Matrix.sub_apply, Matrix.diagonal_apply, ite_mul, zero_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
      simp [Finset.mem_erase]
    have hsum_inter : ∑ j ∈ Finset.univ.erase k, w j * G j k =
        E k * ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : ↥A), B j ⟨k, hk⟩ * wA j := by
      rw [Finset.mul_sum]
      have hinj : ∑ j ∈ A.erase k, w j * G j k =
          ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : ↥A), E k * (B j ⟨k, hk⟩ * wA j) := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).2⟩)
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩, rfl⟩)
          (fun j hj ↦ ?_)
        have hjA := (Finset.mem_erase.mp hj).2
        have hjk : (⟨j, hjA⟩ : ↥A) ≠ ⟨k, hk⟩ := fun h ↦
          (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h)
        simp only [B, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, w, hjA,
          ↓reduceDIte]
        field_simp [hEk.ne']
      rw [← hinj, ← Finset.sum_subset (Finset.erase_subset_erase k (Finset.subset_univ A))]
      intro j hj hjnA
      have hjnot : j ∉ A := fun h ↦ hjnA (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, h⟩)
      simp [w, hjnot]
    have hscaled : w k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2 / hardeningSINR μ H p t k =
        w k * V k + (∑ j ∈ Finset.univ.erase k, w j * G j k) + P⁻¹ * E k := by
      have hmulE := congrArg (E k * ·) hrow_exp
      rw [mul_sub, mul_sub] at hmulE
      have h1 : E k * (dInv ⟨k, hk⟩ * wA ⟨k, hk⟩) =
          w k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2 / hardeningSINR μ H p t k := by
        dsimp only [dInv]; simp only [w, hk, ↓reduceDIte]
        field_simp [hEk.ne', hsinr.ne']
      have h2 : E k * (B ⟨k, hk⟩ ⟨k, hk⟩ * wA ⟨k, hk⟩) = w k * V k := by
        simp only [B, Matrix.of_apply, ite_true, w, hk, ↓reduceDIte]
        field_simp [hEk.ne']
      linarith [h1, h2, hsum_inter, hmulE]
    have hden_ul : 0 < w k * V k + (∑ j ∈ Finset.univ.erase k, w j * G j k) + P⁻¹ * E k := by
      have h1 : 0 ≤ w k * V k := mul_nonneg (hw_nn k) (hV_nn k)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, w j * G j k :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (hG_nn j k)
      linarith [mul_pos (inv_pos.mpr hP) hEk]
    have hmul := congrArg (· * hardeningSINR μ H p t k) hscaled
    rw [div_mul_cancel₀ _ hsinr.ne'] at hmul
    have hj_ne : ∀ j ∈ Finset.univ.erase k, 0 < w j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j (t k) ω‖ ^ 2) ∂μ ≠ ⊤ := by
      intro j hjmem hwj
      have hjA : j ∈ A := by
        by_contra hnot
        have hwj0 : w j = 0 := by simp [w, hnot]
        exact hwj.ne' hwj0
      exact hinter_ne j hjA k
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjmem).1.symm, Finset.mem_univ k⟩)
        (hp_pos k hk)
    rw [uatfSINR_eq_real_of_ne_top hw_nn hP (ht k) (fun _ ↦ hvar_ne k hk) hj_ne]
    exact (div_eq_iff hden_ul.ne').mpr (hmul.trans (mul_comm _ _))
  · have h0 : hardeningSINR μ H p t k = 0 :=
      le_antisymm (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
        (hardeningSINR_nonneg μ H hp t k)
    have hwk0 : w k = 0 := by simp [w, hk]
    rw [uatfSINR_zero_weight μ H hwk0 P (t k), h0]

/-- Equality of dual UatF and downlink hardening rate regions for `Psum > 0` (`ms.tex:517`). -/
theorem uatfRateRegion_eq_hardeningRateRegion {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {Psum : ℝ} (hPsum : 0 < Psum) :
    uatfRateRegion μ S H Psum = hardeningRateRegion μ S H Psum := by
  ext R
  rw [uatfRateRegion_def, hardeningRateRegion_def]
  refine and_congr_right fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · constructor
    · rintro ⟨w, t, ht, _, hsum, hrate⟩
      exact ⟨t, fun k ↦ Fin.elim0 k, ht, fun k ↦ Fin.elim0 k,
        by simp [avgTransmitPower_def, hPsum.le], fun k ↦ Fin.elim0 k⟩
    · rintro ⟨t, p, ht, _, hpow, hrate⟩
      exact ⟨fun k ↦ Fin.elim0 k, t, ht, fun k ↦ Fin.elim0 k, by simp [hPsum.le],
        fun k ↦ Fin.elim0 k⟩
  · have hP : 0 < perUserPower Psum K := by
      rw [perUserPower_def]; positivity
    constructor
    · rintro ⟨w, t, ht, hw, hsum, hrate⟩
      obtain ⟨p, hp, hpow, hsinr⟩ := ul_to_dl_power_allocation H hw hP ht
      refine ⟨t, p, ht, hp, hpow.trans hsum, fun k ↦ ?_⟩
      simpa [hardeningRate_def, uatfRate_def, hsinr k] using hrate k
    · rintro ⟨t, p, ht, hp, hpow, hrate⟩
      obtain ⟨w, hw, hsum, hsinr⟩ := dl_to_ul_power_allocation H hp hP ht
      refine ⟨w, t, ht, hw, hsum.trans hpow, fun k ↦ ?_⟩
      simpa [uatfRate_def, hardeningRate_def, hsinr k] using hrate k

/-- Equality of regularized dual UatF and downlink hardening rate regions (`Psum > 0`). -/
theorem regUatFRateRegion_eq_regHardeningRateRegion {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) {Psum : ℝ} (hPsum : 0 < Psum) :
    regUatFRateRegion μ S H Psum = regHardeningRateRegion μ S H Psum := by
  ext R
  rw [regUatFRateRegion_def, regHardeningRateRegion_def]
  refine and_congr_right fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · constructor
    · rintro ⟨w, t, ht, hg, _, hsum, _⟩
      exact ⟨t, fun k ↦ Fin.elim0 k, ht, hg, fun k ↦ Fin.elim0 k,
        by simp [avgTransmitPower_def, hPsum.le], fun k ↦ Fin.elim0 k⟩
    · rintro ⟨t, p, ht, hg, _, _, _⟩
      exact ⟨fun k ↦ Fin.elim0 k, t, ht, hg, fun k ↦ Fin.elim0 k,
        by simp [hPsum.le], fun k ↦ Fin.elim0 k⟩
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    constructor
    · rintro ⟨w, t, ht, hg, hw, hsum, hrate⟩
      obtain ⟨p, hp, hpow, hsinr⟩ := ul_to_dl_power_allocation H hw hP ht
      exact ⟨t, p, ht, hg, hp, hpow.trans hsum, fun k ↦ by
        simpa [hardeningRate_def, uatfRate_def, hsinr k] using hrate k⟩
    · rintro ⟨t, p, ht, hg, hp, hpow, hrate⟩
      obtain ⟨w, hw, hsum, hsinr⟩ := dl_to_ul_power_allocation H hp hP ht
      exact ⟨w, t, ht, hg, hw, hsum.trans hpow, fun k ↦ by
        simpa [uatfRate_def, hardeningRate_def, hsinr k] using hrate k⟩

/-- Active-user regularized downlink hardening region equals `regHardeningRateRegion`. -/
theorem activeHardeningRateRegion_eq_regHardeningRateRegion {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    activeHardeningRateRegion μ S H Psum = regHardeningRateRegion μ S H Psum := by
  ext R
  rw [activeHardeningRateRegion_def, regHardeningRateRegion_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, p, ht, hact, hp, hpow, hrate⟩
    classical
    let t' : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N) :=
      fun k ↦ if 0 < p k then t k else 0
    refine ⟨t', p, fun k ↦ ?_, fun k ↦ ?_, hp, ?_, fun k ↦ ?_⟩
    · by_cases hk : 0 < p k
      · simpa [t', hk] using ht k
      · simpa [t', hk] using isTeamPrecoder_zero μ S
    · by_cases hk : 0 < p k
      · simp [t', hk, hact k hk]
      · simp [t', hk, hasAllGainsL2_zero]
    · refine le_trans (le_of_eq ?_) hpow
      simp only [avgTransmitPower_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases eq_or_lt_of_le (hp k) with hk0 | hkpos
      · simp [← hk0]
      · simp [t', hkpos]
    · have hsinr : hardeningSINR μ H p t k = hardeningSINR μ H p t' k := by
        by_cases hk : 0 < p k
        · have hsum : (∑ j ∈ Finset.univ.erase k,
              ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) =
              ∑ j ∈ Finset.univ.erase k,
                ENNReal.ofReal (p j) *
                  ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t' j) ω‖ ^ 2) ∂μ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases eq_or_lt_of_le (hp j) with hj0 | hjpos
            · simp [← hj0]
            · simp [t', hjpos]
          have htk : t' k = t k := by simp [t', hk]
          simp only [hardeningSINR_def]
          rw [hsum, htk]
        · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (hp k)
          rw [hardeningSINR_zero_power μ H hk0 t, hardeningSINR_zero_power μ H hk0 t']
      simpa [hardeningRate_def, hsinr] using hrate k
  · rintro ⟨t, p, ht, hg, hp, hpow, hrate⟩
    exact ⟨t, p, ht, fun k _ ↦ hg k, hp, hpow, hrate⟩

/-- Part 1 of repaired Theorem 1 (`th:duality_WMSE`, `ms.tex:131-136`): for finite-MSE team
precoders (`HasFiniteMSE`) and any `R ≥ 0` below `-log₂(MSE_k(t_k))`, `R ∈ hardeningRateRegion`;
moreover, if some `t_k` is non-null a.e., some power allocation `p` achieves `R` with exact sum
power `avgTransmitPower μ t p = Psum`. -/
theorem duality_achievable {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {w : Fin K → ℝ} (hw : w ∈ weightSimplex K) {Psum : ℝ} (hPsum : 0 < Psum)
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ k, IsTeamPrecoder μ S (t k))
    (hmse : ∀ k, HasFiniteMSE μ w H (perUserPower Psum K) k (t k))
    {R : Fin K → ℝ} (hR0 : ∀ k, 0 ≤ R k)
    (hR : ∀ k, R k ≤ -Real.logb 2 (mseObjective μ w H (perUserPower Psum K) k (t k))) :
    R ∈ hardeningRateRegion μ S H Psum ∧
      ((∃ k, ¬ ∀ l, t k l =ᵐ[μ] 0) →
        ∃ p : Fin K → ℝ, (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p = Psum ∧
          ∀ k, R k ≤ hardeningRate μ H p t k) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨?_, fun ⟨k, _⟩ ↦ k.elim0⟩
    rw [hardeningRateRegion_def]
    exact ⟨hR0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      by simp [avgTransmitPower_def, hPsum.le], fun k ↦ k.elim0⟩
  · have hP : 0 < perUserPower Psum K := by rw [perUserPower_def]; positivity
    have hw_nn : ∀ k, 0 ≤ w k := (mem_weightSimplex_iff.mp hw).1
    have hw_sum : ∑ k, perUserPower Psum K * w k ≤ Psum := by
      rw [← Finset.mul_sum, (mem_weightSimplex_iff.mp hw).2, perUserPower_def]
      field_simp [Nat.cast_ne_zero.mpr hK.ne']; rfl
    have hRuatf : ∀ k, R k ≤ uatfRate μ H w (perUserPower Psum K) (t k) k := fun k ↦
      (hR k).trans (neg_logb2_mseObjective_le_uatfRate hH hw_nn hP k (ht k) (hmse k))
    obtain ⟨p, hp_nn, hpow, hsinr⟩ := ul_to_dl_power_allocation H hw_nn hP ht
    have hpow_le : avgTransmitPower μ t p ≤ Psum := hpow.trans hw_sum
    have hrate : ∀ k, R k ≤ hardeningRate μ H p t k := fun k ↦ by
      simpa [hardeningRate_def, uatfRate_def, hsinr k] using hRuatf k
    refine ⟨?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
    · rw [hardeningRateRegion_def]
      exact ⟨hR0, t, p, ht, hp_nn, hpow_le, hrate⟩
    · have hE₀ : 0 < ∫ ω, precoderNormSq (t k₀) ω ∂μ := by
        refine lt_of_le_of_ne (integral_precoderNormSq_nonneg μ (t k₀)) fun h0 ↦ ?_
        exact hk₀ ((integral_precoderNormSq_eq_zero_iff (ht k₀)).mp h0.symm)
      rcases eq_or_lt_of_le (avgTransmitPower_nonneg μ t hp_nn) with hpow0 | hpow_pos
      · have hpk_zero : ∀ k, p k * ∫ ω, precoderNormSq (t k) ω ∂μ = 0 := fun k ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            mul_nonneg (hp_nn j) (integral_precoderNormSq_nonneg μ (t j))).mp
            (by simpa [avgTransmitPower_def] using hpow0.symm) k (Finset.mem_univ k)
        have hp_zero : ∀ k, ∀ l, p k = 0 ∨ t k l =ᵐ[μ] 0 := fun k l ↦ by
          rcases mul_eq_zero.mp (hpk_zero k) with hpk0 | hEk0
          · exact Or.inl hpk0
          · exact Or.inr ((integral_precoderNormSq_eq_zero_iff (ht k)).mp hEk0 l)
        have hR_zero : ∀ k, R k = 0 := fun k ↦ by
          have hle := hrate k
          have hs0 : hardeningSINR μ H p t k = 0 := by
            by_cases hpk0 : p k = 0
            · exact hardeningSINR_zero_power μ H hpk0 t
            · exact hardeningSINR_zero_of_ae_zero H p fun l ↦ (hp_zero k l).resolve_left hpk0
          have hs0_rate : hardeningRate μ H p t k = 0 := by simp [hardeningRate_def, hs0]
          rw [hs0_rate] at hle
          exact le_antisymm hle (hR0 k)
        classical
        let p' : Fin K → ℝ := fun k ↦ if k = k₀ then Psum / ∫ ω, precoderNormSq (t k₀) ω ∂μ else 0
        refine ⟨p', fun k ↦ by by_cases h : k = k₀ <;> simp [p', h, div_nonneg hPsum.le hE₀.le],
          ?_, fun k ↦ ?_⟩
        · simp only [avgTransmitPower_def, p', ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          field_simp [hE₀.ne']
        · rw [hR_zero k]
          exact hardeningRate_nonneg μ H (fun j ↦ by
            by_cases h : j = k₀ <;> simp [p', h, div_nonneg hPsum.le hE₀.le]) t k
      · set lam : ℝ := Psum / avgTransmitPower μ t p
        have hlam_ge : 1 ≤ lam := (one_le_div hpow_pos).mpr hpow_le
        have hlam_pos : 0 < lam := by linarith
        refine ⟨fun k ↦ lam * p k, fun k ↦ mul_nonneg hlam_pos.le (hp_nn k), ?_, fun k ↦ ?_⟩
        · simp only [avgTransmitPower_def, mul_assoc, ← Finset.mul_sum]
          rw [← avgTransmitPower_def]; dsimp [lam]; field_simp [hpow_pos.ne']
        · have hsinr_le := hardeningSINR_mono_scale μ H hp_nn hlam_ge t k
          refine (hrate k).trans ?_
          rw [hardeningRate_def, hardeningRate_def]
          exact Real.logb_le_logb_of_le (by norm_num)
            (by linarith [hardeningSINR_nonneg μ H hp_nn t k]) (add_le_add_right hsinr_le 1)

end PowerAllocationDuality

end Papers.arxiv_2104_15027
