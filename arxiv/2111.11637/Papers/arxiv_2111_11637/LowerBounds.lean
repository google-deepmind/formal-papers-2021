module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.EntropyMax

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Entropy-Power Inequality Lower Bounds (`ecmc:lbd`, `bcmc:lbd`)

This module formalizes Theorems `ecmc:lbd` and `bcmc:lbd` from Section V-A and Appendix A
(`app:lbd`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `toReal_channelMutualInfo_sisoAwgnKernel_eq`: identity
  `I(P; P + σ Z) = h(P ∗ N(0, σ²)) - (1 / 2) log (2 π e σ²)`
* `shannonDiffEntropy_le_toReal_diffEntropy_conv_gaussianReal`: smoothing lower bound
  `h(p) ≤ h(P ∗ N(0, ε))` via Jensen's inequality and Fubini
* `awgn_epi_lowerBound_of_boundedDensity`: general 1D AWGN entropy-power lower bound
  `(1 / 2) log (1 + exp(2 h(p)) / (2 π e σ²)) ≤ I(P; P + σ Z)`
* `ecCapacity_ge_lowerBound_of_first_lt_one`, `ecCapacity_ge_lowerBound`: EPI-based lower bound
  for the EC-OIC (`ecmc:lbd`, handling both `α₀ < 1` and `α₀ = 1` for `2 ≤ n`)
* `bcCapacity_ge_lowerBound`: EPI-based lower bound for the BC-OIC (`bcmc:lbd`)

## Source correspondence

* Section V-A (`ecmc:lbd`, `bcmc:lbd`, lines 881-925) of `revisionV3_black.tex`
  (`arXiv:2111.11637v2`)
* Appendix A (`app:lbd`, lines 1681-1731) of `revisionV3_black.tex`

## Formalization notes

None for Theorems `ecmc:lbd` and `bcmc:lbd`.
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### General 1D AWGN Entropy-Power Inequality Bridge -/

private lemma isUnitSupportLaw_of_density {p : ℝ → ℝ} (hp : IsProbabilityDensity p)
    (hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0) :
    IsUnitSupportLaw (volume.withDensity fun s ↦ ENNReal.ofReal (p s)) := by
  refine isUnitSupportLaw_iff.mpr ⟨hp.isProbabilityMeasure_withDensity, ?_⟩
  rw [ae_iff]
  change (volume.withDensity fun s ↦ ENNReal.ofReal (p s)) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  refine (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc.compl
    fun s hs ↦ ?_)).trans lintegral_zero
  rw [hp_supp s hs, ENNReal.ofReal_zero]

private lemma integral_sq_conv_gaussianReal {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (v : ℝ≥0) :
    ∫ y, y ^ 2 ∂(P ∗ gaussianReal 0 v) = (∫ x, x ^ 2 ∂P) + (v : ℝ) := by
  have hp_id : Integrable (fun x : ℝ ↦ x) P := hP2.integrable one_le_two
  have hg_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hp_sq : Integrable (fun x : ℝ ↦ x ^ 2) P := hP2.integrable_sq
  have hg_sq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [Measure.conv, integral_map measurable_add.aemeasurable
    (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable]
  simp_rw [show ∀ q : ℝ × ℝ, (q.1 + q.2) ^ 2 = (q.1 ^ 2 * 1 + 1 * q.2 ^ 2) + 2 * (q.1 * q.2)
    from fun _ ↦ by ring]
  have h1 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (1 : ℝ)) (P.prod (gaussianReal 0 v)) :=
    hp_sq.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * q.2 ^ 2) (P.prod (gaussianReal 0 v)) :=
    (integrable_const (1 : ℝ)).mul_prod hg_sq
  have h3 : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) (P.prod (gaussianReal 0 v)) :=
    hp_id.mul_prod hg_id
  rw [integral_add (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 * 1 + 1 * q.2 ^ 2)
      (g := fun q : ℝ × ℝ ↦ 2 * (q.1 * q.2)) (h1.add h2) (h3.const_mul 2),
    integral_add (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 * 1) (g := fun q : ℝ × ℝ ↦ 1 * q.2 ^ 2) h1 h2,
    integral_const_mul (2 : ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2),
    integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z ^ 2),
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun z : ℝ ↦ z),
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Mutual information on the scalar AWGN channel expressed via output differential entropy:
`(channelMutualInfo P (sisoAwgnKernel σ)).toReal =
  (diffEntropy (P ∗ gaussianReal 0 (σ ^ 2).toNNReal)).toReal -
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)`. -/
theorem toReal_channelMutualInfo_sisoAwgnKernel_eq {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) {σ : ℝ} (hσ : 0 < σ) :
    (channelMutualInfo P (sisoAwgnKernel σ)).toReal =
      (diffEntropy (P ∗ gaussianReal 0 (σ ^ 2).toNNReal)).toReal -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  let v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv_pos : (0 : ℝ) < v := by
    dsimp only [v]
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
    exact sq_pos_of_pos hσ
  have hv_ne : v ≠ 0 := Real.toNNReal_pos.mpr (sq_pos_of_pos hσ) |>.ne'
  have hv_val : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  let Q : Measure ℝ := P ∗ gaussianReal 0 v
  have hcomp : sisoAwgnKernel σ ∘ₘ P = Q := by
    ext s hs
    dsimp only [Q]
    rw [Measure.bind_apply hs (sisoAwgnKernel σ).aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [sisoAwgnKernel_apply,
      show gaussianReal x v = (gaussianReal 0 v).map (x + ·) by
        rw [gaussianReal_map_const_add, zero_add],
      Measure.map_apply (measurable_const_add x) hs]
    rfl
  have hgolden := channelMutualInfo_add_klDiv_comp P (sisoAwgnKernel σ) (gaussianReal 0 1)
  rw [hcomp] at hgolden
  have hkl_rhs : ∫⁻ x, klDiv (sisoAwgnKernel σ x) (gaussianReal 0 1) ∂P =
      ENNReal.ofReal (2⁻¹ * (Real.log (1 / (v : ℝ)) + ((v : ℝ) + ∫ x, x ^ 2 ∂P) - 1)) := by
    have hnn : ∀ x : ℝ,
        0 ≤ 2⁻¹ * (Real.log (1 / (v : ℝ)) + ((v : ℝ) + x ^ 2) - 1) := fun x ↦ by
      have hlog : Real.log (v : ℝ) ≤ (v : ℝ) - 1 := Real.log_le_sub_one_of_pos hv_pos
      rw [one_div, Real.log_inv]
      nlinarith [sq_nonneg x]
    have hrew : (fun x : ℝ ↦ klDiv (sisoAwgnKernel σ x) (gaussianReal 0 1)) =
        fun x ↦ ENNReal.ofReal (2⁻¹ * (Real.log (1 / (v : ℝ)) + ((v : ℝ) + x ^ 2) - 1)) := by
      ext x
      rw [sisoAwgnKernel_apply, klDiv_gaussianReal x 0 hv_ne (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
      simp only [NNReal.coe_one, sub_zero, div_one]
    have hrew2_pt : ∀ x : ℝ, 2⁻¹ * (Real.log (1 / (v : ℝ)) + ((v : ℝ) + x ^ 2) - 1) =
        2⁻¹ * ((Real.log (1 / (v : ℝ)) + (v : ℝ) - 1) + x ^ 2) := fun x ↦ by ring
    have hint : Integrable
        (fun x : ℝ ↦ 2⁻¹ * ((Real.log (1 / (v : ℝ)) + (v : ℝ) - 1) + x ^ 2)) P :=
      ((integrable_const _).add hP2.integrable_sq).const_mul _
    rw [hrew]
    simp_rw [hrew2_pt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ show (0 : ℝ) ≤ _ from by
          dsimp only; rw [← hrew2_pt x]; exact hnn x),
      integral_const_mul,
      integral_add (f := fun _ : ℝ ↦ Real.log (1 / (v : ℝ)) + (v : ℝ) - 1)
        (g := fun x : ℝ ↦ x ^ 2) (integrable_const _) hP2.integrable_sq,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    congr 1; ring
  rw [hkl_rhs] at hgolden
  have hQ_prob : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hQ2 : MemLp id 2 Q := memLp_id_two_conv_gaussianReal hP2 v
  have hQ_score := hasLocationScore_gaussianSmoothedScore P hv_ne
  have hQ_ne_bot : diffEntropy Q ≠ ⊥ := hQ_score.diffEntropy_ne_bot hQ2
  have hQ_ne_top : diffEntropy Q ≠ ⊤ := hQ_score.diffEntropy_ne_top hQ2
  have hkl_Q := klDiv_gaussianReal_eq_neg_diffEntropy_add hQ2 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hdiff_coe : diffEntropy Q = ((diffEntropy Q).toReal : EReal) :=
    (EReal.coe_toReal hQ_ne_top hQ_ne_bot).symm
  have hkl_Q_ne_top : klDiv Q (gaussianReal 0 1) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, hdiff_coe, ← EReal.coe_neg, ← EReal.coe_add] at hkl_Q
    exact EReal.coe_ne_top _ hkl_Q.symm
  rw [← EReal.coe_ennreal_toReal hkl_Q_ne_top, hdiff_coe, ← EReal.coe_neg, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hkl_Q
  simp only [NNReal.coe_one, mul_one, sub_zero] at hkl_Q
  have hmi_ne_top : channelMutualInfo P (sisoAwgnKernel σ) ≠ ⊤ := by
    have hlt : channelMutualInfo P (sisoAwgnKernel σ) + klDiv Q (gaussianReal 0 1) < ⊤ := by
      rw [hgolden]; exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt le_self_add hlt).ne
  have hsum_real := congrArg ENNReal.toReal hgolden
  rw [ENNReal.toReal_add hmi_ne_top hkl_Q_ne_top,
    ENNReal.toReal_ofReal (by
      have hlog : Real.log (v : ℝ) ≤ (v : ℝ) - 1 := Real.log_le_sub_one_of_pos hv_pos
      have hsq_nn : 0 ≤ ∫ x, x ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg x
      rw [one_div, Real.log_inv]
      nlinarith)] at hsum_real
  have hQ_sq : ∫ y, y ^ 2 ∂Q = (∫ x, x ^ 2 ∂P) + (v : ℝ) :=
    integral_sq_conv_gaussianReal hP2 v
  rw [hQ_sq] at hkl_Q
  have hlog_eq : 2⁻¹ * Real.log (1 / (v : ℝ)) - 2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ =
      -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
    have hv2 : (v : ℝ) = σ ^ 2 := hv_val
    rw [one_div, Real.log_inv, hv2,
      show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * σ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by positivity) (sq_pos_of_pos hσ).ne']
    ring
  linarith

/-- Gaussian smoothing never decreases differential entropy for bounded unit-support densities:
`shannonDiffEntropy p ≤ (diffEntropy (P ∗ gaussianReal 0 ε.toNNReal)).toReal`. -/
theorem shannonDiffEntropy_le_toReal_diffEntropy_conv_gaussianReal {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0)
    (hp_bdd : ∃ M : ℝ, ∀ s : ℝ, p s ≤ M)
    (hp_log : Integrable (fun s ↦ p s * Real.log (p s)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    shannonDiffEntropy p ≤
      (diffEntropy ((volume.withDensity fun s ↦ ENNReal.ofReal (p s)) ∗
        gaussianReal 0 ε.toNNReal)).toReal := by
  let P : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (p s)
  have hP_unit : IsUnitSupportLaw P := isUnitSupportLaw_of_density hp hp_supp
  have hP_prob : IsProbabilityMeasure P := hP_unit.isProbabilityMeasure
  have hP2 : MemLp id 2 P := hP_unit.memLp_id_two
  have hε_ne : ε.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  let μ_ε : Measure ℝ := gaussianReal 0 ε.toNNReal
  have hμ_prob : IsProbabilityMeasure μ_ε := by dsimp only [μ_ε]; infer_instance
  have hμ_ac : μ_ε ≪ volume := gaussianReal_absolutelyContinuous 0 hε_ne
  have hpdf_eq : ∀ y : ℝ, gaussianSmoothedPDF P ε y = ∫ z, p (y - z) ∂μ_ε := fun y ↦ by
    rw [gaussianSmoothedPDF_def]
    have hp_am : AEMeasurable (fun s ↦ ENNReal.ofReal (p s)) volume :=
      hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp_am
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew1 : (fun x : ℝ ↦
        (ENNReal.ofReal (p x)).toReal • gaussianPDFReal x ε.toNNReal y) =
        fun x ↦ p (y - (y - x)) * gaussianPDFReal 0 ε.toNNReal (y - x) := by
      ext x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hp.nonneg x), sub_sub_cancel,
        gaussianPDFReal_toNNReal_of_pos hε x y, gaussianPDFReal_toNNReal_of_pos hε 0 (y - x),
        sub_zero]
    rw [hrew1, integral_sub_left_eq_self
      (fun z ↦ p (y - z) * gaussianPDFReal 0 ε.toNNReal z) volume y]
    have hgauss : μ_ε = volume.withDensity (gaussianPDF 0 ε.toNNReal) :=
      gaussianReal_of_var_ne_zero 0 hε_ne
    rw [hgauss, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 ε.toNNReal)
      (ae_of_all _ fun z ↦ by simp [gaussianPDF])]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm]
  obtain ⟨M, hM⟩ := hp_bdd
  have hM_nn : 0 ≤ M := (hp.nonneg 0).trans (hM 0)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn :
      ContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Icc 0 M))
  have hjensen : ∀ y : ℝ, gaussianSmoothedPDF P ε y * Real.log (gaussianSmoothedPDF P ε y) ≤
      ∫ z, p (y - z) * Real.log (p (y - z)) ∂μ_ε := fun y ↦ by
    have hmeas_vol : AEStronglyMeasurable (fun z : ℝ ↦ p (y - z)) volume :=
      hp.integrable.aestronglyMeasurable.comp_measurePreserving
        (volume.measurePreserving_sub_left y)
    have hmeas_μ : AEStronglyMeasurable (fun z : ℝ ↦ p (y - z)) μ_ε := hmeas_vol.mono_ac hμ_ac
    have hint_p : Integrable (fun z : ℝ ↦ p (y - z)) μ_ε :=
      Integrable.of_bound hmeas_μ M (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hp.nonneg _)]; exact hM _)
    have hint_plog : Integrable (fun z : ℝ ↦ p (y - z) * Real.log (p (y - z))) μ_ε :=
      Integrable.of_bound (Real.continuous_mul_log.comp_aestronglyMeasurable hmeas_μ) C
        (ae_of_all _ fun z ↦ hC _ ⟨hp.nonneg _, hM _⟩)
    rw [hpdf_eq y]
    exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn isClosed_Ici
      (ae_of_all _ fun z ↦ hp.nonneg (y - z)) hint_p hint_plog
  have hprod : Integrable (fun q : ℝ × ℝ ↦ p (q.1 - q.2) * Real.log (p (q.1 - q.2)))
      (volume.prod μ_ε) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (hp_log.comp_fst μ_ε)).comp_measurePreserving
        (measurePreserving_sub_prod volume μ_ε))
  have hswap : ∫ y, (∫ z, p (y - z) * Real.log (p (y - z)) ∂μ_ε) =
      ∫ s, p s * Real.log (p s) := by
    rw [integral_integral_swap hprod]
    have hconst : ∀ z : ℝ, ∫ y, p (y - z) * Real.log (p (y - z)) =
        ∫ s, p s * Real.log (p s) := fun z ↦
      integral_sub_right_eq_self (μ := volume) (fun s ↦ p s * Real.log (p s)) z
    simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_lhs : Integrable (fun y ↦ gaussianSmoothedPDF P ε y *
      Real.log (gaussianSmoothedPDF P ε y)) volume :=
    integrable_gaussianSmoothedNegentropy P hP2 hε
  have hineq := integral_mono hint_lhs hprod.integral_prod_left hjensen
  rw [← gaussianSmoothedNegentropy_def, hswap] at hineq
  rw [diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy hP2 hε, EReal.toReal_coe,
    shannonDiffEntropy_def]
  linarith

/-- General 1D AWGN entropy-power lower bound for any bounded-density unit-support law
`P = volume.withDensity (ENNReal.ofReal ∘ p)`:
`(1 / 2) * Real.log (1 + Real.exp (2 * shannonDiffEntropy p) / (2 * Real.pi * Real.exp 1 * σ ^ 2))
  ≤ (channelMutualInfo P (sisoAwgnKernel σ)).toReal`. -/
theorem awgn_epi_lowerBound_of_boundedDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0)
    (hp_bdd : ∃ M : ℝ, ∀ s : ℝ, p s ≤ M)
    (hp_log : Integrable (fun s ↦ p s * Real.log (p s)) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2) * Real.log (1 + Real.exp (2 * shannonDiffEntropy p) /
        (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
      (channelMutualInfo (volume.withDensity fun s ↦ ENNReal.ofReal (p s))
        (sisoAwgnKernel σ)).toReal := by
  let P : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (p s)
  have hP_unit : IsUnitSupportLaw P := isUnitSupportLaw_of_density hp hp_supp
  have hP_prob : IsProbabilityMeasure P := hP_unit.isProbabilityMeasure
  have hP2 : MemLp id 2 P := hP_unit.memLp_id_two
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have heps_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) (σ ^ 2),
      Real.exp (2 * shannonDiffEntropy p) + 2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε) ≤
        Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 (σ ^ 2).toNNReal)).toReal) :=
    fun ε ⟨hε_pos, hε_lt⟩ ↦ by
      have hrem_pos : 0 < σ ^ 2 - ε := sub_pos.mpr hε_lt
      have hε_ne : ε.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hε_pos).ne'
      have hrem_ne : (σ ^ 2 - ε).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hrem_pos).ne'
      let P_ε := P ∗ gaussianReal 0 ε.toNNReal
      let G_ε := gaussianReal 0 (σ ^ 2 - ε).toNNReal
      have hP_ε_prob : IsProbabilityMeasure P_ε := by dsimp only [P_ε]; infer_instance
      have hG_ε_prob : IsProbabilityMeasure G_ε := by dsimp only [G_ε]; infer_instance
      have hepi := HasLocationScore.exp_two_mul_diffEntropy_add_le_conv
        (hasLocationScore_gaussianSmoothedScore P hε_ne) (hasLocationScore_gaussianReal 0 hrem_ne)
        (memLp_id_two_conv_gaussianReal hP2 ε.toNNReal) (memLp_id_gaussianReal 2)
      have hconv_eq : P_ε ∗ G_ε = P ∗ gaussianReal 0 (σ ^ 2).toNNReal := by
        dsimp only [P_ε, G_ε]
        rw [Measure.conv_assoc, gaussianReal_conv_gaussianReal, zero_add]
        congr 2
        ext
        rw [NNReal.coe_add, Real.coe_toNNReal _ hε_pos.le,
          Real.coe_toNNReal _ hrem_pos.le, Real.coe_toNNReal _ hσ2_pos.le]
        ring
      have hG_ent : Real.exp (2 * (diffEntropy G_ε).toReal) =
          2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε) := by
        dsimp only [G_ε]
        rw [diffEntropy_gaussianReal 0 hrem_ne, EReal.toReal_coe,
          Real.coe_toNNReal _ hrem_pos.le,
          show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε))) =
            Real.log (2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε)) by ring,
          Real.exp_log (by positivity)]
      have hjensen := shannonDiffEntropy_le_toReal_diffEntropy_conv_gaussianReal
        hp hp_supp hp_bdd hp_log hε_pos
      have hexp_j :
          Real.exp (2 * shannonDiffEntropy p) ≤ Real.exp (2 * (diffEntropy P_ε).toReal) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [hconv_eq, hG_ent] at hepi
      linarith
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.exp (2 * shannonDiffEntropy p) + 2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (2 * shannonDiffEntropy p) + 2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
    have hc : Continuous
        (fun ε : ℝ ↦ Real.exp (2 * shannonDiffEntropy p) +
          2 * Real.pi * Real.exp 1 * (σ ^ 2 - ε)) := by fun_prop
    simpa [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_le : Real.exp (2 * shannonDiffEntropy p) + 2 * Real.pi * Real.exp 1 * σ ^ 2 ≤
      Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 (σ ^ 2).toNNReal)).toReal) :=
    le_of_tendsto htend
      (by filter_upwards [Ioo_mem_nhdsGT hσ2_pos] with ε hε; exact heps_bound ε hε)
  have hden_pos : 0 < 2 * Real.pi * Real.exp 1 * σ ^ 2 := by positivity
  have hdiv : 1 + Real.exp (2 * shannonDiffEntropy p) / (2 * Real.pi * Real.exp 1 * σ ^ 2) ≤
      Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 (σ ^ 2).toNNReal)).toReal) /
        (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
    rw [one_add_div hden_pos.ne', add_comm]
    exact div_le_div_of_nonneg_right hlim_le hden_pos.le
  have hlog_le := Real.log_le_log (by positivity) hdiv
  rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp] at hlog_le
  rw [toReal_channelMutualInfo_sisoAwgnKernel_eq hP2 hσ]
  linarith

/-! ### EPI Lower Bounds for EC-OIC and BC-OIC (`ecmc:lbd`, `bcmc:lbd`) -/

private lemma bddAbove_siso_of_pred {P : Measure ℝ → Prop} (hP : ∀ ν, P ν → IsUnitSupportLaw ν)
    {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun ν : Measure ℝ ↦ (channelMutualInfo ν (sisoAwgnKernel σ)).toReal) ''
      {ν | P ν}) := by
  refine ⟨1 / (2 * σ ^ 2), ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (channelMutualInfo_sisoAwgnKernel_le (hP ν hν) hσ)

/-- EPI-based lower bound for the EC-OIC when `α₀ < 1` (`ecmc:lbd`). -/
theorem ecCapacity_ge_lowerBound_of_first_lt_one {n : ℕ} {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α)
    (hα0 : α ⟨0, hh.pos_dim⟩ < 1) {σ : ℝ} (hσ : 0 < σ) :
    2⁻¹ * Real.log (1 + Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
      ecCapacity h α σ := by
  obtain ⟨lamStar, _, hunit, hmean, hstop, hent⟩ := exists_maxEntropyMeasure_ec hh hα hα0
  obtain ⟨M, _, hM⟩ := maxEntropyPDF_bounded h lamStar
  have hepi := awgn_epi_lowerBound_of_boundedDensity
    (isProbabilityDensity_maxEntropyPDF h lamStar)
    (fun s hs ↦ by simp [maxEntropyPDF_def, hs]) ⟨M, hM⟩
    (integrable_mul_log_maxEntropyPDF h lamStar) hσ
  rw [hent, ← maxEntropyMeasure_def, one_div] at hepi
  rw [corollary_ecc hh hα.isOrderedIntensity σ]
  exact hepi.trans (le_csSup (bddAbove_siso_of_pred (fun _ hν ↦ hν.1) hσ)
    ⟨maxEntropyMeasure h lamStar, ⟨hunit, hmean, hstop⟩, rfl⟩)

private lemma sum_fin_split_zero_lb {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ j : Fin (n - 1),
      f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_succ]
  congr 1

private lemma one_sub_head_pos {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ} (hh : IsGainVector h) :
    0 < 1 - h ⟨0, by omega⟩ := by
  have hpos1 := one_sub_partialGainSum_pos hh (show 1 < n by omega)
  have hpgs1 : partialGainSum h 1 = h ⟨0, by omega⟩ := by
    rw [partialGainSum_succ_of_lt h (by omega), partialGainSum_zero, zero_add]
  rwa [hpgs1] at hpos1

private noncomputable def tailGainLb {n : ℕ} (h : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ / (1 - if hn : 0 < n then h ⟨0, hn⟩ else 0)

private def tailIntensityLb {n : ℕ} (α : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩

private lemma tailGainLb_eq {n : ℕ} (hn : 0 < n) (h : Fin n → ℝ) (j : Fin (n - 1)) :
    tailGainLb h j = h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ / (1 - h ⟨0, hn⟩) := by
  simp [tailGainLb, hn]

private lemma isGainVector_tailGainLb {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsGainVector h) : IsGainVector (tailGainLb h) := by
  have hn0 : 0 < n := by omega
  have hr_pos : 0 < 1 - h ⟨0, hn0⟩ := one_sub_head_pos hn hh
  have hsum : 1 - h ⟨0, hn0⟩ =
      ∑ j : Fin (n - 1), h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
    have hs := sum_fin_split_zero_lb (by omega : 1 ≤ n) h
    rw [hh.sum_eq_one] at hs
    linarith
  refine isGainVector_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [tailGainLb_eq hn0]; exact div_pos (hh.pos _) hr_pos
  · simp_rw [tailGainLb_eq hn0]; rw [← Finset.sum_div, ← hsum, div_self hr_pos.ne']

private lemma isStrictOrderedIntensity_tailIntensityLb {n : ℕ} {α : Fin n → ℝ}
    (hα : IsStrictOrderedIntensity α) : IsStrictOrderedIntensity (tailIntensityLb α) :=
  isStrictOrderedIntensity_iff.mpr
    ⟨fun j ↦ (isStrictOrderedIntensity_iff.mp hα).1 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩,
      fun i j hij ↦ hα.strictAnti (show (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) <
        ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ from Nat.succ_lt_succ hij)⟩

private lemma tail_partialGainSum_succ {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsGainVector h) (k : ℕ) :
    partialGainSum h (k + 1) =
      h ⟨0, by omega⟩ + (1 - h ⟨0, by omega⟩) * partialGainSum (tailGainLb h) k := by
  have hn0 : 0 < n := by omega
  let r := 1 - h ⟨0, hn0⟩
  have hr_pos : 0 < r := one_sub_head_pos hn hh
  rw [partialGainSum_def, sum_fin_split_zero_lb (by omega : 1 ≤ n), partialGainSum_def,
    Finset.mul_sum]
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_lt_add_iff_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tailGainLb_eq hn0]
  split_ifs <;> [exact (mul_div_cancel₀ _ hr_pos.ne').symm; exact (mul_zero r).symm]

private lemma tail_residualMean_mul_succ {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ}
    (hh : IsGainVector h) (α : Fin n → ℝ) (k : ℕ) :
    (1 - partialGainSum h (k + 1)) * residualMean h α (k + 1) =
      (1 - h ⟨0, by omega⟩) *
        ((1 - partialGainSum (tailGainLb h) k) *
          residualMean (tailGainLb h) (tailIntensityLb α) k) := by
  have hn0 : 0 < n := by omega
  let r := 1 - h ⟨0, hn0⟩
  have hr_pos : 0 < r := one_sub_head_pos hn hh
  have hh' := isGainVector_tailGainLb hn hh
  rw [residualMean_mul hh α (k + 1), residualMean_mul hh' (tailIntensityLb α) k,
    sum_fin_split_zero_lb (by omega : 1 ≤ n), Finset.mul_sum]
  have hnot : ¬ (k + 1 ≤ 0) := Nat.not_succ_le_zero k
  simp only [ite_eq_right hnot, zero_add, Nat.add_le_add_iff_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (if k ≤ j.1 then h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ *
      α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ else 0) =
    r * (if k ≤ j.1 then tailGainLb h j * tailIntensityLb α j else 0)
  rw [tailGainLb_eq hn0]
  dsimp only [tailIntensityLb, r]
  split_ifs
  · field_simp [show 1 - h ⟨0, hn0⟩ ≠ 0 from hr_pos.ne']
  · exact (mul_zero (1 - h ⟨0, hn0⟩)).symm

private lemma gibbs_le_dualEntropyObj {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    {q : ℝ → ℝ} (hq : IsProbabilityDensity q) (hq_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, q s = 0)
    (hq_bdd : ∃ M : ℝ, ∀ s : ℝ, q s ≤ M)
    (hq_log : Integrable (fun s ↦ q s * Real.log (q s)) volume)
    (hq_mean : ∫ s in (0 : ℝ)..1, s * q s = ∑ k : Fin n, h k * α k)
    (hq_stop : ∀ k : ℕ, 1 ≤ k → k < n →
      ∫ s in (0 : ℝ)..1, max (s - partialGainSum h k) 0 * q s ≤
        (1 - partialGainSum h k) * residualMean h α k)
    (ν₀ : ℝ) (lam : Fin n → ℝ) (hlam : ∀ i : Fin n, 0 < i.val → 0 ≤ lam i) :
    shannonDiffEntropy q ≤ dualEntropyObj h α ν₀ lam := by
  refine le_trans ?_ (dualProfileObj_le_dualEntropyObj hh α ν₀ lam)
  have hn : 0 < n := hh.pos_dim
  let Z : ℝ := dualNormConst h lam 0
  have hZ : 0 < Z := dualNormConst_zero_pos h lam
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      q s * dualExponent h lam s - q s * Real.log Z - q s * Real.log (q s) ≤
        Real.exp (dualExponent h lam s) / Z - q s := fun s _ ↦ by
    have hq_pos : 0 < Real.exp (dualExponent h lam s) / Z := div_pos (Real.exp_pos _) hZ
    rcases (hq.nonneg s).eq_or_lt with hq0 | hq0
    · rw [← hq0]; simp only [zero_mul, sub_self, sub_zero]; positivity
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hq0)
      rw [Real.log_div hq_pos.ne' hq0.ne',
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq0.le
      rw [mul_sub (q s) _ 1, mul_one, mul_div_cancel₀ _ hq0.ne'] at hmul
      linarith
  obtain ⟨M, hM⟩ := hq_bdd
  have hM_nn : 0 ≤ M := (hq.nonneg 0).trans (hM 0)
  have hq_basis_on : ∀ i : Fin n,
      IntegrableOn (fun s ↦ dualBasis h i s * q s) (Set.Ioc 0 1) volume := fun i ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_dualBasis h i).continuousOn
    refine (integrableOn_const (C := B * M) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · exact ((continuous_dualBasis h i).aestronglyMeasurable.restrict).mul
        hq.integrable.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg s)]
      exact mul_le_mul (hB s (Set.Ioc_subset_Icc_self hs)) (hM s) (hq.nonneg s)
        ((norm_nonneg _).trans (hB (0 : ℝ) ⟨le_rfl, zero_le_one⟩))
  have hsum_on : IntegrableOn
      (fun s ↦ ∑ i : Fin n, lam i * (dualBasis h i s * q s)) (Set.Ioc 0 1) volume := by
    have h : ∀ t : Finset (Fin n), IntegrableOn
        (fun s ↦ ∑ i ∈ t, lam i * (dualBasis h i s * q s)) (Set.Ioc 0 1) volume := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hq_basis_on a).const_mul _).add ih
    exact h Finset.univ
  have hexp_term_on : IntegrableOn (fun s ↦ q s * dualExponent h lam s) (Set.Ioc 0 1) volume := by
    have hrew : (fun s ↦ q s * dualExponent h lam s) =
        fun s ↦ -(∑ i : Fin n, lam i * (dualBasis h i s * q s)) := by
      ext s; rw [dualExponent_eq_neg_sum hn, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]; exact hsum_on.neg
  have hqZ_on : IntegrableOn (fun s ↦ q s * Real.log Z) (Set.Ioc 0 1) volume :=
    hq.integrable.integrableOn.mul_const _
  have hqlog_on : IntegrableOn (fun s ↦ q s * Real.log (q s)) (Set.Ioc 0 1) volume :=
    hq_log.integrableOn
  have hlhs_on : IntegrableOn
      (fun s ↦ q s * dualExponent h lam s - q s * Real.log Z - q s * Real.log (q s))
      (Set.Ioc 0 1) volume := (hexp_term_on.sub hqZ_on).sub hqlog_on
  have hexp_on : IntegrableOn (fun s ↦ Real.exp (dualExponent h lam s) / Z)
      (Set.Ioc 0 1) volume :=
    ((Real.continuous_exp.comp (continuous_dualExponent h lam)).div_const Z).integrableOn_Ioc
  have hrhs_on : IntegrableOn (fun s ↦ Real.exp (dualExponent h lam s) / Z - q s)
      (Set.Ioc 0 1) volume := hexp_on.sub hq.integrable.integrableOn
  have hint_mono := setIntegral_mono_on hlhs_on hrhs_on measurableSet_Ioc hpt
  have h_one_q : ∫ s in Set.Ioc (0 : ℝ) 1, q s = 1 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    have hind : (Set.Icc (0 : ℝ) 1).indicator q = q := by
      ext s; rw [Set.indicator_apply]; split_ifs with hs <;> [rfl; exact (hq_supp s hs).symm]
    rw [hind, hq.integral_eq_one]
  have h_log_q : ∫ s in Set.Ioc (0 : ℝ) 1, q s * Real.log (q s) = -shannonDiffEntropy q := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    have hind : (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ q s * Real.log (q s)) =
        fun s ↦ q s * Real.log (q s) := by
      ext s; rw [Set.indicator_apply]; split_ifs with hs <;> [rfl; simp [hq_supp s hs]]
    rw [hind, shannonDiffEntropy_def, neg_neg]
  have h_one_exp : ∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (dualExponent h lam s) / Z = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      ← dualNormConst_zero_eq_integral, div_self hZ.ne']
  have h_exp_term : ∫ s in Set.Ioc (0 : ℝ) 1, q s * dualExponent h lam s =
      -∑ i : Fin n, lam i * ∫ s in (0 : ℝ)..1, dualBasis h i s * q s := by
    have hrew : (fun s ↦ q s * dualExponent h lam s) =
        fun s ↦ -(∑ i : Fin n, lam i * (dualBasis h i s * q s)) := by
      ext s; rw [dualExponent_eq_neg_sum hn, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, integral_neg, integral_finsetSum Finset.univ fun i _ ↦ (hq_basis_on i).const_mul _]
    simp_rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_sub (f := fun s ↦ q s * dualExponent h lam s - q s * Real.log Z)
      (g := fun s ↦ q s * Real.log (q s)) (hexp_term_on.sub hqZ_on) hqlog_on,
    integral_sub (f := fun s ↦ q s * dualExponent h lam s) (g := fun s ↦ q s * Real.log Z)
      hexp_term_on hqZ_on,
    integral_mul_const, h_one_q, one_mul, h_log_q, h_exp_term,
    integral_sub (f := fun s ↦ Real.exp (dualExponent h lam s) / Z) (g := q)
      hexp_on hq.integrable.integrableOn,
    h_one_exp, h_one_q, sub_self] at hint_mono
  have hdual_sum : ∑ i : Fin n, lam i * ∫ s in (0 : ℝ)..1, dualBasis h i s * q s ≤
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have heq_lhs : ∫ s in (0 : ℝ)..1, dualBasis h i s * q s = ∫ s in (0 : ℝ)..1, s * q s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [dualBasis_def, hi0]
      rw [heq_lhs, hq_mean, hi0, partialGainSum_zero, sub_zero, one_mul, residualMean_zero hh α]
    · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      have heq_lhs : ∫ s in (0 : ℝ)..1, dualBasis h i s * q s =
          ∫ s in (0 : ℝ)..1, max (s - partialGainSum h i) 0 * q s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [dualBasis_def, hi0]
      rw [heq_lhs]
      exact mul_le_mul_of_nonneg_left (hq_stop i.1 hi_pos i.isLt) (hlam i hi_pos)
  rw [dualProfileObj_def]
  linarith

private lemma integral_mul_maxEntropyPDF {n : ℕ} (h lam : Fin n → ℝ) (g : ℝ → ℝ) :
    ∫ s, g s ∂(maxEntropyMeasure h lam) =
      ∫ s in (0 : ℝ)..1, g s * maxEntropyPDF h lam s := by
  rw [maxEntropyMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_maxEntropyPDF h lam).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun s ↦ (ENNReal.ofReal (maxEntropyPDF h lam s)).toReal • g s) =
      (Set.Icc (0 : ℝ) 1).indicator fun s ↦ g s * maxEntropyPDF h lam s := by
    ext s
    rw [Set.indicator_apply, smul_eq_mul, ENNReal.toReal_ofReal (maxEntropyPDF_nonneg h lam s)]
    split_ifs with hs
    · ring
    · simp [maxEntropyPDF_def, hs]
  rw [heq, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma gammaE_le_tail_of_first_eq_one {n : ℕ} (hn : 2 ≤ n) {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) (hα0 : α ⟨0, by omega⟩ = 1) :
    gammaE h α ≤
      gammaE (tailGainLb h) (tailIntensityLb α) + Real.log (1 - h ⟨0, by omega⟩) := by
  have hn0 : 0 < n := by omega
  let h0 : ℝ := h ⟨0, hn0⟩
  let r : ℝ := 1 - h0
  have hr_pos : 0 < r := one_sub_head_pos hn hh
  have hh0_pos : 0 < h0 := hh.pos ⟨0, hn0⟩
  let h' := tailGainLb h
  let α' := tailIntensityLb α
  have hh' := isGainVector_tailGainLb hn hh
  have hα' := isStrictOrderedIntensity_tailIntensityLb hα
  have hα'_0 : α' ⟨0, by omega⟩ < 1 := by
    dsimp only [α', tailIntensityLb]
    rw [← hα0]
    exact hα.strictAnti (show (⟨0, hn0⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  obtain ⟨lamStar, _, hμ'_unit, hμ'_mean, hμ'_stop, hμ'_ent⟩ :=
    exists_maxEntropyMeasure_ec hh' hα' hα'_0
  let p' := maxEntropyPDF h' lamStar
  have hp' : IsProbabilityDensity p' := isProbabilityDensity_maxEntropyPDF h' lamStar
  have hp'_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p' s = 0 := fun s hs ↦ by
    simp [p', maxEntropyPDF_def, hs]
  obtain ⟨M', _, hM'⟩ := maxEntropyPDF_bounded h' lamStar
  have hp'_log := integrable_mul_log_maxEntropyPDF h' lamStar
  have hp'_mean : ∫ s in (0 : ℝ)..1, s * p' s = ∑ k : Fin (n - 1), h' k * α' k := by
    rw [← integral_mul_maxEntropyPDF, hμ'_mean]
  have hp'_stop : ∀ k : ℕ, 1 ≤ k → k < n - 1 →
      ∫ s in (0 : ℝ)..1, max (s - partialGainSum h' k) 0 * p' s ≤
        (1 - partialGainSum h' k) * residualMean h' α' k := fun k hk1 hkn ↦ by
    rw [← integral_mul_maxEntropyPDF,
      ← stopLossIntegral_eq_integral_posPart hμ'_unit (partialGainSum_le_one hh' k)]
    exact hμ'_stop k hk1 hkn
  let p : ℝ → ℝ := fun s ↦ p' ((s - h0) / r) / r
  have hp_nonneg : ∀ s, 0 ≤ p s := fun s ↦ div_nonneg (hp'.nonneg _) hr_pos.le
  have hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0 := fun s hs ↦ by
    have hnot : (s - h0) / r ∉ Set.Icc (0 : ℝ) 1 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs ⊢
      rcases hs with hs0 | hs1
      · left; exact div_neg_of_neg_of_pos (by linarith) hr_pos
      · right; rw [one_lt_div hr_pos]; dsimp only [r]; linarith
    simp [p, hp'_supp _ hnot]
  have hp_int : Integrable p volume := by
    have h1 : Integrable (fun u : ℝ ↦ p' (u / r)) volume := hp'.integrable.comp_div hr_pos.ne'
    have h2 : Integrable (fun s : ℝ ↦ p' ((s + (-h0)) / r)) volume := h1.comp_add_right (-h0)
    simpa [p, sub_eq_add_neg] using h2.div_const r
  have hp_int_one : ∫ s, p s = 1 := by
    change ∫ s, p' ((s - h0) / r) / r = 1
    rw [show (fun s : ℝ ↦ p' ((s - h0) / r) / r) = fun s ↦ p' ((s + (-h0)) / r) / r by
        ext s; rw [sub_eq_add_neg],
      integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ p' (u / r) / r) (-h0),
      integral_div, Measure.integral_comp_div p' r, abs_of_pos hr_pos, smul_eq_mul,
      hp'.integral_eq_one, mul_one, div_self hr_pos.ne']
  have hp : IsProbabilityDensity p := ⟨hp_nonneg, hp_int, hp_int_one⟩
  have hp_bdd : ∃ M : ℝ, ∀ s : ℝ, p s ≤ M :=
    ⟨M' / r, fun s ↦ div_le_div_of_nonneg_right (hM' _) hr_pos.le⟩
  have hp_log : Integrable (fun s ↦ p s * Real.log (p s)) volume := by
    have hrew : (fun s : ℝ ↦ p s * Real.log (p s)) = fun s ↦
        (p' ((s + (-h0)) / r) * Real.log (p' ((s + (-h0)) / r))) / r -
          (Real.log r / r) * p' ((s + (-h0)) / r) := by
      ext s
      dsimp only [p]
      rw [← sub_eq_add_neg]
      rcases (hp'.nonneg ((s - h0) / r)).eq_or_lt with h0' | hp_pos
      · rw [← h0']; simp
      · rw [Real.log_div hp_pos.ne' hr_pos.ne']; ring
    rw [hrew]
    have ha : Integrable
        (fun s : ℝ ↦ (p' ((s + (-h0)) / r) * Real.log (p' ((s + (-h0)) / r))) / r) volume :=
      ((hp'_log.comp_div hr_pos.ne').comp_add_right (-h0)).div_const r
    have hb : Integrable (fun s : ℝ ↦ (Real.log r / r) * p' ((s + (-h0)) / r)) volume :=
      ((hp'.integrable.comp_div hr_pos.ne').comp_add_right (-h0)).const_mul _
    exact ha.sub hb
  have hp_mul_eq : ∀ g : ℝ → ℝ, Continuous g →
      ∫ s in (0 : ℝ)..1, g s * p s = ∫ s' in (0 : ℝ)..1, g (h0 + r * s') * p' s' := by
    intro g hg
    have hI_l : ∫ s in (0 : ℝ)..1, g s * p s = ∫ s, g s * p s := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext s; rw [Set.indicator_apply]; split_ifs with hs <;> [rfl; simp [hp_supp s hs]]
    have hI_r : ∫ s' in (0 : ℝ)..1, g (h0 + r * s') * p' s' =
        ∫ s', g (h0 + r * s') * p' s' := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext s'; rw [Set.indicator_apply]
      split_ifs with hs <;> [rfl; simp [hp'_supp s' hs]]
    rw [hI_l, hI_r]
    have hshift : ∫ s, g s * p s = ∫ u, g (u + h0) * (p' (u / r) / r) := by
      have heq := integral_add_right_eq_self (μ := volume) (fun u ↦ g (u + h0) * (p' (u / r) / r))
        (-h0)
      simpa [p, sub_eq_add_neg] using heq
    rw [hshift]
    have hscale := Measure.integral_comp_div (fun s' : ℝ ↦ g (r * s' + h0) * (p' s' / r)) r
    rw [abs_of_pos hr_pos, smul_eq_mul] at hscale
    have heq_in : (fun u : ℝ ↦ g (u + h0) * (p' (u / r) / r)) =
        fun u ↦ g (r * (u / r) + h0) * (p' (u / r) / r) := by
      ext u; rw [mul_div_cancel₀ _ hr_pos.ne']
    rw [heq_in, hscale, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
    dsimp only
    rw [add_comm (r * s') h0]
    field_simp [hr_pos.ne']
  have hp_mean : ∫ s in (0 : ℝ)..1, s * p s = ∑ k : Fin n, h k * α k := by
    rw [hp_mul_eq (fun s ↦ s) continuous_id]
    simp_rw [add_mul, mul_assoc]
    have h1 : IntervalIntegrable (fun s' ↦ h0 * p' s') volume 0 1 :=
      (hp'.integrable.const_mul h0).intervalIntegrable
    have h2 : IntervalIntegrable (fun s' ↦ r * (s' * p' s')) volume 0 1 := by
      have hb : Integrable (fun s' ↦ s' * p' s') volume := by
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          (continuous_id : Continuous (fun s' : ℝ ↦ s')).continuousOn
        refine (hp'.integrable.const_mul B).mono'
          (continuous_id.aestronglyMeasurable.mul hp'.integrable.aestronglyMeasurable)
          (ae_of_all _ fun s' ↦ ?_)
        by_cases hs : s' ∈ Set.Icc (0 : ℝ) 1
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp'.nonneg s')]
          exact mul_le_mul_of_nonneg_right (hB s' hs) (hp'.nonneg s')
        · simp [hp'_supp s' hs]
      exact (hb.const_mul r).intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hp'_int01 : ∫ s' in (0 : ℝ)..1, p' s' = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      have hind : (Set.Icc (0 : ℝ) 1).indicator p' = p' := by
        ext s'; rw [Set.indicator_apply]; split_ifs with hs <;> [rfl; exact (hp'_supp s' hs).symm]
      rw [hind, hp'.integral_eq_one]
    rw [hp'_int01, mul_one, hp'_mean, sum_fin_split_zero_lb (by omega : 1 ≤ n)]
    have h0_eq : h ⟨0, hn0⟩ * α ⟨0, hn0⟩ = h0 := by rw [hα0, mul_one]
    rw [h0_eq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [h', α', tailIntensityLb, r, h0]
    rw [tailGainLb_eq hn0]
    field_simp [show 1 - h ⟨0, hn0⟩ ≠ 0 from hr_pos.ne']
  have hp_stop : ∀ k : ℕ, 1 ≤ k → k < n →
      ∫ s in (0 : ℝ)..1, max (s - partialGainSum h k) 0 * p s ≤
        (1 - partialGainSum h k) * residualMean h α k := by
    intro k hk1 hkn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one]
    have hm_lt : m < n - 1 := by omega
    rw [hp_mul_eq _ (by fun_prop), tail_residualMean_mul_succ hn hh α m,
      tail_partialGainSum_succ hn hh m]
    have hrew : (fun s' : ℝ ↦
        max (h0 + r * s' - (h ⟨0, hn0⟩ + (1 - h ⟨0, hn0⟩) * partialGainSum (tailGainLb h) m)) 0 *
          p' s') =
        fun s' ↦ r * (max (s' - partialGainSum h' m) 0 * p' s') := by
      ext s'
      change max (h0 + r * s' - (h0 + r * partialGainSum h' m)) 0 * p' s' = _
      rw [show h0 + r * s' - (h0 + r * partialGainSum h' m) = r * (s' - partialGainSum h' m)
          by ring]
      conv_lhs => rw [show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr_pos.le]
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · dsimp only [h', α']
      rw [partialGainSum_zero, sub_zero, one_mul,
        residualMean_zero (isGainVector_tailGainLb hn hh) (tailIntensityLb α)]
      have hcongr : ∫ s' in (0 : ℝ)..1, max (s' - 0) 0 * p' s' =
          ∫ s' in (0 : ℝ)..1, s' * p' s' := by
        refine intervalIntegral.integral_congr fun s' hs' ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs'
        rw [sub_zero, max_eq_left hs'.1]
      exact (hcongr.trans hp'_mean).le
    · exact hp'_stop m hm0 hm_lt
  have hbdd : BddBelow {dualEntropyObj h α ν₀ lam |
      (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 < i.val → 0 ≤ lam i)} :=
    ⟨shannonDiffEntropy p, by
      rintro _ ⟨ν₀, lam, hlam, rfl⟩
      exact gibbs_le_dualEntropyObj hh hp hp_supp hp_bdd hp_log hp_mean hp_stop ν₀ lam hlam⟩
  have hbdd' : BddBelow {dualEntropyObj h' α' ν₀ μ |
      (ν₀ : ℝ) (μ : Fin (n - 1) → ℝ) (_ : ∀ j : Fin (n - 1), 0 < j.val → 0 ≤ μ j)} :=
    ⟨shannonDiffEntropy p', by
      rintro _ ⟨ν₀, μ, hμ, rfl⟩
      exact gibbs_le_dualEntropyObj hh' hp' hp'_supp ⟨M', hM'⟩ hp'_log hp'_mean hp'_stop
        ν₀ μ hμ⟩
  have hle_pt : ∀ (ν₀ : ℝ) (μ : Fin (n - 1) → ℝ),
      (∀ j : Fin (n - 1), 0 < j.val → 0 ≤ μ j) →
      gammaE h α - Real.log r ≤ dualEntropyObj h' α' ν₀ μ := by
    intro ν₀ μ hμ
    refine le_trans ?_ (dualProfileObj_le_dualEntropyObj hh' α' ν₀ μ)
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    let M₀ : ℝ := max 1 (-μ j0 / r)
    let lamM : ℝ → Fin n → ℝ := fun M i ↦
      if (i : ℕ) = 0 then -M
      else if (i : ℕ) = 1 then M + μ j0 / r
      else μ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ / r
    have hlamM_cone : ∀ M ≥ M₀, ∀ i : Fin n, 0 < i.val → 0 ≤ lamM M i := fun M hM i hi ↦ by
      dsimp only [lamM]; split_ifs with hi0 hi1
      · omega
      · have hleM : -(μ j0 / r) ≤ M := by
          rw [← neg_div]; exact (le_max_right _ _).trans hM
        linarith
      · have him1 : (i : ℕ) - 1 < n - 1 := by have := i.isLt; omega
        have him1_pos : 0 < (⟨(i : ℕ) - 1, him1⟩ : Fin (n - 1)).1 := by dsimp; omega
        exact div_nonneg (hμ ⟨(i : ℕ) - 1, him1⟩ him1_pos) hr_pos.le
    have hexp_left : ∀ M (s : ℝ), s ∈ Set.Icc (0 : ℝ) h0 →
        dualExponent h (lamM M) s = M * s := fun M s hs ↦ by
      rw [dualExponent_def, dite_eq_left hn0]
      have hL0 : lamM M ⟨0, hn0⟩ = -M := by simp [lamM]
      have hsum0 : (∑ i : Fin n,
          if 1 ≤ (i : ℕ) then lamM M i * max (s - partialGainSum h i) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with hi
          · have hle : h0 ≤ partialGainSum h i := by
              have := monotone_partialGainSum (fun j ↦ (hh.pos j).le) hi
              rwa [tail_partialGainSum_succ hn hh 0, partialGainSum_zero, mul_zero, add_zero]
                at this
            rw [max_eq_right (by linarith [hs.2]), mul_zero]
          · rfl
      rw [hL0, hsum0]; ring
    have hexp_shift : ∀ M (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        dualExponent h (lamM M) (h0 + r * t) = M * h0 + dualExponent h' μ t := fun M t ht ↦ by
      rw [dualExponent_eq_neg_sum hn0, dualExponent_eq_neg_sum (by omega : 0 < n - 1),
        sum_fin_split_zero_lb (by omega : 1 ≤ n),
        sum_fin_split_zero_lb (by omega : 1 ≤ n - 1),
        sum_fin_split_zero_lb (by omega : 1 ≤ n - 1)]
      have h0_nn : 0 ≤ h0 + r * t := add_nonneg hh0_pos.le (mul_nonneg hr_pos.le ht.1)
      have hb0 : dualBasis h ⟨0, hn0⟩ (h0 + r * t) = h0 + r * t := by simp [dualBasis_def]
      have hb1 : dualBasis h ⟨1, by omega⟩ (h0 + r * t) = r * t := by
        rw [dualBasis_eq_posPart h _ h0_nn, tail_partialGainSum_succ hn hh 0, partialGainSum_zero,
          mul_zero, add_zero, add_sub_cancel_left, max_eq_left (mul_nonneg hr_pos.le ht.1)]
      have hb0' : dualBasis h' ⟨0, by omega⟩ t = t := by simp [dualBasis_def]
      have hL0 : lamM M ⟨0, hn0⟩ = -M := by simp [lamM]
      have hL1 : lamM M ⟨1, by omega⟩ = M + μ j0 / r := by simp [lamM]
      have hrest : ∑ k : Fin (n - 1 - 1), lamM M ⟨(k.1 + 1) + 1, by omega⟩ *
            dualBasis h ⟨(k.1 + 1) + 1, by omega⟩ (h0 + r * t) =
          ∑ k : Fin (n - 1 - 1), μ ⟨k.1 + 1, by omega⟩ *
            dualBasis h' ⟨k.1 + 1, by omega⟩ t := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hLk : lamM M ⟨(k.1 + 1) + 1, by omega⟩ = μ ⟨k.1 + 1, by omega⟩ / r := by
          dsimp only [lamM]; simp
        rw [hLk, dualBasis_eq_posPart h _ h0_nn, dualBasis_eq_posPart h' _ ht.1,
          tail_partialGainSum_succ hn hh (k.1 + 1),
          show h0 + r * t - (h0 + r * partialGainSum h' (k.1 + 1)) =
            r * (t - partialGainSum h' (k.1 + 1)) by ring]
        conv_lhs => rw [show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr_pos.le]
        have hidx : (⟨(k.1 + 1 : ℕ), by omega⟩ : Fin (n - 1)) = ⟨k.1 + 1, by omega⟩ := rfl
        field_simp [hr_pos.ne']
      rw [hb0, hb1, hb0', hL0, hL1, hrest, show j0 = ⟨0, by omega⟩ from rfl]
      field_simp [hr_pos.ne']; ring
    have hZ_eq : ∀ M : ℝ, Real.exp (-M * h0) * dualNormConst h (lamM M) 0 =
        (∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) + r * dualNormConst h' μ 0 := fun M ↦ by
      rw [dualNormConst_zero_eq_integral, dualNormConst_zero_eq_integral]
      have hcont : Continuous fun s ↦ Real.exp (dualExponent h (lamM M) s) :=
        Real.continuous_exp.comp (continuous_dualExponent h (lamM M))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 h0) (hcont.intervalIntegrable h0 1)
      have hI1 : Real.exp (-M * h0) * ∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h (lamM M) s) =
          ∫ u in (0 : ℝ)..h0, Real.exp (-M * u) := by
        have hc1 : ∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h (lamM M) s) =
            ∫ s in (0 : ℝ)..h0, Real.exp (M * s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le hh0_pos.le] at hs; rw [hexp_left M s hs]
        rw [hc1, ← intervalIntegral.integral_const_mul]
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun u ↦ Real.exp (-M * u)) h0 (a := 0) (b := h0)
        simp only [sub_zero, sub_self] at hsub
        rw [← hsub]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [← Real.exp_add]; ring_nf
      have hI2 : Real.exp (-M * h0) * ∫ s in h0..1, Real.exp (dualExponent h (lamM M) s) =
          r * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t) := by
        have hsc : ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h (lamM M) (h0 + r * t)) =
            r⁻¹ * ∫ s in h0..1, Real.exp (dualExponent h (lamM M) s) := by
          have hcomp1 := intervalIntegral.integral_comp_mul_left
            (fun u ↦ Real.exp (dualExponent h (lamM M) (h0 + u))) (a := 0) (b := 1) hr_pos.ne'
          have hcomp2 := intervalIntegral.integral_comp_add_left
            (fun s ↦ Real.exp (dualExponent h (lamM M) s)) h0 (a := 0) (b := r)
          simp only [mul_zero, mul_one, smul_eq_mul, add_zero] at hcomp1 hcomp2
          rw [show h0 + r = 1 by dsimp only [r]; ring] at hcomp2
          rw [hcomp1, hcomp2]
        have hcongr : ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h (lamM M) (h0 + r * t)) =
            Real.exp (M * h0) * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at ht
          rw [hexp_shift M t ht, Real.exp_add]
        have h1 : ∫ s in h0..1, Real.exp (dualExponent h (lamM M) s) =
            r * (Real.exp (M * h0) * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t)) := by
          rw [← hcongr, hsc, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        rw [h1, show Real.exp (-M * h0) * (r * (Real.exp (M * h0) *
            ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t))) =
            r * ((Real.exp (-M * h0) * Real.exp (M * h0)) *
              ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t)) by ring,
          ← Real.exp_add, show -M * h0 + M * h0 = 0 by ring, Real.exp_zero, one_mul]
      calc Real.exp (-M * h0) * ∫ s in (0 : ℝ)..1, Real.exp (dualExponent h (lamM M) s)
          = Real.exp (-M * h0) * ((∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h (lamM M) s)) +
              ∫ s in h0..1, Real.exp (dualExponent h (lamM M) s)) := by rw [← hsplit]
        _ = Real.exp (-M * h0) * (∫ s in (0 : ℝ)..h0, Real.exp (dualExponent h (lamM M) s)) +
              Real.exp (-M * h0) * (∫ s in h0..1, Real.exp (dualExponent h (lamM M) s)) :=
            mul_add _ _ _
        _ = (∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) +
              r * ∫ t in (0 : ℝ)..1, Real.exp (dualExponent h' μ t) := by rw [hI1, hI2]
    have hobj_eq : ∀ M : ℝ, dualProfileObj h α (lamM M) =
        (∑ j : Fin (n - 1), μ j * ((1 - partialGainSum h' j) * residualMean h' α' j)) +
          Real.log ((∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) + r * dualNormConst h' μ 0) := by
      intro M
      let C : ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ :=
        fun g β i ↦ (1 - partialGainSum g i) * residualMean g β i
      have hC0 : C h α ⟨0, hn0⟩ = h0 + r * C h' α' j0 := by
        dsimp only [C, j0]; rw [residualMean_mul hh α 0, residualMean_mul hh' α' 0,
          sum_fin_split_zero_lb (by omega : 1 ≤ n), Finset.mul_sum]
        simp only [Nat.zero_le, ↓reduceIte, hα0, mul_one]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [α', tailIntensityLb, r, h0]
        rw [tailGainLb_eq hn0]
        field_simp [show 1 - h ⟨0, hn0⟩ ≠ 0 from hr_pos.ne']
      have hCj : ∀ j : Fin (n - 1), C h α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ =
          r * C h' α' j := fun j ↦ by
        simpa [C] using tail_residualMean_mul_succ hn hh α j.1
      have hlin_eq : ∑ i : Fin n, lamM M i * C h α i =
          -M * h0 + ∑ j : Fin (n - 1), μ j * C h' α' j := by
        rw [sum_fin_split_zero_lb (by omega : 1 ≤ n),
          sum_fin_split_zero_lb (by omega : 1 ≤ n - 1),
          sum_fin_split_zero_lb (by omega : 1 ≤ n - 1), hC0]
        have hL0 : lamM M ⟨0, hn0⟩ = -M := by simp [lamM]
        have hL1 : lamM M ⟨1, by omega⟩ = M + μ j0 / r := by simp [lamM]
        have hC1 : C h α ⟨1, by omega⟩ = r * C h' α' j0 := hCj j0
        have hrest : ∑ k : Fin (n - 1 - 1), lamM M ⟨(k.1 + 1) + 1, by omega⟩ *
              C h α ⟨(k.1 + 1) + 1, by omega⟩ =
            ∑ k : Fin (n - 1 - 1), μ ⟨k.1 + 1, by omega⟩ * C h' α' ⟨k.1 + 1, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hLk : lamM M ⟨(k.1 + 1) + 1, by omega⟩ = μ ⟨k.1 + 1, by omega⟩ / r := by
            dsimp only [lamM]; simp
          rw [hLk, hCj ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩]
          field_simp [hr_pos.ne']
        rw [hL0, hL1, hC1, hrest, show j0 = ⟨0, by omega⟩ from rfl]
        field_simp [hr_pos.ne']; ring
      have hlog := congrArg Real.log (hZ_eq M)
      rw [Real.log_mul (Real.exp_pos _).ne' (dualNormConst_zero_pos h (lamM M)).ne',
        Real.log_exp] at hlog
      rw [dualProfileObj_def, hlin_eq]
      dsimp only [C] at *
      linarith [hlog]
    have hI_tendsto :
        Tendsto (fun M : ℝ ↦ ∫ u in (0 : ℝ)..h0, Real.exp (-M * u)) atTop (𝓝 0) := by
      have h0_eq : ∀ᶠ M in atTop, ∫ u in (0 : ℝ)..h0, Real.exp (-M * u) =
          (1 - Real.exp (-M * h0)) / M := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have hder : ∀ u ∈ Set.uIcc (0 : ℝ) h0,
            HasDerivAt (fun x : ℝ ↦ -Real.exp (-M * x) / M) (Real.exp (-M * u)) u :=
          fun u _ ↦ by
            have hd := (((hasDerivAt_id u).const_mul (-M)).congr_deriv
              (by ring : (-M) * 1 = -M)).exp.neg.div_const M
            exact hd.congr_deriv (by simp only [id_eq]; field_simp [hM.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-M * u)).intervalIntegrable 0 h0)]
        simp only [mul_zero, Real.exp_zero]
        ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) ?_ ?_
      · filter_upwards [h0_eq, eventually_gt_atTop (0 : ℝ)] with M hM hM0
        rw [hM]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM0.le) hh0_pos.le))) hM0.le
      · filter_upwards [h0_eq, eventually_gt_atTop (0 : ℝ)] with M hM hM0
        rw [hM]; exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-M * h0)]) hM0.le
    have hobj_tendsto : Tendsto (fun M : ℝ ↦ dualProfileObj h α (lamM M)) atTop
        (𝓝 (dualProfileObj h' α' μ + Real.log r)) := by
      simp_rw [hobj_eq]
      rw [dualProfileObj_def, add_assoc]
      refine tendsto_const_nhds.add ?_
      have hlog_add : Real.log (r * dualNormConst h' μ 0) =
          Real.log (dualNormConst h' μ 0) + Real.log r := by
        rw [Real.log_mul hr_pos.ne' (dualNormConst_zero_pos h' μ).ne', add_comm]
      rw [← hlog_add]
      exact (Real.continuousAt_log
        (mul_pos hr_pos (dualNormConst_zero_pos h' μ)).ne').tendsto.comp
        (by simpa using hI_tendsto.add tendsto_const_nhds)
    have hlim : gammaE h α ≤ dualProfileObj h' α' μ + Real.log r := by
      refine ge_of_tendsto hobj_tendsto ?_
      filter_upwards [eventually_ge_atTop M₀] with M hM
      rw [gammaE_def h α, ← dualEntropyObj_optimal_nu0 hh α (lamM M)]
      exact csInf_le hbdd ⟨_, lamM M, hlamM_cone M hM, rfl⟩
    linarith
  rw [gammaE_def h' α']
  have hle_inf : gammaE h α - Real.log r ≤ sInf {dualEntropyObj h' α' ν₀ μ |
      (ν₀ : ℝ) (μ : Fin (n - 1) → ℝ) (_ : ∀ j : Fin (n - 1), 0 < j.val → 0 ≤ μ j)} := by
    refine le_csInf ⟨dualEntropyObj h' α' 0 0, 0, 0, fun _ _ ↦ le_rfl, rfl⟩ ?_
    rintro _ ⟨ν₀, μ, hμ, rfl⟩
    exact hle_pt ν₀ μ hμ
  linarith

/-- EPI-based lower bound for the EC-OIC (`ecmc:lbd`, `eq:gammaE`):
`C_E(h, α, σ) ≥ (1 / 2) log (1 + exp(2 γ_E(h, α)) / (2 π e σ²))` for `2 ≤ n`. -/
theorem ecCapacity_ge_lowerBound {n : ℕ} (hn : 2 ≤ n) {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    2⁻¹ * Real.log (1 + Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
      ecCapacity h α σ := by
  have hn0 : 0 < n := hh.pos_dim
  rcases (hα.le_one ⟨0, hn0⟩).eq_or_lt with hα0 | hα0
  · let h0 : ℝ := h ⟨0, hn0⟩
    let r : ℝ := 1 - h0
    have hr_pos : 0 < r := one_sub_head_pos hn hh
    have hh0_pos : 0 < h0 := hh.pos ⟨0, hn0⟩
    let h' := tailGainLb h
    let α' := tailIntensityLb α
    have hh' := isGainVector_tailGainLb hn hh
    have hα' := isStrictOrderedIntensity_tailIntensityLb hα
    have hα'_0 : α' ⟨0, by omega⟩ < 1 := by
      dsimp only [α', tailIntensityLb]
      rw [← hα0]
      exact hα.strictAnti (show (⟨0, hn0⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    obtain ⟨lamStar, _, hμ'_unit, hμ'_mean, hμ'_stop, hμ'_ent⟩ :=
      exists_maxEntropyMeasure_ec hh' hα' hα'_0
    let μ' : Measure ℝ := maxEntropyMeasure h' lamStar
    have hμ'_prob : IsProbabilityMeasure μ' := hμ'_unit.isProbabilityMeasure
    let eX : ℝ ≃ᵐ ℝ :=
      { toFun := fun s' ↦ h0 + r * s'
        invFun := fun s ↦ (s - h0) / r
        left_inv := fun s' ↦ by simp [mul_div_cancel_left₀ _ hr_pos.ne']
        right_inv := fun s ↦ by simp [mul_div_cancel₀ _ hr_pos.ne']
        measurable_toFun := measurable_const.add (measurable_const.mul measurable_id)
        measurable_invFun := (measurable_id.sub_const h0).div_const r }
    let μ : Measure ℝ := μ'.map eX
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr inferInstance
    have hμ_unit : IsUnitSupportLaw μ := by
      refine isUnitSupportLaw_iff.mpr ⟨hμ_prob, ?_⟩
      refine (ae_map_iff eX.measurable.aemeasurable measurableSet_Icc).mpr ?_
      filter_upwards [hμ'_unit.ae_mem_Icc] with s' hs'
      change h0 + r * s' ∈ Set.Icc (0 : ℝ) 1
      refine ⟨by nlinarith [hs'.1], ?_⟩
      have h1 : h0 + r = 1 := by dsimp only [r]; ring
      nlinarith [hs'.2]
    have hμ_mean : ∫ s, s ∂μ = ∑ k : Fin n, h k * α k := by
      dsimp only [μ]
      rw [integral_map (f := fun s : ℝ ↦ s) eX.measurable.aemeasurable aestronglyMeasurable_id]
      simp only [eX, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [integral_add (f := fun _ ↦ h0) (g := fun s' ↦ r * s')
          (integrable_const h0) (hμ'_unit.integrable_id.const_mul r),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        hμ'_mean, sum_fin_split_zero_lb (by omega : 1 ≤ n)]
      have h0_eq : h ⟨0, hn0⟩ * α ⟨0, hn0⟩ = h0 := by rw [hα0, mul_one]
      rw [h0_eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [tailIntensityLb, r, h0]
      rw [tailGainLb_eq hn0]
      field_simp [show 1 - h ⟨0, hn0⟩ ≠ 0 from hr_pos.ne']
    have hμ_stop : ∀ k : ℕ, 1 ≤ k → k < n →
        stopLossIntegral μ (partialGainSum h k) ≤
          (1 - partialGainSum h k) * residualMean h α k := by
      intro k hk1 hkn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_eq_add_one]
      have hm_lt : m < n - 1 := by omega
      rw [stopLossIntegral_eq_integral_posPart hμ_unit (partialGainSum_le_one hh (m + 1)),
        tail_residualMean_mul_succ hn hh α m, tail_partialGainSum_succ hn hh m]
      have hmap_int :
          ∫ s, max (s - (h ⟨0, hn0⟩ + (1 - h ⟨0, hn0⟩) * partialGainSum (tailGainLb h) m)) 0
              ∂μ =
            r * stopLossIntegral μ' (partialGainSum h' m) := by
        dsimp only [μ]
        have hcont : Continuous (fun s : ℝ ↦ max (s - (h0 + r * partialGainSum h' m)) 0) := by
          fun_prop
        rw [integral_map eX.measurable.aemeasurable hcont.aestronglyMeasurable]
        have hrew : (fun s' : ℝ ↦ max (eX s' - (h0 + r * partialGainSum h' m)) 0) =
            fun s' ↦ r * max (s' - partialGainSum h' m) 0 := by
          ext s'
          change max (h0 + r * s' - (h0 + r * partialGainSum h' m)) 0 = _
          rw [show h0 + r * s' - (h0 + r * partialGainSum h' m) =
              r * (s' - partialGainSum h' m) by ring]
          conv_lhs => rw [show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr_pos.le]
        change ∫ s', max (eX s' - (h0 + r * partialGainSum h' m)) 0 ∂μ' =
          r * stopLossIntegral μ' (partialGainSum h' m)
        rw [hrew, integral_const_mul,
          ← stopLossIntegral_eq_integral_posPart hμ'_unit (partialGainSum_le_one hh' m)]
      rw [hmap_int]
      refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · dsimp only [h', α']
        rw [partialGainSum_zero, stopLossIntegral_zero hμ'_unit, hμ'_mean,
          sub_zero, one_mul,
          residualMean_zero (isGainVector_tailGainLb hn hh) (tailIntensityLb α)]
      · exact hμ'_stop m hm0 hm_lt
    have hmi_eq : channelMutualInfo μ (sisoAwgnKernel σ) =
        channelMutualInfo μ' (sisoAwgnKernel (σ / r)) := by
      refine channelMutualInfo_map_equiv eX eX μ' (sisoAwgnKernel (σ / r))
        (sisoAwgnKernel σ) fun s' ↦ ?_
      rw [sisoAwgnKernel_apply, sisoAwgnKernel_apply]
      have heX_eq : (eX : ℝ → ℝ) = (h0 + ·) ∘ (r * ·) := rfl
      change gaussianReal (h0 + r * s') (σ ^ 2).toNNReal =
        (gaussianReal s' ((σ / r) ^ 2).toNNReal).map eX
      rw [heX_eq, ← Measure.map_map (measurable_const_add h0) (measurable_const_mul r),
        gaussianReal_map_const_mul r, gaussianReal_map_const_add h0, add_comm (r * s') h0]
      congr 1
      ext
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg (σ / r)),
        Real.coe_toNNReal _ (sq_nonneg σ), div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr_pos.ne')]
    obtain ⟨M, _, hM⟩ := maxEntropyPDF_bounded h' lamStar
    have hepi := awgn_epi_lowerBound_of_boundedDensity
      (isProbabilityDensity_maxEntropyPDF h' lamStar)
      (fun s hs ↦ by simp [maxEntropyPDF_def, hs]) ⟨M, hM⟩
      (integrable_mul_log_maxEntropyPDF h' lamStar) (div_pos hσ hr_pos)
    rw [hμ'_ent, ← maxEntropyMeasure_def, one_div] at hepi
    have hgamma := gammaE_le_tail_of_first_eq_one hn hh hα hα0
    have hexp_le : Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1 * σ ^ 2) ≤
        Real.exp (2 * gammaE h' α') / (2 * Real.pi * Real.exp 1 * (σ / r) ^ 2) := by
      have hexp : Real.exp (2 * gammaE h α) ≤ Real.exp (2 * gammaE h' α') * r ^ 2 := by
        calc Real.exp (2 * gammaE h α)
            ≤ Real.exp (2 * (gammaE h' α' + Real.log r)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (2 * gammaE h' α') * r ^ 2 := by
              rw [mul_add, Real.exp_add,
                show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; ring,
                Real.exp_log (pow_pos hr_pos 2)]
      calc Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1 * σ ^ 2)
          ≤ (Real.exp (2 * gammaE h' α') * r ^ 2) / (2 * Real.pi * Real.exp 1 * σ ^ 2) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ = Real.exp (2 * gammaE h' α') / (2 * Real.pi * Real.exp 1 * (σ / r) ^ 2) := by
            field_simp [hr_pos.ne', hσ.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    have hlog_mono : 2⁻¹ * Real.log (1 + Real.exp (2 * gammaE h α) /
          (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
        2⁻¹ * Real.log (1 + Real.exp (2 * gammaE h' α') /
          (2 * Real.pi * Real.exp 1 * (σ / r) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
      linarith
    have hcap : (channelMutualInfo μ' (sisoAwgnKernel (σ / r))).toReal ≤ ecCapacity h α σ := by
      rw [← congrArg ENNReal.toReal hmi_eq, corollary_ecc hh hα.isOrderedIntensity σ]
      exact le_csSup (bddAbove_siso_of_pred (fun _ hν ↦ hν.1) hσ)
        ⟨μ, ⟨hμ_unit, hμ_mean, hμ_stop⟩, rfl⟩
    exact hlog_mono.trans (hepi.trans hcap)
  · exact ecCapacity_ge_lowerBound_of_first_lt_one hh hα hα0 hσ

/-- EPI-based lower bound for the BC-OIC (`bcmc:lbd`, `eq:gammaB`):
`C_B(h, α, σ) ≥ (1 / 2) log (1 + exp(2 γ_B(h, α)) / (2 π e σ²))`. -/
theorem bcCapacity_ge_lowerBound {n : ℕ} {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    2⁻¹ * Real.log (1 + Real.exp (2 * gammaB h α) / (2 * Real.pi * Real.exp 1 * σ ^ 2)) ≤
      bcCapacity h α σ := by
  obtain ⟨lamStar, _, hunit, hstop, hent⟩ := exists_maxEntropyMeasure_bc hh hα
  obtain ⟨M, _, hM⟩ := maxEntropyPDF_bounded h lamStar
  have hepi := awgn_epi_lowerBound_of_boundedDensity
    (isProbabilityDensity_maxEntropyPDF h lamStar)
    (fun s hs ↦ by simp [maxEntropyPDF_def, hs]) ⟨M, hM⟩
    (integrable_mul_log_maxEntropyPDF h lamStar) hσ
  rw [hent, ← maxEntropyMeasure_def, one_div] at hepi
  rw [corollary_bcmc hh hα.isOrderedIntensity σ]
  exact hepi.trans (le_csSup (bddAbove_siso_of_pred (fun _ hν ↦ hν.1) hσ)
    ⟨maxEntropyMeasure h lamStar, ⟨hunit, hstop⟩, rfl⟩)

end Papers.arxiv_2111_11637

end
