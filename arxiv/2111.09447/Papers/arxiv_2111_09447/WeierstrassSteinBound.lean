module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447v1, https://arxiv.org/abs/2111.09447. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.RiskDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2111_09447.SingleDrawAsymptotics
import Papers.arxiv_2111_09447.Smoothness
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Stein-Term Second-Moment Bound for Bounded Continuous Estimators

Trigonometric moment identities for `gaussianReal 0 1` and upper bound relating the second moment
of the Stein divergence term to the reducible variance of `cbEstimator` for bounded continuous
one-dimensional estimators, formalized under standard Lean axioms.

## Main declarations

- `stein_sq_le_of_bounded_continuous`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): counterexample
  infrastructure for Section 4.2 Proposition 4 (`\label{prop:cb_rvar}`, `\eqref{eq:cb_rvar_bd}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

private lemma memLp_two_norm_sq_of_memLp_four {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {P : Measure Ω} {Z : Ω → F} (hZ : MemLp Z 4 P) :
    MemLp (fun x ↦ ‖Z x‖ ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hZ.aestronglyMeasurable.norm.pow 2)).mpr
    (by simpa only [Pi.pow_apply, ← pow_mul] using hZ.integrable_norm_pow (p := 4) (by norm_num))


private lemma measurable_inner_euc {X : Type*} [MeasurableSpace X] {n : ℕ}
    {f g : X → Euc n} (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ ⟪f x, g x⟫) :=
  continuous_inner.measurable.comp (hf.prodMk hg)


private lemma integral_odd_gaussianReal_zero {v : ℝ≥0} {f : ℝ → ℝ}
    (hf_int : Integrable f (gaussianReal 0 v)) (hodd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  have h := integral_map measurable_neg.aemeasurable (hmap ▸ hf_int.aestronglyMeasurable)
  rw [hmap] at h
  have hpt : ∫ z, f (-z) ∂gaussianReal 0 v = -∫ z, f z ∂gaussianReal 0 v := by
    simp_rw [hodd]; exact integral_neg _
  linarith

private lemma integral_mul_sin_gaussianReal (t : ℝ) :
    ∫ z, z * Real.sin (t * z) ∂gaussianReal 0 1 = t * Real.exp (-t ^ 2 / 2) := by
  let γ := gaussianReal 0 1
  let F : ℝ → ℝ → ℝ := fun s z ↦ Real.cos (s * z)
  let F' : ℝ → ℝ → ℝ := fun s z ↦ -(z * Real.sin (s * z))
  have hF_meas (s : ℝ) : AEStronglyMeasurable (F s) γ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hF'_meas (s : ℝ) : AEStronglyMeasurable (F' s) γ :=
    (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg.measurable.aestronglyMeasurable
  have hF_int : Integrable (F t) γ := Integrable.of_bound (hF_meas t) 1
    (.of_forall fun z ↦ by simpa [F] using Real.abs_cos_le_one (t * z))
  have h_bd : ∀ᵐ z ∂γ, ∀ s ∈ (Set.univ : Set ℝ), ‖F' s z‖ ≤ |z| :=
    .of_forall fun z s _ ↦ by
      dsimp only [F']; rw [Real.norm_eq_abs, abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _)
  have h_diff : ∀ᵐ z ∂γ, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (fun s ↦ F s z) (F' s z) s :=
    .of_forall fun z s _ ↦ by
      dsimp only [F, F']
      exact (((hasDerivAt_id s).mul_const z).cos).congr_deriv (by simp [mul_comm])
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem (.of_forall hF_meas)
    hF_int (hF'_meas t) h_bd (TauCeti.Probability.integrable_abs_gaussianReal 0 1) h_diff).2
  rw [show (fun s ↦ ∫ z, F s z ∂γ) = fun s ↦ Real.exp (-s ^ 2 / 2) from
    funext TauCeti.Probability.integral_cos_gaussianReal] at hd1
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-(2 * t ^ 1) / 2)) t :=
      ((hasDerivAt_pow 2 t).neg.div_const 2).exp
    exact h0.congr_deriv (by ring)
  have heq := hd1.unique hd2
  dsimp only [F'] at heq; rw [integral_neg] at heq; linarith

private lemma integral_mul_cos_shift_gaussianReal {α : ℝ} (hα : 0 < α) (μ y : ℝ) :
    (2 / Real.sqrt α) * ∫ z, z * Real.cos (μ * (y + Real.sqrt α * z)) ∂gaussianReal 0 1 =
      -2 * μ * Real.exp (-α * μ ^ 2 / 2) * Real.sin (μ * y) := by
  let γ := gaussianReal 0 1; let lam := μ * Real.sqrt α
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hcos_int : Integrable (fun z : ℝ ↦ z * Real.cos (lam * z)) γ :=
    habs.mono' (continuous_id.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one _))
  have hsin_int : Integrable (fun z : ℝ ↦ z * Real.sin (lam * z)) γ :=
    habs.mono' (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _))
  have hcos_zero : ∫ z, z * Real.cos (lam * z) ∂γ = 0 :=
    integral_odd_gaussianReal_zero hcos_int fun z ↦ by rw [mul_neg, Real.cos_neg, neg_mul]
  have hexp (z : ℝ) : z * Real.cos (μ * (y + Real.sqrt α * z)) =
      Real.cos (μ * y) * (z * Real.cos (lam * z)) -
        Real.sin (μ * y) * (z * Real.sin (lam * z)) := by
    rw [show μ * (y + Real.sqrt α * z) = μ * y + lam * z by dsimp [lam]; ring, Real.cos_add]; ring
  simp_rw [hexp]
  rw [integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
    integral_const_mul, integral_const_mul, hcos_zero, integral_mul_sin_gaussianReal,
    mul_zero, zero_sub]
  dsimp only [lam]
  have hsq : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  rw [show (μ * Real.sqrt α) ^ 2 = α * μ ^ 2 by rw [mul_pow, Real.sq_sqrt hα.le]; ring]
  field_simp [hsq]

private lemma measurePreserving_eval_zero_smul {c : ℝ} (hc : 0 ≤ c) :
    MeasurePreserving (fun y : Euc 1 ↦ y 0)
      (multivariateGaussian (0 : Euc 1) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (gaussianReal 0 c.toNNReal) := by
  have h := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : Euc 1)) (S := c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (Matrix.PosSemidef.one.smul hc) (i := (0 : Fin 1))
  simpa [Matrix.smul_apply, Matrix.one_apply] using h

private lemma stein_second_moment_le {g₀ : ℝ → ℝ} (hg₀_cont : Continuous g₀)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_bdd : ∀ t, |g₀ t| ≤ M₀) :
    let g : Euc 1 → Euc 1 := fun y ↦ g₀ (y 0) • EuclideanSpace.single 0 1
    let Q := (normalMeansLaw (0 : Euc 1) 1).prod (normalMeansLaw (0 : Euc 1) 1)
    let Φ0 := ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw (0 : Euc 1) 1
    ∃ C₁ ≥ 0, ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (4 / α) *
          (∫ p : Euc 1 × Euc 1, (p.2 0 * (p.1 0 - g₀ (p.1 0 + Real.sqrt α * p.2 0))) ^ 2 ∂Q) ≤
        (4 / α) * Φ0 + C₁ / Real.sqrt α := by
  intro g Q Φ0
  have hproj_meas : Measurable (fun y : Euc 1 ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hg_meas : Measurable g := (hg₀_cont.measurable.comp hproj_meas).smul_const _
  have hg4_1 : MemLp g 4 (elevatedNormalLaw 0 1 1) :=
    MemLp.of_bound hg_meas.aestronglyMeasurable M₀ (.of_forall fun y ↦ by
      dsimp only [g]; rw [norm_smul, Real.norm_eq_abs]; simpa using hg₀_bdd (y 0))
  let f_sq : Euc 1 → ℝ := fun y ↦ ‖y - g y‖ ^ 2
  have hf_int : Integrable f_sq (elevatedNormalLaw 0 1 1) :=
    (((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_1).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).norm.integrable_sq
  have hf_mul_int : Integrable (fun y : Euc 1 ↦ f_sq y * ‖y - 0‖ ^ 2) (elevatedNormalLaw 0 1 1) :=
    (memLp_two_norm_sq_of_memLp_four
      ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_1)).integrable_mul
      (memLp_two_norm_sq_of_memLp_four
        ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub (memLp_const 0)))
  let Φ : ℝ → ℝ := fun α ↦ ∫ y, f_sq y ∂elevatedNormalLaw 0 1 α
  let Φ' : ℝ → ℝ := fun α ↦
    -(1 : ℝ) / (2 * (1 + α)) * (∫ y, f_sq y ∂elevatedNormalLaw 0 1 α) +
      1 / (2 * 1 ^ 2 * (1 + α) ^ 2) * ∫ y, f_sq y * ‖y - 0‖ ^ 2 ∂elevatedNormalLaw 0 1 α
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc 0 (1 / 2)) := by
    have hc1 := (contDiffOn_integral_elevatedNormalLaw_top zero_lt_one hf_int).continuousOn.mono
      (fun α (hα : α ∈ Set.Icc 0 (1 / 2)) ↦ ⟨hα.1, by linarith [hα.2]⟩)
    have hc2 := (contDiffOn_integral_elevatedNormalLaw_top zero_lt_one hf_mul_int).continuousOn.mono
      (fun α (hα : α ∈ Set.Icc 0 (1 / 2)) ↦ ⟨hα.1, by linarith [hα.2]⟩)
    refine ContinuousOn.add (ContinuousOn.mul ?_ hc1) (ContinuousOn.mul ?_ hc2)
    · exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
        fun x hx ↦ by linarith [hx.1]
    · exact continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2))
        fun x hx ↦ by positivity [show 0 < 1 + x by linarith [hx.1]]
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'_cont
  let L := max L₀ 0
  have hΦ_lip {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) : Φ α ≤ Φ 0 + L * α := by
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt Φ (Φ' t) (Set.Icc 0 (1 / 2)) t :=
      fun t ht ↦ by
        simpa [Φ, Φ'] using (hasDerivAt_integral_elevatedNormalLaw (n := 1) (θ := 0) (σ := 1)
          (β := 1) one_ne_zero hf_int ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) hd
      (fun t ht ↦ (hL₀ t ht).trans (le_max_left L₀ 0)) (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ hα
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr hα.1), sub_zero] at hmvt
    linarith [le_abs_self (Φ α - Φ 0)]
  let R0 : ℝ := 3 * (2 * (24 + M₀ ^ 4) + 3 + 3 / 2)
  let M1 : ℝ := 2 * (4 + M₀ ^ 2)
  let C₁ := 4 * (L + 2 + R0 + 2 * Real.sqrt M1 * Real.sqrt R0)
  have hL_nn : 0 ≤ L := le_max_right _ _
  refine ⟨C₁, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1; have hα_le : α ≤ 1 / 2 := hα.2.le
  let P := canonicalMeasure (0 : Euc 1) 1 1
  let Y := canonicalY (n := 1) (B := 1); let ω := canonicalNoise (n := 1) (B := 1)
  have hY := hasLaw_canonicalY (0 : Euc 1) 1 1
  have hω0 := hasLaw_canonicalNoise (0 : Euc 1) 1 (0 : Fin 1)
  have hind := indepFun_canonicalY_canonicalNoise (0 : Euc 1) 1 (0 : Fin 1)
  let U := bootstrapDraw α Y ω 0; let W := coupledDraw α Y ω 0
  have hU_law := hasLaw_bootstrapDraw hα0.le 0 hY hω0 hind
  have hW_law := hasLaw_coupledDraw hα0 0 hY hω0 hind
  have hUW_ind := indepFun_bootstrapDraw_coupledDraw hα0 0 hY hω0 hind
  let u : CanonicalSpace 1 1 → ℝ := fun x ↦ U x 0
  let v : CanonicalSpace 1 1 → ℝ := fun x ↦ -(Real.sqrt α / (1 + α)) * W x 0
  have hu_meas : Measurable u := hproj_meas.comp
    (measurable_fst.add
      ((measurable_const_smul _).comp ((measurable_pi_apply 0).comp measurable_snd)))
  have hv_meas : Measurable v :=
    (hproj_meas.comp (measurable_fst.sub
      ((measurable_const_smul _).comp ((measurable_pi_apply 0).comp measurable_snd)))).const_mul _
  have huv_ind : IndepFun u v P := hUW_ind.comp hproj_meas (hproj_meas.const_mul _)
  let vu : ℝ≥0 := (1 + α).toNNReal
  have hvu_val : (vu : ℝ) = 1 + α := Real.coe_toNNReal _ (by linarith)
  have hu_law : HasLaw u (gaussianReal 0 vu) P := by
    have hmp : MeasurePreserving (fun y : Euc 1 ↦ y 0) (elevatedNormalLaw 0 1 α)
        (gaussianReal 0 vu) := by
      rw [elevatedNormalLaw_def, show ((1 + α) * (1 : ℝ) ^ 2) = 1 + α by ring]
      exact measurePreserving_eval_zero_smul (by linarith)
    exact hmp.hasLaw.comp hU_law
  let vw : ℝ≥0 := (1 + α⁻¹).toNNReal
  have hvw_val : (vw : ℝ) = 1 + α⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hW0_law : HasLaw (fun x ↦ W x 0) (gaussianReal 0 vw) P := by
    have hmp : MeasurePreserving (fun y : Euc 1 ↦ y 0)
        (multivariateGaussian (0 : Euc 1) (((1 + α⁻¹) * 1 ^ 2) • 1)) (gaussianReal 0 vw) := by
      rw [show ((1 + α⁻¹) * (1 : ℝ) ^ 2) = 1 + α⁻¹ by ring]
      exact measurePreserving_eval_zero_smul (by positivity)
    exact hmp.hasLaw.comp hW_law
  have hv2 : ∫ x, (v x) ^ 2 ∂P = 1 / (1 + α) := by
    have h := hW0_law.integral_comp (f := fun t : ℝ ↦ t ^ 2)
      (continuous_id.pow 2).measurable.aestronglyMeasurable
    have hvw : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 vw = 1 + α⁻¹ := by
      simpa [hvw_val] using TauCeti.Probability.integral_sq_gaussianReal (0 : ℝ) vw
    have hpt : ∫ x, (v x) ^ 2 ∂P = (Real.sqrt α / (1 + α)) ^ 2 * ∫ x, (W x 0) ^ 2 ∂P := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp [v]; ring)
    rw [hpt, show (∫ x, (W x 0) ^ 2 ∂P) = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 vw from h,
      hvw, div_pow, Real.sq_sqrt hα0.le]
    field_simp [hα0.ne', show 1 + α ≠ 0 by linarith]; ring
  have hv4 : ∫ x, (v x) ^ 4 ∂P ≤ 3 := by
    have h := hW0_law.integral_comp (f := fun t : ℝ ↦ t ^ 4)
      (continuous_id.pow 4).measurable.aestronglyMeasurable
    have hmom : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 vw = 3 * (1 + α⁻¹) ^ 2 := by
      simpa [sub_zero, hvw_val] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 vw
    have hpt : ∫ x, (v x) ^ 4 ∂P = (Real.sqrt α / (1 + α)) ^ 4 * ∫ x, (W x 0) ^ 4 ∂P := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp [v]; ring)
    rw [hpt, show (∫ x, (W x 0) ^ 4 ∂P) = ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 vw from h, hmom,
      div_pow, show Real.sqrt α ^ 4 = α ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hα0.le],
      show α ^ 2 / (1 + α) ^ 4 * (3 * (1 + α⁻¹) ^ 2) = 3 / (1 + α) ^ 2 by
        field_simp [hα0.ne', show 1 + α ≠ 0 by linarith]; ring]
    exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  have hu2 : ∫ x, (u x) ^ 2 ∂P = 1 + α := by
    have h := hu_law.integral_comp (f := fun t : ℝ ↦ t ^ 2)
      (continuous_id.pow 2).measurable.aestronglyMeasurable
    simpa [hvu_val] using h.trans (by
      simpa [hvu_val] using TauCeti.Probability.integral_sq_gaussianReal (0 : ℝ) vu)
  have hu4 : ∫ x, (u x) ^ 4 ∂P = 3 * (1 + α) ^ 2 := by
    have h := hu_law.integral_comp (f := fun t : ℝ ↦ t ^ 4)
      (continuous_id.pow 4).measurable.aestronglyMeasurable
    simpa [sub_zero, hvu_val] using h.trans (by
      simpa [sub_zero, hvu_val] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 vu)
  have hu_L4 : MemLp u 4 P := hu_law.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have hv_L4 : MemLp v 4 P :=
    (hW0_law.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))).const_mul _
  let Af : ℝ → ℝ := fun t ↦ (1 / (1 + α)) * t - g₀ t
  have hAf_meas : Measurable Af := (measurable_id.const_mul _).sub hg₀_cont.measurable
  let A : CanonicalSpace 1 1 → ℝ := fun x ↦ Af (u x)
  have hA_meas : Measurable A := hAf_meas.comp hu_meas
  have hA_bdd (x : CanonicalSpace 1 1) : |A x| ≤ |u x| + M₀ := by
    dsimp only [A, Af]
    have h1 : |(1 / (1 + α)) * u x| ≤ |u x| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + α))]
      exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by linarith) (by linarith))
    linarith [abs_sub ((1 / (1 + α)) * u x) (g₀ (u x)), hg₀_bdd (u x)]
  have hA_L4 : MemLp A 4 P := MemLp.mono (hu_L4.norm.add (memLp_const M₀))
    hA_meas.aestronglyMeasurable (.of_forall fun x ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hM₀_nn)]; exact hA_bdd x)
  have hz_eq (x : CanonicalSpace 1 1) : ω 0 x 0 = (Real.sqrt α / (1 + α)) * u x + v x := by
    dsimp only [u, v, U, W]; rw [bootstrapDraw_apply, coupledDraw_apply]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hpos : 1 + α ≠ 0 := by linarith only [hα0]
    have hne : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα0
    field_simp [hpos, hne]; ring_nf; rw [Real.sq_sqrt hα0.le]
  have hy_eq (x : CanonicalSpace 1 1) : Y x 0 = (1 / (1 + α)) * u x - Real.sqrt α * v x := by
    dsimp only [u, v, U, W]; rw [bootstrapDraw_apply, coupledDraw_apply]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hpos : 1 + α ≠ 0 := by linarith only [hα0]
    have hne : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα0
    field_simp [hpos, hne]; ring_nf; rw [Real.sq_sqrt hα0.le]
  let r : CanonicalSpace 1 1 → ℝ :=
    fun x ↦ (u x * A x / (1 + α) - (v x) ^ 2) - (Real.sqrt α / (1 + α)) * u x * v x
  have hprod_pt (x : CanonicalSpace 1 1) :
      ω 0 x 0 * (Y x 0 - g₀ (u x)) = A x * v x + Real.sqrt α * r x := by
    rw [hz_eq, hy_eq]; dsimp only [A, Af, r]; ring_nf
  have hpair_Q : HasLaw (fun x : CanonicalSpace 1 1 ↦ (Y x, ω 0 x)) Q P :=
    ⟨hY.aemeasurable.prodMk hω0.aemeasurable, by
      rw [hind.map_prod_eq_prod_map_map hY.aemeasurable hω0.aemeasurable, hY.map_eq, hω0.map_eq]⟩
  have hQ_to_P : ∫ p : Euc 1 × Euc 1,
      (p.2 0 * (p.1 0 - g₀ (p.1 0 + Real.sqrt α * p.2 0))) ^ 2 ∂Q =
      ∫ x, (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2 ∂P :=
    (hpair_Q.integral_comp (((hproj_meas.comp measurable_snd).mul
      ((hproj_meas.comp measurable_fst).sub (hg₀_cont.measurable.comp
        ((hproj_meas.comp measurable_fst).add
          ((hproj_meas.comp measurable_snd).const_mul _))))).pow_const 2
      |>.aestronglyMeasurable)).symm
  have hA2_int : Integrable (fun x ↦ (A x) ^ 2) P :=
    (hA_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hu2_int : Integrable (fun x ↦ (u x) ^ 2) P :=
    (hu_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hv2_int : Integrable (fun x ↦ (v x) ^ 2) P :=
    (hv_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hu4_int : Integrable (fun x ↦ (u x) ^ 4) P :=
    (hu_L4.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  have hv4_int : Integrable (fun x ↦ (v x) ^ 4) P :=
    (hv_L4.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  have hu2A2_int : Integrable (fun x ↦ (u x) ^ 2 * (A x) ^ 2) P :=
    ((memLp_two_norm_sq_of_memLp_four hu_L4).integrable_mul
      (memLp_two_norm_sq_of_memLp_four hA_L4)).congr (.of_forall fun x ↦ by simp)
  have hind_Av2 : IndepFun (fun x ↦ (A x) ^ 2) (fun x ↦ (v x) ^ 2) P :=
    huv_ind.comp (hAf_meas.pow_const 2) (measurable_id.pow_const 2)
  have hind_uv2 : IndepFun (fun x ↦ (u x) ^ 2) (fun x ↦ (v x) ^ 2) P :=
    huv_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hAv2_int : Integrable (fun x ↦ (A x) ^ 2 * (v x) ^ 2) P :=
    hind_Av2.integrable_mul hA2_int hv2_int
  have huv2_int : Integrable (fun x ↦ (u x) ^ 2 * (v x) ^ 2) P :=
    hind_uv2.integrable_mul hu2_int hv2_int
  have huv2_eq : ∫ x, (u x) ^ 2 * (v x) ^ 2 ∂P = 1 := by
    rw [hind_uv2.integral_fun_mul_eq_mul_integral hu2_int.aestronglyMeasurable
      hv2_int.aestronglyMeasurable, hu2, hv2]; field_simp [show 1 + α ≠ 0 by linarith]
  have hu2A2_le : ∫ x, (u x) ^ 2 * (A x) ^ 2 ∂P ≤ 2 * (24 + M₀ ^ 4) := by
    have hdom : Integrable (fun x ↦ 2 * (2 * (u x) ^ 4 + M₀ ^ 4)) P :=
      ((hu4_int.const_mul 2).add (integrable_const (M₀ ^ 4))).const_mul 2
    refine (integral_mono_ae hu2A2_int hdom (.of_forall fun x ↦ ?_)).trans ?_
    · dsimp only
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hA_bdd x) 2; rw [sq_abs] at h1
      have hA2 : (A x) ^ 2 ≤ 2 * ((u x) ^ 2 + M₀ ^ 2) := by
        nlinarith only [h1, sq_abs (u x), sq_nonneg (|u x| - M₀)]
      nlinarith only [mul_le_mul_of_nonneg_left hA2 (sq_nonneg (u x)),
        sq_nonneg ((u x) ^ 2 - M₀ ^ 2)]
    · rw [integral_const_mul,
        integral_add (f := fun x ↦ 2 * (u x) ^ 4) (hu4_int.const_mul 2) (integrable_const _),
        integral_const_mul, hu4, integral_const, probReal_univ, one_smul]
      nlinarith only [hα0, hα_le]
  have hA2_bd : ∫ x, (A x) ^ 2 ∂P ≤ M1 := by
    have hdom : Integrable (fun x ↦ 2 * ((u x) ^ 2 + M₀ ^ 2)) P :=
      (hu2_int.add (integrable_const (M₀ ^ 2))).const_mul 2
    refine (integral_mono_ae hA2_int hdom (.of_forall fun x ↦ ?_)).trans ?_
    · dsimp only
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hA_bdd x) 2; rw [sq_abs] at h1
      nlinarith only [h1, sq_abs (u x), sq_nonneg (|u x| - M₀)]
    · rw [integral_const_mul, integral_add (f := fun x ↦ (u x) ^ 2) hu2_int (integrable_const _),
        hu2, integral_const, probReal_univ, one_smul]; dsimp only [M1]; nlinarith only [hα_le]
  have hAv2_rough : ∫ x, (A x) ^ 2 * (v x) ^ 2 ∂P ≤ M1 := by
    rw [hind_Av2.integral_fun_mul_eq_mul_integral hA2_int.aestronglyMeasurable
      hv2_int.aestronglyMeasurable, hv2]
    exact (mul_le_of_le_one_right (integral_nonneg fun _ ↦ sq_nonneg _)
      (div_le_one_of_le₀ (by linarith) (by linarith))).trans hA2_bd
  have h1_term : ∫ x, (A x) ^ 2 * (v x) ^ 2 ∂P ≤ Φ α + α * (1 + α) := by
    rw [hind_Av2.integral_fun_mul_eq_mul_integral hA2_int.aestronglyMeasurable
      hv2_int.aestronglyMeasurable, hv2, mul_comm, ← integral_const_mul]
    have hΦ_eq : Φ α = ∫ x, (u x - g₀ (u x)) ^ 2 ∂P := by
      have hf_eq (y : Euc 1) : f_sq y = (y 0 - g₀ (y 0)) ^ 2 := by
        dsimp only [f_sq, g]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply,
          show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 from by
            simp [EuclideanSpace.single],
          smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
      simp_rw [Φ, hf_eq]
      exact (hU_law.integral_comp
        ((hproj_meas.sub (hg₀_cont.measurable.comp hproj_meas)).pow_const 2
          |>.aestronglyMeasurable)).symm
    have hsub_int : Integrable (fun x ↦ (u x - g₀ (u x)) ^ 2) P :=
      ((hu_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).sub
        (MemLp.of_bound (hg₀_cont.measurable.comp hu_meas).aestronglyMeasurable M₀
          (.of_forall fun x ↦ hg₀_bdd (u x)))).integrable_sq
    rw [hΦ_eq, show α * (1 + α) = ∫ x, α * (u x) ^ 2 ∂P by rw [integral_const_mul, hu2],
      ← integral_add hsub_int (hu2_int.const_mul α)]
    refine integral_mono_ae (hA2_int.const_mul _) (hsub_int.add (hu2_int.const_mul α))
      (.of_forall fun x ↦ ?_)
    dsimp only [A, Af]
    have hpos : 0 < 1 + α := by linarith only [hα0]
    let X := u x - g₀ (u x)
    have hrew : (1 / (1 + α)) * ((1 / (1 + α)) * u x - g₀ (u x)) ^ 2 =
        ((1 + α) * X - α * u x) ^ 2 / (1 + α) ^ 3 := by
      dsimp only [X]; field_simp [hpos.ne']; ring
    rw [hrew, div_le_iff₀ (pow_pos hpos 3)]
    have hident : (X ^ 2 + α * (u x) ^ 2) * (1 + α) ^ 3 - ((1 + α) * X - α * u x) ^ 2 =
        α * ((1 + α) * X + u x) ^ 2 + α * (2 * α + 3 * α ^ 2 + α ^ 3) * (u x) ^ 2 := by ring
    have hnn : 0 ≤ α * ((1 + α) * X + u x) ^ 2 + α * (2 * α + 3 * α ^ 2 + α ^ 3) * (u x) ^ 2 :=
      by positivity
    linarith only [hident, hnn]
  have hAv_L2 : MemLp (fun x ↦ A x * v x) 2 P :=
    (memLp_two_iff_integrable_sq (hA_meas.mul hv_meas).aestronglyMeasurable).mpr
      (hAv2_int.congr (.of_forall fun x ↦ by simp [mul_pow]))
  have hr_m : Measurable r :=
    (((hu_meas.mul hA_meas).div_const _).sub (hv_meas.pow_const 2)).sub
      (((hu_meas.const_mul _).mul hv_meas))
  have hr2_int : Integrable (fun x ↦ (r x) ^ 2) P := by
    have hdom : Integrable (fun x ↦ 3 * ((u x) ^ 2 * (A x) ^ 2 + (v x) ^ 4 +
        (u x) ^ 2 * (v x) ^ 2)) P :=
      ((hu2A2_int.add hv4_int).add huv2_int).const_mul 3
    refine hdom.mono' (hr_m.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpos1 : 1 ≤ 1 + α := by linarith only [hα0]
    have h3sq (a b c : ℝ) : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith only [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
    have ha2 : (u x * A x / (1 + α)) ^ 2 ≤ (u x) ^ 2 * (A x) ^ 2 := by
      rw [div_pow, mul_pow]; exact div_le_self (by positivity) (one_le_pow₀ hpos1)
    have hc2 : ((Real.sqrt α / (1 + α)) * u x * v x) ^ 2 ≤ (u x) ^ 2 * (v x) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hα0.le, mul_assoc]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]; nlinarith only [hα0, sq_nonneg α]
    dsimp only [r]
    nlinarith only [h3sq (u x * A x / (1 + α)) ((v x) ^ 2)
      ((Real.sqrt α / (1 + α)) * u x * v x), ha2, hc2]
  have hr_L2 : MemLp r 2 P := (memLp_two_iff_integrable_sq hr_m.aestronglyMeasurable).mpr hr2_int
  have hr2_le : ∫ x, (r x) ^ 2 ∂P ≤ R0 := by
    have hdom : Integrable (fun x ↦ 3 * ((u x) ^ 2 * (A x) ^ 2 + (v x) ^ 4 +
        (u x) ^ 2 * (v x) ^ 2)) P :=
      ((hu2A2_int.add hv4_int).add huv2_int).const_mul 3
    refine (integral_mono_ae hr2_int hdom (.of_forall fun x ↦ ?_)).trans ?_
    · dsimp only [r]
      have hpos1 : 1 ≤ 1 + α := by linarith only [hα0]
      have h3sq (a b c : ℝ) : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith only [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
      have ha2 : (u x * A x / (1 + α)) ^ 2 ≤ (u x) ^ 2 * (A x) ^ 2 := by
        rw [div_pow, mul_pow]; exact div_le_self (by positivity) (one_le_pow₀ hpos1)
      have hc2 : ((Real.sqrt α / (1 + α)) * u x * v x) ^ 2 ≤ (u x) ^ 2 * (v x) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hα0.le, mul_assoc]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one (by positivity)]; nlinarith only [hα0, sq_nonneg α]
      nlinarith only [h3sq (u x * A x / (1 + α)) ((v x) ^ 2)
        ((Real.sqrt α / (1 + α)) * u x * v x), ha2, hc2]
    · have h12 : Integrable (fun x ↦ (u x) ^ 2 * (A x) ^ 2 + (v x) ^ 4) P :=
        hu2A2_int.add hv4_int
      have h123 : ∫ x, ((u x) ^ 2 * (A x) ^ 2 + (v x) ^ 4) + (u x) ^ 2 * (v x) ^ 2 ∂P =
          (∫ x, (u x) ^ 2 * (A x) ^ 2 ∂P) + (∫ x, (v x) ^ 4 ∂P) +
            ∫ x, (u x) ^ 2 * (v x) ^ 2 ∂P := by
        rw [integral_add h12 huv2_int, integral_add hu2A2_int hv4_int]
      rw [integral_const_mul, h123, huv2_eq]; dsimp only [R0]; linarith only [hu2A2_le, hv4]
  have hcross_le : 2 * Real.sqrt α * |∫ x, (A x * v x) * r x ∂P| ≤
      2 * Real.sqrt α * (Real.sqrt M1 * Real.sqrt R0) := by
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hAv_L2) (by simpa using hr_L2)
    have hn1 : ∫ x, ‖A x * v x‖ ^ (2 : ℝ) ∂P = ∫ x, (A x) ^ 2 * (v x) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun x ↦ by
        change ‖A x * v x‖ ^ (2 : ℝ) = (A x) ^ 2 * (v x) ^ 2
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]; ring)
    have hn2 : ∫ x, ‖r x‖ ^ (2 : ℝ) ∂P = ∫ x, (r x) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun x ↦ by
        change ‖r x‖ ^ (2 : ℝ) = (r x) ^ 2; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    rw [hn1, hn2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhold
    have hcs : |∫ x, (A x * v x) * r x ∂P| ≤ Real.sqrt M1 * Real.sqrt R0 := by
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae
        (hAv_L2.integrable_mul hr_L2).abs (hAv_L2.norm.integrable_mul hr_L2.norm)
        (.of_forall fun x ↦ by simp [abs_mul])).trans (hhold.trans ?_))
      exact mul_le_mul (Real.sqrt_le_sqrt hAv2_rough) (Real.sqrt_le_sqrt hr2_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hG_int : Integrable (fun x ↦ (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2) P := by
    have h2 : (fun x ↦ (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2) =
        fun x ↦ (A x * v x + Real.sqrt α * r x) ^ 2 := by ext x; rw [hprod_pt]
    exact (hAv_L2.add (hr_L2.const_mul (Real.sqrt α))).integrable_sq.congr
      (.of_forall fun x ↦ by simp [← hprod_pt])
  have hG_eq : ∫ x, (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2 ∂P =
      (∫ x, (A x) ^ 2 * (v x) ^ 2 ∂P) + 2 * Real.sqrt α * (∫ x, (A x * v x) * r x ∂P) +
        α * (∫ x, (r x) ^ 2 ∂P) := by
    have hpt (x : CanonicalSpace 1 1) : (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2 =
        (A x) ^ 2 * (v x) ^ 2 + (2 * Real.sqrt α) * ((A x * v x) * r x) + α * (r x) ^ 2 := by
      rw [hprod_pt]; ring_nf; rw [Real.sq_sqrt hα0.le]; ring
    simp_rw [hpt]
    have hmul_int : Integrable (fun x ↦ (2 * Real.sqrt α) * ((A x * v x) * r x)) P :=
      ((hAv_L2.integrable_mul hr_L2).const_mul (2 * Real.sqrt α)).congr (.of_forall fun _ ↦ rfl)
    have h12 : Integrable (fun x ↦ (A x) ^ 2 * (v x) ^ 2 +
        (2 * Real.sqrt α) * ((A x * v x) * r x)) P := hAv2_int.add hmul_int
    rw [integral_add h12 (hr2_int.const_mul α), integral_add hAv2_int hmul_int,
      integral_const_mul (2 * Real.sqrt α), integral_const_mul α]
  have hsq_α_le : α ≤ Real.sqrt α := by
    have hsq_1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : α ≤ 1)
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
      _ ≤ 1 * Real.sqrt α := mul_le_mul_of_nonneg_right hsq_1 (Real.sqrt_nonneg _)
      _ = Real.sqrt α := one_mul _
  have hG_le : ∫ x, (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2 ∂P ≤
      Φ 0 + Real.sqrt α * (L + 2 + R0 + 2 * Real.sqrt M1 * Real.sqrt R0) := by
    have hΦ_bd := hΦ_lip ⟨hα0.le, hα_le⟩
    have hα2 : α * (1 + α) ≤ 2 * α := by nlinarith only [hα0, hα_le]
    have hneg := le_abs_self (∫ x, (A x * v x) * r x ∂P)
    have hm1 := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2 * Real.sqrt α)
    have h1 := mul_le_mul_of_nonneg_left hr2_le hα0.le
    nlinarith only [hG_eq, h1_term, hΦ_bd, hα2, hcross_le, hm1, h1, hsq_α_le, hL_nn, hα0,
      show 0 ≤ R0 from by dsimp [R0]; positivity]
  rw [hQ_to_P]
  calc
    (4 / α) * ∫ x, (ω 0 x 0 * (Y x 0 - g₀ (u x))) ^ 2 ∂P
      ≤ (4 / α) * (Φ 0 + Real.sqrt α * (L + 2 + R0 + 2 * Real.sqrt M1 * Real.sqrt R0)) :=
        mul_le_mul_of_nonneg_left hG_le (by positivity)
    _ = (4 / α) * Φ0 + C₁ / Real.sqrt α := by
        have hΦ0 : Φ 0 = Φ0 := by simp [Φ, Φ0, f_sq]
        rw [hΦ0]; dsimp only [C₁]
        field_simp [hα0.ne', (Real.sqrt_pos.mpr hα0).ne']
        rw [mul_add, ← mul_assoc (Real.sqrt α) (Real.sqrt α), Real.mul_self_sqrt hα0.le]; ring

private lemma measurePreserving_eval_zero_euc1 :
    MeasurePreserving (fun y : Euc 1 ↦ y 0) (normalMeansLaw 0 1) (gaussianReal 0 1) := by
  rw [normalMeansLaw_def]
  simpa using ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : Euc 1)) (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ))) (i := (0 : Fin 1))

/-- Upper bound on `E[(cbSteinTerm σ α g Y)²]` in terms of `RVar(CB_α(g))` for bounded continuous
`g` on `Euc 1`. -/
theorem stein_sq_le_of_bounded_continuous {g₀ : ℝ → ℝ} (hg₀_cont : Continuous g₀)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_bdd : ∀ t, |g₀ t| ≤ M₀) :
    let g : Euc 1 → Euc 1 := fun y ↦ g₀ (y 0) • EuclideanSpace.single 0 1
    let P := canonicalMeasure (0 : Euc 1) 1 1
    let γ := gaussianReal 0 1
    ∃ C > 0, ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∫ y, ((2 / Real.sqrt α) * ∫ z, z * g₀ (y + Real.sqrt α * z) ∂γ) ^ 2 ∂γ) ≤
        C / Real.sqrt α -
          (reducibleVariance P canonicalY (cbEstimator 1 α canonicalY canonicalNoise g) -
            (4 / α) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw 0 1) := by
  intro g P γ
  have hproj_meas : Measurable (fun y : Euc 1 ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hg_meas : Measurable g := (hg₀_cont.measurable.comp hproj_meas).smul_const _
  have hg4_all (β : ℝ) : MemLp g 4 (elevatedNormalLaw 0 1 β) :=
    MemLp.of_bound hg_meas.aestronglyMeasurable M₀ (.of_forall fun y ↦ by
      dsimp only [g]; rw [norm_smul, Real.norm_eq_abs]; simpa using hg₀_bdd (y 0))
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_uniform_fourthMoment_bound (θ := (0 : Euc 1)) (σ := 1)
    (β := 1) zero_lt_one (hg4_all 1)
  obtain ⟨C₁, hC₁_nn, h2nd⟩ := stein_second_moment_le hg₀_cont hM₀_nn hg₀_bdd
  let Φ0 := ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw (0 : Euc 1) 1
  let C₂ := 4 * Φ0 + C₁
  have hΦ0_nn : 0 ≤ Φ0 := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨1 + Mb + C₁ + 2 * Real.sqrt Mb * Real.sqrt C₂, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1; have hα_le : α ≤ 1 / 2 := hα.2.le
  let μ0 := normalMeansLaw (0 : Euc 1) 1; let Q := μ0.prod μ0
  let S := ∫ y, ((2 / Real.sqrt α) * ∫ z, z * g₀ (y + Real.sqrt α * z) ∂γ) ^ 2 ∂γ
  have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  let b : Euc 1 × Euc 1 → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
  let a : Euc 1 × Euc 1 → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, p.1 - g (p.1 + Real.sqrt α • p.2)⟫
  have hsh_meas : Measurable (fun p : Euc 1 × Euc 1 ↦ p.1 - g (p.1 + Real.sqrt α • p.2)) :=
    measurable_fst.sub
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  have hb_meas : Measurable b := hsh_meas.norm.pow_const 2
  have ha_meas : Measurable a := (measurable_inner_euc measurable_snd hsh_meas).const_mul _
  have hd4 : MemLp (fun p : Euc 1 × Euc 1 ↦ p.1 - g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    ((MeasureTheory.measurePreserving_fst (μ := μ0) (ν := μ0)).hasLaw.memLp
      (IsGaussian.memLp_id _ (4 : ℕ) (by simp))).sub
      ((hasLaw_prod_bootstrap_local 0 1 hα0.le).memLp_fun_comp (hg4_all α))
  have hb_L2 : MemLp b 2 Q := memLp_two_norm_sq_of_memLp_four hd4
  have ha_L2 : MemLp a 2 Q := (memLp_inner_snd_of_memLp_four hd4).const_mul (2 / Real.sqrt α)
  have hvb := integrable_and_integral_var_snd_le hb_meas hb_L2
  have hva := integrable_and_integral_var_snd_le ha_meas ha_L2
  have hcov := integrable_and_abs_integral_cov_snd_le hb_meas ha_meas hb_L2 ha_L2
  have ha_coord (p : Euc 1 × Euc 1) :
      a p = (2 / Real.sqrt α) * (p.2 0 * (p.1 0 - g₀ (p.1 0 + Real.sqrt α * p.2 0))) := by
    dsimp only [a, g]
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]; ring
  have ha2_Q : ∫ p, (a p) ^ 2 ∂Q ≤ (4 / α) * Φ0 + C₁ / Real.sqrt α := by
    have hpt (p : Euc 1 × Euc 1) :
        (a p) ^ 2 = (4 / α) * (p.2 0 * (p.1 0 - g₀ (p.1 0 + Real.sqrt α * p.2 0))) ^ 2 := by
      rw [ha_coord p, mul_pow, div_pow, Real.sq_sqrt hα0.le]; ring
    simp_rw [hpt]; rw [integral_const_mul]; exact h2nd α hα
  have hmean_a (y : Euc 1) :
      (∫ z : Euc 1, a (y, z) ∂μ0) ^ 2 =
        ((2 / Real.sqrt α) * ∫ t, t * g₀ (y 0 + Real.sqrt α * t) ∂γ) ^ 2 := by
    have hcomp := measurePreserving_eval_zero_euc1.hasLaw.integral_comp
      (f := fun t : ℝ ↦ (2 / Real.sqrt α) * (t * (y 0 - g₀ (y 0 + Real.sqrt α * t))))
      ((continuous_id.mul (continuous_const.sub (hg₀_cont.comp
        (continuous_const.add (continuous_const.mul continuous_id))))).const_mul _
        |>.measurable.aestronglyMeasurable)
    have hlhs : ∫ z : Euc 1, a (y, z) ∂μ0 =
        ∫ z : Euc 1, (2 / Real.sqrt α) * (z 0 * (y 0 - g₀ (y 0 + Real.sqrt α * z 0))) ∂μ0 :=
      integral_congr_ae (.of_forall fun z ↦ ha_coord (y, z))
    rw [hlhs, show (fun z : Euc 1 ↦ (2 / Real.sqrt α) *
        (z 0 * (y 0 - g₀ (y 0 + Real.sqrt α * z 0)))) =
        (fun t : ℝ ↦ (2 / Real.sqrt α) * (t * (y 0 - g₀ (y 0 + Real.sqrt α * t)))) ∘
          (fun z : Euc 1 ↦ z 0) from rfl, hcomp, integral_const_mul]
    have ht1 : Integrable (fun t : ℝ ↦ y 0 * t) γ :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |y 0| |>.mono'
        (continuous_const.mul continuous_id).measurable.aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_mul])
    have ht2 : Integrable (fun t : ℝ ↦ t * g₀ (y 0 + Real.sqrt α * t)) γ :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₀ |>.mono'
        (continuous_id.mul (hg₀_cont.comp (continuous_const.add
          (continuous_const.mul continuous_id)))).measurable.aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hg₀_bdd _) (abs_nonneg t))
    rw [show (fun t : ℝ ↦ t * (y 0 - g₀ (y 0 + Real.sqrt α * t))) =
        fun t ↦ y 0 * t - t * g₀ (y 0 + Real.sqrt α * t) by ext t; ring,
      integral_sub ht1 ht2, integral_const_mul, ProbabilityTheory.integral_id_gaussianReal,
      mul_zero, zero_sub, mul_neg, neg_sq]
  have hS_eq : ∫ y : Euc 1, (∫ z : Euc 1, a (y, z) ∂μ0) ^ 2 ∂μ0 = S := by
    simp_rw [hmean_a]
    have hsm : StronglyMeasurable (fun t_y : ℝ ↦ ∫ t, t * g₀ (t_y + Real.sqrt α * t) ∂γ) :=
      (continuous_snd.mul (hg₀_cont.comp (continuous_fst.add
        (continuous_const.mul continuous_snd)))).measurable.stronglyMeasurable.integral_prod_right'
    have hcomp := measurePreserving_eval_zero_euc1.hasLaw.integral_comp
      (f := fun t_y : ℝ ↦ ((2 / Real.sqrt α) * ∫ t, t * g₀ (t_y + Real.sqrt α * t) ∂γ) ^ 2)
      ((hsm.const_mul (2 / Real.sqrt α)).pow 2).aestronglyMeasurable
    exact hcomp
  have hva_split : ∫ y, Var[fun z : Euc 1 ↦ a (y, z); μ0] ∂μ0 = (∫ p, (a p) ^ 2 ∂Q) - S := by
    let g2 : Euc 1 → ℝ := fun y ↦ ∫ z, (a (y, z)) ^ 2 ∂μ0
    let gm : Euc 1 → ℝ := fun y ↦ ∫ z, a (y, z) ∂μ0
    have hg2_int : Integrable g2 μ0 := ha_L2.integrable_sq.integral_prod_left
    have hae : (fun y ↦ Var[fun z : Euc 1 ↦ a (y, z); μ0]) =ᵐ[μ0] fun y ↦ g2 y - (gm y) ^ 2 := by
      filter_upwards [ha_L2.integrable_sq.prod_right_ae] with y hy2
      exact variance_eq_sub ((memLp_two_iff_integrable_sq
        (ha_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy2)
    have hgm2_int : Integrable (fun y ↦ (gm y) ^ 2) μ0 := by
      refine hg2_int.mono'
        (ha_meas.stronglyMeasurable.integral_prod_right'.pow 2).aestronglyMeasurable ?_
      filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [variance_nonneg (fun z ↦ a (y, z)) μ0]
    rw [integral_congr_ae hae, integral_sub hg2_int hgm2_int,
      (integral_prod (fun p : Euc 1 × Euc 1 ↦ (a p) ^ 2) ha_L2.integrable_sq).symm, hS_eq]
  have hR_eq : reducibleVariance P canonicalY (cbEstimator 1 α canonicalY canonicalNoise g) =
      (∫ y, Var[fun z : Euc 1 ↦ b (y, z); μ0] ∂μ0) -
        2 * (∫ y, cov[fun z : Euc 1 ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μ0) +
        ((∫ p, (a p) ^ 2 ∂Q) - S) := by
    have hrep := reducibleVariance_cbEstimator_eq_inv_mul (P := P) (θ := 0) (σ := 1)
      (Y := canonicalY) (ω := canonicalNoise) zero_lt_one hα0 measurable_fst
      (fun b ↦ (measurable_pi_apply b).comp measurable_snd)
      (hasLaw_canonicalY 0 1 1) (hasLaw_canonicalNoise 0 1)
      (indepFun_canonicalY_canonicalNoise_pi 0 1 1) (iIndepFun_canonicalNoise 0 1 1)
      hg_meas (hg4_all α)
    rw [hrep, Nat.cast_one, inv_one, one_mul, ← hva_split]
    have hae : (fun y ↦ Var[fun z : Euc 1 ↦ b (y, z) - a (y, z); μ0]) =ᵐ[μ0] fun y ↦
        (Var[fun z : Euc 1 ↦ b (y, z); μ0] -
          2 * cov[fun z : Euc 1 ↦ b (y, z), fun z ↦ a (y, z); μ0]) +
          Var[fun z : Euc 1 ↦ a (y, z); μ0] := by
      filter_upwards [hb_L2.integrable_sq.prod_right_ae, ha_L2.integrable_sq.prod_right_ae]
        with y h1 h2
      exact variance_sub
        ((memLp_two_iff_integrable_sq
          (hb_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
        ((memLp_two_iff_integrable_sq
          (ha_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
    rw [integral_congr_ae hae,
      integral_add (f := fun y ↦ Var[fun z : Euc 1 ↦ b (y, z); μ0] -
        2 * cov[fun z : Euc 1 ↦ b (y, z), fun z ↦ a (y, z); μ0])
        (hvb.1.sub (hcov.1.const_mul 2)) hva.1,
      integral_sub hvb.1 (hcov.1.const_mul 2), integral_const_mul]
  have hvb_le : ∫ y, Var[fun z : Euc 1 ↦ b (y, z); μ0] ∂μ0 ≤ Mb :=
    hvb.2.trans (by simpa only [b, ← pow_mul] using hMb α ⟨hα0.le, hα_le⟩)
  have hsq_le1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : α ≤ 1)
  have hva_le : ∫ y, Var[fun z : Euc 1 ↦ a (y, z); μ0] ∂μ0 ≤ C₂ / α := by
    rw [hva_split]
    have h1 : (4 / α) * Φ0 + C₁ / Real.sqrt α ≤ C₂ / α := by
      rw [show C₂ / α = (4 / α) * Φ0 + C₁ / α by dsimp only [C₂]; ring]
      refine add_le_add_right ?_ ((4 / α) * Φ0)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hα0) hα0]
      calc C₁ * α = C₁ * (Real.sqrt α * Real.sqrt α) := by rw [Real.mul_self_sqrt hα0.le]
        _ ≤ C₁ * (1 * Real.sqrt α) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_le1 (Real.sqrt_nonneg _)) hC₁_nn
        _ = C₁ * Real.sqrt α := by ring
    linarith [ha2_Q, hS_nn]
  have hcov_bd : 2 * |∫ y, cov[fun z : Euc 1 ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μ0| ≤
      (2 * Real.sqrt Mb * Real.sqrt C₂) / Real.sqrt α := by
    refine (mul_le_mul_of_nonneg_left hcov.2 zero_le_two).trans ?_
    have hsq_a : Real.sqrt (∫ y, Var[fun z : Euc 1 ↦ a (y, z); μ0] ∂μ0) ≤
        Real.sqrt C₂ / Real.sqrt α :=
      (Real.sqrt_le_sqrt hva_le).trans_eq (Real.sqrt_div (by positivity) α)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hvb_le) hsq_a
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_two).trans_eq ?_
    ring
  have hconst_div : Mb + C₁ / Real.sqrt α ≤ (1 + Mb + C₁) / Real.sqrt α := by
    have : Mb ≤ Mb / Real.sqrt α := (le_div_iff₀ (Real.sqrt_pos.mpr hα0)).mpr
      (mul_le_of_le_one_right hMb_nn hsq_le1)
    rw [add_div, add_div]; linarith [show 0 ≤ 1 / Real.sqrt α by positivity]
  change S ≤ _
  rw [hR_eq]
  have hc_neg := neg_le_abs (∫ y, cov[fun z : Euc 1 ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μ0)
  rw [add_div]
  change _ ≤ _ - (_ - (4 / α) * Φ0)
  linarith [ha2_Q, hvb_le, hcov_bd, hconst_div]


end Papers.arxiv_2111_09447
