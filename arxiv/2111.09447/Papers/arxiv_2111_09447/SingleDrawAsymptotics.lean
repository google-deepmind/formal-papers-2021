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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_09447.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.Bias
import Papers.arxiv_2111_09447.RiskDecomposition
import Papers.arxiv_2111_09447.Smoothness

/-!
# Single-Draw Remainder Bounds and Asymptotic Machinery for Reducible Variance

Uniform `L⁴` shift moment bounds, conditional variance/covariance Cauchy–Schwarz estimates, and
generic `o(1 / (B α))` / `O(1 / (B √α))` asymptotic remainder bounds for reducible variance,
formalized under standard Lean axioms.

## Main declarations

- `integrable_and_integral_var_snd_le`, `integrable_and_abs_integral_cov_snd_le`,
  `rvar_singleDraw_bound`, `exists_uniform_fourthMoment_bound`, `singleDraw_rvar_asymptotics`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Appendix E.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp Set Asymptotics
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


/-- Integrability and second-moment upper bound for conditional `normalMeansLaw 0 σ` variance. -/
theorem integrable_and_integral_var_snd_le {n : ℕ} {θ : Euc n} {σ : ℝ}
    {f : Euc n × Euc n → ℝ} (hf_meas : Measurable f)
    (hf : MemLp f 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    Integrable (fun y ↦ Var[fun z : Euc n ↦ f (y, z); normalMeansLaw 0 σ])
        (normalMeansLaw θ σ) ∧
      (∫ y, Var[fun z : Euc n ↦ f (y, z); normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) ≤
        ∫ p, (f p) ^ 2 ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) := by
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  let g2 : Euc n → ℝ := fun y ↦ ∫ z, (f (y, z)) ^ 2 ∂μ0
  let gm : Euc n → ℝ := fun y ↦ ∫ z, f (y, z) ∂μ0
  have hgm_sm : StronglyMeasurable gm := hf_meas.stronglyMeasurable.integral_prod_right'
  have hg2_int : Integrable g2 μY := hf.integrable_sq.integral_prod_left
  have hae : (fun y ↦ Var[fun z : Euc n ↦ f (y, z); μ0]) =ᵐ[μY] fun y ↦ g2 y - (gm y) ^ 2 := by
    filter_upwards [hf.integrable_sq.prod_right_ae] with y hy2
    exact variance_eq_sub ((memLp_two_iff_integrable_sq
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy2)
  have hgm2_int : Integrable (fun y ↦ (gm y) ^ 2) μY := by
    refine hg2_int.mono' (hgm_sm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [variance_nonneg (fun z ↦ f (y, z)) μ0]
  refine ⟨(hg2_int.sub hgm2_int).congr hae.symm, ?_⟩
  calc
    ∫ y, Var[fun z : Euc n ↦ f (y, z); μ0] ∂μY = ∫ y, (g2 y - (gm y) ^ 2) ∂μY :=
        integral_congr_ae hae
    _ ≤ ∫ y, g2 y ∂μY := integral_mono_ae (hg2_int.sub hgm2_int) hg2_int
        (.of_forall fun y ↦ by linarith [sq_nonneg (gm y)])
    _ = ∫ p, (f p) ^ 2 ∂(μY.prod μ0) :=
        (integral_prod (fun p : Euc n × Euc n ↦ (f p) ^ 2) hf.integrable_sq).symm

/-- Integrability and Cauchy–Schwarz bound for conditional `normalMeansLaw 0 σ` covariance. -/
theorem integrable_and_abs_integral_cov_snd_le {n : ℕ} {θ : Euc n} {σ : ℝ}
    {f₁ f₂ : Euc n × Euc n → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁ : MemLp f₁ 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)))
    (hf₂ : MemLp f₂ 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    Integrable (fun y ↦ cov[fun z : Euc n ↦ f₁ (y, z), fun z ↦ f₂ (y, z); normalMeansLaw 0 σ])
        (normalMeansLaw θ σ) ∧
      |∫ y, cov[fun z : Euc n ↦ f₁ (y, z), fun z ↦ f₂ (y, z); normalMeansLaw 0 σ]
          ∂normalMeansLaw θ σ| ≤
        Real.sqrt (∫ y, Var[fun z : Euc n ↦ f₁ (y, z); normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) *
          Real.sqrt
            (∫ y, Var[fun z : Euc n ↦ f₂ (y, z); normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) := by
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  have hv1 := (integrable_and_integral_var_snd_le hf₁_meas hf₁).1
  have hv2 := (integrable_and_integral_var_snd_le hf₂_meas hf₂).1
  have hsv1 : MemLp (fun y ↦ Real.sqrt (Var[fun z : Euc n ↦ f₁ (y, z); μ0])) 2 μY :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv1.aestronglyMeasurable)).mpr
      (hv1.congr (.of_forall fun _ ↦ (Real.sq_sqrt (variance_nonneg _ _)).symm))
  have hsv2 : MemLp (fun y ↦ Real.sqrt (Var[fun z : Euc n ↦ f₂ (y, z); μ0])) 2 μY :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv2.aestronglyMeasurable)).mpr
      (hv2.congr (.of_forall fun _ ↦ (Real.sq_sqrt (variance_nonneg _ _)).symm))
  let c_expl : Euc n → ℝ := fun y ↦
    (∫ z, f₁ (y, z) * f₂ (y, z) ∂μ0) - (∫ z, f₁ (y, z) ∂μ0) * (∫ z, f₂ (y, z) ∂μ0)
  have hc_sm : StronglyMeasurable c_expl :=
    ((hf₁_meas.mul hf₂_meas).stronglyMeasurable.integral_prod_right').sub
      (hf₁_meas.stronglyMeasurable.integral_prod_right'.mul
        hf₂_meas.stronglyMeasurable.integral_prod_right')
  have hc_ae : (fun y ↦ cov[fun z : Euc n ↦ f₁ (y, z), fun z ↦ f₂ (y, z); μ0]) =ᵐ[μY] c_expl := by
    filter_upwards [hf₁.integrable_sq.prod_right_ae, hf₂.integrable_sq.prod_right_ae] with y h1 h2
    exact covariance_eq_sub
      ((memLp_two_iff_integrable_sq
        (hf₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
      ((memLp_two_iff_integrable_sq
        (hf₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
  have hcs_ae : ∀ᵐ y ∂μY, |cov[fun z : Euc n ↦ f₁ (y, z), fun z ↦ f₂ (y, z); μ0]| ≤
      Real.sqrt (Var[fun z : Euc n ↦ f₁ (y, z); μ0]) *
        Real.sqrt (Var[fun z : Euc n ↦ f₂ (y, z); μ0]) := by
    filter_upwards [hf₁.integrable_sq.prod_right_ae, hf₂.integrable_sq.prod_right_ae] with y h1 h2
    exact abs_covariance_le_sqrt_variance_mul
      ((memLp_two_iff_integrable_sq
        (hf₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
      ((memLp_two_iff_integrable_sq
        (hf₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
  have hc_int : Integrable
      (fun y ↦ cov[fun z : Euc n ↦ f₁ (y, z), fun z ↦ f₂ (y, z); μ0]) μY := by
    refine (hsv1.integrable_mul hsv2).mono' (hc_sm.aestronglyMeasurable.congr hc_ae.symm) ?_
    filter_upwards [hcs_ae] with y hy; simpa only [Real.norm_eq_abs, Pi.mul_apply] using hy
  refine ⟨hc_int, ?_⟩
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hsv1) (by simpa using hsv2)
  have hnorm (f : Euc n × Euc n → ℝ) :
      ∫ y, ‖Real.sqrt (Var[fun z : Euc n ↦ f (y, z); μ0])‖ ^ (2 : ℝ) ∂μY =
        ∫ y, Var[fun z : Euc n ↦ f (y, z); μ0] ∂μY :=
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        Real.sq_sqrt (variance_nonneg _ _)])
  rw [hnorm f₁, hnorm f₂, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhold
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hc_int.abs
    (hsv1.norm.integrable_mul hsv2.norm) ?_).trans hhold)
  filter_upwards [hcs_ae] with y hy
  simpa only [Pi.mul_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hy

private lemma abs_integral_var_singleDraw_sub_le {n : ℕ} {θ : Euc n} {σ α : ℝ} (hα : 0 < α)
    {b : Euc n × Euc n → ℝ} (hb_meas : Measurable b)
    (hb : MemLp b 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)))
    {u₀ : Euc n → Euc n} (hu₀_meas : Measurable u₀) (hu₀ : MemLp u₀ 4 (normalMeansLaw θ σ))
    {δ : Euc n × Euc n → Euc n} (hδ_meas : Measurable δ)
    (hδ : MemLp δ 4 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mb := ∫ p, (b p) ^ 2 ∂Q
    let Mu := ∫ y, ‖u₀ y‖ ^ 2 ∂normalMeansLaw θ σ
    let Mz := Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ)
    let D4 := ∫ p, ‖δ p‖ ^ 4 ∂Q
    |(∫ y, Var[fun z : Euc n ↦ b (y, z) - (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫;
        normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) - (4 * σ ^ 2 / α) * Mu| ≤
      Mb + (4 / α) * Mz * Real.sqrt D4 +
        (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt D4) +
        2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt D4) := by
  intro Q Mb Mu Mz D4
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  let c : Euc n × Euc n → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, u₀ p.1⟫
  let d : Euc n × Euc n → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, δ p⟫
  let a : Euc n × Euc n → ℝ := fun p ↦ c p + d p
  have hc_meas : Measurable c :=
    (measurable_inner_euc measurable_snd (hu₀_meas.comp measurable_fst)).const_mul (2 / Real.sqrt α)
  have hd_meas : Measurable d :=
    (measurable_inner_euc measurable_snd hδ_meas).const_mul (2 / Real.sqrt α)
  have ha_meas : Measurable a := hc_meas.add hd_meas
  have hc_L2 : MemLp c 2 Q := (memLp_inner_snd_of_memLp_four
    ((MeasureTheory.measurePreserving_fst (μ := μY) (ν := μ0)).hasLaw.memLp_fun_comp
      hu₀)).const_mul (2 / Real.sqrt α)
  have hd_L2 : MemLp d 2 Q := (memLp_inner_snd_of_memLp_four hδ).const_mul (2 / Real.sqrt α)
  have ha_L2 : MemLp a 2 Q := hc_L2.add hd_L2
  have hvb := integrable_and_integral_var_snd_le hb_meas hb
  have hvc := integrable_and_integral_var_snd_le hc_meas hc_L2
  have hvd := integrable_and_integral_var_snd_le hd_meas hd_L2
  have hva := integrable_and_integral_var_snd_le ha_meas ha_L2
  have hcov_cd := integrable_and_abs_integral_cov_snd_le hc_meas hd_meas hc_L2 hd_L2
  have hcov_ba := integrable_and_abs_integral_cov_snd_le hb_meas ha_meas hb ha_L2
  have hvc_eq : ∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY = (4 * σ ^ 2 / α) * Mu := by
    have hpt (y : Euc n) : Var[fun z : Euc n ↦ c (y, z); μ0] = (4 * σ ^ 2 / α) * ‖u₀ y‖ ^ 2 := by
      dsimp only [c]
      rw [variance_const_mul, variance_inner_normalMeansLaw_zero, div_pow, Real.sq_sqrt hα.le]; ring
    simp_rw [hpt]; exact integral_const_mul _ _
  have hvd_le : ∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY ≤ (4 / α) * Mz * Real.sqrt D4 := by
    refine hvd.2.trans ?_
    have hp2_4 : MemLp (Prod.snd : Euc n × Euc n → Euc n) 4 Q :=
      MeasureTheory.measurePreserving_snd.hasLaw.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
    have hf1 := memLp_two_norm_sq_of_memLp_four hp2_4
    have hf2 := memLp_two_norm_sq_of_memLp_four hδ
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hf1) (by simpa using hf2)
    have hn1 : ∫ p, ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ) ∂Q = ∫ z : Euc n, ‖z‖ ^ 4 ∂μ0 := by
      rw [show (fun p : Euc n × Euc n ↦ ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ)) = fun p ↦ ‖p.2‖ ^ 4 by
        ext p; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← pow_mul]]
      exact MeasureTheory.measurePreserving_snd.hasLaw.integral_comp (f := fun z : Euc n ↦ ‖z‖ ^ 4)
        ((IsGaussian.memLp_id μ0 (4 : ℕ) (by simp)).integrable_norm_pow
          (p := 4) (by norm_num)).aestronglyMeasurable
    have hn2 : ∫ p, ‖‖δ p‖ ^ 2‖ ^ (2 : ℝ) ∂Q = D4 :=
      integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← pow_mul])
    rw [hn1, hn2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhold
    calc
      ∫ p, (d p) ^ 2 ∂Q ≤ ∫ p, (4 / α) * (‖‖p.2‖ ^ 2‖ * ‖‖δ p‖ ^ 2‖) ∂Q := by
          refine integral_mono_ae hd_L2.integrable_sq
            ((hf1.norm.integrable_mul hf2.norm).const_mul (4 / α)) (.of_forall fun p ↦ ?_)
          dsimp only [d]
          rw [mul_pow, div_pow, Real.sq_sqrt hα.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
            Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hα.le)
          have hcs := abs_le.mp (abs_real_inner_le_norm p.2 (δ p))
          nlinarith [norm_nonneg p.2, norm_nonneg (δ p)]
      _ = (4 / α) * ∫ p, ‖‖p.2‖ ^ 2‖ * ‖‖δ p‖ ^ 2‖ ∂Q := integral_const_mul _ _
      _ ≤ (4 / α) * (Mz * Real.sqrt D4) := mul_le_mul_of_nonneg_left hhold (by positivity)
      _ = (4 / α) * Mz * Real.sqrt D4 := by ring
  have hva_eq : ∫ y, Var[fun z : Euc n ↦ a (y, z); μ0] ∂μY =
      (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) +
        2 * (∫ y, cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0] ∂μY) +
        (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY) := by
    have hae : (fun y ↦ Var[fun z : Euc n ↦ a (y, z); μ0]) =ᵐ[μY] fun y ↦
        (Var[fun z : Euc n ↦ c (y, z); μ0] +
          2 * cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0]) +
          Var[fun z : Euc n ↦ d (y, z); μ0] := by
      filter_upwards [hc_L2.integrable_sq.prod_right_ae, hd_L2.integrable_sq.prod_right_ae]
        with y h1 h2
      exact variance_add
        ((memLp_two_iff_integrable_sq
          (hc_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
        ((memLp_two_iff_integrable_sq
          (hd_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
    rw [integral_congr_ae hae,
      integral_add (f := fun y ↦ Var[fun z : Euc n ↦ c (y, z); μ0] +
        2 * cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0])
        (hvc.1.add (hcov_cd.1.const_mul 2)) hvd.1,
      integral_add hvc.1 (hcov_cd.1.const_mul 2), integral_const_mul]
  have htot_eq : (∫ y, Var[fun z : Euc n ↦
      b (y, z) - (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫; μ0] ∂μY) =
      (∫ y, Var[fun z : Euc n ↦ b (y, z); μ0] ∂μY) -
        2 * (∫ y, cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μY) +
        (∫ y, Var[fun z : Euc n ↦ a (y, z); μ0] ∂μY) := by
    have hae : (fun y ↦ Var[fun z : Euc n ↦
        b (y, z) - (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫; μ0]) =ᵐ[μY] fun y ↦
        (Var[fun z : Euc n ↦ b (y, z); μ0] -
          2 * cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0]) +
          Var[fun z : Euc n ↦ a (y, z); μ0] := by
      filter_upwards [hb.integrable_sq.prod_right_ae, ha_L2.integrable_sq.prod_right_ae]
        with y h1 h2
      rw [show (fun z : Euc n ↦ b (y, z) - (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫) =
        (fun z ↦ b (y, z)) - (fun z ↦ a (y, z)) by ext z; simp [a, c, d, inner_add_right, mul_add]]
      exact variance_sub
        ((memLp_two_iff_integrable_sq
          (hb_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
        ((memLp_two_iff_integrable_sq
          (ha_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
    rw [integral_congr_ae hae,
      integral_add (f := fun y ↦ Var[fun z : Euc n ↦ b (y, z); μ0] -
        2 * cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0])
        (hvb.1.sub (hcov_ba.1.const_mul 2)) hva.1,
      integral_sub hvb.1 (hcov_ba.1.const_mul 2), integral_const_mul]
  have hvb_nn : 0 ≤ ∫ y, Var[fun z : Euc n ↦ b (y, z); μ0] ∂μY :=
    integral_nonneg fun _ ↦ variance_nonneg _ _
  have hvc_nn : 0 ≤ ∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY :=
    integral_nonneg fun _ ↦ variance_nonneg _ _
  have hvd_nn : 0 ≤ ∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY :=
    integral_nonneg fun _ ↦ variance_nonneg _ _
  have hva_le : ∫ y, Var[fun z : Euc n ↦ a (y, z); μ0] ∂μY ≤
      (8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt D4 := by
    have hcd : |∫ y, cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0] ∂μY| ≤
        Real.sqrt (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) *
          Real.sqrt (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY) := hcov_cd.2
    have h2ab : 2 * (Real.sqrt (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) *
        Real.sqrt (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY)) ≤
        (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) +
          (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY) := by
      have hsq := sq_nonneg (Real.sqrt (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) -
        Real.sqrt (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY))
      nlinarith [Real.sq_sqrt hvc_nn, Real.sq_sqrt hvd_nn]
    have h8 : (8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt D4 =
        2 * ((4 * σ ^ 2 / α) * Mu) + 2 * ((4 / α) * Mz * Real.sqrt D4) := by ring
    linarith [(le_abs_self _).trans hcd, hva_eq, hvc_eq, hvd_le, h8]
  have hcd_bd : 2 * |∫ y, cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0] ∂μY| ≤
      (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt D4) := by
    have h1 : Real.sqrt (∫ y, Var[fun z : Euc n ↦ c (y, z); μ0] ∂μY) =
        (2 / Real.sqrt α) * Real.sqrt (σ ^ 2 * Mu) := by
      rw [hvc_eq, show (4 * σ ^ 2 / α) * Mu = (2 / Real.sqrt α) ^ 2 * (σ ^ 2 * Mu) by
          rw [div_pow, Real.sq_sqrt hα.le]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (∫ y, Var[fun z : Euc n ↦ d (y, z); μ0] ∂μY) ≤
        (2 / Real.sqrt α) * Real.sqrt (Mz * Real.sqrt D4) :=
      (Real.sqrt_le_sqrt hvd_le).trans_eq (by
        rw [show (4 / α) * Mz * Real.sqrt D4 = (2 / Real.sqrt α) ^ 2 * (Mz * Real.sqrt D4) by
            rw [div_pow, Real.sq_sqrt hα.le]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    refine (mul_le_mul_of_nonneg_left hcov_cd.2 zero_le_two).trans ?_
    rw [h1]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity)) zero_le_two).trans_eq ?_
    field_simp [Real.sqrt_ne_zero'.mpr hα, hα.ne']; rw [Real.sq_sqrt hα.le]; ring
  have hba_bd : 2 * |∫ y, cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μY| ≤
      2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt D4) :=
    (mul_le_mul_of_nonneg_left hcov_ba.2 zero_le_two).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hvb.2) (Real.sqrt_le_sqrt hva_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_two).trans_eq (by ring))
  change |(∫ y, Var[fun z : Euc n ↦ b (y, z) - (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫; μ0] ∂μY) -
      (4 * σ ^ 2 / α) * Mu| ≤ _
  rw [htot_eq, hva_eq, hvc_eq]
  have hvb_le : ∫ y, Var[fun z : Euc n ↦ b (y, z); μ0] ∂μY ≤ Mb := hvb.2
  have hcd1 := neg_le_abs (∫ y, cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0] ∂μY)
  have hcd2 := le_abs_self (∫ y, cov[fun z : Euc n ↦ c (y, z), fun z ↦ d (y, z); μ0] ∂μY)
  have hba1 := neg_le_abs (∫ y, cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μY)
  have hba2 := le_abs_self (∫ y, cov[fun z : Euc n ↦ b (y, z), fun z ↦ a (y, z); μ0] ∂μY)
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- Single-draw remainder inequality separating the leading `4 σ² / (B α) * E‖u₀‖²` term. -/
theorem rvar_singleDraw_bound {n B : ℕ} {θ : Euc n} {σ α Mb : ℝ} (hB : 0 < B) (hα : 0 < α)
    {R : ℝ} {b : Euc n × Euc n → ℝ} {u₀ : Euc n → Euc n} {δ : Euc n × Euc n → Euc n}
    (hb_meas : Measurable b) (hb : MemLp b 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)))
    (hb_bd : ∫ p, (b p) ^ 2 ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) ≤ Mb)
    (hu₀_meas : Measurable u₀) (hu₀ : MemLp u₀ 4 (normalMeansLaw θ σ))
    (hδ_meas : Measurable δ) (hδ : MemLp δ 4 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)))
    (hR : R = (B : ℝ)⁻¹ * ∫ y, Var[fun z : Euc n ↦ b (y, z) -
      (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫; normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mu := ∫ y, ‖u₀ y‖ ^ 2 ∂normalMeansLaw θ σ
    let Mz := Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ)
    let sd := Real.sqrt (∫ p, ‖δ p‖ ^ 4 ∂Q)
    |R - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ (B : ℝ)⁻¹ *
      (Mb + (4 / α) * Mz * sd + (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd) +
        2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd)) := by
  intro Q Mu Mz sd
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hbd := abs_integral_var_singleDraw_sub_le hα hb_meas hb hu₀_meas hu₀ hδ_meas hδ
  have hrew : R - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu =
      (B : ℝ)⁻¹ * ((∫ y, Var[fun z : Euc n ↦ b (y, z) -
        (2 / Real.sqrt α) * ⟪z, u₀ y + δ (y, z)⟫; normalMeansLaw 0 σ] ∂normalMeansLaw θ σ) -
        (4 * σ ^ 2 / α) * Mu) := by
    rw [hR, mul_sub]; congr 1
    simp only [div_eq_inv_mul, mul_inv]; ring
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
  refine mul_le_mul_of_nonneg_left (hbd.trans ?_) (inv_nonneg.mpr hB_pos.le)
  have hmul_le := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_bd) zero_le_two)
    (Real.sqrt_nonneg ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd))
  dsimp only [sd] at hmul_le ⊢; linarith

private lemma asymptotics_of_singleDraw_bound {B : ℕ} {σ δ₀ Mb Mu Mz : ℝ} (hB : 0 < B)
    (hδ₀ : 0 < δ₀) (hMb_nn : 0 ≤ Mb) (hMz_nn : 0 ≤ Mz) {R D4 : ℝ → ℝ}
    (hD4_nn : ∀ α ∈ Set.Ioo 0 δ₀, 0 ≤ D4 α)
    (hbound : ∀ α ∈ Set.Ioo 0 δ₀,
      |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ (B : ℝ)⁻¹ *
        (Mb + (4 / α) * Mz * Real.sqrt (D4 α) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt (D4 α)) +
          2 * Real.sqrt Mb *
            Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt (D4 α)))) :
    (Tendsto D4 (𝓝[>] 0) (𝓝 0) →
      (fun α ↦ R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    ((D4 =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      ∃ C > 0, ∃ δ₁ > 0,
        (∀ α ∈ Set.Ioo 0 δ₁,
          |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ C / ((B : ℝ) * Real.sqrt α)) ∧
        ((fun α ↦ R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =O[𝓝[>] 0]
          (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)))) := by
  let sd : ℝ → ℝ := fun α ↦ Real.sqrt (D4 α)
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  constructor
  · intro htend
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hId : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hSq0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using hId.sqrt
      have hD : Tendsto sd (𝓝[>] 0) (𝓝 0) := by simpa [sd] using htend.sqrt
      have hD2 : Tendsto (fun α ↦ Real.sqrt (Mz * sd α)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Mz)).mul hD).sqrt
      have hD3 : Tendsto (fun α ↦ Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * sd α)) (𝓝[>] 0)
          (𝓝 (Real.sqrt (8 * σ ^ 2 * Mu))) := by
        simpa using ((tendsto_const_nhds (x := 8 * σ ^ 2 * Mu)).add
          ((tendsto_const_nhds (x := 8 * Mz)).mul hD)).sqrt
      have hmaj : Tendsto (fun α : ℝ ↦ α * Mb + 4 * Mz * sd α +
          8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α) +
          2 * Real.sqrt Mb * Real.sqrt α * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * sd α))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (((hId.mul_const Mb).add ((tendsto_const_nhds (x := 4 * Mz)).mul hD)).add
          ((tendsto_const_nhds (x := 8 * Real.sqrt (σ ^ 2 * Mu))).mul hD2)).add
          (((tendsto_const_nhds (x := 2 * Real.sqrt Mb)).mul hSq0).mul hD3)
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with α hα
      have hα0 : 0 < α := hα.1
      rw [one_div, Real.norm_eq_abs, abs_div, abs_of_pos (inv_pos.mpr (mul_pos hB_pos hα0)),
        div_inv_eq_mul, mul_comm _ ((B : ℝ) * α)]
      have h1 := mul_le_mul_of_nonneg_left (hbound α hα) (mul_nonneg hB_pos.le hα0.le)
      let R0 := Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd α)
      have hrad : Real.sqrt α * R0 = Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * sd α) := by
        rw [← Real.sqrt_mul hα0.le]; congr 1; field_simp [hα0.ne']
      have hmul_rad : α * R0 = Real.sqrt α * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * sd α) := by
        rw [← hrad, ← mul_assoc, Real.mul_self_sqrt hα0.le]
      have hsimp : (B : ℝ) * α * ((B : ℝ)⁻¹ * (Mb + (4 / α) * Mz * sd α +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α) + 2 * Real.sqrt Mb * R0)) =
          α * Mb + 4 * Mz * sd α + 8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α) +
            2 * Real.sqrt Mb * Real.sqrt α * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * sd α) := by
        calc _ = α * Mb + 4 * Mz * sd α + 8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α) +
              2 * Real.sqrt Mb * (α * R0) := by field_simp [hB_pos.ne', hα0.ne']
          _ = _ := by rw [hmul_rad]; ring
      change _ ≤ _ at h1; rw [hsimp] at h1; exact h1
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0; exact absurd h0 (by positivity)
  · intro hBigO
    obtain ⟨K₀, hK₀_ev⟩ := hBigO.bound
    let K := max K₀ 0; have hK_nn : 0 ≤ K := le_max_right _ _
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hK₀_ev
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hK₀_ev
    let δ₁ := min (min δ₀ δ₂) 1
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ₀ hδ₂_pos) zero_lt_one
    let C := 1 + Mb + 4 * Mz * Real.sqrt K +
      8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) +
      2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K)
    have hbd_Ioo : ∀ α ∈ Set.Ioo 0 δ₁,
        |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ C / ((B : ℝ) * Real.sqrt α) := by
      intro α hα
      have hα0 : 0 < α := hα.1
      have hα_δ₀ : α < δ₀ := hα.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hα_δ₂ : α < δ₂ := hα.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hα_1 : α ≤ 1 := hα.2.le.trans (min_le_right _ _)
      have hsq_1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt hα_1
      have hD_le : D4 α ≤ K * α ^ 2 := by
        have hk := hδ₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hα_δ₂) hα0
        rw [Real.norm_of_nonneg (hD4_nn α ⟨hα0, hα_δ₀⟩), Real.norm_of_nonneg (sq_nonneg α)] at hk
        exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg α))
      have hsqD : sd α ≤ Real.sqrt K * α :=
        (Real.sqrt_le_sqrt hD_le).trans_eq (by rw [Real.sqrt_mul hK_nn, Real.sqrt_sq hα0.le])
      have hmul := mul_le_mul_of_nonneg_left (hbound α ⟨hα0, hα_δ₀⟩)
        (mul_nonneg hB_pos.le (Real.sqrt_nonneg α))
      have hrad : Real.sqrt α * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd α) ≤
          Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) := by
        rw [← Real.sqrt_mul hα0.le]; refine Real.sqrt_le_sqrt ?_
        rw [show α * ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd α) =
          8 * σ ^ 2 * Mu + 8 * Mz * sd α by field_simp [hα0.ne']]
        have hsd_K : sd α ≤ Real.sqrt K :=
          hsqD.trans (mul_le_of_le_one_right (Real.sqrt_nonneg K) hα_1)
        nlinarith [hMz_nn]
      have hcd_term : Real.sqrt α * ((8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α)) ≤
          8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) := by
        have hsq2 : Real.sqrt (Mz * sd α) ≤ Real.sqrt (Mz * Real.sqrt K) * Real.sqrt α :=
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsqD hMz_nn)).trans_eq
            (by rw [← mul_assoc, Real.sqrt_mul (by positivity)])
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq2 (by positivity))
          (Real.sqrt_nonneg α)).trans_eq ?_
        field_simp [hα0.ne']; rw [Real.sq_sqrt hα0.le]
      have hd_term : Real.sqrt α * ((4 / α) * Mz * sd α) ≤ 4 * Mz * Real.sqrt K := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqD (by positivity))
          (Real.sqrt_nonneg α)).trans ?_
        rw [show Real.sqrt α * ((4 / α) * Mz * (Real.sqrt K * α)) =
          (4 * Mz * Real.sqrt K) * Real.sqrt α by field_simp [hα0.ne']]
        exact mul_le_of_le_one_right (by positivity) hsq_1
      have hprod_le : (B : ℝ) * Real.sqrt α * |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ C := by
        have hsimp : (B : ℝ) * Real.sqrt α * ((B : ℝ)⁻¹ * (Mb + (4 / α) * Mz * sd α +
            (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α) +
            2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd α))) =
            Real.sqrt α * Mb + Real.sqrt α * ((4 / α) * Mz * sd α) +
              Real.sqrt α * ((8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * sd α)) +
              2 * Real.sqrt Mb *
                (Real.sqrt α * Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * sd α)) := by
          field_simp [hB_pos.ne']
        rw [hsimp] at hmul
        have hba_sq := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ 2 * Real.sqrt Mb)
        dsimp only [C]; nlinarith [hsq_1, hMb_nn]
      exact (le_div_iff₀ (by positivity : 0 < (B : ℝ) * Real.sqrt α)).mpr
        (by simpa only [mul_comm] using hprod_le)
    have hC_pos : 0 < C := by
      dsimp only [C]
      have : 0 ≤ Mb + 4 * Mz * Real.sqrt K +
          8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) +
          2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) := by positivity
      linarith
    refine ⟨C, hC_pos, δ₁, hδ₁_pos, hbd_Ioo, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with α hα
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (mul_pos hB_pos (Real.sqrt_pos.mpr hα.1))), mul_one_div]
    exact hbd_Ioo α hα

/-- Uniform bound on `∫ ‖y - g(y + √α z)‖⁴` over `α ∈ [0, β / 2]` under `MemLp g 4`. -/
theorem exists_uniform_fourthMoment_bound {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    ∃ M ≥ 0, ∀ α ∈ Set.Icc 0 (β / 2),
      ∫ p : Euc n × Euc n, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) ≤ M := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hg4_int := hg4.integrable_norm_pow (p := 4) (by norm_num)
  have hcont : ContinuousOn (fun α ↦ ∫ y, ‖g y‖ ^ 4 ∂elevatedNormalLaw θ σ α)
      (Set.Icc 0 (β / 2)) :=
    (contDiffOn_integral_elevatedNormalLaw_top (n := n) hβ hg4_int).continuousOn.mono
      (fun α hα ↦ ⟨hα.1, by linarith [hα.2]⟩)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let My := ∫ y : Euc n, ‖y‖ ^ 4 ∂normalMeansLaw θ σ
  have hMy_nn : 0 ≤ My := integral_nonneg fun _ ↦ by positivity
  refine ⟨8 * (My + max Mg 0), by positivity, fun α hα ↦ ?_⟩
  have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1])
      (by linarith [hα.2]) hg4
  have hfst := (MeasureTheory.measurePreserving_fst (μ := normalMeansLaw θ σ)
    (ν := normalMeansLaw (n := n) 0 σ)).hasLaw
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q :=
    hfst.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have hgQ := (hasLaw_prod_bootstrap_local θ σ hα.1).memLp_fun_comp hgα
  have h1_int := hp1.integrable_norm_pow (p := 4) (by norm_num)
  have h2_int := hgQ.integrable_norm_pow (p := 4) (by norm_num)
  have h1_eq : ∫ p : Euc n × Euc n, ‖p.1‖ ^ 4 ∂Q = My :=
    hfst.integral_comp (f := fun y : Euc n ↦ ‖y‖ ^ 4)
      ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).integrable_norm_pow
        (p := 4) (by norm_num)).aestronglyMeasurable
  have h2_eq : ∫ p : Euc n × Euc n, ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q =
      ∫ y, ‖g y‖ ^ 4 ∂elevatedNormalLaw θ σ α :=
    (hasLaw_prod_bootstrap_local θ σ hα.1).integral_comp (f := fun y ↦ ‖g y‖ ^ 4)
      (hgα.integrable_norm_pow (p := 4) (by norm_num)).aestronglyMeasurable
  have hdom : ∫ p : Euc n × Euc n, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q ≤
      8 * ((∫ p, ‖p.1‖ ^ 4 ∂Q) + ∫ p, ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) := by
    rw [← integral_add h1_int h2_int, ← integral_const_mul]
    refine integral_mono_ae ((hp1.sub hgQ).integrable_norm_pow (p := 4) (by norm_num))
      ((h1_int.add h2_int).const_mul 8) (.of_forall fun p ↦ ?_)
    dsimp only
    have htri := norm_sub_le p.1 (g (p.1 + Real.sqrt α • p.2))
    have hsq1 : (‖p.1‖ + ‖g (p.1 + Real.sqrt α • p.2)‖) ^ 2 ≤
        2 * (‖p.1‖ ^ 2 + ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖g (p.1 + Real.sqrt α • p.2)‖)]
    have hsq2 : (‖p.1‖ ^ 2 + ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 2) ^ 2 ≤
        2 * (‖p.1‖ ^ 4 + ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 4) := by
      nlinarith [sq_nonneg (‖p.1‖ ^ 2 - ‖g (p.1 + Real.sqrt α • p.2)‖ ^ 2)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 4, pow_le_pow_left₀ (sq_nonneg _) hsq1 2]
  have hMg_α : ∫ y, ‖g y‖ ^ 4 ∂elevatedNormalLaw θ σ α ≤ max Mg 0 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMg α hα).trans (le_max_left _ _))
  rw [h1_eq, h2_eq] at hdom; linarith



/-- Combined small-`α` asymptotic remainder theorem (`o(1 / (B α))` unconditionally and
`O(1 / (B √α))` under `D4 =O α²`) derived from the single-draw `normalMeansLaw` bound. -/
theorem singleDraw_rvar_asymptotics {n B : ℕ} {σ δ₀ Mb Mu : ℝ} (hB : 0 < B)
    (hδ₀ : 0 < δ₀) (hMb_nn : 0 ≤ Mb) {R D4 : ℝ → ℝ}
    (hD4_nn : ∀ α ∈ Set.Ioo 0 δ₀, 0 ≤ D4 α)
    (hbound : ∀ α ∈ Set.Ioo 0 δ₀,
      let Mz := Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ)
      |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ (B : ℝ)⁻¹ *
        (Mb + (4 / α) * Mz * Real.sqrt (D4 α) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt (D4 α)) +
          2 * Real.sqrt Mb *
            Real.sqrt ((8 * σ ^ 2 / α) * Mu + (8 / α) * Mz * Real.sqrt (D4 α)))) :
    (Tendsto D4 (𝓝[>] 0) (𝓝 0) →
      (fun α ↦ R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    ((D4 =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      ∃ C > 0, ∃ δ₁ > 0,
        (∀ α ∈ Set.Ioo 0 δ₁,
          |R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤ C / ((B : ℝ) * Real.sqrt α)) ∧
        ((fun α ↦ R α - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =O[𝓝[>] 0]
          (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)))) :=
  asymptotics_of_singleDraw_bound hB hδ₀ hMb_nn (Real.sqrt_nonneg _) hD4_nn hbound

end Papers.arxiv_2111_09447
